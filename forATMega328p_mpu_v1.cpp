#include<Servo.h>
#include<Wire.h>
#include<util/atomic.h>
#include<math.h>

// Pinラッパー。
// ココちゅーもく!!これ頑張った。一番頑張ったけど、今回の大会で推したい動作とは関係ない…
// やりたいことは、iostream の書き心地でpin操作したい。それだけ。


// 1pin=1byteのデータ構造体を持つ。できれば、もっと減らしたいけど今回11pinを超えて使わなさそうだから、やめた。
// 11pinをこえるなら、uint8_tで11の配列用意して、3bitmode+1bitparityを1byteに2個積める。すると、常に11byteメモリを使うが、11pinを超えるなら、少なくなる。
struct Pin {
    uint8_t data;
    static inline bool isPWM(uint8_t p){return p==3||p==5||p==6||p==9||p==10||p==11;}

    Pin(uint8_t p,uint8_t mode=255):data(p|(((p==A6||p==A7)||(p>=A0&&p<=A5&&mode==255))?0x80:0)){
        if(!(data&0x80))pinMode(p,mode==255?INPUT:mode);
    }

    template <typename T>
    inline Pin&operator>>(T&val){
        const uint8_t p=data&0x7F;
        val=(data&0x80)?analogRead(p):digitalRead(p);
        return *this;
    }

    inline Pin&operator<<(int val){
        const uint8_t p=data&0x7F;
        if(p!=A6&&p!=A7){
            if(isPWM(p))analogWrite(p,val<0?0:val>255?255:val);
            else if(val==LOW||val==HIGH)digitalWrite(p,val);
            else digitalWrite(p,val>=128?HIGH:LOW);
        }

        return *this;
    }

    inline uint8_t num() const{
        return data&0x7F;
    }

    inline bool pwm() const{
        return isPWM(num());
    }
};

Pin digIn(2,INPUT),anaIn(A0);
const uint8_t SERVO_PIN=9,MPU_ADDR=0x68,MPU_FAILURE_LIMIT=10;

const float ZERO_OFFSET=90.0f,PRESET_ANGLE=0.0f;
const float MIN_ANGLE_OFFSET=-90.0f,MAX_ANGLE_OFFSET=90.0f;
const int analogth=600;

const uint8_t TARGET_AXIS=0;  // 使用する軸。0:X、1:Y、2:Z
const float ACCEL_QUIET_TH=0.15f;  // 静止判定に使う隣接サンプル間の変化量 [G]
const float ACCEL_MOVE_VELOCITY_TH=0.05f; // 移動開始・逆向き判定の仮閾値 [m/s]
const float GYRO_MOVE_TH=10.0f;    // 回転中とみなす角速度 [deg/s]
const float GYRO_PAIR_TOLERANCE=6.0f; // 回転イベント相殺の許容角度 [deg]
const uint8_t MAX_RECORDS=8;
const unsigned long MPU_PERIOD_MS=10,MPU_INIT_RETRY_MS=1000;
const unsigned long QUIET_TIME_MS=500,GYRO_QUIET_MS=150;
const unsigned long CLICK_GAP_MS=1000,DEBOUNCE_MS=30;

Servo servo646;
float currentAngleOffset=0.0f;
unsigned long lastServoTime=0;

// 状態の流れ：待機 → 初期移動と静止 → 初回回転 → 回転相殺監視。
// 回転相殺と逆向き移動の両方が確認されたら、入力操作によるリセットを待つ。
enum State {
  IDLE_OR_INC,
  ANA_TRIGGERED,
  MPU_ACCEL_MOVE,
  MPU_GYRO_FIRST,
  MPU_GYRO_CANCEL,
  READY_TO_RESET,
  ERROR
};
State state=IDLE_OR_INC;

unsigned long lastMpuTime=0,quietSince=0,gyroQuietSince=0,lastMpuInitAttempt=0,resetLowSince=0;
float prevAccel=0.0f,accelBaseline=0.0f,estimatedVelocity=0.0f,initGyroAngle=0.0f,segAngle=0.0f,gyroRecords[MAX_RECORDS];
uint8_t recordCount=0;
bool isFirstMoving=false,firstRotationValid=false,accelMovementDetected=false,reverseAccelDetected=false;
int8_t initialAccelDirection=0;
unsigned long reverseAccelSince=0;
bool resetInputArmed=false;
bool mpuInitAttempted=false;
uint8_t consecutiveMpuFailures=0;

volatile uint8_t clickCount=0;
volatile unsigned long lastClickTime=0;
volatile bool interruptFlag=false,hasClickTimestamp=false;

// ISRでは立ち上がりの時間間隔だけを確認し、状態遷移はloop()に任せる。
void isrTripleClick(){
  const unsigned long now=millis();
  if(hasClickTimestamp&&now-lastClickTime<DEBOUNCE_MS)return;
  clickCount=(hasClickTimestamp&&now-lastClickTime<=CLICK_GAP_MS)?clickCount+1:1;
  lastClickTime=now;
  hasClickTimestamp=true;
  if(clickCount>=3){
    interruptFlag=true;
    clickCount=0;
    hasClickTimestamp=false; // 次の3連打を新しい操作として数える。
  }
}

bool takeInterruptFlag(){
  bool pending;
  ATOMIC_BLOCK(ATOMIC_RESTORESTATE){
    pending=interruptFlag;
    interruptFlag=false;
  }
  return pending;
}

// 新しい測定サイクルの開始時に前回のセンサー値とイベント履歴を消去。
void resetMpuRecords(){
  lastMpuTime=0;
  quietSince=0;
  gyroQuietSince=0;
  prevAccel=0.0f;
  accelBaseline=0.0f;
  estimatedVelocity=0.0f;
  initGyroAngle=0.0f;
  segAngle=0.0f;
  recordCount=0;
  isFirstMoving=false;
  firstRotationValid=false;
  accelMovementDetected=false;
  reverseAccelDetected=false;
  initialAccelDirection=0;
  reverseAccelSince=0;
  consecutiveMpuFailures=0;
}

// 成功した加速度サンプルだけを積分する。
// 初期静止時の軸加速度を基準にするため、センサー軸の姿勢が大きく変わる
// 動作では重力投影の影響が残る。正確な移動方向には姿勢補償が別途必要。
void updateMovementEstimate(float acc,float dt){
  const float linearAccel=(acc-accelBaseline)*9.80665f;
  // Bound accumulated bias and let small residual acceleration decay.
  const float boundedDt=dt>0.05f?0.05f:dt;
  const float decay=1.0f- fminf(boundedDt*0.8f,0.04f);
  estimatedVelocity*=decay;
  estimatedVelocity+=linearAccel*boundedDt;

  if(!accelMovementDetected&&fabsf(estimatedVelocity)>=ACCEL_MOVE_VELOCITY_TH){
    accelMovementDetected=true;
    initialAccelDirection=estimatedVelocity>0.0f?1:-1;
  } else if(accelMovementDetected&&initialAccelDirection!=0&&estimatedVelocity*initialAccelDirection<=-ACCEL_MOVE_VELOCITY_TH){
    if(reverseAccelSince==0)reverseAccelSince=millis();
    else if(millis()-reverseAccelSince>=QUIET_TIME_MS)reverseAccelDetected=true;
  } else reverseAccelSince=0;
}

bool noteMpuFailure(){
  // 欠測時間を角速度積分に混ぜない。連続失敗が続けば明示的なエラーへ。
  lastMpuTime=millis();
  if(consecutiveMpuFailures<255)++consecutiveMpuFailures;
  if(consecutiveMpuFailures>=MPU_FAILURE_LIMIT){
    state=ERROR;
    return true;
  }
  return false;
}

bool writeMpuRegister(uint8_t reg,uint8_t value){
  Wire.beginTransmission(MPU_ADDR);
  Wire.write(reg);
  Wire.write(value);
  return Wire.endTransmission()==0;
}

bool initMPU(){
  if(!writeMpuRegister(0x6B,0x00))return false; // スリープ解除
  delay(100);
  if(!writeMpuRegister(0x1B,0x00))return false; // ジャイロ測定範囲を±250 deg/sに設定
  if(!writeMpuRegister(0x1C,0x00))return false; // 加速度測定範囲を±2 Gに設定
  return true;
}

bool readMPU(float&acc,float&gyro){
  if(TARGET_AXIS>2)return false;
  Wire.beginTransmission(MPU_ADDR);
  Wire.write(0x3B);
  if(Wire.endTransmission(false)!=0)return false;
  // 連続レジスタをまとめて読む。要求した14バイトが揃わなければ値を使わない。
  if(Wire.requestFrom(MPU_ADDR,(uint8_t)14,(uint8_t)true)!=14){
    while(Wire.available()) Wire.read();
    return false;
  }

  int16_t rawA[3],rawG[3];
  for(uint8_t i=0; i<3;++i)
    rawA[i]=(int16_t)(((uint16_t)Wire.read()<<8)|Wire.read());
  Wire.read(); Wire.read(); // 温度値はこのスケッチでは使用しない。
  for(uint8_t i=0; i<3;++i)
    rawG[i]=(int16_t)(((uint16_t)Wire.read()<<8)|Wire.read());

  acc=rawA[TARGET_AXIS]/16384.0f;
  gyro=rawG[TARGET_AXIS]/131.0f;
  return true;
}

void applyServo(){
  // 内部オフセットも制限し、指令値と内部状態のずれを防止する。
  currentAngleOffset=constrain(currentAngleOffset,MIN_ANGLE_OFFSET,MAX_ANGLE_OFFSET);
  servo646.write((int)constrain(ZERO_OFFSET+currentAngleOffset,0.0f,180.0f));
}

void enterReadyToReset(){
  state=READY_TO_RESET;
  resetMpuRecords();
  resetInputArmed=false;
  resetLowSince=0;
}

bool addOrPairRotation(float angle){
  for(uint8_t i=0; i<recordCount;++i){
    if(fabsf(gyroRecords[i]+angle)<=GYRO_PAIR_TOLERANCE){
      for(uint8_t j=i; j+1<recordCount;++j)gyroRecords[j]=gyroRecords[j+1];
      --recordCount;
      return true; // イベント単位の相殺。許容誤差内なら双方の記録を消去。
    }
  }
  if(recordCount>=MAX_RECORDS)return false;
  gyroRecords[recordCount++]=angle;
  return true;
}

bool gyroHistoryCleared(){
  return recordCount==0&&!firstRotationValid;
}

void setup(){
  Serial.begin(9600);
  Wire.begin();
  servo646.attach(SERVO_PIN);
  applyServo();
  lastServoTime=millis();
  attachInterrupt(digitalPinToInterrupt(digIn.num()),isrTripleClick,RISING);
}

void loop(){
  unsigned long now=millis();

  if(takeInterruptFlag()) enterReadyToReset();

  int dVal,aVal;
  digIn>>dVal;
  anaIn>>aVal;

  switch(state){
    case IDLE_OR_INC:
      // D2がHIGHの間は角度を毎秒10度で増やす。A0閾値超過でMPU測定へ。
      if(dVal==HIGH){
        if(now-lastServoTime>=20){
          currentAngleOffset+=10.0f*((now-lastServoTime)/1000.0f);
          applyServo();
          lastServoTime=now;
        }
      } else lastServoTime=now;
      if(aVal>analogth){
        currentAngleOffset+=10.0f;
        applyServo();
        mpuInitAttempted=false;
        state=ANA_TRIGGERED;
      }
      break;

    case ANA_TRIGGERED:{
      // 初回は直ちに試行し、失敗後は1秒間隔で初期化と読み取りを再試行。
      if(!mpuInitAttempted||now-lastMpuInitAttempt>=MPU_INIT_RETRY_MS){
        mpuInitAttempted=true;
        lastMpuInitAttempt=now;
        float acc,gyro;
        if(initMPU()&&readMPU(acc,gyro)){
          resetMpuRecords();
          prevAccel=acc;
          accelBaseline=acc;
          lastMpuTime=millis();
          state=MPU_ACCEL_MOVE;
        } else {
          noteMpuFailure();
        }
      }
      break;
    }

    case MPU_ACCEL_MOVE:
      // 基準加速度との差を積分して移動速度を推定し、動作後の静止を確認。
      if(now-lastMpuTime>=MPU_PERIOD_MS){
        float acc,gyro;
        if(!readMPU(acc,gyro)){ noteMpuFailure(); break; }
        consecutiveMpuFailures=0;
        const unsigned long sampleTime=millis();
        const float dt=(sampleTime-lastMpuTime)/1000.0f;
        const float diff=acc-prevAccel;
        prevAccel=acc;
        lastMpuTime=sampleTime;
        updateMovementEstimate(acc,dt);
        if(fabsf(diff)>ACCEL_QUIET_TH){
          quietSince=0;
        } else if(fabsf(gyro)<=GYRO_MOVE_TH){
          if(quietSince==0) quietSince=sampleTime;
          if(accelMovementDetected&&sampleTime-quietSince>=QUIET_TIME_MS){
            initGyroAngle=0.0f;
            isFirstMoving=false;
            state=MPU_GYRO_FIRST;
          }
        } else {
          quietSince=0;
        }
      }
      break;

    case MPU_GYRO_FIRST:
      // 最初の回転角を積分。角速度が150ms連続して低ければ回転終了。
      if(now-lastMpuTime>=MPU_PERIOD_MS){
        float acc,gyro;
        if(!readMPU(acc,gyro)){ noteMpuFailure(); break; }
        consecutiveMpuFailures=0;
        const unsigned long sampleTime=millis();
        const float dt=(sampleTime-lastMpuTime)/1000.0f;
        lastMpuTime=sampleTime;
        updateMovementEstimate(acc,dt);
        if(fabsf(gyro)>GYRO_MOVE_TH){
          isFirstMoving=true;
          gyroQuietSince=0;
          initGyroAngle+=gyro*dt;
        } else if(isFirstMoving){
          if(gyroQuietSince==0) gyroQuietSince=sampleTime;
          if(sampleTime-gyroQuietSince>=GYRO_QUIET_MS){
            firstRotationValid=true;
            recordCount=0;
            segAngle=0.0f;
            gyroQuietSince=0;
            state=MPU_GYRO_CANCEL;
          }
        }
      }
      break;

    case MPU_GYRO_CANCEL:
      // 逆向き移動を継続監視しながら、後続回転をイベント単位で相殺する。
      if(now-lastMpuTime>=MPU_PERIOD_MS){
        float acc,gyro;
        if(!readMPU(acc,gyro)){ noteMpuFailure(); break; }
        consecutiveMpuFailures=0;
        const unsigned long sampleTime=millis();
        const float dt=(sampleTime-lastMpuTime)/1000.0f;
        lastMpuTime=sampleTime;
        updateMovementEstimate(acc,dt);

        if(fabsf(gyro)>GYRO_MOVE_TH){
          segAngle+=gyro*dt;
          gyroQuietSince=0;
        } else {
          if(gyroQuietSince==0) gyroQuietSince=sampleTime;
          if(sampleTime-gyroQuietSince>=GYRO_QUIET_MS&&fabsf(segAngle)>1.0f){
            // 初回回転と後続回転で同じ角度許容値を使って相殺を判定。
            if(firstRotationValid){
              // Put the initial segment in the same history as later segments,
              // cancellation never leaves subsequent turns without a pair.
              if(!addOrPairRotation(initGyroAngle)){
                state=ERROR;
                break;
              }
              firstRotationValid=false;
              initGyroAngle=0.0f;
            }
            if(!addOrPairRotation(segAngle)){
              // 相殺できない回転を黙って捨てず、明示的なエラー状態にする。
              state=ERROR;
              break;
            }
            segAngle=0.0f;
            gyroQuietSince=0;
          }
        }

        if(gyroHistoryCleared()&&reverseAccelDetected) enterReadyToReset();
      }
      break;

    case READY_TO_RESET:
      // 3連打の入力が残っていても誤作動しないよう、LOW安定後のHIGHだけを受け付ける。
      if(dVal==LOW){
        if(resetLowSince==0) resetLowSince=now;
        if(now-resetLowSince>=DEBOUNCE_MS) resetInputArmed=true;
      } else if(resetInputArmed){
        currentAngleOffset=PRESET_ANGLE;
        applyServo();
        resetMpuRecords();
        lastServoTime=now;
        resetLowSince=0;
        mpuInitAttempted=false;
        state=IDLE_OR_INC;
      } else {
        resetLowSince=0;
      }
      break;

    case ERROR:
      // 履歴を保持して停止。原因を直した後、3連打の強制遷移で再開できる。
      break;
  }
}
