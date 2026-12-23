// AlphaPi Zero 摩斯码训练器
// 硬件：ESP32-C3 + 5x5 单色点阵 + N32 协处理器（音频）
// 按键：A=GPIO10（点/划） B=GPIO1（删除） C=GPIO3（提交 / 长按切模式）
// 音频：协控固定 8bit/24000Hz，WAV 头 + 0x15 帧流式播放

#include <Arduino.h>
#include <Preferences.h>
#define ENABLE_AUDIO 1
#include <BLEDevice.h>
#include <BLEServer.h>
#include <BLEUtils.h>
#include <BLE2902.h>
#include <BLEHIDDevice.h>
#include <BLESecurity.h>
#include "SC7A20.h"
#include <WiFi.h>
#include <WebServer.h>
#include <HTTPClient.h>
#include <WiFiClientSecure.h>
#include <Preferences.h>
#include <ESPmDNS.h>
#include <esp_heap_caps.h>
#include <vector>
#include "src/libhelix-mp3/mp3dec.h"
#include "src/oled_ssd1306.h"     // V0.1.9-test：OLED 最小验证（软件 I2C，GPIO5/4）
struct Station;



// ---------------- 硬件 ----------------
static const int PIN_A = 10;
static const int PIN_B = 1;
static const int PIN_C = 3;

static HardwareSerial co(1);          // 协控 UART：TX=8 RX=9
static const uint8_t MTX_ADDR = 8;
static const uint8_t CMD_CTL = 0x10;
static const uint8_t CMD_PLAY = 0x15;
static const uint8_t CMD_VOLUME = 0x14;
static uint8_t coVol = 6;   // 当前音量 0-6
static const uint16_t SPD_DOT[4] = {80, 100, 120, 160};   // 15/12/10/7.5 WPM
static const uint16_t SPD_DASH[4] = {240, 300, 360, 480};
static uint8_t spdIdx = 0;   // 0=最快
static int streak = 0;    // 连击
static char wseq[4]; static int wordLen = 0; static int wordIdx = 0; static int wordOk = 0;
static const uint32_t CO_RATE = 22050;
static const uint32_t CO_BPS = CO_RATE;  // 8bit 单声道：字节/秒
static const size_t PLAY_CHUNK = 160;

static Preferences prefs;

// ================= V0.1.8 后台倒计时（跨模式：退出计时器后继续，到点在收音机/翻页器中响铃） =================
// 设计：长按C退出计时器 → 剩余秒数写 NVS → ESP.restart() → 回菜单 → 进收音机/翻页器后按绝对时刻续计时。
// 到点不闪点阵，只响铃；报警期间置 bgAlarm，令收音机泵任务让出 UART，响完恢复原音量与播放。
static int appMode = 0;                    // 0=计时器 1=收音机 2=翻页器（原在文件尾，因后台函数需引用故提前）
static volatile bool bgRun = false;        // 后台倒计时在运行
static uint32_t      bgDeadline = 0;       // 后台截止时刻(millis)；0=无
static volatile bool bgAlarm = false;      // 报警中：泵任务让出 UART、volSet 不覆盖报警音量
static uint8_t       bgAlarmBeat = 0;      // 报警音序 0..5
static uint32_t      bgAlarmT0 = 0;        // 本声起始
static uint32_t      bgAlarmGap = 0;       // 到下一声间隔
static bool          bgFromRadio = false;  // 报警时是否处于收音机模式（决定恢复哪个音量变量）
static uint8_t       bgVolBackup = 6;      // 报警前音量

// 把当前剩余倒计时写入 NVS（任何 restart 前都要调用，否则重启会丢后台计时）
static void bgPersist() {
  Preferences p;
  p.begin("bgtimer", false);
  if (bgRun && !bgAlarm && bgDeadline > millis()) {
    p.putUChar("run", 1);
    p.putUInt("remain", bgDeadline - millis());
  } else if (bgRun && bgAlarm) {
    p.putUChar("run", 1);
    p.putUInt("remain", 1);          // 报警中重启：重启后立刻再响一次
  } else {
    p.putUChar("run", 0);
    p.putUInt("remain", 0);
  }
  p.end();
}

// 开机读取 NVS 恢复后台倒计时（在 bootMenu 之后调用：重启与选菜单的时间不计入，剩余时间从进模式起续）
static void bgRestore() {
  Preferences p;
  p.begin("bgtimer", true);
  uint8_t run = p.getUChar("run", 0);
  uint32_t rem = p.getUInt("remain", 0);
  p.end();
  // 只有进入收音机/翻页器才恢复后台计时；回到计时器模式则由计时器自己管理，清除后台
  if (run && rem > 0 && appMode != 0) {
    bgDeadline = millis() + rem;
    bgRun = true;
    bgAlarm = false;
    Serial.printf("[BG] 恢复后台计时，剩余 %lu 秒（模式 %d）\n",
                  (unsigned long)((rem + 500) / 1000), appMode);
  } else {
    bgRun = false;
    bgDeadline = 0;
  }
}

// ---------------- 协控通信 ----------------
static uint8_t cksum(const uint8_t* f, int n) {
  uint8_t c = 0;
  for (int i = 0; i < n; i++) c += f[i];
  return c;
}

static int sendWait(const uint8_t* frame, uint8_t len) {
  for (int attempt = 0; attempt < 3; attempt++) {
    co.write(frame, len);
    uint8_t got = 0, r[3];
    uint32_t t0 = millis();
    while (got < 3 && millis() - t0 < 100) {
      while (co.available() && got < 3) {
        uint8_t b = co.read();
        if (got == 0 && b != 0x91) continue;
        if (got == 1 && b != frame[1]) { got = (b == 0x91) ? 1 : 0; continue; }
        r[got++] = b;
      }
    }
    if (got >= 3) return r[2];
    delay(20);
  }
  return -1;
}

static void mtxShow(const uint8_t cols[5]) {
  if (bgAlarm) return;                 // V0.1.8 后台报警：冻结点阵（用户选「不闪点阵只响铃」），且避免与报警音抢 UART
  uint8_t f[9];
  f[0] = 0x90; f[1] = MTX_ADDR; f[2] = 5;
  for (int i = 0; i < 5; i++) f[3 + i] = (uint8_t)((cols[i] & 0x1F) << 3);
  f[8] = cksum(f, 8);
  co.write(f, 9);
  delay(3);
  while (co.available()) co.read();
}

static void mtxAll(uint8_t v) { uint8_t c[5] = {v, v, v, v, v}; mtxShow(c); }
static void mtxClear() { mtxAll(0); }

// ---------------- 点阵字模（每字节 5 bit，bit4 在顶） ----------------
struct Glyph { char ch; uint8_t rows[5]; };

static const Glyph FONT[] = {
  {'A', {0x0E,0x11,0x1F,0x11,0x11}}, {'B', {0x1E,0x11,0x1E,0x11,0x1E}},
  {'C', {0x0F,0x10,0x10,0x10,0x0F}}, {'D', {0x1E,0x11,0x11,0x11,0x1E}},
  {'E', {0x1F,0x10,0x1E,0x10,0x1F}}, {'F', {0x1F,0x10,0x1E,0x10,0x10}},
  {'G', {0x0F,0x10,0x17,0x11,0x0F}}, {'H', {0x11,0x11,0x1F,0x11,0x11}},
  {'I', {0x1F,0x04,0x04,0x04,0x1F}}, {'J', {0x07,0x02,0x02,0x12,0x0C}},
  {'K', {0x11,0x12,0x1C,0x12,0x11}}, {'L', {0x10,0x10,0x10,0x10,0x1F}},
  {'M', {0x11,0x1B,0x15,0x11,0x11}}, {'N', {0x11,0x19,0x15,0x13,0x11}},
  {'O', {0x0E,0x11,0x11,0x11,0x0E}}, {'P', {0x1E,0x11,0x1E,0x10,0x10}},
  {'Q', {0x0E,0x11,0x15,0x12,0x0D}}, {'R', {0x1E,0x11,0x1E,0x12,0x11}},
  {'S', {0x0F,0x10,0x0E,0x01,0x1E}}, {'T', {0x1F,0x04,0x04,0x04,0x04}},
  {'U', {0x11,0x11,0x11,0x11,0x0E}}, {'V', {0x11,0x11,0x11,0x0A,0x04}},
  {'W', {0x11,0x11,0x15,0x1B,0x11}}, {'X', {0x11,0x0A,0x04,0x0A,0x11}},
  {'Y', {0x11,0x0A,0x04,0x04,0x04}}, {'Z', {0x1F,0x02,0x04,0x08,0x1F}},
  {'0', {0x0E,0x13,0x15,0x19,0x0E}}, {'1', {0x04,0x0C,0x04,0x04,0x0E}},
  {'2', {0x0E,0x11,0x06,0x08,0x1F}}, {'3', {0x1E,0x01,0x0E,0x01,0x1E}},
  {'4', {0x12,0x12,0x1F,0x02,0x02}}, {'5', {0x1F,0x10,0x1E,0x01,0x1E}},
  {'6', {0x0E,0x10,0x1E,0x11,0x0E}}, {'7', {0x1F,0x01,0x02,0x04,0x04}},
  {'8', {0x0E,0x11,0x0E,0x11,0x0E}}, {'9', {0x0E,0x11,0x0F,0x01,0x0E}},
  {'?', {0x0E,0x11,0x02,0x00,0x04}}, {'/', {0x01,0x02,0x04,0x08,0x10}},
  {'=', {0x00,0x1F,0x00,0x1F,0x00}}, {',', {0x00,0x00,0x00,0x0C,0x08}},
  {'.', {0x00,0x00,0x00,0x00,0x04}},
};

static void showChar(char c) {
  for (const auto& g : FONT) {
    if (g.ch == c) {
      uint8_t cols[5] = {0, 0, 0, 0, 0};
      for (int x = 0; x < 5; x++) {
        uint8_t v = 0;
        for (int y = 0; y < 5; y++) {
          if ((g.rows[y] >> (4 - x)) & 1) v |= (1 << (4 - y));
        }
        cols[x] = v;
      }
      mtxShow(cols);
      return;
    }
  }
  mtxClear();
}

// 编码显示：≤5 个符号用大图（一行一个符号，点=中点、划=整行）；>5 用竖向时序图
static void renderCode(const char* code) {
  int n = strlen(code);
  if (n <= 5) {
    uint8_t cols[5] = {0, 0, 0, 0, 0};
    for (int i = 0; i < n; i++) cols[i] = (code[i] == '.') ? 0x04 : 0x1F;
    mtxShow(cols);
    return;
  }
  // 长码：点=1 格短竖条，划=3 格长竖条，元素间空 1 格，满列换列
  uint8_t cols[5] = {0, 0, 0, 0, 0};
  int col = 0, row = 0;
  for (const char* p = code; *p && col < 5; p++) {
    int len = (*p == '-') ? 3 : 1;
    if (row + len > 5) { col++; row = 0; }   // 不跨列拆
    if (col >= 5) break;
    for (int k = 0; k < len && row < 5; k++) { cols[col] |= (1 << (4 - row)); row++; }
    if (row < 5) row++; else { col++; row = 0; }   // 元素间隔 1 格
  }
  mtxShow(cols);
}
static void showCode(const char* code) { renderCode(code); }

// ---------------- 摩斯表 ----------------
struct Morse { char ch; const char* code; };

static const Morse MORSE[] = {
  {'A', ".-"},   {'B', "-..."}, {'C', "-.-."}, {'D', "-.."},  {'E', "."},
  {'F', "..-."}, {'G', "--."},  {'H', "...."}, {'I', ".."},   {'J', ".---"},
  {'K', "-.-"},  {'L', ".-.."}, {'M', "--"},   {'N', "-."},   {'O', "---"},
  {'P', ".--."}, {'Q', "--.-"}, {'R', ".-."},  {'S', "..."},  {'T', "-"},
  {'U', "..-"},  {'V', "...-"}, {'W', ".--"},  {'X', "-..-"}, {'Y', "-.--"},
  {'Z', "--.."},
  {'0', "-----"},{'1', ".----"},{'2', "..---"},{'3', "...--"},{'4', "....-"},
  {'5', "....."},{'6', "-...."},{'7', "--..."},{'8', "---.."},{'9', "----."},
};

// 教学顺序（E T A O I N S H R D L U C M F W Y P V B G K Q J X Z，再数字）
static const char TEACH[] = "ETMOINASHRDLCUFWYPBVGKQJXZ1234567890";

struct Sym { char ch; const char* code; };
static const Sym SYMS[] = {
  {'?', "..--.."}, {'/', "-..-."}, {'=', "-...-"}, {',', "--..--"}, {'.', ".-.-.-"},
};
static const int SYM_COUNT = 5;

static const char* codeOf(char c) {
  for (const auto& m : MORSE) if (m.ch == c) return m.code;
  for (const auto& s : SYMS) if (s.ch == c) return s.code;
  return "";
}

// ---------------- 音频 ----------------
static void buildWavHeader(uint8_t* h) {
  const uint32_t rate = CO_RATE, ch = 1, bits = 8;
  const uint32_t byteRate = rate * ch * bits / 8;
  const uint16_t align = (uint16_t)(ch * bits / 8);
  size_t p = 0;
  auto put = [&](const void* s, size_t n) { memcpy(h + p, s, n); p += n; };
  auto u32 = [&](uint32_t v) { put(&v, 4); };
  auto u16 = [&](uint16_t v) { put(&v, 2); };
  put("RIFF", 4); u32(0xFFFFFFFF);
  put("WAVE", 4);
  put("fmt ", 4); u32(16); u16(1); u16((uint16_t)ch); u32(rate);
  u32(byteRate); u16(align); u16((uint16_t)bits);
  put("data", 4); u32(0xFFFFFFFF);
}

static void volSend(uint8_t v) {
  uint8_t f[5] = {0x90, CMD_VOLUME, 0x01, v, 0};
  f[4] = cksum(f, 4);
  co.write(f, 5);
  delay(5);
  while (co.available()) co.read();
}

static bool audioReady = false;
static uint8_t* wavBuf = nullptr;              // 按需分配，收音机/翻页器模式下不占内存
static const size_t WAV_BUF_SIZE = 20000;      // 最长音约 16KB（480ms 划），20KB 够用

// 对应固件的 uart_write：返回协控接受字节数（第 3 字节），失败返回 0
static int uartWriteRaw(uint8_t addr, const uint8_t* data, uint8_t len) {
  if (len == 0) return 0;
  uint8_t f[3 + 255 + 1];
  f[0] = 0x90; f[1] = addr; f[2] = len;
  memcpy(f + 3, data, len);
  f[3 + len] = cksum(f, 3 + len);
  while (co.available()) co.read();          // 清掉点阵等命令的残留应答
  co.write(f, 3 + len + 1);
  uint8_t got = 0, r[3];
  uint32_t t0 = millis();
  while (got < 3 && millis() - t0 < 100) {
    if (co.available()) {
      uint8_t b = co.read();
      if (got == 0 && b != 0x91) continue;
      if (got == 1 && b != addr) { got = (b == 0x91) ? 1 : 0; continue; }
      r[got++] = b;
    }
  }
  if (got < 3) return 0;
  return r[2];
}

// 对应 uart_write_buf：按接受字节数循环补齐
static void uartWriteBuf(uint8_t addr, const uint8_t* data, uint8_t len) {
  int n = uartWriteRaw(addr, data, len);
  int guard = 0;
  while (n < len && guard++ < 40) {
    delay(10);
    int k = uartWriteRaw(addr, data + n, (uint8_t)(len - n));
    if (k <= 0) continue;
    n += k;
  }
}

// 生成 22050Hz / 8bit / 单声道 WAV，格式与固件内置音频一致
static size_t buildToneWav(uint16_t freq, uint16_t ms) {
  uint32_t toneLen = (uint32_t)CO_RATE * ms / 1000;
  uint32_t preLen = CO_RATE * 150 / 1000;   // 起播延迟垫
  uint32_t tailLen = CO_RATE * 100 / 1000;
  uint32_t dataLen = preLen + toneLen + tailLen;
  size_t p = 0;
  auto w8 = [&](uint8_t v) { wavBuf[p++] = v; };
  auto w16 = [&](uint16_t v) { w8(v & 0xFF); w8(v >> 8); };
  auto w32 = [&](uint32_t v) { w8(v & 0xFF); w8((v >> 8) & 0xFF); w8((v >> 16) & 0xFF); w8((v >> 24) & 0xFF); };

  w8('R'); w8('I'); w8('F'); w8('F');
  w32(38 + dataLen);
  w8('W'); w8('A'); w8('V'); w8('E');
  w8('f'); w8('m'); w8('t'); w8(' ');
  w32(18); w16(1); w16(1); w32(CO_RATE); w32(CO_RATE); w16(1); w16(8); w16(0);
  w8('d'); w8('a'); w8('t'); w8('a'); w32(dataLen);

  uint32_t phase = 0;
  uint32_t step = freq ? (uint32_t)(((uint64_t)freq << 32) / CO_RATE) : 0;
  for (uint32_t i = 0; i < preLen; i++) w8(128);
  for (uint32_t i = 0; i < toneLen; i++) {
    if (!freq) w8(128);
    else {
      phase += step;
      w8((uint8_t)(128 + (int)(100 * sinf((phase >> 16) * 6.2831853f / 65536.0f))));
    }
  }
  for (uint32_t i = 0; i < tailLen; i++) w8(128);
  return p;
}

static void playToneWav(uint16_t freq, uint16_t ms) {
  size_t len = buildToneWav(freq, ms);
  for (size_t off = 0; off < len; off += 200) {
    uint8_t n = (uint8_t)((len - off > 200) ? 200 : (len - off));
    uartWriteBuf(0x15, wavBuf + off, n);
  }
}
static void beepDot()  { if (ENABLE_AUDIO) playToneWav(700, SPD_DOT[spdIdx]); }
static void beepDash() { if (ENABLE_AUDIO) playToneWav(700, SPD_DASH[spdIdx]); }
static void sndOk()    { if (ENABLE_AUDIO) { playToneWav(880, 90); playToneWav(1180, 120); } }
static void sndErr()   { if (ENABLE_AUDIO) playToneWav(300, 260); }
static void sndClick() { if (ENABLE_AUDIO) playToneWav(1000, 25); }
static void sndMode()  { if (ENABLE_AUDIO) { playToneWav(1046, 60); playToneWav(1568, 60); } }

// ---------------- 按键 ----------------
struct Btn {
  int pin; bool down = false; uint32_t t0 = 0; uint32_t last = 0;
  void begin(int p) { pin = p; pinMode(p, INPUT_PULLDOWN); }
  // 返回：0 无 1 短按 2 长按（长按在按住超过阈值时立即触发一次）
  int poll(uint32_t longMs = 250) {
    bool now = digitalRead(pin) == HIGH;
    uint32_t t = millis();
    if (now && !down) { down = true; t0 = t; }
    else if (!now && down) {
      down = false;
      if (t - t0 >= 30 && t - t0 < longMs) return 1;
      if (t - t0 >= longMs && !longFired) { longFired = false; }
      return 0;
    }
    else if (now && down && !longFired && (t - t0) >= longMs) { longFired = true; return 2; }
    if (!now) longFired = false;
    return 0;
  }
  bool isDown() { return down; }   // 是否正在按住
  bool longFired = false;
};

static Btn btnA, btnB, btnC;

// ---------------- 状态 ----------------
enum Mode { LEARN, PRACTICE, EXAM, LISTEN_LETTER, LISTEN_WORD, SYMBOL, LISTEN_MIX };   // 0学习 1练习 2考试 3听字母 4听单词 5符号 6混合听
static Mode mode = LEARN;

// 模式提示：显示模式序号 1-7
static void showModeBadge() {
  showChar('1' + (int)mode);
  delay(700);
  mtxClear();
}

static int teachIdx = 0;
static char curChar = 'E';
static char input[8]; static int inLen = 0;
static uint32_t statsTotal = 0, statsOk = 0;
static int examTotal = 0, examRight = 0;
static int examLights = 10;   // 考试进度灯：答错灭一个
static const int EXAM_LEN = 10;   // 每轮 10 题
static uint8_t errCount[36];   // 与 TEACH 顺序对应

static int teachIndex(char c) {
  const char* p = strchr(TEACH, c);
  return p ? (int)(p - TEACH) : -1;
}

// 把已输入符号画到点阵：一行一个符号，点=单点，划=整行
static void drawInput() { renderCode(input); }

static void showCheck() {
  uint8_t c[5] = {0x02, 0x00, 0x03, 0x04, 0x08};
  for (int i = 0; i < 2; i++) { mtxShow(c); delay(140); mtxClear(); delay(90); }
}
static void sndStreak() {
  if (ENABLE_AUDIO) { playToneWav(880, 70); playToneWav(1100, 70); playToneWav(1320, 150); }
}
static void showResult(bool ok) {
  if (ok) { showCheck(); }
  else { uint8_t x[5] = {0x11, 0x0A, 0x04, 0x0A, 0x11}; mtxShow(x); }
}

// 播一遍正确编码
static void playCodeGap(const char* code, int gapAfterMs) {
  for (const char* p = code; *p; p++) {
    if (*p == '.') beepDot(); else beepDash();
    delay(SPD_DOT[spdIdx]);
  }
  if (gapAfterMs > 0) delay(gapAfterMs);
}
static void playCode(const char* code) { playCodeGap(code, 0); }

// 考试结束：亮 examRight 个点表示答对几题（共 10 题）
// 考试进度：亮 examLights 个点（2 行 5 列）
static void drawExamLights() {
  uint8_t cols[5] = {0, 0, 0, 0, 0};
  for (int i = 0; i < examLights && i < 10; i++) {
    int c = i % 5, r = i / 5;             // 前 5 个在第一行，后 5 个在第二行
    cols[c] |= (1 << (4 - r));
  }
  mtxShow(cols);
}
static void showExamResult() {
  uint8_t cols[5] = {0, 0, 0, 0, 0};
  int n = examRight;
  for (int i = 0; i < n && i < 25; i++) {
    int c = i / 5, r = i % 5;
    cols[c] |= (1 << (4 - r));
  }
  for (int k = 0; k < 6; k++) {
    mtxShow(cols); delay(350);
    mtxClear(); delay(200);
  }
}
static void showWordProgress() {
  uint8_t cols[5] = {0, 0, 0, 0, 0};
  for (int i = 0; i < wordIdx && i < 5; i++) cols[i] = 0x10;
  mtxShow(cols);
}
static void showWordResult() {
  uint8_t cols[5] = {0, 0, 0, 0, 0};
  for (int i = 0; i < wordOk && i < 5; i++) cols[i] = 0x10;
  for (int k = 0; k < 5; k++) { mtxShow(cols); delay(300); mtxClear(); delay(160); }
}

static void nextQuestion() {
  inLen = 0;
  wordIdx = 0; wordLen = 0; wordOk = 0;

  if (mode == LEARN) {
    curChar = TEACH[teachIdx % (sizeof(TEACH) - 1)];
  } else if (mode == SYMBOL) {
    curChar = SYMS[random(SYM_COUNT)].ch;
  } else if (mode == LISTEN_MIX) {
    int r = random(41);
    curChar = (r < 36) ? TEACH[r] : SYMS[r - 36].ch;
  } else {
    // 加权随机：错误多的字符概率高
    int n = sizeof(TEACH) - 1;
    int totalW = 0;
    for (int i = 0; i < n; i++) totalW += 1 + (i < 36 ? errCount[i] : 0);
    int pick = random(totalW), acc = 0;
    for (int i = 0; i < n; i++) {
      acc += 1 + (i < 36 ? errCount[i] : 0);
      if (pick < acc) { curChar = TEACH[i]; teachIdx = i; break; }
    }
  }

  if (mode == LISTEN_LETTER || mode == LISTEN_MIX) {
    // 只听单字符，不显示答案
    mtxClear();
    playCodeGap(codeOf(curChar), 0);
  } else if (mode == LISTEN_WORD) {
    // 听随机单词（3 个字符），字符间隔 3 单位
    wordLen = 3;
    for (int i = 0; i < wordLen; i++) wseq[i] = TEACH[random(sizeof(TEACH) - 1)];
    mtxClear();
    for (int i = 0; i < wordLen; i++) playCodeGap(codeOf(wseq[i]), SPD_DOT[spdIdx] * 3);
  } else {
    // 先提示类别：字母闪一下上点，数字闪两下下点；符号不提示
    {
      bool isLetter = (curChar >= 'A' && curChar <= 'Z');
      bool isDigit = (curChar >= '0' && curChar <= '9');
      if (isLetter || isDigit) {
        uint8_t tip[5] = {0, 0, 0, 0, 0};
        tip[2] = isDigit ? 0x01 : 0x10;
        int times = isDigit ? 2 : 1;
        for (int i = 0; i < times; i++) {
          mtxShow(tip); delay(450); mtxClear(); delay(250);
        }
      }
    }

    showChar(curChar);          // 1) 先显示字符
    if (mode == LEARN || mode == SYMBOL) {
      delay(1000);
      playCode(codeOf(curChar)); // 先听一遍正确节奏
      delay(250);
      showCode(codeOf(curChar)); // 再看编码形状
      delay(900);
      mtxClear();
      delay(250);
    } else {
      delay(900);                // 练习/考试只看字符
    }
  }
}

static void submit() {
  if (mode == LISTEN_WORD) {
    const char* want = codeOf(wseq[wordIdx]);
    char answered = wseq[wordIdx];
    bool ok = (strncmp(input, want, inLen) == 0) && (inLen == (int)strlen(want));
    statsTotal++; if (ok) { statsOk++; wordOk++; streak++; } else { streak = 0; int idx = teachIndex(answered); if (idx >= 0 && idx < 36) errCount[idx]++; }
    showResult(ok);
    if (ok) { sndOk(); delay(300); if (streak > 0 && streak % 5 == 0) { sndStreak(); showCheck(); delay(300); } }
    else { sndErr(); delay(300); }
    showChar(answered); delay(800); showCode(want); delay(1400); mtxClear();
    prefs.putUInt("total", statsTotal); prefs.putUInt("ok", statsOk); prefs.putBytes("err", errCount, sizeof(errCount));
    wordIdx++; inLen = 0;
    if (wordIdx >= wordLen) {
      showWordResult();
      nextQuestion();
    } else {
      showWordProgress(); delay(300); mtxClear();
    }
    return;
  }

  if (mode == LISTEN_LETTER || mode == LISTEN_MIX) {
    const char* want = codeOf(curChar);
    bool ok = (strncmp(input, want, inLen) == 0) && (inLen == (int)strlen(want));
    statsTotal++; if (ok) { statsOk++; streak++; } else { streak = 0; int idx = teachIndex(curChar); if (idx >= 0 && idx < 36) errCount[idx]++; }
    showResult(ok);
    if (ok) { sndOk(); delay(300); if (streak > 0 && streak % 5 == 0) { sndStreak(); showCheck(); delay(300); } }
    else { sndErr(); delay(300); }
    showChar(curChar); delay(800); showCode(want); delay(1400); mtxClear();
    prefs.putUInt("total", statsTotal); prefs.putUInt("ok", statsOk); prefs.putBytes("err", errCount, sizeof(errCount));
    nextQuestion();
    return;
  }

  const char* want = codeOf(curChar);
  bool ok = (strncmp(input, want, inLen) == 0) && (inLen == (int)strlen(want));
  statsTotal++;
  if (ok) statsOk++;
  if (mode == EXAM) {
    examTotal++;
    if (ok) examRight++;
    else if (examLights > 0) examLights--;
    drawExamLights();
    delay(700);
  }
  else { int idx = teachIndex(curChar); if (idx >= 0 && idx < 36) errCount[idx]++; }
  if (ok) streak++; else streak = 0;
  showResult(ok);
  if (ok) {
    sndOk(); delay(400);
    if (streak > 0 && streak % 5 == 0) { sndStreak(); showCheck(); delay(300); }
    teachIdx++;
  }
  else {
    sndErr();
    delay(400);
    if (mode != EXAM) {        // 考试模式不给答案
      showCode(want);
      delay(1100);
      mtxClear();
      drawInput();
    } else {
      delay(1200);
      mtxClear();
    }
  }
  prefs.putUInt("total", statsTotal);
  prefs.putUInt("ok", statsOk);
  prefs.putBytes("err", errCount, sizeof(errCount));

  if (mode == EXAM && examTotal >= EXAM_LEN) {
    showExamResult();
    examTotal = 0; examRight = 0; examLights = 10;
  }
  nextQuestion();
}

// ---------------- 初始化 ----------------
static void morseSetup() {
  Serial.begin(115200);
  co.begin(460800, SERIAL_8N1, 9, 8);   // RX=9 TX=8
  delay(100);

  if (!wavBuf) wavBuf = (uint8_t*)malloc(WAV_BUF_SIZE);   // 摩斯音频缓冲按需分配

  btnA.begin(PIN_A); btnB.begin(PIN_B); btnC.begin(PIN_C);

  prefs.begin("morse", false);
  statsTotal = prefs.getUInt("total", 0);
  statsOk = prefs.getUInt("ok", 0);
  prefs.getBytes("err", errCount, sizeof(errCount));
  coVol = prefs.getUChar("vol", 6); if (coVol > 6) coVol = 6;
  spdIdx = prefs.getUChar("spd", 0); if (spdIdx > 3) spdIdx = 3;

  mtxClear();
  randomSeed(esp_random());

  // 音频初始化：音量 + 播放启动，然后放 1 秒测试音
  volSend(coVol);
  {
    uint8_t s[5] = {0x90, CMD_CTL, 0x01, 0x00, 0};
    s[4] = cksum(s, 4);
    sendWait(s, 5);
  }

  nextQuestion();
}

static void morseLoop() {
  int a = btnA.poll(250);      // 短=点，长=划
  int b = btnB.poll(700);      // 短=删除，长=跳过
  int c = btnC.poll(900);      // 短=提交，长=切模式

  if (a == 1) { if (inLen < 7) { input[inLen++] = '.'; input[inLen] = 0; drawInput(); beepDot(); } }
  else if (a == 2) { if (inLen < 7) { input[inLen++] = '-'; input[inLen] = 0; drawInput(); beepDash(); } }

  if (b == 1) { if (inLen > 0) { inLen--; input[inLen] = 0; drawInput(); sndClick(); } }
  else if (b == 2) {
    if (inLen > 0) { inLen = 0; teachIdx++; nextQuestion(); }
    else {
      spdIdx = (spdIdx + 1) % 4;
      prefs.putUChar("spd", spdIdx);
      showChar('1' + spdIdx);   // 1=最快 4=最慢
      beepDot();
      delay(500);
      showChar(curChar);
    }
  }

  if (c == 1) {
    if (inLen > 0) { submit(); }
    else {
      coVol = (coVol + 1) % 7;
      prefs.putUChar("vol", coVol);
      volSend(coVol);
      sndClick();
      showChar('0' + coVol);
      delay(600);
      showChar(curChar);
    }
  }
  else if (c == 2) {
    mode = (Mode)((mode + 1) % 7);
    inLen = 0; teachIdx = 0;
    if (mode == EXAM) { examTotal = 0; examRight = 0; examLights = 10; drawExamLights(); delay(900); }
    showModeBadge();
    sndMode();
    nextQuestion();
  }
}


// ==================== 翻页器（BLE HID 键盘） ====================
#define KC_PGUP  0x4B
#define KC_PGDN  0x4E
#define KC_HOME  0x4A
#define KC_END   0x4D
#define KC_UP    0x52
#define KC_DOWN  0x51
#define KC_SPACE 0x2C
#define KC_ENTER 0x28
#define KC_ESC   0x29

#define MEDIA_VOL_UP   0xE9
#define MEDIA_VOL_DOWN 0xEA
#define MEDIA_PLAY     0xCD
#define MEDIA_NEXT     0xB5
#define MEDIA_PREV     0xB6
#define MEDIA_STOP     0xB7

static const uint8_t REPORT_MAP[] = {
  0x05,0x01,0x09,0x06,0xA1,0x01,0x85,0x01,
  0x05,0x07,0x19,0xE0,0x29,0xE7,0x15,0x00,0x25,0x01,0x75,0x01,0x95,0x08,0x81,0x02,
  0x95,0x01,0x75,0x08,0x81,0x01,
  0x95,0x06,0x75,0x08,0x15,0x00,0x25,0x65,0x05,0x07,0x19,0x00,0x29,0x65,0x81,0x00,
  0xC0,
  0x05,0x0C,0x09,0x01,0xA1,0x01,0x85,0x02,
  0x15,0x00,0x26,0xFF,0x03,0x19,0x00,0x2A,0xFF,0x03,0x75,0x10,0x95,0x01,0x81,0x00,
  0xC0,
};

static BLECharacteristic* kbdReport = nullptr;
static BLECharacteristic* mediaReport = nullptr;
static bool bleConnected = false;
static int pagerProf = 0;   // 0文档 1音量 2方向 3音乐 4播放 5体感 6自定义
static bool fbOn = true;    // 按键反馈灯开关
static SC7A20 accel;        // 加速度计（摇晃翻页）
static bool shakeSwap = false;   // 摇晃方向对调（长按 B 切换）

class PagerCallbacks : public BLEServerCallbacks {
  void onConnect(BLEServer* s) { bleConnected = true; }
  void onDisconnect(BLEServer* s) { bleConnected = false; BLEDevice::getAdvertising()->start(); }
};

// 获取某键在当前档位对应的动作（isMedia=媒体键，code=键码）
static void getAction(int btn, bool& isMedia, uint16_t& code) {
  if (pagerProf == 0) {              // 1 文档
    if (btn == 0)      { isMedia = false; code = KC_PGUP; }
    else if (btn == 1) { isMedia = false; code = KC_PGDN; }
    else               { isMedia = false; code = KC_HOME; }
  } else if (pagerProf == 1) {       // 2 音量
    if (btn == 0)      { isMedia = true;  code = MEDIA_VOL_UP; }
    else if (btn == 1) { isMedia = true;  code = MEDIA_VOL_DOWN; }
    else               { isMedia = true;  code = MEDIA_PLAY; }
  } else if (pagerProf == 2) {       // 3 方向
    if (btn == 0)      { isMedia = false; code = KC_UP; }
    else if (btn == 1) { isMedia = false; code = KC_DOWN; }
    else               { isMedia = false; code = KC_SPACE; }
  } else if (pagerProf == 3) {       // 4 音乐
    if (btn == 0)      { isMedia = true;  code = MEDIA_PREV; }
    else if (btn == 1) { isMedia = true;  code = MEDIA_NEXT; }
    else               { isMedia = true;  code = MEDIA_PLAY; }
  } else if (pagerProf == 4) {       // 5 播放
    if (btn == 0)      { isMedia = true;  code = MEDIA_PLAY; }
    else if (btn == 1) { isMedia = true;  code = MEDIA_STOP; }
    else               { isMedia = true;  code = MEDIA_NEXT; }
  } else if (pagerProf == 5) {       // 6 体感（摇晃整屏翻页）
    if (btn == 0)      { isMedia = false; code = KC_PGUP; }
    else if (btn == 1) { isMedia = false; code = KC_PGDN; }
    else               { isMedia = false; code = KC_SPACE; }
  } else {                           // 7 自定义
    if (btn == 0)      { isMedia = false; code = KC_ENTER; }
    else if (btn == 1) { isMedia = false; code = KC_SPACE; }
    else               { isMedia = false; code = KC_ESC; }
  }
}

static void keyDown(uint8_t c) { uint8_t r[8] = {0,0,c,0,0,0,0,0}; if (bleConnected && kbdReport) { kbdReport->setValue(r,8); kbdReport->notify(); } }
static void keyUp() { uint8_t r[8] = {0,0,0,0,0,0,0,0}; if (bleConnected && kbdReport) { kbdReport->setValue(r,8); kbdReport->notify(); } }
static void mediaDown(uint16_t u) { uint8_t r[2] = {(uint8_t)(u&0xFF),(uint8_t)(u>>8)}; if (bleConnected && mediaReport) { mediaReport->setValue(r,2); mediaReport->notify(); } }
static void mediaUp() { uint8_t r[2] = {0,0}; if (bleConnected && mediaReport) { mediaReport->setValue(r,2); mediaReport->notify(); } }

static void tapAction(bool isMedia, uint16_t code) {   // 点按：按下→松开
  if (isMedia) { mediaDown(code); delay(30); mediaUp(); }
  else { keyDown(code); delay(30); keyUp(); }
}

static int heldBtn = -1;      // 当前被按住的键：-1 无 / 0 A / 1 B / 2 C
static bool heldIsMedia = false;
static void holdAction(bool isMedia, uint16_t code) { if (isMedia) mediaDown(code); else keyDown(code); }  // 只按下，不松开
static void releaseHeld() { if (heldBtn >= 0) { if (heldIsMedia) mediaUp(); else keyUp(); } heldBtn = -1; }

static void tapBtn(int btn) { bool m; uint16_t c; getAction(btn, m, c); tapAction(m, c); doFeedback(btn); }
static void holdBtn(int btn) { bool m; uint16_t c; getAction(btn, m, c); heldBtn = btn; heldIsMedia = m; holdAction(m, c); }

static void pagerSetup() {
  BLEDevice::init("AlphaPiPager");
  BLEDevice::setEncryptionLevel(ESP_BLE_SEC_ENCRYPT);
  BLEServer* server = BLEDevice::createServer();
  server->setCallbacks(new PagerCallbacks());

  // 配置绑定：安全连接 + Just Works，Windows 配对时需要
  BLESecurity* sec = new BLESecurity();
  sec->setAuthenticationMode(ESP_LE_AUTH_REQ_SC_BOND);
  sec->setCapability(ESP_IO_CAP_NONE);
  sec->setInitEncryptionKey(ESP_BLE_ENC_KEY_MASK | ESP_BLE_ID_KEY_MASK);

  BLEHIDDevice* hid = new BLEHIDDevice(server);
  hid->reportMap((uint8_t*)REPORT_MAP, sizeof(REPORT_MAP));
  hid->hidInfo(0x00, 0x03);
  hid->pnp(0x02, 0xe502, 0xa111, 0x0210);

  kbdReport = hid->inputReport(1);     // 键盘报告
  mediaReport = hid->inputReport(2);   // 媒体/音量报告
  hid->startServices();

  BLEAdvertising* adv = BLEDevice::getAdvertising();
  adv->setAppearance(0x03C1);
  adv->addServiceUUID(hid->hidService()->getUUID());
  adv->addServiceUUID(hid->batteryService()->getUUID());
  adv->setScanResponse(true);
  adv->start();
  Serial.println("BLE 翻页器广播中: AlphaPiPager");

  // 加速度计（摇晃翻页）
  if (accel.begin()) {
    Serial.println("[ACC] SC7A20 初始化成功，摇晃翻页已启用");
  } else {
    Serial.println("[ACC] SC7A20 初始化失败（无加速度计），摇晃翻页禁用");
  }
}

static void showPattern(const uint8_t rows[5]) {
  uint8_t cols[5] = {0, 0, 0, 0, 0};
  for (int x = 0; x < 5; x++) {
    uint8_t v = 0;
    for (int y = 0; y < 5; y++) if ((rows[y] >> (4 - x)) & 1) v |= (1 << (4 - y));
    cols[x] = v;
  }
  mtxShow(cols);
}
static void showArrowUp()   { static const uint8_t r[5] = {0x04,0x0E,0x1F,0x04,0x04}; showPattern(r); }
static void showArrowDown() { static const uint8_t r[5] = {0x04,0x04,0x1F,0x0E,0x04}; showPattern(r); }

static void doFeedback(int btn) {
  if (!fbOn) return;
  if (btn == 0) showArrowUp();
  else if (btn == 1) showArrowDown();
  else showCheck();
  delay(220);
  mtxClear();
}

static bool comboActive = false;   // A+B 组合键进行中

static void pagerLoop() {
  int a = btnA.poll(600);
  int b = btnB.poll(600);
  int c = btnC.poll(900);

  bool aDown = btnA.isDown();
  bool bDown = btnB.isDown();

  // A+B 同时按 = 开关反馈灯
  if (aDown && bDown) {
    if (!comboActive) {
      comboActive = true;
      fbOn = !fbOn;
      if (fbOn) { showArrowUp(); delay(150); showArrowDown(); delay(150); }
      mtxClear();
    }
  }
  if (comboActive) {
    a = 0; b = 0;                                   // 组合期间抑制 A/B 单键
    if (!aDown && !bDown) comboActive = false;      // 都松开才结束
  }

  // A：短按点按，长按按住不放
  if (a == 1) tapBtn(0);
  else if (a == 2) { holdBtn(0); if (fbOn) showArrowUp(); }

  // B：短按点按，长按按住不放
  if (b == 1) tapBtn(1);
  else if (b == 2) {
    if (pagerProf == 5) {                       // 体感模式：长按 B = 对调摇晃方向
      shakeSwap = !shakeSwap;
      if (fbOn) { if (shakeSwap) showArrowUp(); else showArrowDown(); delay(300); mtxClear(); }
    } else { holdBtn(1); if (fbOn) showArrowDown(); }
  }

  // C：短按点按，长按切档
  if (c == 1) tapBtn(2);
  else if (c == 2) { pagerProf = (pagerProf + 1) % 7; showChar('1' + pagerProf); delay(500); mtxClear(); }

  // 体感模式：摇晃翻一页，方向由 shakeSwap 决定（长按 B 对调）
  if (pagerProf == 5 && accel.checkShakeEvent()) {
    if (shakeSwap) tapBtn(0); else tapBtn(1);
  }

  // 按住中的键松开则停止
  if (heldBtn >= 0) {
    bool down = (heldBtn == 0) ? btnA.isDown() : (heldBtn == 1) ? btnB.isDown() : btnC.isDown();
    if (!down) { releaseHeld(); if (fbOn) mtxClear(); }
  }
  delay(5);
}

// ==================== 倒计时闹钟 ====================
// 复用现成硬件：A=GPIO10 B=GPIO1 C=GPIO3，5x5 点阵，协控蜂鸣器
// 点阵布局（V0.1.7 最终版）：
//   上2行(y=0,1)=分钟区：左4点每点5分 / 中2点(列2)不亮 / 右4点每点1分，范围 1-24 分
//   下3行=秒区直读：第一行(y=2)5点每点10秒(0-50)；下两行(y=3,4)共10点每点1秒(0-9)，可显 59 秒
// 交互：设置态 B按 +1分 / A按 -1分 / C短按 开始 / C长按 退出回开机菜单
//       倒计时 C短 暂停·继续 / C长 退出；到点响"叮叮咚"x2轮=6声自动结束
//       报警期间其它音压低、报警声放大，播完自动恢复原音量
// ★V0.1.8：倒计时中长按C退出 → 剩余时间转后台，重启进收音机/翻页器后继续计时；
//          到点只响铃不闪点阵，报警时暂停收音机音频、响完恢复原音量与播放。
static uint8_t  tMin = 5;                 // 设定分钟 1-24
static uint32_t tDeadline = 0;            // 截止时刻(millis)
static uint32_t tRemain = 0;              // 暂停时剩余毫秒
static enum { TS_SET, TS_RUN, TS_PAUSE, TS_ALARM } tState = TS_SET;
static uint32_t tDrawT0 = 0;              // 显示刷新节流

// 报警时序：叮叮咚 x 2 轮 = 6 声，自动结束
static uint8_t  tAlarmBeat = 0;           // 0..5 音序，>=6 表示播完
static uint32_t tAlarmT0 = 0;             // 本声起始时刻
static uint32_t tAlarmGap = 0;            // 到下一声的间隔
static uint8_t  tVolBackup = 6;           // 进报警前的用户音量

static void timerPixel(uint8_t cols[5], int x, int y) {
  if (x >= 0 && x < 5 && y >= 0 && y < 5) cols[x] |= (1 << (4 - y));
}

// 分钟区：上2行。左4点(列0/1)每点5分，中2点(列2)不亮，右4点(列3/4)每点1分
static void timerDrawMinutes(uint8_t cols[5], int m) {
  if (m > 24) m = 24;
  if (m < 0)  m = 0;
  int n5 = m / 5;         // 0..4  → 最多 20 分
  int n1 = m % 5;         // 0..4  → 最多 4 分
  const int P5[4][2] = {{0,0},{1,0},{0,1},{1,1}};   // 左4点，每点5分
  const int P1[4][2] = {{3,0},{4,0},{3,1},{4,1}};   // 右4点，每点1分
  for (int i = 0; i < n5; i++) timerPixel(cols, P5[i][0], P5[i][1]);
  for (int i = 0; i < n1; i++) timerPixel(cols, P1[i][0], P1[i][1]);
}

// 秒区直读：第一行(y=2)5点每点10秒；下两行(y=3,4)共10点每点1秒
static void timerDrawSeconds(uint8_t cols[5], int ss) {
  if (ss < 0)  ss = 0;
  if (ss > 59) ss = 59;
  int n10 = ss / 10;      // 0..5  十秒点
  int n1  = ss % 10;      // 0..9  一秒点
  for (int i = 0; i < n10; i++) timerPixel(cols, i, 2);   // 第一行从左到右
  for (int i = 0; i < n1;  i++) {                         // 下两行：先 y=3 再 y=4
    if (i < 5) timerPixel(cols, i,     3);
    else       timerPixel(cols, i - 5, 4);
  }
}

static void timerDrawFace(int mm, int ss) {
  uint8_t cols[5] = {0,0,0,0,0};
  timerDrawMinutes(cols, mm);
  timerDrawSeconds(cols, ss);
  mtxShow(cols);
}

static void timerDraw() {
  uint32_t now = millis();
  if (now - tDrawT0 < 100) return;         // ~10Hz
  tDrawT0 = now;

  if (tState == TS_ALARM) {                // 报警：全屏闪烁
    if ((now / 180) % 2 == 0) mtxAll(0x1F); else mtxClear();
    return;
  }
  int mm, ss;
  if (tState == TS_SET) {
    mm = tMin; ss = 0;
  } else {
    uint32_t rem = (tState == TS_RUN)
        ? (tDeadline > now ? (tDeadline - now) / 1000 : 0)
        : (uint32_t)(tRemain / 1000);
    mm = (int)(rem / 60);
    ss = (int)(rem % 60);
  }
  if (tState == TS_PAUSE && (now / 700) % 2 == 0) { mtxClear(); return; }  // 暂停闪烁
  timerDrawFace(mm, ss);
}

static void timerSetup() {
  Serial.println("[TIMER] 倒计时闹钟 V0.1.8-Timer 启动");
  if (!wavBuf) wavBuf = (uint8_t*)malloc(WAV_BUF_SIZE);
  prefs.begin("timer", false);
  tMin = prefs.getUChar("min", 5);
  if (tMin < 1)  tMin = 1;
  if (tMin > 24) tMin = 24;
  coVol = prefs.getUChar("vol", 6); if (coVol > 6) coVol = 6;
  volSend(coVol);
  { uint8_t s[5] = {0x90, CMD_CTL, 0x01, 0x00, 0}; s[4] = cksum(s, 4); sendWait(s, 5); }
  tState = TS_SET;
  mtxClear();
  sndOk();
}

static void timerStart() {
  tDeadline = millis() + (uint32_t)tMin * 60000UL;
  tState = TS_RUN;
  prefs.putUChar("min", tMin);
  sndOk();
  Serial.printf("[TIMER] 开始倒计时 %d 分钟\n", tMin);
}

// 长按C：退出闹钟界面，回开机菜单。V0.1.8：若正在倒计时，剩余时间转入后台计时（重启后续上）
static void timerExit() {
  if (tState == TS_ALARM) volSend(tVolBackup);  // 若在报警中先恢复音量
  // V0.1.8：运行/暂停中的倒计时 → 把剩余【毫秒】存 NVS，重启进收音机/翻页器后继续在后台计时。
  // 单位必须与 bgPersist()/bgRestore() 统一为毫秒，否则恢复时会被当成毫秒而提前 1000 倍触发。
  uint32_t remMs = 0;
  if (tState == TS_RUN) {
    remMs = (tDeadline > millis()) ? (tDeadline - millis()) : 0;
  } else if (tState == TS_PAUSE) {
    remMs = tRemain;
  }
  {
    Preferences p; p.begin("bgtimer", false);
    p.putUChar("run", remMs ? 1 : 0);
    p.putUInt("remain", remMs);           // 存毫秒（与 bgPersist 一致）
    p.end();
    if (remMs) Serial.printf("[TIMER] 长按C退出：后台继续计时 %lu 秒\n", (unsigned long)((remMs + 500) / 1000));
  }
  Serial.println("[TIMER] 长按C 退出闹钟 → 回开机菜单");
  mtxClear();
  delay(200);
  ESP.restart();                                // 重启走 setup() → bootMenu()
}

// 到点：叮叮咚 x 2 轮，共 6 声，自动结束
static void timerAlarmStart() {
  tState = TS_ALARM;
  tAlarmBeat = 0;
  tAlarmT0 = millis();
  tAlarmGap = 0;
  tVolBackup = coVol;
  volSend(2);                        // 报警期间其他声音压低
  mtxAll(0x1F);
  Serial.println("[TIMER] 时间到! 开始报警(叮叮咚x2)");
}

static void timerAlarmFinish() {
  volSend(tVolBackup);               // 报警结束恢复原音量
  tAlarmBeat = 0;
  tState = TS_SET;
  mtxClear();
  Serial.println("[TIMER] 报警结束, 音量恢复");
}

static void timerLoop() {
  int a = btnA.poll(650);
  int b = btnB.poll(650);
  int c = btnC.poll(1200);

  // C 长按：任何状态下退出闹钟回开机菜单（最高优先级）
  if (c == 2) { timerExit(); return; }

  if (tState == TS_ALARM) {
    if (a || b || c == 1) {                      // 短按任意键提前止铃
      timerAlarmFinish(); sndClick();
      Serial.println("[TIMER] 按键提前止铃");
    } else if (millis() - tAlarmT0 >= tAlarmGap) {
      if (tAlarmBeat >= 6) {
        timerAlarmFinish();                      // 6 声播完自动结束
      } else {
        int idx = tAlarmBeat % 3;
        uint16_t freq = (idx < 2) ? 880 : 660;   // 叮 叮 咚
        uint16_t ms   = (idx < 2) ? 120 : 220;
        volSend(6);                              // 报警声放大
        playToneWav(freq, ms);
        volSend(2);                              // 回到低基准
        tAlarmBeat++;
        tAlarmT0 = millis();
        tAlarmGap = (idx == 2) ? 280 : 90;       // 咚之后/两轮之间停久一点
        Serial.printf("[TIMER] 报警第 %d/6 声\n", tAlarmBeat);
      }
    }
  } else if (tState == TS_SET) {
    if (a)      { tMin = tMin <= 1  ? 1  : tMin - 1; sndClick(); }  // A 减 1 分
    if (b)      { tMin = tMin >= 24 ? 24 : tMin + 1; sndClick(); }  // B 加 1 分
    if (c == 1) timerStart();                                     // C 短按开始
  } else if (tState == TS_RUN) {
    if (millis() >= tDeadline) {
      timerAlarmStart();
    } else if (c == 1) {                     // C 短按暂停
      tRemain = (tDeadline > millis()) ? (tDeadline - millis()) : 0;
      tState = TS_PAUSE; sndClick();
      Serial.println("[TIMER] 暂停");
    }
  } else if (tState == TS_PAUSE) {
    if (c == 1) {                            // C 短按继续
      tDeadline = millis() + tRemain;
      tState = TS_RUN; sndOk();
      Serial.println("[TIMER] 继续");
    }
  }

  timerDraw();
  delay(80);
}

// ==================== 开机菜单 ====================
static int bootMenu() {
  const char labels[3] = {'T', 'R', 'P'};
  const int pins[3] = {PIN_A, PIN_B, PIN_C};
  bool was[3] = {false, false, false};
  int idx = 0;
  uint32_t t0 = millis();
  showChar(labels[0]);
  while (true) {
    if (millis() - t0 > 900) { t0 = millis(); idx = (idx + 1) % 3; showChar(labels[idx]); }
    // 直接检测按下上升沿，短按长按都算，选中后显示确认字母 1 秒
    for (int i = 0; i < 3; i++) {
      bool now = digitalRead(pins[i]) == HIGH;
      if (now && !was[i]) {
        was[i] = true;
        showCheck();           // 确认画面：对勾
        delay(400);
        mtxClear();
        return i;
      }
      was[i] = now;
    }
    delay(10);
  }
}

// ==================== 收音机 ====================
/*
  AlphaPi_Stem_Radio — AlphaPi STEM 网络收音机（独立固件，不依赖小智服务器）
  ============================================================================

  参照 One S 第三方固件 ~/xiaozhi-esp32 main/radio/internet_radio.cc 的成熟做法：
    HTTP 拉 MP3 流（内置 47 个实测电台）→ MP3 解码 → 重采样 24kHz 单声道
    → 44B WAV 头（无限流哨兵）+ 160B PCM 帧 + [0x91 0x15 status] credit 流控
    → 协控 N32 播放。

  电台列表：兼容 R1 小智项目 MediaServer 的 radios.json 格式：
    { "radios": [ {"name":"...", "url":"http://..."}, ... ] }
  通过设备 Web 页上传/粘贴保存（NVS 分块存储，同 One 的 stj_n/stj_cN 方案），
  无配置或解析失败时回退内置列表。

  按键（板上外部下拉，按下=高电平；★V0.4.0 起改用内部下拉 + 上电屏蔽 700ms）：
    开机按住 A = 进热点配置模式（AP：AlphaPi-Radio-xxxx，浏览器开 192.168.4.1）
    C 单击 = 切换「换台 / 音量」模式    C 长按 0.8s = 退出回开机菜单
    换台模式：A 单击上一台 / B 单击下一台；A/B 长按 0.6s 起连发（每 500ms 一台）
    音量模式：A 音量-1 / B 音量+1（0~6）；长按同样连发
  点阵（5×5 = 25 个位置 = 最多 25 个生效台，从左到右、从上到下）：
    菱形 = 联网等待 ｜ 方框 = 连接成功（0.8s 后熄）
    换台灯 = 缓冲中闪、开播后常亮 3 秒再熄（平时空屏）
    双竖条 = 暂停 ｜ 大 X = 断流 ｜ 音量模式：中央显示 0~6 档数字

  串口命令：l=列表 n/p=换台 空格=暂停 o=切模式 +/-=音量 r=重载列表 b=预滚 i=信息

  ★V0.1.5：音频链路 = V0.0.8 原样（8bit@24k、四阶抗混叠、四舍五入、预滚 1000ms 默认），
    只把 DL_HI 这个常量做成运行时可切（1000ms ↔ 800ms），用于现场 A/B 对比
    「V0.0.8 的 1000ms」与「V0.1.1 的 800ms」。两者 PCM 字节流完全一致，差别只有抗抖动余量。
  Web 页：http://alphapi-radio.local/ 或设备 IP

  硬件：ESP32-C3，协控 UART RX=9 TX=8 @460929，点阵 [0x90 08 05 ...]
  协议细节与 AlphaPi_Xiaozhi 同源（rSendWait/WAV 头/流控泵照抄已验证实现）。
*/


// ★版本号规则：正式版 V1.x.y ｜ 内测版 V0.x.y（前缀区分，一眼看出是不是公开发布版）
#define SR_FW_VERSION "V1.0.1"
#define SR_FW_CHANNEL "正式版"
#define SR_PROJECT_URL "https://github.com/shj4588/AlphaPi_STEM-Radio"

// 电台条目（放在最前：Arduino 预处理器把函数原型插到文件头，签名里的类型必须先定义）
// ★V0.4.0 `on` = 池成员是否启用。点阵只有 25 个点（5×5），所以**生效台上限 25**；
//   池里可以放任意多个（NVS 上限 ≈15KB），由 Web 页勾选哪 25 个生效。
struct Station {
  String name;
  String url;
  bool on = true;
};
static const size_t MAX_ACTIVE = 25;   // 点阵 5×5 = 25 个位置，从左到右、从上到下

// ================== 硬件 ==================
static const int BTN_C_PIN = 3;   // C 键：暂停/继续（深睡唤醒也用它）
static const int BTN_A_PIN = 10;  // A 键：上一台；长按 2s 配网门户
static const int BTN_B_PIN = 1;   // B 键：下一台

// ================== 协控 UART 底层（与 AlphaPi_Xiaozhi 同源） ==================
static HardwareSerial coUart(1);
static const uint8_t R_CMD_CTL = 0x10;    // 播放启动=0x00
static const uint8_t R_CMD_PLAY = 0x15;   // 播放数据帧
static const uint8_t R_CMD_VOLUME = 0x14; // 音量（payload 1~6）
static const uint32_t RESP_TIMEOUT = 100;
static const uint8_t MAX_RETRIES = 3;
static const size_t R_PLAY_CHUNK = 160;   // 协控 RX 一次吸收 128~192B，160 一帧一确认

static const uint8_t R_MTX_ADDR = 8;

static int rSendWait(const uint8_t* frame, uint8_t len) {
  static uint8_t resp[3];
  for (int attempt = 0; attempt <= MAX_RETRIES; attempt++) {
    coUart.write(frame, len);
    uint8_t got = 0;
    uint32_t t0 = millis();
    while (got < 3 && millis() - t0 < RESP_TIMEOUT) {
      while (coUart.available() && got < 3) {
        uint8_t b = coUart.read();
        if (got == 0 && b != 0x91) continue;
        if (got == 1 && b != frame[1]) { got = (b == 0x91) ? 1 : 0; continue; }
        resp[got++] = b;
      }
    }
    if (got >= 3) return resp[2];
    uint8_t z = 0;
    coUart.write(&z, 1);
    delay(150);
  }
  return -1;
}

// ★协控播放固定 8bit / 24000Hz，WAV 头里的 rate/bits 它**不读**（V0.1.x 已三次验证）：
//   ①官方 alphapi_one_audio_codec.cc 的 ConfigureOutputLocked() 把 bits 写死 0x08、
//     byteRate 直接等于 sample_rate，16bit PCM 在主机侧就被 (x+32768)>>8 压成 u8；
//   ②小智固件注释「协控按 24000 消耗」，dlRate 改 22050 会复现 2.73s 环回绕（=它永远按
//     24000 采样/秒吃字节，不看头部）；
//   ③实测发 16bit@12k：语速语调正常但底噪巨大 —— 它按 1 字节=1 样本读，低字节（量化残差，
//     接近白噪）被当成独立样本播出。位深这条彻底堵死（16bit@24k 需 48000B/s > 46080B/s）。
// ⇒ 输出格式回归固定常量（= V0.0.8 的形态，音频处理逐字节一致）。
static const uint32_t R_CO_RATE = 24000;                                   // 样本/秒
static const uint32_t R_CO_BPS = R_CO_RATE;                                  // 字节/秒（8bit 单声道）
static inline int32_t MS2B(uint32_t ms) { return (int32_t)((uint64_t)R_CO_BPS * ms / 1000); }

static uint8_t wavHdr[44];
static void buildWavHeader44() {
  const uint32_t rate = R_CO_RATE, ch = 1, bits = 8;
  const uint32_t byteRate = rate * ch * bits / 8;
  const uint16_t blockAlign = (uint16_t)(ch * bits / 8);
  size_t p = 0;
  auto put = [&](const void* src, size_t n) { memcpy(wavHdr + p, src, n); p += n; };
  auto put32 = [&](uint32_t v) { put(&v, 4); };
  auto put16 = [&](uint16_t v) { put(&v, 2); };
  put("RIFF", 4); put32(0xFFFFFFFF);
  put("WAVE", 4);
  put("fmt ", 4); put32(16);
  put16(1); put16((uint16_t)ch);
  put32(rate); put32(byteRate); put16(blockAlign); put16((uint16_t)bits);
  put("data", 4); put32(0xFFFFFFFF);
}

// ================== 点阵 ==================
static const uint8_t MTX_P_CLEAR[25] = {
    0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0};
static const uint8_t MTX_P_MUSIC[25] = {    // 音符 = 播放中
    0,0,1,1,0, 0,0,1,1,0, 0,0,1,0,0, 0,1,1,0,0, 0,1,1,0,0};
static const uint8_t MTX_P_THINK[25] = {    // 菱形 = 联网等待（只在"等 WiFi/等连接"时用）
    0,0,1,0,0, 0,1,1,1,0, 1,1,1,1,1, 0,1,1,1,0, 0,0,1,0,0};
static const uint8_t MTX_P_BOX[25] = {      // 方框 = 连接成功（亮 0.8s 后熄灭）
    1,1,1,1,1, 1,0,0,0,1, 1,0,0,0,1, 1,0,0,0,1, 1,1,1,1,1};
static const uint8_t MTX_P_PAUSE[25] = {    // 双竖条 = 暂停
    0,0,0,0,0, 0,1,0,1,0, 0,1,0,1,0, 0,1,0,1,0, 0,0,0,0,0};
static const uint8_t MTX_P_X[25] = {        // 大 X = 断流/无网络
    1,0,0,0,1, 0,1,0,1,0, 0,0,1,0,0, 0,1,0,1,0, 1,0,0,0,1};
static const uint8_t MTX_P_WIFI_ON[25] = {  // 配网门户已开
    0,1,1,1,0, 1,0,0,0,1, 0,1,0,1,0, 0,0,1,0,0, 0,0,0,0,0};

static void mtxBuild(const uint8_t p[25], uint8_t f[9]) {
  uint8_t cols[5] = {0, 0, 0, 0, 0};
  for (uint8_t y = 0; y < 5; y++)
    for (uint8_t x = 0; x < 5; x++)
      if (p[y * 5 + x]) cols[x] |= (1 << (4 - y));
  f[0] = 0x90; f[1] = R_MTX_ADDR; f[2] = 0x05;
  for (uint8_t i = 0; i < 5; i++) f[3 + i] = cols[i] << 3;
  uint8_t ck = 0;
  for (uint8_t i = 0; i < 8; i++) ck += f[i];
  f[8] = ck;
}
static void mtxSendFast(const uint8_t p[25]) {  // 播放中用：9 字节即走，不等应答
  uint8_t f[9];
  mtxBuild(p, f);
  coUart.write(f, 9);
}
static bool mtxSend(const uint8_t p[25]) {      // 空闲用：确认 + 重试
  uint8_t f[9];
  mtxBuild(p, f);
  for (uint8_t att = 0; att < 5; att++) {
    while (coUart.available()) coUart.read();
    coUart.write(f, 9);
    uint8_t got = 0, resp[3] = {0, 0, 0};
    uint32_t t0 = millis();
    while (got < 3 && millis() - t0 < 150) {
      while (coUart.available() && got < 3) resp[got++] = coUart.read();
    }
    if (got >= 3 && resp[2] == 0x05) { delay(400); return true; }
    delay(150);
  }
  return false;
}
static void mtxBrief(const uint8_t* pat) {
  mtxSend(pat);
  delay(1000);
  mtxSend(MTX_P_CLEAR);
}

// ---- 点阵 UI 状态（V0.4.0；声明放前面：startDlPlay 起播要用 rCoVol） ----
// 点阵只有 5×5 = 25 个点，正好当"台位地图"：从左到右、从上到下，第 n 个点 = 第 n 个台。
enum { UI_MODE_STATION = 0, UI_MODE_VOLUME = 1 };
// ★V0.4.1 点阵语义（按用户 2026-11-05 要求重排）：
//   菱形  = **联网等待**（开机没网 / 配网门户），不再用于换台
//   方框  = **连接成功**，亮 0.8s 随即熄灭
//   台位灯 = 换台/缓冲/开播**一律常亮**（不闪），开播 3 秒后熄灭（平时空屏，不干扰）
//   双竖条 = 暂停   大X = 断流
enum { MTX_ST_IDLE = 0, MTX_ST_WIFI, MTX_ST_SWITCH, MTX_ST_PLAY, MTX_ST_PAUSED, MTX_ST_ERR };
static volatile uint8_t uiMode = UI_MODE_STATION;
static volatile uint8_t rCoVol = 6;            // 0~6 硬件音量档（0 = 静音，6 = 满档）
static volatile bool volPending = false;      // 播放中：由泵在"在途 0"的 PCM 间隙插入 0x14
static volatile bool volDirty = false;        // 音量改过还没落 NVS（loop 里防抖保存）
static uint32_t volDirtyAt = 0;
static volatile uint8_t mtxSt = MTX_ST_IDLE;
static uint8_t mtxLastPat[25];
static uint32_t mtxLastAt = 0;
static uint32_t mtxAt = 0;                    // 进入 PLAY 的时刻（3 秒后熄灭）
static uint32_t mtxBoxUntil = 0;              // 方框显示截止时刻（连接成功确认）

// ================== 电台列表 ==================

// 内置列表 = One 固件 tools/probe_final_stations.py 实测通过的 47 个源（明文 http、≤260kbps MP3）
struct BuiltinStation { const char* name; const char* url; };
static const BuiltinStation kBuiltinStations[] = {
    {"国际新闻", "http://lhttp.qtfm.cn/live/20500172/64k.mp3"},
    {"上海新闻广播", "http://lhttp.qingting.fm/live/270/64k.mp3"},
    {"CNR-1 中国之声", "http://lhttp.qtfm.cn/live/15318317/64k.mp3"},
    {"广州新闻资讯广播", "http://lhttp.qingting.fm/live/4848/64k.mp3"},
    {"深圳新闻广播", "http://lhttp.qingting.fm/live/1270/64k.mp3"},
    {"北京新闻广播", "http://lhttp.qtfm.cn/live/339/64k.mp3"},
    {"广东新闻广播", "http://lhttp.qtfm.cn/live/1254/64k.mp3"},
    {"CityFM城市音乐台", "http://lhttp.qtfm.cn/live/20500153/64k.mp3"},
    {"北京音乐广播", "http://lhttp.qtfm.cn/live/332/64k.mp3"},
    {"上海经典音乐广播", "http://lhttp.qingting.fm/live/267/64k.mp3"},
    {"上海流行音乐广播 动感101", "http://lhttp-hw.qtfm.cn/live/274/64k.mp3"},
    {"上海音乐广播", "http://lhttp.qingting.fm/live/273/64k.mp3"},
    {"江苏经典流行音乐广播", "http://lhttp.qtfm.cn/live/4938/64k.mp3"},
    {"云梦音乐台", "http://lhttp.qtfm.cn/live/20500187/64k.mp3"},
    {"星空电台 STAR RADIO", "http://lhttp-hw.qtfm.cn/live/5022379/64k.mp3"},
    {"动听音乐台", "http://lhttp-hw.qtfm.cn/live/5022107/64k.mp3"},
    {"怀集音乐之声", "http://lhttp.qingting.fm/live/4804/64k.mp3"},
    {"深圳音乐广播", "http://lhttp.qtfm.cn/live/1271/64k.mp3"},
    {"Fm891线上音乐台", "http://lhttp.qtfm.cn/live/20500215/64k.mp3"},
    {"两广之声音乐台", "http://lhttp.qtfm.cn/live/20500149/64k.mp3"},
    {"广东音乐之声", "http://lhttp.qtfm.cn/live/1260/64k.mp3"},
    {"广州金曲音乐广播", "http://lhttp.qingting.fm/live/20192/64k.mp3"},
    {"500首华语经典", "http://lhttp.qtfm.cn/live/5022308/64k.mp3"},
    {"AsiaFM亚洲经典台", "http://lhttp.qingting.fm/live/5021912/64k.mp3"},
    {"AsiaFM 亚洲粤语台", "http://lhttp.qtfm.cn/live/15318569/64k.mp3"},
    {"清晨音乐台", "http://lhttp.qingting.fm/live/4915/64k.mp3"},
    {"Chinese Classica", "http://radio.chinesemusicworld.com/chinesemusic.mp3"},
    {"顺德音乐之声", "http://lhttp.qtfm.cn/live/20500150/64k.mp3"},
    {"内蒙古交通之声", "http://lhttp-hw.qtfm.cn/live/1884/64k.mp3"},
    {"CRI劲曲调频 HIT FM", "http://lhttp.qingting.fm/live/15318703/64k.mp3"},
    {"第一财经", "http://lhttp.qingting.fm/live/276/64k.mp3"},
    {"广东珠江经济台", "http://lhttp.qtfm.cn/live/1259/64k.mp3"},
    {"羊城交通电台", "http://lhttp.qtfm.cn/live/1262/64k.mp3"},
    {"广东股市广播", "http://lhttp.qtfm.cn/live/4847/64k.mp3"},
    {"吉林市经济广播", "http://lhttp.qingting.fm/live/1823/64k.mp3"},
    {"茂名交通广播", "http://lhttp.qingting.fm/live/20211574/64k.mp3"},
    {"北京文艺广播", "http://lhttp.qtfm.cn/live/333/64k.mp3"},
    {"故事广播-阿基米德故事会", "http://lhttp.qtfm.cn/live/20500182/64k.mp3"},
    {"安徽小说评书广播", "http://lhttp.qtfm.cn/live/1951/64k.mp3"},
    {"商丘综合广播", "http://lhttp-hw.qtfm.cn/live/5022443/64k.mp3"},
    {"济南故事广播", "http://lhttp.qtfm.cn/live/1672/64k.mp3"},
    {"广汉人民广播电台", "http://lhttp.qingting.fm/live/20212405/64k.mp3"},
    {"德阳综合广播", "http://lhttp-hw.qtfm.cn/live/4987/64k.mp3"},
    {"Groove Salad", "http://ice1.somafm.com/groovesalad-128-mp3"},
    {"Secret Agent", "http://ice1.somafm.com/secretagent-128-mp3"},
    {"Drone Zone", "http://ice1.somafm.com/dronezone-128-mp3"},
    {"DEF CON Radio", "http://ice1.somafm.com/defcon-128-mp3"},
    // ★V0.3.1 高码率对照源（验证"底噪有多少来自音源编码"）
    // RP 128k 与 RP 320k 是**同一节目、同一时刻、同为 44.1kHz**，唯一差别是编码码率 —— 最干净的对照。
    // 荷兰 Radio1 是 192k@48kHz 的谈话台，和中文新闻台内容类型可比（48k→24k 正好 2:1，插值零误差）。
    {"RP128 音乐台", "http://stream.radioparadise.com/mp3-128"},
    {"RP320 音乐台", "http://stream.radioparadise.com/mp3-320"},
    {"荷兰Radio1 192k", "http://icecast.omroep.nl/radio1-bb-mp3"},
    // ★用户追加：评书/故事/文艺
    {"安徽小说评书广播", "https://lhttp.qtfm.cn/live/1951/64k.mp3"},
    {"听云评书台", "https://m.tyradio.uk/typs.mp3"},
    {"衡水交通评书广播", "https://lhttp.qtfm.cn/live/5021940/64k.mp3"},
    {"故事广播·阿基米德故事会", "https://lhttp.qtfm.cn/live/20500182/64k.mp3"},
    {"济南故事广播", "https://lhttp.qtfm.cn/live/1672/64k.mp3"},
    {"哈尔滨文艺广播", "http://lhttp.qingting.fm/live/20083/64k.mp3"},
};

static std::vector<Station> stations;      // 生效列表（≤25，点阵位置 = 下标）
static std::vector<Station> poolStations;  // 全池（含未启用的），Web 页编辑的就是它
static int32_t curIdx = 0;
// ★V0.4.2 Web 上可以直接点播**未勾选**的台：poolCurIdx = 该台在池里的下标（临时点播），
//   它不占点阵位、不参与 A/B 切换；按 A/B 或勾选后换台会自动退出（poolCurIdx = -1）。
static volatile int32_t poolCurIdx = -1;

// 当前"正在播"的台：优先临时点播，其次生效列表。返回 false = 无可播对象。
static bool curStation(Station& out) {
  int32_t p = poolCurIdx;
  if (p >= 0 && p < (int32_t)poolStations.size()) { out = poolStations[p]; return true; }
  if (curIdx >= 0 && curIdx < (int32_t)stations.size()) { out = stations[curIdx]; return true; }
  return false;
}
static String curName() {
  Station st;
  return curStation(st) ? st.name : String("-");
}
static Preferences prefsRadio;  // namespace "radio"：stj_n + stj_c0..（NVS 单串 4000B 上限 → 分块）
static const size_t STJ_CHUNK = 3000;
static const int STJ_CHUNK_MAX = 5;  // ≈15KB，超出报错（47 台才 6KB，够用）

// ---- 极简 radios.json 解析：支持 {"radios":[...]} 与裸数组 [...]
//      每项取 "name"/"url"，"disabled":true 跳过，"proxy" 忽略 ----
static String jsonStrValue(const String& s, const char* key, int from, int to) {
  String pat = "\"" + String(key) + "\"";
  int k = s.indexOf(pat, from);
  if (k < 0 || k >= to) return "";
  int colon = s.indexOf(':', k + pat.length());
  if (colon < 0 || colon >= to) return "";
  int q1 = s.indexOf('"', colon + 1);
  if (q1 < 0 || q1 >= to) return "";
  int q2 = q1 + 1;
  while (q2 < to) {
    if (s[q2] == '\\' && q2 + 1 < to) { q2 += 2; continue; }
    if (s[q2] == '"') break;
    q2++;
  }
  if (q2 >= to) return "";
  String v = s.substring(q1 + 1, q2);
  v.replace("\\/", "/");
  v.replace("\\\"", "\"");
  v.replace("\\\\", "\\");
  return v;
}
static bool jsonBoolValue(const String& s, const char* key, int from, int to) {
  String pat = "\"" + String(key) + "\"";
  int k = s.indexOf(pat, from);
  if (k < 0 || k >= to) return false;
  int colon = s.indexOf(':', k + pat.length());
  if (colon < 0 || colon >= to) return false;
  return s.substring(colon + 1, min(colon + 8, to)).indexOf("true") >= 0;
}
// 三态布尔：键不存在/值不认识 → 返回 dflt（`on` 字段缺省 true，兼容旧 radios.json）
static bool jsonBoolOr(const String& s, const char* key, int from, int to, bool dflt) {
  String pat = "\"" + String(key) + "\"";
  int k = s.indexOf(pat, from);
  if (k < 0 || k >= to) return dflt;
  int colon = s.indexOf(':', k + pat.length());
  if (colon < 0 || colon >= to) return dflt;
  String v = s.substring(colon + 1, min(colon + 8, to));
  if (v.indexOf("false") >= 0) return false;
  if (v.indexOf("true") >= 0) return true;
  return dflt;
}

static size_t parseStationsJson(const String& json, std::vector<Station>& out) {
  out.clear();
  int arrStart = json.indexOf("\"radios\"");
  if (arrStart >= 0) arrStart = json.indexOf('[', arrStart);
  else arrStart = json.indexOf('[');
  if (arrStart < 0) return 0;
  int arrEnd = json.lastIndexOf(']');
  if (arrEnd <= arrStart) return 0;
  int pos = arrStart + 1;
  while (pos < arrEnd) {
    int objStart = json.indexOf('{', pos);
    if (objStart < 0 || objStart >= arrEnd) break;
    int objEnd = json.indexOf('}', objStart);
    if (objEnd < 0 || objEnd > arrEnd) break;
    String name = jsonStrValue(json, "name", objStart, objEnd);
    String url = jsonStrValue(json, "url", objStart, objEnd);
    bool dis = jsonBoolValue(json, "disabled", objStart, objEnd);
    bool on = jsonBoolOr(json, "on", objStart, objEnd, true);
    pos = objEnd + 1;
    if (!name.length() || !url.length()) continue;
    Station st;
    st.name = name;
    st.url = url;
    st.on = on && !dis;
    out.push_back(st);
  }
  return out.size();
}

static void loadBuiltinStations() {
  poolStations.clear();
  for (auto& b : kBuiltinStations) {
    Station st;
    st.name = b.name;
    st.url = b.url;
    st.on = true;
    poolStations.push_back(st);
  }
}

// 由池生成生效列表：按池顺序取前 25 个启用的（点阵位置 = 下标）
static void rebuildActive() {
  stations.clear();
  for (auto& s : poolStations) {
    if (!s.on) continue;
    if (stations.size() >= MAX_ACTIVE) break;
    stations.push_back(s);
  }
  if (stations.empty() && !poolStations.empty()) {   // 全停用兜底：至少留一个，否则无法换台
    poolStations[0].on = true;
    stations.push_back(poolStations[0]);
  }
  if (curIdx >= (int32_t)stations.size()) curIdx = 0;
  size_t onCnt = 0;
  for (auto& s : poolStations) if (s.on) onCnt++;
  if (onCnt > MAX_ACTIVE) {
    Serial.printf("[RADIO] ⚠️ 启用 %u 个 > 上限 25，只生效前 25 个（请在 Web 页取消多余的勾选）\n",
                  (unsigned)onCnt);
  }
}

static String jsonEscape(const String& s) {
  String r;
  r.reserve(s.length() + 8);
  for (size_t i = 0; i < s.length(); i++) {
    char c = s[i];
    if (c == '"' || c == '\\') { r += '\\'; r += c; }
    else if (c == '\n' || c == '\r') { r += ' '; }
    else r += c;
  }
  return r;
}

static String poolToJson() {
  String j;
  j.reserve(64 + poolStations.size() * 80);
  j = "{\"radios\":[";
  for (size_t i = 0; i < poolStations.size(); i++) {
    if (i) j += ",";
    j += "{\"name\":\"" + jsonEscape(poolStations[i].name) + "\",\"url\":\"" +
         jsonEscape(poolStations[i].url) + "\",\"on\":" + (poolStations[i].on ? "true" : "false") + "}";
  }
  j += "]}";
  return j;
}

static void loadStations() {
  prefsRadio.begin("radio", true);
  String json;
  const int n = prefsRadio.getInt("stj_n", 0);
  if (n > 0 && n <= STJ_CHUNK_MAX) {
    for (int i = 0; i < n; i++) json += prefsRadio.getString(("stj_c" + String(i)).c_str(), "");
  } else {
    json = prefsRadio.getString("stations_json", "");  // 旧单键回退（与 One 一致）
  }
  prefsRadio.end();
  std::vector<Station> parsed;
  if (json.length() && parseStationsJson(json, parsed) > 0) {
    poolStations = parsed;
    Serial.printf("[RADIO] 已加载自定义池 %u 个电台（%u B JSON）\n",
                  (unsigned)poolStations.size(), (unsigned)json.length());
  } else {
    loadBuiltinStations();
    Serial.printf("[RADIO] 使用内置列表 %u 个电台\n", (unsigned)poolStations.size());
  }
  rebuildActive();
  Serial.printf("[RADIO] 生效 %u 个（上限 %u）\n", (unsigned)stations.size(), (unsigned)MAX_ACTIVE);
}

static bool saveStationsJson(const String& json, String& err) {
  std::vector<Station> parsed;
  size_t n = parseStationsJson(json, parsed);
  if (n == 0) { err = "没有解析到任何电台（需要 {\"radios\":[{name,url}]} 或数组格式）"; return false; }
  if (json.length() > STJ_CHUNK * STJ_CHUNK_MAX) {
    err = "JSON 太大（" + String(json.length()) + " B，上限 " + String(STJ_CHUNK * STJ_CHUNK_MAX) + " B）";
    return false;
  }
  prefsRadio.begin("radio", false);
  prefsRadio.clear();  // 清旧块/旧键/旧台号
  int chunks = (json.length() + STJ_CHUNK - 1) / STJ_CHUNK;
  for (int i = 0; i < chunks; i++) {
    prefsRadio.putString(("stj_c" + String(i)).c_str(), json.substring(i * STJ_CHUNK, min((size_t)(i + 1) * STJ_CHUNK, json.length())));
  }
  prefsRadio.putInt("stj_n", chunks);
  prefsRadio.end();
  Serial.printf("[RADIO] 电台列表已保存：%u 个电台 / %d 块 / %u B\n",
                (unsigned)n, chunks, (unsigned)json.length());
  return true;
}

static void saveStationIndex() {
  prefsRadio.begin("radio", false);
  prefsRadio.putInt("station", (int)curIdx);
  prefsRadio.end();
}

// ================== 点阵 UI（V0.4.0） ==================
// 两种操作模式（长按 C 切换），点阵常驻显示当前模式的指示：
//   · 换台模式（默认）：当前台位置单点**常亮**（不闪 —— 闪的熄灭瞬间正好是换台完成的时刻，
//     会误以为这个台是空的），开播 3 秒后熄灭
//   · 音量模式：中央显示 0~6 的音量档数字，A 减 B 加
// 优先级：暂停 > 断流 X > 音量数字 > 缓冲菱形 > 台位点。
// ★限流：记忆里的实测结论是"播放中连发点阵帧会排队，导致协控 3s 不应答 PCM"，
//   所以这里只在图案**变化**时发，且最小间隔 240ms（闪烁 600ms 一次，远低于危险线）。
// 3×5 数字（0~6），居中显示在 5×5 里
static const uint8_t kDigit3x5[7][15] = {
    {1,1,1, 1,0,1, 1,0,1, 1,0,1, 1,1,1},
    {0,1,0, 1,1,0, 0,1,0, 0,1,0, 1,1,1},
    {1,1,1, 0,0,1, 1,1,1, 1,0,0, 1,1,1},
    {1,1,1, 0,0,1, 1,1,1, 0,0,1, 1,1,1},
    {1,0,1, 1,0,1, 1,1,1, 0,0,1, 0,0,1},
    {1,1,1, 1,0,0, 1,1,1, 0,0,1, 1,1,1},
    {1,1,1, 1,0,0, 1,1,1, 1,0,1, 1,1,1},
};

static void mtxBuildPattern(uint8_t p[25]) {
  memset(p, 0, 25);
  // 音量模式优先于一切：调音量时最需要看到档位数字
  if (uiMode == UI_MODE_VOLUME) {
    uint8_t v = rCoVol > 6 ? 6 : rCoVol;
    for (uint8_t y = 0; y < 5; y++)
      for (uint8_t x = 0; x < 3; x++)
        p[y * 5 + x + 1] = kDigit3x5[v][y * 3 + x];
    return;
  }
  if (mtxSt == MTX_ST_PAUSED) { memcpy(p, MTX_P_PAUSE, 25); return; }
  if (mtxSt == MTX_ST_ERR)    { memcpy(p, MTX_P_X, 25);     return; }
  if (millis() < mtxBoxUntil) { memcpy(p, MTX_P_BOX, 25);   return; }   // 连接成功：方框
  if (mtxSt == MTX_ST_WIFI)   { memcpy(p, MTX_P_THINK, 25); return; }   // 联网等待：菱形
  if (mtxSt != MTX_ST_SWITCH && mtxSt != MTX_ST_PLAY) return;           // 平时空屏
  // 台位灯：缓冲/换台/开播一律**常亮**（不闪 —— 闪的熄灭瞬间正好是换台完成时，
  // 会让人以为这个台是空的）。开播 3s 后由 loop 转 IDLE 熄灭。
  // 临时点播未勾选的台不占点阵位，用它在池里的序号当位置（超出 25 就不亮）。
  int32_t d = (poolCurIdx >= 0) ? poolCurIdx : curIdx;
  if (d >= 0 && d < (int32_t)MAX_ACTIVE) p[d] = 1;
}

static void mtxRender(bool force = false) {
  if (bgAlarm) return;                 // V0.1.8 后台报警期间：点阵保持清空，不与报警抢 UART/画面
  uint8_t p[25];
  mtxBuildPattern(p);
  if (!force && memcmp(p, mtxLastPat, 25) == 0) return;
  uint32_t now = millis();
  if (!force && now - mtxLastAt < 240) return;
  memcpy(mtxLastPat, p, 25);
  mtxLastAt = now;
  mtxSendFast(p);
}

// ---- 音量（volSendNow / volSet 见下方"播放会话"之后：需要 dlActive 判断） ----


// ================== 下行 FIFO + 流控泵（简化自 AlphaPi_Xiaozhi 已验证实现） ==================
static const uint32_t DL_SIZE = 24576;   // 24KB ≈ 1.0s@24kB/s（三合一内存受限，够用即可）
static uint8_t* dlFifo = nullptr;
static uint32_t dlHead = 0, dlTail = 0;  // uint32：永不回绕错位（V2.2.1 的教训）
static uint32_t dlOver = 0;

static inline uint32_t dlAvail() { return dlHead - dlTail; }
static inline uint32_t dlSpace() { return DL_SIZE - dlAvail(); }

static void dlPush(const uint8_t* data, size_t len) {
  for (size_t i = 0; i < len; i++) {
    if (dlSpace() == 0) { dlOver++; return; }  // FIFO 满：丢新样（解码快于协控消耗）
    dlFifo[dlHead++ % DL_SIZE] = data[i];
  }
}

// ---- 播放会话 ----
static volatile bool dlActive = false;
static uint8_t dlPre[44];
static volatile size_t dlPreIdx = 44;      // 头走前置通道：先于 PCM 上线
static const uint8_t DL_INFLIGHT_MAX = 1;
static uint8_t dlPendBuf[1][R_PLAY_CHUNK];
static volatile uint16_t dlPendLen[1], dlPendGot[1];
static volatile uint32_t dlPendAt[1];
static volatile uint8_t dlPendCnt = 0;
static uint8_t dlRtx[R_PLAY_CHUNK * 2];
static volatile uint16_t dlRtxLen = 0, dlRtxOff = 0;
static uint32_t dlStartAt = 0, dlSentTotal = 0;
static uint32_t dlSlotAtUs = 0;      // V0.0.6：下一帧允许发送的时刻（micros），按 R_CO_RATE 播放时钟
static uint8_t dlToStreak = 0;
static const uint8_t DL_TO_STREAK_MAX = 60;   // 连续 60 次超时（≈6s）判僵死
static volatile bool radioPaused = false;
static volatile bool radioOn = false;         // 收音机模式开关
// ★V0.3.2 暂停语义改造：暂停 = 保持 HTTP 连接、只把数据丢掉，不推场次、不断 socket。
// 起因：用户反馈"同一句话播两次"。实测（100s 日志，拉流全程 7.8kB/s 无断流）根因是
//   Icecast 的 burst-on-connect —— 每次重新 GET，服务端会先吐约 5s 已播过的旧缓冲。
//   旧行为：暂停 → playGen++ → netTask 退出内层 → http.end()；恢复 → 重连 → 收 burst。
//   叠上 cmp 里暂停前残留的旧数据，就成了「旧缓冲 + burst + 直播」三段拼接。
// 新行为：暂停时不推场次、不断连，网络任务继续读并丢弃（仍在 socket 层把数据吃掉，
//   所以恢复瞬间接的是**当前直播点**，既不重复也不落后）；代价是暂停期间照耗 ≈7.8kB/s 流量。
//   decFlush 让解码任务自己丢掉暂停前的半帧/重采样窗口（跨任务只传一个 flag，不直接改对方状态）。
static volatile bool decFlush = false;        // 解码任务：下次醒来先丢弃残留（暂停/恢复时置位）
static volatile uint32_t playGen = 0;         // 场次代号：换台/断网时 +1，旧任务自杀
// 起播布防（V0.3.2 起提前到此处声明：radioTogglePause 恢复分支要用）
static bool startPlayArmed = false;
static uint8_t dlFailStreak = 0;              // V0.0.2：起播连续失败计数（退避防重锤协控）
static uint32_t dlFailCooldownUntil = 0;      // 3 次失败后歇到这个时刻再试

// ---- 音量：0x14 [90 14 01 v ck]，payload 是硬件档 0~6（放在这里：要判断 dlActive） ----
static void volSendNow(uint8_t v) {
  uint8_t f[5] = {0x90, R_CMD_VOLUME, 0x01, v, 0};
  f[4] = (uint8_t)(f[0] + f[1] + f[2] + f[3]);
  coUart.write(f, 5);
}

static void volSet(int v) {
  if (bgAlarm) return;                 // V0.1.8 后台报警期间：屏蔽收音机音量改动，防止覆盖报警音量
  if (v < 0) v = 0;
  if (v > 6) v = 6;
  if ((uint8_t)v == rCoVol && !volPending) return;
  rCoVol = (uint8_t)v;
  volDirty = true;              // 连发调音量时不逐次写 NVS，由 loop 防抖落盘
  volDirtyAt = millis();
  if (dlActive) {
    volPending = true;          // 播放中：交给泵在 PCM 帧间隙插入（绝不能插在 PCM 中间）
  } else {
    volSendNow(rCoVol);
  }
  Serial.printf("[VOL] %u/6%s\n", (unsigned)rCoVol, rCoVol ? "" : "（静音）");
  mtxRender(true);               // 音量模式下显示档位数字，不动 mtxSt（切回换台模式时状态不乱）
}

static void startDlPlay() {
  buildWavHeader44();
  memcpy(dlPre, wavHdr, 44);
  dlPreIdx = 0;
  dlPendCnt = 0;
  dlRtxLen = 0;
  dlRtxOff = 0;
  dlToStreak = 0;
  dlStartAt = millis();
  dlSentTotal = 0;
  // 起播序列（One 板同款）：0x14 音量 → 0x10/00 停录/播放启动 → WAV 头 → PCM
  while (coUart.available()) coUart.read();
  // V0.4.0：起播用当前音量档（0~6），不再是固定满档 —— A/B 在音量模式下可调
  uint8_t v[5] = { 0x90, R_CMD_VOLUME, 0x01, rCoVol, 0 };
  v[4] = (uint8_t)(v[0] + v[1] + v[2] + v[3]);
  coUart.write(v, 5);
  volPending = false;
  uint8_t s[5] = { 0x90, R_CMD_CTL, 0x01, 0x00, 0 };
  s[4] = (uint8_t)(0x90 + R_CMD_CTL + 0x01);
  if (rSendWait(s, 5) < 0) {
    dlFailStreak++;
    Serial.printf("[DL] 协控播放启动无响应（连续 %u 次）\n", dlFailStreak);
    if (dlFailStreak >= 3) {
      dlFailCooldownUntil = millis() + 30000;   // 退避 30s：别反复重锤协控的播放启动
      Serial.println("[DL] 连续 3 次失败 → 退避 30s");
    }
    dlPreIdx = 44;
    return;
  }
  dlFailStreak = 0;
  dlActive = true;
  Serial.println("[DL] 播放开始（流控泵运转）");
}

static void stopDlPlayHard() {
  dlActive = false;
  dlPendCnt = 0;
  dlRtxLen = 0;
  dlRtxOff = 0;
  dlPreIdx = 44;
  dlTail = dlHead;
  while (coUart.available()) coUart.read();
}

static void restartCoSession(const char* why) {
  Serial.printf("[DL] ⚠️ 协控 %s → 重开会话\n", why);
  uint8_t s[5] = { 0x90, R_CMD_CTL, 0x01, 0x00, 0 };
  s[4] = (uint8_t)(0x90 + R_CMD_CTL + 0x01);
  rSendWait(s, 5);
  memcpy(dlPre, wavHdr, 44);
  dlPreIdx = 0;
  dlPendCnt = 0;
  dlRtxLen = 0;
  dlRtxOff = 0;
  dlToStreak = 0;
  dlStartAt = millis();
  dlSentTotal = 0;   // 基线重锚
}

// ★V0.1.5 预滚水位 A/B 切换（对比 V0.0.8 的 1000ms 与 V0.1.1 的 800ms）
// DL_HI 是解码任务的"上水位"：dlFifo 灌到这里就停手歇 8ms，等协控消化。
//   · 只决定"解码器提前跑多少"，不改任何音频数据 ⇒ 两种水位下 PCM 字节流完全一致
//   · 泵仍按 24000B/s 播放时钟发送 ⇒ 发音节奏不受影响
//   · 唯一差别是抗抖动余量：1000ms=24000B(占 32KB 的 73%) / 800ms=19200B(59%)，
//     即遇到 ACK 卡顿或 pump 被抢占时，前者能多撑 200ms 才见底
// 切换时无需重启会话/重发 WAV 头 ⇒ **不断音**，可以连续听、来回切。
static volatile uint16_t preMs = 1000;   // 预滚水位（ms）：1000 = V0.0.8 形态 / 800 = V0.1.1 形态

static void preSet(uint16_t ms) {
  preMs = (ms == 800) ? 800 : 1000;
  uint32_t b = (uint32_t)MS2B(preMs);
  Serial.printf("[PRE] 预滚水位 → %ums（%luB，占 dlFifo 32KB 的 %u%%）· 无缝切换，声音不中断\n",
                (unsigned)preMs, (unsigned long)b,
                (unsigned)(b * 100UL / DL_SIZE));
}

static void pumpTaskFunc(void*) {
  const uint32_t PLAY_WINDOW_MS = 6;
  for (;;) {
    // V0.1.8 后台报警：停送音频帧，把 UART 让给报警音；恢复后继续从 dlFifo 推流
    if (bgAlarm) { vTaskDelay(pdMS_TO_TICKS(5)); continue; }
    if (!dlActive) { vTaskDelay(pdMS_TO_TICKS(2)); continue; }
    uint32_t t0 = millis();
    while (dlActive && millis() - t0 < PLAY_WINDOW_MS) {
      // ---- ACK 结算 ----
      while (dlPendCnt > 0 && coUart.available() >= 3) {
        uint8_t h0 = coUart.read(), h1 = coUart.read(), h2 = coUart.read();
        if (h0 != 0x91) continue;
        if (h1 == R_CMD_VOLUME) continue;       // [91 14 xx] 丢弃
        if (h1 != R_CMD_PLAY) continue;         // 点阵应答 [91 08 xx] 等丢弃
        dlToStreak = 0;
        uint8_t st = h2;
        uint8_t remAsk = (uint8_t)(dlPendLen[0] - dlPendGot[0]);
        if (st > remAsk) st = remAsk;
        dlPendGot[0] += st;
        dlSentTotal += st;
        if (dlPendGot[0] < dlPendLen[0]) {    // 短收：尾巴进重发缓冲（ARQ 副本，零丢零重）
          memcpy(dlRtx + dlRtxLen, dlPendBuf[0] + dlPendGot[0], dlPendLen[0] - dlPendGot[0]);
          dlRtxLen += dlPendLen[0] - dlPendGot[0];
        }
        dlPendCnt--;
      }
      // ---- 队首超时 ----
      if (dlPendCnt > 0 && millis() - dlPendAt[0] > RESP_TIMEOUT) {
        if (dlPendGot[0] < dlPendLen[0]) {
          memcpy(dlRtx + dlRtxLen, dlPendBuf[0] + dlPendGot[0], dlPendLen[0] - dlPendGot[0]);
          dlRtxLen += dlPendLen[0] - dlPendGot[0];
        }
        dlPendCnt--;
        if (dlToStreak < 255) dlToStreak++;
        if (dlToStreak >= 6 && dlToStreak < DL_TO_STREAK_MAX) {
          restartCoSession("连续 6 次 ACK 超时");
          break;
        }
        if (dlToStreak >= DL_TO_STREAK_MAX) {  // 真僵死：收场，控制层会重开
          Serial.printf("[GUARD] 协控僵死（%u 次超时），收场\n", dlToStreak);
          stopDlPlayHard();
          break;
        }
      }
      // ---- 发送：重发缓冲优先，其次 WAV 头，最后 FIFO ----
      if (dlPendCnt >= DL_INFLIGHT_MAX) break;

      // ★V0.4.0 音量变更：只在"在途 0"的 PCM 帧间隙整帧插 5 字节 0x14。
      // 绝不能插在 PCM 帧中间 —— 协控按帧解析，中间插进去会把这 5 字节当 PCM 播（爆音）。
      if (volPending && dlPendCnt == 0) {
        volSendNow(rCoVol);
        volPending = false;
      }

      // ★V0.0.6 播放时钟节拍：协控按 24kB/s 恒定消费，而旧逻辑"ACK 一回来就立刻发下一帧"
      // 实测能跑到 ~32kB/s（超速 33%）—— 后果有两个，正好对上用户听感：
      //   ① 协控接收缓冲被灌爆 → 它内部丢字节 → 变速变音 + 杂音
      //   ② 我们 dlFifo 被抽干（水位长期 0）→ 网络补不上 → 断供卡顿
      // 这里把发包节奏钉在 R_CO_RATE 上：只限速、不加急；落后时重新对齐而不补发（补发=又超速）。
      uint32_t nowUs = micros();
      int32_t aheadUs = (int32_t)(dlSlotAtUs - nowUs);
      if (aheadUs > 40000) { dlSlotAtUs = nowUs; }        // 暂停/断流后超前太多：重新对齐
      else if (aheadUs < -40000) { dlSlotAtUs = nowUs; }  // 落后太多（首次/ACK 慢）：也重新对齐
      else if (aheadUs > 0) break;                         // 还没到播放节拍：本窗口不再发

      const uint8_t* src = nullptr;
      size_t n = 0;
      bool fromRtx = false, fromPre = false;
      if (dlRtxLen > dlRtxOff) {
        src = dlRtx + dlRtxOff;
        n = min((size_t)R_PLAY_CHUNK, (size_t)(dlRtxLen - dlRtxOff));
        fromRtx = true;
      } else {
        dlRtxLen = dlRtxOff = 0;
        if (dlPreIdx < 44) {
          src = dlPre + dlPreIdx;
          n = min((size_t)R_PLAY_CHUNK, (size_t)(44 - dlPreIdx));
          fromPre = true;
        } else if (dlAvail() > 0) {
          n = min((size_t)R_PLAY_CHUNK, (size_t)dlAvail());
          for (size_t i = 0; i < n; i++) dlPendBuf[0][i] = dlFifo[dlTail++ % DL_SIZE];
          src = dlPendBuf[0];
        }
      }
      if (!src || n == 0) break;   // 没数据（断流/暂停）：泵歇，音频自然静音
      uint8_t f[R_PLAY_CHUNK + 3];
      f[0] = 0x90; f[1] = R_CMD_PLAY; f[2] = (uint8_t)n;
      memcpy(f + 3, src, n);
      uint8_t ck = 0;
      for (uint8_t i = 0; i < n + 3; i++) ck += f[i];
      f[3 + n] = ck;
      coUart.write(f, n + 4);
      dlPendLen[0] = n;
      dlPendGot[0] = 0;
      dlPendAt[0] = millis();
      dlPendCnt = 1;
      if (fromRtx) dlRtxOff += n;
      else if (fromPre) dlPreIdx += n;
      // 推进播放节拍：只有 PCM 占播放时间（44B WAV 头是元数据，不作数）
      // 累加式而非"从现在起算"：tick 抖动（±1ms）会由下一帧自动补偿，平均速率严格 = R_CO_RATE
      if (!fromPre) {
        uint32_t slotUs = (uint32_t)((uint64_t)n * 1000000ULL / R_CO_BPS);   // 按"字节/秒"节拍
        dlSlotAtUs += slotUs;
      }
    }
    vTaskDelay(1);
  }
}

// ================== 压缩流环形缓冲（网络任务 → 解码任务，SPSC） ==================
// V0.0.4：48KB→32KB。32KB ≈ 4s@64kbps，足够抗抖动；省下 16KB 给 MP3 解码器 malloc
// （实测 48KB 时启动堆只剩 ~52KB，AudioGeneratorMP3 内部 ~25KB 分配吃紧 → begin 失败）
static const uint32_t CMP_SIZE = 24 * 1024;
static uint8_t* cmpBuf = nullptr;
static volatile uint32_t cmpHead = 0, cmpTail = 0;
static volatile uint32_t cmpSeenGen = 0;   // 读方观察到的场次

static inline uint32_t cmpAvail() { return cmpHead - cmpTail; }
static inline uint32_t cmpSpace() { return CMP_SIZE - cmpAvail(); }

static size_t cmpPush(const uint8_t* data, size_t len, uint32_t gen) {
  size_t pushed = 0;
  uint32_t t0 = millis();
  while (pushed < len) {
    if (playGen != gen) return pushed;          // 换台/暂停：立刻让
    if (WiFi.status() != WL_CONNECTED) return pushed;
    uint32_t space = cmpSpace();
    if (space == 0) {
      // V0.0.6：兜底，下游真卡死时别让网络任务陪着一起死（解码看门狗会推场次）
      if (millis() - t0 > 3000) return pushed;
      vTaskDelay(1);
      continue;
    }
    size_t n = min((size_t)space, len - pushed);
    for (size_t i = 0; i < n; i++) cmpBuf[cmpHead++ % CMP_SIZE] = data[pushed + i];
    pushed += n;
  }
  return pushed;
}

// ================== 解码（V0.0.5 Helix MP3 裸 API：cmpRing → 解码 → 重采样 24k 单声道 8bit → dlFifo） ==================
// V0.0.5 弃用 ESP8266Audio（libmad）：C3@160MHz 解 64kbps@44.1kHz 联合立体声跑不进实时
// （实测 cmp 满格、dl 恒 0~1B、永远无声）。Helix 定点解码快 3~5 倍，还省下 ~25KB 堆。
static HMP3Decoder hmp3 = nullptr;
static const size_t MP3_IN_SIZE = 8192;
static uint8_t mp3In[MP3_IN_SIZE];        // 解码输入攒缓冲（最大帧 ~1.5KB，8KB 富余）
static size_t mp3Len = 0;                 // mp3In 有效字节数
static int16_t mp3Out[1152 * 2];          // 单帧最大输出：1152 采样 × 2 声道
static uint32_t decInBytes = 0;           // V0.0.6 诊断：累计消耗压缩字节
static uint32_t decFrames = 0;            // V0.0.6 诊断：累计解码帧数
static uint32_t decOutBytes = 0;          // V0.0.6 诊断：累计产出 8bit 字节

// 重采样状态：16bit 交错 PCM → 24k 单声道 8bit 无符号（步长 Q16.16）
// ★V0.3.0 插值从**线性**升级为**三次（Catmull-Rom，4 抽头）**，可用串口 `s` 切回线性做 A/B。
// 为什么要换：44.1k → 24k 的线性插值误差是**与信号相关的失真**（不是白噪），频谱集中在
//   高频/齿音段（8~10kHz），量级约 -30dBFS 上下 —— 比 8bit 量化噪声（-53dBFS）还高。
//   用户听到的"骑在人声上的沙沙"，很可能有一部分就是它，而不是量化噪声。
//   三次插值把这个误差压低约 20~25dB（48dB/oct 的频响滚降 vs 12dB/oct），代价是每输出样本
//   多约 9 次 32 位乘法（24000×9 = 216k 次/s，C3 上 ≈0.15% 主频，可忽略）。
// 实现要点：Catmull-Rom 需要 p[-1]..p[2] 四个点，而流式处理拿不到"未来一个样本"，
//   所以窗口刻意**延迟 1 个样本**（44.1k 下 22.7µs，听感上是纯延迟，不改变音色）。
//   代价：换成 4 点窗口后线性模式也无条件带这 1 样本延迟，保证 A/B 切换时不断流。
static int32_t rsA0 = 0, rsA1 = 0, rsA2 = 0;   // p0/p1/p2，p3 = 当前新样本 cur
static uint8_t rsFill = 0;                    // 窗口预热计数（灌满 3 个历史样本后才开始产出）
static uint32_t rsT = 0;
static int rsRate = 0;
static uint32_t rsStep = 0;
static volatile bool rsCubic = true;          // true=三次插值(Catmull-Rom)  false=线性插值(原版行为)

// ---- 抗混叠低通（V0.0.7：二阶 → 四阶）----
// 44100 → 24000 降采样，Nyquist 只有 12k。V0.0.6 的单级二阶 Butterworth（fc=10.2k）
// 在 12k 处才 -6dB、15k 约 -12dB，12k~22k 的镲片/齿音照样折叠回可听频段 —— 听感就是
// 持续的"金属味/沙沙"。改两级级联（四阶 Butterworth，Q=0.5412/1.3066，fc≈10.1k），
// 15k 处约 -24dB，折叠能量基本落到听阈以下。C3 有硬件 FPU，每样本 10 次乘加可忽略。
// ★V0.2.4 抗混叠低通改**定点整数**（原来用 float，而 C3 是 RV32IMC **没有 FPU**，float 全靠软实现）
// 为什么必须改：V0.2.3 实机出现「断断续续」，日志 cmp 满格 32768/32768 而 dl 只剩 123B，
//   解码 37.8 帧/s × 209B × 3.00 = 23700B/s < 协控固定消耗 24000B/s ⇒ 每秒欠 300 字节，缓冲被抽干。
//   两个 float 双二阶 = 每输入样本 18 次浮点乘加 × 44100/s，软浮点约吃掉 10% 主频 —— 砍掉它就有余量了。
// 精度：Q12 定点（系数 1/4096），32 位累加器最坏 ~9.4e8，远小于 2^31；量化误差 2.4e-4 相对量级，
//   对 8bit 输出（1/256）还有三个数量级的余量，听感不可能有任何变化。
struct Biquad {
  int32_t b0, b1, b2, a1, a2;        // Q12
  int32_t x1, x2, y1, y2;
  void designLowpass(float fs, float fc, float q) {   // 只在换采样率时算一次，可以用浮点
    float w0 = 2.0f * 3.14159265f * fc / fs;
    float cw = cosf(w0), sw = sinf(w0);
    float alpha = sw / (2.0f * q);
    float a0 = 1.0f + alpha;
    b0 = (int32_t)lrintf(((1.0f - cw) * 0.5f) / a0 * 4096.0f);
    b1 = (int32_t)lrintf((1.0f - cw) / a0 * 4096.0f);
    b2 = b0;
    a1 = (int32_t)lrintf((-2.0f * cw) / a0 * 4096.0f);
    a2 = (int32_t)lrintf((1.0f - alpha) / a0 * 4096.0f);
    x1 = x2 = y1 = y2 = 0;
  }
  inline int32_t run(int32_t x) {
    int32_t y = (b0 * x + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2) >> 12;
    x2 = x1; x1 = x;
    y2 = y1; y1 = y;
    return y;
  }
};
static Biquad lpF1, lpF2;
static volatile bool silenceTest = false;  // V0.0.9 静音诊断（串口 m 切换）

static void lpDesign(int fs) {
  float fc = (float)R_CO_RATE * 0.42f;                       // ≈10.1kHz，到 12k 留过渡带
  if (fc > (float)fs * 0.45f) fc = (float)fs * 0.45f;      // 输入采样率奇低时兜底
  lpF1.designLowpass((float)fs, fc, 0.54119610f);
  lpF2.designLowpass((float)fs, fc, 1.30656296f);
}

// ★V0.1.8 动态压限（取代 V0.1.6/V0.1.7 的手动增益）
// 为什么增益真能降底噪：量化噪声恒为 1LSB，绝对电平与信号无关 ⇒ 信号抬高 N dB，SNR 就好 N dB。
// 用户实测" +8dB 的底噪比 +4dB 小"完全成立（多 4dB 信噪比），但 +8dB 时峰值冲到 146%~165%，
// 每 10s 硬削 150~450 点 —— 听着"更干净"其实是硬削顶在偷偷做压限，代价是峰值失真。
// 这里用真正的压限复现该效果而不要硬失真：3:1 压缩（阈值 -14dBFS）+ 补偿增益自动收敛。
// 补偿增益由 [LVL] 窗口的实测峰值反推，目标满幅 92%，每窗口只走 1/4 ⇒ 听不到音量跳变。
static volatile uint32_t lvlPeak = 0;   // 窗口内 |样本| 峰值（压限后、量化前）
static volatile uint32_t lvlSum = 0;    // 窗口内 (|样本|>>8) 累加，防 10s 内 uint32 溢出
static volatile uint32_t lvlCnt = 0;    // 窗口内样本数
static volatile uint32_t lvlClip = 0;   // 撞限幅次数
// V0.2.2：静默电平统计 —— 判断「底噪是音源自带的，还是我们 8bit 量化产生的」
//   我们的量化噪声对零信号不产生噪声（静音时正好输出 128），所以句间停顿里的嘶声必然来自音源。
//   量法：取所有 |v|<2000（≈6% 满幅）的样点求平均，换算成 LSB（1 LSB = 128）。
//   · ≈0~1 LSB ⇒ 音源干净，听到的嘶声是我们的量化噪声，调增益有效
//   · >3 LSB   ⇒ 音源自带噪声底，增益会把它一起放大，推得再高也没用
static volatile uint32_t lvlQuietSum = 0;
static volatile uint32_t lvlQuietCnt = 0;
// ★V0.2.7：有声段统计（|v|>=2000）。整段均值会被 60% 的静音样本稀释，
// 而「有声音时能不能听到嘶声」取决于有声段的电平，必须单独量。
static volatile uint32_t lvlActSum = 0;     // (|v|>>8) 累加
static volatile uint32_t lvlActCnt = 0;
static volatile bool dynOn = true;      // 串口 g：压限开/关（关＝V0.1.7 的静态 +4dB，便于 A/B）
static volatile int32_t dynMakeQ8 = 430;// 补偿增益 Q8（初值 +4.5dB＝实测收敛点附近，避免开机后音量爬升）
static int32_t dynEnv = 0;              // 峰值包络
static int32_t dynGainQ8 = 256;         // 平滑后的压缩增益（每样本写，去掉 volatile 省内存访问）
static const int32_t DYN_TH = 6000;     // 压缩阈值 ≈ -14.7dBFS
// (V0.2.1 起直通模式的增益由 RAW_GAIN_Q8[rawDb] 决定，旧的单一常量已移除)

// ★V0.2.1 直通增益实验：不设峰值保护的原始增益，一路可推到 +30dB，专门用来听「失真怎么坏」
// 物理前提：8bit 容器只有 0..255（±满幅），超出的部分**没有地方放**，只能削波 —— 这就是"上限"。
// 所以这个实验听的是「硬削」与「软膝削」的音色差别，以及从哪一档开始明显破音。
// 直通增益表：-12dB .. +30dB，步进 1dB，下标 = db + 12
static const uint16_t RAW_GAIN_Q8[43] = {
  64, 72, 81, 91, 102, 114, 128, 144, 162, 181, 203, 228, 256, 287, 322, 362,
  406, 455, 511, 573, 643, 722, 810, 908, 1019, 1144, 1283, 1440, 1615, 1812,
  2034, 2282, 2560, 2872, 3223, 3616, 4057, 4552, 5108, 5731, 6430, 7215, 8095
};

// Q8 增益 → dB×10（查表取最近档，-12..+30dB）。只为日志显示，不参与音频。
static int32_t q8ToDb10(int32_t q8) {
  int best = 0; int32_t bd = 1000000;
  for (int i = 0; i < 43; i++) {
    int32_t d = q8 - (int32_t)RAW_GAIN_Q8[i];
    if (d < 0) d = -d;
    if (d < bd) { bd = d; best = i; }
  }
  return best * 10 - 120;
}

// dB×10 → "+8.0" 这样的短串（只为日志）
static void fmtDb(char* b, size_t n, int32_t db10) {
  int32_t a = (db10 < 0) ? -db10 : db10;
  snprintf(b, n, "%s%d.%d", (db10 < 0) ? "-" : "+", (int)(a / 10), (int)(a % 10));
}

static volatile int8_t rawDb = 4;         // 直通增益（dB），默认 +4（与 V0.1.7 一致）
static volatile bool softKnee = false;    // k：软膝削（拐点 24k、斜率 1/4）代替硬削

// 软膝：|v|<=24k 原样；超出部分按 1/4 斜率压缩，到 32k 封顶（输入需 +170% 才完全压平）
static inline int32_t applySoftKnee(int32_t v) {
  int32_t a = (v < 0) ? -v : v;
  if (a <= 24000) return v;
  int32_t over = a - 24000;
  if (over > 32000) over = 32000;
  int32_t y = 24000 + (over >> 2);
  return (v < 0) ? -y : y;
}

// ★V0.2.3 强力压限（串口 x 切换）
// 用户反馈"安静段提高增益作用不大，有声音的时候还是能听到底噪" —— 这条反馈把方向指对了：
//   量化噪声恒为 1LSB（RMS 74 个 int16 单位 ≈ -53dBFS），**全程存在，与信号大小无关**。
//   标准压限把语音段均值抬到 9% 满幅（≈ -21dBFS）⇒ 语音段 SNR 只有约 32dB，嘶声必然骑在人声上。
//   往上抬增益（安静段抬、或整体抬）都是在提高这个 SNR 的分子，但只有"整体抬"有效。
// 强力档：阈值 -14.7 → -24dBFS，斜率 1/2 → 1/4（4:1），补偿上限 +12 → +17dB，目标峰值 92% → 94%。
//   预期：语音段均值 9% → 20~25%，语音段 SNR 32 → 40dB 左右，削顶仍为 0。
static uint8_t dynMode = 0;             // 0=标准 1=强力 2=极限（热路径读，不用 volatile 省内存访问）
// ★V0.2.6 每档的补偿初值 = 该档实测收敛点。换档时必须按档重置：
//   V0.2.5 实测「极限 → 标准」时把 +16dB 的补偿带了过去，峰值 233%、每 10s 削顶 2000+（明显破音）。
static const int32_t MK_INIT[3] = { 430, 700, 900 };   // +4.5 / +8.7 / +10.9 dB

static inline int32_t dynProcess(int32_t v) {
  if (!dynOn) {                                        // 直通：只乘增益，无任何峰值保护
    int32_t o = (v * (int32_t)RAW_GAIN_Q8[rawDb + 12]) >> 8;
    return softKnee ? applySoftKnee(o) : o;
  }
  int32_t a = (v < 0) ? -v : v;
  // 三档参数：阈值 / 斜率（右移位数）/ 天花板 / 释放（右移位数）
  // V0.2.7：极限档从 8:1 改成 32:1 真限幅。实测 8:1 只把平均电平抬了 1dB（三档都是 7~8%），
  // 因为它对中电平人声只做了 -5dB 压缩；限幅比例越高，中电平相对峰值抬得越多（这才是掩蔽底噪的来源）。
  static const int32_t  TH_TAB[3]  = { 6000, 2000, 3000 };   // -14.7 / -24 / -20.6 dBFS
  static const uint8_t  SH_TAB[3]  = {    1,    2,    5 };   // 2:1 / 4:1 / 32:1
  static const int32_t  CAP_TAB[3] = {  900, 1900, 2600 };   // +11 / +17 / +20 dB
  static const uint8_t  REL_TAB[3] = {   11,   11,   13 };   // 85 / 85 / 340 ms（限幅释放要慢，否则泵动）
  const uint8_t m = (dynMode > 2) ? 2 : dynMode;
  const int32_t TH = TH_TAB[m];
  int32_t tg = 256;
  if (dynEnv > TH)
    tg = ((TH + ((dynEnv - TH) >> SH_TAB[m])) * 256) / dynEnv;
  tg = (tg * dynMakeQ8) >> 8;
  if (tg > CAP_TAB[m]) tg = CAP_TAB[m];
  dynGainQ8 += (tg - dynGainQ8) >> 2;          // 平滑，兼顾瞬态与失真
  if (a > dynEnv) dynEnv = a; else dynEnv -= (dynEnv - a) >> REL_TAB[m];
  return (v * dynGainQ8) >> 8;
}

// ★V0.2.3 停顿门（向下扩展器）；V0.4.2 起由「降噪」总开关统一管（nrOn）
// 与压限互补：压限把语音段抬上去（提高掩蔽），门限把停顿段的残余按下去（让停顿真的变黑）。
// 8bit 量化噪声在"完全没有信号"时其实不产生（输出恒 128，数字静音极干净），
// 但广播流在句间停顿里还有一层残余，量化后就是那一层"咝"。
// ★V0.4.2 修：原来门限写 450（≈1.75 LSB），而实测这台机器的静默底噪是 **4.1~4.2 LSB**
//   （见 [LVL] 的"静默 x% 底噪 x.xLSB"），永远高于门限 ⇒ 门从不动作，开关当然听不出区别。
//   现门限提到 6 LSB，4.2 LSB 处增益≈(4.2/6)³≈0.34 → 停顿噪声降约 9dB；
//   有声段均值 ≈18 LSB，远高于门限，正常语音完全不受影响。
// ★V0.4.2 「降噪」= 一个总开关，包含两件事（用户定义）：
//   ① 增益：动态压限 + 自适应补偿（有声段抬 10~13dB，提高掩蔽）—— 就是之前反复调好的那套
//   ② 静音段：停顿门（把 6LSB 以下的残余压下去，让句间停顿变黑）
//   nrOn = false ⇒ **两样都不做**，PCM 原声直出（没有压限、没有补偿增益、没有门）。
static volatile bool nrOn = true;      // 降噪总开关（Web「降噪」/ 串口 c）
// dynOn（压限子开关，串口 g，声明在上方）与 gateOn（停顿门子开关）只在 nrOn 打开时起作用
static bool gateOn = true;
static int32_t gateEnv = 0;
static volatile int32_t gateGainQ8 = 256;
// 诊断（每个 [LVL] 窗口清零）：门实际压了多少、包络峰值多高 —— 用来标定门限，别靠猜
static uint32_t gateCnt = 0, gateAtt = 0, gateEnvMax = 0;
static int64_t gateGainSum = 0;
// 门限比的是**平均包络**（见下），静默段 2.1 LSB、有声段 18.8 LSB ⇒ 取 4 LSB 只碰真正的停顿
static const int32_t GATE_TH = 1280;         // ≈5 LSB（1 LSB = 256）：2.1LSB 的停顿→-10dB，3.5LSB→-6dB，≥5LSB 不动
static const int32_t GATE_FLOOR = 80;        // 最低增益 Q8 = 80 ≈ -10dB：停顿只压 10dB，不做硬静音
                                             // （V0.4.2 初版压到 -28dB/三次方，用户反馈"静音段静多了、有卡顿感"）

static inline int32_t gateProcess(int32_t v) {
  int32_t a = (v < 0) ? -v : v;
  // 检测量用「平均包络」（τ≈128 样点≈5.3ms）：停顿里几毫秒就落回 2 LSB，
  // 又不会在低频上抖动（100Hz 一个周期 240 样点）。
  gateEnv += (a - gateEnv) >> 7;
  int32_t g = 256;
  if (gateEnv < GATE_TH) {
    int32_t t = (gateEnv * 256) / GATE_TH;        // 0..256
    g = (t * t) >> 8;                             // 二次曲线：4LSB→1.0 3→0.56 2→0.25 1→0.06
    if (g < GATE_FLOOR) g = GATE_FLOOR;           // 兜底：再静也不低于 -10dB，避免"断一下"的卡顿感
  }
  // ★V0.4.2 修死锁：原来写 `gateGainQ8 += (g - gateGainQ8) >> 3`，一旦增益掉到 248 以下，
  //   增量 (256-249)>>3 = 0，就永远回不到 1.0（实测「压100%、均-1~-2dB」= 恒定轻压、从不真正开门）。
  //   现在朝目标至少走 1 个 Q8 单位，且平滑放慢到 1/32（≈1.3ms），开合听不出台阶。
  {
    int32_t d = g - gateGainQ8;
    gateGainQ8 += (d >= 0) ? ((d + 31) >> 5) : -(((-d) + 31) >> 5);
  }
  gateCnt++;
  if (gateGainQ8 < 250) gateAtt++;
  gateGainSum += gateGainQ8;
  if ((uint32_t)gateEnv > gateEnvMax) gateEnvMax = (uint32_t)gateEnv;
  return (v * gateGainQ8) >> 8;
}

// ★V0.4.0 用户偏好持久化：降噪 / 音量档 / 操作模式。
// 存 "cfg" 命名空间 —— 绝不能存 "radio"，因为保存电台列表时 prefsRadio.clear() 会连锅端。
static void loadUiPrefs() {
  Preferences pr;
  pr.begin("cfg", true);
  gateOn = pr.getBool("gate", true);       // 子开关默认开
  nrOn = pr.getBool("nr", true);           // 降噪总开关默认开（= 之前调好的压限 + 停顿门）
  int v = pr.getInt("vol", 6);
  rCoVol = (uint8_t)((v < 0) ? 0 : (v > 6 ? 6 : v));
  int m = pr.getInt("uimode", UI_MODE_STATION);
  uiMode = (uint8_t)((m == UI_MODE_VOLUME) ? UI_MODE_VOLUME : UI_MODE_STATION);
  pr.end();
  Serial.printf("[UI] 偏好：降噪 %s · 音量 %u/6 · 模式 %s\n", nrOn ? "开" : "关（原声直出）",
                (unsigned)rCoVol, uiMode == UI_MODE_VOLUME ? "音量" : "换台");
}

static void saveUiPrefs() {
  Preferences pr;
  pr.begin("cfg", false);
  pr.putBool("gate", gateOn);
  pr.putBool("nr", nrOn);
  pr.putInt("vol", (int)rCoVol);
  pr.putInt("uimode", (int)uiMode);
  pr.end();
}

static void feedPcm8(const int16_t* s, int nSamp, int nChans, int srate) {
  if (srate <= 0 || nSamp <= 0) return;
  if (srate != rsRate) {
    rsRate = srate;
    rsStep = (uint32_t)(((uint64_t)srate << 16) / R_CO_RATE);
    rsT = 0;
    rsFill = 0;
    rsA0 = rsA1 = rsA2 = 0;
    lpDesign(srate);
  }
  uint8_t tmp[128];
  size_t n = 0;
  for (int i = 0; i < nSamp; i += nChans) {
    int32_t mix = (nChans >= 2) ? ((int32_t)s[i] + s[i + 1]) >> 1 : s[i];
    // 先低通再抽取（顺序不能反，否则混叠已经发生），两级级联 = 四阶（V0.2.4 起定点运算）
    int32_t cur = lpF2.run(lpF1.run(mix));
    // 预热：把 3 个历史点灌满（4 点窗口 = p0,p1,p2,cur），窗口未满前不产出样本
    if (rsFill < 3) {
      rsA0 = rsA1; rsA1 = rsA2; rsA2 = cur; rsFill++;
      if (rsFill == 3) rsT = 0;
      continue;
    }
    // Catmull-Rom 的 3 个系数只依赖窗口、与 t 无关 ⇒ 提到 while 外只算一次
    // p(t) = 0.5 * [ 2p1 + (-p0+p2)t + (2p0-5p1+4p2-p3)t² + (-p0+3p1-3p2+p3)t³ ]
    const int32_t c1 = rsA2 - rsA0;
    const int32_t c2 = (rsA0 << 1) - rsA1 * 5 + (rsA2 << 2) - cur;
    const int32_t c3 = -rsA0 + rsA1 * 3 - rsA2 * 3 + cur;
    const bool cubic = rsCubic;
    while (rsT < 0x10000) {
      int32_t v;
      if (cubic) {
        // t 用 Q11（1/2048 相位分辨率 ≈ -66dB 误差，远低于 8bit 的 -53dB 底噪）
        // Horner 形式 + 每步 >>11：acc 峰值 ~7e5 × 2048 = 1.4e9 < 2^31，32 位即可，不必上 int64
        const int32_t tq = (int32_t)(rsT >> 5);
        int32_t acc = c3;
        acc = c2 + ((acc * tq) >> 11);
        acc = c1 + ((acc * tq) >> 11);
        acc = (rsA1 << 1) + ((acc * tq) >> 11);
        v = acc >> 1;
      } else {
        v = rsA1 + (int32_t)(((int64_t)(rsA2 - rsA1) * rsT) >> 16);   // 线性（V0.3.0 前的原版行为）
      }
      // ★V0.4.2 降噪总开关：nrOn=false ⇒ 两样都不做，PCM 原声直出（无压限、无补偿、无门）
      if (nrOn) {
        // V0.1.8：动态压限（整数，热路径不用 float —— C3 无 FPU，加了会掉帧）
        if (dynOn) v = dynProcess(v);
        // V0.2.3：停顿门（放在统计之前，[LVL] 的"静默底噪"才能反映门的实际效果）
        if (gateOn) v = gateProcess(v);
      }
      // 电平统计（压限后、量化前）——用来看补偿增益有没有把峰值顶到满幅
      uint32_t a = (v < 0) ? (uint32_t)(-v) : (uint32_t)v;
      if (a > lvlPeak) lvlPeak = a;
      lvlSum += (a >> 8);
      lvlCnt++;
      if (a >= 32000) lvlClip++;
      if (a < 2000) { lvlQuietSum += a; lvlQuietCnt++; }   // 静默段电平（判音源噪声底用）
      else { lvlActSum += (a >> 8); lvlActCnt++; }         // 有声段（掩蔽底噪的有效能量）
      if (v > 32000) v = 32000; else if (v < -32000) v = -32000;   // 软限幅：量化前别顶满
      // 8bit 无符号：四舍五入代替截断（截断带 -0.5LSB 偏置且量化失真翻倍）。
      // V0.0.7 加的 1LSB TPDF 抖动实测把底噪抬高 3dB（8bit 本底 SNR 只有 48dB），已删；
      // V0.0.9 的一阶高通噪声整形同样更吵（这颗喇叭高频放得出、低频放不出）；V0.1.2 反向
      // 低频整形经 AB 对比**听感无差别**，也一并删除 —— 8bit 就是这条链路的天花板。
      v = (v + 128) >> 8;
      tmp[n++] = (uint8_t)(v + 128);
      rsT += rsStep;
      if (n + 2 >= sizeof(tmp)) { dlPush(tmp, n); decOutBytes += n; n = 0; }
    }
    rsT -= 0x10000;
    rsA0 = rsA1; rsA1 = rsA2; rsA2 = cur;      // 窗口右移一格（p3 变 p2）
  }
  if (n) { dlPush(tmp, n); decOutBytes += n; }
}

static void decoderTaskFunc(void*) {
  uint32_t myGen = 0;
  uint32_t lastProgressAt = 0;
  int errStreak = 0;
  bool fmtLogged = false;
  for (;;) {
    // ★V0.3.2 丢弃残留（暂停时置位；由本任务执行，避免跨任务改 cmpTail/mp3Len）
    if (decFlush) {
      decFlush = false;
      uint32_t dropped = cmpAvail();
      cmpTail = cmpHead;                 // 压缩缓冲残留：暂停期间网络任务不再 push，这里兜底
      mp3Len = 0;                        // 半帧：恢复后由 MP3FindSyncWord 重新对齐帧头
      rsFill = 0; rsT = 0;               // 重采样 4 点窗口复位（否则跨断点前 3 个样本是突跳）
      lastProgressAt = millis();
      Serial.printf("[DEC] 丢弃残留 %luB + 半帧，恢复后直接接直播点\n", (unsigned long)dropped);
    }
    if (!radioOn || radioPaused) { vTaskDelay(pdMS_TO_TICKS(50)); continue; }
    if (myGen != playGen) {                 // 新场次：重置解码器与缓冲
      myGen = playGen;
      cmpTail = cmpHead;                    // 丢弃旧场残留
      mp3Len = 0;
      errStreak = 0;
      fmtLogged = false;
      lastProgressAt = millis();
      if (!hmp3) hmp3 = MP3InitDecoder();
      Serial.printf("[DEC] 解码器启动（场次 %lu，Helix）\n", (unsigned long)myGen);
    }

    // ★V0.0.9 静音诊断（串口 m 切换）：只往 FIFO 灌数字静音 0x80，不碰网络/解码。
    // 用途：分辨剩下的"底噪"到底来自哪里 ——
    //   灌静音时仍有嘶声 ⇒ 是协控 DAC/功放/电源的自噪，软件再怎么改也没用；
    //   灌静音时安静 ⇒ 是我们 8bit 量化噪声，噪声整形/位深才值得继续钻。
    if (silenceTest) {
      static uint8_t z[160];
      memset(z, 0x80, sizeof(z));                            // 8bit 无符号静音 = 0x80
      for (int k = 0; k < 8 && dlAvail() + sizeof(z) <= DL_SIZE; k++) dlPush(z, sizeof(z));
      lastProgressAt = millis();
      vTaskDelay(pdMS_TO_TICKS(8));
      continue;
    }

    // ★V0.0.6 按"播放消耗时钟"节流：dl 到高水位就停手，绝不写满丢样。
    // 旧逻辑是"能解多快解多快、满了丢新样"，实测 over=145KB≈6 秒音频被剪掉，
    // 听感就是句子里突然跳字（变快）+ 拼接点爆音（杂音）。解码绝不能跑在播放前面太多。
    // ★V0.1.5 改为可切换：1000ms（V0.0.8 形态，默认）/ 800ms（V0.1.1 形态）现场 A/B
    // 历史：800ms 是 V0.1.1 为 16bit@16k 腾带宽时的附带妥协，而 16bit 路线已被证伪
    //（协控不认 WAV 头，见文件头注释），所以 800ms 本身没有任何收益，只剩少 200ms 余量。
    // 这里保留切换入口，仅为让耳朵在同一段节目上直接对比两者。
    const uint32_t DL_HI = (uint32_t)MS2B(preMs);
    if (dlAvail() >= DL_HI) {
      lastProgressAt = millis();            // 主动节流不算卡死，别触发下面的看门狗
      vTaskDelay(pdMS_TO_TICKS(8));
      continue;
    }

    // 从 cmp 环攒数据进线性缓冲
    while (mp3Len < MP3_IN_SIZE && cmpAvail() > 0) mp3In[mp3Len++] = cmpBuf[cmpTail++ % CMP_SIZE];
    bool progressed = false;
    if (mp3Len >= 1024) {
      int off = MP3FindSyncWord(mp3In, (int)mp3Len);
      if (off < 0) {
        mp3Len = 0;                          // 整段无同步字：垃圾，倒掉
      } else {
        if (off > 0) { memmove(mp3In, mp3In + off, mp3Len - (size_t)off); mp3Len -= (size_t)off; }
        uint8_t* p = mp3In;
        int bytesLeft = (int)mp3Len;
        int err = MP3Decode(hmp3, &p, &bytesLeft, mp3Out, 0);
        size_t consumed = mp3Len - (size_t)bytesLeft;
        if (consumed) { memmove(mp3In, mp3In + consumed, mp3Len - consumed); mp3Len -= consumed; decInBytes += (uint32_t)consumed; }
        if (err == 0) {
          decFrames++;
          MP3FrameInfo fi;
          MP3GetLastFrameInfo(hmp3, &fi);
          if (!fmtLogged) {
            fmtLogged = true;
            Serial.printf("[DEC] 流格式 %d Hz / %d ch / %d kbps → 重采样 %lu Hz 8bit 单声道\n",
                          (int)fi.samprate, (int)fi.nChans, (int)fi.bitrate / 1000, (unsigned long)R_CO_RATE);
          }
          feedPcm8(mp3Out, fi.outputSamps, fi.nChans, fi.samprate);
          progressed = true;
          errStreak = 0;
        } else if (err == ERR_MP3_INDATA_UNDERFLOW || consumed == 0) {
          // 数据不够一帧：正常，等 netTask 继续攒
          if (mp3Len == MP3_IN_SIZE) {       // 缓冲满仍解不动：丢前一半重找同步
            memmove(mp3In, mp3In + MP3_IN_SIZE / 2, mp3Len - MP3_IN_SIZE / 2);
            mp3Len -= MP3_IN_SIZE / 2;
          }
        } else {
          errStreak++;
          if (errStreak > 100) {             // 连续解不动：推场次换口气
            Serial.printf("[DEC] Helix 连续 %d 次解码失败 → 推场次重连\n", errStreak);
            playGen++;
            errStreak = 0;
            vTaskDelay(pdMS_TO_TICKS(100));
          }
        }
      }
    }
    if (progressed) lastProgressAt = millis();
    // ★卡死看门狗：cmp 满格且 5s 无解出 → 推场次强制重连
    // （cmp 满 + dl 空 + "播放中"假象 = V0.0.3 实测死态，当时没有自愈逻辑）
    if (cmpAvail() >= CMP_SIZE && millis() - lastProgressAt > 5000) {
      Serial.println("[DEC] cmp 满格且 5s 无解出 → 推场次重连");
      playGen++;
      lastProgressAt = millis();
      vTaskDelay(pdMS_TO_TICKS(100));
    }
    // ★解码必须让出 CPU：C3 单核（V0.0.3 教训：prio5 满速空转会饿死 loopTask → WDT 复位落下载模式）
    vTaskDelay(1);
  }
}

// ================== 网络任务（HTTP 拉 MP3 流） ==================
static void netTaskFunc(void*) {
  uint8_t* buf = (uint8_t*)malloc(2048);
  for (;;) {
    // ★V0.3.2 暂停**不再**退出：连接保持、数据读丢。这样恢复时接的是直播点，
    // 不会收到 Icecast 的 burst（约 5s 旧音频），也就不会"同一句话播两次"。
    if (!radioOn || WiFi.status() != WL_CONNECTED) {
      vTaskDelay(pdMS_TO_TICKS(100));
      continue;
    }
    uint32_t myGen = playGen;
    Station st;
    bool have = curStation(st);   // 生效列表里的 curIdx，或 Web 临时点播的 poolCurIdx
    if (!have) { vTaskDelay(pdMS_TO_TICKS(500)); continue; }

    Serial.printf("[NET] 连接 %s (%s)\n", st.name.c_str(), st.url.c_str());
    bool received = false;
    WiFiClientSecure sec;
    HTTPClient http;
    bool isHttps = st.url.startsWith("https:");
    if (isHttps) {
      sec.setInsecure();   // 收音机流不验证书（C3 内存有限，与 One 做法=明文同理的取舍）
      http.begin(sec, st.url);
    } else {
      http.begin(st.url);
    }
    http.setFollowRedirects(HTTPC_STRICT_FOLLOW_REDIRECTS);
    http.addHeader("Accept", "audio/mpeg");
    http.addHeader("Icy-MetaData", "0");
    http.addHeader("User-Agent", "AlphaPi-Stem-Radio/" SR_FW_VERSION);
    http.setTimeout(8000);
    int status = http.GET();
    if (status >= 200 && status < 300) {
      WiFiClient* s = http.getStreamPtr();
      uint32_t lastData = millis();
      uint32_t rxTotal = 0, rxMarkAt = millis(), rxMarkBytes = 0;
      uint32_t rxDrop = 0;            // V0.3.2 诊断：暂停期间"读了但丢掉"的字节（连接保持的流量成本）

      // ★V0.0.7 HTTP chunked 解封装（这是"cmp 慢性失血 + 沙沙/金属杂音"的真凶）
      // http.getStreamPtr() 返回的是裸 socket，Transfer-Encoding: chunked 的分块头
      // "<hex>[;ext]\r\n" … "\r\n" 会原样混进 MP3 字节流。实测帧长 215B（应为 209B），后果两条：
      //   ① 每帧白吃 6B ⇒ cmp 以 -2.9%/s 失血，几十秒后见底断流（此前误判为"台推得慢"）；
      //   ② 分块头打断了 MP3 比特池（bit reservoir）连续性 ⇒ 解码器每 30ms 重同步一次、
      //      丢帧清空输出 ⇒ 听感就是持续的沙沙/金属声。
      // 判定方式：chunk 长度行以 ASCII 十六进制字符开头，MP3 帧以 0xFF 开头，取首字节即可。
      bool chunked = false;
      uint32_t chLeft = 0;
      char chLine[16];
      uint8_t chLineLen = 0;
      bool chSkipExt = false;
      {
        uint32_t t0 = millis();
        while (s->available() <= 0 && millis() - t0 < 2000) vTaskDelay(1);
        int c0 = (s->available() > 0) ? s->read() : -1;
        if (c0 >= 0) {
          bool isHex = (c0 >= '0' && c0 <= '9') || (c0 >= 'a' && c0 <= 'f') || (c0 >= 'A' && c0 <= 'F');
          if (isHex) { chunked = true; chLine[chLineLen++] = (char)c0; }
          else { uint8_t b0 = (uint8_t)c0; if (!radioPaused) cmpPush(&b0, 1, myGen); rxTotal++; }
        }
      }

      while (radioOn && WiFi.status() == WL_CONNECTED && playGen == myGen) {
        if (chunked) {
          if (chLeft == 0) {
            // 读分块长度行。上一块尾部的 CRLF 会解析成空行，跳过即可。
            uint32_t t0 = millis();
            bool lineDone = false;
            while (millis() - t0 < 4000) {
              if (s->available() <= 0) { vTaskDelay(1); continue; }
              int c = s->read();
              if (c < 0) { vTaskDelay(1); continue; }
              if (c == '\n') { lineDone = true; break; }
              if (c == '\r') continue;
              if (c == ';') { chSkipExt = true; continue; }
              if (!chSkipExt && chLineLen < 12) chLine[chLineLen++] = (char)c;
            }
            if (!lineDone) { Serial.println("[NET] 分块头读取超时"); break; }
            if (chLineLen == 0) continue;                    // 空行：跳过
            chLine[chLineLen] = 0;
            chLeft = (uint32_t)strtoul(chLine, nullptr, 16);
            chLineLen = 0;
            chSkipExt = false;
            if (chLeft == 0) { Serial.println("[NET] 流结束（末块）"); break; }
            continue;
          }
          int avail = s->available();
          if (avail <= 0) {
            vTaskDelay(1);
            if (millis() - lastData > 4000) { Serial.println("[NET] 4s 无数据，断开重连"); break; }
            continue;
          }
          uint32_t want = (uint32_t)avail;
          if (want > chLeft) want = chLeft;
          if (want > 2048) want = 2048;
          int n = s->read(buf, (int)want);
          if (n <= 0) { vTaskDelay(1); continue; }
          lastData = millis();
          chLeft -= (uint32_t)n;
          // ★V0.3.2 暂停中：照读照丢（保持在 socket 的最新直播位置），不进 cmp
          if (radioPaused) rxDrop += (uint32_t)n; else cmpPush(buf, (size_t)n, myGen);
          received = true;
          rxTotal += (uint32_t)n;
        } else {
          // ★C3 单核：read 返回 0 必须让出 CPU，否则本任务空转饿死 loopTask
          int avail = s->available();
          if (avail <= 0) {
            vTaskDelay(1);
            if (millis() - lastData > 4000) { Serial.println("[NET] 4s 无数据，断开重连"); break; }
            continue;
          }
          int n = s->read(buf, (avail < 2048) ? avail : 2048);
          if (n <= 0) { vTaskDelay(1); continue; }
          lastData = millis();
          // ★V0.3.2 暂停中：照读照丢（保持在 socket 的最新直播位置），不进 cmp
          if (radioPaused) rxDrop += (uint32_t)n; else cmpPush(buf, n, myGen);
          received = true;
          rxTotal += (uint32_t)n;
        }
        // 吞吐诊断：64kbps 电台需要 8000B/s（=7.8KiB/s），低于这个数才是网络真拉不动
        if (millis() - rxMarkAt >= 5000) {
          Serial.printf("[NET] 拉流 %.1f kB/s（累计 %lu kB）%s%s\n",
                        (float)(rxTotal - rxMarkBytes) * 1000.0f / (float)(millis() - rxMarkAt) / 1024.0f,
                        (unsigned long)(rxTotal / 1024),
                        chunked ? " [chunked 已解块]" : "",
                        radioPaused ? " [暂停·连接保持·数据丢弃]" : "");
          if (rxDrop && radioPaused) Serial.printf("[NET] 本轮暂停丢弃 %lu kB（流量照走，恢复即接直播点）\n",
                                                   (unsigned long)(rxDrop / 1024));
          rxMarkAt = millis();
          rxMarkBytes = rxTotal;
          rxDrop = 0;
        }
      }
    } else {
      Serial.printf("[NET] HTTP 状态 %d\n", status);
    }
    http.end();
    // ★V0.3.2 暂停也重连：暂停期间连接不能闲着断掉，否则恢复时又要吃 burst
    if (radioOn && playGen == myGen) {
      Serial.printf("[NET] 断流（%s）%s，0.8s 后重连\n", received ? "重连" : "连接失败",
                    radioPaused ? "·暂停中" : "");
      uint32_t t0 = millis();
      while (millis() - t0 < 800 && radioOn && playGen == myGen) vTaskDelay(pdMS_TO_TICKS(100));
      // ★V0.0.6 断流重连不再推场次：MP3 是帧同步格式，新流接在 cmp 尾部由 MP3FindSyncWord
      // 自动对齐即可。推场次会清空 cmp（最多 4s 预缓冲）+ 重建解码器 —— dl 只有 1.4s 库存，
      // 根本撑不到重新攒够，听感就是每断一次静音三四秒。真正换台由控制层负责 playGen++。
    }
  }
}

// ================== 播放控制 ==================
static void stationApply(const char* why) {
  // 换台/恢复：推场次 → 网络任务重连、解码器重建；起播由 startPlayWhenReady 完成
  playGen++;
  stopDlPlayHard();
  dlTail = dlHead;
  cmpTail = cmpHead;
  uint8_t savedSt = mtxSt;      // 换台时保留暂停态（暂停中换台仍显示暂停图标）
  mtxSt = (savedSt == MTX_ST_PAUSED) ? MTX_ST_PAUSED : MTX_ST_SWITCH;   // 台位灯：缓冲中常亮
  Serial.printf("[RADIO] %s → %s\n", why, curName().c_str());
  mtxRender(true);              // 播放中总线忙：走快速路径（9 字节即走，不等应答）
}

static void radioStart(int32_t idx) {
  if (stations.empty()) return;
  if (idx < 0) idx = stations.size() - 1;
  if (idx >= (int32_t)stations.size()) idx = 0;
  curIdx = idx;
  poolCurIdx = -1;              // 从生效列表换台 = 退出临时点播
  saveStationIndex();
  radioPaused = false;
  if (!radioOn) {
    radioOn = true;
    playGen++;
  }
  stationApply("切换");
}

static void radioStopAll() {
  radioOn = false;
  playGen++;
  stopDlPlayHard();
  mtxSt = MTX_ST_IDLE;
  memset(mtxLastPat, 0, 25);
  mtxSend(MTX_P_CLEAR);
  Serial.println("[RADIO] 停止");
}

// 长按C：退出收音机，回到开机菜单 T/R/P，等待用户重新选功能
static void radioExit() {
  Serial.println("[RADIO] 长按C 退出收音机 → 回开机菜单");
  if (bgAlarm) volSend(bgVolBackup);  // V0.1.8：报警中退出 → 先恢复原音量
  if (bgRun) bgPersist();             // V0.1.8：后台计时仍在跑 → 存剩余，重启后继续
  radioOn = false;
  playGen++;
  stopDlPlayHard();
  mtxClear();
  delay(200);
  ESP.restart();                      // 重启走 setup() → bootMenu()
}

static void radioTogglePause() {
  if (!radioOn) { radioStart(curIdx); return; }
  if (radioPaused) {
    // ★V0.3.2 恢复：**不推场次、不重连**。网络任务在整个暂停期间一直读（只是把数据丢掉），
    // 所以 socket 里此刻就是最新直播点；恢复后从下一个 MP3 帧头接上即可，既不会重复
    //（Icecast burst-on-connect 已被绕过），也不会落后（不是从暂停那一刻续播）。
    decFlush = true;                       // 丢掉暂停残留（正常应为 0 字节，兜底）
    radioPaused = false;
    startPlayArmed = true;                 // 交给 loop 里的起播门槛（缓冲 600ms → 开泵）
    mtxSt = MTX_ST_SWITCH;                 // 恢复=重新缓冲：台位灯常亮
    mtxRender(true);
    Serial.println("[RADIO] 恢复（保持连接，直接接直播点）");
  } else {
    // ★V0.3.2 暂停：不断连、不推场次。playGen 一变 netTask 就会 http.end()，
    // 恢复时重新 GET 就会收到约 5s 旧音频 → 用户听到的"同一句话播两次"。
    radioPaused = true;
    stopDlPlayHard();
    decFlush = true;
    mtxSt = MTX_ST_PAUSED;
    mtxRender(true);
    Serial.println("[RADIO] 暂停（连接保持，数据丢弃 ≈7.8kB/s）");
  }
}

// 起播门槛：缓冲够 600ms 或等 3s，才推 WAV 头开播（吸收网络抖动）
static void startPlayWhenReady() {
  uint32_t t0 = millis();
  while (radioOn && !radioPaused && !dlActive) {
    if (dlAvail() >= (uint32_t)MS2B(600) || millis() - t0 > 3000) {
      startDlPlay();
      // 开播：台位灯由"闪"转"常亮"，loop 里 3 秒后自动熄灭（用户要的低干扰显示）
      if (dlActive) { mtxSt = MTX_ST_PLAY; mtxAt = millis(); mtxRender(true); }
      break;
    }
    vTaskDelay(pdMS_TO_TICKS(20));
  }
}

// ================== Web（配网 + 电台管理） ==================
static WebServer* web = nullptr;
static bool cfgMode = false;         // AP 配网门户
static String wifiSsid, wifiPass;

static String htmlEscape(const String& s) {
  String r = s;
  r.replace("&", "&amp;"); r.replace("<", "&lt;"); r.replace(">", "&gt;");
  r.replace("\"", "&quot;"); r.replace("'", "&#39;");
  return r;
}

// ================== 分块流式页面输出（V0.4.2） ==================
// ★踩过的坑：8bit 播放中可用堆只剩 ~30KB，把整页 15KB 拼成一个 String 会在中途分配失败，
//   而且 Arduino String 的 operator+ / concat 失败时**静默丢弃**（甚至整段临时串被 invalidate）——
//   现象就是「列表只渲染出 42 行」或「整个区块消失」。
// 做法：PageOut 的 += 一超过 ~3KB 就 sendContent 出去并清空缓冲，内存占用恒定，多少台都不会爆。
struct PageOut {
  String buf;
  PageOut& operator+=(const String& s) {
    buf += s;
    if (buf.length() >= 3072) { web->sendContent(buf); buf = ""; }
    return *this;
  }
  PageOut& operator+=(const char* s) { return (*this) += String(s); }
  void flushAll() { if (buf.length()) { web->sendContent(buf); buf = ""; } web->sendContent(""); }
};
static PageOut gPage;   // 全局复用：每请求开头清空，避免反复分配

// 合并列表（V0.4.2）：池里每个台一行 —— 勾选框 + 生效序号 + 名称(点播) + 改 + 删
//   序号 = 勾选顺序（第 1 个勾 = 点 1 = 左上角）；未勾选不显示序号，但点名称照样能试听。
static void poolListHtml() {
  PageOut& h = gPage;
  int pos = 0;
  for (size_t i = 0; i < poolStations.size(); i++) {
    bool on = poolStations[i].on;
    if (on) pos++;
    h += "<div class='r'><input type='checkbox' class='cb' name='on' value='";
    h += String((unsigned)i);
    h += "'";
    if (on) h += " checked";
    h += "><span class='ix";
    if (on) h += " ok";
    h += "'>";
    if (on) h += String((unsigned)pos);
    h += "</span><a class='nm' href='/playp?i=";
    h += String((unsigned)i);
    h += "'>";
    h += htmlEscape(poolStations[i].name);
    h += "</a><a class='ed' href='/edit?i=";
    h += String((unsigned)i);
    h += "'>改</a><a class='dl' href='/delstation?i=";
    h += String((unsigned)i);
    h += "'>删</a></div>";
  }
}

// 批量粘贴用：一行一条 `名称,URL`。半角/全角分隔符都认，行首 # 只是被剥掉（停用改由勾选决定）。
static size_t parsePlainList(const String& text, std::vector<Station>& out) {
  out.clear();
  int pos = 0;
  while (pos < (int)text.length()) {
    int nl = text.indexOf('\n', pos);
    if (nl < 0) nl = text.length();
    String line = text.substring(pos, nl);
    pos = nl + 1;
    line.replace("\r", "");
    line.trim();
    if (!line.length()) continue;
    for (;;) {   // 半角 3 个、全角 3 个：全角是 3 字节，必须整字删除
      if (line.startsWith("#") || line.startsWith("!") || line.startsWith("~")) line.remove(0, 1);
      else if (line.startsWith("＃") || line.startsWith("！") || line.startsWith("～")) line.remove(0, 3);
      else break;
      line.trim();
    }
    int sep = -1, sepLen = 1;
    const char* kSep[] = { "|", "｜", ",", "，", "\t" };
    for (uint8_t k = 0; k < 5; k++) {
      int q = line.indexOf(kSep[k]);
      if (q > 0 && (sep < 0 || q < sep)) { sep = q; sepLen = strlen(kSep[k]); }
    }
    if (sep <= 0) continue;
    String name = line.substring(0, sep); name.trim();
    String url = line.substring(sep + sepLen); url.trim();
    if (!url.startsWith("http")) continue;      // 多半是分隔符认错（URL 里带逗号），整行跳过
    if (!name.length()) name = url;
    Station st; st.name = name; st.url = url; st.on = true;
    out.push_back(st);
  }
  return out.size();
}

// 写回池（含 on 标记）→ 重新装载生效列表 → 必要时重连当前台
// ★V0.4.2：按 **URL** 找回当前台。只是勾选/改名/调序时当前台还在，就不重连（否则每存一次断 3 秒）
static bool savePool(String& err) {
  String curUrl;
  Station cs;
  if (radioOn && curStation(cs)) curUrl = cs.url;
  String json = poolToJson();
  if (!saveStationsJson(json, err)) return false;
  loadStations();
  // 列表一改，临时点播就退出（池下标可能已经变了），回到生效列表
  poolCurIdx = -1;
  bool same = false;
  if (curUrl.length()) {
    for (size_t k = 0; k < stations.size(); k++)
      if (stations[k].url == curUrl) { curIdx = (int32_t)k; same = true; break; }
  }
  if (radioOn && !same) stationApply("列表已更新");
  else if (same) mtxRender(true);   // 台位可能换了位置：刷新台位灯
  return true;
}

// 单台编辑页（独立小页面：只带一个台的 name/url，省堆，手机上也比整页表单好用）
static void webEditPage(int32_t idx, const String& msg = "") {
  bool isNew = (idx < 0 || idx >= (int32_t)poolStations.size());
  String h;
  h.reserve(1700);
  h += "<!DOCTYPE html><html><head><meta charset='utf-8'>"
       "<meta name='viewport' content='width=device-width,initial-scale=1'>"
       "<title>编辑电台</title><style>"
       "body{font-family:-apple-system,'Segoe UI',sans-serif;margin:14px auto;max-width:560px;padding:0 10px;color:#222}"
       "input{width:100%;padding:9px;margin:4px 0 14px;border:1px solid #ccc;border-radius:6px;"
       "box-sizing:border-box;font-size:14px}"
       "label{font-size:13px;color:#555}button{padding:9px 18px;border:0;border-radius:6px;"
       "background:#1565c0;color:#fff;font-size:14px}a{color:#1565c0;text-decoration:none}"
       ".msg{background:#e8f5e9;padding:8px;border-radius:6px}.del{color:#c62828;margin-left:14px}"
       "</style></head><body>";
  if (msg.length()) { h += "<p class='msg'>"; h += msg; h += "</p>"; }
  h += "<h3 style='margin:6px 0'>";
  h += isNew ? "新增电台" : "编辑电台 #";
  if (!isNew) h += String((unsigned)(idx + 1));
  h += "</h3><form method='POST' action='/savestation'>"
       "<input type='hidden' name='i' value='";
  h += String((int)idx);
  h += "'><label>名称</label><input type='text' name='nm' value='";
  h += isNew ? String("") : htmlEscape(poolStations[idx].name);
  h += "' placeholder='台名'><label>流地址（MP3 直链）</label><input type='text' name='ur' value='";
  h += isNew ? String("") : htmlEscape(poolStations[idx].url);
  h += "' placeholder='http://example.com/live.mp3'>"
       "<button type='submit'>保存</button>"
       "<a href='/' style='margin-left:12px'>返回列表</a>";
  if (!isNew) {
    h += "<a class='del' href='/delstation?i=";
    h += String((int)idx);
    h += "'>删除该台</a>";
  }
  h += "</form>"
       "<p style='text-align:center;color:#999;font-size:12px;margin:18px 0 10px;line-height:1.75'>"
       "AlphaPi STEM 收音机 <b>" SR_FW_VERSION "</b> · " SR_FW_CHANNEL
       "<br>项目地址：<a href='" SR_PROJECT_URL "' target='_blank' style='color:#90a4ae'>"
       "github.com/shj4588/AlphaPi_STEM-Radio</a></p></body></html>";
  web->send(200, "text/html", h);
}

// 保存后回列表（小页面 + meta 跳转：不占堆）
static void webGotoHome() {
  web->send(200, "text/html", "<meta charset='utf-8'><meta http-equiv='refresh' content='0;url=/'>");
}

static void webSendPage(const String& msg = "") {
  // ★V0.4.2 分块流式：先发头，再边生成边 sendContent，堆占用恒定（见 PageOut 注释）
  web->setContentLength(CONTENT_LENGTH_UNKNOWN);
  web->send(200, "text/html", "");
  PageOut& h = gPage;
  h.buf = "";
  h += "<!DOCTYPE html><html><head><meta charset='utf-8'>"
      "<meta name='viewport' content='width=device-width,initial-scale=1'>"
      "<title>AlphaPi 收音机 " SR_FW_VERSION "</title><style>"
      "body{font-family:-apple-system,'Segoe UI',sans-serif;margin:12px auto;max-width:580px;padding:0 10px;color:#222}"
      "fieldset{margin:10px 0;padding:10px;border:1px solid #ddd;border-radius:8px}"
      "legend{font-weight:600;padding:0 4px}"
      "input[type=text],input[type=password],textarea{width:97%;margin:3px 0;padding:6px;border:1px solid #ccc;border-radius:5px;box-sizing:border-box;font-size:14px}"
      "textarea{font-size:12px;font-family:monospace;line-height:1.45}"
      "button{padding:7px 14px;margin-top:5px;border:0;border-radius:6px;background:#1565c0;color:#fff;font-size:14px}"
      "a{color:#1565c0;text-decoration:none}a:hover{text-decoration:underline}"
      "li{margin:1px 0}.msg{background:#e8f5e9;padding:8px;border-radius:6px}"
      ".st{background:#fffde7;padding:8px;border-radius:6px;line-height:1.8}"
      "small{color:#888}ol{padding-left:22px;margin:4px 0}"
      "button:disabled{background:#bbb}"
      ".r{display:flex;align-items:center;gap:7px;margin:5px 0;line-height:1.6}"
      ".r .cb{width:20px;height:20px;flex:0 0 auto;margin:0}"
      ".ix{min-width:30px;font-size:11px;color:#999;flex:0 0 auto;text-align:right}"
      ".ix.ok{color:#2e7d32;font-weight:600}.ix.bad{color:#c62828;font-weight:600}"
      ".nm{flex:1 1 auto;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;color:#1565c0}"
      ".ed,.dl{flex:0 0 auto;font-size:12px;padding:1px 8px;border:1px solid #cfd8dc;border-radius:10px}"
      ".dl{color:#c62828;border-color:#ffcdd2}"
      "#cnt{color:#1565c0;font-size:16px}"
       ".warn{color:#c62828;font-weight:600;font-size:13px}"
       ".ft{text-align:center;color:#999;font-size:12px;margin:18px 0 10px;line-height:1.75}"
       ".ft a{color:#90a4ae}"
       "</style></head><body>";
  h += "<h2 style='margin:6px 0'>📻 AlphaPi 收音机 <small>" SR_FW_VERSION "</small></h2>";
  if (msg.length()) h += "<p class='msg'>" + msg + "</p>";

  // ---- 状态 ----
  h += "<p class='st'>";
  if (radioOn) {
    h += radioPaused ? "⏸ 暂停" : "▶ 播放";
    h += "｜" + htmlEscape(curName());
    if (poolCurIdx >= 0) h += "（临时点播·不占点阵位）";
    else if (curIdx < (int32_t)stations.size()) h += "（点阵第 " + String((int)curIdx + 1) + " 点）";
  } else h += "⏹ 未播放";
  h += "<br>模式 <b>" + String(uiMode == UI_MODE_VOLUME ? "音量" : "换台") +
       "</b>｜音量 " + String((unsigned)rCoVol) + "/6｜降噪 <b>" + String(nrOn ? "开" : "关") +
       "</b><br>" + (cfgMode ? "热点 " : "") + "IP " +
       (cfgMode ? WiFi.softAPIP().toString() : WiFi.localIP().toString()) +
       "｜RSSI " + String(WiFi.RSSI()) + "dBm｜堆 " + String((unsigned)(ESP.getFreeHeap() / 1024)) + "KB";
  if (cfgMode) h += "<br><b style='color:#c62828'>热点模式</b>：连 <b>" + htmlEscape(WiFi.softAPSSID()) + "</b>（无密码）后访问本页";
  h += "</p>";
  h += "<p>"
       "<a href='/toggle'>" + String(radioPaused ? "▶ 继续" : "⏸ 暂停") + "</a> ｜ "
       "<a href='/prev'>⏮ 上一台</a> ｜ <a href='/next'>⏭ 下一台</a> ｜ "
       "<a href='/mode'>切换 换台/音量</a> ｜ 音量 <a href='/vol?v=" + String((int)rCoVol + 1) + "'>＋</a>"
       "<a href='/vol?v=" + String((int)rCoVol - 1) + "'>－</a></p>";

  // ---- 电台列表（勾选/序号/点播/编辑/删除 全在一栏） ----
  h += "<fieldset><legend>电台列表：生效 <b id='cnt'>";
  h += String((unsigned)stations.size());
  h += "</b> / ";
  h += String((unsigned)poolStations.size());
  h += " 台（上限 ";
  h += String((unsigned)MAX_ACTIVE);
  h += "）<span id='warn' class='warn'></span></legend>";
  h += "<p><small>勾选 = 生效，按勾选顺序占点阵位（第 1 个 = 点 1 = 左上角）；"
       "A/B 只在生效的台之间切换。点名称可直接试听（未勾选也行，但不占点阵位）。</small></p>";
  h += "<form method='POST' action='/seton'>";
  poolListHtml();
  h += "<button type='submit' id='msave'>保存勾选</button> "
       "<a href='/edit?i=-1' style='margin-left:6px'>＋ 新增电台</a>";
  h += " <a href='/radios.json' style='margin-left:6px;font-size:12px'>⬇ JSON</a></form>";
  h += "<script>var MX=";
  h += String((unsigned)MAX_ACTIVE);
  h += ";function cnt(){var c=document.querySelectorAll('input[name=on]'),n=0;"
       "for(var i=0;i<c.length;i++){var ix=c[i].parentNode.querySelector('.ix');"
       "if(c[i].checked){n++;ix.textContent=(n<=MX)?n:'超';"
       "ix.className=(n<=MX)?'ix ok':'ix bad';}else{ix.textContent='';ix.className='ix';}}"
       "document.getElementById('cnt').textContent=n;"
       "var w=document.getElementById('warn'),b=document.getElementById('msave');"
       "if(n>MX){w.textContent='（多 '+(n-MX)+' 个，请取消）';b.disabled=true;}"
       "else if(n==0){w.textContent='（至少勾 1 个）';b.disabled=true;}"
       "else{w.textContent='';b.disabled=false;}}"
       "var cc=document.querySelectorAll('input[name=on]');"
       "for(var i=0;i<cc.length;i++)cc[i].onchange=cnt;cnt();"
       "</script></fieldset>";

  // ---- 批量粘贴新增（追加，不覆盖） ----
  h += "<fieldset><legend>批量粘贴新增（一行一条：名称,URL）</legend>"
       "<form method='POST' action='/addplain'>"
       "<textarea name='t' style='height:120px' placeholder='上海经典音乐,http://example.com/a.mp3&#10;北京交通,http://example.com/b.mp3'></textarea>"
       "<button type='submit'>追加到列表</button></form>"
       "<p><small>只追加、不覆盖；URL 已存在会自动跳过。全角「，」「｜」也认。"
       "新增的台在已勾满 25 个时默认不勾，去上面勾一下即可。</small></p></fieldset>";

  // ---- JSON ----
  h += "<fieldset><legend>JSON 批量导入（替换整池）</legend>"
       "<form method='POST' action='/save'><textarea name='json' placeholder='{\"radios\":[{\"name\":\"台名\",\"url\":\"http://...\",\"on\":true}]}'>"
       "</textarea><button type='submit'>导入文本</button></form>"
       "<form method='POST' action='/upload' enctype='multipart/form-data'><input type='file' name='f'>"
       "<button type='submit'>上传文件</button></form>"
       "<p><small>兼容 R1 MediaServer 的 radios.json；没有 on 字段默认启用。</small> ｜ "
       "<a href='/radios.json'>⬇ 下载当前 JSON</a></p></fieldset>";

  // ---- 音频 ----
  h += "<fieldset><legend>音频</legend>"
       "<p>降噪（= 增益 + 静音段）：<b>";
  h += nrOn ? "开" : "关（原声直出）";
  h += "</b> — <a href='/gate?on=";
  h += nrOn ? "0" : "1";
  h += "'>";
  h += nrOn ? "关闭降噪（听原声）" : "开启降噪";
  h += "</a></p>"
       "<p><small><b>开</b>：① 压限 + 自适应补偿，有声段抬 10~13dB 掩蔽量化嘶声；"
       "② 停顿门把 6LSB 以下的残余压掉，句间停顿变黑。<br>"
       "<b>关</b>：两样全不做，PCM 原声直出（没有任何增益，音量会明显小一截，"
       "但能听最原始的声音，用来判断到底是不是增益把底噪一起放大了）。</small></p></fieldset>";

  // ---- WiFi ----
  h += "<fieldset><legend>WiFi（STA，保存后重启）</legend>"
       "<form method='POST' action='/savewifi'>"
       "SSID<br><input type='text' name='ssid' value='" + htmlEscape(wifiSsid) + "'>"
       "密码<br><input type='password' name='pass' placeholder='留空 = 不修改'>"
       "<button type='submit'>保存并重启</button></form>"
       "<p><small>当前 " + htmlEscape(WiFi.SSID()) + " ｜ <a href='/scanwifi'>扫描附近 WiFi</a></small></p></fieldset>";

  // ---- 系统 ----
  h += "<fieldset><legend>系统</legend><a href='/reboot'>重启设备</a>";
  if (cfgMode) h += " ｜ <a href='/apoff'>关闭热点 → 正常播放模式</a>";
  h += "</fieldset>";

  // ---- 页脚：版本 / 项目地址 ----
  h += "<p class='ft'>AlphaPi STEM 收音机 <b>" SR_FW_VERSION "</b> · " SR_FW_CHANNEL
       "<br>项目地址：<a href='" SR_PROJECT_URL "' target='_blank'>github.com/shj4588/AlphaPi_STEM-Radio</a></p>";
  h += "</body></html>";
  h.flushAll();     // 冲出剩余缓冲 + 结束 chunked
}

static String uploadJson;   // multipart 文件接收缓冲

static void webSetupRoutes() {
  web->on("/", []() { webSendPage(); });
  web->on("/play", []() {
    radioStart(web->arg("i").toInt());
    webSendPage("已切台：" + curName());
  });
  web->on("/prev", []() { radioStart(curIdx - 1); webSendPage("上一台：" + curName()); });
  // 点播：池下标。已勾选 → 正常换台（占点阵位、A/B 可续）；未勾选 → 临时点播（不占位、不进 A/B）
  web->on("/playp", []() {
    int i = web->arg("i").toInt();
    if (i < 0 || i >= (int)poolStations.size()) { webSendPage("没有这个台"); return; }
    int act = -1;
    for (size_t k = 0; k < stations.size(); k++)
      if (stations[k].url == poolStations[i].url && stations[k].name == poolStations[i].name) { act = (int)k; break; }
    if (act >= 0) {
      radioStart(act);
      webSendPage("已切台：" + poolStations[i].name);
      return;
    }
    poolCurIdx = i;
    radioOn = true;
    radioPaused = false;
    stationApply("点播（未勾选）");
    webSendPage("点播：" + poolStations[i].name + "（未勾选，不占点阵位；按 A/B 回生效台）");
  });
  web->on("/next", []() { radioStart(curIdx + 1); webSendPage("下一台"); });
  web->on("/toggle", []() { radioTogglePause(); webSendPage(); });
  web->on("/mode", []() {
    toggleUiMode();
    webSendPage(String("模式 → ") + (uiMode == UI_MODE_VOLUME ? "音量（A 减 / B 加）" : "换台（A/B 上下台）"));
  });
  web->on("/vol", []() {
    volSet(web->arg("v").toInt());
    webSendPage("音量 " + String((unsigned)rCoVol) + "/6" + (rCoVol ? "" : "（静音）"));
  });
  web->on("/gate", []() {
    nrOn = web->arg("on").toInt() != 0;
    if (!nrOn) { gateEnv = 0; gateGainQ8 = 256; dynEnv = 0; dynGainQ8 = 256; }
    gateOn = nrOn;                  // 总开关关掉时子开关也归位，避免再开时状态错乱
    saveUiPrefs();
    webSendPage(nrOn ? "降噪已开启：压限补偿 + 停顿门"
                     : "降噪已关闭：原声直出，无任何增益（音量会小一截，属正常）");
  });
  web->on("/radios.json", []() {
    // 直接导出**全池**（带 on 标记），这样换设备/备份再导入能完整还原
    String json = poolToJson();
    if (poolStations.empty()) {
      prefsRadio.begin("radio", true);
      const int n = prefsRadio.getInt("stj_n", 0);
      if (n > 0 && n <= STJ_CHUNK_MAX)
        for (int i = 0; i < n; i++) json += prefsRadio.getString(("stj_c" + String(i)).c_str(), "");
      prefsRadio.end();
    }
    web->send(200, "application/json", json);
  });
  // 整池保存（电台管理表单也用这个入口：JS 把每行拼成 JSON 放进隐藏字段 json）
  web->on("/save", HTTP_POST, []() {
    String err;
    String j = web->arg("json");
    j.trim();
    std::vector<Station> parsed;
    if (!j.length() || parseStationsJson(j, parsed) == 0) { webSendPage("保存失败：没解析到任何电台"); return; }
    int onCnt = 0;
    for (auto& p : parsed) if (p.on) onCnt++;
    if (onCnt == 0) { webSendPage("保存失败：至少要勾选 1 个电台"); return; }
    if (saveStationsJson(j, err)) {
      loadStations();
      if (radioOn) stationApply("列表已更新");
      String m = "已保存：共 " + String((unsigned)poolStations.size()) + " 个，生效 " +
                 String((unsigned)stations.size()) + " 个";
      if (onCnt > (int)MAX_ACTIVE)
        m += "。⚠️ 勾了 " + String(onCnt) + " 个，超过 25，只前 25 个生效";
      webSendPage(m);
    } else webSendPage("保存失败：" + err);
  });
  web->on("/upload", HTTP_POST, []() {
    String err;
    std::vector<Station> parsed;
    if (parseStationsJson(uploadJson, parsed) == 0) { webSendPage("上传失败：没解析到任何电台"); uploadJson = ""; return; }
    if (saveStationsJson(uploadJson, err)) {
      loadStations();
      if (radioOn) stationApply("列表已更新");
      webSendPage("上传成功：池 " + String((unsigned)poolStations.size()) + " 个，生效 " +
                  String((unsigned)stations.size()) + " 个");
    } else webSendPage("上传失败：" + err);
    uploadJson = "";
  }, []() {
    HTTPUpload& up = web->upload();
    if (up.status == UPLOAD_FILE_START) {
      uploadJson = "";
      uploadJson.reserve(32 * 1024);
    } else if (up.status == UPLOAD_FILE_WRITE) {
      if (uploadJson.length() < 30 * 1024) uploadJson.concat((const char*)up.buf, up.currentSize);
    } else if (up.status == UPLOAD_FILE_END) {
      Serial.printf("[WEB] 文件接收完成 %u B\n", (unsigned)uploadJson.length());
    }
  });
  // 勾选保存：勾选框 name='on' value=池下标（最多 25 个）
  web->on("/seton", HTTP_POST, []() {
    std::vector<uint8_t> sel(poolStations.size(), 0);
    int cnt = 0;
    int n = web->args();
    for (int i = 0; i < n; i++) {
      if (web->argName(i) != "on") continue;
      int idx = web->arg(i).toInt();
      if (idx >= 0 && idx < (int)poolStations.size() && !sel[idx]) { sel[idx] = 1; cnt++; }
    }
    if (cnt == 0) { webSendPage("至少要勾选 1 个电台"); return; }
    if (cnt > (int)MAX_ACTIVE) {
      webSendPage("勾选了 " + String(cnt) + " 个，超过上限 " + String((unsigned)MAX_ACTIVE) +
                  " → 请再取消 " + String(cnt - (int)MAX_ACTIVE) + " 个");
      return;
    }
    for (size_t i = 0; i < poolStations.size(); i++) poolStations[i].on = sel[i] != 0;
    String err;
    if (savePool(err))
      webSendPage("已保存：生效 " + String((unsigned)stations.size()) + " 个（点阵按勾选顺序分配位置）");
    else webSendPage("保存失败：" + err);
  });
  web->on("/edit", []() { webEditPage(web->arg("i").toInt()); });
  web->on("/savestation", HTTP_POST, []() {
    int i = web->arg("i").toInt();
    String nm = web->arg("nm"); nm.trim();
    String ur = web->arg("ur"); ur.trim();
    if (!ur.startsWith("http")) { webEditPage(i, "URL 必须以 http:// 或 https:// 开头"); return; }
    if (!nm.length()) nm = ur;
    if (i < 0 || i >= (int)poolStations.size()) {
      int onCnt = 0;
      for (auto& s : poolStations) if (s.on) onCnt++;
      Station st;
      st.name = nm; st.url = ur; st.on = (onCnt < (int)MAX_ACTIVE);
      poolStations.push_back(st);
      Serial.printf("[WEB] 新增电台 %s（%s）\n", nm.c_str(), st.on ? "已勾选" : "未勾选：已满 25");
    } else {
      poolStations[i].name = nm;
      poolStations[i].url = ur;
      Serial.printf("[WEB] 修改电台 #%d → %s\n", i + 1, nm.c_str());
    }
    String err;
    if (!savePool(err)) { webEditPage(i, "保存失败：" + err); return; }
    webGotoHome();
  });
  web->on("/delstation", []() {
    int i = web->arg("i").toInt();
    if (i >= 0 && i < (int)poolStations.size()) {
      String gone = poolStations[i].name;
      poolStations.erase(poolStations.begin() + i);
      String err;
      if (!savePool(err)) { webEditPage(i, "删除失败：" + err); return; }
      Serial.printf("[WEB] 删除电台 %s\n", gone.c_str());
    }
    webGotoHome();
  });

  // 批量粘贴追加：不覆盖已有项，URL 重复跳过；勾满 25 个后新增的默认不勾
  web->on("/addplain", HTTP_POST, []() {
    std::vector<Station> parsed;
    size_t n = parsePlainList(web->arg("t"), parsed);
    if (!n) {
      webSendPage("追加失败：一行要写成「名称,URL」，且 URL 必须以 http 开头");
      return;
    }
    int onCnt = 0;
    for (auto& s : poolStations) if (s.on) onCnt++;
    size_t added = 0, dup = 0, skipped = 0;
    for (auto& st : parsed) {
      bool exists = false;
      for (auto& p : poolStations) if (p.url == st.url) { exists = true; break; }
      if (exists) { dup++; continue; }
      if (st.url.length() < 10) { skipped++; continue; }
      st.on = (onCnt < (int)MAX_ACTIVE);
      if (st.on) onCnt++;
      poolStations.push_back(st);
      added++;
    }
    if (!added) {
      webSendPage("没有新增：重复 " + String((unsigned)dup) + " 个，格式不对 " + String((unsigned)skipped) + " 个");
      return;
    }
    String err;
    if (!savePool(err)) { webSendPage("追加失败：" + err); return; }
    webSendPage("已新增 " + String((unsigned)added) + " 个" +
                (dup ? "（跳过重复 " + String((unsigned)dup) + " 个）" : "") +
                "；当前生效 " + String((unsigned)stations.size()) + " 个");
  });
  web->on("/savewifi", HTTP_POST, []() {
    String s = web->arg("ssid"), p = web->arg("pass");
    if (s.length()) {
      Preferences pr;
      pr.begin("cfg", false);
      pr.putString("ssid", s);
      if (p.length()) pr.putString("pass", p);
      pr.end();
      web->send(200, "text/html", "<meta charset='utf-8'><p>WiFi 已保存，重启中…（热点会关闭，改连目标 WiFi）</p>");
      delay(800);
      ESP.restart();
    } else webSendPage("SSID 不能为空");
  });
  web->on("/scanwifi", []() {
    int n = WiFi.scanNetworks();
    String h = "<meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'>"
               "<h3>附近 WiFi（" + String(n) + "）</h3><ul>";
    for (int i = 0; i < n; i++) {
      h += "<li>" + htmlEscape(WiFi.SSID(i)) + " <small>" + String(WiFi.RSSI(i)) + " dBm " +
           (WiFi.encryptionType(i) == WIFI_AUTH_OPEN ? "开放" : "加密") + "</small></li>";
    }
    h += "</ul><p><a href='/'>返回</a></p>";
    WiFi.scanDelete();
    web->send(200, "text/html", h);
  });
  web->on("/apoff", []() {
    web->send(200, "text/html", "<meta charset='utf-8'><p>关闭热点，重启为正常播放模式…</p>");
    delay(600);
    ESP.restart();
  });
  web->on("/reboot", []() {
    web->send(200, "text/html", "<meta charset='utf-8'><p>重启中…</p>");
    delay(600);
    ESP.restart();
  });
  web->onNotFound([]() { webSendPage(); });
}

// ★V0.4.0 WebServer 改成**常驻**：以前只有配网门户才 new，STA 正常播放时 80 端口根本没监听，
// 所以「用手机浏览器访问设备 IP 管理电台」在正常模式下是打不开的（这也是之前扫不到设备的原因）。
// 现在 STA 连上后也启动，http://设备IP/ 或 http://alphapi-radio.local/ 随时可进后台。
static bool webStarted = false;
static void webEnsure() {
  if (!web) { web = new WebServer(80); webSetupRoutes(); }
  if (!webStarted) { web->begin(); webStarted = true; }
}

static void cfgStart() {
  if (cfgMode) return;
  WiFi.mode(WIFI_AP_STA);
  String mac = WiFi.macAddress();
  mac.replace(":", "");
  String ap = "AlphaPi-Radio-" + mac.substring(8);
  WiFi.softAP(ap.c_str());
  webEnsure();
  cfgMode = true;
  Serial.printf("[CFG] 配网门户开启：连 AP \"%s\" → http://%s/\n", ap.c_str(), WiFi.softAPIP().toString().c_str());
  mtxBrief(MTX_P_WIFI_ON);
  mtxSt = MTX_ST_WIFI;       // 门户模式常显"联网等待"菱形
  mtxBoxUntil = 0;
  mtxRender(true);
}

static void cfgStop() {
  if (!cfgMode) return;
  if (web) { web->stop(); delete web; web = nullptr; }
  webStarted = false;
  cfgMode = false;
  WiFi.softAPdisconnect(true);
  WiFi.mode(WIFI_STA);
  WiFi.setSleep(false);
  WiFi.begin(wifiSsid.c_str(), wifiPass.c_str());
  Serial.println("[CFG] 配网门户关闭，回 STA");
}

// ================== 按键 ==================
// V0.1.8 交互（三合一）：
//   C 单击      = 切换操作模式：换台 ↔ 音量（点阵常驻显示当前模式）
//   C 长按 0.8s = 退出收音机 → 回开机菜单 T/R/P，等待重新选功能
//   换台模式：A 单击上一台 / B 单击下一台；A/B 长按 0.6s 起**连发**（每 500ms 一台）
//   音量模式：A 音量-1 / B 音量+1（0~6，0=静音）；长按同样连发（每 220ms 一档）
//   暂停功能已取消（C 单击改为切模式）；串口空格仍保留暂停用于调试。
// 旧的"A 长按 2s 配网"已改为**开机时按住 A**（见 setup）；"B 长按切预滚"已移除（保留串口 b）。
static bool btnCHeld = false, btnAHeld = false, btnBHeld = false;
static bool btnCLong = false, btnALong = false, btnBLong = false;   // 长按已触发（松手不再算单击）
static uint32_t btnCAt = 0, btnAAt = 0, btnBAt = 0, btnARepAt = 0, btnBRepAt = 0;
static const uint32_t LONG_MS = 800;        // C 长按阈值
static const uint32_t REP_LONG_MS = 600;    // A/B 长按阈值（进入连发）
static const uint32_t REP_STATION_MS = 500; // 连发换台间隔（每台要重建 HTTP 连接，别太快）
static const uint32_t REP_VOL_MS = 220;     // 连发调音量间隔
static const uint32_t REP_FIRST_MS = 450;   // 长按后第一发的延迟

static void toggleUiMode() {
  uiMode = (uiMode == UI_MODE_VOLUME) ? UI_MODE_STATION : UI_MODE_VOLUME;
  saveUiPrefs();
  if (uiMode == UI_MODE_STATION && !radioPaused) {
    mtxSt = MTX_ST_PLAY;       // 切回换台模式时亮 3 秒，让你看清当前台在哪个点
    mtxAt = millis();
  }
  mtxRender(true);
  Serial.printf("[UI] 模式 → %s（A/B = %s）\n", uiMode == UI_MODE_VOLUME ? "音量" : "换台",
                uiMode == UI_MODE_VOLUME ? "A 减 / B 加" : "上一台/下一台");
}

static void actA() {
  // 音量模式：A = 减（V0.4.2 按用户习惯对调：A 减 B 加）
  if (uiMode == UI_MODE_VOLUME) { volSet((int)rCoVol - 1); return; }
  if (poolCurIdx >= 0) { poolCurIdx = -1; radioStart(curIdx); return; }   // 退出临时点播，回生效列表
  radioStart(curIdx - 1);
}
static void actB() {
  if (uiMode == UI_MODE_VOLUME) { volSet((int)rCoVol + 1); return; }
  if (poolCurIdx >= 0) { poolCurIdx = -1; radioStart(curIdx); return; }
  radioStart(curIdx + 1);
}

static void pollButtons() {
  uint32_t now = millis();

  // ★上电屏蔽 700ms：实测（[BTN] 诊断）复位瞬间 B 线会读到几十 ms 的高电平，
  //   按"单击"判定会误切一台（之前的"没人按却自己换台"就是它）。屏蔽期内的电平变化只打印不动作。
  static uint32_t firstAt = 0;
  if (!firstAt) firstAt = now;
  bool blocked = (now - firstAt < 700);

  // ★V0.4.0 诊断：打印按键线的原始电平变化（排查"没人按却自己切台/切模式"）
  {
    static uint8_t lastBits = 0xFF;
    uint8_t bits = (uint8_t)((digitalRead(BTN_C_PIN) ? 1 : 0) | (digitalRead(BTN_A_PIN) ? 2 : 0) |
                             (digitalRead(BTN_B_PIN) ? 4 : 0));
    if (bits != lastBits) {
      lastBits = bits;
      Serial.printf("[BTN] C=%d A=%d B=%d (bit%d)%s\n", (bits & 1) ? 1 : 0, (bits & 2) ? 1 : 0,
                    (bits & 4) ? 1 : 0, (int)bits, blocked ? " [屏蔽期忽略]" : "");
    }
  }
  if (blocked) return;   // 屏蔽期直接不动作（状态保持初值，屏蔽结束后重新从按下沿计）

  // ---- C：单击切换换台/音量模式，长按退出收音机回开机菜单 ----
  bool c = digitalRead(BTN_C_PIN);
  if (c && !btnCHeld) { btnCHeld = true; btnCAt = now; btnCLong = false; }
  else if (!c && btnCHeld) {
    btnCHeld = false;
    uint32_t held = now - btnCAt;
    if (!btnCLong && held > 30 && held < LONG_MS) toggleUiMode();   // 短按：切模式
  }
  if (btnCHeld && !btnCLong && now - btnCAt >= LONG_MS) {
    btnCLong = true;
    radioExit();                                                    // 长按：回主菜单
  }

  // ---- A ----
  bool a = digitalRead(BTN_A_PIN);
  if (a && !btnAHeld) { btnAHeld = true; btnAAt = now; btnALong = false; btnARepAt = now + REP_FIRST_MS; }
  else if (!a && btnAHeld) {
    btnAHeld = false;
    uint32_t held = now - btnAAt;
    if (!btnALong && held > 30 && held < REP_LONG_MS) actA();
  }
  if (btnAHeld && !btnALong && now - btnAAt >= REP_LONG_MS) {
    btnALong = true;                       // 进入连发（松手前每 REP_* 一发）
    btnARepAt = now;
  }
  if (btnAHeld && btnALong && (int32_t)(now - btnARepAt) >= 0) {
    actA();
    btnARepAt = now + ((uiMode == UI_MODE_VOLUME) ? REP_VOL_MS : REP_STATION_MS);
  }

  // ---- B ----
  bool b = digitalRead(BTN_B_PIN);
  if (b && !btnBHeld) { btnBHeld = true; btnBAt = now; btnBLong = false; btnBRepAt = now + REP_FIRST_MS; }
  else if (!b && btnBHeld) {
    btnBHeld = false;
    uint32_t held = now - btnBAt;
    if (!btnBLong && held > 30 && held < REP_LONG_MS) actB();
  }
  if (btnBHeld && !btnBLong && now - btnBAt >= REP_LONG_MS) {
    btnBLong = true;
    btnBRepAt = now;
  }
  if (btnBHeld && btnBLong && (int32_t)(now - btnBRepAt) >= 0) {
    actB();
    btnBRepAt = now + ((uiMode == UI_MODE_VOLUME) ? REP_VOL_MS : REP_STATION_MS);
  }
}

// ================== setup / loop ==================
static uint32_t staStartAt = 0;

static void connectWifi() {
  Preferences pr;
  pr.begin("cfg", true);
  wifiSsid = pr.getString("ssid", "");
  wifiPass = pr.getString("pass", "");
  pr.end();
  if (!wifiSsid.length()) {
    Serial.println("[WiFi] 无配置 → 配网门户");
    return;
  }
  WiFi.mode(WIFI_STA);
  WiFi.setSleep(false);
  WiFi.begin(wifiSsid.c_str(), wifiPass.c_str());
  staStartAt = millis();
  Serial.printf("[WiFi] 连接 %s …\n", wifiSsid.c_str());
}

static void radioSetup() {
  Serial.begin(115200);
  delay(300);
  Serial.println("\n=== AlphaPi_Stem_Radio " SR_FW_VERSION " (ESP32-C3) ===");
  Serial.printf("[MEM] 启动堆 %u KB\n", (unsigned)(ESP.getFreeHeap() / 1024));

  pinMode(BTN_C_PIN, INPUT_PULLDOWN);
  pinMode(BTN_A_PIN, INPUT_PULLDOWN);
  pinMode(BTN_B_PIN, INPUT_PULLDOWN);

  // ★V0.4.0 开机按住 A = 热点配置模式：只开 AP + Web 后台，不连 STA。
  // 用途：现场没有 WiFi / 换了路由器 / 要改电台，不需要先猜设备 IP 就能进门户。
  // 检测必须放在耗时的初始化之前，否则用户要按好几秒才有反应。
  bool bootAp = false;
  {
    delay(80);                                   // 等上电抖动 + 外部下拉稳定
    if (digitalRead(BTN_A_PIN)) {
      bootAp = true;
      Serial.println("[CFG] 检测到开机按住 A → 热点配置模式（松开 A 继续启动）");
      uint32_t t0 = millis();
      while (digitalRead(BTN_A_PIN) && millis() - t0 < 8000) delay(20);
    }
  }

  dlFifo = (uint8_t*)malloc(DL_SIZE);
  cmpBuf = (uint8_t*)malloc(CMP_SIZE);
  if (!dlFifo || !cmpBuf) {
    Serial.println("[MEM] ⚠️ 音频缓冲分配失败，停机");
    while (true) delay(1000);
  }

  coUart.setRxBufferSize(2048);
  coUart.begin(460929, SERIAL_8N1, 9, 8);
  loadStations();
  loadUiPrefs();

  // ★V0.0.6 单核 C3 的优先级必须按"关键路径"排，不能都给 5：
  // 旧配置 pump=5 / decode=5 / net=4 —— 网络读 socket 排在最低，被两个 prio5 反复抢占，
  // lwIP 接收窗口填满后服务端停推 → cmp 环 30 秒被吃空 → dl 归零 → 断供卡顿（V0.0.5 实测）。
  // 现在：pump 6（6.67ms 硬节拍）> net 5（必须及时排空 socket）> decode 3（纯计算，让路）。
  xTaskCreate(pumpTaskFunc, "dlpump", 4096, nullptr, 6, nullptr);
  xTaskCreate(netTaskFunc, "radionet", 8192, nullptr, 5, nullptr);
  xTaskCreate(decoderTaskFunc, "decode", 12288, nullptr, 3, nullptr);

  if (bootAp) {
    cfgStart();      // AP + Web 后台；用户在页面里配 STA / 改电台，保存后重启即回正常模式
  } else {
    connectWifi();
  }

  // 开机点阵：菱形 = 联网等待；连上后打方框 0.8s 再熄灭（见 loop 的 mdns 分支）
  mtxSt = MTX_ST_WIFI;
  memset(mtxLastPat, 0, 25);
  mtxSend(MTX_P_THINK);
  Serial.println("A/B 单击=换台(或音量±) 长按=快速连发 | C 单击=切换台/音量模式 C 长按=退出回主菜单 | 开机按住A=热点配置 | 串口: l列表 n/p换台 空格暂停 m切模式 +/-音量 r重载 b预滚 g压限 c降噪开关 s插值 i信息");
}

static void radioLoop() {
  pollButtons();
  if (web) web->handleClient();

  // ★V0.4.2 台位灯不再闪：缓冲/换台期间常亮（以前闪，熄灭的那一下正好落在换台完成瞬间，
  //   看上去像"这个台是空的"，反而看不出到底调到了第几个台）。开播后常亮 3 秒再熄灭。
  {
    static uint32_t lastMtx = 0;
    if (millis() - lastMtx >= 60) {
      lastMtx = millis();
      if (mtxSt == MTX_ST_PLAY && millis() - mtxAt > 3000) {
        mtxSt = MTX_ST_IDLE;
        mtxRender(true);
      } else {
        mtxRender();
      }
    }
  }

  // 音量改动防抖落 NVS：连发时 220ms 一档，不能每次都写 flash
  if (volDirty && millis() - volDirtyAt > 1500) {
    volDirty = false;
    saveUiPrefs();
  }

  // 心跳（每 10s）：证明 loop 活着，顺带看管道水位、真实送出速率与解码效率
  static uint32_t hbAt = 0, hbSent = 0, hbFrames = 0, hbIn = 0, hbOut = 0;
  if (millis() - hbAt > 10000) {
    uint32_t nowHb = millis();
    uint32_t dtms = (hbAt && nowHb - hbAt >= 5000) ? (nowHb - hbAt) : 0;   // 首次/换台后不给假速率
    // ★计数器会被 startDlPlay()/换台归零，直接相减会无符号下溢（曾打印"发418865kB/s"），
    //   这里做安全差值：新值小于旧值 ⇒ 视为刚归零，本窗口计 0。
    uint32_t dSent   = (dlSentTotal >= hbSent)   ? (dlSentTotal - hbSent)   : 0;
    uint32_t dFrames = (decFrames   >= hbFrames) ? (decFrames   - hbFrames) : 0;
    uint32_t dIn     = (decInBytes  >= hbIn)     ? (decInBytes  - hbIn)     : 0;
    uint32_t dOut    = (decOutBytes >= hbOut)    ? (decOutBytes - hbOut)    : 0;
    hbAt = nowHb;
    hbSent = dlSentTotal;
    hbFrames = decFrames;
    hbIn = decInBytes;
    hbOut = decOutBytes;
    Serial.printf("[HB] %s | cmp %u/%uB dl %u/%uB 发%.1fkB/s | 帧%.1f/s 帧长%.0fB 出/入%.2f over=%lu 堆 %uKB pre%ums\n",
                  radioOn ? (radioPaused ? "暂停" : (dlActive ? "播放中" : "缓冲中")) : "停止",
                  (unsigned)cmpAvail(), (unsigned)CMP_SIZE,
                  (unsigned)dlAvail(), (unsigned)DL_SIZE,
                  dtms ? (float)dSent * 1000.0f / (float)dtms / 1024.0f : 0.0f,
                  dtms ? (float)dFrames * 1000.0f / (float)dtms : 0.0f,
                  dFrames ? (float)dIn / (float)dFrames : 0.0f,
                  dIn ? (float)dOut / (float)dIn : 0.0f,
                  (unsigned long)dlOver, (unsigned)(ESP.getFreeHeap() / 1024), (unsigned)preMs);
    // V0.1.8 电平诊断：峰值/均值都是相对满幅 32000 的百分比（压限之后）。
    //   · 峰值稳定在 ~92% 且削顶为 0 ⇒ 补偿增益收敛到位
    //   · 削顶计数持续增长 ⇒ 瞬态漏过去了，说明压限的启动还不够快
    if (lvlCnt) {
      uint32_t pk = lvlPeak * 100u / 32000u;
      uint32_t av = (lvlSum / lvlCnt) * 256u * 100u / 32000u;
      // 自适应补偿：把实测峰值拉向满幅 92%（29.4k），每窗口只走 1/4 ⇒ 必然收敛且听不到音量跳变
      if (nrOn && dynOn && lvlPeak > 2000) {
        uint32_t tgt = (dynMode == 2) ? 30600u : (dynMode ? 30000u : 28600u);   // 极限 95.6% / 强力 94% / 标准 89%
        int32_t wantQ8 = (int32_t)((tgt * 256u) / lvlPeak);
        int32_t nextQ8 = (int32_t)(((int64_t)dynMakeQ8 * wantQ8) >> 8);
        if (nextQ8 < 128) nextQ8 = 128;        // -6dB 下限
        int32_t mkCap = (dynMode == 2) ? 2600 : (dynMode ? 1800 : 1150);   // 标准 +13 / 强力 +18 / 极限 +20dB
        if (nextQ8 > mkCap) nextQ8 = mkCap;
        int32_t diff = nextQ8 - dynMakeQ8;
        int32_t quarter = dynMakeQ8 >> 2;
        int32_t sh = (diff > quarter || diff < -quarter) ? 1 : 2;   // 差得远走 1/2，接近了走 1/4（少跳音量）
        dynMakeQ8 += diff >> sh;
      }
      // 日志要打「实际生效的总增益」而不是补偿设定值：V0.1.8 曾无条件打印 dynMakeQ8，
      // 压限关掉后那个数字还停在 +7/+8dB，看起来像没生效（纯显示 bug，音频已切换）。
      bool on; int32_t mkQ8, compQ8, effQ8; int8_t rdb; bool knee; uint8_t mode2; bool gate;
      noInterrupts();
      on = (nrOn && dynOn); mkQ8 = dynMakeQ8; compQ8 = dynGainQ8; rdb = rawDb; knee = softKnee;
      mode2 = dynMode; gate = nrOn;
      interrupts();
      effQ8 = on ? (int32_t)(((int64_t)compQ8 * mkQ8) >> 8) : (int32_t)RAW_GAIN_Q8[rdb + 12];
      char cb[12], eb[12];
      fmtDb(cb, sizeof(cb), on ? q8ToDb10(mkQ8) : 0);
      fmtDb(eb, sizeof(eb), q8ToDb10(effQ8));
      // 静默段电平（LSB）：1 LSB = 256 个 int16 单位（量化那步是 (v+128)>>8）
      uint32_t qRatio = lvlCnt ? (lvlQuietCnt * 100u / lvlCnt) : 0;
      uint32_t qAvg = lvlQuietCnt ? (lvlQuietSum / lvlQuietCnt) : 0;
      uint32_t qLsb10 = (qAvg * 10u) / 256u;
      // 门的实际作用量：压下去的样本占比 / 平均增益 / 包络峰值（LSB）
      int32_t gAvgQ8 = gateCnt ? (int32_t)(gateGainSum / (int64_t)gateCnt) : 256;
      uint32_t gAttPct = gateCnt ? (gateAtt * 100u / gateCnt) : 0;
      uint32_t envLsb10 = (gateEnvMax * 10u) / 256u;
      char gb[12];
      fmtDb(gb, sizeof(gb), q8ToDb10(gAvgQ8));
      // ★V0.2.3 语音段 SNR：量化噪声恒为 1LSB（RMS=0.29LSB=74 个 int16 单位），均值百分比 ×320 = int16 单位
      //   这个数字才是"有声音时能不能听到底噪"的直接指标；安静段的电平高低对它没有影响。
      uint32_t actPct = lvlActCnt ? ((lvlActSum / lvlActCnt) * 256u * 100u / 32000u) : 0;
      float rmsU = (float)actPct * 320.0f;                 // 有声段均值 → int16 单位
      float snr = (rmsU > 74.0f) ? (20.0f * log10f(rmsU / 74.0f)) : 0.0f;
      Serial.printf("[LVL] 峰值 %u%%  均值 %u%%  有声 %u%%  SNR≈%.0fdB  削顶 %lu/%lu | %s %s 补偿 %s 实际 %s | 降噪 %s 门压%u%% 门均%s 包络 %u.%uLSB | 静默 %u%% 底噪 %u.%uLSB\n",
                    (unsigned)pk, (unsigned)av, (unsigned)actPct, (double)snr,
                    (unsigned long)lvlClip, (unsigned long)lvlCnt,
                    on ? (mode2 == 0 ? "标准" : (mode2 == 1 ? "强力" : "极限")) : "直通",
                    on ? "-" : (knee ? "软膝" : "硬削"),
                    cb, eb,
                    gate ? "开" : "关（原声）",
                    (unsigned)gAttPct, gb,
                    (unsigned)(envLsb10 / 10), (unsigned)(envLsb10 % 10),
                    (unsigned)qRatio, (unsigned)(qLsb10 / 10), (unsigned)(qLsb10 % 10));
      lvlPeak = 0; lvlSum = 0; lvlCnt = 0; lvlClip = 0;
      lvlQuietSum = 0; lvlQuietCnt = 0; lvlActSum = 0; lvlActCnt = 0;
      gateCnt = 0; gateAtt = 0; gateGainSum = 0; gateEnvMax = 0;
    }
  }

  // WiFi 联机管理
  static bool mtxNetShown = false;
  if (!wifiSsid.length() && !cfgMode && millis() > 3000) {
    cfgStart();   // 无配置：3s 后自动开门户
  } else if (wifiSsid.length() && WiFi.status() == WL_CONNECTED) {
    static bool mdnsOk = false;
    if (!mdnsOk) {
      mdnsOk = MDNS.begin("alphapi-radio");
      webEnsure();   // ★V0.4.0 STA 模式也开后台：手机浏览器随时能进
      mtxBoxUntil = millis() + 800;   // 连接成功：方框确认，0.8s 后自动消失
      mtxRender(true);
      Serial.printf("[WiFi] 已连接 %s IP=%s mDNS=%s | 后台 http://%s/\n", wifiSsid.c_str(),
                    WiFi.localIP().toString().c_str(), mdnsOk ? "alphapi-radio.local" : "失败",
                    WiFi.localIP().toString().c_str());
      if (!radioOn && stations.size()) radioStart(0);   // 开机自动开播第一台
      mtxNetShown = false;
    }
  } else if (wifiSsid.length() && WiFi.status() != WL_CONNECTED && !cfgMode) {
    if (staStartAt && millis() - staStartAt > 20000) {
      Serial.println("[WiFi] 20s 未连上 → 配网门户");
      cfgStart();
    }
  }
  if (cfgMode && WiFi.status() == WL_CONNECTED && !mtxNetShown) { mtxNetShown = true; }

  // 起播门槛：radioOn 且未暂停且没开播 → 缓冲够就推头
  if (radioOn && !radioPaused && !dlActive && startPlayArmed) {
    startPlayArmed = false;
    startPlayWhenReady();
  }
  // 换台/恢复后由 stationApply 布防（简化：这里检测"场内在途为空且缓冲在涨"自动布防）
  if (radioOn && !radioPaused && !dlActive && cmpAvail() > (uint32_t)MS2B(600) &&
      (int32_t)(millis() - dlFailCooldownUntil) >= 0) {
    startPlayArmed = true;
  }

  // 缓冲停滞看板（V0.0.2）：缓冲超 30s 无进展 → 显示断流 X，不留僵尸菱形；
  // 恢复播放时 startPlayWhenReady 会用 MUSIC 图标覆盖，换台时 stationApply 重发 THINK
  static uint32_t bufStallAt = 0;
  static bool bufStallShown = false;
  if (radioOn && !radioPaused && !dlActive) {
    if (bufStallAt == 0) { bufStallAt = millis(); bufStallShown = false; }
    if (!bufStallShown && millis() - bufStallAt > 30000) {
      bufStallShown = true;
      Serial.println("[RADIO] 缓冲超 30s 无进展 → 显示断流 X");
      mtxSt = MTX_ST_ERR;
      mtxRender(true);
    }
  } else {
    bufStallAt = 0;
  }

  // 断网图标
  static uint32_t lastNetCheck = 0;
  if (millis() - lastNetCheck > 2000) {
    lastNetCheck = millis();
    if (radioOn && !radioPaused && !dlActive && WiFi.status() == WL_CONNECTED &&
        cmpAvail() == 0 && cmpHead == cmpTail) {
      // 连着但没数据：显示 X 提醒（快速路径，播放中安全）
    }
  }

  // 串口命令
  while (Serial.available()) {
    char c = Serial.read();
    switch (c) {
      case 'l':
        for (size_t i = 0; i < stations.size(); i++)
          Serial.printf("%c %2u %s\n", (int32_t)i == curIdx ? '>' : ' ', (unsigned)i, stations[i].name.c_str());
        break;
      case 'n': radioStart(curIdx + 1); break;
      case 'p': radioStart(curIdx - 1); break;
      case ' ': radioTogglePause(); break;
      case 'r': loadStations(); break;
      case 'b': preSet(preMs == 1000 ? 800 : 1000); break;
      case 's':
        // 重采样插值方式 A/B。只影响"如何在这两个输入样本之间取值"，
        // 泵/流控/压限/字节率都不动 ⇒ 切换不断音，可以边听边切。
        rsCubic = !rsCubic;
        Serial.printf("[RS] 重采样插值 → %s（%s）\n",
                      rsCubic ? "三次 Catmull-Rom" : "线性",
                      rsCubic ? "高频齿音失真低约 20~25dB；若听不出差别，说明嘶声全是 8bit 量化噪声"
                              : "V0.3.0 之前的原版行为（12dB/oct 误差滚降，集中 8~10kHz）");
        break;
      case 'g':
        // 压限开关：用来 A/B「压限版」与「直通版」
        dynOn = !dynOn;
        if (!dynOn) { dynEnv = 0; dynGainQ8 = 256; }
        if (dynOn) {
          Serial.println("[GAIN] 动态压限 开（3:1 压缩 + 自适应补偿，峰值锁 92%，不会破音）");
        } else {
          Serial.printf("[GAIN] 动态压限 关 → 直通 %+ddB（%s）· u/d 每次 ±1dB，最高 +30dB\n",
                        (int)rawDb, softKnee ? "软膝削" : "硬削");
        }
        break;
      case 'u': case 'd':
        // 直通增益上下调；自动退出压限（要不调不出效果）
        if (dynOn) { dynOn = false; dynEnv = 0; dynGainQ8 = 256; }
        if (c == 'u') { if (rawDb < 30) rawDb++; }
        else { if (rawDb > -12) rawDb--; }
        Serial.printf("[GAIN] 直通 %+ddB（%s）· 峰值会冲破满幅，超出部分直接削平\n",
                      (int)rawDb, softKnee ? "软膝削" : "硬削");
        break;
      case 'k':
        softKnee = !softKnee;
        Serial.printf("[GAIN] 削波方式 → %s（只在直通模式生效；压限模式永远不削）\n",
                      softKnee ? "软膝削（拐点 73% 满幅，斜率 1/4：失真较软，但动态范围被压）"
                               : "硬削（超过满幅直接切平：最刺耳的方波失真）");
        break;
      case 'x':
        // 压限强度三档循环。量化噪声恒为 1LSB，唯一能压住"有声音时的嘶声"的办法就是提高语音段均值（掩蔽）。
        dynMode = (uint8_t)((dynMode + 1) % 3);
        dynEnv = 0; dynGainQ8 = 256; dynMakeQ8 = MK_INIT[dynMode];
        Serial.printf("[GAIN] 压限 → %s（%s）· 补偿重新收敛约 40 秒\n",
                      dynMode == 0 ? "标准" : (dynMode == 1 ? "强力" : "极限"),
                      dynMode == 0 ? "阈值 -14.7dBFS / 2:1：保留起伏，SNR≈30dB"
                      : dynMode == 1 ? "阈值 -24dBFS / 4:1：SNR +2~3dB，动态略平"
                                     : "阈值 -20.6dBFS / 32:1 限幅：有声段电平整段抬高 8~10dB，嘶声被掩蔽，代价是动态很平");
        break;
      case 'c':
        // 降噪总开关：压限补偿 + 停顿门 一起开/关（关 = 原声直出）
        nrOn = !nrOn;
        gateOn = nrOn;
        if (!nrOn) { gateEnv = 0; gateGainQ8 = 256; dynEnv = 0; dynGainQ8 = 256; }
        saveUiPrefs();
        Serial.printf("[NR] 降噪 %s（%s）\n",
                      nrOn ? "开" : "关",
                      nrOn ? "压限补偿（有声段 +10~13dB）+ 停顿门（6LSB 以下压掉）"
                           : "原声直出：无压限、无补偿增益、无门，音量会明显变小");
        break;
      case 'G':
        // 单独 A/B 停顿门（不动压限），用来确认"卡顿感"是不是门造成的
        gateOn = !gateOn;
        if (!gateOn) { gateEnv = 0; gateGainQ8 = 256; }
        Serial.printf("[GATE] 停顿门 %s（压限仍 %s）\n", gateOn ? "开" : "关", (nrOn && dynOn) ? "开" : "关");
        break;
      case 'o': toggleUiMode(); break;                       // 切 换台/音量 模式
      case '+': case '=': volSet((int)rCoVol + 1); break;     // 音量 +1
      case '-': case '_': volSet((int)rCoVol - 1); break;     // 音量 -1
      case 'm':
        silenceTest = !silenceTest;
        Serial.printf("[DIAG] 静音测试 %s —— 此刻应只剩数字静音，若仍有嘶声就是协控/功放自噪\n",
                      silenceTest ? "开" : "关");
        break;
      case 'i':
        Serial.printf("[INFO] 插值 %s\n", rsCubic ? "三次" : "线性");
        Serial.printf("[INFO] %s 电台 %u 个  当前 %s  预滚 %ums  堆 %uKB  FIFO %u/%uB  溢出 %lu\n",
                      SR_FW_VERSION, (unsigned)stations.size(),
                      curIdx < (int32_t)stations.size() ? stations[curIdx].name.c_str() : "-",
                      (unsigned)preMs,
                      (unsigned)(ESP.getFreeHeap() / 1024), (unsigned)dlAvail(), (unsigned)DL_SIZE,
                      (unsigned long)dlOver);
        break;
    }
  }

  vTaskDelay(pdMS_TO_TICKS(10));
}


// ==================== V0.1.8 后台倒计时报警（收音机/翻页器模式下到点响铃，不闪点阵） ====================
// 报警音与收音机音频共用同一物理 UART1，故报警期间置 bgAlarm 让泵任务停送音频帧；
// 6 声「叮叮咚×2」播完后恢复收音机原音量并让泵继续推流。
static void bgAlarmStart() {
  bgAlarm = true;                 // 泵任务见到此标志即暂停送音频帧，让出 UART
  bgAlarmBeat = 0;
  bgAlarmT0 = millis();
  bgAlarmGap = 0;
  bgFromRadio = (appMode == 1);
  bgVolBackup = bgFromRadio ? rCoVol : coVol;
  if (!wavBuf) wavBuf = (uint8_t*)malloc(WAV_BUF_SIZE);   // 收音机/翻页器模式未走过 timerSetup
  delay(30);                                              // 等泵任务停稳，避免抢 UART
  volSend(2);                                             // 背景压低（此时收音机已停送）
  Serial.printf("[BG] 时间到！后台报警（叮叮咚×2）模式=%d 原音量=%u\n",
                appMode, (unsigned)bgVolBackup);
}

static void bgAlarmTick() {
  if (millis() - bgAlarmT0 < bgAlarmGap) return;
  if (bgAlarmBeat >= 6) {                                 // 6 声播完 → 收场
    volSend(bgVolBackup);                                 // 恢复原音量（收音机=rCoVol / 翻页器=coVol）
    bgAlarm = false;                                      // 泵任务恢复推流
    bgRun = false;                                        // 一次性报警，结束即清除后台计时
    bgDeadline = 0;
    bgAlarmBeat = 0;
    {
      Preferences p; p.begin("bgtimer", false);
      p.putUChar("run", 0); p.putUInt("remain", 0); p.end();
    }
    // 点阵交还：收音机刷新台位/播放状态，翻页器保持原样由各自 loop 处理
    Serial.println("[BG] 报警结束：恢复音量与收音机播放，点阵交还当前模式");
    return;
  }
  int idx = bgAlarmBeat % 3;
  uint16_t freq = (idx < 2) ? 880 : 660;                 // 叮 叮 咚
  uint16_t ms   = (idx < 2) ? 120 : 220;
  volSend(6);                                            // 报警声最大
  if (wavBuf) playToneWav(freq, ms);
  volSend(2);                                            // 回到低基准
  bgAlarmBeat++;
  bgAlarmT0 = millis();
  bgAlarmGap = (idx == 2) ? 280 : 90;
  Serial.printf("[BG] 报警第 %d/6 声\n", bgAlarmBeat);
}

// 由各模式 loop 调用：到点触发报警 / 推进报警状态机（点阵不抢占，只出声）
static void bgTimerTick() {
  if (!bgRun) return;
  if (bgAlarm) { bgAlarmTick(); return; }
  if (bgDeadline && (int32_t)(millis() - bgDeadline) >= 0) bgAlarmStart();
}

// ==================== 分发 ====================
// appMode 已提前到文件头声明（后台计时函数需引用）

void setup() {
  Serial.begin(115200);
  co.begin(460800, SERIAL_8N1, 9, 8);
  delay(100);
  btnA.begin(PIN_A); btnB.begin(PIN_B); btnC.begin(PIN_C);
  mtxClear();

  // ---- V0.1.9-test：OLED 最小验证（软件 I2C GPIO5/SDA, GPIO4/SCL）----
  // 只画测试图案，不接管任何功能；失败则串口提示并继续原流程，不影响三功能。
  Serial.println("[OLED] 开始探测 SSD1306 (SDA=5 SCL=4)...");
  if (oledBegin()) {
    Serial.printf("[OLED] 找到屏 @0x%02X %dx%d，画测试图案\n", oledAddr, OLED_WIDTH, OLED_HEIGHT);
    oledTestPattern();
    delay(3000);                       // 停留 3 秒观察
  } else {
    Serial.println("[OLED] 未找到屏：检查接线/针序（VCC/GND/SDA/SCL）");
  }
  // --------------------------------------------------------------------

  randomSeed(esp_random());
  appMode = bootMenu();
  bgRestore();                       // V0.1.8：恢复后台倒计时（长按C退出计时器后存的剩余时间）
  if (bgRun && !wavBuf) {            // 此刻 heap 最新鲜：提前分配报警音缓冲，避免到点推流中 malloc 失败
    wavBuf = (uint8_t*)malloc(WAV_BUF_SIZE);
    Serial.printf("[BG] 报警音缓冲预分配：%s\n", wavBuf ? "OK" : "失败");
  }
  if (appMode == 0) timerSetup();
  else if (appMode == 1) radioSetup();
  else pagerSetup();
}

void loop() {
  bgTimerTick();                     // V0.1.8：后台倒计时到点检测/报警（收音机/翻页器下同样运行）
  if (appMode == 0) timerLoop();
  else if (appMode == 1) radioLoop();
  else pagerLoop();
}
