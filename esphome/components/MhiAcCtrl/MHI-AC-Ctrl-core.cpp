#include "MHI-AC-Ctrl-core.h"

#include <math.h>
#include <string.h>
#include <algorithm>
#include <ranges>
#include <span>

#include "driver/gpio.h"
#include "esp_timer.h"
#include "soc/gpio_struct.h"

//#undef LOG_LOCAL_LEVEL
//#define LOG_LOCAL_LEVEL ESP_LOG_VERBOSE
#include "esp_log.h"

#include "MHI-AC-CTRL-operation-data.h"
static const char *TAG = "MHI-AC-CTRL-core";

using namespace mhi_ac;
using namespace mhi_ac::internal;


#define vTaskDelayMs(ms)            vTaskDelay((ms)/portTICK_PERIOD_MS)

#define ESP_INTR_FLAG_DEFAULT       0                                           // default to allocating a non-shared interrupt of level 1, 2 or 3.
#define STACK_SIZE 2560

static StaticTask_t xTaskBuffer;
static StackType_t xStack[ STACK_SIZE ];
static TaskHandle_t mhi_comm_task_handle = NULL;

static bool active_mode = false;

namespace mhi_ac {

static std::array<uint8_t, MHI_FRAME_LEN_LONG> miso_buf;
static std::array<uint8_t, MHI_FRAME_LEN_LONG> mosi_buf;
static uint8_t mosi_pin;
static uint8_t miso_pin;
static uint8_t sclk_pin;
static size_t frame_len;

static uint32_t frame_errors = 0;

Energy energy(230);
SpiState spi_state;
operation_data::State operation_data_state;

static inline bool IRAM_ATTR gpio_read(uint8_t pin) {
  return pin < 32 ? (GPIO.in >> pin) & 1U : (GPIO.in1.val >> (pin - 32)) & 1U;
}

static inline void IRAM_ATTR gpio_write(uint8_t pin, bool high) {
  if (pin < 32) {
    if (high) GPIO.out_w1ts = 1U << pin;
    else GPIO.out_w1tc = 1U << pin;
  } else {
    if (high) GPIO.out1_w1ts.val = 1U << (pin - 32);
    else GPIO.out1_w1tc.val = 1U << (pin - 32);
  }
}

static inline void IRAM_ATTR wait_for_level(uint8_t pin, bool level) {
  while (gpio_read(pin) != level) {}
}

static bool software_spi_transaction() {
  const int64_t deadline = esp_timer_get_time() + 100000;
  int64_t high_since = esp_timer_get_time();

  // MHI frames are separated by a long idle-high gap. Synchronising here
  // avoids entering halfway through a frame without requiring chip select.
  while (esp_timer_get_time() < deadline) {
    if (!gpio_read(sclk_pin)) high_since = esp_timer_get_time();
    else if (esp_timer_get_time() - high_since >= 5000) break;
  }
  if (esp_timer_get_time() >= deadline) return false;

  portMUX_TYPE mux = portMUX_INITIALIZER_UNLOCKED;
  portENTER_CRITICAL(&mux);
  for (size_t byte = 0; byte < frame_len; byte++) {
    uint8_t input = 0;
    for (uint8_t bit = 1; bit != 0; bit <<= 1) {
      wait_for_level(sclk_pin, false);
      gpio_write(miso_pin, miso_buf[byte] & bit);
      wait_for_level(sclk_pin, true);
      if (gpio_read(mosi_pin)) input |= bit;
    }
    mosi_buf[byte] = input;
  }
  portEXIT_CRITICAL(&mux);
  return true;
}

bool SpiState::snapshot_semaphore_take() {
  return xSemaphoreTake(this->snapshot_semaphore_handle_, 0) == pdTRUE;
}

void SpiState::snapshot_semaphore_give() {
  xSemaphoreGive(this->snapshot_semaphore_handle_);
}

void SpiState::set_snapshot_as_previous() {
  this->mosi_frame_snapshot_prev_ = this->mosi_frame_snapshot_;
}

static bool validate_signature(uint8_t sb0, uint8_t sb1, uint8_t sb2) {
  return (sb0 & 0xfe) == 0x6c && sb1 == 0x80 && sb2 == 0x04;
}

bool SpiState::has_received_data() {
  return validate_signature(this->mosi_frame_snapshot_[SB0], this->mosi_frame_snapshot_[SB1], this->mosi_frame_snapshot_[SB2]);
}

void SpiState::use_long_frame(bool long_frame_enabled) {
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  this->miso_frame_[SB0] = long_frame_enabled ? 0xAA : 0xA9;
  xSemaphoreGive(this->miso_semaphore_handle_);
}

void active_mode_set(bool state) {
    active_mode = state;
    if(!active_mode) {
        // Ensure we stop counting power when active mode is off
        energy.set_current(0);
    }
}

bool active_mode_get() {
    return active_mode;
}

#define CLAMP(x, lower, upper) (MIN(upper, MAX(x, lower)))

void SpiState::target_temperature_set(float target_temperature) {
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  uint8_t tsetpoint = (uint8_t)roundf(CLAMP(target_temperature*2, 0.f*2, 30.f*2));
  this->miso_frame_[DB2] = tsetpoint;
  this->miso_frame_[DB2] |= 1 << 7;      // set bit for temp
  ESP_LOGD(TAG, "Set temperature, new DB2: %x (from source temp %f)", this->miso_frame_[DB2], target_temperature);
  xSemaphoreGive(this->miso_semaphore_handle_);
}

bool SpiState::target_temperature_changed() const {
  return (this->mosi_frame_snapshot_[DB2] &~ (1 << 7)) != (this->mosi_frame_snapshot_prev_[DB2] &~ (1 << 7));
}

float SpiState::target_temperature_get() const {
  float temp = this->mosi_frame_snapshot_[DB2] &~ (1 << 7);
  return temp / 2.0f;
}

bool SpiState::power_changed() const {
  return (this->mosi_frame_snapshot_[DB0] & PWR_MASK) != (this->mosi_frame_snapshot_prev_[DB0] & PWR_MASK);
}

void SpiState::power_set(ACPower power) {
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  this->miso_frame_[DB0] &= ~PWR_MASK;                       // clear what is there first
  this->miso_frame_[DB0] |= (uint8_t)power;                  // set the setting
  this->miso_frame_[DB0] |= 1 << 1;                          // DB0[1] 'set setting bit'
  xSemaphoreGive(this->miso_semaphore_handle_);
}

ACPower SpiState::power_get() const {
  if(this->mosi_frame_snapshot_[DB0] & PWR_MASK)
    return ACPower::power_on;
  else
    return ACPower::power_off;
}

bool SpiState::mode_changed() const {
  return (this->mosi_frame_snapshot_[DB0] & MODE_MASK) != (this->mosi_frame_snapshot_prev_[DB0] & MODE_MASK);
}

void SpiState::mode_set(ACMode mode) {
  if(mode == ACMode::mode_unknown) {
    return;
  }
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  this->miso_frame_[DB0] &= ~MODE_MASK;                      // clear what is there first
  this->miso_frame_[DB0] |= (uint8_t)mode;                   // set the setting
  this->miso_frame_[DB0] |= 1 << 5;                          // 'set setting bit for mode'
  xSemaphoreGive(this->miso_semaphore_handle_);
}

ACMode SpiState::mode_get() const {
  uint8_t current_mode = this->mosi_frame_snapshot_[DB0] & MODE_MASK;
  switch(current_mode) {
    case (uint8_t)ACMode::mode_auto:
    case (uint8_t)ACMode::mode_dry:
    case (uint8_t)ACMode::mode_cool:
    case (uint8_t)ACMode::mode_fan:
    case (uint8_t)ACMode::mode_heat:
      return (ACMode) current_mode;
    default:
      return ACMode::mode_unknown;
  }
}

bool SpiState::fan_changed() const {
  return (this->mosi_frame_snapshot_[DB1] & FAN_MASK) != (this->mosi_frame_snapshot_prev_[DB1] & FAN_MASK) || \
    (this->mosi_frame_snapshot_[DB6] & FAN_DB6_MASK) != (this->mosi_frame_snapshot_prev_[DB6] & FAN_DB6_MASK);
}
void SpiState::fan_set(ACFan fan) {
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  this->miso_frame_[DB1] &= ~FAN_MASK;
  this->miso_frame_[DB1] |= (uint8_t) fan;
  this->miso_frame_[DB1] |= 1 << 3;              // set bit for fan speed on DB1
  xSemaphoreGive(this->miso_semaphore_handle_);
}

ACFan SpiState::fan_get() const {
  uint8_t fan_value = (this->mosi_frame_snapshot_[DB1] & FAN_MASK) |
    ((this->mosi_frame_snapshot_[DB6] & FAN_DB6_MASK) >> 4);
  switch(fan_value) {
    case (uint8_t) ACFan::speed_1:
    case (uint8_t) ACFan::speed_2:
    case (uint8_t) ACFan::speed_3:
    case (uint8_t) ACFan::speed_4:
    case (uint8_t) ACFan::speed_auto:
      return (ACFan) fan_value;
    default:
      ESP_LOGW(TAG, "Unknown fan speed: %i", fan_value);
      return ACFan::unknown;
  }
}

bool SpiState::current_temperature_changed() const {
  return this->mosi_frame_snapshot_[DB3] != this->mosi_frame_snapshot_prev_[DB3];
}

float SpiState::current_temperature_get() const {
  return ((int)this->mosi_frame_snapshot_[DB3] - 61) / 4.0;
}

void SpiState::external_room_temperature_set(float value) {
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  if(std::isnan(value)) {
    this->miso_frame_[DB3] = 0xff;
    ESP_LOGD(TAG, "Disabled external room temperature sensor");
  } else {
    uint8_t troom = (uint8_t)roundf(CLAMP(value * 4 + 61, 0, 0xfe));
    this->miso_frame_[DB3] = troom;
    ESP_LOGD(TAG, "Set external room temperature, new DB3: %x (from source temp %f)", this->miso_frame_[DB3], value);
  }
  xSemaphoreGive(this->miso_semaphore_handle_);
}

bool SpiState::compressor_changed() const{
  return (this->mosi_frame_snapshot_[DB13] & COMP_ACTIVE_MASK) != (this->mosi_frame_snapshot_prev_[DB13] & COMP_ACTIVE_MASK);
}

bool SpiState::compressor_get() const {
  return this->mosi_frame_snapshot_[DB13] & COMP_ACTIVE_MASK;
}

bool SpiState::heatcool_changed() const {
  return (this->mosi_frame_snapshot_[DB13] & HEAT_COOL_MASK) != (this->mosi_frame_snapshot_prev_[DB13] & HEAT_COOL_MASK);
}

bool SpiState::heatcool_get() const {
  return this->mosi_frame_snapshot_[DB13] & HEAT_COOL_MASK;
}

uint32_t frame_errors_get() {
    return frame_errors;
}

bool SpiState::vanes_updown_changed() const {
  return (this->mosi_frame_snapshot_[DB0] & 0xC0) != (this->mosi_frame_snapshot_prev_[DB0] & 0xC0) ||
    (this->mosi_frame_snapshot_[DB1] & 0x30) != (this->mosi_frame_snapshot_prev_[DB1] & 0x30);
}

ACVanesUD SpiState::vanes_updown_get() const {
  // Swing or up/down position was set using remote
  // meaning we can't know the position
  if((this->mosi_frame_snapshot_[DB0] & 0x80) == 0 || (this->mosi_frame_snapshot_[DB1] & 0x80) == 0) {
    return ACVanesUD::SeeIRRemote;
  }

  if(this->mosi_frame_snapshot_[DB0] & 0x40) {
    return ACVanesUD::Swing;
  }
  switch (this->mosi_frame_snapshot_[DB1] & 0x30) {
    case 0x00:
      return ACVanesUD::Up;
    case 0x10:
      return ACVanesUD::UpCenter;
    case 0x20:
      return ACVanesUD::CenterDown;
    case 0x30:
    default:
      return ACVanesUD::Down;
  }
}

void SpiState::vanes_updown_set(ACVanesUD new_state) {
  if(new_state == ACVanesUD::SeeIRRemote)
    return;

  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  // Clear previous settings
  this->miso_frame_[DB0] &= ~0x40;
  this->miso_frame_[DB1] &= ~0xb0;

  this->miso_frame_[DB0] |= 0x80; // Vanes set
  if(new_state == ACVanesUD::Swing) {
      this->miso_frame_[DB0] |= 0x40; // Enable swing
  } else {
      this->miso_frame_[DB1] |= 0x80; // Pos set
      this->miso_frame_[DB1] |= (static_cast<uint8_t>(new_state)) << 4;
  }
  xSemaphoreGive(miso_semaphore_handle_);
}

bool SpiState::vanes_leftright_changed() const {
  return (this->mosi_frame_snapshot_[DB16] & 0x07) != (this->mosi_frame_snapshot_prev_[DB16] & 0x07) ||
    (this->mosi_frame_snapshot_[DB17] & 0x01) != (this->mosi_frame_snapshot_prev_[DB17] & 0x01);
}

ACVanesLR SpiState::vanes_leftright_get() const {
  if(this->mosi_frame_snapshot_[DB17] & 0x01) {
    return ACVanesLR::Swing;
  }
  return static_cast<ACVanesLR>(this->mosi_frame_snapshot_[DB16] & 0x07);
}

void SpiState::vanes_leftright_set(ACVanesLR new_state) {
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  this->miso_frame_[DB17] |= 0b00000010; // swing set

  if(new_state == ACVanesLR::Swing) {
    this->miso_frame_[DB17] |= 1;
  } else {
    this->miso_frame_[DB17] &= ~1; // Disable swing

    this->miso_frame_[DB16] |= 0b00010000; // LR set
    this->miso_frame_[DB16] &= ~0b00000111; // Unset previously set direction
    this->miso_frame_[DB16] |= static_cast<uint8_t>(new_state) & 0x07; // Set direction
  }

  xSemaphoreGive(this->miso_semaphore_handle_);
}

bool SpiState::three_d_auto_changed() const {
  return (this->mosi_frame_snapshot_[DB17] & 0x04) != (this->mosi_frame_snapshot_prev_[DB17] & 0x04);
}

bool SpiState::three_d_auto_get() const {
  return this->mosi_frame_snapshot_[DB17] & 0x04;
}

void SpiState::three_d_auto_set(bool new_state) {
  xSemaphoreTake(this->miso_semaphore_handle_, portMAX_DELAY);
  this->miso_frame_[DB17] |= 0b00001000; // 3dauto set
  if(new_state) {
    this->miso_frame_[DB17] |= 0b00000100;
  } else {
    this->miso_frame_[DB17] &= ~0b00000100;
  }
  xSemaphoreGive(miso_semaphore_handle_);
}

static int validate_frame_short(std::span<uint8_t, MHI_FRAME_LEN_SHORT> mosi_frame, uint16_t rx_checksum) {
  if (! validate_signature(mosi_frame[SB0], mosi_frame[SB1], mosi_frame[SB2])) {
    ESP_LOGW(TAG, "wrong MOSI signature. 0x%02x 0x%02x 0x%02x",
                mosi_frame[0], mosi_frame[1], mosi_frame[2]);

    return -1;
  } else if ( (mosi_frame[CBH] != (rx_checksum>>8 & 0xff)) || (mosi_frame[CBL] != (rx_checksum & 0xff)) ) {
    ESP_LOGW(TAG, "wrong short MOSI checksum. calculated 0x%04x. MOSI[18]:0x%02x MOSI[19]:0x%02x",
                rx_checksum, mosi_frame[CBH], mosi_frame[CBL]);

    return -2;
  }
  return 0;
}

static int validate_frame_long(std::span<uint8_t, MHI_FRAME_LEN_LONG> mosi_frame, uint8_t rx_checksum) {
  if(mosi_frame[CBL2] != rx_checksum) {
    ESP_LOGW(TAG, "wrong long MOSI checksum. calculated 0x%02x. MOSI[32]:0x%02x",
                rx_checksum, mosi_frame[CBL2]);
    return -3;
  }
  return 0;
}

static int validate_frame(std::span<uint8_t, MHI_FRAME_LEN_LONG> mosi_frame, uint8_t frame_len) {
  int err = 0;
  uint16_t rx_checksum = 0;
  // Frame len has been validated before to only be either MHI_FRAME_LEN_LONG or MHI_FRAME_LEN_SHORT
  for (uint8_t i = 0; i < frame_len; i++) {
    switch(i) {
      case CBH:
        // validate checksum short
        err = validate_frame_short(std::span{mosi_frame}.first<MHI_FRAME_LEN_SHORT>(), rx_checksum);
        if(err) {
          return err;
        }
        rx_checksum += mosi_frame[CBH];
        rx_checksum += mosi_frame[CBL];
        // skip over CBL
        i++;
        break;
      case CBL2:
        err = validate_frame_long(mosi_frame, rx_checksum);
        if(err) {
          return err;
        }
        break;
      default:
        rx_checksum += mosi_frame[i];
    }
  }
  return err;
}

static void mhi_comm_task(void *arg)
{
    bool double_frame = false;

    while(1) {
        // Leave time for ESPHome's API/OTA tasks between the 20 Hz MHI frames.
        vTaskDelay(pdMS_TO_TICKS(10));
        double_frame = !double_frame;

        if(!active_mode) {
          std::fill(miso_buf.begin(), miso_buf.end(), 0xff);
        } else {
          if (double_frame && xSemaphoreTake(spi_state.miso_semaphore_handle_, 0) == pdTRUE) {
            // Copy the changed settings into the miso_buf. Will be cleared from the spi_state on a successful
            // transaction
            operation_data_state.on_miso(std::span{spi_state.miso_frame_}.first<DB10>());

            std::copy(spi_state.miso_frame_.begin(), spi_state.miso_frame_.end(), miso_buf.begin());
            xSemaphoreGive(spi_state.miso_semaphore_handle_);
          }

          miso_buf[DB14] = double_frame ? 0x04 : 0;

          // calculate checksum for the short frame
          uint16_t tx_checksum = 0;
          for (uint8_t byte_cnt = 0; byte_cnt < CBH; byte_cnt++) {
              tx_checksum += miso_buf[byte_cnt];
          }
          miso_buf[CBH] = tx_checksum>>8;
          miso_buf[CBL] = tx_checksum;

          // Continue calculating for the long frame
          for (uint8_t byte_cnt = CBH; byte_cnt < CBL2; byte_cnt++) {
            tx_checksum += miso_buf[byte_cnt];
          }
          miso_buf[CBL2] = tx_checksum;
        }

        if(!software_spi_transaction()) {
          frame_errors++;
          ESP_LOGW(TAG, "SPI clock timeout");
          continue;
        }

        // Validate SPI transaction
        int err = validate_frame(std::span{mosi_buf}.first<MHI_FRAME_LEN_LONG>(), frame_len);
        if(err != 0) {
          frame_errors++;
          continue;
        }

        if (double_frame && xSemaphoreTake(spi_state.miso_semaphore_handle_, 0) == pdTRUE) {
          // Successful SPI transaction. reset changes

          // Reset all indices we use to set settings, except DB3 (external temperature sensor)
          constexpr std::array<size_t, 7> indices_to_erase = {DB0, DB1, DB2, DB6, DB9, DB16, DB17};

          // When active_mode is off, always clear settings to prevent stale settings being applied when active mode
          // is activated later on. Otherwise, only reset when nothing has changed since we've copied it into miso_buf.
          // It it is possible that settings have changed in the meantime and we want to cover that.
          const bool erase = !active_mode || !std::any_of(
              indices_to_erase.begin(), indices_to_erase.end(),
              [&](size_t i) { return spi_state.miso_frame_[i] != miso_buf[i]; }
          );

          if(erase) {
            for(size_t i : indices_to_erase) {
              spi_state.miso_frame_[i] = 0x00;
            }
          }

          xSemaphoreGive(spi_state.miso_semaphore_handle_);
        }

        // Snapshot data when not in use
        if(xSemaphoreTake(spi_state.snapshot_semaphore_handle_, 0) == pdTRUE) {
          std::ranges::copy(
              mosi_buf | std::views::take(spi_state.mosi_frame_snapshot_.size()),
              spi_state.mosi_frame_snapshot_.begin());
          xSemaphoreGive(spi_state.snapshot_semaphore_handle_);
        }

        // We only seem get operation data when double_frame is false
        if(!double_frame){
          // DB4 becomes 1 after a while when active mode is turned off, ignore that
          if(mosi_buf[DB4] > 0 && !(mosi_buf[DB4] == 1 && !active_mode)) {
            ESP_LOGW(TAG, "DB4 error %i", mosi_buf[DB4]);
          }

          operation_data_state.on_mosi(std::span{mosi_buf}.first<DB12>());

          if(mosi_buf[DB9] == 0x90 && (mosi_buf[DB6] & 0x80) == 0 && (mosi_buf[DB10] & 0x30) == 0x10) {
            // 29 CT
            energy.set_current(mosi_buf[DB11]);
            float current = ((int)mosi_buf[DB11] * 14) / 51.0f;
            ESP_LOGD(TAG, "Current: %f, raw: %i, *230: %f", current, mosi_buf[DB11], current*230);
          }
        }
    }
}

void init(const Config& config) {
    spi_state.use_long_frame(config.use_long_frame);
    mosi_pin = config.mosi_pin;
    miso_pin = config.miso_pin;
    sclk_pin = config.sclk_pin;
    frame_len = config.use_long_frame ? MHI_FRAME_LEN_LONG : MHI_FRAME_LEN_SHORT;

    gpio_config_t io_conf = {};
    io_conf.mode = GPIO_MODE_INPUT;
    io_conf.pin_bit_mask = (1ULL << sclk_pin) | (1ULL << mosi_pin);
    io_conf.pull_down_en = GPIO_PULLDOWN_DISABLE;
    io_conf.pull_up_en = GPIO_PULLUP_DISABLE;
    ESP_ERROR_CHECK(gpio_config(&io_conf));

    io_conf.mode = GPIO_MODE_OUTPUT;
    io_conf.pin_bit_mask = 1ULL << miso_pin;
    ESP_ERROR_CHECK(gpio_config(&io_conf));
    ESP_ERROR_CHECK(gpio_set_drive_capability(static_cast<gpio_num_t>(miso_pin), GPIO_DRIVE_CAP_3));
    gpio_write(miso_pin, false);

#if CONFIG_FREERTOS_UNICORE
    mhi_comm_task_handle = xTaskCreateStatic(mhi_comm_task, "mhi_comm_task", STACK_SIZE, NULL, 10, xStack, &xTaskBuffer);
#else
    mhi_comm_task_handle = xTaskCreateStaticPinnedToCore(
        mhi_comm_task, "mhi_comm_task", STACK_SIZE, NULL, 10, xStack, &xTaskBuffer, 1);
#endif
}
} //namespace mhi_ac
