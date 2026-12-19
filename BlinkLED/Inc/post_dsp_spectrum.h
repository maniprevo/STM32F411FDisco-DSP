/* Cooperative FFT and framed telemetry; included after uart_send() in main.c. */
#pragma once
#include "spectrum_tables.h"

#define SPECTRUM_N 2048U
#define SPECTRUM_BARS 48U
#define SPECTRUM_INTERVAL 3200U

enum spectrum_job { SPEC_IDLE, SPEC_PREPARE, SPEC_FFT, SPEC_BANDS };
static enum spectrum_job spectrum_job;
static int16_t spectrum_pcm[SPECTRUM_N];
static float spectrum_real[SPECTRUM_N];
static float spectrum_imag[SPECTRUM_N];
static unsigned spectrum_count, spectrum_work, spectrum_span;
static uint32_t spectrum_frame, spectrum_next, spectrum_end_frame, spectrum_sequence;
static enum audio_band spectrum_mode;
static bool spectrum_mode_pending;
static float spectrum_sum_power, spectrum_peak;
static float spectrum_agc, spectrum_limiter, spectrum_compressor;
static float spectrum_bass_eq, spectrum_loud_bass, spectrum_loud_treble;
static uint8_t spectrum_effect_flags;
static float spectrum_echo_mix, spectrum_delay_ms, spectrum_room_mix;
static float spectrum_fade_gain, spectrum_fade_ms;

static void spectrum_start(enum audio_band band)
{
    spectrum_job = SPEC_IDLE;
    spectrum_count = 0U;
    spectrum_frame = 0U;
    spectrum_next = 0U;
    spectrum_sequence = 0U;
    spectrum_channel=0U;
    spectrum_mode = band;
    spectrum_mode_pending = spectrum_enabled;
}

static void spectrum_stop(void)
{
    spectrum_enabled = false;
    spectrum_job = SPEC_IDLE;
    spectrum_count = 0U;
    spectrum_mode_pending = false;
}

static void spectrum_mode_change(enum audio_band band)
{
    spectrum_job = SPEC_IDLE;
    spectrum_count = 0U;
    spectrum_next = spectrum_frame;
    spectrum_mode = band;
    spectrum_mode_pending = spectrum_enabled;
}

static void spectrum_capture(uint16_t pcm, enum audio_band band)
{
    if (!spectrum_enabled) return;
    ++spectrum_frame;
    if (band != spectrum_mode) spectrum_mode_change(band);
    if (spectrum_job != SPEC_IDLE || (spectrum_count == 0U &&
        (int32_t)(spectrum_frame - spectrum_next) < 0)) return;
    if (spectrum_count == 0U) spectrum_next = spectrum_frame + SPECTRUM_INTERVAL;
    int32_t value = pcm;
    if (value >= 32768) value -= 65536;
    spectrum_pcm[spectrum_count++] = (int16_t)value;
    if (spectrum_count == SPECTRUM_N)
    {
        spectrum_end_frame = spectrum_frame;
        spectrum_agc = agc_gain;
        spectrum_limiter = limiter_gain;
        spectrum_compressor = compressor_enabled ? compressor_gain : 1.0f;
        spectrum_echo_mix = echo_mix;
        spectrum_delay_ms = (float)echo_delay * (1.0f / 32.0f);
        spectrum_room_mix = room_mix;
        spectrum_fade_gain = playback_fade_gain;
        spectrum_fade_ms = (float)fade_samples * (1.0f / 32.0f);
        spectrum_bass_eq = (float)bass_eq_db;
        spectrum_loud_bass = loudness_enabled ? loudness_amount : 0.0f;
        spectrum_loud_treble = spectrum_loud_bass * 0.5f;
        spectrum_effect_flags = (AGC_ENABLED && agc_enabled ? 1U : 0U) |
            (compressor_enabled ? 2U : 0U) | (bass_eq_db ? 4U : 0U) |
            (loudness_enabled ? 8U : 0U);
        if (processing_bypass) {
            spectrum_agc=spectrum_limiter=spectrum_compressor=1.0f;
            spectrum_echo_mix=spectrum_room_mix=spectrum_bass_eq=0.0f;
            spectrum_loud_bass=spectrum_loud_treble=0.0f;
            spectrum_fade_gain=1.0f;
            spectrum_effect_flags=0U;
        }
        spectrum_sum_power = 0.0f;
        spectrum_peak = 0.0f;
        spectrum_work = 0U;
        spectrum_job = SPEC_PREPARE;
    }
}

static void spectrum_put32(uint8_t *p, uint32_t value)
{
    for (unsigned i = 0U; i < 4U; ++i) p[i] = (uint8_t)(value >> (8U * i));
}

static void spectrum_put_float(uint8_t *p, float value)
{
    union { float f; uint32_t u; } bits;
    bits.f = value;
    spectrum_put32(p, bits.u);
}

/* Positive-power log: exponent extraction plus an atanh-series mantissa.
 * Avoids linking libm and is accurate enough for 0.01 dB telemetry.
 */
static float spectrum_power_db(float power)
{
    if (power <= 1.0e-12f) return -120.0f;
    union { float f; uint32_t u; } bits;
    bits.f = power;
    int exponent = (int)((bits.u >> 23) & 255U) - 127;
    bits.u = (bits.u & 0x7fffffU) | 0x3f800000U;
    float z = (bits.f - 1.0f) / (bits.f + 1.0f);
    float z2 = z * z;
    float logarithm = 2.0f * z * (1.0f + z2 * (1.0f / 3.0f +
        z2 * (1.0f / 5.0f + z2 * (1.0f / 7.0f + z2 / 9.0f))));
    return 3.0102999566f * ((float)exponent + 1.4426950409f * logarithm);
}

static bool spectrum_send(uint8_t type, const uint8_t *payload, unsigned length)
{
    /* Reserve queue capacity for normal playback responses. Drop display
     * frames instead of ever blocking the audio on telemetry congestion.
     */
    if (uart_tx_free() < length + 8U + 32U) return false;
    uint8_t packet[168];
    packet[0] = 0xa5U;
    packet[1] = 0x5aU;
    packet[2] = 1U;
    packet[3] = type;
    packet[4] = (uint8_t)length;
    packet[5] = (uint8_t)(length >> 8);
    for (unsigned i = 0U; i < length; ++i) packet[6U + i] = payload[i];
    uint16_t crc = 0xffffU;
    for (unsigned i = 2U; i < 6U + length; ++i)
    {
        crc ^= (uint16_t)packet[i] << 8;
        for (unsigned bit = 0U; bit < 8U; ++bit)
            crc = (uint16_t)((crc & 0x8000U) ? ((uint32_t)crc << 1) ^ 0x1021U : (uint32_t)crc << 1);
    }
    packet[6U + length] = (uint8_t)crc;
    packet[7U + length] = (uint8_t)(crc >> 8);
    for (unsigned i = 0U; i < length + 8U; ++i) uart_send(packet[i]);
    return true;
}

/* A separate, small CRC-protected frame works even before an FFT completes
 * or when a fatal DMA event prevents further spectrum production. */
extern uint32_t _ebss, _estack, _sidata, _sdata, _edata;
static uint32_t usage_busy, usage_total, usage_clock, usage_scan;
static uint32_t usage_stack_top, usage_stack_low;
static void usage_init(void)
{
    uint32_t sp;
    __asm volatile ("mrs %0, msp" : "=r"(sp));
    usage_stack_top = (uint32_t)&_estack;
    usage_stack_low = usage_stack_top;
    usage_scan = ((uint32_t)&_ebss + 7U) & ~7U;
    for (volatile uint32_t *p=(uint32_t*)usage_scan; (uint32_t)p < sp-256U; ++p)
        *p=0xa55aa55aU;
    usage_clock=DWT_CYCCNT;
}
static bool audio_diagnostics_send(void)
{
    uint8_t payload[72];
    spectrum_put32(payload, audio_underruns);
    spectrum_put32(payload + 4, audio_missing_frames);
    spectrum_put32(payload + 8, audio_dma_deadlines);
    spectrum_put32(payload + 12, audio_dma_errors);
    spectrum_put32(payload + 16, audio_buffer_frames);
    spectrum_put32(payload + 20, audio_buffer_min == 0xffffffffU ? 0U : audio_buffer_min);
    spectrum_put32(payload + 24, (audio_refill_max_cycles + CPU_MHZ - 1U) / CPU_MHZ);
    spectrum_put32(payload + 28, AUDIO_REFILL_US);
    uint32_t sp;
    __asm volatile ("mrs %0, msp" : "=r"(sp));
    if (sp < usage_stack_low) usage_stack_low=sp;
    /* Bounded incremental scan avoids a long DMA-blocking memory walk. */
    for (unsigned n=0; n<64U && usage_scan < usage_stack_low; ++n)
    {
        if (*(volatile uint32_t*)usage_scan != 0xa55aa55aU) {
            usage_stack_low=usage_scan; break;
        }
        usage_scan+=4U;
    }
    usage_total = DWT_CYCCNT - usage_clock;
    spectrum_put32(payload+32, usage_total ? (uint32_t)(1000ULL*usage_busy/usage_total) : 0U);
    spectrum_put32(payload+36, (uint32_t)&_ebss-0x20000000U);
    spectrum_put32(payload+40, 128U*1024U);
    spectrum_put32(payload+44, (uint32_t)&_sidata+(uint32_t)&_edata-(uint32_t)&_sdata-0x08000000U);
    spectrum_put32(payload+48, 512U*1024U);
    spectrum_put32(payload+52, usage_stack_top-usage_stack_low);
    spectrum_put32(payload+56, usage_stack_top-sp);
    spectrum_put32(payload+60, usage_scan-(uint32_t)&_ebss);
    spectrum_put32(payload+64, CPU_MHZ);
    spectrum_put32(payload+68, usage_scan >= usage_stack_low);
    bool sent=spectrum_send(5U, payload, sizeof payload);
    if (sent) { usage_clock=DWT_CYCCNT; usage_total=usage_busy=0U; }
    return sent;
}

/* Output meters measure exactly the PCM16 queued to I2S, AFTER master and
 * independent channel levels/mutes. LIMIT is upstream limiter activity;
 * CLIP counts final PCM samples at full scale, not analogue distortion. */
static float audio_meter_sum[2], audio_meter_rms_db[2], audio_meter_peak_db[2];
static uint32_t audio_meter_peak[2], audio_meter_count, audio_meter_sequence;
static bool audio_meter_pending;

static void audio_meter_reset(void)
{
    audio_meter_sum[0] = audio_meter_sum[1] = 0.0f;
    audio_meter_peak[0] = audio_meter_peak[1] = audio_meter_count = 0U;
    audio_meter_pending = false;
}

static void audio_meter_capture(uint16_t left, uint16_t right)
{
    if (!spectrum_enabled) return;
    uint16_t words[2] = {left,right};
    for (unsigned channel=0; channel<2; ++channel)
    {
        int32_t value = (int16_t)words[channel];
        uint32_t magnitude = (uint32_t)(value < 0 ? -value : value);
        if (magnitude >= 32767U) ++audio_output_clips[channel];
        if (magnitude > audio_meter_peak[channel]) audio_meter_peak[channel] = magnitude;
        float normalized = (float)value * (1.0f/32768.0f);
        audio_meter_sum[channel] += normalized * normalized;
    }
    if (++audio_meter_count == 3200U)
    {
        for (unsigned channel=0; channel<2; ++channel)
        {
            audio_meter_rms_db[channel] = spectrum_power_db(audio_meter_sum[channel]/3200.0f);
            float peak = (float)audio_meter_peak[channel] * (1.0f/32768.0f);
            audio_meter_peak_db[channel] = spectrum_power_db(peak*peak);
            audio_meter_sum[channel] = 0.0f;
            audio_meter_peak[channel] = 0U;
        }
        audio_meter_count = 0U;
        ++audio_meter_sequence;
        audio_meter_pending = true;
    }
}

static bool audio_meter_send(void)
{
    uint8_t payload[36];
    spectrum_put32(payload,audio_meter_sequence);
    for (unsigned channel=0; channel<2; ++channel)
    {
        spectrum_put_float(payload+4U+4U*channel,audio_meter_rms_db[channel]);
        spectrum_put_float(payload+12U+4U*channel,audio_meter_peak_db[channel]);
        spectrum_put32(payload+20U+4U*channel,audio_output_clips[channel]);
        spectrum_put32(payload+28U+4U*channel,audio_limit_hits[channel]);
    }
    return spectrum_send(6U,payload,sizeof payload);
}

static void spectrum_service(enum audio_band band, bool active)
{
    if (!spectrum_enabled || !active) return;
    if (spectrum_mode_pending)
    {
        uint8_t payload[5];
        payload[0] = (uint8_t)band;
        spectrum_put32(payload + 1, spectrum_frame);
        spectrum_send(2U, payload, sizeof payload);
        spectrum_mode_pending = false;
    }
    if (spectrum_job == SPEC_PREPARE)
    {
        unsigned end = spectrum_work + 512U;
        if (end > SPECTRUM_N) end = SPECTRUM_N;
        for (; spectrum_work < end; ++spectrum_work)
        {
            unsigned reversed;
            __asm ("rbit %0, %1" : "=r"(reversed) : "r"(spectrum_work));
            reversed >>= 21U; /* 11 reversed index bits for 2048 samples. */
            float sample = (float)spectrum_pcm[spectrum_work] * (1.0f / 32768.0f);
            spectrum_sum_power += sample * sample;
            float magnitude = (sample < 0.0f) ? -sample : sample;
            if (magnitude > spectrum_peak) spectrum_peak = magnitude;
            spectrum_real[reversed] = sample * spectrum_window[spectrum_work];
            spectrum_imag[reversed] = 0.0f;
        }
        if (spectrum_work == SPECTRUM_N)
        {
            spectrum_span = 2U;
            spectrum_work = 0U;
            spectrum_job = SPEC_FFT;
        }
    }
    else if (spectrum_job == SPEC_FFT)
    {
        unsigned half = spectrum_span / 2U;
        unsigned step = SPECTRUM_N / spectrum_span;
        for (unsigned budget = 0U; budget < 1024U; ++budget)
        {
            unsigned j = spectrum_work & (half - 1U);
            unsigned first = 2U * spectrum_work - j;
            unsigned second = first + half;
            unsigned twiddle = j * step;
            float wr = spectrum_cos[twiddle], wi = spectrum_sin[twiddle];
            float tr = wr * spectrum_real[second] - wi * spectrum_imag[second];
            float ti = wr * spectrum_imag[second] + wi * spectrum_real[second];
            float ar = spectrum_real[first], ai = spectrum_imag[first];
            spectrum_real[first] = ar + tr;
            spectrum_imag[first] = ai + ti;
            spectrum_real[second] = ar - tr;
            spectrum_imag[second] = ai - ti;
            if (++spectrum_work == SPECTRUM_N / 2U)
            {
                spectrum_work = 0U;
                spectrum_span *= 2U;
                if (spectrum_span > SPECTRUM_N) spectrum_job = SPEC_BANDS;
                break;
            }
        }
    }
    else if (spectrum_job == SPEC_BANDS)
    {
        static uint8_t payload[160];
        if (spectrum_work == 0U) ++spectrum_sequence;
        spectrum_put32(payload, spectrum_sequence);
        spectrum_put32(payload + 4, spectrum_end_frame);
        payload[8] = (uint8_t)spectrum_mode;
        payload[9] = spectrum_effect_flags | 0U /* 2048-point FFT */ | (AUDIO_CHANNELS == 2 && spectrum_channel ? 128U : 0U);
        payload[10] = SPECTRUM_BARS;
        payload[11] = 0U;
        spectrum_put_float(payload + 12, spectrum_agc);
        spectrum_put_float(payload + 16, spectrum_limiter);
        spectrum_put_float(payload + 20, spectrum_power_db(spectrum_sum_power / SPECTRUM_N));
        spectrum_put_float(payload + 24, spectrum_power_db(spectrum_peak * spectrum_peak));
        const float scale = 4.0f / (1023.5f * 1023.5f);
        unsigned end = spectrum_work + 12U;
        if (end > SPECTRUM_BARS) end = SPECTRUM_BARS;
        for (unsigned bar = spectrum_work; bar < end; ++bar)
        {
            float maximum = 0.0f;
            for (unsigned bin = spectrum_first_bin[bar]; bin < spectrum_end_bin[bar]; ++bin)
            {
                float re = spectrum_real[bin], im = spectrum_imag[bin];
                float power = (re * re + im * im) * scale;
                if (bin == 0U || bin == SPECTRUM_N / 2U) power *= 0.25f;
                if (power > maximum) maximum = power;
            }
            float db = spectrum_power_db(maximum);
            if (db > 0.0f) db = 0.0f;
            int16_t code = (int16_t)(db * 100.0f - 0.5f);
            payload[28U + 2U * bar] = (uint8_t)code;
            payload[29U + 2U * bar] = (uint8_t)((uint16_t)code >> 8);
        }
        spectrum_work = end;
        if (end < SPECTRUM_BARS) return;
        spectrum_put_float(payload + 124, spectrum_compressor);
        spectrum_put_float(payload + 128, spectrum_bass_eq);
        spectrum_put_float(payload + 132, spectrum_loud_bass);
        spectrum_put_float(payload + 136, spectrum_loud_treble);
        spectrum_put_float(payload + 140, spectrum_echo_mix);
        spectrum_put_float(payload + 144, spectrum_delay_ms);
        spectrum_put_float(payload + 148, spectrum_room_mix);
        spectrum_put_float(payload + 152, spectrum_fade_gain);
        spectrum_put_float(payload + 156, spectrum_fade_ms);
        spectrum_send(4U, payload, sizeof payload);
        spectrum_count = 0U;
        spectrum_job = SPEC_IDLE;
        if (AUDIO_CHANNELS == 2) spectrum_channel ^= 1U;
    }
}
