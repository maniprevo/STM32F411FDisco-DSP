#include <stdbool.h>
#include <stdint.h>
#include <math.h>
#ifndef AUDIO_CHANNELS
#define AUDIO_CHANNELS 1U
#endif
#if AUDIO_CHANNELS != 1 && AUDIO_CHANNELS != 2
#error "AUDIO_CHANNELS must be 1 or 2"
#endif
#ifndef UART_BAUD_RATE
#define UART_BAUD_RATE 921600U
#endif
#if AUDIO_CHANNELS == 2 && UART_BAUD_RATE < 1500000
#error "32 kHz stereo requires at least 1500000 baud"
#endif
static unsigned dsp_channel;
#if AUDIO_CHANNELS == 2
#define CPU_MHZ 100U
#else
#define CPU_MHZ 72U
#endif
#define APB1_HZ (CPU_MHZ * 500000U)

#define REG(base, offset) (*(volatile uint32_t *)((base) + (offset)))
#define BIT(n) (1UL << (n))
#define RCC 0x40023800UL
#define GPIOA 0x40020000UL
#define GPIOB 0x40020400UL
#define GPIOC 0x40020800UL
#define GPIOD 0x40020C00UL
#define SPI3 0x40003C00UL
#define USART2 0x40004400UL
#define SYSTICK 0xE000E010UL
#define FLASH   0x40023C00UL
#define DMA1    0x40026000UL
#define DMA1_STREAM7 (DMA1 + 0xB8UL)
#define DMA1_STREAM5 (DMA1 + 0x88UL)
#define AUDIO_HALF_FRAMES 128U
#define AUDIO_HALF_WORDS (AUDIO_HALF_FRAMES * 2U)
#define AUDIO_DMA_WORDS (AUDIO_HALF_WORDS * 2U)
#define DMA_HT BIT(26)
#define DMA_TC BIT(27)
#define DMA_ERRORS (BIT(22) | BIT(24) | BIT(25))
#define DWT_CYCCNT REG(0xE0001000UL, 0x04U)
#define AUDIO_REFILL_US (AUDIO_HALF_FRAMES * 1000000U / 32000U)

/* Lifetime counters: reset only on MCU reset, never on song/band changes.
 * An underrun is one contiguous episode of missing input, not silent PCM.
 * Startup, normal EOF/drain and paused PCM blocks are not underruns. */
static uint32_t audio_underruns, audio_missing_frames;
static uint32_t audio_dma_deadlines, audio_dma_errors;
static uint32_t audio_buffer_frames, audio_buffer_min = 0xffffffffU;
static uint32_t audio_refill_max_cycles;
static bool audio_in_underrun, audio_diagnostics_pending;
static unsigned audio_diagnostics_halves;
static uint32_t audio_output_clips[2], audio_limit_hits[2];

#define GPIO_MODE 0x00U
#define GPIO_TYPE 0x04U
#define GPIO_SPEED 0x08U
#define GPIO_PULL 0x0CU
#define GPIO_INPUT 0x10U
#define GPIO_SET_RESET 0x18U
#define GPIO_AF_LOW 0x20U
#define USART_STATUS 0x00U
#define USART_DATA 0x04U
#define USART_BAUD 0x08U
#define USART_CONTROL1 0x0CU
#define USART_CONTROL2 0x10U
#define SPI_STATUS 0x08U
#define SPI_DATA 0x0CU
#define I2S_CONFIG 0x1CU
#define I2S_PRESCALER 0x20U

#define CODEC_ADDRESS 0x4AU
#define SCL BIT(6)       /* PB6 */
#define SDA BIT(9)       /* PB9 */
#define CODEC_RESET BIT(4) /* PD4 */
#define BLOCK_FRAMES 1024U
#define RING_FRAMES (4096U * AUDIO_CHANNELS) /* PCM words, not stereo frames. */
#define USER_BUTTON BIT(0) /* PA0, active high. */
#define DEBOUNCE_FRAMES 640U /* 20 ms at 32 kHz. */
#define BASS_LED BIT(12)   /* Green LD4. */
#define MIDS_LED BIT(13)   /* Orange LD3. */
#define PLAYBACK_LED BIT(14) /* Red LD5. */
#define TREBLE_LED BIT(15) /* Blue LD6. */
#define BAND_LEDS (BASS_LED | MIDS_LED | TREBLE_LED)
#define HEADPHONE_VOLUME 0x00U /* 0 dB; 0xF4 = -6 dB, 0xE8 = -12 dB. */
#define UART_RX_BYTES 4096U

static uint16_t ring[RING_FRAMES];
static volatile uint16_t dma_audio[AUDIO_DMA_WORDS] __attribute__((aligned(4)));
static volatile uint8_t uart_rx[UART_RX_BYTES];
static volatile uint32_t uart_rx_write;
static volatile uint32_t uart_rx_read;
static volatile uint32_t uart_rx_error;
#define UART_TX_BYTES 512U
static volatile uint8_t uart_tx[UART_TX_BYTES];
static volatile uint32_t uart_tx_write, uart_tx_read;
static bool uart_irq_ready;

/* IRQ 38, provided by the STM32F411 startup vector table.
 * Keep exactly one USART2_IRQHandler definition in the project.
 */
void USART2_IRQHandler(void)
{
    uint32_t status = REG(USART2, USART_STATUS);
    uint32_t control = REG(USART2, USART_CONTROL1);
    if (status & BIT(8)) /* LIN break: host requests clean stream recovery. */
    {
        REG(USART2, USART_STATUS) &= ~BIT(8);
        REG(0xE000ED00UL, 0x0CU) = 0x05FA0004UL; /* AIRCR SYSRESETREQ. */
        __asm volatile ("dsb" ::: "memory");
        for (;;) {}
    }
#if AUDIO_CHANNELS == 2
    /* DMA owns DR in stereo. TX interrupts must never consume RX bytes. */
    if ((status & 0x0FU) != 0U)
    {
        (void)REG(USART2, USART_DATA);
        uart_rx_error |= status & 0x0FU;
    }
#else
    if ((control & BIT(5)) != 0U && (status & (BIT(5) | 0x0FU)) != 0U)
    {
        uint8_t byte = (uint8_t)REG(USART2, USART_DATA);
        if ((status & 0x0FU) != 0U)
        {
            uart_rx_error |= status & 0x0FU;
        }
        else if (uart_rx_write - uart_rx_read < UART_RX_BYTES)
        {
            uart_rx[uart_rx_write % UART_RX_BYTES] = byte;
            ++uart_rx_write;
        }
        else
        {
            uart_rx_error |= BIT(16);
        }
    }
#endif
    if ((control & BIT(7)) != 0U && (status & BIT(7)) != 0U)
    {
        if (uart_tx_read != uart_tx_write)
            REG(USART2, USART_DATA) = uart_tx[uart_tx_read++ % UART_TX_BYTES];
        else
            REG(USART2, USART_CONTROL1) &= ~BIT(7);
    }
}

enum audio_band { BAND_BASS, BAND_MIDS, BAND_TREBLE, BAND_FULL, BAND_COUNT };
#if AUDIO_CHANNELS == 2
static void uart_rx_dma_start(void)
{
    /* USART2_RX: DMA1 Stream 5, Channel 4; no conflict with I2S3 TX. */
    REG(DMA1_STREAM5, 0U) &= ~BIT(0);
    while (REG(DMA1_STREAM5, 0U) & BIT(0)) {}
    REG(DMA1, 0x0CU) = BIT(6)|BIT(8)|BIT(9)|BIT(10)|BIT(11);
    REG(DMA1_STREAM5, 0x08U) = USART2 + USART_DATA;
    REG(DMA1_STREAM5, 0x0CU) = (uint32_t)uart_rx;
    REG(DMA1_STREAM5, 0x04U) = UART_RX_BYTES;
    REG(DMA1_STREAM5, 0x14U) = 0U;
    REG(DMA1_STREAM5, 0U) = (4UL<<25)|(2UL<<16)|BIT(10)|BIT(8);
    __asm volatile ("dmb" ::: "memory");
    REG(DMA1_STREAM5, 0U) |= BIT(0);
    REG(USART2, 0x14U) |= BIT(6)|BIT(0); /* DMAR + error interrupt. */
}

static void uart_rx_dma_poll(void)
{
    uint32_t position = (UART_RX_BYTES - REG(DMA1_STREAM5, 0x04U)) % UART_RX_BYTES;
    uint32_t advance = (position - uart_rx_write) & (UART_RX_BYTES-1U);
    __asm volatile ("dmb" ::: "memory");
    uart_rx_write += advance;
    if (uart_rx_write - uart_rx_read >= UART_RX_BYTES ||
        (REG(DMA1, 0x04U) & (BIT(6)|BIT(8)|BIT(9))))
        uart_rx_error |= BIT(16);
    /* Polling is guaranteed at audio-service intervals (<4 ms), much less
     * than the 20.48 ms it takes UART to fill this ring at 2 Mbaud. */
}
#endif
static bool spectrum_enabled, spectrum_requested;
static unsigned spectrum_channel;
static void spectrum_capture(uint16_t pcm, enum audio_band band);
static void spectrum_start(enum audio_band band);
static void spectrum_stop(void);
static void spectrum_mode_change(enum audio_band band);
static void spectrum_service(enum audio_band band, bool active);

/* Individual crossover-band gain, applied before the limiter.
 * 1.0 = 0 dB, 1.4125375 = +3 dB, 1.9952623 = +6 dB.
 * Full mode retains unity gain.
 */
#define BASS_GAIN 1.1220185f /* +3 dB */
#define MID_GAIN 1.9952623f
#define TREBLE_GAIN 1.9952623f
static const float band_gain[BAND_COUNT] = {
    [BAND_BASS] = BASS_GAIN,
    [BAND_MIDS] = MID_GAIN,
    [BAND_TREBLE] = TREBLE_GAIN,
    [BAND_FULL] = 1.0f,
};

/* Diagnostic sample peaks, readable over ST-LINK after a playback test. */
static volatile uint32_t band_output_peak[BAND_COUNT];

static bool crossover_processing=true, processing_bypass=false;
static uint16_t record_output(uint16_t pcm, enum audio_band band)
{
    int32_t value = pcm;
    if (value >= 32768)
    {
        value -= 65536;
    }
    uint32_t magnitude = (uint32_t)((value < 0) ? -value : value);
    if (magnitude > band_output_peak[band])
    {
        band_output_peak[band] = magnitude;
    }
    spectrum_capture(pcm, band); /* Exact PCM16 words queued to the audio DMA. */
    return pcm;
}

struct biquad_coefficients { float b0, b1, b2, a1, a2; };
struct biquad_state { float z1, z2; };

/* At 32 kHz, each LR4 edge cascades two identical Butterworth biquads
 * (Q = 1/sqrt(2)): -6 dB at the edge and 24 dB/octave asymptotically.
 * Audition bands: bass 35-250 Hz, mids 250-2000 Hz, treble 2000-12000 Hz.
 * Adjacent edges match at 250 Hz and 2 kHz; bands are auditioned separately.
 * PA0 cycles full -> bass -> mids -> treble -> full.
 * Green/orange/blue identifies each filtered band; all three means full.
 * BAND_FULL uses the phase-matched three-way EQ; zero trims give flat magnitude.
 * All modes retain AGC and the sample-peak limiter.
 * Every mode plays through both ears.
 */
static struct biquad_coefficients edges[BAND_FULL][2] = {
    [BAND_BASS] = {
        {0.9951523845f, -1.9903047690f, 0.9951523845f, -1.9902812695f, 0.9903282685f}, /* 35 Hz HP */
        {0.0005820761f, 0.0011641523f, 0.0005820761f, -1.9306064272f, 0.9329347318f}, /* 250 Hz LP */
    },
    [BAND_MIDS] = {
        {0.9658852897f, -1.9317705795f, 0.9658852897f, -1.9306064272f, 0.9329347318f}, /* 250 Hz HP */
        {0.0299545822f, 0.0599091644f, 0.0299545822f, -1.4542435863f, 0.5740619151f}, /* 2 kHz LP */
    },
    [BAND_TREBLE] = {
        {0.7570763753f, -1.5141527507f, 0.7570763753f, -1.4542435863f, 0.5740619151f}, /* 2 kHz HP */
        {0.5690355937f, 1.1380711875f, 0.5690355937f, 0.9428090416f, 0.3333333333f}, /* 12 kHz LP */
    },
};
static struct biquad_coefficients full_allpass = {
    0.5740619151f, -1.4542435863f, 1.0f, -1.4542435863f, 0.5740619151f
};

static struct biquad_coefficients channel_edges[AUDIO_CHANNELS][BAND_FULL][2];
static struct biquad_coefficients channel_allpass[AUDIO_CHANNELS];
static void init_channel_crossovers(void)
{
    for (unsigned ch=0; ch<AUDIO_CHANNELS; ++ch) {
        for (unsigned b=0; b<BAND_FULL; ++b)
            for (unsigned e=0; e<2; ++e) channel_edges[ch][b][e]=edges[b][e];
        channel_allpass[ch]=full_allpass;
    }
}
#define edges channel_edges[dsp_channel]
#define full_allpass channel_allpass[dsp_channel]

static struct biquad_coefficients butterworth_edge(unsigned frequency, bool highpass)
{
    float k = tanf(3.14159265358979323846f * (float)frequency / 32000.0f);
    float norm = 1.0f / (1.0f + 1.4142135623730951f*k + k*k);
    float b0 = highpass ? norm : k*k*norm;
    return (struct biquad_coefficients){b0, highpass ? -2.0f*b0 : 2.0f*b0, b0,
            2.0f*(k*k-1.0f)*norm, (1.0f-1.4142135623730951f*k+k*k)*norm};
}

static bool configure_crossover(const uint8_t *bytes)
{
    unsigned f[4];
    for (unsigned i=0; i<4; ++i) f[i] = bytes[2*i] | ((unsigned)bytes[2*i+1] << 8);
    if (f[0]<20U || f[3]>14000U) return false;
    for (unsigned i=0; i<3; ++i) if (f[i+1]<f[i]+10U) return false;
    edges[BAND_BASS][0] = butterworth_edge(f[0], true);
    edges[BAND_BASS][1] = butterworth_edge(f[1], false);
    edges[BAND_MIDS][0] = butterworth_edge(f[1], true);
    edges[BAND_MIDS][1] = butterworth_edge(f[2], false);
    edges[BAND_TREBLE][0] = butterworth_edge(f[2], true);
    edges[BAND_TREBLE][1] = butterworth_edge(f[3], false);
    const struct biquad_coefficients *c = &edges[BAND_MIDS][1];
    full_allpass = (struct biquad_coefficients){c->a2,c->a1,1.0f,c->a1,c->a2};
    return true;
}

static struct biquad_state crossover_states[AUDIO_CHANNELS][2][2];
#define crossover_state crossover_states[dsp_channel]
/* Independent user trims, -12..+12 dB; smooth changes over about 5 ms. */
static const float trim_table[25] = {0.2511886432f, 0.2818382931f, 0.3162277660f, 0.3548133892f, 0.3981071706f, 0.4466835922f, 0.5011872336f, 0.5623413252f, 0.6309573445f, 0.7079457844f, 0.7943282347f, 0.8912509381f, 1.0000000000f, 1.1220184543f, 1.2589254118f, 1.4125375446f, 1.5848931925f, 1.7782794100f, 1.9952623150f, 2.2387211386f, 2.5118864315f, 2.8183829313f, 3.1622776602f, 3.5481338923f, 3.9810717055f};
static float trim_target[3] = {1.0f, 1.0f, 1.0f};
static float trim_gain[3] = {1.0f, 1.0f, 1.0f};
static struct biquad_state full_eq_states[AUDIO_CHANNELS][9];
#define full_eq_state full_eq_states[dsp_channel]

#define LIMITER_CEILING 0.8912509381f /* -1 dBFS sample peak. */
#define LIMITER_RELEASE_ALPHA 0.0003124512f /* About 100 ms. */
static float limiter_gain = 1.0f;

/* AGC operates on normalized samples after band gain and before limiting.
 * Measurement: 50 ms; gain reduction: 20 ms; gain recovery: 1 second.
 * Recalculate the desired gain every 128 samples (4 ms).
 * Set AGC_ENABLED to 0 to bypass AGC without changing the limiter.
 */
#ifndef AGC_ENABLED
#define AGC_ENABLED 1
#endif
#define AGC_TARGET_RMS 0.12589254f      /* -18 dBFS detector target */
#define AGC_MAX_GAIN 1.4125375f         /* +3 dB */
#define AGC_MIN_GAIN 0.12589254f        /* -18 dB */
#define AGC_SILENCE_POWER 0.00001f     /* -50 dBFS RMS, squared */
#define AGC_POWER_ALPHA 0.0000624980f /* 500 ms level averaging */
#define AGC_ATTACK_ALPHA 0.0001041612f /* 300 ms gain reduction */
#define AGC_RELEASE_ALPHA 0.0000104166f /* 3 second gain recovery */
#define AGC_CONTROL_SAMPLES 128U

static bool agc_enabled=true;
static float agc_detector_low[AUDIO_CHANNELS];
static float agc_detector(float input,unsigned channel)
{
    /* 150 Hz high-pass in the detector only, never in the audio path. */
    agc_detector_low[channel]+=0.02902291f*(input-agc_detector_low[channel]);
    return input-agc_detector_low[channel];
}
static float agc_power;
static float agc_gain = 1.0f;
static float agc_target_gain = 1.0f;
static unsigned agc_control_count;

static inline float agc_sqrt(float value)
{
#ifdef DSP_HOST_TEST
    return sqrtf(value);
#else
    /* Hardware square root; no libm dependency in the firmware. */
    float result;
    __asm volatile ("vsqrt.f32 %0, %1" : "=t" (result) : "t" (value));
    return result;
#endif
}

static void reset_agc(void)
{
    for (unsigned ch=0;ch<AUDIO_CHANNELS;++ch) agc_detector_low[ch]=0.0f;
    agc_power = 0.0f;
    agc_gain = 1.0f;
    agc_target_gain = 1.0f;
    agc_control_count = 0U;
}

static float apply_agc(float input)
{
    if (!AGC_ENABLED) return input;
    if (!agc_enabled) {
        if (fabsf(1.0f-agc_gain)<0.00001f) agc_gain=1.0f;
        else agc_gain += 0.0006248047f*(1.0f-agc_gain);
        return input*agc_gain;
    }
    float sensed=input;
#if AUDIO_CHANNELS == 1
    sensed=agc_detector(input,0);
#endif
    agc_power += AGC_POWER_ALPHA * (sensed * sensed - agc_power);
    if (++agc_control_count >= AGC_CONTROL_SAMPLES)
    {
        agc_control_count = 0U;
        if (agc_power <= AGC_SILENCE_POWER)
        {
            /* Do not chase silence: gently return toward unity gain. */
            agc_target_gain = 1.0f;
        }
        else
        {
            float gain = AGC_TARGET_RMS / agc_sqrt(agc_power);
            if (gain > AGC_MAX_GAIN)
            {
                gain = AGC_MAX_GAIN;
            }
            else if (gain < AGC_MIN_GAIN)
            {
                gain = AGC_MIN_GAIN;
            }
            agc_target_gain = gain;
        }
    }

    float alpha = (agc_target_gain < agc_gain)
        ? AGC_ATTACK_ALPHA : AGC_RELEASE_ALPHA;
    agc_gain += alpha * (agc_target_gain - agc_gain);
    return input * agc_gain;
}

static uint16_t limit_sample(float output)
{
    float magnitude = (output < 0.0f) ? -output : output;
#if AUDIO_CHANNELS == 1
    if (magnitude > LIMITER_CEILING)
        ++audio_limit_hits[0], ++audio_limit_hits[1];
#endif
    float required_gain = (magnitude > LIMITER_CEILING)
        ? LIMITER_CEILING / magnitude : 1.0f;
    if (required_gain < limiter_gain)
    {
        limiter_gain = required_gain;
    }
    else
    {
        limiter_gain += LIMITER_RELEASE_ALPHA * (required_gain - limiter_gain);
    }
    output *= limiter_gain;
    if (output > LIMITER_CEILING)
    {
        output = LIMITER_CEILING;
    }
    else if (output < -LIMITER_CEILING)
    {
        output = -LIMITER_CEILING;
    }
    return (uint16_t)(int16_t)(output * 32768.0f);
}

static void reset_effects(void);
static void reset_space_effects(void);

static void reset_crossover(void)
{
    for (dsp_channel=0; dsp_channel<AUDIO_CHANNELS; ++dsp_channel)
    {
        for (unsigned i=0; i<9; ++i) full_eq_state[i] = (struct biquad_state){0};
        for (unsigned edge=0; edge<2; ++edge)
            for (unsigned section=0; section<2; ++section)
                crossover_state[edge][section] = (struct biquad_state){0};
    }
    dsp_channel = 0;
    reset_effects();
}


static void show_band(enum audio_band band)
{
    static const uint32_t led_for_band[] = {
        [BAND_BASS] = BASS_LED,
        [BAND_MIDS] = MIDS_LED,
        [BAND_TREBLE] = TREBLE_LED,
        [BAND_FULL] = BAND_LEDS,
    };
    uint32_t led = led_for_band[band];
    REG(GPIOD, GPIO_SET_RESET) = led | ((BAND_LEDS & ~led) << 16);
}

static inline float run_biquad(float input,
                               const struct biquad_coefficients *c,
                               struct biquad_state *state)
{
    float output = c->b0 * input + state->z1;
    state->z1 = c->b1 * input - c->a1 * output + state->z2;
    state->z2 = c->b2 * input - c->a2 * output;
    return output;
}

/* Three-way phase-matched LR4 split for Full mode. Bass receives the
 * equivalent second-order all-pass of the 2 kHz split, so equal trims
 * sum to an all-pass response rather than cancelling near crossovers.
 * Full retains frequencies below 35 Hz and above 12 kHz as before.
 */
static float full_equalizer(float input)
{
    float bass = run_biquad(input, &edges[BAND_BASS][1], &full_eq_state[0]);
    bass = run_biquad(bass, &edges[BAND_BASS][1], &full_eq_state[1]);
    float high = run_biquad(input, &edges[BAND_MIDS][0], &full_eq_state[2]);
    high = run_biquad(high, &edges[BAND_MIDS][0], &full_eq_state[3]);
    float mid = run_biquad(high, &edges[BAND_MIDS][1], &full_eq_state[4]);
    mid = run_biquad(mid, &edges[BAND_MIDS][1], &full_eq_state[5]);
    float treble = run_biquad(high, &edges[BAND_TREBLE][0], &full_eq_state[6]);
    treble = run_biquad(treble, &edges[BAND_TREBLE][0], &full_eq_state[7]);
    bass = run_biquad(bass, &full_allpass, &full_eq_state[8]);
    return bass * trim_gain[0] + mid * trim_gain[1] + treble * trim_gain[2];
}

/* Optional dynamics and tonal effects. All are before the safety limiter.
 * Bass shelf: 120 Hz, 0..9 dB. Compressor: soft knee 6 dB, ratio 2:1,
 * threshold -30..-6 dBFS peak, attack 5 ms, release 150 ms, makeup +1 dB.
 * Loudness: 120 Hz / 4 kHz shelves based on DIGITAL listening attenuation.
 */
static float spectrum_power_db(float power);
static bool compressor_enabled = true, loudness_enabled = true;
static unsigned bass_eq_db = 3U;
static float compressor_threshold = -12.0f;
static unsigned listening_volume_percent = 100U;
static float loudness_amount;
static float compressor_envelope, compressor_gain = 1.0f;
static float compressor_target = 1.0f, compressor_mix = 1.0f;
static unsigned compressor_control;
static const struct biquad_coefficients bass_shelves[10] = {
    {1.0000000000f, 0.0000000000f, 0.0000000000f, 0.0000000000f, 0.0000000000f},
    {1.0009595792f, -1.9675949924f, 0.9672140846f, -1.9676264573f, 0.9681421988f},
    {1.0019208745f, -1.9684816727f, 0.9671740397f, -1.9685447359f, 0.9690318509f},
    {1.0028846857f, -1.9693420812f, 0.9671072637f, -1.9694369795f, 0.9698970510f},
    {1.0038518171f, -1.9701768503f, 0.9670137071f, -1.9703039253f, 0.9707384492f},
    {1.0048230780f, -1.9709865908f, 0.9668933005f, -1.9711462897f, 0.9715566795f},
    {1.0057992835f, -1.9717718911f, 0.9667459544f, -1.9719647688f, 0.9723523603f},
    {1.0067812552f, -1.9725333187f, 0.9665715598f, -1.9727600390f, 0.9731260946f},
    {1.0077698219f, -1.9732714190f, 0.9663699872f, -1.9735327579f, 0.9738784702f},
    {1.0087658203f, -1.9739867168f, 0.9661410874f, -1.9742835642f, 0.9746100603f},
};
static const struct biquad_coefficients loudness_high_shelves[7] = {
    {1.0000000000f, 0.0000000000f, 0.0000000000f, 0.0000000000f, 0.0000000000f},
    {1.0432597292f, -0.9968835689f, 0.3524873321f, -0.9299627385f, 0.3288262308f},
    {1.0883891635f, -1.0537520534f, 0.3727058434f, -0.9170084241f, 0.3243513777f},
    {1.1354672674f, -1.1135476009f, 0.3940440772f, -0.9039466061f, 0.3199103498f},
    {1.1845761829f, -1.1764091476f, 0.4165598599f, -0.8907778364f, 0.3155047316f},
    {1.2358013487f, -1.2424816904f, 0.4403137448f, -0.8775027122f, 0.3111361154f},
    {1.2892316214f, -1.3119165252f, 0.4653691273f, -0.8641218766f, 0.3068061001f},
};
static const float reduction_gains[97] = {1.0000000000f, 0.9440608763f, 0.8912509381f, 0.8413951416f, 0.7943282347f, 0.7498942093f, 0.7079457844f, 0.6683439176f, 0.6309573445f, 0.5956621435f, 0.5623413252f, 0.5308844442f, 0.5011872336f, 0.4731512590f, 0.4466835922f, 0.4216965034f, 0.3981071706f, 0.3758374043f, 0.3548133892f, 0.3349654392f, 0.3162277660f, 0.2985382619f, 0.2818382931f, 0.2660725060f, 0.2511886432f, 0.2371373706f, 0.2238721139f, 0.2113489040f, 0.1995262315f, 0.1883649089f, 0.1778279410f, 0.1678804018f, 0.1584893192f, 0.1496235656f, 0.1412537545f, 0.1333521432f, 0.1258925412f, 0.1188502227f, 0.1122018454f, 0.1059253725f, 0.1000000000f, 0.0944060876f, 0.0891250938f, 0.0841395142f, 0.0794328235f, 0.0749894209f, 0.0707945784f, 0.0668343918f, 0.0630957344f, 0.0595662144f, 0.0562341325f, 0.0530884444f, 0.0501187234f, 0.0473151259f, 0.0446683592f, 0.0421696503f, 0.0398107171f, 0.0375837404f, 0.0354813389f, 0.0334965439f, 0.0316227766f, 0.0298538262f, 0.0281838293f, 0.0266072506f, 0.0251188643f, 0.0237137371f, 0.0223872114f, 0.0211348904f, 0.0199526231f, 0.0188364909f, 0.0177827941f, 0.0167880402f, 0.0158489319f, 0.0149623566f, 0.0141253754f, 0.0133352143f, 0.0125892541f, 0.0118850223f, 0.0112201845f, 0.0105925373f, 0.0100000000f, 0.0094406088f, 0.0089125094f, 0.0084139514f, 0.0079432823f, 0.0074989421f, 0.0070794578f, 0.0066834392f, 0.0063095734f, 0.0059566214f, 0.0056234133f, 0.0053088444f, 0.0050118723f, 0.0047315126f, 0.0044668359f, 0.0042169650f, 0.0039810717f};
static struct biquad_coefficients effects_current[3] = {
    {1,0,0,0,0}, {1,0,0,0,0}, {1,0,0,0,0}
};
static struct biquad_state effects_states[AUDIO_CHANNELS][3];
#define effects_state effects_states[dsp_channel]

static struct biquad_coefficients loudness_curve(const struct biquad_coefficients *table)
{
    float amount=loudness_enabled ? loudness_amount : 0.0f;
    unsigned i=(unsigned)amount;
    if (i>=6U) return table[6];
    float mix=amount-i;
    struct biquad_coefficients c=table[i], d=table[i+1U];
    c.b0+=mix*(d.b0-c.b0);c.b1+=mix*(d.b1-c.b1);c.b2+=mix*(d.b2-c.b2);
    c.a1+=mix*(d.a1-c.a1);c.a2+=mix*(d.a2-c.a2);
    return c;
}

static void reset_effects(void)
{
    reset_space_effects();
    for (dsp_channel=0; dsp_channel<AUDIO_CHANNELS; ++dsp_channel)
        for (unsigned i=0; i<3; ++i) effects_state[i] = (struct biquad_state){0};
    dsp_channel=0;
    compressor_envelope = 0.0f;
    compressor_gain = compressor_target = 1.0f;
    compressor_control = 0U;
}

#if AUDIO_CHANNELS == 1
static void smooth_effect(struct biquad_coefficients *c,
                          const struct biquad_coefficients *target)
{
    const float alpha = 0.0062305094f;
    c->b0 += alpha * (target->b0 - c->b0);
    c->b1 += alpha * (target->b1 - c->b1);
    c->b2 += alpha * (target->b2 - c->b2);
    c->a1 += alpha * (target->a1 - c->a1);
    c->a2 += alpha * (target->a2 - c->a2);
}

#endif
#if AUDIO_CHANNELS == 2
static void smooth_effect_control(struct biquad_coefficients *c,
                                  const struct biquad_coefficients *target)
{
    const float alpha = 0.0951625820f;
    c->b0 += alpha * (target->b0 - c->b0);
    c->b1 += alpha * (target->b1 - c->b1);
    c->b2 += alpha * (target->b2 - c->b2);
    c->a1 += alpha * (target->a1 - c->a1);
    c->a2 += alpha * (target->a2 - c->a2);
}
#endif
static float apply_compressor(float input)
{
    if (!compressor_enabled && compressor_mix<0.00001f) {
        compressor_mix=0.0f;
        compressor_gain=compressor_target=1.0f;
        compressor_envelope=fabsf(input);
        compressor_control=0U;
        return input;
    }
    float magnitude = input < 0.0f ? -input : input;
    compressor_envelope *= 0.9993751953f; /* 50 ms peak detector release. */
    if (magnitude > compressor_envelope) compressor_envelope = magnitude;
    if (++compressor_control == 16U)
    {
        compressor_control = 0U;
        float above = spectrum_power_db(compressor_envelope * compressor_envelope)
                    - compressor_threshold;
        float reduction = above <= -3.0f ? 0.0f :
            above >= 3.0f ? 0.5f * above :
            0.5f * (above + 3.0f) * (above + 3.0f) / 12.0f;
        if (reduction > 48.0f) reduction = 48.0f;
        float position = reduction * 2.0f;
        unsigned index = (unsigned)position;
        compressor_target = reduction_gains[index];
        if (index < 96U)
            compressor_target += (position - index) *
                (reduction_gains[index + 1U] - reduction_gains[index]);
    }
    float alpha = compressor_target < compressor_gain ? 0.0062305094f : 0.0002083116f;
    compressor_gain += alpha * (compressor_target - compressor_gain);
    compressor_mix += 0.0062305094f * ((compressor_enabled ? 1.0f : 0.0f) - compressor_mix);
    return input * (1.0f + compressor_mix * (compressor_gain * 1.1220185f - 1.0f));
}

#if AUDIO_CHANNELS == 1
static float apply_effects(float input)
{
    smooth_effect(&effects_current[0], &bass_shelves[bass_eq_db]);
    float output = run_biquad(input, &effects_current[0], &effects_state[0]);
    output = apply_compressor(apply_agc(output));
    struct biquad_coefficients low=loudness_curve(bass_shelves), high=loudness_curve(loudness_high_shelves);
    smooth_effect(&effects_current[1], &low);
    smooth_effect(&effects_current[2], &high);
    output = run_biquad(output, &effects_current[1], &effects_state[1]);
    return run_biquad(output, &effects_current[2], &effects_state[2]);
}
#endif

/* Mono echo and Schroeder room reverb. Float delay lines retain headroom;
 * feedback stays below unity. Logical resets avoid clearing large buffers
 * during a 4 ms DMA refill. Mix/parameter changes are smoothed.
 */
#define ECHO_CAPACITY 9601U /* 300 ms at 32 kHz, plus one sample. */
#if AUDIO_CHANNELS == 2
/* Q13 delay storage gives +/-4 internal headroom while keeping both
 * independent delay/reverb histories within the F411's 128 KB RAM. */
typedef int16_t delay_sample;
static float delay_read(delay_sample value) { return (float)value / 8192.0f; }
static delay_sample delay_write(float value)
{
    if (value > 3.9998f) value = 3.9998f;
    if (value < -4.0f) value = -4.0f;
    return (int16_t)(value * 8192.0f);
}
#else
typedef float delay_sample;
static float delay_read(delay_sample value) { return value; }
static delay_sample delay_write(float value) { return value; }
#endif
static delay_sample echo_lines[AUDIO_CHANNELS][ECHO_CAPACITY];
#define echo_line echo_lines[dsp_channel]
static unsigned echo_writes[AUDIO_CHANNELS], echo_filleds[AUDIO_CHANNELS];
#define echo_write echo_writes[dsp_channel]
#define echo_filled echo_filleds[dsp_channel]
static float echo_mix_target = 0.15f, echo_mix;
static unsigned echo_delay = 5760U; /* 180 ms */
static unsigned echo_old_delay = 5760U;
static float echo_delay_blend = 1.0f;
static delay_sample room_lines[AUDIO_CHANNELS][4928];
#define room_line room_lines[dsp_channel]
static const unsigned room_length[4] = {997U,1151U,1327U,1453U};
static const unsigned room_offset[4] = {0U,997U,2148U,3475U};
static const float room_feedback[4] = {0.72f,0.74f,0.76f,0.78f};
static unsigned room_positions[AUDIO_CHANNELS][4], room_filleds[AUDIO_CHANNELS][4];
#define room_position room_positions[dsp_channel]
#define room_filled room_filleds[dsp_channel]
static float room_dampings[AUDIO_CHANNELS][4];
#define room_damping room_dampings[dsp_channel]
static delay_sample room_allpasses[AUDIO_CHANNELS][318];
#define room_allpass room_allpasses[dsp_channel]
static unsigned allpass_positions[AUDIO_CHANNELS][2], allpass_filleds[AUDIO_CHANNELS][2];
#define allpass_position allpass_positions[dsp_channel]
#define allpass_filled allpass_filleds[dsp_channel]
static float room_mix_target = 0.10f, room_mix;
static unsigned fade_samples = 2560U, fade_elapseds[AUDIO_CHANNELS];
#define fade_elapsed fade_elapseds[dsp_channel]
static unsigned fade_out_total;
static uint32_t fade_tail_remaining = 0xffffffffU;
static float playback_fade_gain = 1.0f;

static void reset_space_channel(void)
{
    echo_write = echo_filled = 0U;
    echo_old_delay = echo_delay;
    echo_delay_blend = 1.0f;
    for (unsigned i = 0U; i < 4U; ++i)
    {
        room_position[i] = room_filled[i] = 0U;
        room_damping[i] = 0.0f;
    }
    for (unsigned i = 0U; i < 2U; ++i)
        allpass_position[i] = allpass_filled[i] = 0U;
    fade_elapsed = 0U;
    fade_out_total = 0U;
    fade_tail_remaining = 0xffffffffU;
    playback_fade_gain = fade_samples ? 0.0f : 1.0f;
}

static void reset_space_effects(void)
{
    for (dsp_channel=0; dsp_channel<AUDIO_CHANNELS; ++dsp_channel) reset_space_channel();
    dsp_channel=0;
}

static float echo_tap(unsigned delay)
{
    if (delay == 0U || echo_filled < delay) return 0.0f;
    unsigned read = (echo_write >= delay) ? echo_write - delay :
                    echo_write + ECHO_CAPACITY - delay;
    return delay_read(echo_line[read]);
}

static float apply_space_effects(float input)
{
    echo_mix += 0.0031201223f * ((echo_delay ? echo_mix_target : 0.0f) - echo_mix); /* 10 ms */
    room_mix += 0.0031201223f * (room_mix_target - room_mix);
    float output = input;
    if (echo_mix > 0.000001f || (echo_delay && echo_mix_target > 0.0f))
    {
    float delayed = echo_tap(echo_delay);
    if (echo_delay_blend < 1.0f)
    {
        delayed = echo_tap(echo_old_delay) * (1.0f - echo_delay_blend)
                + delayed * echo_delay_blend;
        echo_delay_blend += 1.0f / 640.0f; /* 20 ms crossfade between taps. */
        if (echo_delay_blend > 1.0f) echo_delay_blend = 1.0f;
    }
    echo_line[echo_write] = delay_write(input + 0.35f * delayed);
    if (++echo_write == ECHO_CAPACITY) echo_write = 0U;
    if (echo_filled < ECHO_CAPACITY) ++echo_filled;
    output += echo_mix * delayed;
    }
    else
    {
        echo_mix = 0.0f;
        echo_filled = echo_write = 0U;
    }
    if (room_mix > 0.000001f || room_mix_target > 0.0f)
    {
    float room = 0.0f;
    for (unsigned i = 0U; i < 4U; ++i)
    {
        unsigned address = room_offset[i] + room_position[i];
        float old = room_filled[i] < room_length[i] ? 0.0f : delay_read(room_line[address]);
        room_damping[i] += 0.55f * (old - room_damping[i]);
        room_line[address] = delay_write(output * 0.25f + room_feedback[i] * room_damping[i]);
        room += old;
        if (++room_position[i] == room_length[i]) room_position[i] = 0U;
        if (room_filled[i] < room_length[i]) ++room_filled[i];
    }
    /* Two unity-magnitude all-pass diffusers. */
    for (unsigned i = 0U; i < 2U; ++i)
    {
        unsigned length = i ? 191U : 127U;
        unsigned address = (i ? 127U : 0U) + allpass_position[i];
        float old = allpass_filled[i] < length ? 0.0f : delay_read(room_allpass[address]);
        float diffused = old - 0.5f * room;
        room_allpass[address] = delay_write(room + 0.5f * diffused);
        room = diffused;
        if (++allpass_position[i] == length) allpass_position[i] = 0U;
        if (allpass_filled[i] < length) ++allpass_filled[i];
    }
    output += room_mix * room;
    }
    else
    {
        room_mix = 0.0f;
        /* Invalidate history without clearing large delay buffers. */
        for (unsigned i=0; i<4; ++i)
        {
            room_filled[i] = room_position[i] = 0U;
            room_damping[i] = 0.0f;
        }
        for (unsigned i=0; i<2; ++i)
            allpass_filled[i] = allpass_position[i] = 0U;
    }
    float fade = 1.0f;
    if (fade_elapsed != 0xffffffffU) ++fade_elapsed;
    if (fade_samples && fade_elapsed < fade_samples)
        fade = (float)fade_elapsed / (float)fade_samples;
    if (fade_out_total && fade_tail_remaining <= fade_out_total)
        fade *= (float)(fade_tail_remaining - (fade_tail_remaining != 0U)) /
                (float)fade_out_total;
    playback_fade_gain = fade;
    return output * fade;
}

#if AUDIO_CHANNELS == 1
static uint16_t filter_sample(uint16_t pcm, enum audio_band band)
{
    int32_t sample = pcm;
    if (sample >= 32768)
    {
        sample -= 65536;
    }
    for (unsigned i = 0U; i < 3U; ++i)
        trim_gain[i] += 0.0062305094f * (trim_target[i] - trim_gain[i]);
    if (processing_bypass) return record_output(pcm,band);
    if (!crossover_processing)
        return record_output(limit_sample(apply_space_effects(apply_effects((float)sample/32768.0f))),band);
    if (band == BAND_FULL)
    {
        return record_output(limit_sample(apply_space_effects(apply_effects(
            full_equalizer((float)sample * (1.0f / 32768.0f))))), band);
    }

    /* Only process the auditioned band: four biquads instead of twelve.
     * Each high/low edge is two identical Butterworth sections (LR4).
     * Reset state when selecting a new band so stale history is not reused.
     */
    float output = (float)sample;
    for (unsigned edge = 0U; edge < 2U; ++edge)
    {
        output = run_biquad(output, &edges[band][edge],
                            &crossover_state[edge][0]);
        output = run_biquad(output, &edges[band][edge],
                            &crossover_state[edge][1]);
    }

    return record_output(limit_sample(apply_space_effects(apply_effects(
        output * band_gain[band] * trim_gain[band] * (1.0f / 32768.0f)))), band);
}

#else
static float stereo_band_sample(uint16_t pcm, enum audio_band band)
{
    float output = (float)(int16_t)pcm / 32768.0f;
    if (!crossover_processing) {}
    else if (band == BAND_FULL) output = full_equalizer(output);
    else
    {
        for (unsigned edge=0; edge<2; ++edge)
            for (unsigned section=0; section<2; ++section)
                output = run_biquad(output, &edges[band][edge], &crossover_state[edge][section]);
        output *= band_gain[band] * trim_gain[band];
    }
    return run_biquad(output, &effects_current[0], &effects_state[0]);
}

static void filter_stereo(uint16_t left, uint16_t right, enum audio_band band, uint16_t *out)
{
    if (processing_bypass) {
        out[0]=left;out[1]=right;
        record_output(spectrum_channel ? right:left,band);
        return;
    }
    static unsigned coefficient_phase;
    /* Shared coefficient targets change at 2 kHz. Preserve the original
     * 5 ms exponential response over each 16-sample control interval. */
    if ((coefficient_phase++ & 15U) == 0U)
    {
    for (unsigned i=0; i<3; ++i) trim_gain[i] += 0.0951625820f*(trim_target[i]-trim_gain[i]);
    smooth_effect_control(&effects_current[0], &bass_shelves[bass_eq_db]);
    struct biquad_coefficients low=loudness_curve(bass_shelves), high=loudness_curve(loudness_high_shelves);
    smooth_effect_control(&effects_current[1], &low);
    smooth_effect_control(&effects_current[2], &high);
    }
    dsp_channel=0; float samples[2] = {stereo_band_sample(left,band),0};
    dsp_channel=1; samples[1] = stereo_band_sample(right,band);
    float left_peak = fabsf(samples[0]), right_peak = fabsf(samples[1]);
    float detector = left_peak > right_peak ? left_peak : right_peak;
    /* Linked dynamics preserve channel balance, including anti-phase inputs. */
    float sensed=detector;
    if (agc_enabled) {
        float dl=fabsf(agc_detector(samples[0],0)),dr=fabsf(agc_detector(samples[1],1));
        sensed=dl>dr ? dl:dr;
    }
    (void)apply_agc(sensed);
    (void)apply_compressor(detector*agc_gain);
    float gain = agc_gain * (1.0f+compressor_mix*(compressor_gain*1.1220185f-1.0f));
    for (dsp_channel=0; dsp_channel<2; ++dsp_channel)
    {
        float sample = samples[dsp_channel] * gain;
        sample = run_biquad(sample,&effects_current[1],&effects_state[1]);
        sample = run_biquad(sample,&effects_current[2],&effects_state[2]);
        samples[dsp_channel] = apply_space_effects(sample);
    }
    left_peak = fabsf(samples[0]); right_peak = fabsf(samples[1]);
    if (left_peak > LIMITER_CEILING) ++audio_limit_hits[0];
    if (right_peak > LIMITER_CEILING) ++audio_limit_hits[1];
    (void)limit_sample(left_peak > right_peak ? left_peak : right_peak);
    for (unsigned channel=0; channel<2; ++channel)
    {
        float sample = samples[channel] * limiter_gain;
        if (sample>LIMITER_CEILING) sample=LIMITER_CEILING;
        if (sample<-LIMITER_CEILING) sample=-LIMITER_CEILING;
        out[channel]=(uint16_t)(int16_t)(sample*32768.0f);
    }
    dsp_channel=0;
    record_output(out[spectrum_channel],band); /* Alternate analysis only; stereo audio is unchanged. */
}
#endif

/* Listening gain is AFTER the limiter and spectrum capture so AGC cannot
 * undo volume changes. Q + percent + mute uses a block-header boundary.
 * 90 = -6 dB, 100 = unity, 0 = silence; 5 ms gain smoothing.
 */
static const float listening_gains[101] = {
    0.0000000000f,
    0.0010715193f,
    0.0011481536f,
    0.0012302688f,
    0.0013182567f,
    0.0014125375f,
    0.0015135612f,
    0.0016218101f,
    0.0017378008f,
    0.0018620871f,
    0.0019952623f,
    0.0021379621f,
    0.0022908677f,
    0.0024547089f,
    0.0026302680f,
    0.0028183829f,
    0.0030199517f,
    0.0032359366f,
    0.0034673685f,
    0.0037153523f,
    0.0039810717f,
    0.0042657952f,
    0.0045708819f,
    0.0048977882f,
    0.0052480746f,
    0.0056234133f,
    0.0060255959f,
    0.0064565423f,
    0.0069183097f,
    0.0074131024f,
    0.0079432823f,
    0.0085113804f,
    0.0091201084f,
    0.0097723722f,
    0.0104712855f,
    0.0112201845f,
    0.0120226443f,
    0.0128824955f,
    0.0138038426f,
    0.0147910839f,
    0.0158489319f,
    0.0169824365f,
    0.0181970086f,
    0.0194984460f,
    0.0208929613f,
    0.0223872114f,
    0.0239883292f,
    0.0257039578f,
    0.0275422870f,
    0.0295120923f,
    0.0316227766f,
    0.0338844156f,
    0.0363078055f,
    0.0389045145f,
    0.0416869383f,
    0.0446683592f,
    0.0478630092f,
    0.0512861384f,
    0.0549540874f,
    0.0588843655f,
    0.0630957344f,
    0.0676082975f,
    0.0724435960f,
    0.0776247117f,
    0.0831763771f,
    0.0891250938f,
    0.0954992586f,
    0.1023292992f,
    0.1096478196f,
    0.1174897555f,
    0.1258925412f,
    0.1348962883f,
    0.1445439771f,
    0.1548816619f,
    0.1659586907f,
    0.1778279410f,
    0.1905460718f,
    0.2041737945f,
    0.2187761624f,
    0.2344228815f,
    0.2511886432f,
    0.2691534804f,
    0.2884031503f,
    0.3090295433f,
    0.3311311215f,
    0.3548133892f,
    0.3801893963f,
    0.4073802778f,
    0.4365158322f,
    0.4677351413f,
    0.5011872336f,
    0.5370317964f,
    0.5754399373f,
    0.6165950019f,
    0.6606934480f,
    0.7079457844f,
    0.7585775750f,
    0.8128305162f,
    0.8709635900f,
    0.9332543008f,
    1.0000000000f
};
static float listening_target = 1.0f;
static float listening_gain = 1.0f;
static float channel_targets[2] = {1.0f, 1.0f};
static float channel_gains[2] = {1.0f, 1.0f};
static uint16_t channel_listening_sample(uint16_t pcm, unsigned channel)
{
    channel_gains[channel] += 0.0062305094f * (channel_targets[channel] - channel_gains[channel]);
    if (channel_targets[channel] == 0.0f && channel_gains[channel] < 0.00001f)
        channel_gains[channel] = 0.0f;
    return (uint16_t)(int16_t)((float)(int16_t)pcm * channel_gains[channel]);
}
static uint16_t listening_sample(uint16_t pcm)
{
    listening_gain += 0.0062305094f * (listening_target - listening_gain);
    int32_t value = pcm;
    if (value >= 32768) value -= 65536;
    if (listening_target == 0.0f && listening_gain < 0.00001f)
        listening_gain = 0.0f;
    return (uint16_t)(int16_t)((float)value * listening_gain);
}

static void audio_word(uint16_t word)
{
    *(volatile uint16_t *)(SPI3 + SPI_DATA) = word;
}

static void delay_us(uint32_t us)
{
    REG(SYSTICK, 0x04U) = CPU_MHZ * us - 1U;
    REG(SYSTICK, 0x08U) = 0U;
    REG(SYSTICK, 0x00U) = BIT(2) | BIT(0);
    while ((REG(SYSTICK, 0x00U) & BIT(16)) == 0U)
    {
        /* Keep sending silence while the DAC powers up. */
        if ((REG(SPI3, I2S_CONFIG) & BIT(10)) != 0U &&
            (REG(SPI3, SPI_STATUS) & BIT(1)) != 0U)
        {
            audio_word(0U);
        }
    }
    REG(SYSTICK, 0x00U) = 0U;
}

static void pin_mode(uint32_t port, unsigned pin, unsigned mode)
{
    unsigned shift = pin * 2U;
    REG(port, GPIO_MODE) = (REG(port, GPIO_MODE) & ~(3UL << shift)) |
                           ((uint32_t)mode << shift);
}

static void alternate_pin(uint32_t port, unsigned pin, unsigned af)
{
    unsigned offset = GPIO_AF_LOW + (pin / 8U) * 4U;
    unsigned shift = (pin % 8U) * 4U;
    REG(port, offset) = (REG(port, offset) & ~(15UL << shift)) |
                       ((uint32_t)af << shift);
    REG(port, GPIO_SPEED) |= 2UL << (pin * 2U);
    pin_mode(port, pin, 2U);
}

static void drive_i2c(uint32_t pin, bool released)
{
    REG(GPIOB, GPIO_SET_RESET) = released ? pin : (pin << 16);
    delay_us(5U);
}

static void i2c_start(void)
{
    drive_i2c(SDA, true);
    drive_i2c(SCL, true);
    drive_i2c(SDA, false);
    drive_i2c(SCL, false);
}

static void i2c_stop(void)
{
    drive_i2c(SDA, false);
    drive_i2c(SCL, true);
    drive_i2c(SDA, true);
}

static bool i2c_write(uint8_t byte)
{
    for (unsigned mask = 0x80U; mask != 0U; mask >>= 1)
    {
        drive_i2c(SDA, (byte & mask) != 0U);
        drive_i2c(SCL, true);
        drive_i2c(SCL, false);
    }

    drive_i2c(SDA, true);
    drive_i2c(SCL, true);
    bool ack = (REG(GPIOB, GPIO_INPUT) & SDA) == 0U;
    drive_i2c(SCL, false);
    return ack;
}

static bool codec_write(uint8_t address, uint8_t value)
{
    i2c_start();
    bool ok = i2c_write(CODEC_ADDRESS << 1) &&
              i2c_write(address) && i2c_write(value);
    i2c_stop();
    return ok;
}

static bool codec_read(uint8_t address, uint8_t *value)
{
    i2c_start();
    bool ok = i2c_write(CODEC_ADDRESS << 1) && i2c_write(address);
    if (ok)
    {
        i2c_start();
        ok = i2c_write((CODEC_ADDRESS << 1) | 1U);
    }
    if (ok)
    {
        *value = 0U;
        drive_i2c(SDA, true);
        for (unsigned bit = 0U; bit < 8U; ++bit)
        {
            drive_i2c(SCL, true);
            *value = (uint8_t)((*value << 1) |
                     ((REG(GPIOB, GPIO_INPUT) & SDA) != 0U));
            drive_i2c(SCL, false);
        }
        /* Keep SDA released for NACK after the single byte. */
        drive_i2c(SCL, true);
        drive_i2c(SCL, false);
    }
    i2c_stop();
    return ok;
}

static bool codec_configure(void)
{
    REG(GPIOD, GPIO_SET_RESET) = CODEC_RESET << 16;
    pin_mode(GPIOD, 4U, 1U);
    REG(GPIOB, GPIO_SET_RESET) = SDA | SCL;
    REG(GPIOB, GPIO_TYPE) |= SDA | SCL;
    pin_mode(GPIOB, 6U, 1U);
    pin_mode(GPIOB, 9U, 1U);
    delay_us(2000U);
    REG(GPIOD, GPIO_SET_RESET) = CODEC_RESET;
    delay_us(2000U);

    uint8_t trim;
    if (!codec_write(0x00U, 0x99U) || !codec_write(0x47U, 0x80U) ||
        !codec_read(0x32U, &trim) ||
        !codec_write(0x32U, trim | 0x80U) ||
        !codec_write(0x32U, trim & 0x7FU) ||
        !codec_write(0x00U, 0x00U))
    {
        return false;
    }

    return codec_write(0x04U, 0xAFU) && /* Headphones on, speakers off. */
           codec_write(0x05U, 0x81U) && /* Auto-detect clock ratio. */
           codec_write(0x06U, 0x04U) && /* Slave, Philips I2S. */
           codec_write(0x0FU, 0x00U) && /* Unmute headphone channels. */
           codec_write(0x22U, HEADPHONE_VOLUME) &&
           codec_write(0x23U, HEADPHONE_VOLUME);
}

static void i2s_init(void)
{
    alternate_pin(GPIOA, 4U, 6U);  /* WS */
    alternate_pin(GPIOC, 7U, 6U);  /* MCLK */
    alternate_pin(GPIOC, 10U, 6U); /* SCK */
    alternate_pin(GPIOC, 12U, 6U); /* SD */

    /* HSI / 10 x 256 / 5 = 81.92 MHz on the F411's audio PLL. */
    REG(RCC, 0x84U) = (5UL << 28) | (256UL << 6) | 10UL;
    REG(RCC, 0x00U) |= BIT(26);
    while ((REG(RCC, 0x00U) & BIT(27)) == 0U) {}

    /* 81.92 MHz / (2 x 5) = 8.192 MHz MCLK = 256 x 32 kHz. */
    REG(SPI3, I2S_CONFIG) = BIT(11) | BIT(9); /* Master TX, I2S, 16-bit. */
    REG(SPI3, I2S_PRESCALER) = BIT(9) | 5U;
    REG(SPI3, I2S_CONFIG) |= BIT(10);
}

static unsigned uart_tx_free(void)
{
    return UART_TX_BYTES - (uart_tx_write - uart_tx_read);
}

static void uart_send(uint8_t byte)
{
    if (!uart_irq_ready)
    {
        while ((REG(USART2, USART_STATUS) & BIT(7)) == 0U) {}
        REG(USART2, USART_DATA) = byte;
        return;
    }
    while (uart_tx_free() == 0U) {}
    uart_tx[uart_tx_write % UART_TX_BYTES] = byte;
    ++uart_tx_write;
    REG(USART2, USART_CONTROL1) |= BIT(7); /* Drain TX ring by interrupt. */
}

#include "post_dsp_spectrum.h"

static void audio_dma_start(void)
{
    REG(RCC, 0x30U) |= BIT(21); /* DMA1 clock. */
    (void)REG(RCC, 0x30U);
    REG(SPI3, I2S_CONFIG) &= ~BIT(10);
    REG(DMA1_STREAM7, 0x00U) &= ~BIT(0);
    while ((REG(DMA1_STREAM7, 0x00U) & BIT(0)) != 0U) {}
    REG(DMA1, 0x0CU) = DMA_HT | DMA_TC | DMA_ERRORS;
    REG(DMA1_STREAM7, 0x08U) = SPI3 + SPI_DATA;
    REG(DMA1_STREAM7, 0x0CU) = (uint32_t)dma_audio;
    REG(DMA1_STREAM7, 0x04U) = AUDIO_DMA_WORDS;
    REG(DMA1_STREAM7, 0x14U) = 0U; /* Direct mode. */
    /* Channel 0, high priority, 16-bit memory/peripheral, increment,
     * circular memory-to-peripheral transfer. No DMA interrupts needed.
     */
    REG(DMA1_STREAM7, 0x00U) = (2UL << 16) | BIT(13) | BIT(11) |
                              BIT(10) | BIT(8) | BIT(6);
    __asm volatile ("dmb" ::: "memory");
    REG(DMA1_STREAM7, 0x00U) |= BIT(0);
    REG(SPI3, 0x04U) |= BIT(1); /* TX DMA request enable. */
    REG(SPI3, I2S_CONFIG) |= BIT(10);
}

static void system_clock_init(void)
{
    /* HSI /16 gives a 1 MHz PLL input. Stereo uses rated 100 MHz. */
    REG(RCC, 0x40U) |= BIT(28); /* PWR clock for voltage scale 1. */
    (void)REG(RCC, 0x40U);
    REG(0x40007000UL, 0x00U) |= 3UL << 14;
    const unsigned latency = CPU_MHZ > 84U ? 3U : 2U;
    REG(FLASH, 0x00U) = (REG(FLASH, 0x00U) & ~7UL) |
                       latency | BIT(8) | BIT(9) | BIT(10);
    while ((REG(FLASH, 0x00U) & 7U) != latency) {}
    REG(RCC, 0x04U) = 16UL | ((CPU_MHZ*4UL) << 6) | BIT(16) | (6UL << 24);
    REG(RCC, 0x08U) = (REG(RCC, 0x08U) & ~(7UL << 10)) |
                     (4UL << 10); /* APB1 /2 = 36 MHz. */
    REG(RCC, 0x00U) |= BIT(24);
    while ((REG(RCC, 0x00U) & BIT(25)) == 0U) {}
    while ((REG(0x40007000UL, 0x04U) & BIT(14)) == 0U) {}
    REG(RCC, 0x08U) = (REG(RCC, 0x08U) & ~3UL) | 2UL;
    while ((REG(RCC, 0x08U) & (3UL << 2)) != (2UL << 2)) {}
}

static void audio_main(void) __attribute__((noinline));

/* Keep this wrapper free of floating point: a compiler-generated FP register
 * save in audio_main's prologue also requires CP10/CP11 to be enabled first.
 */
int main(void)
{
    REG(0xE000ED00UL, 0x88U) |= 0xFUL << 20;
    __asm volatile ("dsb\n\tisb" ::: "memory");
    audio_main();
}

static void audio_main(void)
{
    /* Flush tiny filter tails to zero to avoid slow subnormal operations. */
    uint32_t fpscr;
    __asm volatile ("vmrs %0, fpscr" : "=r" (fpscr));
    fpscr |= BIT(24);
    __asm volatile ("vmsr fpscr, %0" :: "r" (fpscr) : "memory");
    system_clock_init();
    REG(RCC, 0x30U) |= BIT(0) | BIT(1) | BIT(2) | BIT(3);
    REG(RCC, 0x40U) |= BIT(17) | BIT(15); /* USART2EN and SPI3EN. */
    (void)REG(RCC, 0x30U);
    (void)REG(RCC, 0x40U);

    enum audio_band band = BAND_FULL; /* Crossover bypass; AGC/limiter enabled. */
    REG(GPIOD, GPIO_TYPE) &= ~(BAND_LEDS | PLAYBACK_LED);
    REG(GPIOD, GPIO_SET_RESET) = PLAYBACK_LED << 16;
    show_band(band);
    pin_mode(GPIOD, 12U, 1U);
    pin_mode(GPIOD, 13U, 1U);
    pin_mode(GPIOD, 14U, 1U);
    pin_mode(GPIOD, 15U, 1U);

    pin_mode(GPIOA, 0U, 0U);
    REG(GPIOA, GPIO_PULL) = (REG(GPIOA, GPIO_PULL) & ~3UL) | BIT(1);
    alternate_pin(GPIOA, 2U, 7U); /* USART2 TX */
    REG(GPIOA, GPIO_PULL) = (REG(GPIOA, GPIO_PULL) & ~(3UL << 6)) | BIT(6);
    alternate_pin(GPIOA, 3U, 7U); /* USART2 RX */
    REG(USART2, USART_BAUD) = (APB1_HZ + UART_BAUD_RATE/2U) / UART_BAUD_RATE;
    REG(USART2, USART_CONTROL1) = BIT(13) | BIT(3) | BIT(2);
    REG(USART2, USART_CONTROL2) = BIT(14) | BIT(6) | BIT(5); /* LIN, break IRQ, 11-bit break. */

    bool codec_ok = codec_configure();
    if (codec_ok)
    {
        i2s_init();
        /* Prime both slots before powering up the DAC. */
        while ((REG(SPI3, SPI_STATUS) & BIT(1)) == 0U) {}
        audio_word(0U);
        while ((REG(SPI3, SPI_STATUS) & BIT(1)) == 0U) {}
        audio_word(0U);
        codec_ok = codec_write(0x02U, 0x9EU);
    }
    if (!codec_ok)
    {
        for (;;)
        {
            if ((REG(USART2, USART_STATUS) & BIT(5)) != 0U)
            {
                (void)REG(USART2, USART_DATA);
                uart_send('C'); /* Codec initialization failed. */
            }
        }
    }

    REG(0xE000EDFCUL, 0U) |= BIT(24); /* DEMCR.TRCENA: cycle timing. */
    DWT_CYCCNT = 0U;
    REG(0xE0001000UL, 0U) |= BIT(0); /* DWT.CTRL.CYCCNTENA */
    init_channel_crossovers();
    usage_init();
    audio_dma_start();

    /* Clear any stale receive/error flags before accepting a new stream. */
    (void)REG(USART2, USART_STATUS);
    (void)REG(USART2, USART_DATA);
    REG(0xE000E100UL, 0x04U) = BIT(6); /* NVIC USART2 IRQ 38 enable. */
    uart_irq_ready = true;
#if AUDIO_CHANNELS == 2
    uart_rx_dma_start();
#else
    REG(USART2, USART_CONTROL1) |= BIT(5); /* RXNE interrupt enable. */
#endif

    uint32_t write_index = 0U;
    uint32_t read_index = 0U;
    unsigned bytes_left = 0U;
    unsigned volume_bytes = 0U;
    unsigned processing_bytes=0U;
    unsigned channel_bytes = 0U;
    uint8_t channel_codes[3];
    unsigned trim_bytes = 0U;
    unsigned effect_bytes = 0U;
    unsigned space_bytes = 0U;
    unsigned crossover_bytes = 0U;
    uint8_t crossover_codes[16];
    unsigned crossover_length=8U;
    uint8_t space_codes[4];
    uint8_t effect_codes[3];
    uint8_t trim_codes[3];
    uint8_t volume_percent = 100U;
    unsigned button_frames = 0U;
    bool button_pressed = false;
    uint8_t low_byte = 0U;
    bool active = false;
    bool awaiting_header = false;
    bool playing = false;
    bool end = false;
    bool draining = false;
    unsigned drain_halves = 0U;
    bool playback_led_on = false;
    bool fault = false;
    bool refill_late = false;

    for (;;)
    {
#if AUDIO_CHANNELS == 2
        uart_rx_dma_poll();
#endif
        /* DMA keeps I2S clocked continuously. Refill only the half that
         * has finished playing; there is 4 ms to prepare the next block.
         */
        uint32_t dma_status = REG(DMA1, 0x04U);
        if (!fault && (refill_late || (dma_status & DMA_ERRORS) != 0U ||
            (dma_status & (DMA_HT | DMA_TC)) == (DMA_HT | DMA_TC)))
        {
            if (refill_late || (dma_status & (DMA_HT | DMA_TC)) == (DMA_HT | DMA_TC))
                ++audio_dma_deadlines;
            if (dma_status & DMA_ERRORS) ++audio_dma_errors;
            /* Report the fatal event BEFORE 'A' stops the host reader. Only
             * fault handling may wait for telemetry space; normal audio never does. */
            if (spectrum_enabled) while (!audio_diagnostics_send()) {}
            spectrum_stop();
            uart_send('A');
            fault = true;
            active = false;
            playing = false;
            end = false;
            draining = false;
            REG(USART2, USART_CONTROL1) &= ~BIT(5);
        }
        uint32_t completed = dma_status & (DMA_HT | DMA_TC);
        if (completed != 0U)
        {
            uint32_t refill_started = DWT_CYCCNT;
            unsigned offset = (completed & DMA_HT) ? 0U : AUDIO_HALF_WORDS;
            REG(DMA1, 0x0CU) = completed | (dma_status & DMA_ERRORS);
            if (draining && drain_halves != 0U)
            {
                --drain_halves;
            }

            bool button_high = (REG(GPIOA, GPIO_INPUT) & USER_BUTTON) != 0U;
            if (button_high == button_pressed)
            {
                button_frames = 0U;
            }
            else
            {
                button_frames += AUDIO_HALF_FRAMES;
                if (button_frames >= DEBOUNCE_FRAMES)
                {
                    button_pressed = button_high;
                    button_frames = 0U;
                    if (button_pressed)
                    {
                        band = (band == BAND_FULL) ? BAND_BASS : band + 1;
                        reset_crossover();
                        spectrum_mode_change(band);
                        show_band(band);
                    }
                }
            }

            bool have_audio = playing &&
                (read_index != write_index || draining);
            if (have_audio != playback_led_on)
            {
                REG(GPIOD, GPIO_SET_RESET) =
                    have_audio ? PLAYBACK_LED : (PLAYBACK_LED << 16);
                playback_led_on = have_audio;
            }
            for (unsigned frame = 0U; frame < AUDIO_HALF_FRAMES; ++frame)
            {
                if (playing && !end)
                {
                    uint32_t buffered = (write_index - read_index) / AUDIO_CHANNELS;
                    if (buffered < audio_buffer_min) audio_buffer_min = buffered;
                    if (buffered == 0U)
                    {
                        if (!audio_in_underrun) ++audio_underruns;
                        audio_in_underrun = true;
                        ++audio_missing_frames;
                    }
                    else audio_in_underrun = false;
                }
                else audio_in_underrun = false;
#if AUDIO_CHANNELS == 2
                uint16_t output[2] = {0,0};
                if (playing && write_index-read_index >= 2U)
                {
                    fade_tail_remaining = end ? (write_index-read_index)/2U : 0xffffffffU;
                    uint16_t left=ring[read_index++ % RING_FRAMES];
                    uint16_t right=ring[read_index++ % RING_FRAMES];
                    filter_stereo(left,right,band,output);
                    output[0]=channel_listening_sample(listening_sample(output[0]),0U);
                    output[1]=channel_listening_sample(listening_sample(output[1]),1U);
                }
                dma_audio[offset+2U*frame]=output[0];
                dma_audio[offset+2U*frame+1U]=output[1];
#else
                uint16_t sample = 0U;
                if (playing && read_index != write_index)
                {
                    fade_tail_remaining = end ? write_index - read_index : 0xffffffffU;
                    sample = listening_sample(filter_sample(ring[read_index++ % RING_FRAMES], band));
                }
                dma_audio[offset + 2U * frame] = channel_listening_sample(sample,0U);
                dma_audio[offset + 2U * frame + 1U] = channel_listening_sample(sample,1U);
#endif
                audio_meter_capture(dma_audio[offset+2U*frame], dma_audio[offset+2U*frame+1U]);
            }
            __asm volatile ("dmb" ::: "memory");
            uint32_t refill_cycles = DWT_CYCCNT - refill_started;
            usage_busy += refill_cycles;
            if (refill_cycles > audio_refill_max_cycles) audio_refill_max_cycles = refill_cycles;
            uint32_t next_boundary = (completed & DMA_HT) ? DMA_TC : DMA_HT;
            if (!fault && ((REG(DMA1, 0x04U) & next_boundary) ||
                           refill_cycles >= CPU_MHZ * AUDIO_REFILL_US))
            {
                refill_late = true;
                continue; /* Count/report once in the existing fatal-error path. */
            }
            audio_buffer_frames = (write_index - read_index) / AUDIO_CHANNELS;
            if (++audio_diagnostics_halves >= 25U)
            {
                audio_diagnostics_halves = 0U;
                audio_diagnostics_pending = true;
            }
        }

        if (!fault && uart_rx_error != 0U)
        {
            uint32_t errors = uart_rx_error;
            REG(USART2, USART_CONTROL1) &= ~BIT(5);
            uart_send((errors & BIT(3)) ? 'O' :
                      (errors & BIT(16)) ? 'B' : 'U');
            fault = true;
            active = false;
            playing = false;
            awaiting_header = false;
            end = false;
            bytes_left = 0U;
            read_index = write_index;
            reset_crossover();
            reset_agc();
            spectrum_stop();
            draining = false;
        }
        /* Drain a bounded PCM batch instead of paying all scheduler checks
         * per byte. Stop at block boundaries; controls retain their framing. */
        for (unsigned budget = 0U; !fault && bytes_left != 0U &&
             uart_rx_read != uart_rx_write && budget < 64U; ++budget)
        {
            uint8_t byte = uart_rx[uart_rx_read++ % UART_RX_BYTES];
            if ((bytes_left & 1U) == 0U) low_byte = byte;
            else ring[write_index++ % RING_FRAMES] =
                (uint16_t)(low_byte | ((uint16_t)byte << 8));
            --bytes_left;
        }
        if (!fault && uart_rx_read != uart_rx_write)
        {
            uint8_t byte = uart_rx[uart_rx_read % UART_RX_BYTES];
            ++uart_rx_read;
            if (bytes_left != 0U)
            {
                if ((bytes_left & 1U) == 0U)
                {
                    low_byte = byte;
                }
                else
                {
                    ring[write_index++ % RING_FRAMES] =
                        (uint16_t)(low_byte | ((uint16_t)byte << 8));
                }
                --bytes_left;
            }
            else if (crossover_bytes != 0U)
            {
                crossover_codes[crossover_length-crossover_bytes] = byte;
                if (--crossover_bytes == 0U)
                {
                    bool valid=true;
                    for (unsigned ch=0; ch<AUDIO_CHANNELS; ++ch) {
                        const uint8_t *v=crossover_codes+(crossover_length==16U ? ch*8U : 0U);
                        unsigned prev=0;
                        for (unsigned i=0;i<4;++i) {
                            unsigned f=v[i*2]|((unsigned)v[i*2+1]<<8);
                            if (f<20 || f>14000 || (i && f<prev+10)) valid=false;
                            prev=f;
                        }
                    }
                    if (valid) {
                        for (dsp_channel=0;dsp_channel<AUDIO_CHANNELS;++dsp_channel)
                            configure_crossover(crossover_codes+(crossover_length==16U ? dsp_channel*8U : 0U));
                        dsp_channel=0;
                        reset_crossover();
                    }
                    uart_send(valid ? (crossover_length==16U ? 'g':'f') : 'Z');
                }
            }
            else if (space_bytes != 0U)
            {
                space_codes[4U - space_bytes] = byte;
                if (--space_bytes == 0U)
                {
                    bool valid = space_codes[0] <= 40U &&
                        space_codes[1] <= 30U && space_codes[2] <= 40U && space_codes[3] <= 10U;
                    if (valid)
                    {
                        echo_mix_target = (float)space_codes[0] * 0.01f;
                        unsigned new_delay = (unsigned)space_codes[1] * 320U;
                        if (new_delay != echo_delay)
                        {
                            echo_old_delay = echo_delay;
                            echo_delay = new_delay;
                            echo_delay_blend = 0.0f;
                        }
                        room_mix_target = (float)space_codes[2] * 0.01f;
                        fade_samples = (unsigned)space_codes[3] * 320U;
                    }
                    uart_send(valid ? 'i' : 'Z');
                }
            }
            else if (effect_bytes != 0U)
            {
                effect_codes[3U - effect_bytes] = byte;
                if (--effect_bytes == 0U)
                {
                    bool valid = effect_codes[0] <= 3U && effect_codes[1] <= 24U && effect_codes[2] <= 9U;
                    if (valid)
                    {
                        compressor_enabled = (effect_codes[0] & 1U) != 0U;
                        loudness_enabled = (effect_codes[0] & 2U) != 0U;
                        compressor_threshold = (float)((int)effect_codes[1] - 30);
                        bass_eq_db = effect_codes[2];
                    }
                    uart_send(valid ? 'L' : 'Z');
                }
            }
            else if (trim_bytes != 0U)
            {
                trim_codes[3U - trim_bytes] = byte;
                if (--trim_bytes == 0U)
                {
                    bool valid = true;
                    for (unsigned i = 0U; i < 3U; ++i)
                        if (trim_codes[i] > 24U) valid = false;
                    if (valid)
                        for (unsigned i = 0U; i < 3U; ++i)
                            trim_target[i] = trim_table[trim_codes[i]];
                    uart_send(valid ? 'J' : 'Z');
                }
            }
            else if (processing_bytes) {
                processing_bytes=0U;
                if (byte<=7U) {
                    agc_enabled=(byte&4U)!=0U;
                    crossover_processing=(byte&1U)!=0U;
                    processing_bypass=(byte&2U)!=0U;
                    /* Bypass changes routing only. Preserve user parameters,
                     * AGC/compressor gains and filter/effect histories. */
                    uart_send('b');
                } else uart_send('Z');
            }
            else if (channel_bytes != 0U)
            {
                channel_codes[3U-channel_bytes] = byte;
                if (--channel_bytes == 0U)
                {
                    bool valid = channel_codes[0] <= 100U && channel_codes[1] <= 100U && channel_codes[2] <= 3U;
                    if (valid)
                        for (unsigned ch=0; ch<2; ++ch)
                            channel_targets[ch] = (channel_codes[2] & BIT(ch)) ? 0.0f : listening_gains[channel_codes[ch]];
                    uart_send(valid ? 'l' : 'Z');
                }
            }
            else if (volume_bytes != 0U)
            {
                if (volume_bytes == 2U)
                    volume_percent = (byte > 100U) ? 100U : byte;
                else
                {
                    listening_target = byte ? 0.0f : listening_gains[volume_percent];
                    listening_volume_percent = volume_percent;
                    loudness_amount=(100U-listening_volume_percent)*0.15f;
                    if (loudness_amount>6.0f) loudness_amount=6.0f;
                    uart_send('K');
                }
                --volume_bytes;
            }
            else if ((!active || awaiting_header) && byte == 'a')
            {
                uart_send('a'); uart_send('0' + AUDIO_CHANNELS);
            }
            else if ((!active || awaiting_header) && byte == 'c')
            {
                uart_send('c');
            }
            else if ((!active || awaiting_header) && byte == 'n') { uart_send('n'); }
            else if ((!active || awaiting_header) && byte == 'b') { processing_bytes=1U; }
            else if ((!active || awaiting_header) && byte == 'h') { uart_send('h'); }
            else if ((!active || awaiting_header) && byte == 'g') {
                crossover_length=16U; crossover_bytes=16U;
            }
            else if ((!active || awaiting_header) && byte == 'f')
            {
                crossover_length=8U; crossover_bytes = 8U;
            }
            else if ((!active || awaiting_header) && byte == 'j')
            {
                uart_send('j'); /* Echo / room / fade capability. */
            }
            else if ((!active || awaiting_header) && byte == 'I')
            {
                space_bytes = 4U;
            }
            else if ((!active || awaiting_header) && byte == 'Y')
            {
                uart_send('Y'); /* Compressor / shelves capability. */
            }
            else if ((!active || awaiting_header) && byte == 'W')
            {
                effect_bytes = 3U;
            }
            else if ((!active || awaiting_header) && byte == 'G')
            {
                uart_send('G'); /* Live band-trim capability. */
            }
            else if ((!active || awaiting_header) && byte == 'T')
            {
                trim_bytes = 3U; /* Bass, mid, treble: 0=-12 dB, 12=0, 24=+12. */
            }
            else if ((!active || awaiting_header) && byte == 'k')
            {
                uart_send('k'); /* Independent left/right listening controls. */
            }
            else if ((!active || awaiting_header) && byte == 'l')
            {
                channel_bytes = 3U;
            }
            else if ((!active || awaiting_header) && byte == 'z')
            {
                audio_underruns = audio_missing_frames = 0U;
                audio_dma_deadlines = audio_dma_errors = 0U;
                audio_buffer_min = audio_buffer_frames;
                audio_refill_max_cycles = 0U;
                audio_in_underrun = false;
                for (unsigned ch=0; ch<2; ++ch) audio_output_clips[ch] = audio_limit_hits[ch] = 0U;
                audio_diagnostics_pending = true;
                uart_send('z');
            }
            else if ((!active || awaiting_header) && byte == 'H')
            {
                uart_send('H'); /* Live listening-control capability. */
            }
            else if ((!active || awaiting_header) && byte == 'Q')
            {
                volume_bytes = 2U;
            }
            else if (awaiting_header)
            {
                awaiting_header = false;
                if (byte == 'D')
                {
                    bytes_left = 2U * BLOCK_FRAMES * AUDIO_CHANNELS;
                }
                else if (byte == 'E')
                {
                    end = true;
                    fade_out_total = (write_index - read_index) / AUDIO_CHANNELS;
                    if (fade_out_total > fade_samples) fade_out_total = fade_samples;
                }
                else
                {
                    REG(USART2, USART_CONTROL1) &= ~BIT(5);
                    uart_send('P'); /* Unexpected block header. */
                    fault = true;
                    active = false;
                    playing = false;
                    end = false;
                    read_index = write_index;
                }
            }
            else if (!active && byte == 'S')
            {
                audio_meter_reset();
                audio_in_underrun = false;
                audio_diagnostics_pending = true;
                reset_crossover();
                limiter_gain = 1.0f;
                reset_agc();
                spectrum_enabled = spectrum_requested;
                spectrum_requested = false;
                spectrum_start(band);
                draining = false;
                drain_halves = 0U;
                for (unsigned index = 0U; index < BAND_COUNT; ++index)
                {
                    band_output_peak[index] = 0U;
                }
                active = true;
            }
            else if (!active && byte == 'V')
            {
                spectrum_requested = true;
                uart_send('V');
            }
            else if (!active && byte >= '0' && byte <= '3')
            {
                /* Optional host selection: 0=Full, 1=Bass, 2=Mid, 3=Treble. */
                band = (byte == '0') ? BAND_FULL : (enum audio_band)(byte - '1');
                reset_crossover();
                spectrum_mode_change(band);
                show_band(band);
                uart_send('M');
            }
        }

        uint32_t queued = write_index - read_index;
        if (active && !playing && (queued == RING_FRAMES || end))
        {
            playing = true;
        }
        if (end && queued == 0U && !draining)
        {
            /* Last samples may still be queued in the two DMA halves. */
            draining = true;
            drain_halves = 2U;
        }
        if (draining && drain_halves == 0U)
        {
            if (spectrum_enabled) while (!audio_diagnostics_send()) {}
            spectrum_stop();
            uart_send('F');
            draining = false;
            active = false;
            playing = false;
            end = false;
        }
        if (active && !end && !awaiting_header && bytes_left == 0U &&
            RING_FRAMES - queued >= BLOCK_FRAMES * AUDIO_CHANNELS)
        {
            uart_send('R');
            awaiting_header = true;
        }
        /* Allow FFT slices during stereo RX bursts with 75% DMA space free. */
        if (uart_rx_write - uart_rx_read <= (AUDIO_CHANNELS == 2 ? UART_RX_BYTES / 4U : 256U))
        {
            if (spectrum_enabled && audio_diagnostics_pending && audio_diagnostics_send())
                audio_diagnostics_pending = false;
            /* Background FFT work must not start immediately before an audio
             * boundary. NDTR counts halfwords; 8 frames reserve 0.25 ms. A small
             * UART backlog is safe: RX DMA keeps receiving while one bounded
             * FFT slice runs. Requiring an empty RX queue starved the display. */
            uint32_t remaining = REG(DMA1_STREAM7, 0x04U) % AUDIO_HALF_WORDS;
            if ((REG(DMA1, 0x04U) & (DMA_HT | DMA_TC)) == 0U && remaining > 16U)
            {
                if (audio_meter_pending && audio_meter_send()) audio_meter_pending = false;
                if (spectrum_enabled && active && (spectrum_job != SPEC_IDLE || spectrum_mode_pending))
                {
                    uint32_t fft_started = DWT_CYCCNT;
                    spectrum_service(band, active);
                    usage_busy += DWT_CYCCNT - fft_started;
                }
            }
        }
    }
}
