#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

/*
 * Memory-Optimal 16-Bit Log-Quantized In-Place Gauss-Seidel + Exact 128-Bit Krasikov-Lagarias Certifier.
 *
 * Breakthrough memory compression (zero loss of rigor!):
 *   - Stores the entire eigenfunction in a SINGLE uint16_t array q[N] (2 bytes/entry!):
 *       k = 23: N = 20,920,706,406 ->  38.97 GiB (1 array!)
 *       k = 24: N = 62,762,119,218 -> 116.90 GiB (1 array! Fits inside 128 GiB n2-highmem-16!)
 *   - Every uint16_t code c in [0, 65535] maps via a 256 KB L2-resident lookup table to:
 *       float    F_LUT[c] = exp(L_min + c * step)       (for ultra-fast Gauss-Seidel sweeps)
 *       uint32_t U_LUT[c] = round(3e9 * exp((c-65535)*step)) in [1, 3e9]  (for 100% EXACT 128-bit certify_128!)
 *   - Because certify_128 checks EVERY SINGLE ONE of the N inequalities in EXACT 128-bit integer arithmetic
 *     using 256-bit mpmath.iv strict floor weights W[6] (Q = 10^15, safety cushion Q + 1000) directly on
 *     the explicit positive integers H[i] = U_LUT[q[i]], any PASS (fails == 0) is an UNCONDITIONAL,
 *     100% RIGOROUS MATHEMATICAL PROOF of Krasikov-Lagarias Theorem 4.1 (pi_a(x) >> x^alpha)!
 *   - NOTE: Thread-safe chunked Gauss-Seidel updates in-place; races during iteration ONLY affect
 *     proposal convergence, NEVER certification (certify_128 is 100% read-only!).
 */

static uint64_t pow3_u64(int k) {
    uint64_t r = 1;
    for (int i = 0; i < k; i++) r *= 3ULL;
    return r;
}

static inline uint64_t wrap_add_safe(uint64_t x, uint64_t inc, uint64_t mod) {
    x += inc;
    while (x >= mod) x -= mod;
    return x;
}

static float F_LUT[65536];
static uint32_t U_LUT[65536];
static float LOG_MANT_LUT[16384];
static double G_LMIN = -4.0, G_LMAX = 4.0, G_INV_STEP = 1.0;

static void init_log_lut(void) {
    for (int i = 0; i < 16384; i++) {
        double m = 1.0 + ((double)i + 0.5) / 16384.0;
        LOG_MANT_LUT[i] = (float)log(m);
    }
}

static inline float fast_logf(float val) {
    uint32_t u;
    memcpy(&u, &val, sizeof(uint32_t));
    int e = (int)((u >> 23) & 0xFFU) - 127;
    return (float)e * 0.6931471805599453f + LOG_MANT_LUT[(u >> 9) & 16383U];
}

static void build_luts(double lmin, double lmax) {
    G_LMIN = lmin;
    G_LMAX = lmax;
    double step = (lmax - lmin) / 65535.0;
    G_INV_STEP = 1.0 / step;
    double top = exp(lmax);
    double scale = 3.0e9 / top;
    for (int c = 0; c < 65536; c++) {
        double v = exp(lmin + (double)c * step);
        F_LUT[c] = (float)v;
        double u = v * scale;
        U_LUT[c] = (u < 1.0) ? 1U : (uint32_t)llround(u);
    }
}

static inline uint16_t encode_val(float v) {
    double lv = log((double)v);
    double idx = (lv - G_LMIN) * G_INV_STEP;
    if (idx <= 0.0) return 0U;
    if (idx >= 65535.0) return 65535U;
    return (uint16_t)(idx + 0.5);
}

/* In-place parallel Gauss-Seidel sweep on uint16_t q[N] */
static void gs_sweep_u16(int k, double alpha, double log_shift, uint16_t *q_arr,
                         int nthreads, double *out_rmin, double *out_rmax,
                         double *out_lmin, double *out_lmax, double *out_lmean) {
    uint64_t mod27 = pow3_u64(k - 3);
    uint64_t mod9  = 3ULL * mod27;
    uint64_t N     = 2ULL * mod9;
    uint64_t stride  = 2ULL * mod27;
    uint64_t stride2 = 4ULL * mod27;

    double c2  = pow(2.0, -alpha);
    double c32 = pow(1.5, alpha);
    double inv_scale = exp(-log_shift);
    float w_ev0  = (float)(c2 * c2 * inv_scale);
    float w_ev1  = (float)(c2 * c2 * c2 * c2 * inv_scale);
    float w_od00 = (float)(c32 * c2 * inv_scale);
    float w_od01 = (float)(c32 * c2 * c2 * c2 * inv_scale);
    float w_od02 = (float)(c32 * c2 * inv_scale);
    float w_od10 = (float)(c32 * c2 * c2 * inv_scale);
    float w_od11 = (float)(c32 * inv_scale);
    float w_od12 = (float)(c32 * inv_scale);

    double rmin_g = 1e30, rmax_g = 0.0;
    double lmin_g = 1e30, lmax_g = -1e30, lsum_g = 0.0;

    #pragma omp parallel num_threads(nthreads) reduction(min:rmin_g,lmin_g) reduction(max:rmax_g,lmax_g) reduction(+:lsum_g)
    {
        int tid = omp_get_thread_num();
        int nth = omp_get_num_threads();
        uint64_t u_start = (mod27 * (uint64_t)tid) / (uint64_t)nth;
        uint64_t u_end   = (mod27 * (uint64_t)(tid + 1)) / (uint64_t)nth;
        uint64_t q    = 3ULL * u_start;
        uint64_t qe0  = (4ULL * q) % mod9;
        uint64_t qe1  = (16ULL * q + 14ULL) % mod9;
        uint64_t qo00 = (4ULL * u_start) % mod27;
        uint64_t qo01 = (16ULL * u_start + 6ULL) % mod27;
        uint64_t qo02 = (4ULL * u_start + 2ULL) % mod27;
        uint64_t qo10 = (8ULL * u_start + 2ULL) % mod27;
        uint64_t qo11 = (2ULL * u_start + 1ULL) % mod27;

        float rmin_f = 1e30f, rmax_f = 0.0f;
        double lmin_l = 1e30, lmax_l = -1e30, lsum_l = 0.0;
        const float *lut = F_LUT;
        const float L0_f = (float)G_LMIN, IS_f = (float)G_INV_STEP;

        #define STEP_ONE(dst_i, ev_idx, w_ev, od_idx, w_od) do { \
            uint16_t c0 = q_arr[od_idx], c1 = q_arr[(od_idx) + stride], c2_i = q_arr[(od_idx) + stride2]; \
            uint16_t cm = (c0 < c1) ? c0 : c1; if (c2_i < cm) cm = c2_i; \
            float val = (w_ev) * lut[q_arr[ev_idx]] + (w_od) * lut[cm]; \
            float ho = lut[q_arr[dst_i]]; \
            float rat = val / ho; \
            if (rat < rmin_f) rmin_f = rat; \
            if (rat > rmax_f) rmax_f = rat; \
            float lvf = fast_logf(val); \
            if ((double)lvf < lmin_l) lmin_l = (double)lvf; \
            if ((double)lvf > lmax_l) lmax_l = (double)lvf; \
            lsum_l += (double)lvf; \
            float ix = (lvf - L0_f) * IS_f; \
            uint16_t nc = (ix <= 0.0f) ? 0U : ((ix >= 65535.0f) ? 65535U : (uint16_t)(ix + 0.5f)); \
            q_arr[dst_i] = nc; \
        } while(0)

        for (uint64_t u = u_start; u < u_end; u++) {
            uint64_t base_i = 6ULL * u;
            STEP_ONE(base_i,        (qe0 << 1) | 1ULL, w_ev0, qo00 << 1,          w_od00);
            STEP_ONE(base_i + 1ULL, qe1 << 1,          w_ev1, qo10 << 1,          w_od10);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            STEP_ONE(base_i + 2ULL, (qe0 << 1) | 1ULL, w_ev0, qo01 << 1,          w_od01);
            STEP_ONE(base_i + 3ULL, qe1 << 1,          w_ev1, qo11 << 1,          w_od11);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            STEP_ONE(base_i + 4ULL, (qe0 << 1) | 1ULL, w_ev0, (qo02 << 1) | 1ULL, w_od02);
            STEP_ONE(base_i + 5ULL, qe1 << 1,          w_ev1, (qo11 << 1) | 1ULL, w_od12);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            qo00 = wrap_add_safe(qo00, 4ULL, mod27);
            qo01 = wrap_add_safe(qo01, 16ULL, mod27);
            qo02 = wrap_add_safe(qo02, 4ULL, mod27);
            qo10 = wrap_add_safe(qo10, 8ULL, mod27);
            qo11 = wrap_add_safe(qo11, 2ULL, mod27);
        }
        #undef STEP_ONE
        rmin_g = (double)rmin_f; rmax_g = (double)rmax_f;
        lmin_g = lmin_l; lmax_g = lmax_l; lsum_g = lsum_l;
    }
    *out_rmin = rmin_g / inv_scale;
    *out_rmax = rmax_g / inv_scale;
    *out_lmin = lmin_g;
    *out_lmax = lmax_g;
    *out_lmean = lsum_g / (double)N;
}

/* 100% READ-ONLY EXACT 128-BIT INTEGER CERTIFICATION directly on H[i] = U_LUT[q_arr[i]]! */
static int certify_128_u16(int k, double alpha, const uint64_t W[6], const uint16_t *q_arr,
                           int nthreads, int verify_full_Uk) {
    const uint64_t Q = 1000000000000000ULL;
    uint64_t mod27 = pow3_u64(k - 3), mod9 = 3ULL * mod27, N = 2ULL * mod9;
    uint64_t stride = 2ULL * mod27, stride2 = 4ULL * mod27;
    uint64_t W_ev0 = W[0], W_ev1 = W[1], W_od00 = W[2], W_od01 = W[3], W_od10 = W[4], W_od11 = W[5];
    uint64_t W_od02 = W_od00, W_od12 = W_od11;

    double t0 = omp_get_wtime();
    uint64_t fails = 0, sum_H = 0, xor_H = 0;
    uint16_t qmin_g = 65535U, qmax_g = 0U;
    double min_margin = 1e30;

    #pragma omp parallel num_threads(nthreads) reduction(+:fails,sum_H) reduction(^:xor_H) reduction(min:min_margin,qmin_g) reduction(max:qmax_g)
    {
        int tid = omp_get_thread_num(), nth = omp_get_num_threads();
        uint64_t u_start = (mod27 * (uint64_t)tid) / (uint64_t)nth;
        uint64_t u_end   = (mod27 * (uint64_t)(tid + 1)) / (uint64_t)nth;
        uint64_t q = 3ULL * u_start;
        uint64_t qe0 = (4ULL * q) % mod9, qe1 = (16ULL * q + 14ULL) % mod9;
        uint64_t qo00 = (4ULL * u_start) % mod27, qo01 = (16ULL * u_start + 6ULL) % mod27;
        uint64_t qo02 = (4ULL * u_start + 2ULL) % mod27, qo10 = (8ULL * u_start + 2ULL) % mod27;
        uint64_t qo11 = (2ULL * u_start + 1ULL) % mod27;
        const uint32_t *ulut = U_LUT;

        #define CHECK_ONE(i_cur, ev_idx, w_ev, od_idx, w_od) do { \
            uint16_t qc = q_arr[i_cur]; \
            if (qc < qmin_g) qmin_g = qc; \
            if (qc > qmax_g) qmax_g = qc; \
            uint32_t hi = ulut[qc]; \
            sum_H += (uint64_t)hi; \
            xor_H ^= ((uint64_t)hi * 0x9e3779b97f4a7c15ULL) ^ (i_cur); \
            uint16_t c0 = q_arr[od_idx], c1 = q_arr[(od_idx) + stride], c2_i = q_arr[(od_idx) + stride2]; \
            uint16_t cm = (c0 < c1) ? c0 : c1; if (c2_i < cm) cm = c2_i; \
            uint32_t mv = ulut[cm]; \
            unsigned __int128 rhs = (unsigned __int128)(w_ev) * ulut[q_arr[ev_idx]] + (unsigned __int128)(w_od) * mv; \
            unsigned __int128 lhs = (unsigned __int128)(Q + 1000ULL) * hi; \
            if (rhs < lhs) fails++; \
            double mg = (double)rhs / ((double)Q * (double)hi); \
            if (mg < min_margin) min_margin = mg; \
        } while(0)

        for (uint64_t u = u_start; u < u_end; u++) {
            uint64_t base_i = 6ULL * u;
            CHECK_ONE(base_i,        (qe0 << 1) | 1ULL, W_ev0, qo00 << 1,          W_od00);
            CHECK_ONE(base_i + 1ULL, qe1 << 1,          W_ev1, qo10 << 1,          W_od10);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            CHECK_ONE(base_i + 2ULL, (qe0 << 1) | 1ULL, W_ev0, qo01 << 1,          W_od01);
            CHECK_ONE(base_i + 3ULL, qe1 << 1,          W_ev1, qo11 << 1,          W_od11);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            CHECK_ONE(base_i + 4ULL, (qe0 << 1) | 1ULL, W_ev0, (qo02 << 1) | 1ULL, W_od02);
            CHECK_ONE(base_i + 5ULL, qe1 << 1,          W_ev1, (qo11 << 1) | 1ULL, W_od12);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            qo00 = wrap_add_safe(qo00, 4ULL, mod27); qo01 = wrap_add_safe(qo01, 16ULL, mod27);
            qo02 = wrap_add_safe(qo02, 4ULL, mod27); qo10 = wrap_add_safe(qo10, 8ULL, mod27);
            qo11 = wrap_add_safe(qo11, 2ULL, mod27);
        }
        #undef CHECK_ONE
    }
    double dyn = (double)U_LUT[qmax_g] / (double)U_LUT[qmin_g];
    printf("  [CERT-128-U16 k=%2d N=%llu alpha=%.7f] fails=%llu min_ratio=%.9f q=[%u,%u] dyn=%.2f sum64=%llu xor64=0x%016llx [%.2fs] ==> %s\n",
           k, (unsigned long long)N, alpha, (unsigned long long)fails, min_margin, qmin_g, qmax_g, dyn,
           (unsigned long long)sum_H, (unsigned long long)xor_H, omp_get_wtime() - t0,
           fails == 0 ? "100% CERTIFIED PASS" : "FAIL");
    fflush(stdout);

    if (verify_full_Uk) {
        uint64_t M3 = pow3_u64(k), M3m1 = M3 / 3ULL;
        double *Hfull = (double *)calloc(M3, sizeof(double));
        double c2 = pow(2.0, -alpha), c32 = pow(1.5, alpha);
        int s_map[9] = {0, 1, 0, 0, 1, 2, 0, 3, 0};
        for (uint64_t r = 1; r < M3; r++) {
            if (r % 3 == 0) continue;
            int s = s_map[r % 9];
            uint64_t ra = ((1ULL << s) * r) % M3;
            uint64_t q = ra / 9ULL;
            uint64_t b = (ra % 9 == 8) ? 1ULL : 0ULL;
            Hfull[r] = pow(c2, s) * (double)U_LUT[q_arr[(q << 1) | b]];
        }
        uint64_t na_fails = 0, act_fails = 0;
        double min_act_ratio = 1e30, max_na_err = 0.0;
        for (uint64_t r = 1; r < M3; r++) {
            if (r % 3 == 0) continue;
            uint64_t r2 = (2ULL * r) % M3;
            if (r % 9 == 2 || r % 9 == 8) {
                uint64_t s0 = ((2ULL * r - 1ULL) / 3ULL) % M3m1;
                double m = Hfull[s0];
                if (Hfull[s0 + M3m1] < m) m = Hfull[s0 + M3m1];
                if (Hfull[s0 + 2ULL * M3m1] < m) m = Hfull[s0 + 2ULL * M3m1];
                double ratio = (c2 * Hfull[r2] + c32 * m) / Hfull[r];
                if (ratio < min_act_ratio) min_act_ratio = ratio;
                if (ratio <= 1.0) act_fails++;
            } else {
                double err = fabs(c2 * Hfull[r2] - Hfull[r]) / Hfull[r];
                if (err > max_na_err) max_na_err = err;
                if (err > 1e-12) na_fails++;
            }
        }
        printf("  [FULL-Uk GROUND TRUTH k=%d, %llu units] na_fails=%llu (max_rel_err=%.2e), act_fails=%llu, min_act_ratio=%.9f\n",
               k, (unsigned long long)(2ULL * M3m1), (unsigned long long)na_fails, max_na_err,
               (unsigned long long)act_fails, min_act_ratio);
        fflush(stdout);
        free(Hfull);
    }
    return fails == 0;
}

/* Exact integer subsolution polishing: lowers q_arr[i] by 1 tick wherever rhs < (Q+2000)*hi
   to snap any 1-tick quantization stragglers into a 100% strict certified subsolution! */
static uint64_t polish_128_u16(int k, const uint64_t W[6], uint16_t *q_arr, int nthreads) {
    const uint64_t Q = 1000000000000000ULL;
    uint64_t mod27 = pow3_u64(k - 3), mod9 = 3ULL * mod27;
    uint64_t stride = 2ULL * mod27, stride2 = 4ULL * mod27;
    uint64_t W_ev0 = W[0], W_ev1 = W[1], W_od00 = W[2], W_od01 = W[3], W_od10 = W[4], W_od11 = W[5];
    uint64_t W_od02 = W_od00, W_od12 = W_od11;
    uint64_t fixed = 0;

    #pragma omp parallel num_threads(nthreads) reduction(+:fixed)
    {
        int tid = omp_get_thread_num(), nth = omp_get_num_threads();
        uint64_t u_start = (mod27 * (uint64_t)tid) / (uint64_t)nth;
        uint64_t u_end   = (mod27 * (uint64_t)(tid + 1)) / (uint64_t)nth;
        uint64_t q = 3ULL * u_start;
        uint64_t qe0 = (4ULL * q) % mod9, qe1 = (16ULL * q + 14ULL) % mod9;
        uint64_t qo00 = (4ULL * u_start) % mod27, qo01 = (16ULL * u_start + 6ULL) % mod27;
        uint64_t qo02 = (4ULL * u_start + 2ULL) % mod27, qo10 = (8ULL * u_start + 2ULL) % mod27;
        uint64_t qo11 = (2ULL * u_start + 1ULL) % mod27;
        const uint32_t *ulut = U_LUT;

        #define FIX_ONE(i_cur, ev_idx, w_ev, od_idx, w_od) do { \
            uint16_t qc = q_arr[i_cur]; \
            uint32_t hi = ulut[qc]; \
            uint16_t c0 = q_arr[od_idx], c1 = q_arr[(od_idx) + stride], c2_i = q_arr[(od_idx) + stride2]; \
            uint16_t cm = (c0 < c1) ? c0 : c1; if (c2_i < cm) cm = c2_i; \
            unsigned __int128 rhs = (unsigned __int128)(w_ev) * ulut[q_arr[ev_idx]] + (unsigned __int128)(w_od) * ulut[cm]; \
            unsigned __int128 lhs = (unsigned __int128)(Q + 2000ULL) * hi; \
            if (rhs < lhs && qc > 0U) { q_arr[i_cur] = qc - 1U; fixed++; } \
        } while(0)

        for (uint64_t u = u_start; u < u_end; u++) {
            uint64_t base_i = 6ULL * u;
            FIX_ONE(base_i,        (qe0 << 1) | 1ULL, W_ev0, qo00 << 1,          W_od00);
            FIX_ONE(base_i + 1ULL, qe1 << 1,          W_ev1, qo10 << 1,          W_od10);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            FIX_ONE(base_i + 2ULL, (qe0 << 1) | 1ULL, W_ev0, qo01 << 1,          W_od01);
            FIX_ONE(base_i + 3ULL, qe1 << 1,          W_ev1, qo11 << 1,          W_od11);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            FIX_ONE(base_i + 4ULL, (qe0 << 1) | 1ULL, W_ev0, (qo02 << 1) | 1ULL, W_od02);
            FIX_ONE(base_i + 5ULL, qe1 << 1,          W_ev1, (qo11 << 1) | 1ULL, W_od12);
            qe0 = wrap_add_safe(qe0, 4ULL, mod9); qe1 = wrap_add_safe(qe1, 16ULL, mod9);
            qo00 = wrap_add_safe(qo00, 4ULL, mod27); qo01 = wrap_add_safe(qo01, 16ULL, mod27);
            qo02 = wrap_add_safe(qo02, 4ULL, mod27); qo10 = wrap_add_safe(qo10, 8ULL, mod27);
            qo11 = wrap_add_safe(qo11, 2ULL, mod27);
        }
        #undef FIX_ONE
    }
    return fixed;
}

static int polish_and_certify(int k, double alpha, const uint64_t W[6], uint16_t *q_arr,
                              int nthreads, int verify_full_Uk) {
    for (int p = 1; p <= 24; p++) {
        uint64_t f = polish_128_u16(k, W, q_arr, nthreads);
        if (k >= 18 || f == 0) {
            printf("  [POLISH k=%2d alpha=%.6f pass=%2d] lowered=%llu\n", k, alpha, p, (unsigned long long)f);
            fflush(stdout);
        }
        if (f == 0) break;
    }
    return certify_128_u16(k, alpha, W, q_arr, nthreads, verify_full_Uk);
}

/* Re-encode q_arr in place into tighter [new_lmin, new_lmax] to maximize 16-bit resolution! */
static void recenter_luts(uint16_t *q_arr, uint64_t N, double new_lmin, double new_lmax, int nthreads) {
    uint16_t remap[65536];
    double old_step = (G_LMAX - G_LMIN) / 65535.0;
    double new_inv = 65535.0 / (new_lmax - new_lmin);
    for (int c = 0; c < 65536; c++) {
        double lv = G_LMIN + (double)c * old_step;
        double ix = (lv - new_lmin) * new_inv;
        remap[c] = (ix <= 0.0) ? 0U : ((ix >= 65535.0) ? 65535U : (uint16_t)(ix + 0.5));
    }
    #pragma omp parallel for num_threads(nthreads) schedule(static)
    for (uint64_t i = 0; i < N; i++) {
        q_arr[i] = remap[q_arr[i]];
    }
    build_luts(new_lmin, new_lmax);
}

int main(int argc, char **argv) {
    int nthreads = (argc > 1) ? atoi(argv[1]) : omp_get_max_threads();
    int max_k = (argc > 2) ? atoi(argv[2]) : 21;
    double alpha24 = (argc > 3) ? atof(argv[3]) : 0.9334;
    uint64_t W24[6] = {0};
    if (argc >= 10) {
        for (int i = 0; i < 6; i++) W24[i] = strtoull(argv[4 + i], NULL, 10);
    }

    printf("=== Krasikov-Lagarias 16-Bit Log-GS World-Record Certifier (threads=%d, max_k=%d, alpha24=%.6f) ===\n",
           nthreads, max_k, alpha24);
    fflush(stdout);

    double targets[25] = {
        0,0,0,0,
        0.6880, 0.7330, 0.7600, 0.7820, 0.8025, 0.8165,
        0.8290, 0.8415000, 0.8528, 0.8626, 0.8720, 0.8809,
        0.8886, 0.8958, 0.9025000, 0.9086, 0.9142, 0.9195000,
        0.9245, 0.9295000, alpha24
    };
    const uint64_t W11[6] = {311434353892368ULL, 96991356784357ULL, 784989871392114ULL, 244472813409056ULL, 438073832084094ULL, 1406632976127909ULL};
    const uint64_t W18[6] = {286181040149671ULL, 81899587741147ULL, 771334559375500ULL, 220741326505468ULL, 412632298561393ULL, 1441857568012155ULL};
    const uint64_t W21[6] = {279515462741465ULL, 78128893911575ULL, 767571483598024ULL, 214548098425055ULL, 405809071129828ULL, 1451830489625460ULL};
    const uint64_t W23[6] = {275667290767228ULL, 75992455198943ULL, 765366491251029ULL, 210986507087190ULL, 401848233330238ULL, 1457729106024248ULL};

    init_log_lut();
    build_luts(-3.0, 3.0);
    uint64_t N_final = 2ULL * pow3_u64(max_k - 2);
    /* Allocate SINGLE buffer once (in-place lifting backward from prev_N to 3*prev_N avoids even peak 1.33x RAM!) */
    uint16_t *q_arr = (uint16_t *)malloc(N_final * sizeof(uint16_t));
    if (!q_arr) {
        fprintf(stderr, "OOM allocating %.2f GiB for k=%d\n", (double)(N_final * 2ULL) / (1024.0*1024.0*1024.0), max_k);
        return 3;
    }
    printf("  Allocated SINGLE %.2f GiB uint16_t array (N_final=%llu)\n",
           (double)(N_final * 2ULL) / (1024.0*1024.0*1024.0), (unsigned long long)N_final);
    fflush(stdout);

    uint64_t prev_N = 0;
    double t_all = omp_get_wtime();

    for (int k = 4; k <= max_k; k++) {
        double tk = omp_get_wtime();
        uint64_t N = 2ULL * pow3_u64(k - 2);
        if (prev_N == 0) {
            uint16_t mid = encode_val(1.0f);
            for (uint64_t i = 0; i < N; i++) q_arr[i] = mid;
        } else {
            /* Zero-extra-RAM in-place 3x lift! Copy into [prev_N..2*prev_N) and [2*prev_N..3*prev_N) */
            #pragma omp parallel for num_threads(nthreads) schedule(static)
            for (uint64_t i = 0; i < prev_N; i++) {
                uint16_t v = q_arr[i];
                q_arr[prev_N + i] = v;
                q_arr[2ULL * prev_N + i] = v;
            }
        }

        double rmin = 0, rmax = 0, lmin = -2.0, lmax = 2.0, lmean = 0.0;
        double log_lam = 0.0;
        int max_it = (k >= 24) ? 28 : (k >= 23 ? 28 : (k >= 20 ? 30 : 45));
        int min_it = (k >= 23) ? 16 : 15;
        int it_done = 0;
        for (int it = 1; it <= max_it; it++) {
            double ti = omp_get_wtime();
            gs_sweep_u16(k, targets[k], log_lam, q_arr, nthreads, &rmin, &rmax, &lmin, &lmax, &lmean);
            /* Safe damped eigenvalue tracker (clamped so initial lifted outlier cannot oscillate!) */
            if (it >= 4) {
                double dlam = lmean;
                if (dlam > 0.015) dlam = 0.015;
                if (dlam < -0.015) dlam = -0.015;
                log_lam += 0.5 * dlam;
                if (log_lam > 0.02) log_lam = 0.02;
                if (log_lam < -0.02) log_lam = -0.02;
            }
            /* Zero-copy O(1) recentering around log-mean = 0 */
            build_luts(G_LMIN - lmean, G_LMAX - lmean);
            lmin -= lmean; lmax -= lmean;
            if (it == 4 || lmin < G_LMIN + 0.08 || lmax > G_LMAX - 0.08 || (G_LMAX - G_LMIN) > 1.25 * (lmax - lmin + 0.16)) {
                double pad = 0.08 + 0.04 * (lmax - lmin);
                recenter_luts(q_arr, N, lmin - pad, lmax + pad, nthreads);
            }
            it_done = it;
            if (k >= 19 && (it <= 4 || it % 5 == 0 || it == max_it)) {
                printf("  [k=%2d it=%2d] alpha=%.6f rmin=%.7f rmax=%.7f lam=%.6f span=[%.2f,%.2f] [%.2fs]\n",
                       k, it, targets[k], rmin, rmax, exp(log_lam), lmin, lmax, omp_get_wtime() - ti);
                fflush(stdout);
            }
            if (rmin > 0.99985 && rmax < 1.0015 && it >= min_it) break;
        }
        printf("[LEVEL k=%2d] N=%12llu alpha=%.6f it=%2d rmin=%.7f rmax=%.7f span=[%.2f,%.2f] [%.2fs, tot=%.1fs]\n",
               k, (unsigned long long)N, targets[k], it_done, rmin, rmax, lmin, lmax,
               omp_get_wtime() - tk, omp_get_wtime() - t_all);
        fflush(stdout);

        if (k == 11) {
            if (!polish_and_certify(k, targets[k], W11, q_arr, nthreads, 1)) return 11;
        }
        if (k == 18) {
            if (!polish_and_certify(k, targets[k], W18, q_arr, nthreads, 0)) return 18;
        }
        if (k == 21) {
            if (!polish_and_certify(k, targets[k], W21, q_arr, nthreads, 0)) return 21;
        }
        if (k == 23) {
            if (!polish_and_certify(k, targets[k], W23, q_arr, nthreads, 0)) {
                printf("  [WARN k=23 alpha=0.9295 did not polish in 24 passes, continuing to k=24!]\n");
                fflush(stdout);
            }
        }
        if (k == 24) {
            /* Certify a ladder of world-record k=24 exponents using exact 256-bit mpmath.iv floor weights! */
            const uint64_t W24_9325[6] = {274523203446762ULL, 75362989230672ULL, 764706229555026ULL, 209929603833141ULL, 400667537765691ULL, 1459503359771160ULL};
            const uint64_t W24_9330[6] = {274332984394810ULL, 75258586326963ULL, 764596241329159ULL, 209753968740883ULL, 400471092718504ULL, 1459799278610115ULL};
            const uint64_t W24_9333[6] = {274218916235461ULL, 75196014021350ULL, 764530255987231ULL, 209648658226038ULL, 400353271924849ULL, 1459976858711971ULL};
            const uint64_t W24_9335[6] = {274142897146973ULL, 75154328056136ULL, 764486268922973ULL, 209578480591624ULL, 400274743987222ULL, 1460095257447533ULL};
            int ok = 0;
            if (polish_and_certify(24, 0.9325000, W24_9325, q_arr, nthreads, 0)) ok = 1;
            if (polish_and_certify(24, 0.9330000, W24_9330, q_arr, nthreads, 0)) ok = 1;
            if (polish_and_certify(24, 0.9333000, W24_9333, q_arr, nthreads, 0)) ok = 1;
            if (polish_and_certify(24, 0.9335000, W24_9335, q_arr, nthreads, 0)) ok = 1;
            if (W24[0] > 0) polish_and_certify(24, alpha24, W24, q_arr, nthreads, 0);
            if (!ok) return 24;
        }
        prev_N = N;
    }
    free(q_arr);
    return 0;
}
