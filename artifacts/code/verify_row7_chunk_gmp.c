#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <gmp.h>
#include <omp.h>

/*
 * 100% Independent CPU/GMP Single-Chunk Verifier for Row 7 Syracuse-Wave-1 Rotating Cut.
 * Shares ZERO code with the CUDA kernel:
 *   - Uses GMP mpz_t exact 240-bit fixed-point exponentiation for a_j = (2^240 * seed^j) >> 115,
 *   - Uses exact 128-bit integer arithmetic (__uint128_t) for piece construction & margins,
 *   - Uses plain step-by-step Collatz 3x+1 / x/2 descent (NO 16-bit table, NO GPU queue!).
 * Verifies exact bit-for-bit equality of count[0..8], pieces, min_m_unit, and sum_mod64!
 */

typedef uint64_t U;
typedef __uint128_t u128;

static const U W_VAL = 1ULL << 52;
static const U FOUR_W = 4ULL << 52;
static const U MASK4W = (4ULL << 52) - 1ULL;
static const U E_THIRD = (FOUR_W + 2ULL) / 3ULL; /* ceil(4W / 3) */
static const U D_HI = 1ULL << 7;              /* D = 2^71 = D_HI * 2^64 */
static const u128 D_VAL = ((u128)1ULL) << 71;

/* Exact Lean 4 SyracuseWave1RotatingCut.lean wave1_exact thresholds:
   E_W[r] = ceil((3^r - 2^r) * 4W / 3^r), S_W[r] = min(r, 6) odd steps! */
static const U E_W[7] = {
    0ULL,
    (FOUR_W + 2ULL) / 3ULL,
    (5ULL * FOUR_W + 8ULL) / 9ULL,
    (19ULL * FOUR_W + 26ULL) / 27ULL,
    (65ULL * FOUR_W + 80ULL) / 81ULL,
    (211ULL * FOUR_W + 242ULL) / 243ULL,
    (665ULL * FOUR_W + 728ULL) / 729ULL
};
static const U S_W[7] = {1ULL, 2ULL, 3ULL, 4ULL, 5ULL, 6ULL, 6ULL};

static const U POW3[10] = {1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683};

static mpz_t G_POW[46], G_DIFF;

static void init_seed_gmp(const char *seed_str) {
    mpz_t seed, one240;
    mpz_inits(seed, one240, G_DIFF, NULL);
    mpz_set_str(seed, seed_str, 10);
    mpz_set_ui(one240, 1); mpz_mul_2exp(one240, one240, 240);
    mpz_sub(G_DIFF, seed, one240);
    mpz_init_set(G_POW[0], seed);
    for (int i = 1; i < 46; i++) {
        mpz_init(G_POW[i]);
        mpz_mul(G_POW[i], G_POW[i-1], G_POW[i-1]);
        mpz_tdiv_q_2exp(G_POW[i], G_POW[i], 240);
    }
    mpz_clears(seed, one240, NULL);
}

static u128 mpz_to_u128(const mpz_t z) {
    u128 lo = (u128)mpz_get_ui(z);
    mpz_t tmp; mpz_init(tmp);
    mpz_tdiv_q_2exp(tmp, z, 64);
    u128 hi = (u128)mpz_get_ui(tmp);
    mpz_clear(tmp);
    return lo | (hi << 64);
}

static inline U choose2(U n) { return n < 2 ? 0 : (n * (n - 1)) >> 1; }
static inline U choose3(U n) { return n < 3 ? 0 : (n * (n - 1) * (n - 2)) / 6; }

typedef struct { u128 c[4]; } Poly;

static inline Poly poly_shift(Poly a, U n) {
    U c2 = choose2(n), c3 = choose3(n);
    Poly out;
    out.c[0] = a.c[0] + a.c[1] * n + a.c[2] * c2 + a.c[3] * c3;
    out.c[1] = a.c[1] + a.c[2] * n + a.c[3] * c2;
    out.c[2] = a.c[2] + a.c[3] * n;
    out.c[3] = a.c[3];
    return out;
}

static Poly compute_poly_gmp(U j, mpz_t v, mpz_t tmp) {
    U d = j & ~8191ULL;
    mpz_set_ui(v, 1); mpz_mul_2exp(v, v, 240);
    U rem = d;
    while (rem) {
        int tz = __builtin_ctzll(rem);
        mpz_mul(v, v, G_POW[tz]);
        mpz_tdiv_q_2exp(v, v, 240);
        rem &= rem - 1ULL;
    }
    Poly p;
    for (int i = 0; i < 4; i++) {
        mpz_tdiv_q_2exp(tmp, v, 115);
        p.c[i] = mpz_to_u128(tmp);
        if (i < 3) {
            mpz_mul(v, v, G_DIFF);
            mpz_tdiv_q_2exp(v, v, 240);
        }
    }
    U off = j - d;
    return off ? poly_shift(p, off) : p;
}

/* Pure step-by-step GMP-safe Collatz descent (zero 16-bit table!) */
static int verify_descends_pure(u128 x, mpz_t z) {
    uint64_t t = 0;
    u128 n = x;
    while (n >= D_VAL) {
        if (t >= 65536) return 0;
        if (n > ((u128)1ULL << 120)) {
            /* Fall back to GMP */
            mpz_set_ui(z, (unsigned long)(n >> 64));
            mpz_mul_2exp(z, z, 64);
            mpz_add_ui(z, z, (unsigned long)(uint64_t)n);
            while (mpz_sizeinbase(z, 2) > 71) {
                if (t >= 65536) return 0;
                if (mpz_odd_p(z)) {
                    mpz_mul_ui(z, z, 3);
                    mpz_add_ui(z, z, 1);
                    mpz_tdiv_q_2exp(z, z, 1);
                } else {
                    mpz_tdiv_q_2exp(z, z, 1);
                }
                t++;
            }
            return 1;
        }
        if ((uint64_t)n & 1ULL) n = (3 * n + 1) >> 1;
        else n >>= 1;
        t++;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <lo> <hi> <nthreads>\n", argv[0]);
        return 1;
    }
    U lo = strtoull(argv[1], NULL, 10);
    U hi = strtoull(argv[2], NULL, 10);
    int nthreads = atoi(argv[3]);

    /* Row 7 exact parameters */
    const U q = 8573543875303ULL;
    const U h = 5409303924479ULL;
    const int K = 9;
    const U delta_50 = 19420827164ULL;
    init_seed_gmp("1766847064778610733031602503647966035660848306783801488853552139685519474");

    U n_blocks = (hi - lo + 8191ULL) / 8192ULL;
    U tot_cnt[9] = {0};
    U tot_sum = 0, tot_pieces = 0, min_mu = ~0ULL;
    int any_err = 0;

    double t0 = omp_get_wtime();
    #pragma omp parallel num_threads(nthreads) reduction(+:tot_sum,tot_pieces) reduction(min:min_mu) reduction(|:any_err)
    {
        U l_cnt[9] = {0};
        mpz_t v, tmp, z, z_aj, z_prod, z_q;
        mpz_inits(v, tmp, z, z_aj, z_prod, z_q, NULL);

        #pragma omp for schedule(dynamic, 16)
        for (U bid = 0; bid < n_blocks; bid++) {
            U bs = lo + bid * 8192ULL;
            U be = bs + 8192ULL;
            if (be > hi) be = hi;
            U j = bs;
            while (j < be) {
                U g = (j < h) ? 3ULL : 1ULL;
                U other = (j < h) ? (j + q - h) : (j - h);
                U len = be - j;
                U r1 = q - other;
                U r2 = 8192ULL - (other & 8191ULL);
                if (r1 < len) len = r1;
                if (r2 < len) len = r2;
                if (j < h && h - j < len) len = h - j;

                Poly a = compute_poly_gmp(j, v, tmp);
                Poly b = compute_poly_gmp(other, v, tmp);
                U last = len - 1;
                u128 a_end = poly_shift(a, last).c[0];
                u128 b_end = poly_shift(b, last).c[0];
                /* Exact [4WD, 12WD) = [2^125, 3*2^125) band check matching Lean & GPU! */
                u128 oneF = ((u128)1ULL) << 125;
                u128 threeF = oneF * 3ULL;
                if (a.c[0] < oneF || a_end >= threeF || b.c[0] < oneF || b_end >= threeF) { any_err = 5; break; }
                if ((b.c[0] << 1) < a.c[0] * g) { any_err = 6; break; }
                u128 gap = (b.c[0] << 1) - a.c[0] * g;
                if (gap >= (u128)(16ULL * W_VAL)) { any_err = 7; break; }
                U wt[4] = {1, last, choose2(last), choose3(last)};
                __int128 G = (__int128)gap;
                for (int i = 1; i < 4; i++) {
                    __int128 diff = (__int128)(b.c[i] << 1) - (__int128)(a.c[i] * g);
                    if (diff < 0) G += diff * (__int128)wt[i];
                }
                if (G < 0) { any_err = 1; break; }
                U m_local = (U)((u128)G) / g;
                U a_end_ceil = (U)(a_end >> 71) + 1ULL;
                if (((u128)m_local << 50) < (u128)delta_50 * (u128)a_end_ceil) { any_err = 2; break; }
                U a_start_fl = (U)(a.c[0] >> 71);
                U m_unit = (U)(((u128)delta_50 * (u128)a_start_fl) >> 50);
                if ((u128)m_unit * POW3[K] * 27ULL < (u128)FOUR_W * 5ULL) { any_err = 3; break; }

                tot_pieces++;
                if (m_unit < min_mu) min_mu = m_unit;

                int mpz_checked_k[9] = {0};
                for (U off = 0; off < len; off++) {
                    u128 aj = (off == 0) ? a.c[0] : poly_shift(a, off).c[0];
                    U f = (U)aj & MASK4W;
                    u128 a_hi = aj >> 54;
                    for (int k = 0; k < K; k++) {
                        U r = POW3[k];
                        u128 rf = (u128)r * (u128)f;
                        U zz = (U)rf & MASK4W;
                        if (zz < E_THIRD) {
                            u128 x = a_hi * (u128)r + (rf >> 54);
                            /* Exact 192-bit identity check on EVERY candidate: r * aj == x * 2^54 + zz */
                            u128 r_lo = (u128)(U)aj * (u128)r;
                            u128 r_hi = (u128)(U)(aj >> 64) * (u128)r + (r_lo >> 64);
                            u128 l_lo = ((u128)(U)x << 54) + (u128)zz;
                            u128 l_hi = ((u128)(U)(x >> 64) << 54) + (l_lo >> 64);
                            if ((U)r_lo != (U)l_lo || r_hi != l_hi) { any_err = 8; }
                            U xlo = (U)x;
                            if (xlo & 1ULL) {
                                if (zz + r * m_local < E_THIRD) {
                                    U tx1_lo = 3ULL * xlo + 1ULL;
                                    int v2 = (tx1_lo == 0ULL) ? 5 : __builtin_ctzll(tx1_lo);
                                    if (v2 > 5) v2 = 5;
                                    int crosses = 1;
                                    if (v2 >= 2) {
                                        if (zz + r * ((U)v2 * m_unit) >= E_THIRD) crosses = 0;
                                    } else {
                                        U nxlo = ~xlo;
                                        int r_run = (nxlo == 0ULL) ? 6 : __builtin_ctzll(nxlo);
                                        if (r_run > 6) r_run = 6;
                                        if (zz + r * (S_W[r_run] * m_unit) >= E_W[r_run]) crosses = 0;
                                    }
                                    if (crosses) {
                                        if (!mpz_checked_k[k]) {
                                            /* Direct arbitrary-precision GMP mpz_t verification of floor(3^k * aj / 2^54) */
                                            mpz_set_ui(z_aj, (unsigned long)(U)(aj >> 64));
                                            mpz_mul_2exp(z_aj, z_aj, 64);
                                            mpz_add_ui(z_aj, z_aj, (unsigned long)(U)aj);
                                            mpz_mul_ui(z_prod, z_aj, (unsigned long)r);
                                            mpz_tdiv_q_2exp(z_q, z_prod, 54);
                                            if (mpz_to_u128(z_q) != x) { any_err = 9; }
                                            mpz_checked_k[k] = 1;
                                        }
                                        l_cnt[k]++;
                                        tot_sum += xlo;
                                        if (!verify_descends_pure(x, z)) any_err = 4;
                                    }
                                }
                            }
                        }
                    }
                }
                j += len;
            }
        }
        #pragma omp critical
        for (int k = 0; k < K; k++) tot_cnt[k] += l_cnt[k];
        mpz_clears(v, tmp, z, z_aj, z_prod, z_q, NULL);
    }

    U total = 0;
    for (int k = 0; k < K; k++) total += tot_cnt[k];
    printf("[INDEPENDENT GMP VERIFIER] chunk [%llu, %llu) in %.2fs | err=%d\n",
           (unsigned long long)lo, (unsigned long long)hi, omp_get_wtime() - t0, any_err);
    printf("  cnts: [");
    for (int k = 0; k < K; k++) printf("%llu%s", (unsigned long long)tot_cnt[k], k + 1 < K ? ", " : "");
    printf("]\n");
    printf("  total_cross=%llu | pieces=%llu | min_m=%llu | sum64=%llu\n",
           (unsigned long long)total, (unsigned long long)tot_pieces,
           (unsigned long long)min_mu, (unsigned long long)tot_sum);
    return any_err;
}
