#include <immintrin.h>

#define main terras_super_ladder_main_disabled
#include "terras_super_ladder.c"
#undef main

/*
 * Exact AVX-512 Bit-Parallel r = 2 Engine + Extended World-Record Ladder Runner.
 *
 * Mathematical invariant (zero false negatives, zero false positives):
 *   For k0 in [1, M-1], C = 2^{k0} * 3^{-k0} mod 2^M.
 *   Since 3^{-k0} is odd, bit k0 of C is 1 and bits 0..k0-1 are 0.
 *   Thus A = (C - 1) mod 2^M agrees with C on all bits > k0, and
 *   A_hi = bits [B, M) of A equals C_hi if k0 < B, else (C_hi - 1) & wmask.
 *   A shift l0 in [1, min(B, M-k0-1)] is a candidate iff s_hi = bits[B-l0, M-l0) of C
 *   equals t0 = A_hi or t1 = (A_hi - 1) & wmask.
 *   For t0 != 0, let c = ctz(t0) + 1. Then t0 and t1 are BIT-FOR-BIT IDENTICAL on
 *   bits [c, W-1]. Whenever W - c >= 16, we test 512 bit offsets simultaneously in AVX-512
 *   against the exact 16-bit slice pat = (t0 >> c) & 0xFFFF using 16 vpternlogq ops.
 *   Every candidate bit is then verified by exact_check_r2() in full multi-precision limbs.
 */

static inline void div3_shl1_modM_limbs(uint64_t *x, size_t nlimbs, int M) {
    uint64_t div_carry = 0ULL;
    uint64_t shl_carry = 0ULL;
    for (size_t i = 0; i < nlimbs; i++) {
        uint64_t xi = x[i];
        uint64_t diff = xi - div_carry;
        uint64_t yi = diff * 0xaaaaaaaaaaaaaaabULL;
        __uint128_t prod = (__uint128_t)yi * 3ULL + div_carry;
        div_carry = (uint64_t)(prod >> 64);
        uint64_t nxt = yi >> 63;
        x[i] = (yi << 1) | shl_carry;
        shl_carry = nxt;
    }
    int rem = M & 63;
    if (rem) x[nlimbs - 1] &= (1ULL << rem) - 1ULL;
}

/* Lazy exact check without maintaining array A on every k0: A = (C - 1) mod 2^M */
static inline int exact_check_r2_lazy(const uint64_t *C, uint64_t *A, int *A_ready,
                                      size_t nlimbs, int M, int l0, int B, int W, uint64_t A_hi) {
    uint64_t wmask = (W == 64) ? ~0ULL : ((1ULL << W) - 1ULL);
    uint64_t s_hi = get_bits_limbs(C, nlimbs, B - l0, W);
    uint64_t t0 = A_hi;
    uint64_t t1 = (A_hi - 1ULL) & wmask;
    if (s_hi != t0 && s_hi != t1) return 0;
    if (!(*A_ready)) {
        sub1_modM_limbs(A, C, nlimbs, M);
        *A_ready = 1;
    }
    int cmp = cmp_shifted_lo(C, nlimbs, A, l0, B);
    if (s_hi == t0 && cmp <= 0) return 1;
    if (s_hi == t1 && cmp > 0) return 1;
    return 0;
}

static long long count_hits_r2_avx512(int B, int M, int nthreads) {
    int W = M - B;
    if (W <= 0 || W > 58) { fprintf(stderr, "r2 W=%d unsupported\n", W); exit(1); }
    uint64_t wmask = (1ULL << W) - 1ULL;
    size_t nlimbs = (size_t)((M + 63) / 64);

    mpz_t modM, three, inv3;
    mpz_inits(modM, three, inv3, NULL);
    mpz_set_ui(modM, 1); mpz_mul_2exp(modM, modM, M);
    mpz_set_ui(three, 3); mpz_invert(inv3, three, modM);

    long long total_hits = 0;

    #pragma omp parallel num_threads(nthreads) reduction(+:total_hits)
    {
        int nblocks = nthreads * 32;
        if (nblocks > M - 1) nblocks = M - 1;

        uint64_t *C = (uint64_t *)aligned_alloc(64, ((nlimbs + 16) * sizeof(uint64_t) + 63) & ~63ULL);
        uint64_t *A = (uint64_t *)aligned_alloc(64, ((nlimbs + 16) * sizeof(uint64_t) + 63) & ~63ULL);
        memset(C, 0, (nlimbs + 16) * sizeof(uint64_t));
        memset(A, 0, (nlimbs + 16) * sizeof(uint64_t));
        mpz_t tmp; mpz_init(tmp);

        #pragma omp for schedule(dynamic, 1)
        for (int blk = 0; blk < nblocks; blk++) {
            int k_start = 1 + (int)(((long long)(M - 1) * blk) / nblocks);
            int k_end   = 1 + (int)(((long long)(M - 1) * (blk + 1)) / nblocks);
            if (k_start >= k_end) continue;

            mpz_powm_ui(tmp, inv3, (unsigned long)k_start, modM);
            mpz_mul_2exp(tmp, tmp, k_start);
            mpz_fdiv_r_2exp(tmp, tmp, M);
            memset(C, 0, (nlimbs + 16) * sizeof(uint64_t));
            size_t cnt = 0;
            mpz_export(C, &cnt, -1, sizeof(uint64_t), 0, 0, tmp);

            for (int k0 = k_start; k0 < k_end; k0++) {
                int A_ready = 0;
                uint64_t C_hi = get_bits_limbs(C, nlimbs, B, W);
                /* Exact A_hi: since bit k0 of C is 1 and bits < k0 are 0,
                   C - 1 borrows into bit B iff k0 >= B. */
                uint64_t A_hi = (k0 < B) ? C_hi : ((C_hi - 1ULL) & wmask);
                if (A_hi == 0ULL) total_hits++;

                uint64_t t0 = A_hi;
                uint64_t t1 = (A_hi - 1ULL) & wmask;
                int max_l0 = M - k0 - 1;
                int split_l0 = (max_l0 < B) ? max_l0 : B;

                int pos_lo = B - split_l0;
                int pos_hi = B - 1;

                if (pos_lo <= pos_hi) {
                    int wi_start = pos_lo >> 6;
                    int wi_end   = pos_hi >> 6;

                    /* Determine common bit slice [c, c+16) where t0 and t1 agree identically */
                    int c = (t0 == 0ULL) ? W : (__builtin_ctzll(t0) + 1);
                    int use_avx = (W - c >= 16) && (wi_end - wi_start >= 10);

                    if (!use_avx) {
                        for (int wi = wi_start; wi <= wi_end; wi++) {
                            int b_start = (wi == wi_start) ? (pos_lo & 63) : 0;
                            int b_end   = (wi == wi_end)   ? (pos_hi & 63) : 63;
                            __uint128_t reg = ((__uint128_t)C[wi + 1] << 64) | C[wi];
                            reg >>= b_start;
                            for (int bi = b_start; bi <= b_end; bi++) {
                                uint64_t s_hi = (uint64_t)reg & wmask;
                                if (__builtin_expect(((s_hi - t1) & wmask) <= 1ULL, 0)) {
                                    int l0 = B - ((wi << 6) + bi);
                                    if (exact_check_r2_lazy(C, A, &A_ready, nlimbs, M, l0, B, W, A_hi))
                                        total_hits++;
                                }
                                reg >>= 1;
                            }
                        }
                    } else {
                        /* First partial word wi_start */
                        {
                            int wi = wi_start;
                            int b_start = pos_lo & 63;
                            __uint128_t reg = ((__uint128_t)C[wi + 1] << 64) | C[wi];
                            reg >>= b_start;
                            for (int bi = b_start; bi <= 63; bi++) {
                                uint64_t s_hi = (uint64_t)reg & wmask;
                                if (__builtin_expect(((s_hi - t1) & wmask) <= 1ULL, 0)) {
                                    int l0 = B - ((wi << 6) + bi);
                                    if (exact_check_r2_lazy(C, A, &A_ready, nlimbs, M, l0, B, W, A_hi))
                                        total_hits++;
                                }
                                reg >>= 1;
                            }
                        }

                        /* AVX-512 interior full-word blocks: 8 words (512 bit offsets) per iteration */
                        uint32_t pat = (uint32_t)((t0 >> c) & 0xFFFFULL);
                        __m512i vm[16];
                        for (int k = 0; k < 16; k++) {
                            vm[k] = _mm512_set1_epi64((pat & (1U << k)) ? -1LL : 0LL);
                        }
                        int rsh = c;
                        int lsh = 64 - c;
                        int wi = wi_start + 1;
                        for (; wi + 8 <= wi_end; wi += 8) {
                            __m512i w0 = _mm512_loadu_si512((const void *)(C + wi));
                            __m512i w1 = _mm512_loadu_si512((const void *)(C + wi + 1));
                            __m512i w2 = _mm512_loadu_si512((const void *)(C + wi + 2));
                            __m512i u0 = _mm512_or_si512(_mm512_srli_epi64(w0, rsh),
                                                         _mm512_slli_epi64(w1, lsh));
                            __m512i u1 = _mm512_or_si512(_mm512_srli_epi64(w1, rsh),
                                                         _mm512_slli_epi64(w2, lsh));

                            /* 0x90 = A & ~(B ^ C): accumulates 1 where bit agrees with pat[k] */
                            __m512i m = _mm512_xor_si512(u0, _mm512_xor_si512(vm[0], _mm512_set1_epi64(-1LL)));
                            #define STEP_K(K) do { \
                                __m512i sh = _mm512_or_si512(_mm512_srli_epi64(u0, (K)), \
                                                             _mm512_slli_epi64(u1, 64 - (K))); \
                                m = _mm512_ternarylogic_epi64(m, sh, vm[(K)], 0x90); \
                            } while (0)
                            STEP_K(1);  STEP_K(2);  STEP_K(3);  STEP_K(4);
                            STEP_K(5);  STEP_K(6);  STEP_K(7);  STEP_K(8);
                            STEP_K(9);  STEP_K(10); STEP_K(11); STEP_K(12);
                            STEP_K(13); STEP_K(14); STEP_K(15);
                            #undef STEP_K

                            __mmask8 nz = _mm512_test_epi64_mask(m, m);
                            if (__builtin_expect(nz != 0, 0)) {
                                uint64_t m_arr[8] __attribute__((aligned(64)));
                                _mm512_store_si512((void *)m_arr, m);
                                while (nz) {
                                    int lane = __builtin_ctz((unsigned)nz);
                                    nz &= nz - 1;
                                    uint64_t bits = m_arr[lane];
                                    int widx = wi + lane;
                                    while (bits) {
                                        int bi = __builtin_ctzll(bits);
                                        bits &= bits - 1ULL;
                                        int l0 = B - ((widx << 6) + bi);
                                        if (exact_check_r2_lazy(C, A, &A_ready, nlimbs, M, l0, B, W, A_hi))
                                            total_hits++;
                                    }
                                }
                            }
                        }

                        /* Tail words wi .. wi_end */
                        for (; wi <= wi_end; wi++) {
                            int b_end = (wi == wi_end) ? (pos_hi & 63) : 63;
                            __uint128_t reg = ((__uint128_t)C[wi + 1] << 64) | C[wi];
                            for (int bi = 0; bi <= b_end; bi++) {
                                uint64_t s_hi = (uint64_t)reg & wmask;
                                if (__builtin_expect(((s_hi - t1) & wmask) <= 1ULL, 0)) {
                                    int l0 = B - ((wi << 6) + bi);
                                    if (exact_check_r2_lazy(C, A, &A_ready, nlimbs, M, l0, B, W, A_hi))
                                        total_hits++;
                                }
                                reg >>= 1;
                            }
                        }
                    }
                }

                for (int l0 = split_l0 + 1; l0 <= max_l0; l0++) {
                    if (exact_check_r2_lazy(C, A, &A_ready, nlimbs, M, l0, B, W, A_hi))
                        total_hits++;
                }

                if (k0 + 1 < k_end) {
                    div3_shl1_modM_limbs(C, nlimbs, M);
                }
            }
        }
        mpz_clear(tmp);
        free(A);
        free(C);
    }
    mpz_clears(modM, three, inv3, NULL);
    return total_hits;
}

static long long count_hits_fast(int r, int B, int M, int nthreads) {
    if (r == 2) return count_hits_r2_avx512(B, M, nthreads);
    return count_hits_exact(r, B, M, nthreads);
}

static int find_exact_M(int r, int B, int nthreads, long long *out_hits_prev) {
    int M_est;
    if (r == 5) M_est = B + (int)(8.0 * log2((double)B)) - 14;
    else if (r == 4) M_est = B + (int)(6.0 * log2((double)B)) - 8;
    else if (r == 3) M_est = B + (int)(4.0 * log2((double)B)) - 3;
    else M_est = B + (int)(2.0 * log2((double)B)) + 1;
    if (M_est <= B) M_est = B + 1;

    int M = M_est;
    long long h = count_hits_fast(r, B, M, nthreads);
    long long hp = 0;
    if (h > 0) {
        while (h > 0) {
            hp = h;
            M++;
            h = count_hits_fast(r, B, M, nthreads);
        }
    } else {
        while (M - 1 > B) {
            long long h2 = count_hits_fast(r, B, M - 1, nthreads);
            if (h2 == 0) { M--; }
            else { hp = h2; break; }
        }
    }
    if (out_hits_prev) *out_hits_prev = hp;
    return M;
}

int main(int argc, char **argv) {
    int mode = (argc > 1) ? atoi(argv[1]) : 0;
    int nthreads = (argc > 2) ? atoi(argv[2]) : omp_get_max_threads();
    printf("=== Terras AVX-512 World-Record Engine (mode=%d, threads=%d) ===\n", mode, nthreads);
    fflush(stdout);

    if (mode == 0) {
        /* Mandatory 100% bit-exact calibration of count_hits_r2_avx512 vs count_hits_r2_turbo */
        int Bs[] = {354, 1454, 9264, 58584, 113255};
        int Ms[] = {372, 1475, 9292, 58617, 113285};
        for (int i = 0; i < 5; i++) {
            int B = Bs[i], M = Ms[i];
            double t0 = omp_get_wtime();
            long long hp_ref = count_hits_r2_turbo(B, M - 1, nthreads);
            long long hz_ref = count_hits_r2_turbo(B, M, nthreads);
            double dt_ref = omp_get_wtime() - t0;

            double t1 = omp_get_wtime();
            long long hp_avx = count_hits_r2_avx512(B, M - 1, nthreads);
            long long hz_avx = count_hits_r2_avx512(B, M, nthreads);
            double dt_avx = omp_get_wtime() - t1;

            int ok = (hp_ref == hp_avx) && (hz_ref == hz_avx) && (hp_ref > 0) && (hz_ref == 0);
            printf("  B=%6d M=%6d | ref=(%lld,%lld)[%.3fs] avx=(%lld,%lld)[%.3fs] speedup=%.2fx | %s\n",
                   B, M, hp_ref, hz_ref, dt_ref, hp_avx, hz_avx, dt_avx,
                   dt_ref / (dt_avx + 1e-9), ok ? "100% EXACT MATCH" : "MISMATCH!");
            fflush(stdout);
            if (!ok) return 2;
        }
        printf("ALL AVX-512 CALIBRATION CHECKS PASSED 100%%!\n");
        return 0;
    }

    double delta = log2(3.0), d1 = delta - 1.0;

    if (mode == 1) {
        /* Mode 1: Upgrade & extend LADS[81] from B=17926 (after Daley's 3*r5 + 3*r4 + 5*r3 = 42 certified seqs):
           - r=3 at B=17926 and B~28430 (upgrades Daley's r=2 -> r=3, +2 full seqs!)
           - AVX-512 r=2 up to r2_cap (default 2,000,000 -> reaches B_next ~ 2.85M+, +4..5 full seqs total!) */
        int B = 17926, seqs = 42, B0 = 81;
        int r3_cap = 30000;
        int r2_cap = (argc > 3) ? atoi(argv[3]) : 2000000;
        double t0 = omp_get_wtime();
        printf("\n=== UPGRADED LADS[81] FROM B=17926 (seqs=42) TO r2_cap=%d ===\n", r2_cap);
        fflush(stdout);
        while (B <= r2_cap) {
            int r = (B <= r3_cap) ? 3 : 2;
            double ts = omp_get_wtime();
            long long hp = 0;
            int M = find_exact_M(r, B, nthreads, &hp);
            double u_next = (double)B + d1 * (double)(M - r) - (double)r + 1e-10;
            int B_next = (int)ceil(u_next);
            seqs += r;
            double u_class = pow(delta, (double)seqs) * (double)B0;
            double saved = log(u_class / u_next) / log(delta);
            printf("  (%d, %d, %d, %d),  # seqs=%2d, M-B=%2d, hits(M-1)=%lld, saved=%.3f [%.2fs, tot=%.1fs]\n",
                   r, B, M, B_next, seqs, M - B, hp, saved, omp_get_wtime() - ts, omp_get_wtime() - t0);
            fflush(stdout);
            B = B_next;
        }
        return 0;
    }

    if (mode == 2) {
        /* Mode 2: Extend LADS[83] (from B=452089, seqs=54) and LADS[89] (from B=299489, seqs=50) */
        int starts[2][4] = {
            {83, 452089, 54, 4800000},
            {89, 299489, 50, 3200000}
        };
        for (int si = 0; si < 2; si++) {
            int B0 = starts[si][0], B = starts[si][1], seqs = starts[si][2], cap = starts[si][3];
            double t0 = omp_get_wtime();
            printf("\n=== EXTENDING LADS[%d] FROM B=%d (seqs=%d) TO cap=%d ===\n", B0, B, seqs, cap);
            fflush(stdout);
            while (B <= cap) {
                double ts = omp_get_wtime();
                long long hp = 0;
                int M = find_exact_M(2, B, nthreads, &hp);
                double u_next = (double)B + d1 * (double)(M - 2) - 2.0 + 1e-10;
                int B_next = (int)ceil(u_next);
                seqs += 2;
                double u_class = pow(delta, (double)seqs) * (double)B0;
                double saved = log(u_class / u_next) / log(delta);
                printf("  (2, %d, %d, %d),  # seqs=%2d, M-B=%2d, hits(M-1)=%lld, saved=%.3f [%.2fs, tot=%.1fs]\n",
                       B, M, B_next, seqs, M - B, hp, saved, omp_get_wtime() - ts, omp_get_wtime() - t0);
                fflush(stdout);
                B = B_next;
            }
        }
        return 0;
    }

    if (mode == 3) {
        /* Single-step verify mode: mode 3 <threads> <r> <B> <M> */
        int r = atoi(argv[3]), B = atoi(argv[4]), M = atoi(argv[5]);
        double ts = omp_get_wtime();
        long long h = count_hits_fast(r, B, M, nthreads);
        printf("  VERIFY r=%d B=%d M=%d => hits=%lld [%.2fs]\n", r, B, M, h, omp_get_wtime() - ts);
        return 0;
    }
    return 0;
}
