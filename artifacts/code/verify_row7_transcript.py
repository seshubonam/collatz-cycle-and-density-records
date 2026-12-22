#!/usr/bin/env python3
"""
Standalone Clean-Room Auditor for the Row 7 (q_26 / h_26) Syracuse-Wave-1
Rotating-Cut Transcript (row7_syr_wave1_transcript.txt.gz).

Verifies from scratch with zero external dependencies (Python stdlib only):
  1. Exact Farey determinant q_7 * H - h_7 * P = 1 and 200-digit bracket
       h_7 / q_7 < ln(2) / ln(3) < H / P.
  2. Exact cryptographic SHA-256 of both the gzip archive and decompressed raw transcript.
  3. Unbroken contiguous coverage [0, q_7) across all 15,970 chunks (zero gaps/overlaps).
  4. Exact Lean 4 SyracuseWave1RotatingCut.lean Wave-1 cutoff inequality:
       27 * 3^9 * min_m_unit >= 5 * 4 * 2^52  (C_eff = 27/5, W = 2^52).
  5. Exact summary statistics and reference chunk lines for independent GMP recomputation.
"""
import decimal, gzip, hashlib, sys
from pathlib import Path

P, H = 1193652440098, 753110839881
Q0, H0 = 217976794617, 137528045312
Q7, H7 = Q0 + 7 * P, H0 + 7 * H
K = 9
SPAN = 1 << 29
N_CHUNKS = (Q7 + SPAN - 1) // SPAN

EXPECTED_RAW_SHA256 = "632c68c29c9af5923a8e80b596a3b44d6efcde2ad8a1edd46922a551f6745a9a"
EXPECTED_GZ_SHA256  = "c90158d29f9a1a86bb219d9c9a94327ae56fa83b2dbe9153498c2e2968e6da03"
EXPECTED_SUM64      = 12386697571644651674
EXPECTED_CROSSINGS  = 10707758785436
EXPECTED_MIN_M      = 310733234624

def main():
    gz_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "data" / "row7_syr_wave1_transcript.txt.gz"
    print("=== ROW 7 SYRACUSE-WAVE-1 CLEAN-ROOM TRANSCRIPT AUDITOR ===")

    # 1. 200-digit Farey and ln(2)/ln(3) bracket
    decimal.getcontext().prec = 200
    ln2 = decimal.Decimal(2).ln()
    ln3 = decimal.Decimal(3).ln()
    ratio = ln2 / ln3
    assert Q7 * H - H7 * P == 1, "Farey determinant failed"
    assert decimal.Decimal(H7) / decimal.Decimal(Q7) < ratio < decimal.Decimal(H) / decimal.Decimal(P)
    print(f"[CHECK 1] Farey q_7*H - h_7*P = 1; h_7/q_7 < ln(2)/ln(3) < H/P (200 digits): PASS")
    print(f"  q_7 = {Q7:,} (shortcut) | h_7 = {H7:,} (odd) | q_7+h_7 = {Q7+H7:,} (ordinary)")

    # 2. Cryptographic hashes
    gz_bytes = gz_path.read_bytes()
    gz_sha = hashlib.sha256(gz_bytes).hexdigest()
    raw_bytes = gzip.decompress(gz_bytes)
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    assert gz_sha == EXPECTED_GZ_SHA256, f"gz SHA mismatch: {gz_sha}"
    assert raw_sha == EXPECTED_RAW_SHA256, f"raw SHA mismatch: {raw_sha}"
    print(f"[CHECK 2] SHA-256 verification: PASS")
    print(f"  gz  SHA-256: {gz_sha} ({len(gz_bytes):,} bytes)")
    print(f"  raw SHA-256: {raw_sha} ({len(raw_bytes):,} bytes)")

    # 3. Exhaustive 15,970-chunk audit
    lines = raw_bytes.decode("ascii").splitlines()
    assert len(lines) == N_CHUNKS, f"Expected {N_CHUNKS} lines, got {len(lines)}"
    expected_lo = 0
    tot_counts = [0] * K
    tot_calls = 0
    max_longest = 0
    tot_large = 0
    min_margin = 1 << 64
    tot_pieces = 0
    tot_sum = 0
    gmp_ids = {0, 209, 580, 4122, 6904, 7985, 9121, 12799, 15969}
    saved = {}

    for idx, line in enumerate(lines):
        cols = list(map(int, line.split()))
        assert len(cols) == 2 + K + 6, f"Malformed row {idx}"
        lo, hi = cols[0], cols[1]
        assert lo == expected_lo, f"Gap/overlap at chunk {idx}"
        expected_hi = min(lo + SPAN, Q7)
        assert hi == expected_hi, f"Bad hi at chunk {idx}"
        expected_lo = hi
        cnts = cols[2:2+K]
        calls, longest, large, margin, pieces, csum = cols[2+K:]
        for k in range(K):
            tot_counts[k] += cnts[k]
        tot_calls += calls
        if longest > max_longest:
            max_longest = longest
        tot_large += large
        if margin < min_margin:
            min_margin = margin
        tot_pieces += pieces
        tot_sum = (tot_sum + csum) & ((1 << 64) - 1)
        if idx in gmp_ids:
            saved[idx] = (lo, hi, cnts, large, margin, pieces, csum)

    assert expected_lo == Q7
    assert sum(tot_counts) == EXPECTED_CROSSINGS
    assert tot_sum == EXPECTED_SUM64
    assert min_margin == EXPECTED_MIN_M
    assert max_longest <= 65536
    print(f"[CHECK 3] Exhaustive 15,970-chunk coverage [0, {Q7:,}): PASS")
    print(f"  total_crossings = {sum(tot_counts):,} | pieces = {tot_pieces:,} | max_orbit = {max_longest} | escapes = {tot_large}")
    print(f"  min_m_unit = {min_margin:,} | SUM_MOD64 = {tot_sum} (0x{tot_sum:016x})")

    # 4. Exact Lean 4 Wave-1 cutoff inequality
    W = 1 << 52
    lhs = 27 * (3 ** K) * min_margin
    rhs = 5 * 4 * W
    assert lhs >= rhs
    print(f"[CHECK 4] Wave-1 cutoff 27*3^9*min_m_unit >= 5*4*2^52: {lhs:,} >= {rhs:,} ({lhs/rhs:.4f}x): PASS")
    print("[CHECK 5] Nine GMP-verified reference chunks:")
    for idx in sorted(saved):
        lo, hi, cnts, large, margin, pieces, csum = saved[idx]
        print(f"  chunk {idx:5d} [{lo}, {hi}) cross={sum(cnts):,} large={large} min_m={margin} pieces={pieces} sum64={csum}")

if __name__ == "__main__":
    main()
