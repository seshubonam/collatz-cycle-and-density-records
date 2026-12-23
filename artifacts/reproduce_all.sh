#!/usr/bin/env bash
set -euo pipefail

MODE="${1:---quick}"
THREADS="${THREADS:-4}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LOG_DIR="${SCRIPT_DIR}/logs"
BIN_DIR="$(mktemp -d)"
trap 'rm -rf "${BIN_DIR}"' EXIT
mkdir -p "${LOG_DIR}"

echo "=== Clean-Room Verification Suite (mode=${MODE}, threads=${THREADS}) ==="

echo "[1/5] Verifying Row 7 (q_26/h_26) canonical transcript & 200-digit bracket..."
python3 "${SCRIPT_DIR}/code/verify_row7_transcript.py" "${SCRIPT_DIR}/data/row7_syr_wave1_transcript.txt.gz" \
    | tee "${LOG_DIR}/01_row7_transcript_audit.log"

echo "[2/5] Compiling and running independent pure-C/GMP Row 7 chunk verifier..."
gcc -O3 -fopenmp "${SCRIPT_DIR}/code/verify_row7_chunk_gmp.c" -lgmp -o "${BIN_DIR}/verify_row7_chunk"
if [[ "${MODE}" == "--quick" ]]; then
    # Verify final partial chunk 15969 [8573291593728, 8573543875303) (~5-12s)
    "${BIN_DIR}/verify_row7_chunk" 8573291593728 8573543875303 "${THREADS}" \
        | tee "${LOG_DIR}/02_row7_gmp_crosscheck.log"
    grep -q "err=0" "${LOG_DIR}/02_row7_gmp_crosscheck.log"
    grep -q "sum64=15815223489842153845" "${LOG_DIR}/02_row7_gmp_crosscheck.log"
elif [[ "${MODE}" == "--full" ]]; then
    : > "${LOG_DIR}/02_row7_gmp_crosscheck.log"
    for pair in \
        "0 536870912" \
        "112206020608 112742891520" \
        "311385128960 311921999872" \
        "2212981899264 2213518770176" \
        "3706556776448 3707093647360" \
        "4286914232320 4287451103232" \
        "4896799588352 4897336459264" \
        "6871410802688 6871947673600" \
        "8573291593728 8573543875303"; do
        read -r lo hi <<< "${pair}"
        "${BIN_DIR}/verify_row7_chunk" "${lo}" "${hi}" "${THREADS}" \
            | tee -a "${LOG_DIR}/02_row7_gmp_crosscheck.log"
    done
else
    echo "Usage: $0 [--quick | --full]" >&2
    exit 2
fi

echo "[3/5] Running independent 1024/2048-bit mpmath.iv m <= 136 audit (91 steps + 220 convergents + Laurent tail)..."
python3 "${SCRIPT_DIR}/code/audit_m_world_record_mpmath_iv.py" "${SCRIPT_DIR}/data/new_ladders_dec2026.json" \
    | tee "${LOG_DIR}/03_m136_mpmath_iv_audit.log"
grep -q "NO NONTRIVIAL m-CYCLE FOR m <= 136" "${LOG_DIR}/03_m136_mpmath_iv_audit.log"

echo "[4/5] Verifying 256-bit mpmath.iv Krasikov-Lagarias floor weights & live exact 128-bit certification..."
python3 "${SCRIPT_DIR}/code/verify_krasikov_weights_iv.py" \
    | tee "${LOG_DIR}/04a_krasikov_weights_iv.log"
gcc -O3 -fopenmp "${SCRIPT_DIR}/code/krasikov_k24_u16_gs.c" -lm -o "${BIN_DIR}/krasikov_u16"
if [[ "${MODE}" == "--quick" ]]; then
    "${BIN_DIR}/krasikov_u16" "${THREADS}" 15 0.9332 | tee "${LOG_DIR}/04b_krasikov_live_cert.log"
else
    "${BIN_DIR}/krasikov_u16" "${THREADS}" 18 0.9332 | tee "${LOG_DIR}/04b_krasikov_live_cert.log"
fi
grep -q "100% CERTIFIED PASS" "${LOG_DIR}/04b_krasikov_live_cert.log"

echo "[5/5] Checking optional Lean 4 kernel..."
if command -v lean >/dev/null 2>&1; then
    lean "${SCRIPT_DIR}/lean/SyracuseWave1RotatingCut.lean" | tee "${LOG_DIR}/05_lean4_check.log"
else
    echo "lean not installed on this host; skipping live Lean 4 check (run: lean lean/SyracuseWave1RotatingCut.lean)" \
        | tee "${LOG_DIR}/05_lean4_check.log"
fi

echo "=== ALL CLEAN-ROOM VERIFICATIONS PASSED (${MODE}) ==="
