# Improved Cycle Length, m-Cycle, and Predecessor Density Bounds for the 3x+1 Problem

**Author:** Seshagiri Rao Bonam (Independent Researcher · [ORCID 0009-0004-0940-8499](https://orcid.org/0009-0004-0940-8499))  
**Archived Preprint & Frozen Verification Bundle (v1.0.0, Dec 22, 2026):** [https://doi.org/10.5281/zenodo.25542528](https://doi.org/10.5281/zenodo.25542528) (Concept DOI: `10.5281/zenodo.25542527`)

> **Scope note:** This work establishes three certified quantitative computational bounds for the $3x+1$ (Collatz) problem, each backed by independent verification artifacts. **No claim is made toward the global $3x+1$ conjecture.**

## Summary of Certified Results

| # | Benchmark | Previous Best | This Work | Independent Verification |
|---|---|---|---|---|
| **1** | **Unrestricted Minimum Cycle Length** (at Barina's $2^{71}$ floor) | `4,249,031,399,887` ordinary (Levchenko Dec 2026) / `355.5B` (Hercher 2023) | **`13,982,847,799,782`** ordinary (`8,573,543,875,303` shortcut / `5,409,303,924,479` odd; **`3.291×`** Levchenko, **`39.32×`** Hercher) | Zero-`sorry` `Init`-only Lean `4.16.0` proof (`SyracuseWave1RotatingCut.lean`, $C_{\mathrm{eff}}=27/5$) + overflow-proof $2^{118}$ Row 7 sweep (`10.708T` crossings, `15,970` chunks, `24` 256-bit escapes) + `9/9` independent pure-C/GMP chunk cross-checks (`5.788B` crossings, `0` errors) |
| **2** | **Structured $m$-Cycle Exclusion** (at $2^{71}$ floor) | `m <= 130` (Daley Dec 2026) / `m <= 91` (Hercher 2023) | **`m <= 136`** (single-minimum `m <= 127`; **`+6`** above Daley) | `20` new CUDA `r=2` Terras prefix-ladder transitions (`B` up to `17,962,999`) + `3/3` independent AVX-512 C cross-checks + `1024/2048`-bit `mpmath.iv` audit across all `91` steps, `220` convergents & Laurent tail (`1.367e-76`) |
| **3** | **Krasikov–Lagarias Predecessor Density** ($\pi_a(x)$, $a \not\equiv 0 \pmod 3$) | `x^{0.9295}` at `k=23` (Daley Dec 2026) / `x^{0.84}` (Krasikov–Lagarias 2003) | **`x^{0.9333}`** at `k=24` (`62,762,119,218` active states / `564.86B` units) | $4\times$ compressed `116.90 GiB` single-array 16-bit log-quantized Gauss–Seidel + `100%` read-only exact `128`-bit integer certification against `256`-bit `mpmath.iv` floor weights (`fails = 0`) |

## Repository Layout

- `paper.pdf`, `paper.tex`, `references.bib`, `paper.bbl` — 13-page manuscript (matches Zenodo v1.0.0 bit-for-bit).
- `artifacts/lean/SyracuseWave1RotatingCut.lean` — Standalone zero-`sorry`, zero-Mathlib (`Init`-only) Lean `4.16.0` formalization of the unshifted ($\alpha=0$) Syracuse–Wave-1 variable-step rotating-cut theorem, universal $(qx+r)$ affine absorber, and Farey ladder determinants.
- `artifacts/code/` — Independent C/GMP Row 7 chunk verifier, 200-digit transcript auditor, CUDA + AVX-512 Terras `r=2` engines, `1024/2048`-bit `mpmath.iv` $m$-cycle auditor, `256`-bit Krasikov weight certifier, and `k=24` 16-bit log-GS / 128-bit integer certifier.
- `artifacts/data/` — Canonical overflow-proof Row 7 transcript (`row7_syr_wave1_transcript.txt.gz`) and certified 20-step ladder extension (`new_ladders_dec2026.json`).
- `artifacts/logs/` — Recorded clean-room replay outputs.
- `artifacts/SHA256SUMS.txt` & `artifacts/reproduce_all.sh` — Checksum manifest and automated clean-room verification harness.

## Quick Clean-Room Verification

On Linux with `gcc`, `libgmp-dev`, `python3`, and `mpmath` (plus optional Lean `v4.16.0`):

```bash
cd artifacts
sha256sum -c SHA256SUMS.txt
bash reproduce_all.sh --quick   # < 60s: Row 7 200-dig + GMP chunk 15969 + m<=136 mpmath.iv + Krasikov weights & k=11..15
bash reproduce_all.sh --full    # ~6 min: all 9 GMP chunks + k=18 (86.09M active states)
```

## License

- **Manuscript (`paper.pdf`, `paper.tex`, documentation):** Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Code & Lean formalization (`artifacts/code/`, `artifacts/lean/`, `artifacts/reproduce_all.sh`):** MIT License.
