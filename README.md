# Improved Cycle Length, $m$-Cycle, and Predecessor Density Bounds for the $3x+1$ Problem

Named submission preprint (**Seshagiri Rao Bonam**, Independent Researcher, `seshu.bonam@gmail.com`) + double-blind anonymous twin + clean-room reproducible verification package for three certified computational records on the $3x+1$ problem:

- **Published Zenodo Concept DOI:** `10.5281/zenodo.25542527` (`v1.0.0`: https://zenodo.org/records/25542528; **`v1.1.0` / `v2` (Dec 23, 2026):** full Row 7 re-certification fixing the 64-bit `r * f` truncation at $k \in \{7, 8\}$ reported by P. Levchenko, plus per-slot Lean 4.37.1 theorem `certified_sweep_no_short_cycle_slot` and late-2026 density literature citations).

1. **Unrestricted Minimum Cycle Length (`Theorem 1`):** Every nontrivial positive $3x+1$ cycle has at least `8,573,543,875,303` shortcut steps, `5,409,303,924,479` odd steps, and `13,982,847,799,782` ordinary steps (`3.291x` Levchenko Dec 2026 / `39.32x` Hercher 2023), via the Lean 4.37.1-proved Syracuse-Wave-1 rotating-cut theorem (`C_eff = 27/5`, including per-slot `certified_sweep_no_short_cycle_slot`), v1.1 overflow-proof Row 7 sweep (exact `128`-bit `r * f`, `BIG_HI = 2^118`, `10.708T` crossings, `15,970` chunks, `23` `256`-bit escapes, `0` errors), triple-independent chunk-0 calibration (CUDA / x86\_64 C / pure GMP), and `9/9` independent pure-C/GMP chunk cross-checks (`5.788B` crossings, `192`-bit & `mpz_t` checks, `0` errors).
2. **Structured $m$-Cycle Exclusion (`Theorem 2`):** No nontrivial positive $m$-cycle exists for `m <= 136` (single-minimum `m <= 127`, `+6` steps above Daley Dec 2026 `m <= 130`), via `20` newly certified `r = 2` Terras prefix-ladder transitions (`B` up to `17,962,999`), `3/3` independent AVX-512 cross-checks, and `1024/2048`-bit `mpmath.iv` interval-arithmetic certification across all `91` ladder steps, `220` convergents, and the Laurent (2008) tail (`1.367e-76`).
3. **Krasikov--Lagarias Predecessor Density (`Theorem 3`):** $\pi_a(x) \gg x^{0.9333}$ for every $a \not\equiv 0 \pmod 3$ (`+0.0038` above Daley Dec 2026 `k = 23`, `0.9295`, advancing the classical elementary finite-level Krasikov--Lagarias LP benchmark alongside recent asymptotic mixing/renewal results), via $4\times$ memory-compressed single-array `16`-bit log-quantized Gauss--Seidel (`116.90 GiB` for `N = 62,762,119,218` active states / `564.86B` units at `k = 24`) and $100\%$ read-only exact `128`-bit integer certification against `256`-bit interval-verified floor weights (`fails = 0`).

## Contents

- `paper.tex`, `references.bib`, `paper.bbl`, `paper.pdf`: Named arXiv-ready manuscript (`Seshagiri Rao Bonam`, Independent Researcher, `seshu.bonam@gmail.com`; zero LaTeX/BibTeX warnings, zero overfull boxes, passes `verify_paper_gate.py --strict`).
- `paper_anonymous.tex`, `paper_anonymous.pdf`: Byte-for-byte double-blind twin (empty PDF `/Author`, passes `verify_paper_gate.py --strict --blind`).
- `arxiv_source.tar.gz`: Clean arXiv `math.NT` upload archive (named `paper.tex`, `references.bib`, `paper.bbl`).
- `collatz-cycle-and-density-records-repro-v1.1.tar.gz`: Self-contained clean-room Zenodo / companion reproducibility archive (`paper.pdf`, `README.md`, `artifacts/`).
- `artifacts/`: Lean 4.37.1 proof, canonical v1.1 Row 7 transcript, `new_ladders_dec2026.json`, C/GMP/AVX-512/CUDA sources, standalone auditors, clean-room replay logs, `reproduce_all.sh`, and `SHA256SUMS.txt`.

## Clean-Room Verification

On a Linux host with `gcc`, `libgmp-dev`, `python3`, and `mpmath` (plus optional `lean` v4.37.1):

```bash
cd artifacts
sha256sum -c SHA256SUMS.txt
bash reproduce_all.sh --quick   # < 60s: Row 7 200-dig + GMP chunk 15969 + m<=136 mpmath.iv + Krasikov weights & k=11..15
bash reproduce_all.sh --full    # ~6 min: all 9 GMP chunks + k=18 (86.09M active states)
```
