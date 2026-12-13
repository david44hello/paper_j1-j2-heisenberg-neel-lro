# Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1.05` (December 13, 2026)  
**Zenodo (all versions, incl. `tensors.tar`):** [https://doi.org/10.5281/zenodo.25166407](https://doi.org/10.5281/zenodo.25166407)  
**Hexagon:** [https://hexagonmath.org/2612.01807](https://hexagonmath.org/2612.01807)  
**Rights:** All rights reserved.

## Overview

This repository accompanies the preprint *Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet*, which proves unconditional zero-temperature Néel long-range order in the single-layer two-dimensional spin-1/2 isotropic J1–J2 square-lattice Heisenberg antiferromagnet across an explicit continuous frustrated interval `g = J2/J1 in [0, 1/20,000]` (`lim inf m_Neel^2(g) > 2.842 x 10^-5`, remaining strictly positive through `54/1,000,000`) using zero Marshall sign constraints and self-contained integer-replayed strip-MPS energy ceilings, alongside closed-interval finite-torus ground-state uniqueness and strict bond reflection positivity across `0 <= g <= 1/2` (including the singular endpoint `g = 1/2`), a Marshall-free spacetime Laplace bond-RP bootstrap with `O(h^4)` bicubic Bernstein outer certification, and local Marshall-sign stability plus certified local diagonal ferromagnetism up to `g = 1/3`.

## Repository Contents

- `paper_S008_v1.05_b1349e3f.pdf` — Frozen `v1.05` manuscript PDF (20 pages).
- `paper_S008_v1.05.tex` — Standalone LaTeX source corresponding to the frozen PDF.
- `j1j2-neel-lro-replay-v1.tar.gz` — Self-contained verification scripts, integer-factored dual certificates, operator cuts, and `SHA256SUMS.tensors` (`13,075,672` bytes, 97 files).
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest for the manuscript PDF and both mandatory verification archives.

## Mandatory Two-File Archival Verification Supplement

All computer-assisted certificates in Theorems 1.3 and 1.4 are archived across two companion files deposited together on Zenodo at [https://doi.org/10.5281/zenodo.25166407](https://doi.org/10.5281/zenodo.25166407) (with `j1j2-neel-lro-replay-v1.tar.gz` mirrored in this repository and `tensors.tar` hosted in that Zenodo deposit due to its 623 MB size):

| Archive file | Size (bytes) | SHA-256 digest | Contents |
|---|---:|---|---|
| `j1j2-neel-lro-replay-v1.tar.gz` | `13,075,672` | `b1389057756b9bb90065652b462c081a0adea96b4c765a5506464d4fafd97d6e` | 97 files: core 5-rate verifier, 4x4 operator cuts, 9-site diagonal anchors, Marshall-sign stability scripts, and `SHA256SUMS.tensors` |
| `tensors.tar` | `622,970,880` | `afe51631678b811b59ebcf5eacdf6a87abb82d2a80feb7ee6bf3b09c769cf559` | 4 raw variational strip-MPS tensor NPZs (`mps12_512.npz`, `gate12_512.npz`, `mps12_3072.npz`, `gate12_3072.npz`; ~594.1 MiB / ~623.0 MB) |

## Independent Cold Replay Instructions

Download both `j1j2-neel-lro-replay-v1.tar.gz` and `tensors.tar` into the same directory, verify checksums against `SHA256SUMS.txt`, and unpack them together so the four raw tensor files overlay cleanly into `replay/records/*.npz`:

```bash
sha256sum -c SHA256SUMS.txt
tar xzf j1j2-neel-lro-replay-v1.tar.gz && tar xf tensors.tar
cd replay/
```

Run the independent verification modules (see `replay/README.md` for C++17 shared-library build steps and CLI flags where applicable):

1. **Core 5-rate continuum LRO certificate (`~11–14 min` single core; `--replay` runs physical contraction & endpoints in `~28 s`):**
   ```bash
   python3 five_certificate.py --test --full
   ```
   Cold-verifies all 40,658 primitive cone rows, 2,872 stationarity equations, 197 polynomial spectral moment maps, 295,872 bicubic Bernstein control polynomials across 18,492 boxes, 640-bit Arb integrals, exact patch elimination, and the rational endpoint bounds of Table 3.

2. **Seven 4x4 kinematic operator inequalities across all 12,870 central-sector states (`~6 min`):**
   ```bash
   python3 lemmas/five_operators.py --test
   ```

3. **Width-12 strip-MPS energy ceilings from raw archived tensors (`tensors.tar`):**
   ```bash
   python3 lemmas/row_replay.py
   python3 lemmas/drift80.py
   python3 lemmas/tight_strip.py
   ```
   Replays both width-12, chi = 3072 ceilings of Table 2 and the W = 12, chi = 512 ceiling of (4.5) (passing CLI flags documented in `replay/README.md`).

4. **9-site diagonal ferromagnetism anchors and Marshall-sign stability intervals:**
   ```bash
   python3 lemmas/trial_tables.py --test
   python3 lemmas/strict_signs.py --test
   python3 lemmas/shared_check.py --test
   ```

## License

All rights reserved.
