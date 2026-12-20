# Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026 UTC; mathematics unchanged since `v2`, Palomar registry link added)
**Zenodo (all versions, incl. `tensors.tar`):** [https://doi.org/10.5281/zenodo.25166407](https://doi.org/10.5281/zenodo.25166407)  
**Hexagon:** [https://hexagonmath.org/2612.01807](https://hexagonmath.org/2612.01807)  
**Lean source:** [tree/v2.01/lean](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/v2.01/lean)  
**Rights:** Manuscript and replay archives: all rights reserved. Lean code at tag `v2.01`: Apache License 2.0.

## Overview

This repository accompanies the preprint *Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet*, which proves unconditional zero-temperature Néel long-range order in the single-layer two-dimensional spin-1/2 isotropic J1–J2 square-lattice Heisenberg antiferromagnet across an explicit continuous frustrated interval `g = J2/J1 in [0, 1/20,000]` (`lim inf m_Neel^2(g) > 2.842 x 10^-5`, remaining strictly positive through `54/1,000,000`) using zero Marshall sign constraints and self-contained integer-replayed strip-MPS energy ceilings, alongside closed-interval finite-torus ground-state uniqueness and strict bond reflection positivity across `0 <= g <= 1/2` (including the singular endpoint `g = 1/2`), a Marshall-free spacetime Laplace bond-RP bootstrap with `O(h^4)` bicubic Bernstein outer certification, and local Marshall-sign stability plus certified local diagonal ferromagnetism up to `g = 1/3`. Key deductions and supporting results are verified in Lean.

## What Changed in Version 2

- The abstract and a page-1 footnote now state what is verified in Lean.
- Two printed numbers are corrected: the bound after (4.6) is now `> 1.939 x 10^-5`, and the minimum integer reserve in Section 5.2 is now `8,386,435`, as in the archived replay log. No theorem changed.
- The replay and tensor archives are the same files as in version 1.

## Lean Verification

The compared theorem, `PauliGround.cylinder_ground_simplicity`, is the coefficient-matrix form of Theorem 1.1(3): for `0 <= g <= 1/2`, including the endpoint, the ground state is unique and the reflected trace is strictly positive. It was checked with `lake comparator` using `nanoda 0.4.32` and registered on Palomar at [`PALOMAR-2026-12-18-000022`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000022&version=1) (December 18, 2026). The identification with the physical spin system and the singlet property are proved only in the paper.

The package also has 31 supporting declarations outside that comparison, covering algebraic and arithmetic steps under explicit hypotheses. The many-body estimates, the infinite-volume limit, the numerical certificates, and Néel order itself are not formalized. See [how to verify](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/v2.01/lean/README.md).

## Repository Contents

- `j1_j2_heisenberg_neel_lro_v3.pdf` — Manuscript (`v3`, 20 pages; MD5 `02d1c98eee609a0d3e3b6c3efba67c8e`)
- `j1_j2_heisenberg_neel_lro_v3.tex` — Public LaTeX source (MD5 `28192b302f4f8e9b179149f5ba28e555`)
- `j1j2-neel-lro-replay-v1.tar.gz` — Self-contained verification scripts, integer-factored dual certificates, operator cuts, and `SHA256SUMS.tensors` (`13,075,672` bytes, 97 files).
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest for the manuscript PDF and both mandatory verification archives (`j1j2-neel-lro-replay-v1.tar.gz` and Zenodo-hosted `tensors.tar`).
- `CITATION.cff` and `SHA256SUMS` — Citation metadata and full repository SHA-256 manifest.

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

Manuscript and replay archives: Copyright © Dave Goel 2026–now. All rights reserved. Lean code at tag `v2.01`: Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:34:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
