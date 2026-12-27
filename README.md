# Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/GMILA.TNVWB  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25586773  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25166407  
**Hexagon Math:** https://hexagonmath.org/2612.01807

## Abstract

We prove that the frustrated single-layer two-dimensional spin-1/2 isotropic J1–J2 square-lattice Heisenberg antiferromagnet exhibits zero-temperature Néel long-range order across an explicit continuous interval of frustrating next-nearest-neighbor couplings g = J2/J1 in [0, 1/20,000] (lim inf m_Néel^2(g) > 2.842 × 10^-5, staying strictly positive through 54/1,000,000), using zero Marshall sign constraints and zero external uncertified energy ceilings. Alongside this long-range-order theorem, we establish three companion structural and methodological results: (i) finite even-torus ground-state uniqueness and strict bond reflection positivity across the entire closed interval 0 ≤ g ≤ 1/2, including the singular endpoint g = 1/2; (ii) a Marshall-free spacetime Laplace bond reflection-positivity bootstrap with an unbuffered continuum reduction, hat-basis oversampled primal, and O(h^4) bicubic Bernstein outer certification; and (iii) near-linear O(δ(1 + |log δ|)^d) and strict spatial-average local Marshall-sign stability without symmetry, together with certified local diagonal ferromagnetism ⟨S_0^x S_(1,1)^x⟩ > 1/1500 through g = 1/3 and > 1/30 through g = 0.1045.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32).

**The formalization of the main theorems is complete given three named external computer checks. The scope and remaining omissions are listed below.** Of the 20 compared theorems, 17 are proved unconditionally and 3 take the results of these checks as explicit inputs. The energy ceilings and Theorem 1.3(3) use `RoundedNarrowStrip` and `RoundedRotatedStrip`. Theorem 1.4 uses `RoundedRotatedStrip` and `NormalFormCoupledWitness`. These checks are not formalized in Lean. No custom axioms are used. The external programs include the [supplemental check of the six Pauli identities and residual charges](lean/checks/b3_supplement/README.md).

The two paper arguments that were previously assumed outside Lean — strip tensor polar normalization with contraction rounding-error propagation, and Pauli normal-form reduction modulo `nullOps` — are now proved in Lean. The three external computer checks remain outside Lean; see [the notes on the computer checks](lean/checks/COMPUTER_CHECKS.md) and `lean/checks/logs`. The two energy bounds are used separately. The same rounded 3072 strip check supplies both inputs. The outer-table hypotheses include positive semidefinite knot matrices, control-polynomial nonnegativity for every nonnegative frequency and an inverse-energy integral at g = 0 of at most 0.018905342. The coefficient identities use exact price integrals. The witness must also satisfy support and multiplier bounds. Its four rectangle operators must be Hermitian, commute with total spin and be nonnegative on the central sector. In Theorem 1.2(2), the whole-zone polynomials w, b_2, b_4 are general real trigonometric polynomials. For Theorem 1.3(2) the general constants and interval are existential in the compared statement. The examples include g up to 10⁻¹⁸ for pairs at distance two and up to 10⁻¹¹² for balanced flips on a connected four-site core that change a configuration with two spins up. The remark that every flip by a nonempty balanced string of raising and lowering operators at distinct sites of such a core is of this kind remains outside Lean. Theorem 4.1 (the power law, and for d = 1 the linear bound without logarithm), Lemma 4.3 as printed, the individual Section 5.2 inequalities one by one, infinite-volume ground states, the optional 1/√2 remark of Section 5.3, numerical discretization remarks, and Section 6 are not formalized in Lean.

Theorem numbers as in version 4 of the paper.

Earlier Palomar entry for the previous proof: https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000022&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_j1-j2-heisenberg-neel-lro/

## Contents

- `paper/j1_j2_heisenberg_neel_lro_v4.pdf`: the paper (v4, 20 pages).
- `paper/j1_j2_heisenberg_neel_lro_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- The programs and data of the computer checks for Theorems 1.3 and 1.4: `j1j2-neel-lro-replay-v1.tar.gz` and `tensors.tar`, on Zenodo with version 3 (https://doi.org/10.5281/zenodo.25451459), the first one also at tag [`v3`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/v3). How to run them, with the checksums: the README at tag `v3`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files (`lean/`, unchanged files published at commit `85d24e25`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE` and `NOTICE`).
- New files and modified portions added after commit `85d24e25` (7 new Lean modules, modified portions of 12 existing Lean files listed in `NOTICE`, and updated repository documentation): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:34:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:42:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
