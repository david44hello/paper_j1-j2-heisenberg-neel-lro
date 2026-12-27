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

Lean 4 source: https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). **Partial formalization.** Lean assumes the results of two computer checks and two steps of the paper’s own proof that connect the program output to the Lean hypotheses. The energy ceilings and Theorems 1.3(3) and 1.4 use an error estimate that turns rounded strip data into bounds for exactly normalized tensors. Theorem 1.4 also uses a normal-form argument that turns calculations with Pauli words into an operator identity modulo `nullOps`.

17 of 20 checked statements are proved unconditionally (Theorems 1.1 and 1.2, the first two parts of Theorem 1.3 with Theorems 4.2 and 4.4, and the lower bound of the 3 × 3 patch operator in Section 4.2), and 3 (the third part of Theorem 1.3, Theorem 1.4, and the energy ceilings of Table 2 and Section 4.2) are proved from the finite data of two computer checks of this paper (the strip tensors, and the coupled outer table with its dual witness, which includes the inequalities of Section 5.2 in combined form), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Both arguments are given in [the notes on the computer checks](lean/checks/COMPUTER_CHECKS.md) and remain outside Lean. In the second part of Theorem 1.3, the constants and the interval for a general list of flips are proved to exist, without values, and the example on four sites is proved for all balanced flips that change some configuration with two spins up; that every flip by a nonempty balanced string is of this kind is a remark outside Lean. Theorem 4.1, Lemma 4.3, the seven inequalities of Section 5.2 one by one, the bound 1/√2 in the remark after Table 3, and the numerical observations in Section 3.3 are not formalized as stated.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000022&version=2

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
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:34:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:42:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
