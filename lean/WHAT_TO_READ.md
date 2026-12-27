# What to read

This guide explains what the Lean files prove about *Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet* and where to look. The numbers of sections, theorems, tables and equations are those of version 4 of the paper ([doi:10.5281/zenodo.25166407](https://doi.org/10.5281/zenodo.25166407)).

## The short version

1. Theorems 1.1, 1.2, 1.3 and 1.4 are proved (with the scope notes below for Theorem 1.3 (2) and the shared 3072 strip check in Theorem 1.4). Together with the energy ceilings of Table 2 and Section 4.2 and the operator of Section 4.2 they are twenty compared theorems in Lean.
2. No published result is assumed. Seventeen compared theorems have no external data hypotheses. Three compared theorems (`theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism`, `theorem_1_4_neel_order`) take explicit theorem-parameter hypotheses about external computer checks (`RoundedNarrowStrip`, `RoundedRotatedStrip`, `NormalFormCoupledWitness`). The next section names them and separates what Lean proves from what remains in those hypotheses.
3. To trust the result you need to read two files. `RegistryChallenge.lean` has all definitions referenced by the twenty compared theorems and the twenty statements, and it imports Mathlib only. [checks/COMPUTER_CHECKS.md](checks/COMPUTER_CHECKS.md) explains the external computer checks. Lean, `nanoda`, and `lake comparator` check the rest.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The hypotheses about external computer checks

| Name in Lean | What it states about external numerical data | Used in |
| --- | --- | --- |
| `RoundedNarrowStrip` | There are rounded matrix product tensors of bond dimension 512, probability vectors, a seam gate, per-site Gram/weighted-drift/trace-norm bounds, and rounded bond evaluations satisfying the two upper energy ceilings (`13_check_cuts_512.txt`) | the ceiling of Section 4.2 in `theorem_energy_ceilings`; `theorem_1_3_diagonal_ferromagnetism` |
| `RoundedRotatedStrip` | The same for bond dimension 3072, with sharper numbers and rounded crossing bond lower bounds (`16_check_cuts_3072.txt`); supplies both Table 2 energy bounds (used separately in Theorem 1.4) | both Table 2 ceilings in `theorem_energy_ceilings`; `theorem_1_3_diagonal_ferromagnetism`; `theorem_1_4_neel_order` |
| `NormalFormCoupledWitness` | There are an outer table passing `OuterTable.IsValid` (positive semidefinite knot matrices, control-polynomial nonnegativity for every nonnegative frequency, inverse-energy integral at $g = 0$ of at most $0.018905342$, central charge, normalization) and a dual witness passing `DualWitness.IsValidNormalForm` (six Pauli normal-form coefficient identities using exact price integrals with retained words of at most six sites and omitted odd-axis words of arbitrary support size, residual charge bounds, support and multiplier bounds, and four rectangle operators that are Hermitian, commute with total spin, and are nonnegative on the central sector) | `theorem_1_4_neel_order` |

- **What remains external:** the external runs and stated check hypotheses — stored rounded tensors, probability vectors, seam gate, per-site Gram/weighted-drift/trace-norm enclosures, rounded contraction evaluations, and the analytic and operator conditions of `NormalFormCoupledWitness`. The two energy bounds are used separately. The same rounded 3072 strip check supplies both inputs. The outer-table hypotheses include positive semidefinite knot matrices, control-polynomial nonnegativity for every nonnegative frequency and an inverse-energy integral at $g = 0$ of at most $0.018905342$. The coefficient identities use exact price integrals. The witness must also satisfy support and multiplier bounds. Its four rectangle operators must be Hermitian, commute with total spin and be nonnegative on the central sector. Lean does not re-execute or authenticate the external programs.
- **What is now proved in Lean:** both bridges from the rounded and normal-form outputs to the exact operator statements are formalized in Lean (`Strip/MatrixNorms.lean`, `Strip/ContractionError.lean`, `Strip/RoundedCert.lean` for polar normalization, rounding-error propagation in either parenthesization, and universal `-3/8`, `-3/4` crossing bounds for 512; `Witness/SpinInvariants.lean` and `Witness/NormalForm.lean` for degree-5 polynomial expansion and Pauli normal-form reduction to `nullOps`, including arbitrary-support omitted words with an odd axis count), together with the finite-torus and continuum steps from those stated hypotheses to Theorem 1.4.
- `NormalFormCoupledWitness` still relies on external interval arithmetic for the inverse-stiffness integral $I$ at $g = 0$ and the price integrals in `OuterTable.priceIntegral`, as well as the Bernstein control-polynomial checks and large central-sector patch factorizations.
- The archived calculation retains the raw `q0`-corner terms in both `q0` cuts rather than calling the optional tangent-corner substitution; see [checks/COMPUTER_CHECKS.md](checks/COMPUTER_CHECKS.md) for the exact numbers.
- The $3 \times 3$ patch operator bound $K' \ge -0.531764$ is proved directly in Lean (`theorem_3_by_3_anchor`).
- The seventeen unconditional theorems include this patch bound.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `J1J2NeelLRO/Defs.lean` and states the theorems with open proofs. The library proves the same statements under the same names, in `J1J2NeelLRO/MainTheorems.lean`, and `RegistrySolution.lean` collects them. All names begin with `J1J2NeelLRO.`

| Paper | Lean |
| --- | --- |
| Section 2.1 (the setting of Theorem 1.1) | `theorem_1_1_setting` |
| Theorem 1.1 (1), reflection positivity | `theorem_1_1_reflection_positivity` |
| Theorem 1.1 (1), Gaussian domination and (1.4) | `theorem_1_1_gaussian_domination` |
| Theorem 1.1 (2) | `theorem_1_1_infrared_bound` |
| Theorem 1.1 (3) | `theorem_1_1_unique_ground_state` |
| Theorem 1.2 (1) | `theorem_1_2_laplace_reflection_positivity` |
| Theorem 1.2 (2), the finite bound (3.7) | `theorem_1_2_finite_torus_bound` |
| Theorem 1.2 (2), the limit L to infinity | `theorem_1_2_continuum_limit` |
| Theorem 1.2 (3), hat averages (3.10) | `theorem_1_2_hat_profile` |
| Theorem 1.2 (3), the constants 1/1536 and 5/3, and (3.11) | `theorem_1_2_interpolation_constants` |
| Theorem 1.2 (3), the enclosure (3.13) | `theorem_1_2_bernstein_certificate` |
| Theorem 1.2 (3), the inverse energy (3.14) | `theorem_1_2_geometric_remainder` |
| Theorem 1.2 (3), the integral of the inverse energy | `theorem_1_2_inverse_energy_integral` |
| Theorem 1.3 (1) and Theorem 4.2 | `theorem_1_3_near_linear_sign_loss` |
| Theorem 1.3 (2) and Theorem 4.4 | `theorem_1_3_strict_local_signs` |
| Theorem 1.3 (2), the ground states of H_L(g) | `theorem_1_3_ground_state_signs` |
| Table 2 and Section 4.2, the energy ceilings | `theorem_energy_ceilings` |
| Section 4.2, the operator K' of the 3 x 3 patch | `theorem_3_by_3_anchor` |
| Theorem 1.3 (3) | `theorem_1_3_diagonal_ferromagnetism` |
| Theorem 1.4 | `theorem_1_4_neel_order` |

## The definitions

All are in `J1J2NeelLRO/Defs.lean`.

1. **Spins.** A configuration `Conf V` gives every site of `V` spin up or down, and an operator `Op V` is a complex matrix with the configurations as rows and columns. `spin a i` is $S_i^a$, `exchange i j` is $S_i \cdot S_j$, `totalSpin a` is the sum of the $S_i^a$. `SupportedOn A B` says that $B$ acts on the sites of $A$ only, and `reduced` is the reduced density matrix.
2. **Ground states.** For a Hermitian matrix $H$, `groundEnergy H` is the smallest eigenvalue, `groundSpace H` the space of its eigenvectors, `groundProj H` the projection $P_0$. `groundMean` is $\omega_0$, `gibbsMean β` is $\omega_\beta$. `spectralIntegral H A f` is the integral of $f$ over the spectral measure (2.6) of $A$.
3. **The model.** `hamiltonian L g` is (1.1). `fourierMode` is $A(k)$, `magnetizationSq` is $m_x^2(g; L)$, `neelSq` the full order parameter, `dispersion` is $E_g(k)$. A momentum is given by its number `q`, and `angle q` is the pair of angles in $(-\pi, \pi]$.
4. **Mirrors.** All of this is for even $L$. `mirror ax n` is the reflection between the columns (or rows) $n$ and $n+1$, `halfTorus ax n` one half of the torus, and `timeReflection` the map $\Theta$.
5. **Certificates of Theorem 1.2.** `timeKernel` is (3.1), `laplaceKernel` is (3.3), `laplaceMatrix` is (3.4). `OuterData` has the rates, the profile $R(\theta)$, the polynomials $w, b_2, b_4$ and the prices. `IsCertificate` are the conditions with (3.6), `centralCharge` is (3.8), `chargeBound` the right side of (3.9). `hat`, `cubicLagrange`, `cubicBernstein` and `bernsteinCoeff` belong to Section 3.3.
6. **Section 4.** `IsState ρ` says that ρ is a density matrix, `energyDefect` is $\delta$ of (4.1). `flipOp f` and `activeOp f` are the operators $X$ and $P$ of a balanced flip, `gauge` is the Marshall gauge, `meanOver T ρ b` the average over the copies of a core, and `averagedReduced` is $\sigma_A$.
7. **The finite data.** `RoundedStripCheck`, `RoundedStripCheckUpper`, `RoundedRotatedStrip`, `RoundedNarrowStrip` for the external rounded strip checks (and the intermediate exact `StripCertificate` derived in Lean); `anchor` for $K'$; `OuterTable`, `DualWitness`, `pauliNormalForm`, `IsOmittedWord`, `DualWitness.IsValidNormalForm`, and `NormalFormCoupledWitness` for Theorem 1.4 (and the intermediate `nullOps` and `DualWitness.IsValid` derived in Lean).
8. **The limit.** `side t` runs through the even numbers $4, 6, 8, \dots$. `NeelOrderAbove g c` says that the lower limit of $m_x^2(g; L)$ over the even tori is greater than $c$, and the one of the full order parameter greater than $3c$.

## Where the statements differ from version 4 of the paper

1. **Theorem 1.1** is stated in five theorems. The first one lists the properties of $\Theta$ and of the mirror that Section 2.1 uses. Gaussian domination comes with equation (2.4) and with the eigenvectors of the form $D_g$.
2. **Theorem 1.2 (1)** is stated for finitely many rates $\ge 0$. The rate 0 stands for the equal-time index.
3. **Theorem 1.2 (2)**, the finite bound, accepts general real trigonometric polynomials $w, b_2, b_4$ ($\sum_{\ell \in \mathbb{Z}^2} (a_\ell \cos(\ell_1 k_1 + \ell_2 k_2) + b_\ell \sin(\ell_1 k_1 + \ell_2 k_2))$) and does not need rational rates, a piecewise linear profile or $s > 0$; the condition $L \ge 2r$ matches the paper. In the limit the prices are bounded, and continuous outside of a closed set of area zero. The paper says "piecewise continuous". The limit is stated along every increasing sequence of even tori for which the moments converge, and the theorem says that every sequence has such a subsequence (by coordinate-reflection symmetry of $m_0, m_2, m_4$, all sine terms average to zero and each cosine harmonic $\ell$ pairs with $\mu_n(|\ell_1|, |\ell_2|)$).
4. **Theorem 1.2 (3)** is stated in five theorems about general functions: the hat averages, the constants, the enclosure (3.13) on one box, the identity (3.14) and its integral. In `theorem_1_4_neel_order`, the inverse-energy integral bound at $g = 0$ (at most $0.018905342$) and the control-polynomial nonnegativity enter as hypotheses of `OuterTable.IsValid`.

   The grid argument passes from single boxes to the whole exterior. For a valid outer table with $0 < h < 1$, `Witness/Table.lean` uses the degree-11 Bernstein estimate on each ordered exterior tile to prove `OuterTable.IsValid.isCertificate`. This establishes (3.6) for all exterior momenta and all positive frequencies. `Witness/Grid.lean` proves `OuterTable.IsValid.pricesRegular` by excluding the finitely many grid lines. `Witness/Limit.lean` uses both facts for the same table in the continuum bound of Theorem 1.4. The statements for (3.14) give a pointwise geometric remainder and its integral against any integrable nonnegative weight under the stated energy bounds. They support Theorem 1.2(3). The numerical bound $0.018905342$ at $g = 0$ comes from the external check. `OuterTable.IsValid.integral_le` propagates this input to $g < 1/2$ for $g \ge 0$ by the dispersion inequality.
5. **Theorem 1.3 (1)** has the constants of Theorem 4.2. The constant $K(p, d)$ of the near-linear bound depends only on the number $p$ of sites of the core and on the number $d$ of exchanges of opposite spins at nearest neighbors inside the core. The theorem also holds for the average over all translates, and it includes that a packing of the stated density exists.
6. **Theorem 1.3 (2)**: the paper calls $\delta_0(A)$, $h(A)$, $L_0(A)$, and $g^*(A)$ explicit. Lean proves that they exist (depending on $A$) and does not give values for general sets. The examples include $g$ up to $10^{-18}$ for pairs at distance two, $10^{-70}$ at distance eight, and $10^{-112}$ for balanced flips on a connected four-site core that change a configuration with two spins up. The remark that every flip by a nonempty balanced string of raising and lowering operators at distinct sites of such a core is of this kind remains outside Lean.
7. **Theorem 1.3 (3)** speaks about all large even tori, with a margin that does not depend on $L$ or $g$. So it covers every limit. Ground states of the infinite system are not defined in Lean.
8. **Theorem 1.4** gives the bounds of Table 3 with all printed digits. For $m_{\mathrm{Néel}}^2$ it gives three times the bound of $m_x^2$. It speaks about all large even tori for each fixed $g$: the margin does not depend on $L$, but it may depend on $g$. The two energy bounds are used separately. The same rounded 3072 strip check supplies both inputs.

## What is not formalized

- Theorem 4.1 (the power law, and for $d = 1$ the linear bound without the logarithm).
- Lemma 4.3 as printed. The library uses a bound of the same kind with other constants.
- The seven operator inequalities of Section 5.2 one by one. The seven inequalities combine into the 4 × 4 operator. `NormalFormCoupledWitness` also uses the three smaller rectangles of Section 5.3. All four operators must be nonnegative on their central sectors.
- The remarks on numerical discretizations, the observations in Section 3.3 about them, the optional bound $1/\sqrt{2}$ in Section 5.3, and Section 6.

## How the proofs are organized

All folders are in `J1J2NeelLRO`. `MainTheorems.lean` collects the compared theorems in the order of the paper (with bridge aliases in `CheckBridges.lean`). The proof of each has the same name with the ending `_proof`. It stands in the folder `Main`, for the energy ceilings in `Strip/Ceiling.lean`, combined with `Strip/RoundedCert.lean` and `Witness/NormalForm.lean` for the three theorems with external computer checks.

| Result | Files |
| --- | --- |
| Spin operators, ground states, spectral measure | `Spin/`: `Algebra`, `Ground`, `Embed`, `LowestSector` |
| Theorem 1.1 | `Spin/`: `Reflection`, `Crossing`, `CylinderGround`, `PauliSimplicity`; `Main/`: `T1Setting`, `T1ReflectionPositivity`, `T1Domination`, `T1Infrared`, `T1Coefficient`, `T1Unique` |
| Theorem 1.2 | `Main/`: `T2Laplace`, `T2Finite`, `T2Moments`, `T2Limit`, `T2Hat`, `T2Bernstein` |
| Theorem 1.3 (1) and (2) | the files in `Signs/`; `Main/`: `T3NearLinear`, `T3Strict`, `T3Ground` |
| The energy ceilings and rounded-tensor bridge | the files in `Strip/` (including `MatrixNorms`, `ContractionError`, `RoundedCert`) |
| The operator $K'$ and Theorem 1.3 (3) | `Main/`: `T3AnchorData`, `T3Anchor`, `T3Diagonal` |
| Theorem 1.4 and Pauli normal-form bridge | the files in `Witness/` (including `SpinInvariants`, `NormalForm`); `Main/T4Neel`; `CheckBridges` |

## Where the Lean proof differs from the paper

1. **Reflection positivity.** The paper expands the partition function in the terms that cross the mirror. The Lean proof uses the closed cone of the families $M_\alpha \Theta(M_\gamma)$. It is closed under products, and the product formula of Lie and Trotter shows that the Boltzmann factors lie in it.
2. **Gaussian domination.** Among the fields with values in a finite set there is a maximizer, so no compactness is needed. **The infrared bound** follows from the lowest energy of the shifted Hamiltonian by second-order perturbation, not from the limit of the susceptibility (2.5).
3. **The cluster expansion** of Section 4.1 is written with sets of bonds and an inclusion-exclusion formula in place of ordered words.
4. **Theorem 1.3 (2)** follows from the bound for the average over all translates.
5. **The energy ceilings.** The paper rotates the slabs of the trial state independently. The Lean proof bounds the energy of a union of two blocks by the sum of their ground energies. It takes a product of normalized ground projections. Every single-spin mean in the first block vanishes by rotation symmetry, so every bond across the cut has zero expectation. See `Strip/Blocks.lean`, `groundEnergy_pairHam_sum`.
6. **The $3 \times 3$ operator.** The library has an integer matrix $\Lambda$ such that $K' + 0.531764$, times a constant, is $\Lambda \Lambda^T$ plus a diagonally dominant matrix, on the 126 configurations with four spins up. Lean's kernel checks this. The other configurations follow from the symmetry under rotations of the spins.
7. **Theorem 1.4.** The ground state on each finite torus gives the inequality, and only then $L$ tends to infinity. The paper works with a limit state.

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0.
Unchanged files from the earlier Apache-2.0 release at `85d24e25` retain their Apache-2.0 license; see `../LICENSE` and `../NOTICE`.
