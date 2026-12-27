# What to read

This guide explains what the Lean files prove about *Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet* and where to look. The numbers of sections, theorems, tables and equations are those of version 3 of the paper ([doi:10.5281/zenodo.25451459](https://doi.org/10.5281/zenodo.25451459)).

## The short version

1. This partial formalization covers the versions of Theorems 1.1–1.4 described below. Together with the energy ceilings of Section 5.1 and the operator of Section 4.2 they are twenty theorems in Lean.
2. The energy ceilings and Theorems 1.3(3) and 1.4 take the strip estimates as inputs, including the passage from rounded to exactly normalized tensors. Theorem 1.4 also takes the coupled witness as given, including the operator identity obtained from Pauli-word normal forms.
3. To trust the result you need to read two files. `RegistryChallenge.lean` has all definitions and the twenty statements, and it imports Mathlib only. [checks/COMPUTER_CHECKS.md](checks/COMPUTER_CHECKS.md) explains the computer checks and gives both arguments outside Lean.

## The hypotheses about finite data

| Name in Lean | What it says | Used in |
| --- | --- | --- |
| `NarrowStrip` | There are matrix product tensors of bond dimension 512 and a seam gate with the properties of `StripCertificate`: normalized, almost stationary, and with bounds of the bond energies in one cell | the ceiling of Section 4.2 in `theorem_energy_ceilings`; `theorem_1_3_diagonal_ferromagnetism` |
| `RotatedStrip` | The same for bond dimension 3072, with sharper numbers and also bounds of the energy between two cells | `theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism`, the first part of `theorem_1_4_neel_order` |
| `AveragedStrip` | A weaker form of `RotatedStrip` | `theorem_energy_ceilings`, the second part of `theorem_1_4_neel_order` |
| `CoupledWitness` | There is an outer table that passes the tests `OuterTable.IsValid`, and a dual witness for it that passes the tests `DualWitness.IsValid` | `theorem_1_4_neel_order` |

- They say that certain finite data exist. The data are public. The program output and the two arguments below supply the hypotheses used in Lean.
- Two arguments on paper connect the output of the programs with the exact words of the hypotheses: an error estimate, because the programs round, and a lemma on normal forms of Pauli words. Both are in [checks/COMPUTER_CHECKS.md](checks/COMPUTER_CHECKS.md), with a table of all numbers.
- `CoupledWitness` also contains one integral, the inverse-stiffness integral $I$ of the prices at $g = 0$, which the program encloses with interval arithmetic, and the price integrals in `OuterTable.priceIntegral`.
- The third computer check in the paper, the bound of the operator $K'$ on the $3 \times 3$ patch, is proved in Lean.
- The seventeen other theorems have no such hypothesis.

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
7. **The finite data.** `StripCertificate` for the strip states, `anchor` for $K'$, `OuterTable` and `DualWitness` for Theorem 1.4. `nullOps` is a space of operators whose expectation is zero by symmetry, in the ground state of every even torus with $L \ge 42$ and $0 \le g \le 1/2$.
8. **The limit.** `side t` runs through the even numbers $4, 6, 8, \dots$. `NeelOrderAbove g c` says that the lower limit of $m_x^2(g; L)$ over the even tori is greater than $c$, and the one of the full order parameter greater than $3c$.

## Where the statements differ from version 3 of the paper

1. **Theorem 1.1** is stated in five theorems. The first one lists the properties of $\Theta$ and of the mirror that Section 2.1 uses. Gaussian domination comes with equation (2.4) and with the eigenvectors of the form $D_g$.
2. **Theorem 1.2 (1)** is stated for finitely many rates $\ge 0$. The rate 0 stands for the equal-time index.
3. **Theorem 1.2 (2)**, the finite bound, does not need rational rates, a piecewise linear profile or $s > 0$. The number $L$ has to be at least $2r$. In the limit the prices are bounded, and continuous outside of a closed set of area zero. The paper says "piecewise continuous". The limit is stated along every increasing sequence of even tori for which the moments converge, and the theorem says that every sequence has such a subsequence.
4. **Theorem 1.2 (3)** is stated in five theorems about general functions: the hat averages, the constants, the enclosure (3.13) on one box, the identity (3.14) and its integral. How they work together for the certificate of Theorem 1.4 is a part of the proof of that theorem.
5. **Theorem 1.3 (1)** has the constants of Theorem 4.2. The constant $K(p, d)$ of the near-linear bound depends only on the number $p$ of sites of the core and on the number $d$ of exchanges. The theorem also holds for the average over all translates, and it includes that a packing of the stated density exists.
6. **Theorem 1.3 (2)**: the paper calls $\delta_0(A)$, $h(A)$ and $L_0(A)$ explicit. Lean proves that they exist and does not give values. The intervals for the ground states have the printed values. For four sites the flips are those that change some configuration with two spins up. Every flip by a balanced string of raising and lowering operators is of this kind (this remark is not proved in Lean).
7. **Theorem 1.3 (3)** speaks about all large even tori, with a margin that does not depend on $L$ or $g$. So it covers every limit. Ground states of the infinite system are not defined in Lean.
8. **Theorem 1.4** gives the bounds of Table 3 with all printed digits. For $m_{\mathrm{Néel}}^2$ it gives three times the bound of $m_x^2$. It speaks about all large even tori for each fixed $g$: the margin does not depend on $L$, but it may depend on $g$.

## What is not formalized

- Theorem 4.1. For $d \ge 2$ its power law follows from Theorem 1.3 (1). For $d = 1$ the paper prints a bound that is linear in $\delta$, without the logarithm.
- Lemma 4.3 as printed. The library uses a bound of the same kind with other constants.
- The seven operator inequalities of Section 5.2 one by one. In their place `CoupledWitness` has one operator for each of four rectangles, nonnegative on the central sector.
- The remarks on numerical discretizations, the observations in Section 3.3 about them, the optional bound $1/\sqrt{2}$ in Section 5.3, and Section 6.

## How the proofs are organized

All folders are in `J1J2NeelLRO`. `MainTheorems.lean` collects the compared theorems in the order of the paper. The proof of each has the same name with the ending `_proof`. It stands in the folder `Main`, for the energy ceilings in `Strip/Ceiling.lean`.

| Result | Files |
| --- | --- |
| Spin operators, ground states, spectral measure | `Spin/`: `Algebra`, `Ground`, `Embed`, `LowestSector` |
| Theorem 1.1 | `Spin/`: `Reflection`, `Crossing`, `CylinderGround`, `PauliSimplicity`; `Main/`: `T1Setting`, `T1ReflectionPositivity`, `T1Domination`, `T1Infrared`, `T1Coefficient`, `T1Unique` |
| Theorem 1.2 | `Main/`: `T2Laplace`, `T2Finite`, `T2Moments`, `T2Limit`, `T2Hat`, `T2Bernstein` |
| Theorem 1.3 (1) and (2) | the files in `Signs/`; `Main/`: `T3NearLinear`, `T3Strict`, `T3Ground` |
| The energy ceilings | the files in `Strip/` |
| The operator $K'$ and Theorem 1.3 (3) | `Main/`: `T3AnchorData`, `T3Anchor`, `T3Diagonal` |
| Theorem 1.4 | the files in `Witness/`; `Main/T4Neel` |

## Where the Lean proof differs from the paper

1. **Reflection positivity.** The paper expands the partition function in the terms that cross the mirror. The Lean proof uses the closed cone of the families $M_\alpha \Theta(M_\gamma)$. It is closed under products, and the product formula of Lie and Trotter shows that the Boltzmann factors lie in it.
2. **Gaussian domination.** Among the fields with values in a finite set there is a maximizer, so no compactness is needed. **The infrared bound** follows from the lowest energy of the shifted Hamiltonian by second-order perturbation, not from the limit of the susceptibility (2.5).
3. **The cluster expansion** of Section 4.1 is written with sets of bonds and an inclusion-exclusion formula in place of ordered words.
4. **Theorem 1.3 (2)** follows from the bound for the average over all translates.
5. **The energy ceilings.** The paper rotates the slabs of the trial state independently. In Lean each block of the torus gets one of four products of Pauli matrices. The mean over the four choices has no energy between blocks, so no error at the seams remains.
6. **The $3 \times 3$ operator.** The library has an integer matrix $\Lambda$ such that $K' + 0.531764$, times a constant, is $\Lambda \Lambda^T$ plus a diagonally dominant matrix, on the 126 configurations with four spins up. Lean's kernel checks this. The other configurations follow from the symmetry under rotations of the spins.
7. **Theorem 1.4.** The ground state on each finite torus gives the inequality, and only then $L$ tends to infinity. The paper works with a limit state.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
