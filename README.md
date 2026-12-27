# Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25166407](https://doi.org/10.5281/zenodo.25166407)).

Lean 4 source: https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/main/lean

Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator. **The formalization of the main theorems is complete given three named external computer checks. The scope and remaining omissions are listed below.** Of the 20 compared theorems, 17 are proved unconditionally and 3 take the results of these checks as explicit inputs. The energy ceilings and Theorem 1.3(3) use `RoundedNarrowStrip` and `RoundedRotatedStrip`. Theorem 1.4 uses `RoundedRotatedStrip` and `NormalFormCoupledWitness`. These checks are not formalized in Lean. No custom axioms are used. The external programs include the [supplemental check of the six Pauli identities and residual charges](lean/checks/b3_supplement/README.md).

In an antiferromagnet neighboring spins prefer to point in opposite directions. In two dimensions and at temperature zero quantum fluctuations could destroy this order. The model of the paper has spins of size 1/2 on the square lattice, with a coupling between nearest neighbors and a competing coupling of strength $g$ between diagonal neighbors. The paper proves that the order survives a small competing coupling, $0 \le g \le 1/20{,}000$, and still up to $g = 54/1{,}000{,}000$.

## What is proved

The Hamiltonian is $`H_L(g) = \sum_{\langle i,j \rangle} S_i \cdot S_j + g \sum_{\langle\langle i,j \rangle\rangle} S_i \cdot S_j`$ on a square torus of even side $L \ge 4$. Theorems 1.1 to 1.4 of version 4 of the paper, together with the energy ceilings of Table 2 and Section 4.2 and the $3 \times 3$ patch operator $K'$, are stated and proved as twenty compared theorems about matrices on the spin configurations.

1. **Reflection positivity and the unique ground state** (Theorem 1.1, unconditional), for $0 \le g \le 1/2$: bond reflection positivity at every temperature, Gaussian domination, the infrared bound at temperature zero for the momenta with $`E_g(k) > 0`$, and one ground state, which is a spin singlet. The endpoint $g = 1/2$ is included.
2. **The bound on the magnetization** (Theorem 1.2). Reflection positivity in imaginary time holds for $0 \le g \le 1/2$. For $0 \le g < 1/2$, $0<h<1$ and $L \ge 2r$, each outer certificate with $r$ distances and general real trigonometric polynomials $`w,b_2,b_4`$ gives a lower bound on $`(s + \alpha_0)\, m_x^2`$. Here $`m_x^2`$ is the squared x component of the staggered magnetization, and the certificate determines $`s + \alpha_0`$. The limit along convergent sequences of even tori uses bounded exterior prices that are continuous outside a closed set of area zero. Lean also proves the grid estimates. These results use no external computer checks.
3. **Local signs, $3 \times 3$ patch operator, and diagonal correlations** (Theorem 1.3): parts (1) and (2) (with existential general-set constants and interval, plus the explicit distance-2, distance-8, and four-site examples; the remark that every flip by a nonempty balanced string of raising and lowering operators at distinct sites of such a core is of this kind remains outside Lean) and the $3 \times 3$ patch operator bound $K' \ge -0.531764$ are proved unconditionally. Given the external rounded strip checks (`RoundedNarrowStrip`, `RoundedRotatedStrip`), diagonal neighbors have a positive correlation in the ground state for $0 \le g \le 1/3$ and all large even $L$ (Theorem 1.3 (3)).
4. **Néel order** (Theorem 1.4): given the external rounded strip check (`RoundedRotatedStrip`, supplying both Table 2 energy bounds used separately) and the external coupled outer-table and normal-form dual witness check (`NormalFormCoupledWitness`), for $0 \le g \le 54/1{,}000{,}000$ the staggered magnetization squared of the ground states has a positive lower limit for even $L \to \infty$, with each rotated and averaged lower bound of Table 3 on its stated interval.

The [scope notes](lean/README.md) list secondary omissions, including Theorem 4.1 and Lemma 4.3 as printed.

## What is assumed

No published result and no step of the paper's analytical proofs is assumed. Seventeen of the twenty compared theorems are proved unconditionally using only Lean's three standard axioms, with no external data hypotheses and no added axioms. Three compared theorems (`theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism`, `theorem_1_4_neel_order`) take explicit hypotheses about three finite external computer checks:

- **Rounded strip checks** (`RoundedNarrowStrip` for bond dimension 512, upper bounds only; `RoundedRotatedStrip` for bond dimension 3072): external numerical runs supply the rounded matrix product tensors, probability vectors, seam gate, per-site Gram, weighted-drift, and trace-norm enclosures, and rounded contraction evaluations for all 48 nearest and 48 diagonal bonds. The two energy bounds are used separately; the same rounded 3072 strip check supplies both inputs. Lean proves polar normalization, rounding-error propagation for both parenthesizations, universal $-3/8$ and $-3/4$ crossing bounds for dimension 512, and all three energy ceilings.
- **Normal-form coupled witness** (`NormalFormCoupledWitness`): external numerical runs supply the outer table passing the stated analytic conditions (positive semidefinite knot matrices, control-polynomial nonnegativity for every nonnegative frequency, inverse-energy integral at $g = 0$ of at most $0.018905342$, central charge, and normalization) and the dual witness passing six finite Pauli normal-form coefficient identities using exact price integrals (retained words of at most six sites plus omitted words with an odd axis count of arbitrary support size), residual charge bounds, support and multiplier bounds, and four rectangle operators that are Hermitian, commute with total spin, and are nonnegative on the central sector. Lean proves exact degree-5 polynomial expansion, Pauli normal-form reduction to lattice/spin/transpose symmetries, and all finite-torus and continuum steps from those stated hypotheses to Theorem 1.4.

Lean does not re-execute or authenticate those external numerical programs. The page [COMPUTER_CHECKS.md](lean/checks/COMPUTER_CHECKS.md) and the supplemental checker in [lean/checks/b3_supplement/README.md](lean/checks/b3_supplement/README.md) document which program checks what, list the archived and supplemental outputs, and distinguish the raw `q0`-corner terms used by the archived run from the optional tangent-corner bound.

## What is compared

A program, `lake comparator`, checks that the library proves the exact twenty statements in `lean/RegistryChallenge.lean`. This file holds all definitions referenced by the twenty compared theorems and imports Mathlib only. The library `lean/J1J2NeelLRO` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Start with the [README of the `lean` folder](lean/README.md).

## Check it

```bash
cd lean
./scripts/check.sh
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0.
Unchanged files from the earlier Apache-2.0 release at `85d24e25` retain their Apache-2.0 license. See `LICENSE`, `NOTICE`, and `third_party/Apache-2.0.txt`.
