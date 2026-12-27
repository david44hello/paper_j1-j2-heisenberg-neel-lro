<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**The formalization of the main theorems is complete given three named external computer checks. The scope and remaining omissions are listed below.** Of the 20 compared theorems, 17 are proved unconditionally and 3 take the results of these checks as explicit inputs. The energy ceilings and Theorem 1.3(3) use `RoundedNarrowStrip` and `RoundedRotatedStrip`. Theorem 1.4 uses `RoundedRotatedStrip` and `NormalFormCoupledWitness`. These checks are not formalized in Lean. No custom axioms are used. The external programs include the [supplemental check of the six Pauli identities and residual charges](checks/b3_supplement/README.md). Earlier Palomar entry for the previous proof: [PALOMAR-2026-12-18-000022](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000022&version=2).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs obey the rules of logic | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 20 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_j1-j2-heisenberg-neel-lro/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet

Theorem numbers as in version 4 of the paper.

Lean 4 source: https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro).

This folder proves twenty compared theorems covering Theorems 1.1, 1.2, 1.3 and 1.4, the energy ceilings of Table 2 and Section 4.2, and the $3 \times 3$ patch operator $K'$ of Section 4.2.

- **17 unconditional compared theorems** (`theorem_1_1_setting` through `theorem_1_3_ground_state_signs`, plus `theorem_3_by_3_anchor`) have no external data hypotheses and no added axioms.
- **3 conditional compared theorems** (`theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism`, `theorem_1_4_neel_order`) take explicit theorem-parameter hypotheses for three external computer checks:
  - `RoundedNarrowStrip` (bond dimension 512, upper energy ceilings only) and `RoundedRotatedStrip` (bond dimension 3072, upper energy ceilings and crossing lower bounds): external programs supply the rounded tensors, probabilities, seam gate, per-site Gram/weighted-drift/trace-norm enclosures, and rounded contraction evaluations. Lean proves polar normalization, rounding-error propagation (both parenthesizations), universal $-3/8$ and $-3/4$ crossing lower bounds for dimension 512, and the three energy ceilings. The two energy bounds are used separately. The same rounded 3072 strip check supplies both inputs.
  - `NormalFormCoupledWitness`: external programs supply the outer table and dual witness passing the stated analytic, operator, and algebraic conditions. The outer-table hypotheses include positive semidefinite knot matrices, control-polynomial nonnegativity for every nonnegative frequency and an inverse-energy integral at $g = 0$ of at most $0.018905342$. The coefficient identities use exact price integrals (six Pauli normal-form coefficient identities with retained words of at most six sites plus omitted odd-axis words of arbitrary support size, and residual charge bounds). The witness must also satisfy support and multiplier bounds. Its four rectangle operators must be Hermitian, commute with total spin and be nonnegative on the central sector. Lean proves the exact degree-5 polynomial expansion, Pauli normal-form reduction to lattice/spin/transpose symmetries, and the finite-torus and continuum steps from those stated hypotheses to Theorem 1.4.
- Lean does not re-execute or authenticate the external programs. [checks/COMPUTER_CHECKS.md](checks/COMPUTER_CHECKS.md) explains each external check, links to the archived logs in `checks/logs`, and records the exact raw `q0`-corner calculation used by the archived run.
- **Scope notes and what is not formalized in Lean:** In Theorem 1.2 (2), the whole-zone polynomials $w, b_2, b_4$ are general real trigonometric polynomials ($\sum_{\ell \in \mathbb{Z}^2} (a_\ell \cos(\ell_1 k_1 + \ell_2 k_2) + b_\ell \sin(\ell_1 k_1 + \ell_2 k_2))$). For Theorem 1.3 (2), the general-set constants ($\delta_0, h, L_0$) and interval ($g^*$) are existential in the compared statement (the examples include $g$ up to $10^{-18}$ for pairs at distance two, $10^{-70}$ at distance eight, and $10^{-112}$ for balanced flips on a connected four-site core that change a configuration with two spins up; the remark that every flip by a nonempty balanced string of raising and lowering operators at distinct sites of such a core is of this kind remains outside Lean). Not formalized in Lean: Theorem 4.1 (the power law, and for $d = 1$ the linear bound without logarithm), Lemma 4.3 as printed, explicit numerical values for the general-set constants and interval of Theorem 1.3 (2), independent certification under a separate averaged-ceiling strip check, individual Section 5.2 inequalities one by one (their combination gives the 4 × 4 operator in `NormalFormCoupledWitness`, which also uses three smaller rectangles from Section 5.3), infinite-volume ground states, the optional $1/\sqrt{2}$ Pauli-word remark of Section 5.3, remarks on numerical discretizations, and Section 6.
- No added axioms are declared in Lean.
- The one file with open proofs is `RegistryChallenge.lean` (20 open proofs, one per compared theorem).

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` has one line on the scope of each statement.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and checks the axiom reports of the declarations in `CLAIM_MAP.tsv`. The comparator checks that the library proves the exact statements of `RegistryChallenge.lean`.

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0.
Unchanged files from the earlier public Apache-2.0 release at `85d24e25` retain their Apache-2.0 license; see `../LICENSE`, `../NOTICE`, and `../third_party/Apache-2.0.txt`.
