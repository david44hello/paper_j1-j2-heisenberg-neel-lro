<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-18-000022](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000022&version=2).**

The formalized main theorems are proved, given named external computer checks (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_j1-j2-heisenberg-neel-lro/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro).

This folder proves Theorems 1.1, 1.2, 1.3 and 1.4 of the paper. Together with the energy ceilings of Section 5.1 and the operator of Section 4.2 they are twenty theorems in Lean.

- **No published result and no step of the proofs in the paper is assumed.** Two large computer checks of the paper are hypotheses about finite data: `NarrowStrip`, `RotatedStrip` and `AveragedStrip` for the energy ceilings, and `CoupledWitness` for Theorem 1.4. Only `theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism` and `theorem_1_4_neel_order` use them.
- [checks/COMPUTER_CHECKS.md](checks/COMPUTER_CHECKS.md) explains these checks, and `checks/logs` has the output of the programs.
- All proofs use only Lean's three standard axioms.
- The one file with open proofs is `RegistryChallenge.lean`. It states the twenty compared theorems for an independent check with `lake comparator`.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` has one line on the scope of each statement, and [AUDIT_NOTES.md](AUDIT_NOTES.md) has further notes.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
