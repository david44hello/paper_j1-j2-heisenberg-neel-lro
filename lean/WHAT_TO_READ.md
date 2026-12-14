# Recovering the spins at the singular endpoint

## The operator

Read [PauliGround.cylinder_ground_simplicity](RegistryChallenge.lean) beside equations (2.7)–(2.9) in §2.3. The half-system is an open cylinder of width w ≥ 2 and even circumference L ≥ 4. Each of the w L sites has three Pauli axes. The half-system dimension is 2^(w L). Set w = L/2 for the square torus.

The exchange sum H has nearest-neighbor weights 1 and diagonal weights g. The factor 1/2 in the sum compensates for counting each pair twice. At each of the two end columns the crossing matrix has diagonal 1 and weight g at the two transverse neighbors. All other entries vanish. A real Gram factor b supplies one channel B for each row and spin axis by linear combination of the Pauli matrices. The action on a complex coefficient matrix C is

```text
T(C) = H C + C H − sum over channels B of B C B.
```

The paper gives the time-reversed reflected basis identification. Pauli matrices are twice the spin operators, so T represents **four times** the physical Hamiltonian. The ground matrix P in this theorem is unnormalized.

## Why no site is lost

The [solution](RegistrySolution.lean) proves existence of both the local Pauli realization and a real Gram factor, then proves the conclusions for **every** such pair. The Pauli construction uses bit configurations. The three actions flip a bit, flip with an imaginary phase, or keep the bit and multiply by a sign. The Gram factor uses positivity of the physical crossing matrix, including its singular endpoint.

1. **Recover the first column.** Linear combinations of the channels give the weighted Pauli sums for a crossing row. Take two different axes in cyclic order. Operators at distinct sites commute, so the commutator divided by twice the imaginary unit is the third-axis sum with each weight squared. Subtract g times the original third-axis sum. This annihilates both 0 and g and leaves the coefficient 1 − g at the desired site. It still works at g = 1/2, where the alternating mode prevents inversion.
2. **Recover later columns.** At a recovered site let P and Q denote two distinct Pauli axes temporarily. For any matrix M put U = M + P M P. The expression P (U − Q U Q) / 4 extracts from H the neighboring field coupled to axis P. The first sum removes the other axes at that site, and the difference removes all terms missing that site. Among sites still to be recovered, the straight bond has weight 1 and the diagonal bonds have weight g. Previously recovered contributions can be subtracted. The same commutator argument isolates the next spin. No assumption about a generated operator algebra is necessary.
3. **Count dimensions.** In any nonzero common invariant subspace, the two Z sectors at one site are both nonzero because X exchanges them. They have zero intersection and are invariant under spins at the remaining sites. Iteration gives dimension at least 2^(w L), the whole space.

## The ground state

The action is self-adjoint for the Hilbert–Schmidt inner product. Mathlib's finite-dimensional Rayleigh theorem gives a real minimum e attained at a nonzero eigenmatrix. Any equality case in the variational inequality satisfies the eigenvalue equation. Adjoint closure gives a nonzero Hermitian eigenmatrix. The Lieb–Schupp absolute-value inequality produces a positive semidefinite one.

The [supporting proof](J1J2NeelLRO/Proofs/Section2BondRP.lean) shows that its kernel is invariant under H and every channel. Irreducibility makes it positive definite. A second independent Hermitian ground matrix would give a nonzero singular positive semidefinite one by shifting at the lowest generalized eigenvalue. Adjoint closure then gives simplicity over the complex numbers. Equality in the variational inequality holds exactly for the complex multiples of the ground matrix P, including zero. For every nonzero X the trace of P X P X* is real and strictly positive.

## Scope and verification

Only this coefficient-matrix theorem is compared. Passing to physical spin coordinates, normalizing the state and identifying its spin as a singlet are steps in the paper. The [supporting catalog](J1J2NeelLRO/Paper/Statements.lean) has 23 results under explicit mathematical hypotheses, four consistency witnesses and four deductions from [specified inputs](J1J2NeelLRO/Defs/Inputs.lean). The new comparison derives irreducibility and the variational facts without the packaged bond input. The infrared, interpolation, sign-stability and continuum bounds in the supporting catalog retain their stated hypotheses. The [claim map](CLAIM_MAP.tsv) gives details. Numerical certification files are separate from these proofs.

The [audit](PrintAxioms.lean) checks that all 32 named results use only the permitted axioms of propositional extensionality, classical choice and quotient soundness. Start with [the verification instructions](README.md). For extended comparison run `lake comparator --paranoid`. For separate replay of the library and solution use `bash scripts/kernel_replay.sh` with ripgrep, GNU time and the checkers installed. This script uses the default and paranoid Lean checkers, Lean4Lean, NanoDa, con-leche and con-ron. It excludes the independent statement module.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
