# Notes on scope

## Hypotheses

The computer checks and two arguments outside Lean supply four hypotheses about finite data. The energy ceilings and Theorems 1.3(3) and 1.4 use the rounding estimate for strip tensors. Theorem 1.4 also uses the passage from Pauli-word normal forms to the operator identity in `DualWitness.IsValid`. See [the two arguments](checks/COMPUTER_CHECKS.md), Parts 2 and 3. The hypotheses add no custom axioms.

- `NarrowStrip`, `RotatedStrip` and `AveragedStrip` say that tensors with certain properties exist. `StripCertificate` lists the properties: normalized tensors, probability vectors on the bonds that are carried into each other up to a small error, a unitary seam gate, and bounds of the bond energies in one cell and between two cells. They do not mention a large torus or a ground state. Lean proves the way from there to the energy ceilings.
- `CoupledWitness` says that an outer table and a dual witness exist that pass the tests `OuterTable.IsValid` and `DualWitness.IsValid`. The tests are inequalities and identities between explicit finite objects: polynomials in one variable, matrices, operators on a box of $42 \times 42$ sites, and integrals of explicit functions. They do not mention a ground state or the limit of large tori.
- `AveragedStrip` is weaker than `RotatedStrip` in each number. It is a hypothesis of its own because the second part of Theorem 1.4 needs only this weaker one.
- In `DualWitness.IsValid` the numbers $-0.6679209412$ and $0.4061558609$ of the ceiling with slab rotations occur in the term with the multipliers $\mu$. They are constants there. That they give an upper bound of the energy is the conclusion of `theorem_energy_ceilings`, and `theorem_1_4_neel_order` takes the strip data as a separate hypothesis.
- Seventeen compared theorems have none of these hypotheses. The three others are `theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism` and `theorem_1_4_neel_order`.

## Reading the main theorems

- `hamiltonian L g` is defined for every $L \ge 1$. For $L \ge 4$ each pair of neighbors occurs once, as in (1.1). All theorems about the torus have $L \ge 4$ as a condition, or speak about all large $L$.
- `groundProj H` is the projection onto all ground states, so `groundMean` is an average if there are several. By `theorem_1_1_unique_ground_state` there is only one for $0 \le g \le 1/2$.
- In `theorem_1_1_unique_ground_state` the dimension of the ground space is one, for every even $L \ge 4$. The strict positivity holds for every bond mirror.
- In `theorem_1_2_continuum_limit` the numbers $W, V_2, V_4, T$ are any bounds with the stated property. The theorem does not say that they are the best ones.
- `theorem_1_3_near_linear_sign_loss` and `theorem_1_3_strict_local_signs` are about the energy of the model with $g = 0$, as in the paper. The state is any density matrix. It need not be a ground state, and no symmetry is assumed.
- `theorem_1_3_ground_state_signs` applies them to the ground states of $H_L(g)$. In its first part the state is any density matrix $\rho$ with $H \rho = E \rho$ for the ground energy $E$.
- `NeelOrderAbove g c` has a number $c' > c$ that bounds the magnetization on all large even tori. So the lower limit is greater than $c$, and not only at least $c$.

## Conventions

- **Values outside of the domain.** Lean gives a quotient with denominator zero, the logarithm of zero, an integral that does not converge, and the infimum of the empty set the value zero. In the compared theorems this does not matter for the following reasons.
  - The Hamiltonians are Hermitian (`theorem_1_1_setting`), so the smallest eigenvalue exists, and the trace of $P_0$ and of $e^{-\beta H}$ is positive.
  - `spectralIntegral` evaluates its function only at positive distances from the ground energy. So $\omega^{-1}$ is never taken at zero.
  - $E_g(k)$ is positive where it is a denominator: this is a hypothesis in `theorem_1_1_infrared_bound`, and it holds outside of the central square for $g < 1/2$ by `theorem_1_1_gaussian_domination`.
  - The integrals in `theorem_1_2_continuum_limit` and `theorem_1_2_inverse_energy_integral` converge. This is a part of the theorems. The integrals in `OuterTable.IsValid` and `OuterTable.priceIntegral` are over a bounded set, of bounded functions that are piecewise continuous.
  - For $\delta = 0$ the right side of the near-linear bound is $0$. This is also the limit for $\delta \to 0$.
  - The knots and the points of the grid are strictly increasing, so the lengths of the intervals are positive.
- **Units.** The Hamiltonian is written with the spins $S = \sigma/2$. The residuals of the dual witness are written with Pauli matrices (`word`).
- **Momenta.** $k = 0$ is the momentum of the Néel order, because the Fourier modes contain the staggered sign. The conserved total spin belongs to $k = (\pi, \pi)$.
- **Finite tori.** `Site L` are pairs of integers modulo $L$, and `angle` takes the representative with the smallest absolute value.
- **Comments and conditions.** The comment above each theorem names its conditions. Two mirrors belong to one reflection of the torus, and `mirror ax n` is this reflection.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
