# Notes on scope

## Hypotheses

No published result is assumed. Three external computer checks enter three compared theorems as explicit theorem-parameter hypotheses. [checks/COMPUTER_CHECKS.md](checks/COMPUTER_CHECKS.md) describes them. They are ordinary theorem-parameter hypotheses, and there are no axioms besides Lean's three (`propext`, `Classical.choice`, `Quot.sound`). All other hypotheses are conditions on the objects.

- `RoundedNarrowStrip` (bond dimension 512, upper ceilings only) and `RoundedRotatedStrip` (bond dimension 3072) state that rounded matrix product tensors, probability vectors, seam gate, per-site Gram/weighted-drift/trace-norm bounds, and rounded bond evaluations satisfy the stated numerical allowances. Lean proves polar normalization, rounding-error propagation, universal `-3/8` and `-3/4` crossing bounds for 512, and the three energy ceilings. The two energy bounds are used separately. The same rounded 3072 strip check supplies both inputs.
- `NormalFormCoupledWitness` states that an outer table and a dual witness pass `OuterTable.IsValid` and `DualWitness.IsValidNormalForm`. The outer-table hypotheses include positive semidefinite knot matrices, control-polynomial nonnegativity for every nonnegative frequency and an inverse-energy integral at $g = 0$ of at most $0.018905342$. The coefficient identities use exact price integrals (six Pauli normal-form coefficient identities with retained words of at most six sites and omitted odd-axis words of arbitrary support size, plus residual charge bounds). The witness must also satisfy support and multiplier bounds. Its four rectangle operators must be Hermitian, commute with total spin and be nonnegative on the central sector. Lean proves the exact degree-5 polynomial expansion, Pauli normal-form reduction to symmetries, and the finite-torus and continuum steps from those stated hypotheses to Theorem 1.4.
- In `DualWitness.dualTerm0` and `DualWitness.dualTerm1`, the numbers `-0.6679209412` and `0.4061558609` of the ceiling with slab rotations occur as constants in the term with the multipliers $\mu$. That they give an upper bound of the energy is the conclusion of `theorem_energy_ceilings`, and `theorem_1_4_neel_order` takes `RoundedRotatedStrip` as a separate hypothesis.
- In Theorem 1.2 (2), the whole-zone polynomials $w, b_2, b_4$ are general real trigonometric polynomials ($\sum_{\ell \in \mathbb{Z}^2} (a_\ell \cos(\ell_1 k_1 + \ell_2 k_2) + b_\ell \sin(\ell_1 k_1 + \ell_2 k_2))$). For Theorem 1.3 (2), the general-set constants ($\delta_0, h, L_0$) and interval ($g^*$) are existential in the compared statement (depending on the set $A$); the examples include $g$ up to $10^{-18}$ for pairs at distance two, $10^{-70}$ at distance eight, and $10^{-112}$ for balanced flips on a connected four-site core that change a configuration with two spins up, while the remark that every flip by a nonempty balanced string of raising and lowering operators at distinct sites of such a core is of this kind remains outside Lean.
- Seventeen compared theorems have none of these external check hypotheses. The three others are `theorem_energy_ceilings`, `theorem_1_3_diagonal_ferromagnetism` and `theorem_1_4_neel_order`.

## Reading the main theorems

- `hamiltonian L g` is defined for every $L \ge 1$. For $L \ge 4$ each pair of neighbors occurs once, as in (1.1). All compared theorems about the torus have $L \ge 4$ as a condition, or speak about all large $L$.
- For any nonzero side length, `groundMean` uses the normalized projection onto the whole ground space. For even $L \ge 4$ and $0 \le g \le 1/2$, `theorem_1_1_unique_ground_state` gives dimension one and strict reflection positivity for every bond mirror.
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

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0.
Unchanged files from the earlier Apache-2.0 release at `85d24e25` retain their Apache-2.0 license; see `../LICENSE` and `../NOTICE`.
