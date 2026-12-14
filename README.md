# Ground-state simplicity on the reflected spin cylinder

Lean proves that the lowest eigenvalue of the coefficient-matrix Hamiltonian in §2.3 is simple throughout 0 ≤ g ≤ 1/2, including the singular endpoint. A positive definite ground matrix gives a strictly positive unnormalized reflected trace for every nonzero observable on the half-system.

The proof constructs the local Pauli matrices and the two boundary Gram blocks. It works for every realization on a half-cylinder of width at least two and even circumference L at least four. Width L/2 gives the square torus. In the paper's time-reversed reflection basis, Pauli normalization gives four times the physical spin-half Hamiltonian.

[Paper](https://doi.org/10.5281/zenodo.25166407) · [How to verify](lean/README.md) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md)

The single comparison concerns Theorem 1.1(3) in coefficient coordinates. The physical basis identification, singlet interpretation, Gaussian domination, infrared estimates and continuum long-range order are outside this comparison.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
