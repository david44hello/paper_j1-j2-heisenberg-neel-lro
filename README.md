# Néel Long-Range Order and Uniqueness in the Frustrated 2D Spin-1/2 J1–J2 Heisenberg Antiferromagnet

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25166407](https://doi.org/10.5281/zenodo.25166407)).

In an antiferromagnet neighboring spins prefer to point in opposite directions. In two dimensions and at temperature zero quantum fluctuations could destroy this order. The model of the paper has spins of size 1/2 on the square lattice, with a coupling between nearest neighbors and a competing coupling of strength $g$ between diagonal neighbors. The paper proves that the order survives a small competing coupling, $0 \le g \le 1/20{,}000$, and still up to $g = 54/1{,}000{,}000$.

## What is proved

The Hamiltonian is $`H_L(g) = \sum_{\langle i,j \rangle} S_i \cdot S_j + g \sum_{\langle\langle i,j \rangle\rangle} S_i \cdot S_j`$ on a square torus of even side $L \ge 4$. Theorems 1.1 to 1.4 of the paper are proved for this Hamiltonian, as statements about matrices on the spin configurations.

1. **Reflection positivity and the unique ground state** (Theorem 1.1), for $0 \le g \le 1/2$: bond reflection positivity at every temperature, Gaussian domination, the infrared bound at temperature zero for the momenta with $`E_g(k) > 0`$, and one ground state, which is a spin singlet. The endpoint $g = 1/2$ is included.
2. **The bound on the magnetization** (Theorem 1.2): reflection positivity in imaginary time for $0 \le g \le 1/2$; for $0 \le g < 1/2$ a lower bound of $`(s + \alpha_0)\, m_x^2`$ from every certificate for a central square of half side $\pi h$ with $0 < h < 1$, on tori with $L \ge 2r$, where $`m_x^2`$ is the staggered magnetization squared and $`s + \alpha_0`$ and $r$ are numbers that belong to the certificate; the limiting form of this bound along sequences of large tori on which the moments converge, if the prices in the certificate are bounded, and continuous outside a closed set of area zero; and the tools that check a certificate on a grid.
3. **Local signs and diagonal correlations** (Theorem 1.3): in every state whose energy is close to the lowest one of the model with $g = 0$, the local correlations, averaged over the translates, have nearly the signs of Marshall's theorem. Given the first computer check below, diagonal neighbors have a positive correlation in the ground state for $0 \le g \le 1/3$ and all large even $L$.
4. **Néel order** (Theorem 1.4): given both computer checks below, for $0 \le g \le 54/1{,}000{,}000$ the staggered magnetization squared of the ground states has a positive lower limit for even $L \to \infty$, with the lower bounds of Table 3.

## What is assumed

**No published result and no step of the proofs in the paper is assumed. Two large computer checks of the paper are hypotheses about finite data:**

- **The strip states** (`NarrowStrip`, `RotatedStrip`, `AveragedStrip`): there are matrix product tensors of bond dimension 512 and 3072 with certain energies. Theorem 1.3 (3) and Theorem 1.4 need them.
- **The certificate of Theorem 1.4** (`CoupledWitness`): there are a table and a dual witness that pass a finite list of tests.

Lean does not repeat these two checks. Everything else is proved from Lean's three standard axioms: Theorems 1.1 and 1.2, parts (1) and (2) of Theorem 1.3, and all steps that lead from the finite data to part (3) and to Theorem 1.4. The page [COMPUTER_CHECKS.md](lean/checks/COMPUTER_CHECKS.md) says which program checks what, and it has the output of the programs. It also gives the two arguments on paper that connect the programs with the hypotheses: an error estimate for rounded numbers, and a lemma on normal forms of spin operators.

## What is compared

A program, `lake comparator`, checks that the library proves exactly the statements in `lean/RegistryChallenge.lean`. This file has the definitions and twenty theorems, which we call the compared theorems. It imports Mathlib only. The library `lean/J1J2NeelLRO` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
