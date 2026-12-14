# The spin-half cylinder in coefficient coordinates

See [the paper](https://doi.org/10.5281/zenodo.25166407), Theorem 1.1(3) and §2.3.

The [single comparison](RegistryChallenge.lean) proves ground-state simplicity and strict positivity of the unnormalized reflected trace for 0 ≤ g ≤ 1/2. Both end columns are included. Taking the width to be half the even circumference gives the square torus. In the time-reversed basis the Pauli expression represents four times the physical Hamiltonian. The physical identification and singlet statement remain in the paper.

The [guide](WHAT_TO_READ.md) explains the construction, the singular endpoint and the separate scope of the 31 supporting declarations.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads the pinned dependencies. The independent statement has one intentional comparison placeholder. The proof and supporting library have none. The command checks 32 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
