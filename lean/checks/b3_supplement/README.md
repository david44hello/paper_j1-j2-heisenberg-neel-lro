# Supplemental exact comparison of the six Pauli normal-form identities

This directory contains the supplemental exact verification of the six Pauli identities and residual bounds of `DualWitness.IsValidNormalForm` (`RegistryChallenge.lean`) against the published replay archive (`j1j2-neel-lro-replay-v1.tar.gz`, manifest `6fabcb0f0b3d29b0849ac93f3ef68cf946c238b7962204768efc52c771f5c283`).

Every pairing-class coefficient of `targetCoeff - dualCoeff + rho` vanishes identically over exact rationals and 56 separate ordered integral symbols for all six powers `d = 0, …, 5`, and the exact same six residuals pass all six charge bounds at 640-bit Arb precision across all 18,492 outer boxes.

| Degree | Pairing classes in the sum | Class and symbol positions checked | Nonzero | Charge (approximate) |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 6,953 | 12,477 | 0 | −0.0190296136890 |
| 1 | 12,141 | 33,704 | 0 | 2.196077193808 |
| 2 | 10,561 | 56,104 | 0 | 28.792173169391 |
| 3 | 6,177 | 61,950 | 0 | 5.447307754444 |
| 4 | 3,589 | 36,173 | 0 | 1.384303930210 |
| 5 | 524 | 4,828 | 0 | 0.134372730408 |

The values in the last column are approximate charges; the actual 640-bit Arb enclosures are recorded in `logs/rho2.log`.

## Files

- `pauli.py`: Hermitian Pauli words on the 42 × 42 box, exact phase tracking, odd-axis omission test, and lattice-symmetry canonical pairing classes.
- `ordered.py`: literal ordered moment expansions across all 321 ordered displacements (61,253,293 products, including all 50,742,644 seven-site products and all odd disjoint terms; multiply first, inspect every word).
- `primitive.py`: exact dual `Q, O, B, S` projections and 2,872 stationarity rows (40,658 total local rows) directly from the archived generators and integer Gram factors.
- `rectangles.py`: literal rectangle patch contributions (`A0` through `A3`) with every placement, mirror, signed exchange correction, and shift.
- `residual.py`: exact rational linear forms in the 56 ordered price-integral symbols and 640-bit Arb charge bounds on all 18,492 boxes (`logs/rho2.log`).
- `identity.py`: exact pairing-class comparison of `targetCoeff - dualCoeff + rho` across `d = 0, …, 5`, plus 12 negative controls rejecting `2^-160` perturbations (`logs/id1.log`).
- `check.sh`: portable driver supporting `--test`, `--full`, and fixed-directory `--compare`.
- `B3_sources.sha256` (`SHA-256: ca5e7c81946c38e26a2ab6a31ef5de7d45df9ba546052e735650153d25204220`): SHA-256 digests of the six Python modules.
- `rows.sha256` (`SHA-256: 051015994a174cafe4983cca8ded75749188487866285035c81590ccedd7c5ab`): pinned SHA-256 digests of the four generated intermediate row files (`ord1.rows`, `prim2.rows`, `rect1.rows`, `rho2.rows`, ~32 MiB total, omitted from Git and reproducible via `--full`).
- `logs/`: clean stdout logs of the four producing runs (`ord1.log`, `prim2.log`, `rect1.log`, `rho2.log`), the final comparison (`id1.log`), and `logs/SHA256SUMS`.

## Reproduction

Extract `j1j2-neel-lro-replay-v1.tar.gz` into an absolute directory path `$ARCHIVE` and use an absolute path `$PYTHON` to a Python 3.11+ interpreter (needed for `hashlib.file_digest`) with assertions enabled (do not pass `-O`) and `python-flint`, `numpy`, and `scipy` installed. Specify absolute paths for both `$PYTHON` and `$ARCHIVE`, as `check.sh` changes directory.

1. Verify manifests and run all self-tests (including the negative control rejecting caller-supplied comparison directories):

```bash
bash check.sh --test "$PYTHON" "$ARCHIVE"
```

2. Regenerate all four intermediate row files (`ord1.rows`, `prim2.rows`, `rect1.rows`, `rho2.rows`) into a fresh absolute output directory and verify the exact identities from scratch. Running from `lean/checks/b3_supplement/` with `"$PWD/rows"` as the fresh output directory places the regenerated rows where `--compare` expects them:

```bash
bash check.sh --full "$PYTHON" "$ARCHIVE" "$PWD/rows"
```

3. Verify the exact identities against the four pinned row files placed in the fixed directory `./rows/` (rejects any alternate path and checks every row hash against `rows.sha256`):

```bash
bash check.sh --compare "$PYTHON" "$ARCHIVE"
```

Copyright (C) Dave Goel 2026–now. New verification code and documentation in `lean/checks/b3_supplement/` in this snapshot are licensed under CC-BY-NC-SA-4.0.
Unchanged files from the earlier public Apache-2.0 release at `85d24e25` (including `lean/checks/logs/*`) retain their Apache-2.0 license; see `../../../LICENSE`, `../../../NOTICE`, and `../../../third_party/Apache-2.0.txt`.
