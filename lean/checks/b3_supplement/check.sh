#!/usr/bin/env bash
# Reproduce or verify the supplemental exact Pauli normal-form calculation from the published replay archive.
# Copyright (C) Dave Goel 2026-now. All rights reserved. See ../../../LICENSE and ../../../NOTICE.
set -euo pipefail

base=$(cd "$(dirname "$0")" && pwd)

check_interface() {
  case "${1:-}" in
    --test|--compare) [[ $# -eq 3 ]] ;;
    --full) [[ $# -eq 4 && "$4" == /* && ! -e "$4" ]] ;;
    *) return 2 ;;
  esac
}

if ! check_interface "$@"; then
  echo 'usage: check.sh --test PYTHON ARCHIVE' >&2
  echo '       check.sh --compare PYTHON ARCHIVE' >&2
  echo '       check.sh --full PYTHON ARCHIVE NEW_ABSOLUTE_OUTPUT_DIR' >&2
  exit 2
fi

mode=$1
python=$2
archive=$3

cd "$base"
echo 'b73e95bb2d47e17861af23acd15c49092e0c34ab5230e81a06f156c07851f034  B3_sources.sha256' | sha256sum -c -
sha256sum -c B3_sources.sha256
echo '051015994a174cafe4983cca8ded75749188487866285035c81590ccedd7c5ab  rows.sha256' | sha256sum -c -
(cd "$base/logs" && sha256sum --quiet -c SHA256SUMS)

cd "$archive"
echo '6fabcb0f0b3d29b0849ac93f3ef68cf946c238b7962204768efc52c771f5c283  SHA256SUMS' | sha256sum -c -
sha256sum --quiet -c SHA256SUMS

export PYTHONPATH=$PWD OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1

drivers=(ordered primitive rectangles residual)
names=(ord1 prim2 rect1 rho2)

for module in pauli "${drivers[@]}" identity; do
  "$python" -Bu "$base/$module.py" --test
done

if [[ $mode == --test ]]; then
  if check_interface --compare "$python" "$archive" /other/rows; then
    echo 'unexpected caller-supplied comparison path was accepted' >&2
    exit 1
  fi
  echo 'PASS alternate comparison path rejected'
  exit 0
fi

rows=()
case $mode in
  --full)
    out=$4
    mkdir "$out"
    for index in 0 1 2 3; do
      name=${names[index]}
      "$python" -Bu "$base/${drivers[index]}.py" --out "$out/$name.rows" | tee "$out/$name.log"
      rows+=("$out/$name.rows")
    done
    (cd "$out" && sha256sum ord1.rows prim2.rows rect1.rows rho2.rows > rows.sha256)
    "$python" -Bu "$base/identity.py" --rows "${rows[@]}"
    (cd "$out" && sha256sum --quiet -c rows.sha256)
    ;;
  --compare)
    # Fixed directory $base/rows only; every row file must match the pinned digest in rows.sha256.
    (cd "$base" && sha256sum -c rows.sha256)
    for index in 0 1 2 3; do
      name=${names[index]}
      rows+=("$base/rows/$name.rows")
    done
    "$python" -Bu "$base/identity.py" --rows "${rows[@]}"
    (cd "$base" && sha256sum --quiet -c rows.sha256 B3_sources.sha256)
    ;;
esac

echo 'PASS B3 exact expansions and residual charges'
