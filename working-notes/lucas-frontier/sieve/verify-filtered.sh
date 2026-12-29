#!/usr/bin/env bash
# Run from this directory. The pinned toolchain and dependencies live in ../../lean.
set -euo pipefail
here=$(pwd)
tmp=$(mktemp -d)
trap 'rm -f "$tmp/ThresholdBands.olean" "$tmp/FilteredBands.olean"; rmdir "$tmp"' EXIT
cd ../../lean
lake env bash -eu -o pipefail -c '
  cd "$1"
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -o "$2/ThresholdBands.olean" ThresholdBands.lean | diff - threshold-bands-lean.txt
  lean -o "$2/FilteredBands.olean" FilteredBands.lean | diff - filtered-lean.txt
  lean Check29.lean | diff - check29-lean.txt
' _ "$here" "$tmp"
