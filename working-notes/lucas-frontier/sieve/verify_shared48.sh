#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd ../../lean
  lake build FirstPrimes.FibSampling >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  cd "$base"
fi
temp=$(mktemp -d)
trap 'rm -f "$temp/Numerator48.olean"; rmdir "$temp"' EXIT
export LEAN_PATH="$temp:$LEAN_PATH"
lean -DwarningAsError=true -o "$temp/Numerator48.olean" Numerator48.lean >&2
lean -DwarningAsError=true Shared48.lean
