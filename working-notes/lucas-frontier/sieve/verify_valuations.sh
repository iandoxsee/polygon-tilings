#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
# Build the pre-existing project dependencies if only a source checkout is present.
lake build FirstPrimes.RankFactors >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in CyclotomicValuation LucasValuation SignedFactors IntegerValuation NewPowers
do
  lean -o "$build/$name.olean" "$name.lean"
done
