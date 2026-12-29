#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
lake build FirstPrimes.RankFactors Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
lean -o "$build/HalfProjection.olean" HalfProjection.lean
lean Diagonal.lean
lean TwoLevels.lean
lean ReturnQuotient.lean
