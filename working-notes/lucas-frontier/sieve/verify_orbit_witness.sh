#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
proj=${LUCAS_LEAN_DIR:-../../lean}
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "$proj"
  lake build FirstPrimes.LucasTarget Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp OddOrbit.lean Orbit{Arithmetic,Witness,Checks}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
lean -o OddOrbit.olean OddOrbit.lean >/dev/null
lean -o OrbitArithmetic.olean OrbitArithmetic.lean
lean -o OrbitWitness.olean OrbitWitness.lean
lean OrbitChecks.lean
