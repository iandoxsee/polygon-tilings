#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd ../../lean
  lake build FirstPrimes.Transfer Mathlib.Algebra.Field.ZMod Mathlib.Analysis.SpecialFunctions.Pow.Real \
    Mathlib.Data.Finset.Card Mathlib.Data.Finset.Range Mathlib.Tactic.Linarith \
    Mathlib.Tactic.Positivity Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
for module in RoughLift LiftChoice TailSlope PerturbLift AffineFold BoundaryFree FinishFold PeriodicFold StrictLift MixedCompare LiftTheorem SharedExample EndpointGap; do
  lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
