#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
proj=${LUCAS_LEAN_DIR:-../../lean}
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "$proj"
  lake build FirstPrimes.Recurrence Mathlib.RingTheory.Polynomial.Cyclotomic.Expand Mathlib.Data.ZMod.Basic Mathlib.Algebra.Polynomial.Reverse Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure Mathlib.Algebra.Polynomial.Degree.SmallDegree Mathlib.Tactic.LinearCombination >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/FirstPrimes"
cp "$proj"/FirstPrimes/Recurrence.lean "$build/FirstPrimes/"
cp Cyclotomic{Chain,Quotient,Value,Residue,Local,Checks}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in FirstPrimes/Recurrence CyclotomicChain CyclotomicQuotient CyclotomicValue CyclotomicResidue CyclotomicLocal CyclotomicChecks; do
  lean -o "$mod.olean" "$mod.lean"
done
