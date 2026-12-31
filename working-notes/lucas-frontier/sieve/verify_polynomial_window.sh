#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
proj=${LUCAS_LEAN_DIR:-../../lean}
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  here=$PWD
  cd "$proj"
  lake build FirstPrimes.FibSampling Mathlib.Data.Nat.Factorial.Basic Mathlib.Order.Interval.Finset.Nat Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Totient Mathlib.Data.Nat.Squarefree Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Algebra.Order.Floor.Semiring Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Algebra.GCDMonoid.Finset Mathlib.Algebra.GCDMonoid.Nat Mathlib.Algebra.CharP.Two Mathlib.Tactic.FieldSimp >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$here"
fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
mkdir -p "$d/FirstPrimes"
cp "$proj"/FirstPrimes/{Recurrence,Transfer,FibSampling}.lean "$d/FirstPrimes/"
cp {IndexReduction,SupportReduction,Escape,SampleDiagonal,FirstOccurrenceTail,PolynomialWindow,CommonGrid,DyadicComparison}.lean "$d/"
cd "$d"
export LEAN_PATH="$d:$LEAN_PATH"
lean --version
for f in FirstPrimes/{Recurrence,Transfer,FibSampling} IndexReduction SupportReduction Escape SampleDiagonal FirstOccurrenceTail PolynomialWindow CommonGrid DyadicComparison; do
  echo "$f"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
