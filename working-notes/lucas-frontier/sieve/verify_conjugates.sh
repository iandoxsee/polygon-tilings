#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.Tactic.LinearCombination Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring \
    Mathlib.Tactic.NormNum Mathlib.RingTheory.DiscreteValuationRing.Basic \
    Mathlib.LinearAlgebra.FiniteDimensional.Basic Mathlib.LinearAlgebra.LinearIndependent.Lemmas >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp CyclotomicSquares.lean FourConjugates.lean ConjugateCover.lean LogSaturation.lean DyadicHalf.lean NonunitHalf.lean ConjugateChecks.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in CyclotomicSquares FourConjugates ConjugateCover LogSaturation DyadicHalf NonunitHalf; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true ConjugateChecks.lean
