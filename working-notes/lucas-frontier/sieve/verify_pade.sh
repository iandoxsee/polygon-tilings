#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd "${LUCAS_LEAN_DIR:-../../lean}"
lake build Mathlib.Algebra.Polynomial.Div Mathlib.Tactic.Ring \
  Mathlib.Data.Nat.Choose.Basic Mathlib.Algebra.BigOperators.Intervals \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity \
  Mathlib.RingTheory.Polynomial.Pochhammer Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp \
  Mathlib.Algebra.Polynomial.BigOperators Mathlib.Algebra.BigOperators.NatAntidiagonal \
  Mathlib.Data.Nat.Choose.Central Mathlib.Data.Nat.Choose.Bounds \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.Field.Basic \
  Mathlib.Algebra.Polynomial.Derivative Mathlib.Algebra.Order.AbsoluteValue.Basic Mathlib.Data.Real.Basic >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in PadeDet PadeRemainder PadeCoefficients PadePairs PadeIntegral PadeHeight PadeIntegers PadeSquare PadeTails PadeIndex PadeLocal
do
  lean -o "$build/$name.olean" "$name.lean"
done
