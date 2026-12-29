#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.Algebra.BigOperators.NatAntidiagonal Mathlib.Algebra.Field.ZMod \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.Field.Basic \
    Mathlib.Algebra.Polynomial.BigOperators Mathlib.Algebra.Polynomial.Div \
    Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.ZMod.Basic \
    Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.NumberTheory.Padics.PadicVal.Basic \
    Mathlib.RingTheory.PowerSeries.NoZeroDivisors Mathlib.Tactic.Linarith \
    Mathlib.Tactic.LinearCombination Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
lean -o "$build/PadeDet.olean" PadeDet.lean >&2
for name in NormalEuler NormalScale NormalPascal NormalBlock NormalValuation \
    NormalDenominator NormalRoot NormalPairs NormalClear NormalHeight NormalMain NormalDegrees
do
  lean -o "$build/$name.olean" "$name.lean"
done
