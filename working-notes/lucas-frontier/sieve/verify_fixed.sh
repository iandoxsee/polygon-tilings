#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
lake build Mathlib.Algebra.Field.ZMod Mathlib.Algebra.Module.ZMod Mathlib.Dynamics.PeriodicPts.Lemmas Mathlib.FieldTheory.Finiteness Mathlib.FieldTheory.Finite.Basic Mathlib.GroupTheory.GroupAction.SubMulAction Mathlib.GroupTheory.PGroup Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.FreeModule.Finite.Matrix >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in FixedOdd FixedClasses FixedOrders FixedInertia FixedBounds FixedOperators
do
  lean -o "$build/$name.olean" "$name.lean"
done
