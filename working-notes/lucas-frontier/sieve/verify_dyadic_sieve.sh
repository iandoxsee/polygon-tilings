#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd "${LUCAS_LEAN_DIR:-../../lean}"
lake build Mathlib.FieldTheory.Finite.Basic Mathlib.Algebra.Field.ZMod Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Order.Interval.Finset.Nat Mathlib.Algebra.BigOperators.Group.Finset.Lemmas Mathlib.Algebra.BigOperators.Intervals Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.Nat.ModEq Mathlib.Tactic.Ring Mathlib.Tactic.Linarith >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
lean -o "$build/PrefixTranspose.olean" PrefixTranspose.lean >&2
for name in Dyadic DyadicUpper DyadicMasks
do
  lean -o "$build/$name.olean" "$name.lean" >&2
done
lean DyadicSieve.lean
