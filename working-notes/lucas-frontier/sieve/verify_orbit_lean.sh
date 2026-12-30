#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.GroupTheory.OrderOfElement \
    Mathlib.Tactic.Abel Mathlib.GroupTheory.Coset.Card Mathlib.GroupTheory.QuotientGroup.Basic \
    Mathlib.Data.Set.Card >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp OrbitSymmetry.lean RelativeIndex.lean ProjectedDigits.lean OrbitDescent.lean MovingChecks.lean GramRectangles.lean ShallowTrace.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in OrbitSymmetry RelativeIndex ProjectedDigits OrbitDescent; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true MovingChecks.lean
lean -DwarningAsError=true GramRectangles.lean
lean -DwarningAsError=true ShallowTrace.lean
