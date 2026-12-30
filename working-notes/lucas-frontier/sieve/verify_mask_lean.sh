#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.LinearCombination \
    Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Int.ModEq \
    Mathlib.Data.Nat.ModEq Mathlib.Data.Finset.Card Mathlib.Tactic.Linarith \
    Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Intervals >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp CosMask.lean SignIntervals.lean SignBlocks.lean MaskLink.lean ShallowPowers.lean ShallowEnd.lean MaskChecks.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in CosMask SignIntervals SignBlocks MaskLink ShallowPowers ShallowEnd; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true MaskChecks.lean
