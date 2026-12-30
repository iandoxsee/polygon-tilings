#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.NumberTheory.ArithmeticFunction Mathlib.Algebra.BigOperators.Intervals \
    Mathlib.Data.Nat.ModEq Mathlib.Data.Finset.Card Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp DivisorLevels.lean FoldedLevels.lean SignPeriods.lean ReferenceCuts.lean ThreeBlocks.lean LevelChecks.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in DivisorLevels FoldedLevels SignPeriods ReferenceCuts ThreeBlocks; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true LevelChecks.lean
