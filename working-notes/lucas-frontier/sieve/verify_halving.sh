#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.Tactic.LinearCombination Mathlib.Tactic.Ring Mathlib.Algebra.Group.Prod \
    Mathlib.Tactic.NormNum Mathlib.GroupTheory.QuotientGroup.Basic Mathlib.GroupTheory.Coset.Card \
    Mathlib.Data.Set.Card Mathlib.RingTheory.Nilpotent.Defs Mathlib.Algebra.Group.Units.Basic \
    Mathlib.Algebra.Ring.Hom.Defs >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp BinarySync.lean SyncRank.lean IntegralHalving.lean UniformDescent.lean HalvingChecks.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in BinarySync SyncRank IntegralHalving UniformDescent; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true HalvingChecks.lean
