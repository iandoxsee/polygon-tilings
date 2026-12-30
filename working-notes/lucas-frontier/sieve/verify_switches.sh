#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.Intervals \
    Mathlib.Data.Finset.Card Mathlib.Data.Finset.Range Mathlib.Tactic.Linarith Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp ThirdStep.lean MaskThresholds.lean PrefixSwitches.lean EdgeConnection.lean OddLists.lean SignCounterexample.lean SwitchChecks.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in ThirdStep MaskThresholds PrefixSwitches EdgeConnection OddLists SignCounterexample; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true SwitchChecks.lean
