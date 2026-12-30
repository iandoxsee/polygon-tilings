#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.Algebra.BigOperators.Intervals Mathlib.Data.Nat.ModEq \
    Mathlib.Data.Finset.Card Mathlib.Tactic.Ring Mathlib.Data.Nat.Totient >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
lean -DwarningAsError=true UnitBlocks.lean
