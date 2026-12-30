#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
cd ../../lean
lake build Mathlib.Data.Nat.ModEq Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.Ring >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$base"
fi
lean -DwarningAsError=true OppositeFraction.lean
