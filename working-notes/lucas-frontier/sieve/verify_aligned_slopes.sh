#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
cd ../../lean
lake build Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Group.Finset.Basic >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$base"
fi
lean AlignedSlopes.lean
lean Level24.lean
lean BlockSlope.lean
