#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
cd ../../lean
lake build Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Group.Finset.Basic >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$base"
fi
lean RoughLift.lean
lean AdjacentCounts.lean
lean ProjectedQuarters.lean
lean EvenCollision.lean
