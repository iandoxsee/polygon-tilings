#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
cd ../../lean
lake build Mathlib.Algebra.Field.ZMod Mathlib.RingTheory.Polynomial.UniqueFactorization Mathlib.FieldTheory.Separable Mathlib.Algebra.Polynomial.Expand Mathlib.Data.ZMod.Basic Mathlib.Tactic.Ring >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$base"
fi
lean CyclicSigns.lean
