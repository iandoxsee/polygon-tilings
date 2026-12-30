#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
cd ../../lean
lake build Mathlib.Data.Nat.Factorization.Induction Mathlib.RingTheory.Polynomial.Cyclotomic.Expand Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$base"
fi
lean -DwarningAsError=true Auxiliary.lean
