#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd "${LUCAS_LEAN_DIR:-../../lean}"
lake build Mathlib.Algebra.CharP.Lemmas Mathlib.Tactic.Ring Mathlib.RingTheory.Ideal.Quotient.Basic Mathlib.Algebra.Polynomial.Div Mathlib.RingTheory.Nilpotent.Basic >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
lean --version
lean TruncatedStar.lean
