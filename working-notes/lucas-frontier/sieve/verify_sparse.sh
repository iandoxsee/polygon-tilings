#!/usr/bin/env bash
# From the repository root, run:
#   bash working-notes/lucas-frontier/sieve/verify_sparse.sh
# If the Lean toolchain and LEAN_PATH already include the project modules
# and Mathlib, setting LUCAS_PREBUILT=1 skips only the initial Lake build.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  base=$PWD
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build FirstPrimes.RankFactors Mathlib.Data.Nat.Squarefree \
    Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Nat.Totient \
    Mathlib.RingTheory.Polynomial.Cyclotomic.Expand \
    Mathlib.RingTheory.Ideal.Quotient.Operations Mathlib.Algebra.Polynomial.FieldDivision Mathlib.Algebra.CharP.Basic Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in CyclotomicValuation LucasValuation SignedFactors EscapeMass FilteredMass ExactWitness SparseMultiplicity
do
  echo "$name"
  lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
