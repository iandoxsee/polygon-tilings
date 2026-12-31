#!/usr/bin/env bash
# From the repository root, run:
#   bash working-notes/lucas-frontier/sieve/verify_split.sh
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
    Mathlib.RingTheory.Ideal.Quotient.Operations Mathlib.Algebra.Polynomial.FieldDivision Mathlib.Algebra.CharP.Basic Mathlib.Data.Nat.Prime.Basic Mathlib.Tactic.Ring Mathlib.Data.Finset.Powerset Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.FieldTheory.Finiteness Mathlib.Algebra.Field.ZMod Mathlib.Data.Nat.Log Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Group.Units.Equiv Mathlib.Data.Nat.PrimeFin Mathlib.FieldTheory.Finite.Basic Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in CyclotomicValuation LucasValuation SignedFactors EscapeMass FilteredMass ExactWitness SparseMultiplicity ShortRank LowerLevels FourierFilter
do
  echo "$name"
  lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
