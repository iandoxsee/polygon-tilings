#!/usr/bin/env bash
# From the repository root, run:
#   bash working-notes/lucas-frontier/sieve/verify_signed.sh
# If the Lean toolchain and LEAN_PATH already include the project modules
# and Mathlib, setting LUCAS_PREBUILT=1 skips only the initial Lake build.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  base=$PWD
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum FirstPrimes.PowerBasis FirstPrimes.TracePlaces Mathlib.Algebra.CharP.Algebra Mathlib.Algebra.EuclideanDomain.Int Mathlib.Algebra.MonoidAlgebra.Basic Mathlib.Analysis.Complex.Basic Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure Mathlib.LinearAlgebra.FreeModule.PID Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.RingTheory.AdjoinRoot Mathlib.RingTheory.Polynomial.Cyclotomic.Roots Mathlib.RingTheory.PowerBasis Mathlib.RingTheory.PrincipalIdealDomain FirstPrimes.IntegralQR Mathlib.LinearAlgebra.Matrix.Transvection Mathlib.Data.Matrix.Basis Mathlib.Data.Real.Sqrt Mathlib.Tactic.LinearCombination Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol FirstPrimes.RankFactors FirstPrimes.Recurrence FirstPrimes.TargetEquivalence Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.CharP.Two Mathlib.Algebra.Field.Subfield.Basic Mathlib.Algebra.Group.Units.Equiv Mathlib.Algebra.Polynomial.BigOperators Mathlib.Algebra.Polynomial.Roots Mathlib.Algebra.Ring.CharZero Mathlib.Algebra.Ring.GeomSum Mathlib.Data.Finset.Powerset Mathlib.Data.Nat.PrimeFin Mathlib.Data.Nat.Squarefree Mathlib.Data.Nat.Totient Mathlib.Data.ZMod.Basic Mathlib.FieldTheory.Finite.Basic Mathlib.NumberTheory.ArithmeticFunction Mathlib.Order.Interval.Finset.Nat Mathlib.RingTheory.Ideal.Quotient.Operations Mathlib.RingTheory.LocalRing.Basic Mathlib.RingTheory.Polynomial.Cyclotomic.Expand Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in CyclotomicValuation LucasValuation SignedFactors FourierFilter Ramanujan OddSize LargeTwo LocalSplit GlobalSplit PoleCount PoleOffset SplitDegree SplitCutoff FiniteOdd OddPowerSum FiniteTwo OddRaw LiftProduct LiftDescent RawDescent SplitLucas SplitUniform LiftRows SplitFamilies CyclicExtraction LatticeDigit LatticeTransfer LatticeCompare LatticeLift LatticeBridge LatticeRows SplitReturn SampleCoefficient SampleSigns SampleComplete LatticeEnd SquareCriterion SquareRelations LatticeReal LatticeIdeal LatticePair LatticeTrace LatticeBuild SplitProduct SplitUnitary SplitFixed SplitArithmetic LatticeRoots LatticeRadical TransferRows SplitTest CyclicCoordinates BinaryCyclotomic CyclicReduction CyclicPackage CycloFixed CycloPlaces FourFamilies CheckFamilies GeneralData CyclicBroad CyclicCubic LatticeGauss GeneralFamilies CyclicPowers CyclicExamples GeneralPowers NegData NegCoeff HighData HighCoeff NegFactor HighFactor SplitBranch NegProduct HighProduct SignFactor PairBit PairedRows PairModel HighDigit HighDigitChecks HighDigitLimit SignedCompatible ShapeUnique SignedModels SignedCutoffs CheckSigned
do
  echo "$name"
  lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done

lean --run ReplaySigned.lean
