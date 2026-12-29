#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
proj=${LUCAS_LEAN_DIR:-../../lean}
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "$proj"
  lake build FirstPrimes.LucasTarget Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity \
    Mathlib.RingTheory.Polynomial.Cyclotomic.Expand Mathlib.Data.ZMod.Basic \
    Mathlib.Algebra.Polynomial.Reverse Mathlib.Tactic.Ring \
    Mathlib.Tactic.NormNum.LegendreSymbol Mathlib.Tactic.IntervalCases >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
modules=(OddOrbit OrbitArithmetic OrbitWitness CyclotomicChain CyclotomicQuotient
  CyclotomicValue OrbitProduct OrbitCertificate OrbitSeven OrbitFamily OrbitExamples)
for mod in "${modules[@]}" OrbitFamilyChecks; do
  cp "$mod.lean" "$build/"
done
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in "${modules[@]}"; do
  if [[ "$mod" == OddOrbit ]]; then
    lean -o "$mod.olean" "$mod.lean" >/dev/null
  else
    lean -o "$mod.olean" "$mod.lean"
  fi
done
lean OrbitFamilyChecks.lean
