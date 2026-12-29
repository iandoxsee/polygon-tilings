#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.NumberTheory.NumberField.ProductFormula \
    Mathlib.Analysis.Complex.MeanValue Mathlib.Analysis.Complex.AbsMax Mathlib.Analysis.SpecialFunctions.Pow.Deriv Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Tactic.Linarith \
    Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in GapConstants GapPlaces GapMain GapRoot GapSize GapExact GapTrunc GapFinite GapNormal GapBridge GapCount GapRecord GapScale GapBuild GapArch GapReduction GapSchwarz GapAnalytic GapFactors GapLinear GapMean GapBessel GapQuot GapEnergy GapRoots GapTheorem GapGeometric GapPower GapHomogeneous GapPrimePowers GapPowerChecks; do
  lean -o "$build/$name.olean" "$name.lean"
done
