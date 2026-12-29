#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
lake build FirstPrimes.RankFactors Mathlib.Tactic.NormNum.LegendreSymbol >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in CyclotomicValuation LucasValuation SignedFactors IntegerValuation NewPowers
do
  lean -o "$build/$name.olean" "$name.lean" >&2
done
for name in TowerSigns TowerFrobenius MixedTower MixedTowerExamples
do
  lean -o "$build/$name.olean" "$name.lean"
done
