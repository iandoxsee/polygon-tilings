#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
proj=${LUCAS_LEAN_DIR:-../../lean}
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "$proj"
  lake build FirstPrimes.Transfer Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/FirstPrimes"
cp "$proj"/FirstPrimes/{Recurrence,Transfer}.lean "$build/FirstPrimes/"
cp FourNeighbors.lean FourTests.lean FourBridge.lean FourNormalize.lean FourChecks.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in FirstPrimes/Recurrence FirstPrimes/Transfer FourNeighbors FourTests FourBridge FourNormalize FourChecks; do
  lean -o "$mod.olean" "$mod.lean"
done
