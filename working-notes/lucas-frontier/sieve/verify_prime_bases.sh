#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
proj=${LUCAS_LEAN_DIR:-../../lean}
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "$proj"
  lake build FirstPrimes.FibSampling >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/FirstPrimes"
cp "$proj"/FirstPrimes/{Recurrence,Transfer,FibSampling}.lean "$build/FirstPrimes/"
cp IndexReduction.lean SupportReduction.lean SampleBoundary.lean SampleCoverage.lean SixIndices.lean EightIndices.lean TwelveIndices.lean PrimeBases.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in FirstPrimes/Recurrence FirstPrimes/Transfer FirstPrimes/FibSampling IndexReduction SupportReduction SampleBoundary SampleCoverage SixIndices EightIndices TwelveIndices; do
  lean -o "$mod.olean" "$mod.lean" >&2
done
lean -DwarningAsError=true PrimeBases.lean
