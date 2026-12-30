#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  cd "${LUCAS_LEAN_DIR:-../../lean}"
  lake build Mathlib.NumberTheory.ArithmeticFunction Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots \
    Mathlib.Data.Nat.ModEq Mathlib.Tactic.Ring >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$base"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
modules=(Ramanujan Lifts Correction Inverse Transform PairedSpacing ResidueGlue GridFold GridProjection GridRows GridLift GridInduction GridConclusion GridFullSum GridFactor GridEndpoint CorrectionCRT CorrectionShift CorrectionCompare CorrectionSingle CorrectionNonzero CorrectionEndpoint)
for mod in "${modules[@]}" CorrectionChecks; do cp "$mod.lean" "$build/"; done
cd "$build"
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for mod in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true CorrectionChecks.lean | tee checks.txt
if grep -E 'sorryAx|axioms:.*(unsafe|native|ofReduceBool)' checks.txt ; then exit 1; fi
