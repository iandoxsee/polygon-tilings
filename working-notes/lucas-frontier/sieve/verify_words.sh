#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
lake build Mathlib.Data.Nat.Squarefree Mathlib.Data.ZMod.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
for name in PeriodicFilter PeriodicWord PeriodicSamples PeriodicGap PeriodicPositions
do
  lean -o "$build/$name.olean" "$name.lean"
done
