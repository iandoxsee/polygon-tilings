#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
lake build Mathlib.Data.Nat.Totient Mathlib.Data.ZMod.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean -o "$build/ReturnBlocks.olean" ReturnBlocks.lean
lean -o "$build/MissingBlock.olean" MissingBlock.lean
