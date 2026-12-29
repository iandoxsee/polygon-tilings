#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
lake build Mathlib.Algebra.Field.ZMod Mathlib.Algebra.BigOperators.Group.Finset.Basic >&2
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$base"
lean --version
lean PrefixTranspose.lean
