#!/usr/bin/env bash
# Run with the project's Lean and Mathlib in the environment.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
lean -DwarningAsError=true -o "$out/DyadicComparison.olean" DyadicComparison.lean
lean -DwarningAsError=true GridEvaluation.lean
lean -DwarningAsError=true KummerDescent.lean
