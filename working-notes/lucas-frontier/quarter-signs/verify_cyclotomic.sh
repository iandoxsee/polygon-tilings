#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
lean -DwarningAsError=true -o "$build/LayerPrimitive.olean" LayerPrimitive.lean > "$build/layer"
lean -DwarningAsError=true CyclotomicOrderSieve.lean > "$build/report"
cat "$build/report"
if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$build/report"; then exit 1; fi
python3 -B check_cyclotomic_sieve.py
