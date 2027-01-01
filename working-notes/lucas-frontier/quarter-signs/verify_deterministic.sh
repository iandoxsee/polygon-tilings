#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for module in LayerPrimitive MersennePair PairDiagonal DifferenceOrder MixedSupport Reachable ReachableLower ReachableSupport
do
    lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean" > "$build/log" ||
        { cat "$build/log"; exit 1; }
    cat "$build/log"
    if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$build/log"; then exit 1; fi
done
python3 check_layer_primitive.py
python3 check_difference_order.py
