#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for mod in LayerPrimitive MersennePair DifferenceOrder LucasLift LucasDiscriminant LucasCube LucasRank LucasTwist BothSigns ExponentMenu
do
    lean -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean" > "$build/report" ||
        { cat "$build/report"; exit 1; }
    cat "$build/report"
    if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$build/report"; then exit 1; fi
done
python3 check_twist.py
