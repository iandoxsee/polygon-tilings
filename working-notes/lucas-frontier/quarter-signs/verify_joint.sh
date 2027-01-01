#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for mod in LayerPrimitive LucasLift LucasDiscriminant LucasCube LucasRank LucasTwist ReturnLift JointBound
do
    lean -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean" > "$build/report" ||
        { cat "$build/report"; exit 1; }
    cat "$build/report"
    if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$build/report"; then exit 1; fi
done
python3 -B check_deterministic_next.py
python3 -B check_return_next.py
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined check_joint.cpp -o "$build/test"
"$build/test" > "$build/table"
cmp "$build/table" joint-table.txt
tail -4 "$build/table"
python3 -B audit_joint.py
