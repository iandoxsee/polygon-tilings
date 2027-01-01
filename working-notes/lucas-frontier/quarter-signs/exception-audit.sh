#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean --version
for mod in LayerPrimitive LucasLift LucasDiscriminant LucasCube LucasRank LucasTwist SquareClass CyclotomicOrderSieve IndexSplit LucasContact LocalInput ContactSieve ContactBudget ExceptionAudit
do
    lean -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean" > "$work/log" || { cat "$work/log"; exit 1; }
    if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$work/log"; then exit 1; fi
done
cat "$work/log"
python3 -B exception-audit.py
