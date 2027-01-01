#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean --version
for f in LayerPrimitive CyclotomicOrderSieve IndexSplit LucasContact LocalInput ContactSieve ContactBudget HeightCap
do
  lean -o "$work/$f.olean" "$f.lean" >"$work/log" || { cat "$work/log"; exit 1; }
  cat "$work/log"
  if grep -q 'sorryAx' "$work/log"; then exit 1; fi
done
