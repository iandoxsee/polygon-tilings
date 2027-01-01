#!/bin/sh
# Run from the directory containing SquareClass.lean.
# Set LUCAS_SRC for a separate checkout of the earlier Lean modules.
set -eu
cd "$(dirname "$0")"
src="${LUCAS_SRC:-}"
if [ -z "$src" ]; then
    for src in . .. ../quarter-signs; do
        if [ -f "$src/LayerPrimitive.lean" ]; then break; fi
    done
fi
build=$(mktemp -d ./square-class.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$PWD/$build"
lean --version
for name in LayerPrimitive LucasDiscriminant LucasLift; do
    lean --root="$src" -o "$build/$name.olean" "$src/$name.lean"
done
lean SquareClass.lean
python3 check_local.py
