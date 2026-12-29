#!/usr/bin/env bash
# From working-notes/lucas-frontier/sieve, run bash verify_pair.sh.
set -eu
cd "$(dirname "$0")"
base=$PWD
cd ../../lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$base"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
lean -o "$build/PairCore.olean" -c "$build/PairCore.c" PairCore.lean
leanc -DLEAN_EXPORTING -O3 -shared -fPIC "$build/PairCore.c" -o "$build/libPairCore.so"
lean -o "$build/PairSpan.olean" PairSpan.lean
lean -o "$build/PairCut.olean" PairCut.lean
lean --load-dynlib="$build/libPairCore.so" -o "$build/PairRange.olean" PairRange.lean
lean -o "$build/PairInverse.olean" PairInverse.lean
lean -o "$build/PairTheorem.olean" PairTheorem.lean
lean -o "$build/Pair19.olean" Pair19.lean
lean -o "$build/PairReflect.olean" PairReflect.lean
