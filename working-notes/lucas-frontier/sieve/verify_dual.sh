#!/usr/bin/env bash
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
for name in PairCore PairSpan PairCut PairInverse PairReflect PairStair PairReadout PairOrbit PairRecovery PairJumps PairClasses PairRecognition PairFits PairDual PairMass PairThree PairTriple
do
  lean -o "$build/$name.olean" "$name.lean"
done
