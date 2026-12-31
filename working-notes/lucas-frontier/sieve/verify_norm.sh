#!/usr/bin/env bash
# Run from the repository root with bash working-notes/lucas-frontier/sieve/verify_norm.sh
# LUCAS_SIGNED_PREBUILT=1 assumes all signed modules are already on LEAN_PATH.
set -euo pipefail
if [[ -z "${LUCAS_SIGNED_PREBUILT:-}" ]]; then
  # Share the signed build directory and its EXIT trap.
  source "$(dirname "$0")/verify_signed.sh"
else
  cd "$(dirname "$0")"
  build=$(mktemp -d)
  trap 'rm -rf "$build"' EXIT
  export LEAN_PATH="$build:$LEAN_PATH"
fi
lean --version
for name in NormMaps NormSquare NormTrace NormDigit NormCore NormRoot NormCenter NormLink NormInput NormEven NormSixteen CheckNorm
do
  echo "$name"
  lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
lean --run ReplaySigned.lean norm
