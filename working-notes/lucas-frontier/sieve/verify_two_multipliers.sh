#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  mapfile -t modules < <(awk '$1 == "import" {print $2}' TwoMultipliers.lean)
  cd ../../lean
  lake build "${modules[@]}" >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  cd "$base"
fi
lean -DwarningAsError=true TwoMultipliers.lean
