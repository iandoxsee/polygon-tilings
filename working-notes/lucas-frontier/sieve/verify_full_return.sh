#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base=$PWD
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  mapfile -t modules < <(awk '$1 == "import" && $2 != "PeriodSwitch" {print $2}' PeriodSwitch.lean FullReturn.lean)
  cd ../../lean
  lake build "${modules[@]}" >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  cd "$base"
fi
tmp=$(mktemp -d)
trap 'rm -f "$tmp/PeriodSwitch.olean"; rmdir "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
lean -DwarningAsError=true -o "$tmp/PeriodSwitch.olean" PeriodSwitch.lean >&2
lean -DwarningAsError=true FullReturn.lean
