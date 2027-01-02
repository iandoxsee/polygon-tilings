#!/bin/sh
# Run after check-finite-lucas.sh with its output directory on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:?include the previous finite reduction build and its dependencies}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
modules="Audit28 Lift28 Height28 Normal28 Exact28 Strong28 Slope28 Envelope28 Stretch28 Product28 Quality28 Margin28 Pressure28 FiniteSimple28 MarginAudit28 PressureAudit28"
for f in $modules; do
    echo "Checking $f"
    lean -o "$out/$f.olean" "$f.lean" > "$out/$f.log" 2>&1 ||
        { cat "$out/$f.log"; exit 1; }
    cat "$out/$f.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$f.log"; then exit 1; fi
done
LEAN_NUM_THREADS=1 leanchecker -v $modules
echo "Checked the Lucas margin and divisibility results in $out"
