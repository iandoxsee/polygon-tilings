#!/bin/sh
# Use the build from check-pressure.sh and its dependencies on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:?include the pressure build and its dependencies}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
modules="Cofactor29 Margin29 Layer29 Geometry29 GeometryPair29 Permutation29 Prescribe29 PrescribedRanks29 Escape29 Rigidity29 Newton29 Fork29 Threshold29 Resonance29 HalfDepth29"
for f in $modules; do
    echo "Checking $f"
    lean -o "$out/$f.olean" "$f.lean" > "$out/$f.log" 2>&1 ||
        { cat "$out/$f.log"; exit 1; }
    cat "$out/$f.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$f.log"; then exit 1; fi
done
LEAN_NUM_THREADS=1 leanchecker -v $modules
python3 geometry29.py
echo "Checked all local-depth modules in $out"
