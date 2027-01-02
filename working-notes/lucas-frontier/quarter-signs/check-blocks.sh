#!/bin/sh
# Use the build from check-signed-lift.sh and its dependencies on LEAN_PATH.
# Audits use Python 3 with SymPy and mpmath.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:?include the signed lift build and its dependencies}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
modules="Split31 Recovery31 Orbit31 PackingGeo31 Count31"
for f in $modules; do
    echo "Checking $f"
    lean -o "$out/$f.olean" "$f.lean" > "$out/$f.log" 2>&1 ||
        { cat "$out/$f.log"; exit 1; }
    cat "$out/$f.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$f.log"; then exit 1; fi
done
LEAN_NUM_THREADS=1 leanchecker -v $modules
python3 -B blocks31.py
python3 -B audit-geo31.py
python3 -B geometry31.py 679 903
echo "Checked all block and angular modules in $out"
