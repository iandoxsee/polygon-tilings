#!/bin/sh
# Use the build from check-local-depth.sh and its dependencies on LEAN_PATH.
# Audits use Python 3 with SymPy and NumPy.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:?include the local depth build and its dependencies}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
modules="Inherited30 Projective30 Rigid30 Digit30 External30 Exact30 CorrectionGeo30"
for f in $modules; do
    echo "Checking $f"
    lean -o "$out/$f.olean" "$f.lean" > "$out/$f.log" 2>&1 ||
        { cat "$out/$f.log"; exit 1; }
    cat "$out/$f.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$f.log"; then exit 1; fi
done
LEAN_NUM_THREADS=1 leanchecker -v $modules
python3 digit30.py
python3 geometry30.py
python3 dyadic30.py
echo "Checked all signed lift modules in $out"
