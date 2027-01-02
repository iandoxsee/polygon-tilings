#!/bin/sh
# Use the build from check-isolate34.sh and its dependencies on LEAN_PATH.
# Audits use Python 3 with SymPy.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:?include the previous build and its dependencies}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
modules="Balance35 Disk35"
for f in $modules; do
    echo "Checking $f"
    lean -o "$out/$f.olean" "$f.lean" > "$out/$f.log" 2>&1 ||
        { cat "$out/$f.log"; exit 1; }
    cat "$out/$f.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$f.log"; then exit 1; fi
done
LEAN_NUM_THREADS=1 leanchecker -v $modules
for f in balance35 disk35; do
    python3 -B "$f.py"
done
echo "Checked both modules in $out"
