#!/bin/sh
# Use the build from check-blocks.sh and its dependencies on LEAN_PATH.
# Audits use Python 3 with SymPy.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:?include the block build and its dependencies}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
modules="Real32 RealTail32 Small32 Cases32 AllReal32 Four32 Lehmer32 Geo32 GeoPhase32"
for f in $modules; do
    echo "Checking $f"
    lean -o "$out/$f.olean" "$f.lean" > "$out/$f.log" 2>&1 ||
        { cat "$out/$f.log"; exit 1; }
    cat "$out/$f.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$f.log"; then exit 1; fi
done
LEAN_NUM_THREADS=1 leanchecker -v $modules
for f in real32 support32 four32 geometry32 lehmer32; do
    python3 -B "$f.py"
done
echo "Checked all nine modules in $out"
