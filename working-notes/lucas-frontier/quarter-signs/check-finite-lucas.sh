#!/bin/sh
# Prerequisites and the pinned OpenAI source revision are in finite-box.md.
set -eu
cd "$(dirname "$0")"
src=${1:?absolute path to the pinned OpenAI math lean directory}
test -f "$src/OAI/NumberTheory/ABC/Effective/Rational/Deduction.lean"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:?include the existing Lucas and OAI builds}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
python3 isolate-rational.py "$src" "$out"
modules="Height27 Audit27 Admissible27 OldBound PhiTwelve LucasArch27 RationalTriple RationalBudget CoefficientBox FiniteLucas AllIndices"
for f in $modules; do
    echo "Checking $f"
    lean -o "$out/$f.olean" "$f.lean" > "$out/$f.log" 2>&1 ||
        { cat "$out/$f.log"; exit 1; }
    cat "$out/$f.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$f.log"; then exit 1; fi
    grep -q 'depends on axioms' "$out/$f.log"
done
# Check one module at a time to limit simultaneous imported environments.
LEAN_NUM_THREADS=1 leanchecker -v Rational27
LEAN_NUM_THREADS=1 leanchecker -v $modules
echo "Finite reduction checked in $out"
