#!/bin/sh
# Run in the pinned Lean environment after check-sign-graph.sh.
# Append its build directory as argument 17.
set -eu
cd "$(dirname "$0")"
price=${1:?pass path to the generated LucasPrice tree}
test -s "$price/LucasPrice/Effective/Price/RepeatedTarget.olean"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:$price:${LEAN_PATH:?use the pinned Lake environment}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
test -s "${2:?pass the Lucas build}/Discard.olean"
test -s "${3:?pass the effective build}/FieldBudget.olean"
test -s "${4:?pass the construction build}/TargetFactors.olean"
test -s "$4/WeightedIdeal.olean"
test -s "${5:?pass the above-30 build}/AboveThirty.olean"
test -s "${6:?pass the squarefree build}/SquarefreeFrontier.olean"
test -s "${7:?pass the neighbor build}/NeighborPowers.olean"
export LEAN_PATH="$LEAN_PATH:$2:$3:$4:$5:$6:$7"
check_module() {
    echo "Checking $1"
    lean -o "$out/$1.olean" "$1.lean" > "$out/$1.log" 2>&1 ||
      { cat "$out/$1.log"; exit 1; }
    cat "$out/$1.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$1.log"; then exit 1; fi
    grep -Eq 'depends on axioms|does not depend on any axioms' "$out/$1.log"
}
test -s "${8:?pass the window build}/MovingFace.olean"
export LEAN_PATH="$LEAN_PATH:$8"
test -s "${9:?pass the individual build}/CollapseHeight.olean"
export LEAN_PATH="$LEAN_PATH:$9"
test -s "${10:?pass the overlap build}/BranchOverlap.olean"
export LEAN_PATH="$LEAN_PATH:${10}"
test -s "${11:?pass the minus build}/MinusRank.olean"
export LEAN_PATH="$LEAN_PATH:${11}"
test -s "${12:?pass the orbit build}/OrbitDescent.olean"
export LEAN_PATH="$LEAN_PATH:${12}"
test -s "${13:?pass the closed build}/ClosedOrbit.olean"
export LEAN_PATH="$LEAN_PATH:${13}"
test -s "${14:?pass the joint build}/TerminalTrace.olean"
export LEAN_PATH="$LEAN_PATH:${14}"
test -s "${15:?pass the recursive build}/RecursiveNorm.olean"
export LEAN_PATH="$LEAN_PATH:${15}"
test -s "${16:?pass the zero build}/ZeroSign.olean"
export LEAN_PATH="$LEAN_PATH:${16}"
test -s "${17:?pass the sign graph build}/SignGraph.olean"
export LEAN_PATH="$LEAN_PATH:${17}"
modules="TwoStep"
for f in $modules; do check_module "$f"; done
leanchecker -v $modules
echo "Module passed in $out"
