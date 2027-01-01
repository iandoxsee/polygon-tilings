#!/bin/sh
# Run after check-effective.sh, as described in transport-review.md.
# Argument 1 is an absolute path to the clean output of algebraic-price.py.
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
export LEAN_PATH="$LEAN_PATH:$2:$3"
check_module() {
    echo "Checking $1"
    lean -o "$out/$1.olean" "$1.lean" > "$out/$1.log" 2>&1 ||
      { cat "$out/$1.log"; exit 1; }
    cat "$out/$1.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$1.log"; then exit 1; fi
    grep -q 'depends on axioms' "$out/$1.log"
}
modules="CommonShift VariableRepair PaletteAudit AxisInterpolation AxisBounds AxisScale AxisLucas SimultaneousTurn FamilySweep FoldedTurn BuildRoute RouteEstimates IntegralNetwork IntegralReplacement LucasRounding LucasEncoding FactorInputs FactorLengths PriceReduction WideGrid PanelSize PanelLeak TransportBudget PriceBounds CloseTransport TargetFactors WeightedIdeal"
for f in $modules; do check_module "$f"; done
leanchecker -v $modules
echo "All construction modules passed in $out"
