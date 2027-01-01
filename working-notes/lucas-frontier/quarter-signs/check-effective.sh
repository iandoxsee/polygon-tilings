#!/bin/sh
# Run after the extra Lake targets listed in effective-review.md.
# Argument 1 is an absolute path to the clean output of algebraic-price.py.
set -eu
cd "$(dirname "$0")"
price=${1:?pass path to the generated LucasPrice tree}
test -s "$price/LucasPrice/Effective/Price/RepeatedTarget.olean"
lean --version | grep 'version 4.34.1,'
out=$(mktemp -d)
export LEAN_PATH="$out:$price:${LEAN_PATH:?use the pinned Lake environment}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
check_module() {
    echo "Checking $1"
    lean -o "$out/$1.olean" "$1.lean" > "$out/$1.log" 2>&1 ||
      { cat "$out/$1.log"; exit 1; }
    cat "$out/$1.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$1.log"; then exit 1; fi
    grep -q 'depends on axioms' "$out/$1.log"
}
check_module EffectiveAssembly
check_module IntegralCertificates
check_module ProbeSaving
check_module ProbeDigits
check_module HeightCriterion
check_module ExplicitScale
check_module NestedPads
check_module CommonTurn
check_module ReducedTail
leanchecker -v EffectiveAssembly IntegralCertificates ProbeSaving ProbeDigits HeightCriterion ExplicitScale NestedPads CommonTurn ReducedTail
echo "All nine modules passed."

if [ "$#" -gt 1 ]; then
    test -s "$2/Discard.olean"
    export LEAN_PATH="$LEAN_PATH:$2"
    check_module EffectiveLucas
    check_module ExplicitSplit
    check_module FieldBudget
    leanchecker -v EffectiveLucas ExplicitSplit FieldBudget
    echo "All three Lucas modules passed."
fi

echo "Effective products in $out"
