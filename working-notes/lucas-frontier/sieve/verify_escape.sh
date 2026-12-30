#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
proj=${LUCAS_LEAN_DIR:-../../lean}
if [[ -z "${LUCAS_PREBUILT:-}" ]]; then
  here=$PWD
  cd "$proj"
  lake build FirstPrimes.FibSampling Mathlib.Data.Nat.Factorial.Basic Mathlib.Order.Interval.Finset.Nat Mathlib.Data.ZMod.Basic Mathlib.Data.Nat.Totient >&2
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  export PATH="$(lake env printenv PATH)"
  cd "$here"
fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
mkdir -p "$d/FirstPrimes"
cp "$proj"/FirstPrimes/{Recurrence,Transfer,FibSampling}.lean "$d/FirstPrimes/"
cp {IndexReduction,SupportReduction,Escape,NarrowSigns}.lean "$d/"
cd "$d"
export LEAN_PATH="$d:$LEAN_PATH"
lean --version
for f in FirstPrimes/{Recurrence,Transfer,FibSampling} IndexReduction SupportReduction Escape NarrowSigns; do
  echo "$f"
  lean -o "$f.olean" "$f.lean"
done
cat > Audit.lean <<'LEAN'
import Escape
open FirstPrimes.IndexReduction
#print axioms cofactor_escapes
#print axioms escape_sequence
#print axioms power_cap
#print axioms stripped_escape
#print axioms square_or_escape
#check square_or_escape
LEAN
lean Audit.lean
