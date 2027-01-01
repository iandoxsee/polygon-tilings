#!/bin/sh
# sh verify_granville.sh /path/to/openai-math /path/to/build [reduce|full]
# The build directory may be new. It is separate from both source trees.
set -eu
src=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
oai=$(CDPATH='' cd -- "${1:?pass an openai/math checkout}" && pwd)
mkdir -p "${2:?pass a dedicated build directory}"
cd "$2"
mode=${3:-full}
case "$mode" in full|reduce) ;; *) exit 2 ;; esac
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
if [ ! -e lakefile.toml ]; then
  cp "$src/granville-lake.toml" lakefile.toml
  cp "$oai/lean/lean-toolchain" .
  ln -s "$oai/lean/OAI" OAI
fi
cmp "$src/granville-lake.toml" lakefile.toml
cmp "$oai/lean/lean-toolchain" lean-toolchain
test "$(readlink -f OAI)" = "$(readlink -f "$oai/lean/OAI")"
lean --version
lean --version | grep -q 'version 4.34.1,'
modules=$(python3 "$src/audit_imports.py" "$oai")
if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
if [ "${CACHED:-0}" != 1 ]; then
  # The space-separated words are import names from the pinned source.
  lake exe cache get $modules Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith \
    Mathlib.Tactic.ComputeDegree Mathlib.RingTheory.RootsOfUnity.Complex \
    Mathlib.Analysis.Complex.Polynomial.Basic Mathlib.Analysis.Complex.ExponentialBounds
fi
python3 - "$oai" <<'PY'
import json, sys
from pathlib import Path
def pins(f):
    return {p["name"]:p["rev"] for p in json.loads(f.read_text())["packages"] if "rev" in p}
upstream = pins(Path(sys.argv[1])/"lean/lake-manifest.json")
local = pins(Path("lake-manifest.json"))
if not local.items() <= upstream.items():
    raise ValueError("Dependency mismatch")
print(f"All {len(local)} local package revisions match the upstream manifest")
PY
lake build +OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality:olean \
    +OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification:olean
path=$(lake env printenv LEAN_PATH)
work=$(mktemp -d "$PWD/lucas.XXXXXXXX")
echo "Local products in $work"
export LEAN_PATH="$work:$path"
python3 "$src/extract_spec.py" "$oai/lean/ComparatorChallenges/SharpHigherABC.lean" > "$work/spec"
cmp "$src/ChallengeMatch.lean" "$work/spec"
check_module() {
  echo "Checking $1"
  lean --root="$src" -o "$work/$1.olean" "$src/$1.lean" > "$work/$1.log" 2>&1 ||
    { cat "$work/$1.log"; exit 1; }
  grep 'depends on axioms' "$work/$1.log" || true
  if grep -E 'sorryAx|declaration uses .sorry.|error:' "$work/$1.log"; then exit 1; fi
}
for f in LayerPrimitive CyclotomicOrderSieve IndexSplit LucasContact LocalInput ContactSieve \
    ContactBudget Granville ChallengeMatch FieldBounds RealContact PlaceContact Construction \
    RootHeight FieldDiscriminant SmallField LucasReduction LucasEndpoint \
    BoxSplit ChargeBound Discard FiniteFailures GranvilleScope
do
  check_module "$f"
done
if [ "$mode" = reduce ]; then
  echo "Reduction only. SharpHigherAbc remains an explicit hypothesis."
  exit 0
fi
unset LEAN_PATH
lake build +OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc:olean
export LEAN_PATH="$work:$path"
check_module GranvilleProof
python3 "$src/check_axioms.py" "$work/GranvilleProof.log"
check_module GranvilleConsequences

for f in BalancedSplit CyclotomicBase FixedCost OneConstant
do
  check_module "$f"
done
grep -q "'Granville.uniform_box' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$work/OneConstant.log"
