#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -f "$build/filter" "$build/lattice" "$build/alternate"; rmdir "$build"' EXIT
python3 -c 'import sympy; print("SymPy",sympy.__version__)'
python3 six_networks.py
g++ -O3 -std=c++17 six_filter.cpp -o "$build/filter"
python3 six_stream.py | "$build/filter" 4 > six-bounds.txt
python3 six_solve.py > six-results.jsonl
python3 six_crosscheck.py > "$build/alternate"
diff six-results.jsonl "$build/alternate"
echo 'Both algebra runs agree.'
python3 six_catalogue.py
g++ -O3 -std=c++17 six_lattice.cpp -o "$build/lattice"
python3 six_compare.py "$build/lattice" 60 > six-comparison.txt
echo 'Exact cover matched all placements for n = 1 through 60.'
