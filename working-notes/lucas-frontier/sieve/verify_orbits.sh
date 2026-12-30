#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp points.cpp orbit_descent.py ramified_orbit.py bridge.gp bridge.py orbit.txt orbit-bridge.txt ramified-orbit.txt "$tmp"
cd "$tmp"
gp -fq bridge.gp > aux.txt
python3 bridge.py >> aux.txt
diff -u orbit-bridge.txt aux.txt
g++ -std=c++17 -mpclmul -O3 points.cpp -o points
python3 orbit_descent.py 277 > 277.log & a=$!
python3 orbit_descent.py 349 > 349.log & b=$!
for p in 163 397 491; do python3 orbit_descent.py "$p" > "$p.log"; done
python3 ramified_orbit.py 277 > extra.txt
python3 ramified_orbit.py 349 >> extra.txt
wait "$a"
wait "$b"
cat 163.log 277.log 349.log 397.log 491.log > check.txt
diff -u orbit.txt check.txt
diff -u ramified-orbit.txt extra.txt
echo "Orbit and auxiliary tests reproduced."
