#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test_dir=$(mktemp -d)
trap 'rm -rf "$test_dir"' EXIT
cp audit_orbit.py trace_points.cpp audit-orbit.txt "$test_dir"
cd "$test_dir"
g++ -O3 -std=c++17 -mpclmul trace_points.cpp -o trace_points
python3 audit_orbit.py 163 397 491 > core.txt & a=$!
python3 audit_orbit.py 277 > p277.txt & b=$!
python3 audit_orbit.py 349 > p349.txt & c=$!
wait "$a"
wait "$b"
wait "$c"
cat core.txt p277.txt p349.txt > replay.txt
diff -u audit-orbit.txt replay.txt
cat replay.txt
