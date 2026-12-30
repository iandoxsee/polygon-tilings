#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp curvature.py audit_curvature.py points.cpp trace_points.cpp curvature.txt audit-curvature.txt "$work/"
cd "$work"
g++ -std=c++17 -O3 -mpclmul points.cpp -o points
g++ -std=c++17 -O3 -mpclmul trace_points.cpp -o trace_points
python3 curvature.py > primary.log & primary=$!
python3 audit_curvature.py > audit.log & audit=$!
wait "$primary"
wait "$audit"
diff -u curvature.txt primary.log
diff -u audit-curvature.txt audit.log
echo "Both first directions allowed and all four second directions excluded."
