#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 --version
for script in odd even prime paired paths inherited rank; do
  printf '\n$ python3 %s.py\n' "$script"
  python3 "$script.py"
done
tmpdir=$(mktemp -d)
trap 'rm -f "$tmpdir/direct"; rmdir "$tmpdir"' EXIT
printf '\n$ g++ -O3 -std=c++17 direct.cpp -lgmpxx -lgmp -o direct && ./direct\n'
g++ -O3 -std=c++17 direct.cpp -lgmpxx -lgmp -o "$tmpdir/direct"
"$tmpdir/direct"
