#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -f "$d"/{plantri,maps}; rmdir "$d"' EXIT
gcc -O3 "${1:?Supply the path to plantri.c (version 5.5)}" -o "$d/plantri"
g++ -O3 -std=c++17 maps.cpp -o "$d/maps"
for row in '17 3 6' '18 3 7' '19 3 10' '21 3 12' '22 3 13' '16 1 9' '18 1 11' '17 2 9' '18 2 10' '20 2 12' '21 2 13' '24 2 16'; do
 set -- $row
 echo "Vertices $1, remove $2, t-perfect target $3"
 "$d/plantri" -ba "$1" | "$d/maps" "$2" "$3" 1
done
