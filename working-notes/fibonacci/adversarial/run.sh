#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -c 'assert __debug__, "Enable Python assertions"'
for file in hilbert reduction weaker stress series branch
do
  echo "$file.py"
  python3 "$file.py"
done
echo "attack.cpp"
bin=$(mktemp ./pairs.XXXXXXXX)
trap 'rm -f "$bin"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra attack.cpp -o "$bin"
"$bin"
