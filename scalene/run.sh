#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-check}
case "$mode" in check|regenerate|relaxed) ;; *) echo 'Use check, regenerate or relaxed'; exit 2;; esac
t=$(mktemp -d)
trap 'rm -f "$t"/{replay,search,tree,cases}; rmdir "$t"' EXIT
python3 candidates.py > "$t/cases"
flags=(-std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all)
g++ "${flags[@]}" replay.cpp -o "$t/replay"
if [[ $mode == regenerate ]]; then g++ "${flags[@]}" segment_search.cpp -o "$t/search"; fi
if [[ $mode == relaxed ]]; then g++ -std=c++17 -O3 -DNO_SEGMENTS segment_search.cpp -o "$t/search"; fi
while read -r a b c x; do
    path="proofs/$a-$b-$c-$x.bin.gz"
    if [[ $mode == relaxed ]]; then
        if [[ $x == 48 || $x == 105 ]]; then "$t/search" "$a" "$b" "$c" "$x" 40000000; fi
        continue
    fi
    if [[ $mode == check ]]; then
        gzip -dc "$path" > "$t/tree"
    else
        "$t/search" "$a" "$b" "$c" "$x" 10000000 "$t/tree"
    fi
    "$t/replay" "$a" "$b" "$c" "$x" "$t/tree"
    if [[ $mode == regenerate ]]; then gzip -nc -6 "$t/tree" > "$path"; fi
done < "$t/cases"
