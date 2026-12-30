#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra order_stress.cpp -o "$build/test"
python3 low_order.py | "$build/test" > "$build/order.txt"
awk '{n++; max=$1; t+=$5; if ($7!=0){bad++;print}} END{printf "Conductors %d, maximum %d, masks %d, surviving conductors %d\n",n,max,t,bad; if(!n || bad) exit 1}' "$build/order.txt"
