#!/usr/bin/env bash
# Reuse both published algorithms, extending just the storage and product range.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed -e 's/bound=1200/bound=2000/;s/array<W,32>/array<W,48>/;s/width<=32/width<=48/;s/if(prime(s))P/if(p*s>1200 \&\& prime(s))P/' pair_cross.cpp > "$tmp/row.cpp"
sed -e 's/1216/2016/g;s/m=15;m<=1200/m=1201;m<=2000/;s/assert(n==2)/assert(n==0)/;s/Only two odd families.*\\n/No odd families at the larger prime.\\n/' audit_pair_cross.cpp > "$tmp/col.cpp"
for x in row col; do
    g++ -std=c++17 -O3 -march=native -fopenmp "$tmp/$x.cpp" -o "$tmp/$x"
done
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
"$tmp/row" | diff - cross-extension.txt
"$tmp/col"
