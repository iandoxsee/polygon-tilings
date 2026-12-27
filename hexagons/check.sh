#!/usr/bin/env bash
# Rebuild all five- and six-piece data files in temporary storage.
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp ./*.py ./*.cpp ./run-six.sh "$work/"
cd "$work"
python3 -c 'import sympy; assert sympy.__version__ == "1.14.0" and __debug__'
python3 five_hexagons.py 4 > five-check.txt
python3 classify_five.py five-check.txt > five-layouts.txt
diff -u "$base/five-layouts.txt" five-layouts.txt
echo 'Five-piece layouts reproduced.'
bash run-six.sh
for f in networks.jsonl six-bounds.txt six-results.jsonl six-layouts.json six-comparison.txt; do
    diff -u "$base/$f" "$f"
done
echo 'Six-piece search files and layouts reproduced.'
