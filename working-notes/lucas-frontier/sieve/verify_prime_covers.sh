#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in first-eleven forty-nine more-covers twice23 twenty-seven; do
  echo "Checking $f.gp"
  gp -s 512M -fq "$f.gp" >"$tmp/out" 2>"$tmp/err" || { cat "$tmp/out" "$tmp/err"; exit 1; }
  if [[ -s "$tmp/err" ]]; then cat "$tmp/err"; exit 1; fi
  diff -u "$f.txt" "$tmp/out"
done
for f in first_eleven five_logs extra23 forty_nine twenty_seven many_directions growing_directions; do
  echo "Checking audit_$f.py"
  python3 -B "audit_$f.py"
done
echo "All finite replays completed."
