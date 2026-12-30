#!/usr/bin/env bash
# Run the arithmetic certificates from the sieve directory. Lean has separate runners.
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
for file in ../../quartic/descent twenty-eight thirty-two thirty-six cross_thirty_six lowpowers forty-sixty cross_heights cross48 two-primes; do
  echo "== $file.gp =="
  gp -s 128M -fq "$file.gp" 2>"$log" || { cat "$log" >&2; exit 1; }
  if test -s "$log"; then cat "$log" >&2; exit 1; fi
done
for file in audit_twenty_eight audit_thirty_two independent_32 audit_thirty_six audit_forty_eight audit_forty_sixty audit_binary_prime independent_4060 audit_fewer_twists audit_quarter_12p audit_two_primes; do
  echo "== $file.py =="
  python3 -B "$file.py"
done
(cd ../../quartic && python3 -B local.py && python3 -B replay.py)
echo "Arithmetic checks completed."
