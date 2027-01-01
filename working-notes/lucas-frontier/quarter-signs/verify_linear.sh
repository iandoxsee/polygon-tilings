#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lean -DwarningAsError=true QuarterPairing.lean
lean -DwarningAsError=true LinearGap.lean
python3 -B check_orbits.py
python3 -B check_mixed_linear.py
python3 -B audit_lehmer_joint.py
python3 -B audit_lehmer_tails.py
python3 -B check_linear.py
python3 -B check_rank_divisors.py
python3 -B audit_rank_divisors.py
