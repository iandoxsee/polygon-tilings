#!/bin/sh
# Regenerate the full internal check log from any directory.
set -eu
cd "$(dirname "$0")"
python3 --version
run_check() {
    printf '\n$ python3 %s\n' "$*"
    python3 "$@"
}
run_check check-basics.py
run_check check-sparse.py --short
run_check twist.py
run_check direct_signs.py
run_check prime_checks.py
run_check first_appearances.py
run_check rank.py 8192
