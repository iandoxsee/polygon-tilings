#!/bin/sh
set -eu
while read -r n h g k; do
    python3 moving41.py "$n" "$h" "$g" "$k"
    python3 audit-moving41.py "$n" "$h" "$k" "$g"
done <<'ROWS'
1155 3 164 16
1365 3 211 16
1785 3 256 2
1995 3 106 16
2145 5 194 16
2415 3 689 16
ROWS
