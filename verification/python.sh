#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B -c 'import sys; sys.exit("Python assertions disabled") if not __debug__ else None'
for f in thresholds cubes unary; do
  echo "Checking $f"
  python3 -B "$f.py"
done
echo 'PASS: all three exact checks.'
