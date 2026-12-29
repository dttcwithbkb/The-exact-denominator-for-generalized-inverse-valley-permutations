#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
{
  echo '$ elan --version'
  elan --version
  echo '$ lean --version'
  lean --version
  echo '$ lake --version'
  lake --version
  echo '$ git -C .lake/packages/mathlib rev-parse HEAD'
  git -C .lake/packages/mathlib rev-parse HEAD
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
  echo '$ python3 audit.py'
  python3 audit.py
  echo '$ lake build'
  lake build
} 2>&1 | tee logs/build.txt
echo '$ lake env lean Audit.lean'
lake env lean Audit.lean 2>&1 | tee logs/axioms.txt
python3 audit.py logs/axioms.txt | tee logs/audit.txt
lake env bash -eu -o pipefail -c '
  for f in DPS/*.lean DPS.lean; do
    echo "$ lean $f"
    lean "$f"
    echo "PASS $f"
  done
' 2>&1 | tee logs/files.txt
