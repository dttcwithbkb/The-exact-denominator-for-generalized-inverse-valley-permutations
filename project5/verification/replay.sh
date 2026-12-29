#!/usr/bin/env bash
# Replay each project's .olean against its imports with Lean's own kernel.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
{
  echo '$ LEAN_NUM_THREADS=1 lake env leanchecker -v DPS'
  LEAN_NUM_THREADS=1 lake env leanchecker -v DPS
  echo 'leanchecker exit 0'
} 2>&1 | tee logs/replay.txt
python3 - <<'PY' | tee -a logs/replay.txt
from pathlib import Path
files = [Path("DPS.lean"), *Path("DPS").glob("*.lean")]
expected = {str(p.with_suffix("")).replace("/", ".") for p in files}
seen = {line.split()[1] for line in Path("logs/replay.txt").read_text().splitlines()
        if line.startswith("replaying ")}
if expected != seen:
    raise SystemExit(f"Unexpected replay coverage: {expected ^ seen}")
print(f"PASS {len(seen)} modules")
PY
