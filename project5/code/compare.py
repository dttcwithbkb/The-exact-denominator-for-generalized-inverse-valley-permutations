"""Compare the independent bounded search with the formal series coefficients."""
import csv
import json
from pathlib import Path

data = Path(__file__).resolve().parents[1]/'data'
series = json.loads((data/'functions.json').read_text())["results"]
expected = {(n, x["i"], x["j"]): x["counts_from_n0"][n]
            for x in series if x["i"] <= 3 and x["j"] <= 3
            for n in range(1, 17)}
with (data/'bounded.csv').open() as f:
    rows = list(csv.DictReader(f))
observed = {(int(t["n"]), int(t["i"]), int(t["j"])): int(t["count"])
            for t in rows}
if len(expected) != 256 or len(rows) != len(expected) or observed != expected:
    raise SystemExit("bounded search disagrees with the rational formulas")
print("All", len(expected), "bounded comparisons agree.")
print("Permutations within bounds over all lengths:", sum(observed.values()))
