"""Check the import closure, emit a standalone Lean audit, and check its results."""
import re
import sys
from pathlib import Path

sources = {str(p.with_suffix("")).replace("/", "."): p for p in
           [Path("DPS.lean"), *sorted(Path("DPS").glob("*.lean"))]}
seen = set()
pending = ["DPS"]
while pending:
    mod = pending.pop()
    if mod in seen:
        continue
    seen.add(mod)
    pending.extend(re.findall(r"^(?:public )?import (DPS(?:\.\w+)*)\b",
                              sources[mod].read_text(), re.M))
if seen != sources.keys():
    sys.exit(f"Unreachable modules: {sources.keys() - seen}")

names = []
audit = ["import DPS", ""]
for name in "word ext raj inv majFrom v V den C gamma fSeries boundarySeries".split():
    audit.append("#print DPS." + name)
for name in """ext_max defect_sum zero_iff step_costs mark_spec before_maximum mark_blocks
prefix_marks clone_bijection core_bound prefix_series P_cert T_stable T_star stable_formula
short_norm tail_degree star_one assemble exact_denominator conjecture_5_11 pole_half
pole_one coeff_eventual euler_limit gap_inverse partition_formula infinity_unit""".split():
    audit.append("#check DPS." + name)
for mod, path in sources.items():
    source = path.read_text()
    if re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b", source):
        sys.exit(f"Review {path} for a disallowed declaration or tactic")
    decls = re.findall(r"^(?:@\[.*?\] )?(?:theorem|lemma) (\S+)", source, re.M)
    if decls:
        audit.extend(["", "-- " + mod])
    for name in decls:
        names.append("DPS." + name)
        audit.append("#print axioms DPS." + name)
print(f"Import closure: {len(seen)} modules. Theorems: {len(names)}.")
generated = "\n".join(audit) + "\n"
if len(sys.argv) == 1:
    Path("Audit.lean").write_text(generated)
else:
    if Path("Audit.lean").read_text() != generated:
        sys.exit("Audit.lean is out of date")
    output = Path(sys.argv[1]).read_text()
    if "error:" in output or "sorryAx" in output:
        sys.exit("Lean reported an error or a proof placeholder")
    results = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output, re.M)
    if names != [name for name, _ in results]:
        sys.exit(f"Audit incomplete or out of order ({len(results)} results)")
    used = {a.strip() for _, deps in results for a in deps.split(",") if a.strip()}
    print("Transitive axioms:", sorted(used))
    if used - {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit("Unexpected axioms")
    print("PASS")
