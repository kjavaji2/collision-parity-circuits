"""Check the declared theorem roots and their permitted foundational axioms."""
import re
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
targets = set(Path(sys.argv[2]).read_text().splitlines())
targets.add("OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList")
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
found = set()
for name, axioms in rows:
    if name not in targets:
        continue
    unexpected = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
    if unexpected:
        sys.exit(f"{name} uses unexpected axioms: {sorted(unexpected)}")
    found.add(name)
if found != targets:
    sys.exit(f"Incomplete axiom report: {sorted(targets - found)}")
print(f"Verified axiom reports for {len(found)} declarations")
