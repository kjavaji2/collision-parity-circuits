"""Verify that every requested theorem body occurs in a Lean 3.1 NDJSON export."""

import json
import sys


def check(path, targets):
    remaining = set(targets)
    if not remaining:
        raise ValueError("Supply at least one fully qualified theorem name")
    names = {0: ""}
    with open(path) as records:
        for line in records:
            row = json.loads(line)
            if "in" in row:
                entry = row.get("str", row.get("num"))
                part = str(entry.get("str", entry.get("i")))
                prefix = names[entry["pre"]]
                names[row["in"]] = prefix + "." + part if prefix else part
            if "thm" in row:
                thm = row["thm"]
                if "value" in thm:
                    remaining.discard(names[thm["name"]])
    if remaining:
        raise ValueError("Theorem bodies absent from export: " + ", ".join(sorted(remaining)))


if __name__ == "__main__":
    check(sys.argv[1], sys.argv[2:])
    print("Verified every requested theorem body in the export")
