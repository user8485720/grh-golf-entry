#!/usr/bin/env python3
"""The table of new names: which constant each short name stands for.

usage: names_table.py REPORT.json OUT.tsv

REPORT is rename_consts.py's report. Writes one line per renamed constant, `new full name`, tab,
`original full name`, and one per alias, `alias name`, tab, `the Mathlib or Lean theorem`, sorted
by original name, so that a reader of the entry can find any declaration of the compact edition.
"""
from __future__ import annotations

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rename_consts import name_components  # noqa: E402


def main(argv) -> int:
    report, out = argv
    with open(report, encoding="utf-8") as fh:
        r = json.load(fh)
    names = r["names"]
    aliases = set(r.get("aliases", []))
    rows = []
    for c, n in names.items():
        if c in aliases:
            rows.append((c, n, "alias"))
            continue
        comps = name_components(c)
        new = []
        for i in range(1, len(comps) + 1):
            pref = ".".join(comps[:i])
            new.append(names[pref] if pref in names and pref not in aliases else comps[i - 1])
        full = ".".join(new)
        if full.startswith("_private."):
            # show private names as their source does
            parts = full.split(".")
            full = ".".join(parts[parts.index("0") + 1:]) if "0" in parts else full
            c = ".".join(c.split(".")[c.split(".").index("0") + 1:]) if ".0." in c else c
        rows.append((c, full, "renamed"))
    rows.sort()
    with open(out, "w", encoding="utf-8") as fh:
        fh.write("# new name\toriginal name\t(renamed: a declaration of the compact edition; alias: a theorem of Mathlib or Lean)\n")
        for c, n, k in rows:
            fh.write("%s\t%s\t%s\n" % (n, c, k))
    print("renamed:", sum(1 for x in rows if x[2] == "renamed"), "| aliases:", sum(1 for x in rows if x[2] == "alias"))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
