#!/usr/bin/env python3
"""How many characters the references to constants take, from a build's .ilean files.

usage: measure_refs.py BUILD SRC [--external-names OUT.txt]

For the entry's own constants and for external ones (Mathlib, Lean): the number of reference sites
and the characters of the last name component at those sites (what a shorter name would change).
With --external-names, writes the referenced external constants, one per line (for NameKinds.lean).
"""
from __future__ import annotations

import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rename_consts import utf16_to_cp, split_components, name_components  # noqa: E402


def main(argv) -> int:
    build, srcroot = argv[0], argv[1]
    out_names = argv[argv.index("--external-names") + 1] if "--external-names" in argv else None
    lib = os.path.join(build, "lib")
    il = {}
    for d, _, fs in os.walk(lib):
        for f in fs:
            if f.endswith(".ilean"):
                with open(os.path.join(d, f), encoding="utf-8") as fh:
                    j = json.load(fh)
                il[j["module"]] = j
    entry = set(il)
    stats = {"entry": collections.Counter(), "external": collections.Counter()}
    per = {"entry": collections.defaultdict(lambda: [0, 0, 0]), "external": collections.defaultdict(lambda: [0, 0, 0])}
    for m, j in il.items():
        with open(os.path.join(srcroot, *m.split(".")) + ".lean", encoding="utf-8") as fh:
            L = fh.read().split("\n")
        for k, v in j["references"].items():
            kk = json.loads(k)
            if "c" not in kk:
                continue
            cm, cn = kk["c"]["m"], kk["c"]["n"]
            side = "entry" if cm in entry else "external"
            rngs = list(v.get("usages") or []) + ([v["definition"]] if v.get("definition") else [])
            last = name_components(cn)[-1]
            for r in rngs:
                l0, c0, l1, c1 = r[:4]
                if l0 != l1:
                    stats[side]["multiline"] += 1
                    continue
                x, y = utf16_to_cp(L[l0], c0), utf16_to_cp(L[l1], c1)
                tc = split_components(L[l0], x, y)
                stats[side]["sites"] += 1
                stats[side]["text chars"] += y - x
                if tc and tc[-1][2] == last:
                    stats[side]["last chars"] += len(last)
                    p = per[side][cn]
                    p[0] += 1
                    p[1] += len(last)
                else:
                    stats[side]["last mismatch"] += 1
    for side in ("entry", "external"):
        print(side, dict(stats[side]), "| distinct constants:", len(per[side]))
    # what aliases in the same namespace would save: per name (uses * (len - 2)) - (cost of an alias line)
    ext = per["external"]
    gain = []
    for n, (k, ch, _) in ext.items():
        last = name_components(n)[-1]
        cost = len("alias  := ") + len(n) * 2 - len(last) + 2
        g = (ch - 2 * k) - cost
        gain.append((g, n, k, len(last)))
    gain.sort(reverse=True)
    pos = [x for x in gain if x[0] > 0]
    print("external names worth an alias (net characters > 0): %d, net saving %d characters" % (len(pos), sum(x[0] for x in pos)))
    for g, n, k, ln in gain[:15]:
        print("   %7d  uses %5d  len %3d  %s" % (g, k, ln, n))
    if out_names:
        with open(out_names, "w", encoding="utf-8") as fh:
            fh.write("\n".join(sorted(ext)) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
