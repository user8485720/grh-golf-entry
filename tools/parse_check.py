#!/usr/bin/env python3
"""Check that two source trees parse identically, command by command, using ParseCmp.lean.

Lean's own parser reads every file of both trees; nothing is elaborated, so no proof runs.
Two trees pass when every file has the same list of command fingerprints (syntax trees with
positions and whitespace ignored) and neither tree has a parse error.

usage: parse_check.py TREE_A TREE_B --lean LEAN_BIN --packages PACKAGES_DIR [--jobs 3] [--work DIR]
exit code 0 when the trees are parse-identical.
"""
from __future__ import annotations

import argparse
import collections
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PKGS = ["batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible", "mathlib"]
NORMALISED = False


def lean_files(root: str) -> list[str]:
    out = []
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith(".lean"):
                out.append(os.path.relpath(os.path.join(d, f), root))
    return sorted(out)


def run_harness(lean: str, packages: str, paths: list[str], work: str, jobs: int):
    env = dict(os.environ)
    env["LEAN_PATH"] = ":".join(os.path.join(packages, p, ".lake", "build", "lib", "lean") for p in PKGS)
    env["LEAN_SYSROOT"] = os.path.dirname(os.path.dirname(os.path.abspath(lean)))
    env["LEAN_NUM_THREADS"] = "2"
    chunks = [paths[i::jobs] for i in range(jobs)]
    procs = []
    for k, chunk in enumerate(chunks):
        lf = os.path.join(work, "list{}.txt".format(k))
        with open(lf, "w", encoding="utf-8") as fh:
            fh.write("\n".join(chunk) + "\n")
        of = open(os.path.join(work, "out{}.tsv".format(k)), "w", encoding="utf-8")
        ef = open(os.path.join(work, "err{}.txt".format(k)), "w", encoding="utf-8")
        procs.append((subprocess.Popen([lean, "--run", os.path.join(HERE, "ParseCmp.lean"), lf],
                                       stdout=of, stderr=ef, env=env, cwd=work), chunk, of, ef, k))
    cmds: dict[str, list[tuple[str, str, str]]] = collections.defaultdict(list)
    spans: dict[str, list[tuple[int, int]]] = collections.defaultdict(list)
    summary: dict[str, tuple[int, int, str]] = {}
    for p, chunk, of, ef, k in procs:
        rc = p.wait()
        of.close()
        ef.close()
        if rc != 0:
            with open(os.path.join(work, "err{}.txt".format(k)), encoding="utf-8") as fh:
                raise SystemExit("harness failed (rc {}): {}".format(rc, fh.read()[:800]))
        with open(os.path.join(work, "out{}.tsv".format(k)), encoding="utf-8") as fh:
            for line in fh:
                f = line.rstrip("\n").split("\t")
                if f[0] == "C":
                    path = chunk[int(f[1])]
                    # exact: kind, exact fingerprint, token count; normalised: kind, normalised fingerprint
                    cmds[path].append((f[5], f[8]) if NORMALISED else (f[5], f[6], f[7]))
                    spans[path].append((int(f[3]), int(f[4])))
                elif f[0] == "F":
                    summary[chunk[int(f[1])]] = (int(f[2]), int(f[3]), f[4] if len(f) > 4 else "")
    return cmds, spans, summary


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("a")
    ap.add_argument("b")
    ap.add_argument("--lean", required=True)
    ap.add_argument("--packages", required=True)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--work")
    ap.add_argument("--report")
    ap.add_argument("--normalised", action="store_true",
                    help="ignore `;` separators and optional braces around tactic blocks (see ParseCmp.lean)")
    a = ap.parse_args()
    global NORMALISED
    NORMALISED = a.normalised
    work = a.work or tempfile.mkdtemp(prefix="parsecheck_")
    os.makedirs(work, exist_ok=True)
    rels = lean_files(a.a)
    missing = [r for r in rels if not os.path.exists(os.path.join(a.b, r))]
    if missing:
        print("files missing in B:", missing[:5])
        return 2
    paths = [os.path.join(os.path.abspath(a.a), r) for r in rels] + [os.path.join(os.path.abspath(a.b), r) for r in rels]
    cmds, spans, summary = run_harness(a.lean, a.packages, paths, work, a.jobs)
    n = len(rels)
    same = errs_a = errs_b = 0
    bad = []
    total_cmds = 0
    for r in rels:
        pa, pb = os.path.join(os.path.abspath(a.a), r), os.path.join(os.path.abspath(a.b), r)
        sa, sb = summary.get(pa, (0, 1, "no output")), summary.get(pb, (0, 1, "no output"))
        errs_a += sa[1] > 0
        errs_b += sb[1] > 0
        total_cmds += len(cmds[pa])
        if cmds[pa] == cmds[pb] and sa[1] == 0 and sb[1] == 0:
            same += 1
        else:
            first = next((i for i, (x, y) in enumerate(zip(cmds[pa], cmds[pb])) if x != y), min(len(cmds[pa]), len(cmds[pb])))
            bad.append((r, len(cmds[pa]), len(cmds[pb]), first, sa[2], sb[2]))
    print("files: {} | commands in A: {} | parse-identical files: {} | files with parse errors: A {} B {}".format(
        n, total_cmds, same, errs_a, errs_b))
    for r, na, nb, first, ea, eb in bad[:25]:
        print("  DIFF {} : {} vs {} commands, first difference at command {}{}{}".format(
            r, na, nb, first, " | A: " + ea if ea else "", " | B: " + eb if eb else ""))
    if a.report:
        import json
        with open(a.report, "w", encoding="utf-8") as fh:
            json.dump({"files": n, "identical": same, "different": [b[0] for b in bad],
                       "detail": bad}, fh, indent=1)
    return 0 if same == n else 1


if __name__ == "__main__":
    sys.exit(main())
