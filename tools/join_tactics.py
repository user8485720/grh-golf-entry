#!/usr/bin/env python3
"""Join the lines of multi-line commands into one line each, certified by Lean's parser.

For every command of every file under Lib/ and New/ this builds a one-line version:
  * where the original used a line break as a separator between tactics (or after a term-level
    `have`/`let`/`suffices`), a `;` is written instead;
  * where a tactic that ends in an open block (`have h : P := by ...`, `all_goals ...`,
    `induction ... with | a => ...`, a bullet, ...) is followed by such a `;`, the whole tactic is
    put in parentheses, so that the `;` cannot be read as continuing the block;
  * a block that the original ended with a line break before something else (the next `|`
    alternative, `termination_by`, ...) gets parentheses around its contents;
  * a term-level `have x := by ...` followed by its body gets `(by ...)`;
  * a plain structure field `x : T` that is not the last one is written `(x : T)`, the form Lean
    itself turns it into before elaborating the structure, so that fields can share a line; a bare
    binder after the field's name, `x a : T`, is then written `(x (a : _) : T)`;
  * every other line break becomes one space.
Only parentheses are added, never braces: Lean evaluates `(tacs)` as plain grouping, while
`{ tacs }` forces the block to close its goal and would change `try`, `all_goals` and the like.
The places come from Lean's own syntax tree (ParseCmp.lean, `events`), not from guessing.

Each one-line command is then checked: the candidate file is parsed again and the command's
NORMALISED fingerprint (see ParseCmp.lean) must equal the original's. A command that fails keeps
its original lines. The loop repeats until every file parses to the same normalised trees with no
parse error. Nothing is elaborated.

usage: join_tactics.py IN_SRC OUT_SRC --lean LEAN --packages PACKAGES [--jobs 3] [--work DIR]
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PKGS = ["batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible", "mathlib"]
NL_RUN = re.compile(rb"[ \t]*\n[ \t\n]*")
CLOSERS = (b")", b"]", b"}", b",", "⟩".encode())


def run_harness(lean, packages, paths, work, jobs, events, tag):
    env = dict(os.environ)
    env["LEAN_PATH"] = ":".join(os.path.join(packages, p, ".lake", "build", "lib", "lean") for p in PKGS)
    env["LEAN_SYSROOT"] = os.path.dirname(os.path.dirname(os.path.abspath(lean)))
    env["LEAN_NUM_THREADS"] = "2"
    chunks = [paths[i::jobs] for i in range(jobs)]
    procs = []
    for k, chunk in enumerate(chunks):
        if not chunk:
            continue
        lf = os.path.join(work, "{}_list{}.txt".format(tag, k))
        with open(lf, "w", encoding="utf-8") as fh:
            fh.write("\n".join(chunk) + "\n")
        of = open(os.path.join(work, "{}_out{}.tsv".format(tag, k)), "w", encoding="utf-8")
        ef = open(os.path.join(work, "{}_err{}.txt".format(tag, k)), "w", encoding="utf-8")
        cmd = [lean, "--run", os.path.join(HERE, "ParseCmp.lean"), lf] + (["events"] if events else [])
        procs.append((subprocess.Popen(cmd, stdout=of, stderr=ef, env=env, cwd=work), chunk, of, ef, k))
    res = {}
    for p, chunk, of, ef, k in procs:
        rc = p.wait()
        of.close()
        ef.close()
        if rc != 0:
            with open(os.path.join(work, "{}_err{}.txt".format(tag, k)), encoding="utf-8") as fh:
                raise SystemExit("harness failed (rc {}): {}".format(rc, fh.read()[:1500]))
        for path in chunk:
            res[path] = {"cmds": [], "seps": collections.defaultdict(dict), "blocks": collections.defaultdict(list),
                         "fields": collections.defaultdict(list), "errs": 1, "err": "no output"}
        with open(os.path.join(work, "{}_out{}.tsv".format(tag, k)), encoding="utf-8") as fh:
            for line in fh:
                f = line.rstrip("\n").split("\t")
                r = res[chunk[int(f[1])]]
                if f[0] == "C":
                    r["cmds"].append({"a": int(f[3]), "b": int(f[4]), "kind": f[5], "fp": f[6], "ntok": f[7], "fpn": f[8]})
                elif f[0] == "S":
                    r["seps"][int(f[2])][int(f[3])] = (int(f[4]), int(f[5]), f[6])
                elif f[0] == "B":
                    r["blocks"][int(f[2])].append((int(f[3]), int(f[4]), f[5], int(f[6])))
                elif f[0] == "P":
                    binders = [tuple(int(x) for x in t.split(",")) for t in (f[6] if len(f) > 6 else "").split(";") if t]
                    r["fields"][int(f[2])].append((int(f[3]), int(f[4]), f[5] == "1", binders))
                elif f[0] == "F":
                    r["errs"], r["err"] = int(f[3]), (f[4] if len(f) > 4 else "")
    return res


def one_line(data: bytes, a: int, b: int, seps: dict, blocks: list, fields: list = ()):
    """The command data[a:b] on one physical line, or None when it cannot be done neutrally."""
    runs = {}
    for m in NL_RUN.finditer(data, a, b):
        runs[m.start()] = m.end()
    by_end = collections.defaultdict(list)
    for blk in blocks:
        by_end[blk[1]].append(blk)
    pre = collections.defaultdict(bytes)    # inserted before the token starting at this byte
    post = collections.defaultdict(bytes)   # inserted right after the token ending at this byte
    repl = {}
    # A plain structure field `x : T` has to end at a line break, or the next field's name would be
    # read as an argument of T. Written `(x : T)` it can share a line. Lean itself rewrites the
    # plain form into this one before elaborating a structure, so nothing changes for the last
    # field, which is left plain. Inside the parentheses Lean would read `x a b : T` as three
    # fields, so a bare binder after the name is written `(a : _)`: the same binder to Lean. Not
    # `(a)`: a typeless bracketed binder in a field is read as a binder-kind update of a parameter
    # named `a` (Lean.Elab.MutualInductive, elabParamInfoUpdates).
    field_close = set()
    for name_start, end, is_last, binders in fields:
        if not is_last:
            pre[name_start] += b"("
            post[end] += b")"
            field_close.add(end)
            for bs, be in binders:
                pre[bs] += b"("
                post[be] += b" : _)"
    for rs, nxt in runs.items():
        if nxt >= b:
            continue
        if nxt in seps:
            ps, pe, tag = seps[nxt]
            repl[rs] = b"; "
            if pe in by_end:
                if tag == "t":
                    pre[ps] += b"("
                    post[pe] += b")"
                elif tag == "h":
                    outer = min(by_end[pe], key=lambda x: x[0])
                    if outer[2] != "by":
                        return None
                    pre[outer[3]] += b"("
                    post[pe] += b")"
                # tag "c" (conv): no neutral wrapper known here; the check decides
        else:
            repl[rs] = b" "
            if rs in by_end and rs not in field_close and not any(data.startswith(c, nxt) for c in CLOSERS):
                outer = min(by_end[rs], key=lambda x: x[0])
                pre[outer[0]] += b"("
                post[rs] += b")"
    out = bytearray()
    i = a
    while i < b:
        if i in post:
            out += post[i]
        if i in repl:
            out += repl[i]
            i = runs[i]
            continue
        if i in pre:
            out += pre[i]
        out.append(data[i])
        i += 1
    if b in post:
        out += post[b]
    return bytes(out)


def essence(bs: bytes) -> bytes:
    """Everything except whitespace, the three characters this tool may add, and the `:_` of the
    binder types it may add."""
    return re.sub(rb"[\s;()]", b"", bs).replace(b":_", b"")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("out")
    ap.add_argument("--lean", required=True)
    ap.add_argument("--packages", required=True)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--work")
    ap.add_argument("--max-rounds", type=int, default=12)
    a = ap.parse_args()
    work = a.work or tempfile.mkdtemp(prefix="jointactics_")
    os.makedirs(work, exist_ok=True)
    src = os.path.abspath(a.src)
    rels = []
    for d, _, fs in os.walk(src):
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), src)
                if rel.split(os.sep)[0] in ("Lib", "New"):
                    rels.append(rel)
    rels.sort()
    orig = run_harness(a.lean, a.packages, [os.path.join(src, r) for r in rels], work, a.jobs, True, "orig")
    bad_orig = [r for r in rels if orig[os.path.join(src, r)]["errs"]]
    if bad_orig:
        print("the ORIGINAL has parse errors in the harness for:", bad_orig[:5])
        return 2

    data = {}
    cand = {}        # rel -> list of one-line candidates per command (index 0 = header)
    choice = {}      # rel -> list of bools: True = use the one-line candidate
    for r in rels:
        p = os.path.join(src, r)
        with open(p, "rb") as fh:
            data[r] = fh.read()
        o = orig[p]
        cs = []
        for i, c in enumerate(o["cmds"]):
            if i == 0:
                cs.append(b" ".join(data[r][c["a"]:c["b"]].split()))
            else:
                cs.append(one_line(data[r], c["a"], c["b"], o["seps"].get(i, {}), o["blocks"].get(i, []),
                                   o["fields"].get(i, [])))
        cand[r] = cs
        choice[r] = [c is not None for c in cs]

    def assemble(r: str) -> bytes:
        o = orig[os.path.join(src, r)]["cmds"]
        parts = []
        for i, c in enumerate(o):
            parts.append(cand[r][i] if choice[r][i] else data[r][c["a"]:c["b"]])
        return b"\n".join(parts) + b"\n"

    stage = os.path.join(work, "stage")
    todo = list(rels)
    for rnd in range(1, a.max_rounds + 1):
        for r in todo:
            q = os.path.join(stage, r)
            os.makedirs(os.path.dirname(q), exist_ok=True)
            with open(q, "wb") as fh:
                fh.write(assemble(r))
        res = run_harness(a.lean, a.packages, [os.path.join(stage, r) for r in todo], work, a.jobs, False, "r{}".format(rnd))
        still = []
        reverted = 0
        for r in todo:
            want = [c["fpn"] for c in orig[os.path.join(src, r)]["cmds"]]
            got_r = res[os.path.join(stage, r)]
            got = [c["fpn"] for c in got_r["cmds"]]
            if want == got and got_r["errs"] == 0:
                continue
            still.append(r)
            if len(want) == len(got):
                bad = [i for i, (x, y) in enumerate(zip(want, got)) if x != y]
            else:
                first = next((i for i, (x, y) in enumerate(zip(want, got)) if x != y), min(len(want), len(got)))
                bad = [first]
            if not bad:
                # same fingerprints but a parse error was reported: locate it by line number
                try:
                    line = int(got_r["err"].split(":", 1)[0])
                    bad = [min(line - 1, len(want) - 1)]
                except Exception:  # noqa: BLE001
                    bad = [i for i in range(1, len(want)) if choice[r][i]][:1]
            for i in bad:
                if i < len(choice[r]) and choice[r][i]:
                    choice[r][i] = False
                    reverted += 1
                elif i < len(choice[r]):
                    # already original and still different: revert its neighbours too
                    for j in (i - 1, i + 1):
                        if 0 < j < len(choice[r]) and choice[r][j]:
                            choice[r][j] = False
                            reverted += 1
        print("round {}: files checked {} | not yet identical {} | commands reverted to original lines {}".format(
            rnd, len(todo), len(still), reverted), flush=True)
        todo = still
        if not todo:
            break
        if reverted == 0:
            print("no progress; falling back to the original text for:", todo[:10])
            for r in todo:
                choice[r] = [False] * len(choice[r])
    else:
        print("round limit reached; falling back to the original text for", len(todo), "files")
        for r in todo:
            choice[r] = [False] * len(choice[r])

    out = os.path.abspath(a.out)
    joined = kept = 0
    multi = 0
    for d, _, fs in os.walk(src):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(d, f), src)
            q = os.path.join(out, rel)
            os.makedirs(os.path.dirname(q), exist_ok=True)
            if rel in data:
                text = assemble(rel)
                assert essence(text) == essence(data[rel]), "character check failed for " + rel
                o = orig[os.path.join(src, rel)]["cmds"]
                for i, c in enumerate(o):
                    if i == 0:
                        continue
                    was_multi = b"\n" in data[rel][c["a"]:c["b"]]
                    multi += was_multi
                    if was_multi and choice[rel][i]:
                        joined += 1
                    elif was_multi:
                        kept += 1
                with open(q, "wb") as fh:
                    fh.write(text)
            else:
                with open(os.path.join(src, rel), "rb") as fh, open(q, "wb") as gh:
                    gh.write(fh.read())
    with open(os.path.join(work, "choices.json"), "w", encoding="utf-8") as fh:
        json.dump({r: [i for i, c in enumerate(choice[r]) if not c] for r in rels}, fh)
    print("multi-line commands: {} | now on one line: {} | kept as they were: {}".format(multi, joined, kept))
    return 0


if __name__ == "__main__":
    sys.exit(main())
