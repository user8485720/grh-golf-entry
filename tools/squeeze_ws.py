#!/usr/bin/env python3
"""Remove the spaces Lean does not need, certified by Lean's own tokenizer and parser.

    squeeze_ws.py IN_SRC OUT_SRC --lean LEAN --packages PACKAGES [--lambda] [--jobs 3] [--work DIR]

The leaderboard charges one line per 100 characters, so every optional space costs. For each file
under Lib/ and New/ this removes the whitespace between two tokens on the same line when all of
these hold (the facts come from ParseCmp.lean, `tokens`, that is from Lean itself):

  * Lean's tokenizer, given the two tokens with nothing between them, still reads the first one as
    the same token (so no two tokens merge, and no identifier grows);
  * the second token does not start an application argument (`f (x)`: Lean's grammar requires
    whitespace before an argument), and the first is not `Type` or `Sort`;
  * neither token is a piece of an interpolated string;
  * the two characters that meet do not form `--` or `/-`, which would start a comment.

Line breaks and the indentation of continuation lines are never touched, so every column rule of
Lean's layout-sensitive syntax sees the same line structure. With --lambda the keyword `fun` is
written `λ`, which Lean's parser accepts for the same atom of the same syntax node.

Then every file is parsed again and each command's syntax tree must be the one it had before
(exact fingerprint, see ParseCmp.lean; nothing is normalised away here except `λ` for `fun`).
Where a command differs, the first token whose place in the tree changed is located and the spaces
around it are put back; the loop repeats until every file parses to the same trees with no error.
Nothing is elaborated.
"""
from __future__ import annotations

import argparse
import bisect
import collections
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PKGS = ["batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible", "mathlib"]
LAMBDA = "λ".encode()


def run_harness(lean, packages, paths, work, jobs, modes, tag):
    env = dict(os.environ)
    env["LEAN_PATH"] = ":".join(os.path.join(packages, p, ".lake", "build", "lib", "lean") for p in PKGS)
    env["LEAN_SYSROOT"] = os.path.dirname(os.path.dirname(os.path.abspath(lean)))
    env["LEAN_NUM_THREADS"] = "2"
    jobs = max(1, min(jobs, len(paths)))
    # spread by size so that the jobs finish together
    order = sorted(paths, key=lambda p: -os.path.getsize(p))
    chunks = [order[i::jobs] for i in range(jobs)]
    procs = []
    for k, chunk in enumerate(chunks):
        if not chunk:
            continue
        lf = os.path.join(work, "{}_list{}.txt".format(tag, k))
        with open(lf, "w", encoding="utf-8") as fh:
            fh.write("\n".join(chunk) + "\n")
        of = open(os.path.join(work, "{}_out{}.tsv".format(tag, k)), "w", encoding="utf-8")
        ef = open(os.path.join(work, "{}_err{}.txt".format(tag, k)), "w", encoding="utf-8")
        cmd = [lean, "--run", os.path.join(HERE, "ParseCmp.lean"), lf] + list(modes)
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
            res[path] = {"cmds": [], "toks": {}, "hashes": {}, "errpos": [], "errs": 1, "err": "no output"}
        with open(os.path.join(work, "{}_out{}.tsv".format(tag, k)), encoding="utf-8") as fh:
            for line in fh:
                f = line.rstrip("\n").split("\t")
                r = res[chunk[int(f[1])]]
                if f[0] == "C":
                    r["cmds"].append((f[5], f[6], f[7]))
                elif f[0] == "T":
                    ts = []
                    for t in f[3].split(";"):
                        if t:
                            s, e, fl = t.split(",")
                            ts.append((int(s), int(e), fl))
                    r["toks"][int(f[2])] = ts
                elif f[0] == "H":
                    r["hashes"][int(f[2])] = f[3].split()
                elif f[0] == "E":
                    r["errpos"].append(int(f[2]))
                elif f[0] == "F":
                    r["errs"], r["err"] = int(f[3]), (f[4] if len(f) > 4 else "")
    return res


class FileState:
    def __init__(self, data: bytes, info: dict, use_lambda: bool):
        self.data = data
        self.cmd_ids = sorted(info["toks"])
        self.toks = []           # (start, end, flags)
        self.cmd_of = []         # command number of each token
        self.cmd_first = {}      # command number -> index of its first token
        for c in self.cmd_ids:
            self.cmd_first[c] = len(self.toks)
            for t in info["toks"][c]:
                self.toks.append(t)
                self.cmd_of.append(c)
        self.use_lambda = False
        self.removed = set()     # token indices whose preceding space is removed
        self.kept_reason = collections.Counter()
        self.restored = 0
        self.attempts = 0
        self.widen = 0
        self.out_pos = []        # where each token starts in the text render() last produced
        self.gave_up = False
        # the token list must be a clean, ordered cover: with nothing removed the file comes back
        # byte for byte, and between two tokens there is only whitespace
        clean = all(self.toks[i - 1][1] <= self.toks[i][0] and not self.data[self.toks[i - 1][1]:self.toks[i][0]].strip()
                    for i in range(1, len(self.toks)))
        if not clean or self.render() != self.data:
            self.toks, self.cmd_of, self.gave_up = [], [], True
            return
        self.use_lambda = use_lambda
        for i in range(1, len(self.toks)):
            why = self.decide(i)
            if why is None:
                self.removed.add(i)
            elif why != "no gap":
                self.kept_reason[why] += 1

    def text(self, i: int) -> bytes:
        s, e, fl = self.toks[i]
        return LAMBDA if (self.use_lambda and "F" in fl) else self.data[s:e]

    def decide(self, i: int):
        """None when the space before token i can go, else why it stays."""
        ps, pe, pfl = self.toks[i - 1]
        s, e, fl = self.toks[i]
        gap = self.data[pe:s]
        if not gap:
            return "no gap"
        if gap.strip(b" \t"):
            return "line break"
        if "S" not in fl:
            return "tokens would merge"
        if "A" in fl:
            return "starts an application argument"
        if "I" in fl or "I" in pfl:
            return "interpolated string"
        if "a" in pfl and self.data[ps:pe] in (b"Type", b"Sort"):
            return "after Type/Sort"
        a, b = self.text(i - 1), self.text(i)
        if a[-1:] + b[:1] in (b"--", b"/-"):
            return "would start a comment"
        return None

    def render(self) -> bytes:
        if not self.toks:
            return self.data
        out = bytearray(self.data[:self.toks[0][0]])
        pos = []
        for i, (s, e, _) in enumerate(self.toks):
            if i > 0 and i not in self.removed:
                out += self.data[self.toks[i - 1][1]:s]
            pos.append(len(out))
            out += self.text(i)
        out += self.data[self.toks[-1][1]:]
        self.out_pos = pos
        return bytes(out)

    def give_up(self) -> int:
        n = len(self.removed)
        self.removed.clear()
        self.use_lambda = False
        self.gave_up = True
        self.restored += n
        return n

    def restore_window(self, lo: int, hi: int) -> int:
        """Put back the removed spaces before tokens lo..hi. If there are none, the cause lies
        further away: put back the nearest ones before lo (twice as many each time) and a few after."""
        hit = [i for i in range(max(1, lo), min(len(self.toks) - 1, hi) + 1) if i in self.removed]
        if not hit:
            self.widen += 1
            want = 2 ** min(self.widen, 12)
            before = sorted((i for i in self.removed if i < lo), reverse=True)[:want]
            after = sorted(i for i in self.removed if i > hi)[:max(1, want // 4)]
            hit = before + after
        for i in hit:
            self.removed.discard(i)
        self.restored += len(hit)
        return len(hit)

    def token_at_output_byte(self, b: int) -> int:
        return bisect.bisect_left(self.out_pos, b)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("out")
    ap.add_argument("--lean", required=True)
    ap.add_argument("--packages", required=True)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--work")
    ap.add_argument("--lambda", dest="lam", action="store_true", help="write the keyword `fun` as `λ`")
    ap.add_argument("--max-rounds", type=int, default=40)
    ap.add_argument("--max-file-rounds", type=int, default=25, help="after this many failed rounds a file is left as it was")
    a = ap.parse_args()
    work = a.work or tempfile.mkdtemp(prefix="squeeze_")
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
    modes = ["tokens", "hashes"] + (["lambda"] if a.lam else [])
    orig = run_harness(a.lean, a.packages, [os.path.join(src, r) for r in rels], work, a.jobs, modes, "orig")
    bad = [r for r in rels if orig[os.path.join(src, r)]["errs"]]
    if bad:
        print("the INPUT has parse errors in the harness for:", bad[:5])
        return 2
    state = {}
    for r in rels:
        with open(os.path.join(src, r), "rb") as fh:
            state[r] = FileState(fh.read(), orig[os.path.join(src, r)], a.lam)
    gaps = sum(len(s.removed) + sum(s.kept_reason.values()) for s in state.values())
    first = sum(len(s.removed) for s in state.values())
    kept = collections.Counter()
    for s in state.values():
        kept.update(s.kept_reason)
    print("tokens: {} | gaps with whitespace: {} | removed at first: {} | kept: {}".format(
        sum(len(s.toks) for s in state.values()), gaps, first, dict(kept)), flush=True)

    stage = os.path.join(work, "stage")
    todo = list(rels)
    for rnd in range(1, a.max_rounds + 1):
        for r in todo:
            q = os.path.join(stage, r)
            os.makedirs(os.path.dirname(q), exist_ok=True)
            with open(q, "wb") as fh:
                fh.write(state[r].render())
        res = run_harness(a.lean, a.packages, [os.path.join(stage, r) for r in todo], work, a.jobs, ["hashes"], "r{}".format(rnd))
        still, put_back = [], 0
        for r in todo:
            o = orig[os.path.join(src, r)]
            n = res[os.path.join(stage, r)]
            if o["cmds"] == n["cmds"] and n["errs"] == 0:
                continue
            still.append(r)
            st = state[r]
            st.attempts += 1
            if st.attempts > a.max_file_rounds:
                put_back += st.give_up()
                continue
            if n["errpos"]:
                # a parse error: the space that mattered is just before the token Lean stopped at
                for b in n["errpos"]:
                    g = st.token_at_output_byte(b)
                    put_back += st.restore_window(g - 3, g + 1)
                continue
            # no error, but a different tree: go by the first token whose place in the tree changed
            targets = []
            if len(o["cmds"]) == len(n["cmds"]):
                for c in st.cmd_ids:
                    if o["cmds"][c] != n["cmds"][c]:
                        ho, hn = o["hashes"].get(c, []), n["hashes"].get(c, [])
                        k = next((j for j, (x, y) in enumerate(zip(ho, hn)) if x != y), min(len(ho), len(hn)))
                        targets.append(st.cmd_first[c] + k)
            if not targets:
                fo = [h for c in st.cmd_ids for h in o["hashes"].get(c, [])]
                fn = [h for c in sorted(n["hashes"]) for h in n["hashes"][c]]
                targets.append(next((j for j, (x, y) in enumerate(zip(fo, fn)) if x != y), min(len(fo), len(fn))))
            for g in targets:
                put_back += st.restore_window(g - 2, g + 3)
        print("round {}: files checked {} | not yet identical {} | spaces put back {}".format(
            rnd, len(todo), len(still), put_back), flush=True)
        todo = still
        if not todo:
            break
    else:
        print("round limit reached; leaving {} files as they were".format(len(todo)))
        for r in todo:
            state[r].give_up()

    out = os.path.abspath(a.out)
    saved = lam = 0
    for d, _, fs in os.walk(src):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(d, f), src)
            q = os.path.join(out, rel)
            os.makedirs(os.path.dirname(q), exist_ok=True)
            if rel in state:
                st = state[rel]
                text = st.render()
                saved += len(st.data.decode("utf-8")) - len(text.decode("utf-8"))
                lam += sum(1 for t in st.toks if "F" in t[2]) if st.use_lambda else 0
                with open(q, "wb") as fh:
                    fh.write(text)
            else:
                with open(os.path.join(src, rel), "rb") as fh, open(q, "wb") as gh:
                    gh.write(fh.read())
    removed = sum(len(s.removed) for s in state.values())
    restored = sum(s.restored for s in state.values())
    with open(os.path.join(work, "squeeze.json"), "w", encoding="utf-8") as fh:
        json.dump({"gaps": gaps, "removed": removed, "put_back": restored, "kept": dict(kept), "fun_to_lambda": lam,
                   "characters_saved": saved, "files_left_alone": [r for r in rels if state[r].gave_up]}, fh, indent=1)
    print("spaces removed: {} of {} | put back by the parse check: {} | fun written as λ: {} | characters saved: {} | "
          "files left alone: {}".format(removed, gaps, restored, lam, saved, sum(1 for r in rels if state[r].gave_up)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
