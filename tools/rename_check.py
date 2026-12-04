#!/usr/bin/env python3
"""Check that a renamed tree differs from the tree it came from in names only.

usage: rename_check.py OLD_SRC NEW_SRC REPORT.json

REPORT is rename_consts.py's report: `names` maps each renamed or aliased constant to its new
name, `aliases` lists the aliased ones. Both trees are read with the challenge counter's lexer
(comments blanked) and cut into identifier tokens and everything else. The non-identifier text,
whitespace included, must be the same, and the identifier tokens must pair up one to one. Where a
token differs:
  * each differing dotted component of the new token must be a new name whose constant's own last
    component is the old component (a renamed constant, or a namespace named after one); or
  * the whole new token is an alias's name and the old token is that aliased constant's name or a
    dotted suffix of it.
The root module may also begin with the `alias <new>:=<constant>` lines, one per alias. Prints
what it found and exits 0 only if every file passes.
"""
from __future__ import annotations

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import leaderboard_count as lc  # noqa: E402
from rename_consts import COMP, REST, name_components  # noqa: E402

# names, including one written right after a `.` (field notation on an expression, `(e).foo`)
IDENT = re.compile(r"(?<![%s])%s(?:\.%s)*" % (REST, COMP, COMP))
WORD = re.compile(COMP)

ROOT_MODULE = os.path.join("Lib", "General", "LinearAlgebra", "Base.lean")


def tokens(text: str):
    out, pos = [], 0
    for m in IDENT.finditer(text):
        out.append(("x", text[pos:m.start()]))
        out.append(("i", m.group(0)))
        pos = m.end()
    out.append(("x", text[pos:]))
    return out


def make_checks(last_of_code, alias_of_code):
    def alias_ok(vo, vn):
        """`NS.foo` -> `ă`, also with field notation after it: `NS.foo.trans` -> `ă.trans`."""
        co, cn = name_components(vo.lstrip("@")), name_components(vn.lstrip("@"))
        if not cn or cn[0] not in alias_of_code:
            return False
        cf = name_components(alias_of_code[cn[0]])
        for k in range(1, len(co) + 1):
            if co[k:] == cn[1:] and k <= len(cf) and cf[-k:] == co[:k]:
                return True
        return False

    def word_ok(x, y):
        return x == y or x in last_of_code.get(y, ())

    def words_ok(vo, vn):
        wo, wn = WORD.split(vo), WORD.split(vn)
        so, sn = WORD.findall(vo), WORD.findall(vn)
        if wo != wn or len(so) != len(sn):
            return False
        return all(word_ok(x, y) for x, y in zip(so, sn))
    return alias_ok, words_ok


def main(argv) -> int:
    old_root, new_root, report = argv
    with open(report, encoding="utf-8") as fh:
        r = json.load(fh)
    names = r["names"]
    aliases = set(r.get("aliases", []))
    last_of_code = {}
    for c, n in names.items():
        last_of_code.setdefault(n, set()).add(name_components(c)[-1])
    alias_of_code = {n: c for c, n in names.items() if c in aliases}
    alias_ok, words_ok = make_checks(last_of_code, alias_of_code)
    bad, files, changed_tokens = [], 0, 0
    for d, _, fs in os.walk(old_root):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(d, f), old_root)
            with open(os.path.join(old_root, rel), "rb") as fh:
                old = lc.strip_comments(lc.normalize(fh.read()))
            with open(os.path.join(new_root, rel), "rb") as fh:
                new = lc.strip_comments(lc.normalize(fh.read()))
            files += 1
            if rel == ROOT_MODULE:
                # take the alias block out: `alias X:=Y ` right after the imports
                lines = new.split("\n")
                for i, line in enumerate(lines):
                    if line.startswith("import "):
                        mt = re.match(r"((?:import \S+ ?)+)", line)
                        rest = line[mt.end():]
                        blk = re.match(r"((?:alias \S+:=\S+ )+)", rest)
                        if blk:
                            for a in re.findall(r"alias (\S+):=(\S+) ", blk.group(1)):
                                if alias_of_code.get(a[0]) != a[1]:
                                    bad.append((rel, "alias line not in the report: alias %s:=%s" % a))
                            lines[i] = line[:mt.end()] + rest[blk.end():]
                            if not lines[i][mt.end() - 1:mt.end()].isspace() and mt.end() < len(lines[i]):
                                lines[i] = line[:mt.end()].rstrip() + " " + rest[blk.end():]
                        break
                new = "\n".join(lines)
            to, tn = tokens(old), tokens(new)
            if len(to) != len(tn):
                bad.append((rel, "token counts differ: %d vs %d" % (len(to), len(tn))))
                continue
            for (ko, vo), (kn, vn) in zip(to, tn):
                if vo == vn:
                    continue
                if ko == "x":
                    if rel == ROOT_MODULE and vo.replace(" ", "") == vn.replace(" ", ""):
                        continue
                    # a name right after a token that ends in a letter-like character (`''Ô`, `⬝ᵥv`,
                    # `∘ₗf`) is not cut out above: compare such stretches word by word
                    if words_ok(vo, vn):
                        changed_tokens += 1
                        continue
                    bad.append((rel, "text between names differs: %r vs %r" % (vo[:60], vn[:60])))
                    break
                changed_tokens += 1
                if alias_ok(vo, vn):
                    continue
                co, cn = vo.split("."), vn.split(".")
                if len(co) != len(cn):
                    bad.append((rel, "renamed token has other components: %r vs %r" % (vo, vn)))
                    break
                ok = True
                for x, y in zip(co, cn):
                    if x != y and x not in last_of_code.get(y, ()):
                        ok = False
                if not ok:
                    bad.append((rel, "renamed token does not match the names: %r vs %r" % (vo, vn)))
                    break
    print("files compared: %d | identifier tokens changed: %d | files with a problem: %d" % (files, changed_tokens, len(bad)))
    for rel, why in bad[:15]:
        print("   %s: %s" % (rel, why))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
