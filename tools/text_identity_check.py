#!/usr/bin/env python3
"""Character-level check that a re-laid-out tree is the original text and nothing else.

    text_identity_check.py ORIGINAL_SRC NEW_SRC [--also-drop CHARS]

Independent of Lean and of the parse checker. For every .lean file under Lib/ and New/ (and
Main.lean), comments are blanked with the challenge counter's lexer, then all whitespace and the
three characters the tools may add (`;`, `(`, `)`) are dropped from both texts. What is left must
be identical character for character, except that where the original has `fun` the new text may
have `λ`, and the new text may have `:_` (the hole type of a binder written `(a : _)`) where the
original has nothing. Prints what it found and exits 0 only if every file passes and the two trees hold the
same files.

This does not show that the added separators and brackets are harmless (parse_check.py and the
build do that); it shows that no other character was added, removed or changed.
"""
from __future__ import annotations

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import leaderboard_count as lc  # noqa: E402

DROP = re.compile(r"[\s;()]")


def essence(path: str) -> str:
    with open(path, "rb") as fh:
        return DROP.sub("", lc.strip_comments(lc.normalize(fh.read())))


holes = [0]


def same(a: str, b: str):
    """(ok, number of fun->λ, where it first differs); counts inserted `:_` in holes[0]"""
    i = j = lam = 0
    na, nb = len(a), len(b)
    while i < na and j < nb:
        if b.startswith(":_", j) and not a.startswith(":_", i):
            # `(a : _)` for a bare binder `a`: after dropping brackets, `a:_` where the original has `a`
            j += 2
            holes[0] += 1
        elif a[i] == b[j]:
            i += 1
            j += 1
        elif b[j] == "λ" and a.startswith("fun", i):
            i += 3
            j += 1
            lam += 1
        else:
            return False, lam, (i, j)
    return (i == na and j == nb), lam, (i, j)


def main(argv) -> int:
    global DROP
    if "--also-drop" in argv:
        # e.g. --also-drop '{}·' to compare across a layout that wrote `·` blocks as `{ }` blocks
        k = argv.index("--also-drop")
        extra = argv[k + 1]
        argv = argv[:k] + argv[k + 2:]
        DROP = re.compile(r"[\s;()" + re.escape(extra) + "]")
        print("also dropping:", " ".join(extra))
    if len(argv) != 2:
        print(__doc__)
        return 2
    orig, new = argv
    rels = {}
    for root, tag in ((orig, 0), (new, 1)):
        for d, _, fs in os.walk(root):
            for f in fs:
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(d, f), root)
                    if rel.split(os.sep)[0] in ("Lib", "New") or rel == "Main.lean":
                        rels.setdefault(rel, [False, False])[tag] = True
    only = [r for r, (x, y) in rels.items() if not (x and y)]
    bad, lam_total, chars_o, chars_n, added = [], 0, 0, 0, {";": 0, "(": 0, ")": 0}
    others = {"{": 0, "}": 0, "·": 0}
    for rel in sorted(r for r, (x, y) in rels.items() if x and y):
        a, b = essence(os.path.join(orig, rel)), essence(os.path.join(new, rel))
        ok, lam, where = same(a, b)
        lam_total += lam
        if not ok:
            bad.append((rel, a[max(0, where[0] - 30):where[0] + 30], b[max(0, where[1] - 30):where[1] + 30]))
        for root, acc in ((orig, -1), (new, 1)):
            with open(os.path.join(root, rel), "rb") as fh:
                t = lc.strip_comments(lc.normalize(fh.read()))
            for ch in added:
                added[ch] += acc * t.count(ch)
            for ch in "{}·":
                others[ch] += acc * t.count(ch)
            if acc < 0:
                chars_o += sum(len(l.rstrip()) for l in t.split("\n"))
            else:
                chars_n += sum(len(l.rstrip()) for l in t.split("\n"))
    print("files compared: {} | in one tree only: {}".format(len(rels) - len(only), len(only)))
    for r in only[:10]:
        print("   only in one tree:", r)
    print("files whose text differs beyond whitespace, `;`, `(`, `)` and fun/λ: {}".format(len(bad)))
    for rel, x, y in bad[:10]:
        print("   {}\n      original: ...{}...\n      new     : ...{}...".format(rel, x, y))
    print("added to the original: `;` {} | `(` {} | `)` {} | binder types `:_` {} | `fun` written `λ`: {}".format(
        added[";"], added["("], added[")"], holes[0], lam_total))
    print("net change in `{{` {} | `}}` {} | `·` {}".format(others["{"], others["}"], others["·"]))
    print("code characters: {} -> {}".format(chars_o, chars_n))
    return 0 if not bad and not only else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
