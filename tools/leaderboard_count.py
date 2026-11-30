#!/usr/bin/env python3
"""The score of an entry, as the Shortest Riemann Hypothesis Proof challenge computes it.

Adapted from scripts/count_lines.py of https://github.com/open-challenges/shortest-riemann-hypothesis-proof
(Copyright 2026 the Open Challenge List contributors, Apache License, Version 2.0), as it was on
2026-11-29: the comment lexer, the import walk and the cost of a line are the same code; the
statistics printed are extra. Reads only.

usage: leaderboard_count.py SRC [--all-files] [--top N]
  --all-files : count every .lean under SRC except Statements.lean (for folders with no Main.lean)
"""
from __future__ import annotations

import math
import os
import re
import sys

WIDTH = 100
ROOT_MODULE = "Main"
TRUSTED_MODULES = {"Statements"}
EXTERNAL_ROOTS = {
    "Init", "Std", "Lean", "Lake", "LeanChecker", "LeanExport", "LeanIR", "Leanc",
    "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "LeanSearchClient",
    "ImportGraph",
}


def _is_ident_char(c: str) -> bool:
    return c.isalnum() or c in "_'!?"


_CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
_RAW_OPEN = re.compile(r'r(#*)"')


def strip_comments(text: str) -> str:
    out = list(text)
    n, i = len(text), 0

    def blank(a: int, b: int) -> None:
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if c == "-" and nxt == "-":
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif c == "/" and nxt == "-":
            j = i + 2
            if j < n and text[j] in "-!":
                j += 1
            depth = 1
            while j < n and depth:
                if text[j] == "-" and j + 1 < n and text[j + 1] == "/":
                    depth -= 1
                    j += 2
                elif text[j] == "/" and j + 1 < n and text[j + 1] == "-":
                    depth += 1
                    j += 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
        elif c == "r" and (i == 0 or not _is_ident_char(text[i - 1])) and (m := _RAW_OPEN.match(text, i)):
            close = '"' + m.group(1)
            j = text.find(close, m.end())
            i = n if j < 0 else j + len(close)
        elif c == "'" and (i == 0 or not _is_ident_char(text[i - 1])) and (m := _CHAR_LIT.match(text, i)):
            i = m.end()
        elif c == "«":
            j = text.find("»", i + 1)
            i = n if j < 0 else j + 1
        else:
            i += 1
    return "".join(out)


def line_cost(line: str) -> int:
    width = len(line.rstrip(" \t\r"))
    return 0 if width == 0 else math.ceil(width / WIDTH)


def normalize(raw: bytes) -> str:
    return raw.decode("utf-8").removeprefix("﻿").replace("\r\n", "\n")


_HEADER_MODIFIERS = {"public", "meta"}


def parse_imports(stripped: str) -> list[str]:
    toks = re.findall(
        r"«[^»]*»(?:\.(?:«[^»]*»|[^\s.«]+))*|[^\s«]+(?:\.«[^»]*»)*",
        stripped[:200_000],
    )
    i, imports = 0, []
    if i < len(toks) and toks[i] == "module":
        i += 1
    if i < len(toks) and toks[i] == "prelude":
        i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in _HEADER_MODIFIERS:
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if j < len(toks) and toks[j] == "all":
            j += 1
        if j >= len(toks):
            break
        imports.append(toks[j].replace("«", "").replace("»", ""))
        i = j + 1
    return imports


def module_path(root: str, module: str) -> str:
    return os.path.join(root, *module.split(".")) + ".lean"


def stat_file(path: str):
    with open(path, "rb") as fh:
        text = normalize(fh.read())
    stripped = strip_comments(text)
    physical = nonblank = code = long_lines = score = chars = 0
    widths = []
    for raw_line, line in zip(text.split("\n"), stripped.split("\n")):
        physical += 1
        nonblank += 1 if raw_line.strip() else 0
        cost = line_cost(line)
        if cost:
            code += 1
            w = len(line.rstrip(" \t\r"))
            widths.append(w)
            chars += w
        long_lines += 1 if cost > 1 else 0
        score += cost
    if text.endswith("\n"):
        physical -= 1
    return dict(physical=physical, nonblank=nonblank, code=code, long=long_lines, score=score,
                chars=chars, widths=widths, stripped=stripped)


def main(argv):
    src = argv[0]
    all_files = "--all-files" in argv
    top = int(argv[argv.index("--top") + 1]) if "--top" in argv else 0
    stats = {}
    unreachable = []
    if all_files:
        for d, _, fs in os.walk(src):
            for f in fs:
                if f.endswith(".lean"):
                    p = os.path.join(d, f)
                    mod = os.path.relpath(p, src)[:-5].replace(os.sep, ".")
                    if mod in TRUSTED_MODULES:
                        continue
                    stats[mod] = stat_file(p)
    else:
        seen, todo = set(), [ROOT_MODULE]
        while todo:
            mod = todo.pop()
            if mod in seen:
                continue
            seen.add(mod)
            st = stat_file(module_path(src, mod))
            stats[mod] = st
            for imp in parse_imports(st["stripped"]):
                top_name = imp.split(".")[0]
                if imp in TRUSTED_MODULES or top_name in EXTERNAL_ROOTS:
                    continue
                if not os.path.isfile(module_path(src, imp)):
                    print("ERROR: {} imports {}, not in entry nor external".format(mod, imp))
                    continue
                todo.append(imp)
        for d, _, fs in os.walk(src):
            for f in fs:
                if f.endswith(".lean"):
                    mod = os.path.relpath(os.path.join(d, f), src)[:-5].replace(os.sep, ".")
                    if mod not in stats and mod not in TRUSTED_MODULES:
                        unreachable.append(mod)
    tot = {k: sum(s[k] for s in stats.values()) for k in ("physical", "nonblank", "code", "long", "score", "chars")}
    widths = [w for s in stats.values() for w in s["widths"]]
    widths.sort()
    print("SRC:", src)
    print("  files counted: {} | unreachable from Main (ignored): {}".format(len(stats), len(unreachable)))
    print("  SCORE: {}  (code lines {}, of them >100 chars: {}; non-blank with comments {}; physical {})".format(
        tot["score"], tot["code"], tot["long"], tot["nonblank"], tot["physical"]))
    if widths:
        print("  code chars: {} | floor chars/100 = {} | mean width {:.1f} | median {} | p90 {} | p99 {} | max {}".format(
            tot["chars"], math.ceil(tot["chars"] / 100), tot["chars"] / len(widths), widths[len(widths) // 2],
            widths[int(len(widths) * 0.9)], widths[int(len(widths) * 0.99)], widths[-1]))
        buckets = [(0, 100), (100, 200), (200, 500), (500, 1000), (1000, 5000), (5000, 10 ** 9)]
        parts = []
        for lo, hi in buckets:
            sel = [w for w in widths if lo < w <= hi]
            parts.append("({},{}]: {} lines, cost {}".format(lo, hi if hi < 10 ** 9 else "inf", len(sel),
                                                              sum(math.ceil(w / 100) for w in sel)))
        print("  width buckets: " + " | ".join(parts))
    if top:
        for mod, s in sorted(stats.items(), key=lambda kv: -kv[1]["score"])[:top]:
            print("    {:7d}  {} (code lines {}, physical {})".format(s["score"], mod, s["code"], s["physical"]))
    if unreachable[:5]:
        print("  first unreachable:", unreachable[:5])


if __name__ == "__main__":
    main(sys.argv[1:])
