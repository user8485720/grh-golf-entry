#!/usr/bin/env python3
"""The text-level checks the challenge's CI makes before it builds an entry, on a local folder.

    ci_text_checks.py SRC [--strip-to DIR] [--lists-to DIR]

A port of what scripts/verify.py does up to the build (count, lists, flags), written against
leaderboard_count.py, whose lexer is the challenge's own, function for function:

  * walks the files that Main reaches, with the counter's refusals (a link, a file outside the
    folder, an import that is neither in the entry nor external, a module named after an external
    package);
  * blanks the comments and reports the score;
  * reports which lines the blanking touched, so that "the text that is built" can be compared with
    the text you built yourself;
  * scans the blanked text with the patterns of scripts/flags.py. A flag does not reject an entry,
    but it stops a record from being merged automatically;
  * prints the trusted modules the entry imports (the judge's base environment).

--strip-to writes the comment-blanked files (exactly what CI builds); --lists-to writes
modules.txt and imports.txt as the verifier does.
"""
from __future__ import annotations

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import leaderboard_count as lc  # noqa: E402

# the patterns of scripts/flags.py of the challenge (Copyright 2026 the Open Challenge List
# contributors, Apache License, Version 2.0), as data: (pattern, what it is)
PATTERNS = [
    (r"\b(?:run_cmd|run_tac|run_elab|run_meta)\b|#eval\b|#exec\b", "code run while elaborating"),
    (r"\b(?:initialize|builtin_initialize)\b", "initialization code"),
    (r"\b(?:macro|macro_rules|elab|elab_rules|command_elab|term_elab|tactic_elab)\b", "a macro or elaborator"),
    (r"\b(?:runParserCategory|parseCommand|processCommands|elabCommand\w*|elabTerm\w*|evalConst\w*|evalExpr\w*|Frontend)\b",
     "parsing or elaborating text"),
    (r"\b(?:addDecl|addAndCompile|addDeclCore|thmDecl|defnDecl|mkAuxTheorem|mkAuxDefinition)\b", "declarations built by hand"),
    (r"\bIO\.(?:FS|Process|getEnv|readFile|appendFile|currentDir)\b|\binclude_str\b|\breadBinFile\b|\bSystem\.FilePath\b",
     "files, processes or the environment"),
    (r"\bunsafe\b|\bimplemented_by\b|@\[\s*extern\b|\bofReduceBool\b|\bnative_decide\b|\bskipKernelTC\b",
     "unsafe code or a trusted shortcut"),
]
LONG_STRING = 200
LONG_NUMBER = 60
_STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
_NUMBER = re.compile(r"(?<![\w.])\d{%d,}" % LONG_NUMBER)


def walk(src: str):
    """module -> (raw text, blanked text), the trusted imports, and the counter's refusals."""
    errors, trusted, out = [], set(), {}
    if not os.path.isfile(lc.module_path(src, lc.ROOT_MODULE)):
        return out, trusted, ["there is no Main.lean in this folder"]
    seen, todo = set(), [lc.ROOT_MODULE]
    real_root = os.path.realpath(src) + os.sep
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = lc.module_path(src, mod)
        if os.path.islink(path) or not os.path.realpath(path).startswith(real_root):
            errors.append("{}: a link, or outside the source folder".format(mod))
            continue
        with open(path, "rb") as fh:
            raw = fh.read()
        try:
            text = lc.normalize(raw)
        except UnicodeDecodeError as e:
            errors.append("{}: not UTF-8 ({})".format(mod, e))
            continue
        stripped = lc.strip_comments(text)
        out[mod] = (text, stripped)
        for imp in lc.parse_imports(stripped):
            top = imp.split(".")[0]
            if imp in lc.TRUSTED_MODULES or top in lc.EXTERNAL_ROOTS:
                trusted.add(imp)
                continue
            if not os.path.isfile(lc.module_path(src, imp)):
                errors.append("{} imports {}, which is neither in the entry nor in Mathlib or Lean".format(mod, imp))
                continue
            todo.append(imp)
    for mod in out:
        if mod.split(".")[0] in lc.EXTERNAL_ROOTS | lc.TRUSTED_MODULES:
            errors.append("an entry may not ship a module named {}".format(mod))
    return out, trusted, errors


def scan_flags(stripped: dict) -> list:
    found = []
    for mod in sorted(stripped):
        text = stripped[mod]
        lines = text.split("\n")
        hits = []
        for pat, what in PATTERNS:
            hits += [(m.start(), what) for m in re.finditer(pat, text)]
        hits += [(m.start(), "a string literal of {} characters".format(len(m.group()) - 2))
                 for m in _STRING.finditer(text) if len(m.group()) - 2 > LONG_STRING]
        hits += [(m.start(), "a numeral of {} digits".format(len(m.group()))) for m in _NUMBER.finditer(text)]
        for pos, what in sorted(hits):
            line = text.count("\n", 0, pos) + 1
            col = pos - (text.rfind("\n", 0, pos) + 1)
            found.append("{} at {}:{}:{}: {}".format(what, mod, line, col, text[pos:pos + 80].replace("\n", " ")))
    return found


def main(argv) -> int:
    if not argv:
        print(__doc__)
        return 2
    src = argv[0]
    strip_to = argv[argv.index("--strip-to") + 1] if "--strip-to" in argv else None
    lists_to = argv[argv.index("--lists-to") + 1] if "--lists-to" in argv else None
    files, trusted, errors = walk(src)
    score = code = long_lines = 0
    touched = []          # (module, line number, raw line) for every line the blanking changed
    for mod, (text, stripped) in files.items():
        for k, (raw_line, line) in enumerate(zip(text.split("\n"), stripped.split("\n")), 1):
            cost = lc.line_cost(line)
            score += cost
            code += 1 if cost else 0
            long_lines += 1 if cost > 1 else 0
            if raw_line != line:
                touched.append((mod, k, raw_line, line))
    partial = [t for t in touched if t[3].strip()]   # a comment that shares its line with code
    print("SRC:", src)
    print("  refusals by the counter: {}".format(len(errors)))
    for e in errors[:10]:
        print("    " + e)
    print("  score {} | files {} | lines of code {} | over 100 characters {}".format(score, len(files), code, long_lines))
    print("  lines changed by blanking comments: {} (whole-line comments: {}, comments sharing a line with code: {})".format(
        len(touched), len(touched) - len(partial), len(partial)))
    kinds = {}
    for mod, k, raw_line, _ in touched:
        key = (k, raw_line.strip()[:60])
        kinds[key] = kinds.get(key, 0) + 1
    for (k, head), n in sorted(kinds.items(), key=lambda kv: -kv[1])[:5]:
        print("    {:5d} x line {}: {}".format(n, k, head))
    flags = scan_flags({m: s for m, (_, s) in files.items()})
    print("  flags (a maintainer looks before a record is merged): {}".format(len(flags)))
    for f in flags[:30]:
        print("    " + f)
    print("  trusted modules imported (the judge's base): {}".format(sorted(trusted)))
    if strip_to:
        for mod, (_, stripped) in files.items():
            path = lc.module_path(strip_to, mod)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(stripped)
        print("  wrote the comment-blanked files to", strip_to)
    if lists_to:
        os.makedirs(lists_to, exist_ok=True)
        for name, items in (("modules.txt", files), ("imports.txt", trusted)):
            with open(os.path.join(lists_to, name), "w", encoding="utf-8") as fh:
                fh.write("".join("{}\n".format(m) for m in sorted(items)))
        print("  wrote modules.txt and imports.txt to", lists_to)
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
