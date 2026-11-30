#!/usr/bin/env python3
"""Whitespace-only packer for the leaderboard metric (a line costs ceil(width/100)).

The leaderboard charges one line per 100 characters, so the score of a file is close to
(code characters)/100 plus about half a line of waste per physical line. This tool removes
physical line breaks WITHOUT changing a single token: it only turns "newline (+indent)" into
one space, and only where Lean's layout rules cannot notice.

What Lean's parser is sensitive to (Lean 4.35, src/lean/Lean/Parser/Module.lean):
`topLevelCommandParserFn = (withPosition commandParser).fn`. Every top-level command records the
column of its FIRST token, and function-application arguments, tactic blocks and similar must sit
at a larger column on later lines. So:

  * a command that lies entirely on one physical line can start at any column: everything in it
    is to the right of its first token. Such commands are appended to the previous line.
  * a command that spans several lines must keep its first token where it is. That includes its
    PREFIXES: in `variable (x) in` / `omit [..] in` / `attribute [..] in` / `@[simp]` followed by
    a multi-line declaration, the prefix is the command's first token and must stay at column 0.
    (An earlier version of this tool moved such prefix lines; a build caught it.)
  * a command starting with `open` or `set_option` is never appended: both can also begin a term
    or a tactic, so a previous command ending in a calc block could try to swallow them.

A "command" here is a group of physical lines: it starts at a column-0 line whose first token is
a command keyword, provided no bracket is open and the previous line does not end in a token
that needs a continuation (`by`, `:=`, `,`, an operator, ...). A group whose last token is `in`,
or that is only attributes/modifiers, is a prefix and is merged with the group that follows.

--join-imports puts a file's `import` lines on one line. --header TEXT adds one comment line
(free under the leaderboard count) at the top of every packed file, for a modification notice.

usage: pack_commands.py IN_SRC OUT_SRC [--join-imports] [--header TEXT]
"""
from __future__ import annotations

import os
import re
import sys

COMMAND_START = {
    "lemma", "theorem", "def", "abbrev", "instance", "structure", "class", "inductive", "example",
    "variable", "universe", "open", "namespace", "section", "end", "noncomputable", "private",
    "protected", "attribute", "omit", "include", "set_option", "deriving", "export", "scoped",
    "local", "alias", "seal", "unseal", "grind_pattern", "to_additive_name_hint", "mutual",
    "irreducible_def", "suppress_compilation", "@[", "import",
}
# command starters that can also begin a term or a tactic: never append these to a previous line
AMBIGUOUS_START = {"open", "set_option"}
MODIFIERS = {"private", "protected", "noncomputable", "nonrec", "partial", "local", "scoped"}
# a line ending in one of these cannot be the end of a command
NEEDS_MORE = {
    "by", ":=", "=>", "↦", "do", "then", "else", "with", "from", "at", "using", "fun", "λ",
    ",", ";", ":", "·", "<;>", "<|", "|>", "$", "→", "↔", "∧", "∨", "=", "≤", "<", "≥", ">", "+",
    "-", "/", "∘", "▸", "|", "∣", "←", "×", "⊆", "∈", "≠", "≃", "≅", "⟶", "≫", "⊗", "⊕",
    "•", "^", "++", "::", "∩", "∪", "\\", "∀", "∃", "¬", "∑", "∏", "⨆", "⨅", "∫", "↑", "@", "%", "⁅",
}
FIRST_TOKEN = re.compile(r"@\[|[A-Za-z_][\w.'!?]*|\S")
OPENERS, CLOSERS = "([{⟨", ")]}⟩"


def first_token(line: str) -> str:
    m = FIRST_TOKEN.match(line)
    return m.group(0) if m else ""


def last_token(line: str) -> str:
    parts = line.split()
    return parts[-1] if parts else ""


def bracket_delta(line: str) -> int:
    """Opening minus closing brackets, ignoring string and character literals."""
    d, i, n = 0, 0, len(line)
    while i < n:
        c = line[i]
        if c == '"':
            i += 1
            while i < n and line[i] != '"':
                i += 2 if line[i] == "\\" else 1
        elif c == "'" and i + 2 < n and line[i + 2] == "'" and (i == 0 or not (line[i - 1].isalnum() or line[i - 1] in "_'")):
            i += 2
        elif c in OPENERS:
            d += 1
        elif c in CLOSERS:
            d -= 1
        i += 1
    return d


def is_command_start(line: str) -> bool:
    if not line or line[0] in " \t":
        return False
    return first_token(line) in COMMAND_START


def needs_more(line: str) -> bool:
    t = last_token(line)
    if t in NEEDS_MORE:
        return True
    return bool(t) and t[-1] in ",;:([{⟨"


def modifiers_only(text: str) -> bool:
    """True when `text` is nothing but `@[...]` blocks and modifier keywords."""
    s, i, n = text.strip(), 0, len(text.strip())
    if not s:
        return False
    while i < n:
        if s[i].isspace():
            i += 1
        elif s.startswith("@[", i):
            depth, j = 0, i + 1
            while j < n:
                if s[j] == "[":
                    depth += 1
                elif s[j] == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            if j >= n:
                return False
            i = j + 1
        else:
            m = re.match(r"[A-Za-z_]+", s[i:])
            if not (m and m.group(0) in MODIFIERS):
                return False
            i += len(m.group(0))
    return True


def group_commands(lines: list[str]) -> list[tuple[int, int]]:
    """[(first_line, last_line)] per command, prefixes merged into the command they introduce."""
    raw: list[tuple[int, int]] = []
    start, depth = 0, 0
    for i, line in enumerate(lines):
        if i > 0 and depth <= 0 and is_command_start(line) and not needs_more(lines[i - 1]):
            raw.append((start, i - 1))
            start = i
            depth = 0
        depth += bracket_delta(line)
    if lines:
        raw.append((start, len(lines) - 1))
    merged: list[tuple[int, int]] = []
    k = 0
    while k < len(raw):
        a, b = raw[k]
        while k + 1 < len(raw) and (last_token(lines[b]) == "in" or modifiers_only(" ".join(lines[a:b + 1]))):
            k += 1
            b = raw[k][1]
        merged.append((a, b))
        k += 1
    return merged


def raw_starts(lines: list[str], a: int, b: int) -> bool:
    """True when every line of the group a..b is itself a column-0 command-start line, i.e. the
    group is a chain of one-line prefixes ending in a one-line command."""
    return all(is_command_start(lines[i]) for i in range(a, b + 1))


JOIN_IMPORTS = False
# The two aggressive options below are NOT safe by construction; use them only together with
# parse_check.py --normalised and fall back per file where the check fails.
APPEND_AMBIGUOUS = False   # also append commands that start with `open` / `set_option`
APPEND_TO_IMPORTS = False  # also append the first command to the import line


def boundaries_to_join(lines: list[str]) -> set[int]:
    """Indices i such that the break between line i and line i+1 is removed."""
    join: set[int] = set()
    for a, b in group_commands(lines):
        tok = first_token(lines[a])
        if tok == "import":
            if JOIN_IMPORTS and a == b and a > 0 and first_token(lines[a - 1]) == "import":
                join.add(a - 1)
            continue
        one_line = a == b
        if not one_line and raw_starts(lines, a, b) and not any(first_token(lines[i]) == "import" for i in range(a, b + 1)):
            # one-line prefixes + a one-line command: fuse them (the command still starts at its
            # first token, and everything else moves to the right of it on the same line)
            join.update(range(a, b))
            one_line = True
        if not one_line or a == 0:
            continue
        if tok in AMBIGUOUS_START and not APPEND_AMBIGUOUS:
            continue
        prev = lines[a - 1]
        if first_token(prev) == "import" and is_command_start(prev) and not APPEND_TO_IMPORTS:
            continue  # keep the import header on its own line
        if prev.rstrip().endswith(";"):
            continue
        join.add(a - 1)
    return join


def pack_text(text: str) -> tuple[str, int, int]:
    lines = [ln for ln in text.split("\n") if ln.strip()]
    join = boundaries_to_join(lines)
    out: list[str] = []
    for i, ln in enumerate(lines):
        if i > 0 and (i - 1) in join:
            out[-1] = out[-1].rstrip() + " " + ln.lstrip()
        else:
            out.append(ln.rstrip())
    return "\n".join(out) + "\n", len(lines), len(out)


def main(argv: list[str]) -> int:
    global JOIN_IMPORTS, APPEND_AMBIGUOUS, APPEND_TO_IMPORTS
    src, dst = argv[0], argv[1]
    JOIN_IMPORTS = "--join-imports" in argv
    APPEND_AMBIGUOUS = "--append-ambiguous" in argv
    APPEND_TO_IMPORTS = "--append-to-imports" in argv
    header = argv[argv.index("--header") + 1] if "--header" in argv else None
    tot_in = tot_out = nfiles = 0
    for d, _, fs in os.walk(src):
        for f in sorted(fs):
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            rel = os.path.relpath(p, src)
            with open(p, encoding="utf-8") as fh:
                text = fh.read()
            packable = rel.split(os.sep)[0] in ("Lib", "New")
            if packable:
                if text.startswith("-- Modified from"):
                    text = text.split("\n", 1)[1]  # our own notice line from an earlier pass
                if "--" in text or "/-" in text:
                    raise SystemExit("comment found in {}: packer expects comment-free input".format(rel))
                new, a, b = pack_text(text)
                tot_in += a
                tot_out += b
                nfiles += 1
                if header:
                    new = header.rstrip("\n") + "\n" + new
            else:
                new = text
            q = os.path.join(dst, rel)
            os.makedirs(os.path.dirname(q), exist_ok=True)
            with open(q, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(new)
    print("packed {} files: {} physical lines -> {}".format(nfiles, tot_in, tot_out))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
