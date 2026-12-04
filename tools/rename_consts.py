#!/usr/bin/env python3
"""Give constants short names everywhere Lean says they are referenced.

usage: rename_consts.py --build BUILD --src SRC --out OUT --kinds KINDS.tsv --codes CODES.txt
                        [--parents --ns NS.tsv --ns-list LIST] [--aliases EXTKINDS.tsv]
                        [--exclude FILE] [--report FILE]

BUILD holds `lib/` (the .ilean files of a build) and `src/` (the text that was built); SRC is the
same tree with its comments (positions must agree). KINDS is ConstKinds.lean's output for the
build. CODES is a string of identifier characters that occur in no Lean source of the entry,
Mathlib or Lean, so that a name starting with one of them cannot clash with any other name.

What is renamed (only the last component of a name changes, so namespaces and dot notation work
as before):
  * the entry's own definitions and theorems (not fields, instances, recursors, matchers, the
    five theorems of Main.lean, nor declarations whose attributes make names from theirs);
  * with --parents, also constants that other declared constants are named under (`Foo` when
    `Foo.bar` exists: structures, classes and definitions with lemmas of their own). Then the
    namespace in `namespace`/`end`/`open`/`export` commands follows (NS.tsv, from NsCmds.lean on
    the files listed in LIST), and a parent projection `toFoo` becomes `to` + Foo's new name;
  * with --aliases, Mathlib and Lean theorems used often enough that an alias pays for itself: an
    `alias NS.<new> := NS.<old>` is added to the root module and the references use the alias.

Where: every reference the .ilean files record, definition sites included. Each reference's
dotted components are matched with the constant's name from the right, and each component whose
prefix constant is renamed gets the new name (so `foo.eq_1` follows `foo`). A constant is left
alone if a reference does not end in its last component, if an identifier token that no reference
covers is spelled like that component (a reference Lean did not record, or a local of that name),
or if two edits would overlap. The output still has to be built: the build is the check.
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import re
import sys

MAIN_THEOREMS = {"riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re",
                 "LFunction_eq_zero_re", "LFunction_eq_zero_re_of_isPrimitive"}
# Instances may be renamed (Lean finds them by type and priority, not by name); an anonymous one is
# left alone anyway, since its definition site is not its name. Fields are not renamed: their names
# also appear in structure instances, which Lean does not record as references.
SKIP_FLAGS = {"proj", "auxrec", "noconf", "matcher", "rec"}
# attributes that make new constants named after the declaration they are on: `simps` (foo_apply),
# `to_additive` (add_foo, possibly in another namespace), `reassoc` (foo_assoc), `mk_iff` (Foo_iff),
# `elementwise`, and `ext` on a lemma (foo_iff). On a structure, `ext` makes Foo.ext and Foo.ext_iff,
# which follow a renamed Foo by themselves.
GEN_ATTRS = re.compile(r"\b(simps!?|to_additive|reassoc|mk_iff|elementwise|ext)\b")
TRANSLATING_ATTRS = re.compile(r"\b(to_additive|to_dual)\b")
ROOT_MODULE = "Lib.General.LinearAlgebra.Base"

LETTER = "A-Za-z_À-ÖØ-öø-ſα-κμ-ωΑ-ΟΡΤ-Ωϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f"
REST = LETTER + "0-9'!?₀-ₜᵢ-ᵪⱼ"
COMP = r"(?:[%s][%s]*|«[^»\n]*»)" % (LETTER, REST)
IDENT = re.compile(r"(?<![%s.])%s(?:\.%s)*" % (REST, COMP, COMP))


def utf16_to_cp(line: str, col16: int) -> int:
    n = 0
    for i, ch in enumerate(line):
        if n >= col16:
            return i if n == col16 else -1
        n += 2 if ord(ch) > 0xFFFF else 1
    return len(line) if n == col16 else -1


def split_components(line: str, a: int, b: int):
    """Dotted components of line[a:b] as (start, end, text), absolute; a leading `@` or `.` is skipped."""
    i = a
    if i < b and line[i] == "@":
        i += 1
    if i < b and line[i] == ".":
        i += 1
    comps, start = [], i
    while i < b:
        ch = line[i]
        if ch == "«":
            j = line.find("»", i + 1)
            if j < 0 or j >= b:
                return None
            i = j + 1
            continue
        if ch == ".":
            comps.append((start, i, line[start:i]))
            start = i + 1
        i += 1
    comps.append((start, b, line[start:b]))
    return comps


def name_components(n: str):
    out, cur, i = [], "", 0
    while i < len(n):
        ch = n[i]
        if ch == "«":
            j = n.find("»", i + 1)
            cur += n[i:j + 1]
            i = j + 1
            continue
        if ch == ".":
            out.append(cur)
            cur = ""
        else:
            cur += ch
        i += 1
    out.append(cur)
    return out


def namespace_of(n: str) -> str:
    c = name_components(n)
    return ".".join(c[:-1])


class Text:
    """A file's lines, with byte offset -> (line, code point) conversion."""

    def __init__(self, text: str):
        self.lines = text.split("\n")
        self.starts = []
        pos = 0
        for line in self.lines:
            self.starts.append(pos)
            pos += len(line.encode("utf-8")) + 1

    def at(self, byte: int):
        import bisect
        l = bisect.bisect_right(self.starts, byte) - 1
        raw = self.lines[l].encode("utf-8")[: byte - self.starts[l]]
        return l, len(raw.decode("utf-8"))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", required=True)
    ap.add_argument("--src", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--kinds", required=True)
    ap.add_argument("--codes", required=True)
    ap.add_argument("--parents", action="store_true")
    ap.add_argument("--ns")
    ap.add_argument("--ns-list")
    ap.add_argument("--aliases")
    ap.add_argument("--exclude")
    ap.add_argument("--report")
    ap.add_argument("--codes-from", help="an earlier --report: constants it renamed keep their names")
    a = ap.parse_args()

    il = {}
    for d, _, fs in os.walk(os.path.join(a.build, "lib")):
        for f in fs:
            if f.endswith(".ilean"):
                with open(os.path.join(d, f), encoding="utf-8") as fh:
                    j = json.load(fh)
                il[j["module"]] = j
    entry_mods = set(il) - {"Statements"}
    src, texts = {}, {}
    for m in il:
        with open(os.path.join(a.src, *m.split(".")) + ".lean", encoding="utf-8") as fh:
            t = fh.read()
        texts[m] = Text(t)
        src[m] = texts[m].lines
        with open(os.path.join(a.build, "src", *m.split(".")) + ".lean", encoding="utf-8") as fh:
            built = fh.read().split("\n")
        assert len(built) == len(src[m]) and all(len(x) == len(y) for x, y in zip(built, src[m])), "positions differ in " + m

    kinds = {}
    with open(a.kinds, encoding="utf-8") as fh:
        for line in fh:
            f = line.rstrip("\n").split("\t")
            kinds[f[0]] = (f[1], f[2], set(x for x in f[3].split(",") if x) if len(f) > 3 else set())
    with open(a.codes, encoding="utf-8") as fh:
        first_chars = fh.read().strip()
    user_excluded = set()
    if a.exclude and os.path.exists(a.exclude):
        with open(a.exclude, encoding="utf-8") as fh:
            user_excluded = {l.strip() for l in fh if l.strip() and not l.startswith("#")}

    # ---- reference sites -------------------------------------------------------------------
    sites = collections.defaultdict(list)          # const -> [(module, line, a, b, is_def, prev_char)]
    covered = collections.defaultdict(list)        # (module, line) -> [(a, b)]
    defsite = {}
    for m, j in il.items():
        L = src[m]
        for k, v in j["references"].items():
            kk = json.loads(k)
            rngs = [(r, False) for r in (v.get("usages") or [])]
            if v.get("definition"):
                rngs.append((v["definition"], True))
            for r, is_def in rngs:
                l0, c0, l1, c1 = r[:4]
                if l0 != l1:
                    continue
                x, y = utf16_to_cp(L[l0], c0), utf16_to_cp(L[l1], c1)
                if x < 0 or y < 0:
                    continue
                covered[(m, l0)].append((x, y))
                if "c" in kk:
                    cn = kk["c"]["n"]
                    sites[cn].append((m, l0, x, y, is_def, L[l0][x - 1:x] if x else ""))
                    if is_def and kk["c"]["m"] in entry_mods:
                        defsite[cn] = (m, l0)
    entry_consts = {c for c, k in kinds.items() if k[0] in entry_mods}
    declared = set(defsite) & entry_consts

    # ---- namespace commands ----------------------------------------------------------------
    ns_recs = []                                   # (module, line, a, b, kind, namespaces)
    if a.ns:
        with open(a.ns_list, encoding="utf-8") as fh:
            files = [l.strip() for l in fh if l.strip()]
        modof = {}
        for i, p in enumerate(files):
            rel = os.path.relpath(p, a.src)
            modof[str(i)] = rel[:-5].replace(os.sep, ".")
        with open(a.ns, encoding="utf-8") as fh:
            for line in fh:
                f = line.rstrip("\n").split("\t")
                if f[0] not in ("NS", "END", "OPEN", "ONAME"):
                    continue
                m = modof[f[1]]
                if m not in texts:
                    continue
                l0, x = texts[m].at(int(f[2]))
                l1, y = texts[m].at(int(f[3]))
                if l0 != l1:
                    continue
                ns_recs.append((m, l0, x, y, f[0], f[4:]))
                covered[(m, l0)].append((x, y))

    # ---- what may be renamed ---------------------------------------------------------------
    reasons = collections.Counter()
    why = {}
    cand = set()

    def drop(c, reason):
        if c in cand:
            cand.discard(c)
            reasons[reason] += 1
            why[c] = reason

    parents = set()
    for c in declared:
        comps = name_components(c)
        for i in range(1, len(comps)):
            parents.add(".".join(comps[:i]))
    gen, translating = set(), set()
    translated_ranges = collections.defaultdict(list)   # module -> [((line, col), (line, col))]
    for m, j in il.items():
        L = src[m]
        for n, rg in j.get("decls", {}).items():
            l0, c0, l1, c1, sl0, sc0 = rg[:6]
            if (l0, c0) > (sl0, sc0):
                continue
            x, y = utf16_to_cp(L[l0], c0), utf16_to_cp(L[sl0], sc0)
            head = L[l0][x:y] if l0 == sl0 else "\n".join([L[l0][x:]] + L[l0 + 1:sl0] + [L[sl0][:y]])
            found = set(GEN_ATTRS.findall(head))
            if kinds.get(n, ("", ""))[1] == "inductive":
                found.discard("ext")
            if found:
                gen.add(n)
            if TRANSLATING_ATTRS.search(head):
                translating.add(n)
                y1 = utf16_to_cp(L[l1], c1)
                translated_ranges[m].append(((l0, x), (l1, y1)))
    for m in il:
        for line in src[m]:
            for mm in re.finditer(r"attribute\s*\[([^\]]*)\]\s*((?:[^\s\]\[:=()]+\s*)+)", line):
                if GEN_ATTRS.search(mm.group(1)):
                    for nm in mm.group(2).split():
                        gen.add(nm)
                if TRANSLATING_ATTRS.search(mm.group(1)):
                    for nm in mm.group(2).split():
                        translating.add(nm)

    cand = set(declared)
    for c in list(cand):
        last = name_components(c)[-1]
        k = kinds.get(c)
        if c in user_excluded:
            drop(c, "excluded by list")
        elif k is None:
            drop(c, "not in kinds")
        elif k[1] == "inductive" and not a.parents:
            drop(c, "inductive type, not renamed without --parents")
        elif k[1] not in ("def", "theorem", "opaque", "inductive"):
            drop(c, "kind " + k[1])
        elif k[2] & SKIP_FLAGS:
            drop(c, "flag " + ",".join(sorted(k[2] & SKIP_FLAGS)))
        elif c in MAIN_THEOREMS:
            drop(c, "main theorem")
        elif c in parents and not a.parents:
            drop(c, "has declared constants under it")
        elif c in gen or last in gen:
            drop(c, "attribute that makes names")
        elif last.startswith("_") or "«" in last:
            drop(c, "special name")
    # Whatever the attribute: a constant the source writes out but does not declare (no definition
    # site), named like a declared sibling plus a suffix (`foo_iff` from `foo`, `foo_apply`), was
    # made from that sibling's name. The sibling keeps its name.
    declared_last = collections.defaultdict(set)
    for c in declared:
        declared_last[namespace_of(c)].add(name_components(c)[-1])
    for g, ss in sites.items():
        if g not in entry_consts or g in declared or not any(not s[4] for s in ss):
            continue
        ns, lg = namespace_of(g), name_components(g)[-1]
        for k in range(2, len(lg)):
            if lg[:k] in declared_last.get(ns, ()):
                drop((ns + "." if ns else "") + lg[:k], "a constant made from its name is written out")
    if a.parents:
        gen_desc = collections.defaultdict(bool)
        for g in translating:
            comps = name_components(g)
            for i in range(1, len(comps)):
                gen_desc[".".join(comps[:i])] = True
        for c in list(cand):
            if c in parents and gen_desc.get(c):
                drop(c, "parent of a declaration that to_additive translates")
        # auto-named instances spelled with the parent's name and written out somewhere
        inst_names = [c for c, k in kinds.items() if "inst" in k[2]]
        written = {c for c in inst_names if any(not s[4] for s in sites.get(c, []))}
        for c in list(cand):
            if c in parents:
                last = name_components(c)[-1]
                cap = last[:1].upper() + last[1:]
                if any(cap in name_components(i)[-1] for i in written):
                    drop(c, "an instance named after it is written out")

    # ---- aliases for external theorems -------------------------------------------------------
    alias_cand = set()
    if a.aliases:
        ext_kinds = {}
        with open(a.aliases, encoding="utf-8") as fh:
            for line in fh:
                f = line.rstrip("\n").split("\t")
                ext_kinds[f[0]] = (f[1], f[2] if len(f) > 2 else "")
        for c, ss in sites.items():
            if c in entry_consts or ext_kinds.get(c, ("",))[0] != "theorem":
                continue
            flags = set(ext_kinds[c][1].split(","))
            if flags & {"elim", "noexp", "proj"}:
                # elaborated specially when applied by name, or a structure field (its name is also
                # what a structure instance writes before `:=`): an alias would not do
                continue
            last = name_components(c)[-1]
            if last.startswith("_") or "«" in last or c.startswith("_private"):
                continue
            alias_cand.add(c)

    # ---- edits -----------------------------------------------------------------------------
    def in_attribute(m, l, x):
        line = src[m][l]
        i = line.rfind("attribute", 0, x)
        j = line.rfind("@[", 0, x)
        k = max(line.rfind(" lemma ", 0, x), line.rfind(" theorem ", 0, x), line.rfind(" def ", 0, x),
                line.rfind(":=", 0, x))
        return max(i, j) > k

    def in_rule_list(m, l, x):
        """Inside the [...] of a tactic that may treat a named lemma by its own attributes."""
        line = src[m][l]
        depth, i = 0, x - 1
        while i >= 0 and x - i < 4000:
            ch = line[i]
            if ch == "]":
                depth += 1
            elif ch == "[":
                if depth == 0:
                    before = line[max(0, i - 60):i]
                    # grind and aesop may read a lemma's own attributes; the simp family weighs a lemma
                    # it is given by its own simp attributes (priority, erasure, rfl-lemma status),
                    # which an alias does not have
                    return bool(re.search(r"\b(grind\??|aesop\??|simp\??|simp_all\??|simpa\??|dsimp\??|simp_rw|"
                                          r"simp_intro|simp_arith|field_simp|norm_num|push_cast|norm_cast|bound|"
                                          r"positivity|fun_prop|gcongr|measurability|continuity|"
                                          r"mono)\b[^\[\]]{0,48}$", before))
                depth -= 1
            elif ch == "(" and depth == 0 and re.search(r"\baesop\??\s*$", line[max(0, i - 12):i]):
                return True
            i -= 1
        return False

    def plan(R, A):
        """Edits for renamed set R and aliased set A: (m, l, s, e) -> constant whose new name goes there."""
        edits, bad = {}, {}
        for c, ss in sites.items():
            comps = name_components(c)
            for (m, l, x, y, is_def, prev) in ss:
                if m not in src:
                    continue
                line = src[m][l]
                tc = split_components(line, x, y)
                if tc is None:
                    if c in R or c in A:
                        bad[c] = "escaped name in a reference"
                    continue
                if c in R and tc[-1][2] != comps[-1]:
                    bad[c] = "reference does not end in its name: " + line[x:y][:40]
                    continue
                if c in A and c not in R:
                    # Aliases are declared at the root, so a bare or qualified reference (`foo`,
                    # `NS.foo`) becomes the alias's bare name whichever way it resolved (current
                    # namespace, `open`, or an `export` in Mathlib). An alias is optional site by site:
                    # the original stays where the alias could behave differently. Field notation
                    # (`h.foo`, `.foo`) looks in the constant's namespace; `simp [← foo]` drops foo
                    # itself from the simp set, which it cannot do for an alias (the two directions
                    # then loop); `-foo` erases foo itself; attributes act on foo; grind and aesop may
                    # read foo's own attributes.
                    back = line[:x].rstrip(" ")
                    whole = len(tc) <= len(comps) and all(tc[-i][2] == comps[-i] for i in range(1, len(tc) + 1))
                    if (not whole or prev == "." or line[tc[0][0] - 1:tc[0][0]] == "." or back.endswith("←")
                            or back.endswith("<-") or prev == "-" or in_attribute(m, l, x) or in_rule_list(m, l, x)
                            or line[tc[-1][1]:].lstrip(" ").startswith(":=")
                            or any(a0 <= (l, x) < a1 for a0, a1 in translated_ranges.get(m, ()))):
                        # (to_additive translates the constants of a declaration by its own table,
                        # which knows the original lemma, not the alias)
                        continue
                    key = (m, l, tc[0][0], tc[-1][1])
                    if key in edits and edits[key] != c:
                        bad[c] = "two constants claim one place"
                    edits[key] = c
                    continue
                for i in range(1, min(len(tc), len(comps)) + 1):
                    s, e, t = tc[-i]
                    if t != comps[-i]:
                        break
                    pref = ".".join(comps[:len(comps) - i + 1])
                    if pref in R or (i == 1 and pref in A):
                        key = (m, l, s, e)
                        if key in edits and edits[key] != pref:
                            bad[pref] = "two constants claim one place"
                            bad[edits[key]] = "two constants claim one place"
                        edits[key] = pref
        for (m, l, x, y, kind, rest) in ns_recs:
            line = src[m][l]
            tc = split_components(line, x, y)
            if tc is None:
                continue
            if kind == "NS":
                full = name_components(rest[0])
                for i in range(1, min(len(tc), len(full)) + 1):
                    pref = ".".join(full[:len(full) - i + 1])
                    if pref in R and tc[-i][2] == full[-i]:
                        edits[(m, l, tc[-i][0], tc[-i][1])] = pref
            elif kind == "END":
                closed = rest[0].split(",") if rest and rest[0] else []
                for i, ns in enumerate(closed):
                    if i < len(tc) and ns != "-" and ns in R and tc[-1 - i][2] == name_components(ns)[-1]:
                        edits[(m, l, tc[-1 - i][0], tc[-1 - i][1])] = ns
            elif kind == "OPEN":
                cands = [r for r in (rest[0].split(",") if rest and rest[0] else []) if r]
                touched = [r for r in cands if any(p in R for p in [".".join(name_components(r)[:k]) for k in range(1, len(name_components(r)) + 1)])]
                if len(cands) != 1:
                    for r in touched:
                        for k in range(1, len(name_components(r)) + 1):
                            p = ".".join(name_components(r)[:k])
                            if p in R:
                                bad[p] = "opened namespace resolves ambiguously"
                    continue
                full = name_components(cands[0])
                for i in range(1, min(len(tc), len(full)) + 1):
                    if tc[-i][2] != full[-i]:
                        break
                    pref = ".".join(full[:len(full) - i + 1])
                    if pref in R:
                        edits[(m, l, tc[-i][0], tc[-i][1])] = pref
            elif kind == "ONAME":
                const = rest[0] + "." + rest[1] if rest[0] else rest[1]
                comps = name_components(const)
                for i in range(1, min(len(tc), len(comps)) + 1):
                    if tc[-i][2] != comps[-i]:
                        break
                    pref = ".".join(comps[:len(comps) - i + 1])
                    if pref in R:
                        edits[(m, l, tc[-i][0], tc[-i][1])] = pref
                if const in A:
                    bad[const] = "named in open/export"
        return edits, bad

    def settle():
        while True:
            edits, bad = plan(cand, alias_cand)
            changed = False
            for c, r in bad.items():
                if c in cand:
                    drop(c, r)
                    changed = True
                if c in alias_cand:
                    alias_cand.discard(c)
                    reasons["alias: " + r] += 1
                    changed = True
            if not changed:
                return edits

    edits = settle()

    # identifier tokens no reference covers, spelled like a renamed last component
    by_last = collections.defaultdict(set)
    for c in cand | alias_cand:
        by_last[name_components(c)[-1]].add(c)
    to_fields = {}
    if a.parents:
        for c in cand:
            if c in parents:
                to_fields["to" + name_components(c)[-1]] = c
    for m in il:
        for l, line in enumerate(src[m]):
            cov = covered.get((m, l), [])
            for mt in IDENT.finditer(line):
                s, e = mt.span()
                if any(x <= s < y or s <= x < e for x, y in cov):
                    continue
                for comp in mt.group(0).split("."):
                    for c in list(by_last.get(comp, ())):
                        if c in cand:
                            drop(c, "same spelling as an unrecorded identifier")
                        if c in alias_cand:
                            alias_cand.discard(c)
                            reasons["alias: same spelling as an unrecorded identifier"] += 1
    edits = settle()

    # parent projections `toFoo` follow their parent `Foo`
    to_rename = {}
    if a.parents:
        for c, k in kinds.items():
            if "proj" in k[2]:
                last = name_components(c)[-1]
                if last in to_fields and to_fields[last] in cand:
                    to_rename[c] = to_fields[last]

    # overlapping edits
    while True:
        per_line = collections.defaultdict(list)
        for (m, l, s, e), c in edits.items():
            per_line[(m, l)].append((s, e, c))
        clash = set()
        for lst in per_line.values():
            lst.sort()
            for (s1, e1, c1), (s2, e2, c2) in zip(lst, lst[1:]):
                if s2 < e1:
                    clash |= {c1, c2}
        if not clash:
            break
        for c in clash:
            drop(c, "overlapping edits")
            if c in alias_cand:
                alias_cand.discard(c)
        edits = settle()

    # ---- new names ---------------------------------------------------------------------------
    uses = collections.Counter(edits.values())
    alias_gain = {}
    width = collections.Counter()
    for (m, l, s, e), cc in edits.items():
        width[cc] += (e - s) - 2
    for c in list(alias_cand):
        cost = len("alias ") + 2 + 2 + len(c) + 1
        g = width[c] - cost
        if g <= 0:
            alias_cand.discard(c)
        else:
            alias_gain[c] = g
    edits = settle()
    uses = collections.Counter(edits.values())
    order = sorted(cand | alias_cand, key=lambda c: (-uses[c] * max(1, len(name_components(c)[-1]) - 1), c))
    second = first_chars + "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    codes = list(first_chars) + [x + y for x in first_chars for y in second]
    if len(order) > len(codes):
        codes += [x + y + z for x in first_chars for y in second for z in second]
    newname = {}
    if a.codes_from and os.path.exists(a.codes_from):
        # keep the names an earlier run gave, so that a rerun changes only what it must
        with open(a.codes_from, encoding="utf-8") as fh:
            old = json.load(fh)["names"]
        newname = {c: n for c, n in old.items() if c in cand or c in alias_cand}
    used = set(newname.values())
    free = iter([x for x in codes if x not in used])
    for c in order:
        if c not in newname:
            newname[c] = next(free)

    # ---- apply -------------------------------------------------------------------------------
    per_line = collections.defaultdict(list)
    for (m, l, s, e), c in edits.items():
        per_line[(m, l)].append((s, e, newname[c]))
    # parent projections: their references and their spelling in structure instances
    if to_rename:
        for c, p in to_rename.items():
            new = "to" + newname[p]
            for (m, l, x, y, is_def, prev) in sites.get(c, []):
                tc = split_components(src[m][l], x, y)
                if tc and tc[-1][2] == name_components(c)[-1]:
                    per_line[(m, l)].append((tc[-1][0], tc[-1][1], new))
        tos = {"to" + name_components(p)[-1]: "to" + newname[p] for p in set(to_rename.values())}
        for m in il:
            for l, line in enumerate(src[m]):
                cov = covered.get((m, l), [])
                for mt in IDENT.finditer(line):
                    s, e = mt.span()
                    if mt.group(0) in tos and not any(x <= s < y or s <= x < e for x, y in cov):
                        per_line[(m, l)].append((s, e, tos[mt.group(0)]))
    saved = 0
    alias_lines = []
    for c in sorted(alias_cand):
        ns = namespace_of(c)
        alias_lines.append("alias " + newname[c] + ":=" + c)
    os.makedirs(a.out, exist_ok=True)
    for d, _, fs in os.walk(a.src):
        for f in fs:
            rel = os.path.relpath(os.path.join(d, f), a.src)
            q = os.path.join(a.out, rel)
            os.makedirs(os.path.dirname(q), exist_ok=True)
            with open(os.path.join(d, f), "rb") as fh:
                data = fh.read()
            m = rel[:-5].replace(os.sep, ".") if rel.endswith(".lean") else None
            if m in src:
                L = list(src[m])
                for (mm, l), lst in per_line.items():
                    if mm != m:
                        continue
                    line = L[l]
                    seen = set()
                    for s, e, new in sorted(lst, reverse=True):
                        if (s, e) in seen:
                            continue
                        seen.add((s, e))
                        saved += (e - s) - len(new)
                        line = line[:s] + new + line[e:]
                    L[l] = line
                if m == ROOT_MODULE and alias_lines:
                    # after the imports, on the import line: `import A import B alias ...`
                    for i, line in enumerate(L):
                        if line.startswith("import "):
                            mt = re.match(r"((?:import \S+ ?)+)", line)
                            cut = mt.end()
                            ins = " ".join(alias_lines) + " "
                            L[i] = line[:cut].rstrip() + " " + ins + line[cut:]
                            saved -= len(ins) + 1
                            break
                data = "\n".join(L).encode("utf-8")
            with open(q, "wb") as fh:
                fh.write(data)

    rep = {"declared": len(declared), "renamed": len(cand), "parents_renamed": len(cand & parents),
           "aliases": len(alias_cand), "edits": len(edits), "parent_projections": len(to_rename),
           "characters_saved": saved, "not_renamed": dict(reasons)}
    print(json.dumps(rep, indent=1))
    if a.report:
        with open(a.report, "w", encoding="utf-8") as fh:
            json.dump({"summary": rep, "names": newname, "why_not": why,
                       "aliases": sorted(alias_cand)}, fh, ensure_ascii=False, indent=0)
    return 0


if __name__ == "__main__":
    sys.exit(main())
