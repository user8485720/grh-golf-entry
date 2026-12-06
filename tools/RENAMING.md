# Renaming: the first version

This note describes the first version of the renamer and what its dry runs found, on
4 December 2026. The names in `src/` were made afterwards by a later version, which started from
these scripts and is not included here; `maps/names.tsv` lists the names it gave.

## The idea

The layout is within about 1% of what its characters allow (one line per 100 characters), so the
next gain has to come from fewer characters. About 28% of the characters are references to the
entry's own constants, at 12.4 characters each on average. Giving those constants names of one or
two characters, taken from 92 letters that occur in no Lean source of the entry, Mathlib or Lean
(`code_chars.txt`: `þ`, `Ă`, `ĉ`, ...), cannot clash with any other name. Only the last component of
each name changes, so namespaces, dot notation and `open` keep working.

## Measured so far

On the first 100 modules of `src/` in build order, renamed and built on their own:

| | Score of those 100 modules |
|---|---:|
| As published | 4,887 |
| Entry constants renamed | 4,212 |
| Also namespaces, structures and classes (`--parents`) | about 4,108 |
| Also short aliases for Mathlib theorems (`--aliases`, outside simp-family lists) | 4,095 |

So about 16% fewer lines, which over the whole entry would have been roughly 41,500. The later
version also shortened local names and merged the files, and the whole entry came to 36,970.

## What broke in the dry-run builds, and the rule that now avoids it

* An alias declared inside a namespace was not found where Mathlib reaches the original through
  `export` (`mul_mem` is `MulMemClass.mul_mem`). Aliases are now declared at the root.
* `simp [← alias]` looped: simp drops the forward lemma only when given the lemma's own name.
  Mathlib also gives some simp lemmas lower priorities (`map_one` at 500); an alias passed
  explicitly gets the default and can change what simp does. Aliases are now used only outside
  the lists of simp-family tactics, `grind`, `aesop` and the like.
* `@[to_additive]` translates the constants of a declaration through its own table, which knows
  the original lemma, not the alias. No alias inside such declarations.
* `@[elab_as_elim]` theorems (`Eq.substr`) elaborate differently by name; structure fields are also
  written before `:=` in structure instances. Neither gets an alias.
* `@[ext]` on a lemma `foo` makes `foo_iff`. Any declaration whose name, plus a suffix, is the name
  of a constant that the source writes out but does not declare keeps its name.

No failure came from renaming the entry's own theorems and definitions. One thing to watch: simp's
ordered rewriting compares constants by name (Lean's `ACLt`), so renamed definitions could in
principle change a simp normal form.

## How to run it

1. Build the tree once with `build_direct.py`; its `lib/` then holds the `.ilean` files, Lean's
   record of every reference with its position and the constant it denotes.
2. Set `LEAN_TOOLCHAIN`, `MATHLIB_PACKAGES` and `LAKE_REF` (see `round_names.sh`), then
   `round_names.sh SRC BUILD WORK`. It classifies the constants (`ConstKinds.lean`), finds the
   namespace commands (`NsCmds.lean`) and the Mathlib names used (`measure_refs.py`,
   `NameKinds.lean`), renames (`rename_consts.py`), puts a notice in each file, counts, and builds
   the result in `WORK/build`. The build is the check; rerun with `--exclude` and `--codes-from`
   (keeps the names given before) after a fix.
3. `rename_check.py OLD NEW REPORT` checks, without the renamer's code, that the two trees differ
   only in names; `names_table.py REPORT OUT.tsv` lists each new name with the name it replaces.
