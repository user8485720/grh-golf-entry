# Tools

The scripts that made the November layout of the compact edition, a first version of the renamer,
and the checks run on `src/`. The scripts that gave `src/` its present names and merged its files
are not included; `maps/` records what they did. None of these scripts is needed to build or judge
the entry. They run with Python 3.10+ and
the Lean v4.35.0 toolchain, with Mathlib `56a00585` built (its `.lake/packages` folder is the
`--packages` argument below). Nothing in `src/` imports them, so they are neither counted nor built.

## Layout

`run_stage3.sh IN_SRC WORK LEAN PACKAGES --lambda` runs the whole layout on a tree without comments
and writes `WORK/final`:

| Step | Script | What it does |
|---|---|---|
| 1 | `join_tactics.py` | Puts each command on one line: a line break that separates tactics (or ends a term-level `have`, `let`, `suffices`) becomes `;`, a tactic that ends in an open block gets parentheses, a structure field `x : T` becomes `(x : T)` and a bare binder of such a field `(a : _)`. A command whose one-line form Lean's parser does not read to the same syntax tree keeps its lines. |
| 2 | `pack_commands.py` | Puts commands that fit on one line next to each other. A command that still spans lines keeps its first token at column 0, because Lean checks the columns of its later lines against it. |
| 3 | `squeeze_ws.py` | Removes each space between two tokens when Lean's tokenizer still reads the first token unchanged without it and the second token does not start an application argument (Lean requires whitespace there). With `--lambda` it writes `λ` for the keyword `fun`. Each file is parsed again and a space whose removal changed the syntax tree is put back. |
| 4 | `parse_check.py` | Compares two trees command by command with `ParseCmp.lean`. |

`ParseCmp.lean` is the parse-only checker the steps rely on: Lean's own parser reads every
command, and a fingerprint of its syntax tree is printed; nothing is elaborated except `open`,
`namespace`, `section` and `end`, which change how later commands parse. The normalised fingerprint
disregards `;` separators, a parenthesised group of tactics inside a tactic sequence, `(by ...)`
written for `by ...`, `λ` written for `fun`, a structure field `(x : T)` written for `x : T` and, in
a field's binders, `(a : _)` written for `a`. Lean evaluates each of these pairs the same way. It
never disregards braces: a `{ }` block must close its goal, so it is not neutral inside `try`,
`all_goals` and the like. Nor does it equate a typeless `(a)` with `a`: in a structure field, `(a)`
changes the binder kind of a parameter named `a`.

## Checks

| Script | What it checks |
|---|---|
| `leaderboard_count.py SRC` | The score, as the challenge's `scripts/count_lines.py` computes it (adapted from that file; its comment lexer is the same code), with a few more statistics. |
| `ci_text_checks.py SRC` | What the challenge's verifier does before building: the counter's refusals, the patterns of `scripts/flags.py`, and the list of trusted modules. `--strip-to DIR` writes the comment-blanked text that is built; `--lists-to DIR` writes `modules.txt` and `imports.txt`. |
| `text_identity_check.py A B` | That B is A's text apart from whitespace, comments, `;`, parentheses, `:_` and `λ` for `fun`. |
| `build_direct.py` | Builds a tree module by module into its own folder, with Lake's own per-module `lean` command and options (read from a Lake build of the compact edition; the merged files, which that build does not have, are added to its module table). |
| `StatementProbe.lean` | On a built tree: the five theorems have exactly their statement types and only the permitted axioms. |
| `JudgeReplay.lean` | The judge's checks on a built tree: imports Lean, Mathlib and `Statements` only, replays every constant of the entry through the kernel, then checks the five theorems' types and axioms. It reads the constants from the build's `.olean` files, where the challenge's judge reads a text export. |
| `ConstHashes.lean` | One line per constant of a built tree with hashes of its type and value, to compare two builds. |

## Renaming, first version

The first version of the renamer, tried on part of the entry; the names in `src/` were made by a
later version that started from it. See [`RENAMING.md`](RENAMING.md) for what it does, what its dry
runs measured and the traps they found.

| Script | What it does |
|---|---|
| `round_names.sh` | Runs the whole renaming round on a built tree, then builds the result. |
| `rename_consts.py` | Gives constants short names at every reference Lean recorded (`.ilean` files); optionally namespaces (`--parents`) and aliases for Mathlib theorems (`--aliases`). |
| `ConstKinds.lean`, `NameKinds.lean` | What each constant is (field, instance, structure, `elab_as_elim`, ...). |
| `NsCmds.lean` | Where `namespace`, `end`, `open` and `export` name namespaces, and which ones. |
| `measure_refs.py` | How many characters references to the entry's and Mathlib's constants take. |
| `rename_check.py` | That a renamed tree differs from the original in names only. |
| `names_table.py` | The table of new names and the names they replace. |
| `code_chars.txt` | The 92 letters new names are made of. |
