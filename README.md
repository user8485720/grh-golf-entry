# GRH golf: the compact Lean proof of RH and GRH, with short names and merged files

An entry for [Shortest Riemann Hypothesis Proof](https://github.com/open-challenges/shortest-riemann-hypothesis-proof),
on both tracks, `rh` and `grh`.

`src/` is a Lean 4 proof of the Riemann Hypothesis and of the Generalized Riemann Hypothesis for
Dirichlet L-functions: the five theorems of the challenge's `Statements.lean`, on Lean v4.35.0 and
Mathlib `56a00585`, using only the axioms `propext`, `Classical.choice` and `Quot.sound`. It derives
from the compact edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`),
Luke Sernau's rewriting, with colleagues at Anthropic and Claude, of Levent Alpöge's Lean proof.

| | Score | Files | Lines of code | Of them over 100 characters | Code characters |
|---|---:|---:|---:|---:|---:|
| The compact edition (the baseline) | 76,194 | 793 | 76,137 | 56 | 5.51 million |
| The layout-only entry of 30 November (`0640434`) | 49,372 | 793 | 1,140 | 814 | 4.88 million |
| This entry | 36,970 | 271 | 652 | 306 | 3.67 million |

The challenge charges ⌈width / 100⌉ for each line of code. The November entry had already put the
code on few, long lines, so the score could only fall further with the number of characters: this
entry has 25% fewer, and its floor, one line per 100 characters, is 36,652.

## What changed

Starting from `grh-compact/src` of the compact edition, with comments removed:

* **Names.** 9,704 names of the entry's declarations and namespaces were shortened to one or two
  letters, and so were local variable names. `maps/names.tsv` lists each new name with the name it
  replaces.
* **Aliases.** 1,585 theorems of Mathlib and Lean are used through short aliases declared in the
  entry, such as `alias Ë:=le_rfl`; `maps/names.tsv` lists them too.
* **Files.** The 792 files under `src/Lib` and `src/New` were merged, in import order, into 270
  files at the top of `src/`, which need fewer `import` commands and leave fewer part-filled last
  lines. `maps/modules.tsv` gives the file that now holds each original one.
* **Layout.** As in November: tactics separated by `;`, commands packed onto long lines, no space
  that Lean does not need, `λ` for `fun`.
* **Proofs.** Where the new names or the merged files changed how Lean elaborates a proof, the
  proof was adjusted: `simp` orders some rewrites by comparing names, and a merged file has more
  instances and section variables in scope. `Statements.lean`, and the names and statements of the
  five theorems in `Main.lean`, are unchanged.

## How it was checked

On Lean v4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with the challenge's
options (`maxHeartbeats 4000000`, `autoImplicit false`, `relaxedAutoImplicit false`,
`maxSynthPendingDepth 3`, `--tstack=400000`):

1. **Count.** `tools/leaderboard_count.py` (adapted from the challenge's `scripts/count_lines.py`)
   gives 36,970. `tools/ci_text_checks.py` finds none of the counter's refusals and none of the
   patterns of `scripts/flags.py`, and the entry imports nothing from outside but `Mathlib` and
   `Statements`.
2. **Build.** All 272 modules (`Statements`, the 270 merged files and `Main`) build with no errors
   and no `sorry` from the comment-blanked text that the challenge's counter writes and its
   verifier builds (`tools/build_direct.py`, which runs `lean` once per module with Lake's own
   arguments).
3. **Kernel.** All 52,315 constants of the entry go through Lean's kernel again, replayed on
   top of Lean, Mathlib and the challenge's `Statements` only, as the challenge's judge does. The
   five theorems have exactly the types in `Statements.lean` (`RiemannHypothesis` from Mathlib) and
   depend on no axioms but the three permitted (`tools/JudgeReplay.lean`, `tools/StatementProbe.lean`).
4. **Maps.** Every alias in `maps/names.tsv` is declared in `src/`, and every new name occurs there.

The challenge's own `scripts/verify.py` was not run here; its CI runs it on every entry.

## Reproduce

```bash
git clone https://github.com/open-challenges/shortest-riemann-hypothesis-proof
git clone https://github.com/user8485720/grh-golf-entry
cd shortest-riemann-hypothesis-proof
python3 scripts/count_lines.py ../grh-golf-entry/src
python3 scripts/verify.py --src ../grh-golf-entry/src
```

`tools/` holds the scripts that made the November layout and ran the checks above; see
`tools/README.md`. The scripts that renamed and merged are not included.

## Credit and license

The proof is Levent Alpöge's, with Claude. The compact edition is Copyright 2026 Anthropic, PBC,
under the Apache License, Version 2.0; its NOTICE and ATTRIBUTION.md are kept here, with notes of
the changes added to NOTICE. ATTRIBUTION.md uses the original names, which `maps/` translates. The
renaming and merging were done with Gemini in Antigravity, starting from renaming and layout tools
made with Claude (Fable 5.2 and Opus 5.5) in Claude Code, which also checked the result.
Apache License, Version 2.0: see LICENSE.
