# GRH golf: the compact Lean proof of RH and GRH, laid out again

An entry for [Shortest Riemann Hypothesis Proof](https://github.com/open-challenges/shortest-riemann-hypothesis-proof),
on both tracks, `rh` and `grh`.

`src/` is a Lean 4 proof of the Riemann Hypothesis and of the Generalized Riemann Hypothesis for
Dirichlet L-functions: the five theorems of the challenge's `Statements.lean`, on Lean v4.35.0 and
Mathlib `56a00585`, using only the axioms `propext`, `Classical.choice` and `Quot.sound`. It is the
compact edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`), Luke
Sernau's rewriting, with colleagues at Anthropic and Claude, of Levent Alpöge's Lean proof. Only
its layout is new.

| | Score | Lines of code | Of them over 100 characters | Code characters |
|---|---:|---:|---:|---:|
| The compact edition (the baseline) | 76,194 | 76,137 | 56 | 5.51 million |
| This entry | 49,372 | 1,140 | 814 | 4.88 million |

The challenge charges ⌈width / 100⌉ for each line of code, so no layout scores below one line per
100 characters, and every line wastes the unused end of its last 100. The entry gains on both
counts: it has 11% fewer characters, because the spaces that Lean does not need are gone, and its
793 files have only 1,140 lines between them, so almost nothing is wasted at line ends. The
floor for its characters is 48,843.

## What changed

Compared with `grh-compact/src` of the compact edition, the comments are gone, and the code
differs only in whitespace and in these characters:

| Change | Count |
|---|---:|
| `;` where the original separates two tactics, or ends a term-level `have`, `let` or `suffices`, with a line break | 15,937 |
| Parentheses around a tactic, block or structure field, so that its line break can become `;` or a space | 3,362 pairs |
| `{ }` blocks, 56 of them in place of `·` blocks | 71 pairs |
| `λ` for the keyword `fun`, which Lean reads as the same keyword | 12,470 |
| `(x : _)` for a bare binder `x` of a structure field, which Lean reads as the same binder | 267 |

No identifier, numeral, statement, definition or proof step was added, removed or moved.

## How it was checked

On Lean v4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with the compact edition's
options (`maxHeartbeats 4000000`, `autoImplicit false`, `maxSynthPendingDepth 3`,
`--tstack=400000`):

1. **Parse.** Lean's own parser reads every command of every file to the same syntax tree as the
   text the layout started from, once the changes in the table are disregarded
   (`tools/ParseCmp.lean` and `tools/parse_check.py`; nothing is elaborated). The layout tools
   accept a change only on that condition.
2. **Text.** Apart from whitespace and comments, the text is the compact edition's with exactly the
   changes in the table (`tools/text_identity_check.py`, run with `--also-drop '{}·'` for the `{ }` blocks).
3. **Build.** All 794 modules build, with no errors and no `sorry`, from the comment-blanked text
   that the challenge's counter writes and its verifier builds (`tools/build_direct.py`, which runs
   `lean` once per module with Lake's own arguments).
4. **Kernel.** All 51,799 constants of the entry go through Lean's kernel again, replayed on top
   of Lean, Mathlib and the challenge's `Statements` only, as the challenge's judge does. The five
   theorems have exactly the types in `Statements.lean` (`RiemannHypothesis` from Mathlib) and
   depend on no axioms but the three permitted (`tools/JudgeReplay.lean`; it reads the constants
   from the build's `.olean` files, where the judge reads a text export).
5. **Same terms.** Removing the spaces, writing `λ` and bracketing the structure fields
   changed no kernel term. Every constant has the same type and value hash as in a build made
   before those steps, except four `_auto_1` definitions, which store an auto-parameter's tactic
   as syntax and now spell `fun` as `λ` (`tools/ConstHashes.lean`).

The challenge's own `scripts/verify.py` was not run here; its CI runs it on every entry.

## Reproduce

```bash
git clone https://github.com/open-challenges/shortest-riemann-hypothesis-proof
git clone https://github.com/user8485720/grh-golf-entry
cd shortest-riemann-hypothesis-proof
python3 scripts/count_lines.py ../grh-golf-entry/src
python3 scripts/verify.py --src ../grh-golf-entry/src
```

`tools/` holds the scripts that made the layout and the checks above; see `tools/README.md`.

## Credit and license

The proof is Levent Alpöge's, with Claude. The compact edition is Copyright 2026 Anthropic, PBC,
under the Apache License, Version 2.0; its NOTICE and ATTRIBUTION.md are kept here, with a note of
the changes added to NOTICE. The layout was made with Claude (Fable 5.2 and Opus 5.5) in Claude
Code, starting from an earlier re-layout of the compact edition made with other agents.
Apache License, Version 2.0: see LICENSE.
