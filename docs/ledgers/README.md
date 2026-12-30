# Book coverage in shared Lean

The [Riehl–Verity ledger](rv.csv) and [Cisinski ledger](cisinski.csv) track numbered items, including definitions, examples, remarks and exercises. Each number contributes at most one item to its book. These percentages measure coverage of this index. They give the same weight to a definition and a chapter theorem.

## Updating a row

1. At planning time identify the source edition, item and all its clauses. Look for reusable results in shared Lean and its pinned Mathlib, including results filed under another book.
2. In the implementation PR update every relevant row. Use `proved` for a complete formalization and `reused` for a complete match supplied by existing declarations. Record fully qualified names separated by ` | ` and a short comparison of hypotheses and conclusion. Keep a partial result `planned` with a scope note. Use `blocked` for a named prerequisite. Remove credit when a dependency changes the scope.
3. Run `lake build LeanFormalizations RiehlVerity`, `python3 tools/check_ledgers.py --lean` and the [Hub gates](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/verification-gates.md). Ask the independent reviewer to compare the full statement to the source. Give the item numbers in the PR body. For a background citation or a refactor with unchanged coverage, write `Ledger: no change <reason>` on its own line.
4. The lightweight PR check detects changed source coordinates, missing evidence fields and references to these books in new Lean lines or the PR body. It cannot recognize every mathematical match. An implementation without an explicit citation still needs a ledger update when applicable.

## Baseline and source verification

The initial screen starts from all numbered headings and searches for matching topics, declarations and references. We compared plausible matches with the available statements in shared Lean at [05b4a78](https://github.com/higher-category-formalization/lean-formalizations/tree/05b4a782f43c75a47ae8a27453577f41edb3960a) and its imported Mathlib. A blank planned row means no complete match was recorded. It makes no claim of absence. The same result can discharge separately numbered items. Cross-library results outside this environment need a checked bridge.

| Source | Scope | Numbering |
| --- | --- | --- |
| [Riehl and Verity, Elements of ∞-Category Theory](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf), 5 June 2025 | Chapters 1–12 and appendices A–F, 1,097 items | Includes 262 exercises with Roman numerals. Excludes equation labels. |
| [Cisinski, Higher Categories and Homotopical Algebra](https://cisinski.app.uni-regensburg.de/CatLR.pdf), 30 July 2026 | Chapters 1–7, 848 items | Includes 110 numbered paragraphs without a type heading. |

PDF pages are one-based. Verify the exact editions locally with Poppler and Python 3. The checker pins the PDF checksums and independently locks the ordered source columns for offline CI. Keep the PDFs outside Git.

```sh
python3 tools/check_ledgers.py --rv /path/to/elements.pdf --cisinski /path/to/CatLR.pdf
python3 -B -m unittest discover -s tools
```
