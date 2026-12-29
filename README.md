# `lean-formalizations`

> **Organization Hub & AI Agents**: Part of [`higher-category-formalization`](https://github.com/higher-category-formalization).
> For the cross-repository Bilingual Blueprint, open problems, task queue (GitHub Issues), and LLM orchestration rules, start at [`synthetic-and-analytic-higher-categories`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories) (`AGENTS.md` → `okf/index.md`).

Analytic $(\infty,1)$-category theory, **Higher Topos Theory (HTT)**, and **Higher Algebra (HA)** formalized in **Lean 4** under the `higher-category-formalization` Organization.

## Source coverage

We track [Riehl and Verity](docs/ledgers/rv.csv) and [Cisinski](docs/ledgers/cisinski.csv) by numbered source item. [How to read and update the ledgers](docs/ledgers/README.md).

## Roadmap

1. **Quasicategories** (`LeanFormalizations.Quasicategories`, on Mathlib `SSet` / `Quasicategory`):
   - Milestone 1: Constant functor at a final object is final in $B^A$ (mirroring Rzk `is-final-constant-is-final`)
   - Milestone 2: Postcomposition adjunctions
   - Milestone 3: Pointwise limits in functor categories
   - Quillen's Theorem A, pointwise Kan extensions, Straightening/Unstraightening, HTT & HA
2. **Complete Segal Spaces** (`LeanFormalizations.CompleteSegalSpaces`):
   - Bisimplicial sets / Reedy fibrations / Segal & Rezk spaces
   - Joyal–Tierney comparison with Quasicategories and bridge to `rzk-lean-core`

## Palomar Hygiene

- No `sorry` or custom `axiom` declarations on `main`.
- See `palomar/README.md` for future per-milestone Palomar `Challenge`/`Solution` packaging.

## Build

The default target builds the shared library and its tests. For the former
combined import, use `import RiehlVerity`. For a moved leaf, replace only
the leading `LeanFormalizations` in its import path with `RiehlVerity`.
Declaration namespaces are unchanged. Keep prerequisites used by HTT or
other shared modules in the default library.

```sh
# Shared only
lake build

# Full verification, including RV tests and both source ledgers
lake --wfail --fail-fast build LeanFormalizations RiehlVerity
python3 tools/check_ledgers.py --lean
```

## License

The original contributions to this project are available under the
[MIT License](LICENSE-MIT) or the [Apache License, Version 2.0](LICENSE-APACHE),
at your choice (`MIT OR Apache-2.0`). Contributors offer their original work
under both options so that each recipient can choose either one.

Third-party material, including adapted portions of Lean files, retains
its upstream terms. See the [license notice](LICENSE), [upstream license
texts](LICENSES/) and attributions in the source files.
