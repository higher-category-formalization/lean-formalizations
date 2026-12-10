# `lean-formalizations`

> **Organization Hub & AI Agents**: Part of [`higher-category-formalization`](https://github.com/higher-category-formalization).
> For the cross-repository Bilingual Blueprint, open problems, task queue (GitHub Issues), and LLM orchestration rules, start at [`synthetic-and-analytic-higher-categories`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories) (`AGENTS.md` → `okf/index.md`).

Analytic $(\infty,1)$-category theory, **Higher Topos Theory (HTT)**, and **Higher Algebra (HA)** formalized in **Lean 4** under the `higher-category-formalization` Organization.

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

```sh
lake build
```
