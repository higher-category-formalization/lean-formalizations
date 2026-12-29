# Shared Lean agent instructions

Start with the [Hub guide](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/AGENTS.md) and follow its [verification gates](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/verification-gates.md).

- Put a new declaration that builds on a widely imported module in a new module that imports it, rather than in that module itself, so that downstream modules do not need to be rebuilt. For example, adding one theorem to `Quasicategories/InitialPrismFiberLift.lean` (#800) rebuilt 129 dependent modules.

## Source ledgers

For each result, check the [book ledgers](docs/ledgers/README.md) for all applicable Riehl–Verity and Cisinski items, even if another book motivated the work. Update the relevant CSV rows in the same PR. Count only whole statements with checked Lean declarations. Record partial progress without marking the item complete. Include the item references and scope in the review handoff.

## Optional Riehl–Verity modules

Put RV-specific results under `RiehlVerity/` and export public modules from
`RiehlVerity.lean`. Keep shared prerequisites under `LeanFormalizations/`.
Imports may flow from RV to shared code only. Preserve declaration namespaces.
For a moved module, replace the first component of its import with
`RiehlVerity`. Run both library targets when verifying RV work.
