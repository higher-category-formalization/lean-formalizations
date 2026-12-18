# Shared Lean agent instructions

Start with the [Hub guide](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/AGENTS.md) and follow its [verification gates](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/verification-gates.md).

- Put a new declaration that builds on a widely imported module in a new module that imports it, rather than in that module itself, so that downstream modules do not need to be rebuilt. For example, adding one theorem to `Quasicategories/InitialPrismFiberLift.lean` (#800) rebuilt 129 dependent modules.
