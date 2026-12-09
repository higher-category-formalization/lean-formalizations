# Palomar Packaging Conventions (`lean-formalizations`)

1. No `sorry` or custom `axiom` declarations on `main`.
2. Commit `lake-manifest.json` alongside `lean-toolchain` and `lakefile.toml`.
3. Each publishable analytic theorem / chapter milestone can be packaged under `palomar/<milestone>/` with `*Challenge.lean`, `*Solution.lean`, `comparator.json`, and `formalization.yaml`.
