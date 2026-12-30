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

### Local Shared cache transport (proposal; no shared cache publisher yet)

On a clean, idle `lean-formalizations` checkout, a maintainer can package
its already verified `.lake/build` Lean artifacts for local transfer and
restore them into another checkout. This tool does **not** build Lean,
download anything, publish an archive, or verify mathematics. The official
Shared build/cache distribution decision remains with Verification and
Integration owners. The HTT Book cache is a different repository/toolchain
and must not be substituted.

Requires modern Git and Python 3.10+ (standard library only). Use a trusted
local complete Git checkout. Identity probes disable optional index refresh,
fsmonitor, inherited Git directory/index/object redirection, replacement
objects and Git transports; partial/promisor clones and configured external
Git filters are refused. Assume-unchanged/skip-worktree index flags and
ignored Lean/source-lock files (including case variants) are refused. The actual local toolchain and
dependency-lock bytes must match HEAD. No lazy fetch is attempted.
Keep Lean and Lake
stopped while packaging or restoring. Keep an existing warm build unless
a replacement is needed. To see the exact read-only source metadata:

```sh
python3 tools/shared_cache.py identity
```

The build owner supplies a JSON receipt containing exactly the identity
fields printed above, plus `scope` = `official-shared-full`, `checks`
with keys `build_warning_fatal`, `ledgers_lean` and
`applicable_axiom_checks` (each value `pass` only after the actual required
checks have passed), and `evidence` (link or identifier of the actual
exact-head verification report, no credentials). This is recorded metadata
from the trusted owner, not a signature or proof that the checks ran.
Do not invent or copy a receipt from another revision.

After the actual official full verification, from the Shared checkout:

```sh
python3 tools/shared_cache.py pack --receipt /canonical/path/to/receipt.json \
  --output /canonical/path/to/new-cache-directory --idle-checkout
```

Output must be a new directory outside the active build and outside the
tracked checkout (or in an ignored location). It contains an immutable
`shared-<commit>.tar.gz` and `manifest.json`; record the printed manifest
SHA-256 in the trusted verification handoff. Only Shared Lean regular artifact
files under `.lake/build/lib/lean/` and `.lake/build/ir/` are included, not
Mathlib package caches, native binaries, scripts, or unrelated files. This
first transport uses standard USTAR/gzip; unsupported paths or extended tar
formats are refused rather than relaxed.

In a clean checkout of the same Shared revision, with the manifest and archive
side by side in a canonical local directory:

```sh
python3 tools/shared_cache.py restore --manifest /canonical/path/to/manifest.json \
  --manifest-sha256 <digest-from-trusted-verification-handoff> --idle-checkout
```

The manifest digest must come from a trusted separate source; the archive is
unsigned. A hash received solely from an untrusted archive supplier does not
authenticate it. The tool checks exact repository, source commit/tree,
toolchain, Lake manifest digest, producer OS/architecture and receipt
identity. For this local-only pilot OS/architecture must match; ABI or
cross-platform equivalence is not claimed. Default restore requires exact
HEAD; `--allow-ancestor` explicitly permits a locally available verified
ancestor with the same pinned lock/toolchain/platform as a **warm start
only**, never a PASS transfer. No network fetch or fallback.

Restore stages and verifies the compressed size/SHA-256 plus the bounded,
regular USTAR file contents/name/count/expanded bytes before moving anything.
It checks space on the filesystem holding `.lake` for compressed + expanded
bytes + a conservative 64 KiB per-file directory/file overhead allowance
(up to 16 path components) + 64 MiB. It will not overwrite an existing build
unless you explicitly add `--keep-backup`, which retains the previous real
build directory by same-volume rename. It never deletes backups to free
space. A failed validation does not touch the existing build. The tool's
checkout lock prevents concurrent pack/restores by this client, not ordinary
Lean/Lake use.

After interruption inspect `.lake/shared-cache.lock` for PID, operation and
backup path. Confirm the process has exited and Lean/Lake are stopped. If
`.lake/build` is missing and the recorded backup exists, restore the backup
to `.lake/build` manually. If both exist, keep both until actual build
verification. Remove a stale lock only after checking recovery. Staged
temporary files may remain after an external process kill; inspect separately.

The manifest verifies the pinned dependency lock, not the installed package
working trees. Mathlib/dependencies are separate: use the ordinary pinned
`lake exe cache get` workflow if appropriate. A cache hit verifies no new
proofs, changes no ownership, and never replaces the current Shared
`lake build`, exact root/name, `python3 tools/check_ledgers.py --lean`,
warning/axiom and independent review gates. If an unexpectedly broad rebuild
starts, pause and report the first invalidation instead of retrying blindly.
For ledger or infrastructure edits, the existing Python-only CI already
discovers `tools/test_shared_cache.py`; no new workflow or timer is needed.

Run the offline fixture tests:

```sh
python3 -B -m unittest discover -s tools -v
```

The tests create only tiny synthetic Git repositories and artifact files.
Their Git helpers disable inherited config/templates/hooks and permit only local
file transport for the synthetic clone. They do not invoke Lean, download a
cache or publish anything.


## License

The original contributions to this project are available under the
[MIT License](LICENSE-MIT) or the [Apache License, Version 2.0](LICENSE-APACHE),
at your choice (`MIT OR Apache-2.0`). Contributors offer their original work
under both options so that each recipient can choose either one.

Third-party material, including adapted portions of Lean files, retains
its upstream terms. See the [license notice](LICENSE), [upstream license
texts](LICENSES/) and attributions in the source files.
