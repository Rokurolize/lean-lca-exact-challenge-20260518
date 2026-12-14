## Lean 4 workflows

For Lean 4 proving workflows, use the `lean4` skill ($lean4).

## Toolchain & Lake options

- Toolchain and Mathlib versions are pinned in `lean-toolchain` and `lakefile.toml`.
- `lakefile.toml` enables `pp.unicode.fun = true`, `relaxedAutoImplicit = false`, and `weak.linter.mathlibStandardSet = true`.
- If `lake`/`lean` are not on the default `PATH`, prepend `$HOME/.elan/bin`. On memory-constrained runs or heavy files, run single-threaded (`LEAN_NUM_THREADS=1`, `-j1`).

## Repository layout

- `LeanLCAExactChallenge.lean`: root aggregator importing every retained project module (any new module must be imported here so `lake build LeanLCAExactChallenge` checks it).
- `LeanLCAExactChallenge/ExactCategory/`: local Quillen exact-category interface and axioms.
- `LeanLCAExactChallenge/LCA/`: `MetrizableLCA` category, strict short exact sequences, categorical limits/colimits, and the Quillen exact-category instance.
- `LeanLCAExactChallenge/Ext/`: Yoneda `Ext` groups and their algebraic/homological operations (Baer sum, splice product, long exact sequences).
- `LeanLCAExactChallenge/Derived/`: bounded cochain complexes, homotopy/Verdier derived category, heart embedding, and Yoneda-to-derived `Ext` comparison.
- `LeanLCAExactChallenge/BoundedDerived/`: bridge connecting the bounded derived category to the stable infinity-category layer.
- `LeanLCAExactChallenge/Infinity/`: quasicategory localization, coherent nerve / DG constructions, and stable infinity-category enhancement.
- `scripts/`: repository hygiene (`audit_no_generated_files.sh`) and forbidden-token (`audit_no_forbidden_lean_tokens.sh`) audit scripts.
- `docs/`: formalization policy (`docs/maintenance/`), bibliography/notes (`docs/research/`), evergreen Objective 4 contract (`docs/OBJECTIVE4_EVERGREEN.md`), and milestone status (`docs/STATUS.md`).

## Frequent commands

- **Fast single-file iteration** (skips full dependency graph):
  ```bash
  lake env lean -j1 path/to/File.lean
  ```
- **Targeted module build** (enforces full `lakefile.toml` linters):
  ```bash
  lake build LeanLCAExactChallenge.<Namespace>.<Module>
  ```
- **Full project build**:
  ```bash
  lake build LeanLCAExactChallenge
  ```
- **Hygiene, forbidden-token, and diff audits**:
  ```bash
  bash scripts/audit_no_generated_files.sh
  bash scripts/audit_no_forbidden_lean_tokens.sh LeanLCAExactChallenge LeanLCAExactChallenge.lean
  git diff --check origin/main...HEAD
  ```
- **Axiom audit** (verify exported declarations depend only on `[propext, Classical.choice, Quot.sound]`):
  ```bash
  lake env lean --stdin <<'EOF'
  import LeanLCAExactChallenge.<Namespace>.<Module>
  #print axioms <Fully.Qualified.Declaration>
  EOF
  ```

## Proof & verification guidelines

- **No placeholders or trust-expanding tokens**: `scripts/audit_no_forbidden_lean_tokens.sh` scans all `.lean` files with word-boundary regexes **including comments and docstrings**. Never write forbidden tokens (e.g., `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `by aesop?`—see the script for the full list) anywhere in `.lean` files, even in prose comments.
- **Avoid heartbeat timeouts**: Factor large constructions or proofs with many local `let` bindings into small `private` helper definitions/lemmas so each declaration elaborates quickly.
- **Keep edited files linter-clean**: Always run `lake build <Module>` (not only `lake env lean`) before finalizing, because `lake build` enforces `weak.linter.mathlibStandardSet` (e.g., line length ≤ 100 chars, no flexible `simp` followed by further tactics, no unused `simp` arguments or tactics, `have`/`let` rather than `haveI`/`letI` on `Prop` goals).
- **Prefer Mathlib abstractions**: Reuse existing Mathlib category-theory, homological-algebra, and localization APIs before introducing local wrappers.
- **No CI workflows**: There is no GitHub Actions CI in this repository; run the full build, both audit scripts, `#print axioms`, and `git diff --check` locally before merging.
- **Keep transient artifacts out of Git**: Never track `.lake/`, `*.olean`, `*.ilean`, logs, or run/worker outputs (see `docs/maintenance/repository-hygiene.md`).

## Objective 4 shorthand

When the user says only `目的4を完了してください`, this repository and Objective 4 are already identified. Read `docs/OBJECTIVE4_EVERGREEN.md`, inspect the current source and Git state, and resume end-to-end implementation without asking the user to repeat the repository or objective.

`docs/OBJECTIVE4_EVERGREEN.md` is the progress-independent contract. `docs/STATUS.md`, the source tree, compiler output, and `git log` determine current progress. Do not copy transient blocker details into the evergreen contract.
