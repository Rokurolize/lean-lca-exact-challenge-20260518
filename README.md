# LeanLCAExactChallenge

This repository is a Lean/mathlib workspace for the exact-category and bounded-derived challenge around metrizable locally compact abelian groups.

All four project objectives are unconditionally formalized on Lean / Mathlib `v4.36.0` (with zero `sorry`, `admit`, custom axioms, `unsafe`, or `native_decide`); the full per-objective breakdown and verification summary live in `docs/STATUS.md`.

## What Is In Scope

- A local `QuillenExactCategory` interface and a strict exact-category instance for `MetrizableLCA`.
- Pullback, pushout, cokernel, finite-colimit, and strict short exact sequence support for metrizable LCA groups.
- A local Yoneda Ext construction over the exact-category interface, including Baer-sum and product-facing APIs.
- The unconditional bounded derived stable infinity-category enhancement `D^b(MetrizableLCA, E)` (`LeanLCAExactChallenge.Infinity.metrizableLCABoundedDerivedInfinityCategory` and `metrizableEquivalenceForcingQCat_stableSquareCalculus`), together with unconditional `Ho(D^b(MetrizableLCA, E)) ≌ OrdinaryCategory ≌ HomotopyVerdierCategory` equivalences and triangulated structures (`ordinaryCategoryEquivHomotopyVerdierCategory`, `hoDerivedQCatEquivHomotopyVerdierCategory`, `ordinaryCategory_isTriangulated`).
- Fully faithful degree-0 heart embeddings `heartEmbeddingVerdier` / `heartEmbedding`, negative-degree `Ext` vanishing (`derivedHomNeg_eq_zero`), distinguished triangles for Quillen conflations (`shortExactTriangle_distinguished`), and Yoneda-to-derived `Ext` comparison homomorphisms (`yonedaExtToDerivedHom`, compatible with the Yoneda splice product and surjective in all degrees `n : ℕ`, with additive isomorphisms in degrees `0` and `1`: `yonedaExtZeroAddEquivDerivedHom`, `yonedaExtOneAddEquivDerivedHom`) in `LeanLCAExactChallenge/Derived/HeartAndExtComparison.lean`.

## Repository Layout

- `LeanLCAExactChallenge.lean`: root module importing every retained library module.
- `LeanLCAExactChallenge/ExactCategory/`: local `QuillenExactCategory` interface.
- `LeanLCAExactChallenge/LCA/`: `MetrizableLCA` category, strict short exact sequences, limits/colimits, and exact-category instance.
- `LeanLCAExactChallenge/Ext/`: Yoneda `Ext` groups, Baer sum, splice product, and long exact sequences.
- `LeanLCAExactChallenge/Derived/`: bounded cochain complexes, cycle-object acyclicity, homotopy/Verdier derived category, heart embeddings, and Yoneda-to-derived `Ext` comparison.
- `LeanLCAExactChallenge/BoundedDerived/`: bridge to the stable infinity-category layer.
- `LeanLCAExactChallenge/Infinity/`: bounded derived stable infinity-category enhancement and localization equivalences.
- `scripts/`: audit scripts for tracked generated files and forbidden Lean tokens.
- `docs/`: milestone status (`docs/STATUS.md`), maintenance policies (`docs/maintenance/`), and research notes (`docs/research/`).

## Useful Checks

All verification runs locally (no GitHub Actions CI is configured):

```bash
# Fast single-file check while iterating
lake env lean -j1 path/to/File.lean

# Targeted module build (runs Mathlib standard linters from lakefile.toml)
lake build LeanLCAExactChallenge.<Namespace>.<Module>

# Full build and repository audits
lake build LeanLCAExactChallenge
bash scripts/audit_no_generated_files.sh
bash scripts/audit_no_forbidden_lean_tokens.sh LeanLCAExactChallenge LeanLCAExactChallenge.lean
git diff --check origin/main...HEAD
```

Use the Lean sources and the concise research notes under `docs/research/` as the review
surface. Raw run logs, worker transcripts, packet manifests, terminal outcomes, and progress
TSVs belong in a thread workspace or external artifacts, not in the repository history.

Repository hygiene and formalization policy live under `docs/maintenance/`.

## Tooling Setup

Claude Code users get two things auto-configured from this repo:

- **lean4-skills plugin** ([cameronfreer/lean4-skills](https://github.com/cameronfreer/lean4-skills)):
  `.claude/settings.json` registers the marketplace and enables the `lean4` plugin, so
  Claude Code prompts to install it on next launch. Manual install:
  `/plugin marketplace add cameronfreer/lean4-skills` then `/plugin install lean4`.
- **lean-lsp-mcp** ([oOo0oOo/lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp)): configured
  via `.mcp.json` (runs through `uvx`, requires [uv](https://docs.astral.sh/uv/)). For
  reliability with plugin subagents, also register it at user scope:
  `claude mcp add --transport stdio --scope user lean-lsp -- uvx lean-lsp-mcp`.
