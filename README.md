# Bounded derived ∞-categories of metrizable locally compact abelian groups in Lean

LeanLCAExactChallenge is a formalization in Lean 4 and Mathlib of Quillen exact categories, Yoneda Ext groups, and the bounded derived stable ∞-category of metrizable locally compact abelian (LCA) groups with their strict exact structure.

The main construction realizes the bounded derived infinity-category as a quasicategory localization of the homotopy-coherent nerve of bounded complexes at quasi-isomorphisms defined using cycle-object acyclicity. It establishes the mapping-quasicategory localization universal property, stability, and an equivalence of its homotopy category with the ordinary bounded derived category obtained by Verdier localization.

All four project objectives are formalized unconditionally on Lean / Mathlib `v4.36.0`. The reported full build, forbidden-token audit (including `sorry`, `admit` and custom axioms), and axiom checks for the main declarations are documented in [docs/STATUS.md](docs/STATUS.md).

## Main results

- **Exact categories:** a [Quillen exact category interface](LeanLCAExactChallenge/ExactCategory/Basic.lean) and the [strict exact structure on metrizable LCA groups](LeanLCAExactChallenge/LCA/ExactCategory.lean), including idempotent completeness, kernel–cokernel pairs, pushouts, pullbacks and quotient isomorphisms.
- **Yoneda Ext:** [extension groups and homological algebra](LeanLCAExactChallenge/Ext/Yoneda.lean), including the Baer sum, bifunctoriality, the all-degree Yoneda splice product, and covariant and contravariant six-term Hom–Ext¹ exact sequences.
- **Bounded derived stable ∞-category:** the unconditional construction [`metrizableLCABoundedDerivedInfinityCategory`](LeanLCAExactChallenge/Infinity/MetrizableLCADerivedInfinityCategory.lean), with pointedness, finite ∞-limits and ∞-colimits, and equivalence of cartesian and cocartesian squares. The same file provides the homotopy-category equivalence with the Verdier derived category and the triangulated structure on the ordinary derived category.
- **Derived Hom and Ext:** [fully faithful degree-zero embeddings and Yoneda-to-derived Ext comparison](LeanLCAExactChallenge/Derived/HeartAndExtComparison.lean), including negative-degree vanishing, distinguished triangles for strict short exact sequences, and product-compatible additive comparison maps that are surjective in all nonnegative degrees and isomorphisms in degrees 0 and 1.

## Higher category theory infrastructure

The construction also develops supporting formalizations in [`Infinity/`](LeanLCAExactChallenge/Infinity/): mapping spaces of homotopy-coherent nerves of Kan-enriched simplicial categories, differential graded (DG) localization and chain-homotopy inversion, stable square calculus, locally constant fibration descent, and properness and smoothness results for cocartesian and cartesian fibrations. These are potential starting points for other Lean formalizations of higher category theory.

See [the project status](docs/STATUS.md) for precise declaration names, scope and verification details.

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
