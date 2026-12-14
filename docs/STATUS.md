# Status

Honest snapshot of the four project objectives. Updated at milestones only; see git log for day-to-day history.

## Objective status

| # | Objective | Status |
|---|---|---|
| 1 | Quillen exact category formalized (standard Quillen 1973 / Bühler 2010 Def. 2.1 on `v4.36.0`) | Complete |
| 2 | `(MetrizableLCA, E)` is an exact category (full strengthened axioms, quotient isos, universe note) | Complete |
| 3 | Yoneda Ext groups (Baer sum, `-𝟙` inverse, `Ext⁰ ≃+ Hom`, `yonedaProductAll` + units, 6-term LES) | Complete |
| 4 | Bounded derived ∞-category `D^b(MetrizableLCA, E)` (unconditional stable ∞-category enhancement + ordinary homotopy-category equivalence) | Complete |

### Toolchain & Stages 1–3 detail (Lean / Mathlib `v4.36.0`)

- **Toolchain**: Upgraded to `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Stage 1 (`ExactCategory/Basic.lean`)**: Strengthened `QuillenExactCategory` to require `[HasFiniteBiproducts C]`, kernel–cokernel pairs in `C` (`isKernel_of_conflation`, `isCokernel_of_conflation`), closure under isomorphisms, split conflations (deriving Quillen's (E0)), (E1)/(E1ᵒᵖ) composition closure, and (E2)/(E2ᵒᵖ) pushout/pullback existence and stability (`hasPushout_of_inflation`, `hasPullback_of_deflation`). Verified sanity instances `splitExactCategory` and `abelianExactCategory`.
- **Stage 2 (`LCA/Basic.lean`, `LCA/Quotient.lean`, `LCA/Pullback.lean`, `LCA/Pushout.lean`, `LCA/StrictExact.lean`, `LCA/ExactCategory.lean`)**: Documented the `Type u` / `Category.{u}` universe choice, proved `(MetrizableLCA, strictShortExact)` satisfies every strengthened Stage 1 axiom (`MetrizableLCA.instQuillenExactCategory`), exposed categorical kernel–cokernel characterizations in `MetrizableLCA` and via `forgetToAddCommGrpCat`, and exposed explicit quotient isomorphisms `B ⧸ range(i) ≅ C`.
- **Stage 3 (`Ext/Yoneda.lean`)**: Completed the `Ext¹` Baer sum abelian group with explicit `-𝟙` pushout/pullback inverses (`neg_ofExtension_eq_pushout_neg_id`, `neg_ofExtension_eq_pullback_neg_id`), bifunctoriality and bilinearity, `Ext⁰ ≃+ Hom` (`zero_addEquiv_hom`), unified all-degree Yoneda splice product (`yonedaProductAll`) with left/right identity laws (`yonedaProductAll_id_left`, `yonedaProductAll_id_right`) and positive-degree associativity (`yonedaProduct_assoc`), covariant and contravariant 6-term `Hom`–`Ext¹` long exact sequences with exactness proved at every term, higher connecting morphisms, and `MetrizableLCA` specializations.

### Objective 4 detail

All four project objectives are now **100% complete and unconditional** on `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0`. The zero-hypothesis top-level inhabitant

```lean
LeanLCAExactChallenge.Infinity.metrizableLCABoundedDerivedInfinityCategory :
  LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes.MetrizableLCABoundedDerivedInfinityCategory
```

is constructed in `LeanLCAExactChallenge/Infinity/MetrizableLCADerivedInfinityCategory.lean` together with the unconditional public transfers `metrizableEquivalenceForcingQCat_stableSquareCalculus : StableSquareCalculus metrizableEquivalenceForcingQCat` and `metrizableEquivalenceForcingQCat_stableInfinityStructure : StableInfinityStructure metrizableEquivalenceForcingQCat`, bundling:
- the Quillen exact category structure on `(MetrizableLCA, strictShortExact)` and its idempotent completeness;
- the Yoneda `Ext^n` groups (`yonedaExtGroup`, `yonedaExtZeroIso`, `yonedaExtBaerSumEqAdd`; with `yonedaProductAll` and 6-term long exact sequences in `Ext/Yoneda.lean`);
- the bounded derived quasicategory `D^b(MetrizableLCA, E)` realized as the quasicategory localization of the homotopy-coherent nerve of bounded complexes at corrected quasi-isomorphisms, satisfying the full mapping-quasicategory localization universal property;
- the genuine stable ∞-category structure on `D^b(MetrizableLCA, E)` (pointedness, finite ∞-limits and ∞-colimits, and equivalence of cartesian and cocartesian squares) — transferred to both `directDGEquivalenceForcingQCat` and `metrizableEquivalenceForcingQCat`; and
- the equivalences `OrdinaryCategory ≌ Ho(directDGEquivalenceForcingQCat)` and `OrdinaryCategory ≌ HomotopyVerdierCategory` (`ordinaryCategoryEquivHomotopyVerdierCategory`, `hoDerivedQCatEquivHomotopyVerdierCategory`), together with unconditional `IsTriangulated` structures on both `HomotopyVerdierCategory` and `OrdinaryCategory` (`ordinaryCategory_isTriangulated`).
- **Heart embedding & Yoneda-to-derived `Ext` comparison (`Derived/HeartAndExtComparison.lean`)**: Proved full faithfulness of the degree-0 heart embeddings `heartEmbeddingVerdier` (`MetrizableLCA ⥤ HomotopyVerdierCategory`) and `heartEmbedding` (`MetrizableLCA ⥤ OrdinaryCategory`), negative-degree vanishing (`derivedHomNeg_eq_zero` for `n < 0`), distinguished triangles for Quillen conflations (`shortExactTriangle_distinguished`), and additive comparison homomorphisms `yonedaExtToDerivedHom X Y n : MetrizableLCA.yonedaExt X Y n →+ (heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦(n : ℤ)⟧)` for all `n : ℕ`, compatible with the Yoneda product (`yonedaExtToDerivedHom_yonedaProduct`), surjective in all degrees `n : ℕ` (`yonedaExtToDerivedHom_surjective`), and yielding additive isomorphisms in degrees `0` and `1` (`yonedaExtZeroAddEquivDerivedHom`, `yonedaExtOneAddEquivDerivedHom`).

Key Stage 4 completion milestones verified on `v4.36.0` (zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`):

- **Coherent-nerve mapping-space comparison & endpoint-fiber recognition**: Proved the unconditional bicategorical equivalences for right, left, and endpoint-fiber mapping spaces of Kan-enriched simplicial categories (`CoherentNerveMappingHigherLift.lean`, `CoherentNerveMappingCubeEquivalence.lean`, `CoherentNerveMappingComparisonBridge.lean`), proved `endpointFiberRecognitionContract` (`EndpointFiberHigherRelativeLift.lean`), and established the direct-DG localization universal property, chain-homotopy inversion, and ordinary-to-direct-DG localization comparison (`MetrizableDGBaseChangeRecognitionWire.lean`, `MetrizableDGQuotientMappingComparison.lean`, `MetrizableDGBaseChangeMappingEquivalence.lean`, `MetrizableDGDirectRelativePrecomp.lean`, `MetrizableDGChainHomotopyLocalization.lean`, `MetrizableDGHigherChainHomotopyLocalization.lean`, `MetrizableOrdinaryLocalizationComparison.lean`).
- **Strict DG corners & direct stability bridge**: Constructed strict DG pushout/pullback corner extensions (`MetrizableDGDirectStrictCorners.lean`) directly on the homotopy-coherent nerve `directDGHomotopyCoherentNerveQCat`, together with pointedness, finite discrete products/coproducts, mapping-cone / mapping-cocone enriched-Hom pullbacks, and the stable square calculus (`MetrizableDGDirectStableCalculus.lean`, `MetrizableDGDirectStabilityBridge.lean`, `MetrizableDGDirectStableExport.lean`, `MetrizableDGDirectLocalizationStability.lean`, `MetrizableLCABoundedDerivedPackage.lean`).
- **Locally constant fibration descent & roof coCartesian closure**: Proved locally constant left/right fibration descent over localizations (`QCatLocallyConstantFibrationDescent.lean`) and closed the coCartesian/Cartesian lift properties for under-slice left roofs and over-slice right roofs on the direct DG carrier and its arrow quasicategory (`MetrizableDGDirectRoofCoCartesianClosure.lean`).
- **Properness/smoothness of (co)Cartesian fibrations & final unconditional assembly**: Proved coCartesian pushforward homotopies over `Fin.last`-closed subcomplexes, properness of coCartesian fibrations and smoothness of Cartesian fibrations (Lurie HTT 4.1.2.15 in the `allEdges`-localization setting), and discharged all remaining smooth/proper/descent obligations to construct the zero-hypothesis `metrizableLCABoundedDerivedInfinityCategory : MetrizableLCABoundedDerivedInfinityCategory` (`MetrizableLCADerivedInfinityCategory.lean`).

## Maintenance notes

1. Any future mathlib migration must update `lean-toolchain` and Lake dependencies coherently and must not reuse older compiled artifacts as evidence.
2. Legacy degreewise `boundedExactWeakEquivalence` compatibility definitions remain separate from the primary cycle-object acyclicity route.

## Verification

Full build:

```bash
lake build LeanLCAExactChallenge
```

Result: `Build completed successfully (5366 jobs)` with 0 errors.

Full-repo forbidden-token audit:

```bash
bash scripts/audit_no_forbidden_lean_tokens.sh LeanLCAExactChallenge LeanLCAExactChallenge.lean
```

Result: `No forbidden Lean tokens found under: LeanLCAExactChallenge LeanLCAExactChallenge.lean`.

Axiom audit (`#print axioms` on `metrizableLCABoundedDerivedInfinityCategory`, `metrizableEquivalenceForcingQCat_stableSquareCalculus`, `metrizableEquivalenceForcingQCat_stableInfinityStructure`, `ordinaryCategoryEquivHomotopyVerdierCategory`, `hoDerivedQCatEquivHomotopyVerdierCategory`, and `ordinaryCategory_isTriangulated`):

```text
[propext, Classical.choice, Quot.sound]
```

Fast single-file check while iterating:

```bash
lake env lean -j1 <path/to/File.lean>
```

Verified on `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0`.

## Notes

1. This file is updated at milestones only, not per commit. Day-to-day history lives in `git log`.
