# Status

Honest snapshot of the four project objectives. Updated at milestones only; see git log for day-to-day history.

## Objective status

| # | Objective | Status |
|---|---|---|
| 1 | Quillen exact category formalized (standard Quillen 1973 / Bühler 2010 Def. 2.1 on `v4.36.0`) | Complete |
| 2 | `(MetrizableLCA, E)` is an exact category (full strengthened axioms, quotient isos, universe note) | Complete |
| 3 | Yoneda Ext groups (Baer sum, `-𝟙` inverse, `Ext⁰ ≃+ Hom`, `yonedaProductAll` + units, 6-term LES) | Complete |
| 4 | Bounded derived ∞-category `D^b(C,E)` | Partial |

### Toolchain & Stages 1–3 detail (Lean / Mathlib `v4.36.0`)

- **Toolchain**: Upgraded to `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **Stage 1 (`ExactCategory/Basic.lean`)**: Strengthened `QuillenExactCategory` to require `[HasFiniteBiproducts C]`, kernel–cokernel pairs in `C` (`isKernel_of_conflation`, `isCokernel_of_conflation`), closure under isomorphisms, split conflations (deriving Quillen's (E0)), (E1)/(E1ᵒᵖ) composition closure, and (E2)/(E2ᵒᵖ) pushout/pullback existence and stability (`hasPushout_of_inflation`, `hasPullback_of_deflation`). Verified sanity instances `splitExactCategory` and `abelianExactCategory`.
- **Stage 2 (`LCA/Basic.lean`, `LCA/Quotient.lean`, `LCA/Pullback.lean`, `LCA/Pushout.lean`, `LCA/StrictExact.lean`, `LCA/ExactCategory.lean`)**: Documented the `Type u` / `Category.{u}` universe choice, proved `(MetrizableLCA, strictShortExact)` satisfies every strengthened Stage 1 axiom (`MetrizableLCA.instQuillenExactCategory`), exposed categorical kernel–cokernel characterizations in `MetrizableLCA` and via `forgetToAddCommGrp`, and exposed explicit quotient isomorphisms `B ⧸ range(i) ≅ C`.
- **Stage 3 (`Ext/Yoneda.lean`)**: Completed the `Ext¹` Baer sum abelian group with explicit `-𝟙` pushout/pullback inverses (`neg_ofExtension_eq_pushout_neg_id`, `neg_ofExtension_eq_pullback_neg_id`), bifunctoriality and bilinearity, `Ext⁰ ≃+ Hom` (`zero_addEquiv_hom`), unified all-degree Yoneda splice product (`yonedaProductAll`) with left/right identity laws and associativity, covariant and contravariant 6-term `Hom`–`Ext¹` long exact sequences with exactness proved at every term, higher connecting morphisms, and `MetrizableLCA` specializations.

### Objective 4 detail

The ordinary triangulated bounded-derived semantics is proved: the corrected cycle-object acyclicity route, the Verdier quotient, and the full ordinary stable package (preadditivity, zero object, finite products, coproducts, biproducts, shift additivity, `Pretriangulated`, and `IsTriangulated`) are formalized and unconditional.

The genuine stable ∞-category enhancement is in progress and is not complete. The all-dimensional Joyal special-left-outer-horn theorem is proved without assumptions. Its parameterized extension gives the presentation comparison the right lifting property against every simplicial monomorphism, so the ordinary-nerve equivalence-forcing quasicategory now satisfies the full mapping-quasicategory localization universal property. The induced homotopy functor is an ordinary localization, and the canonical comparison from the corrected bounded derived category to its homotopy category is proved to be an equivalence.

The coherent DG side now has a canonical map from the ordinary nerve, an all-dimensional compatible inner-horn filler, and therefore a verified direct DG homotopy-coherent quasicategory. It also has an equivalence-forced localized coherent-nerve candidate that explicitly inverts every generated corrected weak edge and an explicit base-change map from the ordinary localization presentation. The direct localization map is proved essentially surjective on homotopy categories, and the strict localization triangle transfers this result to the base-change map. An endpoint-fiber recognition theorem reduces the remaining bicategorical-equivalence statement to coherent object representatives, full faithfulness of coherent postcomposition, and equivalence of every fixed-endpoint mapping-space map. Conditional on the base-change equivalence, the full mapping-localization property, homotopy-category equivalence, corrected-derived comparison, and canonical factorization have already been transferred to the coherent DG candidate.

The corrected Drinfeld quotient is now a DG-enriched category with proved differential, composition, identity, associativity, unit, and coefficient-Leibniz laws. Word evaluation commutes with the full quotient differential and preserves enriched identities and composition. Restriction after extension and extension after restriction are both proved on enriched functors. Strict unit-graded enriched natural transformations now have proved identity, composition, and associativity laws; extension and restriction act on those transformations and are inverse after the required object transports. Consequently `annihilatingEnrichedFunctorCategoryEquivalence` proves an ordinary categorical equivalence between annihilating original enriched-functor data and enriched functors out of the corrected quotient. This is the categorical universal property, including morphisms, rather than only an object-level correspondence.

The quotient also has a verified enriched zero object through `quotientDGZeroEnrichedHomRepresentability`. At chain level, mapping cones are actual bounded DG objects, their maps-out complexes are strictly isomorphic to the expected path fibers, and this identity is transported through truncation and Dold–Kan to a pullback theorem for enriched mapping simplicial sets. The coherent nerve preserves an explicit pointwise product of simplicial categories through `simplicialNerveProductIso`. The coherent interval and mapping-cylinder functor now turn every strict unit-graded enriched transformation into an all-dimensional coherent homotopy, an internal-Hom edge, and a QCat `2`-cell. Applying this construction to the unique transformations from and to the corrected quotient zero object yields the public inhabitant `correctedQuotientDGPointedStructure : PointedStructure correctedQuotientDGQCat`, with both bicategorical adjunctions and triangle identities. The remaining comparison step is to prove the endpoint/enriched-Hom equivalence, upgrade the quotient universal property to objectwise simplicial mapping-space equivalences, and identify those maps with the actual base-change map; the remaining stability step is to construct corner adjunctions, finite infinity-bicompleteness, and bicartesian recognition.

Recent Stage 4 advances verified on `v4.36.0` (zero `sorry`/`admit`/`axiom`/`unsafe`):

- **Coherent-nerve mapping-space comparison (Obligation A — Complete)**: Proved the unconditional bicategorical equivalences `coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence`, `coherentArrowEndpointFiberQCatMap_isBicategoricalEquivalence`, and `coherentArrowLeftMappingSpaceQCatMap_isBicategoricalEquivalence` for every Kan-enriched simplicial category `C`, together with unconditional specializations to `OriginalCoefficientDGSimplicialCategory` and `CorrectedQuotientDGSimplicialCategory` (`CoherentNerveMappingHigherLift.lean`, `CoherentNerveMappingCubeEquivalence.lean`, `CoherentNerveMappingComparisonBridge.lean`).
- **Endpoint-fiber recognition & base-change reduction (Obligation A)**: Proved the unconditional `endpointFiberRecognitionContract : EndpointFiberRecognitionContract.{u}` (`EndpointFiberHigherRelativeLift.lean`), wired it into both direct-DG and corrected Drinfeld quotient comparisons (`MetrizableDGBaseChangeRecognitionWire.lean`), proved the unconditional `directDGEquivalenceForcingMappingLocalizationProperty_direct`, established the exact iff reduction `metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_iff_relativeInternalHomPrecomp` plus `2`-of-`3` transfer theorems (`MetrizableDGQuotientMappingComparison.lean`, `MetrizableDGBaseChangeMappingEquivalence.lean`), proved replete submarking precomposition invariance and chain-homotopy inversion (`MetrizableDGDirectRelativePrecomp.lean`), proved the unconditional `π₀` homotopy-category equivalence `chainHomotopyLocalizationToDirectDG_hoFunctor_isEquivalence` (`MetrizableDGChainHomotopyLocalization.lean`), and constructed the functorial simplicial path object `dgPathSimp` with `dgPathSimp_homSSetIso`, `dgPathSimpAug_isChainHomotopyEquivalence`, and localization invariance `dgPathSimp_precomp_twoIso` (`MetrizableDGHigherChainHomotopyLocalization.lean`).
- **DG finite bicompleteness, `QCat` gluing & stable-calculus reductions (Obligation B)**: Proved mapping-cone / mapping-cocone enriched-Hom pullbacks, simultaneous fiber/cofiber representation, and span/cospan universal properties (`MetrizableDGQuotientSquares.lean`, `MetrizableDGQuotientSquareUniversal.lean`); proved `QCat` binary products/coproducts (`MetrizableDGQuotientBiproductLimits.lean`, `MetrizableDGQuotientBiproductQCat.lean`), finite discrete products/coproducts, finite coproduct shape closure, and skeletal gluing `correctedQuotientDGQCat_hasFiniteInfinityBicompleteness_of_pushoutGluing` (`MetrizableDGQuotientCornerExtensions.lean`, `MetrizableDGQuotientFiniteBicomplete.lean`); proved arrow/comma/cocomma quasicategory adjunctions and comma/cocomma adjoint functor theorems (`MetrizableDGQuotientStableCalculus.lean`); constructed universal-arrow comma/cocomma sub-quasicategories, lifted all enriched-Hom universal properties to quasicategorical `endpointFiber` equivalences, and reduced `StableCornerExtensionData` and `StableSquareRecognition` to universal-arrow reflections/coreflections and bicartesian extension recognition (`MetrizableDGQuotientCommaExtensions.lean`, `MetrizableDGQuotientSquareRecognition.lean`); proved left-fibration pullback stability, `leftMappingSpace_isPullback`, `QCatIsofibration` pullback cogluing (`isBicategoricalEquivalence_pullback_of_isofibrations`), and comma/cocomma adjunction equivalences (`QCatMonoPushoutLimitGluing.lean`, `QCatIsofibrationGluing.lean`); proved the dual simultaneous span-pushout universal property and strict bicartesian homotopy equivalences (`MetrizableDGQuotientRoofStrictification.lean`, also identifying the `ℤ`-non-flatness obstruction for naive Drinfeld quotients with torsion); and established the universe-lifted coherent-nerve equivalence, endpoint-fiber mapping-space bridge, pointed structure `directDGPointedStructure`, and binary/finite discrete products and coproducts directly on `directDGHomotopyCoherentNerveQCat` (`MetrizableDGDirectStableCalculus.lean`).

Still missing, and required before objective 4 can be called complete:

1. Prove the Dwyer–Kan or Drinfeld base-change comparison between the ordinary localization carrier and the localized coherent DG carrier.
2. Construct and verify the genuine stable square calculus for the localized quasicategory, including finite ∞-bicompleteness and the equivalence of cartesian and cocartesian squares.

Do not claim objective 4 complete until the localization universal property, DG-carrier comparison, genuine stability proof, and ordinary comparison equivalence are all inhabited and verified. The first and fourth items are now complete; the second and third remain mandatory.

## Remaining tasks

1. Prove `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` by a genuine Dwyer–Kan or corrected Drinfeld DG-quotient comparison; the free-equivalence interval mono-RLP alone does not compare the ordinary and coherent base mapping objects.
2. Derive the objectwise simplicial mapping-space comparison from the corrected quotient's categorical universal property, prove compatibility with the coherent-nerve comparison triangle, and discharge the fixed-endpoint input needed for `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`.
3. Turn the enriched zero object and mapping-cone path-fiber pullback into the corner-extension adjunctions, finite ∞-bicompleteness, and bicartesian-square theorem required by `StableSquareCalculus`.
4. Transfer the verified stable structure across the localization comparison and package the final bounded derived ∞-category only after that transfer is checked.
5. If compatibility with the direct chain localization is still required, prove the composite-localization statement recorded by `BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput`; do not replace it with the generally false raw-chain Ore-calculus claim.
6. Keep the honest ordinary stable core as the objective-4 baseline and do not fill remaining ∞-categorical gaps with assumptions.
7. Any future mathlib migration must update `lean-toolchain` and Lake dependencies coherently and must not reuse older compiled artifacts as evidence.
8. Migrate legacy `exactAcyclic` lemmas theorem by theorem only when a corrected theorem needs them, and keep the legacy degreewise `boundedExactWeakEquivalence` route labeled compatibility-only.

## Verification

Full build:

```bash
lake build LeanLCAExactChallenge
```

Fast single-file check while iterating:

```bash
lake env lean -j1 <path/to/File.lean>
```

Verified on `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0`.

## Notes

1. This file is updated at milestones only, not per commit. Day-to-day history lives in `git log`.
