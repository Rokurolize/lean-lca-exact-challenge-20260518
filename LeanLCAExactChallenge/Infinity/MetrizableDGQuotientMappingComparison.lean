/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingHigherLift
import LeanLCAExactChallenge.Infinity.EnrichedMappingCylinder
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeRecognitionWire
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientEnrichedUniversalCategory

/-!
# Mapping-space and homotopy-category comparisons for the corrected Drinfeld quotient

This module connects the coherent-nerve mapping-space comparison in
`CoherentNerveMappingHigherLift` / `CoherentNerveMappingEquivalence`,
the unconditional endpoint-fiber recognition wiring in `MetrizableDGBaseChangeRecognitionWire`,
and the enriched universal property `annihilatingEnrichedFunctorCategoryEquivalence`:

1. Establishes bicategorical-isomorphism invariance of `IsBicategoricalEquivalence` and packages
   `rightMappingSpaceQCat`, `rightMappingSpaceQCatMap`, and `rightMappingSpaceToEndpointFiberQCat`.
2. Specializes the coherent-nerve right-mapping-space comparison (unconditional strict
   homotopy-category isomorphism and `rightMappingCubeProjRightQCatMap` reduction) to
   `OriginalCoefficientDGSimplicialCategory` and `CorrectedQuotientDGSimplicialCategory`.
3. Establishes the strict homotopy-category localization triangle for `correctedQuotientDGQCat`
   and identifies equivalence of `metrizableCorrectedDerivedToCorrectedQuotientHomotopy` with
   equivalence of `SSet.hoFunctor.map metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom`.
4. Upgrades `annihilatingEnrichedFunctorCategoryEquivalence` to coherent-nerve / `QCat` maps
   for any `QuotientDGCochain`-enriched target category `D`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v w

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Simplicial
open scoped Bicategory MonoidalCategory

/-! ## Section 1: Bicategorical isomorphism invariance and right mapping spaces in `QCat` -/

/-- A `1`-morphism in `SSet.QCat` that is `2`-isomorphic to a bicategorical equivalence is
itself a bicategorical equivalence. -/
theorem IsBicategoricalEquivalence.of_iso
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (hf : IsBicategoricalEquivalence f)
    (i : @Iso (X ⟶ Y) (SSet.QCat.bicategory.homCategory X Y) f g) :
    IsBicategoricalEquivalence g := by
  let _ : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  obtain ⟨e, rfl⟩ := hf
  let unit : 𝟙 X ≅ g ≫ e.inv :=
    e.unit ≪≫ Bicategory.whiskerRightIso i e.inv
  let counit : e.inv ≫ g ≅ 𝟙 Y :=
    Bicategory.whiskerLeftIso e.inv i.symm ≪≫ e.counit
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-- `IsBicategoricalEquivalence` is invariant under `2`-isomorphism in `SSet.QCat`. -/
theorem IsBicategoricalEquivalence.iff_of_iso
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (i : @Iso (X ⟶ Y) (SSet.QCat.bicategory.homCategory X Y) f g) :
    IsBicategoricalEquivalence f ↔ IsBicategoricalEquivalence g :=
  ⟨fun hf ↦ hf.of_iso i, fun hg ↦ hg.of_iso i.symm⟩

/-- Right mapping space of a quasicategory bundled as a quasicategory. -/
def rightMappingSpaceQCat (Q : SSet.{u}) [SSet.Quasicategory Q]
    (x y : Q _⦋0⦌) : SSet.QCat.{u} :=
  ⟨rightMappingSpace Q x y, inferInstance⟩

/-- Functorial map on right mapping spaces in `SSet.QCat`. -/
def rightMappingSpaceQCatMap {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (x y : X.obj _⦋0⦌) :
    @rightMappingSpaceQCat X.obj X.property x y ⟶
      @rightMappingSpaceQCat Y.obj Y.property (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y) :=
  ObjectProperty.homMk (rightMappingSpaceMap F.hom x y)

/-- The cone-collapse comparison map `rightMappingSpace Q x y ⟶ endpointFiber Q x y` in `QCat`. -/
def rightMappingSpaceToEndpointFiberQCat (Q : SSet.{u}) [SSet.Quasicategory Q]
    (x y : Q _⦋0⦌) (hQ : SSet.Quasicategory (endpointFiber Q x y)) :
    rightMappingSpaceQCat Q x y ⟶ endpointFiberQCat Q x y hQ :=
  ObjectProperty.homMk (rightMappingSpaceToEndpointFiber Q x y)

/-- Naturality of `rightMappingSpaceToEndpointFiberQCat` in `SSet.QCat`. -/
theorem rightMappingSpaceToEndpointFiberQCat_naturality
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (x y : X.obj _⦋0⦌) :
    rightMappingSpaceQCatMap F x y ≫
        @rightMappingSpaceToEndpointFiberQCat Y.obj Y.property
          (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
          (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)) =
      @rightMappingSpaceToEndpointFiberQCat X.obj X.property x y
          (endpointFiber_quasicategory X x y) ≫
        endpointFiberQCatMap F x y
          (endpointFiber_quasicategory X x y)
          (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact rightMappingSpaceToEndpointFiber_naturality F.hom x y

namespace MetrizableBoundedComplexes

/-! ## Section 2: Unconditional coherent-nerve right-mapping-space equivalences -/

namespace DrinfeldWord

/-- Regard a bounded complex as an object of `OriginalCoefficientDGSimplicialCategory`. -/
def originalCoefficientDGObject (K : ComplexCategory) :
    OriginalCoefficientDGSimplicialCategory :=
  ForgetEnrichment.of SSet
    (show OriginalCoefficientDGSSetEnrichedCategory from
      Opposite.op
        (show OriginalCoefficientDGSimplicialModuleCategory from Opposite.op K))

/-- Canonical vertex of `correctedQuotientDGQCat` represented by a bounded complex `K`. -/
def correctedQuotientDGVertex (K : ComplexCategory) :
    correctedQuotientDGQCat.obj _⦋0⦌ :=
  CoherentNerveMappingComparison.coherentNerveVertex
    CorrectedQuotientDGSimplicialCategory (correctedQuotientDGObject K)

/-- The image of a bounded complex under `metrizableComplexNerveToCorrectedQuotientDG` is the
canonical coherent-nerve vertex `correctedQuotientDGVertex K`. -/
theorem metrizableComplexNerveToCorrectedQuotientDG_on_vertex (K : ComplexCategory) :
    metrizableComplexNerveToCorrectedQuotientDG.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm K) =
      correctedQuotientDGVertex K := by
  let G := metrizableComplexNerveToCorrectedQuotientDG.app (op ⦋0⦌)
    (CategoryTheory.nerveEquiv.symm K)
  let F := correctedQuotientDGVertex K
  change G = F
  let i₀ : CategoryTheory.SimplicialThickening (ULift (Fin (0 + 1))) :=
    OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin (0 + 1))
  have thickening_eq
      (i : CategoryTheory.SimplicialThickening (ULift (Fin (0 + 1)))) : i = i₀ := by
    rcases i with ⟨i⟩
    apply congrArg CategoryTheory.SimplicialThickening.mk
    apply ULift.ext
    apply Fin.ext
    omega
  have hobj : ∀ i, G.obj i = F.obj i := fun i ↦ by
    rw [thickening_eq i]
    rfl
  apply CategoryTheory.EnrichedFunctor.ext SSet hobj
  intro i j
  rw [thickening_eq i, thickening_eq j]
  have : IsIso (CategoryTheory.eId SSet i₀) :=
    (CoherentNervePathFiltration.Path.thickPathSelfEIdIso i₀).isIso_hom
  apply (cancel_epi (CategoryTheory.eId SSet i₀)).1
  rw [← Category.assoc, G.map_id, F.map_id]
  have h := hobj i₀
  cases h
  rfl

/-- Evaluating `metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap` on an ordinary
localization vertex `ordinaryLocalizationVertex K` recovers `correctedQuotientDGVertex K`. -/
theorem metrizableEquivalenceForcingToCorrectedQuotientDG_on_ordinaryLocalizationVertex
    (K : ComplexCategory) :
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom.app (op ⦋0⦌)
        (ordinaryLocalizationVertex K) =
      correctedQuotientDGVertex K := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.app (op ⦋0⦌))
      metrizableEquivalenceForcingToCorrectedQuotientDG_triangle)
    (CategoryTheory.nerveEquiv.symm K)
  have h' :
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom.app (op ⦋0⦌)
          (ordinaryLocalizationVertex K) =
        metrizableComplexNerveToCorrectedQuotientDG.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm K) := by
    simpa only [ordinaryLocalizationVertex,
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap, ObjectProperty.homMk_hom,
      NatTrans.comp_app, ConcreteCategory.comp_apply] using h
  exact h'.trans (metrizableComplexNerveToCorrectedQuotientDG_on_vertex K)

/-- Reduction of the bicategorical equivalence between the coefficient-changed original
enriched Hom Kan complex `originalCoefficientDGMappingSSet K L` and the right mapping space
of `originalCoefficientDGQCat` to `rightMappingCubeProjRightQCatMap`. -/
theorem originalCoefficientDG_enrichedHom_rightMapping_isBicategoricalEquivalence
    (K L : ComplexCategory)
    (hproj : IsBicategoricalEquivalence
      (CoherentNerveMappingComparison.rightMappingCubeProjRightQCatMap
        OriginalCoefficientDGSimplicialCategory
        (originalCoefficientDGObject K) (originalCoefficientDGObject L))) :
    IsBicategoricalEquivalence
      (CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap
        OriginalCoefficientDGSimplicialCategory
        (originalCoefficientDGObject K) (originalCoefficientDGObject L)) := by
  open CoherentNerveMappingComparison in
  exact coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence_of_projRight
    OriginalCoefficientDGSimplicialCategory
    (originalCoefficientDGObject K) (originalCoefficientDGObject L) hproj

/-- Reduction of the bicategorical equivalence between the corrected Drinfeld quotient enriched
Hom Kan complex `correctedQuotientDGMappingSSet K L` and the right mapping space of
`correctedQuotientDGQCat` to `rightMappingCubeProjRightQCatMap`. -/
theorem correctedQuotientDG_enrichedHom_rightMapping_isBicategoricalEquivalence
    (K L : ComplexCategory)
    (hproj : IsBicategoricalEquivalence
      (CoherentNerveMappingComparison.rightMappingCubeProjRightQCatMap
        CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject K) (correctedQuotientDGObject L))) :
    IsBicategoricalEquivalence
      (CoherentNerveMappingComparison.coherentArrowRightMappingSpaceQCatMap
        CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject K) (correctedQuotientDGObject L)) := by
  open CoherentNerveMappingComparison in
  exact coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence_of_projRight
    CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGObject K) (correctedQuotientDGObject L) hproj

/-- Unconditional strict isomorphism in `Cat` between the homotopy category of the corrected
Drinfeld quotient enriched Hom Kan complex and the homotopy category of the right mapping space
of `correctedQuotientDGQCat`. -/
def correctedQuotientDG_enrichedHom_rightMapping_hoFunctor_iso
    (K L : ComplexCategory) :
    SSet.hoFunctor.obj
        (correctedQuotientDGObject K ⟶[SSet] correctedQuotientDGObject L) ≅
      SSet.hoFunctor.obj
        (rightMappingSpace (CategoryTheory.SimplicialNerve CorrectedQuotientDGSimplicialCategory)
          (correctedQuotientDGVertex K) (correctedQuotientDGVertex L)) :=
  CoherentNerveMappingComparison.coherentArrowRightMappingSpaceMap_hoFunctor_iso
    CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGObject K) (correctedQuotientDGObject L)

/-! ## Section 3: Homotopy-category localization comparison for `correctedQuotientDGQCat` -/

/-- The corrected Drinfeld quotient bundled as a relative infinity functor from bounded
complexes. -/
def metrizableCorrectedQuotientRelativeInfinityFunctor :
    RelativeInfinityFunctor ComplexCategory relativeCategory
      correctedQuotientDGQCat where
  map := metrizableComplexNerveToCorrectedQuotientDG
  map_weakEquivalence f hf :=
    metrizableComplexNerveToCorrectedQuotientDG_generatedIsEquivalence f hf

/-- The induced functor from bounded complexes to the homotopy category of
`correctedQuotientDGQCat`. -/
def metrizableCorrectedQuotientHomotopyFunctor :
    CategoryTheory.Functor ComplexCategory
      (SSet.hoFunctor.obj correctedQuotientDGQCat.obj) :=
  metrizableCorrectedQuotientRelativeInfinityFunctor.homotopyFunctor

/-- The ordinary localization followed by the Drinfeld quotient comparison, bundled as a
relative infinity functor. -/
def metrizableOrdinaryToCorrectedQuotientRelativeInfinityFunctor :
    RelativeInfinityFunctor ComplexCategory relativeCategory
      correctedQuotientDGQCat where
  map := metrizableEquivalenceForcingMap ≫
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom
  map_weakEquivalence f hf :=
    (metrizableEquivalenceForcingMap_generated f hf).map
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom

/-- Strict identification of the composite and direct relative infinity functors into
`correctedQuotientDGQCat`. -/
theorem metrizableOrdinaryToCorrectedQuotientRelativeInfinityFunctor_eq :
    metrizableOrdinaryToCorrectedQuotientRelativeInfinityFunctor =
      metrizableCorrectedQuotientRelativeInfinityFunctor := by
  rw [RelativeInfinityFunctor.mk.injEq]
  exact metrizableEquivalenceForcingToCorrectedQuotientDG_triangle

/-- The homotopy functors satisfy the strict comparison triangle. -/
theorem metrizableEquivalenceForcingToCorrectedQuotientDG_homotopyFunctor_triangle :
    metrizableEquivalenceForcingHomotopyFunctor ⋙
        (SSet.hoFunctor.map
          metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor =
      metrizableCorrectedQuotientHomotopyFunctor := by
  calc
    _ = metrizableOrdinaryToCorrectedQuotientRelativeInfinityFunctor.homotopyFunctor := rfl
    _ = _ := congrArg RelativeInfinityFunctor.homotopyFunctor
      metrizableOrdinaryToCorrectedQuotientRelativeInfinityFunctor_eq

/-- The canonical comparison functor from the corrected bounded derived category to the
homotopy category of `correctedQuotientDGQCat`. -/
def metrizableCorrectedDerivedToCorrectedQuotientHomotopy :
    CategoryTheory.Functor (DboundedWithCycles MetrizableLCA.{0})
      (SSet.hoFunctor.obj correctedQuotientDGQCat.obj) :=
  metrizableCorrectedDerivedToEquivalenceForcingHomotopy ⋙
    (SSet.hoFunctor.map
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor

/-- Canonical factorization of `metrizableCorrectedQuotientHomotopyFunctor` through the
corrected bounded derived category. -/
noncomputable def metrizableCorrectedDerivedToCorrectedQuotientHomotopy_fac :
    DboundedWithCycles.localization MetrizableLCA.{0} ⋙
        metrizableCorrectedDerivedToCorrectedQuotientHomotopy ≅
      metrizableCorrectedQuotientHomotopyFunctor :=
  ((eqToIso (Functor.assoc
      (DboundedWithCycles.localization MetrizableLCA.{0})
      metrizableCorrectedDerivedToEquivalenceForcingHomotopy
      (SSet.hoFunctor.map
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor)).symm.trans
    (Functor.isoWhiskerRight
      metrizableCorrectedDerivedToEquivalenceForcingHomotopy_fac
      (SSet.hoFunctor.map
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor)).trans
    (eqToIso metrizableEquivalenceForcingToCorrectedQuotientDG_homotopyFunctor_triangle)

/-- The derived comparison into `ho(correctedQuotientDGQCat)` is an equivalence if and only if
the ordinary-to-Drinfeld map induces an equivalence on homotopy categories. -/
theorem metrizableCorrectedDerivedToCorrectedQuotientHomotopy_isEquivalence_iff :
    metrizableCorrectedDerivedToCorrectedQuotientHomotopy.IsEquivalence ↔
      (SSet.hoFunctor.map
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor.IsEquivalence := by
  have _ : metrizableCorrectedDerivedToEquivalenceForcingHomotopy.IsEquivalence :=
    metrizableCorrectedDerivedToEquivalenceForcingHomotopy_isEquivalence_direct
  constructor
  · intro h
    dsimp only [metrizableCorrectedDerivedToCorrectedQuotientHomotopy] at h
    have _ : (metrizableCorrectedDerivedToEquivalenceForcingHomotopy ⋙
        (SSet.hoFunctor.map
          metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor).IsEquivalence :=
      h
    exact CategoryTheory.Functor.isEquivalence_of_comp_left
      metrizableCorrectedDerivedToEquivalenceForcingHomotopy
      (SSet.hoFunctor.map
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor
  · intro h
    have _ : (SSet.hoFunctor.map
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor.IsEquivalence := h
    dsimp only [metrizableCorrectedDerivedToCorrectedQuotientHomotopy]
    infer_instance

/-- A bicategorical equivalence `metrizableEquivalenceForcingQCat ⟶ correctedQuotientDGQCat`
yields an equivalence between the corrected bounded derived category and
`ho(correctedQuotientDGQCat)`. -/
noncomputable def metrizableCorrectedDerivedCorrectedQuotientHomotopyEquivalence
    (h : IsBicategoricalEquivalence
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap) :
    DboundedWithCycles MetrizableLCA.{0} ≌
      SSet.hoFunctor.obj correctedQuotientDGQCat.obj := by
  haveI : (SSet.hoFunctor.map
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence h
  haveI : metrizableCorrectedDerivedToCorrectedQuotientHomotopy.IsEquivalence :=
    metrizableCorrectedDerivedToCorrectedQuotientHomotopy_isEquivalence_iff.2 inferInstance
  exact metrizableCorrectedDerivedToCorrectedQuotientHomotopy.asEquivalence

/-- The mapping-localization property for `correctedQuotientDGQCat` is equivalent to
bicategorical equivalence of `metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap`. -/
theorem metrizableCorrectedQuotientMappingLocalizationProperty_iff_bicategoricalEquivalence :
    MetrizableCorrectedQuotientMappingLocalizationProperty ↔
      IsBicategoricalEquivalence
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap := by
  constructor
  · exact metrizableEquivalenceForcingToCorrectedQuotientDG_isBicategoricalEquivalence
  · intro h
    change MappingQuasicategoryLocalizationProperty
      (relativeNerveEdgeMarking relativeCategory)
      metrizableComplexNerveToCorrectedQuotientDGQCatMap
    have htri : metrizableEquivalenceForcingQCatMap ≫
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap =
        metrizableComplexNerveToCorrectedQuotientDGQCatMap := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact metrizableEquivalenceForcingToCorrectedQuotientDG_triangle
    rw [← htri]
    exact MappingQuasicategoryLocalizationProperty.postcomp_of_bicategoricalEquivalence
      (relativeNerveEdgeMarking relativeCategory)
      metrizableEquivalenceForcingQCatMap
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
      metrizableEquivalenceForcingMappingLocalizationProperty_direct h

/-! ## Section 4: Upgrading `annihilatingEnrichedFunctorCategoryEquivalence` to coherent nerves -/

section EnrichedToCoherentNerve

open QuotientDoldKanMonoidal

variable (D : Type 1) [EnrichedCategory QuotientDGChain D]

/-- Transport through Dold--Kan to a simplicial-module-enriched category. -/
abbrev quotientTargetSimpModCategory :=
  TransportEnrichment quotientModuleDoldKanEquivalence.inverse D

@[implicit_reducible]
noncomputable instance quotientTargetSimpModEnrichment :
    EnrichedCategory CorrectedQuotientDGSimp (quotientTargetSimpModCategory D) :=
  inferInstance

/-- Opposite simplicial-module-enriched target category matching geometric orientation. -/
abbrev quotientTargetSimpModCategoryOp :=
  (quotientTargetSimpModCategory D)ᵒᵖ

@[implicit_reducible]
noncomputable instance quotientTargetSimpModOpEnrichment :
    EnrichedCategory CorrectedQuotientDGSimp (quotientTargetSimpModCategoryOp D) :=
  inferInstance

/-- Underlying `SSet`-enriched target category obtained by forgetting module structure. -/
abbrev quotientTargetSSetEnrichedCategory :=
  TransportEnrichment quotientCoefficientSimplicialForget
    (quotientTargetSimpModCategoryOp D)

@[implicit_reducible]
noncomputable instance quotientTargetSSetEnrichment :
    EnrichedCategory SSet.{1} (quotientTargetSSetEnrichedCategory D) :=
  inferInstance

/-- Underlying simplicial category of a `QuotientDGChain`-enriched target `D`. -/
abbrev quotientTargetSimplicialCategory :=
  ForgetEnrichment SSet.{1} (quotientTargetSSetEnrichedCategory D)

noncomputable instance quotientTargetSimplicialCategoryStructure :
    SimplicialCategory (quotientTargetSimplicialCategory D) :=
  inferInstance

variable {D}

/-- Transport a `QuotientDGChain`-enriched functor out of `CorrectedQuotientDGCategory` to a
simplicially enriched functor out of `CorrectedQuotientDGSimplicialCategory`. -/
noncomputable def quotientDGEnrichedFunctorToSimplicial
    (G : EnrichedFunctor QuotientDGChain CorrectedQuotientDGCategory D) :
    EnrichedFunctor SSet
      CorrectedQuotientDGSimplicialCategory
      (quotientTargetSimplicialCategory D) :=
  (EnrichedFunctor.transport quotientCoefficientSimplicialForget
    (EnrichedFunctor.op
      (EnrichedFunctor.transport quotientModuleDoldKanEquivalence.inverse G)) :
    EnrichedFunctor SSet
      CorrectedQuotientDGSSetEnrichedCategory
      (quotientTargetSSetEnrichedCategory D))

/-- Transport a `QuotientDGChain`-enriched functor out of `OriginalCoefficientDGCategory` to a
simplicially enriched functor out of `OriginalCoefficientDGSimplicialCategory`. -/
noncomputable def originalDGEnrichedFunctorToSimplicial
    (F : EnrichedFunctor QuotientDGChain OriginalCoefficientDGCategory D) :
    EnrichedFunctor SSet
      OriginalCoefficientDGSimplicialCategory
      (quotientTargetSimplicialCategory D) :=
  (EnrichedFunctor.transport quotientCoefficientSimplicialForget
    (EnrichedFunctor.op
      (EnrichedFunctor.transport quotientModuleDoldKanEquivalence.inverse F)) :
    EnrichedFunctor SSet
      OriginalCoefficientDGSSetEnrichedCategory
      (quotientTargetSSetEnrichedCategory D))

/-- Coherent-nerve map induced by a `QuotientDGChain`-enriched functor out of the corrected
Drinfeld quotient. -/
def quotientDGEnrichedFunctorToCoherentNerve
    (G : EnrichedFunctor QuotientDGChain CorrectedQuotientDGCategory D) :
    correctedQuotientDGQCat.obj ⟶
      CategoryTheory.SimplicialNerve (quotientTargetSimplicialCategory D) :=
  simplicialNerveMap (quotientDGEnrichedFunctorToSimplicial G)

/-- Coherent-nerve map induced by a `QuotientDGChain`-enriched functor out of the
coefficient-changed original DG category. -/
def originalDGEnrichedFunctorToCoherentNerve
    (F : EnrichedFunctor QuotientDGChain OriginalCoefficientDGCategory D) :
    originalCoefficientDGQCat.obj ⟶
      CategoryTheory.SimplicialNerve (quotientTargetSimplicialCategory D) :=
  simplicialNerveMap (originalDGEnrichedFunctorToSimplicial F)

/-- Precomposing a coherent-nerve map out of the corrected quotient with the zero-word
inclusion agrees strictly with the coherent-nerve map of its chain-level restriction. -/
theorem quotientDGChainFunctor_coherentNerve_precomp
    (G : EnrichedFunctor QuotientDGChain CorrectedQuotientDGCategory D) :
    originalToCorrectedQuotientDGHomotopyCoherentNerve ≫
        quotientDGEnrichedFunctorToCoherentNerve G =
      originalDGEnrichedFunctorToCoherentNerve
        (EnrichedFunctor.comp QuotientDGChain originalToCorrectedQuotientDGChain G) := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro H
  change EnrichedFunctor.comp SSet
      (EnrichedFunctor.comp SSet H originalToCorrectedQuotientDGSimplicialCategory)
      (quotientDGEnrichedFunctorToSimplicial G) =
    EnrichedFunctor.comp SSet H (originalDGEnrichedFunctorToSimplicial
      (EnrichedFunctor.comp QuotientDGChain originalToCorrectedQuotientDGChain G))
  let L := EnrichedFunctor.comp SSet
    (EnrichedFunctor.comp SSet H originalToCorrectedQuotientDGSimplicialCategory)
    (quotientDGEnrichedFunctorToSimplicial G)
  let R := EnrichedFunctor.comp SSet H (originalDGEnrichedFunctorToSimplicial
    (EnrichedFunctor.comp QuotientDGChain originalToCorrectedQuotientDGChain G))
  change L = R
  have hobj : ∀ i, L.obj i = R.obj i := fun _ ↦ rfl
  apply EnrichedFunctor.ext SSet hobj
  intro i j
  simp only [eqToHom_refl, Category.comp_id]
  change (H.map i j ≫ originalToCorrectedQuotientDGSimplicialCategory.map _ _) ≫
      (quotientDGEnrichedFunctorToSimplicial G).map _ _ =
    H.map i j ≫ (originalDGEnrichedFunctorToSimplicial
      (EnrichedFunctor.comp QuotientDGChain originalToCorrectedQuotientDGChain G)).map _ _
  rw [Category.assoc]
  congr 1
  change quotientCoefficientSimplicialForget.map
      (quotientModuleDoldKanEquivalence.inverse.map (originalToCorrectedQuotientDGChain.map _ _)) ≫
      quotientCoefficientSimplicialForget.map
        (quotientModuleDoldKanEquivalence.inverse.map (G.map _ _)) =
    quotientCoefficientSimplicialForget.map
      (quotientModuleDoldKanEquivalence.inverse.map
        (originalToCorrectedQuotientDGChain.map _ _ ≫ G.map _ _))
  rw [← Functor.map_comp, ← Functor.map_comp]

end EnrichedToCoherentNerve

end DrinfeldWord
end MetrizableBoundedComplexes
end LeanLCAExactChallenge.Infinity
