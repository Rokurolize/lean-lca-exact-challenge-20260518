/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparisonBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRelativePrecomp
import LeanLCAExactChallenge.Infinity.MetrizableDGMappingConeFunctor

/-!
# Chain-homotopy localization of bounded metrizable complexes (Lurie HA 1.3.4.5)

This module constructs the ordinary equivalence-forcing localization
`chainHomotopyLocalizationQCat` of `nerve ComplexCategory` at chain homotopy equivalences,
builds the canonical comparison map
`chainHomotopyLocalizationToDirectDGQCatMap : chainHomotopyLocalizationQCat ⟶
directDGHomotopyCoherentNerveQCat`, and develops the functorial mapping-cylinder machinery
in `ComplexCategory`:

1. Defines `chainHomotopyRelativeCategory : RelativeCategoryData ComplexCategory`, proves
   unconditionally that `chainHomotopyLocalizationQCat` satisfies
   `MappingQuasicategoryLocalizationProperty` at `chainHomotopyEquivalenceEdgeMarking`,
   constructs `chainHomotopyLocalizationToDirectDGQCatMap`, proves essential surjectivity,
   and reduces all of Obligation A (`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`
   and `MetrizableDirectDGMappingLocalizationProperty`) to complex-indexed left-mapping-space
   equivalences of `chainHomotopyLocalizationToDirectDGQCatMap`.
2. Constructs the explicit functorial cylinder `dgCylinder K = dgMappingConeObject
   (biprod.lift (-𝟙 K) (𝟙 K))` in `ComplexCategory`, together with inclusions
   `dgCylinderInl`, `dgCylinderInr`, projection `dgCylinderProj`, homotopy-detection
   universal property `dgCylinderDesc`, and proofs that `dgCylinderProj`, `dgCylinderInl`,
   and `dgCylinderInr` are chain homotopy equivalences.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Simplicial
open LeanLCAExactChallenge.Infinity
open scoped Bicategory MonoidalCategory

/-! ## Section 1: Ordinary chain-homotopy localization and comparison to `directDGHomotopyCoherentNerveQCat` -/

/-- The morphism property of chain homotopy equivalences in `ComplexCategory`. -/
def chainHomotopyEquivalencesProp : MorphismProperty ComplexCategory :=
  fun _ _ f ↦
    HomologicalComplex.homotopyEquivalences MetrizableLCA (ComplexShape.up ℤ)
      ((BoundedComplexCategory.ι MetrizableLCA).map f)

instance chainHomotopyEquivalencesProp_isMultiplicative :
    chainHomotopyEquivalencesProp.IsMultiplicative where
  id_mem K := ⟨HomotopyEquiv.refl _, by simp⟩
  comp_mem f g hf hg := by
    obtain ⟨ef, hfe⟩ := hf
    obtain ⟨eg, hge⟩ := hg
    refine ⟨ef.trans eg, ?_⟩
    rw [Functor.map_comp, ← hfe, ← hge]
    rfl

/-- The ordinary relative category of bounded complexes with chain homotopy equivalences. -/
def chainHomotopyRelativeCategory : RelativeCategoryData ComplexCategory where
  weakEquivalences := chainHomotopyEquivalencesProp
  isMultiplicative := inferInstance

/-- The relative nerve marking of `chainHomotopyRelativeCategory` is definitionally
`chainHomotopyEquivalenceEdgeMarking`. -/
theorem relativeNerveEdgeMarking_chainHomotopy_eq :
    relativeNerveEdgeMarking chainHomotopyRelativeCategory =
      chainHomotopyEquivalenceEdgeMarking := by
  rfl

/-- The ordinary equivalence-forcing presentation for chain homotopy equivalences. -/
abbrev chainHomotopyLocalizationPresentation : SSet.{1} :=
  chainHomotopyRelativeCategory.equivalenceForcingPresentation

/-- The ordinary equivalence-forcing quasicategory localization at chain homotopy equivalences. -/
def chainHomotopyLocalizationQCat : SSet.QCat.{1} :=
  chainHomotopyRelativeCategory.equivalenceForcingQCat

/-- The canonical map `nerve ComplexCategory ⟶ chainHomotopyLocalizationQCat.obj`. -/
def chainHomotopyLocalizationMap :
    CategoryTheory.nerve ComplexCategory ⟶ chainHomotopyLocalizationQCat.obj :=
  chainHomotopyRelativeCategory.equivalenceForcingMap

/-- Bundled `QCat` localization map at chain homotopy equivalences. -/
def chainHomotopyLocalizationQCatMap :
    metrizableComplexNerveQCat ⟶ chainHomotopyLocalizationQCat :=
  ObjectProperty.homMk chainHomotopyLocalizationMap

/-- `chainHomotopyLocalizationMap` inverts `chainHomotopyEquivalenceEdgeMarking`. -/
theorem chainHomotopyLocalizationMap_invertsMarkedEdges :
    InvertsMarkedEdges chainHomotopyEquivalenceEdgeMarking chainHomotopyLocalizationMap :=
  chainHomotopyRelativeCategory.equivalenceForcingMap_invertsMarkedEdges

/-- **Unconditional mapping-quasicategory localization property** of
`chainHomotopyLocalizationQCat` at `chainHomotopyEquivalenceEdgeMarking`. -/
theorem chainHomotopyLocalization_mappingLocalizationProperty :
    MappingQuasicategoryLocalizationProperty
      chainHomotopyEquivalenceEdgeMarking
      chainHomotopyLocalizationQCatMap where
  inverts := chainHomotopyLocalizationMap_invertsMarkedEdges
  universal Q := by
    have hrlp : (MorphismProperty.monomorphisms SSet.{1}).rlp
        (chainHomotopyRelativeCategory.equivalenceForcingPresentationMappingComparison Q) :=
      chainHomotopyRelativeCategory.equivalenceForcingPresentationMappingComparison_mem_monomorphisms_rlp
        Q (fun _ ↦ @intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers
          Q.obj Q.property (@hasAllSpecialLeftHornFillers_direct Q.obj Q.property))
    let presQCat :
        internalHomQCat chainHomotopyLocalizationPresentation Q.obj
            (@quasicategory_ihom chainHomotopyLocalizationPresentation Q.obj Q.property) ⟶
          relativeInternalHomQCat chainHomotopyEquivalenceEdgeMarking Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory
              (CategoryTheory.nerve ComplexCategory) Q.obj Q.property
              chainHomotopyEquivalenceEdgeMarking) :=
      ObjectProperty.homMk
        (chainHomotopyRelativeCategory.equivalenceForcingPresentationMappingComparison Q)
    have hpres : IsBicategoricalEquivalence presQCat :=
      monoRLP_isBicategoricalEquivalence presQCat hrlp
    let preQCat :
        internalHomQCat chainHomotopyLocalizationQCat.obj Q.obj
            (@quasicategory_ihom chainHomotopyLocalizationQCat.obj Q.obj Q.property) ⟶
          internalHomQCat chainHomotopyLocalizationPresentation Q.obj
            (@quasicategory_ihom chainHomotopyLocalizationPresentation Q.obj Q.property) :=
      ObjectProperty.homMk
        (internalHomPrecomp chainHomotopyRelativeCategory.toEquivalenceForcingQCat Q.obj)
    have hpre : IsBicategoricalEquivalence preQCat :=
      toInnerFibrantReplacement_precomp_isBicategoricalEquivalence
        chainHomotopyLocalizationPresentation Q
    have hfac :
        preQCat ≫ presQCat =
          ObjectProperty.homMk
            (internalHomPrecompToRelative chainHomotopyEquivalenceEdgeMarking
              chainHomotopyLocalizationQCatMap.hom Q.obj
              chainHomotopyLocalizationMap_invertsMarkedEdges) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact chainHomotopyRelativeCategory.toEquivalenceForcingQCat_precomp_comp_presentationMappingComparison Q
    refine ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional
      chainHomotopyEquivalenceEdgeMarking
      chainHomotopyLocalizationQCatMap Q
      chainHomotopyLocalizationMap_invertsMarkedEdges ?_⟩
    rw [← hfac]
    exact hpre.comp hpres

/-- Presentation-level comparison map from `chainHomotopyLocalizationPresentation` to
`directDGHomotopyCoherentNerve`. -/
def chainHomotopyLocalizationPresentationToDirectDG :
    chainHomotopyLocalizationPresentation ⟶ directDGHomotopyCoherentNerve :=
  let extOf (a : WeakEquivalenceArrow ComplexCategory chainHomotopyRelativeCategory) :
      EquivalenceIntervalExtension
        ((CategoryTheory.nerve.edgeMk a.hom).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve) := by
    have he : EdgeIsEquivalence
        ((CategoryTheory.nerve.edgeMk a.hom).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve) := by
      have h1 := metrizableComplexNerveToDirectDGHomotopyCoherentNerve_invertsChainHomotopyEquivalences
        (CategoryTheory.nerve.edgeMk a.hom).edge ⟨a.source, a.target, a.hom, a.weak, rfl⟩
      have h2 := h1.castEndpoints
        (congrArg (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌))
          (CategoryTheory.nerve.edgeMk a.hom).src_eq).symm
        (congrArg (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌))
          (CategoryTheory.nerve.edgeMk a.hom).tgt_eq).symm
      have heq' : SSet.Edge.castEndpoints
            (congrArg (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌))
              (CategoryTheory.nerve.edgeMk a.hom).src_eq).symm
            (congrArg (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌))
              (CategoryTheory.nerve.edgeMk a.hom).tgt_eq).symm
            ((SSet.Edge.mk' (CategoryTheory.nerve.edgeMk a.hom).edge).map
              metrizableComplexNerveToDirectDGHomotopyCoherentNerve) =
          (CategoryTheory.nerve.edgeMk a.hom).map
            metrizableComplexNerveToDirectDGHomotopyCoherentNerve := by
        apply SSet.Edge.ext
        simp [SSet.Edge.castEndpoints_edge]
      rwa [heq'] at h2
    exact equivalenceIntervalExtensionOfEdgeIsEquivalence _ he
  pushout.desc
    metrizableComplexNerveToDirectDGHomotopyCoherentNerve
    (Sigma.desc fun a ↦ (extOf a).map)
    (by
      apply Sigma.hom_ext
      intro a
      rw [← Category.assoc, ← Category.assoc]
      have hL : Sigma.ι (chainHomotopyRelativeCategory.weakIntervalFamily) a ≫
            chainHomotopyRelativeCategory.weakIntervalsToNerve =
          chainHomotopyRelativeCategory.weakArrowSimplex a :=
        Sigma.ι_comp_desc _ a
      have hR : Sigma.ι (chainHomotopyRelativeCategory.weakIntervalFamily) a ≫
            chainHomotopyRelativeCategory.weakIntervalsToEquivalences =
          equivalenceIntervalInclusion.{1} ≫
            Sigma.ι (chainHomotopyRelativeCategory.weakEquivalenceFamily) a :=
        Sigma.ι_comp_desc _ a
      rw [hL, hR, Category.assoc, Sigma.ι_comp_desc]
      have hres := (extOf a).restrict
      rw [hres]
      apply SSet.yonedaEquiv.injective
      simp [RelativeCategoryData.weakArrowSimplex, SSet.yonedaEquiv_comp, SSet.Edge.map_edge])

/-- Strict presentation-level triangle. -/
@[reassoc]
theorem chainHomotopyLocalizationPresentationToDirectDG_triangle :
    chainHomotopyRelativeCategory.toEquivalenceForcingPresentation ≫
        chainHomotopyLocalizationPresentationToDirectDG =
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve :=
  pushout.inl_desc _ _ _

/-- Canonical comparison map `chainHomotopyLocalizationQCat.obj ⟶ directDGHomotopyCoherentNerve`
obtained by extending across the inner-anodyne replacement. -/
def chainHomotopyLocalizationToDirectDG :
    chainHomotopyLocalizationQCat.obj ⟶ directDGHomotopyCoherentNerve :=
  Classical.choose (exists_extension_of_innerAnodyne
    chainHomotopyRelativeCategory.toEquivalenceForcingQCat_innerAnodyne
    chainHomotopyLocalizationPresentationToDirectDG)

/-- Restricting `chainHomotopyLocalizationToDirectDG` to the presentation recovers
`chainHomotopyLocalizationPresentationToDirectDG`. -/
@[reassoc]
theorem chainHomotopyLocalizationToDirectDG_restrict :
    chainHomotopyRelativeCategory.toEquivalenceForcingQCat ≫
        chainHomotopyLocalizationToDirectDG =
      chainHomotopyLocalizationPresentationToDirectDG :=
  Classical.choose_spec (exists_extension_of_innerAnodyne
    chainHomotopyRelativeCategory.toEquivalenceForcingQCat_innerAnodyne
    chainHomotopyLocalizationPresentationToDirectDG)

/-- Bundled `QCat` comparison map `chainHomotopyLocalizationQCat ⟶ directDGHomotopyCoherentNerveQCat`. -/
def chainHomotopyLocalizationToDirectDGQCatMap :
    chainHomotopyLocalizationQCat ⟶ directDGHomotopyCoherentNerveQCat :=
  ObjectProperty.homMk chainHomotopyLocalizationToDirectDG

/-- Strict triangle `chainHomotopyLocalizationMap ≫ chainHomotopyLocalizationToDirectDG =
metrizableComplexNerveToDirectDGHomotopyCoherentNerve`. -/
@[reassoc]
theorem chainHomotopyLocalizationToDirectDG_triangle :
    chainHomotopyLocalizationMap ≫ chainHomotopyLocalizationToDirectDG =
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve := by
  change (chainHomotopyRelativeCategory.toEquivalenceForcingPresentation ≫
      chainHomotopyRelativeCategory.toEquivalenceForcingQCat) ≫
      chainHomotopyLocalizationToDirectDG = _
  rw [Category.assoc, chainHomotopyLocalizationToDirectDG_restrict,
    chainHomotopyLocalizationPresentationToDirectDG_triangle]

/-- Bundled `QCat` strict triangle. -/
theorem chainHomotopyLocalizationToDirectDGQCat_triangle :
    chainHomotopyLocalizationQCatMap ≫ chainHomotopyLocalizationToDirectDGQCatMap =
      metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact chainHomotopyLocalizationToDirectDG_triangle

/-- **Exact 2-of-3 reduction of Lurie HA 1.3.4.5**:
`metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap` is a mapping-quasicategory
localization at chain homotopy equivalences if and only if
`chainHomotopyLocalizationToDirectDGQCatMap` is a bicategorical equivalence. -/
theorem chainHomotopyLocalizationProperty_iff_comparisonIsEquivalence :
    MappingQuasicategoryLocalizationProperty
        chainHomotopyEquivalenceEdgeMarking
        metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap ↔
      IsBicategoricalEquivalence chainHomotopyLocalizationToDirectDGQCatMap := by
  constructor
  · intro hloc
    exact mappingLocalizationTriangleUniqueness
      chainHomotopyEquivalenceEdgeMarking
      chainHomotopyLocalizationQCatMap
      metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap
      chainHomotopyLocalizationToDirectDGQCatMap
      chainHomotopyLocalizationToDirectDGQCat_triangle
      chainHomotopyLocalization_mappingLocalizationProperty
      hloc
  · intro heq
    rw [← chainHomotopyLocalizationToDirectDGQCat_triangle]
    exact MappingQuasicategoryLocalizationProperty.postcomp_of_bicategoricalEquivalence
      chainHomotopyEquivalenceEdgeMarking
      chainHomotopyLocalizationQCatMap
      chainHomotopyLocalizationToDirectDGQCatMap
      chainHomotopyLocalization_mappingLocalizationProperty
      heq

/-- The canonical vertex of `chainHomotopyLocalizationQCat` represented by a bounded complex. -/
def chainHomotopyLocalizationVertex (K : ComplexCategory) :
    chainHomotopyLocalizationQCat.obj _⦋0⦌ :=
  chainHomotopyLocalizationMap.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm K)

/-- `chainHomotopyLocalizationMap` is bijective on `0`-simplices. -/
theorem chainHomotopyLocalizationMap_vertex_bijective :
    Function.Bijective (chainHomotopyLocalizationMap.app (op ⦋0⦌)) := by
  change Function.Bijective (fun x ↦
    chainHomotopyRelativeCategory.toEquivalenceForcingQCat.app (op ⦋0⦌)
      (chainHomotopyRelativeCategory.toEquivalenceForcingPresentation.app (op ⦋0⦌) x))
  exact (innerAnodyne_vertex_bijective
    chainHomotopyRelativeCategory.toEquivalenceForcingQCat_innerAnodyne).comp
      chainHomotopyRelativeCategory.toEquivalenceForcingPresentation_vertex_bijective

/-- Bounded complexes index the vertices of `chainHomotopyLocalizationQCat` bijectively. -/
theorem chainHomotopyLocalizationVertex_bijective :
    Function.Bijective chainHomotopyLocalizationVertex :=
  chainHomotopyLocalizationMap_vertex_bijective.comp CategoryTheory.nerveEquiv.symm.bijective

/-- `chainHomotopyLocalizationToDirectDGQCatMap` is essentially surjective on homotopy categories. -/
theorem chainHomotopyLocalizationToDirectDG_essSurj :
    (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.EssSurj := by
  have hcomp :
      (SSet.hoFunctor.map
        (chainHomotopyLocalizationMap ≫ chainHomotopyLocalizationToDirectDG)).toFunctor.EssSurj := by
    rw [chainHomotopyLocalizationToDirectDG_triangle]
    exact metrizableComplexNerveToDirectDGHomotopyCoherentNerve_essSurj
  rw [SSet.hoFunctor.map_comp] at hcomp
  refine ⟨fun Y ↦ ?_⟩
  have : ((SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor ⋙
      (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDG).toFunctor).EssSurj := hcomp
  exact ⟨(SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor.obj
    (((SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor ⋙
      (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDG).toFunctor).objPreimage Y),
    ⟨((SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor ⋙
      (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDG).toFunctor).objObjPreimageIso Y⟩⟩

/-- Complex-indexed left-mapping-space reduction of Lurie HA 1.3.4.5 and all of Obligation A. -/
theorem chainHomotopyLocalizationProperty_of_complexLeftMappingEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap chainHomotopyLocalizationToDirectDGQCatMap
          (chainHomotopyLocalizationVertex K) (chainHomotopyLocalizationVertex L))) :
    MappingQuasicategoryLocalizationProperty
      chainHomotopyEquivalenceEdgeMarking
      metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap := by
  rw [chainHomotopyLocalizationProperty_iff_comparisonIsEquivalence]
  apply leftMappingSpaceRecognition
    chainHomotopyLocalizationToDirectDGQCatMap
    chainHomotopyLocalizationToDirectDG_essSurj
  intro x y
  obtain ⟨K, rfl⟩ := chainHomotopyLocalizationVertex_bijective.surjective x
  obtain ⟨L, rfl⟩ := chainHomotopyLocalizationVertex_bijective.surjective y
  exact hlocal K L

/-! ## Section 2: Explicit functorial cylinder in `ComplexCategory` -/

/-- The explicit cylinder object `HomologicalComplex.cylinder K.obj` retained in `ComplexCategory`. -/
def dgCylinder (K : ComplexCategory) : ComplexCategory :=
  ⟨HomologicalComplex.cylinder K.obj, boundedCochainComplex_cylinder MetrizableLCA.{0} K.property⟩

@[simp]
theorem dgCylinder_obj (K : ComplexCategory) :
    (dgCylinder K).obj = HomologicalComplex.cylinder K.obj :=
  rfl

/-- The left endpoint inclusion `ι₀ : K ⟶ Cyl(K)`. -/
def dgCylinderInl (K : ComplexCategory) : K ⟶ dgCylinder K :=
  (BoundedComplexCategory.ι MetrizableLCA.{0}).preimage (HomologicalComplex.cylinder.ι₀ K.obj)

@[simp]
theorem boundedInclusion_map_dgCylinderInl (K : ComplexCategory) :
    (BoundedComplexCategory.ι MetrizableLCA.{0}).map (dgCylinderInl K) =
      HomologicalComplex.cylinder.ι₀ K.obj :=
  Functor.map_preimage _ _

/-- The right endpoint inclusion `ι₁ : K ⟶ Cyl(K)`. -/
def dgCylinderInr (K : ComplexCategory) : K ⟶ dgCylinder K :=
  (BoundedComplexCategory.ι MetrizableLCA.{0}).preimage (HomologicalComplex.cylinder.ι₁ K.obj)

@[simp]
theorem boundedInclusion_map_dgCylinderInr (K : ComplexCategory) :
    (BoundedComplexCategory.ι MetrizableLCA.{0}).map (dgCylinderInr K) =
      HomologicalComplex.cylinder.ι₁ K.obj :=
  Functor.map_preimage _ _

/-- The canonical projection `π : Cyl(K) ⟶ K` collapsing the cylinder to `K`. -/
def dgCylinderProj (K : ComplexCategory) : dgCylinder K ⟶ K :=
  (BoundedComplexCategory.ι MetrizableLCA.{0}).preimage (HomologicalComplex.cylinder.π K.obj)

@[simp]
theorem boundedInclusion_map_dgCylinderProj (K : ComplexCategory) :
    (BoundedComplexCategory.ι MetrizableLCA.{0}).map (dgCylinderProj K) =
      HomologicalComplex.cylinder.π K.obj :=
  Functor.map_preimage _ _

@[simp]
theorem dgCylinderInl_comp_proj (K : ComplexCategory) :
    dgCylinderInl K ≫ dgCylinderProj K = 𝟙 K := by
  apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    boundedInclusion_map_dgCylinderInl, boundedInclusion_map_dgCylinderProj]
  exact HomologicalComplex.cylinder.ι₀_π K.obj

@[simp]
theorem dgCylinderInr_comp_proj (K : ComplexCategory) :
    dgCylinderInr K ≫ dgCylinderProj K = 𝟙 K := by
  apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    boundedInclusion_map_dgCylinderInr, boundedInclusion_map_dgCylinderProj]
  exact HomologicalComplex.cylinder.ι₁_π K.obj

/-- The cylinder projection `dgCylinderProj K : dgCylinder K ⟶ K` is a chain homotopy
equivalence. -/
theorem dgCylinderProj_isChainHomotopyEquivalence (K : ComplexCategory) :
    chainHomotopyEquivalencesProp (dgCylinderProj K) := by
  refine ⟨HomologicalComplex.cylinder.homotopyEquiv K.obj (fun j ↦ ⟨j - 1, by simp⟩), ?_⟩
  exact (boundedInclusion_map_dgCylinderProj K).symm

/-- The left cylinder inclusion `dgCylinderInl K : K ⟶ dgCylinder K` is a chain homotopy
equivalence. -/
theorem dgCylinderInl_isChainHomotopyEquivalence (K : ComplexCategory) :
    chainHomotopyEquivalencesProp (dgCylinderInl K) := by
  refine ⟨(HomologicalComplex.cylinder.homotopyEquiv K.obj (fun j ↦ ⟨j - 1, by simp⟩)).symm, ?_⟩
  exact (boundedInclusion_map_dgCylinderInl K).symm

/-- Universal property of `dgCylinder K`: any chain homotopy `H : ι.map f ~ ι.map g` induces a
morphism `dgCylinderDesc H : dgCylinder K ⟶ L` restricting to `f` on `ι₀` and `g` on `ι₁`. -/
def dgCylinderDesc {K L : ComplexCategory} {f g : K ⟶ L}
    (H : Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map g)) :
    dgCylinder K ⟶ L :=
  (BoundedComplexCategory.ι MetrizableLCA.{0}).preimage
    (HomologicalComplex.cylinder.desc
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map g) H)

@[simp]
theorem dgCylinderInl_comp_desc {K L : ComplexCategory} {f g : K ⟶ L}
    (H : Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map g)) :
    dgCylinderInl K ≫ dgCylinderDesc H = f := by
  apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
  rw [CategoryTheory.Functor.map_comp, boundedInclusion_map_dgCylinderInl, dgCylinderDesc,
    CategoryTheory.Functor.map_preimage]
  exact HomologicalComplex.cylinder.ι₀_desc _ _ H

@[simp]
theorem dgCylinderInr_comp_desc {K L : ComplexCategory} {f g : K ⟶ L}
    (H : Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map g)) :
    dgCylinderInr K ≫ dgCylinderDesc H = g := by
  apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
  rw [CategoryTheory.Functor.map_comp, boundedInclusion_map_dgCylinderInr, dgCylinderDesc,
    CategoryTheory.Functor.map_preimage]
  exact HomologicalComplex.cylinder.ι₁_desc _ _ H

/-- Any functor out of `ComplexCategory` that inverts chain homotopy equivalences sends
`dgCylinderInl K` and `dgCylinderInr K` to the same morphism. -/
theorem dgCylinder_map_inl_eq_map_inr {D : Type*} [Category* D]
    (F : ComplexCategory ⥤ D) (hF : chainHomotopyEquivalencesProp.IsInvertedBy F)
    (K : ComplexCategory) :
    F.map (dgCylinderInl K) = F.map (dgCylinderInr K) := by
  have : IsIso (F.map (dgCylinderProj K)) :=
    hF (dgCylinderProj K) (dgCylinderProj_isChainHomotopyEquivalence K)
  apply (cancel_mono (F.map (dgCylinderProj K))).1
  rw [← F.map_comp, ← F.map_comp, dgCylinderInl_comp_proj, dgCylinderInr_comp_proj]

/-- Any functor out of `ComplexCategory` that inverts chain homotopy equivalences identifies
chain-homotopic morphisms. -/
theorem map_eq_of_homotopy_of_inverts_chainHomotopyEquivalences {D : Type*} [Category* D]
    (F : ComplexCategory ⥤ D) (hF : chainHomotopyEquivalencesProp.IsInvertedBy F)
    {K L : ComplexCategory} {f g : K ⟶ L}
    (H : Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map g)) :
    F.map f = F.map g := by
  calc
    F.map f = F.map (dgCylinderInl K ≫ dgCylinderDesc H) := by rw [dgCylinderInl_comp_desc H]
    _ = F.map (dgCylinderInl K) ≫ F.map (dgCylinderDesc H) := F.map_comp _ _
    _ = F.map (dgCylinderInr K) ≫ F.map (dgCylinderDesc H) := by
          rw [dgCylinder_map_inl_eq_map_inr F hF K]
    _ = F.map (dgCylinderInr K ≫ dgCylinderDesc H) := (F.map_comp _ _).symm
    _ = F.map g := by rw [dgCylinderInr_comp_desc H]

/-! ## Section 3: Converse Dold--Kan edge extraction and homotopy-category equivalence -/

/-- Every `1`-simplex of `AlgebraicTopology.DoldKan.Γ₀.obj T` decomposes as
`doldKanGammaOneSimplex T x h` for explicit `x : T.X 0` and `h : T.X 1`. -/
theorem doldKanGammaOneSimplex_surjective
    (T : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (z : (AlgebraicTopology.DoldKan.Γ₀.obj T).obj (op ⦋1⦌)) :
    ∃ (x : T.X 0) (h : T.X 1), doldKanGammaOneSimplex T x h = z := by
  let sp := AlgebraicTopology.DoldKan.Γ₀.splitting T
  let p₀ : (AlgebraicTopology.DoldKan.Γ₀.obj T).obj (op ⦋1⦌) ⟶ sp.N 0 :=
    sp.desc (op ⦋1⦌) fun A ↦
      if h : A.1.unop.len = 0 then eqToHom (congrArg sp.N h) else 0
  let p₁ : (AlgebraicTopology.DoldKan.Γ₀.obj T).obj (op ⦋1⦌) ⟶ sp.N 1 :=
    sp.desc (op ⦋1⦌) fun A ↦
      if h : A.1.unop.len = 1 then eqToHom (congrArg sp.N h) else 0
  have hdecomp :
      p₀ ≫ sp.ι 0 ≫ (AlgebraicTopology.DoldKan.Γ₀.obj T).σ 0 + p₁ ≫ sp.ι 1 =
        𝟙 ((AlgebraicTopology.DoldKan.Γ₀.obj T).obj (op ⦋1⦌)) := by
    apply sp.hom_ext'
    intro A
    have hle : A.1.unop.len ≤ 1 := SimplexCategory.len_le_of_epi A.e
    have hp₀ : (sp.cofan (op ⦋1⦌)).inj A ≫ p₀ =
        if h : A.1.unop.len = 0 then eqToHom (congrArg sp.N h) else 0 :=
      sp.ι_desc (op ⦋1⦌) _ A
    have hp₁ : (sp.cofan (op ⦋1⦌)).inj A ≫ p₁ =
        if h : A.1.unop.len = 1 then eqToHom (congrArg sp.N h) else 0 :=
      sp.ι_desc (op ⦋1⦌) _ A
    rw [Preadditive.comp_add, ← Category.assoc _ p₀, hp₀, ← Category.assoc _ p₁, hp₁]
    erw [Category.comp_id]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [SimplicialObject.Splitting.cofan_inj_eq]
      rcases A with ⟨⟨Δ⟩, e, he⟩
      dsimp only at h0 ⊢
      have hΔ : Δ = ⦋0⦌ := SimplexCategory.ext h0
      subst hΔ
      have he_eq : e = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        have hlen0 : (unop (op ⦋0⦌)).len = 0 := rfl
        exact Fin.ext (by omega)
      subst he_eq
      simp [SimplicialObject.σ, SimplicialObject.Splitting.IndexSet.e]
    · rw [SimplicialObject.Splitting.cofan_inj_eq]
      rcases A with ⟨⟨Δ⟩, e, he⟩
      dsimp only at h1 ⊢
      have hΔ : Δ = ⦋1⦌ := SimplexCategory.ext h1
      subst hΔ
      have he_eq : e = 𝟙 ⦋1⦌ := by
        have hsurj : Function.Surjective e.toOrderHom :=
          SimplexCategory.epi_iff_surjective.mp he
        have h00 : e.toOrderHom 0 = 0 := by
          obtain ⟨j, hj⟩ := hsurj 0
          exact le_antisymm (le_trans (e.toOrderHom.monotone (Fin.zero_le j)) (le_of_eq hj))
            (Fin.zero_le _)
        have h11 : e.toOrderHom 1 = 1 := by
          obtain ⟨j, hj⟩ := hsurj 1
          exact le_antisymm (Fin.le_last _)
            (le_trans (le_of_eq hj.symm) (e.toOrderHom.monotone (Fin.le_last j)))
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        fin_cases i
        · exact h00
        · exact h11
      subst he_eq
      simp only [SimplicialObject.Splitting.IndexSet.e, SimplexCategory.len_mk,
        Nat.one_ne_zero, ↓reduceDIte, Limits.zero_comp, zero_add, eqToHom_refl, op_id]
      rw [(AlgebraicTopology.DoldKan.Γ₀.obj T).map_id (op ⦋1⦌), Category.comp_id]
      exact Category.id_comp (sp.ι 1)
  refine ⟨p₀.hom z, p₁.hom z, ?_⟩
  have hz := ConcreteCategory.congr_hom hdecomp z
  change ((AlgebraicTopology.DoldKan.Γ₀.obj T).σ 0).hom ((sp.ι 0).hom (p₀.hom z)) +
      (sp.ι 1).hom (p₁.hom z) = z
  exact hz

/-- Converse of `directDGMappingEdgeOfHomotopy`: any `1`-simplex in the direct-DG mapping
simplicial set between two morphisms `a, b : X ⟶ Y` yields an explicit chain homotopy between
their underlying bounded-complex morphisms. -/
noncomputable def homotopyOfDirectDGMappingEdge
    {X Y : DirectDGSimplicialCategory} {a b : X ⟶ Y}
    (e : SSet.Edge
      (SimplicialCategory.homEquiv' X Y a)
      (SimplicialCategory.homEquiv' X Y b)) :
    Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA).map (directDGToComplexFunctor.map b))
      ((BoundedComplexCategory.ι MetrizableLCA).map (directDGToComplexFunctor.map a)) := by
  let K : ComplexCategory := directDGObjectEquiv.symm X
  let L : ComplexCategory := directDGObjectEquiv.symm Y
  let a₀ : K ⟶ L := directDGToComplexFunctor.map a
  let b₀ : K ⟶ L := directDGToComplexFunctor.map b
  let T := dgMappingDirectZModuleChainComplex K L
  have hdecomp := doldKanGammaOneSimplex_surjective T e.edge
  let x : T.X 0 := Classical.choose hdecomp
  let h1 : T.X 1 := Classical.choose (Classical.choose_spec hdecomp)
  have he_eq : doldKanGammaOneSimplex T x h1 = e.edge :=
    Classical.choose_spec (Classical.choose_spec hdecomp)
  have hsrc :
      dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L x = a₀ := by
    have h1' :
        dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L
            (((AlgebraicTopology.DoldKan.Γ₀.obj T).δ 1).hom (doldKanGammaOneSimplex T x h1)) =
          a₀ := by
      rw [he_eq]
      exact congrArg (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L) e.src_eq
    rw [doldKanGammaOneSimplex_delta_one,
      dgMappingDirectZModuleVerticesEquivBoundedMorphisms_splitting_zero] at h1'
    exact h1'
  have htgt :
      dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L (x + (T.d 1 0).hom h1) = b₀ := by
    have h0' :
        dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L
            (((AlgebraicTopology.DoldKan.Γ₀.obj T).δ 0).hom (doldKanGammaOneSimplex T x h1)) =
          b₀ := by
      rw [he_eq]
      exact congrArg (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L) e.tgt_eq
    rw [doldKanGammaOneSimplex_delta_zero,
      dgMappingDirectZModuleVerticesEquivBoundedMorphisms_splitting_zero] at h0'
    exact h0'
  let res := (dgHomZModuleCochainComplex K L).truncLE'ToRestriction ComplexShape.embeddingDownNat
  have hres_eq :
      ∀ (u : T.X 0),
        (res.f 0).hom u =
          CochainComplex.HomComplex.Cochain.ofHom
            ((BoundedComplexCategory.ι MetrizableLCA).map
              (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L u)) := by
    intro u
    let u' := (dgMappingZModuleChainComplexIsoDirect K L).inv.f 0 u
    have hu' : (dgMappingZModuleChainComplexIsoDirect K L).hom.f 0 u' = u :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom
          (dgMappingZModuleChainComplexIsoDirect K L).inv_hom_id 0) u
    rw [← hu']
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    change p + 0 = q at hpq
    have hq : p = q := by omega
    subst hq
    have hz := dgMappingZModuleZeroCochain_f_eq_boundedHom K L u' p
    have heq_hom :
        dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L
            ((dgMappingZModuleChainComplexIsoDirect K L).hom.f 0 u') =
          dgMappingZModuleChainComplexZeroEquivBoundedHom K L u' := by
      change dgMappingZModuleChainComplexZeroEquivBoundedHom K L
          ((dgMappingZModuleChainComplexIsoDirect K L).inv.f 0
            ((dgMappingZModuleChainComplexIsoDirect K L).hom.f 0 u')) = _
      congr 1
      exact ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom
          (dgMappingZModuleChainComplexIsoDirect K L).hom_inv_id 0) u'
    rw [heq_hom]
    exact hz
  let c : CochainComplex.HomComplex.Cochain
      ((BoundedComplexCategory.ι MetrizableLCA).obj K)
      ((BoundedComplexCategory.ι MetrizableLCA).obj L) (-1) :=
    (res.f 1).hom h1
  have hdh1 : (res.f 0).hom ((T.d 1 0).hom h1) = CochainComplex.HomComplex.δ (-1) 0 c := by
    have hcomm := res.comm 1 0
    have happ := ConcreteCategory.congr_hom hcomm h1
    exact happ.symm
  have hc_eq :
      CochainComplex.HomComplex.Cochain.ofHom
          ((BoundedComplexCategory.ι MetrizableLCA).map b₀) =
        CochainComplex.HomComplex.δ (-1) 0 c +
          CochainComplex.HomComplex.Cochain.ofHom
            ((BoundedComplexCategory.ι MetrizableLCA).map a₀) := by
    rw [← htgt, ← hsrc, ← hres_eq (x + (T.d 1 0).hom h1), ← hres_eq x, map_add, hdh1, add_comm]
  exact (CochainComplex.HomComplex.Cochain.equivHomotopy
    ((BoundedComplexCategory.ι MetrizableLCA).map b₀)
    ((BoundedComplexCategory.ι MetrizableLCA).map a₀)).symm ⟨c, hc_eq⟩

/-- Helper: casting an enriched Hom simplex along object equalities preserves `HEq`. -/
private theorem eqToHom_sHom_app_heq.{v} {C : Type 1} [Category.{v} C] [SimplicialCategory C]
    {A A' B B' : C} (hA : A = A') (hB : B = B') (k : SimplexCategoryᵒᵖ)
    (x : (A ⟶[SSet] B).obj k) :
    HEq ((eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) hA hB)).app k x) x := by
  subst hA; subst hB; rfl

/-- Helper: `eId` composed with `eqToHom` on enriched Hom equals `eId`. -/
private theorem eId_comp_eqToHom_sHom.{v} {C : Type 1} [Category.{v} C] [SimplicialCategory C]
    {A B : C} (h : A = B) :
    CategoryTheory.eId SSet A ≫
      eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) h h) =
      CategoryTheory.eId SSet B := by
  subst h; simp

/-- Evaluating `coherentEdgeSimplex C f` on the unique `0`-to-`1` path vertex recovers
`SimplicialCategory.homEquiv' X Y f`. -/
private theorem coherentEdgeSimplex_eval.{v} {C : Type 1} [Category.{v} C] [SimplicialCategory C]
    {X Y : C} (f : X ⟶ Y) :
    ((CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).map
      CoherentNerveHomotopyInverse.edgeZero
      CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
        CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex =
      SimplicialCategory.homEquiv' X Y f := by
  have hcoh := OrdinaryToSimplicialNerve.ordinaryNerveToSimplicialNerve_edge C
    (CategoryTheory.ForgetEnrichment.homOf SSet (CategoryTheory.eHomEquiv SSet f))
  exact congrFun (congrArg (fun η ↦ η.app (op ⦋0⦌)) hcoh)
    CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex

/-- Every edge in `SimplicialNerve C` between coherent vertices `X` and `Y` is `coherentEdge C f`
for an ordinary morphism `f : X ⟶ Y`. -/
theorem coherentEdge_surjective.{v} {C : Type 1} [Category.{v} C] [SimplicialCategory C]
    {X Y : C}
    (e : SSet.Edge
      (CoherentNerveHomotopyInverse.TriangleData.coherentVertex C X)
      (CoherentNerveHomotopyInverse.TriangleData.coherentVertex C Y)) :
    ∃ f : X ⟶ Y, CoherentNerveHomotopyInverse.TriangleData.coherentEdge C f = e := by
  have h0 : e.edge.obj CoherentNerveHomotopyInverse.edgeZero = X := by
    have hs := congrArg (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
      F.obj (CategoryTheory.SimplicialThickening.mk (ULift.up (0 : Fin 1)))) e.src_eq
    exact hs
  have h1 : e.edge.obj CoherentNerveHomotopyInverse.edgeOne = Y := by
    have ht := congrArg (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
      F.obj (CategoryTheory.SimplicialThickening.mk (ULift.up (0 : Fin 1)))) e.tgt_eq
    exact ht
  let v : (X ⟶[SSet] Y).obj (op ⦋0⦌) :=
    (eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) h0 h1)).app (op ⦋0⦌)
      ((e.edge.map CoherentNerveHomotopyInverse.edgeZero
        CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
          CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex)
  let f : X ⟶ Y := (SimplicialCategory.homEquiv' X Y).symm v
  refine ⟨f, SSet.Edge.ext ?_⟩
  change CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f = e.edge
  have hobj : ∀ i : CategoryTheory.SimplicialThickening (ULift.{v, 0} (Fin 2)),
      (CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).obj i = e.edge.obj i := by
    rintro ⟨⟨i⟩⟩
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  apply CategoryTheory.EnrichedFunctor.ext SSet hobj
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  fin_cases i <;> fin_cases j
  · change (CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).map
        CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeZero ≫
        eqToHom _ = e.edge.map CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeZero
    have : IsIso (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeZero.{v}) :=
      (CoherentNervePathFiltration.Path.thickPathSelfEIdIso
        CoherentNerveHomotopyInverse.edgeZero.{v}).isIso_hom
    apply (cancel_epi (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeZero.{v})).1
    rw [← Category.assoc, (CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).map_id,
      e.edge.map_id]
    exact eId_comp_eqToHom_sHom (hobj CoherentNerveHomotopyInverse.edgeZero)
  · apply CoherentNerveHomotopyInverse.TriangleData.edgePathNerve_ext_of_vertex
    have hf_map :
        ((CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).map
          CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex = v := by
      exact (coherentEdgeSimplex_eval f).trans (Equiv.apply_symm_apply _ _)
    apply eq_of_heq
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hL : HEq
        ((eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V)
          (hobj CoherentNerveHomotopyInverse.edgeZero)
          (hobj CoherentNerveHomotopyInverse.edgeOne))).app (op ⦋0⦌)
          (((CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).map
            CoherentNerveHomotopyInverse.edgeZero
            CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
              CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex))
        v := by
      rw [hf_map]
      exact eqToHom_sHom_app_heq (hobj CoherentNerveHomotopyInverse.edgeZero)
        (hobj CoherentNerveHomotopyInverse.edgeOne) (op ⦋0⦌) v
    have hR : HEq
        ((e.edge.map CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex)
        v := (eqToHom_sHom_app_heq h0 h1 (op ⦋0⦌) _).symm
    exact hL.trans hR.symm
  · ext U x
    exact ((by decide : ¬ (ULift.up (1 : Fin 2) : ULift.{v, 0} (Fin 2)) ≤ ULift.up 0)
      (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
  · change (CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).map
        CoherentNerveHomotopyInverse.edgeOne CoherentNerveHomotopyInverse.edgeOne ≫
        eqToHom _ = e.edge.map CoherentNerveHomotopyInverse.edgeOne
          CoherentNerveHomotopyInverse.edgeOne
    have : IsIso (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeOne.{v}) :=
      (CoherentNervePathFiltration.Path.thickPathSelfEIdIso
        CoherentNerveHomotopyInverse.edgeOne.{v}).isIso_hom
    apply (cancel_epi (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.edgeOne.{v})).1
    rw [← Category.assoc, (CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f).map_id,
      e.edge.map_id]
    exact eId_comp_eqToHom_sHom (hobj CoherentNerveHomotopyInverse.edgeOne)

/-- Extracting a `1`-simplex in `X ⟶[SSet] Y` from a right homotopy `HomotopyR` between two
coherent edges in `SimplicialNerve C`. -/
noncomputable def mappingEdgeOfHomotopyR.{v} {C : Type 1} [Category.{v} C] [SimplicialCategory C]
    {X Y : C} {f g : X ⟶ Y}
    (hR : SSet.Truncated.Edge.HomotopyR
      (CoherentNerveHomotopyInverse.TriangleData.coherentEdge C f).toTruncated
      (CoherentNerveHomotopyInverse.TriangleData.coherentEdge C g).toTruncated) :
    SSet.Edge (SimplicialCategory.homEquiv' X Y g) (SimplicialCategory.homEquiv' X Y f) := by
  let c := SSet.Edge.CompStruct.ofTruncated hR
  let σ : (CategoryTheory.SimplicialNerve C) _⦋2⦌ := c.simplex
  have hd2 : (CategoryTheory.SimplicialNerve C).δ 2 σ =
      CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C (𝟙 X) := by
    rw [c.d₂]
    exact congrArg SSet.Edge.edge (CoherentNerveHomotopyInverse.TriangleData.coherentEdge_id C X).symm
  have hd1 : (CategoryTheory.SimplicialNerve C).δ 1 σ =
      CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C g := c.d₁
  have hd0 : (CategoryTheory.SimplicialNerve C).δ 0 σ =
      CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex C f := c.d₀
  have h0 : σ.obj CoherentNerveHomotopyInverse.triangleZero = X :=
    congrArg (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
      F.obj CoherentNerveHomotopyInverse.edgeZero) hd2
  have h1 : σ.obj CoherentNerveHomotopyInverse.triangleOne = X :=
    congrArg (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
      F.obj CoherentNerveHomotopyInverse.edgeOne) hd2
  have h2 : σ.obj CoherentNerveHomotopyInverse.triangleTwo = Y :=
    congrArg (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
      F.obj CoherentNerveHomotopyInverse.edgeOne) hd0
  let m : (Δ[1] : SSet.{v}) ⟶ (X ⟶[SSet] Y) :=
    CoherentNerveHomotopyInverse.trianglePathNerveIso.hom ≫
      σ.map CoherentNerveHomotopyInverse.triangleZero CoherentNerveHomotopyInverse.triangleTwo ≫
      eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) h0 h2)
  let s : (X ⟶[SSet] Y) _⦋1⦌ := SSet.yonedaEquiv m
  refine SSet.Edge.mk s ?_ ?_
  · -- Source (`δ 1`): direct path `{0, 2}` comes from `d₁ σ = coherentEdge g`.
    have hface : (X ⟶[SSet] Y).δ 1 s =
        m.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) := by
      have hnat := ConcreteCategory.congr_hom (m.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact hnat.symm
    rw [hface]
    have hdir : CoherentNerveHomotopyInverse.trianglePathNerveIso.{v}.hom.app (op ⦋0⦌)
        (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) =
        CoherentNerveHomotopyInverse.TriangleData.triangleDirectPathVertex.{v} := by
      rw [← CoherentNerveHomotopyInverse.TriangleData.trianglePathNerveIso_inv_directVertex]
      exact ConcreteCategory.congr_hom
        (Iso.inv_hom_id_app CoherentNerveHomotopyInverse.trianglePathNerveIso (op ⦋0⦌)) _
    simp only [m, NatTrans.comp_app, ConcreteCategory.comp_apply, hdir]
    have hcoh_g := coherentEdgeSimplex_eval g
    apply eq_of_heq
    have hA : HEq
        ((eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) h0 h2)).app (op ⦋0⦌)
          ((σ.map CoherentNerveHomotopyInverse.triangleZero
            CoherentNerveHomotopyInverse.triangleTwo).app (op ⦋0⦌)
              CoherentNerveHomotopyInverse.TriangleData.triangleDirectPathVertex))
        ((σ.map CoherentNerveHomotopyInverse.triangleZero
          CoherentNerveHomotopyInverse.triangleTwo).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.triangleDirectPathVertex) :=
      eqToHom_sHom_app_heq h0 h2 (op ⦋0⦌) _
    refine hA.trans ?_
    rw [← hcoh_g]
    exact (congr_arg_heq (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
      (F.map CoherentNerveHomotopyInverse.edgeZero
        CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
          CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex) hd1)
  · -- Target (`δ 0`): full path `{0, 1, 2}` comes from `d₂ σ ≫ d₀ σ = 𝟙 X ≫ f = f`.
    have hface : (X ⟶[SSet] Y).δ 0 s =
        m.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) := by
      have hnat := ConcreteCategory.congr_hom (m.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact hnat.symm
    rw [hface]
    have hfull : CoherentNerveHomotopyInverse.trianglePathNerveIso.{v}.hom.app (op ⦋0⦌)
        (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) =
        CoherentNerveHomotopyInverse.triangleFullPathVertex.{v} := by
      rw [← CoherentNerveHomotopyInverse.trianglePathNerveIso_inv_fullVertex]
      exact ConcreteCategory.congr_hom
        (Iso.inv_hom_id_app CoherentNerveHomotopyInverse.trianglePathNerveIso (op ⦋0⦌)) _
    simp only [m, NatTrans.comp_app, ConcreteCategory.comp_apply, hfull]
    have hcomp_path :
        ((CategoryTheory.eComp SSet
          CoherentNerveHomotopyInverse.triangleZero.{v}
          CoherentNerveHomotopyInverse.triangleOne.{v}
          CoherentNerveHomotopyInverse.triangleTwo.{v}).app (op ⦋0⦌))
          (((CategoryTheory.SimplicialThickening.functor
              (SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap).map
                CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
              (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex,
           ((CategoryTheory.SimplicialThickening.functor
              (SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap).map
                CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
              (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex) =
          CoherentNerveHomotopyInverse.triangleFullPathVertex.{v} := by
      refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ ?_)
        (h_map := by intros; rfl)
      apply CategoryTheory.SimplicialThickening.Path.ext
      ext ⟨k⟩
      fin_cases k
      · constructor
        · intro _; exact ⟨by decide, by decide⟩
        · intro _
          left
          refine ⟨ULift.up (0 : Fin 2), ?_, rfl⟩
          exact ⟨by decide, by decide⟩
      · constructor
        · intro _; exact ⟨by decide, by decide⟩
        · intro _
          left
          refine ⟨ULift.up (1 : Fin 2), ?_, rfl⟩
          exact ⟨by decide, by decide⟩
      · constructor
        · intro _; exact ⟨by decide, by decide⟩
        · intro _
          right
          refine ⟨ULift.up (1 : Fin 2), ?_, rfl⟩
          exact ⟨by decide, by decide⟩
    have hσ_comp := congrFun (congrArg (fun η ↦ η.app (op ⦋0⦌))
      (σ.map_comp CoherentNerveHomotopyInverse.triangleZero
        CoherentNerveHomotopyInverse.triangleOne
        CoherentNerveHomotopyInverse.triangleTwo))
      (((CategoryTheory.SimplicialThickening.functor
          (SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap).map
            CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
          (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex,
       ((CategoryTheory.SimplicialThickening.functor
          (SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap).map
            CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
          (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex)
    have hcoh_id := coherentEdgeSimplex_eval (𝟙 X)
    have hcoh_f := coherentEdgeSimplex_eval f
    have hpair_d2 :
        HEq
          ((σ.map CoherentNerveHomotopyInverse.triangleZero
            CoherentNerveHomotopyInverse.triangleOne).app (op ⦋0⦌)
              (((CategoryTheory.SimplicialThickening.functor
                  (SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap).map
                    CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
                  (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex))
          (SimplicialCategory.homEquiv' X X (𝟙 X)) := by
      rw [← hcoh_id]
      exact congr_arg_heq (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
        (F.map CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex) hd2
    have hpair_d0 :
        HEq
          ((σ.map CoherentNerveHomotopyInverse.triangleOne
            CoherentNerveHomotopyInverse.triangleTwo).app (op ⦋0⦌)
              (((CategoryTheory.SimplicialThickening.functor
                  (SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap).map
                    CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
                  (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex))
          (SimplicialCategory.homEquiv' X Y f) := by
      rw [← hcoh_f]
      exact congr_arg_heq (fun F : CategoryTheory.EnrichedFunctor SSet _ C ↦
        (F.map CoherentNerveHomotopyInverse.edgeZero
          CoherentNerveHomotopyInverse.edgeOne).app (op ⦋0⦌)
            CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex) hd0
    have hid_comp_f :
        (CategoryTheory.eComp SSet X X Y).app (op ⦋0⦌)
          (SimplicialCategory.homEquiv' X X (𝟙 X), SimplicialCategory.homEquiv' X Y f) =
          SimplicialCategory.homEquiv' X Y f := by
      have hcomp := CategoryTheory.eHomEquiv_comp SSet (𝟙 X) f
      have happ := congrFun (congrArg (fun η ↦ η.app (op ⦋0⦌)) hcomp) (PUnit.unit)
      rw [Category.id_comp] at happ
      exact happ.symm
    rw [← hcomp_path]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hσ_comp ⊢
    erw [hσ_comp]
    have hcomp_eq :
        (eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) h0 h2)).app (op ⦋0⦌)
          ((CategoryTheory.eComp SSet (σ.obj CoherentNerveHomotopyInverse.triangleZero)
            (σ.obj CoherentNerveHomotopyInverse.triangleOne)
            (σ.obj CoherentNerveHomotopyInverse.triangleTwo)).app (op ⦋0⦌)
            ((σ.map CoherentNerveHomotopyInverse.triangleZero
              CoherentNerveHomotopyInverse.triangleOne).app (op ⦋0⦌)
                (((CategoryTheory.SimplicialThickening.functor
                  (SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap).map
                    CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
                  (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex),
             (σ.map CoherentNerveHomotopyInverse.triangleOne
              CoherentNerveHomotopyInverse.triangleTwo).app (op ⦋0⦌)
                (((CategoryTheory.SimplicialThickening.functor
                  (SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap).map
                    CoherentNerveHomotopyInverse.edgeZero CoherentNerveHomotopyInverse.edgeOne).app
                  (op ⦋0⦌) CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex))) =
          (CategoryTheory.eComp SSet X X Y).app (op ⦋0⦌)
            (SimplicialCategory.homEquiv' X X (𝟙 X), SimplicialCategory.homEquiv' X Y f) := by
      have helper : ∀ {A B D : C} (hA : A = X) (hB : B = X) (hD : D = Y)
          (a : (A ⟶[SSet] B) _⦋0⦌) (b : (B ⟶[SSet] D) _⦋0⦌),
          HEq a (SimplicialCategory.homEquiv' X X (𝟙 X)) →
          HEq b (SimplicialCategory.homEquiv' X Y f) →
          (eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) hA hD)).app (op ⦋0⦌)
            ((CategoryTheory.eComp SSet A B D).app (op ⦋0⦌) (a, b)) =
          (CategoryTheory.eComp SSet X X Y).app (op ⦋0⦌)
            (SimplicialCategory.homEquiv' X X (𝟙 X), SimplicialCategory.homEquiv' X Y f) := by
        rintro A B D rfl rfl rfl a b ha hb
        cases eq_of_heq ha
        cases eq_of_heq hb
        rfl
      exact helper h0 h1 h2 _ _ hpair_d2 hpair_d0
    exact hcomp_eq.trans hid_comp_f

/-- The composite homotopy-category functor
`ComplexCategory ⥤ ho(chainHomotopyLocalizationQCat)`. -/
def chainHomotopyLocalizationHoFunctor :
    ComplexCategory ⥤ SSet.hoFunctor.obj chainHomotopyLocalizationQCat.obj :=
  metrizableComplexToNerveHomotopyFunctor ⋙
    (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor

/-- `chainHomotopyLocalizationHoFunctor` inverts all chain homotopy equivalences. -/
theorem chainHomotopyLocalizationHoFunctor_inverts :
    chainHomotopyEquivalencesProp.IsInvertedBy chainHomotopyLocalizationHoFunctor := by
  intro K L f hf
  have he1 : EdgeIsEquivalence
      ((SSet.Edge.mk' (CategoryTheory.nerve.edgeMk f).edge).map chainHomotopyLocalizationMap) :=
    chainHomotopyLocalizationMap_invertsMarkedEdges (CategoryTheory.nerve.edgeMk f).edge
      ⟨K, L, f, hf, rfl⟩
  have he : EdgeIsEquivalence
      ((CategoryTheory.nerve.edgeMk f).map chainHomotopyLocalizationMap) :=
    edgeIsEquivalence_of_edge_eq
      ((CategoryTheory.nerve.edgeMk f).map chainHomotopyLocalizationMap)
      ((SSet.Edge.mk' (CategoryTheory.nerve.edgeMk f).edge).map chainHomotopyLocalizationMap)
      rfl he1
  exact he

/-- Helper: casting endpoints of an edge conjugates its `edgeHomotopyClass` by `eqToHom`. -/
private theorem edgeHomotopyClass_castEndpoints {X : SSet.{1}}
    {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b') (e : SSet.Edge a b) :
    edgeHomotopyClass e =
      eqToHom (congrArg homotopyObject ha) ≫
        edgeHomotopyClass (e.castEndpoints ha.symm hb.symm) ≫
        eqToHom (congrArg homotopyObject hb.symm) := by
  subst ha; subst hb
  simp [SSet.Edge.castEndpoints]

/-- Every morphism in the ordinary localization of `ho(nerve ComplexCategory)` at
`markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking` is in the image of `Q`. -/
theorem markedChainHomotopyLocalizationQ_full :
    (markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking).Q.Full := by
  let W₀ := markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking
  have hQ_inv : chainHomotopyEquivalencesProp.IsInvertedBy
      (metrizableComplexToNerveHomotopyFunctor ⋙ W₀.Q) := by
    intro K L f hf
    refine W₀.Q_inverts _ ⟨(CategoryTheory.nerve.edgeMk f).edge, ⟨K, L, f, hf, rfl⟩, ?_⟩
    have hsrc : (CategoryTheory.nerve ComplexCategory).δ 1 (CategoryTheory.nerve.edgeMk f).edge =
        CategoryTheory.nerveEquiv.symm K := (CategoryTheory.nerve.edgeMk f).src_eq
    have htgt : (CategoryTheory.nerve ComplexCategory).δ 0 (CategoryTheory.nerve.edgeMk f).edge =
        CategoryTheory.nerveEquiv.symm L := (CategoryTheory.nerve.edgeMk f).tgt_eq
    have hcast :
        (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk f).edge).castEndpoints hsrc.symm htgt.symm =
          CategoryTheory.nerve.edgeMk f :=
      SSet.Edge.ext (by simp [SSet.Edge.castEndpoints_edge])
    have hstep := edgeHomotopyClass_castEndpoints hsrc htgt
      (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk f).edge)
    rw [hcast] at hstep
    apply Arrow.ext (congrArg homotopyObject hsrc.symm) (congrArg homotopyObject htgt.symm)
    change edgeHomotopyClass (CategoryTheory.nerve.edgeMk f) =
      eqToHom _ ≫ edgeHomotopyClass (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk f).edge) ≫
        eqToHom _
    rw [hstep]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hW₀_inv : ∀ {x y : SSet.hoFunctor.obj (CategoryTheory.nerve ComplexCategory)}
      (w : x ⟶ y) (hw : W₀ w),
      ∃ v : y ⟶ x, W₀.Q.map v = (Localization.Construction.wIso w hw).inv := by
    rintro x y w ⟨e, he, harr⟩
    rcases he with ⟨K, L, f, ⟨heq, hf_eq⟩, hedge⟩
    let g : L ⟶ K := (BoundedComplexCategory.ι MetrizableLCA).preimage heq.inv
    have hg_map : (BoundedComplexCategory.ι MetrizableLCA).map g = heq.inv :=
      (BoundedComplexCategory.ι MetrizableLCA).map_preimage heq.inv
    have hfg : Homotopy
        ((BoundedComplexCategory.ι MetrizableLCA).map (f ≫ g))
        ((BoundedComplexCategory.ι MetrizableLCA).map (𝟙 K)) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, ← hf_eq, hg_map]
      exact heq.homotopyHomInvId
    have hL : x = homotopyObject (CategoryTheory.nerveEquiv.symm K) := by
      have h1 := congrArg Arrow.left harr
      change x = homotopyObject ((CategoryTheory.nerve ComplexCategory).δ 1 e) at h1
      rw [h1, hedge]
      exact congrArg homotopyObject (CategoryTheory.nerve.edgeMk f).src_eq
    have hR : y = homotopyObject (CategoryTheory.nerveEquiv.symm L) := by
      have h1 := congrArg Arrow.right harr
      change y = homotopyObject ((CategoryTheory.nerve ComplexCategory).δ 0 e) at h1
      rw [h1, hedge]
      exact congrArg homotopyObject (CategoryTheory.nerve.edgeMk f).tgt_eq
    let v : y ⟶ x :=
      eqToHom hR ≫
        edgeHomotopyClass (CategoryTheory.nerve.edgeMk g) ≫
        eqToHom hL.symm
    refine ⟨v, ?_⟩
    have hw_eq : w =
        eqToHom hL ≫
          edgeHomotopyClass (CategoryTheory.nerve.edgeMk f) ≫
          eqToHom hR.symm := by
      have hsrc : (CategoryTheory.nerve ComplexCategory).δ 1 e =
          CategoryTheory.nerveEquiv.symm K := by
        rw [hedge]
        exact (CategoryTheory.nerve.edgeMk f).src_eq
      have htgt : (CategoryTheory.nerve ComplexCategory).δ 0 e =
          CategoryTheory.nerveEquiv.symm L := by
        rw [hedge]
        exact (CategoryTheory.nerve.edgeMk f).tgt_eq
      have hcast : (SSet.Edge.mk' e).castEndpoints hsrc.symm htgt.symm =
          CategoryTheory.nerve.edgeMk f :=
        SSet.Edge.ext (by simp [SSet.Edge.castEndpoints_edge, hedge])
      have h1 : ∀ {C' : Type 1} [Category.{1} C'] {a₁ b₁ a₂ b₂ : C'}
          (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂) (h : Arrow.mk f₁ = Arrow.mk f₂),
          f₁ = eqToHom (congrArg Arrow.left h) ≫ f₂ ≫ eqToHom (congrArg Arrow.right h).symm := by
        rintro C' _ a₁ b₁ a₂ b₂ f₁ f₂ h
        cases h
        simp
      refine (h1 w (edgeHomotopyClass (SSet.Edge.mk' e)) harr).trans ?_
      have hcast_eq :
          edgeHomotopyClass (SSet.Edge.mk' e) =
            eqToHom (congrArg homotopyObject hsrc) ≫
              edgeHomotopyClass (CategoryTheory.nerve.edgeMk f) ≫
              eqToHom (congrArg homotopyObject htgt).symm := by
        rw [← hcast]
        exact edgeHomotopyClass_castEndpoints hsrc htgt (SSet.Edge.mk' e)
      generalize congrArg Arrow.left harr = hl
      generalize congrArg Arrow.right harr = hr
      rw [hcast_eq]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    have hcomp_fg :
        W₀.Q.map (edgeHomotopyClass (CategoryTheory.nerve.edgeMk f)) ≫
          W₀.Q.map (edgeHomotopyClass (CategoryTheory.nerve.edgeMk g)) =
          𝟙 (W₀.Q.obj (homotopyObject (CategoryTheory.nerveEquiv.symm K))) := by
      have h1 := map_eq_of_homotopy_of_inverts_chainHomotopyEquivalences
        (metrizableComplexToNerveHomotopyFunctor ⋙ W₀.Q) hQ_inv hfg
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1
      exact h1
    have hwv : W₀.Q.map w ≫ W₀.Q.map v = 𝟙 _ := by
      rw [hw_eq]
      simp only [v, Functor.map_comp, eqToHom_map, Category.assoc]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        reassoc_of% hcomp_fg, eqToHom_trans, eqToHom_refl]
    have _ : IsIso (W₀.Q.map w) :=
      (Localization.Construction.wIso w ⟨e, ⟨K, L, f, ⟨heq, hf_eq⟩, hedge⟩, harr⟩).isIso_hom
    apply (cancel_epi (W₀.Q.map w)).1
    rw [hwv]
    exact (Localization.Construction.wIso w
      ⟨e, ⟨K, L, f, ⟨heq, hf_eq⟩, hedge⟩, harr⟩).hom_inv_id.symm
  refine ⟨fun {X Y} α ↦ ?_⟩
  rcases X with ⟨⟨x⟩⟩
  rcases Y with ⟨⟨y⟩⟩
  refine Quot.inductionOn α fun p ↦ ?_
  suffices ∀ {a b : Localization.Construction.LocQuiver W₀} (q : Quiver.Path a b),
      ∃ f : a.obj ⟶ b.obj, W₀.Q.map f = (CategoryTheory.Quotient.functor _).map q by
    obtain ⟨f, hf⟩ := this p
    exact ⟨f, hf⟩
  intro a b q
  induction q with
  | nil =>
      exact ⟨𝟙 a.obj, W₀.Q.map_id a.obj⟩
  | @cons b c p' e ih =>
      obtain ⟨f', hf'⟩ := ih
      rcases e with g | ⟨w, hw⟩
      · refine ⟨f' ≫ g, ?_⟩
        rw [W₀.Q.map_comp, hf']
        rfl
      · obtain ⟨v, hv⟩ := hW₀_inv w hw
        refine ⟨f' ≫ v, ?_⟩
        rw [W₀.Q.map_comp, hf', hv]
        rfl

/-- `chainHomotopyLocalizationHoFunctor` is full. -/
theorem chainHomotopyLocalizationHoFunctor_full :
    chainHomotopyLocalizationHoFunctor.Full := by
  let W₀ := markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking
  have hloc :
      (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor.IsLocalization W₀ :=
    mappingLocalizationHomotopyFunctor_isLocalization
      chainHomotopyLocalization_mappingLocalizationProperty
  let eEquiv := Localization.uniq W₀.Q
    (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor W₀
  have hQFull : W₀.Q.Full := markedChainHomotopyLocalizationQ_full
  have hCompFull : (W₀.Q ⋙ eEquiv.functor).Full := inferInstance
  have hMapFull : (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor.Full :=
    Functor.Full.of_iso (Localization.compUniqFunctor W₀.Q
      (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor W₀)
  exact Functor.Full.comp metrizableComplexToNerveHomotopyFunctor
    (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor

/-- **Unconditional homotopy-category equivalence (π₀ part of Lurie HA 1.3.4.5)**:
the canonical comparison map
`chainHomotopyLocalizationToDirectDGQCatMap : chainHomotopyLocalizationQCat ⟶
directDGHomotopyCoherentNerveQCat` induces an equivalence of ordinary homotopy categories. -/
private theorem metrizableComplexNerveToDirectDG_vertex (K : ComplexCategory) :
    metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm K) =
      CoherentNerveHomotopyInverse.TriangleData.coherentVertex
        DirectDGSimplicialCategory (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj K) :=
  congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌))
    (CategoryTheory.ComposableArrows.ext₀ rfl)

private theorem chainHomotopyLocalizationToDirectDG_ho_obj (K : ComplexCategory) :
    (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.obj
        (chainHomotopyLocalizationHoFunctor.obj K) =
      homotopyObject (CoherentNerveHomotopyInverse.TriangleData.coherentVertex
        DirectDGSimplicialCategory
          (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj K)) := by
  have hHG : chainHomotopyLocalizationHoFunctor ⋙
      (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor =
      metrizableComplexToNerveHomotopyFunctor ⋙
        (SSet.hoFunctor.map metrizableComplexNerveToDirectDGHomotopyCoherentNerve).toFunctor := by
    change metrizableComplexToNerveHomotopyFunctor ⋙
        ((SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor ⋙
          (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDG).toFunctor) = _
    rw [← Cat.Hom.comp_toFunctor, ← SSet.hoFunctor.map_comp,
      chainHomotopyLocalizationToDirectDG_triangle]
  exact (Functor.congr_obj hHG K).trans
    (congrArg homotopyObject (metrizableComplexNerveToDirectDG_vertex K))

private theorem chainHomotopyLocalizationToDirectDG_ho_map {K L : ComplexCategory} (f : K ⟶ L) :
    (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.map
        (chainHomotopyLocalizationHoFunctor.map f) =
      eqToHom (chainHomotopyLocalizationToDirectDG_ho_obj K) ≫
        edgeHomotopyClass
          (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
            DirectDGSimplicialCategory
              (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f)) ≫
        eqToHom (chainHomotopyLocalizationToDirectDG_ho_obj L).symm := by
  let F := directDGSimplicialCategoryOrdinaryEquivalence.inverse
  have hHG : chainHomotopyLocalizationHoFunctor ⋙
      (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor =
      metrizableComplexToNerveHomotopyFunctor ⋙
        (SSet.hoFunctor.map metrizableComplexNerveToDirectDGHomotopyCoherentNerve).toFunctor := by
    change metrizableComplexToNerveHomotopyFunctor ⋙
        ((SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor ⋙
          (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDG).toFunctor) = _
    rw [← Cat.Hom.comp_toFunctor, ← SSet.hoFunctor.map_comp,
      chainHomotopyLocalizationToDirectDG_triangle]
  have h1 := Functor.congr_hom hHG f
  have hcast :
      ((CategoryTheory.nerve.edgeMk f).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve).castEndpoints
        (metrizableComplexNerveToDirectDG_vertex K).symm
        (metrizableComplexNerveToDirectDG_vertex L).symm =
        CoherentNerveHomotopyInverse.TriangleData.coherentEdge
          DirectDGSimplicialCategory (F.map f) := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge,
      CoherentNerveHomotopyInverse.TriangleData.coherentEdge_edge]
    change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
        ((CategoryTheory.nerveMap F).app (op ⦋1⦌) (CategoryTheory.nerve.edgeMk f).edge) =
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
        (CategoryTheory.nerve.edgeMk
          (CategoryTheory.ForgetEnrichment.homOf SSet
            (CategoryTheory.eHomEquiv SSet (F.map f)))).edge
    congr 1
    refine CategoryTheory.ComposableArrows.ext₁ rfl rfl ?_
    simp [CategoryTheory.nerve.edgeMk]
    rfl
  have hstep := edgeHomotopyClass_castEndpoints
    (metrizableComplexNerveToDirectDG_vertex K)
    (metrizableComplexNerveToDirectDG_vertex L)
    ((CategoryTheory.nerve.edgeMk f).map metrizableComplexNerveToDirectDGHomotopyCoherentNerve)
  rw [hcast] at hstep
  refine h1.trans ?_
  change eqToHom _ ≫ edgeHomotopyClass
      ((CategoryTheory.nerve.edgeMk f).map metrizableComplexNerveToDirectDGHomotopyCoherentNerve) ≫
      eqToHom _ = _
  rw [hstep]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

private theorem chainHomotopyLocalizationHoFunctor_obj_surjective
    (X : SSet.hoFunctor.obj chainHomotopyLocalizationQCat.obj) :
    ∃ K : ComplexCategory, chainHomotopyLocalizationHoFunctor.obj K = X := by
  obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨K, hK⟩ := chainHomotopyLocalizationVertex_bijective.surjective x
  exact ⟨K, congrArg homotopyObject hK⟩

private theorem edge_homotopicR_of_edgeHomotopyClass_eq
    (Q : SSet.QCat.{1}) {x y : Q.obj _⦋0⦌} (e₁ e₂ : SSet.Edge x y)
    (h : edgeHomotopyClass e₁ = edgeHomotopyClass e₂) :
    Nonempty (SSet.Truncated.Edge.HomotopyR e₁.toTruncated e₂.toTruncated) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have h2 := congrArg (Truncated.homotopyCategoryToHomotopyCategory₂ ((SSet.truncation 2).obj Q.obj)).map h
  rw [edgeHomotopyClass, edgeHomotopyClass,
    Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk,
    Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk] at h2
  exact (SSet.Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR).mp h2

private theorem edge_surjective_of_homotopyCategory
    (Q : SSet.QCat.{1}) {x y : Q.obj _⦋0⦌} (u : homotopyObject x ⟶ homotopyObject y) :
    ∃ e : SSet.Edge x y, edgeHomotopyClass e = u := by
  have : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨e, he⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj Q.obj) u
  exact ⟨SSet.Edge.ofTruncated e, he⟩

private theorem eqToHom_conj_inv.{u, v} {C : Type u} [Category.{v} C] {X X' Y Y' : C}
    (hX : X = X') (hY : Y = Y') (u : X ⟶ Y) :
    eqToHom hX ≫ (eqToHom hX.symm ≫ u ≫ eqToHom hY) ≫ eqToHom hY.symm = u := by
  subst hX; subst hY; simp

private theorem chainHomotopyLocalizationToDirectDG_hoFunctor_full :
    (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.Full := by
  let G := (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor
  let H := chainHomotopyLocalizationHoFunctor
  let F := directDGSimplicialCategoryOrdinaryEquivalence.inverse
  refine ⟨fun {X Y} u ↦ ?_⟩
  obtain ⟨K, rfl⟩ := chainHomotopyLocalizationHoFunctor_obj_surjective X
  obtain ⟨L, rfl⟩ := chainHomotopyLocalizationHoFunctor_obj_surjective Y
  let u' :
      homotopyObject (CoherentNerveHomotopyInverse.TriangleData.coherentVertex
        DirectDGSimplicialCategory (F.obj K)) ⟶
      homotopyObject (CoherentNerveHomotopyInverse.TriangleData.coherentVertex
        DirectDGSimplicialCategory (F.obj L)) :=
    eqToHom (chainHomotopyLocalizationToDirectDG_ho_obj K).symm ≫ u ≫
      eqToHom (chainHomotopyLocalizationToDirectDG_ho_obj L)
  obtain ⟨e, he⟩ := edge_surjective_of_homotopyCategory directDGHomotopyCoherentNerveQCat u'
  obtain ⟨f', hf'⟩ := coherentEdge_surjective e
  obtain ⟨f, hf⟩ := F.map_surjective f'
  refine ⟨H.map f, ?_⟩
  refine (chainHomotopyLocalizationToDirectDG_ho_map f).trans ?_
  rw [hf, hf', he]
  exact eqToHom_conj_inv
    (chainHomotopyLocalizationToDirectDG_ho_obj K)
    (chainHomotopyLocalizationToDirectDG_ho_obj L) u

private theorem eqToHom_conj_cancel.{u, v} {C : Type u} [Category.{v} C] {X X' Y Y' : C}
    (hX : X = X') (hY : Y = Y') {u v : X' ⟶ Y'}
    (h : eqToHom hX ≫ u ≫ eqToHom hY.symm = eqToHom hX ≫ v ≫ eqToHom hY.symm) :
    u = v := by
  subst hX; subst hY; simpa using h

private theorem chainHomotopyLocalizationToDirectDG_hoFunctor_faithful :
    (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.Faithful := by
  let G := (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor
  let H := chainHomotopyLocalizationHoFunctor
  let E := directDGSimplicialCategoryOrdinaryEquivalence
  let F := E.inverse
  refine ⟨fun {X Y} {α β} hαβ ↦ ?_⟩
  obtain ⟨K, rfl⟩ := chainHomotopyLocalizationHoFunctor_obj_surjective X
  obtain ⟨L, rfl⟩ := chainHomotopyLocalizationHoFunctor_obj_surjective Y
  have _ : H.Full := chainHomotopyLocalizationHoFunctor_full
  obtain ⟨f, rfl⟩ := H.map_surjective α
  obtain ⟨g, rfl⟩ := H.map_surjective β
  have hed :
      edgeHomotopyClass
          (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
            DirectDGSimplicialCategory (F.map f)) =
        edgeHomotopyClass
          (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
            DirectDGSimplicialCategory (F.map g)) := by
    exact eqToHom_conj_cancel
      (chainHomotopyLocalizationToDirectDG_ho_obj K)
      (chainHomotopyLocalizationToDirectDG_ho_obj L)
      ((chainHomotopyLocalizationToDirectDG_ho_map f).symm.trans
        (hαβ.trans (chainHomotopyLocalizationToDirectDG_ho_map g)))
  obtain ⟨hR⟩ := edge_homotopicR_of_edgeHomotopyClass_eq directDGHomotopyCoherentNerveQCat _ _ hed
  let edgeFG := mappingEdgeOfHomotopyR hR
  let Hfg_raw := homotopyOfDirectDGMappingEdge edgeFG
  let ι := BoundedComplexCategory.ι MetrizableLCA
  let εK := E.counitIso.app K
  let εL := E.counitIso.app L
  have hf_nat : directDGToComplexFunctor.map (F.map f) ≫ εL.hom = εK.hom ≫ f :=
    E.counitIso.hom.naturality f
  have hg_nat : directDGToComplexFunctor.map (F.map g) ≫ εL.hom = εK.hom ≫ g :=
    E.counitIso.hom.naturality g
  have hf_eq : f = εK.inv ≫ directDGToComplexFunctor.map (F.map f) ≫ εL.hom := by
    rw [hf_nat, Iso.inv_hom_id_assoc]
  have hg_eq : g = εK.inv ≫ directDGToComplexFunctor.map (F.map g) ≫ εL.hom := by
    rw [hg_nat, Iso.inv_hom_id_assoc]
  have Hfg : Homotopy (ι.map f) (ι.map g) := by
    rw [hf_eq, hg_eq, ι.map_comp, ι.map_comp, ι.map_comp, ι.map_comp]
    exact (Hfg_raw.compRight (ι.map εL.hom)).compLeft (ι.map εK.inv)
  exact map_eq_of_homotopy_of_inverts_chainHomotopyEquivalences
    H chainHomotopyLocalizationHoFunctor_inverts Hfg

/-- **Unconditional homotopy-category equivalence (π₀ part of Lurie HA 1.3.4.5)**:
the canonical comparison map
`chainHomotopyLocalizationToDirectDGQCatMap : chainHomotopyLocalizationQCat ⟶
directDGHomotopyCoherentNerveQCat` induces an equivalence of ordinary homotopy categories. -/
theorem chainHomotopyLocalizationToDirectDG_hoFunctor_isEquivalence :
    (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.IsEquivalence := by
  have _ := chainHomotopyLocalizationToDirectDG_essSurj
  have _ := chainHomotopyLocalizationToDirectDG_hoFunctor_full
  have _ := chainHomotopyLocalizationToDirectDG_hoFunctor_faithful
  exact {}

/-- Downstream Obligation A wiring: `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`
follows directly from complex-indexed left-mapping-space equivalences of
`chainHomotopyLocalizationToDirectDGQCatMap`. -/
theorem metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_chainHomotopyLeftMapping
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap chainHomotopyLocalizationToDirectDGQCatMap
          (chainHomotopyLocalizationVertex K) (chainHomotopyLocalizationVertex L))) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_chainHomotopyLocalization
    (chainHomotopyLocalizationProperty_of_complexLeftMappingEquivalence hlocal)

/-- Downstream Obligation A wiring: `MetrizableDirectDGMappingLocalizationProperty`
follows directly from complex-indexed left-mapping-space equivalences of
`chainHomotopyLocalizationToDirectDGQCatMap`. -/
theorem metrizableDirectDGMappingLocalizationProperty_of_chainHomotopyLeftMapping
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap chainHomotopyLocalizationToDirectDGQCatMap
          (chainHomotopyLocalizationVertex K) (chainHomotopyLocalizationVertex L))) :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_chainHomotopyLocalization
    (chainHomotopyLocalizationProperty_of_complexLeftMappingEquivalence hlocal)

end LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
