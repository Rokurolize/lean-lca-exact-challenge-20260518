/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGCalculusOfFractions
import LeanLCAExactChallenge.Infinity.MetrizableDGRightRoofBaseChange
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberLocalization
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationFiberwiseEquiv

/-! # Under-Slice and Over-Slice Localization for Direct-DG Quasicategories

This file develops the under-slice (`edgeSourceFiber`) and dual over-slice (`overSliceObj` /
`edgeTargetFiber`) localization infrastructure for
`directDGCoherentNerveToLocalizedQCatMap : directDGHomotopyCoherentNerveQCat ⟶
directDGEquivalenceForcingQCat` via the calculus of left and right fractions
(Cisinski Prop. 7.1.10 / 7.2.15):

1. **Section 1 (`UnderSliceAndOverSliceReduction`)**: establishes strict marking reflection and
   bidirectional localization equivalences (`directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback`
   and the dual `directDG_overSliceMap_mappingLocalization_iff_sourcePullback`) reducing under-slice
   and over-slice localization to the first factor into the target/source pullback.
2. **Section 2 (`CalculusOfFractionsUnderSliceAndOverSliceEssSurj`)**: uses
   `directDGEquivalenceForcing_ho_leftRoof_ordinary` to prove **unconditional** essential
   surjectivity of `hoFunctor.map (edgeSourceFiberMap ell x)` for every vertex `x` of
   `directDGHomotopyCoherentNerveQCat`, together with explicit roof-edge lifting in
   `pullback ell (edgeSourceFiberTarget L (ell x))`.
3. **Section 3 (`UnderSliceLeftRoofAndOverSliceRightRoofEquivalences`)**: constructs the fiberwise
   left-roof under-slice `underSliceLeftRoof A W x` (from `rightRoofQCat A W` fixing `left = x`)
   and dual right-roof over-slice `overSliceRightRoof A W x` (from `leftRoofQCat A W` fixing
   `right = x`), and proves **unconditionally** via `isWLocalizationEquivalence_of_markedDeformationRetract`
   that the degenerate-roof inclusions and projections are `IsWLocalizationEquivalence`s.
4. **Section 4 (`LeftFibrationFactorizationAndArrowClosure`)**: packages the left-fibration
   factorization plug-in (`directDG_edgeSourceFiberMap_mappingLocalization_of_leftFibration_factorization`)
   via `isWLocalizationEquivalence_of_leftFibration_fiberwise`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open Simplicial SSet
open scoped SSet.modelCategoryQuillen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace LeanLCAExactChallenge.Infinity.UnderSliceLocalization

open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

noncomputable section

universe u

/-! ## Section 1: Under-Slice & Over-Slice Pullback Factorizations and Marking Reflection -/

section UnderSliceAndOverSliceReduction

/-- The induced weak-equivalence edge marking on the under-slice `edgeSourceFiber A x`,
pulled back along `edgeSourceFiberTarget A x : edgeSourceFiber A x ⟶ A`. -/
abbrev underSliceMarking (A : SSet.{u}) (W : EdgeMarking A) (x : A _⦋0⦌) :
    EdgeMarking (edgeSourceFiber A x) :=
  pullbackEdgeMarkingAlong (edgeSourceFiberTarget A x) W

/-- The induced weak-equivalence edge marking on the under-slice target pullback
`pullback ell (edgeSourceFiberTarget L (ell x))`. -/
abbrev underSlicePullbackMarking {A L : SSet.{u}} (ell : A ⟶ L) (W : EdgeMarking A) (x : A _⦋0⦌) :
    EdgeMarking (pullback ell (edgeSourceFiberTarget L (ell.app (op ⦋0⦌) x))) :=
  pullbackEdgeMarkingAlong (pullback.fst ell (edgeSourceFiberTarget L (ell.app (op ⦋0⦌) x))) W

/-- `edgeSourceFiberToTargetPullback ell x` strictly preserves and reflects the induced markings. -/
theorem edgeSourceFiberToTargetPullback_reflectsMarking
    {A L : SSet.{u}} (ell : A ⟶ L) (W : EdgeMarking A) (x : A _⦋0⦌)
    (e : (edgeSourceFiber A x) _⦋1⦌) :
    (underSlicePullbackMarking ell W x).marked
        ((edgeSourceFiberToTargetPullback ell x).app (op ⦋1⦌) e) ↔
      (underSliceMarking A W x).marked e := by
  change W.marked (((edgeSourceFiberToTargetPullback ell x ≫
      pullback.fst ell (edgeSourceFiberTarget L (ell.app (op ⦋0⦌) x))).app (op ⦋1⦌)) e) ↔
    W.marked ((edgeSourceFiberTarget A x).app (op ⦋1⦌) e)
  rw [edgeSourceFiberToTargetPullback, pullback.lift_fst]

/-- `edgeSourceFiberToTargetPullback ell x` preserves the induced marking. -/
lemma edgeSourceFiberToTargetPullback_preservesMarking
    {A L : SSet.{u}} (ell : A ⟶ L) (W : EdgeMarking A) (x : A _⦋0⦌)
    (e : (edgeSourceFiber A x) _⦋1⦌) (he : (underSliceMarking A W x).marked e) :
    (underSlicePullbackMarking ell W x).marked
      ((edgeSourceFiberToTargetPullback ell x).app (op ⦋1⦌) e) :=
  (edgeSourceFiberToTargetPullback_reflectsMarking ell W x e).2 he

/-- General helper: for a factorization `f ≫ g` where `g` is a `W₂`-localization and `f` preserves
markings `W₁ → W₂`, `f ≫ g` is a `W₁`-localization iff `f` is an `IsWLocalizationEquivalence`. -/
private theorem mappingLocalization_comp_iff_isWLocalizationEquivalence
    {X Y Z : SSet.QCat.{u}} {W₁ : EdgeMarking X.obj} {W₂ : EdgeMarking Y.obj}
    (f : X.obj ⟶ Y.obj)
    (hMark : ∀ e : X.obj _⦋1⦌, W₁.marked e → W₂.marked (f.app (op ⦋1⦌) e))
    (g : Y ⟶ Z)
    (hg : MappingQuasicategoryLocalizationProperty W₂ g) :
    MappingQuasicategoryLocalizationProperty W₁
        ((ObjectProperty.homMk f : X ⟶ Y) ≫ g) ↔
      IsWLocalizationEquivalence W₁ W₂ f hMark := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.Quasicategory Z.obj := Z.property
  have hInv : InvertsMarkedEdges W₁ (f ≫ g.hom) := by
    intro e he
    have he2 := hg.inverts _ (hMark e he)
    have heq : ((SSet.Edge.mk' e).map (f ≫ g.hom)).edge =
        ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g.hom).edge := rfl
    exact edgeIsEquivalence_of_edge_eq _ _ heq he2
  have hfacQ : ∀ Q : SSet.QCat.{u},
      have : SSet.Quasicategory Q.obj := Q.property
      have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
      have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
        relativeInternalHom_quasicategory_of_quasicategory W₁
      have : SSet.Quasicategory (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
        relativeInternalHom_quasicategory_of_quasicategory W₂
      (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecompToRelative W₂ g.hom Q.obj hg.1) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₂ Q.obj inferInstance) ≫
      relativeInternalHomPrecompQCatOfMarking f hMark Q := by
    intro Q
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₁
    have : SSet.Quasicategory (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₂
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    have hpre : ((relativeInternalHomPrecompQCatOfMarking f hMark Q).hom :
        (relativeInternalHom W₂ Q.obj : SSet.{u}) ⟶ (relativeInternalHom W₁ Q.obj : SSet.{u})) ≫
        (relativeInternalHom W₁ Q.obj).ι =
        (relativeInternalHom W₂ Q.obj).ι ≫ internalHomPrecomp f Q.obj := by
      dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
      exact SSet.Subcomplex.lift_ι _ _
    exact (internalHomPrecompToRelative_comp_inclusion W₁ (f ≫ g.hom) Q.obj hInv).trans <| by
      rw [← internalHomPrecomp_comp, ← internalHomPrecompToRelative_comp_inclusion W₂ g.hom Q.obj hg.1,
        Category.assoc, ← hpre]
      exact (Category.assoc
        (internalHomPrecompToRelative W₂ g.hom Q.obj hg.1)
        ((relativeInternalHomPrecompQCatOfMarking f hMark Q).hom :
          (relativeInternalHom W₂ Q.obj : SSet.{u}) ⟶ (relativeInternalHom W₁ Q.obj : SSet.{u}))
        (relativeInternalHom W₁ Q.obj).ι).symm
  constructor
  · intro hLoc Q
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₁
    have h1 := mappingLocalization_canonical_isBicategoricalEquivalence hLoc Q
    have h2 := mappingLocalization_canonical_isBicategoricalEquivalence hg Q
    have h1' : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
          internalHomQCat Z.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W₁ Q.obj inferInstance) := h1
    rw [hfacQ Q] at h1'
    exact IsBicategoricalEquivalence.of_comp_left h2 h1'
  · intro hW
    refine ⟨hInv, fun Q ↦ ?_⟩
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₁
    have h2 := mappingLocalization_canonical_isBicategoricalEquivalence hg Q
    have hcomp : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
          internalHomQCat Z.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W₁ Q.obj inferInstance) := by
      rw [hfacQ Q]
      exact h2.comp (hW Q)
    exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical W₁ _ Q hInv quasicategory_ihom hcomp⟩

/-- **Bidirectional direct-DG under-slice localization characterization**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat`,
`edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x` is a mapping-quasicategory
localization at `underSliceMarking` if and only if
`edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x` is an
`IsWLocalizationEquivalence`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
      quasicategory_of_leftFibration
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
    MappingQuasicategoryLocalizationProperty
        (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
        (ObjectProperty.homMk
          (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x) :
          (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) ↔
      IsWLocalizationEquivalence
        (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
        (underSlicePullbackMarking directDGCoherentNerveToLocalizedQCatMap.hom
          directDGQCatEdgeMarking x)
        (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x)
        (edgeSourceFiberToTargetPullback_preservesMarking
          directDGCoherentNerveToLocalizedQCatMap.hom directDGQCatEdgeMarking x) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
    directDGHomotopyCoherentNerveQCat.property
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
    quasicategory_of_leftFibration
      (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
  have : SSet.Quasicategory
      (edgeSourceFiber directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_leftFibration
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
  have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_leftFibration
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
  let ell := directDGCoherentNerveToLocalizedQCatMap.hom
  let X : SSet.QCat.{1} := ⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩
  let Y : SSet.QCat.{1} :=
    ⟨pullback ell (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
      (ell.app (op ⦋0⦌) x)), inferInstance⟩
  let Z : SSet.QCat.{1} :=
    ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj (ell.app (op ⦋0⦌) x), inferInstance⟩
  let g : Y ⟶ Z := ObjectProperty.homMk
    (pullback.snd ell (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
      (ell.app (op ⦋0⦌) x)))
  have hg : MappingQuasicategoryLocalizationProperty
      (underSlicePullbackMarking ell directDGQCatEdgeMarking x) g :=
    directDG_edgeSourceFiberTarget_pullback_mappingLocalization (ell.app (op ⦋0⦌) x)
  have hcomp :
      (ObjectProperty.homMk (edgeSourceFiberMap ell x) : X ⟶ Z) =
      (ObjectProperty.homMk (edgeSourceFiberToTargetPullback ell x) : X ⟶ Y) ≫ g := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact edgeSourceFiberMap_eq_comp_targetPullback ell x
  dsimp only
  rw [hcomp]
  exact mappingLocalization_comp_iff_isWLocalizationEquivalence (X := X) (Y := Y) (Z := Z)
    (edgeSourceFiberToTargetPullback ell x)
    (edgeSourceFiberToTargetPullback_preservesMarking ell directDGQCatEdgeMarking x)
    g hg

/-! ### Dual Over-Slice (`overSliceObj`) Pullback Factorization -/

/-- The over-slice simplicial set `Q_{/x}` realized as the simplicial opposite of the under-slice
`(Qᵒᵖ)_{x/}`, matching `overSliceEdgeSourceProjection`. -/
abbrev overSliceObj (Q : SSet.{u}) (x : Q _⦋0⦌) : SSet.{u} :=
  SSet.opFunctor.{u}.obj (edgeSourceFiber (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x))

/-- The induced map on over-slices `overSliceMap ell x : overSliceObj A x ⟶ overSliceObj L (ell x)`. -/
def overSliceMap {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    overSliceObj A x ⟶ overSliceObj L (ell.app (op ⦋0⦌) x) :=
  SSet.opFunctor.{u}.map
    (edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm x) ≫
      (eqToIso (by
        congr 1)).hom)

lemma overSliceMap_comp_proj {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    overSliceMap ell x ≫ overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) x) =
      overSliceEdgeSourceProjection A x ≫ ell := by
  dsimp only [overSliceMap, overSliceEdgeSourceProjection]
  rw [← Category.assoc, ← Functor.map_comp]
  have hinner : edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm x) ≫
      edgeSourceFiberTarget (SSet.opFunctor.{u}.obj L)
        ((SSet.opFunctor.{u}.map ell).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      edgeSourceFiberTarget (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm x) ≫
        SSet.opFunctor.{u}.map ell := by
    have hNat : (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctor.{u}.map ell) ≫
        internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj L) =
        internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj A) ≫ SSet.opFunctor.{u}.map ell := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f; rfl
    change (edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm x) ≫
        edgeSourceFiberToHom (SSet.opFunctor.{u}.obj L) _) ≫
        internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj L) =
      edgeSourceFiberToHom (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm x) ≫
        internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj A) ≫ SSet.opFunctor.{u}.map ell
    have hsnd : edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm x) ≫
        edgeSourceFiberToHom (SSet.opFunctor.{u}.obj L) _ =
        edgeSourceFiberToHom (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm x) ≫
          (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctor.{u}.map ell) :=
      pullback.lift_snd _ _ _
    rw [hsnd, Category.assoc, hNat]
  change SSet.opFunctor.{u}.map
      (edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm x) ≫
        edgeSourceFiberTarget (SSet.opFunctor.{u}.obj L)
          ((SSet.opFunctor.{u}.map ell).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) ≫
      opFunctorSelfEquivalence.{u}.unitIso.inv.app L = _
  rw [hinner, Functor.map_comp, Category.assoc]
  have hnat := opFunctorSelfEquivalence.{u}.unitIso.inv.naturality ell
  exact congrArg (SSet.opFunctor.{u}.map
    (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm x)) ≫ ·) hnat

/-- First factor of `overSliceMap ell x` into the over-slice source pullback
`pullback ell (overSliceEdgeSourceProjection L (ell x))`. -/
def overSliceToSourcePullback {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    overSliceObj A x ⟶ pullback ell (overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) x)) :=
  pullback.lift
    (overSliceEdgeSourceProjection A x)
    (overSliceMap ell x)
    (overSliceMap_comp_proj ell x).symm

/-- Canonical factorization of `overSliceMap ell x` through `overSliceToSourcePullback ell x`. -/
theorem overSliceMap_eq_comp_sourcePullback {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    overSliceMap ell x =
      overSliceToSourcePullback ell x ≫
        pullback.snd ell (overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) x)) :=
  (pullback.lift_snd _ _ _).symm

/-- Induced weak-equivalence marking on `overSliceObj A x`. -/
abbrev overSliceMarking (A : SSet.{u}) (W : EdgeMarking A) (x : A _⦋0⦌) :
    EdgeMarking (overSliceObj A x) :=
  pullbackEdgeMarkingAlong (overSliceEdgeSourceProjection A x) W

/-- Induced weak-equivalence marking on `pullback ell (overSliceEdgeSourceProjection L (ell x))`. -/
abbrev overSlicePullbackMarking {A L : SSet.{u}} (ell : A ⟶ L) (W : EdgeMarking A) (x : A _⦋0⦌) :
    EdgeMarking (pullback ell (overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) x))) :=
  pullbackEdgeMarkingAlong
    (pullback.fst ell (overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) x))) W

/-- `overSliceToSourcePullback ell x` strictly preserves and reflects the induced markings. -/
theorem overSliceToSourcePullback_reflectsMarking
    {A L : SSet.{u}} (ell : A ⟶ L) (W : EdgeMarking A) (x : A _⦋0⦌)
    (e : (overSliceObj A x) _⦋1⦌) :
    (overSlicePullbackMarking ell W x).marked
        ((overSliceToSourcePullback ell x).app (op ⦋1⦌) e) ↔
      (overSliceMarking A W x).marked e := by
  change W.marked (((overSliceToSourcePullback ell x ≫
      pullback.fst ell (overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) x))).app (op ⦋1⦌)) e) ↔
    W.marked ((overSliceEdgeSourceProjection A x).app (op ⦋1⦌) e)
  rw [overSliceToSourcePullback, pullback.lift_fst]

lemma overSliceToSourcePullback_preservesMarking
    {A L : SSet.{u}} (ell : A ⟶ L) (W : EdgeMarking A) (x : A _⦋0⦌)
    (e : (overSliceObj A x) _⦋1⦌) (he : (overSliceMarking A W x).marked e) :
    (overSlicePullbackMarking ell W x).marked
      ((overSliceToSourcePullback ell x).app (op ⦋1⦌) e) :=
  (overSliceToSourcePullback_reflectsMarking ell W x e).2 he

/-- **Bidirectional direct-DG over-slice localization characterization**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat`,
`overSliceMap directDGCoherentNerveToLocalizedQCatMap.hom x` is a mapping-quasicategory
localization at `overSliceMarking` if and only if
`overSliceToSourcePullback directDGCoherentNerveToLocalizedQCatMap.hom x` is an
`IsWLocalizationEquivalence`. -/
theorem directDG_overSliceMap_mappingLocalization_iff_sourcePullback
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory (overSliceObj directDGHomotopyCoherentNerveQCat.obj x) :=
      quasicategory_of_rightFibration
        (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj x)
    have : SSet.Quasicategory
        (overSliceObj directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_rightFibration
        (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    have : RightFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.Quasicategory (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
      quasicategory_of_rightFibration
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
    MappingQuasicategoryLocalizationProperty
        (overSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
        (ObjectProperty.homMk
          (overSliceMap directDGCoherentNerveToLocalizedQCatMap.hom x) :
          (⟨overSliceObj directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨overSliceObj directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) ↔
      IsWLocalizationEquivalence
        (overSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
        (overSlicePullbackMarking directDGCoherentNerveToLocalizedQCatMap.hom
          directDGQCatEdgeMarking x)
        (overSliceToSourcePullback directDGCoherentNerveToLocalizedQCatMap.hom x)
        (overSliceToSourcePullback_preservesMarking
          directDGCoherentNerveToLocalizedQCatMap.hom directDGQCatEdgeMarking x) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
    directDGHomotopyCoherentNerveQCat.property
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : SSet.Quasicategory (overSliceObj directDGHomotopyCoherentNerveQCat.obj x) :=
    quasicategory_of_rightFibration
      (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj x)
  have : SSet.Quasicategory
      (overSliceObj directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_rightFibration
      (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
  have : RightFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback directDGCoherentNerveToLocalizedQCatMap.hom
      (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_rightFibration
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
  let ell := directDGCoherentNerveToLocalizedQCatMap.hom
  let X : SSet.QCat.{1} := ⟨overSliceObj directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩
  let Y : SSet.QCat.{1} :=
    ⟨pullback ell (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
      (ell.app (op ⦋0⦌) x)), inferInstance⟩
  let Z : SSet.QCat.{1} :=
    ⟨overSliceObj directDGEquivalenceForcingQCat.obj (ell.app (op ⦋0⦌) x), inferInstance⟩
  let g : Y ⟶ Z := ObjectProperty.homMk
    (pullback.snd ell (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
      (ell.app (op ⦋0⦌) x)))
  have hg : MappingQuasicategoryLocalizationProperty
      (overSlicePullbackMarking ell directDGQCatEdgeMarking x) g :=
    directDG_overSlice_pullback_mappingLocalization (ell.app (op ⦋0⦌) x)
  have hcomp :
      (ObjectProperty.homMk (overSliceMap ell x) : X ⟶ Z) =
      (ObjectProperty.homMk (overSliceToSourcePullback ell x) : X ⟶ Y) ≫ g := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact overSliceMap_eq_comp_sourcePullback ell x
  dsimp only
  rw [hcomp]
  exact mappingLocalization_comp_iff_isWLocalizationEquivalence (X := X) (Y := Y) (Z := Z)
    (overSliceToSourcePullback ell x)
    (overSliceToSourcePullback_preservesMarking ell directDGQCatEdgeMarking x)
    g hg

end UnderSliceAndOverSliceReduction

/-! ## Section 2: Calculus-of-Fractions Essential Surjectivity & Roof-Edge Lifting -/

section CalculusOfFractionsUnderSliceAndOverSliceEssSurj

private lemma usEdgeIsEquivalence_of_edge_eq {Q : SSet.{u}} [SSet.Quasicategory Q]
    {a b c d : Q _⦋0⦌} {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₁) : EdgeIsEquivalence e₂ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst ha; subst hb
  have heq : e₁ = e₂ := by cases e₁; cases e₂; congr
  exact heq ▸ he

private lemma usEdge_id_yonedaEquiv {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have h0 : SSet.yonedaEquiv (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
      (Δ[0] : SSet.{u}).σ (0 : Fin 1) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) :=
    Subsingleton.elim _ _
  rw [h0]
  have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm x)
    (SimplexCategory.σ (0 : Fin 1)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have happ : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x :=
    Equiv.apply_symm_apply SSet.yonedaEquiv x
  rw [happ] at hnat
  exact hnat

private lemma usYonedaEquiv_delta_comp {Q : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Q) (i : Fin 2) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ e) = Q.δ i (SSet.yonedaEquiv e) := by
  rw [SSet.yonedaEquiv_comp]
  have hnat := NatTrans.naturality_apply e (SimplexCategory.δ i).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = SSet.yonedaEquiv (SSet.stdSimplex.δ i) := by
    apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  rw [hstd] at hnat
  exact hnat

private lemma usEndpointVertex_app0 {Q : SSet.{u}} (x : Q _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (endpointVertex Q x).app (op ⦋0⦌) t = x := by
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i; fin_cases i; rfl
  rw [hid, op_id, Q.map_id]; rfl

private lemma usYonedaEquiv_endpointVertex {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv (endpointVertex Q x) = x :=
  usEndpointVertex_app0 x (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))

private lemma usEndpointVertex_app1 {Q : SSet.{u}} (x : Q _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (endpointVertex Q x).app (op ⦋1⦌) t = (SSet.Edge.id x).edge := by
  have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
    ext i; fin_cases i <;> rfl
  change Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = Q.map (SimplexCategory.σ (0 : Fin 1)).op x
  rw [hσ]

private lemma usArrowVertexOfEdge_eval0 {Q : SSet.{u}} (f : Q _⦋1⦌) :
    (internalHomEdgeEval₀ Q).app (op ⦋0⦌) (arrowVertexOfEdge f) = Q.δ (1 : Fin 2) f := by
  rw [internalHomEdgeEval₀, internalHomEvaluationAtVertex_app_vertex]
  have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) Q (arrowVertexOfEdge f) =
      SSet.yonedaEquiv.symm f := by
    unfold internalHomVertexMap arrowVertexOfEdge
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  rw [hmap]
  have hv0 : stdSimplex1Vertex0.{u} = SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) := by
    apply SSet.stdSimplex.objEquiv.injective; ext k; fin_cases k; rfl
  rw [hv0]
  rw [← SSet.yonedaEquiv_comp, usYonedaEquiv_delta_comp, Equiv.apply_symm_apply]

private lemma usArrowVertexOfEdge_eval1 {Q : SSet.{u}} (f : Q _⦋1⦌) :
    (internalHomEdgeEval₁ Q).app (op ⦋0⦌) (arrowVertexOfEdge f) = Q.δ (0 : Fin 2) f := by
  rw [internalHomEdgeEval₁, internalHomEvaluationAtVertex_app_vertex]
  have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) Q (arrowVertexOfEdge f) =
      SSet.yonedaEquiv.symm f := by
    unfold internalHomVertexMap arrowVertexOfEdge
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  rw [hmap]
  have hv1 : stdSimplex1Vertex1.{u} = SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) := by
    apply SSet.stdSimplex.objEquiv.injective; ext k; fin_cases k; rfl
  rw [hv1]
  rw [← SSet.yonedaEquiv_comp, usYonedaEquiv_delta_comp, Equiv.apply_symm_apply]

/-- Construct a vertex of `edgeSourceFiber Q x` from an edge `f : Q _⦋1⦌` with source `x`. -/
def edgeSourceFiberVertexOfEdge {Q : SSet.{u}} {x : Q _⦋0⦌} (f : Q _⦋1⦌)
    (hf : Q.δ (1 : Fin 2) f = x) : (edgeSourceFiber Q x) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (𝟙 (Δ[0] : SSet.{u}))
    (SSet.yonedaEquiv.symm (arrowVertexOfEdge f))
    (by
      apply SSet.yonedaEquiv.injective
      rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        usArrowVertexOfEdge_eval0, hf, usYonedaEquiv_endpointVertex]))

lemma edgeSourceFiberToHom_vertexOfEdge {Q : SSet.{u}} {x : Q _⦋0⦌} (f : Q _⦋1⦌)
    (hf : Q.δ (1 : Fin 2) f = x) :
    (edgeSourceFiberToHom Q x).app (op ⦋0⦌) (edgeSourceFiberVertexOfEdge f hf) =
      arrowVertexOfEdge f := by
  dsimp only [edgeSourceFiberVertexOfEdge, edgeSourceFiberToHom]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- **Unconditional calculus-of-left-fractions roof-edge lifting in the under-slice pullback**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat` and every vertex `z` of
`pullback ell (edgeSourceFiberTarget L (ell x))`, there exists a vertex `u` of
`edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x`, a `DirectDGGeneratedWeakEquivalence`
`w`, and an edge `σ` in `pullback ell (edgeSourceFiberTarget L (ell x))` from `z` to
`(edgeSourceFiberToTargetPullback ell x).app (op ⦋0⦌) u` whose projection to `A` is the nerve
edge of `w` and whose projection to `edgeSourceFiber L (ell x)` is an equivalence edge. -/
theorem directDG_underSliceTargetPullback_exists_roofEdge_to_image
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (z : (pullback directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) _⦋0⦌) :
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    ∃ (u : (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) _⦋0⦌)
      (Y Q : DirectDGSimplicialCategory) (w : Y ⟶ Q)
      (σ : (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) _⦋1⦌),
      DirectDGGeneratedWeakEquivalence w ∧
      (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).δ (1 : Fin 2) σ = z ∧
      (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).δ (0 : Fin 2) σ =
        (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x).app
          (op ⦋0⦌) u ∧
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).app (op ⦋1⦌) σ =
        ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge ∧
      EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))).app (op ⦋1⦌) σ)) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let xL : L.obj _⦋0⦌ := ell.hom.app (op ⦋0⦌) x
  have : SSet.Quasicategory (edgeSourceFiber L.obj xL) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj xL)
  let yA : A.obj _⦋0⦌ := (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z
  let zL : (edgeSourceFiber L.obj xL) _⦋0⦌ :=
    (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z
  let eVert : ((ihom (Δ[1] : SSet.{1})).obj L.obj) _⦋0⦌ :=
    (edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌) zL
  let eL : L.obj _⦋1⦌ := SSet.yonedaEquiv
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj L.obj)).symm eVert))
  have heVert : arrowVertexOfEdge eL = eVert := by
    simp only [arrowVertexOfEdge, eL, Equiv.symm_apply_apply,
      MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have heL_src : L.obj.δ (1 : Fin 2) eL = xL := by
    rw [← usArrowVertexOfEdge_eval0, heVert]
    have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (pullback.condition (f := endpointVertex L.obj xL) (g := internalHomEdgeEval₀ L.obj))) zL
    change (pullback.snd (endpointVertex L.obj xL) (internalHomEdgeEval₀ L.obj) ≫
      internalHomEdgeEval₀ L.obj).app (op ⦋0⦌) zL = xL
    rw [← hcond]
    exact usEndpointVertex_app0 xL
      ((pullback.fst (endpointVertex L.obj xL) (internalHomEdgeEval₀ L.obj)).app (op ⦋0⦌) zL)
  have heL_tgt : L.obj.δ (0 : Fin 2) eL = ell.hom.app (op ⦋0⦌) yA := by
    rw [← usArrowVertexOfEdge_eval1, heVert]
    have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (pullback.condition (f := ell.hom) (g := edgeSourceFiberTarget L.obj xL))) z
    exact hcond.symm
  obtain ⟨X, hX_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject x)
  obtain ⟨Y, hY_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject yA)
  have hX : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X) = x :=
    congrArg (fun o ↦ o.as.as) hX_ho
  have hY : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm Y) = yA :=
    congrArg (fun o ↦ o.as.as) hY_ho
  let eEdge : SSet.Edge
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)))
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y))) :=
    SSet.Edge.mk eL (by rw [heL_src, hX]) (by rw [heL_tgt, hY])
  obtain ⟨Q, f, w, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_leftRoof_ordinary (X := X) (Y := Y) (edgeHomotopyClass eEdge)
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  let f_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let w_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let ef := ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).map
    ell.hom
  let ew := ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).map
    ell.hom
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csTop : SSet.Edge.CompStruct eEdge ew ef := compStructOfHomotopyCompEq eEdge ew ef hroof
  let csBot : SSet.Edge.CompStruct (SSet.Edge.id _) ef ef := SSet.Edge.CompStruct.idComp ef
  have hdiag : L.obj.δ (1 : Fin 3) csTop.simplex = L.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sqL : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowSquareMap csTop.simplex csBot.simplex hdiag
  have hsqL_ev0 : sqL ≫ internalHomEdgeEval₀ L.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}) ≫ endpointVertex L.obj xL := by
    apply SSet.yonedaEquiv.injective
    dsimp only [internalHomEdgeEval₀, stdSimplex1Vertex0]
    rw [SSet.yonedaEquiv_comp, arrowSquareMap_eval0, csBot.d₂]
    change (SSet.Edge.id (ell.hom.app (op ⦋0⦌)
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm X)))).edge = _
    rw [hX, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, usEdge_id_yonedaEquiv,
      Equiv.symm_apply_apply]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, usYonedaEquiv_endpointVertex]
  let sqL_fib : (Δ[1] : SSet.{1}) ⟶ edgeSourceFiber L.obj xL :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})) sqL hsqL_ev0.symm
  have hsqL_ev1 : sqL_fib ≫ edgeSourceFiberTarget L.obj xL =
      SSet.yonedaEquiv.symm w_A ≫ ell.hom := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv ((sqL_fib ≫ edgeSourceFiberToHom L.obj xL) ≫
        internalHomEdgeEval₁ L.obj) = _
    have hsnd : sqL_fib ≫ edgeSourceFiberToHom L.obj xL = sqL := pullback.lift_snd _ _ _
    rw [hsnd]
    dsimp only [internalHomEdgeEval₁, stdSimplex1Vertex1]
    rw [SSet.yonedaEquiv_comp, arrowSquareMap_eval1, csTop.d₀,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  let σ_map : (Δ[1] : SSet.{1}) ⟶ pullback ell.hom (edgeSourceFiberTarget L.obj xL) :=
    pullback.lift (SSet.yonedaEquiv.symm w_A) sqL_fib hsqL_ev1.symm
  let σ := SSet.yonedaEquiv σ_map
  have hf_src : A.obj.δ (1 : Fin 2) f_A = x := by
    rw [← hX]
    exact ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
  let u : (edgeSourceFiber A.obj x) _⦋0⦌ := edgeSourceFiberVertexOfEdge f_A hf_src
  have hσ_fst : (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋1⦌) σ = w_A := by
    change (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋1⦌)
        (SSet.yonedaEquiv σ_map) = w_A
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hσ_snd : (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋1⦌) σ =
      SSet.yonedaEquiv sqL_fib := by
    change (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋1⦌)
        (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hσ_d1 : (pullback ell.hom (edgeSourceFiberTarget L.obj xL)).δ (1 : Fin 2) σ = z := by
    rw [← usYonedaEquiv_delta_comp, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq,
      Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [usYonedaEquiv_delta_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      have hw_src : A.obj.δ (1 : Fin 2) w_A = yA := by
        rw [← hY]
        exact ((CategoryTheory.nerve.edgeMk w).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
      exact hw_src
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · rw [Category.assoc, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [usYonedaEquiv_delta_comp, arrowSquareMap_src, csTop.d₂, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact heVert
  have hσ_d0 : (pullback ell.hom (edgeSourceFiberTarget L.obj xL)).δ (0 : Fin 2) σ =
      (edgeSourceFiberToTargetPullback ell.hom x).app (op ⦋0⦌) u := by
    rw [← usYonedaEquiv_delta_comp, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq,
      Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [usYonedaEquiv_delta_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      change A.obj.δ (0 : Fin 2) w_A =
        ((edgeSourceFiberToTargetPullback ell.hom x ≫
          pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌)) u
      rw [edgeSourceFiberToTargetPullback, pullback.lift_fst]
      change A.obj.δ (0 : Fin 2) w_A =
        (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) ((edgeSourceFiberToHom A.obj x).app (op ⦋0⦌) u)
      rw [edgeSourceFiberToHom_vertexOfEdge, usArrowVertexOfEdge_eval1]
      have hw_tgt : A.obj.δ (0 : Fin 2) w_A =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            (CategoryTheory.nerveEquiv.symm Q) :=
        ((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
      have hf_tgt : A.obj.δ (0 : Fin 2) f_A =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            (CategoryTheory.nerveEquiv.symm Q) :=
        ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
      exact hw_tgt.trans hf_tgt.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · rw [Category.assoc, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [usYonedaEquiv_delta_comp, arrowSquareMap_tgt, csBot.d₀, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change arrowVertexOfEdge ef.edge =
          ((edgeSourceFiberToTargetPullback ell.hom x ≫
            pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL) ≫
            edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌)) u
        rw [← Category.assoc, ← edgeSourceFiberMap_eq_comp_targetPullback]
        have hsnd : edgeSourceFiberMap ell.hom x ≫ edgeSourceFiberToHom L.obj xL =
            edgeSourceFiberToHom A.obj x ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
          pullback.lift_snd _ _ _
        rw [hsnd]
        change arrowVertexOfEdge ef.edge =
          ((ihom (Δ[1] : SSet.{1})).map ell.hom).app (op ⦋0⦌)
            ((edgeSourceFiberToHom A.obj x).app (op ⦋0⦌) u)
        rw [edgeSourceFiberToHom_vertexOfEdge]
        unfold arrowVertexOfEdge
        change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm ef.edge)) =
          SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
            (ihom (Δ[1] : SSet.{1})).map ell.hom)
        congr 1
        apply MonoidalClosed.uncurry_injective
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_curry]
        ext U ⟨v, _⟩
        change (SSet.yonedaEquiv.symm ef.edge).app U v =
          ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U v)
        have hef_eq : SSet.yonedaEquiv.symm ef.edge = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        rw [hef_eq]; rfl
  have hfib_equiv : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv sqL_fib)) := by
    refine LeftFibration.edgeIsEquivalence_of_map (edgeSourceFiberTarget L.obj xL)
      (SSet.Edge.mk' (SSet.yonedaEquiv sqL_fib)) ?_
    have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL_fib)).map
        (edgeSourceFiberTarget L.obj xL)).edge = ew.edge := by
      change (edgeSourceFiberTarget L.obj xL).app (op ⦋1⦌) (SSet.yonedaEquiv sqL_fib) = ew.edge
      rw [← SSet.yonedaEquiv_comp, hsqL_ev1, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    exact edgeIsEquivalence_of_edge_eq _ _ hev1
      (directDGOrdinaryNerveToLocalizedQCat_inverts_generated w hw)
  refine ⟨u, Y, Q, w, σ, hw, hσ_d1, hσ_d0, hσ_fst, ?_⟩
  exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' (SSet.yonedaEquiv sqL_fib)) hσ_snd hfib_equiv

/-- **Unconditional essential surjectivity of the direct-DG under-slice comparison map**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat`,
`hoFunctor.map (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x)` is essentially
surjective. -/
theorem directDG_edgeSourceFiberMap_hoFunctor_essSurj
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    (SSet.hoFunctor.map
      (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x)).toFunctor.EssSurj where
  mem_essImage b := by
    let A := directDGHomotopyCoherentNerveQCat
    let L := directDGEquivalenceForcingQCat
    let ell := directDGCoherentNerveToLocalizedQCatMap
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    let xL := ell.hom.app (op ⦋0⦌) x
    have : SSet.Quasicategory (edgeSourceFiber L.obj xL) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj xL)
    let yL : L.obj _⦋0⦌ := (edgeSourceFiberTarget L.obj xL).app (op ⦋0⦌) b.as.as
    obtain ⟨yA, hyA⟩ := directDGCoherentNerveToLocalizedQCat_vertex_bijective.2 yL
    let zPB : (pullback ell.hom (edgeSourceFiberTarget L.obj xL)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm yA) (SSet.yonedaEquiv.symm b.as.as) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact hyA))
    obtain ⟨u, Y, Q, w, σ, _, hσ_d1, hσ_d0, _, hσ_equiv⟩ :=
      directDG_underSliceTargetPullback_exists_roofEdge_to_image x zPB
    let σL := (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋1⦌) σ
    have hσL_d1 : (edgeSourceFiber L.obj xL).δ (1 : Fin 2) σL = b.as.as := by
      have hnat := NatTrans.naturality_apply
        (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL))
        (SimplexCategory.δ (1 : Fin 2)).op σ
      refine hnat.symm.trans ?_
      change (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌)
        ((pullback ell.hom (edgeSourceFiberTarget L.obj xL)).δ (1 : Fin 2) σ) = b.as.as
      rw [hσ_d1]
      dsimp only [zPB]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have hσL_d0 : (edgeSourceFiber L.obj xL).δ (0 : Fin 2) σL =
        (edgeSourceFiberMap ell.hom x).app (op ⦋0⦌) u := by
      have hnat := NatTrans.naturality_apply
        (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL))
        (SimplexCategory.δ (0 : Fin 2)).op σ
      refine hnat.symm.trans ?_
      change (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌)
        ((pullback ell.hom (edgeSourceFiberTarget L.obj xL)).δ (0 : Fin 2) σ) = _
      rw [hσ_d0]
      change ((edgeSourceFiberToTargetPullback ell.hom x ≫
          pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌)) u = _
      rw [← edgeSourceFiberMap_eq_comp_targetPullback]
    let e₂ : SSet.Edge b.as.as ((edgeSourceFiberMap ell.hom x).app (op ⦋0⦌) u) :=
      SSet.Edge.mk σL hσL_d1 hσL_d0
    have he₂ : IsIso (edgeHomotopyClass e₂) :=
      edgeIsEquivalence_of_edge_eq e₂ (SSet.Edge.mk' σL) rfl hσ_equiv
    exact ⟨homotopyObject u, ⟨(asIso (edgeHomotopyClass e₂)).symm⟩⟩

end CalculusOfFractionsUnderSliceAndOverSliceEssSurj

/-! ## Section 3: Unconditional Under-Slice Left-Roof & Over-Slice Right-Roof Equivalences -/

section UnderSliceLeftRoofAndOverSliceRightRoofEquivalences

local instance usPullbackCornerIndexCategory : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance usPushoutCornerIndexCategory : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- The fiberwise left-roof under-slice `underSliceLeftRoof A W x`: pullback of `rightRoofQCat A W`
along `endpointVertex A.obj x` at the source (`left`) vertex of `rightRoofToArrow A W`.
Vertices represent left roofs `x --f→ y' ←w-- y` with `w ∈ W`. -/
abbrev underSliceLeftRoof (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  pullback (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)

/-- The induced edge marking on `underSliceLeftRoof A W x`, pulled back from
`rightRoofEdgeMarking A W`. -/
abbrev underSliceLeftRoofMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    EdgeMarking (underSliceLeftRoof A W x) :=
  pullbackEdgeMarkingAlong
    (pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj))
    (rightRoofEdgeMarking A W)

/-- Degenerate-roof inclusion `edgeSourceFiber A.obj x ⟶ underSliceLeftRoof A W x`
sending `(x → y)` to `(x → y ←id y)`. -/
def edgeSourceFiberToUnderSliceLeftRoof (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    edgeSourceFiber A.obj x ⟶ underSliceLeftRoof A W x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj))
    (edgeSourceFiberToHom A.obj x ≫ (arrowToRightRoof A W).hom)
    (by
      rw [Category.assoc, ← Category.assoc (arrowToRightRoof A W).hom,
        show (arrowToRightRoof A W).hom ≫ (rightRoofToArrow A W).hom = 𝟙 _ from
          congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow A W),
        Category.id_comp]
      exact pullback.condition)

/-- Roof-forgetting projection `underSliceLeftRoof A W x ⟶ edgeSourceFiber A.obj x`
sending `(x → y' ←w y)` to `(x → y')`. -/
def underSliceLeftRoofToEdgeSourceFiber (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A W x ⟶ edgeSourceFiber A.obj x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj))
    (pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
      (rightRoofToArrow A W).hom)
    (by
      rw [Category.assoc]
      exact pullback.condition)

lemma edgeSourceFiberToUnderSliceLeftRoof_comp_proj (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    edgeSourceFiberToUnderSliceLeftRoof A W x ≫ underSliceLeftRoofToEdgeSourceFiber A W x =
      𝟙 (edgeSourceFiber A.obj x) := by
  apply pullback.hom_ext
  · simp [edgeSourceFiberToUnderSliceLeftRoof, underSliceLeftRoofToEdgeSourceFiber]
  · simp only [edgeSourceFiberToUnderSliceLeftRoof, underSliceLeftRoofToEdgeSourceFiber,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
    have hcomp : (arrowToRightRoof A W).hom ≫ (rightRoofToArrow A W).hom =
        𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj) :=
      congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow A W)
    rw [hcomp, Category.comp_id]
    rfl

lemma edgeSourceFiberToUnderSliceLeftRoof_preservesMarking (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (e : (edgeSourceFiber A.obj x) _⦋1⦌)
    (he : (underSliceMarking A.obj W x).marked e) :
    (underSliceLeftRoofMarking A W x).marked
      ((edgeSourceFiberToUnderSliceLeftRoof A W x).app (op ⦋1⦌) e) := by
  have hePointwise : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked
      ((edgeSourceFiberToHom A.obj x).app (op ⦋1⦌) e) := by
    intro k
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases j
    · have h0 : (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌)
          ((edgeSourceFiberToHom A.obj x).app (op ⦋1⦌) e) = (SSet.Edge.id x).edge := by
        have hc := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌))
          (pullback.condition (f := endpointVertex A.obj x) (g := internalHomEdgeEval₀ A.obj))) e
        change (pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj) ≫
          internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) e = _
        rw [← hc]
        exact usEndpointVertex_app1 x
          ((pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj)).app (op ⦋1⦌) e)
      change W.marked ((internalHomEdgeEval₀ A.obj).app (op ⦋1⦌)
        ((edgeSourceFiberToHom A.obj x).app (op ⦋1⦌) e))
      rw [h0]
      exact W.id_marked x
    · exact he
  change (rightRoofEdgeMarking A W).marked
    (((edgeSourceFiberToUnderSliceLeftRoof A W x ≫
      pullback.snd (endpointVertex A.obj x)
        ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)).app (op ⦋1⦌)) e)
  rw [edgeSourceFiberToUnderSliceLeftRoof, pullback.lift_snd]
  exact arrowToRightRoof_preservesMarking A W _ hePointwise

lemma underSliceLeftRoofToEdgeSourceFiber_preservesMarking (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (e : (underSliceLeftRoof A W x) _⦋1⦌)
    (he : (underSliceLeftRoofMarking A W x).marked e) :
    (underSliceMarking A.obj W x).marked
      ((underSliceLeftRoofToEdgeSourceFiber A W x).app (op ⦋1⦌) e) := by
  have h1 := rightRoofToArrow_preservesMarking A W _ he
  have h2 := h1 (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  have hfac : underSliceLeftRoofToEdgeSourceFiber A W x ≫ edgeSourceFiberToHom A.obj x =
      pullback.snd (endpointVertex A.obj x)
        ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫ (rightRoofToArrow A W).hom :=
    pullback.lift_snd _ _ _
  change W.marked ((((underSliceLeftRoofToEdgeSourceFiber A W x ≫
    edgeSourceFiberToHom A.obj x) ≫ internalHomEdgeEval₁ A.obj).app (op ⦋1⦌)) e)
  rw [hfac]
  exact h2

/-- The fiberwise `W`-marked homotopy on `underSliceLeftRoof A W x`, lifting `rightRoofHomotopy A W`
strictly over the constant source vertex `x`. -/
private lemma usInternalHomPrecompHomotopy_eval_fixed {K A : SSet.{u}}
    (H_K : (Δ[1] : SSet.{u}) ⊗ K ⟶ K) (k : K _⦋0⦌)
    (hfix : ((Δ[1] : SSet.{u}) ◁ SSet.const k) ≫ H_K =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.const k) :
    internalHomPrecompHomotopy (A := A) H_K ≫ internalHomEvaluationAtVertex K A k =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A) ≫
        internalHomEvaluationAtVertex K A k := by
  unfold internalHomEvaluationAtVertex internalHomPrecompHomotopy
  have hunit : K.unitHomEquiv.symm k = SSet.const k := by
    apply (SSet.unitHomEquiv K).injective
    rw [Equiv.apply_symm_apply]
    exact (usEndpointVertex_app0 k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).symm
  rw [hunit, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  rw [MonoidalCategory.tensorHom_id]
  have huncurry : ((((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry
      ((β_ K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).hom ≫
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
            (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K) ≫ H_K)
          (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A)) ≫
        (ihom.ev K).app A)) ≫ (SSet.const k ▷ ((ihom K).obj A))) ≫
      (ihom.ev K).app A) =
    (SSet.const k ▷ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)) ≫
      (β_ K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).hom ≫
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
          (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K) ≫ H_K)
        (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A)) ≫
      (ihom.ev K).app A := by
    have hex := MonoidalCategory.whisker_exchange
      (f := (SSet.const k : (𝟙_ SSet.{u}) ⟶ K))
      (g := (MonoidalClosed.curry
        ((β_ K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).hom ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
                CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
              (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K) ≫ H_K)
            (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A)) ≫
          (ihom.ev K).app A) : (Δ[1] : SSet.{u}) ⊗ (ihom K).obj A ⟶ (ihom K).obj A))
    rw [hex, Category.assoc]
    congr 1
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), huncurry]
  have hmain : (λ_ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).inv ≫
      (SSet.const k ▷ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)) ≫
      (β_ K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).hom ≫
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
          (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K) ≫ H_K)
        (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A)) =
    (λ_ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).inv ≫
      ((𝟙_ SSet.{u}) ◁ CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A)) ≫
      (SSet.const k ▷ ((ihom K).obj A)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      have hfactor : (λ_ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).inv ≫
          (SSet.const k ▷ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)) ≫
          (β_ K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).hom ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
            (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K) =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
            (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          ((Δ[1] : SSet.{u}) ◁ SSet.const k) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.whiskerLeft_snd]
          rw [CartesianMonoidalCategory.braiding_hom_snd,
            CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
          rfl
      have hfactorH := congrArg (· ≫ H_K) hfactor
      simp only [Category.assoc] at hfactorH ⊢
      rw [hfactorH, hfix]
      simp only [CartesianMonoidalCategory.lift_snd_assoc,
        CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      rw [← Category.assoc (λ_ _).inv]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
      rfl
    · simp
  have hmain_ev : (λ_ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).inv ≫
      (SSet.const k ▷ ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)) ≫
      (β_ K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A)).hom ≫
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A))
          (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K) ≫ H_K)
        (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A) K ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A)) ≫
      (ihom.ev K).app A =
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A) ≫
      (λ_ ((ihom K).obj A)).inv ≫ (SSet.const k ▷ ((ihom K).obj A)) ≫ (ihom.ev K).app A := by
    have hm := congrArg (· ≫ (ihom.ev K).app A) hmain
    simp only [Category.assoc] at hm
    rw [hm, ← Category.assoc (λ_ _).inv,
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  exact hmain_ev

private lemma usPre_comp_internalHomEvaluationAtVertex {J K Q : SSet.{u}}
    (i : J ⟶ K) (j : J _⦋0⦌) :
    internalHomPrecomp i Q ≫ internalHomEvaluationAtVertex J Q j =
      internalHomEvaluationAtVertex K Q (i.app (op ⦋0⦌) j) := by
  unfold internalHomPrecomp internalHomEvaluationAtVertex
  have hunit : J.unitHomEquiv.symm j ≫ i = K.unitHomEquiv.symm (i.app (op ⦋0⦌) j) := by
    apply (SSet.unitHomEquiv K).injective
    rw [Equiv.apply_symm_apply]
    change i.app (op ⦋0⦌) ((SSet.unitHomEquiv J) ((SSet.unitHomEquiv J).symm j)) = _
    rw [Equiv.apply_symm_apply]
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1
  have hpre : (J ◁ (MonoidalClosed.pre i).app Q) ≫ (ihom.ev J).app Q =
      (i ▷ (ihom K).obj Q) ≫ (ihom.ev K).app Q := by
    simp [MonoidalClosed.pre]
  calc
    ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre i).app Q) ≫
        ((J.unitHomEquiv.symm j ⊗ₘ 𝟙 ((ihom J).obj Q)) ≫ (ihom.ev J).app Q)
      = ((J.unitHomEquiv.symm j ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫
          (J ◁ (MonoidalClosed.pre i).app Q)) ≫ (ihom.ev J).app Q := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
          MonoidalCategory.whisker_exchange]
    _ = (J.unitHomEquiv.symm j ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫
          ((i ▷ (ihom K).obj Q) ≫ (ihom.ev K).app Q) := by
        rw [Category.assoc, hpre]
    _ = (K.unitHomEquiv.symm (i.app (op ⦋0⦌) j) ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫
          (ihom.ev K).app Q := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
          ← MonoidalCategory.comp_whiskerRight, hunit]

def underSliceLeftRoofHomotopy (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ underSliceLeftRoof A W x ⟶ underSliceLeftRoof A W x :=
  pullback.lift
    (SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ underSliceLeftRoof A W x))
    (((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) ≫ rightRoofHomotopy A W)
    (by
      have hfix : rightRoofHomotopy A W ≫ (rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj =
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (rightRoofQCat A W).obj ≫
            (rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj := by
        have hcomp : rightRoofHomotopy A W ≫ (rightRoofQCatIncl A W).hom =
            ((Δ[1] : SSet.{u}) ◁ (rightRoofQCatIncl A W).hom) ≫
              internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u} :=
          SSet.Subcomplex.lift_ι _ _
        have hto : (rightRoofToArrow A W).hom =
            (rightRoofQCatIncl A W).hom ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj :=
          rfl
        have hstep : rightRoofHomotopy A W ≫ (rightRoofToArrow A W).hom =
            ((Δ[1] : SSet.{u}) ◁ (rightRoofQCatIncl A W).hom) ≫
              internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u} ≫
                internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj := by
          calc rightRoofHomotopy A W ≫ (rightRoofToArrow A W).hom
              = (rightRoofHomotopy A W ≫ (rightRoofQCatIncl A W).hom) ≫
                  internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj := by
                  rw [hto, Category.assoc]
            _ = _ := by rw [hcomp, Category.assoc]
        rw [← Category.assoc, hstep, Category.assoc, Category.assoc]
        have hev : internalHomPrecompHomotopy (A := A.obj) pullbackCornerLeftHomotopy.{u} ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫
              internalHomEdgeEval₀ A.obj =
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u})
              ((ihom PullbackCornerShape.{u}).obj A.obj) ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫
                internalHomEdgeEval₀ A.obj := by
          rw [internalHomEdgeEval₀,
            usPre_comp_internalHomEvaluationAtVertex pullbackCornerLeftInclusion.{u} stdSimplex1Vertex0]
          refine usInternalHomPrecompHomotopy_eval_fixed pullbackCornerLeftHomotopy.{u} _ ?_
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, s⟩
          change (_ : ComposableArrows PullbackCornerIndex.{u} U.unop.len) = _
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          change (if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then _ else _) = _
          split_ifs <;> rfl
        rw [hev, ← Category.assoc]
        rw [hto]
        simp [Category.assoc]
      rw [Category.assoc, hfix, ← Category.assoc]
      have hsnd : ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (rightRoofQCat A W).obj =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (underSliceLeftRoof A W x) ≫
          pullback.snd (endpointVertex A.obj x)
            ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) := by simp
      rw [hsnd, Category.assoc, ← pullback.condition, ← Category.assoc]
      congr 1
      apply SSet.stdSimplex.isTerminalObj₀.hom_ext)

/-- **Unconditional under-slice left-roof `W`-localization equivalence**:
for every quasicategory `A`, edge marking `W`, and vertex `x : A.obj _⦋0⦌`, BOTH
`edgeSourceFiberToUnderSliceLeftRoof A W x` and `underSliceLeftRoofToEdgeSourceFiber A W x`
are `IsWLocalizationEquivalence`s. -/
theorem edgeSourceFiberToUnderSliceLeftRoof_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (underSliceMarking A.obj W x)
      (underSliceLeftRoofMarking A W x)
      (edgeSourceFiberToUnderSliceLeftRoof A W x)
      (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W x) ∧
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking A W x)
      (underSliceMarking A.obj W x)
      (underSliceLeftRoofToEdgeSourceFiber A W x)
      (underSliceLeftRoofToEdgeSourceFiber_preservesMarking A W x) := by
  refine isWLocalizationEquivalence_of_markedDeformationRetract
    (edgeSourceFiberToUnderSliceLeftRoof A W x)
    (underSliceLeftRoofToEdgeSourceFiber A W x)
    (edgeSourceFiberToUnderSliceLeftRoof_comp_proj A W x)
    (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W x)
    (underSliceLeftRoofToEdgeSourceFiber_preservesMarking A W x)
    (Or.inl ⟨underSliceLeftRoofHomotopy A W x, ?_, ?_, ?_⟩)
  · apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · simp only [underSliceLeftRoofHomotopy, Category.assoc, pullback.lift_snd, Category.id_comp]
      have hlift :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
              (𝟙 (underSliceLeftRoof A W x)) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) =
          pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
              (𝟙 (rightRoofQCat A W).obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
        · simp
      rw [← Category.assoc, hlift, Category.assoc, rightRoofHomotopy_at_zero, Category.comp_id]
  · apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · simp only [underSliceLeftRoofHomotopy, edgeSourceFiberToUnderSliceLeftRoof,
        Category.assoc, pullback.lift_snd]
      have hlift :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
              (𝟙 (underSliceLeftRoof A W x)) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) =
          pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
              (𝟙 (rightRoofQCat A W).obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
        · simp
      rw [← Category.assoc, hlift, Category.assoc, rightRoofHomotopy_at_one]
      have hfac : underSliceLeftRoofToEdgeSourceFiber A W x ≫
          edgeSourceFiberToHom A.obj x =
        pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
          (rightRoofToArrow A W).hom := pullback.lift_snd _ _ _
      rw [← Category.assoc, hfac, Category.assoc]
      rfl
  · intro y
    let pSnd := pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)
    change (rightRoofEdgeMarking A W).marked
      (((underSliceLeftRoofHomotopy A W x ≫ pSnd).app (op ⦋1⦌)) _)
    rw [show underSliceLeftRoofHomotopy A W x ≫ pSnd =
        ((Δ[1] : SSet.{u}) ◁ pSnd) ≫ rightRoofHomotopy A W from pullback.lift_snd _ _ _]
    have hnat : pSnd.app (op ⦋1⦌)
        ((underSliceLeftRoof A W x).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) =
        (rightRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (pSnd.app (op ⦋0⦌) y) :=
      NatTrans.naturality_apply pSnd (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
    change (rightRoofEdgeMarking A W).marked
      ((rightRoofHomotopy A W).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          pSnd.app (op ⦋1⦌) ((underSliceLeftRoof A W x).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))
    rw [hnat]
    exact rightRoofHomotopy_marked A W (pSnd.app (op ⦋0⦌) y)

/-! ### Dual Over-Slice Right-Roof Deformation Retract -/

/-- Direct target-fiber over-slice `edgeTargetFiber Q x := pullback (endpointVertex Q x)
(internalHomEdgeEval₁ Q)` (vertices are edges `y ⟶ x` in `Q`). -/
abbrev edgeTargetFiber (Q : SSet.{u}) (x : Q _⦋0⦌) : SSet.{u} :=
  pullback (endpointVertex Q x) (internalHomEdgeEval₁ Q)

/-- Inclusion `edgeTargetFiber Q x ⟶ Q^{Δ[1]}`. -/
def edgeTargetFiberToHom (Q : SSet.{u}) (x : Q _⦋0⦌) :
    edgeTargetFiber Q x ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  pullback.snd (endpointVertex Q x) (internalHomEdgeEval₁ Q)

/-- Source evaluation `ev₀ : edgeTargetFiber Q x ⟶ Q`. -/
def edgeTargetFiberSource (Q : SSet.{u}) (x : Q _⦋0⦌) : edgeTargetFiber Q x ⟶ Q :=
  edgeTargetFiberToHom Q x ≫ internalHomEdgeEval₀ Q

/-- Induced edge marking on `edgeTargetFiber A x`. -/
abbrev edgeTargetFiberMarking (A : SSet.{u}) (W : EdgeMarking A) (x : A _⦋0⦌) :
    EdgeMarking (edgeTargetFiber A x) :=
  pullbackEdgeMarkingAlong (edgeTargetFiberSource A x) W

/-- Fiberwise right-roof over-slice `overSliceRightRoof A W x`: pullback of `leftRoofQCat A W`
along `endpointVertex A.obj x` at the target (`right`) vertex of `leftRoofToArrow A W`.
Vertices represent right roofs `y ←w-- y' --f→ x` with `w ∈ W`. -/
abbrev overSliceRightRoof (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  pullback (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)

/-- Induced edge marking on `overSliceRightRoof A W x`. -/
abbrev overSliceRightRoofMarking (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    EdgeMarking (overSliceRightRoof A W x) :=
  pullbackEdgeMarkingAlong
    (pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj))
    (leftRoofEdgeMarking A W)

/-- Degenerate-roof inclusion `edgeTargetFiber A.obj x ⟶ overSliceRightRoof A W x`. -/
def edgeTargetFiberToOverSliceRightRoof (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    edgeTargetFiber A.obj x ⟶ overSliceRightRoof A W x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj))
    (edgeTargetFiberToHom A.obj x ≫ (arrowToLeftRoof A W).hom)
    (by
      rw [Category.assoc, ← Category.assoc (arrowToLeftRoof A W).hom,
        show (arrowToLeftRoof A W).hom ≫ (leftRoofToArrow A W).hom = 𝟙 _ from
          congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow A W),
        Category.id_comp]
      exact pullback.condition)

/-- Roof-forgetting projection `overSliceRightRoof A W x ⟶ edgeTargetFiber A.obj x`. -/
def overSliceRightRoofToEdgeTargetFiber (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W x ⟶ edgeTargetFiber A.obj x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj))
    (pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
      (leftRoofToArrow A W).hom)
    (by
      rw [Category.assoc]
      exact pullback.condition)

lemma edgeTargetFiberToOverSliceRightRoof_comp_proj (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    edgeTargetFiberToOverSliceRightRoof A W x ≫ overSliceRightRoofToEdgeTargetFiber A W x =
      𝟙 (edgeTargetFiber A.obj x) := by
  apply pullback.hom_ext
  · simp [edgeTargetFiberToOverSliceRightRoof, overSliceRightRoofToEdgeTargetFiber]
  · simp only [edgeTargetFiberToOverSliceRightRoof, overSliceRightRoofToEdgeTargetFiber,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
    have hcomp : (arrowToLeftRoof A W).hom ≫ (leftRoofToArrow A W).hom =
        𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj) :=
      congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow A W)
    rw [hcomp, Category.comp_id]
    rfl

lemma edgeTargetFiberToOverSliceRightRoof_preservesMarking (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (e : (edgeTargetFiber A.obj x) _⦋1⦌)
    (he : (edgeTargetFiberMarking A.obj W x).marked e) :
    (overSliceRightRoofMarking A W x).marked
      ((edgeTargetFiberToOverSliceRightRoof A W x).app (op ⦋1⦌) e) := by
  have hePointwise : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked
      ((edgeTargetFiberToHom A.obj x).app (op ⦋1⦌) e) := by
    intro k
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases j
    · exact he
    · have h1 : (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌)
          ((edgeTargetFiberToHom A.obj x).app (op ⦋1⦌) e) = (SSet.Edge.id x).edge := by
        have hc := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌))
          (pullback.condition (f := endpointVertex A.obj x) (g := internalHomEdgeEval₁ A.obj))) e
        change (pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) ≫
          internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) e = _
        rw [← hc]
        exact usEndpointVertex_app1 x
          ((pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj)).app (op ⦋1⦌) e)
      change W.marked ((internalHomEdgeEval₁ A.obj).app (op ⦋1⦌)
        ((edgeTargetFiberToHom A.obj x).app (op ⦋1⦌) e))
      rw [h1]
      exact W.id_marked x
  change (leftRoofEdgeMarking A W).marked
    (((edgeTargetFiberToOverSliceRightRoof A W x ≫
      pullback.snd (endpointVertex A.obj x)
        ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)).app (op ⦋1⦌)) e)
  rw [edgeTargetFiberToOverSliceRightRoof, pullback.lift_snd]
  exact arrowToLeftRoof_preservesMarking A W _ hePointwise

lemma overSliceRightRoofToEdgeTargetFiber_preservesMarking (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (e : (overSliceRightRoof A W x) _⦋1⦌)
    (he : (overSliceRightRoofMarking A W x).marked e) :
    (edgeTargetFiberMarking A.obj W x).marked
      ((overSliceRightRoofToEdgeTargetFiber A W x).app (op ⦋1⦌) e) := by
  have h1 := leftRoofToArrow_preservesMarking A W _ he
  have h2 := h1 (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have hfac : overSliceRightRoofToEdgeTargetFiber A W x ≫ edgeTargetFiberToHom A.obj x =
      pullback.snd (endpointVertex A.obj x)
        ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫ (leftRoofToArrow A W).hom :=
    pullback.lift_snd _ _ _
  change W.marked ((((overSliceRightRoofToEdgeTargetFiber A W x ≫
    edgeTargetFiberToHom A.obj x) ≫ internalHomEdgeEval₀ A.obj).app (op ⦋1⦌)) e)
  rw [hfac]
  exact h2

/-- The fiberwise `W`-marked homotopy on `overSliceRightRoof A W x`, lifting `leftRoofHomotopy A W`
strictly over the constant target vertex `x`. -/
def overSliceRightRoofHomotopy (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⊗ overSliceRightRoof A W x ⟶ overSliceRightRoof A W x :=
  pullback.lift
    (SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ overSliceRightRoof A W x))
    (((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) ≫ leftRoofHomotopy A W)
    (by
      have hfix : leftRoofHomotopy A W ≫ (leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj =
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (leftRoofQCat A W).obj ≫
            (leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj := by
        have hcomp : leftRoofHomotopy A W ≫ (leftRoofQCatIncl A W).hom =
            ((Δ[1] : SSet.{u}) ◁ (leftRoofQCatIncl A W).hom) ≫
              internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u} :=
          SSet.Subcomplex.lift_ι _ _
        have hto : (leftRoofToArrow A W).hom =
            (leftRoofQCatIncl A W).hom ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj :=
          rfl
        have hstep : leftRoofHomotopy A W ≫ (leftRoofToArrow A W).hom =
            ((Δ[1] : SSet.{u}) ◁ (leftRoofQCatIncl A W).hom) ≫
              internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u} ≫
                internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj := by
          calc leftRoofHomotopy A W ≫ (leftRoofToArrow A W).hom
              = (leftRoofHomotopy A W ≫ (leftRoofQCatIncl A W).hom) ≫
                  internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj := by
                  rw [hto, Category.assoc]
            _ = _ := by rw [hcomp, Category.assoc]
        rw [← Category.assoc, hstep, Category.assoc, Category.assoc]
        have hev : internalHomPrecompHomotopy (A := A.obj) pushoutCornerRightHomotopy.{u} ≫
            internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫
              internalHomEdgeEval₁ A.obj =
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u})
              ((ihom PushoutCornerShape.{u}).obj A.obj) ≫
              internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫
                internalHomEdgeEval₁ A.obj := by
          rw [internalHomEdgeEval₁,
            usPre_comp_internalHomEvaluationAtVertex pushoutCornerRightInclusion.{u} stdSimplex1Vertex1]
          refine usInternalHomPrecompHomotopy_eval_fixed pushoutCornerRightHomotopy.{u} _ ?_
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨t, s⟩
          change (_ : ComposableArrows PushoutCornerIndex.{u} U.unop.len) = _
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          change (if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then _ else _) = _
          split_ifs <;> rfl
        rw [hev, ← Category.assoc]
        rw [hto]
        simp [Category.assoc]
      rw [Category.assoc, hfix, ← Category.assoc]
      have hsnd : ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) ≫
          CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (leftRoofQCat A W).obj =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (overSliceRightRoof A W x) ≫
          pullback.snd (endpointVertex A.obj x)
            ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) := by simp
      rw [hsnd, Category.assoc, ← pullback.condition, ← Category.assoc]
      congr 1
      apply SSet.stdSimplex.isTerminalObj₀.hom_ext)

/-- **Unconditional over-slice right-roof `W`-localization equivalence**:
for every quasicategory `A`, edge marking `W`, and vertex `x : A.obj _⦋0⦌`, BOTH
`edgeTargetFiberToOverSliceRightRoof A W x` and `overSliceRightRoofToEdgeTargetFiber A W x`
are `IsWLocalizationEquivalence`s. -/
theorem edgeTargetFiberToOverSliceRightRoof_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (edgeTargetFiberMarking A.obj W x)
      (overSliceRightRoofMarking A W x)
      (edgeTargetFiberToOverSliceRightRoof A W x)
      (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W x) ∧
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking A W x)
      (edgeTargetFiberMarking A.obj W x)
      (overSliceRightRoofToEdgeTargetFiber A W x)
      (overSliceRightRoofToEdgeTargetFiber_preservesMarking A W x) := by
  refine isWLocalizationEquivalence_of_markedDeformationRetract
    (edgeTargetFiberToOverSliceRightRoof A W x)
    (overSliceRightRoofToEdgeTargetFiber A W x)
    (edgeTargetFiberToOverSliceRightRoof_comp_proj A W x)
    (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W x)
    (overSliceRightRoofToEdgeTargetFiber_preservesMarking A W x)
    (Or.inr ⟨overSliceRightRoofHomotopy A W x, ?_, ?_, ?_⟩)
  · apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · simp only [overSliceRightRoofHomotopy, edgeTargetFiberToOverSliceRightRoof,
        Category.assoc, pullback.lift_snd]
      have hlift :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
              (𝟙 (overSliceRightRoof A W x)) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) =
          pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
              (𝟙 (leftRoofQCat A W).obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
        · simp
      rw [← Category.assoc, hlift, Category.assoc, leftRoofHomotopy_at_zero]
      have hfac : overSliceRightRoofToEdgeTargetFiber A W x ≫
          edgeTargetFiberToHom A.obj x =
        pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
          (leftRoofToArrow A W).hom := pullback.lift_snd _ _ _
      rw [← Category.assoc, hfac, Category.assoc]
      rfl
  · apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · simp only [overSliceRightRoofHomotopy, Category.assoc, pullback.lift_snd, Category.id_comp]
      have hlift :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
              (𝟙 (overSliceRightRoof A W x)) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) =
          pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
              (𝟙 (leftRoofQCat A W).obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
        · simp
      rw [← Category.assoc, hlift, Category.assoc, leftRoofHomotopy_at_one, Category.comp_id]
  · intro y
    let pSnd := pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)
    change (leftRoofEdgeMarking A W).marked
      (((overSliceRightRoofHomotopy A W x ≫ pSnd).app (op ⦋1⦌)) _)
    rw [show overSliceRightRoofHomotopy A W x ≫ pSnd =
        ((Δ[1] : SSet.{u}) ◁ pSnd) ≫ leftRoofHomotopy A W from pullback.lift_snd _ _ _]
    have hnat : pSnd.app (op ⦋1⦌)
        ((overSliceRightRoof A W x).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) =
        (leftRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (pSnd.app (op ⦋0⦌) y) :=
      NatTrans.naturality_apply pSnd (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
    change (leftRoofEdgeMarking A W).marked
      ((leftRoofHomotopy A W).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          pSnd.app (op ⦋1⦌) ((overSliceRightRoof A W x).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))
    rw [hnat]
    exact leftRoofHomotopy_marked A W (pSnd.app (op ⦋0⦌) y)

end UnderSliceLeftRoofAndOverSliceRightRoofEquivalences

/-! ## Section 4: Left-Fibration Factorization Plug-In & Direct-DG Arrow Localization Bridge -/

section LeftFibrationFactorizationAndArrowClosure

/-- **Left-fibration factorization plug-in for direct-DG under-slice localization**:
for any vertex `x` of `directDGHomotopyCoherentNerveQCat`, if
`edgeSourceFiberToTargetPullback ell x` factors through ANY intermediate left fibration
`p : E ⟶ directDGHomotopyCoherentNerveQCat.obj` as `j ≫ Φ`, where `j` is an
`IsWLocalizationEquivalence` over `directDGHomotopyCoherentNerveQCat` and `Φ` is a fiberwise
bicategorical equivalence over `directDGHomotopyCoherentNerveQCat`, then
`edgeSourceFiberMap ell x` satisfies `MappingQuasicategoryLocalizationProperty` at
`underSliceMarking`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_leftFibration_factorization
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    {E : SSet.{1}} (p : E ⟶ directDGHomotopyCoherentNerveQCat.obj) [LeftFibration p]
    (j : edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x ⟶ E)
    (Φ : E ⟶ pullback directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
    (hΦp : Φ ≫ pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) = p)
    (hfac : edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x = j ≫ Φ)
    (hj_eq : IsWLocalizationEquivalence
      (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
      (pullbackEdgeMarking directDGQCatEdgeMarking p)
      j
      (fun e he ↦ by
        change directDGQCatEdgeMarking.marked ((j ≫ p).app (op ⦋1⦌) e)
        have hjp : j ≫ p = edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x := by
          rw [← hΦp, ← Category.assoc, ← hfac, edgeSourceFiberToTargetPullback, pullback.lift_fst]
        rw [hjp]; exact he))
    (hfib : ∀ b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌,
      have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
        directDGEquivalenceForcingQCat.property
      have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.KanComplex (Δ[0] : SSet.{1}) := by
        apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{1})).2
        change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{1}))
        rw [HomotopicalAlgebra.fibration_iff]
        intro K L j _
        refine ⟨fun {f g} _ ↦ ⟨⟨{
          l := SSet.stdSimplex.isTerminalObj₀.from L
          fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩
      have : LeftFibration (pullback.snd p
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
      have : LeftFibration (pullback.snd
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
      have : SSet.KanComplex (pullback p
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p _)
      have : SSet.KanComplex (pullback
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd _ _)
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst p (endpointVertex directDGHomotopyCoherentNerveQCat.obj b) ≫ Φ)
            (pullback.snd p (endpointVertex directDGHomotopyCoherentNerveQCat.obj b))
            (by rw [Category.assoc, hΦp, pullback.condition])) :
          (⟨pullback p (endpointVertex directDGHomotopyCoherentNerveQCat.obj b), inferInstance⟩ :
            SSet.QCat.{1}) ⟶
          ⟨pullback
            (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
              (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
            (endpointVertex directDGHomotopyCoherentNerveQCat.obj b), inferInstance⟩)) :
    have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) := by
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
    (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
      (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
  have hΦm : ∀ e : E _⦋1⦌,
      (pullbackEdgeMarking directDGQCatEdgeMarking p).marked e →
        (pullbackEdgeMarking directDGQCatEdgeMarking p₂).marked (Φ.app (op ⦋1⦌) e) := by
    intro e he
    change directDGQCatEdgeMarking.marked ((Φ ≫ p₂).app (op ⦋1⦌) e)
    rw [hΦp]; exact he
  have hΦ_eq : IsWLocalizationEquivalence
      (pullbackEdgeMarking directDGQCatEdgeMarking p)
      (pullbackEdgeMarking directDGQCatEdgeMarking p₂) Φ hΦm :=
    isWLocalizationEquivalence_of_leftFibration_fiberwise
      (B := directDGHomotopyCoherentNerveQCat) p p₂ Φ hΦp directDGQCatEdgeMarking hΦm hfib
  have hFirst : IsWLocalizationEquivalence
      (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
      (underSlicePullbackMarking directDGCoherentNerveToLocalizedQCatMap.hom
        directDGQCatEdgeMarking x)
      (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x)
      (edgeSourceFiberToTargetPullback_preservesMarking
        directDGCoherentNerveToLocalizedQCatMap.hom directDGQCatEdgeMarking x) := by
    intro Q
    have hcomp := (hΦ_eq Q).comp (hj_eq Q)
    have heq : relativeInternalHomPrecompQCatOfMarking
        (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x)
        (edgeSourceFiberToTargetPullback_preservesMarking
          directDGCoherentNerveToLocalizedQCatMap.hom directDGQCatEdgeMarking x) Q =
        relativeInternalHomPrecompQCatOfMarking Φ hΦm Q ≫
          relativeInternalHomPrecompQCatOfMarking j (fun e he ↦ by
            change directDGQCatEdgeMarking.marked ((j ≫ p).app (op ⦋1⦌) e)
            have hjp : j ≫ p = edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x := by
              rw [← hΦp, ← Category.assoc, ← hfac, edgeSourceFiberToTargetPullback, pullback.lift_fst]
            rw [hjp]; exact he) Q := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply (cancel_mono (relativeInternalHom _ Q.obj).ι).1
      have hjm : ∀ e : (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) _⦋1⦌,
          (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x).marked e →
          (pullbackEdgeMarking directDGQCatEdgeMarking p).marked (j.app (op ⦋1⦌) e) := fun e he ↦ by
        change directDGQCatEdgeMarking.marked ((j ≫ p).app (op ⦋1⦌) e)
        have hjp : j ≫ p = edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x := by
          rw [← hΦp, ← Category.assoc, ← hfac, edgeSourceFiberToTargetPullback, pullback.lift_fst]
        rw [hjp]; exact he
      change relativeInternalHomPrecompOfMarking
          (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x)
          (edgeSourceFiberToTargetPullback_preservesMarking
            directDGCoherentNerveToLocalizedQCatMap.hom directDGQCatEdgeMarking x) Q ≫
          (relativeInternalHom _ Q.obj).ι =
        (relativeInternalHomPrecompOfMarking Φ hΦm Q ≫ relativeInternalHomPrecompOfMarking j hjm Q) ≫
          (relativeInternalHom _ Q.obj).ι
      rw [Category.assoc]
      simp only [relativeInternalHomPrecompOfMarking, SSet.Subcomplex.lift_ι,
        SSet.Subcomplex.lift_ι_assoc]
      rw [hfac, Category.assoc]
      congr 1
    rw [heq]
    exact hcomp
  exact (directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback x).2 hFirst

end LeftFibrationFactorizationAndArrowClosure

end

end LeanLCAExactChallenge.Infinity.UnderSliceLocalization
