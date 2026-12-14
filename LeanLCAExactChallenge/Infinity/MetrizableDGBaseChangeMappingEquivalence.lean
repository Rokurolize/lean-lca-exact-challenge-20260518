/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientMappingComparison
import LeanLCAExactChallenge.Infinity.MetrizableDGRouteBMappingToEquivalence

/-!
# Dwyer--Kan and Drinfeld mapping-space reductions for the direct-DG base change

This module establishes the exact mapping-quasicategory and fixed-endpoint equivalences
governing `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` and its comparison with
the corrected Drinfeld quotient `DrinfeldWord.correctedQuotientDGQCat`:

1. Proves that `ihom (-).obj Q` sends any pushout square in `SSet` to a pullback square.
2. Uses the pushout square `metrizableOrdinaryToDirectDGPresentationBaseChange_isPushout`
   to pull back the already-proved mono-RLP of the ordinary equivalence-forcing presentation
   to the direct-DG equivalence-forcing presentation, proving **unconditionally** that
   `directDGCoherentNerveToLocalizedQCatMap : directDGHomotopyCoherentNerveQCat ⟶
   directDGEquivalenceForcingQCat` satisfies `MappingQuasicategoryLocalizationProperty`
   at `directDGCoherentNerveEdgeMarking`.
3. Deduces the exact if-and-only-if Dwyer--Kan characterizations:
   - `MetrizableDirectDGMappingLocalizationProperty ↔
     MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`;
   - `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence ↔
     ∀ Q : SSet.QCat.{1}, IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q)`.
4. Proves that any coherent-nerve comparison `directDGHomotopyCoherentNerve ⟶
   correctedQuotientDGQCat.obj` compatible with the ordinary bounded-complex nerve descends
   uniquely to `directDGEquivalenceForcingQCat ⟶ correctedQuotientDGQCat`, forming a
   `2`-commutative triangle in `SSet.QCat` with `metrizableOrdinaryToDirectDGBaseChangeQCatMap`
   and `DrinfeldWord.metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap`, and proves
   all three `2`-of-`3` equivalence transfer theorems.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped Bicategory MonoidalCategory

/-! ## Section 1: Internal-Hom converts pushouts to pullbacks -/

/-- Precomposition into a fixed target `Q` sends any pushout square in `SSet` to a pullback
square. -/
theorem internalHomPrecomp_isPullback_of_isPushout
    {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (h : IsPushout f g inl inr) (Q : SSet.{u}) :
    IsPullback
      (internalHomPrecomp inr Q)
      (internalHomPrecomp inl Q)
      (internalHomPrecomp g Q)
      (internalHomPrecomp f Q) := by
  have hcomm :
      internalHomPrecomp inr Q ≫ internalHomPrecomp g Q =
        internalHomPrecomp inl Q ≫ internalHomPrecomp f Q := by
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp, h.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (internalHomPrecomp inr Q) (internalHomPrecomp inl Q) hcomm)
    fun s ↦ ?_)
  have hsq : (f ▷ s.pt) ≫ MonoidalClosed.uncurry s.snd =
      (g ▷ s.pt) ≫ MonoidalClosed.uncurry s.fst := by
    have hc := congrArg MonoidalClosed.uncurry s.condition
    dsimp only [internalHomPrecomp] at hc
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app] at hc
    exact hc.symm
  have hpush_ten : IsPushout (f ▷ s.pt) (g ▷ s.pt) (inl ▷ s.pt) (inr ▷ s.pt) :=
    h.map (MonoidalCategory.tensorRight s.pt)
  let u : (D ⊗ s.pt) ⟶ Q := hpush_ten.desc (MonoidalClosed.uncurry s.snd)
    (MonoidalClosed.uncurry s.fst) hsq
  refine ⟨MonoidalClosed.curry u, ?_, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    dsimp only [PullbackCone.mk_fst, internalHomPrecomp]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    exact hpush_ten.inr_desc _ _ _
  · apply MonoidalClosed.uncurry_injective
    dsimp only [PullbackCone.mk_snd, internalHomPrecomp]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    exact hpush_ten.inl_desc _ _ _
  · intro m hm₁ hm₂
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    apply hpush_ten.hom_ext
    · rw [hpush_ten.inl_desc]
      have h2 := congrArg MonoidalClosed.uncurry hm₂
      dsimp only [PullbackCone.mk_snd, internalHomPrecomp] at h2
      rw [MonoidalClosed.uncurry_pre_app] at h2
      exact h2
    · rw [hpush_ten.inr_desc]
      have h1 := congrArg MonoidalClosed.uncurry hm₁
      dsimp only [PullbackCone.mk_fst, internalHomPrecomp] at h1
      rw [MonoidalClosed.uncurry_pre_app] at h1
      exact h1

namespace MetrizableBoundedComplexes

/-- Two edges in a quasicategory with the same underlying `1`-simplex are simultaneously
equivalences. -/
private theorem edgeIsEquivalence_of_edge_eq {Q : SSet.{1}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} {e₁ : SSet.Edge x₁ y₁} {e₂ : SSet.Edge x₂ y₂}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₁) :
    EdgeIsEquivalence e₂ := by
  have hx : x₂ = x₁ := e₂.src_eq.symm.trans ((congrArg (Q.δ 1) h.symm).trans e₁.src_eq)
  have hy : y₂ = y₁ := e₂.tgt_eq.symm.trans ((congrArg (Q.δ 0) h.symm).trans e₁.tgt_eq)
  have heq : e₂ = SSet.Edge.castEndpoints hx hy e₁ := by
    apply SSet.Edge.ext
    simp [h]
  rw [heq]
  exact he.castEndpoints hx hy

/-! ## Section 2: Unconditional mapping-localization for `directDGEquivalenceForcingQCat` -/

/-- The edge marking on `directDGHomotopyCoherentNerve` consisting of all identity edges and
all images of generated corrected weak equivalences. -/
def directDGCoherentNerveEdgeMarking : EdgeMarking directDGHomotopyCoherentNerve where
  marked e :=
    (∃ x : directDGHomotopyCoherentNerve _⦋0⦌, e = (SSet.Edge.id x).edge) ∨
      (∃ (K L : ComplexCategory) (f : K ⟶ L),
        GeneratedWeakEquivalence f ∧
          e = ((CategoryTheory.nerve.edgeMk f).map
            metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge)
  id_marked x := Or.inl ⟨x, rfl⟩

/-- A map out of `directDGHomotopyCoherentNerve` inverts `directDGCoherentNerveEdgeMarking` if
and only if its restriction to `nerve ComplexCategory` inverts the ordinary relative marking. -/
theorem invertsMarkedEdges_directDGCoherentNerve_iff
    {Q : SSet.{1}} [SSet.Quasicategory Q]
    (F : directDGHomotopyCoherentNerve ⟶ Q) :
    InvertsMarkedEdges directDGCoherentNerveEdgeMarking F ↔
      InvertsMarkedEdges (relativeNerveEdgeMarking relativeCategory)
        (metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ F) := by
  constructor
  · intro h e he
    obtain ⟨K, L, f, hf, rfl⟩ := he
    have hmark : directDGCoherentNerveEdgeMarking.marked
        ((CategoryTheory.nerve.edgeMk f).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge :=
      Or.inr ⟨K, L, f, hf, rfl⟩
    have hF := h _ hmark
    refine edgeIsEquivalence_of_edge_eq ?_ hF
    simp [SSet.Edge.map_edge, NatTrans.comp_app]
  · intro h e he
    rcases he with ⟨x, rfl⟩ | ⟨K, L, f, hf, rfl⟩
    · refine edgeIsEquivalence_of_edge_eq ?_ (edgeIsEquivalence_id (F.app (op ⦋0⦌) x))
      change (Q.map (SimplexCategory.σ (0 : Fin 1)).op) (F.app (op ⦋0⦌) x) =
        F.app (op ⦋1⦌) (directDGHomotopyCoherentNerve.map (SimplexCategory.σ (0 : Fin 1)).op x)
      exact (ConcreteCategory.congr_hom (F.naturality (SimplexCategory.σ (0 : Fin 1)).op) x).symm
    · have hord := h (CategoryTheory.nerve.edgeMk f).edge ⟨K, L, f, hf, rfl⟩
      refine edgeIsEquivalence_of_edge_eq ?_ hord
      simp [SSet.Edge.map_edge, NatTrans.comp_app]

/-- The localized direct-DG map out of `directDGHomotopyCoherentNerve` inverts
`directDGCoherentNerveEdgeMarking`. -/
theorem directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges :
    InvertsMarkedEdges directDGCoherentNerveEdgeMarking
      directDGCoherentNerveToLocalizedQCat := by
  have _ : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  rw [invertsMarkedEdges_directDGCoherentNerve_iff]
  exact metrizableComplexNerveToLocalizedDirectDGQCat_invertsMarkedEdges

/-- The presentation-level map out of `directDGHomotopyCoherentNerve` inverts
`directDGCoherentNerveEdgeMarking` after postcomposing with any map into a quasicategory `Q`. -/
theorem directDGCoherentNerveToPresentation_comp_invertsMarkedEdges
    (Q : SSet.QCat.{1})
    (F : directDGEquivalenceForcingPresentation ⟶ Q.obj) :
    InvertsMarkedEdges directDGCoherentNerveEdgeMarking
      (directDGCoherentNerveToEquivalenceForcingPresentation ≫ F) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  rw [invertsMarkedEdges_directDGCoherentNerve_iff]
  intro e he
  obtain ⟨K, L, f, hf, rfl⟩ := he
  let ext := directDGToEquivalenceForcingPresentation_generatedExtension f hf
  have h1 : EdgeIsEquivalence
      (((CategoryTheory.nerve.edgeMk f).map
        (metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫
          directDGCoherentNerveToEquivalenceForcingPresentation)).map F) :=
    (ext.edgeIsEquivalence).map F
  refine edgeIsEquivalence_of_edge_eq ?_ h1
  simp [SSet.Edge.map_edge, NatTrans.comp_app]

/-- Precomposition along `metrizableComplexNerveToDirectDGHomotopyCoherentNerve` restricts to
marking-inverting mapping quasicategories. -/
def directDGRelativeInternalHomPrecomp (Q : SSet.QCat.{1}) :
    (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj : SSet.{1}) ⟶
      (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj : SSet.{1}) :=
  SSet.Subcomplex.lift
    ((relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι ≫
      internalHomPrecomp metrizableComplexNerveToDirectDGHomotopyCoherentNerve Q.obj) (by
        have _ : SSet.Quasicategory Q.obj := Q.property
        rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
        have hi := hs i
        have hcomp :
            internalHomVertexMap (CategoryTheory.nerve ComplexCategory) Q.obj
              (((ihom (CategoryTheory.nerve ComplexCategory)).obj Q.obj).map
                (SimplexCategory.const ⦋0⦌ U.unop i).op
                ((internalHomPrecomp metrizableComplexNerveToDirectDGHomotopyCoherentNerve
                  Q.obj).app U s)) =
            metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫
              internalHomVertexMap directDGHomotopyCoherentNerve Q.obj
                (((ihom directDGHomotopyCoherentNerve).obj Q.obj).map
                  (SimplexCategory.const ⦋0⦌ U.unop i).op s) := by
          rw [← NatTrans.naturality_apply]
          exact internalHomVertexMap_precomp
            metrizableComplexNerveToDirectDGHomotopyCoherentNerve _
        change InvertsMarkedEdges (relativeNerveEdgeMarking relativeCategory)
          (internalHomVertexMap (CategoryTheory.nerve ComplexCategory) Q.obj
            (((ihom (CategoryTheory.nerve ComplexCategory)).obj Q.obj).map
              (SimplexCategory.const ⦋0⦌ U.unop i).op
              ((internalHomPrecomp metrizableComplexNerveToDirectDGHomotopyCoherentNerve
                Q.obj).app U s)))
        rw [hcomp]
        exact (invertsMarkedEdges_directDGCoherentNerve_iff _).1 hi)

@[reassoc (attr := simp)]
theorem directDGRelativeInternalHomPrecomp_comp_inclusion (Q : SSet.QCat.{1}) :
    directDGRelativeInternalHomPrecomp Q ≫
        (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι =
      (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι ≫
        internalHomPrecomp metrizableComplexNerveToDirectDGHomotopyCoherentNerve Q.obj :=
  SSet.Subcomplex.lift_ι _ _

/-- Bundled `QCat` map of relative internal-Hom precomposition along the ordinary-to-direct-DG
nerve map. -/
def directDGRelativeInternalHomPrecompQCat (Q : SSet.QCat.{1}) :
    relativeInternalHomQCat directDGCoherentNerveEdgeMarking Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory
          directDGHomotopyCoherentNerve Q.obj Q.property directDGCoherentNerveEdgeMarking) ⟶
      relativeInternalHomQCat (relativeNerveEdgeMarking relativeCategory) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory
          (CategoryTheory.nerve ComplexCategory) Q.obj Q.property
          (relativeNerveEdgeMarking relativeCategory)) :=
  ObjectProperty.homMk (directDGRelativeInternalHomPrecomp Q)

/-- The relative internal Hom of `directDGHomotopyCoherentNerve` is the pullback of the
ordinary relative internal Hom along `metrizableComplexNerveToDirectDGHomotopyCoherentNerve`. -/
theorem directDGRelativeInternalHomPrecomp_isPullback (Q : SSet.QCat.{1}) :
    IsPullback
      (directDGRelativeInternalHomPrecomp Q)
      (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι
      (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι
      (internalHomPrecomp metrizableComplexNerveToDirectDGHomotopyCoherentNerve Q.obj) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk
      (directDGRelativeInternalHomPrecomp Q)
      (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι
      (directDGRelativeInternalHomPrecomp_comp_inclusion Q)) fun s ↦ ?_)
  have hmem : ∀ (U : SimplexCategoryᵒᵖ) (x : s.pt.obj U),
      s.snd.app U x ∈ (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).obj U := by
    intro U x i
    have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) x
    have hord : InvertsMarkedEdges (relativeNerveEdgeMarking relativeCategory)
        (internalHomVertexMap (CategoryTheory.nerve ComplexCategory) Q.obj
          (((ihom (CategoryTheory.nerve ComplexCategory)).obj Q.obj).map
            (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((s.fst.app U x).val))) :=
      (s.fst.app U x).property i
    have hval : (s.fst.app U x).val =
        (internalHomPrecomp metrizableComplexNerveToDirectDGHomotopyCoherentNerve Q.obj).app U
          (s.snd.app U x) := hcond
    rw [hval, ← NatTrans.naturality_apply, internalHomVertexMap_precomp] at hord
    exact (invertsMarkedEdges_directDGCoherentNerve_iff _).2 hord
  let l : s.pt ⟶ (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj : SSet.{1}) :=
    SSet.Subcomplex.lift s.snd (by
      rintro U _ ⟨x, rfl⟩
      exact hmem U x)
  refine ⟨l, ?_, ?_, ?_⟩
  · apply (cancel_mono
      (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι).1
    dsimp only [PullbackCone.mk_fst]
    rw [Category.assoc, directDGRelativeInternalHomPrecomp_comp_inclusion,
      SSet.Subcomplex.lift_ι_assoc]
    exact s.condition.symm
  · exact SSet.Subcomplex.lift_ι _ _
  · intro m _ hm₂
    apply (cancel_mono (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι).1
    exact hm₂.trans (SSet.Subcomplex.lift_ι _ _).symm

/-- Presentation-level comparison map out of `directDGEquivalenceForcingPresentation` into
marking-inverting functors from `directDGHomotopyCoherentNerve`. -/
def directDGEquivalenceForcingPresentationMappingComparison (Q : SSet.QCat.{1}) :
    (ihom directDGEquivalenceForcingPresentation).obj Q.obj ⟶
      (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj : SSet.{1}) :=
  SSet.Subcomplex.lift
    (internalHomPrecomp directDGCoherentNerveToEquivalenceForcingPresentation Q.obj) (by
      rintro U _ ⟨s, rfl⟩ i
      rw [← NatTrans.naturality_apply, internalHomVertexMap_precomp]
      exact directDGCoherentNerveToPresentation_comp_invertsMarkedEdges Q _)

@[reassoc (attr := simp)]
theorem directDGEquivalenceForcingPresentationMappingComparison_comp_inclusion
    (Q : SSet.QCat.{1}) :
    directDGEquivalenceForcingPresentationMappingComparison Q ≫
        (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι =
      internalHomPrecomp directDGCoherentNerveToEquivalenceForcingPresentation Q.obj :=
  SSet.Subcomplex.lift_ι _ _

/-- The direct-DG presentation comparison is the pullback of the ordinary presentation
comparison along `directDGRelativeInternalHomPrecomp Q`. -/
theorem directDGEquivalenceForcingPresentationMappingComparison_isPullback
    (Q : SSet.QCat.{1}) :
    IsPullback
      (internalHomPrecomp metrizableOrdinaryToDirectDGPresentationBaseChange Q.obj)
      (directDGEquivalenceForcingPresentationMappingComparison Q)
      (metrizableEquivalenceForcingPresentationMappingComparison Q)
      (directDGRelativeInternalHomPrecomp Q) := by
  have hraw := internalHomPrecomp_isPullback_of_isPushout
    metrizableOrdinaryToDirectDGPresentationBaseChange_isPushout Q.obj
  have hcomp :
      internalHomPrecomp metrizableOrdinaryToDirectDGPresentationBaseChange Q.obj ≫
          metrizableEquivalenceForcingPresentationMappingComparison Q =
        directDGEquivalenceForcingPresentationMappingComparison Q ≫
          directDGRelativeInternalHomPrecomp Q := by
    apply (cancel_mono
      (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι).1
    rw [Category.assoc, Category.assoc,
      routeBOrdinaryPresentationMappingComparison_comp_inclusion,
      directDGRelativeInternalHomPrecomp_comp_inclusion,
      directDGEquivalenceForcingPresentationMappingComparison_comp_inclusion_assoc]
    exact hraw.w
  have houter : IsPullback
      (internalHomPrecomp metrizableOrdinaryToDirectDGPresentationBaseChange Q.obj)
      (directDGEquivalenceForcingPresentationMappingComparison Q ≫
        (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι)
      (metrizableEquivalenceForcingPresentationMappingComparison Q ≫
        (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι)
      (internalHomPrecomp metrizableComplexNerveToDirectDGHomotopyCoherentNerve Q.obj) := by
    simpa only [directDGEquivalenceForcingPresentationMappingComparison_comp_inclusion,
      routeBOrdinaryPresentationMappingComparison_comp_inclusion] using hraw
  exact houter.of_bot hcomp (directDGRelativeInternalHomPrecomp_isPullback Q)

/-- Unconditional mono-RLP of the direct-DG presentation mapping comparison, obtained directly
by pulling back the proved ordinary mono-RLP. -/
theorem directDGEquivalenceForcingPresentationMappingComparison_mem_monomorphisms_rlp
    (Q : SSet.QCat.{1}) :
    (monomorphisms SSet.{1}).rlp
      (directDGEquivalenceForcingPresentationMappingComparison Q) := by
  have hord : (monomorphisms SSet.{1}).rlp
      (metrizableEquivalenceForcingPresentationMappingComparison Q) :=
    metrizableEquivalenceForcingPresentationComparisonHasMonoRLP_of_interval Q
      (@intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers
        Q.obj Q.property (@hasAllSpecialLeftHornFillers_direct Q.obj Q.property))
  intro K L j hj
  have _ : HasLiftingProperty j
      (metrizableEquivalenceForcingPresentationMappingComparison Q) := hord j hj
  exact (directDGEquivalenceForcingPresentationMappingComparison_isPullback Q).hasLiftingProperty j

/-- Bundled `QCat` presentation comparison for `directDGEquivalenceForcingPresentation`. -/
def directDGEquivalenceForcingPresentationMappingComparisonQCat (Q : SSet.QCat.{1}) :
    internalHomQCat directDGEquivalenceForcingPresentation Q.obj
        (@quasicategory_ihom directDGEquivalenceForcingPresentation Q.obj Q.property) ⟶
      relativeInternalHomQCat directDGCoherentNerveEdgeMarking Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory
          directDGHomotopyCoherentNerve Q.obj Q.property directDGCoherentNerveEdgeMarking) :=
  ObjectProperty.homMk (directDGEquivalenceForcingPresentationMappingComparison Q)

/-- Unconditional bicategorical equivalence for the direct-DG presentation comparison. -/
theorem directDGEquivalenceForcingPresentationMappingComparison_isBicategoricalEquivalence
    (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence
      (directDGEquivalenceForcingPresentationMappingComparisonQCat Q) :=
  monoRLP_isBicategoricalEquivalence
    (directDGEquivalenceForcingPresentationMappingComparisonQCat Q)
    (directDGEquivalenceForcingPresentationMappingComparison_mem_monomorphisms_rlp Q)

/-- Targetwise canonical comparison for `directDGCoherentNerveToLocalizedQCatMap`. -/
def directDGEquivalenceForcingMappingComparison (Q : SSet.QCat.{1}) :
    (ihom directDGEquivalenceForcingQCat.obj).obj Q.obj ⟶
      (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj : SSet.{1}) :=
  internalHomPrecompToRelative directDGCoherentNerveEdgeMarking
    directDGCoherentNerveToLocalizedQCatMap.hom Q.obj
    directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges

/-- Bundled `QCat` canonical comparison for `directDGCoherentNerveToLocalizedQCatMap`. -/
def directDGEquivalenceForcingMappingComparisonQCat (Q : SSet.QCat.{1}) :
    internalHomQCat directDGEquivalenceForcingQCat.obj Q.obj
        (@quasicategory_ihom directDGEquivalenceForcingQCat.obj Q.obj Q.property) ⟶
      relativeInternalHomQCat directDGCoherentNerveEdgeMarking Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory
          directDGHomotopyCoherentNerve Q.obj Q.property directDGCoherentNerveEdgeMarking) :=
  ObjectProperty.homMk (directDGEquivalenceForcingMappingComparison Q)

/-- Unconditional bicategorical equivalence of `directDGEquivalenceForcingMappingComparisonQCat`. -/
theorem directDGEquivalenceForcingMappingComparison_isBicategoricalEquivalence
    (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence (directDGEquivalenceForcingMappingComparisonQCat Q) := by
  let pre :
      internalHomQCat directDGEquivalenceForcingQCat.obj Q.obj
          (@quasicategory_ihom directDGEquivalenceForcingQCat.obj Q.obj Q.property) ⟶
        internalHomQCat directDGEquivalenceForcingPresentation Q.obj
          (@quasicategory_ihom directDGEquivalenceForcingPresentation Q.obj Q.property) :=
    ObjectProperty.homMk
      (internalHomPrecomp (toInnerFibrantReplacement directDGEquivalenceForcingPresentation) Q.obj)
  have hfac :
      pre ≫ directDGEquivalenceForcingPresentationMappingComparisonQCat Q =
        directDGEquivalenceForcingMappingComparisonQCat Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι).1
    change internalHomPrecomp
          (toInnerFibrantReplacement directDGEquivalenceForcingPresentation) Q.obj ≫
        directDGEquivalenceForcingPresentationMappingComparison Q ≫
          (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι =
      directDGEquivalenceForcingMappingComparison Q ≫
        (relativeInternalHom directDGCoherentNerveEdgeMarking Q.obj).ι
    rw [directDGEquivalenceForcingPresentationMappingComparison_comp_inclusion,
      internalHomPrecomp_comp,
      directDGEquivalenceForcingMappingComparison,
      internalHomPrecompToRelative_comp_inclusion]
    rfl
  rw [← hfac]
  exact (toInnerFibrantReplacement_precomp_isBicategoricalEquivalence
      directDGEquivalenceForcingPresentation Q).comp
    (directDGEquivalenceForcingPresentationMappingComparison_isBicategoricalEquivalence Q)

/-- **Unconditional mapping-quasicategory localization property** for
`directDGEquivalenceForcingQCat` as the localization of `directDGHomotopyCoherentNerveQCat`
at `directDGCoherentNerveEdgeMarking`. -/
theorem directDGEquivalenceForcingMappingLocalizationProperty_direct :
    MappingQuasicategoryLocalizationProperty
      directDGCoherentNerveEdgeMarking
      directDGCoherentNerveToLocalizedQCatMap where
  inverts := directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges
  universal Q := by
    refine ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional
      directDGCoherentNerveEdgeMarking
      directDGCoherentNerveToLocalizedQCatMap Q
      directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges ?_⟩
    exact directDGEquivalenceForcingMappingComparison_isBicategoricalEquivalence Q

/-! ## Section 3: Dwyer--Kan characterizations of direct-DG base-change equivalence -/

/-- Exact equivalence between the direct-DG mapping localization property and the base-change
bicategorical equivalence. -/
theorem metrizableDirectDGMappingLocalizationProperty_iff_baseChange :
    MetrizableDirectDGMappingLocalizationProperty ↔
      MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  ⟨routeBBaseChange_isBicategoricalEquivalence,
   metrizableDirectDGMappingLocalizationProperty_of_baseChange⟩

/-- Precomposition along `metrizableOrdinaryToDirectDGBaseChangeQCatMap` on mapping
quasicategories into `Q`. -/
def metrizableOrdinaryToDirectDGBaseChangePrecompQCat (Q : SSet.QCat.{1}) :
    internalHomQCat directDGEquivalenceForcingQCat.obj Q.obj
        (@quasicategory_ihom directDGEquivalenceForcingQCat.obj Q.obj Q.property) ⟶
      internalHomQCat metrizableEquivalenceForcingQCat.obj Q.obj
        (@quasicategory_ihom metrizableEquivalenceForcingQCat.obj Q.obj Q.property) :=
  ObjectProperty.homMk
    (internalHomPrecomp metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom Q.obj)

/-- The canonical localization square commutes strictly in `SSet.QCat`. -/
theorem metrizableOrdinaryToDirectDGBaseChange_localizationSquare (Q : SSet.QCat.{1}) :
    metrizableOrdinaryToDirectDGBaseChangePrecompQCat Q ≫
        metrizableEquivalenceForcingMappingComparisonQCat Q =
      directDGEquivalenceForcingMappingComparisonQCat Q ≫
        directDGRelativeInternalHomPrecompQCat Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply (cancel_mono
    (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι).1
  change internalHomPrecomp metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom Q.obj ≫
      metrizableEquivalenceForcingMappingComparison Q ≫
        (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι =
    directDGEquivalenceForcingMappingComparison Q ≫
      directDGRelativeInternalHomPrecomp Q ≫
        (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι
  rw [metrizableEquivalenceForcingMappingComparison_comp_inclusion,
    directDGRelativeInternalHomPrecomp_comp_inclusion,
    ← Category.assoc,
    directDGEquivalenceForcingMappingComparison,
    internalHomPrecompToRelative_comp_inclusion,
    internalHomPrecomp_comp, internalHomPrecomp_comp,
    metrizableOrdinaryToDirectDGBaseChange_triangle]
  rfl

/-- Targetwise `2`-of-`3` identification: precomposition along the base-change map into `Q`
is a bicategorical equivalence if and only if restriction from marking-inverting functors on
`directDGHomotopyCoherentNerve` to marking-inverting functors on `nerve ComplexCategory` is
a bicategorical equivalence. -/
theorem metrizableOrdinaryToDirectDGBaseChange_precomp_isEquivalence_iff_relativePrecomp
    (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence (metrizableOrdinaryToDirectDGBaseChangePrecompQCat Q) ↔
      IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q) := by
  have hL : IsBicategoricalEquivalence (metrizableEquivalenceForcingMappingComparisonQCat Q) :=
    metrizableEquivalenceForcingCanonicalComparisonIsEquivalenceUnconditional_of_presentation Q
      (routeBOrdinaryPresentationComparison_isBicategoricalEquivalence Q)
  have hD : IsBicategoricalEquivalence (directDGEquivalenceForcingMappingComparisonQCat Q) :=
    directDGEquivalenceForcingMappingComparison_isBicategoricalEquivalence Q
  have hsq := metrizableOrdinaryToDirectDGBaseChange_localizationSquare Q
  constructor
  · intro hbase
    have hcomp : IsBicategoricalEquivalence
        (directDGEquivalenceForcingMappingComparisonQCat Q ≫
          directDGRelativeInternalHomPrecompQCat Q) := by
      rw [← hsq]
      exact hbase.comp hL
    exact IsBicategoricalEquivalence.of_comp_left hD hcomp
  · intro hrel
    have hcomp : IsBicategoricalEquivalence
        (metrizableOrdinaryToDirectDGBaseChangePrecompQCat Q ≫
          metrizableEquivalenceForcingMappingComparisonQCat Q) := by
      rw [hsq]
      exact hD.comp hrel
    exact IsBicategoricalEquivalence.of_comp_right hL hcomp

/-- **Sharp Dwyer--Kan characterization**: `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`
holds if and only if precomposition along `metrizableComplexNerveToDirectDGHomotopyCoherentNerve`
induces a bicategorical equivalence on marking-inverting mapping quasicategories for every
target quasicategory `Q`. -/
theorem metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_iff_relativeInternalHomPrecomp :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence ↔
      ∀ Q : SSet.QCat.{1},
        IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q) := by
  constructor
  · intro hbase Q
    apply (metrizableOrdinaryToDirectDGBaseChange_precomp_isEquivalence_iff_relativePrecomp Q).1
    exact internalHomPrecomp_isBicategoricalEquivalence
      (f := metrizableOrdinaryToDirectDGBaseChangeQCatMap) hbase Q
  · intro hrel
    apply routeBBaseChange_isBicategoricalEquivalence
    refine ⟨metrizableComplexNerveToLocalizedDirectDGQCat_invertsMarkedEdges, fun Q ↦ ?_⟩
    have hpre : IsBicategoricalEquivalence
        (metrizableOrdinaryToDirectDGBaseChangePrecompQCat Q) :=
      (metrizableOrdinaryToDirectDGBaseChange_precomp_isEquivalence_iff_relativePrecomp Q).2
        (hrel Q)
    have hL : IsBicategoricalEquivalence
        (metrizableEquivalenceForcingMappingComparisonQCat Q) :=
      metrizableEquivalenceForcingCanonicalComparisonIsEquivalenceUnconditional_of_presentation Q
        (routeBOrdinaryPresentationComparison_isBicategoricalEquivalence Q)
    refine ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional
      (relativeNerveEdgeMarking relativeCategory)
      metrizableComplexNerveToLocalizedDirectDGQCatMap Q
      metrizableComplexNerveToLocalizedDirectDGQCat_invertsMarkedEdges ?_⟩
    have hfac :
        metrizableOrdinaryToDirectDGBaseChangePrecompQCat Q ≫
            metrizableEquivalenceForcingMappingComparisonQCat Q =
          ObjectProperty.homMk
            (internalHomPrecompToRelative (relativeNerveEdgeMarking relativeCategory)
              metrizableComplexNerveToLocalizedDirectDGQCatMap.hom Q.obj
              metrizableComplexNerveToLocalizedDirectDGQCat_invertsMarkedEdges) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply (cancel_mono
        (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι).1
      change internalHomPrecomp metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom Q.obj ≫
          metrizableEquivalenceForcingMappingComparison Q ≫
            (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι =
        internalHomPrecompToRelative (relativeNerveEdgeMarking relativeCategory)
            metrizableComplexNerveToLocalizedDirectDGQCat Q.obj
            metrizableComplexNerveToLocalizedDirectDGQCat_invertsMarkedEdges ≫
          (relativeInternalHom (relativeNerveEdgeMarking relativeCategory) Q.obj).ι
      rw [metrizableEquivalenceForcingMappingComparison_comp_inclusion,
        internalHomPrecomp_comp, metrizableOrdinaryToDirectDGBaseChange_triangle,
        internalHomPrecompToRelative_comp_inclusion]
    rw [← hfac]
    exact hpre.comp hL

/-- The derived comparison into `ho(directDGEquivalenceForcingQCat)` is an equivalence if and
only if the base-change map induces an equivalence on homotopy categories. -/
theorem metrizableCorrectedDerivedToLocalizedDirectDGHomotopy_isEquivalence_iff :
    metrizableCorrectedDerivedToLocalizedDirectDGHomotopy.IsEquivalence ↔
      (SSet.hoFunctor.map
        metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom).toFunctor.IsEquivalence := by
  have _ : metrizableCorrectedDerivedToEquivalenceForcingHomotopy.IsEquivalence :=
    metrizableCorrectedDerivedToEquivalenceForcingHomotopy_isEquivalence_direct
  constructor
  · intro h
    dsimp only [metrizableCorrectedDerivedToLocalizedDirectDGHomotopy] at h
    have _ : (metrizableCorrectedDerivedToEquivalenceForcingHomotopy ⋙
        (SSet.hoFunctor.map
          metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom).toFunctor).IsEquivalence := h
    exact CategoryTheory.Functor.isEquivalence_of_comp_left
      metrizableCorrectedDerivedToEquivalenceForcingHomotopy
      (SSet.hoFunctor.map
        metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom).toFunctor
  · intro h
    have _ : (SSet.hoFunctor.map
        metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom).toFunctor.IsEquivalence := h
    dsimp only [metrizableCorrectedDerivedToLocalizedDirectDGHomotopy]
    infer_instance

/-- Relative-internal-Hom equivalence directly yields
`MetrizableDirectDGMappingLocalizationProperty`. -/
theorem metrizableDirectDGMappingLocalizationProperty_of_relativeInternalHomPrecomp
    (hrel : ∀ Q : SSet.QCat.{1},
      IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q)) :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_baseChange
    (metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_iff_relativeInternalHomPrecomp.2 hrel)

/-- Relative-internal-Hom equivalence directly yields the derived homotopy equivalence for
`directDGEquivalenceForcingQCat`. -/
noncomputable def metrizableCorrectedDerivedLocalizedDirectDGHomotopyEquivalence_of_relativePrecomp
    (hrel : ∀ Q : SSet.QCat.{1},
      IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q)) :
    DboundedWithCycles MetrizableLCA.{0} ≌
      SSet.hoFunctor.obj directDGEquivalenceForcingQCat.obj :=
  metrizableCorrectedDerivedLocalizedDirectDGHomotopyEquivalence
    (metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_iff_relativeInternalHomPrecomp.2 hrel)

/-! ## Section 4: Direct-DG to Corrected Drinfeld Quotient comparison and 2-of-3 triangle -/

namespace DrinfeldWord

/-- Any coherent-nerve map `φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj`
compatible with the ordinary bounded-complex nerve descends uniquely to a map out of
`directDGEquivalenceForcingPresentation`. -/
noncomputable def directDGPresentationToCorrectedQuotientDGOf
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG) :
    directDGEquivalenceForcingPresentation ⟶ correctedQuotientDGQCat.obj :=
  pushout.desc φ quotientWeakEquivalenceCopiesMap (by
    change (relativeCategory.weakIntervalsToNerve ≫
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve) ≫ φ = _
    rw [Category.assoc, hφ]
    exact quotientWeakFamilyCompatibility)

/-- Strict presentation-level comparison triangle between base change and the Drinfeld
quotient. -/
theorem directDGPresentationToCorrectedQuotientDGOf_triangle
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG) :
    metrizableOrdinaryToDirectDGPresentationBaseChange ≫
        directDGPresentationToCorrectedQuotientDGOf φ hφ =
      metrizableEquivalenceForcingPresentationToCorrectedQuotientDG := by
  apply pushout.hom_ext
  · change (relativeCategory.toEquivalenceForcingPresentation ≫
        metrizableOrdinaryToDirectDGPresentationBaseChange) ≫
      directDGPresentationToCorrectedQuotientDGOf φ hφ = _
    rw [routeBPresentationBaseChange_triangle, Category.assoc]
    change metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫
        (pushout.inl _ _ ≫ pushout.desc φ quotientWeakEquivalenceCopiesMap _) = _
    rw [pushout.inl_desc, hφ]
    exact (metrizableEquivalenceForcingPresentationToCorrectedQuotientDG_triangle).symm
  · change (pushout.inr relativeCategory.weakIntervalsToNerve
        relativeCategory.weakIntervalsToEquivalences ≫
      metrizableOrdinaryToDirectDGPresentationBaseChange) ≫
      directDGPresentationToCorrectedQuotientDGOf φ hφ = _
    rw [routeBPresentationBaseChange_equivalenceCopies_triangle,
      directDGPresentationToCorrectedQuotientDGOf, pushout.inr_desc]
    exact (pushout.inr_desc _ _ _).symm

/-- Extend `directDGPresentationToCorrectedQuotientDGOf φ hφ` across the inner-fibrant
replacement to a `QCat` morphism `directDGEquivalenceForcingQCat ⟶ correctedQuotientDGQCat`. -/
noncomputable def directDGEquivalenceForcingToCorrectedQuotientDGOf
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG) :
    directDGEquivalenceForcingQCat.obj ⟶ correctedQuotientDGQCat.obj :=
  letI : SSet.Quasicategory correctedQuotientDGQCat.obj := correctedQuotientDGQCat.property
  Classical.choose (exists_extension_of_innerAnodyne
    (toInnerFibrantReplacement_innerAnodyne directDGEquivalenceForcingPresentation)
    (directDGPresentationToCorrectedQuotientDGOf φ hφ))

theorem directDGEquivalenceForcingToCorrectedQuotientDGOf_restrict
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG) :
    toInnerFibrantReplacement directDGEquivalenceForcingPresentation ≫
        directDGEquivalenceForcingToCorrectedQuotientDGOf φ hφ =
      directDGPresentationToCorrectedQuotientDGOf φ hφ :=
  have _ : SSet.Quasicategory correctedQuotientDGQCat.obj := correctedQuotientDGQCat.property
  Classical.choose_spec (exists_extension_of_innerAnodyne
    (toInnerFibrantReplacement_innerAnodyne directDGEquivalenceForcingPresentation)
    (directDGPresentationToCorrectedQuotientDGOf φ hφ))

/-- Bundled `QCat` morphism `directDGEquivalenceForcingQCat ⟶ correctedQuotientDGQCat`. -/
noncomputable def directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG) :
    directDGEquivalenceForcingQCat ⟶ correctedQuotientDGQCat :=
  ObjectProperty.homMk (directDGEquivalenceForcingToCorrectedQuotientDGOf φ hφ)

/-- Strict equality after precomposing with the inner-anodyne replacement map from the
ordinary presentation. -/
theorem directDGEquivalenceForcingToCorrectedQuotientDGOf_precomp_presentation
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG) :
    relativeCategory.toEquivalenceForcingQCat ≫
        (metrizableOrdinaryToDirectDGBaseChangeQCatMap ≫
          directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ).hom =
      relativeCategory.toEquivalenceForcingQCat ≫
        metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom := by
  have hnat :
      toInnerFibrantReplacement metrizableEquivalenceForcingPresentation ≫
          metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom =
        metrizableOrdinaryToDirectDGPresentationBaseChange ≫
          toInnerFibrantReplacement directDGEquivalenceForcingPresentation :=
    (toInnerFibrantReplacementNatTrans.naturality
      metrizableOrdinaryToDirectDGPresentationBaseChange).symm
  change toInnerFibrantReplacement metrizableEquivalenceForcingPresentation ≫
      (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom ≫
        directDGEquivalenceForcingToCorrectedQuotientDGOf φ hφ) = _
  rw [← Category.assoc, hnat,
    Category.assoc,
    directDGEquivalenceForcingToCorrectedQuotientDGOf_restrict,
    directDGPresentationToCorrectedQuotientDGOf_triangle]
  exact metrizableEquivalenceForcingToCorrectedQuotientDG_restrict.symm

/-- The comparison triangle in `SSet.QCat` commutes up to canonical `2`-isomorphism:
`metrizableOrdinaryToDirectDGBaseChangeQCatMap ≫
directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ ≅
metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap`. -/
noncomputable def metrizableBaseChangeToCorrectedQuotient_twoIso
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG) :
    @Iso (metrizableEquivalenceForcingQCat ⟶ correctedQuotientDGQCat)
      (SSet.QCat.bicategory.homCategory
        metrizableEquivalenceForcingQCat correctedQuotientDGQCat)
      (metrizableOrdinaryToDirectDGBaseChangeQCatMap ≫
        directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ)
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap := by
  letI : Category (metrizableEquivalenceForcingQCat ⟶ correctedQuotientDGQCat) :=
    SSet.QCat.bicategory.homCategory
      metrizableEquivalenceForcingQCat correctedQuotientDGQCat
  let H := (SSet.hoFunctor.map
    (internalHomPrecomp relativeCategory.toEquivalenceForcingQCat
      correctedQuotientDGQCat.obj)).toFunctor
  haveI : H.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence
      (metrizableToEquivalenceForcingQCatPrecomp_isBicategoricalEquivalence
        correctedQuotientDGQCat)
  let E := qcatHomToEnrichedHom metrizableEquivalenceForcingQCat correctedQuotientDGQCat
  let f := metrizableOrdinaryToDirectDGBaseChangeQCatMap ≫
    directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ
  let g := metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
  have hobj : H.obj (E.obj f) = H.obj (E.obj g) := by
    apply congrArg (SSet.Truncated.HomotopyCategory.mk
      (V := (SSet.truncation 2).obj
        ((ihom metrizableEquivalenceForcingPresentation).obj correctedQuotientDGQCat.obj)))
    apply EnrichedMappingCylinder.internalHomVertexMap_injective
    change internalHomVertexMap metrizableEquivalenceForcingPresentation
        correctedQuotientDGQCat.obj
        ((internalHomPrecomp relativeCategory.toEquivalenceForcingQCat
          correctedQuotientDGQCat.obj).app (op ⦋0⦌)
          (SSet.unitHomEquiv _ (MonoidalClosed.curry' f.hom))) =
      internalHomVertexMap metrizableEquivalenceForcingPresentation
        correctedQuotientDGQCat.obj
        ((internalHomPrecomp relativeCategory.toEquivalenceForcingQCat
          correctedQuotientDGQCat.obj).app (op ⦋0⦌)
          (SSet.unitHomEquiv _ (MonoidalClosed.curry' g.hom)))
    rw [internalHomVertexMap_precomp, internalHomVertexMap_precomp]
    have hcur : ∀ (k : relativeCategory.equivalenceForcingQCat.obj ⟶ correctedQuotientDGQCat.obj),
        internalHomVertexMap relativeCategory.equivalenceForcingQCat.obj
          correctedQuotientDGQCat.obj
          (SSet.unitHomEquiv _ (MonoidalClosed.curry' k)) = k := fun k ↦ by
      unfold internalHomVertexMap
      rw [Equiv.symm_apply_apply]
      exact MonoidalClosed.uncurry'_curry' k
    rw [hcur f.hom, hcur g.hom]
    exact directDGEquivalenceForcingToCorrectedQuotientDGOf_precomp_presentation φ hφ
  exact E.preimageIso (H.preimageIso (eqToIso hobj))

/-- `2`-of-`3` transfer: `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` and
`IsBicategoricalEquivalence (directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ)`
imply `IsBicategoricalEquivalence metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap`. -/
theorem metrizableEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_directDG
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG)
    (hbase : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    (hdirect : IsBicategoricalEquivalence
      (directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ)) :
    IsBicategoricalEquivalence
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap :=
  (hbase.comp hdirect).of_iso (metrizableBaseChangeToCorrectedQuotient_twoIso φ hφ)

/-- `2`-of-`3` transfer: `IsBicategoricalEquivalence
metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap` and
`IsBicategoricalEquivalence (directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ)`
imply `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`. -/
theorem metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_correctedQuotient
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG)
    (hquot : IsBicategoricalEquivalence
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap)
    (hdirect : IsBicategoricalEquivalence
      (directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ)) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  IsBicategoricalEquivalence.of_comp_right hdirect
    (hquot.of_iso (metrizableBaseChangeToCorrectedQuotient_twoIso φ hφ).symm)

/-- `2`-of-`3` transfer: `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` and
`IsBicategoricalEquivalence metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap` imply
`IsBicategoricalEquivalence (directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ)`. -/
theorem directDGEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_baseChange
    (φ : directDGHomotopyCoherentNerve ⟶ correctedQuotientDGQCat.obj)
    (hφ : metrizableComplexNerveToDirectDGHomotopyCoherentNerve ≫ φ =
      metrizableComplexNerveToCorrectedQuotientDG)
    (hbase : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    (hquot : IsBicategoricalEquivalence
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap) :
    IsBicategoricalEquivalence
      (directDGEquivalenceForcingToCorrectedQuotientDGQCatMapOf φ hφ) :=
  IsBicategoricalEquivalence.of_comp_left hbase
    (hquot.of_iso (metrizableBaseChangeToCorrectedQuotient_twoIso φ hφ).symm)

end DrinfeldWord
end MetrizableBoundedComplexes
end LeanLCAExactChallenge.Infinity
