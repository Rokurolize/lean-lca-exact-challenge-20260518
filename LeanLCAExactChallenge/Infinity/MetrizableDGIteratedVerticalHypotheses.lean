/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofClosure
import LeanLCAExactChallenge.Infinity.QCatFullSubcomplexLocalization
import LeanLCAExactChallenge.Infinity.QCatFiberwiseLocalizationTransfer
import LeanLCAExactChallenge.Infinity.MetrizableDGIteratedArrowLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGIteratedArrowReflection

/-!
# Iterated Vertical Localization Hypotheses for Direct-DG Arrow Postcomposition

This module develops general quasicategory localization-pullback and arrow-level saturation
results and specializes them to `ell₁ := functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`
to reduce `iteratedStrictVert` (the strict source-vertical localization hypothesis needed by
`directDG_mappingLocalization_squareShape_of_arrow_and_iteratedStrictVert_and_arrowLeftRoof`):

1. **Section 1 (`GeneralQCatFibrationPullbackAndUnderSlice`)**:
   - Constructs `canonicalEquivalenceForcingSystem A W` for any quasicategory `A` and edge marking
     `W`, proving unconditionally that ANY `MappingQuasicategoryLocalizationProperty W ell` implies
     both `HasLeftFibrationPullbackLocalization W ell` and `HasRightFibrationPullbackLocalization W ell`.
   - Deduces the general under-slice pullback localization
     `edgeSourceFiberTarget_pullback_mappingLocalization_of_mappingLocalization` and the general
     saturated left-roof reduction `edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization`
     (and its `hSurj` variant `edgeSourceFiberMap_mappingLocalization_of_arrowIso_surj_and_saturated_leftRoof`).

2. **Section 2 (`ArrowMarkingSaturationAndArrowIsoSurj`)**:
   - Proves `saturatedEdgeMarking_functorQCatPostcomp_eq_pointwise`: for any quasicategory `K` and
     `ell : A ⟶ L`, `saturatedEdgeMarking (functorQCatPostcomp K ell) = pointwiseEdgeMarking K (saturatedEdgeMarking ell)`.
   - Proves `arrowEndpoints_qcatIsofibration`: `(ev₀, ev₁) : Fun(Δ[1], A) ⟶ A ⊗ A` is a
     `QCatIsofibration`.
   - Proves `pointwiseArrow_exists_marked_arrowIso_of_arrowIso_surj`: arrow-iso surjectivity
     `hSurj` for `W₁ ≤ W₂` on `A` lifts automatically to `pointwiseEdgeMarking Δ[1] W₁ ≤
     pointwiseEdgeMarking Δ[1] W₂` on `Fun(Δ[1], A)`.
   - Deduces general arrow-level `hIncl` theorems (`arrow_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj`
     and `arrow_overSliceRightRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj`).

3. **Section 3 (`DirectDGArrowSaturatedMarkingAndInclClosure`)**:
   - Specializes Section 2 unconditionally to `ell₁ := functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`:
     proves `saturatedEdgeMarking_directDGArrowPostcomp_eq_pointwise`, 2-of-3, arrow-repleteness,
     `underSliceLeftRoofRightEval` / `overSliceRightRoofLeftEval` isofibrations, marking reflection,
     `directDGArrow_saturatedEdgeMarking_exists_marked_arrowIso`, and unconditional arrow-level
     `hIncl` closure (`directDG_arrow_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence` and
     `directDG_arrow_overSliceRightRoofInclOfLe_isWLocalizationEquivalence`).

4. **Section 4 (`IteratedStrictVerticalReduction`)**:
   - Discharges `hInner` unconditionally in `arrowVertexBaseChangeFirstMap_strictVerticalLocalization_of_fiberwise_underSlice`
     using `pStarProdProj_arrowDom_innerFibration` and `pStarProdProj_sourceBaseChange_innerFibration`.
   - Proves `directDG_arrow_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof` (with
     `hIncl` unconditionally discharged) and `directDG_iteratedStrictVert_of_arrowLoc_and_saturated_leftRoof`,
     and wires the result into `directDG_mappingLocalization_squareShape_of_arrow_and_iteratedHypotheses`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace IteratedVerticalHypotheses

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed Classical
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.FullSubcomplexLocalization
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer
open LeanLCAExactChallenge.Infinity.DirectStabilityBridge

private lemma edgeIsEquivalence_of_edge_eq_ivh {X : SSet.{u}} {a b c d : X _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h₂ : EdgeIsEquivalence e₂) (heq : e₁.edge = e₂.edge) : EdgeIsEquivalence e₁ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, heq]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, heq]
  subst ha; subst hb
  exact (SSet.Edge.ext heq) ▸ h₂

/-! ## Section 1: General `QCat` Fibration Pullback Localization & Saturated Under-Slice Reduction -/

section GeneralQCatFibrationPullbackAndUnderSlice

/-- Every quasicategory `A` with an edge marking `W` carries a canonical
`EquivalenceForcingSystem` indexed by the subtype of `W`-marked edges. -/
def canonicalEquivalenceForcingSystem (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    EquivalenceForcingSystem A W where
  Idx := { e : A.obj _⦋1⦌ // W.marked e }
  arrow a := SSet.yonedaEquiv.symm a.1
  arrow_marked a := by simpa using a.2
  marked_iff e he := Or.inr ⟨⟨e, he⟩, by simp⟩

/-- **General left-fibration pullback localization**: any mapping-quasicategory localization
`ell : A ⟶ L` at `W` automatically satisfies `HasLeftFibrationPullbackLocalization W ell`. -/
theorem hasLeftFibrationPullbackLocalization_of_mappingLocalization
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) :
    HasLeftFibrationPullbackLocalization W ell :=
  (canonicalEquivalenceForcingSystem A W).hasLeftFibrationPullbackLocalization_of_mappingLocalization
    hLoc

/-- **General right-fibration pullback localization**: any mapping-quasicategory localization
`ell : A ⟶ L` at `W` automatically satisfies `HasRightFibrationPullbackLocalization W ell`. -/
theorem hasRightFibrationPullbackLocalization_of_mappingLocalization
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) :
    HasRightFibrationPullbackLocalization W ell :=
  (canonicalEquivalenceForcingSystem A W).hasRightFibrationPullbackLocalization_of_mappingLocalization
    hLoc

/-- **General under-slice target-pullback localization**: for any mapping localization
`ell : A ⟶ L` at `W` and any vertex `x : L.obj _⦋0⦌`, pulling back `ell` along
`edgeSourceFiberTarget L.obj x` yields a mapping localization at the pulled-back marking. -/
theorem edgeSourceFiberTarget_pullback_mappingLocalization_of_mappingLocalization
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell)
    (x : L.obj _⦋0⦌) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory (edgeSourceFiber L.obj x) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj x)
    have : LeftFibration (pullback.fst ell.hom (edgeSourceFiberTarget L.obj x)) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback ell.hom (edgeSourceFiberTarget L.obj x))
    have : SSet.Quasicategory (pullback ell.hom (edgeSourceFiberTarget L.obj x)) :=
      quasicategory_of_leftFibration (pullback.fst ell.hom (edgeSourceFiberTarget L.obj x))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom (edgeSourceFiberTarget L.obj x)) W)
      (ObjectProperty.homMk (pullback.snd ell.hom (edgeSourceFiberTarget L.obj x)) :
        (⟨pullback ell.hom (edgeSourceFiberTarget L.obj x), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨edgeSourceFiber L.obj x, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  exact hasLeftFibrationPullbackLocalization_of_mappingLocalization hLoc
    (edgeSourceFiberTarget L.obj x)

private theorem mappingLocalization_comp_of_isWLocalizationEquivalence_ivh
    {X Y Z : SSet.QCat.{u}} {W₁ : EdgeMarking X.obj} {W₂ : EdgeMarking Y.obj}
    (f : X.obj ⟶ Y.obj)
    (hMark : ∀ e : X.obj _⦋1⦌, W₁.marked e → W₂.marked (f.app (op ⦋1⦌) e))
    (g : Y ⟶ Z)
    (hg : MappingQuasicategoryLocalizationProperty W₂ g)
    (hW : IsWLocalizationEquivalence W₁ W₂ f hMark) :
    MappingQuasicategoryLocalizationProperty W₁
        ((ObjectProperty.homMk f : X ⟶ Y) ≫ g) := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.Quasicategory Z.obj := Z.property
  have hInv : InvertsMarkedEdges W₁ (f ≫ g.hom) := by
    intro e he
    exact edgeIsEquivalence_of_edge_eq_ivh (hg.inverts _ (hMark e he)) rfl
  refine ⟨hInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W₁
  have : SSet.Quasicategory (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W₂
  have hfacQ :
      (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecompToRelative W₂ g.hom Q.obj hg.1) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₂ Q.obj inferInstance) ≫
      relativeInternalHomPrecompQCatOfMarking f hMark Q := by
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
  have h2 := mappingLocalization_canonical_isBicategoricalEquivalence hg Q
  have hcomp : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj inferInstance) := by
    rw [hfacQ]
    exact h2.comp (hW Q)
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical W₁ _ Q hInv quasicategory_ihom hcomp⟩

/-- **General under-slice localization from saturated left-roof factorization**:
for any mapping localization `ell : A ⟶ L` at `W` and any `x : A.obj _⦋0⦌`,
`edgeSourceFiberMap ell.hom x` is a mapping localization at `underSliceMarking A.obj W x`
whenever:
1. `hIncl`: `underSliceLeftRoofInclOfLe A W (saturatedEdgeMarking ell) _ x` is an
   `IsWLocalizationEquivalence`, and
2. `hSat`: `underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell) _ x` is an
   `IsWLocalizationEquivalence`. -/
theorem edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hLoc : MappingQuasicategoryLocalizationProperty W ell)
    (x : A.obj _⦋0⦌)
    (hIncl :
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking A W x)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofInclOfLe A W (saturatedEdgeMarking ell)
          (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh (hLoc.inverts e he) rfl) x)
        (underSliceLeftRoofInclOfLe_preservesMarking A W (saturatedEdgeMarking ell)
          (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh (hLoc.inverts e he) rfl) x))
    (hSat :
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofPullbackMarking ell (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)
        (underSliceLeftRoofToRightPullback_preservesMarking ell (saturatedEdgeMarking ell)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory (edgeSourceFiber A.obj x) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj x)
    have : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (underSliceMarking A.obj W x)
      (ObjectProperty.homMk (edgeSourceFiberMap ell.hom x) :
        (⟨edgeSourceFiber A.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom) :=
    hLoc.inverts
  have hSndLoc := edgeSourceFiberTarget_pullback_mappingLocalization_of_mappingLocalization
    hLoc (ell.hom.app (op ⦋0⦌) x)
  have : SSet.Quasicategory (edgeSourceFiber A.obj x) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj x)
  have : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
  have : LeftFibration (pullback.fst ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_leftFibration
      (pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
  let X : SSet.QCat.{u} := ⟨edgeSourceFiber A.obj x, inferInstance⟩
  let Y : SSet.QCat.{u} :=
    ⟨pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩
  let Z : SSet.QCat.{u} :=
    ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩
  let g : Y ⟶ Z :=
    ObjectProperty.homMk (pullback.snd ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
  have hcomp :
      (ObjectProperty.homMk (edgeSourceFiberMap ell.hom x) : X ⟶ Z) =
      (ObjectProperty.homMk (edgeSourceFiberToTargetPullback ell.hom x) : X ⟶ Y) ≫ g := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact edgeSourceFiberMap_eq_comp_targetPullback ell.hom x
  dsimp only
  rw [hcomp]
  refine mappingLocalization_comp_of_isWLocalizationEquivalence_ivh (X := X) (Y := Y) (Z := Z)
    (edgeSourceFiberToTargetPullback ell.hom x)
    (edgeSourceFiberToTargetPullback_preservesMarking ell.hom W x)
    g hSndLoc ?_
  refine (underSlice_gap1_iff_leftRoofToRightPullback ell W hInv x hSndLoc).2 ?_
  let W_sat := saturatedEdgeMarking ell
  have hId := underSliceLeftRoofPullback_submarking_isWLocalizationEquivalence
    ell W hInv x hSndLoc
  have hComp := isWLocalizationEquivalence_comp _ _ hIncl hSat
  have hFac := underSliceLeftRoofToRightPullback_factor_saturated ell W hInv x
  intro Q
  have hCompMark : ∀ e : (underSliceLeftRoof A W x) _⦋1⦌,
      (underSliceLeftRoofMarking A W x).marked e →
      (underSliceLeftRoofPullbackMarking ell W_sat x).marked
        ((underSliceLeftRoofToRightPullback ell W hInv x ≫
          𝟙 (underSliceLeftRoofPullback ell x)).app (op ⦋1⦌) e) := fun e he ↦ by
    change EdgeIsEquivalence (SSet.Edge.mk'
      (ell.hom.app (op ⦋1⦌) ((pullback.fst ell.hom _).app (op ⦋1⦌)
        ((underSliceLeftRoofToRightPullback ell W hInv x).app (op ⦋1⦌) e))))
    exact edgeIsEquivalence_of_edge_eq_ivh
      (hInv _ (underSliceLeftRoofToRightPullback_preservesMarking ell W hInv x e he)) rfl
  have hCompQ : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (underSliceLeftRoofToRightPullback ell W hInv x ≫
          𝟙 (underSliceLeftRoofPullback ell x))
        hCompMark Q) := by
    have hEq : underSliceLeftRoofToRightPullback ell W hInv x ≫
        𝟙 (underSliceLeftRoofPullback ell x) =
        underSliceLeftRoofInclOfLe A W W_sat
          (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh (hInv e he) rfl) x ≫
        underSliceLeftRoofToRightPullback ell W_sat
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x := by
      rw [Category.comp_id, hFac]
    have := hComp Q
    simpa [hEq] using this
  have hSplit :
      relativeInternalHomPrecompQCatOfMarking
        (𝟙 (underSliceLeftRoofPullback ell x))
        (fun e he ↦ by
          change EdgeIsEquivalence (SSet.Edge.mk'
            (ell.hom.app (op ⦋1⦌) ((pullback.fst ell.hom _).app (op ⦋1⦌) e)))
          exact edgeIsEquivalence_of_edge_eq_ivh (hInv _ he) rfl) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (underSliceLeftRoofToRightPullback ell W hInv x)
        (underSliceLeftRoofToRightPullback_preservesMarking ell W hInv x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (underSliceLeftRoofToRightPullback ell W hInv x ≫
          𝟙 (underSliceLeftRoofPullback ell x))
        hCompMark Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom (underSliceLeftRoofMarking A W x) Q.obj).ι).1
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
      Category.assoc]
  exact IsBicategoricalEquivalence.of_comp_left (hId Q) (hSplit ▸ hCompQ)

/-- Variant of `edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization`
discharging `hIncl` automatically from arrow-iso surjectivity `hSurj` of `W ≤ saturatedEdgeMarking ell`. -/
theorem edgeSourceFiberMap_mappingLocalization_of_arrowIso_surj_and_saturated_leftRoof
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hLoc : MappingQuasicategoryLocalizationProperty W ell)
    (hSurj : ∀ e : A.obj _⦋1⦌, (saturatedEdgeMarking ell).marked e →
      ∃ e' : A.obj _⦋1⦌, W.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (x : A.obj _⦋0⦌)
    (hSat :
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofPullbackMarking ell (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)
        (underSliceLeftRoofToRightPullback_preservesMarking ell (saturatedEdgeMarking ell)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory (edgeSourceFiber A.obj x) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj x)
    have : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (underSliceMarking A.obj W x)
      (ObjectProperty.homMk (edgeSourceFiberMap ell.hom x) :
        (⟨edgeSourceFiber A.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩) :=
  edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization W ell hLoc x
    (underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj A W
      (saturatedEdgeMarking ell)
      (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh (hLoc.inverts e he) rfl) hSurj x)
    hSat

end GeneralQCatFibrationPullbackAndUnderSlice

/-! ## Section 2: Functor-Category Saturation & Arrow-Iso Lifting to `Fun(Δ[1], A)` -/

section ArrowMarkingSaturationAndArrowIsoSurj

/-- For any quasicategory `K` and map of quasicategories `ell : A ⟶ L`, the saturated edge
marking of `functorQCatPostcomp K ell` equals the pointwise marking of `saturatedEdgeMarking ell`. -/
theorem saturatedEdgeMarking_functorQCatPostcomp_eq_pointwise
    (K : SSet.{u}) [SSet.Quasicategory K] {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    saturatedEdgeMarking (functorQCatPostcomp K ell) =
      pointwiseEdgeMarking K (saturatedEdgeMarking ell) := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  suffices h : ∀ e, (saturatedEdgeMarking (functorQCatPostcomp K ell)).marked e ↔
      (pointwiseEdgeMarking K (saturatedEdgeMarking ell)).marked e by
    cases h1 : saturatedEdgeMarking (functorQCatPostcomp K ell) with | mk m₁ i₁ =>
    cases h2 : pointwiseEdgeMarking K (saturatedEdgeMarking ell) with | mk m₂ i₂ =>
    congr 1
    funext e
    exact propext (by simpa [h1, h2] using h e)
  intro e
  let KQ : SSet.QCat.{u} := ⟨K, inferInstance⟩
  let eL : ((ihom K).obj L.obj) _⦋1⦌ := (functorQCatPostcomp K ell).hom.app (op ⦋1⦌) e
  let v₀ := ((ihom K).obj L.obj).δ (1 : Fin 2) eL
  let v₁ := ((ihom K).obj L.obj).δ (0 : Fin 2) eL
  let f : KQ ⟶ L := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj L.obj)).symm v₀))
  let g : KQ ⟶ L := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj L.obj)).symm v₁))
  have hf : SSet.unitHomEquiv ((ihom KQ.obj).obj L.obj) (MonoidalClosed.curry' f.hom) = v₀ := by
    change SSet.unitHomEquiv ((ihom K).obj L.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj L.obj)).symm v₀))) = v₀
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hg : SSet.unitHomEquiv ((ihom KQ.obj).obj L.obj) (MonoidalClosed.curry' g.hom) = v₁ := by
    change SSet.unitHomEquiv ((ihom K).obj L.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj L.obj)).symm v₁))) = v₁
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge (SSet.unitHomEquiv ((ihom KQ.obj).obj L.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom KQ.obj).obj L.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.mk eL hf.symm hg.symm
  have hEvalEq : ∀ k : K _⦋0⦌,
      (e'.map (internalHomEvaluationAtVertex K L.obj k)).edge =
        ell.hom.app (op ⦋1⦌) ((internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌) e) := by
    intro k
    have hnat : (ihom K).map ell.hom ≫ internalHomEvaluationAtVertex K L.obj k =
        internalHomEvaluationAtVertex K A.obj k ≫ ell.hom := by
      unfold internalHomEvaluationAtVertex
      rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
        ← Category.assoc ((𝟙_ SSet.{u}) ◁ _)]
      have hmid : (𝟙_ SSet.{u}) ◁ (ihom K).map ell.hom ≫
          ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj L.obj)) =
          ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj A.obj)) ≫
          (K ◁ (ihom K).map ell.hom) := by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
      have hev : K ◁ (ihom K).map ell.hom ≫ (ihom.ev K).app L.obj =
          (ihom.ev K).app A.obj ≫ ell.hom := (ihom.ev K).naturality ell.hom
      rw [hmid, Category.assoc, Category.assoc, hev, Category.assoc]
    exact congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) hnat) e
  constructor
  · intro he k
    have he' : EdgeIsEquivalence e' := edgeIsEquivalence_of_edge_eq_ivh he rfl
    have hk := (internalHomEdge_isEquivalence_iff_pointwise e').1 he' k
    have hk' : EdgeIsEquivalence (e'.map (internalHomEvaluationAtVertex K L.obj k)) := by
      refine edgeIsEquivalence_of_edge_eq_ivh hk ?_
      have hcast : ∀ {x₀ x₁ y₀ y₁ : L.obj _⦋0⦌} (h₀ : x₀ = y₀) (h₁ : x₁ = y₁)
          (ed : SSet.Edge y₀ y₁), (SSet.Edge.castEndpoints h₀ h₁ ed).edge = ed.edge := by
        intro _ _ _ _ h₀ h₁ _; subst h₀ h₁; rfl
      exact (hcast _ _ _).symm
    exact edgeIsEquivalence_of_edge_eq_ivh hk' (hEvalEq k).symm
  · intro hk
    have he' : EdgeIsEquivalence e' := (internalHomEdge_isEquivalence_iff_pointwise e').2 (fun k ↦ by
      refine edgeIsEquivalence_of_edge_eq_ivh (hk k) ?_
      have hcast : ∀ {x₀ x₁ y₀ y₁ : L.obj _⦋0⦌} (h₀ : x₀ = y₀) (h₁ : x₁ = y₁)
          (ed : SSet.Edge y₀ y₁), (SSet.Edge.castEndpoints h₀ h₁ ed).edge = ed.edge := by
        intro _ _ _ _ h₀ h₁ _; subst h₀ h₁; rfl
      exact (hcast _ _ _).trans (hEvalEq k))
    exact edgeIsEquivalence_of_edge_eq_ivh he' rfl

/-- The endpoint evaluation map `(ev₀, ev₁) : Fun(Δ[1], A) ⟶ A ⊗ A` is a `QCatIsofibration`
for every quasicategory `A`. -/
theorem arrowEndpoints_qcatIsofibration (A : SSet.QCat.{u}) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift (internalHomEdgeEval₀ A.obj) (internalHomEdgeEval₁ A.obj)) := by
  let : SSet.Quasicategory A.obj := A.property
  let bd1 : SSet.Subcomplex (Δ[1] : SSet.{u}) :=
    { obj := fun U ↦ { s : (Δ[1] : SSet.{u}).obj U |
        (∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv s).toOrderHom j = 0) ∨
        (∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv s).toOrderHom j = 1) }
      map := fun f s hs ↦ by
        rcases hs with h0 | h1
        · exact Or.inl (fun j ↦ h0 _)
        · exact Or.inr (fun j ↦ h1 _) }
  let v0 : (bd1 : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex1Vertex0, Or.inl (fun j ↦ by fin_cases j; rfl)⟩
  let v1 : (bd1 : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex1Vertex1, Or.inr (fun j ↦ by fin_cases j; rfl)⟩
  let toProd : ((ihom (bd1 : SSet.{u})).obj A.obj) ⟶ A.obj ⊗ A.obj :=
    CartesianMonoidalCategory.lift
      (internalHomEvaluationAtVertex (bd1 : SSet.{u}) A.obj v0)
      (internalHomEvaluationAtVertex (bd1 : SSet.{u}) A.obj v1)
  let fromProdRaw : (bd1 : SSet.{u}) ⊗ (A.obj ⊗ A.obj) ⟶ A.obj :=
    { app := fun U ↦ TypeCat.ofHom fun (p : ((bd1 : SSet.{u}) ⊗ (A.obj ⊗ A.obj)).obj U) ↦
        if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, ⟨a, b⟩⟩
        rcases hs with h0 | h1
        · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 := h0 0
          have hb : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 = 0 :=
            h0 (f.unop.toOrderHom 0)
          change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 = 0
            then A.obj.map f a else A.obj.map f b) = _
          simp [ha, hb]
        · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 ≠ 0 := by rw [h1 0]; intro h; cases h
          have hb : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 ≠ 0 := by
            change (SSet.stdSimplex.objEquiv s).toOrderHom (f.unop.toOrderHom 0) ≠ 0
            rw [h1 (f.unop.toOrderHom 0)]; intro h; cases h
          change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 = 0
            then A.obj.map f a else A.obj.map f b) = _
          simp [ha, hb] }
  let eBd : ((ihom (bd1 : SSet.{u})).obj A.obj) ≅ A.obj ⊗ A.obj :=
    { hom := toProd
      inv := MonoidalClosed.curry fromProdRaw
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_id_eq_ev]
        change ((bd1 : SSet.{u}) ◁ toProd) ≫ fromProdRaw =
          (ihom.ev (bd1 : SSet.{u})).app A.obj
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, f⟩
        rcases hs with h0 | h1
        · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 := h0 0
          have hs_eq : (⟨s, Or.inl h0⟩ : (bd1 : SSet.{u}).obj U) =
              (bd1 : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v0 := by
            apply Subtype.ext; apply SSet.stdSimplex.ext; intro j; exact h0 j
          change (if (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 then
              (internalHomEvaluationAtVertex _ A.obj v0).app U f
            else (internalHomEvaluationAtVertex _ A.obj v1).app U f) = _
          simp only [ha, ↓reduceIte]; rw [hs_eq]; rfl
        · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 ≠ 0 := by rw [h1 0]; intro h; cases h
          have hs_eq : (⟨s, Or.inr h1⟩ : (bd1 : SSet.{u}).obj U) =
              (bd1 : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v1 := by
            apply Subtype.ext; apply SSet.stdSimplex.ext; intro j; exact h1 j
          change (if (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 then
              (internalHomEvaluationAtVertex _ A.obj v0).app U f
            else (internalHomEvaluationAtVertex _ A.obj v1).app U f) = _
          simp only [ha, ↓reduceIte]; rw [hs_eq]; rfl
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
          have hev : MonoidalClosed.curry fromProdRaw ≫
              internalHomEvaluationAtVertex _ A.obj v0 =
              (λ_ (A.obj ⊗ A.obj)).inv ≫
                ((bd1 : SSet.{u}).unitHomEquiv.symm v0 ▷ (A.obj ⊗ A.obj)) ≫ fromProdRaw := by
            unfold internalHomEvaluationAtVertex
            rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
              MonoidalCategory.tensorHom_id]
            have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
                ((bd1 : SSet.{u}).unitHomEquiv.symm v0 ▷ _) =
              ((bd1 : SSet.{u}).unitHomEquiv.symm v0 ▷ (A.obj ⊗ A.obj)) ≫
                ((bd1 : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
              simp only [MonoidalCategory.whisker_exchange]
            rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
              ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
          change ((MonoidalClosed.curry fromProdRaw ≫
            internalHomEvaluationAtVertex _ A.obj v0).app U (a, b)) = a
          rw [hev]
          have h0 : (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v0).app U
              PUnit.unit).1).toOrderHom 0 = 0 := rfl
          change (if (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v0).app U
              PUnit.unit).1).toOrderHom 0 = 0 then a else b) = a
          simp only [h0, ↓reduceIte]
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
          have hev : MonoidalClosed.curry fromProdRaw ≫
              internalHomEvaluationAtVertex _ A.obj v1 =
              (λ_ (A.obj ⊗ A.obj)).inv ≫
                ((bd1 : SSet.{u}).unitHomEquiv.symm v1 ▷ (A.obj ⊗ A.obj)) ≫ fromProdRaw := by
            unfold internalHomEvaluationAtVertex
            rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
              MonoidalCategory.tensorHom_id]
            have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
                ((bd1 : SSet.{u}).unitHomEquiv.symm v1 ▷ _) =
              ((bd1 : SSet.{u}).unitHomEquiv.symm v1 ▷ (A.obj ⊗ A.obj)) ≫
                ((bd1 : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
              simp only [MonoidalCategory.whisker_exchange]
            rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
              ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
          change ((MonoidalClosed.curry fromProdRaw ≫
            internalHomEvaluationAtVertex _ A.obj v1).app U (a, b)) = b
          rw [hev]
          have h1 : (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v1).app U
              PUnit.unit).1).toOrderHom 0 ≠ 0 := by
            intro h; cases h
          change (if (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v1).app U
              PUnit.unit).1).toOrderHom 0 = 0 then a else b) = b
          simp only [h1, ↓reduceIte] }
  have hfac : CartesianMonoidalCategory.lift (internalHomEdgeEval₀ A.obj) (internalHomEdgeEval₁ A.obj) =
      (functorQCatRestriction bd1.ι A).hom ≫ eBd.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
      have hpre : ((bd1 : SSet.{u}) ◁ (MonoidalClosed.pre bd1.ι).app A.obj) ≫
          (ihom.ev (bd1 : SSet.{u})).app A.obj =
          (bd1.ι ▷ ((ihom (Δ[1] : SSet.{u})).obj A.obj)) ≫
          (ihom.ev (Δ[1] : SSet.{u})).app A.obj := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
      have hpt := congrFun (congrArg (fun m ↦ m.app U) hpre)
        (((bd1 : SSet.{u}).unitHomEquiv.symm v0).app U PUnit.unit, f)
      exact hpt.symm
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, CartesianMonoidalCategory.lift_snd]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
      have hpre : ((bd1 : SSet.{u}) ◁ (MonoidalClosed.pre bd1.ι).app A.obj) ≫
          (ihom.ev (bd1 : SSet.{u})).app A.obj =
          (bd1.ι ▷ ((ihom (Δ[1] : SSet.{u})).obj A.obj)) ≫
          (ihom.ev (Δ[1] : SSet.{u})).app A.obj := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
      have hpt := congrFun (congrArg (fun m ↦ m.app U) hpre)
        (((bd1 : SSet.{u}).unitHomEquiv.symm v1).app U PUnit.unit, f)
      exact hpt.symm
  rw [hfac]
  exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction bd1.ι A)
    (qcatIsofibration_of_iso eBd)

private lemma edge_homotopicR_of_edgeHomotopyClass_eq_ivh
    (Q : SSet.QCat.{u}) {x y : Q.obj _⦋0⦌} (e₁ e₂ : SSet.Edge x y)
    (h : edgeHomotopyClass e₁ = edgeHomotopyClass e₂) :
    Nonempty (SSet.Truncated.Edge.HomotopyR e₁.toTruncated e₂.toTruncated) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  have h2 := congrArg (Truncated.homotopyCategoryToHomotopyCategory₂
    ((SSet.truncation 2).obj Q.obj)).map h
  rw [edgeHomotopyClass, edgeHomotopyClass,
    Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk,
    Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk] at h2
  exact (SSet.Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR).mp h2

private lemma delta_yonedaEquiv_ivh {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : Δ[n + 1] ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))).symm

private lemma exists_edge_of_hoHom {Q : SSet.QCat.{u}} {x y : Q.obj _⦋0⦌}
    (φ : homotopyObject x ⟶ homotopyObject y) :
    ∃ e : SSet.Edge x y, edgeHomotopyClass e = φ := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨e, he⟩ := homotopyCategory_homMk_surjective_of_quasicategory φ
  refine ⟨SSet.Edge.mk e.edge e.src_eq e.tgt_eq, ?_⟩
  exact he

private lemma equivalenceIntervalInclusion_edgeIsEquivalence_ivh :
    EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})) := by
  let eIso : EquivalenceInterval.zero.{u} ≅ EquivalenceInterval.one.{u} :=
    { hom := PUnit.unit, inv := PUnit.unit, hom_inv_id := rfl, inv_hom_id := rfl }
  have : IsIso eIso.hom := ⟨⟨eIso.inv, eIso.hom_inv_id, eIso.inv_hom_id⟩⟩
  exact edgeIsEquivalence_of_edge_eq_ivh (edgeIsEquivalence_nerve_of_isIso eIso.hom) rfl

private lemma edgeHomotopyClass_eq_of_edge_eq_ivh {Q : SSet.QCat.{u}}
    {a₁ b₁ a₂ b₂ : Q.obj _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (e₁ : SSet.Edge a₁ b₁) (e₂ : SSet.Edge a₂ b₂) (he : e₁.edge = e₂.edge) :
    edgeHomotopyClass e₁ =
      eqToHom (congrArg homotopyObject ha) ≫ edgeHomotopyClass e₂ ≫
        eqToHom (congrArg homotopyObject hb.symm) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  subst ha hb
  simp [SSet.Edge.ext he]

private lemma castEndpoints_edge_ivh {X : SSet.{u}} {a₁ b₁ a₂ b₂ : X _⦋0⦌}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (ed : SSet.Edge a₂ b₂) :
    (SSet.Edge.castEndpoints ha hb ed).edge = ed.edge := by
  subst ha hb; rfl

private lemma lift_equiv_along_qcatIsofibration {E B : SSet.QCat.{u}} (p : E.obj ⟶ B.obj)
    (hp : QCatIsofibration p) (x₀ : E.obj _⦋0⦌) {b₁ : B.obj _⦋0⦌}
    (eB : SSet.Edge (p.app (op ⦋0⦌) x₀) b₁) (heB : EdgeIsEquivalence eB) :
    ∃ (x₁ : E.obj _⦋0⦌) (γ : SSet.Edge x₀ x₁),
      EdgeIsEquivalence γ ∧ p.app (op ⦋1⦌) γ.edge = eB.edge := by
  have _ : SSet.Quasicategory E.obj := E.property
  have _ : SSet.Quasicategory B.obj := B.property
  obtain ⟨J_B, hJ_edge, hJ_0, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence eB heB
  have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p := hp.liftEquivInterval
  have hsq : CommSq (SSet.yonedaEquiv.symm x₀) equivalenceIntervalZeroInclusion.{u} p J_B := by
    constructor
    rw [hJ_0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let J_E : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E.obj := hsq.lift
  let eRaw : E.obj _⦋1⦌ := SSet.yonedaEquiv (equivalenceIntervalInclusion.{u} ≫ J_E)
  have hsrc : E.obj.δ (1 : Fin 2) eRaw = x₀ := by
    rw [show E.obj.δ (1 : Fin 2) eRaw =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u} ≫ J_E) from
      delta_yonedaEquiv_ivh (1 : Fin 2) (equivalenceIntervalInclusion.{u} ≫ J_E), ← Category.assoc]
    have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u} =
        equivalenceIntervalZeroInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      apply CategoryTheory.ComposableArrows.ext₀
      rfl
    rw [h0, hsq.fac_left, Equiv.apply_symm_apply]
  let γ : SSet.Edge x₀ (E.obj.δ (0 : Fin 2) eRaw) := SSet.Edge.mk eRaw hsrc rfl
  refine ⟨E.obj.δ (0 : Fin 2) eRaw, γ, ?_, ?_⟩
  · exact edgeIsEquivalence_of_edge_eq_ivh
      (equivalenceIntervalInclusion_edgeIsEquivalence_ivh.{u}.map J_E) (by
      change SSet.yonedaEquiv (equivalenceIntervalInclusion.{u} ≫ J_E) =
        J_E.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
      rw [SSet.yonedaEquiv_comp])
  · change p.app (op ⦋1⦌) (SSet.yonedaEquiv (equivalenceIntervalInclusion.{u} ≫ J_E)) = eB.edge
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hsq.fac_right, hJ_edge, Equiv.apply_symm_apply]

private lemma arrowMk_edgeHomotopyClass_eq_ivh {Q : SSet.QCat.{u}}
    {a b c d : Q.obj _⦋0⦌} (e₁ : SSet.Edge a b) (e₂ : SSet.Edge c d)
    (he : e₁.edge = e₂.edge) :
    Arrow.mk (edgeHomotopyClass e₁) = Arrow.mk (edgeHomotopyClass e₂) := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, he]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, he]
  subst ha; subst hb
  rw [SSet.Edge.ext he]

private lemma edgeHomotopyClass_map_eq_ivh {X Y : SSet.{u}}
    [SSet.Quasicategory X] [SSet.Quasicategory Y] (f : X ⟶ Y)
    {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    (SSet.hoFunctor.map f).toFunctor.map (edgeHomotopyClass e) = edgeHomotopyClass (e.map f) := by
  rfl

set_option maxHeartbeats 800000 in
/-- **General lifting of arrow-iso surjectivity to `Fun(Δ[1], A)`**:
if every `W₂`-marked edge in `A` is arrow-isomorphic in `ho(A)` to a `W₁`-marked edge, then
every `(pointwiseEdgeMarking Δ[1] W₂)`-marked edge in `Fun(Δ[1], A)` is arrow-isomorphic in
`ho(Fun(Δ[1], A))` to a `(pointwiseEdgeMarking Δ[1] W₁)`-marked edge. -/
theorem pointwiseArrow_exists_marked_arrowIso_of_arrowIso_surj
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e')))) :
    let ArrA := functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)
    ∀ e : ArrA.obj _⦋1⦌, (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂).marked e →
      ∃ e' : ArrA.obj _⦋1⦌, (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁).marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))) := by
  have _ : SSet.Quasicategory A.obj := A.property
  let ArrA : SSet.QCat.{u} :=
    functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)
  have _ : SSet.Quasicategory ArrA.obj := ArrA.property
  let AA : SSet.QCat.{u} := ⟨A.obj ⊗ A.obj, inferInstance⟩
  have _ : SSet.Quasicategory AA.obj := AA.property
  let p : ArrA.obj ⟶ AA.obj :=
    CartesianMonoidalCategory.lift (internalHomEdgeEval₀ A.obj) (internalHomEdgeEval₁ A.obj)
  have hp : QCatIsofibration p := arrowEndpoints_qcatIsofibration A
  have : SSet.InnerFibration p := hp.innerFibration
  dsimp only
  intro e he
  let u : A.obj _⦋1⦌ := (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) e
  let v : A.obj _⦋1⦌ := (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) e
  have hu : W₂.marked u := he stdSimplex1Vertex0
  have hv : W₂.marked v := he stdSimplex1Vertex1
  obtain ⟨u', hu', ⟨φu⟩⟩ := hSurj u hu
  obtain ⟨v', hv', ⟨φv⟩⟩ := hSurj v hv
  have hα0_src : (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (1 : Fin 2) e) =
      A.obj.δ (1 : Fin 2) u :=
    ConcreteCategory.congr_hom ((internalHomEdgeEval₀ A.obj).naturality (SimplexCategory.δ 1).op) e
  have hα1_src : (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (0 : Fin 2) e) =
      A.obj.δ (0 : Fin 2) u :=
    ConcreteCategory.congr_hom ((internalHomEdgeEval₀ A.obj).naturality (SimplexCategory.δ 0).op) e
  have hβ0_src : (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (1 : Fin 2) e) =
      A.obj.δ (1 : Fin 2) v :=
    ConcreteCategory.congr_hom ((internalHomEdgeEval₁ A.obj).naturality (SimplexCategory.δ 1).op) e
  have hβ1_src : (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (0 : Fin 2) e) =
      A.obj.δ (0 : Fin 2) v :=
    ConcreteCategory.congr_hom ((internalHomEdgeEval₁ A.obj).naturality (SimplexCategory.δ 0).op) e
  let α₀ : homotopyObject (A.obj.δ (1 : Fin 2) u) ≅ homotopyObject (A.obj.δ (1 : Fin 2) u') :=
    Arrow.leftFunc.mapIso φu
  let α₁ : homotopyObject (A.obj.δ (0 : Fin 2) u) ≅ homotopyObject (A.obj.δ (0 : Fin 2) u') :=
    Arrow.rightFunc.mapIso φu
  let β₀ : homotopyObject (A.obj.δ (1 : Fin 2) v) ≅ homotopyObject (A.obj.δ (1 : Fin 2) v') :=
    Arrow.leftFunc.mapIso φv
  let β₁ : homotopyObject (A.obj.δ (0 : Fin 2) v) ≅ homotopyObject (A.obj.δ (0 : Fin 2) v') :=
    Arrow.rightFunc.mapIso φv
  obtain ⟨ea0, hea0⟩ := exists_edge_of_hoHom (Q := A) α₀.hom
  obtain ⟨ea1, hea1⟩ := exists_edge_of_hoHom (Q := A) α₁.hom
  obtain ⟨eb0, heb0⟩ := exists_edge_of_hoHom (Q := A) β₀.hom
  obtain ⟨eb1, heb1⟩ := exists_edge_of_hoHom (Q := A) β₁.hom
  have hea0_eq : EdgeIsEquivalence ea0 := by
    change IsIso (edgeHomotopyClass ea0); rw [hea0]; infer_instance
  have hea1_eq : EdgeIsEquivalence ea1 := by
    change IsIso (edgeHomotopyClass ea1); rw [hea1]; infer_instance
  have heb0_eq : EdgeIsEquivalence eb0 := by
    change IsIso (edgeHomotopyClass eb0); rw [heb0]; infer_instance
  have heb1_eq : EdgeIsEquivalence eb1 := by
    change IsIso (edgeHomotopyClass eb1); rw [heb1]; infer_instance
  let pair0 : SSet.Edge (p.app (op ⦋0⦌) (ArrA.obj.δ (1 : Fin 2) e))
      (A.obj.δ (1 : Fin 2) u', A.obj.δ (1 : Fin 2) v') :=
    SSet.Edge.mk (ea0.edge, eb0.edge)
      (Prod.ext (ea0.src_eq.trans hα0_src.symm) (eb0.src_eq.trans hβ0_src.symm))
      (Prod.ext ea0.tgt_eq eb0.tgt_eq)
  let pair1 : SSet.Edge (p.app (op ⦋0⦌) (ArrA.obj.δ (0 : Fin 2) e))
      (A.obj.δ (0 : Fin 2) u', A.obj.δ (0 : Fin 2) v') :=
    SSet.Edge.mk (ea1.edge, eb1.edge)
      (Prod.ext (ea1.src_eq.trans hα1_src.symm) (eb1.src_eq.trans hβ1_src.symm))
      (Prod.ext ea1.tgt_eq eb1.tgt_eq)
  have hpair0_eq : EdgeIsEquivalence pair0 := by
    obtain ⟨J0, hJ0e, _, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence ea0 hea0_eq
    obtain ⟨K0, hK0e, _, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence eb0 heb0_eq
    let JK := CartesianMonoidalCategory.lift J0 K0
    refine edgeIsEquivalence_of_edge_eq_ivh
      (equivalenceIntervalInclusion_edgeIsEquivalence_ivh.{u}.map JK) ?_
    change (ea0.edge, eb0.edge) = JK.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
    refine Prod.ext ?_ ?_
    · have h1 := ConcreteCategory.congr_hom
        (congrArg (fun m ↦ m.app (op ⦋1⦌)) (CartesianMonoidalCategory.lift_fst J0 K0))
        (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
      change (JK.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})).1 =
        J0.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u}) at h1
      rw [h1, ← SSet.yonedaEquiv_comp, hJ0e, Equiv.apply_symm_apply]
    · have h2 := ConcreteCategory.congr_hom
        (congrArg (fun m ↦ m.app (op ⦋1⦌)) (CartesianMonoidalCategory.lift_snd J0 K0))
        (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
      change (JK.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})).2 =
        K0.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u}) at h2
      rw [h2, ← SSet.yonedaEquiv_comp, hK0e, Equiv.apply_symm_apply]
  have hpair1_eq : EdgeIsEquivalence pair1 := by
    obtain ⟨J1, hJ1e, _, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence ea1 hea1_eq
    obtain ⟨K1, hK1e, _, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence eb1 heb1_eq
    let JK := CartesianMonoidalCategory.lift J1 K1
    refine edgeIsEquivalence_of_edge_eq_ivh
      (equivalenceIntervalInclusion_edgeIsEquivalence_ivh.{u}.map JK) ?_
    change (ea1.edge, eb1.edge) = JK.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
    refine Prod.ext ?_ ?_
    · have h1 := ConcreteCategory.congr_hom
        (congrArg (fun m ↦ m.app (op ⦋1⦌)) (CartesianMonoidalCategory.lift_fst J1 K1))
        (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
      change (JK.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})).1 =
        J1.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u}) at h1
      rw [h1, ← SSet.yonedaEquiv_comp, hJ1e, Equiv.apply_symm_apply]
    · have h2 := ConcreteCategory.congr_hom
        (congrArg (fun m ↦ m.app (op ⦋1⦌)) (CartesianMonoidalCategory.lift_snd J1 K1))
        (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
      change (JK.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})).2 =
        K1.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u}) at h2
      rw [h2, ← SSet.yonedaEquiv_comp, hK1e, Equiv.apply_symm_apply]
  obtain ⟨x₀', γ₀, hγ₀_eq, hγ₀_p⟩ := lift_equiv_along_qcatIsofibration p hp
    (ArrA.obj.δ (1 : Fin 2) e) pair0 hpair0_eq
  obtain ⟨x₁', γ₁, hγ₁_eq, hγ₁_p⟩ := lift_equiv_along_qcatIsofibration p hp
    (ArrA.obj.δ (0 : Fin 2) e) pair1 hpair1_eq
  have : IsIso (edgeHomotopyClass γ₀) := hγ₀_eq
  have : IsIso (edgeHomotopyClass γ₁) := hγ₁_eq
  obtain ⟨e', he'⟩ := exists_edge_of_hoHom (Q := ArrA)
    (inv (edgeHomotopyClass γ₀) ≫ edgeHomotopyClass (SSet.Edge.mk' e) ≫ edgeHomotopyClass γ₁)
  have hArrIso_e_e' : Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
      Arrow.mk (edgeHomotopyClass e') :=
    Arrow.isoMk (asIso (edgeHomotopyClass γ₀)) (asIso (edgeHomotopyClass γ₁)) (by
      simp [he'])
  -- Compute the endpoints of `e'` in `A`
  have hx₀'_0 : (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) x₀' = A.obj.δ (1 : Fin 2) u' := by
    have h0 := congrArg Prod.fst (congrArg (AA.obj.δ (0 : Fin 2)) hγ₀_p)
    have hnat := ConcreteCategory.congr_hom ((internalHomEdgeEval₀ A.obj).naturality (SimplexCategory.δ 0).op) γ₀.edge
    change (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (0 : Fin 2) γ₀.edge) = _ at hnat
    rw [γ₀.tgt_eq] at hnat
    exact hnat.trans (h0.trans ea0.tgt_eq)
  have hx₁'_0 : (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) x₁' = A.obj.δ (0 : Fin 2) u' := by
    have h0 := congrArg Prod.fst (congrArg (AA.obj.δ (0 : Fin 2)) hγ₁_p)
    have hnat := ConcreteCategory.congr_hom ((internalHomEdgeEval₀ A.obj).naturality (SimplexCategory.δ 0).op) γ₁.edge
    change (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (0 : Fin 2) γ₁.edge) = _ at hnat
    rw [γ₁.tgt_eq] at hnat
    exact hnat.trans (h0.trans ea1.tgt_eq)
  have hx₀'_1 : (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) x₀' = A.obj.δ (1 : Fin 2) v' := by
    have h0 := congrArg Prod.snd (congrArg (AA.obj.δ (0 : Fin 2)) hγ₀_p)
    have hnat := ConcreteCategory.congr_hom ((internalHomEdgeEval₁ A.obj).naturality (SimplexCategory.δ 0).op) γ₀.edge
    change (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (0 : Fin 2) γ₀.edge) = _ at hnat
    rw [γ₀.tgt_eq] at hnat
    exact hnat.trans (h0.trans eb0.tgt_eq)
  have hx₁'_1 : (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) x₁' = A.obj.δ (0 : Fin 2) v' := by
    have h0 := congrArg Prod.snd (congrArg (AA.obj.δ (0 : Fin 2)) hγ₁_p)
    have hnat := ConcreteCategory.congr_hom ((internalHomEdgeEval₁ A.obj).naturality (SimplexCategory.δ 0).op) γ₁.edge
    change (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) (ArrA.obj.δ (0 : Fin 2) γ₁.edge) = _ at hnat
    rw [γ₁.tgt_eq] at hnat
    exact hnat.trans (h0.trans eb1.tgt_eq)
  -- Show `eval₀(e')` is homotopic to `u'` and `eval₁(e')` is homotopic to `v'`
  have hHo0 : edgeHomotopyClass (SSet.Edge.castEndpoints hx₀'_0.symm hx₁'_0.symm
      (e'.map (internalHomEdgeEval₀ A.obj))) = edgeHomotopyClass (SSet.Edge.mk' u') := by
    have hsq0 : (SSet.hoFunctor.map (internalHomEdgeEval₀ A.obj)).toFunctor.map
          (edgeHomotopyClass γ₀ ≫ edgeHomotopyClass e') =
        (SSet.hoFunctor.map (internalHomEdgeEval₀ A.obj)).toFunctor.map
          (edgeHomotopyClass (SSet.Edge.mk' e) ≫ edgeHomotopyClass γ₁) := by
      rw [he', IsIso.hom_inv_id_assoc]
    simp only [Functor.map_comp, edgeHomotopyClass_map_eq_ivh] at hsq0
    have heqγ0 : (γ₀.map (internalHomEdgeEval₀ A.obj)).edge = ea0.edge := congrArg Prod.fst hγ₀_p
    have heqγ1 : (γ₁.map (internalHomEdgeEval₀ A.obj)).edge = ea1.edge := congrArg Prod.fst hγ₁_p
    have hγ0_hom : edgeHomotopyClass (γ₀.map (internalHomEdgeEval₀ A.obj)) =
        eqToHom (congrArg homotopyObject hα0_src) ≫ α₀.hom ≫
          eqToHom (congrArg homotopyObject hx₀'_0.symm) :=
      hea0 ▸ edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hα0_src hx₀'_0 _ ea0 heqγ0
    have hγ1_hom : edgeHomotopyClass (γ₁.map (internalHomEdgeEval₀ A.obj)) =
        eqToHom (congrArg homotopyObject hα1_src) ≫ α₁.hom ≫
          eqToHom (congrArg homotopyObject hx₁'_0.symm) :=
      hea1 ▸ edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hα1_src hx₁'_0 _ ea1 heqγ1
    have he_hom : edgeHomotopyClass ((SSet.Edge.mk' e).map (internalHomEdgeEval₀ A.obj)) =
        eqToHom (congrArg homotopyObject hα0_src) ≫ edgeHomotopyClass (SSet.Edge.mk' u) ≫
          eqToHom (congrArg homotopyObject hα1_src.symm) :=
      edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hα0_src hα1_src _ (SSet.Edge.mk' u) rfl
    rw [hγ0_hom, hγ1_hom, he_hom] at hsq0
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hsq0
    have hφu_comm : edgeHomotopyClass (SSet.Edge.mk' u) ≫ α₁.hom =
        α₀.hom ≫ edgeHomotopyClass (SSet.Edge.mk' u') := φu.hom.w.symm
    rw [← Category.assoc (edgeHomotopyClass (SSet.Edge.mk' u)), hφu_comm, Category.assoc] at hsq0
    have hcancel := (cancel_epi (eqToHom (congrArg homotopyObject hα0_src))).1 hsq0
    have hcancel2 := (cancel_epi α₀.hom).1 hcancel
    rw [edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hx₀'_0.symm hx₁'_0.symm _
      (e'.map (internalHomEdgeEval₀ A.obj)) (castEndpoints_edge_ivh _ _ _)]
    have hcancel3 := congrArg (fun f ↦ f ≫ eqToHom (congrArg homotopyObject hx₁'_0)) hcancel2
    simpa [Category.assoc] using hcancel3
  have hHo1 : edgeHomotopyClass (SSet.Edge.castEndpoints hx₀'_1.symm hx₁'_1.symm
      (e'.map (internalHomEdgeEval₁ A.obj))) = edgeHomotopyClass (SSet.Edge.mk' v') := by
    have hsq1 : (SSet.hoFunctor.map (internalHomEdgeEval₁ A.obj)).toFunctor.map
          (edgeHomotopyClass γ₀ ≫ edgeHomotopyClass e') =
        (SSet.hoFunctor.map (internalHomEdgeEval₁ A.obj)).toFunctor.map
          (edgeHomotopyClass (SSet.Edge.mk' e) ≫ edgeHomotopyClass γ₁) := by
      rw [he', IsIso.hom_inv_id_assoc]
    simp only [Functor.map_comp, edgeHomotopyClass_map_eq_ivh] at hsq1
    have heqγ0 : (γ₀.map (internalHomEdgeEval₁ A.obj)).edge = eb0.edge := congrArg Prod.snd hγ₀_p
    have heqγ1 : (γ₁.map (internalHomEdgeEval₁ A.obj)).edge = eb1.edge := congrArg Prod.snd hγ₁_p
    have hγ0_hom : edgeHomotopyClass (γ₀.map (internalHomEdgeEval₁ A.obj)) =
        eqToHom (congrArg homotopyObject hβ0_src) ≫ β₀.hom ≫
          eqToHom (congrArg homotopyObject hx₀'_1.symm) :=
      heb0 ▸ edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hβ0_src hx₀'_1 _ eb0 heqγ0
    have hγ1_hom : edgeHomotopyClass (γ₁.map (internalHomEdgeEval₁ A.obj)) =
        eqToHom (congrArg homotopyObject hβ1_src) ≫ β₁.hom ≫
          eqToHom (congrArg homotopyObject hx₁'_1.symm) :=
      heb1 ▸ edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hβ1_src hx₁'_1 _ eb1 heqγ1
    have he_hom : edgeHomotopyClass ((SSet.Edge.mk' e).map (internalHomEdgeEval₁ A.obj)) =
        eqToHom (congrArg homotopyObject hβ0_src) ≫ edgeHomotopyClass (SSet.Edge.mk' v) ≫
          eqToHom (congrArg homotopyObject hβ1_src.symm) :=
      edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hβ0_src hβ1_src _ (SSet.Edge.mk' v) rfl
    rw [hγ0_hom, hγ1_hom, he_hom] at hsq1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hsq1
    have hφv_comm : edgeHomotopyClass (SSet.Edge.mk' v) ≫ β₁.hom =
        β₀.hom ≫ edgeHomotopyClass (SSet.Edge.mk' v') := φv.hom.w.symm
    rw [← Category.assoc (edgeHomotopyClass (SSet.Edge.mk' v)), hφv_comm, Category.assoc] at hsq1
    have hcancel := (cancel_epi (eqToHom (congrArg homotopyObject hβ0_src))).1 hsq1
    have hcancel2 := (cancel_epi β₀.hom).1 hcancel
    rw [edgeHomotopyClass_eq_of_edge_eq_ivh (Q := A) hx₀'_1.symm hx₁'_1.symm _
      (e'.map (internalHomEdgeEval₁ A.obj)) (castEndpoints_edge_ivh _ _ _)]
    have hcancel3 := congrArg (fun f ↦ f ≫ eqToHom (congrArg homotopyObject hx₁'_1)) hcancel2
    simpa [Category.assoc] using hcancel3
  -- Extract 2-simplices witnessing `eval₀(e') ≃ u'` and `eval₁(e') ≃ v'` and lift `Λ[2, 1]` along `p`
  obtain ⟨hR0⟩ := edge_homotopicR_of_edgeHomotopyClass_eq_ivh A _ _ hHo0
  obtain ⟨hR1⟩ := edge_homotopicR_of_edgeHomotopyClass_eq_ivh A _ _ hHo1
  let σAA : AA.obj _⦋2⦌ := (hR0.simplex, hR1.simplex)
  have hp_fst_app : ∀ (n : SimplexCategoryᵒᵖ) (s : ArrA.obj.obj n),
      (p.app n s).1 = (internalHomEdgeEval₀ A.obj).app n s := by
    intro n s
    exact ConcreteCategory.congr_hom (congrArg (fun m : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ A.obj ↦ m.app n)
      (CartesianMonoidalCategory.lift_fst (internalHomEdgeEval₀ A.obj) (internalHomEdgeEval₁ A.obj))) s
  have hp_snd_app : ∀ (n : SimplexCategoryᵒᵖ) (s : ArrA.obj.obj n),
      (p.app n s).2 = (internalHomEdgeEval₁ A.obj).app n s := by
    intro n s
    exact ConcreteCategory.congr_hom (congrArg (fun m : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ A.obj ↦ m.app n)
      (CartesianMonoidalCategory.lift_snd (internalHomEdgeEval₀ A.obj) (internalHomEdgeEval₁ A.obj))) s
  have hcompatHorn :
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (SSet.Edge.id x₀').edge =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e'.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← delta_yonedaEquiv_ivh (0 : Fin 2), ← delta_yonedaEquiv_ivh (1 : Fin 2),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (SSet.Edge.id x₀').tgt_eq.trans e'.src_eq.symm
  let hornArr : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⟶ ArrA.obj :=
    SSet.horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm (SSet.Edge.id x₀').edge)
      (SSet.yonedaEquiv.symm e'.edge) hcompatHorn
  have hsqHorn : CommSq hornArr (SSet.horn.{u} 2 (1 : Fin 3)).ι p (SSet.yonedaEquiv.symm σAA) := by
    constructor
    apply SSet.horn₂₁.isPushout.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, ← Category.assoc]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := by
        simp [SSet.horn₂₁.ι₀₁]
      rw [hι, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hR : SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σAA) =
          AA.obj.δ (2 : Fin 3) σAA := by
        rw [← delta_yonedaEquiv_ivh (2 : Fin 3) (SSet.yonedaEquiv.symm σAA),
          Equiv.apply_symm_apply]
      rw [hR]
      refine Prod.ext ?_ ?_
      · have h2 := hR0.d₂
        change A.obj.δ (2 : Fin 3) hR0.simplex = A.obj.σ (0 : Fin 1) (A.obj.δ (1 : Fin 2) u') at h2
        rw [hp_fst_app (op ⦋1⦌) (SSet.Edge.id x₀').edge]
        change _ = A.obj.δ (2 : Fin 3) hR0.simplex
        rw [h2, ← hx₀'_0]
        exact ConcreteCategory.congr_hom ((internalHomEdgeEval₀ A.obj).naturality (SimplexCategory.σ 0).op) x₀'
      · have h2 := hR1.d₂
        change A.obj.δ (2 : Fin 3) hR1.simplex = A.obj.σ (0 : Fin 1) (A.obj.δ (1 : Fin 2) v') at h2
        rw [hp_snd_app (op ⦋1⦌) (SSet.Edge.id x₀').edge]
        change _ = A.obj.δ (2 : Fin 3) hR1.simplex
        rw [h2, ← hx₀'_1]
        exact ConcreteCategory.congr_hom ((internalHomEdgeEval₁ A.obj).naturality (SimplexCategory.σ 0).op) x₀'
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, ← Category.assoc]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := by
        simp [SSet.horn₂₁.ι₁₂]
      rw [hι, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hR : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σAA) =
          AA.obj.δ (0 : Fin 3) σAA := by
        rw [← delta_yonedaEquiv_ivh (0 : Fin 3) (SSet.yonedaEquiv.symm σAA),
          Equiv.apply_symm_apply]
      rw [hR]
      refine Prod.ext ?_ ?_
      · exact (hp_fst_app (op ⦋1⦌) e'.edge).trans
          ((castEndpoints_edge_ivh _ _ _).symm.trans hR0.d₀.symm)
      · exact (hp_snd_app (op ⦋1⦌) e'.edge).trans
          ((castEndpoints_edge_ivh _ _ _).symm.trans hR1.d₀.symm)
  have : HasLiftingProperty (SSet.horn.{u} 2 (1 : Fin 3)).ι p :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let σArr : ArrA.obj _⦋2⦌ := SSet.yonedaEquiv hsqHorn.lift
  let e'' : ArrA.obj _⦋1⦌ := ArrA.obj.δ (1 : Fin 3) σArr
  have hσArr_d2 : ArrA.obj.δ (2 : Fin 3) σArr = (SSet.Edge.id x₀').edge := by
    have h1 : ArrA.obj.δ (2 : Fin 3) σArr =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ hsqHorn.lift) :=
      delta_yonedaEquiv_ivh (2 : Fin 3) hsqHorn.lift
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := by
      simp [SSet.horn₂₁.ι₀₁]
    rw [h1, ← hι, Category.assoc, hsqHorn.fac_left,
      SSet.horn₂₁.isPushout.inl_desc, Equiv.apply_symm_apply]
  have hσArr_d0 : ArrA.obj.δ (0 : Fin 3) σArr = e'.edge := by
    have h1 : ArrA.obj.δ (0 : Fin 3) σArr =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ hsqHorn.lift) :=
      delta_yonedaEquiv_ivh (0 : Fin 3) hsqHorn.lift
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := by
      simp [SSet.horn₂₁.ι₁₂]
    rw [h1, ← hι, Category.assoc, hsqHorn.fac_left,
      SSet.horn₂₁.isPushout.inr_desc, Equiv.apply_symm_apply]
  have hσArr_p : p.app (op ⦋2⦌) σArr = σAA := by
    change p.app (op ⦋2⦌) (SSet.yonedaEquiv hsqHorn.lift) = σAA
    rw [← SSet.yonedaEquiv_comp, hsqHorn.fac_right, Equiv.apply_symm_apply]
  have he''_0 : (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) e'' = u' := by
    have hnat := ConcreteCategory.congr_hom ((internalHomEdgeEval₀ A.obj).naturality (SimplexCategory.δ 1).op) σArr
    change (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) e'' = A.obj.δ (1 : Fin 3) ((internalHomEdgeEval₀ A.obj).app (op ⦋2⦌) σArr) at hnat
    rw [hnat, ← hp_fst_app (op ⦋2⦌) σArr, congrArg Prod.fst hσArr_p]
    exact hR0.d₁
  have he''_1 : (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) e'' = v' := by
    have hnat := ConcreteCategory.congr_hom ((internalHomEdgeEval₁ A.obj).naturality (SimplexCategory.δ 1).op) σArr
    change (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) e'' = A.obj.δ (1 : Fin 3) ((internalHomEdgeEval₁ A.obj).app (op ⦋2⦌) σArr) at hnat
    rw [hnat, ← hp_snd_app (op ⦋2⦌) σArr, congrArg Prod.snd hσArr_p]
    exact hR1.d₁
  have he''_marked : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁).marked e'' := by
    intro k
    have hk : k = stdSimplex1Vertex0 ∨ k = stdSimplex1Vertex1 := by
      match h : (k 0 : Fin 2) with
      | ⟨0, _⟩ => left; apply SSet.stdSimplex.ext; intro j; fin_cases j; exact h
      | ⟨1, _⟩ => right; apply SSet.stdSimplex.ext; intro j; fin_cases j; exact h
    rcases hk with rfl | rfl
    · change W₁.marked ((internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) e'')
      rw [he''_0]; exact hu'
    · change W₁.marked ((internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) e'')
      rw [he''_1]; exact hv'
  have he''_src : ArrA.obj.δ (1 : Fin 2) e'' = x₀' := by
    have h1 : ArrA.obj.δ (1 : Fin 2) (ArrA.obj.δ (1 : Fin 3) σArr) =
        ArrA.obj.δ (1 : Fin 2) (ArrA.obj.δ (2 : Fin 3) σArr) := by
      exact (ConcreteCategory.congr_hom
        (ArrA.obj.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (le_refl _)) σArr).symm
    rw [h1, hσArr_d2, (SSet.Edge.id x₀').src_eq]
  have he''_tgt : ArrA.obj.δ (0 : Fin 2) e'' = x₁' := by
    have h1 : ArrA.obj.δ (0 : Fin 2) (ArrA.obj.δ (1 : Fin 3) σArr) =
        ArrA.obj.δ (0 : Fin 2) (ArrA.obj.δ (0 : Fin 3) σArr) := by
      exact ConcreteCategory.congr_hom
        (ArrA.obj.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (le_refl _)) σArr
    rw [h1, hσArr_d0, e'.tgt_eq]
  let e''Edge : SSet.Edge x₀' x₁' := SSet.Edge.mk e'' he''_src he''_tgt
  have hComp : SSet.Edge.CompStruct (SSet.Edge.id x₀') e' e''Edge :=
    SSet.Edge.CompStruct.mk σArr hσArr_d2 hσArr_d0 rfl
  have hHoEq : edgeHomotopyClass e''Edge = edgeHomotopyClass e' := by
    have h1 : edgeHomotopyClass (SSet.Edge.id x₀') ≫ edgeHomotopyClass e' =
        edgeHomotopyClass e''Edge :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hComp.toTruncated
    have hid : edgeHomotopyClass (SSet.Edge.id x₀') = 𝟙 (homotopyObject x₀') :=
      SSet.Truncated.HomotopyCategory.homMk_id _
    rw [hid, Category.id_comp] at h1
    exact h1.symm
  have hArrEq : Arrow.mk (edgeHomotopyClass e') =
      Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'')) := by
    rw [← hHoEq]
    exact arrowMk_edgeHomotopyClass_eq_ivh e''Edge (SSet.Edge.mk' e'') rfl
  exact ⟨e'', he''_marked, ⟨hArrIso_e_e' ≪≫ eqToIso hArrEq⟩⟩

/-- **General arrow-level under-slice `hIncl` localization**:
if `W₁ ≤ W₂` on `A` satisfies `hSurj`, then for every vertex `x` of `Fun(Δ[1], A)`,
`underSliceLeftRoofInclOfLe` from `pointwiseEdgeMarking Δ[1] W₁` to `pointwiseEdgeMarking Δ[1] W₂`
is an `IsWLocalizationEquivalence`. -/
theorem arrow_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (x : (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).obj _⦋0⦌) :
    let ArrA := functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁) x)
      (underSliceLeftRoofMarking ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂) x)
      (underSliceLeftRoofInclOfLe ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁)
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂) (fun _ he k ↦ hLe _ (he k)) x)
      (underSliceLeftRoofInclOfLe_preservesMarking ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁)
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂) (fun _ he k ↦ hLe _ (he k)) x) :=
  underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A))
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁)
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂)
    (fun _ he k ↦ hLe _ (he k))
    (pointwiseArrow_exists_marked_arrowIso_of_arrowIso_surj A W₁ W₂ hSurj)
    x

/-- **General arrow-level over-slice `hIncl` localization** (exact dual). -/
theorem arrow_overSliceRightRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e)
    (hSurj : ∀ e : A.obj _⦋1⦌, W₂.marked e →
      ∃ e' : A.obj _⦋1⦌, W₁.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))))
    (x : (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).obj _⦋0⦌) :
    let ArrA := functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁) x)
      (overSliceRightRoofMarking ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂) x)
      (overSliceRightRoofInclOfLe ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁)
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂) (fun _ he k ↦ hLe _ (he k)) x)
      (overSliceRightRoofInclOfLe_preservesMarking ArrA (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁)
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂) (fun _ he k ↦ hLe _ (he k)) x) :=
  overSliceRightRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A))
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₁)
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W₂)
    (fun _ he k ↦ hLe _ (he k))
    (pointwiseArrow_exists_marked_arrowIso_of_arrowIso_surj A W₁ W₂ hSurj)
    x

end ArrowMarkingSaturationAndArrowIsoSurj

/-! ## Section 3: Unconditional Direct-DG Arrow Saturated Marking & `hIncl` Closure -/

section DirectDGArrowSaturatedMarkingAndInclClosure

/-- Abbreviation for `Fun(Δ[1], N_dg)` as a `QCat`. -/
noncomputable abbrev directDGArrowQCat : SSet.QCat.{1} :=
  functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)

/-- Abbreviation for `Fun(Δ[1], L_dg)` as a `QCat`. -/
noncomputable abbrev directDGLocalizedArrowQCat : SSet.QCat.{1} :=
  functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)

/-- Abbreviation for `ell₁ := functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`. -/
noncomputable abbrev directDGArrowPostcomp :
    directDGArrowQCat ⟶ directDGLocalizedArrowQCat :=
  functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap

private lemma stdSimplex1_quasicategory : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 1).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 1).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- **Unconditional**: `saturatedEdgeMarking directDGArrowPostcomp` equals the pointwise marking
of `saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap`. -/
theorem saturatedEdgeMarking_directDGArrowPostcomp_eq_pointwise :
    saturatedEdgeMarking directDGArrowPostcomp =
      pointwiseEdgeMarking (Δ[1] : SSet.{1})
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) :=
  haveI : SSet.Quasicategory (Δ[1] : SSet.{1}) := stdSimplex1_quasicategory
  saturatedEdgeMarking_functorQCatPostcomp_eq_pointwise (Δ[1] : SSet.{1})
    directDGCoherentNerveToLocalizedQCatMap

/-- **Unconditional**: `saturatedEdgeMarking directDGArrowPostcomp` contains all equivalences. -/
theorem directDGArrow_saturatedEdgeMarking_contains_equiv :
    ∀ e : directDGArrowQCat.obj _⦋1⦌,
      EdgeIsEquivalence (SSet.Edge.mk' e) →
        (saturatedEdgeMarking directDGArrowPostcomp).marked e :=
  saturatedEdgeMarking_contains_equiv directDGArrowPostcomp

/-- **Unconditional**: `saturatedEdgeMarking directDGArrowPostcomp` satisfies 2-of-3. -/
theorem directDGArrow_saturatedEdgeMarking_twoOfThree :
    EdgeMarkingHasTwoOfThree (saturatedEdgeMarking directDGArrowPostcomp) :=
  saturatedEdgeMarking_twoOfThree directDGArrowPostcomp

/-- **Unconditional**: `saturatedEdgeMarking directDGArrowPostcomp` is arrow-replete. -/
theorem directDGArrow_saturatedEdgeMarking_arrowReplete :
    letI : SSet.Quasicategory directDGArrowQCat.obj := directDGArrowQCat.property
    EdgeMarkingArrowReplete (saturatedEdgeMarking directDGArrowPostcomp) :=
  saturatedEdgeMarking_arrowReplete directDGArrowPostcomp

/-- **Unconditional**: `underSliceLeftRoofRightEval` at `saturatedEdgeMarking directDGArrowPostcomp`
is a `QCatIsofibration`. -/
theorem directDGArrow_saturated_underSliceLeftRoofRightEval_qcatIsofibration
    (x : directDGArrowQCat.obj _⦋0⦌) :
    QCatIsofibration (underSliceLeftRoofRightEval directDGArrowQCat
      (saturatedEdgeMarking directDGArrowPostcomp) x) :=
  underSliceLeftRoofRightEval_qcatIsofibration_of_replete directDGArrowQCat
    (saturatedEdgeMarking directDGArrowPostcomp)
    directDGArrow_saturatedEdgeMarking_arrowReplete x

/-- **Unconditional**: `overSliceRightRoofLeftEval` at `saturatedEdgeMarking directDGArrowPostcomp`
is a `QCatIsofibration`. -/
theorem directDGArrow_saturated_overSliceRightRoofLeftEval_qcatIsofibration
    (x : directDGArrowQCat.obj _⦋0⦌) :
    QCatIsofibration (overSliceRightRoofLeftEval directDGArrowQCat
      (saturatedEdgeMarking directDGArrowPostcomp) x) :=
  overSliceRightRoofLeftEval_qcatIsofibration_of_replete directDGArrowQCat
    (saturatedEdgeMarking directDGArrowPostcomp)
    directDGArrow_saturatedEdgeMarking_arrowReplete x

/-- **Unconditional**: `underSliceLeftRoofToRightPullback` at `saturatedEdgeMarking directDGArrowPostcomp`
reflects markings. -/
theorem directDGArrow_saturated_underSliceLeftRoofToRightPullback_reflectsMarking
    (x : directDGArrowQCat.obj _⦋0⦌)
    (e : (underSliceLeftRoof directDGArrowQCat
      (saturatedEdgeMarking directDGArrowPostcomp) x) _⦋1⦌) :
    (underSliceLeftRoofPullbackMarking directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp) x).marked
      ((underSliceLeftRoofToRightPullback directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp)
        (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x).app (op ⦋1⦌) e) ↔
      (underSliceLeftRoofMarking directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x).marked e :=
  underSliceLeftRoofToRightPullback_reflectsMarking_of_twoOfThree
    directDGArrowPostcomp (saturatedEdgeMarking directDGArrowPostcomp)
    directDGArrow_saturatedEdgeMarking_twoOfThree
    (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x e

/-- **Unconditional**: `overSliceRightRoofToLeftPullback` at `saturatedEdgeMarking directDGArrowPostcomp`
reflects markings. -/
theorem directDGArrow_saturated_overSliceRightRoofToLeftPullback_reflectsMarking
    (x : directDGArrowQCat.obj _⦋0⦌)
    (e : (overSliceRightRoof directDGArrowQCat
      (saturatedEdgeMarking directDGArrowPostcomp) x) _⦋1⦌) :
    (overSliceRightRoofPullbackMarking directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp) x).marked
      ((overSliceRightRoofToLeftPullback directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp)
        (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x).app (op ⦋1⦌) e) ↔
      (overSliceRightRoofMarking directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x).marked e :=
  overSliceRightRoofToLeftPullback_reflectsMarking_of_twoOfThree
    directDGArrowPostcomp (saturatedEdgeMarking directDGArrowPostcomp)
    directDGArrow_saturatedEdgeMarking_twoOfThree
    (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x e

/-- **Unconditional arrow-level arrow-iso surjectivity**: every edge in
`saturatedEdgeMarking directDGArrowPostcomp` is arrow-isomorphic in `ho(Fun(Δ[1], N_dg))` to a
`directDGArrowQCatEdgeMarking`-marked edge. -/
theorem directDGArrow_saturatedEdgeMarking_exists_marked_arrowIso
    (e : directDGArrowQCat.obj _⦋1⦌)
    (he : (saturatedEdgeMarking directDGArrowPostcomp).marked e) :
    ∃ e' : directDGArrowQCat.obj _⦋1⦌,
      directDGArrowQCatEdgeMarking.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))) := by
  rw [saturatedEdgeMarking_directDGArrowPostcomp_eq_pointwise] at he
  exact pointwiseArrow_exists_marked_arrowIso_of_arrowIso_surj
    directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    saturatedEdgeMarking_directDG_exists_marked_arrowIso e he

/-- **Unconditional arrow-level under-slice `hIncl` closure**:
the inclusion `underSliceLeftRoofInclOfLe` from `directDGArrowQCatEdgeMarking` to
`saturatedEdgeMarking directDGArrowPostcomp` is unconditionally an `IsWLocalizationEquivalence`. -/
theorem directDG_arrow_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence
    (x : directDGArrowQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking directDGArrowQCat directDGArrowQCatEdgeMarking x)
      (underSliceLeftRoofMarking directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x)
      (underSliceLeftRoofInclOfLe directDGArrowQCat directDGArrowQCatEdgeMarking
        (saturatedEdgeMarking directDGArrowPostcomp)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh
          (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
            directDGQCat_invertsMarkedEdges e he) rfl) x)
      (underSliceLeftRoofInclOfLe_preservesMarking directDGArrowQCat directDGArrowQCatEdgeMarking
        (saturatedEdgeMarking directDGArrowPostcomp)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh
          (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
            directDGQCat_invertsMarkedEdges e he) rfl) x) :=
  underSliceLeftRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    directDGArrowQCat directDGArrowQCatEdgeMarking
    (saturatedEdgeMarking directDGArrowPostcomp)
    (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh
      (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
        directDGQCat_invertsMarkedEdges e he) rfl)
    directDGArrow_saturatedEdgeMarking_exists_marked_arrowIso x

/-- **Unconditional arrow-level over-slice `hIncl` closure** (exact dual). -/
theorem directDG_arrow_overSliceRightRoofInclOfLe_isWLocalizationEquivalence
    (x : directDGArrowQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking directDGArrowQCat directDGArrowQCatEdgeMarking x)
      (overSliceRightRoofMarking directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x)
      (overSliceRightRoofInclOfLe directDGArrowQCat directDGArrowQCatEdgeMarking
        (saturatedEdgeMarking directDGArrowPostcomp)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh
          (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
            directDGQCat_invertsMarkedEdges e he) rfl) x)
      (overSliceRightRoofInclOfLe_preservesMarking directDGArrowQCat directDGArrowQCatEdgeMarking
        (saturatedEdgeMarking directDGArrowPostcomp)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh
          (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
            directDGQCat_invertsMarkedEdges e he) rfl) x) :=
  overSliceRightRoofInclOfLe_isWLocalizationEquivalence_of_arrowIso_surj
    directDGArrowQCat directDGArrowQCatEdgeMarking
    (saturatedEdgeMarking directDGArrowPostcomp)
    (fun e he ↦ edgeIsEquivalence_of_edge_eq_ivh
      (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
        directDGQCat_invertsMarkedEdges e he) rfl)
    directDGArrow_saturatedEdgeMarking_exists_marked_arrowIso x

end DirectDGArrowSaturatedMarkingAndInclClosure

/-! ## Section 4: Reduction of `iteratedStrictVert` & `SquareShape` Localization -/

section IteratedStrictVerticalReduction

/-- **General strict source-vertical localization with `hInner` discharged unconditionally**:
combines `mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice` with
`pStarProdProj_arrowDom_innerFibration` and `pStarProdProj_sourceBaseChange_innerFibration`. -/
theorem arrowVertexBaseChangeFirstMap_strictVerticalLocalization_of_fiberwise_underSlice
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hEll : InvertsMarkedEdges W ell.hom)
    (hRep : ∀ Q : SSet.QCat.{u},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{u})
      (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ 1 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hUnderSlice :
      have : SSet.Quasicategory A.obj := A.property
      have : SSet.Quasicategory L.obj := L.property
      ∀ (x : A.obj _⦋0⦌),
        have : SSet.Quasicategory (edgeSourceFiber A.obj x) :=
          quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj x)
        have : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
          quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
        MappingQuasicategoryLocalizationProperty
          (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj x) W)
          (ObjectProperty.homMk (edgeSourceFiberMap ell.hom x) :
            (⟨edgeSourceFiber A.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩)) :
    MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) W)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ell) := by
  have hEqMark : strictVerticalFiberEdgeMarking
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) W =
      verticalSourceEdgeMarking A.obj W :=
    vfStrictVerticalEdgeMarking_source_eq A.obj W
  rw [hEqMark]
  exact mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice
    W ell hEll
    (fun Q ↦ ⟨pStarProdProj_arrowDom_innerFibration A Q,
      pStarProdProj_sourceBaseChange_innerFibration ell Q⟩)
    hRep hcoCart hUnderSlice

/-- **Arrow-level fiberwise under-slice localization from `hArrowLoc` and saturated left-roof
comparison `hSat`** (with `hIncl` discharged unconditionally). -/
theorem directDG_arrow_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof
    (hArrowLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowQCatEdgeMarking directDGArrowPostcomp)
    (x : directDGArrowQCat.obj _⦋0⦌)
    (hSat :
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking directDGArrowQCat
          (saturatedEdgeMarking directDGArrowPostcomp) x)
        (underSliceLeftRoofPullbackMarking directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp) x)
        (underSliceLeftRoofToRightPullback directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)
        (underSliceLeftRoofToRightPullback_preservesMarking directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)) :
    have : SSet.Quasicategory directDGArrowQCat.obj := directDGArrowQCat.property
    have : SSet.Quasicategory directDGLocalizedArrowQCat.obj := directDGLocalizedArrowQCat.property
    have : SSet.Quasicategory (edgeSourceFiber directDGArrowQCat.obj x) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget directDGArrowQCat.obj x)
    have : SSet.Quasicategory (edgeSourceFiber directDGLocalizedArrowQCat.obj
        (directDGArrowPostcomp.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget directDGLocalizedArrowQCat.obj
        (directDGArrowPostcomp.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (underSliceMarking directDGArrowQCat.obj directDGArrowQCatEdgeMarking x)
      (ObjectProperty.homMk (edgeSourceFiberMap directDGArrowPostcomp.hom x) :
        (⟨edgeSourceFiber directDGArrowQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨edgeSourceFiber directDGLocalizedArrowQCat.obj
          (directDGArrowPostcomp.hom.app (op ⦋0⦌) x), inferInstance⟩) :=
  edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization
    directDGArrowQCatEdgeMarking directDGArrowPostcomp hArrowLoc x
    (directDG_arrow_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence x) hSat

/-- **Discharges `iteratedStrictVert`** for `directDGArrowPostcomp` from `hArrowLoc`,
`J`-repleteness `hRep`, coCartesian lifts `hcoCart`, and saturated arrow-level left-roof
comparison `hSat` (with `hInner` and `hIncl` unconditionally discharged). -/
theorem directDG_iteratedStrictVert_of_arrowLoc_and_saturated_leftRoof
    (hArrowLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowQCatEdgeMarking directDGArrowPostcomp)
    (hRep : ∀ Q : SSet.QCat.{1},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGArrowQCat.obj)
        Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{1})
      (e : ((ihom (Δ[0] : SSet.{1})).obj directDGArrowQCat.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map directDGArrowPostcomp.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGLocalizedArrowQCat.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGLocalizedArrowQCat.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) x =
        ((ihom (Δ[0] : SSet.{1})).obj directDGArrowQCat.obj).δ 1 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGArrowQCat.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) directDGArrowPostcomp).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hSat : ∀ x : directDGArrowQCat.obj _⦋0⦌,
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking directDGArrowQCat
          (saturatedEdgeMarking directDGArrowPostcomp) x)
        (underSliceLeftRoofPullbackMarking directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp) x)
        (underSliceLeftRoofToRightPullback directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)
        (underSliceLeftRoofToRightPullback_preservesMarking directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)) :
    MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowPostcomp) :=
  arrowVertexBaseChangeFirstMap_strictVerticalLocalization_of_fiberwise_underSlice
    directDGArrowQCatEdgeMarking directDGArrowPostcomp
    hArrowLoc.inverts hRep hcoCart
    (fun x ↦ directDG_arrow_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof
      hArrowLoc x (hSat x))

/-- **End-to-end `SquareShape` mapping localization** wired from arrow localization `hArrowLoc`,
arrow-level left roofs `hArrowRoof`, and the remaining iterated vertical hypotheses (`hRep`,
`hcoCart`, `hSat`). -/
theorem directDG_mappingLocalization_squareShape_of_arrow_and_iteratedHypotheses
    (hArrowLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowQCatEdgeMarking directDGArrowPostcomp)
    (hArrowRoof : QCatLeftRoofProperty directDGArrowPostcomp)
    (hRep : ∀ Q : SSet.QCat.{1},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGArrowQCat.obj)
        Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{1})
      (e : ((ihom (Δ[0] : SSet.{1})).obj directDGArrowQCat.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map directDGArrowPostcomp.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGLocalizedArrowQCat.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGLocalizedArrowQCat.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) x =
        ((ihom (Δ[0] : SSet.{1})).obj directDGArrowQCat.obj).δ 1 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGArrowQCat.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) directDGArrowPostcomp).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hSat : ∀ x : directDGArrowQCat.obj _⦋0⦌,
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking directDGArrowQCat
          (saturatedEdgeMarking directDGArrowPostcomp) x)
        (underSliceLeftRoofPullbackMarking directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp) x)
        (underSliceLeftRoofToRightPullback directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)
        (underSliceLeftRoofToRightPullback_preservesMarking directDGArrowPostcomp
          (saturatedEdgeMarking directDGArrowPostcomp)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq_ivh h rfl) x)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_squareShape_of_arrow_and_iteratedStrictVert_and_arrowLeftRoof
    hArrowLoc
    (directDG_iteratedStrictVert_of_arrowLoc_and_saturated_leftRoof hArrowLoc hRep hcoCart hSat)
    hArrowRoof

end IteratedStrictVerticalReduction

end IteratedVerticalHypotheses
end Infinity
end LeanLCAExactChallenge
