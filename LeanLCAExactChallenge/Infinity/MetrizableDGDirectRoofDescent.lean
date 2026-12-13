/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatCoCartesianFlatness
import LeanLCAExactChallenge.Infinity.QCatRoofCoCartesianLifts
import LeanLCAExactChallenge.Infinity.MetrizableDGRoofFiberGroupoidification
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationFiberwiseEquiv
import LeanLCAExactChallenge.Infinity.QCatAcyclicIsofibrationFactorization
import LeanLCAExactChallenge.Infinity.SSetDiagonalLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceBasepointAnodyne
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceFibrantReplacement
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectEssentialSurjectivity

/-!
# Smoothness of Right Fibrations, Properness of Left Fibrations & Localization Descent

This module establishes the smooth/proper base-change theorems (Cisinski 4.1.2 / 4.4.3 /
Lurie HTT 4.1.2.15) and left/right fibration localization descent infrastructure needed to
close the fiberwise groupoidification obligation `hfib` unconditionally:

1. **Section 1 (`AllEdgesIsofibrationAndStrongRetraction`)**:
   - `allEdgesRelativePrecomp_qcatIsofibration` and
     `allEdgesRelativePrecomp_mem_monomorphisms_rlp_of_isBicategoricalEquivalence`.
   - `hasLiftingProperty_qcatPointwiseCore_iff_allEdgesRelativePrecomp`: exact transpose
     equivalence between lifting `j : X ⟶ Y` against `qcatPointwiseCoreRestriction (∂Δ[m]).ι`
     and lifting `(∂Δ[m]).ι` against `allEdgesRelativePrecomp j Q.obj`.
   - `leftAnodyneExtensions_of_strongRetraction`: any monomorphism `ι : E₀ ⟶ E` with a
     retraction `r : E ⟶ E₀` and strong homotopy `H : Δ[1] ⊗ E ⟶ E` from `r ≫ ι` to `𝟙 E`
     (fixing `E₀`) belongs to `leftAnodyneExtensions`.

2. **Section 2 (`RightFibrationSmoothnessAndLeftFibrationProperness`)**:
   - `rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence` (Smoothness of
     every `RightFibration`) and its exact dual via `SSet.opFunctor`,
     `leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence` (Properness of
     every `LeftFibration`), together with specializations to `overSliceEdgeSourceProjection`
     and `edgeSourceFiberTarget`.

3. **Section 3 (`LeftAndRightFibrationLocalizationDescent`)**:
   - Fiberwise equivalence extraction from total bicategorical equivalences of left/right
     fibrations and localization descent reduction bridges for `underSliceLeftRoof` and
     `overSliceRightRoof`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace DirectRoofDescent

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.RoofFiberGroupoidification
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: `allEdgesRelativePrecomp` Isofibration, Transpose Lifting & Strong Retractions -/

section AllEdgesIsofibrationAndStrongRetraction

/-- `allEdgesRelativePrecomp j Q` agrees with `relativeInternalHomPrecompOfMarking`. -/
lemma allEdgesRelativePrecomp_eq_ofMarking {X Y : SSet.{u}} (j : X ⟶ Y) (Q : SSet.QCat.{u}) :
    allEdgesRelativePrecomp j Q.obj =
      relativeInternalHomPrecompOfMarking (WX := allEdges X) (WY := allEdges Y)
        j (fun _ _ ↦ trivial) Q := by
  apply (cancel_mono (relativeInternalHom (allEdges X) Q.obj).ι).1
  rw [allEdgesRelativePrecomp_comp_ι]
  exact (relativeInternalHomPrecompOfMarking_comp_ι _ _ _).symm

/-- `allEdgesRelativePrecomp j Q.obj` is a `QCatIsofibration` for any monomorphism `j : X ⟶ Y`
and any quasicategory `Q`. -/
theorem allEdgesRelativePrecomp_qcatIsofibration
    {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j] (Q : SSet.QCat.{u}) :
    QCatIsofibration (allEdgesRelativePrecomp j Q.obj) := by
  rw [allEdgesRelativePrecomp_eq_ofMarking]
  exact qcatIsofibration_relativeInternalHomPrecomp_of_mono j (fun _ _ ↦ trivial) Q

/-- For any monomorphism `j : X ⟶ Y` and quasicategory `Q`, if `allEdgesRelativePrecomp j Q.obj`
is a bicategorical equivalence, then it belongs to `(monomorphisms SSet).rlp`. -/
theorem allEdgesRelativePrecomp_mem_monomorphisms_rlp_of_isBicategoricalEquivalence
    {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j] (Q : SSet.QCat.{u})
    (heq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := allEdges X) (WY := allEdges Y)
        j (fun _ _ ↦ trivial) Q)) :
    (monomorphisms SSet.{u}).rlp (allEdgesRelativePrecomp j Q.obj) := by
  have hiso := allEdgesRelativePrecomp_qcatIsofibration j Q
  have hq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (allEdgesRelativePrecomp j Q.obj) :
        relativeInternalHomQCat (allEdges Y) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory _) ⟶
        relativeInternalHomQCat (allEdges X) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory _)) := by
    convert heq using 1
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact allEdgesRelativePrecomp_eq_ofMarking j Q
  exact monomorphisms_rlp_of_qcatIsofibration_and_isBicategoricalEquivalence _ hiso hq

/-- Exact transpose equivalence between lifting `j : X ⟶ Y` against
`qcatPointwiseCoreRestriction (∂Δ[m]).ι` and lifting `(∂Δ[m]).ι` against
`allEdgesRelativePrecomp j Q.obj`. -/
theorem hasLiftingProperty_qcatPointwiseCore_iff_allEdgesRelativePrecomp
    {X Y : SSet.{u}} (j : X ⟶ Y) (Q : SSet.QCat.{u}) (m : ℕ) :
    HasLiftingProperty j (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι) ↔
      HasLiftingProperty (SSet.boundary.{u} m).ι (allEdgesRelativePrecomp j Q.obj) := by
  constructor
  · intro hL
    constructor
    intro u v sq
    let u_amb : (∂Δ[m] : SSet.{u}) ⟶ (ihom Y).obj Q.obj :=
      u ≫ (relativeInternalHom (allEdges Y) Q.obj).ι
    let v_amb : (Δ[m] : SSet.{u}) ⟶ (ihom X).obj Q.obj :=
      v ≫ (relativeInternalHom (allEdges X) Q.obj).ι
    have hu_core : SSet.Subcomplex.range (transposeIHom u_amb) ≤
        qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj := by
      rw [range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom,
        transposeIHom_involutive]
      rintro U _ ⟨x, rfl⟩; exact (u.app U x).2
    have hv_core : SSet.Subcomplex.range (transposeIHom v_amb) ≤
        qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
      rw [range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom,
        transposeIHom_involutive]
      rintro U _ ⟨x, rfl⟩; exact (v.app U x).2
    let u' : X ⟶ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift (transposeIHom v_amb) hv_core
    let v' : Y ⟶ (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift (transposeIHom u_amb) hu_core
    have hsq' : CommSq u' j (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι) v' := by
      refine ⟨?_⟩
      apply (cancel_mono (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι).1
      rw [Category.assoc, qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc,
        SSet.Subcomplex.lift_ι, Category.assoc, SSet.Subcomplex.lift_ι]
      rw [← transposeIHom_natural_left, ← transposeIHom_natural_right]
      congr 1
      dsimp only [u_amb, v_amb]
      rw [← Category.assoc, ← sq.w, Category.assoc, allEdgesRelativePrecomp_comp_ι]
      rw [Category.assoc]
    let l' : Y ⟶ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj : SSet.{u}) := hsq'.lift
    let l_amb : (Δ[m] : SSet.{u}) ⟶ (ihom Y).obj Q.obj :=
      transposeIHom (l' ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι)
    have hl_rel : SSet.Subcomplex.range l_amb ≤ relativeInternalHom (allEdges Y) Q.obj := by
      rw [← range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom]
      rintro U _ ⟨y, rfl⟩; exact (l'.app U y).2
    let l : (Δ[m] : SSet.{u}) ⟶ (relativeInternalHom (allEdges Y) Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift l_amb hl_rel
    refine ⟨⟨{
      l := l
      fac_left := by
        apply (cancel_mono (relativeInternalHom (allEdges Y) Q.obj).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι]
        dsimp only [l_amb]
        rw [← transposeIHom_natural_right, Category.assoc, ← qcatPointwiseCoreRestriction_comp_ι,
          ← Category.assoc, hsq'.fac_right, SSet.Subcomplex.lift_ι, transposeIHom_involutive]
      fac_right := by
        apply (cancel_mono (relativeInternalHom (allEdges X) Q.obj).ι).1
        rw [Category.assoc, allEdgesRelativePrecomp_comp_ι, ← Category.assoc,
          SSet.Subcomplex.lift_ι]
        dsimp only [l_amb]
        rw [← transposeIHom_natural_left, ← Category.assoc, hsq'.fac_left,
          SSet.Subcomplex.lift_ι, transposeIHom_involutive]
    }⟩⟩
  · intro hR
    constructor
    intro u' v' sq'
    let u'_amb : X ⟶ (ihom (Δ[m] : SSet.{u})).obj Q.obj :=
      u' ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι
    let v'_amb : Y ⟶ (ihom (∂Δ[m] : SSet.{u})).obj Q.obj :=
      v' ≫ (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι
    have hu'_rel : SSet.Subcomplex.range (transposeIHom u'_amb) ≤
        relativeInternalHom (allEdges X) Q.obj := by
      rw [← range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom]
      rintro U _ ⟨x, rfl⟩; exact (u'.app U x).2
    have hv'_rel : SSet.Subcomplex.range (transposeIHom v'_amb) ≤
        relativeInternalHom (allEdges Y) Q.obj := by
      rw [← range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom]
      rintro U _ ⟨y, rfl⟩; exact (v'.app U y).2
    let u : (∂Δ[m] : SSet.{u}) ⟶ (relativeInternalHom (allEdges Y) Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift (transposeIHom v'_amb) hv'_rel
    let v : (Δ[m] : SSet.{u}) ⟶ (relativeInternalHom (allEdges X) Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift (transposeIHom u'_amb) hu'_rel
    have hsq : CommSq u (SSet.boundary.{u} m).ι (allEdgesRelativePrecomp j Q.obj) v := by
      refine ⟨?_⟩
      apply (cancel_mono (relativeInternalHom (allEdges X) Q.obj).ι).1
      rw [Category.assoc, allEdgesRelativePrecomp_comp_ι, ← Category.assoc,
        SSet.Subcomplex.lift_ι, Category.assoc, SSet.Subcomplex.lift_ι]
      rw [← transposeIHom_natural_left, ← transposeIHom_natural_right]
      congr 1
      dsimp only [u'_amb, v'_amb]
      rw [Category.assoc, ← qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc, ← sq'.w,
        Category.assoc]
    let l : (Δ[m] : SSet.{u}) ⟶ (relativeInternalHom (allEdges Y) Q.obj : SSet.{u}) := hsq.lift
    let l'_amb : Y ⟶ (ihom (Δ[m] : SSet.{u})).obj Q.obj :=
      transposeIHom (l ≫ (relativeInternalHom (allEdges Y) Q.obj).ι)
    have hl'_core : SSet.Subcomplex.range l'_amb ≤
        qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
      rw [range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom,
        transposeIHom_involutive]
      rintro U _ ⟨s, rfl⟩; exact (l.app U s).2
    let l' : Y ⟶ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift l'_amb hl'_core
    refine ⟨⟨{
      l := l'
      fac_left := by
        apply (cancel_mono (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι]
        dsimp only [l'_amb]
        rw [← transposeIHom_natural_right, Category.assoc, ← allEdgesRelativePrecomp_comp_ι,
          ← Category.assoc, hsq.fac_right, SSet.Subcomplex.lift_ι, transposeIHom_involutive]
      fac_right := by
        apply (cancel_mono (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι).1
        rw [Category.assoc, qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc,
          SSet.Subcomplex.lift_ι]
        dsimp only [l'_amb]
        rw [← transposeIHom_natural_left, ← Category.assoc, hsq.fac_left,
          SSet.Subcomplex.lift_ι, transposeIHom_involutive]
    }⟩⟩

/-- Any monomorphism `ι : E₀ ⟶ E` with a retraction `r : E ⟶ E₀` (`ι ≫ r = 𝟙 E₀`) and a
strong homotopy `H : Δ[1] ⊗ E ⟶ E` from `r ≫ ι` (at `{0}`) to `𝟙 E` (at `{1}`) fixing `E₀`
belongs to `leftAnodyneExtensions` (as a retract of the pushout-product `δ₁ □ ι`). -/
theorem leftAnodyneExtensions_of_strongRetraction
    {E₀ E : SSet.{u}} (ι : E₀ ⟶ E) [Mono ι] (r : E ⟶ E₀) (hr : ι ≫ r = 𝟙 E₀)
    (H : (Δ[1] : SSet.{u}) ⊗ E ⟶ E)
    (h0 : (SSet.stdSimplex.δ (1 : Fin 2) ▷ E) ≫ H =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r ≫ ι)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫ H = 𝟙 E)
    (hfix : ((Δ[1] : SSet.{u}) ◁ ι) ≫ H =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E₀ ≫ ι) :
    leftAnodyneExtensions ι := by
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ι
  have hsq : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sq deltaOne_mem_leftAnodyneExtensions
  let iTop : E₀ ⟶ sq.pt :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₀) ≫ sq.inl
  let rTop : sq.pt ⟶ E₀ :=
    sq.isPushout.desc
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E₀)
      (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r)
      (by
        change (SSet.stdSimplex.δ (1 : Fin 2) ▷ E₀) ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E₀ =
          (((Δ[0] : SSet.{u}) ◁ ι) ≫ CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E) ≫ r
        rw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_snd,
          Category.assoc, hr, Category.comp_id])
  let iBot : E ⟶ (Δ[1] : SSet.{u}) ⊗ E :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E)
  let rBot : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := H
  have hret : RetractArrow ι sq.ι :=
    { i := Arrow.homMk iTop iBot (by
        dsimp only [iTop, iBot, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
        rw [Category.assoc, sq.inl_ι]
        change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₀) ≫
            ((Δ[1] : SSet.{u}) ◁ ι) =
          ι ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E)
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          ext U s; rfl
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
            CartesianMonoidalCategory.lift_snd, Category.comp_id])
      r := Arrow.homMk rTop rBot (by
        dsimp only [rTop, rBot, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
        apply sq.isPushout.hom_ext
        · rw [sq.inl_ι_assoc, sq.isPushout.inl_desc_assoc]
          exact hfix.symm
        · rw [sq.inr_ι_assoc, sq.isPushout.inr_desc_assoc]
          change (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r) ≫ ι =
            (SSet.stdSimplex.δ (1 : Fin 2) ▷ E) ≫ H
          rw [Category.assoc]; exact h0.symm)
      retract := by
        apply Arrow.hom_ext
        · dsimp only [iTop, rTop, Arrow.homMk_left, Arrow.comp_left, Arrow.id_left]
          rw [Category.assoc, sq.isPushout.inl_desc]
          exact CartesianMonoidalCategory.lift_snd _ _
        · dsimp only [iBot, rBot, Arrow.homMk_right, Arrow.comp_right, Arrow.id_right]
          exact h1 }
  exact MorphismProperty.of_retract hret hsq

/-- `δ 0 : Δ[0] ⟶ Δ[1]` (the inclusion of vertex `1`) belongs to `rightAnodyneExtensions`. -/
lemma deltaZero_mem_rightAnodyneExtensions :
    rightAnodyneExtensions (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [rightAnodyneExtensions_iff_leftAnodyneExtensions_op]
  -- `opFunctor.map (δ 0)` is isomorphic to `δ 1 : Δ[0] ⟶ Δ[1]`.
  have hiso : Arrow.mk (SSet.opFunctor.{u}.map (SSet.stdSimplex.δ (0 : Fin 2))) ≅
      Arrow.mk (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    Arrow.isoMk (SSet.stdSimplex.opIso ⦋0⦌) (SSet.stdSimplex.opIso ⦋1⦌) (by
      dsimp only [Arrow.mk_hom]
      apply (cancel_epi (SSet.stdSimplex.opIso ⦋0⦌).inv).1
      rw [Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro j; fin_cases j; rfl)
  exact (MorphismProperty.arrow_mk_iso_iff leftAnodyneExtensions hiso).2
    deltaOne_mem_leftAnodyneExtensions

/-- Canonical isomorphism `(X ⊗ Y).op ≅ X.op ⊗ Y.op` in `SSet`. -/
private def opTensorIso_drd (X Y : SSet.{u}) :
    (X ⊗ Y).op ≅ X.op ⊗ Y.op where
  hom := CartesianMonoidalCategory.lift
    (SSet.opFunctor.{u}.map (CartesianMonoidalCategory.fst X Y))
    (SSet.opFunctor.{u}.map (CartesianMonoidalCategory.snd X Y))
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        (SSet.opObjEquiv.symm p.1, SSet.opObjEquiv.symm p.2)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext U x
    exact Prod.ext rfl rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · ext U p; rfl
    · ext U p; rfl

/-- Pushout-product of a `rightAnodyneExtensions` morphism with any monomorphism lies in
`rightAnodyneExtensions`. -/
theorem rightAnodyneExtensions_pushoutObjObjι'
    {A B X Y : SSet.{u}} {i : A ⟶ B} {j : X ⟶ Y} [Mono j]
    (sq : (MonoidalCategory.curriedTensor SSet.{u}).PushoutObjObj i j)
    (hi : rightAnodyneExtensions i) :
    rightAnodyneExtensions sq.ι := by
  rw [rightAnodyneExtensions_iff_leftAnodyneExtensions_op]
  have hi_op : leftAnodyneExtensions (SSet.opFunctor.{u}.map i) :=
    (rightAnodyneExtensions_iff_leftAnodyneExtensions_op i).1 hi
  have : Mono (SSet.opFunctor.{u}.map j) := inferInstance
  let sqOp := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
    (SSet.opFunctor.{u}.map i) (SSet.opFunctor.{u}.map j)
  have hsqOp : leftAnodyneExtensions sqOp.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sqOp hi_op
  have hpo : IsPushout
      (SSet.opFunctor.{u}.map (i ▷ X))
      (SSet.opFunctor.{u}.map (A ◁ j))
      (SSet.opFunctor.{u}.map sq.inl)
      (SSet.opFunctor.{u}.map sq.inr) :=
    Functor.map_isPushout SSet.opFunctor.{u} sq.isPushout
  let eLeft : SSet.opFunctor.{u}.obj sq.pt ≅ sqOp.pt :=
    { hom := hpo.desc ((opTensorIso_drd B X).hom ≫ sqOp.inl) ((opTensorIso_drd A Y).hom ≫ sqOp.inr) (by
        have h1 : SSet.opFunctor.{u}.map (i ▷ X) ≫ (opTensorIso_drd B X).hom =
            (opTensorIso_drd A X).hom ≫ (SSet.opFunctor.{u}.map i ▷ X.op) := by
          apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl
        have h2 : SSet.opFunctor.{u}.map (A ◁ j) ≫ (opTensorIso_drd A Y).hom =
            (opTensorIso_drd A X).hom ≫ (A.op ◁ SSet.opFunctor.{u}.map j) := by
          apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (SSet.opFunctor.{u}.map (A ◁ j)),
          h2, Category.assoc]
        exact congrArg ((opTensorIso_drd A X).hom ≫ ·) sqOp.isPushout.w)
      inv := sqOp.isPushout.desc
        ((opTensorIso_drd B X).inv ≫ SSet.opFunctor.{u}.map sq.inl)
        ((opTensorIso_drd A Y).inv ≫ SSet.opFunctor.{u}.map sq.inr) (by
          have h1 : (SSet.opFunctor.{u}.map i ▷ X.op) ≫ (opTensorIso_drd B X).inv =
              (opTensorIso_drd A X).inv ≫ SSet.opFunctor.{u}.map (i ▷ X) := by
            ext U p; exact Prod.ext rfl rfl
          have h2 : (A.op ◁ SSet.opFunctor.{u}.map j) ≫ (opTensorIso_drd A Y).inv =
              (opTensorIso_drd A X).inv ≫ SSet.opFunctor.{u}.map (A ◁ j) := by
            ext U p; exact Prod.ext rfl rfl
          change (SSet.opFunctor.{u}.map i ▷ X.op) ≫
              ((opTensorIso_drd B X).inv ≫ SSet.opFunctor.{u}.map sq.inl) =
            (A.op ◁ SSet.opFunctor.{u}.map j) ≫
              ((opTensorIso_drd A Y).inv ≫ SSet.opFunctor.{u}.map sq.inr)
          rw [← Category.assoc, h1, Category.assoc,
            ← Category.assoc (A.op ◁ SSet.opFunctor.{u}.map j), h2, Category.assoc, hpo.w])
      hom_inv_id := by
        apply hpo.hom_ext
        · rw [hpo.inl_desc_assoc, Category.assoc, sqOp.isPushout.inl_desc,
            Iso.hom_inv_id_assoc, Category.comp_id]
        · rw [hpo.inr_desc_assoc, Category.assoc, sqOp.isPushout.inr_desc,
            Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply sqOp.isPushout.hom_ext
        · rw [sqOp.isPushout.inl_desc_assoc, Category.assoc, hpo.inl_desc,
            Iso.inv_hom_id_assoc, Category.comp_id]
        · rw [sqOp.isPushout.inr_desc_assoc, Category.assoc, hpo.inr_desc,
            Iso.inv_hom_id_assoc, Category.comp_id] }
  have hiso : Arrow.mk (SSet.opFunctor.{u}.map sq.ι) ≅ Arrow.mk sqOp.ι :=
    Arrow.isoMk eLeft (opTensorIso_drd B Y) (by
      dsimp only [Arrow.mk_hom]
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc, Category.assoc, sqOp.inl_ι, ← Functor.map_comp_assoc, sq.inl_ι]
        apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl
      · rw [hpo.inr_desc_assoc, Category.assoc, sqOp.inr_ι, ← Functor.map_comp_assoc, sq.inr_ι]
        apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl)
  exact (MorphismProperty.arrow_mk_iso_iff leftAnodyneExtensions hiso).2 hsqOp

end AllEdgesIsofibrationAndStrongRetraction

/-! ## Section 2: Smoothness of Right Fibrations & Properness of Left Fibrations -/

section RightFibrationSmoothnessAndLeftFibrationProperness

/-- Post-composition functoriality of `pStarProd p` in the target simplicial set. -/
def pStarProdMap {E B Q₁ Q₂ : SSet.{u}} (p : E ⟶ B) (φ : Q₁ ⟶ Q₂) :
    pStarProd p Q₁ ⟶ pStarProd p Q₂ where
  app _ := TypeCat.ofHom fun x ↦ ⟨x.1, x.2 ≫ φ⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, ψ⟩
    exact Sigma.ext rfl (by simp [pStarProd, Category.assoc])

@[simp]
lemma pStarProdMap_comp_proj {E B Q₁ Q₂ : SSet.{u}} (p : E ⟶ B) (φ : Q₁ ⟶ Q₂) :
    pStarProdMap p φ ≫ pStarProdProj p Q₂ = pStarProdProj p Q₁ :=
  rfl

/-- `pStarProdEquiv` is natural with respect to post-composition `pStarProdMap p φ`. -/
lemma pStarProdEquiv_comp_map {E B X Q₁ Q₂ : SSet.{u}} (p : E ⟶ B) (φ : Q₁ ⟶ Q₂)
    (f : X ⟶ B) (g : { g : X ⟶ pStarProd p Q₁ // g ≫ pStarProdProj p Q₁ = f }) :
    pStarProdEquiv p Q₂ f ⟨g.1 ≫ pStarProdMap p φ, by rw [Category.assoc, pStarProdMap_comp_proj, g.2]⟩ =
      pStarProdEquiv p Q₁ f g ≫ φ := by
  ext U z
  rfl

/-- Lifting criterion for `pStarProdMap p φ`: `i : X ⟶ Y` has the LLP against `pStarProdMap p φ`
whenever for every `g : Y ⟶ B`, the pulled-back morphism `pullback.snd i (pullback.fst g p)`
has the LLP against `φ`. -/
theorem hasLiftingProperty_pStarProdMap_of_pullback
    {E B X Y Q₁ Q₂ : SSet.{u}} (p : E ⟶ B) (φ : Q₁ ⟶ Q₂) (i : X ⟶ Y)
    (h : ∀ g : Y ⟶ B, HasLiftingProperty (pullback.snd i (pullback.fst g p)) φ) :
    HasLiftingProperty i (pStarProdMap p φ) := by
  constructor
  intro u v sq
  let g : Y ⟶ B := v ≫ pStarProdProj p Q₂
  have hu_proj : u ≫ pStarProdProj p Q₁ = i ≫ g := by
    dsimp only [g]
    rw [← Category.assoc, ← sq.w, Category.assoc, pStarProdMap_comp_proj]
  let q : pullback g p ⟶ Y := pullback.fst g p
  let isoPB : pullback (i ≫ g) p ≅ pullback i q :=
    { hom := pullback.lift (pullback.fst (i ≫ g) p)
        (pullback.lift (pullback.fst (i ≫ g) p ≫ i) (pullback.snd (i ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition))
        (by simp [q])
      inv := pullback.lift (pullback.fst i q) (pullback.snd i q ≫ pullback.snd g p)
        (by
          rw [← Category.assoc, pullback.condition, Category.assoc]
          exact congrArg (pullback.snd i q ≫ ·) (pullback.condition (f := g) (g := p)))
      hom_inv_id := by apply pullback.hom_ext <;> simp [q]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [q]
        · apply pullback.hom_ext <;> simp [q, pullback.condition] }
  let u' : pullback i q ⟶ Q₁ := isoPB.inv ≫ pStarProdEquiv p Q₁ (i ≫ g) ⟨u, hu_proj⟩
  let v' : pullback g p ⟶ Q₂ := pStarProdEquiv p Q₂ g ⟨v, rfl⟩
  have hsq' : CommSq u' (pullback.snd i q) φ v' := by
    refine ⟨?_⟩
    dsimp only [u', v']
    rw [Category.assoc, ← pStarProdEquiv_comp_map p φ (i ≫ g) ⟨u, hu_proj⟩]
    have hcomp : pullback.snd i q = isoPB.inv ≫
        pullback.lift (pullback.fst (i ≫ g) p ≫ i) (pullback.snd (i ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition) := by
      apply pullback.hom_ext
      · simp [isoPB, q, pullback.condition]
      · simp [isoPB, q]
    rw [hcomp]
    simp only [Category.assoc]
    congr 1
    have hnat := pStarProdEquiv_natural p Q₂ i (rfl : i ≫ g = i ≫ g) ⟨v, rfl⟩
    rw [← hnat]
    congr 1
    apply Subtype.ext
    exact sq.w
  have : HasLiftingProperty (pullback.snd i q) φ := h g
  let l' : pullback g p ⟶ Q₁ := hsq'.lift
  let lOver := (pStarProdEquiv p Q₁ g).symm l'
  refine ⟨⟨{
    l := lOver.1
    fac_left := by
      have hsub : (⟨i ≫ lOver.1, by rw [Category.assoc, lOver.2]⟩ :
          { h : X ⟶ pStarProd p Q₁ // h ≫ pStarProdProj p Q₁ = i ≫ g }) = ⟨u, hu_proj⟩ := by
        apply (pStarProdEquiv p Q₁ (i ≫ g)).injective
        rw [pStarProdEquiv_natural p Q₁ i rfl lOver]
        dsimp only [lOver]
        rw [Equiv.apply_symm_apply]
        have hpb : pullback.lift (pullback.fst (i ≫ g) p ≫ i) (pullback.snd (i ≫ g) p)
            (by rw [Category.assoc]; exact pullback.condition) =
            isoPB.hom ≫ pullback.snd i q := by
          apply pullback.hom_ext <;> simp [isoPB, q]
        rw [hpb, Category.assoc, hsq'.fac_left]
        dsimp only [u']
        rw [Iso.hom_inv_id_assoc]
      exact congrArg Subtype.val hsub
    fac_right := by
      have hsub : (⟨lOver.1 ≫ pStarProdMap p φ,
          by rw [Category.assoc, pStarProdMap_comp_proj, lOver.2]⟩ :
          { h : Y ⟶ pStarProd p Q₂ // h ≫ pStarProdProj p Q₂ = g }) = ⟨v, rfl⟩ := by
        apply (pStarProdEquiv p Q₂ g).injective
        rw [pStarProdEquiv_comp_map p φ g lOver]
        dsimp only [lOver]
        rw [Equiv.apply_symm_apply]
        exact hsq'.fac_right
      exact congrArg Subtype.val hsub
  }⟩⟩

/-- Converse lifting adjunction for `pStarProdMap p φ`: if `i : X ⟶ Y` has the LLP against
`pStarProdMap p φ`, then for every `g : Y ⟶ B`, the pulled-back morphism
`pullback (i ≫ g) p ⟶ pullback g p` has the LLP against `φ`. -/
theorem hasLiftingProperty_pullback_of_pStarProdMap
    {E B X Y Q₁ Q₂ : SSet.{u}} (p : E ⟶ B) (φ : Q₁ ⟶ Q₂) (i : X ⟶ Y) (g : Y ⟶ B)
    [HasLiftingProperty i (pStarProdMap p φ)] :
    HasLiftingProperty
      (pullback.lift (pullback.fst (i ≫ g) p ≫ i) (pullback.snd (i ≫ g) p)
        (by rw [Category.assoc]; exact pullback.condition)) φ := by
  constructor
  intro u' v' sq'
  let uOver := (pStarProdEquiv p Q₁ (i ≫ g)).symm u'
  let vOver := (pStarProdEquiv p Q₂ g).symm v'
  have hsq : CommSq uOver.1 i (pStarProdMap p φ) vOver.1 := by
    refine ⟨?_⟩
    have hsub : (⟨uOver.1 ≫ pStarProdMap p φ,
        by rw [Category.assoc, pStarProdMap_comp_proj, uOver.2]⟩ :
        { h : X ⟶ pStarProd p Q₂ // h ≫ pStarProdProj p Q₂ = i ≫ g }) =
        ⟨i ≫ vOver.1, by rw [Category.assoc, vOver.2]⟩ := by
      apply (pStarProdEquiv p Q₂ (i ≫ g)).injective
      rw [pStarProdEquiv_comp_map p φ (i ≫ g) uOver, pStarProdEquiv_natural p Q₂ i rfl vOver]
      dsimp only [uOver, vOver]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact sq'.w
    exact congrArg Subtype.val hsub
  let l : Y ⟶ pStarProd p Q₁ := hsq.lift
  have hl_proj : l ≫ pStarProdProj p Q₁ = g := by
    rw [← pStarProdMap_comp_proj p φ, ← Category.assoc, hsq.fac_right, vOver.2]
  let l' : pullback g p ⟶ Q₁ := pStarProdEquiv p Q₁ g ⟨l, hl_proj⟩
  refine ⟨⟨{
    l := l'
    fac_left := by
      dsimp only [l']
      rw [← pStarProdEquiv_natural p Q₁ i rfl ⟨l, hl_proj⟩]
      have hsub : (⟨i ≫ l, by rw [Category.assoc, hl_proj]⟩ :
          { h : X ⟶ pStarProd p Q₁ // h ≫ pStarProdProj p Q₁ = i ≫ g }) = uOver :=
        Subtype.ext hsq.fac_left
      rw [hsub]
      exact Equiv.apply_symm_apply _ u'
    fac_right := by
      dsimp only [l']
      rw [← pStarProdEquiv_comp_map p φ g ⟨l, hl_proj⟩]
      have hsub : (⟨l ≫ pStarProdMap p φ,
          by rw [Category.assoc, pStarProdMap_comp_proj, hl_proj]⟩ :
          { h : Y ⟶ pStarProd p Q₂ // h ≫ pStarProdProj p Q₂ = g }) = vOver :=
        Subtype.ext hsq.fac_right
      rw [hsub]
      exact Equiv.apply_symm_apply _ v'
  }⟩⟩

/-- For any `RightFibration q : E ⟶ K` over a simplicial set `K` with a basepoint
`v₀ : Δ[0] ⟶ K` and a strong contraction `h : Δ[1] ⊗ K ⟶ K` from `v₀` (at `{0}`) to `𝟙 K`
(at `{1}`) fixing `v₀`, the fiber inclusion `pullback.snd v₀ q : pullback v₀ q ⟶ E` lies in
`leftAnodyneExtensions`. -/
theorem rightFibration_fiberZero_leftAnodyne_of_contraction
    {E K : SSet.{u}} (q : E ⟶ K) [RightFibration q]
    (v₀ : (Δ[0] : SSet.{u}) ⟶ K)
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ K)
    (hh0 : (SSet.stdSimplex.δ (1 : Fin 2) ▷ K) ≫ h =
      CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) K ≫ v₀)
    (hh1 : (SSet.stdSimplex.δ (0 : Fin 2) ▷ K) ≫ h =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) K)
    (hhfix : ((Δ[1] : SSet.{u}) ◁ v₀) ≫ h =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ v₀) :
    leftAnodyneExtensions (pullback.snd v₀ q) := by
  let ι : pullback v₀ q ⟶ E := pullback.snd v₀ q
  have : Mono v₀ := mono_of_dom_deltaZero v₀
  have : Mono ι := pullback.snd_of_mono
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ι
  have hsqR : rightAnodyneExtensions sq.ι :=
    rightAnodyneExtensions_pushoutObjObjι' sq deltaZero_mem_rightAnodyneExtensions
  have : HasLiftingProperty sq.ι q := rightAnodyneExtensions_hasLiftingProperty hsqR q
  let topMap : sq.pt ⟶ E :=
    sq.isPushout.desc
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (pullback v₀ q) ≫ ι)
      (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E)
      (by
        change (SSet.stdSimplex.δ (0 : Fin 2) ▷ pullback v₀ q) ≫
            (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (pullback v₀ q) ≫ ι) =
          ((Δ[0] : SSet.{u}) ◁ ι) ≫ CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E
        rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.whiskerLeft_snd])
  let botMap : (Δ[1] : SSet.{u}) ⊗ E ⟶ K := ((Δ[1] : SSet.{u}) ◁ q) ≫ h
  have hcomm : CommSq topMap sq.ι q botMap := by
    refine ⟨?_⟩
    apply sq.isPushout.hom_ext
    · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc]
      dsimp only [botMap]
      change (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (pullback v₀ q) ≫ ι) ≫ q =
        ((Δ[1] : SSet.{u}) ◁ ι) ≫ ((Δ[1] : SSet.{u}) ◁ q) ≫ h
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      have hcond : ι ≫ q = pullback.fst v₀ q ≫ v₀ := (pullback.condition (f := v₀) (g := q)).symm
      rw [hcond, MonoidalCategory.whiskerLeft_comp, Category.assoc (Δ[1] ◁ pullback.fst v₀ q),
        hhfix, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
      rw [Category.assoc, hcond]
    · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
      dsimp only [botMap]
      change CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ q =
        (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) ≫ ((Δ[1] : SSet.{u}) ◁ q) ≫ h
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, hh1,
        CartesianMonoidalCategory.whiskerLeft_snd]
  let H : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := hcomm.lift
  have hH_fix : ((Δ[1] : SSet.{u}) ◁ ι) ≫ H =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (pullback v₀ q) ≫ ι := by
    have h1 := sq.inl_ι_assoc H
    rw [hcomm.fac_left, sq.isPushout.inl_desc] at h1
    exact h1.symm
  have hH_1_δ0 : (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) ≫ H =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E := by
    have h1 := sq.inr_ι_assoc H
    rw [hcomm.fac_left, sq.isPushout.inr_desc] at h1
    exact h1.symm
  -- Extract retraction `r : E ⟶ pullback v₀ q` from `{0} ⊗ E` via `H`.
  let f0 : E ⟶ E := CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H
  have hf0_q : f0 ≫ q = toDeltaZero E ≫ v₀ := by
    have hlift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) =
        CartesianMonoidalCategory.lift (toDeltaZero E) (𝟙 E) ≫
          (SSet.stdSimplex.δ (1 : Fin 2) ▷ E) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc]
        ext U s; apply SSet.stdSimplex.ext; intro i; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    dsimp only [f0]
    rw [Category.assoc, hcomm.fac_right]
    dsimp only [botMap]
    rw [hlift, Category.assoc, ← Category.assoc (SSet.stdSimplex.δ (1 : Fin 2) ▷ E),
      ← MonoidalCategory.whisker_exchange, Category.assoc, hh0,
      ← Category.assoc ((Δ[0] : SSet.{u}) ◁ q), CartesianMonoidalCategory.whiskerLeft_fst,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  let r : E ⟶ pullback v₀ q := pullback.lift (toDeltaZero E) f0 hf0_q.symm
  have hr : ι ≫ r = 𝟙 (pullback v₀ q) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      dsimp only [f0]
      have hcommι : ι ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) =
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback v₀ q)) ≫
            ((Δ[1] : SSet.{u}) ◁ ι) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          ext U s; rfl
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
            CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rw [← Category.assoc, hcommι, Category.assoc, hH_fix,
        CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  refine leftAnodyneExtensions_of_strongRetraction ι r hr H ?_ ?_ hH_fix
  · -- `(δ 1 ▷ E) ≫ H = snd ≫ r ≫ ι`
    have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ▷ E =
        CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        ext U p; apply SSet.stdSimplex.ext; intro i
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 0
        have hp0 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 :=
          Fin.ext (Nat.lt_one_iff.mp ((SSet.stdSimplex.objEquiv p.1).toOrderHom i).isLt)
        rw [hp0]; rfl
      · rw [CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
          CartesianMonoidalCategory.lift_snd, Category.comp_id]
    rw [hδ1, Category.assoc]
    change CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ f0 =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r ≫ ι
    rw [pullback.lift_snd]
  · -- `lift (const 1) (𝟙 E) ≫ H = 𝟙 E`
    have hδ0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) =
        CartesianMonoidalCategory.lift (toDeltaZero E) (𝟙 E) ≫
          (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc]
        ext U s; apply SSet.stdSimplex.ext; intro i; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hδ0, Category.assoc, hH_1_δ0, CartesianMonoidalCategory.lift_snd]

/-- Strong contraction `Δ[1] ⊗ Δ[n + 1] ⟶ Δ[n + 1]` sending `(0, j) ↦ 0` and `(1, j) ↦ j`. -/
private def simplexLeftContraction (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ (Δ[n + 1] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      { toFun := fun i ↦
          if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then 0
          else (SSet.stdSimplex.objEquiv p.2).toOrderHom i
        monotone' := fun i j hij ↦ by
          have h1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hij
          have h2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hij
          by_cases hi : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0
          · simp only [hi, ↓reduceIte]; exact Fin.zero_le _
          · have hj : (SSet.stdSimplex.objEquiv p.1).toOrderHom j ≠ 0 := by
              intro h0; rw [h0] at h1; exact hi (Fin.le_zero_iff.mp h1)
            simp only [hi, hj, ↓reduceIte]; exact h2 })
  naturality U V α := by
    ext p; apply SSet.stdSimplex.ext; intro i; rfl

/-- Vertex `0` of `Δ[n + 1]` as a morphism `Δ[0] ⟶ Δ[n + 1]`. -/
private def simplexVertexZero (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (Δ[n + 1] : SSet.{u}) :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)

/-- Vertex `0` of `Δ[n + 1]` lies in `Λ[n + 1, 0]`. -/
private def hornZeroVertexZero (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (Λ[n + 1, 0] : SSet.{u}) :=
  SSet.Subcomplex.lift (simplexVertexZero n) (by
    rintro U _ ⟨s, rfl⟩
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨Fin.last (n + 1), by intro h; exact absurd (congrArg Fin.val h) (by simp), ?_⟩
    rintro ⟨t, ht⟩
    change (0 : Fin (n + 2)) = Fin.last (n + 1) at ht
    exact absurd (congrArg Fin.val ht) (by simp))

private lemma hornZeroVertexZero_comp_ι (n : ℕ) :
    hornZeroVertexZero.{u} n ≫ (SSet.horn (n + 1) 0).ι = simplexVertexZero n :=
  SSet.Subcomplex.lift_ι _ _

/-- `simplexLeftContraction n` restricts to `Δ[1] ⊗ Λ[n + 1, 0] ⟶ Λ[n + 1, 0]`. -/
private def hornZeroLeftContraction (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ (Λ[n + 1, 0] : SSet.{u}) ⟶ (Λ[n + 1, 0] : SSet.{u}) :=
  SSet.Subcomplex.lift (((Δ[1] : SSet.{u}) ◁ (SSet.horn (n + 1) 0).ι) ≫ simplexLeftContraction n) (by
    rintro U _ ⟨⟨t, ⟨x, hx⟩⟩, rfl⟩
    obtain ⟨m, hm0, hm_not⟩ := (SSet.mem_horn_iff_notMem_range x 0).1 hx
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨m, hm0, ?_⟩
    rintro ⟨i, hi⟩
    change (if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then (0 : Fin (n + 2))
      else (SSet.stdSimplex.objEquiv x).toOrderHom i) = m at hi
    by_cases ht : (SSet.stdSimplex.objEquiv t).toOrderHom i = 0
    · simp only [ht, ↓reduceIte] at hi
      exact hm0 hi.symm
    · simp only [ht, ↓reduceIte] at hi
      exact hm_not ⟨i, hi⟩)

/-- For any `RightFibration q : E ⟶ Δ[n + 1]`, pulling back the left outer horn
`Λ[n + 1, 0] ↪ Δ[n + 1]` along `q` induces a trivial Kan fibration
`allEdgesRelativePrecomp (pullback.snd (Λ[n + 1, 0]).ι q) Q.obj ∈ (monomorphisms SSet).rlp`. -/
theorem rightFibration_leftOuterHorn_pullback_allEdges_mem_monomorphisms_rlp
    (n : ℕ) {E : SSet.{u}} (q : E ⟶ (Δ[n + 1] : SSet.{u})) [RightFibration q]
    (Q : SSet.QCat.{u}) :
    (monomorphisms SSet.{u}).rlp
      (allEdgesRelativePrecomp (pullback.snd (SSet.horn (n + 1) 0).ι q) Q.obj) := by
  -- 1. `pullback.snd (simplexVertexZero n) q` is `leftAnodyneExtensions`.
  have hFull : leftAnodyneExtensions (pullback.snd (simplexVertexZero n) q) := by
    refine rightFibration_fiberZero_leftAnodyne_of_contraction q (simplexVertexZero n)
      (simplexLeftContraction n) ?_ ?_ ?_
    · ext U p; apply SSet.stdSimplex.ext; intro i
      have hp0 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 :=
        Fin.ext (Nat.lt_one_iff.mp ((SSet.stdSimplex.objEquiv p.1).toOrderHom i).isLt)
      change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 0 then 0 else _) = 0
      rw [hp0]; rfl
    · ext U p; apply SSet.stdSimplex.ext; intro i
      have hp0 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 :=
        Fin.ext (Nat.lt_one_iff.mp ((SSet.stdSimplex.objEquiv p.1).toOrderHom i).isLt)
      change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 0 then 0 else _) = _
      rw [hp0]; rfl
    · ext U p; apply SSet.stdSimplex.ext; intro i
      change (if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then 0 else 0) = 0
      simp
  -- 2. `pullback.snd (hornZeroVertexZero n) (pullback.fst (Λ[n + 1, 0]).ι q)` is `leftAnodyneExtensions`.
  let qΛ : pullback (SSet.horn (n + 1) 0).ι q ⟶ (Λ[n + 1, 0] : SSet.{u}) :=
    pullback.fst (SSet.horn (n + 1) 0).ι q
  have : RightFibration qΛ :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback (SSet.horn (n + 1) 0).ι q)
  have hHorn : leftAnodyneExtensions (pullback.snd (hornZeroVertexZero n) qΛ) := by
    refine rightFibration_fiberZero_leftAnodyne_of_contraction qΛ (hornZeroVertexZero n)
      (hornZeroLeftContraction n) ?_ ?_ ?_
    · apply (cancel_mono (SSet.horn (n + 1) 0).ι).1
      dsimp only [hornZeroLeftContraction]
      rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc, hornZeroVertexZero_comp_ι]
      ext U p; apply SSet.stdSimplex.ext; intro i
      have hp0 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 :=
        Fin.ext (Nat.lt_one_iff.mp ((SSet.stdSimplex.objEquiv p.1).toOrderHom i).isLt)
      change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 0 then 0 else _) = 0
      rw [hp0]; rfl
    · apply (cancel_mono (SSet.horn (n + 1) 0).ι).1
      dsimp only [hornZeroLeftContraction]
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      ext U p; apply SSet.stdSimplex.ext; intro i
      have hp0 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 :=
        Fin.ext (Nat.lt_one_iff.mp ((SSet.stdSimplex.objEquiv p.1).toOrderHom i).isLt)
      change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 0 then 0 else _) = _
      rw [hp0]; rfl
    · apply (cancel_mono (SSet.horn (n + 1) 0).ι).1
      dsimp only [hornZeroLeftContraction]
      rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc, hornZeroVertexZero_comp_ι]
      ext U p; apply SSet.stdSimplex.ext; intro i
      change (if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then 0 else 0) = 0
      simp
  -- 3. Compare via pullback pasting + 2-of-3 on `allEdgesRelativePrecomp`.
  let iso0 : pullback (simplexVertexZero n) q ≅ pullback (hornZeroVertexZero n) qΛ :=
    { hom := pullback.lift (pullback.fst (simplexVertexZero n) q)
        (pullback.lift (pullback.fst (simplexVertexZero n) q ≫ hornZeroVertexZero n)
          (pullback.snd (simplexVertexZero n) q)
          (by rw [Category.assoc, hornZeroVertexZero_comp_ι]; exact pullback.condition))
        (by simp [qΛ])
      inv := pullback.lift (pullback.fst (hornZeroVertexZero n) qΛ)
        (pullback.snd (hornZeroVertexZero n) qΛ ≫ pullback.snd (SSet.horn (n + 1) 0).ι q)
        (by
          rw [← hornZeroVertexZero_comp_ι, ← Category.assoc, pullback.condition, Category.assoc]
          exact congrArg (pullback.snd (hornZeroVertexZero n) qΛ ≫ ·)
            (pullback.condition (f := (SSet.horn (n + 1) 0).ι) (g := q)))
      hom_inv_id := by apply pullback.hom_ext <;> simp [qΛ]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [qΛ]
        · apply pullback.hom_ext <;> simp [qΛ, pullback.condition] }
  have hfac : pullback.snd (simplexVertexZero n) q =
      iso0.hom ≫ pullback.snd (hornZeroVertexZero n) qΛ ≫
        pullback.snd (SSet.horn (n + 1) 0).ι q := by
    simp [iso0]
  have hEqFull : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (simplexVertexZero n) q)) (WY := allEdges E)
        (pullback.snd (simplexVertexZero n) q) (fun _ _ ↦ trivial) Q) := by
    convert allEdges_precomp_isBicategoricalEquivalence_of_leftAnodyne
      (pullback.snd (simplexVertexZero n) q) hFull Q using 1
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (allEdgesRelativePrecomp_eq_ofMarking _ Q).symm
  have hEqHorn : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (hornZeroVertexZero n) qΛ))
        (WY := allEdges (pullback (SSet.horn (n + 1) 0).ι q))
        (pullback.snd (hornZeroVertexZero n) qΛ) (fun _ _ ↦ trivial) Q) := by
    convert allEdges_precomp_isBicategoricalEquivalence_of_leftAnodyne
      (pullback.snd (hornZeroVertexZero n) qΛ) hHorn Q using 1
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (allEdgesRelativePrecomp_eq_ofMarking _ Q).symm
  let iso0Rel :
      relativeInternalHomQCat (allEdges (pullback (hornZeroVertexZero n) qΛ)) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) ≅
      relativeInternalHomQCat (allEdges (pullback (simplexVertexZero n) q)) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) :=
    { hom := relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (simplexVertexZero n) q))
        (WY := allEdges (pullback (hornZeroVertexZero n) qΛ)) iso0.hom (fun _ _ ↦ trivial) Q
      inv := relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (hornZeroVertexZero n) qΛ))
        (WY := allEdges (pullback (simplexVertexZero n) q)) iso0.inv (fun _ _ ↦ trivial) Q
      hom_inv_id := by
        rw [relativeInternalHomPrecompQCatOfMarking_comp]
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom (allEdges _) Q.obj).ι).1
        dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
        rw [relativeInternalHomPrecompOfMarking_comp_ι, iso0.inv_hom_id]
        unfold internalHomPrecomp; simp
      inv_hom_id := by
        rw [relativeInternalHomPrecompQCatOfMarking_comp]
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom (allEdges _) Q.obj).ι).1
        dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
        rw [relativeInternalHomPrecompOfMarking_comp_ι, iso0.hom_inv_id]
        unfold internalHomPrecomp; simp }
  have hEqIso0 : IsBicategoricalEquivalence iso0Rel.hom :=
    isBicategoricalEquivalence_of_monomorphisms_rlp iso0Rel.hom (by
      intro A B f _
      constructor
      intro u v sq
      refine ⟨⟨{
        l := v ≫ iso0Rel.inv.hom
        fac_left := by
          rw [← Category.assoc, ← sq.w, Category.assoc]
          have hhi : iso0Rel.hom.hom ≫ iso0Rel.inv.hom = 𝟙 _ :=
            congrArg (fun f ↦ f.hom) iso0Rel.hom_inv_id
          rw [hhi, Category.comp_id]
        fac_right := by
          rw [Category.assoc]
          have hih : iso0Rel.inv.hom ≫ iso0Rel.hom.hom = 𝟙 _ :=
            congrArg (fun f ↦ f.hom) iso0Rel.inv_hom_id
          rw [hih, Category.comp_id]
      }⟩⟩)
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (SSet.horn (n + 1) 0).ι q)) (WY := allEdges E)
          (pullback.snd (SSet.horn (n + 1) 0).ι q) (fun _ _ ↦ trivial) Q ≫
        (relativeInternalHomPrecompQCatOfMarking
            (WX := allEdges (pullback (hornZeroVertexZero n) qΛ))
            (WY := allEdges (pullback (SSet.horn (n + 1) 0).ι q))
            (pullback.snd (hornZeroVertexZero n) qΛ) (fun _ _ ↦ trivial) Q ≫
          iso0Rel.hom) =
      relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (simplexVertexZero n) q)) (WY := allEdges E)
        (pullback.snd (simplexVertexZero n) q) (fun _ _ ↦ trivial) Q := by
    dsimp only [iso0Rel]
    rw [relativeInternalHomPrecompQCatOfMarking_comp, relativeInternalHomPrecompQCatOfMarking_comp]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges _) Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι]
    rw [Category.assoc, ← hfac]
  have hEqMain : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (SSet.horn (n + 1) 0).ι q)) (WY := allEdges E)
        (pullback.snd (SSet.horn (n + 1) 0).ι q) (fun _ _ ↦ trivial) Q) :=
    IsBicategoricalEquivalence.of_comp_right (hEqHorn.comp hEqIso0) (hcomp.symm ▸ hEqFull)
  have : Mono (pullback.snd (SSet.horn (n + 1) 0).ι q) := pullback.snd_of_mono
  exact allEdgesRelativePrecomp_mem_monomorphisms_rlp_of_isBicategoricalEquivalence _ Q hEqMain

private lemma edgeIsEquivalence_of_edge_eq_drd {Q : SSet.{u}} {a b c d : Q _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₂) :
    EdgeIsEquivalence e₁ := by
  have hsrc : a = c := by rw [← e₁.src_eq, h, e₂.src_eq]
  have htgt : b = d := by rw [← e₁.tgt_eq, h, e₂.tgt_eq]
  subst hsrc; subst htgt
  have heq : e₁ = e₂ := by cases e₁; cases e₂; cases h; rfl
  rwa [heq]

/-- For any `RightFibration q : E ⟶ Δ[n + 2]` and inner horn `0 < k < n + 2`,
any functor `F : E ⟶ Q.obj` sending all edges of `pullback (Λ[n + 2, k]).ι q` to equivalences
in `Q.obj` automatically sends all edges of `E` to equivalences in `Q.obj`. -/
private lemma rightFibration_innerHorn_invertsAllEdges_of_restriction
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    {E : SSet.{u}} (q : E ⟶ (Δ[n + 2] : SSet.{u})) [RightFibration q]
    (Q : SSet.QCat.{u}) (F : E ⟶ Q.obj)
    (hF : InvertsMarkedEdges (allEdges (pullback (SSet.horn (n + 2) k).ι q))
      (pullback.snd (SSet.horn (n + 2) k).ι q ≫ F)) :
    InvertsMarkedEdges (allEdges E) F := by
  intro e _
  let qe : (Δ[n + 2] : SSet.{u}) _⦋1⦌ := q.app (op ⦋1⦌) e
  by_cases hmem : qe ∈ (SSet.horn (n + 2) k : SSet.Subcomplex (Δ[n + 2] : SSet.{u})).obj (op ⦋1⦌)
  · -- Case 1: `q(e)` already lies in `Λ[n + 2, k]`, so `e` lifts to `pullback (Λ[n + 2, k]).ι q`.
    let ePb : (pullback (SSet.horn (n + 2) k).ι q) _⦋1⦌ :=
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm (⟨qe, hmem⟩ : (Λ[n + 2, k] : SSet.{u}) _⦋1⦌))
        (SSet.yonedaEquiv.symm e) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl))
    have hePb : (pullback.snd (SSet.horn (n + 2) k).ι q).app (op ⦋1⦌) ePb = e := by
      dsimp only [ePb]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have h1 := hF ePb trivial
    have heq : ((SSet.Edge.mk' e).map F).edge =
        ((SSet.Edge.mk' ePb).map (pullback.snd (SSet.horn (n + 2) k).ι q ≫ F)).edge := by
      change F.app (op ⦋1⦌) e = (pullback.snd _ q ≫ F).app (op ⦋1⦌) ePb
      rw [NatTrans.comp_app, types_comp_apply, hePb]
    exact edgeIsEquivalence_of_edge_eq_drd heq h1
  · -- Case 2: `q(e) ∉ Λ[n + 2, k]`, so every `m ≠ k` is in `range (q(e))`, forcing `n = 0`,
    -- `k = 1`, and `q(e) = (0 → 2)`. Fill `Λ[2, 2]` along `q` and apply 2-of-3 in `Q.obj`.
    have hall : ∀ m : Fin (n + 3), m ≠ k →
        m ∈ Set.range (SSet.stdSimplex.objEquiv qe).toOrderHom := by
      intro m hmk
      by_contra hnot
      exact hmem ((SSet.mem_horn_iff_notMem_range qe k).2 ⟨m, hmk, hnot⟩)
    have hk0_val : 0 < k.val := hk0
    have hkn_val : k.val < n + 2 := hkn
    have h0_mem := hall 0 (by intro h; exact absurd (congrArg Fin.val h) (by simp; omega))
    have hlast_mem := hall (Fin.last (n + 2)) (by
      intro h; have := congrArg Fin.val h; simp at this; omega)
    have hqe0 : (SSet.stdSimplex.objEquiv qe).toOrderHom 0 = 0 := by
      obtain ⟨i, hi⟩ := h0_mem
      have hle := (SSet.stdSimplex.objEquiv qe).toOrderHom.monotone (Fin.zero_le i)
      rw [hi] at hle
      exact Fin.le_zero_iff.mp hle
    have hqe1 : (SSet.stdSimplex.objEquiv qe).toOrderHom 1 = Fin.last (n + 2) := by
      obtain ⟨i, hi⟩ := hlast_mem
      have hle := (SSet.stdSimplex.objEquiv qe).toOrderHom.monotone (Fin.le_last i)
      rw [hi] at hle
      exact Fin.le_antisymm (Fin.le_last _) hle
    have hn0 : n = 0 := by
      by_contra hne
      -- Pick `m ∈ Fin (n + 3)` distinct from `0`, `k`, and `Fin.last (n + 2)`.
      have hmk : ∃ m : Fin (n + 3), m ≠ k ∧ m ≠ 0 ∧ m ≠ Fin.last (n + 2) := by
        by_cases hk1 : k.val = 1
        · refine ⟨⟨2, by omega⟩, ?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp at this; omega
          · intro h; have := congrArg Fin.val h; simp at this
          · intro h; have := congrArg Fin.val h; simp at this; omega
        · refine ⟨⟨1, by omega⟩, ?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp at this; omega
          · intro h; have := congrArg Fin.val h; simp at this
          · intro h; have := congrArg Fin.val h; simp at this
      obtain ⟨m, hmk, hm0, hmlast⟩ := hmk
      obtain ⟨i, hi⟩ := hall m hmk
      fin_cases i
      · exact hm0 (hi.symm.trans hqe0)
      · exact hmlast (hi.symm.trans hqe1)
    subst hn0
    have hk1 : k = 1 := by
      fin_cases k
      · exact absurd hk0 (by decide)
      · rfl
      · exact absurd hkn (by decide)
    subst hk1
    -- Lift the edge `uBase : 1 → 2` in `Δ[2]` ending at `E.δ 0 e` along `RightFibration q`.
    let uBase : (Δ[2] : SSet.{u}) _⦋1⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3))
    have hqe_tgt : (Δ[2] : SSet.{u}).δ (0 : Fin 2) uBase = q.app (op ⦋0⦌) (E.δ (0 : Fin 2) e) := by
      change (Δ[2] : SSet.{u}).δ (0 : Fin 2) uBase =
        q.app (op ⦋0⦌) (E.map (SimplexCategory.δ (0 : Fin 2)).op e)
      rw [NatTrans.naturality_apply q (SimplexCategory.δ (0 : Fin 2)).op e]
      apply SSet.stdSimplex.ext; intro i
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi0
      change (2 : Fin 3) = (SSet.stdSimplex.objEquiv qe).toOrderHom 1
      exact hqe1.symm
    obtain ⟨u, hu_tgt, hu_q, _⟩ := RightFibration.exists_cartesian_lift q (E.δ (0 : Fin 2) e) uBase hqe_tgt
    -- Build the right horn `Λ[2, 2] ⟶ E` with `d_0 ↦ u` and `d_1 ↦ e` over `𝟙 Δ[2]`.
    have hhorn_lift : ∃ σ : E _⦋2⦌,
        q.app (op ⦋2⦌) σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) ∧
        E.δ (0 : Fin 3) σ = u ∧ E.δ (1 : Fin 3) σ = e := by
      have hcompat : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
          SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u := by
        apply SSet.yonedaEquiv.injective
        change E.δ (0 : Fin 2) e = E.δ (0 : Fin 2) u
        exact hu_tgt.symm
      let fHorn : (Λ[2, 2] : SSet.{u}) ⟶ E :=
        SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm u) hcompat
      have hsq_horn : CommSq fHorn (SSet.horn 2 2).ι q (𝟙 (Δ[2] : SSet.{u})) := by
        refine ⟨?_⟩
        rw [Category.comp_id]
        apply SSet.horn₂₂.isPushout.hom_ext
        · rw [← Category.assoc, SSet.horn₂₂.isPushout.inl_desc]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          apply SSet.stdSimplex.ext; intro j; fin_cases j
          · exact hqe0
          · exact hqe1
        · rw [← Category.assoc, SSet.horn₂₂.isPushout.inr_desc]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact hu_q
      have : HasLiftingProperty (SSet.horn 2 2).ι q :=
        RightFibration.hasLiftingProperty q (by decide)
      let l : (Δ[2] : SSet.{u}) ⟶ E := hsq_horn.lift
      refine ⟨SSet.yonedaEquiv l, ?_, ?_, ?_⟩
      · rw [← SSet.yonedaEquiv_comp, hsq_horn.fac_right]; rfl
      · have h0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ l = SSet.yonedaEquiv.symm u := by
          calc SSet.stdSimplex.δ (0 : Fin 3) ≫ l
              = SSet.horn₂₂.ι₁₂ ≫ (SSet.horn 2 (2 : Fin 3)).ι ≫ l := rfl
            _ = SSet.horn₂₂.ι₁₂ ≫ fHorn := by rw [hsq_horn.fac_left]
            _ = SSet.yonedaEquiv.symm u := SSet.horn₂₂.isPushout.inr_desc _ _ _
        have h0' := congrArg SSet.yonedaEquiv h0
        rw [Equiv.apply_symm_apply] at h0'
        rw [← h0']
        exact (NatTrans.naturality_apply l (SimplexCategory.δ (0 : Fin 3)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm
      · have h1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ l = SSet.yonedaEquiv.symm e := by
          calc SSet.stdSimplex.δ (1 : Fin 3) ≫ l
              = SSet.horn₂₂.ι₀₂ ≫ (SSet.horn 2 (2 : Fin 3)).ι ≫ l := rfl
            _ = SSet.horn₂₂.ι₀₂ ≫ fHorn := by rw [hsq_horn.fac_left]
            _ = SSet.yonedaEquiv.symm e := SSet.horn₂₂.isPushout.inl_desc _ _ _
        have h1' := congrArg SSet.yonedaEquiv h1
        rw [Equiv.apply_symm_apply] at h1'
        rw [← h1']
        exact (NatTrans.naturality_apply l (SimplexCategory.δ (1 : Fin 3)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm
    obtain ⟨σ, hσ_q, hσ_d0, hσ_d1⟩ := hhorn_lift
    -- Both `E.δ 2 σ` (over `0 → 1`) and `E.δ 0 σ = u` (over `1 → 2`) lie in `pullback (Λ[2, 1]).ι q`.
    have hd2_mem : q.app (op ⦋1⦌) (E.δ (2 : Fin 3) σ) ∈
        (SSet.horn 2 1 : SSet.Subcomplex (Δ[2] : SSet.{u})).obj (op ⦋1⦌) := by
      change q.app (op ⦋1⦌) (E.map (SimplexCategory.δ (2 : Fin 3)).op σ) ∈ _
      rw [NatTrans.naturality_apply q (SimplexCategory.δ (2 : Fin 3)).op σ, hσ_q]
      exact (SSet.mem_horn_iff_notMem_range _ 1).2 ⟨2, by decide, by
        rintro ⟨t, ht⟩; fin_cases t <;> exact absurd ht (by decide)⟩
    have hd0_mem : q.app (op ⦋1⦌) (E.δ (0 : Fin 3) σ) ∈
        (SSet.horn 2 1 : SSet.Subcomplex (Δ[2] : SSet.{u})).obj (op ⦋1⦌) := by
      change q.app (op ⦋1⦌) (E.map (SimplexCategory.δ (0 : Fin 3)).op σ) ∈ _
      rw [NatTrans.naturality_apply q (SimplexCategory.δ (0 : Fin 3)).op σ, hσ_q]
      exact (SSet.mem_horn_iff_notMem_range _ 1).2 ⟨0, by decide, by
        rintro ⟨t, ht⟩; fin_cases t <;> exact absurd ht (by decide)⟩
    have lift_eq : ∀ (x : E _⦋1⦌),
        q.app (op ⦋1⦌) x ∈ (SSet.horn 2 1 : SSet.Subcomplex (Δ[2] : SSet.{u})).obj (op ⦋1⦌) →
        EdgeIsEquivalence ((SSet.Edge.mk' x).map F) := by
      intro x hx
      let xPb : (pullback (SSet.horn 2 1).ι q) _⦋1⦌ :=
        SSet.yonedaEquiv (pullback.lift
          (SSet.yonedaEquiv.symm (⟨q.app (op ⦋1⦌) x, hx⟩ : (Λ[2, 1] : SSet.{u}) _⦋1⦌))
          (SSet.yonedaEquiv.symm x) (by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rfl))
      have hxPb : (pullback.snd (SSet.horn 2 1).ι q).app (op ⦋1⦌) xPb = x := by
        dsimp only [xPb]
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
      have h1 := hF xPb trivial
      have heq : ((SSet.Edge.mk' x).map F).edge =
          ((SSet.Edge.mk' xPb).map (pullback.snd (SSet.horn 2 1).ι q ≫ F)).edge := by
        change F.app (op ⦋1⦌) x = (pullback.snd _ q ≫ F).app (op ⦋1⦌) xPb
        rw [NatTrans.comp_app, types_comp_apply, hxPb]
      exact edgeIsEquivalence_of_edge_eq_drd heq h1
    have hd2_eq : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ 2 (F.app (op ⦋2⦌) σ))) := by
      have heq : (SSet.Edge.mk' (Q.obj.δ 2 (F.app (op ⦋2⦌) σ))).edge =
          ((SSet.Edge.mk' (E.δ 2 σ)).map F).edge :=
        (NatTrans.naturality_apply F (SimplexCategory.δ (2 : Fin 3)).op σ).symm
      exact edgeIsEquivalence_of_edge_eq_drd heq (lift_eq _ hd2_mem)
    have hd0_eq : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ 0 (F.app (op ⦋2⦌) σ))) := by
      have heq : (SSet.Edge.mk' (Q.obj.δ 0 (F.app (op ⦋2⦌) σ))).edge =
          ((SSet.Edge.mk' (E.δ 0 σ)).map F).edge :=
        (NatTrans.naturality_apply F (SimplexCategory.δ (0 : Fin 3)).op σ).symm
      exact edgeIsEquivalence_of_edge_eq_drd heq (lift_eq _ hd0_mem)
    have hd1_eq := (UnderSliceLeftRoofFibration.edgeIsEquivalence_twoOfThree
      (F.app (op ⦋2⦌) σ)).1 hd2_eq hd0_eq
    have heq : ((SSet.Edge.mk' e).map F).edge =
        (SSet.Edge.mk' (Q.obj.δ 1 (F.app (op ⦋2⦌) σ))).edge := by
      rw [← hσ_d1]
      exact NatTrans.naturality_apply F (SimplexCategory.δ (1 : Fin 3)).op σ
    exact edgeIsEquivalence_of_edge_eq_drd heq hd1_eq

/-- For any `RightFibration q : E ⟶ Δ[n + 2]` and inner horn `0 < k < n + 2`, pulling back
`Λ[n + 2, k] ↪ Δ[n + 2]` along `q` induces a trivial Kan fibration on `allEdgesRelativePrecomp`. -/
theorem rightFibration_innerHorn_pullback_allEdges_mem_monomorphisms_rlp
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    {E : SSet.{u}} (q : E ⟶ (Δ[n + 2] : SSet.{u})) [RightFibration q]
    (Q : SSet.QCat.{u}) :
    (monomorphisms SSet.{u}).rlp
      (allEdgesRelativePrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) := by
  have : Mono (pullback.snd (SSet.horn (n + 2) k).ι q) := pullback.snd_of_mono
  have hAmbIso : QCatIsofibration (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    qcatIsofibration_functorQCatRestriction _ Q
  have hAmbEq := simplex_horn_pullback_cartesianFibration_isBicategoricalEquivalence n k hk0 hkn q
    (fun e y hy ↦ by
      obtain ⟨u, hu_d0, hu_q, hu_cart⟩ := RightFibration.exists_cartesian_lift q y e hy.symm
      exact ⟨u, hu_q, hu_d0, hu_cart⟩) Q
  have hAmbRLP : (monomorphisms SSet.{u}).rlp
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    monomorphisms_rlp_of_qcatIsofibration_and_isBicategoricalEquivalence _ hAmbIso hAmbEq
  intro A B i hi
  constructor
  intro u v sq
  have hsq_amb : CommSq
      (u ≫ (relativeInternalHom (allEdges E) Q.obj).ι) i
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj)
      (v ≫ (relativeInternalHom (allEdges (pullback (SSet.horn (n + 2) k).ι q)) Q.obj).ι) := by
    refine ⟨?_⟩
    rw [Category.assoc, ← allEdgesRelativePrecomp_comp_ι, ← Category.assoc, sq.w, Category.assoc]
  have : HasLiftingProperty i (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    hAmbRLP i hi
  let l_amb : B ⟶ (ihom E).obj Q.obj := hsq_amb.lift
  have hl_range : SSet.Subcomplex.range l_amb ≤ relativeInternalHom (allEdges E) Q.obj := by
    rintro U _ ⟨s, rfl⟩
    refine (mem_fullSubcomplexOnVertices_iff _ _ _).2 fun idx ↦ ?_
    refine rightFibration_innerHorn_invertsAllEdges_of_restriction n k hk0 hkn q Q
      (internalHomVertexMap E Q.obj (((ihom E).obj Q.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop idx).op (l_amb.app U s))) ?_
    intro ePb _
    have hnat := NatTrans.naturality_apply
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj)
      (SimplexCategory.const ⦋0⦌ U.unop idx).op (l_amb.app U s)
    have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app hsq_amb.fac_right U) s
    have hv_mem := (v.app U s).2
    have hres := (mem_fullSubcomplexOnVertices_iff _ _ _).1 hv_mem idx ePb trivial
    have hv_eq : internalHomVertexMap (pullback (SSet.horn (n + 2) k).ι q) Q.obj
        (((ihom (pullback (SSet.horn (n + 2) k).ι q)).obj Q.obj).map
          (SimplexCategory.const ⦋0⦌ U.unop idx).op (v.app U s).1) =
        pullback.snd (SSet.horn (n + 2) k).ι q ≫
          internalHomVertexMap E Q.obj (((ihom E).obj Q.obj).map
            (SimplexCategory.const ⦋0⦌ U.unop idx).op (l_amb.app U s)) := by
      rw [← internalHomVertexMap_precomp]
      congr 1
      rw [hnat]
      exact congrArg (((ihom _).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop idx).op) hfac.symm
    rwa [← hv_eq]
  let l : B ⟶ (relativeInternalHom (allEdges E) Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift l_amb hl_range
  refine ⟨⟨{
    l := l
    fac_left := by
      apply (cancel_mono (relativeInternalHom (allEdges E) Q.obj).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact hsq_amb.fac_left
    fac_right := by
      apply (cancel_mono (relativeInternalHom (allEdges (pullback (SSet.horn (n + 2) k).ι q)) Q.obj).ι).1
      rw [Category.assoc, allEdgesRelativePrecomp_comp_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
      exact hsq_amb.fac_right
  }⟩⟩

/-- **Dependent-Product Left Fibration Theorem**: for any `RightFibration p : E ⟶ B`,
quasicategory `Q`, and `m : ℕ`, the induced map
`pStarProdMap p (qcatPointwiseCoreRestriction (∂Δ[m]).ι)` is a `LeftFibration`. -/
instance pStarProdMap_qcatPointwiseCore_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] (Q : SSet.QCat.{u}) (m : ℕ) :
    LeftFibration
      (pStarProdMap p (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι)) := by
  refine ⟨fun A B' i hi ↦ ?_⟩
  cases hi with
  | intro k hkn =>
      rename_i n
      refine hasLiftingProperty_pStarProdMap_of_pullback p _ (SSet.horn (n + 1) k).ι fun g ↦ ?_
      have : RightFibration (pullback.fst g p) :=
        rightFibration_of_isPullback (IsPullback.of_hasPullback g p)
      rw [hasLiftingProperty_qcatPointwiseCore_iff_allEdgesRelativePrecomp]
      by_cases hk0 : k = 0
      · subst hk0
        exact rightFibration_leftOuterHorn_pullback_allEdges_mem_monomorphisms_rlp n
          (pullback.fst g p) Q (SSet.boundary.{u} m).ι (monomorphisms.infer_property _)
      · cases n with
        | zero =>
            exfalso
            fin_cases k
            · exact hk0 rfl
            · exact absurd hkn (by decide)
        | succ n' =>
            have hk0' : (0 : Fin (n' + 3)) < k := by
              rw [Fin.lt_def]; exact Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
            exact rightFibration_innerHorn_pullback_allEdges_mem_monomorphisms_rlp n' k hk0' hkn
              (pullback.fst g p) Q (SSet.boundary.{u} m).ι (monomorphisms.infer_property _)

/-- **Smoothness of Every `RightFibration` (Cisinski 4.1.2 / Lurie HTT 4.1.2.15)**:
pulling back any `leftAnodyneExtensions` morphism `j : X ⟶ Y` (over `g : Y ⟶ B`) along any
`RightFibration p : E ⟶ B` yields a trivial Kan fibration on `allEdgesRelativePrecomp` for
every quasicategory `Q`. -/
theorem rightFibration_smooth_leftAnodyne_allEdges_mem_monomorphisms_rlp
    {E B X Y : SSet.{u}} (p : E ⟶ B) [RightFibration p]
    {j : X ⟶ Y} (hj : leftAnodyneExtensions j) (g : Y ⟶ B) (Q : SSet.QCat.{u}) :
    (monomorphisms SSet.{u}).rlp
      (allEdgesRelativePrecomp
        (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition)) Q.obj) := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro m
  rw [← hasLiftingProperty_qcatPointwiseCore_iff_allEdgesRelativePrecomp]
  have : HasLiftingProperty j
      (pStarProdMap p (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι)) :=
    leftAnodyneExtensions_hasLiftingProperty hj
  exact hasLiftingProperty_pullback_of_pStarProdMap p _ j g

/-- **Smoothness of Every `RightFibration` (`allEdges`-`IsWLocalizationEquivalence` form)**:
pulling back any `leftAnodyneExtensions` morphism `j : X ⟶ Y` along any `RightFibration p : E ⟶ B`
is an `allEdges`-`IsWLocalizationEquivalence`. -/
theorem rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
    {E B X Y : SSet.{u}} (p : E ⟶ B) [RightFibration p]
    {j : X ⟶ Y} (hj : leftAnodyneExtensions j) (g : Y ⟶ B) :
    IsWLocalizationEquivalence
      (allEdges (pullback (j ≫ g) p)) (allEdges (pullback g p))
      (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
        (by rw [Category.assoc]; exact pullback.condition))
      (fun _ _ ↦ trivial) := by
  intro Q
  have hrlp := rightFibration_smooth_leftAnodyne_allEdges_mem_monomorphisms_rlp p hj g Q
  have hEq := isBicategoricalEquivalence_of_monomorphisms_rlp
    (ObjectProperty.homMk
      (allEdgesRelativePrecomp
        (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition)) Q.obj) :
      relativeInternalHomQCat (allEdges (pullback g p)) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _) ⟶
      relativeInternalHomQCat (allEdges (pullback (j ≫ g) p)) Q.obj
        (relativeInternalHom_quasicategory_of_quasicategory _))
    hrlp
  convert hEq using 1
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact (allEdgesRelativePrecomp_eq_ofMarking _ Q).symm

/-- **Specialization to `overSliceEdgeSourceProjection A.obj b`** (discharges `hPull` in
`underSliceLeftRoof_hfib_of_smooth_pullback_and_descent` unconditionally):
pulling back any `leftAnodyneExtensions` morphism `j : X ⟶ Y` over `A.obj` (`j ≫ pY = pX`)
along `overSliceEdgeSourceProjection A.obj b` is an `allEdges`-`IsWLocalizationEquivalence`. -/
theorem overSliceEdgeSourceProjection_pullback_leftAnodyne_isWLocalizationEquivalence
    {A : SSet.QCat.{u}} (b : A.obj _⦋0⦌) {X Y : SSet.{u}}
    (pX : X ⟶ A.obj) (pY : Y ⟶ A.obj) (j : X ⟶ Y) (hjp : j ≫ pY = pX)
    (hj : leftAnodyneExtensions j) :
    IsWLocalizationEquivalence
      (allEdges (pullback (overSliceEdgeSourceProjection A.obj b) pX))
      (allEdges (pullback (overSliceEdgeSourceProjection A.obj b) pY))
      (pullback.lift
        (pullback.fst (overSliceEdgeSourceProjection A.obj b) pX)
        (pullback.snd (overSliceEdgeSourceProjection A.obj b) pX ≫ j)
        (by rw [Category.assoc, hjp, pullback.condition]))
      (fun _ _ ↦ trivial) := by
  have : RightFibration (overSliceEdgeSourceProjection A.obj b) :=
    rightFibration_overSliceEdgeSourceProjection A.obj b
  subst hjp
  have hSmooth := rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
    (overSliceEdgeSourceProjection A.obj b) hj pY
  -- Swap pullback factors `(overSlice ×_A X) ≅ (X ×_A overSlice)` and `(overSlice ×_A Y) ≅ (Y ×_A overSlice)`.
  let eX := pullbackSymmetry (overSliceEdgeSourceProjection A.obj b) (j ≫ pY)
  let eY := pullbackSymmetry (overSliceEdgeSourceProjection A.obj b) pY
  intro Q
  have hcomm :
      pullback.lift
          (pullback.fst (overSliceEdgeSourceProjection A.obj b) (j ≫ pY))
          (pullback.snd (overSliceEdgeSourceProjection A.obj b) (j ≫ pY) ≫ j)
          (by rw [Category.assoc, pullback.condition]) =
      eX.hom ≫
        pullback.lift (pullback.fst (j ≫ pY) (overSliceEdgeSourceProjection A.obj b) ≫ j)
          (pullback.snd (j ≫ pY) (overSliceEdgeSourceProjection A.obj b))
          (by rw [Category.assoc]; exact pullback.condition) ≫ eY.inv := by
    apply pullback.hom_ext <;> simp [eX, eY]
  have hIsoOfIso : ∀ {U V : SSet.{u}} (e : U ≅ V),
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges U) (WY := allEdges V) e.hom (fun _ _ ↦ trivial) Q) := by
    intro U V e
    refine isBicategoricalEquivalence_of_monomorphisms_rlp _ fun C D f _ ↦ ⟨fun {u v} sq ↦ ?_⟩
    let invM := (relativeInternalHomPrecompQCatOfMarking
      (WX := allEdges V) (WY := allEdges U) e.inv (fun _ _ ↦ trivial) Q).hom
    have hhi : (relativeInternalHomPrecompQCatOfMarking e.hom (fun _ _ ↦ trivial) Q).hom ≫ invM = 𝟙 _ := by
      apply (cancel_mono (relativeInternalHom (allEdges V) Q.obj).ι).1
      change (relativeInternalHomPrecompOfMarking e.hom (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompOfMarking e.inv (fun _ _ ↦ trivial) Q) ≫ _ = _
      rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
        relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp,
        e.inv_hom_id]
      unfold internalHomPrecomp; simp
    have hih : invM ≫ (relativeInternalHomPrecompQCatOfMarking e.hom (fun _ _ ↦ trivial) Q).hom = 𝟙 _ := by
      apply (cancel_mono (relativeInternalHom (allEdges U) Q.obj).ι).1
      change (relativeInternalHomPrecompOfMarking e.inv (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompOfMarking e.hom (fun _ _ ↦ trivial) Q) ≫ _ = _
      rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
        relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp,
        e.hom_inv_id]
      unfold internalHomPrecomp; simp
    refine ⟨⟨{
      l := v ≫ invM
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, hhi, Category.comp_id]
      fac_right := by rw [Category.assoc, hih, Category.comp_id]
    }⟩⟩
  have hIsoX : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (overSliceEdgeSourceProjection A.obj b) (j ≫ pY)))
        (WY := allEdges (pullback (j ≫ pY) (overSliceEdgeSourceProjection A.obj b)))
        eX.hom (fun _ _ ↦ trivial) Q) := hIsoOfIso eX
  have hIsoY : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback pY (overSliceEdgeSourceProjection A.obj b)))
        (WY := allEdges (pullback (overSliceEdgeSourceProjection A.obj b) pY))
        eY.inv (fun _ _ ↦ trivial) Q) := hIsoOfIso eY.symm
  have hfacQ :
      relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback pY (overSliceEdgeSourceProjection A.obj b)))
          (WY := allEdges (pullback (overSliceEdgeSourceProjection A.obj b) pY))
          eY.inv (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (j ≫ pY) (overSliceEdgeSourceProjection A.obj b)))
          (WY := allEdges (pullback pY (overSliceEdgeSourceProjection A.obj b)))
          (pullback.lift (pullback.fst (j ≫ pY) (overSliceEdgeSourceProjection A.obj b) ≫ j)
            (pullback.snd (j ≫ pY) (overSliceEdgeSourceProjection A.obj b))
            (by rw [Category.assoc]; exact pullback.condition)) (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (overSliceEdgeSourceProjection A.obj b) (j ≫ pY)))
          (WY := allEdges (pullback (j ≫ pY) (overSliceEdgeSourceProjection A.obj b)))
          eX.hom (fun _ _ ↦ trivial) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (overSliceEdgeSourceProjection A.obj b) (j ≫ pY)))
        (WY := allEdges (pullback (overSliceEdgeSourceProjection A.obj b) pY))
        (pullback.lift
          (pullback.fst (overSliceEdgeSourceProjection A.obj b) (j ≫ pY))
          (pullback.snd (overSliceEdgeSourceProjection A.obj b) (j ≫ pY) ≫ j)
          (by rw [Category.assoc, pullback.condition])) (fun _ _ ↦ trivial) Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp, relativeInternalHomPrecompQCatOfMarking_comp]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges _) Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι]
    rw [Category.assoc, ← hcomm]
  rw [← hfacQ]
  exact hIsoY.comp ((hSmooth Q).comp hIsoX)

/-! ### 2c. Properness of Every `LeftFibration` via `SSet.opFunctor` Duality -/

/-- Helper: if `opQCatMap f` is a bicategorical equivalence, then `f` is a bicategorical
equivalence (by applying `isBicategoricalEquivalence_opQCatMap` a second time and canceling
`SSet.opFunctorCompOpFunctorIso`). -/
private lemma isBicategoricalEquivalence_of_opQCatMap_drd
    {X Y : SSet.QCat.{u}} {f : X ⟶ Y}
    (hOp : IsBicategoricalEquivalence (opQCatMap f)) :
    IsBicategoricalEquivalence f := by
  have hOp2 : IsBicategoricalEquivalence (opQCatMap (opQCatMap f)) :=
    isBicategoricalEquivalence_opQCatMap hOp
  let eX : opQCat (opQCat X) ≅ X :=
    ObjectProperty.isoMk _ (SSet.opFunctorCompOpFunctorIso.app X.obj)
  let eY : opQCat (opQCat Y) ≅ Y :=
    ObjectProperty.isoMk _ (SSet.opFunctorCompOpFunctorIso.app Y.obj)
  have hcomm : f = eX.inv ≫ opQCatMap (opQCatMap f) ≫ eY.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change f.hom = (SSet.opFunctorCompOpFunctorIso.app X.obj).inv ≫
      SSet.opFunctor.map (SSet.opFunctor.map f.hom) ≫
        (SSet.opFunctorCompOpFunctorIso.app Y.obj).hom
    have hnat := (SSet.opFunctorCompOpFunctorIso.hom.naturality f.hom).symm
    calc f.hom
        = (SSet.opFunctorCompOpFunctorIso.app X.obj).inv ≫
            (SSet.opFunctorCompOpFunctorIso.app X.obj).hom ≫ f.hom := by simp
      _ = (SSet.opFunctorCompOpFunctorIso.app X.obj).inv ≫
            SSet.opFunctor.map (SSet.opFunctor.map f.hom) ≫
              (SSet.opFunctorCompOpFunctorIso.app Y.obj).hom := by
          exact congrArg ((SSet.opFunctorCompOpFunctorIso.app X.obj).inv ≫ ·) hnat
  rw [hcomm]
  exact (isBicategoricalEquivalence_of_qcatIso eX.symm).comp
    (hOp2.comp (isBicategoricalEquivalence_of_qcatIso eY))

/-- Any isomorphism of simplicial sets is an `allEdges`-`IsWLocalizationEquivalence`. -/
lemma isWLocalizationEquivalence_allEdges_of_iso {U V : SSet.{u}} (e : U ≅ V) :
    IsWLocalizationEquivalence (allEdges U) (allEdges V) e.hom (fun _ _ ↦ trivial) := by
  intro Q
  refine isBicategoricalEquivalence_of_monomorphisms_rlp _ fun C D f _ ↦ ⟨fun {u v} sq ↦ ?_⟩
  let invM := (relativeInternalHomPrecompQCatOfMarking
    (WX := allEdges V) (WY := allEdges U) e.inv (fun _ _ ↦ trivial) Q).hom
  have hhi : (relativeInternalHomPrecompQCatOfMarking e.hom (fun _ _ ↦ trivial) Q).hom ≫ invM = 𝟙 _ := by
    apply (cancel_mono (relativeInternalHom (allEdges V) Q.obj).ι).1
    change (relativeInternalHomPrecompOfMarking e.hom (fun _ _ ↦ trivial) Q ≫
      relativeInternalHomPrecompOfMarking e.inv (fun _ _ ↦ trivial) Q) ≫ _ = _
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp,
      e.inv_hom_id]
    unfold internalHomPrecomp; simp
  have hih : invM ≫ (relativeInternalHomPrecompQCatOfMarking e.hom (fun _ _ ↦ trivial) Q).hom = 𝟙 _ := by
    apply (cancel_mono (relativeInternalHom (allEdges U) Q.obj).ι).1
    change (relativeInternalHomPrecompOfMarking e.inv (fun _ _ ↦ trivial) Q ≫
      relativeInternalHomPrecompOfMarking e.hom (fun _ _ ↦ trivial) Q) ≫ _ = _
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, internalHomPrecomp_comp,
      e.hom_inv_id]
    unfold internalHomPrecomp; simp
  refine ⟨⟨{
    l := v ≫ invM
    fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, hhi, Category.comp_id]
    fac_right := by rw [Category.assoc, hih, Category.comp_id]
  }⟩⟩

/-- Simplicial opposite duality for `allEdges`-`IsWLocalizationEquivalence`:
if `SSet.opFunctor.map f : X.op ⟶ Y.op` is an `allEdges`-`IsWLocalizationEquivalence`,
then `f : X ⟶ Y` is an `allEdges`-`IsWLocalizationEquivalence`. -/
lemma isWLocalizationEquivalence_allEdges_of_op
    {X Y : SSet.{u}} {f : X ⟶ Y}
    (hOp : IsWLocalizationEquivalence (allEdges X.op) (allEdges Y.op)
      (SSet.opFunctor.map f) (fun _ _ ↦ trivial)) :
    IsWLocalizationEquivalence (allEdges X) (allEdges Y) f (fun _ _ ↦ trivial) := by
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have hOpQ : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges X.op) (WY := allEdges Y.op)
        (SSet.opFunctor.map f) (fun _ _ ↦ trivial) (opQCat Q)) := hOp (opQCat Q)
  -- Note `opEdgeMarking (allEdges Z) = allEdges Z.op` definitionally.
  have : SSet.Quasicategory (opQCat Q).obj := (opQCat Q).property
  have hQX : SSet.Quasicategory (relativeInternalHom (allEdges X) Q.obj) :=
    @relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property (allEdges X)
  have hQXop : SSet.Quasicategory (relativeInternalHom (allEdges X.op) (opQCat Q).obj) :=
    @relativeInternalHom_quasicategory_of_quasicategory X.op (opQCat Q).obj (opQCat Q).property (allEdges X.op)
  have hQY : SSet.Quasicategory (relativeInternalHom (allEdges Y) Q.obj) :=
    @relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property (allEdges Y)
  have hQYop : SSet.Quasicategory (relativeInternalHom (allEdges Y.op) (opQCat Q).obj) :=
    @relativeInternalHom_quasicategory_of_quasicategory Y.op (opQCat Q).obj (opQCat Q).property (allEdges Y.op)
  let eX : opQCat (relativeInternalHomQCat (allEdges X) Q.obj inferInstance) ≅
      relativeInternalHomQCat (allEdges X.op) (opQCat Q).obj inferInstance :=
    ObjectProperty.isoMk _ (relativeInternalHomOpIso (allEdges X) Q.obj)
  let eY : opQCat (relativeInternalHomQCat (allEdges Y) Q.obj inferInstance) ≅
      relativeInternalHomQCat (allEdges Y.op) (opQCat Q).obj inferInstance :=
    ObjectProperty.isoMk _ (relativeInternalHomOpIso (allEdges Y) Q.obj)
  have hnat :
      opQCatMap (relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges X) (WY := allEdges Y) f (fun _ _ ↦ trivial) Q) ≫ eX.hom =
        eY.hom ≫
          relativeInternalHomPrecompQCatOfMarking
            (WX := allEdges X.op) (WY := allEdges Y.op)
            (SSet.opFunctor.map f) (fun _ _ ↦ trivial) (opQCat Q) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (opEdgeMarking (allEdges X)) Q.obj.op).ι).1
    change (SSet.opFunctor.map
          (relativeInternalHomPrecompOfMarking (WX := allEdges X) (WY := allEdges Y) f (fun _ _ ↦ trivial) Q) ≫
        (relativeInternalHomOpIso (allEdges X) Q.obj).hom) ≫
          (relativeInternalHom (opEdgeMarking (allEdges X)) Q.obj.op).ι =
      ((relativeInternalHomOpIso (allEdges Y) Q.obj).hom ≫
        relativeInternalHomPrecompOfMarking (WX := allEdges X.op) (WY := allEdges Y.op)
          (SSet.opFunctor.map f) (fun _ _ ↦ trivial) (opQCat Q)) ≫
          (relativeInternalHom (opEdgeMarking (allEdges X)) Q.obj.op).ι
    rw [Category.assoc, relativeInternalHomOpIso_hom_ι, ← Category.assoc, ← Functor.map_comp,
      relativeInternalHomPrecompOfMarking_comp_ι, Functor.map_comp, Category.assoc,
      ihomOpHom_natural_left]
    have hR : ((relativeInternalHomOpIso (allEdges Y) Q.obj).hom ≫
        relativeInternalHomPrecompOfMarking (WX := allEdges X.op) (WY := allEdges Y.op)
          (SSet.opFunctor.map f) (fun _ _ ↦ trivial) (opQCat Q)) ≫
          (relativeInternalHom (opEdgeMarking (allEdges X)) Q.obj.op).ι =
        (relativeInternalHomOpIso (allEdges Y) Q.obj).hom ≫
          (relativeInternalHom (opEdgeMarking (allEdges Y)) Q.obj.op).ι ≫
            internalHomPrecomp (SSet.opFunctor.map f) Q.obj.op := by
      rw [Category.assoc]
      congr 1
    rw [hR, ← Category.assoc, ← relativeInternalHomOpIso_hom_ι, Category.assoc]
  have hOpMapEq : IsBicategoricalEquivalence
      (opQCatMap (relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges X) (WY := allEdges Y) f (fun _ _ ↦ trivial) Q)) := by
    have hfac :
        opQCatMap (relativeInternalHomPrecompQCatOfMarking
            (WX := allEdges X) (WY := allEdges Y) f (fun _ _ ↦ trivial) Q) =
          eY.hom ≫
            relativeInternalHomPrecompQCatOfMarking
              (WX := allEdges X.op) (WY := allEdges Y.op)
              (SSet.opFunctor.map f) (fun _ _ ↦ trivial) (opQCat Q) ≫
            eX.inv := by
      rw [← Category.assoc, ← hnat, Category.assoc, eX.hom_inv_id, Category.comp_id]
    rw [hfac]
    exact (isBicategoricalEquivalence_of_qcatIso eY).comp
      (hOpQ.comp (isBicategoricalEquivalence_of_qcatIso eX.symm))
  exact isBicategoricalEquivalence_of_opQCatMap_drd hOpMapEq

/-- **Properness of Every `LeftFibration` (Cisinski 4.1.2 / 4.4.3 / Lurie HTT 4.1.2.15 dual)**:
pulling back any `rightAnodyneExtensions` morphism `j : X ⟶ Y` (over `g : Y ⟶ B`) along any
`LeftFibration p : E ⟶ B` yields an `allEdges`-`IsWLocalizationEquivalence`. -/
theorem leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
    {E B X Y : SSet.{u}} (p : E ⟶ B) [LeftFibration p]
    {j : X ⟶ Y} (hj : rightAnodyneExtensions j) (g : Y ⟶ B) :
    IsWLocalizationEquivalence
      (allEdges (pullback (j ≫ g) p))
      (allEdges (pullback g p))
      (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
        (by rw [Category.assoc]; exact pullback.condition))
      (fun _ _ ↦ trivial) := by
  have : RightFibration (SSet.opFunctor.map p) :=
    (rightFibration_iff_leftFibration_op (SSet.opFunctor.map p)).2 (by
      have hpb : IsPullback
          (SSet.opFunctorCompOpFunctorIso.app E).hom
          (SSet.opFunctor.map (SSet.opFunctor.map p))
          p (SSet.opFunctorCompOpFunctorIso.app B).hom :=
        IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
      exact leftFibration_of_isPullback hpb.flip)
  have hjOp : leftAnodyneExtensions (SSet.opFunctor.map j) :=
    (rightAnodyneExtensions_iff_leftAnodyneExtensions_op j).1 hj
  have hSmooth := rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence
    (SSet.opFunctor.map p) hjOp (SSet.opFunctor.map g)
  apply isWLocalizationEquivalence_allEdges_of_op
  -- Compare `(pullback (j ≫ g) p).op ⟶ (pullback g p).op` with the pullback in `SSet` after `opFunctor`.
  have hpbX : IsPullback
      (SSet.opFunctor.map (pullback.fst (j ≫ g) p))
      (SSet.opFunctor.map (pullback.snd (j ≫ g) p))
      (SSet.opFunctor.map j ≫ SSet.opFunctor.map g)
      (SSet.opFunctor.map p) := by
    rw [← Functor.map_comp]
    exact (IsPullback.of_hasPullback (j ≫ g) p).map SSet.opFunctor.{u}
  have hpbY : IsPullback
      (SSet.opFunctor.map (pullback.fst g p))
      (SSet.opFunctor.map (pullback.snd g p))
      (SSet.opFunctor.map g)
      (SSet.opFunctor.map p) :=
    (IsPullback.of_hasPullback g p).map SSet.opFunctor.{u}
  let eX : (pullback (j ≫ g) p).op ≅
      pullback (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p) :=
    hpbX.isoPullback
  let eY : (pullback g p).op ≅
      pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p) :=
    hpbY.isoPullback
  have hcomm :
      SSet.opFunctor.map
        (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
          (by rw [Category.assoc]; exact pullback.condition)) =
      eX.hom ≫
        pullback.lift
          (pullback.fst (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p) ≫
            SSet.opFunctor.map j)
          (pullback.snd (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p))
          (by rw [Category.assoc]; exact pullback.condition) ≫
        eY.inv := by
    apply (cancel_mono eY.hom).1
    simp only [Category.assoc, eY.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · simp only [eX, eY, Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst]
      rw [← Functor.map_comp, pullback.lift_fst, Functor.map_comp, ← Category.assoc,
        IsPullback.isoPullback_hom_fst]
    · simp only [eX, eY, Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd]
      rw [← Functor.map_comp, pullback.lift_snd]
  intro Q
  have hfacQ :
      relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p)))
          (WY := allEdges (pullback g p).op)
          eY.inv (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p)))
          (WY := allEdges (pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p)))
          (pullback.lift
            (pullback.fst (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p) ≫
              SSet.opFunctor.map j)
            (pullback.snd (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p))
            (by rw [Category.assoc]; exact pullback.condition)) (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (j ≫ g) p).op)
          (WY := allEdges (pullback (SSet.opFunctor.map j ≫ SSet.opFunctor.map g) (SSet.opFunctor.map p)))
          eX.hom (fun _ _ ↦ trivial) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (j ≫ g) p).op)
        (WY := allEdges (pullback g p).op)
        (SSet.opFunctor.map
          (pullback.lift (pullback.fst (j ≫ g) p ≫ j) (pullback.snd (j ≫ g) p)
            (by rw [Category.assoc]; exact pullback.condition))) (fun _ _ ↦ trivial) Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp, relativeInternalHomPrecompQCatOfMarking_comp]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges _) Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι]
    rw [Category.assoc, ← hcomm]
  rw [← hfacQ]
  exact (isWLocalizationEquivalence_allEdges_of_iso eY.symm Q).comp
    ((hSmooth Q).comp (isWLocalizationEquivalence_allEdges_of_iso eX Q))

/-- **Unconditional discharge of the proper pullback hypothesis for `edgeSourceFiberTarget`**:
pulling back any `rightAnodyneExtensions` morphism `j : X ⟶ Y` over `A.obj` along
`edgeSourceFiberTarget A.obj b : edgeSourceFiber A.obj b ⟶ A.obj` is an
`allEdges`-`IsWLocalizationEquivalence`. -/
theorem edgeSourceFiberTarget_pullback_rightAnodyne_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (b : A.obj _⦋0⦌) {X Y : SSet.{u}}
    (pX : X ⟶ A.obj) (pY : Y ⟶ A.obj) (j : X ⟶ Y) (hjp : j ≫ pY = pX)
    (hj : rightAnodyneExtensions j) :
    IsWLocalizationEquivalence
      (allEdges (pullback (edgeSourceFiberTarget A.obj b) pX))
      (allEdges (pullback (edgeSourceFiberTarget A.obj b) pY))
      (pullback.lift
        (pullback.fst (edgeSourceFiberTarget A.obj b) pX)
        (pullback.snd (edgeSourceFiberTarget A.obj b) pX ≫ j)
        (by rw [Category.assoc, hjp, pullback.condition]))
      (fun _ _ ↦ trivial) := by
  have : SSet.Quasicategory A.obj := A.property
  have : LeftFibration (edgeSourceFiberTarget A.obj b) := inferInstance
  subst hjp
  have hProper := leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence
    (edgeSourceFiberTarget A.obj b) hj pY
  let eX := pullbackSymmetry (edgeSourceFiberTarget A.obj b) (j ≫ pY)
  let eY := pullbackSymmetry (edgeSourceFiberTarget A.obj b) pY
  intro Q
  have hcomm :
      pullback.lift
          (pullback.fst (edgeSourceFiberTarget A.obj b) (j ≫ pY))
          (pullback.snd (edgeSourceFiberTarget A.obj b) (j ≫ pY) ≫ j)
          (by rw [Category.assoc, pullback.condition]) =
      eX.hom ≫
        pullback.lift (pullback.fst (j ≫ pY) (edgeSourceFiberTarget A.obj b) ≫ j)
          (pullback.snd (j ≫ pY) (edgeSourceFiberTarget A.obj b))
          (by rw [Category.assoc]; exact pullback.condition) ≫ eY.inv := by
    apply pullback.hom_ext <;> simp [eX, eY]
  have hfacQ :
      relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback pY (edgeSourceFiberTarget A.obj b)))
          (WY := allEdges (pullback (edgeSourceFiberTarget A.obj b) pY))
          eY.inv (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (j ≫ pY) (edgeSourceFiberTarget A.obj b)))
          (WY := allEdges (pullback pY (edgeSourceFiberTarget A.obj b)))
          (pullback.lift (pullback.fst (j ≫ pY) (edgeSourceFiberTarget A.obj b) ≫ j)
            (pullback.snd (j ≫ pY) (edgeSourceFiberTarget A.obj b))
            (by rw [Category.assoc]; exact pullback.condition)) (fun _ _ ↦ trivial) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (WX := allEdges (pullback (edgeSourceFiberTarget A.obj b) (j ≫ pY)))
          (WY := allEdges (pullback (j ≫ pY) (edgeSourceFiberTarget A.obj b)))
          eX.hom (fun _ _ ↦ trivial) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := allEdges (pullback (edgeSourceFiberTarget A.obj b) (j ≫ pY)))
        (WY := allEdges (pullback (edgeSourceFiberTarget A.obj b) pY))
        (pullback.lift
          (pullback.fst (edgeSourceFiberTarget A.obj b) (j ≫ pY))
          (pullback.snd (edgeSourceFiberTarget A.obj b) (j ≫ pY) ≫ j)
          (by rw [Category.assoc, pullback.condition])) (fun _ _ ↦ trivial) Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp, relativeInternalHomPrecompQCatOfMarking_comp]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges _) Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι]
    rw [Category.assoc, ← hcomm]
  rw [← hfacQ]
  exact (isWLocalizationEquivalence_allEdges_of_iso eY.symm Q).comp
    ((hProper Q).comp (isWLocalizationEquivalence_allEdges_of_iso eX Q))

/-- Pulling back the terminal over-slice basepoint `overSliceBasepointHom A.obj b` along ANY
`LeftFibration p : E ⟶ A.obj` is an `allEdges`-`IsWLocalizationEquivalence` (connecting the
strict fiber `E_b` to `overSliceObj A.obj b ×_A E`). -/
theorem leftFibration_overSliceBasepoint_allEdges_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (b : A.obj _⦋0⦌) {E : SSet.{u}} (p : E ⟶ A.obj) [LeftFibration p] :
    IsWLocalizationEquivalence
      (allEdges (pullback (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p))
      (allEdges (pullback (overSliceEdgeSourceProjection A.obj b) p))
      (pullback.lift
        (pullback.fst (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p ≫
          overSliceBasepointHom A.obj b)
        (pullback.snd (overSliceBasepointHom A.obj b ≫ overSliceEdgeSourceProjection A.obj b) p)
        (by rw [Category.assoc]; exact pullback.condition))
      (fun _ _ ↦ trivial) := by
  have : SSet.Quasicategory A.obj := A.property
  exact leftFibration_proper_rightAnodyne_allEdges_isWLocalizationEquivalence p
    (overSliceBasepointHom_mem_rightAnodyneExtensions A.obj b)
    (overSliceEdgeSourceProjection A.obj b)

/-- Exact dual: pulling back the initial under-slice basepoint `edgeSourceFiberBasepointHom A.obj b`
along ANY `RightFibration p : E ⟶ A.obj` is an `allEdges`-`IsWLocalizationEquivalence` (connecting
the strict fiber `E_b` to `edgeSourceFiber A.obj b ×_A E`). -/
theorem rightFibration_underSliceBasepoint_allEdges_isWLocalizationEquivalence
    (A : SSet.QCat.{u}) (b : A.obj _⦋0⦌) {E : SSet.{u}} (p : E ⟶ A.obj) [RightFibration p] :
    IsWLocalizationEquivalence
      (allEdges (pullback (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p))
      (allEdges (pullback (edgeSourceFiberTarget A.obj b) p))
      (pullback.lift
        (pullback.fst (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p ≫
          edgeSourceFiberBasepointHom A.obj b)
        (pullback.snd (edgeSourceFiberBasepointHom A.obj b ≫ edgeSourceFiberTarget A.obj b) p)
        (by rw [Category.assoc]; exact pullback.condition))
      (fun _ _ ↦ trivial) := by
  have : SSet.Quasicategory A.obj := A.property
  exact rightFibration_smooth_leftAnodyne_allEdges_isWLocalizationEquivalence p
    (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions A.obj b)
    (edgeSourceFiberTarget A.obj b)

end RightFibrationSmoothnessAndLeftFibrationProperness

/-! ## Section 3: Left & Right Fibration Localization Descent (Cisinski 7.1.11 / 7.2.8) -/

section LeftAndRightFibrationLocalizationDescent

/-- Pulling back a total bicategorical equivalence `f : E₁ ⟶ E₂` between two `LeftFibration`s
over a quasicategory `B` along ANY map `g : A.obj ⟶ B.obj` yields a bicategorical equivalence
`pullback g p₁ ⟶ pullback g p₂`. -/
theorem isBicategoricalEquivalence_pullback_of_leftFibrations_over_base
    {A B : SSet.QCat.{u}} (g : A.obj ⟶ B.obj)
    {E₁ E₂ : SSet.{u}} (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [LeftFibration p₁] [LeftFibration p₂]
    (f : E₁ ⟶ E₂) (hfp : f ≫ p₂ = p₁)
    (hf :
      have : SSet.Quasicategory B.obj := B.property
      have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
      have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
      IsBicategoricalEquivalence
        (ObjectProperty.homMk f :
          (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    have : SSet.Quasicategory A.obj := A.property
    have : LeftFibration (pullback.fst g p₁) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback g p₁)
    have : LeftFibration (pullback.fst g p₂) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback g p₂)
    have : SSet.Quasicategory (pullback g p₁) :=
      quasicategory_of_leftFibration (pullback.fst g p₁)
    have : SSet.Quasicategory (pullback g p₂) :=
      quasicategory_of_leftFibration (pullback.fst g p₂)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst g p₁) (pullback.snd g p₁ ≫ f)
          (by rw [Category.assoc, hfp, pullback.condition])) :
        (⟨pullback g p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback g p₂, inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
  have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
  have hres := isBicategoricalEquivalence_pullback_of_isofibrations
    (IsPullback.of_hasPullback g p₁)
    (IsPullback.of_hasPullback g p₂)
    (qcatIsofibration_of_leftFibration p₁)
    (qcatIsofibration_of_leftFibration p₂)
    (𝟙 A.obj) f (𝟙 B.obj)
    (by simp) (by simpa using hfp)
    (isBicategoricalEquivalence_id A) hf (isBicategoricalEquivalence_id B)
  dsimp only at hres ⊢
  convert hres using 1
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ _ = (IsPullback.of_hasPullback g p₂).lift _ _ _ ≫ _
    rw [pullback.lift_fst, IsPullback.lift_fst, Category.comp_id]
  · change pullback.lift _ _ _ ≫ _ = (IsPullback.of_hasPullback g p₂).lift _ _ _ ≫ _
    rw [pullback.lift_snd, IsPullback.lift_snd]

/-- Exact dual: pulling back a total bicategorical equivalence `f : E₁ ⟶ E₂` between two
`RightFibration`s over a quasicategory `B` along ANY map `g : A.obj ⟶ B.obj` yields a
bicategorical equivalence `pullback g p₁ ⟶ pullback g p₂`. -/
theorem isBicategoricalEquivalence_pullback_of_rightFibrations_over_base
    {A B : SSet.QCat.{u}} (g : A.obj ⟶ B.obj)
    {E₁ E₂ : SSet.{u}} (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [RightFibration p₁] [RightFibration p₂]
    (f : E₁ ⟶ E₂) (hfp : f ≫ p₂ = p₁)
    (hf :
      have : SSet.Quasicategory B.obj := B.property
      have : SSet.Quasicategory E₁ :=
        SSet.quasicategory_of_innerFibration p₁
      have : SSet.Quasicategory E₂ :=
        SSet.quasicategory_of_innerFibration p₂
      IsBicategoricalEquivalence
        (ObjectProperty.homMk f :
          (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    have : SSet.Quasicategory A.obj := A.property
    have : RightFibration (pullback.fst g p₁) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback g p₁)
    have : RightFibration (pullback.fst g p₂) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback g p₂)
    have : SSet.Quasicategory (pullback g p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst g p₁)
    have : SSet.Quasicategory (pullback g p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst g p₂)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst g p₁) (pullback.snd g p₁ ≫ f)
          (by rw [Category.assoc, hfp, pullback.condition])) :
        (⟨pullback g p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback g p₂, inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
  have : LeftFibration (SSet.opFunctor.map p₁) :=
    (rightFibration_iff_leftFibration_op p₁).1 inferInstance
  have : LeftFibration (SSet.opFunctor.map p₂) :=
    (rightFibration_iff_leftFibration_op p₂).1 inferInstance
  have : SSet.Quasicategory (opQCat A).obj := (opQCat A).property
  have : SSet.Quasicategory (opQCat B).obj := (opQCat B).property
  have : SSet.Quasicategory E₁.op := quasicategory_of_leftFibration (SSet.opFunctor.map p₁)
  have : SSet.Quasicategory E₂.op := quasicategory_of_leftFibration (SSet.opFunctor.map p₂)
  have hfOp : IsBicategoricalEquivalence
      (ObjectProperty.homMk (SSet.opFunctor.map f) :
        (⟨E₁.op, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂.op, inferInstance⟩) :=
    isBicategoricalEquivalence_opQCatMap hf
  have hfpOp : SSet.opFunctor.map f ≫ SSet.opFunctor.map p₂ = SSet.opFunctor.map p₁ := by
    rw [← Functor.map_comp, hfp]
  have hLeft := isBicategoricalEquivalence_pullback_of_leftFibrations_over_base
    (A := opQCat A) (B := opQCat B) (SSet.opFunctor.map g)
    (SSet.opFunctor.map p₁) (SSet.opFunctor.map p₂)
    (SSet.opFunctor.map f) hfpOp hfOp
  have : LeftFibration (pullback.fst (SSet.opFunctor.map g) (SSet.opFunctor.map p₁)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₁))
  have : LeftFibration (pullback.fst (SSet.opFunctor.map g) (SSet.opFunctor.map p₂)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₂))
  have : SSet.Quasicategory (pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₁)) :=
    quasicategory_of_leftFibration (pullback.fst (SSet.opFunctor.map g) (SSet.opFunctor.map p₁))
  have : SSet.Quasicategory (pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₂)) :=
    quasicategory_of_leftFibration (pullback.fst (SSet.opFunctor.map g) (SSet.opFunctor.map p₂))
  have : RightFibration (pullback.fst g p₁) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback g p₁)
  have : RightFibration (pullback.fst g p₂) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback g p₂)
  have : SSet.Quasicategory (pullback g p₁) := SSet.quasicategory_of_innerFibration (pullback.fst g p₁)
  have : SSet.Quasicategory (pullback g p₂) := SSet.quasicategory_of_innerFibration (pullback.fst g p₂)
  let e₁ : opQCat (⟨pullback g p₁, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₁), inferInstance⟩ :=
    ObjectProperty.isoMk _ ((IsPullback.of_hasPullback g p₁).map SSet.opFunctor.{u}).isoPullback
  let e₂ : opQCat (⟨pullback g p₂, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₂), inferInstance⟩ :=
    ObjectProperty.isoMk _ ((IsPullback.of_hasPullback g p₂).map SSet.opFunctor.{u}).isoPullback
  apply isBicategoricalEquivalence_of_opQCatMap_drd
  have hcomm :
      opQCatMap
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst g p₁) (pullback.snd g p₁ ≫ f)
            (by rw [Category.assoc, hfp, pullback.condition])) :
          (⟨pullback g p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback g p₂, inferInstance⟩) =
      e₁.hom ≫
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (SSet.opFunctor.map g) (SSet.opFunctor.map p₁))
            (pullback.snd (SSet.opFunctor.map g) (SSet.opFunctor.map p₁) ≫ SSet.opFunctor.map f)
            (by rw [Category.assoc, hfpOp, pullback.condition])) :
          (⟨pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₁), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (SSet.opFunctor.map g) (SSet.opFunctor.map p₂), inferInstance⟩) ≫
        e₂.inv := by
    apply (cancel_mono e₂.hom).1
    simp only [Category.assoc, e₂.inv_hom_id, Category.comp_id]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (SSet.opFunctor.map (pullback.lift _ _ _) ≫ e₂.hom.hom) ≫ pullback.fst _ _ =
        (e₁.hom.hom ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
      simp only [Category.assoc, pullback.lift_fst]
      change SSet.opFunctor.map (pullback.lift _ _ _) ≫
          (((IsPullback.of_hasPullback g p₂).map SSet.opFunctor.{u}).isoPullback.hom ≫
            pullback.fst _ _) =
        ((IsPullback.of_hasPullback g p₁).map SSet.opFunctor.{u}).isoPullback.hom ≫
          pullback.fst _ _
      rw [IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst,
        ← Functor.map_comp, pullback.lift_fst]
    · change (SSet.opFunctor.map (pullback.lift _ _ _) ≫ e₂.hom.hom) ≫ pullback.snd _ _ =
        (e₁.hom.hom ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
      simp only [Category.assoc, pullback.lift_snd]
      change SSet.opFunctor.map (pullback.lift _ _ _) ≫
          (((IsPullback.of_hasPullback g p₂).map SSet.opFunctor.{u}).isoPullback.hom ≫
            pullback.snd _ _) =
        ((IsPullback.of_hasPullback g p₁).map SSet.opFunctor.{u}).isoPullback.hom ≫
          pullback.snd _ _ ≫ SSet.opFunctor.map f
      rw [IsPullback.isoPullback_hom_snd, ← Functor.map_comp, pullback.lift_snd, Functor.map_comp]
      exact (congrArg (· ≫ SSet.opFunctor.map f)
        (IsPullback.isoPullback_hom_snd ((IsPullback.of_hasPullback g p₁).map SSet.opFunctor.{u}))).symm.trans
        (Category.assoc _ _ _)
  rw [hcomm]
  exact (isBicategoricalEquivalence_of_qcatIso e₁).comp
    (hLeft.comp (isBicategoricalEquivalence_of_qcatIso e₂.symm))

/-- Any total bicategorical equivalence between two `LeftFibration`s over a quasicategory `B`
induces a bicategorical equivalence on every fiber `b : B.obj _⦋0⦌`. -/
theorem isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_leftFibration
    {B : SSet.QCat.{u}} {E₁ E₂ : SSet.{u}} (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [LeftFibration p₁] [LeftFibration p₂]
    (f : E₁ ⟶ E₂) (hfp : f ≫ p₂ = p₁)
    (hf :
      have : SSet.Quasicategory B.obj := B.property
      have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
      have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
      IsBicategoricalEquivalence
        (ObjectProperty.homMk f :
          (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩))
    (b : B.obj _⦋0⦌) :
    have : LeftFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex B.obj b) p₁)
    have : LeftFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex B.obj b) p₂)
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₁) :=
      quasicategory_of_leftFibration (pullback.fst (endpointVertex B.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₂) :=
      quasicategory_of_leftFibration (pullback.fst (endpointVertex B.obj b) p₂)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
          (pullback.snd (endpointVertex B.obj b) p₁ ≫ f)
          (by rw [Category.assoc, hfp, pullback.condition])) :
        (⟨pullback (endpointVertex B.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex B.obj b) p₂, inferInstance⟩) :=
  isBicategoricalEquivalence_pullback_of_leftFibrations_over_base
    (A := ⟨(Δ[0] : SSet.{u}), inferInstance⟩) (endpointVertex B.obj b) p₁ p₂ f hfp hf

/-- Exact dual: any total bicategorical equivalence between two `RightFibration`s over a
quasicategory `B` induces a bicategorical equivalence on every fiber `b : B.obj _⦋0⦌`. -/
theorem isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_rightFibration
    {B : SSet.QCat.{u}} {E₁ E₂ : SSet.{u}} (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [RightFibration p₁] [RightFibration p₂]
    (f : E₁ ⟶ E₂) (hfp : f ≫ p₂ = p₁)
    (hf :
      have : SSet.Quasicategory B.obj := B.property
      have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
      have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
      IsBicategoricalEquivalence
        (ObjectProperty.homMk f :
          (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩))
    (b : B.obj _⦋0⦌) :
    have : RightFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex B.obj b) p₁)
    have : RightFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex B.obj b) p₂)
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
          (pullback.snd (endpointVertex B.obj b) p₁ ≫ f)
          (by rw [Category.assoc, hfp, pullback.condition])) :
        (⟨pullback (endpointVertex B.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex B.obj b) p₂, inferInstance⟩) :=
  isBicategoricalEquivalence_pullback_of_rightFibrations_over_base
    (A := ⟨(Δ[0] : SSet.{u}), inferInstance⟩) (endpointVertex B.obj b) p₁ p₂ f hfp hf

/-- Pulling back the left-fibrant replacement inclusion
`toLeftFibrantReplacement (p ≫ ell.hom) : E ⟶ leftFibrantReplacement (p ≫ ell.hom)` along
`overSliceEdgeSourceProjection L.obj y : overSliceObj L.obj y ⟶ L.obj` is an
`allEdges`-`IsWLocalizationEquivalence` (direct corollary of Smoothness of `RightFibration`). -/
theorem leftFibration_overL_replacement_smooth_pullback_allEdges_isWLocalizationEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) {E : SSet.{u}} (p : E ⟶ A.obj) (y : L.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (allEdges (pullback (overSliceEdgeSourceProjection L.obj y) (p ≫ ell.hom)))
      (allEdges (pullback (overSliceEdgeSourceProjection L.obj y)
        (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))))
      (pullback.lift
        (pullback.fst (overSliceEdgeSourceProjection L.obj y) (p ≫ ell.hom))
        (pullback.snd (overSliceEdgeSourceProjection L.obj y) (p ≫ ell.hom) ≫
          UnderSliceFibrantReplacement.toLeftFibrantReplacement (p ≫ ell.hom))
        (by
          rw [Category.assoc,
            UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj,
            pullback.condition]))
      (fun _ _ ↦ trivial) :=
  overSliceEdgeSourceProjection_pullback_leftAnodyne_isWLocalizationEquivalence (A := L) y
    (p ≫ ell.hom)
    (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))
    (UnderSliceFibrantReplacement.toLeftFibrantReplacement (p ≫ ell.hom))
    (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p ≫ ell.hom))
    (UnderSliceFibrantReplacement.toLeftFibrantReplacement_leftAnodyne (p ≫ ell.hom))

/-- Exact dual: pulling back the right-fibrant replacement inclusion
`toRightFibrantReplacement (p ≫ ell.hom) : E ⟶ rightFibrantReplacement (p ≫ ell.hom)` along
`edgeSourceFiberTarget L.obj y : edgeSourceFiber L.obj y ⟶ L.obj` is an
`allEdges`-`IsWLocalizationEquivalence` (direct corollary of Properness of `LeftFibration`). -/
theorem rightFibration_overL_replacement_proper_pullback_allEdges_isWLocalizationEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) {E : SSet.{u}} (p : E ⟶ A.obj) (y : L.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (allEdges (pullback (edgeSourceFiberTarget L.obj y) (p ≫ ell.hom)))
      (allEdges (pullback (edgeSourceFiberTarget L.obj y)
        (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))))
      (pullback.lift
        (pullback.fst (edgeSourceFiberTarget L.obj y) (p ≫ ell.hom))
        (pullback.snd (edgeSourceFiberTarget L.obj y) (p ≫ ell.hom) ≫
          UnderSliceFibrantReplacement.toRightFibrantReplacement (p ≫ ell.hom))
        (by
          rw [Category.assoc,
            UnderSliceFibrantReplacement.toRightFibrantReplacement_comp_proj,
            pullback.condition]))
      (fun _ _ ↦ trivial) :=
  edgeSourceFiberTarget_pullback_rightAnodyne_isWLocalizationEquivalence L y
    (p ≫ ell.hom)
    (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))
    (UnderSliceFibrantReplacement.toRightFibrantReplacement (p ≫ ell.hom))
    (UnderSliceFibrantReplacement.toRightFibrantReplacement_comp_proj (p ≫ ell.hom))
    (UnderSliceFibrantReplacement.toRightFibrantReplacement_rightAnodyne (p ≫ ell.hom))

/-- **Left-fibration descent comparison bridge**:
given `ell : A ⟶ L`, a `LeftFibration p : E ⟶ A.obj`, a `LeftFibration p' : E' ⟶ L.obj`, and
`j : E ⟶ E'` over `ell` (`j ≫ p' = p ≫ ell.hom`), let `E_L := leftFibrantReplacement (p ≫ ell.hom)`
with `p_L := leftFibrantReplacementProj (p ≫ ell.hom)` and `u : E_L ⟶ E'` over `L.obj` factoring `j`.
If `u` is a bicategorical equivalence and the comparison `E ⟶ pullback ell.hom p'` is a
bicategorical equivalence, then the canonical descent comparison `E ⟶ pullback ell.hom p_L`
is a bicategorical equivalence (and hence a fiberwise bicategorical equivalence on every `b`). -/
theorem leftFibration_descent_comparison_isBicategoricalEquivalence_of_overL_equiv
    {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    {E E' : SSet.{u}} (p : E ⟶ A.obj) (p' : E' ⟶ L.obj)
    [LeftFibration p] [LeftFibration p']
    (j : E ⟶ E') (hjp : j ≫ p' = p ≫ ell.hom)
    (u : UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ell.hom) ⟶ E')
    (hu_comp : UnderSliceFibrantReplacement.toLeftFibrantReplacement (p ≫ ell.hom) ≫ u = j)
    (hu_proj : u ≫ p' = UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))
    (hu_eq :
      have : SSet.Quasicategory L.obj := L.property
      have : SSet.Quasicategory (UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ell.hom)) :=
        quasicategory_of_leftFibration
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))
      have : SSet.Quasicategory E' := quasicategory_of_leftFibration p'
      IsBicategoricalEquivalence
        (ObjectProperty.homMk u :
          (⟨UnderSliceFibrantReplacement.leftFibrantReplacement (p ≫ ell.hom), inferInstance⟩ :
            SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩))
    (hc'_eq :
      have : SSet.Quasicategory A.obj := A.property
      have : SSet.Quasicategory E := quasicategory_of_leftFibration p
      have : LeftFibration (pullback.fst ell.hom p') :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
      have : SSet.Quasicategory (pullback ell.hom p') :=
        quasicategory_of_leftFibration (pullback.fst ell.hom p')
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (pullback.lift p j hjp.symm) :
          (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : LeftFibration
        (pullback.fst ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback ell.hom
          (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)))
    have : SSet.Quasicategory
        (pullback ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))) :=
      quasicategory_of_leftFibration
        (pullback.fst ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift p
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement (p ≫ ell.hom))
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p ≫ ell.hom)).symm) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)),
            inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  have : LeftFibration
      (pullback.fst ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback ell.hom
        (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)))
  have : LeftFibration (pullback.fst ell.hom p') :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
  have : SSet.Quasicategory
      (pullback ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom))) :=
    quasicategory_of_leftFibration
      (pullback.fst ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)))
  have : SSet.Quasicategory (pullback ell.hom p') :=
    quasicategory_of_leftFibration (pullback.fst ell.hom p')
  have hpb_u := isBicategoricalEquivalence_pullback_of_leftFibrations_over_base ell.hom
    (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)) p' u hu_proj hu_eq
  have hfac :
      (ObjectProperty.homMk
        (pullback.lift p
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement (p ≫ ell.hom))
          (UnderSliceFibrantReplacement.toLeftFibrantReplacement_comp_proj (p ≫ ell.hom)).symm) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)),
            inferInstance⟩) ≫
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)))
          (pullback.snd ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)) ≫ u)
          (by rw [Category.assoc, hu_proj, pullback.condition])) :
        (⟨pullback ell.hom (UnderSliceFibrantReplacement.leftFibrantReplacementProj (p ≫ ell.hom)),
            inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom p', inferInstance⟩) =
      (ObjectProperty.homMk (pullback.lift p j hjp.symm) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · simp
    · simp [hu_comp]
  exact IsBicategoricalEquivalence.of_comp_right hpb_u (by rw [hfac]; exact hc'_eq)

/-- Exact dual: **Right-fibration descent comparison bridge**:
given `ell : A ⟶ L`, a `RightFibration p : E ⟶ A.obj`, a `RightFibration p' : E' ⟶ L.obj`, and
`j : E ⟶ E'` over `ell` (`j ≫ p' = p ≫ ell.hom`), let `E_L := rightFibrantReplacement (p ≫ ell.hom)`
with `p_L := rightFibrantReplacementProj (p ≫ ell.hom)` and `u : E_L ⟶ E'` over `L.obj` factoring `j`.
If `u` is a bicategorical equivalence and the comparison `E ⟶ pullback ell.hom p'` is a
bicategorical equivalence, then the canonical descent comparison `E ⟶ pullback ell.hom p_L`
is a bicategorical equivalence (and hence a fiberwise bicategorical equivalence on every `b`). -/
theorem rightFibration_descent_comparison_isBicategoricalEquivalence_of_overL_equiv
    {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    {E E' : SSet.{u}} (p : E ⟶ A.obj) (p' : E' ⟶ L.obj)
    [RightFibration p] [RightFibration p']
    (j : E ⟶ E') (hjp : j ≫ p' = p ≫ ell.hom)
    (u : UnderSliceFibrantReplacement.rightFibrantReplacement (p ≫ ell.hom) ⟶ E')
    (hu_comp : UnderSliceFibrantReplacement.toRightFibrantReplacement (p ≫ ell.hom) ≫ u = j)
    (hu_proj : u ≫ p' = UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))
    (hu_eq :
      have : SSet.Quasicategory L.obj := L.property
      have : SSet.Quasicategory (UnderSliceFibrantReplacement.rightFibrantReplacement (p ≫ ell.hom)) :=
        SSet.quasicategory_of_innerFibration
          (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))
      have : SSet.Quasicategory E' := SSet.quasicategory_of_innerFibration p'
      IsBicategoricalEquivalence
        (ObjectProperty.homMk u :
          (⟨UnderSliceFibrantReplacement.rightFibrantReplacement (p ≫ ell.hom), inferInstance⟩ :
            SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩))
    (hc'_eq :
      have : SSet.Quasicategory A.obj := A.property
      have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
      have : RightFibration (pullback.fst ell.hom p') :=
        rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
      have : SSet.Quasicategory (pullback ell.hom p') :=
        SSet.quasicategory_of_innerFibration (pullback.fst ell.hom p')
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (pullback.lift p j hjp.symm) :
          (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩)) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
    have : RightFibration
        (pullback.fst ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))) :=
      rightFibration_of_isPullback
        (IsPullback.of_hasPullback ell.hom
          (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)))
    have : SSet.Quasicategory
        (pullback ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))) :=
      SSet.quasicategory_of_innerFibration
        (pullback.fst ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift p
          (UnderSliceFibrantReplacement.toRightFibrantReplacement (p ≫ ell.hom))
          (UnderSliceFibrantReplacement.toRightFibrantReplacement_comp_proj (p ≫ ell.hom)).symm) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)),
            inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
  have : RightFibration
      (pullback.fst ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))) :=
    rightFibration_of_isPullback
      (IsPullback.of_hasPullback ell.hom
        (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)))
  have : RightFibration (pullback.fst ell.hom p') :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p')
  have : SSet.Quasicategory
      (pullback ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom))) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)))
  have : SSet.Quasicategory (pullback ell.hom p') :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom p')
  have hpb_u := isBicategoricalEquivalence_pullback_of_rightFibrations_over_base ell.hom
    (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)) p' u hu_proj hu_eq
  have hfac :
      (ObjectProperty.homMk
        (pullback.lift p
          (UnderSliceFibrantReplacement.toRightFibrantReplacement (p ≫ ell.hom))
          (UnderSliceFibrantReplacement.toRightFibrantReplacement_comp_proj (p ≫ ell.hom)).symm) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)),
            inferInstance⟩) ≫
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)))
          (pullback.snd ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)) ≫ u)
          (by rw [Category.assoc, hu_proj, pullback.condition])) :
        (⟨pullback ell.hom (UnderSliceFibrantReplacement.rightFibrantReplacementProj (p ≫ ell.hom)),
            inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback ell.hom p', inferInstance⟩) =
      (ObjectProperty.homMk (pullback.lift p j hjp.symm) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback ell.hom p', inferInstance⟩) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · simp
    · simp [hu_comp]
  exact IsBicategoricalEquivalence.of_comp_right hpb_u (by rw [hfac]; exact hc'_eq)

/-- **Cisinski 7.1.11 / 7.6.10 localization descent comparison for `LeftFibration`s**:
for any relative category `(C, R)`, any `LeftFibration p : E ⟶ R.equivalenceForcingQCat.obj`,
any `LeftFibration q : F ⟶ (nerveQCat C).obj`, and any `φ : F ⟶ E` over `R.equivalenceForcingMap`
(`φ ≫ p = q ≫ R.equivalenceForcingMap`) which is a `MappingQuasicategoryLocalizationProperty` at
`W_F := pullbackEdgeMarkingAlong q (relativeNerveEdgeMarking R)`, the canonical descent comparison
`c : F ⟶ pullback R.equivalenceForcingMap p` is a `W`-localization equivalence between
`(F, W_F)` and `(pullback R.equivalenceForcingMap p, W_pb)`. -/
theorem leftFibration_pullback_comparison_isWLocalizationEquivalence_of_mappingLocalization
    {C : Type u} [Category.{u} C] (R : RelativeCategoryData C)
    {E F : SSet.{u}} (p : E ⟶ R.equivalenceForcingQCat.obj) [LeftFibration p]
    (q : F ⟶ CategoryTheory.nerve C) [LeftFibration q]
    (φ : F ⟶ E) (hφp : φ ≫ p = q ≫ R.equivalenceForcingMap)
    (hφLoc :
      have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
      have : SSet.Quasicategory E := quasicategory_of_leftFibration p
      have : SSet.Quasicategory F := quasicategory_of_leftFibration q
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong q (relativeNerveEdgeMarking R))
        (ObjectProperty.homMk φ :
          (⟨F, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩)) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong q (relativeNerveEdgeMarking R))
      (pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R))
      (pullback.lift q φ hφp.symm)
      (fun e he ↦ by
        change (relativeNerveEdgeMarking R).marked
          (((pullback.lift q φ hφp.symm) ≫ pullback.fst R.equivalenceForcingMap p).app (op ⦋1⦌) e)
        rw [pullback.lift_fst]
        exact he) := by
  have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  have : SSet.Quasicategory F := quasicategory_of_leftFibration q
  have : LeftFibration (pullback.fst R.equivalenceForcingMap p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback R.equivalenceForcingMap p)
  have : SSet.Quasicategory (pullback R.equivalenceForcingMap p) :=
    quasicategory_of_leftFibration (pullback.fst R.equivalenceForcingMap p)
  have hPbLoc := leftFibration_pullback_mappingLocalization R p
  let W_F := pullbackEdgeMarkingAlong q (relativeNerveEdgeMarking R)
  let W_pb := pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p)
    (relativeNerveEdgeMarking R)
  let c : F ⟶ pullback R.equivalenceForcingMap p := pullback.lift q φ hφp.symm
  have hcPres : ∀ e, W_F.marked e → W_pb.marked (c.app (op ⦋1⦌) e) := fun e he ↦ by
    change (relativeNerveEdgeMarking R).marked ((c ≫ pullback.fst R.equivalenceForcingMap p).app (op ⦋1⦌) e)
    dsimp only [c]; rw [pullback.lift_fst]; exact he
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨locPb⟩ := hPbLoc.universal Q
  obtain ⟨locF⟩ := hφLoc.universal Q
  have hEqPb : IsBicategoricalEquivalence
      (ObjectProperty.homMk locPb.comparison :
        internalHomQCat E Q.obj locPb.sourceQuasicategory ⟶
          relativeInternalHomQCat W_pb Q.obj locPb.targetQuasicategory) :=
    locPb.isEquivalence
  have hEqF : IsBicategoricalEquivalence
      (ObjectProperty.homMk locF.comparison :
        internalHomQCat E Q.obj locF.sourceQuasicategory ⟶
          relativeInternalHomQCat W_F Q.obj locF.targetQuasicategory) :=
    locF.isEquivalence
  have hcomp :
      (ObjectProperty.homMk locPb.comparison :
          internalHomQCat E Q.obj locPb.sourceQuasicategory ⟶
            relativeInternalHomQCat W_pb Q.obj locPb.targetQuasicategory) ≫
        relativeInternalHomPrecompQCatOfMarking (WX := W_F) (WY := W_pb) c hcPres Q =
      (ObjectProperty.homMk locF.comparison :
        internalHomQCat E Q.obj locF.sourceQuasicategory ⟶
          relativeInternalHomQCat W_F Q.obj locF.targetQuasicategory) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W_F Q.obj).ι).1
    change (locPb.comparison ≫
        relativeInternalHomPrecompOfMarking c hcPres Q) ≫ _ =
      locF.comparison ≫ _
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      locPb.comparison_comp_inclusion, internalHomPrecomp_comp,
      locF.comparison_comp_inclusion]
    dsimp only [c]
    exact congrArg (fun g ↦ internalHomPrecomp g Q.obj) (pullback.lift_snd q φ hφp.symm)
  exact IsBicategoricalEquivalence.of_comp_left hEqPb (by rw [hcomp]; exact hEqF)

end LeftAndRightFibrationLocalizationDescent

end DirectRoofDescent
end Infinity
end LeanLCAExactChallenge
