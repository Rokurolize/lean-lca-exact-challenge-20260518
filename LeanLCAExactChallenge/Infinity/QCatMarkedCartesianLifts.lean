/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.QCatLeftRoofRightPullbackEquiv
import LeanLCAExactChallenge.Infinity.QCatFullSubcomplexLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofClosure
import LeanLCAExactChallenge.Infinity.EndpointFiberHigherRelativeLift
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality

/-!
# Marked Cartesian / coCartesian Lifts and Fiberwise Groupoidification for Roof & Arrow Projections

This module provides general quasicategory machinery for discharging the `hcart` / `hcoCart`
and `hfib` hypotheses in:

- `underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence`
  (`QCatLeftRoofRightPullbackEquiv.lean`)
- `overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence`
  (`QCatLeftRoofRightPullbackEquiv.lean`)
- `mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice` and
  `mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice`
  (`QCatFiberwiseLocalizationTransfer.lean`)

uniformly across both level `0` (`ell : A ⟶ L`) and level `1`
(`functorQCatPostcomp Δ[1] ell`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace MarkedCartesianLifts

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open scoped MonoidalCategory MonoidalClosed Classical

local instance mclQCatQuasicategory (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: Left-Horn Characterization of `IsCoCartesianEdge` & Full-Subcomplex Transfer -/

section CoCartesianLeftHornAndFullSubcomplex

private lemma specialRightHornEdge_op_eq_left {E : SSet.{u}} (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ E) :
    specialRightHornEdge (specialLeftHornOp n f) = SSet.opObjEquiv.symm (specialLeftHornEdge f) :=
  specialRightHornEdge_specialLeftHornOp n f

/-- Exact left-horn characterization of `IsCoCartesianEdge`: an edge `u : E _⦋1⦌` is
`p`-coCartesian if and only if every left outer horn `Λ[n + 2, 0] ⟶ E` over `Δ[n + 2] ⟶ B`
whose leading edge `Δ{0, 1}` is `u` has a diagonal lift `Δ[n + 2] ⟶ E` over `B`. -/
theorem isCoCartesianEdge_iff_leftHorn {E B : SSet.{u}} (p : E ⟶ B) (u : E _⦋1⦌) :
    IsCoCartesianEdge p u ↔
      ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ E)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ B),
        f ≫ p = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g →
        specialLeftHornEdge f = u →
        ∃ l : (Δ[n + 2] : SSet.{u}) ⟶ E,
          (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ l = f ∧ l ≫ p = g := by
  constructor
  · intro hco n f g hcomm hedge
    let eD := SSet.stdSimplex.opIso.{u} ⦋n + 2⦌
    let fOp : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ E.op := specialLeftHornOp n f
    let gOp : (Δ[n + 2] : SSet.{u}) ⟶ B.op := eD.inv ≫ SSet.opFunctor.map g
    have hinc : (hornOpIso.{u} (n + 2) (0 : Fin (n + 3))).inv ≫
        SSet.opFunctor.map (SSet.horn (n + 2) (0 : Fin (n + 3))).ι =
        (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ eD.inv :=
      hornOpIso_inv_comp_inclusion.{u} (n + 2) (0 : Fin (n + 3))
    have hcommOp : fOp ≫ SSet.opFunctor.map p =
        (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ gOp := by
      dsimp only [fOp, gOp, specialLeftHornOp]
      rw [Category.assoc, ← SSet.opFunctor.map_comp, hcomm, SSet.opFunctor.map_comp,
        ← Category.assoc, hinc, Category.assoc]
    have hedgeOp : specialRightHornEdge fOp = SSet.opObjEquiv.symm u := by
      rw [specialRightHornEdge_op_eq_left n f, hedge]
    obtain ⟨lOp, hlOp1, hlOp2⟩ := hco n fOp gOp hcommOp hedgeOp
    let l : (Δ[n + 2] : SSet.{u}) ⟶ E := SSet.opFunctor.preimage (eD.hom ≫ lOp)
    have hl : SSet.opFunctor.map l = eD.hom ≫ lOp := SSet.opFunctor.map_preimage _
    refine ⟨l, ?_, ?_⟩
    · apply SSet.opFunctor.map_injective
      rw [SSet.opFunctor.map_comp, hl]
      apply (cancel_epi (hornOpIso.{u} (n + 2) (0 : Fin (n + 3))).inv).1
      rw [← Category.assoc, hinc, Category.assoc, ← Category.assoc eD.inv, eD.inv_hom_id,
        Category.id_comp]
      exact hlOp1
    · apply SSet.opFunctor.map_injective
      rw [SSet.opFunctor.map_comp, hl, Category.assoc, hlOp2]
      dsimp only [gOp, eD]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · intro hleft n fOp gOp hcommOp hedgeOp
    let eD := SSet.stdSimplex.opIso.{u} ⦋n + 2⦌
    let f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ E :=
      SSet.opFunctor.preimage ((hornOpIso.{u} (n + 2) (0 : Fin (n + 3))).hom ≫ fOp)
    let g : (Δ[n + 2] : SSet.{u}) ⟶ B :=
      SSet.opFunctor.preimage (eD.hom ≫ gOp)
    have hf : SSet.opFunctor.map f = (hornOpIso.{u} (n + 2) (0 : Fin (n + 3))).hom ≫ fOp :=
      SSet.opFunctor.map_preimage _
    have hg : SSet.opFunctor.map g = eD.hom ≫ gOp :=
      SSet.opFunctor.map_preimage _
    have hincHom : (hornOpIso.{u} (n + 2) (0 : Fin (n + 3))).hom ≫
        (SSet.horn (n + 2) (Fin.last (n + 2))).ι =
        SSet.opFunctor.map (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ eD.hom :=
      hornOpIso_hom_comp_inclusion.{u} (n + 2) (0 : Fin (n + 3))
    have hcomm : f ≫ p = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g := by
      apply SSet.opFunctor.map_injective
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, hf, hg, Category.assoc, hcommOp,
        ← Category.assoc, hincHom, Category.assoc]
    have hedge : specialLeftHornEdge f = u := by
      apply SSet.opObjEquiv.symm.injective
      rw [← specialRightHornEdge_op_eq_left n f]
      have hfOp_eq : specialLeftHornOp n f = fOp := by
        dsimp only [specialLeftHornOp]
        rw [hf, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [hfOp_eq]
      exact hedgeOp
    obtain ⟨l, hl1, hl2⟩ := hleft n f g hcomm hedge
    refine ⟨eD.inv ≫ SSet.opFunctor.map l, ?_, ?_⟩
    · have hincInv : (hornOpIso.{u} (n + 2) (0 : Fin (n + 3))).inv ≫
          SSet.opFunctor.map (SSet.horn (n + 2) (0 : Fin (n + 3))).ι =
          (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ eD.inv :=
        hornOpIso_inv_comp_inclusion.{u} (n + 2) (0 : Fin (n + 3))
      rw [← Category.assoc, ← hincInv, Category.assoc, ← SSet.opFunctor.map_comp, hl1, hf,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · rw [Category.assoc, ← SSet.opFunctor.map_comp, hl2, hg, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]

/-- Transfer of `IsCartesianEdge` from `pStarProdProj p Q.obj` to the full subcomplex
projection `vfMarkedPStarProdProj W p Q.obj`. -/
theorem vfMarkedPStarProdProj_isCartesianEdge_of_pStarProdProj
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.QCat.{u})
    {u : (vfMarkedPStarProd W p Q.obj) _⦋1⦌}
    (hu : IsCartesianEdge (pStarProdProj p Q.obj)
      ((vfMarkedPStarProd W p Q.obj).ι.app (op ⦋1⦌) u)) :
    IsCartesianEdge (vfMarkedPStarProdProj W p Q.obj) u := by
  have hSub : pStarProdMarked W p Q.obj = vfMarkedPStarProd W p Q.obj :=
    pStarProdMarked_eq_vfMarkedPStarProd W p Q.obj
  have hFull : IsFullSubcomplex (vfMarkedPStarProd W p Q.obj) := by
    rw [← hSub]
    exact pStarProdMarked_isFullSubcomplex W p Q.obj
  exact IsCartesianEdge.of_fullSubcomplex hFull hu

/-- Transfer of `IsCoCartesianEdge` from `pStarProdProj p Q.obj` to the full subcomplex
projection `vfMarkedPStarProdProj W p Q.obj`. -/
theorem vfMarkedPStarProdProj_isCoCartesianEdge_of_pStarProdProj
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.QCat.{u})
    {u : (vfMarkedPStarProd W p Q.obj) _⦋1⦌}
    (hu : IsCoCartesianEdge (pStarProdProj p Q.obj)
      ((vfMarkedPStarProd W p Q.obj).ι.app (op ⦋1⦌) u)) :
    IsCoCartesianEdge (vfMarkedPStarProdProj W p Q.obj) u := by
  have hSub : pStarProdMarked W p Q.obj = vfMarkedPStarProd W p Q.obj :=
    pStarProdMarked_eq_vfMarkedPStarProd W p Q.obj
  have hFull : IsFullSubcomplex (vfMarkedPStarProd W p Q.obj) := by
    rw [← hSub]
    exact pStarProdMarked_isFullSubcomplex W p Q.obj
  exact IsCoCartesianEdge.of_fullSubcomplex hFull hu

end CoCartesianLeftHornAndFullSubcomplex

/-! ## Section 2: Dependent-Product Retraction Lifts & Unconditional Left/Right Fibration Lifts -/

section DependentProductRetractionLifts

private lemma yonedaEquiv_symm_delta_mcl {B : SSet.{u}} (i : Fin 2) (e : B _⦋1⦌) :
    SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e =
      SSet.yonedaEquiv.symm (B.δ i e) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
      ((SSet.stdSimplex.δ i).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = B.δ i e
  have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm e) (SimplexCategory.δ i).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      (SSet.stdSimplex.δ i).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  rw [← hstd, hnat]
  exact congrArg (B.δ i) (Equiv.apply_symm_apply SSet.yonedaEquiv e)

private lemma pullback_hom_heq_mcl {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u})
    {b1 b2 : B _⦋0⦌} (h : b1 = b2)
    {f1 : pullback (SSet.yonedaEquiv.symm b1) p ⟶ Q}
    {f2 : pullback (SSet.yonedaEquiv.symm b2) p ⟶ Q}
    (heq : f1 = eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) h) ≫ f2) :
    f1 ≍ f2 := by
  cases h
  rw [eqToHom_refl, Category.id_comp] at heq
  exact heq_of_eq heq

private lemma pStarProdEquiv_yoneda_vertex_mcl {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u})
    (y : (pStarProd p Q) _⦋0⦌) :
    pStarProdEquiv p Q (SSet.yonedaEquiv.symm ((pStarProdProj p Q).app (op ⦋0⦌) y))
      ⟨SSet.yonedaEquiv.symm y, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩ =
      y.2 := by
  apply (pStarProdEquiv p Q (SSet.yonedaEquiv.symm ((pStarProdProj p Q).app (op ⦋0⦌) y))).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hid : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = 𝟙 (Δ[0] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]; rfl
  have hpb_id : pullback.lift
      (pullback.fst (SSet.yonedaEquiv.symm y.1) p ≫
        SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      (pullback.snd (SSet.yonedaEquiv.symm y.1) p)
      (by
        rw [Category.assoc]
        have hfx : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫
            SSet.yonedaEquiv.symm y.1 = SSet.yonedaEquiv.symm y.1 := by
          rw [hid, Category.id_comp]
        rw [hfx, pullback.condition]) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hid, Category.comp_id, Category.id_comp]
    · rw [pullback.lift_snd, Category.id_comp]
  change y = ⟨(SSet.yonedaEquiv.symm y.1).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), _⟩
  have hy1 : (SSet.yonedaEquiv.symm y.1).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = y.1 :=
    Equiv.apply_symm_apply SSet.yonedaEquiv y.1
  refine Sigma.ext hy1.symm ?_
  refine pullback_hom_heq_mcl p Q hy1.symm ?_
  rw [← Category.assoc]
  refine (Category.id_comp y.2).symm.trans (congrArg (· ≫ y.2) ?_).symm
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    erw [hid]
    rw [Category.comp_id, Category.id_comp]
    have hEq := congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy1.symm
    have hfst : ∀ {b1 b2 : B _⦋0⦌} (h : b1 = b2),
        eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) h) ≫
          pullback.fst (SSet.yonedaEquiv.symm b2) p =
        pullback.fst (SSet.yonedaEquiv.symm b1) p := by
      rintro b1 _ rfl; simp
    exact hfst hy1.symm
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    have hsnd : ∀ {b1 b2 : B _⦋0⦌} (h : b1 = b2),
        eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) h) ≫
          pullback.snd (SSet.yonedaEquiv.symm b2) p =
        pullback.snd (SSet.yonedaEquiv.symm b1) p := by
      rintro b1 _ rfl; simp
    exact hsnd hy1.symm

/-- Canonical inclusion of the target fiber `pullback (yonedaEquiv.symm (B.δ 0 e)) p` into
`pullback (yonedaEquiv.symm e) p`. -/
def targetFiberIncl {E B : SSet.{u}} (p : E ⟶ B) (e : B _⦋1⦌) :
    pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm e) p :=
  pullback.lift
    (pullback.fst _ p ≫ SSet.stdSimplex.δ (0 : Fin 2))
    (pullback.snd _ p)
    (by rw [Category.assoc, yonedaEquiv_symm_delta_mcl, pullback.condition])

/-- Canonical inclusion of the source fiber `pullback (yonedaEquiv.symm (B.δ 1 e)) p` into
`pullback (yonedaEquiv.symm e) p`. -/
def sourceFiberIncl {E B : SSet.{u}} (p : E ⟶ B) (e : B _⦋1⦌) :
    pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm e) p :=
  pullback.lift
    (pullback.fst _ p ≫ SSet.stdSimplex.δ (1 : Fin 2))
    (pullback.snd _ p)
    (by rw [Category.assoc, yonedaEquiv_symm_delta_mcl, pullback.condition])

/-- Explicit `1`-simplex in `pStarProd p Q` over `e` constructed from a target-fiber retraction
`r` of `targetFiberIncl p e`. -/
def pStarProdLiftOfRetraction
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (e : B _⦋1⦌)
    (y : (pStarProd p Q) _⦋0⦌)
    (hy : (pStarProdProj p Q).app (op ⦋0⦌) y = B.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p) :
    (pStarProd p Q) _⦋1⦌ :=
  SSet.yonedaEquiv
    ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)).symm
      (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)).1

lemma pStarProdLiftOfRetraction_proj
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (e : B _⦋1⦌)
    (y : (pStarProd p Q) _⦋0⦌)
    (hy : (pStarProdProj p Q).app (op ⦋0⦌) y = B.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p) :
    (pStarProdProj p Q).app (op ⦋1⦌) (pStarProdLiftOfRetraction p Q e y hy r) = e := by
  unfold pStarProdLiftOfRetraction
  rw [← SSet.yonedaEquiv_comp, ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)).symm _).2,
    Equiv.apply_symm_apply]

lemma pStarProdLiftOfRetraction_delta0
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (e : B _⦋1⦌)
    (y : (pStarProd p Q) _⦋0⦌)
    (hy : (pStarProdProj p Q).app (op ⦋0⦌) y = B.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p)
    (hr : targetFiberIncl p e ≫ r = 𝟙 _) :
    (pStarProd p Q).δ (0 : Fin 2) (pStarProdLiftOfRetraction p Q e y hy r) = y := by
  let uOver := (pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)).symm
    (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)
  have hsub : (⟨SSet.yonedaEquiv.symm ((pStarProd p Q).δ (0 : Fin 2) (SSet.yonedaEquiv uOver.1)),
      by
        rw [← yonedaEquiv_symm_delta_mcl, Equiv.symm_apply_apply, Category.assoc, uOver.2,
          yonedaEquiv_symm_delta_mcl]⟩ :
      { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q //
        g ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) }) =
      ⟨SSet.yonedaEquiv.symm y, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hy⟩ := by
    apply (pStarProdEquiv p Q (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).injective
    have hfac : SSet.yonedaEquiv.symm ((pStarProd p Q).δ (0 : Fin 2) (SSet.yonedaEquiv uOver.1)) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ uOver.1 := by
      rw [← yonedaEquiv_symm_delta_mcl, Equiv.symm_apply_apply]
    have hprop : SSet.yonedaEquiv.symm ((pStarProd p Q).δ (0 : Fin 2) (SSet.yonedaEquiv uOver.1)) ≫
        pStarProdProj p Q = SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) := by
      rw [hfac, Category.assoc, uOver.2, yonedaEquiv_symm_delta_mcl]
    have hlhs : pStarProdEquiv p Q (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))
        ⟨SSet.yonedaEquiv.symm ((pStarProd p Q).δ (0 : Fin 2) (SSet.yonedaEquiv uOver.1)), hprop⟩ =
        targetFiberIncl p e ≫ pStarProdEquiv p Q (SSet.yonedaEquiv.symm e) uOver := by
      have hnat := pStarProdEquiv_natural p Q (SSet.stdSimplex.δ (0 : Fin 2))
        (yonedaEquiv_symm_delta_mcl (0 : Fin 2) e) uOver
      have hsubEq : (⟨SSet.yonedaEquiv.symm ((pStarProd p Q).δ (0 : Fin 2) (SSet.yonedaEquiv uOver.1)),
          hprop⟩ : { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q //
            g ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) }) =
          ⟨SSet.stdSimplex.δ (0 : Fin 2) ≫ uOver.1,
            by rw [Category.assoc, uOver.2, yonedaEquiv_symm_delta_mcl]⟩ :=
        Subtype.ext hfac
      rw [hsubEq]
      exact hnat
    rw [hlhs]
    dsimp only [uOver]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hr, Category.id_comp]
    have hy1 : y.1 = B.δ (0 : Fin 2) e := hy
    rcases y with ⟨b, ψ⟩
    dsimp only at hy1 ⊢
    subst hy1
    rw [eqToHom_refl, Category.id_comp]
    exact (pStarProdEquiv_yoneda_vertex_mcl p Q ⟨B.δ (0 : Fin 2) e, ψ⟩).symm
  exact SSet.yonedaEquiv.symm.injective (congrArg Subtype.val hsub)

/-- Explicit `1`-simplex in `pStarProd p Q` over `e` constructed from a source-fiber retraction
`r` of `sourceFiberIncl p e`. -/
def pStarProdColiftOfRetraction
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (e : B _⦋1⦌)
    (x : (pStarProd p Q) _⦋0⦌)
    (hx : (pStarProdProj p Q).app (op ⦋0⦌) x = B.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p) :
    (pStarProd p Q) _⦋1⦌ :=
  SSet.yonedaEquiv
    ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)).symm
      (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hx.symm) ≫ x.2)).1

lemma pStarProdColiftOfRetraction_proj
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (e : B _⦋1⦌)
    (x : (pStarProd p Q) _⦋0⦌)
    (hx : (pStarProdProj p Q).app (op ⦋0⦌) x = B.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p) :
    (pStarProdProj p Q).app (op ⦋1⦌) (pStarProdColiftOfRetraction p Q e x hx r) = e := by
  unfold pStarProdColiftOfRetraction
  rw [← SSet.yonedaEquiv_comp, ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)).symm _).2,
    Equiv.apply_symm_apply]

lemma pStarProdColiftOfRetraction_delta1
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (e : B _⦋1⦌)
    (x : (pStarProd p Q) _⦋0⦌)
    (hx : (pStarProdProj p Q).app (op ⦋0⦌) x = B.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p)
    (hr : sourceFiberIncl p e ≫ r = 𝟙 _) :
    (pStarProd p Q).δ (1 : Fin 2) (pStarProdColiftOfRetraction p Q e x hx r) = x := by
  let uOver := (pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)).symm
    (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hx.symm) ≫ x.2)
  have hsub : (⟨SSet.yonedaEquiv.symm ((pStarProd p Q).δ (1 : Fin 2) (SSet.yonedaEquiv uOver.1)),
      by
        rw [← yonedaEquiv_symm_delta_mcl, Equiv.symm_apply_apply, Category.assoc, uOver.2,
          yonedaEquiv_symm_delta_mcl]⟩ :
      { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q //
        g ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) }) =
      ⟨SSet.yonedaEquiv.symm x, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hx⟩ := by
    apply (pStarProdEquiv p Q (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).injective
    have hfac : SSet.yonedaEquiv.symm ((pStarProd p Q).δ (1 : Fin 2) (SSet.yonedaEquiv uOver.1)) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ uOver.1 := by
      rw [← yonedaEquiv_symm_delta_mcl, Equiv.symm_apply_apply]
    have hprop : SSet.yonedaEquiv.symm ((pStarProd p Q).δ (1 : Fin 2) (SSet.yonedaEquiv uOver.1)) ≫
        pStarProdProj p Q = SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) := by
      rw [hfac, Category.assoc, uOver.2, yonedaEquiv_symm_delta_mcl]
    have hlhs : pStarProdEquiv p Q (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))
        ⟨SSet.yonedaEquiv.symm ((pStarProd p Q).δ (1 : Fin 2) (SSet.yonedaEquiv uOver.1)), hprop⟩ =
        sourceFiberIncl p e ≫ pStarProdEquiv p Q (SSet.yonedaEquiv.symm e) uOver := by
      have hnat := pStarProdEquiv_natural p Q (SSet.stdSimplex.δ (1 : Fin 2))
        (yonedaEquiv_symm_delta_mcl (1 : Fin 2) e) uOver
      have hsubEq : (⟨SSet.yonedaEquiv.symm ((pStarProd p Q).δ (1 : Fin 2) (SSet.yonedaEquiv uOver.1)),
          hprop⟩ : { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q //
            g ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) }) =
          ⟨SSet.stdSimplex.δ (1 : Fin 2) ≫ uOver.1,
            by rw [Category.assoc, uOver.2, yonedaEquiv_symm_delta_mcl]⟩ :=
        Subtype.ext hfac
      rw [hsubEq]
      exact hnat
    rw [hlhs]
    dsimp only [uOver]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hr, Category.id_comp]
    have hx1 : x.1 = B.δ (1 : Fin 2) e := hx
    rcases x with ⟨b, ψ⟩
    dsimp only at hx1 ⊢
    subst hx1
    rw [eqToHom_refl, Category.id_comp]
    exact (pStarProdEquiv_yoneda_vertex_mcl p Q ⟨B.δ (1 : Fin 2) e, ψ⟩).symm
  exact SSet.yonedaEquiv.symm.injective (congrArg Subtype.val hsub)

/-- The `max` homotopy `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(t, s) ↦ max t s`, which fixes vertex `1`
and contracts `Δ[1]` onto vertex `1` (`δ 0`). -/
private def deltaOneMaxHomotopy : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun k ↦ max ((SSet.stdSimplex.objEquiv p.1).toOrderHom k)
                     ((SSet.stdSimplex.objEquiv p.2).toOrderHom k),
         fun a b hab ↦ max_le_max ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab)
                                  ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab)⟩)
  naturality U V f := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.objEquiv.injective
    ext k; rfl

/-- **Unconditional target-fiber retraction for any `LeftFibration` over `Δ[1]`**:
for any `LeftFibration q : E' ⟶ Δ[1]`, the target-fiber inclusion
`pullback.snd (δ 0) q : pullback (δ 0) q ⟶ E'` has a strict retraction
`r : E' ⟶ pullback (δ 0) q` (`pullback.snd (δ 0) q ≫ r = 𝟙 _`). -/
theorem leftFibration_deltaOne_targetFiber_retraction
    {E' : SSet.{u}} (q : E' ⟶ (Δ[1] : SSet.{u})) [LeftFibration q] :
    ∃ r : E' ⟶ pullback (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q,
      pullback.snd (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q ≫ r = 𝟙 _ := by
  let i : pullback (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q ⟶ E' :=
    pullback.snd (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q
  let j : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  have hi : Mono i := inferInstance
  have hj : leftAnodyneExtensions j := deltaOne_mem_leftAnodyneExtensions
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i j
  have hsq_anod : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_pushoutObjObjι sq hj
  have hlift : HasLiftingProperty sq.ι q :=
    leftAnodyneExtensions_hasLiftingProperty hsq_anod
  let topLeft : pullback (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q ⊗ (Δ[1] : SSet.{u}) ⟶ E' :=
    SemiCartesianMonoidalCategory.fst _ _ ≫ i
  let topRight : E' ⊗ (Δ[0] : SSet.{u}) ⟶ E' :=
    SemiCartesianMonoidalCategory.fst _ _
  have htop_comm : (i ▷ (Δ[0] : SSet.{u})) ≫ topRight =
      (pullback (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q ◁ j) ≫ topLeft := by
    dsimp only [topLeft, topRight]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  let top := sq.isPushout.desc topRight topLeft htop_comm
  let bot : E' ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (q ▷ (Δ[1] : SSet.{u})) ≫ deltaOneMaxHomotopy
  have hsq_comm : top ≫ q = sq.ι ≫ bot := by
    apply sq.isPushout.hom_ext
    · rw [← Category.assoc, sq.isPushout.inl_desc, ← Category.assoc, sq.inl_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨x, t⟩
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      have h0 : ((SSet.stdSimplex.objEquiv (j.app U t)).toOrderHom k) = 0 := by
        have ht0 : (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 := Fin.eq_zero _
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom k) = 0
        rw [ht0]; rfl
      change (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k =
        max ((SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k)
            ((SSet.stdSimplex.objEquiv (j.app U t)).toOrderHom k)
      rw [h0]
      exact (max_eq_left (Fin.zero_le _)).symm
    · rw [← Category.assoc, sq.isPushout.inr_desc, ← Category.assoc, sq.inr_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨x, s⟩
      have hqx : q.app U (i.app U x) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U
            ((pullback.fst (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q).app U x) :=
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (pullback.condition (f := (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) (g := q)) U) x).symm
      apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      have h1 : ((SSet.stdSimplex.objEquiv (q.app U (i.app U x))).toOrderHom k) = 1 := by
        rw [hqx]
        have ht0 : (SSet.stdSimplex.objEquiv
            ((pullback.fst (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q).app U x)).toOrderHom k = 0 :=
          Fin.eq_zero _
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv
              ((pullback.fst (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q).app U x)).toOrderHom k) = 1
        rw [ht0]; rfl
      change (SSet.stdSimplex.objEquiv (q.app U (i.app U x))).toOrderHom k =
        max ((SSet.stdSimplex.objEquiv (q.app U (i.app U x))).toOrderHom k)
            ((SSet.stdSimplex.objEquiv s).toOrderHom k)
      rw [h1]
      exact (max_eq_left (Fin.le_last _)).symm
  have hcommSq : CommSq top sq.ι q bot := ⟨hsq_comm⟩
  let H : E' ⊗ (Δ[1] : SSet.{u}) ⟶ E' := hcommSq.lift
  let slice1 : E' ⟶ E' ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E')
      (SSet.stdSimplex.isTerminalObj₀.from E' ≫ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  have hH1_q : (slice1 ≫ H) ≫ q =
      SSet.stdSimplex.isTerminalObj₀.from E' ≫ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    rw [Category.assoc, hcommSq.fac_right]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    have h1 : (SSet.stdSimplex.objEquiv
        ((SSet.stdSimplex.isTerminalObj₀.from E' ≫
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app U x)).toOrderHom k = 1 := by
      have ht0 : (SSet.stdSimplex.objEquiv
          ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k = 0 := Fin.eq_zero _
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          ((SSet.stdSimplex.objEquiv
            ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k) = 1
      rw [ht0]; rfl
    change max ((SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k)
        ((SSet.stdSimplex.objEquiv
          ((SSet.stdSimplex.isTerminalObj₀.from E' ≫
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app U x)).toOrderHom k) =
      ((SSet.stdSimplex.objEquiv
        ((SSet.stdSimplex.isTerminalObj₀.from E' ≫
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app U x)).toOrderHom k)
    rw [h1]
    exact max_eq_right (Fin.le_last _)
  let r : E' ⟶ pullback (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from E') (slice1 ≫ H) hH1_q.symm
  refine ⟨r, ?_⟩
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    have hfac_left : i ≫ slice1 =
        CartesianMonoidalCategory.lift (𝟙 _)
          (SSet.stdSimplex.isTerminalObj₀.from _ ≫ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
          (i ▷ (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [slice1]
      · simp [slice1]
        rw [← Category.assoc]
        congr 1
    have hinr : (i ▷ (Δ[1] : SSet.{u})) ≫ H = topLeft := by
      change ((MonoidalCategory.curriedTensor SSet.{u}).map i).app (Δ[1] : SSet.{u}) ≫ H = topLeft
      rw [← sq.inr_ι, Category.assoc, hcommSq.fac_left, sq.isPushout.inr_desc]
    rw [← Category.assoc, hfac_left, Category.assoc, hinr]
    dsimp only [topLeft]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]

/-- **Unconditional target-fiber retraction for any `LeftFibration p : E ⟶ B`** over any
`1`-simplex `e : B _⦋1⦌`. -/
theorem leftFibration_targetFiber_retraction
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (e : B _⦋1⦌) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p,
      targetFiberIncl p e ≫ r = 𝟙 _ := by
  let q : pullback (SSet.yonedaEquiv.symm e) p ⟶ (Δ[1] : SSet.{u}) :=
    pullback.fst (SSet.yonedaEquiv.symm e) p
  have : LeftFibration q := leftFibration_of_isPullback (IsPullback.of_hasPullback _ p)
  obtain ⟨r0, hr0⟩ := leftFibration_deltaOne_targetFiber_retraction q
  let isoFib : pullback (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) q ≅
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p :=
    { hom := pullback.lift (pullback.fst _ q) (pullback.snd _ q ≫ pullback.snd _ p)
        (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← pullback.condition,
          Category.assoc, yonedaEquiv_symm_delta_mcl])
      inv := pullback.lift (pullback.fst _ p) (targetFiberIncl p e)
        (by simp [q, targetFiberIncl])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [q, targetFiberIncl, pullback.condition]
          · simp [targetFiberIncl]
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [targetFiberIncl] }
  refine ⟨r0 ≫ isoFib.hom, ?_⟩
  have hinc : targetFiberIncl p e = isoFib.inv ≫ pullback.snd _ q := by
    simp [isoFib]
  rw [hinc, Category.assoc, ← Category.assoc (pullback.snd _ q), hr0, Category.id_comp,
    isoFib.inv_hom_id]

/-- **Unconditional `1`-simplex lift in `pStarProd p Q` for any `LeftFibration p : E ⟶ B`**:
given `e : B _⦋1⦌` and `y : (pStarProd p Q) _⦋0⦌` over `B.δ 0 e`, constructs `u` over `e`
with `δ 0 u = y`. -/
theorem pStarProd_exists_lift_of_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (Q : SSet.{u}) (e : B _⦋1⦌)
    (y : (pStarProd p Q) _⦋0⦌)
    (hy : (pStarProdProj p Q).app (op ⦋0⦌) y = B.δ (0 : Fin 2) e) :
    ∃ u : (pStarProd p Q) _⦋1⦌,
      (pStarProdProj p Q).app (op ⦋1⦌) u = e ∧
      (pStarProd p Q).δ (0 : Fin 2) u = y := by
  obtain ⟨r, hr⟩ := leftFibration_targetFiber_retraction p e
  exact ⟨pStarProdLiftOfRetraction p Q e y hy r,
    pStarProdLiftOfRetraction_proj p Q e y hy r,
    pStarProdLiftOfRetraction_delta0 p Q e y hy r hr⟩

/-- **Unconditional source-fiber retraction for any `RightFibration p : E ⟶ B`** over any
`1`-simplex `e : B _⦋1⦌` (by simplicial opposite duality from `LeftFibration`). -/
theorem rightFibration_sourceFiber_retraction
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] (e : B _⦋1⦌) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p,
      sourceFiberIncl p e ≫ r = 𝟙 _ := by
  have : LeftFibration (SSet.opFunctor.map p) := leftFibration_op_of_rightFibration p
  let eOp : B.op _⦋1⦌ := SSet.opObjEquiv.symm e
  obtain ⟨rOp, hrOp⟩ := leftFibration_targetFiber_retraction (SSet.opFunctor.map p) eOp
  -- Identify `pullback (yonedaEquiv.symm e) p` opposite with `pullback (yonedaEquiv.symm eOp) (op p)`
  -- via the fact that `SSet.opFunctor` preserves pullbacks.
  have hpbE : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm e) p) ≫ (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom)
      (SSet.opFunctor.map (pullback.snd (SSet.yonedaEquiv.symm e) p))
      (SSet.yonedaEquiv.symm eOp)
      (SSet.opFunctor.map p) := by
    have h1 := (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm e) p).map SSet.opFunctor
    have hy : (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm e) =
        SSet.yonedaEquiv.symm eOp := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hinv : SSet.yonedaEquiv (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv =
          SSet.opObjEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        apply SSet.opObjEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.ext; intro k; fin_cases k <;> rfl
      rw [hinv]
      change SSet.opObjEquiv.symm ((SSet.yonedaEquiv.symm e).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = eOp
      exact congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply SSet.yonedaEquiv e)
    exact h1.of_iso (Iso.refl _) (SSet.stdSimplex.opIso.{u} ⦋1⦌) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [← hy]) (by simp)
  have hδ : B.op.δ (0 : Fin 2) eOp = SSet.opObjEquiv.symm (B.δ (1 : Fin 2) e) := by
    rw [SSet.op_δ]; rfl
  have hpb0 : IsPullback
      (SSet.opFunctor.map (pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p) ≫
        (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom)
      (SSet.opFunctor.map (pullback.snd (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p))
      (SSet.yonedaEquiv.symm (B.op.δ (0 : Fin 2) eOp))
      (SSet.opFunctor.map p) := by
    have h1 := (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).map SSet.opFunctor
    have hy : (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        SSet.opFunctor.map (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) =
        SSet.yonedaEquiv.symm (B.op.δ (0 : Fin 2) eOp) := by
      rw [hδ]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hinv : SSet.yonedaEquiv (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv =
          SSet.opObjEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.opObjEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
      rw [hinv]
      change SSet.opObjEquiv.symm ((SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        SSet.opObjEquiv.symm (B.δ (1 : Fin 2) e)
      exact congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply SSet.yonedaEquiv (B.δ (1 : Fin 2) e))
    exact h1.of_iso (Iso.refl _) (SSet.stdSimplex.opIso.{u} ⦋0⦌) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id, ← hy, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])
      (by simp)
  let isoE : (pullback (SSet.yonedaEquiv.symm e) p).op ≅
      pullback (SSet.yonedaEquiv.symm eOp) (SSet.opFunctor.map p) :=
    hpbE.isoPullback
  let iso0 : (pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p).op ≅
      pullback (SSet.yonedaEquiv.symm (B.op.δ (0 : Fin 2) eOp)) (SSet.opFunctor.map p) :=
    hpb0.isoPullback
  let r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p :=
    SSet.opFunctor.preimage (isoE.hom ≫ rOp ≫ iso0.inv)
  refine ⟨r, ?_⟩
  apply SSet.opFunctor.map_injective
  rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, SSet.opFunctor.map_preimage]
  have hincOp : SSet.opFunctor.map (sourceFiberIncl p e) ≫ isoE.hom =
      iso0.hom ≫ targetFiberIncl (SSet.opFunctor.map p) eOp := by
    apply pullback.hom_ext
    · simp only [Category.assoc, isoE, iso0, IsPullback.isoPullback_hom_fst, targetFiberIncl,
        pullback.lift_fst]
      rw [← Category.assoc (SSet.opFunctor.map (sourceFiberIncl p e)), ← SSet.opFunctor.map_comp]
      dsimp only [sourceFiberIncl]
      rw [pullback.lift_fst, SSet.opFunctor.map_comp, Category.assoc]
      have hδop : SSet.opFunctor.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫
          (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom =
          (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
        apply (cancel_epi (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv).1
        rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
      rw [hδop, ← Category.assoc, ← Category.assoc (hpb0.isoPullback.hom),
        hpb0.isoPullback_hom_fst]
    · simp only [Category.assoc, isoE, iso0, IsPullback.isoPullback_hom_snd, targetFiberIncl,
        pullback.lift_snd]
      rw [← SSet.opFunctor.map_comp]
      dsimp only [sourceFiberIncl]
      rw [pullback.lift_snd]
  rw [← Category.assoc, hincOp, Category.assoc, ← Category.assoc (targetFiberIncl _ _), hrOp,
    Category.id_comp, iso0.hom_inv_id]

/-- **Unconditional `1`-simplex colift in `pStarProd p Q` for any `RightFibration p : E ⟶ B`**:
given `e : B _⦋1⦌` and `x : (pStarProd p Q) _⦋0⦌` over `B.δ 1 e`, constructs `u` over `e`
with `δ 1 u = x`. -/
theorem pStarProd_exists_colift_of_rightFibration
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] (Q : SSet.{u}) (e : B _⦋1⦌)
    (x : (pStarProd p Q) _⦋0⦌)
    (hx : (pStarProdProj p Q).app (op ⦋0⦌) x = B.δ (1 : Fin 2) e) :
    ∃ u : (pStarProd p Q) _⦋1⦌,
      (pStarProdProj p Q).app (op ⦋1⦌) u = e ∧
      (pStarProd p Q).δ (1 : Fin 2) u = x := by
  obtain ⟨r, hr⟩ := rightFibration_sourceFiber_retraction p e
  exact ⟨pStarProdColiftOfRetraction p Q e x hx r,
    pStarProdColiftOfRetraction_proj p Q e x hx r,
    pStarProdColiftOfRetraction_delta1 p Q e x hx r hr⟩

end DependentProductRetractionLifts

/-! ## Section 3: Adjoint Horn-Extension Criteria for `pStarProdProj` and `vfMarkedPStarProdProj` -/

section AdjointHornExtensionCriteria

/-- Canonical isomorphism `pullback (i ≫ g) p ≅ pullback i (pullback.fst g p)`. -/
def pullbackCompIso {E B X Y : SSet.{u}} (p : E ⟶ B) (i : X ⟶ Y) (g : Y ⟶ B) :
    pullback (i ≫ g) p ≅ pullback i (pullback.fst g p) where
  hom := pullback.lift (pullback.fst _ p)
    (pullback.lift (pullback.fst _ p ≫ i) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition))
    (by simp)
  inv := pullback.lift (pullback.fst _ (pullback.fst g p))
    (pullback.snd _ (pullback.fst g p) ≫ pullback.snd g p)
    (by rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
      Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp [pullback.condition]
      · simp

/-- **Adjoint right-horn extension criterion for `IsCartesianEdge (pStarProdProj p Q) u`**:
an edge `u : (pStarProd p Q) _⦋1⦌` is `(pStarProdProj p Q)`-Cartesian as soon as for every `n : ℕ`,
every `g : Δ[n + 2] ⟶ B`, and every `f : Λ[n + 2, n + 2] ⟶ pStarProd p Q` over `g` with
`specialRightHornEdge f = u`, the adjoint map
`pullback (Λ[n + 2, n + 2]) (pullback.fst g p) ⟶ Q` extends along
`pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)` to `pullback g p ⟶ Q`. -/
theorem pStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (u : (pStarProd p Q) _⦋1⦌)
    (hext : ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p Q)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p Q = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
      specialRightHornEdge f = u →
      ∃ lHat : pullback g p ⟶ Q,
        pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p) ≫ lHat =
          (pullbackCompIso p (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
            pStarProdEquiv p Q ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩) :
    IsCartesianEdge (pStarProdProj p Q) u := by
  intro n f g hcomm hedge
  obtain ⟨lHat, hlHat⟩ := hext n f g hcomm hedge
  let lOver := (pStarProdEquiv p Q g).symm lHat
  refine ⟨lOver.1, ?_, lOver.2⟩
  have hsub : (⟨(SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lOver.1,
      by rw [Category.assoc, lOver.2]⟩ :
      { h : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p Q //
        h ≫ pStarProdProj p Q = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g }) = ⟨f, hcomm⟩ := by
    apply (pStarProdEquiv p Q ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)).injective
    rw [pStarProdEquiv_natural p Q (SSet.horn (n + 2) (Fin.last (n + 2))).ι rfl lOver]
    dsimp only [lOver]
    rw [Equiv.apply_symm_apply]
    have hcomp : pullback.lift
        (pullback.fst _ p ≫ (SSet.horn (n + 2) (Fin.last (n + 2))).ι) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition) =
        (pullbackCompIso p (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).hom ≫
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p) := by
      apply pullback.hom_ext <;> simp [pullbackCompIso]
    rw [hcomp, Category.assoc, hlHat, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact congrArg Subtype.val hsub

/-- **Adjoint left-horn extension criterion for `IsCoCartesianEdge (pStarProdProj p Q) u`**:
dual to `pStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext`. -/
theorem pStarProdProj_isCoCartesianEdge_of_pullback_leftHorn_ext
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (u : (pStarProd p Q) _⦋1⦌)
    (hext : ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p Q)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p Q = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
      specialLeftHornEdge f = u →
      ∃ lHat : pullback g p ⟶ Q,
        pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p) ≫ lHat =
          (pullbackCompIso p (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
            pStarProdEquiv p Q ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩) :
    IsCoCartesianEdge (pStarProdProj p Q) u := by
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f g hcomm hedge
  obtain ⟨lHat, hlHat⟩ := hext n f g hcomm hedge
  let lOver := (pStarProdEquiv p Q g).symm lHat
  refine ⟨lOver.1, ?_, lOver.2⟩
  have hsub : (⟨(SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lOver.1,
      by rw [Category.assoc, lOver.2]⟩ :
      { h : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p Q //
        h ≫ pStarProdProj p Q = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g }) = ⟨f, hcomm⟩ := by
    apply (pStarProdEquiv p Q ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)).injective
    rw [pStarProdEquiv_natural p Q (SSet.horn (n + 2) (0 : Fin (n + 3))).ι rfl lOver]
    dsimp only [lOver]
    rw [Equiv.apply_symm_apply]
    have hcomp : pullback.lift
        (pullback.fst _ p ≫ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι) (pullback.snd _ p)
        (by rw [Category.assoc]; exact pullback.condition) =
        (pullbackCompIso p (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).hom ≫
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p) := by
      apply pullback.hom_ext <;> simp [pullbackCompIso]
    rw [hcomp, Category.assoc, hlHat, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact congrArg Subtype.val hsub

private lemma vertex_mem_horn_of_ge_two_mcl (n : ℕ) (k : Fin (n + 3)) (j : Fin (n + 3)) :
    ∃ v : (Λ[n + 2, k] : SSet.{u}) _⦋0⦌,
      (SSet.horn (n + 2) k).ι.app (op ⦋0⦌) v =
        (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
  have hex : ∃ r : Fin (n + 3), r ≠ k ∧ r ≠ j := by
    by_cases h0 : k.val ≠ 0 ∧ j.val ≠ 0
    · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h).symm,
        fun h ↦ h0.2 (congrArg Fin.val h).symm⟩
    · by_cases h1 : k.val ≠ 1 ∧ j.val ≠ 1
      · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h).symm,
          fun h ↦ h1.2 (congrArg Fin.val h).symm⟩
      · exact ⟨⟨2, by omega⟩,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨r, hrk, hrj⟩ := hex
  let x : (Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
    (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
  have hx : x ∈ (SSet.horn.{u} (n + 2) k).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff]
    intro h
    have hr : r ∈ Set.range (SSet.stdSimplex.asOrderHom x) ∪ {k} := by rw [h]; trivial
    rcases hr with ⟨t, ht⟩ | hrk'
    · have ht0 : t = 0 := Fin.eq_zero t; subst ht0; exact hrj ht.symm
    · exact hrk hrk'
  exact ⟨⟨x, hx⟩, rfl⟩

/-- **Adjoint right-horn extension criterion for `IsCartesianEdge (vfMarkedPStarProdProj W p Q.obj) u`**:
because `vfMarkedPStarProd W p Q.obj` is a full subcomplex of `pStarProd p Q.obj` and every vertex
of `Δ[n + 2]` already belongs to `Λ[n + 2, n + 2]`, any extension `lHat : pullback g p ⟶ Q.obj`
of a marked horn `f : Λ[n + 2, n + 2] ⟶ vfMarkedPStarProd W p Q.obj` automatically lands in
`vfMarkedPStarProd W p Q.obj`. -/
theorem vfMarkedPStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.QCat.{u})
    (u : (vfMarkedPStarProd W p Q.obj) _⦋1⦌)
    (hext : ∀ (n : ℕ)
      (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ (vfMarkedPStarProd W p Q.obj : SSet.{u}))
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ vfMarkedPStarProdProj W p Q.obj =
        (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
      specialRightHornEdge f = u →
      ∃ lHat : pullback g p ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p) ≫ lHat =
          (pullbackCompIso p (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
            pStarProdEquiv p Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
              ⟨f ≫ (vfMarkedPStarProd W p Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    IsCartesianEdge (vfMarkedPStarProdProj W p Q.obj) u := by
  have hSub : pStarProdMarked W p Q.obj = vfMarkedPStarProd W p Q.obj :=
    pStarProdMarked_eq_vfMarkedPStarProd W p Q.obj
  have hFull : IsFullSubcomplex (vfMarkedPStarProd W p Q.obj) := by
    rw [← hSub]
    exact pStarProdMarked_isFullSubcomplex W p Q.obj
  intro n f g hcomm hedge
  obtain ⟨lHat, hlHat⟩ := hext n f g hcomm hedge
  let lOver := (pStarProdEquiv p Q.obj g).symm lHat
  have hlE1 : (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lOver.1 =
      f ≫ (vfMarkedPStarProd W p Q.obj).ι := by
    have hsub : (⟨(SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lOver.1,
        by rw [Category.assoc, lOver.2]⟩ :
        { h : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p Q.obj //
          h ≫ pStarProdProj p Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g }) =
        ⟨f ≫ (vfMarkedPStarProd W p Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩ := by
      apply (pStarProdEquiv p Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)).injective
      rw [pStarProdEquiv_natural p Q.obj (SSet.horn (n + 2) (Fin.last (n + 2))).ι rfl lOver]
      dsimp only [lOver]
      rw [Equiv.apply_symm_apply]
      have hcomp : pullback.lift
          (pullback.fst _ p ≫ (SSet.horn (n + 2) (Fin.last (n + 2))).ι) (pullback.snd _ p)
          (by rw [Category.assoc]; exact pullback.condition) =
          (pullbackCompIso p (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).hom ≫
            pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p) := by
        apply pullback.hom_ext <;> simp [pullbackCompIso]
      rw [hcomp, Category.assoc, hlHat, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact congrArg Subtype.val hsub
  have hl_mem : ∀ (U : SimplexCategoryᵒᵖ) (y : (Δ[n + 2] : SSet.{u}).obj U),
      lOver.1.app U y ∈ (vfMarkedPStarProd W p Q.obj).obj U := by
    intro U y
    apply hFull U (lOver.1.app U y)
    intro i
    let j : Fin (n + 3) := (SSet.stdSimplex.objEquiv y).toOrderHom i
    obtain ⟨v, hv⟩ := vertex_mem_horn_of_ge_two_mcl n (Fin.last (n + 2)) j
    have hyi : (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op y =
        (SSet.horn (n + 2) (Fin.last (n + 2))).ι.app (op ⦋0⦌) v := by
      rw [hv]
      apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
    rw [← NatTrans.naturality_apply lOver.1 (SimplexCategory.const ⦋0⦌ U.unop i).op y, hyi]
    change ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lOver.1).app (op ⦋0⦌) v ∈
      (vfMarkedPStarProd W p Q.obj).obj (op ⦋0⦌)
    rw [hlE1]
    exact (f.app (op ⦋0⦌) v).property
  let l : (Δ[n + 2] : SSet.{u}) ⟶ (vfMarkedPStarProd W p Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift lOver.1 (by rintro U _ ⟨y, rfl⟩; exact hl_mem U y)
  refine ⟨l, ?_, ?_⟩
  · apply (cancel_mono (vfMarkedPStarProd W p Q.obj).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact hlE1
  · change l ≫ (vfMarkedPStarProd W p Q.obj).ι ≫ pStarProdProj p Q.obj = g
    rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    exact lOver.2

/-- **Adjoint left-horn extension criterion for `IsCoCartesianEdge (vfMarkedPStarProdProj W p Q.obj) u`**:
dual to `vfMarkedPStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext`. -/
theorem vfMarkedPStarProdProj_isCoCartesianEdge_of_pullback_leftHorn_ext
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.QCat.{u})
    (u : (vfMarkedPStarProd W p Q.obj) _⦋1⦌)
    (hext : ∀ (n : ℕ)
      (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ (vfMarkedPStarProd W p Q.obj : SSet.{u}))
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ vfMarkedPStarProdProj W p Q.obj =
        (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
      specialLeftHornEdge f = u →
      ∃ lHat : pullback g p ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p) ≫ lHat =
          (pullbackCompIso p (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
            pStarProdEquiv p Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
              ⟨f ≫ (vfMarkedPStarProd W p Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    IsCoCartesianEdge (vfMarkedPStarProdProj W p Q.obj) u := by
  rw [isCoCartesianEdge_iff_leftHorn]
  have hSub : pStarProdMarked W p Q.obj = vfMarkedPStarProd W p Q.obj :=
    pStarProdMarked_eq_vfMarkedPStarProd W p Q.obj
  have hFull : IsFullSubcomplex (vfMarkedPStarProd W p Q.obj) := by
    rw [← hSub]
    exact pStarProdMarked_isFullSubcomplex W p Q.obj
  intro n f g hcomm hedge
  obtain ⟨lHat, hlHat⟩ := hext n f g hcomm hedge
  let lOver := (pStarProdEquiv p Q.obj g).symm lHat
  have hlE1 : (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lOver.1 =
      f ≫ (vfMarkedPStarProd W p Q.obj).ι := by
    have hsub : (⟨(SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lOver.1,
        by rw [Category.assoc, lOver.2]⟩ :
        { h : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p Q.obj //
          h ≫ pStarProdProj p Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g }) =
        ⟨f ≫ (vfMarkedPStarProd W p Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩ := by
      apply (pStarProdEquiv p Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)).injective
      rw [pStarProdEquiv_natural p Q.obj (SSet.horn (n + 2) (0 : Fin (n + 3))).ι rfl lOver]
      dsimp only [lOver]
      rw [Equiv.apply_symm_apply]
      have hcomp : pullback.lift
          (pullback.fst _ p ≫ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι) (pullback.snd _ p)
          (by rw [Category.assoc]; exact pullback.condition) =
          (pullbackCompIso p (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).hom ≫
            pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p) := by
        apply pullback.hom_ext <;> simp [pullbackCompIso]
      rw [hcomp, Category.assoc, hlHat, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact congrArg Subtype.val hsub
  have hl_mem : ∀ (U : SimplexCategoryᵒᵖ) (y : (Δ[n + 2] : SSet.{u}).obj U),
      lOver.1.app U y ∈ (vfMarkedPStarProd W p Q.obj).obj U := by
    intro U y
    apply hFull U (lOver.1.app U y)
    intro i
    let j : Fin (n + 3) := (SSet.stdSimplex.objEquiv y).toOrderHom i
    obtain ⟨v, hv⟩ := vertex_mem_horn_of_ge_two_mcl n (0 : Fin (n + 3)) j
    have hyi : (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op y =
        (SSet.horn (n + 2) (0 : Fin (n + 3))).ι.app (op ⦋0⦌) v := by
      rw [hv]
      apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
    rw [← NatTrans.naturality_apply lOver.1 (SimplexCategory.const ⦋0⦌ U.unop i).op y, hyi]
    change ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lOver.1).app (op ⦋0⦌) v ∈
      (vfMarkedPStarProd W p Q.obj).obj (op ⦋0⦌)
    rw [hlE1]
    exact (f.app (op ⦋0⦌) v).property
  let l : (Δ[n + 2] : SSet.{u}) ⟶ (vfMarkedPStarProd W p Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift lOver.1 (by rintro U _ ⟨y, rfl⟩; exact hl_mem U y)
  refine ⟨l, ?_, ?_⟩
  · apply (cancel_mono (vfMarkedPStarProd W p Q.obj).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact hlE1
  · change l ≫ (vfMarkedPStarProd W p Q.obj).ι ≫ pStarProdProj p Q.obj = g
    rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    exact lOver.2

end AdjointHornExtensionCriteria

/-! ## Section 4: Concrete `hcart` / `hcoCart` Specializations for Target Projections -/

section TargetProjectionSpecializations

/-- General `hcart` assembly for a marked comparison map `φ : E₁ ⟶ E₂` over `B` from a
target-fiber retraction on `p₂` plus adjoint right-horn extensions on `p₂` (unmarked) and `p₁`
(marked). Directly supplies `hcart` for `underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence`. -/
theorem hcart_marked_of_retraction_and_rightHorn_ext
    {E₁ E₂ B : SSet.{u}} (W : EdgeMarking E₁)
    {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁)
    (Q : SSet.QCat.{u})
    (hW : ∀ (b : B _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])))
    (e : B _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌)
    (hy : (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p₂)
    (hr : targetFiberIncl p₂ e ≫ r = 𝟙 _)
    (hext₂ : ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p₂ Q.obj)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p₂ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
      specialRightHornEdge f = pStarProdLiftOfRetraction p₂ Q.obj e y hy r →
      ∃ lHat : pullback g p₂ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p₂) ≫ lHat =
          (pullbackCompIso p₂ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
            pStarProdEquiv p₂ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (n : ℕ)
      (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}))
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ vfMarkedPStarProdProj W p₁ Q.obj =
        (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
      specialRightHornEdge f =
        ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌)
          (pStarProdLiftOfRetraction p₂ Q.obj e y hy r)) →
      ∃ lHat : pullback g p₁ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p₁) ≫ lHat =
          (pullbackCompIso p₁ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
            pStarProdEquiv p₁ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
              ⟨f ≫ (vfMarkedPStarProd W p₁ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
      (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd p₂ Q.obj).δ (0 : Fin 2) u = y ∧
      IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
      IsCartesianEdge (vfMarkedPStarProdProj W p₁ Q.obj)
        ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌) u) := by
  let u := pStarProdLiftOfRetraction p₂ Q.obj e y hy r
  refine ⟨u,
    pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r,
    pStarProdLiftOfRetraction_delta0 p₂ Q.obj e y hy r hr,
    pStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext p₂ Q.obj u hext₂,
    vfMarkedPStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext W p₁ Q _ hext₁⟩

/-- General `hcoCart` assembly for a marked comparison map `φ : E₁ ⟶ E₂` over `B` from a
source-fiber retraction on `p₂` plus adjoint left-horn extensions on `p₂` (unmarked) and `p₁`
(marked). Directly supplies `hcoCart` for
`overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence`. -/
theorem hcoCart_marked_of_retraction_and_leftHorn_ext
    {E₁ E₂ B : SSet.{u}} (W : EdgeMarking E₁)
    {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁)
    (Q : SSet.QCat.{u})
    (hW : ∀ (b : B _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])))
    (e : B _⦋1⦌) (x : (pStarProd p₂ Q.obj) _⦋0⦌)
    (hx : (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) x = B.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p₂)
    (hr : sourceFiberIncl p₂ e ≫ r = 𝟙 _)
    (hext₂ : ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p₂ Q.obj)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p₂ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
      specialLeftHornEdge f = pStarProdColiftOfRetraction p₂ Q.obj e x hx r →
      ∃ lHat : pullback g p₂ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p₂) ≫ lHat =
          (pullbackCompIso p₂ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
            pStarProdEquiv p₂ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (n : ℕ)
      (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}))
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ vfMarkedPStarProdProj W p₁ Q.obj =
        (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
      specialLeftHornEdge f =
        ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌)
          (pStarProdColiftOfRetraction p₂ Q.obj e x hx r)) →
      ∃ lHat : pullback g p₁ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p₁) ≫ lHat =
          (pullbackCompIso p₁ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
            pStarProdEquiv p₁ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
              ⟨f ≫ (vfMarkedPStarProd W p₁ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
      (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd p₂ Q.obj).δ (1 : Fin 2) u = x ∧
      IsCoCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
      IsCoCartesianEdge (vfMarkedPStarProdProj W p₁ Q.obj)
        ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌) u) := by
  let u := pStarProdColiftOfRetraction p₂ Q.obj e x hx r
  refine ⟨u,
    pStarProdColiftOfRetraction_proj p₂ Q.obj e x hx r,
    pStarProdColiftOfRetraction_delta1 p₂ Q.obj e x hx r hr,
    pStarProdProj_isCoCartesianEdge_of_pullback_leftHorn_ext p₂ Q.obj u hext₂,
    vfMarkedPStarProdProj_isCoCartesianEdge_of_pullback_leftHorn_ext W p₁ Q _ hext₁⟩

/-- General unmarked `hcoCart` assembly for `pStarProdPrecomp φ hφ Q.obj` (targeting
`arrowDom = internalHomPrecomp (δ 1) A.obj` in
`mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice`). -/
theorem hcoCart_unmarked_of_retraction_and_leftHorn_ext
    {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.QCat.{u})
    (e : B _⦋1⦌) (x : (pStarProd p₂ Q.obj) _⦋0⦌)
    (hx : (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) x = B.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p₂)
    (hr : sourceFiberIncl p₂ e ≫ r = 𝟙 _)
    (hext₂ : ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p₂ Q.obj)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p₂ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
      specialLeftHornEdge f = pStarProdColiftOfRetraction p₂ Q.obj e x hx r →
      ∃ lHat : pullback g p₂ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p₂) ≫ lHat =
          (pullbackCompIso p₂ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
            pStarProdEquiv p₂ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p₁ Q.obj)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p₁ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
      specialLeftHornEdge f =
        ((pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌)
          (pStarProdColiftOfRetraction p₂ Q.obj e x hx r)) →
      ∃ lHat : pullback g p₁ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p₁) ≫ lHat =
          (pullbackCompIso p₁ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
            pStarProdEquiv p₁ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩) :
    ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
      (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd p₂ Q.obj).δ (1 : Fin 2) u = x ∧
      IsCoCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
      IsCoCartesianEdge (pStarProdProj p₁ Q.obj)
        ((pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u) := by
  let u := pStarProdColiftOfRetraction p₂ Q.obj e x hx r
  refine ⟨u,
    pStarProdColiftOfRetraction_proj p₂ Q.obj e x hx r,
    pStarProdColiftOfRetraction_delta1 p₂ Q.obj e x hx r hr,
    pStarProdProj_isCoCartesianEdge_of_pullback_leftHorn_ext p₂ Q.obj u hext₂,
    pStarProdProj_isCoCartesianEdge_of_pullback_leftHorn_ext p₁ Q.obj _ hext₁⟩

/-- General unmarked `hcart` assembly for `pStarProdPrecomp φ hφ Q.obj` (targeting
`arrowCod = internalHomPrecomp (δ 0) A.obj` in
`mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice`). -/
theorem hcart_unmarked_of_retraction_and_rightHorn_ext
    {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.QCat.{u})
    (e : B _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌)
    (hy : (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p₂)
    (hr : targetFiberIncl p₂ e ≫ r = 𝟙 _)
    (hext₂ : ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p₂ Q.obj)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p₂ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
      specialRightHornEdge f = pStarProdLiftOfRetraction p₂ Q.obj e y hy r →
      ∃ lHat : pullback g p₂ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p₂) ≫ lHat =
          (pullbackCompIso p₂ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
            pStarProdEquiv p₂ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p₁ Q.obj)
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
      (hcomm : f ≫ pStarProdProj p₁ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
      specialRightHornEdge f =
        ((pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌)
          (pStarProdLiftOfRetraction p₂ Q.obj e y hy r)) →
      ∃ lHat : pullback g p₁ ⟶ Q.obj,
        pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p₁) ≫ lHat =
          (pullbackCompIso p₁ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
            pStarProdEquiv p₁ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩) :
    ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
      (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd p₂ Q.obj).δ (0 : Fin 2) u = y ∧
      IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
      IsCartesianEdge (pStarProdProj p₁ Q.obj)
        ((pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u) := by
  let u := pStarProdLiftOfRetraction p₂ Q.obj e y hy r
  refine ⟨u,
    pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r,
    pStarProdLiftOfRetraction_delta0 p₂ Q.obj e y hy r hr,
    pStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext p₂ Q.obj u hext₂,
    pStarProdProj_isCartesianEdge_of_pullback_rightHorn_ext p₁ Q.obj _ hext₁⟩

end TargetProjectionSpecializations

/-! ## Section 5: Fiberwise All-Edges Marking, Target-Fiber Iso, and `hfib` Groupoidification -/

section FiberwiseAllEdgesAndGroupoidification

/-- The maximal edge marking on a simplicial set `X`, in which every `1`-simplex is marked. -/
def allEdgesMarking (X : SSet.{u}) : EdgeMarking X where
  marked _ := True
  id_marked _ := trivial

/-- **Unconditional fiberwise all-edges marking for `underSliceLeftRoof`**:
for any functor `ell : A ⟶ L` of quasicategories and any vertices `x b : A.obj _⦋0⦌`,
the pulled-back marking on the fiber of `underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x`
over `b` marks **every** `1`-simplex (so fiberwise localization is groupoidification). -/
theorem underSliceLeftRoofFiber_marking_eq_allEdges
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    pullbackEdgeMarkingAlong
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x) =
      allEdgesMarking
        (pullback (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) := by
  let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
  have hpred : (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
      (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)).marked =
      (allEdgesMarking (pullback (endpointVertex A.obj b) p₁)).marked := by
    funext e
    apply propext
    change (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x).marked
        ((pullback.snd (endpointVertex A.obj b) p₁).app (op ⦋1⦌) e) ↔ True
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [underSliceLeftRoofMarking_iff_rightEval_saturated ell x]
    change (saturatedEdgeMarking ell).marked
      ((pullback.snd (endpointVertex A.obj b) p₁ ≫ p₁).app (op ⦋1⦌) e)
    have hpb : pullback.snd (endpointVertex A.obj b) p₁ ≫ p₁ =
        pullback.fst (endpointVertex A.obj b) p₁ ≫ endpointVertex A.obj b :=
      pullback.condition.symm
    rw [hpb]
    have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    change (saturatedEdgeMarking ell).marked (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b)
    rw [hconst]
    exact (saturatedEdgeMarking ell).id_marked b
  cases h1 : pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
      (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x) with
  | mk m1 _ =>
    cases h2 : allEdgesMarking (pullback (endpointVertex A.obj b) p₁) with
    | mk m2 _ =>
      rw [h1, h2] at hpred
      dsimp only at hpred
      subst hpred
      rfl

/-- **Unconditional fiberwise all-edges marking for `overSliceRightRoof`**:
dual to `underSliceLeftRoofFiber_marking_eq_allEdges`. -/
theorem overSliceRightRoofFiber_marking_eq_allEdges
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    pullbackEdgeMarkingAlong
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x) =
      allEdgesMarking
        (pullback (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) := by
  let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
  have hpred : (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
      (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)).marked =
      (allEdgesMarking (pullback (endpointVertex A.obj b) p₁)).marked := by
    funext e
    apply propext
    change (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x).marked
        ((pullback.snd (endpointVertex A.obj b) p₁).app (op ⦋1⦌) e) ↔ True
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [overSliceRightRoofMarking_iff_leftEval_saturated ell x]
    change (saturatedEdgeMarking ell).marked
      ((pullback.snd (endpointVertex A.obj b) p₁ ≫ p₁).app (op ⦋1⦌) e)
    have hpb : pullback.snd (endpointVertex A.obj b) p₁ ≫ p₁ =
        pullback.fst (endpointVertex A.obj b) p₁ ≫ endpointVertex A.obj b :=
      pullback.condition.symm
    rw [hpb]
    have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    change (saturatedEdgeMarking ell).marked (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b)
    rw [hconst]
    exact (saturatedEdgeMarking ell).id_marked b
  cases h1 : pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
      (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x) with
  | mk m1 _ =>
    cases h2 : allEdgesMarking (pullback (endpointVertex A.obj b) p₁) with
    | mk m2 _ =>
      rw [h1, h2] at hpred
      dsimp only at hpred
      subst hpred
      rfl

/-- Canonical pullback-pasting isomorphism identifying the fiber of `underSliceLeftRoofPullback ell x`
over `b : A.obj _⦋0⦌` with the fiber of `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell x)`
over `ell b`. -/
def underSliceLeftRoofPullbackFiber_iso
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    pullback (endpointVertex A.obj b)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ≅
      pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) := by
  let pL := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  have hcomp : endpointVertex A.obj b ≫ ell.hom =
      endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
  exact (pullbackCompIso pL (endpointVertex A.obj b) ell.hom).symm ≪≫
    eqToIso (congrArg (fun f ↦ pullback f pL) hcomp)

/-- Canonical pullback-pasting isomorphism identifying the fiber of `overSliceRightRoofPullback ell x`
over `b : A.obj _⦋0⦌` with the fiber of `overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell x)`
over `ell b`. -/
def overSliceRightRoofPullbackFiber_iso
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    pullback (endpointVertex A.obj b)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ≅
      pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) := by
  let pL := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  have hcomp : endpointVertex A.obj b ≫ ell.hom =
      endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
  exact (pullbackCompIso pL (endpointVertex A.obj b) ell.hom).symm ≪≫
    eqToIso (congrArg (fun f ↦ pullback f pL) hcomp)

/-- Exact groupoidification reduction of `hfib` in
`underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence`:
because every edge in the fiber `underSliceLeftRoof(A, W_sat, x)_b` is unconditionally marked,
`hfib b` is equivalent to `MappingQuasicategoryLocalizationProperty (allEdgesMarking _)` on the
fiber map. -/
theorem underSliceLeftRoof_hfib_of_allEdges_localization
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hloc :
      let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
      let p₂ := pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
      MappingQuasicategoryLocalizationProperty
        (allEdgesMarking (pullback (endpointVertex A.obj b) p₁))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
            (pullback.snd (endpointVertex A.obj b) p₁ ≫
              underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                  (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩)) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  dsimp only
  rw [underSliceLeftRoofFiber_marking_eq_allEdges ell x b]
  exact hloc

/-- Exact groupoidification reduction of `hfib` in
`overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence`:
dual to `underSliceLeftRoof_hfib_of_allEdges_localization`. -/
theorem overSliceRightRoof_hfib_of_allEdges_localization
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hloc :
      let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
      let p₂ := pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
          (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
          (qcatIsofibration_pullback_fst _ _
            (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
      MappingQuasicategoryLocalizationProperty
        (allEdgesMarking (pullback (endpointVertex A.obj b) p₁))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
            (pullback.snd (endpointVertex A.obj b) p₁ ≫
              overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x)
            (by
              rw [Category.assoc]
              have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                  (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩)) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  dsimp only
  rw [overSliceRightRoofFiber_marking_eq_allEdges ell x b]
  exact hloc

end FiberwiseAllEdgesAndGroupoidification

end MarkedCartesianLifts
end Infinity
end LeanLCAExactChallenge
