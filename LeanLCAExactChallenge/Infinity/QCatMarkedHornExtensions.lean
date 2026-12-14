/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.QCatMarkedCartesianLifts
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectBridgeRelaxed

/-!
# Concrete Marked & Unmarked Horn Extensions and Endpoint Retractions

This module discharges the concrete endpoint retraction and pullback-transfer obligations
for the `hcart` / `hcoCart` assembly theorems in `QCatMarkedCartesianLifts.lean`:

1. **Pullback pasting**: Canonical pullback-base isomorphisms transferring target-fiber
   retractions, source-fiber retractions, and adjoint outer-horn extensions from a base
   projection `p : E ⟶ B'` to any base-changed projection `pullback.fst f p : pullback f p ⟶ B`.
2. **Unconditional endpoint retractions for `arrowCod` (`δ 0`) and `arrowDom` (`δ 1`)**:
   Using `pre_innerAnodyne_mem_monomorphisms_rlp` on the inner horn `Λ[2, 1] ↪ Δ[2]`,
   constructs unconditional target-fiber retractions for `internalHomPrecomp (δ 0) X.obj`
   and unconditional source-fiber retractions for `internalHomPrecomp (δ 1) X.obj` for any
   quasicategory `X`, together with their base changes along any `ell : A ⟶ L`.
3. **Unmarked `hcoCart` / `hcart` for `arrowDom` and `arrowCod`**:
   Applies `MarkedCartesianLifts.hcoCart_unmarked_of_retraction_and_leftHorn_ext` and
   `MarkedCartesianLifts.hcart_unmarked_of_retraction_and_rightHorn_ext` with the unconditional
   retractions above to produce the exact `hcoCart` / `hcart` inputs required by
   `QCatFiberwiseLocalizationTransfer.lean` and `MetrizableDGDirectBridgeRelaxed.lean`.
4. **Marked `hcart` / `hcoCart` for `underSliceLeftRoofRightEval` / `overSliceRightRoofLeftEval`**:
   Applies `MarkedCartesianLifts.hcart_marked_of_retraction_and_rightHorn_ext` and
   `MarkedCartesianLifts.hcoCart_marked_of_retraction_and_leftHorn_ext` together with pullback
   transfer to produce the exact `hcart` / `hcoCart` inputs required by
   `QCatLeftRoofRightPullbackEquiv.lean`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace MarkedHornExtensions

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
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.DirectStabilityBridge
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.DirectBridgeRelaxed
open LeanLCAExactChallenge.Infinity
open scoped MonoidalCategory MonoidalClosed Classical

local instance mheQCatQuasicategory (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: Pullback Pasting for Endpoint Retractions & Adjoint Outer-Horn Extensions -/

section PullbackPasting

private lemma yonedaEquiv_symm_comp_mhe {B B' : SSet.{u}} (f : B ⟶ B') {n : SimplexCategory}
    (x : B.obj (op n)) :
    SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app (op n) x) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma map_delta_mhe {B B' : SSet.{u}} (f : B ⟶ B') (i : Fin 2) (e : B _⦋1⦌) :
    f.app (op ⦋0⦌) (B.δ i e) = B'.δ i (f.app (op ⦋1⦌) e) :=
  NatTrans.naturality_apply f (SimplexCategory.δ i).op e

private lemma yonedaEquiv_symm_delta_mhe {B : SSet.{u}} (i : Fin 2) (e : B _⦋1⦌) :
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

/-- Canonical pullback-pasting isomorphism `pullback g (pullback.fst f p) ≅ pullback (g ≫ f) p`. -/
def pullbackBaseIso {E B B' X : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B') (g : X ⟶ B) :
    pullback g (pullback.fst f p) ≅ pullback (g ≫ f) p where
  hom := pullback.lift
    (pullback.fst g (pullback.fst f p))
    (pullback.snd g (pullback.fst f p) ≫ pullback.snd f p)
    (by rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc])
  inv := pullback.lift
    (pullback.fst (g ≫ f) p)
    (pullback.lift (pullback.fst (g ≫ f) p ≫ g) (pullback.snd (g ≫ f) p)
      (by rw [Category.assoc, pullback.condition]))
    (by rw [pullback.lift_fst])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp [pullback.condition]
      · simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

/-- `targetFiberIncl p e` is always a monomorphism. -/
instance targetFiberIncl_mono {E B : SSet.{u}} (p : E ⟶ B) (e : B _⦋1⦌) :
    Mono (targetFiberIncl p e) where
  right_cancellation {Z} g₁ g₂ h := by
    apply pullback.hom_ext
    · have hfst := congrArg (· ≫ pullback.fst (SSet.yonedaEquiv.symm e) p) h
      simp only [Category.assoc, targetFiberIncl, pullback.lift_fst] at hfst
      have hδ : Mono (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :=
        inferInstance
      exact hδ.right_cancellation _ _ (by simpa [Category.assoc] using hfst)
    · have hsnd := congrArg (· ≫ pullback.snd (SSet.yonedaEquiv.symm e) p) h
      simpa only [Category.assoc, targetFiberIncl, pullback.lift_snd] using hsnd

/-- `sourceFiberIncl p e` is always a monomorphism. -/
instance sourceFiberIncl_mono {E B : SSet.{u}} (p : E ⟶ B) (e : B _⦋1⦌) :
    Mono (sourceFiberIncl p e) where
  right_cancellation {Z} g₁ g₂ h := by
    apply pullback.hom_ext
    · have hfst := congrArg (· ≫ pullback.fst (SSet.yonedaEquiv.symm e) p) h
      simp only [Category.assoc, sourceFiberIncl, pullback.lift_fst] at hfst
      have hδ : Mono (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :=
        inferInstance
      exact hδ.right_cancellation _ _ (by simpa [Category.assoc] using hfst)
    · have hsnd := congrArg (· ≫ pullback.snd (SSet.yonedaEquiv.symm e) p) h
      simpa only [Category.assoc, sourceFiberIncl, pullback.lift_snd] using hsnd

private lemma eqToHom_pullback_fst_mhe {E B' X : SSet.{u}} (p : E ⟶ B')
    {g₁ g₂ : X ⟶ B'} (h : g₁ = g₂) :
    eqToHom (congrArg (fun g ↦ pullback g p) h) ≫ pullback.fst g₂ p = pullback.fst g₁ p := by
  cases h; simp

private lemma eqToHom_pullback_snd_mhe {E B' X : SSet.{u}} (p : E ⟶ B')
    {g₁ g₂ : X ⟶ B'} (h : g₁ = g₂) :
    eqToHom (congrArg (fun g ↦ pullback g p) h) ≫ pullback.snd g₂ p = pullback.snd g₁ p := by
  cases h; simp

/-- Induced target-fiber retraction on `pullback.fst f p` from a target-fiber retraction on `p`. -/
def pullbackTargetFiberRetraction {E B B' : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B') (e : B _⦋1⦌)
    (r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))) p) :
    pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) (pullback.fst f p) :=
  (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
    eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e)) ≫
    r' ≫
    eqToHom (congrArg (fun g ↦ pullback g p)
      (by rw [← map_delta_mhe f 0 e, ← yonedaEquiv_symm_comp_mhe f (B.δ (0 : Fin 2) e)])) ≫
    (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).inv

lemma pullbackTargetFiberRetraction_spec {E B B' : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B')
    (e : B _⦋1⦌)
    (r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))) p)
    (hr' : targetFiberIncl p (f.app (op ⦋1⦌) e) ≫ r' = 𝟙 _) :
    targetFiberIncl (pullback.fst f p) e ≫ pullbackTargetFiberRetraction f p e r' = 𝟙 _ := by
  have heq0 : SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) ≫ f =
      SSet.yonedaEquiv.symm (B'.δ (0 : Fin 2) (f.app (op ⦋1⦌) e)) := by
    rw [yonedaEquiv_symm_comp_mhe f (B.δ (0 : Fin 2) e), map_delta_mhe f 0 e]
  have hcomm : targetFiberIncl (pullback.fst f p) e ≫
      (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
      eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e)) =
      (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).hom ≫
      eqToHom (congrArg (fun g ↦ pullback g p) heq0) ≫
      targetFiberIncl p (f.app (op ⦋1⦌) e) := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      dsimp only [targetFiberIncl, pullbackBaseIso]
      rw [eqToHom_pullback_fst_mhe p (yonedaEquiv_symm_comp_mhe f e),
        pullback.lift_fst, pullback.lift_fst, pullback.lift_fst,
        ← Category.assoc (eqToHom _), eqToHom_pullback_fst_mhe p heq0,
        ← Category.assoc, pullback.lift_fst]
    · simp only [Category.assoc]
      dsimp only [targetFiberIncl, pullbackBaseIso]
      rw [eqToHom_pullback_snd_mhe p (yonedaEquiv_symm_comp_mhe f e),
        pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        pullback.lift_snd, eqToHom_pullback_snd_mhe p heq0, pullback.lift_snd]
  dsimp only [pullbackTargetFiberRetraction]
  calc targetFiberIncl (pullback.fst f p) e ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
        eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e)) ≫
        r' ≫ eqToHom (congrArg (fun g ↦ pullback g p) heq0.symm) ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).inv
      = (targetFiberIncl (pullback.fst f p) e ≫
          (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e))) ≫
        r' ≫ eqToHom (congrArg (fun g ↦ pullback g p) heq0.symm) ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).inv := by
        simp only [Category.assoc]
    _ = ((pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) heq0) ≫
          targetFiberIncl p (f.app (op ⦋1⦌) e)) ≫
        r' ≫ eqToHom (congrArg (fun g ↦ pullback g p) heq0.symm) ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).inv := by
        rw [hcomm]
    _ = 𝟙 _ := by
        simp only [Category.assoc]
        rw [← Category.assoc (targetFiberIncl p _), hr', Category.id_comp,
          ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
          Category.id_comp, Iso.hom_inv_id]

/-- Induced source-fiber retraction on `pullback.fst f p` from a source-fiber retraction on `p`. -/
def pullbackSourceFiberRetraction {E B B' : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B') (e : B _⦋1⦌)
    (r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))) p) :
    pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) (pullback.fst f p) :=
  (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
    eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e)) ≫
    r' ≫
    eqToHom (congrArg (fun g ↦ pullback g p)
      (by rw [← map_delta_mhe f 1 e, ← yonedaEquiv_symm_comp_mhe f (B.δ (1 : Fin 2) e)])) ≫
    (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).inv

lemma pullbackSourceFiberRetraction_spec {E B B' : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B')
    (e : B _⦋1⦌)
    (r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))) p)
    (hr' : sourceFiberIncl p (f.app (op ⦋1⦌) e) ≫ r' = 𝟙 _) :
    sourceFiberIncl (pullback.fst f p) e ≫ pullbackSourceFiberRetraction f p e r' = 𝟙 _ := by
  have heq1 : SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) ≫ f =
      SSet.yonedaEquiv.symm (B'.δ (1 : Fin 2) (f.app (op ⦋1⦌) e)) := by
    rw [yonedaEquiv_symm_comp_mhe f (B.δ (1 : Fin 2) e), map_delta_mhe f 1 e]
  have hcomm : sourceFiberIncl (pullback.fst f p) e ≫
      (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
      eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e)) =
      (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).hom ≫
      eqToHom (congrArg (fun g ↦ pullback g p) heq1) ≫
      sourceFiberIncl p (f.app (op ⦋1⦌) e) := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      dsimp only [sourceFiberIncl, pullbackBaseIso]
      rw [eqToHom_pullback_fst_mhe p (yonedaEquiv_symm_comp_mhe f e),
        pullback.lift_fst, pullback.lift_fst, pullback.lift_fst,
        ← Category.assoc (eqToHom _), eqToHom_pullback_fst_mhe p heq1,
        ← Category.assoc, pullback.lift_fst]
    · simp only [Category.assoc]
      dsimp only [sourceFiberIncl, pullbackBaseIso]
      rw [eqToHom_pullback_snd_mhe p (yonedaEquiv_symm_comp_mhe f e),
        pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        pullback.lift_snd, eqToHom_pullback_snd_mhe p heq1, pullback.lift_snd]
  dsimp only [pullbackSourceFiberRetraction]
  calc sourceFiberIncl (pullback.fst f p) e ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
        eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e)) ≫
        r' ≫ eqToHom (congrArg (fun g ↦ pullback g p) heq1.symm) ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).inv
      = (sourceFiberIncl (pullback.fst f p) e ≫
          (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) (yonedaEquiv_symm_comp_mhe f e))) ≫
        r' ≫ eqToHom (congrArg (fun g ↦ pullback g p) heq1.symm) ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).inv := by
        simp only [Category.assoc]
    _ = ((pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) heq1) ≫
          sourceFiberIncl p (f.app (op ⦋1⦌) e)) ≫
        r' ≫ eqToHom (congrArg (fun g ↦ pullback g p) heq1.symm) ≫
        (pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).inv := by
        rw [hcomm]
    _ = 𝟙 _ := by
        simp only [Category.assoc]
        rw [← Category.assoc (sourceFiberIncl p _), hr', Category.id_comp,
          ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
          Category.id_comp, Iso.hom_inv_id]

/-- Pullback stability of target-fiber retractions. -/
theorem pullback_targetFiber_retraction_of_base {E B B' : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B')
    (e : B _⦋1⦌)
    (h : ∃ r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))) p,
      targetFiberIncl p (f.app (op ⦋1⦌) e) ≫ r' = 𝟙 _) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) (pullback.fst f p),
      targetFiberIncl (pullback.fst f p) e ≫ r = 𝟙 _ := by
  obtain ⟨r', hr'⟩ := h
  exact ⟨pullbackTargetFiberRetraction f p e r', pullbackTargetFiberRetraction_spec f p e r' hr'⟩

/-- Pullback stability of source-fiber retractions. -/
theorem pullback_sourceFiber_retraction_of_base {E B B' : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B')
    (e : B _⦋1⦌)
    (h : ∃ r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))) p,
      sourceFiberIncl p (f.app (op ⦋1⦌) e) ≫ r' = 𝟙 _) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e) (pullback.fst f p) ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) (pullback.fst f p),
      sourceFiberIncl (pullback.fst f p) e ≫ r = 𝟙 _ := by
  obtain ⟨r', hr'⟩ := h
  exact ⟨pullbackSourceFiberRetraction f p e r', pullbackSourceFiberRetraction_spec f p e r' hr'⟩

/-- Naturality of `pullbackBaseIso` with respect to a morphism `i : X₀ ⟶ X` over `B`. -/
lemma pullbackBaseIso_natural {E B B' X₀ X : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B')
    (i : X₀ ⟶ X) (g : X ⟶ B) :
    pullback.snd i (pullback.fst g (pullback.fst f p)) ≫ (pullbackBaseIso f p g).hom =
      (pullbackCompIso (pullback.fst f p) i g).inv ≫
        (pullbackBaseIso f p (i ≫ g)).hom ≫
        eqToHom (congrArg (fun h ↦ pullback h p) (Category.assoc i g f)) ≫
        (pullbackCompIso p i (g ≫ f)).hom ≫
        pullback.snd i (pullback.fst (g ≫ f) p) := by
  apply pullback.hom_ext
  · dsimp only [pullbackBaseIso, pullbackCompIso]
    simp only [Category.assoc]
    have hinner : pullback.lift (pullback.fst (i ≫ g ≫ f) p)
        (pullback.lift (pullback.fst (i ≫ g ≫ f) p ≫ i) (pullback.snd (i ≫ g ≫ f) p)
          (by rw [Category.assoc, pullback.condition]))
        (by rw [pullback.lift_fst]) ≫
        pullback.snd i (pullback.fst (g ≫ f) p) ≫ pullback.fst (g ≫ f) p =
        pullback.fst (i ≫ g ≫ f) p ≫ i := by
      rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_snd, pullback.lift_fst]
    rw [pullback.lift_fst, ← pullback.condition, hinner,
      ← Category.assoc (eqToHom _), eqToHom_pullback_fst_mhe p (Category.assoc i g f),
      ← Category.assoc (pullback.lift (pullback.fst (i ≫ g) _) _ _),
      pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
  · dsimp only [pullbackBaseIso, pullbackCompIso]
    simp only [Category.assoc]
    have hinner : pullback.lift (pullback.fst (i ≫ g ≫ f) p)
        (pullback.lift (pullback.fst (i ≫ g ≫ f) p ≫ i) (pullback.snd (i ≫ g ≫ f) p)
          (by rw [Category.assoc, pullback.condition]))
        (by rw [pullback.lift_fst]) ≫
        pullback.snd i (pullback.fst (g ≫ f) p) ≫ pullback.snd (g ≫ f) p =
        pullback.snd (i ≫ g ≫ f) p := by
      rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_snd, pullback.lift_snd]
    rw [pullback.lift_snd, hinner, eqToHom_pullback_snd_mhe p (Category.assoc i g f),
      pullback.lift_snd, ← Category.assoc (pullback.lift _ _ _), pullback.lift_snd, Category.assoc]

end PullbackPasting

/-! ## Section 2: Unconditional Endpoint Retractions for `arrowCod` (`δ 0`) and `arrowDom` (`δ 1`) -/

section ArrowEndpointRetractions

/-- The pointwise-max map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def deltaOneMaxMap : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        { toFun := fun i ↦ max (SSet.stdSimplex.objEquiv p.1 i) (SSet.stdSimplex.objEquiv p.2 i)
          monotone' := fun _ _ h ↦ max_le_max
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h)
            ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h) })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p; apply SSet.stdSimplex.ext; intro i; rfl

/-- The pointwise-min map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def deltaOneMinMap : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        { toFun := fun i ↦ min (SSet.stdSimplex.objEquiv p.1 i) (SSet.stdSimplex.objEquiv p.2 i)
          monotone' := fun _ _ h ↦ min_le_min
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h)
            ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h) })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p; apply SSet.stdSimplex.ext; intro i; rfl

private lemma mem_horn_two_one_iff {d : ℕ} (α : (Δ[2] : SSet.{u}) _⦋d⦌) :
    α ∈ (SSet.horn.{u} 2 (1 : Fin 3)).obj (op ⦋d⦌) ↔
      (∀ j : Fin (d + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1) ∨
      (∀ j : Fin (d + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val) := by
  rw [SSet.mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨i, hi, hnot⟩
    have hi02 : i = 0 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi02 with rfl | rfl
    · right
      intro j
      have hne : SSet.stdSimplex.objEquiv α j ≠ (0 : Fin 3) := fun h ↦ hnot ⟨j, h⟩
      exact Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
    · left
      intro j
      have hne : SSet.stdSimplex.objEquiv α j ≠ (2 : Fin 3) := fun h ↦ hnot ⟨j, h⟩
      have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
      have hne2 : (SSet.stdSimplex.objEquiv α j).val ≠ 2 := fun h2 ↦ hne (Fin.ext h2)
      omega
  · rintro (hle | hge)
    · refine ⟨(2 : Fin 3), by decide, ?_⟩
      rintro ⟨j, hj⟩
      have h1 := hle j
      have h2 : (SSet.stdSimplex.objEquiv α j).val = 2 := congrArg Fin.val hj
      omega
    · refine ⟨(0 : Fin 3), by decide, ?_⟩
      rintro ⟨j, hj⟩
      have h1 := hge j
      have h0 : (SSet.stdSimplex.objEquiv α j).val = 0 := congrArg Fin.val hj
      omega

private def hornTwoOneLeOne {d : ℕ} (α : (Δ[2] : SSet.{u}) _⦋d⦌)
    (h : ∀ j : Fin (d + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1) : (Δ[1] : SSet.{u}) _⦋d⦌ :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      { toFun := fun j ↦ ⟨(SSet.stdSimplex.objEquiv α j).val, Nat.lt_succ_of_le (h j)⟩
        monotone' := fun _ _ hab ↦
          Fin.mk_le_mk.2 ((SSet.stdSimplex.objEquiv α).toOrderHom.monotone hab) })

private def hornTwoOneGeOne {d : ℕ} (α : (Δ[2] : SSet.{u}) _⦋d⦌)
    (h : ∀ j : Fin (d + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val) : (Δ[1] : SSet.{u}) _⦋d⦌ :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      { toFun := fun j ↦ ⟨(SSet.stdSimplex.objEquiv α j).val - 1,
          Nat.sub_lt_left_of_lt_add (h j) (SSet.stdSimplex.objEquiv α j).isLt⟩
        monotone' := fun a b hab ↦ by
          apply Fin.mk_le_mk.2
          exact Nat.sub_le_sub_right ((SSet.stdSimplex.objEquiv α).toOrderHom.monotone hab) 1 })

private lemma uncurry_internalHomPrecomp_delta {X E : SSet.{u}} (i : Fin 2)
    (u : E ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    (SSet.stdSimplex.δ i ▷ E) ≫ MonoidalClosed.uncurry u =
      MonoidalClosed.uncurry (u ≫ internalHomPrecomp (SSet.stdSimplex.δ i) X) := by
  dsimp only [internalHomPrecomp]
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have hpre : (Δ[0] : SSet.{u}) ◁ (MonoidalClosed.pre (SSet.stdSimplex.δ i)).app X ≫
      (ihom.ev (Δ[0] : SSet.{u})).app X =
      SSet.stdSimplex.δ i ▷ ((ihom (Δ[1] : SSet.{u})).obj X) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app X :=
    MonoidalClosed.uncurry_pre (SSet.stdSimplex.δ i) X
  rw [hpre, ← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]

private lemma uncurry_whiskerRight_app {A₁ A₂ E X : SSet.{u}} (f : A₁ ⟶ A₂) (g : A₂ ⊗ E ⟶ X)
    {d : ℕ} (a : A₁ _⦋d⦌) (y : E _⦋d⦌) :
    ((f ▷ E) ≫ g).app (op ⦋d⦌) (a, y) = g.app (op ⦋d⦌) (f.app (op ⦋d⦌) a, y) := rfl

private lemma uncurry_whiskerLeft_app {A E₁ E₂ X : SSet.{u}} (f : E₁ ⟶ E₂) (g : A ⊗ E₂ ⟶ X)
    {d : ℕ} (a : A _⦋d⦌) (y : E₁ _⦋d⦌) :
    ((A ◁ f) ≫ g).app (op ⦋d⦌) (a, y) = g.app (op ⦋d⦌) (a, f.app (op ⦋d⦌) y) := rfl

/-- Inclusion of vertex `2` into `Λ[2, 1]` as `δ 0 ≫ δ 1 : Δ[0] ⟶ Δ[2]`. -/
private def hornTwoOneVertex2 : (Δ[0] : SSet.{u}) ⟶ (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) where
  app U := TypeCat.ofHom fun x ↦
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋2⦌ 2),
      (mem_horn_two_one_iff _).2 (Or.inr fun _ ↦ by
        change 1 ≤ (2 : Fin 3).val; decide)⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
    apply SSet.stdSimplex.ext; intro j; rfl

private lemma hornTwoOneVertex2_ι :
    hornTwoOneVertex2 ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  apply SSet.stdSimplex.ext; intro j
  have hv : SSet.stdSimplex.objEquiv x j = (0 : Fin 1) := Fin.eq_zero _
  apply Fin.ext
  change (2 : Fin 3).val =
    (Fin.succAbove (1 : Fin 3) (Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.objEquiv x j))).val
  rw [hv]; decide

/-- Inclusion of vertex `0` into `Λ[2, 1]` as `δ 1 ≫ δ 1 : Δ[0] ⟶ Δ[2]`. -/
private def hornTwoOneVertex0 : (Δ[0] : SSet.{u}) ⟶ (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) where
  app U := TypeCat.ofHom fun x ↦
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋2⦌ 0),
      (mem_horn_two_one_iff _).2 (Or.inl fun _ ↦ by
        change (0 : Fin 3).val ≤ 1; decide)⟩
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
    apply SSet.stdSimplex.ext; intro j; rfl

private lemma hornTwoOneVertex0_ι :
    hornTwoOneVertex0 ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  apply SSet.stdSimplex.ext; intro j
  have hv : SSet.stdSimplex.objEquiv x j = (0 : Fin 1) := Fin.eq_zero _
  apply Fin.ext
  change (0 : Fin 3).val =
    (Fin.succAbove (1 : Fin 3) (Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.objEquiv x j))).val
  rw [hv]; decide

/-- Abstract horn-gluing map `Λ[2, 1] ⊗ E ⟶ X` for `arrowCod` (`δ 0`, max). -/
private def codHornMap {E X : SSet.{u}}
    (evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X)
    (eX : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (fstE : E ⟶ (Δ[1] : SSet.{u}))
    (hev_overlap : ∀ (d : ℕ) (y : E _⦋d⦌),
      evE.app (op ⦋d⦌)
        ((SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0)), y) =
      eX.app (op ⦋d⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0),
          fstE.app (op ⦋d⦌) y)) :
    (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E ⟶ X where
  app U := TypeCat.ofHom fun pxy ↦
    if hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv pxy.1.1 j).val ≤ 1 then
      evE.app U (hornTwoOneLeOne pxy.1.1 hle, pxy.2)
    else
      have hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv pxy.1.1 j).val :=
        ((mem_horn_two_one_iff pxy.1.1).1 pxy.1.2).resolve_left hle
      eX.app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
          deltaOneMaxMap.app U (fstE.app U pxy.2, hornTwoOneGeOne pxy.1.1 hge))
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, y⟩
    have hnat_ev := ConcreteCategory.congr_hom (evE.naturality φ)
    have hnat_eX := ConcreteCategory.congr_hom (eX.naturality φ)
    have hnat_fst := NatTrans.naturality_apply fstE φ y
    have hnat_max := ConcreteCategory.congr_hom (deltaOneMaxMap.naturality φ)
    change (if hle : ∀ j : Fin (V.unop.len + 1),
        (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val ≤ 1 then
        evE.app V (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle, E.map φ y)
      else
        have hge : ∀ j : Fin (V.unop.len + 1),
            1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val :=
          ((mem_horn_two_one_iff _).1
            (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ ⟨α, hα⟩)).2).resolve_left hle
        eX.app V
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0),
            deltaOneMaxMap.app V (fstE.app V (E.map φ y),
              hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge))) =
      X.map φ (if hle : ∀ j : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv α j).val ≤ 1 then
        evE.app U (hornTwoOneLeOne α hle, y)
      else
        have hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val :=
          ((mem_horn_two_one_iff α).1 hα).resolve_left hle
        eX.app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMaxMap.app U (fstE.app U y, hornTwoOneGeOne α hge)))
    by_cases hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1
    · have hle' : ∀ j : Fin (V.unop.len + 1),
          (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val ≤ 1 := fun j ↦ hle (φ.unop j)
      rw [dite_eq_left hle, dite_eq_left hle']
      have hmap : ((Δ[1] : SSet.{u}) ⊗ E).map φ (hornTwoOneLeOne α hle, y) =
          (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle', E.map φ y) :=
        Prod.ext (by apply SSet.stdSimplex.ext; intro j; rfl) rfl
      have hev := hnat_ev (hornTwoOneLeOne α hle, y)
      dsimp only [types_comp_apply, Function.comp_apply] at hev
      rw [hmap] at hev
      exact hev
    · have hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val :=
        ((mem_horn_two_one_iff α).1 hα).resolve_left hle
      have hge' : ∀ j : Fin (V.unop.len + 1),
          1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val := fun j ↦ hge (φ.unop j)
      rw [dite_eq_right hle]
      have hmap_eX : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMaxMap.app U (fstE.app U y, hornTwoOneGeOne α hge)) =
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0),
            deltaOneMaxMap.app V (fstE.app V (E.map φ y),
              hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge')) := by
        change ((Δ[0] : SSet.{u}).map φ _, (Δ[1] : SSet.{u}).map φ _) = _
        refine Prod.ext (by apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp) ?_
        change (Δ[1] : SSet.{u}).map φ
            (deltaOneMaxMap.app U (fstE.app U y, hornTwoOneGeOne α hge)) =
          deltaOneMaxMap.app V (fstE.app V (E.map φ y),
            hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge')
        have hm := hnat_max (fstE.app U y, hornTwoOneGeOne α hge)
        dsimp only [types_comp_apply, Function.comp_apply] at hm
        rw [← hm]
        congr 1
        exact Prod.ext hnat_fst.symm (by apply SSet.stdSimplex.ext; intro j; rfl)
      by_cases hle' : ∀ j : Fin (V.unop.len + 1),
          (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val ≤ 1
      · rw [dite_eq_left hle']
        have hconst1 : hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle' =
            (SSet.stdSimplex.δ (0 : Fin 2)).app V
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0)) := by
          apply SSet.stdSimplex.ext; intro j
          have h1 : (SSet.stdSimplex.objEquiv α (φ.unop j)).val ≤ 1 := hle' j
          have h2 : 1 ≤ (SSet.stdSimplex.objEquiv α (φ.unop j)).val := hge' j
          apply Fin.ext; change (SSet.stdSimplex.objEquiv α (φ.unop j)).val = 1; omega
        have hconst0 : hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge' =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋1⦌ 0) := by
          apply SSet.stdSimplex.ext; intro j
          have h1 : (SSet.stdSimplex.objEquiv α (φ.unop j)).val ≤ 1 := hle' j
          have h2 : 1 ≤ (SSet.stdSimplex.objEquiv α (φ.unop j)).val := hge' j
          apply Fin.ext; change (SSet.stdSimplex.objEquiv α (φ.unop j)).val - 1 = 0; omega
        rw [hconst1, hev_overlap V.unop.len (E.map φ y)]
        have hmax0 : deltaOneMaxMap.app V
            (fstE.app V (E.map φ y), hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge') =
            fstE.app V (E.map φ y) := by
          rw [hconst0]
          apply SSet.stdSimplex.ext; intro j
          exact Fin.ext (max_zero _)
        have he := hnat_eX (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
          deltaOneMaxMap.app U (fstE.app U y, hornTwoOneGeOne α hge))
        dsimp only [types_comp_apply, Function.comp_apply] at he
        rw [hmap_eX] at he
        rw [← hmax0]
        exact he
      · rw [dite_eq_right hle']
        have he := hnat_eX (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
          deltaOneMaxMap.app U (fstE.app U y, hornTwoOneGeOne α hge))
        dsimp only [types_comp_apply, Function.comp_apply] at he
        rw [hmap_eX] at he
        exact he

/-- Abstract horn-gluing map `Λ[2, 1] ⊗ E ⟶ X` for `arrowDom` (`δ 1`, min). -/
private def domHornMap {E X : SSet.{u}}
    (evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X)
    (eX : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (fstE : E ⟶ (Δ[1] : SSet.{u}))
    (hev_overlap : ∀ (d : ℕ) (y : E _⦋d⦌),
      evE.app (op ⦋d⦌)
        ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋d⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0)), y) =
      eX.app (op ⦋d⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0),
          fstE.app (op ⦋d⦌) y)) :
    (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E ⟶ X where
  app U := TypeCat.ofHom fun pxy ↦
    if hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv pxy.1.1 j).val then
      evE.app U (hornTwoOneGeOne pxy.1.1 hge, pxy.2)
    else
      have hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv pxy.1.1 j).val ≤ 1 :=
        ((mem_horn_two_one_iff pxy.1.1).1 pxy.1.2).resolve_right hge
      eX.app U
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
          deltaOneMinMap.app U (fstE.app U pxy.2, hornTwoOneLeOne pxy.1.1 hle))
  naturality {U V} φ := by
    apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, y⟩
    have hnat_ev := ConcreteCategory.congr_hom (evE.naturality φ)
    have hnat_eX := ConcreteCategory.congr_hom (eX.naturality φ)
    have hnat_fst := NatTrans.naturality_apply fstE φ y
    have hnat_min := ConcreteCategory.congr_hom (deltaOneMinMap.naturality φ)
    change (if hge : ∀ j : Fin (V.unop.len + 1),
        1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val then
        evE.app V (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge, E.map φ y)
      else
        have hle : ∀ j : Fin (V.unop.len + 1),
            (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val ≤ 1 :=
          ((mem_horn_two_one_iff _).1
            (((SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}).map φ ⟨α, hα⟩)).2).resolve_right hge
        eX.app V
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0),
            deltaOneMinMap.app V (fstE.app V (E.map φ y),
              hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle))) =
      X.map φ (if hge : ∀ j : Fin (U.unop.len + 1),
        1 ≤ (SSet.stdSimplex.objEquiv α j).val then
        evE.app U (hornTwoOneGeOne α hge, y)
      else
        have hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1 :=
          ((mem_horn_two_one_iff α).1 hα).resolve_right hge
        eX.app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMinMap.app U (fstE.app U y, hornTwoOneLeOne α hle)))
    by_cases hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val
    · have hge' : ∀ j : Fin (V.unop.len + 1),
          1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val := fun j ↦ hge (φ.unop j)
      rw [dite_eq_left hge, dite_eq_left hge']
      have hmap : ((Δ[1] : SSet.{u}) ⊗ E).map φ (hornTwoOneGeOne α hge, y) =
          (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge', E.map φ y) :=
        Prod.ext (by apply SSet.stdSimplex.ext; intro j; rfl) rfl
      have hev := hnat_ev (hornTwoOneGeOne α hge, y)
      dsimp only [types_comp_apply, Function.comp_apply] at hev
      rw [hmap] at hev
      exact hev
    · have hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1 :=
        ((mem_horn_two_one_iff α).1 hα).resolve_right hge
      have hle' : ∀ j : Fin (V.unop.len + 1),
          (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val ≤ 1 := fun j ↦ hle (φ.unop j)
      rw [dite_eq_right hge]
      have hmap_eX : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).map φ
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMinMap.app U (fstE.app U y, hornTwoOneLeOne α hle)) =
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0),
            deltaOneMinMap.app V (fstE.app V (E.map φ y),
              hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle')) := by
        change ((Δ[0] : SSet.{u}).map φ _, (Δ[1] : SSet.{u}).map φ _) = _
        refine Prod.ext (by apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp) ?_
        change (Δ[1] : SSet.{u}).map φ
            (deltaOneMinMap.app U (fstE.app U y, hornTwoOneLeOne α hle)) =
          deltaOneMinMap.app V (fstE.app V (E.map φ y),
            hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle')
        have hm := hnat_min (fstE.app U y, hornTwoOneLeOne α hle)
        dsimp only [types_comp_apply, Function.comp_apply] at hm
        rw [← hm]
        congr 1
        exact Prod.ext hnat_fst.symm (by apply SSet.stdSimplex.ext; intro j; rfl)
      by_cases hge' : ∀ j : Fin (V.unop.len + 1),
          1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) j).val
      · rw [dite_eq_left hge']
        have hconst0 : hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge' =
            (SSet.stdSimplex.δ (1 : Fin 2)).app V
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0)) := by
          apply SSet.stdSimplex.ext; intro j
          have h1 : (SSet.stdSimplex.objEquiv α (φ.unop j)).val ≤ 1 := hle' j
          have h2 : 1 ≤ (SSet.stdSimplex.objEquiv α (φ.unop j)).val := hge' j
          apply Fin.ext; change (SSet.stdSimplex.objEquiv α (φ.unop j)).val - 1 = 0; omega
        have hconst1 : hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle' =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋1⦌ 1) := by
          apply SSet.stdSimplex.ext; intro j
          have h1 : (SSet.stdSimplex.objEquiv α (φ.unop j)).val ≤ 1 := hle' j
          have h2 : 1 ≤ (SSet.stdSimplex.objEquiv α (φ.unop j)).val := hge' j
          apply Fin.ext; change (SSet.stdSimplex.objEquiv α (φ.unop j)).val = 1; omega
        rw [hconst0, hev_overlap V.unop.len (E.map φ y)]
        have hmin1 : deltaOneMinMap.app V
            (fstE.app V (E.map φ y), hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle') =
            fstE.app V (E.map φ y) := by
          rw [hconst1]
          apply SSet.stdSimplex.ext; intro j
          apply Fin.ext
          have hlt : (SSet.stdSimplex.objEquiv (fstE.app V (E.map φ y)) j).val < 2 :=
            (SSet.stdSimplex.objEquiv (fstE.app V (E.map φ y)) j).isLt
          change min (SSet.stdSimplex.objEquiv (fstE.app V (E.map φ y)) j).val 1 =
            (SSet.stdSimplex.objEquiv (fstE.app V (E.map φ y)) j).val
          omega
        have he := hnat_eX (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
          deltaOneMinMap.app U (fstE.app U y, hornTwoOneLeOne α hle))
        dsimp only [types_comp_apply, Function.comp_apply] at he
        rw [hmap_eX] at he
        rw [← hmin1]
        exact he
      · rw [dite_eq_right hge']
        have he := hnat_eX (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
          deltaOneMinMap.app U (fstE.app U y, hornTwoOneLeOne α hle))
        dsimp only [types_comp_apply, Function.comp_apply] at he
        rw [hmap_eX] at he
        exact he

/-- **Unconditional target-fiber retraction for `arrowCod`** (`internalHomPrecomp (δ 0) X.obj`):
for any quasicategory `X` and any `1`-simplex `e` of `(ihom Δ[0]).obj X.obj`, there is a strict
retraction from `pullback (yonedaEquiv.symm e) (arrowCod X)` onto its target fiber over `δ 0 e`. -/
theorem arrowCod_targetFiber_retraction (X : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e)
        (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
          X.obj) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e))
        (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
          X.obj),
      targetFiberIncl
        (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
          X.obj) e ≫ r = 𝟙 _ := by
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback (SSet.yonedaEquiv.symm e) p
  let E₁ := pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)) p
  let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
    MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p)
  let eX : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)
  have hev_overlap : ∀ (d : ℕ) (y : E _⦋d⦌),
      evE.app (op ⦋d⦌)
        ((SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0)), y) =
      eX.app (op ⦋d⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0),
          (pullback.fst (SSet.yonedaEquiv.symm e) p).app (op ⦋d⦌) y) := by
    intro d y
    have h1 : (SSet.stdSimplex.δ (0 : Fin 2) ▷ E) ≫ evE =
        ((Δ[0] : SSet.{u}) ◁ pullback.fst (SSet.yonedaEquiv.symm e) p) ≫ eX := by
      dsimp only [evE, eX]
      rw [uncurry_internalHomPrecomp_delta 0 (pullback.snd (SSet.yonedaEquiv.symm e) p),
        ← pullback.condition, MonoidalClosed.uncurry_natural_left]
    let pt : ((Δ[0] : SSet.{u}) ⊗ E) _⦋d⦌ :=
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0), y)
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋d⦌)) pt
    rw [uncurry_whiskerRight_app, uncurry_whiskerLeft_app] at h2
    exact h2
  let bUncurry : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E ⟶ X.obj :=
    codHornMap evE eX (pullback.fst (SSet.yonedaEquiv.symm e) p) hev_overlap
  let b : E ⟶ (ihom (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).obj X.obj :=
    MonoidalClosed.curry bUncurry
  let t : E₁ ⟶ (ihom (Δ[2] : SSet.{u})).obj X.obj :=
    pullback.snd (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)) p ≫
      (MonoidalClosed.pre (SSet.stdSimplex.σ (1 : Fin 2))).app X.obj
  have hsq : targetFiberIncl p e ≫ b =
      t ≫ (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [b]
    rw [MonoidalClosed.uncurry_curry]
    have hRHS : MonoidalClosed.uncurry
        (t ≫ (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) =
        (((SSet.horn.{u} 2 (1 : Fin 3)).ι ≫ SSet.stdSimplex.σ (1 : Fin 2)) ▷ E₁) ≫
          ((Δ[1] : SSet.{u}) ◁ targetFiberIncl p e) ≫ evE := by
      dsimp only [t, evE]
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Category.assoc]
      have h1 : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ◁
          (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj ≫
          (ihom.ev (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).app X.obj =
          (SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ ((ihom (Δ[2] : SSet.{u})).obj X.obj) ≫
          (ihom.ev (Δ[2] : SSet.{u})).app X.obj :=
        MonoidalClosed.uncurry_pre (SSet.horn.{u} 2 (1 : Fin 3)).ι X.obj
      have h2 : (Δ[2] : SSet.{u}) ◁ (MonoidalClosed.pre (SSet.stdSimplex.σ (1 : Fin 2))).app X.obj ≫
          (ihom.ev (Δ[2] : SSet.{u})).app X.obj =
          SSet.stdSimplex.σ (1 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj X.obj) ≫
          (ihom.ev (Δ[1] : SSet.{u})).app X.obj :=
        MonoidalClosed.uncurry_pre (SSet.stdSimplex.σ (1 : Fin 2)) X.obj
      rw [h1, ← Category.assoc _ ((SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc,
        h2, ← Category.assoc ((SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ _),
        ← MonoidalCategory.comp_whiskerRight,
        ← Category.assoc _ (((SSet.horn.{u} 2 (1 : Fin 3)).ι ≫ SSet.stdSimplex.σ (1 : Fin 2)) ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc]
      have hsnd : pullback.snd (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)) p =
          targetFiberIncl p e ≫ pullback.snd (SSet.yonedaEquiv.symm e) p := by
        simp [targetFiberIncl]
      rw [hsnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hRHS]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, y⟩
    change (if hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1 then
        evE.app U (hornTwoOneLeOne α hle, (targetFiberIncl p e).app U y)
      else
        have hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val :=
          ((mem_horn_two_one_iff α).1 hα).resolve_left hle
        eX.app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMaxMap.app U
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((targetFiberIncl p e).app U y),
                hornTwoOneGeOne α hge))) =
      evE.app U ((SSet.stdSimplex.σ (1 : Fin 2)).app U α, (targetFiberIncl p e).app U y)
    by_cases hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1
    · rw [dite_eq_left hle]
      congr 1
      refine Prod.ext ?_ rfl
      apply SSet.stdSimplex.ext; intro j
      have h1 := hle j
      have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
      have hj : (SSet.stdSimplex.objEquiv α j).val = 0 ∨ (SSet.stdSimplex.objEquiv α j).val = 1 := by
        omega
      apply Fin.ext
      change (SSet.stdSimplex.objEquiv α j).val =
        (Fin.predAbove (1 : Fin 2) (SSet.stdSimplex.objEquiv α j)).val
      rcases hj with h0 | h1'
      · have h0' : SSet.stdSimplex.objEquiv α j = (0 : Fin 3) := Fin.ext h0
        rw [h0']; decide
      · have h1'' : SSet.stdSimplex.objEquiv α j = (1 : Fin 3) := Fin.ext h1'
        rw [h1'']; decide
    · have hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val :=
        ((mem_horn_two_one_iff α).1 hα).resolve_left hle
      rw [dite_eq_right hle]
      have hfst_y : (pullback.fst (SSet.yonedaEquiv.symm e) p).app U
          ((targetFiberIncl p e).app U y) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        have hf : targetFiberIncl p e ≫ pullback.fst (SSet.yonedaEquiv.symm e) p =
            pullback.fst _ p ≫ SSet.stdSimplex.δ (0 : Fin 2) := pullback.lift_fst _ _ _
        have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hf U) y
        change (pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((targetFiberIncl p e).app U y) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U ((pullback.fst _ p).app U y) at h0
        rw [h0]
        congr 1
        apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp
      have hmax1 : deltaOneMaxMap.app U
          ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((targetFiberIncl p e).app U y),
            hornTwoOneGeOne α hge) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        rw [hfst_y]
        apply SSet.stdSimplex.ext; intro j
        apply Fin.ext
        change max 1 (SSet.stdSimplex.objEquiv (hornTwoOneGeOne α hge) j).val = 1
        have hlt : (SSet.stdSimplex.objEquiv (hornTwoOneGeOne α hge) j).val < 2 :=
          (SSet.stdSimplex.objEquiv (hornTwoOneGeOne α hge) j).isLt
        omega
      have hσ1 : (SSet.stdSimplex.σ (1 : Fin 2)).app U α =
          (SSet.stdSimplex.δ (0 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        apply SSet.stdSimplex.ext; intro j
        have h1 := hge j
        have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
        have hj : (SSet.stdSimplex.objEquiv α j).val = 1 ∨ (SSet.stdSimplex.objEquiv α j).val = 2 := by
          omega
        apply Fin.ext
        change (Fin.predAbove (1 : Fin 2) (SSet.stdSimplex.objEquiv α j)).val =
          (Fin.succAbove (0 : Fin 2) (0 : Fin 1)).val
        rcases hj with h1' | h2'
        · have h1'' : SSet.stdSimplex.objEquiv α j = (1 : Fin 3) := Fin.ext h1'
          rw [h1'']; decide
        · have h2'' : SSet.stdSimplex.objEquiv α j = (2 : Fin 3) := Fin.ext h2'
          rw [h2'']; decide
      change eX.app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMaxMap.app U
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((targetFiberIncl p e).app U y),
                hornTwoOneGeOne α hge)) =
        evE.app U ((SSet.stdSimplex.σ (1 : Fin 2)).app U α, (targetFiberIncl p e).app U y)
      rw [hmax1, ← hfst_y, ← hev_overlap U.unop.len ((targetFiberIncl p e).app U y)]
      congr 1
      exact Prod.ext hσ1.symm rfl
  have hAnod : SSet.innerAnodyneExtensions (SSet.horn.{u} 2 (1 : Fin 3)).ι :=
    SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have hrlp : HasLiftingProperty (targetFiberIncl p e)
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) :=
    pre_innerAnodyne_mem_monomorphisms_rlp hAnod (targetFiberIncl p e)
      ((MorphismProperty.monomorphisms.iff _).2 inferInstance)
  have : HasLiftingProperty (targetFiberIncl p e)
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) := hrlp
  let sq : CommSq t (targetFiberIncl p e)
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) b := ⟨hsq.symm⟩
  let H : E ⟶ (ihom (Δ[2] : SSet.{u})).obj X.obj := sq.lift
  let rArr : E ⟶ (ihom (Δ[1] : SSet.{u})).obj X.obj :=
    H ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj
  let const0 : E ⟶ (Δ[0] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun _ ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply SSet.stdSimplex.ext; intro j; rfl }
  have hrArr_cond : const0 ≫
      SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e) =
      rArr ≫ p := by
    apply MonoidalClosed.uncurry_injective
    have hLHS : MonoidalClosed.uncurry (const0 ≫
        SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)) =
        ((Δ[0] : SSet.{u}) ◁ (const0 ≫ SSet.stdSimplex.δ (0 : Fin 2))) ≫ eX := by
      rw [← yonedaEquiv_symm_delta_mhe 0 e, ← Category.assoc,
        MonoidalClosed.uncurry_natural_left]
    let v2 : (Δ[0] : SSet.{u}) ⟶ (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) := hornTwoOneVertex2
    have hv2 : v2 ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := hornTwoOneVertex2_ι
    have hRHS : MonoidalClosed.uncurry (rArr ≫ p) = (v2 ▷ E) ≫ bUncurry := by
      dsimp only [rArr, p, internalHomPrecomp]
      rw [Category.assoc]
      have hpre_comp : (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj ≫
          (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app X.obj =
          (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj ≫
          (MonoidalClosed.pre v2).app X.obj := by
        change ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3)) ≫
          MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app X.obj) =
          ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι ≫
          MonoidalClosed.pre v2).app X.obj)
        rw [← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map, hv2]
      rw [hpre_comp, ← Category.assoc, sq.fac_right]
      dsimp only [b]
      rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hv2_pre : (Δ[0] : SSet.{u}) ◁ (MonoidalClosed.pre v2).app X.obj ≫
          (ihom.ev (Δ[0] : SSet.{u})).app X.obj =
          v2 ▷ ((ihom (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).obj X.obj) ≫
          (ihom.ev (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).app X.obj :=
        MonoidalClosed.uncurry_pre v2 X.obj
      rw [hv2_pre, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    rw [hLHS, hRHS]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    change eX.app U (x, (SSet.stdSimplex.δ (0 : Fin 2)).app U (const0.app U y)) =
      (if hle : ∀ j : Fin (U.unop.len + 1),
          (SSet.stdSimplex.objEquiv (v2.app U x).1 j).val ≤ 1 then
          evE.app U (hornTwoOneLeOne (v2.app U x).1 hle, y)
        else
          have hge : ∀ j : Fin (U.unop.len + 1),
              1 ≤ (SSet.stdSimplex.objEquiv (v2.app U x).1 j).val :=
            ((mem_horn_two_one_iff _).1 (v2.app U x).2).resolve_left hle
          eX.app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
              deltaOneMaxMap.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U y,
                hornTwoOneGeOne (v2.app U x).1 hge)))
    have hnot : ¬ ∀ j : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv ((v2.app U x).1) j).val ≤ 1 := by
      intro h
      have := h 0
      change (2 : Fin 3).val ≤ 1 at this
      exact absurd this (by decide)
    rw [dite_eq_right hnot]
    congr 1
    refine Prod.ext (by apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp) ?_
    apply SSet.stdSimplex.ext; intro j
    apply Fin.ext
    have hlt : (SSet.stdSimplex.objEquiv ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U y) j).val < 2 :=
      (SSet.stdSimplex.objEquiv ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U y) j).isLt
    change 1 = max (SSet.stdSimplex.objEquiv ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U y) j).val 1
    omega
  let r : E ⟶ E₁ := pullback.lift const0 rArr hrArr_cond
  refine ⟨r, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    dsimp only [rArr]
    rw [← Category.assoc, sq.fac_left]
    dsimp only [t]
    rw [Category.assoc]
    have hcomp : (MonoidalClosed.pre (SSet.stdSimplex.σ (1 : Fin 2))).app X.obj ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj = 𝟙 _ := by
      change ((MonoidalClosed.pre (SSet.stdSimplex.σ (1 : Fin 2)) ≫
        MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj) = 𝟙 _
      rw [← MonoidalClosed.pre_map]
      have hδσ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
        rw [← Functor.map_comp,
          show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
            ext j; fin_cases j <;> rfl,
          CategoryTheory.Functor.map_id]
      rw [hδσ, MonoidalClosed.pre_id]; rfl
    rw [hcomp, Category.comp_id]

/-- **Unconditional source-fiber retraction for `arrowDom`** (`internalHomPrecomp (δ 1) X.obj`):
for any quasicategory `X` and any `1`-simplex `e` of `(ihom Δ[0]).obj X.obj`, there is a strict
retraction from `pullback (yonedaEquiv.symm e) (arrowDom X)` onto its source fiber over `δ 1 e`. -/
theorem arrowDom_sourceFiber_retraction (X : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e)
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
          X.obj) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e))
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
          X.obj),
      sourceFiberIncl
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
          X.obj) e ≫ r = 𝟙 _ := by
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback (SSet.yonedaEquiv.symm e) p
  let E₀ := pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)) p
  let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
    MonoidalClosed.uncurry (pullback.snd (SSet.yonedaEquiv.symm e) p)
  let eX : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)
  have hev_overlap : ∀ (d : ℕ) (y : E _⦋d⦌),
      evE.app (op ⦋d⦌)
        ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋d⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0)), y) =
      eX.app (op ⦋d⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0),
          (pullback.fst (SSet.yonedaEquiv.symm e) p).app (op ⦋d⦌) y) := by
    intro d y
    have h1 : (SSet.stdSimplex.δ (1 : Fin 2) ▷ E) ≫ evE =
        ((Δ[0] : SSet.{u}) ◁ pullback.fst (SSet.yonedaEquiv.symm e) p) ≫ eX := by
      dsimp only [evE, eX]
      rw [uncurry_internalHomPrecomp_delta 1 (pullback.snd (SSet.yonedaEquiv.symm e) p),
        ← pullback.condition, MonoidalClosed.uncurry_natural_left]
    let pt : ((Δ[0] : SSet.{u}) ⊗ E) _⦋d⦌ :=
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0), y)
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋d⦌)) pt
    rw [uncurry_whiskerRight_app, uncurry_whiskerLeft_app] at h2
    exact h2
  let bUncurry : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E ⟶ X.obj :=
    domHornMap evE eX (pullback.fst (SSet.yonedaEquiv.symm e) p) hev_overlap
  let b : E ⟶ (ihom (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).obj X.obj :=
    MonoidalClosed.curry bUncurry
  let t : E₀ ⟶ (ihom (Δ[2] : SSet.{u})).obj X.obj :=
    pullback.snd (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)) p ≫
      (MonoidalClosed.pre (SSet.stdSimplex.σ (0 : Fin 2))).app X.obj
  have hsq : sourceFiberIncl p e ≫ b =
      t ≫ (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [b]
    rw [MonoidalClosed.uncurry_curry]
    have hRHS : MonoidalClosed.uncurry
        (t ≫ (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) =
        (((SSet.horn.{u} 2 (1 : Fin 3)).ι ≫ SSet.stdSimplex.σ (0 : Fin 2)) ▷ E₀) ≫
          ((Δ[1] : SSet.{u}) ◁ sourceFiberIncl p e) ≫ evE := by
      dsimp only [t, evE]
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Category.assoc]
      have h1 : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ◁
          (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj ≫
          (ihom.ev (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).app X.obj =
          (SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ ((ihom (Δ[2] : SSet.{u})).obj X.obj) ≫
          (ihom.ev (Δ[2] : SSet.{u})).app X.obj :=
        MonoidalClosed.uncurry_pre (SSet.horn.{u} 2 (1 : Fin 3)).ι X.obj
      have h2 : (Δ[2] : SSet.{u}) ◁ (MonoidalClosed.pre (SSet.stdSimplex.σ (0 : Fin 2))).app X.obj ≫
          (ihom.ev (Δ[2] : SSet.{u})).app X.obj =
          SSet.stdSimplex.σ (0 : Fin 2) ▷ ((ihom (Δ[1] : SSet.{u})).obj X.obj) ≫
          (ihom.ev (Δ[1] : SSet.{u})).app X.obj :=
        MonoidalClosed.uncurry_pre (SSet.stdSimplex.σ (0 : Fin 2)) X.obj
      rw [h1, ← Category.assoc _ ((SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc,
        h2, ← Category.assoc ((SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ _),
        ← MonoidalCategory.comp_whiskerRight,
        ← Category.assoc _ (((SSet.horn.{u} 2 (1 : Fin 3)).ι ≫ SSet.stdSimplex.σ (0 : Fin 2)) ▷ _),
        MonoidalCategory.whisker_exchange, Category.assoc]
      have hsnd : pullback.snd (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)) p =
          sourceFiberIncl p e ≫ pullback.snd (SSet.yonedaEquiv.symm e) p := by
        simp [sourceFiberIncl]
      rw [hsnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hRHS]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, y⟩
    change (if hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val then
        evE.app U (hornTwoOneGeOne α hge, (sourceFiberIncl p e).app U y)
      else
        have hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1 :=
          ((mem_horn_two_one_iff α).1 hα).resolve_right hge
        eX.app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMinMap.app U
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((sourceFiberIncl p e).app U y),
                hornTwoOneLeOne α hle))) =
      evE.app U ((SSet.stdSimplex.σ (0 : Fin 2)).app U α, (sourceFiberIncl p e).app U y)
    by_cases hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val
    · rw [dite_eq_left hge]
      congr 1
      refine Prod.ext ?_ rfl
      apply SSet.stdSimplex.ext; intro j
      have h1 := hge j
      have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
      have hj : (SSet.stdSimplex.objEquiv α j).val = 1 ∨ (SSet.stdSimplex.objEquiv α j).val = 2 := by
        omega
      apply Fin.ext
      change (SSet.stdSimplex.objEquiv α j).val - 1 =
        (Fin.predAbove (0 : Fin 2) (SSet.stdSimplex.objEquiv α j)).val
      rcases hj with h1' | h2'
      · have h1'' : SSet.stdSimplex.objEquiv α j = (1 : Fin 3) := Fin.ext h1'
        rw [h1'']; decide
      · have h2'' : SSet.stdSimplex.objEquiv α j = (2 : Fin 3) := Fin.ext h2'
        rw [h2'']; decide
    · have hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1 :=
        ((mem_horn_two_one_iff α).1 hα).resolve_right hge
      rw [dite_eq_right hge]
      have hfst_y : (pullback.fst (SSet.yonedaEquiv.symm e) p).app U
          ((sourceFiberIncl p e).app U y) =
          (SSet.stdSimplex.δ (1 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        have hf : sourceFiberIncl p e ≫ pullback.fst (SSet.yonedaEquiv.symm e) p =
            pullback.fst _ p ≫ SSet.stdSimplex.δ (1 : Fin 2) := pullback.lift_fst _ _ _
        have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hf U) y
        change (pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((sourceFiberIncl p e).app U y) =
          (SSet.stdSimplex.δ (1 : Fin 2)).app U ((pullback.fst _ p).app U y) at h0
        rw [h0]
        congr 1
        apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp
      have hmin0 : deltaOneMinMap.app U
          ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((sourceFiberIncl p e).app U y),
            hornTwoOneLeOne α hle) =
          (SSet.stdSimplex.δ (1 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        rw [hfst_y]
        apply SSet.stdSimplex.ext; intro j
        apply Fin.ext
        change min 0 (SSet.stdSimplex.objEquiv (hornTwoOneLeOne α hle) j).val = 0
        exact Nat.zero_min _
      have hσ0 : (SSet.stdSimplex.σ (0 : Fin 2)).app U α =
          (SSet.stdSimplex.δ (1 : Fin 2)).app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        apply SSet.stdSimplex.ext; intro j
        have h1 := hle j
        have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
        have hj : (SSet.stdSimplex.objEquiv α j).val = 0 ∨ (SSet.stdSimplex.objEquiv α j).val = 1 := by
          omega
        apply Fin.ext
        change (Fin.predAbove (0 : Fin 2) (SSet.stdSimplex.objEquiv α j)).val =
          (Fin.succAbove (1 : Fin 2) (0 : Fin 1)).val
        rcases hj with h0' | h1'
        · have h0'' : SSet.stdSimplex.objEquiv α j = (0 : Fin 3) := Fin.ext h0'
          rw [h0'']; decide
        · have h1'' : SSet.stdSimplex.objEquiv α j = (1 : Fin 3) := Fin.ext h1'
          rw [h1'']; decide
      change eX.app U
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
            deltaOneMinMap.app U
              ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U ((sourceFiberIncl p e).app U y),
                hornTwoOneLeOne α hle)) =
        evE.app U ((SSet.stdSimplex.σ (0 : Fin 2)).app U α, (sourceFiberIncl p e).app U y)
      rw [hmin0, ← hfst_y, ← hev_overlap U.unop.len ((sourceFiberIncl p e).app U y)]
      congr 1
      exact Prod.ext hσ0.symm rfl
  have hAnod : SSet.innerAnodyneExtensions (SSet.horn.{u} 2 (1 : Fin 3)).ι :=
    SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have hrlp : HasLiftingProperty (sourceFiberIncl p e)
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) :=
    pre_innerAnodyne_mem_monomorphisms_rlp hAnod (sourceFiberIncl p e)
      ((MorphismProperty.monomorphisms.iff _).2 inferInstance)
  have : HasLiftingProperty (sourceFiberIncl p e)
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) := hrlp
  let sq : CommSq t (sourceFiberIncl p e)
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) b := ⟨hsq.symm⟩
  let H : E ⟶ (ihom (Δ[2] : SSet.{u})).obj X.obj := sq.lift
  let rArr : E ⟶ (ihom (Δ[1] : SSet.{u})).obj X.obj :=
    H ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj
  let const0 : E ⟶ (Δ[0] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun _ ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply SSet.stdSimplex.ext; intro j; rfl }
  have hrArr_cond : const0 ≫
      SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e) =
      rArr ≫ p := by
    apply MonoidalClosed.uncurry_injective
    have hLHS : MonoidalClosed.uncurry (const0 ≫
        SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)) =
        ((Δ[0] : SSet.{u}) ◁ (const0 ≫ SSet.stdSimplex.δ (1 : Fin 2))) ≫ eX := by
      rw [← yonedaEquiv_symm_delta_mhe 1 e, ← Category.assoc,
        MonoidalClosed.uncurry_natural_left]
    let v0 : (Δ[0] : SSet.{u}) ⟶ (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) := hornTwoOneVertex0
    have hv0 : v0 ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := hornTwoOneVertex0_ι
    have hRHS : MonoidalClosed.uncurry (rArr ≫ p) = (v0 ▷ E) ≫ bUncurry := by
      dsimp only [rArr, p, internalHomPrecomp]
      rw [Category.assoc]
      have hpre_comp : (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj ≫
          (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app X.obj =
          (MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj ≫
          (MonoidalClosed.pre v0).app X.obj := by
        change ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3)) ≫
          MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app X.obj) =
          ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι ≫
          MonoidalClosed.pre v0).app X.obj)
        rw [← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map, hv0]
      rw [hpre_comp, ← Category.assoc, sq.fac_right]
      dsimp only [b]
      rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hv0_pre : (Δ[0] : SSet.{u}) ◁ (MonoidalClosed.pre v0).app X.obj ≫
          (ihom.ev (Δ[0] : SSet.{u})).app X.obj =
          v0 ▷ ((ihom (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).obj X.obj) ≫
          (ihom.ev (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u})).app X.obj :=
        MonoidalClosed.uncurry_pre v0 X.obj
      rw [hv0_pre, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    rw [hLHS, hRHS]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    change eX.app U (x, (SSet.stdSimplex.δ (1 : Fin 2)).app U (const0.app U y)) =
      (if hge : ∀ j : Fin (U.unop.len + 1),
          1 ≤ (SSet.stdSimplex.objEquiv (v0.app U x).1 j).val then
          evE.app U (hornTwoOneGeOne (v0.app U x).1 hge, y)
        else
          have hle : ∀ j : Fin (U.unop.len + 1),
              (SSet.stdSimplex.objEquiv (v0.app U x).1 j).val ≤ 1 :=
            ((mem_horn_two_one_iff _).1 (v0.app U x).2).resolve_right hge
          eX.app U
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0),
              deltaOneMinMap.app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U y,
                hornTwoOneLeOne (v0.app U x).1 hle)))
    have hnot : ¬ ∀ j : Fin (U.unop.len + 1),
        1 ≤ (SSet.stdSimplex.objEquiv ((v0.app U x).1) j).val := by
      intro h
      have := h 0
      change 1 ≤ (0 : Fin 3).val at this
      exact absurd this (by decide)
    rw [dite_eq_right hnot]
    congr 1
    refine Prod.ext (by apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp) ?_
    apply SSet.stdSimplex.ext; intro j
    apply Fin.ext
    change 0 = min (SSet.stdSimplex.objEquiv _ j).val 0
    exact (Nat.min_zero _).symm
  let r : E ⟶ E₀ := pullback.lift const0 rArr hrArr_cond
  refine ⟨r, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    apply SSet.stdSimplex.ext; intro j; apply Fin.ext; simp
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    dsimp only [rArr]
    rw [← Category.assoc, sq.fac_left]
    dsimp only [t]
    rw [Category.assoc]
    have hcomp : (MonoidalClosed.pre (SSet.stdSimplex.σ (0 : Fin 2))).app X.obj ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj = 𝟙 _ := by
      change ((MonoidalClosed.pre (SSet.stdSimplex.σ (0 : Fin 2)) ≫
        MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app X.obj) = 𝟙 _
      rw [← MonoidalClosed.pre_map]
      have hδσ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _
        rw [← Functor.map_comp,
          show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by
            ext j; fin_cases j <;> rfl,
          CategoryTheory.Functor.map_id]
      rw [hδσ, MonoidalClosed.pre_id]; rfl
    rw [hcomp, Category.comp_id]

/-- Unconditional target-fiber retraction for the pulled-back `arrowCod` projection along `ell`. -/
theorem arrowCodPullback_targetFiber_retraction {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌) :
    let p₂ := pullback.fst
      ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
        L.obj)
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)) p₂,
      targetFiberIncl p₂ e ≫ r = 𝟙 _ :=
  pullback_targetFiber_retraction_of_base
    ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
    (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
      L.obj)
    e (arrowCod_targetFiber_retraction L _)

/-- Unconditional source-fiber retraction for the pulled-back `arrowDom` projection along `ell`. -/
theorem arrowDomPullback_sourceFiber_retraction {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌) :
    let p₂ := pullback.fst
      ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
        L.obj)
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)) p₂,
      sourceFiberIncl p₂ e ≫ r = 𝟙 _ :=
  pullback_sourceFiber_retraction_of_base
    ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
    (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
      L.obj)
    e (arrowDom_sourceFiber_retraction L _)

/-- Unconditional `1`-simplex lift in `pStarProd (arrowCod X) Q`. -/
theorem pStarProd_arrowCod_exists_lift (X : SSet.QCat.{u}) (Q : SSet.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌)
    (y : (pStarProd (internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q) _⦋0⦌)
    (hy : (pStarProdProj _ Q).app (op ⦋0⦌) y =
      ((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e) :
    ∃ u : (pStarProd (internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q) _⦋1⦌,
      (pStarProdProj _ Q).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q).δ (0 : Fin 2) u = y := by
  obtain ⟨r, hr⟩ := arrowCod_targetFiber_retraction X e
  exact ⟨pStarProdLiftOfRetraction _ Q e y hy r,
    pStarProdLiftOfRetraction_proj _ Q e y hy r,
    pStarProdLiftOfRetraction_delta0 _ Q e y hy r hr⟩

/-- Unconditional `1`-simplex colift in `pStarProd (arrowDom X) Q`. -/
theorem pStarProd_arrowDom_exists_colift (X : SSet.QCat.{u}) (Q : SSet.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌)
    (x : (pStarProd (internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q) _⦋0⦌)
    (hx : (pStarProdProj _ Q).app (op ⦋0⦌) x =
      ((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e) :
    ∃ u : (pStarProd (internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q) _⦋1⦌,
      (pStarProdProj _ Q).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q).δ (1 : Fin 2) u = x := by
  obtain ⟨r, hr⟩ := arrowDom_sourceFiber_retraction X e
  exact ⟨pStarProdColiftOfRetraction _ Q e x hx r,
    pStarProdColiftOfRetraction_proj _ Q e x hx r,
    pStarProdColiftOfRetraction_delta1 _ Q e x hx r hr⟩

end ArrowEndpointRetractions

/-! ## Section 3: Unmarked `hcoCart` / `hcart` for `arrowDom` and `arrowCod` -/

section ArrowUnmarkedHCartCoCart

/-- **`hcoCart` assembly for `arrowDom` (`δ 1`)**: discharges the `hcoCart` hypothesis of
`mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice` from the unconditional
source-fiber retraction `arrowDomPullback_sourceFiber_retraction` together with adjoint left-horn
extensions on the pulled-back and source `arrowDom` projections. -/
theorem arrowDom_hcoCart_of_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (x : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hx : (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ 1 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
          pStarProd
            (pullback.fst
              ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
              (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
            Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e x hx r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
          pStarProd
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
            Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f =
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) (pStarProdColiftOfRetraction _ Q.obj e x hx r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩) :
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
          Q.obj).app (op ⦋1⦌) u) := by
  obtain ⟨r, hr⟩ := arrowDomPullback_sourceFiber_retraction ell e
  exact hcoCart_unmarked_of_retraction_and_leftHorn_ext
    (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
    (by
      dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
      exact pullback.lift_fst _ _ _)
    Q e x hx r hr (hext₂ r hr) (hext₁ r hr)

/-- **`hcart` assembly for `arrowCod` (`δ 0`)**: discharges the `hcart` hypothesis of
`mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice` from the unconditional
target-fiber retraction `arrowCodPullback_targetFiber_retraction` together with adjoint right-horn
extensions on the pulled-back and source `arrowCod` projections. -/
theorem arrowCod_hcart_of_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (y : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ 0 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
          pStarProd
            (pullback.fst
              ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
              (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
            Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
          pStarProd
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
            Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f =
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) (pStarProdLiftOfRetraction _ Q.obj e y hy r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩) :
    ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 0 u = y ∧
      IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCartesianEdge
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
          Q.obj)
        ((pStarProdPrecomp
          (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
          (by
            dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
            exact pullback.lift_fst _ _ _)
          Q.obj).app (op ⦋1⦌) u) := by
  obtain ⟨r, hr⟩ := arrowCodPullback_targetFiber_retraction ell e
  exact hcart_unmarked_of_retraction_and_rightHorn_ext
    (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
    (by
      dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
      exact pullback.lift_fst _ _ _)
    Q e y hy r hr (hext₂ r hr) (hext₁ r hr)

/-- Concrete specialization of `arrowDom_hcoCart_of_leftHorn_ext` matching the `hcoCart` parameter
of `directDG_iteratedSourceVerticalLocalization_of_fiberwise_underSlice`. -/
theorem directDG_iteratedSourceVertical_hcoCart_of_leftHorn_ext (Q : SSet.QCat.{1}) :
    let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
    let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
    let ell : A ⟶ L :=
      functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
    ∀ (e : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) L.obj))
        Q.obj) _⦋0⦌)
      (hx : (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ 1 e),
      (∀ (r : pullback (SSet.yonedaEquiv.symm e) _ ⟶
          pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e)) _),
        sourceFiberIncl _ e ≫ r = 𝟙 _ →
        ∀ (n : ℕ)
          (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{1}) ⟶ pStarProd _ Q.obj)
          (g : (Δ[n + 2] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj A.obj)
          (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
          specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e x hx r →
          ∃ lHat : pullback g _ ⟶ Q.obj,
            pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
              (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
                pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩) →
      (∀ (r : pullback (SSet.yonedaEquiv.symm e) _ ⟶
          pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e)) _),
        sourceFiberIncl _ e ≫ r = 𝟙 _ →
        ∀ (n : ℕ)
          (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{1}) ⟶
            pStarProd
              (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
              Q.obj)
          (g : (Δ[n + 2] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj A.obj)
          (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
          specialLeftHornEdge f =
            ((pStarProdPrecomp
              (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
              (by
                dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
                exact pullback.lift_fst _ _ _)
              Q.obj).app (op ⦋1⦌) (pStarProdColiftOfRetraction _ Q.obj e x hx r)) →
          ∃ lHat : pullback g _ ⟶ Q.obj,
            pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
              (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
                pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩) →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u) := by
  dsimp only
  intro e x hx hext₂ hext₁
  exact arrowDom_hcoCart_of_leftHorn_ext
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
    Q e x hx hext₂ hext₁

/-- Concrete specialization of `arrowCod_hcart_of_rightHorn_ext` matching the `hcart` parameter
of `directDG_iteratedTargetVerticalLocalization_of_fiberwise_overSlice`. -/
theorem directDG_iteratedTargetVertical_hcart_of_rightHorn_ext (Q : SSet.QCat.{1}) :
    let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
    let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
    let ell : A ⟶ L :=
      functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
    ∀ (e : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌)
      (y : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) L.obj))
        Q.obj) _⦋0⦌)
      (hy : (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ 0 e),
      (∀ (r : pullback (SSet.yonedaEquiv.symm e) _ ⟶
          pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e)) _),
        targetFiberIncl _ e ≫ r = 𝟙 _ →
        ∀ (n : ℕ)
          (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{1}) ⟶ pStarProd _ Q.obj)
          (g : (Δ[n + 2] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj A.obj)
          (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
          specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r →
          ∃ lHat : pullback g _ ⟶ Q.obj,
            pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
              (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
                pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩) →
      (∀ (r : pullback (SSet.yonedaEquiv.symm e) _ ⟶
          pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e)) _),
        targetFiberIncl _ e ≫ r = 𝟙 _ →
        ∀ (n : ℕ)
          (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{1}) ⟶
            pStarProd
              (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
              Q.obj)
          (g : (Δ[n + 2] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj A.obj)
          (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
          specialRightHornEdge f =
            ((pStarProdPrecomp
              (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
              (by
                dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
                exact pullback.lift_fst _ _ _)
              Q.obj).app (op ⦋1⦌) (pStarProdLiftOfRetraction _ Q.obj e y hy r)) →
          ∃ lHat : pullback g _ ⟶ Q.obj,
            pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
              (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
                pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩) →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u) := by
  dsimp only
  intro e y hy hext₂ hext₁
  exact arrowCod_hcart_of_rightHorn_ext
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
    Q e y hy hext₂ hext₁

end ArrowUnmarkedHCartCoCart

/-! ## Section 4: Marked `hcart` / `hcoCart` for `underSliceLeftRoof` & `overSliceRightRoof` -/

section RoofMarkedHCartCoCart

/-- **Marked `hcart` assembly for `underSliceLeftRoofRightEval` pullback**:
discharges the `hcart` hypothesis of
`underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence` from a target-fiber
retraction on `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell x)` (transferred along
`ell` via `pullback_targetFiber_retraction_of_base`) plus adjoint right-horn extensions. -/
theorem underSliceLeftRoofPullback_hcart_of_retraction_and_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (Q : SSet.QCat.{u})
    (hW : ∀ (b : A.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.fst ell.hom
                  (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
                underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 0 e)
    (hrBase : ∃ r' : pullback
        (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) e))
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) ⟶
        pullback
          (SSet.yonedaEquiv.symm (L.obj.δ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) e)))
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)),
      targetFiberIncl
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
        (ell.hom.app (op ⦋1⦌) e) ≫ r' = 𝟙 _)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
          (vfMarkedPStarProd
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
          (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f =
          ((pStarProdPrecompToMarked
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌)
            (pStarProdLiftOfRetraction _ Q.obj e y hy r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
                ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 0 u = y ∧
      IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCartesianEdge
        (vfMarkedPStarProdProj
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌) u) := by
  obtain ⟨r, hr⟩ := pullback_targetFiber_retraction_of_base ell.hom
    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) e hrBase
  exact hcart_marked_of_retraction_and_rightHorn_ext
    (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
    (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
      (saturatedEdgeMarking_inverts ell) x)
    (pullback.lift_fst _ _ _) Q hW e y hy r hr (hext₂ r hr) (hext₁ r hr)

/-- **Marked `hcart` assembly for `underSliceLeftRoofRightEval` pullback from a `LeftFibration`
instance** on `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell x)`: discharges
`hrBase` automatically via `leftFibration_targetFiber_retraction`. -/
theorem underSliceLeftRoofPullback_hcart_of_leftFibration_and_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    [LeftFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))]
    (Q : SSet.QCat.{u})
    (hW : ∀ (b : A.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.fst ell.hom
                  (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
                underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 0 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
          (vfMarkedPStarProd
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
          (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f =
          ((pStarProdPrecompToMarked
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌)
            (pStarProdLiftOfRetraction _ Q.obj e y hy r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
                ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 0 u = y ∧
      IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCartesianEdge
        (vfMarkedPStarProdProj
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌) u) :=
  underSliceLeftRoofPullback_hcart_of_retraction_and_rightHorn_ext ell x Q hW e y hy
    (leftFibration_targetFiber_retraction
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      (ell.hom.app (op ⦋1⦌) e))
    hext₂ hext₁

/-- **Marked `hcoCart` assembly for `overSliceRightRoofLeftEval` pullback**:
dual to `underSliceLeftRoofPullback_hcart_of_retraction_and_rightHorn_ext`, discharging the
`hcoCart` hypothesis of `overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence`. -/
theorem overSliceRightRoofPullback_hcoCart_of_retraction_and_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (Q : SSet.QCat.{u})
    (hW : ∀ (b : A.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.fst ell.hom
                  (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
                overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 1 e)
    (hrBase : ∃ r' : pullback
        (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) e))
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) ⟶
        pullback
          (SSet.yonedaEquiv.symm (L.obj.δ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) e)))
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)),
      sourceFiberIncl
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
        (ell.hom.app (op ⦋1⦌) e) ≫ r' = 𝟙 _)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
          (vfMarkedPStarProd
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
          (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f =
          ((pStarProdPrecompToMarked
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌)
            (pStarProdColiftOfRetraction _ Q.obj e y hy r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
                ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 1 u = y ∧
      IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCoCartesianEdge
        (vfMarkedPStarProdProj
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌) u) := by
  obtain ⟨r, hr⟩ := pullback_sourceFiber_retraction_of_base ell.hom
    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) e hrBase
  exact hcoCart_marked_of_retraction_and_leftHorn_ext
    (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
    (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
      (saturatedEdgeMarking_inverts ell) x)
    (pullback.lift_fst _ _ _) Q hW e y hy r hr (hext₂ r hr) (hext₁ r hr)

/-- **Marked `hcoCart` assembly for `overSliceRightRoofLeftEval` pullback from a `RightFibration`
instance** on `overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell x)`: discharges
`hrBase` automatically via `rightFibration_sourceFiber_retraction`. -/
theorem overSliceRightRoofPullback_hcoCart_of_rightFibration_and_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    [RightFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))]
    (Q : SSet.QCat.{u})
    (hW : ∀ (b : A.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.fst ell.hom
                  (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
                overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 1 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
          (vfMarkedPStarProd
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
          (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f =
          ((pStarProdPrecompToMarked
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌)
            (pStarProdColiftOfRetraction _ Q.obj e y hy r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
                ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 1 u = y ∧
      IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCoCartesianEdge
        (vfMarkedPStarProdProj
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌) u) :=
  overSliceRightRoofPullback_hcoCart_of_retraction_and_leftHorn_ext ell x Q hW e y hy
    (rightFibration_sourceFiber_retraction
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      (ell.hom.app (op ⦋1⦌) e))
    hext₂ hext₁

end RoofMarkedHCartCoCart

end MarkedHornExtensions
end Infinity
end LeanLCAExactChallenge
