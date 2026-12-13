/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGPathUnderSliceEquivalence
import LeanLCAExactChallenge.Infinity.SSetDiagonalLocalization
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGSimplicialWhiskering
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationBisimplicialBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGObligationAClosure
import LeanLCAExactChallenge.Infinity.CoherentNerveMappingCubeEquivalence

/-!
# Fiberwise Comparison for the Metrizable DG Path Under-Slice Bridge

This module constructs:
1. A canonical, natural simplex-reversing isomorphism `simplicialAbRevIso` on simplicial
   `ℤ`-modules (and hence on `dgMappingDirectZModuleSSet K L`), equal to `𝟙` in degree `0`,
   via the Dold-Kan equivalence and the sign isomorphism on alternating face map complexes.
2. The strict comparison morphism
   `dgPathSimpDiagonalToPullback K : dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K`
   over `nerve ComplexCategory` fitting into the commutative triangle
   `dgPathUnderSliceComparison K =
     (underSliceNerveIso.{1, 0} ComplexCategory K).hom ≫
     dgPathSimpDiagonalIncl K ≫ dgPathSimpDiagonalToPullback K`.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open AlgebraicTopology AlgebraicTopology.DoldKan
open Simplicial Opposite
open scoped MonoidalCategory Simplicial

/-! ## Section 1: Natural simplex-reversing isomorphism on simplicial `ℤ`-modules -/

section SimplicialAbelianReversal

/-- Precomposition with `SimplexCategory.rev.op`, reversing simplex orientation on any
simplicial object. -/
def simplicialRevFunctor (A : Type u) [Category.{v} A] :
    SimplicialObject A ⥤ SimplicialObject A :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ A).obj SimplexCategory.rev.op

@[simp]
lemma simplicialRevFunctor_obj_obj {A : Type u} [Category.{v} A]
    (X : SimplicialObject A) (Δ : SimplexCategoryᵒᵖ) :
    (simplicialRevFunctor A |>.obj X).obj Δ = X.obj (op (SimplexCategory.rev.obj Δ.unop)) :=
  rfl

lemma simplicialRevFunctor_obj_δ {A : Type u} [Category.{v} A]
    (X : SimplicialObject A) {n : ℕ} (i : Fin (n + 2)) :
    (simplicialRevFunctor A |>.obj X).δ i = X.δ i.rev := by
  change X.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op =
    X.map (SimplexCategory.δ i.rev).op
  rw [SimplexCategory.rev_map_δ]

lemma simplicialRevFunctor_obj_σ {A : Type u} [Category.{v} A]
    (X : SimplicialObject A) {n : ℕ} (i : Fin (n + 1)) :
    (simplicialRevFunctor A |>.obj X).σ i = X.σ i.rev := by
  change X.map (SimplexCategory.rev.map (SimplexCategory.σ i)).op =
    X.map (SimplexCategory.σ i.rev).op
  rw [SimplexCategory.rev_map_σ]

/-- The sign `(-1) ^ (n * (n + 1) / 2) : ℤ` used to orient the reversal isomorphism on
alternating face map complexes. -/
def revSign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n * (n + 1) / 2)

lemma revSign_zero : revSign 0 = 1 := rfl

lemma revSign_mul_self (n : ℕ) : revSign n * revSign n = 1 := by
  unfold revSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma revSign_succ (n : ℕ) : revSign (n + 1) = (-1 : ℤ) ^ (n + 1) * revSign n := by
  unfold revSign
  rw [← pow_add]
  congr 1
  have h : (n + 1) * (n + 2) = 2 * (n + 1) + n * (n + 1) := by ring
  rw [h, Nat.mul_add_div (by omega)]

lemma revSign_succ_mul_neg_one_pow_rev (j : ℕ) (k : Fin (j + 2)) :
    revSign (j + 1) * (-1 : ℤ) ^ (k.rev : ℕ) = revSign j * (-1 : ℤ) ^ (k : ℕ) := by
  rw [revSign_succ]
  have hval : (k.rev : ℕ) + (k : ℕ) = j + 1 := by
    simp [Fin.val_rev]; omega
  calc
    ((-1 : ℤ) ^ (j + 1) * revSign j) * (-1 : ℤ) ^ (k.rev : ℕ)
        = revSign j * ((-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (k.rev : ℕ)) := by ring
    _ = revSign j * (-1 : ℤ) ^ (k : ℕ) := by
          congr 1
          have h2 : (-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (k.rev : ℕ) =
              (-1 : ℤ) ^ ((k : ℕ) + 2 * (k.rev : ℕ)) := by
            rw [← pow_add]; congr 1; omega
          rw [h2, pow_add, pow_mul]
          norm_num

/-- On any preadditive simplicial object `X`, the sign `revSign n • 𝟙 (X _⦋n⦌)` defines an
isomorphism of alternating face map complexes `K[X^op] ≅ K[X]`, natural in `X`. -/
def alternatingFaceMapRevSignIso {A : Type u} [Category.{v} A] [Preadditive A]
    (X : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj ((simplicialRevFunctor A).obj X) ≅
      (alternatingFaceMapComplex A).obj X where
  hom :=
    { f := fun n ↦ revSign n • 𝟙 (X _⦋n⦌)
      comm' := fun i j hij ↦ by
        obtain rfl : j + 1 = i := hij
        let dX : X _⦋j + 1⦌ ⟶ X _⦋j⦌ := ((alternatingFaceMapComplex A).obj X).d (j + 1) j
        let dR : X _⦋j + 1⦌ ⟶ X _⦋j⦌ :=
          ((alternatingFaceMapComplex A).obj ((simplicialRevFunctor A).obj X)).d (j + 1) j
        change (revSign (j + 1) • 𝟙 (X _⦋j + 1⦌)) ≫ dX = dR ≫ (revSign j • 𝟙 (X _⦋j⦌))
        rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, Category.id_comp]
        have hdX : dX = ∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) • X.δ k :=
          AlternatingFaceMapComplex.obj_d_eq X j
        have hdR : dR = ∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) • X.δ k.rev := by
          refine (AlternatingFaceMapComplex.obj_d_eq ((simplicialRevFunctor A).obj X) j).trans
            (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [simplicialRevFunctor_obj_δ]; rfl
        rw [hdX, hdR]
        rw [Finset.smul_sum, Finset.smul_sum]
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change revSign (j + 1) • (-1 : ℤ) ^ (k.rev : ℕ) • X.δ k.rev =
          revSign j • (-1 : ℤ) ^ (k : ℕ) • X.δ k.rev
        rw [smul_smul, smul_smul, revSign_succ_mul_neg_one_pow_rev] }
  inv :=
    { f := fun n ↦ revSign n • 𝟙 (X _⦋n⦌)
      comm' := fun i j hij ↦ by
        obtain rfl : j + 1 = i := hij
        let dX : X _⦋j + 1⦌ ⟶ X _⦋j⦌ := ((alternatingFaceMapComplex A).obj X).d (j + 1) j
        let dR : X _⦋j + 1⦌ ⟶ X _⦋j⦌ :=
          ((alternatingFaceMapComplex A).obj ((simplicialRevFunctor A).obj X)).d (j + 1) j
        change (revSign (j + 1) • 𝟙 (X _⦋j + 1⦌)) ≫ dR = dX ≫ (revSign j • 𝟙 (X _⦋j⦌))
        rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, Category.id_comp]
        have hdX : dX = ∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) • X.δ k :=
          AlternatingFaceMapComplex.obj_d_eq X j
        have hdR : dR = ∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) • X.δ k.rev := by
          refine (AlternatingFaceMapComplex.obj_d_eq ((simplicialRevFunctor A).obj X) j).trans
            (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [simplicialRevFunctor_obj_δ]; rfl
        rw [hdX, hdR]
        rw [Finset.smul_sum, Finset.smul_sum]
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change revSign (j + 1) • (-1 : ℤ) ^ (k.rev : ℕ) • X.δ k.rev.rev =
          revSign j • (-1 : ℤ) ^ (k : ℕ) • X.δ k
        rw [Fin.rev_rev, smul_smul, smul_smul, revSign_succ_mul_neg_one_pow_rev] }
  hom_inv_id := by
    ext n
    change (revSign n • 𝟙 (X _⦋n⦌)) ≫ (revSign n • 𝟙 (X _⦋n⦌)) = 𝟙 (X _⦋n⦌)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul,
      revSign_mul_self, one_zsmul]
  inv_hom_id := by
    ext n
    change (revSign n • 𝟙 (X _⦋n⦌)) ≫ (revSign n • 𝟙 (X _⦋n⦌)) = 𝟙 (X _⦋n⦌)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul,
      revSign_mul_self, one_zsmul]

lemma alternatingFaceMapRevSignIso_naturality {A : Type u} [Category.{v} A] [Preadditive A]
    {X Y : SimplicialObject A} (f : X ⟶ Y) :
    (alternatingFaceMapComplex A).map ((simplicialRevFunctor A).map f) ≫
        (alternatingFaceMapRevSignIso Y).hom =
      (alternatingFaceMapRevSignIso X).hom ≫ (alternatingFaceMapComplex A).map f := by
  ext n
  change f.app (op ⦋n⦌) ≫ (revSign n • 𝟙 (Y _⦋n⦌)) =
    (revSign n • 𝟙 (X _⦋n⦌)) ≫ f.app (op ⦋n⦌)
  rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, Category.id_comp]

/-- Degeneracies of `X` are killed by `PInfty` of `X^op`, so `QInfty_X ≫ PInfty_{X^op} = 0`. -/
lemma QInfty_f_comp_rev_PInfty_f {A : Type u} [Category.{v} A] [Preadditive A]
    (X : SimplicialObject A) (n : ℕ) :
    ((QInfty (X := X)).f n : X _⦋n⦌ ⟶ X _⦋n⦌) ≫
      ((PInfty (X := (simplicialRevFunctor A).obj X)).f n : X _⦋n⦌ ⟶ X _⦋n⦌) = 0 := by
  let qX : X _⦋n⦌ ⟶ X _⦋n⦌ := (QInfty (X := X)).f n
  let pR : X _⦋n⦌ ⟶ X _⦋n⦌ := (PInfty (X := (simplicialRevFunctor A).obj X)).f n
  change qX ≫ pR = 0
  cases n with
  | zero =>
    have h0 : qX = 0 := by
      let pX : X _⦋0⦌ ⟶ X _⦋0⦌ := (PInfty (X := X)).f 0
      have hPQ : pX + qX = 𝟙 (X _⦋0⦌) := congrArg (fun φ ↦ φ.f 0) (PInfty_add_QInfty (X := X))
      have hP0 : pX = 𝟙 (X _⦋0⦌) := PInfty_f_0
      rw [hP0] at hPQ
      exact add_left_cancel (a := 𝟙 (X _⦋0⦌)) (by simp [hPQ])
    rw [h0, zero_comp]
  | succ n =>
    have hQ : qX =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < n + 1),
          ((P (i : ℕ) (X := X)).f (n + 1) : X _⦋n + 1⦌ ⟶ X _⦋n + 1⦌) ≫
            X.δ i.rev.succ ≫ X.σ (Fin.rev i) :=
      decomposition_Q (X := X) n (n + 1)
    rw [hQ, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Category.assoc, Category.assoc]
    have hkill : (X.σ (Fin.rev i) : X _⦋n⦌ ⟶ X _⦋n + 1⦌) ≫ pR = 0 := by
      have h1 : (((simplicialRevFunctor A).obj X).σ i) ≫ pR = 0 :=
        σ_comp_PInfty (X := (simplicialRevFunctor A).obj X) i
      change (X.σ (Fin.rev i) : X _⦋n⦌ ⟶ X _⦋n + 1⦌) ≫ pR = 0
      rw [← simplicialRevFunctor_obj_σ X i]
      exact h1
    rw [hkill, comp_zero, comp_zero]

/-- Symmetrically, `QInfty_{X^op} ≫ PInfty_X = 0`. -/
lemma rev_QInfty_f_comp_PInfty_f {A : Type u} [Category.{v} A] [Preadditive A]
    (X : SimplicialObject A) (n : ℕ) :
    ((QInfty (X := (simplicialRevFunctor A).obj X)).f n : X _⦋n⦌ ⟶ X _⦋n⦌) ≫
      ((PInfty (X := X)).f n : X _⦋n⦌ ⟶ X _⦋n⦌) = 0 := by
  let qR : X _⦋n⦌ ⟶ X _⦋n⦌ := (QInfty (X := (simplicialRevFunctor A).obj X)).f n
  let pX : X _⦋n⦌ ⟶ X _⦋n⦌ := (PInfty (X := X)).f n
  change qR ≫ pX = 0
  cases n with
  | zero =>
    have h0 : qR = 0 := by
      let pR : X _⦋0⦌ ⟶ X _⦋0⦌ := (PInfty (X := (simplicialRevFunctor A).obj X)).f 0
      have hPQ : pR + qR = 𝟙 (X _⦋0⦌) :=
        congrArg (fun φ ↦ φ.f 0) (PInfty_add_QInfty (X := (simplicialRevFunctor A).obj X))
      have hP0 : pR = 𝟙 (X _⦋0⦌) := PInfty_f_0
      rw [hP0] at hPQ
      exact add_left_cancel (a := 𝟙 (X _⦋0⦌)) (by simp [hPQ])
    rw [h0, zero_comp]
  | succ n =>
    let term : Fin (n + 1) → (X _⦋n + 1⦌ ⟶ X _⦋n + 1⦌) := fun i ↦
      ((P (i : ℕ) (X := (simplicialRevFunctor A).obj X)).f (n + 1) :
        X _⦋n + 1⦌ ⟶ X _⦋n + 1⦌) ≫
        (((simplicialRevFunctor A).obj X).δ i.rev.succ : X _⦋n + 1⦌ ⟶ X _⦋n⦌) ≫
        (X.σ i : X _⦋n⦌ ⟶ X _⦋n + 1⦌)
    have hQ : qR = ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < n + 1), term i := by
      have h := decomposition_Q (X := (simplicialRevFunctor A).obj X) n (n + 1)
      refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only [term]
      rw [simplicialRevFunctor_obj_σ, Fin.rev_rev]
      rfl
    rw [hQ, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let a : X _⦋n + 1⦌ ⟶ X _⦋n⦌ :=
      ((P (i : ℕ) (X := (simplicialRevFunctor A).obj X)).f (n + 1) :
        X _⦋n + 1⦌ ⟶ X _⦋n + 1⦌) ≫
        (((simplicialRevFunctor A).obj X).δ i.rev.succ : X _⦋n + 1⦌ ⟶ X _⦋n⦌)
    have hterm : term i = a ≫ (X.σ i : X _⦋n⦌ ⟶ X _⦋n + 1⦌) := (Category.assoc _ _ _).symm
    rw [hterm]
    rw [Category.assoc]
    have hkill : (X.σ i : X _⦋n⦌ ⟶ X _⦋n + 1⦌) ≫ pX = 0 := σ_comp_PInfty (X := X) i
    rw [hkill, comp_zero]

/-- On `Karoubi (ChainComplex A ℕ)`, the normalized chain complex `N₁(X^op)` is naturally
isomorphic to `N₁(X)`, with degree-`0` component equal to `𝟙 (X _⦋0⦌)`. -/
def N₁RevIso {A : Type u} [Category.{v} A] [Preadditive A]
    (X : SimplicialObject A) :
    (N₁ (C := A)).obj ((simplicialRevFunctor A).obj X) ≅ (N₁ (C := A)).obj X where
  hom :=
    { f := PInfty ≫ (alternatingFaceMapRevSignIso X).hom ≫ PInfty
      comm := by
        dsimp [N₁]
        simp only [Category.assoc, PInfty_idem]
        rw [← Category.assoc PInfty PInfty, PInfty_idem] }
  inv :=
    { f := PInfty ≫ (alternatingFaceMapRevSignIso X).inv ≫ PInfty
      comm := by
        dsimp [N₁]
        simp only [Category.assoc, PInfty_idem]
        rw [← Category.assoc PInfty PInfty, PInfty_idem] }
  hom_inv_id := by
    ext n
    let pX : X _⦋n⦌ ⟶ X _⦋n⦌ := (PInfty (X := X)).f n
    let qX : X _⦋n⦌ ⟶ X _⦋n⦌ := (QInfty (X := X)).f n
    let pR : X _⦋n⦌ ⟶ X _⦋n⦌ := (PInfty (X := (simplicialRevFunctor A).obj X)).f n
    change (pR ≫ (revSign n • 𝟙 (X _⦋n⦌)) ≫ pX) ≫ (pX ≫ (revSign n • 𝟙 (X _⦋n⦌)) ≫ pR) = pR
    have hpX : pX ≫ pX = pX := congrArg (fun φ ↦ φ.f n) (PInfty_idem (X := X))
    have hpR : pR ≫ pR = pR :=
      congrArg (fun φ ↦ φ.f n) (PInfty_idem (X := (simplicialRevFunctor A).obj X))
    have hP : pX ≫ pR = pR := by
      have hPQ : pX + qX = 𝟙 (X _⦋n⦌) :=
        congrArg (fun φ ↦ φ.f n) (PInfty_add_QInfty (X := X))
      have h1 := congrArg (· ≫ pR) hPQ
      have hqp : qX ≫ pR = 0 := QInfty_f_comp_rev_PInfty_f X n
      rw [Preadditive.add_comp, Category.id_comp, hqp, add_zero] at h1
      exact h1
    simp only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp]
    rw [← Category.assoc pX pX, hpX, hP, hpR, smul_smul, revSign_mul_self, one_zsmul]
  inv_hom_id := by
    ext n
    let pX : X _⦋n⦌ ⟶ X _⦋n⦌ := (PInfty (X := X)).f n
    let pR : X _⦋n⦌ ⟶ X _⦋n⦌ := (PInfty (X := (simplicialRevFunctor A).obj X)).f n
    let qR : X _⦋n⦌ ⟶ X _⦋n⦌ := (QInfty (X := (simplicialRevFunctor A).obj X)).f n
    change (pX ≫ (revSign n • 𝟙 (X _⦋n⦌)) ≫ pR) ≫ (pR ≫ (revSign n • 𝟙 (X _⦋n⦌)) ≫ pX) = pX
    have hpX : pX ≫ pX = pX := congrArg (fun φ ↦ φ.f n) (PInfty_idem (X := X))
    have hpR : pR ≫ pR = pR :=
      congrArg (fun φ ↦ φ.f n) (PInfty_idem (X := (simplicialRevFunctor A).obj X))
    have hP : pR ≫ pX = pX := by
      have hPQ : pR + qR = 𝟙 (X _⦋n⦌) :=
        congrArg (fun φ ↦ φ.f n)
          (PInfty_add_QInfty (X := (simplicialRevFunctor A).obj X))
      have h1 := congrArg (· ≫ pX) hPQ
      have hqp : qR ≫ pX = 0 := rev_QInfty_f_comp_PInfty_f X n
      rw [Preadditive.add_comp, Category.id_comp, hqp, add_zero] at h1
      exact h1
    simp only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp]
    rw [← Category.assoc pR pR, hpR, hP, hpX, smul_smul, revSign_mul_self, one_zsmul]

lemma N₁RevIso_naturality {A : Type u} [Category.{v} A] [Preadditive A]
    {X Y : SimplicialObject A} (f : X ⟶ Y) :
    (N₁ (C := A)).map ((simplicialRevFunctor A).map f) ≫ (N₁RevIso Y).hom =
      (N₁RevIso X).hom ≫ (N₁ (C := A)).map f := by
  ext : 1
  dsimp only [N₁RevIso, Idempotents.Karoubi.comp_f]
  rw [N₁_map_f, N₁_map_f]
  have hnat1 : AlternatingFaceMapComplex.map ((simplicialRevFunctor A).map f) ≫ PInfty =
      PInfty ≫ AlternatingFaceMapComplex.map ((simplicialRevFunctor A).map f) :=
    (natTransPInfty (C := A)).naturality ((simplicialRevFunctor A).map f)
  have hnat2 : AlternatingFaceMapComplex.map f ≫ PInfty =
      PInfty ≫ AlternatingFaceMapComplex.map f :=
    (natTransPInfty (C := A)).naturality f
  have hrev : AlternatingFaceMapComplex.map ((simplicialRevFunctor A).map f) ≫
        (alternatingFaceMapRevSignIso Y).hom =
      (alternatingFaceMapRevSignIso X).hom ≫ AlternatingFaceMapComplex.map f :=
    alternatingFaceMapRevSignIso_naturality f
  simp only [Category.assoc]
  rw [← Category.assoc (AlternatingFaceMapComplex.map _) PInfty, hnat1]
  simp only [Category.assoc]
  rw [← Category.assoc PInfty PInfty, PInfty_idem]
  rw [← Category.assoc (AlternatingFaceMapComplex.map _), hrev]
  rw [Category.assoc, hnat2, ← Category.assoc PInfty PInfty, PInfty_idem]

/-- On `SimplicialObject (ModuleCat.{0} ℤ)`, `N₁` is an equivalence of categories (via the
Abelian Dold-Kan equivalence and `toKaroubiEquivalence`), hence fully faithful. -/
private lemma N₁ZModuleIsEquivalence :
    (N₁ (C := ModuleCat.{0} ℤ)).IsEquivalence := by
  have : (normalizedMooreComplex (ModuleCat.{0} ℤ)).IsEquivalence :=
    (Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℤ)).isEquivalence_functor
  have : (Idempotents.toKaroubi (ChainComplex (ModuleCat.{0} ℤ) ℕ)).IsEquivalence :=
    (Idempotents.toKaroubiEquivalence (ChainComplex (ModuleCat.{0} ℤ) ℕ)).isEquivalence_functor
  exact Functor.isEquivalence_of_iso
    (N₁_iso_normalizedMooreComplex_comp_toKaroubi (ModuleCat.{0} ℤ)).symm

/-- **Natural simplex-reversing isomorphism on simplicial `ℤ`-modules**:
for every `X : SimplicialObject (ModuleCat.{0} ℤ)`, `simplicialAbRevIso X : X^op ≅ X`,
natural in `X` and equal to `𝟙 (X _⦋0⦌)` in degree `0`. -/
def simplicialAbRevIso (X : SimplicialObject (ModuleCat.{0} ℤ)) :
    (simplicialRevFunctor (ModuleCat.{0} ℤ)).obj X ≅ X :=
  letI := N₁ZModuleIsEquivalence
  (N₁ (C := ModuleCat.{0} ℤ)).preimageIso (N₁RevIso X)

lemma simplicialAbRevIso_naturality
    {X Y : SimplicialObject (ModuleCat.{0} ℤ)} (f : X ⟶ Y) :
    (simplicialRevFunctor (ModuleCat.{0} ℤ)).map f ≫ (simplicialAbRevIso Y).hom =
      (simplicialAbRevIso X).hom ≫ f := by
  let := N₁ZModuleIsEquivalence
  apply (N₁ (C := ModuleCat.{0} ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  dsimp only [simplicialAbRevIso, Functor.preimageIso]
  rw [Functor.map_preimage, Functor.map_preimage]
  exact N₁RevIso_naturality f

lemma simplicialAbRevIso_hom_app_zero (X : SimplicialObject (ModuleCat.{0} ℤ)) :
    (simplicialAbRevIso X).hom.app (op ⦋0⦌) = 𝟙 (X _⦋0⦌) := by
  let := N₁ZModuleIsEquivalence
  have h : (N₁ (C := ModuleCat.{0} ℤ)).map (simplicialAbRevIso X).hom = (N₁RevIso X).hom :=
    (N₁ (C := ModuleCat.{0} ℤ)).map_preimage (N₁RevIso X).hom
  have h0 := congrArg (fun φ ↦ φ.f.f 0) h
  let f0 : X _⦋0⦌ ⟶ X _⦋0⦌ := (simplicialAbRevIso X).hom.app (op ⦋0⦌)
  let pR : X _⦋0⦌ ⟶ X _⦋0⦌ := (PInfty (X := (simplicialRevFunctor (ModuleCat.{0} ℤ)).obj X)).f 0
  let pX : X _⦋0⦌ ⟶ X _⦋0⦌ := (PInfty (X := X)).f 0
  change f0 ≫ pX = pR ≫ (revSign 0 • 𝟙 (X _⦋0⦌)) ≫ pX at h0
  have hpR : pR = 𝟙 (X _⦋0⦌) := PInfty_f_0
  have hpX : pX = 𝟙 (X _⦋0⦌) := PInfty_f_0
  rw [hpR, hpX, revSign_zero, one_zsmul, Category.comp_id, Category.id_comp, Category.id_comp] at h0
  exact h0

lemma simplicialAbRevIso_inv_naturality
    {X Y : SimplicialObject (ModuleCat.{0} ℤ)} (f : X ⟶ Y) :
    f ≫ (simplicialAbRevIso Y).inv =
      (simplicialAbRevIso X).inv ≫ (simplicialRevFunctor (ModuleCat.{0} ℤ)).map f := by
  rw [Iso.comp_inv_eq, Category.assoc, simplicialAbRevIso_naturality f, Iso.inv_hom_id_assoc]

lemma simplicialAbRevIso_inv_app_zero (X : SimplicialObject (ModuleCat.{0} ℤ)) :
    (simplicialAbRevIso X).inv.app (op ⦋0⦌) = 𝟙 (X _⦋0⦌) := by
  have h := NatTrans.congr_app (simplicialAbRevIso X).hom_inv_id (op ⦋0⦌)
  change (simplicialAbRevIso X).hom.app (op ⦋0⦌) ≫ (simplicialAbRevIso X).inv.app (op ⦋0⦌) =
    𝟙 (X _⦋0⦌) at h
  erw [simplicialAbRevIso_hom_app_zero, Category.id_comp] at h
  exact h

end SimplicialAbelianReversal

/-! ## Section 1B: Direct DG postcomposition, reversal, and augmentation compatibility -/

section DirectDGPostcompositionAndAugmentation

open MetrizableBoundedComplexes
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory

/-- The bounded complex underlying `directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj L`.
Notice that `directDGObject (dgInvObj L) = directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj L`
definitionally. -/
def dgInvObj (L : ComplexCategory) : ComplexCategory :=
  directDGObjectEquiv.symm (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj L)

/-- Canonical isomorphism `dgInvObj L ≅ L` given by the counit of
`directDGSimplicialCategoryOrdinaryEquivalence`. -/
def dgInvCounitIso (L : ComplexCategory) : dgInvObj L ≅ L :=
  directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app L

/-- The morphism in `DirectDGSimplicialCategory` corresponding to `f : L₁ ⟶ L₂`. -/
def directDGMorphismOfComplexHom {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    directDGObject L₁ ⟶ directDGObject L₂ :=
  (directDGToComplexHomEquiv (directDGObject L₁) (directDGObject L₂)).symm f

lemma directDGToComplexFunctor_map_inv {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    directDGToComplexFunctor.map
        (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f) =
      (dgInvCounitIso L₁).hom ≫ f ≫ (dgInvCounitIso L₂).inv := by
  have hnat := directDGSimplicialCategoryOrdinaryEquivalence.counitIso.hom.naturality f
  let g : dgInvObj L₁ ⟶ dgInvObj L₂ :=
    directDGToComplexFunctor.map (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f)
  have hnat' : g ≫ (dgInvCounitIso L₂).hom = (dgInvCounitIso L₁).hom ≫ f := hnat
  change g = (dgInvCounitIso L₁).hom ≫ f ≫ (dgInvCounitIso L₂).inv
  rw [← Category.assoc, ← hnat', Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma directDGInv_map_eq_directDGMorphismOfComplexHom {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f =
      directDGMorphismOfComplexHom ((dgInvCounitIso L₁).hom ≫ f ≫ (dgInvCounitIso L₂).inv) := by
  apply directDGToComplexFunctor.map_injective
  rw [directDGToComplexFunctor_map_inv]
  exact (Equiv.apply_symm_apply
    (directDGToComplexHomEquiv (directDGObject (dgInvObj L₁)) (directDGObject (dgInvObj L₂)))
    _).symm

/-- Degree-`0` chain map `𝟙_ DirectZChain ⟶ dgMappingDirectZModuleChainComplex L₁ L₂`
representing a complex morphism `f : L₁ ⟶ L₂`. -/
def dgChainMapOfComplexHom {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    𝟙_ DirectZChain ⟶ dgMappingDirectZModuleChainComplex L₁ L₂ :=
  (ChainComplex.fromSingle₀Equiv
    (dgMappingDirectZModuleChainComplex L₁ L₂) (𝟙_ (ModuleCat ℤ))).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _
      ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂).symm f)))

@[simp]
lemma dgChainMapOfComplexHom_f_zero {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    (dgChainMapOfComplexHom f).f 0 =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _
        ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂).symm f)) :=
  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _

lemma dgChainMapOfComplexHom_f_zero_one {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    (dgChainMapOfComplexHom f).f 0 (1 : ℤ) =
      (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂).symm f := by
  change (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _
    ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂).symm f)) :
      𝟙_ (ModuleCat ℤ) ⟶ _) (1 : ℤ) = _
  simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  exact @MulAction.one_smul ℤ _ _
    ((dgMappingDirectZModuleChainComplex L₁ L₂).X 0).isModule.toMulAction _

private lemma directZChain_leftUnitor_inv_f_zero (X : DirectZChain) (x : X.X 0) :
    ((λ_ X).inv.f 0) x =
      HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) X 0 0 0 rfl ((1 : ℤ) ⊗ₜ[ℤ] x) := by
  change ((HomologicalComplex.leftUnitor' X).inv 0) x = _
  rw [HomologicalComplex.leftUnitor'_inv]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ChainComplex.single₀ObjXSelf, Iso.refl_inv]
  change (HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) X 0 0 0 rfl)
    ((𝟙 ((𝟙_ DirectZChain).X 0) ▷ X.X 0) ((1 : ℤ) ⊗ₜ[ℤ] x)) = _
  rw [MonoidalCategory.id_whiskerRight]
  rfl
/-- Post-composition by `f : L₁ ⟶ L₂` on `dgMappingDirectZModuleChainComplex K -`. -/
def dgMappingDirectZModuleChainPostcomp (K : ComplexCategory) {L₁ L₂ : ComplexCategory}
    (f : L₁ ⟶ L₂) :
    dgMappingDirectZModuleChainComplex K L₁ ⟶ dgMappingDirectZModuleChainComplex K L₂ :=
  (λ_ (dgMappingDirectZModuleChainComplex K L₁)).inv ≫
    (dgChainMapOfComplexHom f ⊗ₘ 𝟙 (dgMappingDirectZModuleChainComplex K L₁)) ≫
    dgTruncatedCompositionReversed K L₁ L₂

/-- Post-composition by `f : L₁ ⟶ L₂` on `dgMappingDirectZModuleSimplicialModule K -`. -/
def dgMappingDirectZModulePostcomp (K : ComplexCategory) {L₁ L₂ : ComplexCategory}
    (f : L₁ ⟶ L₂) :
    dgMappingDirectZModuleSimplicialModule K L₁ ⟶ dgMappingDirectZModuleSimplicialModule K L₂ :=
  DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map
    (dgMappingDirectZModuleChainPostcomp K f)

/-- Post-composition by `f : L₁ ⟶ L₂` on `dgPathSimpHomZModule K -`. -/
def dgPathSimpHomZModulePostcomp (K : ComplexCategory) {L₁ L₂ : ComplexCategory}
    (f : L₁ ⟶ L₂) :
    dgPathSimpHomZModule K L₁ ⟶ dgPathSimpHomZModule K L₂ where
  app Δ := (coyonedaZModule K).map ((dgPathSimp.obj Δ).map f)
  naturality Δ₁ Δ₂ θ := by
    change (coyonedaZModule K).map ((dgPathSimp.map θ).app L₁) ≫
        (coyonedaZModule K).map ((dgPathSimp.obj Δ₂).map f) =
      (coyonedaZModule K).map ((dgPathSimp.obj Δ₁).map f) ≫
        (coyonedaZModule K).map ((dgPathSimp.map θ).app L₂)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact ((dgPathSimp.map θ).naturality f).symm

/-- The simplicial `ℤ`-module isomorphism underlying `dgPathSimp_homSSetIso K L`. -/
def dgPathSimp_homZModuleIso (K L : ComplexCategory) :
    dgPathSimpHomZModule K L ≅ dgMappingDirectZModuleSimplicialModule K L :=
  mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L) ≪≫
    Γ₀.mapIso (dgPathChainComplex_homIso K L)

lemma dgPathSimp_homSSetIso_eq_forget (K L : ComplexCategory) :
    dgPathSimp_homSSetIso K L = zModuleSimplicialForget.mapIso (dgPathSimp_homZModuleIso K L) :=
  rfl

lemma dgMappingDirectZModulePostcomp_id (K L : ComplexCategory) :
    dgMappingDirectZModulePostcomp K (𝟙 L) = 𝟙 (dgMappingDirectZModuleSimplicialModule K L) := by
  unfold dgMappingDirectZModulePostcomp dgMappingDirectZModuleChainPostcomp
  have hid : dgChainMapOfComplexHom (𝟙 L) = dgMappingDirectZModuleChainIdentity L := by
    apply (ChainComplex.fromSingle₀Equiv
      (dgMappingDirectZModuleChainComplex L L) (𝟙_ (ModuleCat ℤ))).injective
    change (dgChainMapOfComplexHom (𝟙 L)).f 0 = (dgMappingDirectZModuleChainIdentity L).f 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (dgChainMapOfComplexHom (𝟙 L)).f 0 (1 : ℤ) =
      (dgMappingDirectZModuleChainIdentity L).f 0 (1 : ℤ)
    rw [dgChainMapOfComplexHom_f_zero_one]
    apply (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).injective
    rw [Equiv.apply_symm_apply]
    have hcomp := dgMappingDirectZModuleChainComposition_zero_tmul L L L
      ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L))
      ((dgMappingDirectZModuleChainIdentity L).f 0 (1 : ℤ))
    rw [Equiv.apply_symm_apply, Category.id_comp] at hcomp
    rw [← hcomp]
    have hunit := ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ φ.f 0) (dgMappingDirectZModuleChainIdentity_comp L L))
      ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L))
    have hlu : ((λ_ (dgMappingDirectZModuleChainComplex L L)).inv.f 0)
        ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L)) =
      HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) (dgMappingDirectZModuleChainComplex L L)
        0 0 0 rfl ((1 : ℤ) ⊗ₜ[ℤ]
          (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L)) := by
      exact directZChain_leftUnitor_inv_f_zero (dgMappingDirectZModuleChainComplex L L) _
    have hι : HomologicalComplex.ιTensorObj (𝟙_ DirectZChain)
          (dgMappingDirectZModuleChainComplex L L) 0 0 0 rfl ≫
        (dgMappingDirectZModuleChainIdentity L ▷ dgMappingDirectZModuleChainComplex L L).f 0 =
      ((dgMappingDirectZModuleChainIdentity L).f 0 ⊗ₘ
          𝟙 ((dgMappingDirectZModuleChainComplex L L).X 0)) ≫
        HomologicalComplex.ιTensorObj (dgMappingDirectZModuleChainComplex L L)
          (dgMappingDirectZModuleChainComplex L L) 0 0 0 rfl := by
      rw [← MonoidalCategory.tensorHom_id]
      exact GradedObject.Monoidal.ι_tensorHom _ _ 0 0 0 rfl
    have hι1 := ConcreteCategory.congr_hom hι
      ((1 : ℤ) ⊗ₜ[ℤ] (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L))
    change ((dgTruncatedCompositionReversed L L L).f 0)
      (((dgMappingDirectZModuleChainIdentity L ▷ dgMappingDirectZModuleChainComplex L L).f 0)
        (((λ_ (dgMappingDirectZModuleChainComplex L L)).inv.f 0)
          ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L)))) =
      (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L) at hunit
    rw [hlu] at hunit
    have hι1' :
        ((dgMappingDirectZModuleChainIdentity L ▷ dgMappingDirectZModuleChainComplex L L).f 0)
          (HomologicalComplex.ιTensorObj (𝟙_ DirectZChain)
            (dgMappingDirectZModuleChainComplex L L) 0 0 0 rfl
            ((1 : ℤ) ⊗ₜ[ℤ]
              (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L))) =
        HomologicalComplex.ιTensorObj (dgMappingDirectZModuleChainComplex L L)
          (dgMappingDirectZModuleChainComplex L L) 0 0 0 rfl
          ((dgMappingDirectZModuleChainIdentity L).f 0 (1 : ℤ) ⊗ₜ[ℤ]
            (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L).symm (𝟙 L)) := hι1
    rw [hι1'] at hunit
    have hunit' := congrArg (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L L) hunit.symm
    rw [Equiv.apply_symm_apply] at hunit'
    exact hunit'
  rw [hid]
  have hunit :
      (λ_ (dgMappingDirectZModuleChainComplex K L)).inv ≫
        (dgMappingDirectZModuleChainIdentity L ⊗ₘ 𝟙 (dgMappingDirectZModuleChainComplex K L)) ≫
        dgTruncatedCompositionReversed K L L =
      𝟙 (dgMappingDirectZModuleChainComplex K L) := by
    have h := dgMappingDirectZModuleChainIdentity_comp L K
    simpa only [← MonoidalCategory.tensorHom_id] using h
  rw [hunit]
  exact DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map_id _

lemma dgMappingDirectZModulePostcomp_comp (K : ComplexCategory) {L₁ L₂ L₃ : ComplexCategory}
    (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    dgMappingDirectZModulePostcomp K (f ≫ g) =
      dgMappingDirectZModulePostcomp K f ≫ dgMappingDirectZModulePostcomp K g := by
  unfold dgMappingDirectZModulePostcomp
  rw [← Functor.map_comp]
  congr 1
  unfold dgMappingDirectZModuleChainPostcomp
  have hfg : dgChainMapOfComplexHom (f ≫ g) =
      (λ_ (𝟙_ DirectZChain)).inv ≫
        (dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f) ≫
        dgTruncatedCompositionReversed L₁ L₂ L₃ := by
    apply (ChainComplex.fromSingle₀Equiv
      (dgMappingDirectZModuleChainComplex L₁ L₃) (𝟙_ (ModuleCat ℤ))).injective
    change (dgChainMapOfComplexHom (f ≫ g)).f 0 =
      (((λ_ (𝟙_ DirectZChain)).inv ≫
        (dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f) ≫
        dgTruncatedCompositionReversed L₁ L₂ L₃).f 0)
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    apply (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₃).injective
    change dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₃
        ((dgChainMapOfComplexHom (f ≫ g)).f 0 (1 : ℤ)) = _
    rw [dgChainMapOfComplexHom_f_zero_one, Equiv.apply_symm_apply]
    symm
    have hcomp := dgMappingDirectZModuleChainComposition_zero_tmul L₁ L₂ L₃
      ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂).symm f)
      ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₂ L₃).symm g)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hcomp
    refine Eq.trans ?_ hcomp
    congr 1
    have hι : HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) (𝟙_ DirectZChain) 0 0 0 rfl ≫
        (dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f).f 0 =
      ((dgChainMapOfComplexHom g).f 0 ⊗ₘ (dgChainMapOfComplexHom f).f 0) ≫
        HomologicalComplex.ιTensorObj (dgMappingDirectZModuleChainComplex L₂ L₃)
          (dgMappingDirectZModuleChainComplex L₁ L₂) 0 0 0 rfl :=
      GradedObject.Monoidal.ι_tensorHom _ _ 0 0 0 rfl
    have hlu : ((λ_ (𝟙_ DirectZChain)).inv.f 0) (1 : ℤ) =
        HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) (𝟙_ DirectZChain) 0 0 0 rfl
          ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) := by
      exact directZChain_leftUnitor_inv_f_zero (𝟙_ DirectZChain) (1 : ℤ)
    change ((dgTruncatedCompositionReversed L₁ L₂ L₃).f 0)
      (((dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f).f 0)
        (((λ_ (𝟙_ DirectZChain)).inv.f 0) (1 : ℤ))) = _
    rw [hlu]
    have hι1 := ConcreteCategory.congr_hom hι ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
    have hι1' :
        ((dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f).f 0)
          (HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) (𝟙_ DirectZChain) 0 0 0 rfl
            ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) =
        HomologicalComplex.ιTensorObj (dgMappingDirectZModuleChainComplex L₂ L₃)
          (dgMappingDirectZModuleChainComplex L₁ L₂) 0 0 0 rfl
          (((dgChainMapOfComplexHom g).f 0 (1 : ℤ)) ⊗ₜ[ℤ]
            ((dgChainMapOfComplexHom f).f 0 (1 : ℤ))) := hι1
    rw [hι1']
    rw [dgChainMapOfComplexHom_f_zero_one, dgChainMapOfComplexHom_f_zero_one]
  rw [hfg]
  have hassoc :
      (dgTruncatedCompositionReversed L₁ L₂ L₃ ⊗ₘ 𝟙 (dgMappingDirectZModuleChainComplex K L₁)) ≫
        dgTruncatedCompositionReversed K L₁ L₃ =
      (α_ (dgMappingDirectZModuleChainComplex L₂ L₃)
          (dgMappingDirectZModuleChainComplex L₁ L₂)
          (dgMappingDirectZModuleChainComplex K L₁)).hom ≫
        (𝟙 (dgMappingDirectZModuleChainComplex L₂ L₃) ⊗ₘ
          dgTruncatedCompositionReversed K L₁ L₂) ≫
        dgTruncatedCompositionReversed K L₂ L₃ := by
    have h := dgTruncatedCompositionReversed_assoc L₃ L₂ L₁ K
    have h' := congrArg ((α_ _ _ _).hom ≫ ·) h
    simpa only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      Category.assoc, Iso.hom_inv_id_assoc] using h'
  have h1 :
      (λ_ (dgMappingDirectZModuleChainComplex K L₁)).inv ≫
        (((λ_ (𝟙_ DirectZChain)).inv ≫
          (dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f) ≫
          dgTruncatedCompositionReversed L₁ L₂ L₃) ⊗ₘ
          𝟙 (dgMappingDirectZModuleChainComplex K L₁)) ≫
        dgTruncatedCompositionReversed K L₁ L₃ =
      (λ_ (dgMappingDirectZModuleChainComplex K L₁)).inv ≫
        ((λ_ (𝟙_ DirectZChain)).inv ⊗ₘ 𝟙 _) ≫
        ((dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f) ⊗ₘ 𝟙 _) ≫
        (dgTruncatedCompositionReversed L₁ L₂ L₃ ⊗ₘ 𝟙 _) ≫
        dgTruncatedCompositionReversed K L₁ L₃ := by
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [h1, hassoc]
  have hcoh :
      (λ_ (dgMappingDirectZModuleChainComplex K L₁)).inv ≫
        ((λ_ (𝟙_ DirectZChain)).inv ⊗ₘ 𝟙 (dgMappingDirectZModuleChainComplex K L₁)) ≫
        (α_ (𝟙_ DirectZChain) (𝟙_ DirectZChain)
          (dgMappingDirectZModuleChainComplex K L₁)).hom =
      (λ_ (dgMappingDirectZModuleChainComplex K L₁)).inv ≫
        (𝟙 (𝟙_ DirectZChain) ⊗ₘ (λ_ (dgMappingDirectZModuleChainComplex K L₁)).inv) := by
    rw [← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    monoidal_coherence
  calc
    (λ_ _).inv ≫ ((λ_ _).inv ⊗ₘ 𝟙 _) ≫
        ((dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f) ⊗ₘ 𝟙 _) ≫
        (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ dgTruncatedCompositionReversed K L₁ L₂) ≫
        dgTruncatedCompositionReversed K L₂ L₃
      = ((λ_ _).inv ≫ ((λ_ _).inv ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
          (dgChainMapOfComplexHom g ⊗ₘ (dgChainMapOfComplexHom f ⊗ₘ 𝟙 _)) ≫
          (𝟙 _ ⊗ₘ dgTruncatedCompositionReversed K L₁ L₂) ≫
          dgTruncatedCompositionReversed K L₂ L₃ := by
        have hnat := MonoidalCategory.associator_naturality
          (dgChainMapOfComplexHom g) (dgChainMapOfComplexHom f)
          (𝟙 (dgMappingDirectZModuleChainComplex K L₁))
        simp only [Category.assoc]
        rw [← Category.assoc ((dgChainMapOfComplexHom g ⊗ₘ dgChainMapOfComplexHom f) ⊗ₘ _),
          hnat]
        simp only [Category.assoc]
    _ = (λ_ _).inv ≫ (𝟙 _ ⊗ₘ (λ_ _).inv) ≫
          (dgChainMapOfComplexHom g ⊗ₘ (dgChainMapOfComplexHom f ⊗ₘ 𝟙 _)) ≫
          (𝟙 _ ⊗ₘ dgTruncatedCompositionReversed K L₁ L₂) ≫
          dgTruncatedCompositionReversed K L₂ L₃ := by
        rw [hcoh]; simp only [Category.assoc]
    _ = (λ_ _).inv ≫ (dgChainMapOfComplexHom g ⊗ₘ
          ((λ_ _).inv ≫ (dgChainMapOfComplexHom f ⊗ₘ 𝟙 _) ≫
            dgTruncatedCompositionReversed K L₁ L₂)) ≫
          dgTruncatedCompositionReversed K L₂ L₃ := by
        congr 1
        rw [← Category.assoc (𝟙 _ ⊗ₘ _),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
          ← Category.assoc (_ ⊗ₘ _),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
    _ = ((λ_ _).inv ≫ (dgChainMapOfComplexHom f ⊗ₘ 𝟙 _) ≫
          dgTruncatedCompositionReversed K L₁ L₂) ≫
        (λ_ _).inv ≫ (dgChainMapOfComplexHom g ⊗ₘ 𝟙 _) ≫
        dgTruncatedCompositionReversed K L₂ L₃ := by
        rw [← Category.assoc _ (λ_ _).inv, Category.assoc _ (λ_ _).inv,
          ← Category.assoc _ (λ_ _).inv,
          MonoidalCategory.leftUnitor_inv_naturality,
          Category.assoc, ← Category.assoc (𝟙_ DirectZChain ◁ _),
          ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom,
          Category.comp_id, Category.id_comp]

private lemma sset_hom_from_unit_ext {X : SSet.{0}} {f g : 𝟙_ SSet.{0} ⟶ X}
    (h0 : f.app (op ⦋0⦌) PUnit.unit = g.app (op ⦋0⦌) PUnit.unit) :
    f = g := by
  ext Δ x
  cases x
  have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
    PUnit.unit
  have hg := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
    PUnit.unit
  change f.app Δ PUnit.unit = X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (f.app (op ⦋0⦌) PUnit.unit) at hf
  change g.app Δ PUnit.unit = X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (g.app (op ⦋0⦌) PUnit.unit) at hg
  exact hf.trans (by rw [h0]; exact hg.symm)

private lemma zModuleDoldKanInverseZeroIso_inv_naturality
    {T₁ T₂ : DirectZChain} (φ : T₁ ⟶ T₂) :
    (DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map φ).app (op ⦋0⦌) ≫
        (zModuleDoldKanInverseZeroIso T₂).inv =
      (zModuleDoldKanInverseZeroIso T₁).inv ≫ φ.f 0 := by
  rw [← cancel_epi (zModuleDoldKanInverseZeroIso T₁).hom,
    Iso.hom_inv_id_assoc, ← Category.assoc]
  rw [← cancel_mono (zModuleDoldKanInverseZeroIso T₂).hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Prove `s₁.ι 0 ≫ (Γ₀.map φ).app (op ⦋0⦌) = φ.f 0 ≫ s₂.ι 0`.
  dsimp [zModuleDoldKanInverseZeroIso]
  rw [← (Γ₀.splitting T₁).cofan_inj_id 0, ← (Γ₀.splitting T₂).cofan_inj_id 0]
  change ((Γ₀.splitting T₁).cofan (op ⦋0⦌)).inj
      (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) ≫
      (Γ₀.map φ).app (op ⦋0⦌) =
    φ.f 0 ≫ ((Γ₀.splitting T₂).cofan (op ⦋0⦌)).inj
      (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))
  rw [Γ₀.map_app, (Γ₀.splitting T₁).ι_desc]
  rfl

/-- The morphism `ForgetEnrichment.homTo SSet (directDGMorphismOfComplexHom f)` factors through
`dgChainMapOfComplexHom f` via the lax monoidal units of `Γ₀` and `zModuleSimplicialForget`. -/
lemma directDG_homTo_eq_forget_map_chain {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f) =
      Functor.LaxMonoidal.ε zModuleSimplicialForget ≫
        zModuleSimplicialForget.map
          (Functor.LaxMonoidal.ε DoldKanMonoidal.zModuleDoldKanEquivalence.inverse ≫
            DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map (dgChainMapOfComplexHom f)) := by
  apply sset_hom_from_unit_ext
  have hL : (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).app (op ⦋0⦌) PUnit.unit =
      (dgMappingDirectZModuleVerticesEquivBoundedMorphisms L₁ L₂).symm f := by
    apply (dgMappingDirectZModuleVerticesEquivBoundedMorphisms L₁ L₂).injective
    rw [Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply
      (directDGToComplexHomEquiv (directDGObject L₁) (directDGObject L₂)) f
  have hR :
      (Functor.LaxMonoidal.ε zModuleSimplicialForget ≫
        zModuleSimplicialForget.map
          (Functor.LaxMonoidal.ε DoldKanMonoidal.zModuleDoldKanEquivalence.inverse ≫
            DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map (dgChainMapOfComplexHom f))).app
        (op ⦋0⦌) PUnit.unit =
      (dgMappingDirectZModuleVerticesEquivBoundedMorphisms L₁ L₂).symm f := by
    have h1 := zModuleSimplicialForget_unitHom_vertex
      (dgMappingDirectZModuleSimplicialModule L₁ L₂)
      (Functor.LaxMonoidal.ε DoldKanMonoidal.zModuleDoldKanEquivalence.inverse ≫
        DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map (dgChainMapOfComplexHom f))
    have h1' :
        (Functor.LaxMonoidal.ε zModuleSimplicialForget ≫
          zModuleSimplicialForget.map
            (Functor.LaxMonoidal.ε DoldKanMonoidal.zModuleDoldKanEquivalence.inverse ≫
              DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map (dgChainMapOfComplexHom f))).app
          (op ⦋0⦌) PUnit.unit =
        ((Functor.LaxMonoidal.ε DoldKanMonoidal.zModuleDoldKanEquivalence.inverse ≫
          DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map (dgChainMapOfComplexHom f)).app
          (op ⦋0⦌)).hom (show (𝟙_ DirectZSimp).obj (op ⦋0⦌) from (1 : ℤ)) := h1
    rw [h1']
    simp only [NatTrans.comp_app, ModuleCat.comp_apply, zModuleDoldKanInverseLaxUnit_f_zero_apply_one]
    have hnat := ConcreteCategory.congr_hom
      (zModuleDoldKanInverseZeroIso_inv_naturality (dgChainMapOfComplexHom f))
      ((zModuleDoldKanInverseZeroIso (𝟙_ DirectZChain)).hom.hom (1 : ℤ))
    change (zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex L₁ L₂)).inv.hom
        (((DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.map
          (dgChainMapOfComplexHom f)).app (op ⦋0⦌)).hom
          ((zModuleDoldKanInverseZeroIso (𝟙_ DirectZChain)).hom.hom (1 : ℤ))) =
      ((dgChainMapOfComplexHom f).f 0).hom
        ((zModuleDoldKanInverseZeroIso (𝟙_ DirectZChain)).inv.hom
          ((zModuleDoldKanInverseZeroIso (𝟙_ DirectZChain)).hom.hom (1 : ℤ))) at hnat
    have hinv : (zModuleDoldKanInverseZeroIso (𝟙_ DirectZChain)).inv.hom
        ((zModuleDoldKanInverseZeroIso (𝟙_ DirectZChain)).hom.hom (1 : ℤ)) = (1 : ℤ) :=
      ConcreteCategory.congr_hom (zModuleDoldKanInverseZeroIso (𝟙_ DirectZChain)).hom_inv_id (1 : ℤ)
    rw [hinv, dgChainMapOfComplexHom_f_zero_one] at hnat
    apply (dgMappingDirectZModuleVerticesEquivBoundedMorphisms L₁ L₂).injective
    rw [Equiv.apply_symm_apply]
    change dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂
      ((zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex L₁ L₂)).inv.hom _) = f
    rw [hnat, Equiv.apply_symm_apply]
  exact hL.trans hR.symm

/-- Forgetting the `ℤ`-module structure on `dgMappingDirectZModulePostcomp K f` agrees with
enriched post-composition by `directDGMorphismOfComplexHom f` in `DirectDGSimplicialCategory`. -/
lemma dgMappingDirectZModulePostcomp_forget (K : ComplexCategory) {L₁ L₂ : ComplexCategory}
    (f : L₁ ⟶ L₂) (Δ : SimplexCategoryᵒᵖ)
    (α : (ForgetEnrichment.to SSet.{0} (directDGObject K) ⟶[SSet.{0}]
      ForgetEnrichment.to SSet.{0} (directDGObject L₁)).obj Δ) :
    (eComp SSet.{0} (ForgetEnrichment.to SSet.{0} (directDGObject K))
        (ForgetEnrichment.to SSet.{0} (directDGObject L₁))
        (ForgetEnrichment.to SSet.{0} (directDGObject L₂))).app Δ
      (α, (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).app Δ PUnit.unit) =
    (zModuleSimplicialForget.map (dgMappingDirectZModulePostcomp K f)).app Δ α := by
  -- Prove the morphism-level identity in `SSet.{0}` and evaluate at `(Δ, α)`.
  let A := dgMappingDirectZModuleChainComplex K L₁
  let B := dgMappingDirectZModuleChainComplex L₁ L₂
  let C := dgMappingDirectZModuleChainComplex K L₂
  let F := DoldKanMonoidal.zModuleDoldKanEquivalence.inverse
  let U := zModuleSimplicialForget
  have hmor :
      (ρ_ (U.obj (F.obj A))).inv ≫
        (𝟙 (U.obj (F.obj A)) ⊗ₘ ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)) ≫
        eComp SSet.{0} (ForgetEnrichment.to SSet.{0} (directDGObject K))
          (ForgetEnrichment.to SSet.{0} (directDGObject L₁))
          (ForgetEnrichment.to SSet.{0} (directDGObject L₂)) =
      U.map (dgMappingDirectZModulePostcomp K f) := by
    rw [directDG_homTo_eq_forget_map_chain f]
    -- Express `eComp` via `Functor.LaxMonoidal.μ` of `U` and `F` and braiding `β_`.
    change (ρ_ (U.obj (F.obj A))).inv ≫
        (𝟙 (U.obj (F.obj A)) ⊗ₘ
          (Functor.LaxMonoidal.ε U ≫ U.map (Functor.LaxMonoidal.ε F ≫ F.map (dgChainMapOfComplexHom f)))) ≫
        Functor.LaxMonoidal.μ U (F.obj A) (F.obj B) ≫
        U.map ((β_ (F.obj A) (F.obj B)).hom ≫ Functor.LaxMonoidal.μ F B A ≫
          F.map (dgTruncatedCompositionReversed K L₁ L₂)) =
      U.map (F.map ((λ_ A).inv ≫ (dgChainMapOfComplexHom f ⊗ₘ 𝟙 A) ≫
        dgTruncatedCompositionReversed K L₁ L₂))
    rw [← Category.comp_id (𝟙 (U.obj (F.obj A))),
      ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
    rw [← Category.assoc (𝟙 _ ⊗ₘ U.map _),
      show 𝟙 (U.obj (F.obj A)) ⊗ₘ U.map (Functor.LaxMonoidal.ε F ≫ F.map (dgChainMapOfComplexHom f)) =
        U.map (𝟙 (F.obj A)) ⊗ₘ U.map (Functor.LaxMonoidal.ε F ≫ F.map (dgChainMapOfComplexHom f)) by
          rw [U.map_id],
      Functor.LaxMonoidal.μ_natural U]
    have hru : (ρ_ (U.obj (F.obj A))).inv ≫ (𝟙 (U.obj (F.obj A)) ⊗ₘ Functor.LaxMonoidal.ε U) ≫
        Functor.LaxMonoidal.μ U (F.obj A) (𝟙_ DirectZSimp) = U.map (ρ_ (F.obj A)).inv := by
      simp [MonoidalCategory.id_tensorHom]
    have hru_assoc := reassoc_of% hru
    simp only [Category.assoc]
    rw [hru_assoc]
    simp only [← U.map_comp]
    congr 1
    -- Now inside `DirectZSimp`: use `β_` to turn `ρ_` into `λ_`, then `left_unitality` of `F`.
    have hbraid :
        (ρ_ (F.obj A)).inv ≫ (𝟙 (F.obj A) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map (dgChainMapOfComplexHom f))) ≫
          (β_ (F.obj A) (F.obj B)).hom =
        (λ_ (F.obj A)).inv ≫ ((Functor.LaxMonoidal.ε F ≫ F.map (dgChainMapOfComplexHom f)) ⊗ₘ 𝟙 (F.obj A)) := by
      have hru_braid : (ρ_ (F.obj A)).inv ≫ (β_ (F.obj A) (𝟙_ DirectZSimp)).hom = (λ_ (F.obj A)).inv := by
        ext Δ x
        rfl
      rw [BraidedCategory.braiding_naturality, ← Category.assoc (ρ_ _).inv, hru_braid]
    have hbraid_assoc := reassoc_of% hbraid
    rw [hbraid_assoc]
    rw [← Category.comp_id (𝟙 (F.obj A)), ← MonoidalCategory.tensorHom_comp_tensorHom,
      Category.assoc, ← Category.assoc (F.map _ ⊗ₘ _),
      show F.map (dgChainMapOfComplexHom f) ⊗ₘ 𝟙 (F.obj A) =
        F.map (dgChainMapOfComplexHom f) ⊗ₘ F.map (𝟙 A) by rw [F.map_id],
      Functor.LaxMonoidal.μ_natural F,
      Category.assoc]
    have hlu : (λ_ (F.obj A)).inv ≫ (Functor.LaxMonoidal.ε F ⊗ₘ 𝟙 (F.obj A)) ≫
        Functor.LaxMonoidal.μ F (𝟙_ DirectZChain) A = F.map (λ_ A).inv := by
      simp [MonoidalCategory.tensorHom_id]
    have hlu_assoc := reassoc_of% hlu
    rw [hlu_assoc]
    simp only [← F.map_comp]
  exact congrArg (fun (φ : U.obj (F.obj A) ⟶ U.obj (F.obj C)) ↦ (φ.app Δ : _ → _) α) hmor

private lemma directZChain_leftUnitor_inv_f (X : DirectZChain) (n : ℕ) (x : X.X n) :
    ((λ_ X).inv.f n) x =
      HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) X 0 n n (Nat.zero_add n)
        ((1 : ℤ) ⊗ₜ[ℤ] x) := by
  change ((HomologicalComplex.leftUnitor' X).inv n) x = _
  rw [HomologicalComplex.leftUnitor'_inv]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ChainComplex.single₀ObjXSelf, Iso.refl_inv]
  change (HomologicalComplex.ιTensorObj (𝟙_ DirectZChain) X 0 n n (Nat.zero_add n))
    ((𝟙 ((𝟙_ DirectZChain).X 0) ▷ X.X n) ((1 : ℤ) ⊗ₜ[ℤ] x)) = _
  rw [MonoidalCategory.id_whiskerRight]
  rfl

private lemma mapΓ₀Iso_naturality {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasFiniteCoproducts C] [HasFiniteCoproducts D]
    (F : C ⥤ D) [F.Additive] {X Y : ChainComplex C ℕ} (φ : X ⟶ Y) :
    (mapΓ₀Iso F X).hom ≫ Γ₀.map ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) =
      Functor.whiskerRight (Γ₀.map φ) F ≫ (mapΓ₀Iso F Y).hom := by
  ext Δ
  apply (cancel_epi ((mapΓ₀Iso F X).inv.app Δ)).1
  simp only [NatTrans.comp_app]
  rw [← NatTrans.comp_app_assoc, Iso.inv_hom_id, NatTrans.id_app, Category.id_comp]
  apply (cancel_mono ((mapΓ₀Iso F Y).inv.app Δ)).1
  simp only [Category.assoc]
  rw [← NatTrans.comp_app (mapΓ₀Iso F Y).hom, Iso.hom_inv_id, NatTrans.id_app, Category.comp_id]
  apply (Γ₀.splitting ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj X)).hom_ext'
  intro A
  dsimp [mapΓ₀Iso]
  erw [Γ₀.map_app, (Γ₀.splitting _).ι_desc_assoc, Category.assoc, (Γ₀.splitting _).ι_desc,
    (Γ₀.splitting _).ι_desc_assoc, Γ₀.map_app]
  change F.map (φ.f (unop A.1).len) ≫ F.map (((Γ₀.splitting Y).cofan Δ).inj A) =
    F.map (((Γ₀.splitting X).cofan Δ).inj A) ≫
      F.map ((Γ₀.splitting X).desc Δ fun B ↦ φ.f (unop B.1).len ≫ ((Γ₀.splitting Y).cofan Δ).inj B)
  erw [← F.map_comp, ← F.map_comp, (Γ₀.splitting X).ι_desc]; rfl

private lemma boundaryLE_embeddingDownNat_iff_local (n : ℕ) :
    ComplexShape.embeddingDownNat.BoundaryLE n ↔ n = 0 := by
  simpa [ComplexShape.embeddingDownNat, ComplexShape.embeddingUpIntLE] using
    ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 n

private lemma dgMappingDirectZModule_zeroEquiv_symm_toRestriction
    {K L : ComplexCategory} (f : K ⟶ L) :
    (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction ComplexShape.embeddingDownNat).f 0)
        ((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L).symm f) =
      CochainComplex.HomComplex.Cochain.ofHom f.hom := by
  let x := (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L).symm f
  let x' := (dgMappingZModuleChainComplexIsoDirect K L).inv.f 0 x
  have hx' : (dgMappingZModuleChainComplexIsoDirect K L).hom.f 0 x' = x :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (dgMappingZModuleChainComplexIsoDirect K L).inv_hom_id 0) x
  have hf : dgMappingZModuleChainComplexZeroEquivBoundedHom K L x' = f :=
    Equiv.apply_symm_apply (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L) f
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro p
  have hz := dgMappingZModuleZeroCochain_f_eq_boundedHom K L x' p
  rw [hf] at hz
  change ((((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
      ComplexShape.embeddingDownNat).f 0) x).v p p (add_zero p) = f.hom.f p
  rw [← hx']
  exact hz

private lemma dgPathChainComplex_homIso_toRestriction_zero (K L : ComplexCategory) (g : K ⟶ L) :
    (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction ComplexShape.embeddingDownNat).f 0)
        (((dgPathChainComplex_homIso K L).hom.f 0) g) =
      CochainComplex.HomComplex.Cochain.ofHom g.hom := by
  let H := dgHomZModuleCochainComplex K L
  have hb : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
    (boundaryLE_embeddingDownNat_iff_local 0).2 rfl
  have htr0 : (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f 0 =
      (H.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb).hom ≫ H.iCycles 0 := by
    dsimp [HomologicalComplex.truncLE'ToRestriction]
    have h0 : ComplexShape.embeddingDownNat.op.f 0 = (0 : ℤ) := rfl
    have hb' : ComplexShape.embeddingDownNat.op.BoundaryGE 0 := by
      simpa [ComplexShape.embeddingDownNat, ComplexShape.embeddingUpIntLE] using
        (ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 0).2 rfl
    rw [(H.op).restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv
      ComplexShape.embeddingDownNat.op h0 hb']
    dsimp [HomologicalComplex.restrictionXIso]
    erw [Category.comp_id]
    change ((H.op).truncGE'XIsoOpcycles ComplexShape.embeddingDownNat.op h0 hb').inv.unop ≫
        ((H.op).pOpcycles 0).unop =
      (((H.op).truncGE'XIsoOpcycles ComplexShape.embeddingDownNat.op h0 hb').inv.unop ≫
        (H.opcyclesOpIso 0).inv.unop) ≫ H.iCycles 0
    rw [Category.assoc]
    refine congrArg (((H.op).truncGE'XIsoOpcycles ComplexShape.embeddingDownNat.op h0 hb').inv.unop ≫ ·) ?_
    dsimp only [HomologicalComplex.cycles]
    have hp : (H.opcyclesOpIso 0).hom.unop ≫ ((H.op).pOpcycles 0).unop = H.iCycles 0 := by
      dsimp [HomologicalComplex.opcyclesOpIso, HomologicalComplex.pOpcycles,
        HomologicalComplex.iCycles]
      exact congrArg Quiver.Hom.unop (H.sc 0).op_pOpcycles_opcyclesOpIso_hom
    apply (cancel_epi (H.opcyclesOpIso 0).hom.unop).1
    have hcancel : (H.opcyclesOpIso 0).hom.unop ≫ (H.opcyclesOpIso 0).inv.unop = 𝟙 _ :=
      (H.opcyclesOpIso 0).unop.hom_inv_id
    calc
      (H.opcyclesOpIso 0).hom.unop ≫ ((H.op).pOpcycles 0).unop = H.iCycles 0 := hp
      _ = ((H.opcyclesOpIso 0).hom.unop ≫ (H.opcyclesOpIso 0).inv.unop) ≫ H.iCycles 0 := by
        rw [hcancel, Category.id_comp]
      _ = (H.opcyclesOpIso 0).hom.unop ≫ ((H.opcyclesOpIso 0).inv.unop ≫ H.iCycles 0) :=
        Category.assoc _ _ _
  have hcomp : (dgPathChainComplex_homIso K L).hom.f 0 ≫
      (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f 0 =
      (dgHomToCyclesZeroIso K L).hom ≫ H.iCycles 0 := by
    rw [htr0]
    change ((dgHomToCyclesZeroIso K L).hom ≫
      (H.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb).inv) ≫
      (H.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb).hom ≫ H.iCycles 0 = _
    erw [Category.assoc, Iso.inv_hom_id_assoc]
  have hg := ConcreteCategory.congr_hom hcomp g
  change (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f 0
      (((dgPathChainComplex_homIso K L).hom.f 0) g) =
    H.iCycles 0 ((dgHomToCyclesZeroIso K L).hom g) at hg
  rw [hg]
  have hcyc : (dgHomToCyclesZeroIso K L).hom ≫ H.iCycles 0 =
      ModuleCat.ofHom
        { toFun := fun f : K ⟶ L ↦ CochainComplex.HomComplex.Cochain.ofHom f.hom
          map_add' := fun f₁ f₂ ↦ by
            apply CochainComplex.HomComplex.Cochain.ext₀; intro p
            simp [CochainComplex.HomComplex.Cochain.ofHom]; rfl
          map_smul' := fun n f ↦ by
            apply CochainComplex.HomComplex.Cochain.ext₀; intro p
            simp [CochainComplex.HomComplex.Cochain.ofHom]
            change (n • f).hom.f p = n • (f.hom.f p); rfl } := by
    dsimp [dgHomToCyclesZeroIso]
    exact H.liftCycles_i _ 1 (by simp) _
  exact ConcreteCategory.congr_hom hcyc g

private lemma dgPathChainComplex_homIso_toRestriction_succ (K L : ComplexCategory) (r : ℕ)
    (g : K ⟶ dgDiscShift L (r + 1)) :
    (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction ComplexShape.embeddingDownNat).f (r + 1))
        (((dgPathChainComplex_homIso K L).hom.f (r + 1)) g) =
      (dgDiscShiftHomModuleIso K L (r + 1)).hom g := by
  let H := dgHomZModuleCochainComplex K L
  have hn : ¬ ComplexShape.embeddingDownNat.BoundaryLE (r + 1) := fun h ↦
    Nat.succ_ne_zero r ((boundaryLE_embeddingDownNat_iff_local (r + 1)).1 h)
  have htr : (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f (r + 1) =
      (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn).hom := by
    dsimp [HomologicalComplex.truncLE'ToRestriction]
    have hn' : ¬ ComplexShape.embeddingDownNat.op.BoundaryGE (r + 1) := by simpa using hn
    rw [(H.op).restrictionToTruncGE'_f_eq_iso_hom_iso_inv
      ComplexShape.embeddingDownNat.op rfl hn']
    dsimp [HomologicalComplex.restrictionXIso, HomologicalComplex.truncLE'XIso]
    erw [Category.comp_id]
    rfl
  have hcomp : (dgPathChainComplex_homIso K L).hom.f (r + 1) ≫
      (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f (r + 1) =
      (dgDiscShiftHomModuleIso K L (r + 1)).hom := by
    rw [htr]
    change ((dgDiscShiftHomModuleIso K L (r + 1)).hom ≫
      (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn).inv) ≫
      (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn).hom = _
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom hcomp g

private lemma dgPathChainComplex_homIso_natural_postcomp (K : ComplexCategory)
    {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    (dgPathChainComplex_homIso K L₁).hom ≫ dgMappingDirectZModuleChainPostcomp K f =
      ((coyonedaZModule K).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (dgPathChainComplex.map f) ≫ (dgPathChainComplex_homIso K L₂).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_mono (((dgHomZModuleCochainComplex K L₂).truncLE'ToRestriction
    ComplexShape.embeddingDownNat).f n)).1
  apply ModuleCat.hom_ext
  ext g
  -- LHS: compute post-composition via `dgTruncatedCompositionToCochain_tmul`.
  have hlhs :
      (((dgHomZModuleCochainComplex K L₂).truncLE'ToRestriction ComplexShape.embeddingDownNat).f n)
        ((dgMappingDirectZModuleChainPostcomp K f).f n
          (((dgPathChainComplex_homIso K L₁).hom.f n) g)) =
      ((((dgHomZModuleCochainComplex K L₁).truncLE'ToRestriction ComplexShape.embeddingDownNat).f n)
        (((dgPathChainComplex_homIso K L₁).hom.f n) g)).comp
        (CochainComplex.HomComplex.Cochain.ofHom f.hom) (by
          dsimp [ComplexShape.embeddingDownNat, ComplexShape.embeddingUpIntLE]; omega) := by
    unfold dgMappingDirectZModuleChainPostcomp
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    rw [directZChain_leftUnitor_inv_f]
    have hι := GradedObject.Monoidal.ι_tensorHom
      (dgChainMapOfComplexHom f).f
      (𝟙 ((dgMappingDirectZModuleChainComplex K L₁).X : GradedObject ℕ (ModuleCat ℤ)))
      0 n n (Nat.zero_add n)
    have hιg := ConcreteCategory.congr_hom hι
      ((1 : ℤ) ⊗ₜ[ℤ] (((dgPathChainComplex_homIso K L₁).hom.f n) g))
    change ((dgChainMapOfComplexHom f ⊗ₘ 𝟙 (dgMappingDirectZModuleChainComplex K L₁)).f n)
        (HomologicalComplex.ιTensorObj (𝟙_ DirectZChain)
          (dgMappingDirectZModuleChainComplex K L₁) 0 n n (Nat.zero_add n)
          ((1 : ℤ) ⊗ₜ[ℤ] (((dgPathChainComplex_homIso K L₁).hom.f n) g))) =
      HomologicalComplex.ιTensorObj (dgMappingDirectZModuleChainComplex L₁ L₂)
        (dgMappingDirectZModuleChainComplex K L₁) 0 n n (Nat.zero_add n)
        (((dgChainMapOfComplexHom f).f 0 (1 : ℤ)) ⊗ₜ[ℤ]
          (((dgPathChainComplex_homIso K L₁).hom.f n) g)) at hιg
    rw [hιg, dgChainMapOfComplexHom_f_zero_one]
    have htr := ConcreteCategory.congr_hom
      (dgTruncatedCompositionDegreeReversed_toRestriction K L₁ L₂ n)
      (HomologicalComplex.ιTensorObj (dgMappingDirectZModuleChainComplex L₁ L₂)
        (dgMappingDirectZModuleChainComplex K L₁) 0 n n (Nat.zero_add n)
        (((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂).symm f) ⊗ₜ[ℤ]
          (((dgPathChainComplex_homIso K L₁).hom.f n) g)))
    change (((dgHomZModuleCochainComplex K L₂).truncLE'ToRestriction ComplexShape.embeddingDownNat).f n)
        (((dgTruncatedCompositionReversed K L₁ L₂).f n) _) =
      dgTruncatedCompositionToRestrictionDegree K L₁ L₂ n _ at htr
    rw [htr]
    have hdesc := ConcreteCategory.congr_hom
      (HomologicalComplex.ι_mapBifunctorDesc
        (K₁ := dgMappingDirectZModuleChainComplex L₁ L₂)
        (K₂ := dgMappingDirectZModuleChainComplex K L₁)
        (F := curriedTensor (ModuleCat ℤ)) (c := ComplexShape.down ℕ)
        (fun _ _ h ↦ dgTruncatedCompositionToCochain K L₁ L₂ h) 0 n (Nat.zero_add n))
      (((dgMappingDirectZModuleChainComplexZeroEquivBoundedHom L₁ L₂).symm f) ⊗ₜ[ℤ]
        (((dgPathChainComplex_homIso K L₁).hom.f n) g))
    change dgTruncatedCompositionToRestrictionDegree K L₁ L₂ n _ =
      dgTruncatedCompositionToCochain K L₁ L₂ (Nat.zero_add n) _ at hdesc
    erw [hdesc, dgTruncatedCompositionToCochain_tmul]
    congr 1
    exact dgMappingDirectZModule_zeroEquiv_symm_toRestriction f
  change (((dgHomZModuleCochainComplex K L₂).truncLE'ToRestriction ComplexShape.embeddingDownNat).f n)
      ((dgMappingDirectZModuleChainPostcomp K f).f n
        (((dgPathChainComplex_homIso K L₁).hom.f n) g)) =
    (((dgHomZModuleCochainComplex K L₂).truncLE'ToRestriction ComplexShape.embeddingDownNat).f n)
      (((dgPathChainComplex_homIso K L₂).hom.f n)
        (g ≫ (dgPathChainComplex.map f).f n))
  rw [hlhs]
  cases n with
  | zero =>
      erw [dgPathChainComplex_homIso_toRestriction_zero, dgPathChainComplex_homIso_toRestriction_zero]
      apply CochainComplex.HomComplex.Cochain.ext₀
      intro p
      erw [CochainComplex.HomComplex.Cochain.comp_v _ _ _ p p p (add_zero p) (add_zero p)]
      simp only [CochainComplex.HomComplex.Cochain.ofHom_v]
      rfl
  | succ r =>
      erw [dgPathChainComplex_homIso_toRestriction_succ, dgPathChainComplex_homIso_toRestriction_succ]
      apply CochainComplex.HomComplex.Cochain.ext
      intro p q hpq
      have hpq' : p + (-(r + 1 : ℕ) : ℤ) = q := hpq
      erw [CochainComplex.HomComplex.Cochain.comp_v _ _ _ p q q hpq' (add_zero q)]
      simp only [CochainComplex.HomComplex.Cochain.ofHom_v]
      change (g.hom.f p ≫ biprod.fst ≫ eqToHom _) ≫ f.hom.f q =
        (g.hom.f p ≫ ((dgPathChainComplex.map f).f (r + 1)).hom.f p) ≫ biprod.fst ≫ eqToHom _
      dsimp [dgPathChainComplex, dgPathChainComplexObjMap, dgDiscShift, dgDiscShiftMap,
        dgDiscShiftCochainMap]
      have hq : p - ((r : ℤ) + 1) = q := by omega
      subst hq
      simp only [eqToHom_refl]
      erw [Category.comp_id, Category.comp_id]
      erw [Category.assoc, Category.assoc, biprod.map_fst]; rfl

/-- Naturality of `dgPathSimp_homZModuleIso` with respect to post-composition in `L`. -/
lemma dgPathSimp_homZModuleIso_natural_postcomp (K : ComplexCategory)
    {L₁ L₂ : ComplexCategory} (f : L₁ ⟶ L₂) :
    (dgPathSimp_homZModuleIso K L₁).hom ≫ dgMappingDirectZModulePostcomp K f =
      dgPathSimpHomZModulePostcomp K f ≫ (dgPathSimp_homZModuleIso K L₂).hom := by
  change (mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L₁)).hom ≫
      Γ₀.map (dgPathChainComplex_homIso K L₁).hom ≫
      Γ₀.map (dgMappingDirectZModuleChainPostcomp K f) =
    dgPathSimpHomZModulePostcomp K f ≫
      (mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L₂)).hom ≫
      Γ₀.map (dgPathChainComplex_homIso K L₂).hom
  erw [← Γ₀.map_comp, dgPathChainComplex_homIso_natural_postcomp K f, Γ₀.map_comp]
  erw [← Category.assoc]
  have hnat := mapΓ₀Iso_naturality (coyonedaZModule K) (dgPathChainComplex.map f)
  have hwhisk : Functor.whiskerRight (Γ₀.map (dgPathChainComplex.map f)) (coyonedaZModule K) =
      dgPathSimpHomZModulePostcomp K f := rfl
  rw [hwhisk] at hnat
  erw [hnat, Category.assoc]

/-- Evaluating `dgPathSimp_homSSetIso K L` on the augmented morphism `f ≫ (dgPathSimpAug Δ).app L`
recovers the degenerate simplex `ForgetEnrichment.homTo SSet (directDGMorphismOfComplexHom f)`. -/
lemma dgPathSimp_homSSetIso_aug {K L : ComplexCategory} (f : K ⟶ L) (Δ : SimplexCategoryᵒᵖ) :
    (dgPathSimp_homSSetIso K L).hom.app Δ (f ≫ (dgPathSimpAug Δ).app L) =
      (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).app Δ PUnit.unit := by
  cases Δ with
  | op Δ =>
  -- First reduce from arbitrary `Δ` to `Δ = op ⦋0⦌` using `dgPathSimpAug_natural_simplex`.
  have h0 :
      (dgPathSimp_homSSetIso K L).hom.app (op ⦋0⦌) (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L) =
        (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).app (op ⦋0⦌)
          PUnit.unit := by
    have hR : (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).app (op ⦋0⦌)
        PUnit.unit = (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).symm f := by
      apply (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).injective
      rw [Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply
        (directDGToComplexHomEquiv (directDGObject K) (directDGObject L)) f
    rw [hR]
    apply (dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L).injective
    rw [Equiv.apply_symm_apply]
    -- Unfold `dgPathSimp_homSSetIso` at `op ⦋0⦌`: `mapΓ₀Iso` on the `0`-summand followed by `Γ₀.map`.
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      apply SimplexCategory.Hom.ext
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    have hmapΓ' : ((mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L)).inv.app (op ⦋0⦌))
        (((Γ₀.splitting (((coyonedaZModule K).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (dgPathChainComplex.obj L))).cofan (op ⦋0⦌)).inj
          (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) f) =
        f ≫ (dgPathSimpAug (op ⦋0⦌)).app L := by
      let FK := ((coyonedaZModule K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (dgPathChainComplex.obj L)
      have hι := (Γ₀.splitting FK).ι_desc (op ⦋0⦌)
        (fun A ↦ (coyonedaZModule K).map
          (((Γ₀.splitting (dgPathChainComplex.obj L)).cofan (op ⦋0⦌)).inj A))
        (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))
      have hιf := ConcreteCategory.congr_hom hι (show (Γ₀.splitting FK).N 0 from f)
      change ((mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L)).inv.app (op ⦋0⦌))
        (((Γ₀.splitting FK).cofan (op ⦋0⦌)).inj (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) f) =
        f ≫ ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan (op ⦋0⦌)).inj
          (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) at hιf
      refine hιf.trans ?_
      have hidx : SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌) = dgPathZeroIndex (op ⦋0⦌) := by
        dsimp only [SimplicialObject.Splitting.IndexSet.id, dgPathZeroIndex,
          SimplicialObject.Splitting.IndexSet.mk]
        congr 1
        exact Subtype.ext hconst.symm
      have haug0 :
          ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan (op ⦋0⦌)).inj
              (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) =
            (dgPathSimpAug (op ⦋0⦌)).app L := by
        have hheq : ∀ (A B : SimplicialObject.Splitting.IndexSet (op ⦋0⦌)), A = B →
            ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan (op ⦋0⦌)).inj A ≍
              ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan (op ⦋0⦌)).inj B := by
          rintro A _ rfl; rfl
        exact eq_of_heq (hheq _ _ hidx)
      exact congrArg (f ≫ ·) haug0
    have hmapΓ_hom : ((mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L)).hom.app (op ⦋0⦌))
        (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L) =
        ((Γ₀.splitting (((coyonedaZModule K).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (dgPathChainComplex.obj L))).cofan (op ⦋0⦌)).inj
          (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) f := by
      erw [← hmapΓ']
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L)).inv_hom_id
          (op ⦋0⦌)) _
    have hval : (dgPathSimp_homSSetIso K L).hom.app (op ⦋0⦌) (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L) =
        (zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).hom
          (((dgPathChainComplex_homIso K L).hom.f 0) f) := by
      change (Γ₀.map (dgPathChainComplex_homIso K L).hom).app (op ⦋0⦌)
        (((mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L)).hom.app (op ⦋0⦌))
          (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L)) = _
      erw [hmapΓ_hom]
      let FK := ((coyonedaZModule K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (dgPathChainComplex.obj L)
      have hι := (Γ₀.splitting FK).ι_desc (op ⦋0⦌)
        (fun A ↦ ((dgPathChainComplex_homIso K L).hom.f A.1.unop.len) ≫
          ((Γ₀.splitting (dgMappingDirectZModuleChainComplex K L)).cofan (op ⦋0⦌)).inj A)
        (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))
      have hιf := ConcreteCategory.congr_hom hι (show (Γ₀.splitting FK).N 0 from f)
      change (Γ₀.map (dgPathChainComplex_homIso K L).hom).app (op ⦋0⦌) _ =
        ((Γ₀.splitting (dgMappingDirectZModuleChainComplex K L)).cofan (op ⦋0⦌)).inj
          (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) (((dgPathChainComplex_homIso K L).hom.f 0) f) at hιf
      erw [hιf]
      change _ = (Γ₀.splitting (dgMappingDirectZModuleChainComplex K L)).ι 0
        (((dgPathChainComplex_homIso K L).hom.f 0) f)
      rw [← (Γ₀.splitting (dgMappingDirectZModuleChainComplex K L)).cofan_inj_id 0]
      rfl
    rw [hval]
    change dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L
      ((zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).inv
        ((zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).hom
          (((dgPathChainComplex_homIso K L).hom.f 0) f))) = f
    have hinv := ConcreteCategory.congr_hom
      (zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).hom_inv_id
      (((dgPathChainComplex_homIso K L).hom.f 0) f)
    change (zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).inv
        ((zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).hom _) = _ at hinv
    rw [hinv]
    apply (dgMappingDirectZModuleChainComplexZeroEquivBoundedHom K L).symm.injective
    rw [Equiv.symm_apply_apply]
    have hinj := (ModuleCat.mono_iff_injective
      (((dgHomZModuleCochainComplex K L).truncLE'ToRestriction
        ComplexShape.embeddingDownNat).f 0)).mp inferInstance
    apply hinj
    exact (dgPathChainComplex_homIso_toRestriction_zero K L f).trans
      (dgMappingDirectZModule_zeroEquiv_symm_toRestriction f).symm
  have haug := dgPathSimpAug_natural_simplex (SimplexCategory.const Δ ⦋0⦌ 0).op L
  have hnat1 :
      (dgPathSimp_homSSetIso K L).hom.app (op Δ)
        (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L ≫
          (dgPathSimp.map (SimplexCategory.const Δ ⦋0⦌ 0).op).app L) =
      (dgMappingDirectZModuleSSet K L).map (SimplexCategory.const Δ ⦋0⦌ 0).op
        ((dgPathSimp_homSSetIso K L).hom.app (op ⦋0⦌) (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L)) := by
    have h := congrArg (fun (φ : (dgPathSimpHomSSet K L).obj (op ⦋0⦌) ⟶
        (dgMappingDirectZModuleSSet K L).obj (op Δ)) ↦
      φ (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L))
      ((dgPathSimp_homSSetIso K L).hom.naturality (SimplexCategory.const Δ ⦋0⦌ 0).op)
    change (dgPathSimp_homSSetIso K L).hom.app (op Δ)
        ((f ≫ (dgPathSimpAug (op ⦋0⦌)).app L) ≫
          (dgPathSimp.map (SimplexCategory.const Δ ⦋0⦌ 0).op).app L) =
      (dgMappingDirectZModuleSSet K L).map (SimplexCategory.const Δ ⦋0⦌ 0).op
        ((dgPathSimp_homSSetIso K L).hom.app (op ⦋0⦌) (f ≫ (dgPathSimpAug (op ⦋0⦌)).app L)) at h
    erw [Category.assoc] at h
    exact h
  have hnat2 :
      (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).app (op Δ) PUnit.unit =
      (dgMappingDirectZModuleSSet K L).map (SimplexCategory.const Δ ⦋0⦌ 0).op
        ((ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).app (op ⦋0⦌) PUnit.unit) :=
    congrArg (fun (φ : (𝟙_ SSet.{0}).obj (op ⦋0⦌) ⟶ (dgMappingDirectZModuleSSet K L).obj (op Δ)) ↦
      φ PUnit.unit)
      ((ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f)).naturality
        (SimplexCategory.const Δ ⦋0⦌ 0).op)
  erw [haug] at hnat1
  rw [hnat1, h0, ← hnat2]

end DirectDGPostcompositionAndAugmentation

/-!
## Section 2: The Fiberwise Comparison `dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K`
-/

section DGPathFiberwiseComparisonMap

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open MetrizableBoundedComplexes CoherentNerveMappingComparison
open Opposite Simplicial
open scoped Simplicial

/-- The positive vertices (strictly greater than `0`) visited by a path in
`SimplicialThickening (ULift.{0} (Fin (n + 2)))`. -/
private def thickeningPosVertices {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (q : i ⟶ j) : Finset (Fin (n + 2)) := by
  classical
  exact Finset.univ.filter fun t ↦ ULift.up t ∈ q.I ∧ (0 : Fin (n + 2)) < t

private lemma thickeningPosVertices_nonempty {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hj : (0 : Fin (n + 2)) < j.as.down) (q : i ⟶ j) :
    (thickeningPosVertices q).Nonempty := by
  classical
  refine ⟨j.as.down, ?_⟩
  simp only [thickeningPosVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨q.right, hj⟩

/-- The first positive vertex `μ(q) ∈ Fin (n + 1)` (shifted down by `1`) of a thick path
ending at a positive vertex `j.as.down > 0`. -/
private def thickeningPathFirstPos {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hj : (0 : Fin (n + 2)) < j.as.down) (q : i ⟶ j) : Fin (n + 1) :=
  ((thickeningPosVertices q).min' (thickeningPosVertices_nonempty hj q)).pred
    (Fin.ne_of_gt (by
      classical
      have hmem := Finset.min'_mem (thickeningPosVertices q) (thickeningPosVertices_nonempty hj q)
      simp only [thickeningPosVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.2))

private lemma thickeningPathFirstPos_succ_mem {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hj : (0 : Fin (n + 2)) < j.as.down) (q : i ⟶ j) :
    ULift.up (thickeningPathFirstPos hj q).succ ∈ q.I := by
  classical
  have hmem := Finset.min'_mem (thickeningPosVertices q) (thickeningPosVertices_nonempty hj q)
  have hmem' : ULift.up ((thickeningPosVertices q).min' (thickeningPosVertices_nonempty hj q)) ∈ q.I ∧
      (0 : Fin (n + 2)) < (thickeningPosVertices q).min' (thickeningPosVertices_nonempty hj q) := by
    simpa only [thickeningPosVertices, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hsucc : (thickeningPathFirstPos hj q).succ =
      (thickeningPosVertices q).min' (thickeningPosVertices_nonempty hj q) :=
    Fin.succ_pred _ _
  rw [hsucc]
  exact hmem'.1

private lemma thickeningPathFirstPos_le_of_mem {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hj : (0 : Fin (n + 2)) < j.as.down) (q : i ⟶ j) {t : Fin (n + 1)}
    (ht : ULift.up t.succ ∈ q.I) :
    thickeningPathFirstPos hj q ≤ t := by
  classical
  have hle : (thickeningPosVertices q).min' (thickeningPosVertices_nonempty hj q) ≤ t.succ := by
    apply Finset.min'_le
    simp only [thickeningPosVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht, Fin.succ_pos t⟩
  have hle' : (thickeningPathFirstPos hj q).succ ≤ t.succ := by
    simpa only [thickeningPathFirstPos, Fin.succ_pred] using hle
  exact Fin.succ_le_succ_iff.mp hle'

private lemma thickeningPathFirstPos_antitone {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hj : (0 : Fin (n + 2)) < j.as.down) {q₁ q₂ : i ⟶ j} (h : q₁ ⟶ q₂) :
    thickeningPathFirstPos hj q₂ ≤ thickeningPathFirstPos hj q₁ :=
  thickeningPathFirstPos_le_of_mem hj q₂ (h.1.1.1 (thickeningPathFirstPos_succ_mem hj q₁))

private lemma thickeningPathFirstPos_comp {n : ℕ}
    {a i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hi : (0 : Fin (n + 2)) < i.as.down) (hj : (0 : Fin (n + 2)) < j.as.down)
    (q₁ : a ⟶ i) (q₂ : i ⟶ j) :
    thickeningPathFirstPos hj (q₁ ≫ q₂) = thickeningPathFirstPos hi q₁ := by
  apply le_antisymm
  · apply thickeningPathFirstPos_le_of_mem hj (q₁ ≫ q₂)
    exact Or.inl (thickeningPathFirstPos_succ_mem hi q₁)
  · have hmem := thickeningPathFirstPos_succ_mem hj (q₁ ≫ q₂)
    rcases hmem with h1 | h2
    · exact thickeningPathFirstPos_le_of_mem hi q₁ h1
    · have hle_i : i.as ≤ ULift.up (thickeningPathFirstPos hj (q₁ ≫ q₂)).succ :=
        q₂.left_le _ h2
      have hi_mem : ULift.up (i.as.down.pred (Fin.ne_of_gt hi)).succ ∈ q₁.I := by
        simpa only [Fin.succ_pred] using q₁.right
      have hq1_le : thickeningPathFirstPos hi q₁ ≤ i.as.down.pred (Fin.ne_of_gt hi) :=
        thickeningPathFirstPos_le_of_mem hi q₁ hi_mem
      have h1 : (thickeningPathFirstPos hi q₁).succ ≤ i.as.down := by
        have := Fin.succ_le_succ_iff.mpr hq1_le
        simpa only [Fin.succ_pred] using this
      exact Fin.succ_le_succ_iff.mp (h1.trans hle_i)

private lemma initialAdjoinHom_zero {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    (initialAdjoinHom φ).toOrderHom (0 : Fin (m + 2)) = 0 := rfl

private lemma initialAdjoinHom_succ {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (t : Fin (m + 1)) :
    (initialAdjoinHom φ).toOrderHom t.succ = (φ.toOrderHom t).succ := rfl

private lemma thickeningPathFirstPos_functorMap {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (m + 2)))}
    (hj : (0 : Fin (m + 2)) < j.as.down) (q : i ⟶ j) :
    let φ' : ULift.{0} (Fin (m + 2)) →o ULift.{0} (Fin (n + 2)) :=
      OrderHom.uliftMap (initialAdjoinHom φ).toOrderHom
    have hj' : (0 : Fin (n + 2)) <
        ((CategoryTheory.SimplicialThickening.functor φ').obj j).as.down := by
      have hsucc : j.as.down = (j.as.down.pred (Fin.ne_of_gt hj)).succ := (Fin.succ_pred _ _).symm
      change (0 : Fin (n + 2)) < (initialAdjoinHom φ).toOrderHom j.as.down
      rw [hsucc, initialAdjoinHom_succ]
      exact Fin.succ_pos _
    thickeningPathFirstPos hj' ((CategoryTheory.SimplicialThickening.functorMap φ' i j).obj q) =
      φ.toOrderHom (thickeningPathFirstPos hj q) := by
  intro φ' hj'
  apply le_antisymm
  · apply thickeningPathFirstPos_le_of_mem hj'
    refine ⟨ULift.up (thickeningPathFirstPos hj q).succ, thickeningPathFirstPos_succ_mem hj q, ?_⟩
    rfl
  · have hmem := thickeningPathFirstPos_succ_mem hj'
      ((CategoryTheory.SimplicialThickening.functorMap φ' i j).obj q)
    rcases hmem with ⟨u, hu, hfu⟩
    cases u with
    | up u =>
      refine Fin.cases (fun _ hft ↦ ?_) (fun t ht hft ↦ ?_) u hu hfu
      · exfalso
        have h0 : (0 : Fin (n + 2)) = (thickeningPathFirstPos hj' _).succ :=
          congrArg ULift.down hft
        exact (Fin.succ_ne_zero _ h0.symm).elim
      · have hle : thickeningPathFirstPos hj q ≤ t :=
          thickeningPathFirstPos_le_of_mem hj q ht
        have hval : (φ.toOrderHom t).succ = (thickeningPathFirstPos hj' _).succ :=
          congrArg ULift.down hft
        have ht' : φ.toOrderHom t = thickeningPathFirstPos hj' _ := Fin.succ_injective _ hval
        rw [← ht']
        exact φ.toOrderHom.monotone hle

/-- For a `k`-simplex `p` of `nerve (i ⟶ j)` (with `0 < j.as.down`), the order-preserving map
`θ_p : ⦋k⦌ ⟶ ⦋n⦌` sending `r ↦ (μ(p.obj r)).rev`. -/
private def thickeningPathOrderHom {n k : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hj : (0 : Fin (n + 2)) < j.as.down)
    (p : (CategoryTheory.nerve (i ⟶ j)).obj (op ⦋k⦌)) :
    ⦋k⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun r ↦ (thickeningPathFirstPos hj (p.obj r)).rev
      monotone' := fun _ _ hr ↦
        Fin.rev_le_rev.mpr (thickeningPathFirstPos_antitone hj (p.map (homOfLE hr))) }

private lemma thickeningPathOrderHom_map {n k₁ k₂ : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hj : (0 : Fin (n + 2)) < j.as.down)
    (p : (CategoryTheory.nerve (i ⟶ j)).obj (op ⦋k₁⦌)) (η : ⦋k₂⦌ ⟶ ⦋k₁⦌) :
    thickeningPathOrderHom hj ((CategoryTheory.nerve (i ⟶ j)).map η.op p) =
      η ≫ thickeningPathOrderHom hj p := by
  apply SimplexCategory.Hom.ext
  ext r
  rfl

private lemma thickeningPathOrderHom_comp {n k : ℕ}
    {a i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (hi : (0 : Fin (n + 2)) < i.as.down) (hj : (0 : Fin (n + 2)) < j.as.down)
    (p₁ : (CategoryTheory.nerve (a ⟶ i)).obj (op ⦋k⦌))
    (p₂ : (CategoryTheory.nerve (i ⟶ j)).obj (op ⦋k⦌)) :
    thickeningPathOrderHom hj
        ((eComp SSet.{0} a i j).app (op ⦋k⦌) (p₁, p₂)) =
      thickeningPathOrderHom hi p₁ := by
  apply SimplexCategory.Hom.ext
  ext r
  change ((thickeningPathFirstPos hj (p₁.obj r ≫ p₂.obj r)).rev : ℕ) =
    ((thickeningPathFirstPos hi (p₁.obj r)).rev : ℕ)
  rw [thickeningPathFirstPos_comp hi hj]

private lemma thickeningPathOrderHom_functorMap {m n k : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (m + 2)))}
    (hj : (0 : Fin (m + 2)) < j.as.down)
    (p : (CategoryTheory.nerve (i ⟶ j)).obj (op ⦋k⦌)) :
    let φ' : ULift.{0} (Fin (m + 2)) →o ULift.{0} (Fin (n + 2)) :=
      OrderHom.uliftMap (initialAdjoinHom φ).toOrderHom
    have hj' : (0 : Fin (n + 2)) <
        ((CategoryTheory.SimplicialThickening.functor φ').obj j).as.down := by
      have hsucc : j.as.down = (j.as.down.pred (Fin.ne_of_gt hj)).succ := (Fin.succ_pred _ _).symm
      change (0 : Fin (n + 2)) < (initialAdjoinHom φ).toOrderHom j.as.down
      rw [hsucc, initialAdjoinHom_succ]
      exact Fin.succ_pos _
    thickeningPathOrderHom hj'
        (((CategoryTheory.SimplicialThickening.functor φ').map i j).app (op ⦋k⦌) p) =
      thickeningPathOrderHom hj p ≫ SimplexCategory.rev.map φ := by
  intro φ' hj'
  apply SimplexCategory.Hom.ext
  ext r
  change ((thickeningPathFirstPos hj'
      ((CategoryTheory.SimplicialThickening.functorMap φ' i j).obj (p.obj r))).rev : ℕ) =
    ((φ.toOrderHom ((thickeningPathFirstPos hj (p.obj r)).rev.rev)).rev : ℕ)
  rw [Fin.rev_rev, thickeningPathFirstPos_functorMap φ hj (p.obj r)]

/-- Vertex assignment on `SimplicialThickening (ULift.{0} (Fin (n + 2)))` for a diagonal
`n`-simplex `x : DGPathDiagonalSimplex K (op ⦋n⦌)`: vertex `0` goes to `inv(K)` and
vertex `j.succ` goes to `inv(x.nerveSimplex.obj j)`. -/
private def dgPathDiagonalObj (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌))
    (i : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))) :
    DirectDGSimplicialCategory :=
  Fin.cases (directDGObject (dgInvObj K))
    (fun j ↦ directDGObject (dgInvObj (x.nerveSimplex.obj j))) i.as.down

/-- The reversed `n`-simplex in `dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj (x.nerveSimplex.obj 0))`
associated to `x : DGPathDiagonalSimplex K (op ⦋n⦌)`. -/
private def dgPathDiagonalRevSimplex (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    (dgMappingDirectZModuleSSet (dgInvObj K)
      (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).obj (op ⦋n⦌) :=
  let L₀ := x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩
  let α_conj : dgInvObj K ⟶ (dgPathSimp.obj (op ⦋n⦌)).obj (dgInvObj L₀) :=
    (dgInvCounitIso K).hom ≫ x.pathArrow ≫ (dgPathSimp.obj (op ⦋n⦌)).map (dgInvCounitIso L₀).inv
  let α_map := (dgPathSimp_homSSetIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋n⦌) α_conj
  (zModuleSimplicialForget.map
    (simplicialAbRevIso (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀))).inv).app
    (op ⦋n⦌) α_map

/-- The conjugated arrow `dgInvObj (L_a) ⟶ dgInvObj (L_b)` induced by `x.nerveSimplex`. -/
private def dgPathDiagonalInvArrow {K : ComplexCategory} {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) {a b : Fin (n + 1)} (hab : a ≤ b) :
    dgInvObj (x.nerveSimplex.obj a) ⟶ dgInvObj (x.nerveSimplex.obj b) :=
  (dgInvCounitIso (x.nerveSimplex.obj a)).hom ≫
    x.nerveSimplex.map (homOfLE hab) ≫
    (dgInvCounitIso (x.nerveSimplex.obj b)).inv

private lemma dgPathDiagonalInvArrow_id {K : ComplexCategory} {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) (a : Fin (n + 1)) :
    dgPathDiagonalInvArrow x (le_refl a) = 𝟙 (dgInvObj (x.nerveSimplex.obj a)) := by
  dsimp only [dgPathDiagonalInvArrow]
  have hid : (homOfLE (le_refl a) : a ⟶ a) = 𝟙 a := Subsingleton.elim _ _
  rw [hid, x.nerveSimplex.map_id, Category.id_comp, Iso.hom_inv_id]

private lemma dgPathDiagonalInvArrow_comp {K : ComplexCategory} {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    dgPathDiagonalInvArrow x hab ≫ dgPathDiagonalInvArrow x hbc =
      dgPathDiagonalInvArrow x (hab.trans hbc) := by
  dsimp only [dgPathDiagonalInvArrow]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← x.nerveSimplex.map_comp_assoc]
  rfl

/-- Enriched hom map `nerve (i ⟶ j) ⟶ Hom(obj i, obj j)` for `dgPathDiagonalCoherentSimplex K x`. -/
private def dgPathDiagonalMap (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌))
    (i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))) :
    CategoryTheory.nerve (i ⟶ j) ⟶
      (ForgetEnrichment.to SSet.{0} (dgPathDiagonalObj K x i) ⟶[SSet.{0}]
        ForgetEnrichment.to SSet.{0} (dgPathDiagonalObj K x j)) :=
  if h0i : i.as.down = 0 then
    if h0j : j.as.down = 0 then
      toUnit _ ≫ ForgetEnrichment.homTo SSet.{0}
        (eqToHom (by
          dsimp only [dgPathDiagonalObj]
          rw [h0i, h0j]))
    else
      let b : Fin (n + 1) := j.as.down.pred h0j
      have hjpos : (0 : Fin (n + 2)) < j.as.down := Fin.pos_of_ne_zero h0j
      have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj K) := by
        dsimp only [dgPathDiagonalObj]; rw [h0i]; rfl
      have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (x.nerveSimplex.obj b)) := by
        dsimp only [dgPathDiagonalObj]
        have hjb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
        rw [hjb]; rfl
      { app := fun Δ ↦ TypeCat.ofHom fun p ↦
          let f₀b := dgPathDiagonalInvArrow x (Fin.zero_le b)
          let α := (zModuleSimplicialForget.map
            (dgMappingDirectZModulePostcomp (dgInvObj K) f₀b)).app Δ
            ((dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
                (thickeningPathOrderHom hjpos p).op
                (dgPathDiagonalRevSimplex K x))
          cast (by rw [hobj_i, hobj_j]; rfl) α
        naturality := fun {Δ₁ Δ₂} η ↦ by
          cases Δ₁ with | op Δ₁ => cases Δ₂ with | op Δ₂ =>
          ext p
          dsimp only [TypeCat.Fun.coe_mk, ConcreteCategory.hom_ofHom]
          have hcast : ∀ (u : (dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj b))).obj (op Δ₁)),
              (ForgetEnrichment.to SSet.{0} (dgPathDiagonalObj K x i) ⟶[SSet.{0}]
                ForgetEnrichment.to SSet.{0} (dgPathDiagonalObj K x j)).map η
                (cast (by rw [hobj_i, hobj_j]; rfl) u) =
              cast (by rw [hobj_i, hobj_j]; rfl)
                ((dgMappingDirectZModuleSSet (dgInvObj K)
                  (dgInvObj (x.nerveSimplex.obj b))).map η u) := by
            intro u
            generalize h1 : dgPathDiagonalObj K x i = X1 at hobj_i ⊢
            generalize h2 : dgPathDiagonalObj K x j = X2 at hobj_j ⊢
            subst hobj_i; subst hobj_j; rfl
          change cast _ _ =
            (ForgetEnrichment.to SSet.{0} (dgPathDiagonalObj K x i) ⟶[SSet.{0}]
              ForgetEnrichment.to SSet.{0} (dgPathDiagonalObj K x j)).map η (cast _ _)
          rw [hcast]
          congr 1
          have hnat := congrArg (fun (φ : (dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).obj (op Δ₁) ⟶
              (dgMappingDirectZModuleSSet (dgInvObj K)
                (dgInvObj (x.nerveSimplex.obj b))).obj (op Δ₂)) ↦
              φ ((dgMappingDirectZModuleSSet (dgInvObj K)
                (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
                  (thickeningPathOrderHom hjpos p).op (dgPathDiagonalRevSimplex K x)))
            ((zModuleSimplicialForget.map
              (dgMappingDirectZModulePostcomp (dgInvObj K)
                (dgPathDiagonalInvArrow x (Fin.zero_le b)))).naturality η)
          change (zModuleSimplicialForget.map _).app (op Δ₂)
              ((dgMappingDirectZModuleSSet _ _).map η
                ((dgMappingDirectZModuleSSet _ _).map (thickeningPathOrderHom hjpos p).op
                  (dgPathDiagonalRevSimplex K x))) =
            (dgMappingDirectZModuleSSet _ _).map η
              ((zModuleSimplicialForget.map _).app (op Δ₁)
                ((dgMappingDirectZModuleSSet _ _).map (thickeningPathOrderHom hjpos p).op
                  (dgPathDiagonalRevSimplex K x))) at hnat
          refine Eq.trans ?_ hnat
          congr 1
          have hord : thickeningPathOrderHom hjpos (((nerve (i ⟶ j)).map η) p) =
              η.unop ≫ thickeningPathOrderHom hjpos p :=
            thickeningPathOrderHom_map hjpos p η.unop
          erw [hord]
          exact (congrArg (fun φ ↦ φ (dgPathDiagonalRevSimplex K x))
            ((dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map_comp
              (thickeningPathOrderHom hjpos p).op η)) }
  else
    if h0j : j.as.down = 0 then
      OrdinaryToSimplicialNerve.emptyPathNerveMap i j (by
        intro hle
        have hle' : i.as.down ≤ 0 := by
          have := OrdinaryToSimplicialNerve.uliftFin_down_mono hle
          simpa only [h0j] using this
        exact h0i (Fin.le_zero_iff.mp hle')) _
    else
      if hij : i.as ≤ j.as then
        let a : Fin (n + 1) := i.as.down.pred h0i
        let b : Fin (n + 1) := j.as.down.pred h0j
        have hab : a ≤ b := by
          have h1 : a.succ ≤ b.succ := by
            have := OrdinaryToSimplicialNerve.uliftFin_down_mono hij
            simpa only [a, b, Fin.succ_pred] using this
          exact Fin.succ_le_succ_iff.mp h1
        have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj (x.nerveSimplex.obj a)) := by
          dsimp only [dgPathDiagonalObj]
          have hia : i.as.down = a.succ := (Fin.succ_pred _ h0i).symm
          rw [hia]; rfl
        have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (x.nerveSimplex.obj b)) := by
          dsimp only [dgPathDiagonalObj]
          have hjb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
          rw [hjb]; rfl
        toUnit _ ≫ ForgetEnrichment.homTo SSet.{0}
          (eqToHom hobj_i ≫
            directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hab) ≫
            eqToHom hobj_j.symm)
      else
        OrdinaryToSimplicialNerve.emptyPathNerveMap i j hij _

private lemma directDGMorphismOfComplexHom_id (A : ComplexCategory) :
    directDGMorphismOfComplexHom (𝟙 A) = 𝟙 (directDGObject A) := by
  apply (directDGToComplexHomEquiv (directDGObject A) (directDGObject A)).injective
  erw [Equiv.apply_symm_apply]
  exact (directDGToComplexFunctor.map_id (directDGObject A)).symm

private lemma directDGMorphismOfComplexHom_comp {A B C : ComplexCategory}
    (f : A ⟶ B) (g : B ⟶ C) :
    directDGMorphismOfComplexHom f ≫ directDGMorphismOfComplexHom g =
      directDGMorphismOfComplexHom (f ≫ g) := by
  apply (directDGToComplexHomEquiv (directDGObject A) (directDGObject C)).injective
  have hcomp : (directDGToComplexHomEquiv (directDGObject A) (directDGObject C))
      (directDGMorphismOfComplexHom f ≫ directDGMorphismOfComplexHom g) =
      directDGToComplexFunctor.map (directDGMorphismOfComplexHom f) ≫
      directDGToComplexFunctor.map (directDGMorphismOfComplexHom g) :=
    directDGToComplexFunctor.map_comp _ _
  have hf : directDGToComplexFunctor.map (directDGMorphismOfComplexHom f) = f :=
    Equiv.apply_symm_apply (directDGToComplexHomEquiv (directDGObject A) (directDGObject B)) f
  have hg : directDGToComplexFunctor.map (directDGMorphismOfComplexHom g) = g :=
    Equiv.apply_symm_apply (directDGToComplexHomEquiv (directDGObject B) (directDGObject C)) g
  have hfg : (directDGToComplexHomEquiv (directDGObject A) (directDGObject C))
      (directDGMorphismOfComplexHom (f ≫ g)) = f ≫ g :=
    Equiv.apply_symm_apply (directDGToComplexHomEquiv (directDGObject A) (directDGObject C)) (f ≫ g)
  rw [hcomp, hf, hg, hfg]; rfl

private lemma homTo_comp_app {X Y Z : DirectDGSimplicialCategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) (Δ : SimplexCategoryᵒᵖ) :
    (ForgetEnrichment.homTo SSet.{0} (f ≫ g)).app Δ PUnit.unit =
      (eComp SSet.{0} X Y Z).app Δ
        ((ForgetEnrichment.homTo SSet.{0} f).app Δ PUnit.unit,
          (ForgetEnrichment.homTo SSet.{0} g).app Δ PUnit.unit) :=
  congrArg (fun (φ : 𝟙_ SSet.{0} ⟶ _) ↦ φ.app Δ PUnit.unit)
    (CategoryTheory.ForgetEnrichment.homTo_comp SSet.{0} f g)

private lemma sset_tensorHom_app {A B C D : SSet.{0}} (f : A ⟶ B) (g : C ⟶ D)
    (Δ : SimplexCategoryᵒᵖ) (pq : (A ⊗ C).obj Δ) :
    (f ⊗ₘ g).app Δ pq = (f.app Δ pq.1, g.app Δ pq.2) := rfl

private lemma sset_toUnit_comp_app {A B : SSet.{0}} (f : 𝟙_ SSet.{0} ⟶ B)
    (Δ : SimplexCategoryᵒᵖ) (x : A.obj Δ) :
    (toUnit A ≫ f).app Δ x = f.app Δ PUnit.unit := rfl

private lemma typeCat_ofHom_apply {α β : Type} (f : α → β) (x : α) :
    (TypeCat.ofHom f) x = f x := rfl

private lemma eComp_eqToHom_left {X Y Z : DirectDGSimplicialCategory} (hXY : X = Y)
    (Δ : SimplexCategoryᵒᵖ) (u : (Y ⟶[SSet.{0}] Z).obj Δ) :
    (eComp SSet.{0} X Y Z).app Δ
      ((ForgetEnrichment.homTo SSet.{0} (eqToHom hXY)).app Δ PUnit.unit, u) =
    cast (by rw [hXY]) u := by
  subst hXY
  rw [eqToHom_refl, ForgetEnrichment.homTo_id]
  exact congrArg (fun (φ : (X ⟶[SSet.{0}] Z) ⟶ (X ⟶[SSet.{0}] Z)) ↦ φ.app Δ u)
    (EnrichedCategory.id_comp (V := SSet.{0}) X Z)

private lemma eComp_cast_eqToHom_eq {Xi Xj Xk : DirectDGSimplicialCategory}
    {A B C : ComplexCategory}
    (hi : Xi = directDGObject A) (hj : Xj = directDGObject B) (hk : Xk = directDGObject C)
    (Δ : SimplexCategoryᵒᵖ)
    (h1 : (zModuleSimplicialForget.obj (dgMappingDirectZModuleSimplicialModule A B)).obj Δ =
      (Xi ⟶[SSet.{0}] Xj).obj Δ)
    (h2 : (zModuleSimplicialForget.obj (dgMappingDirectZModuleSimplicialModule A C)).obj Δ =
      (Xi ⟶[SSet.{0}] Xk).obj Δ)
    (u : (zModuleSimplicialForget.obj (dgMappingDirectZModuleSimplicialModule A B)).obj Δ)
    (f : directDGObject B ⟶ directDGObject C)
    (v : (zModuleSimplicialForget.obj (dgMappingDirectZModuleSimplicialModule A C)).obj Δ)
    (hv : v = (eComp SSet.{0} (directDGObject A) (directDGObject B) (directDGObject C)).app Δ
      (u, (ForgetEnrichment.homTo SSet.{0} f).app Δ PUnit.unit)) :
    cast h2 v =
      (eComp SSet.{0} Xi Xj Xk).app Δ
        (cast h1 u,
          (ForgetEnrichment.homTo SSet.{0} (eqToHom hj ≫ f ≫ eqToHom hk.symm)).app Δ PUnit.unit) := by
  subst hi; subst hj; subst hk; subst hv
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private lemma dgPathDiagonalMap_zero_pos {K : ComplexCategory} {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌))
    {i j : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2)))}
    (h0i : i.as.down = 0) (h0j : j.as.down ≠ 0) {b : Fin (n + 1)} (hb : j.as.down = b.succ)
    (_hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj K))
    (hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (x.nerveSimplex.obj b)))
    (Δ : SimplexCategory)
    (h_eq : (zModuleSimplicialForget.obj
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K)
        (dgInvObj (x.nerveSimplex.obj b)))).obj (op Δ) =
      (dgPathDiagonalObj K x i ⟶[SSet.{0}] dgPathDiagonalObj K x j).obj (op Δ))
    (p : (CategoryTheory.nerve (i ⟶ j)).obj (op Δ)) :
    (dgPathDiagonalMap K x i j).app (op Δ) p =
      cast h_eq
        ((zModuleSimplicialForget.map
          (dgMappingDirectZModulePostcomp (dgInvObj K)
            (dgPathDiagonalInvArrow x (Fin.zero_le b)))).app (op Δ)
          ((dgMappingDirectZModuleSSet (dgInvObj K)
            (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
              (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op
              (dgPathDiagonalRevSimplex K x))) := by
  dsimp only [dgPathDiagonalMap]
  simp only [h0i, h0j, ↓reduceDIte]
  have hpred : j.as.down.pred h0j = b := by
    apply Fin.succ_injective
    rw [Fin.succ_pred, hb]
  subst hpred
  rfl

private lemma eComp_toUnit_homTo_eq {A B C : SSet.{0}} {X Y Z : DirectDGSimplicialCategory}
    (μ : A ⊗ B ⟶ C) (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hfg : f ≫ g = h)
    (Δ : SimplexCategoryᵒᵖ) (pq : (A ⊗ B).obj Δ) :
    (μ ≫ toUnit C ≫ ForgetEnrichment.homTo SSet.{0} h).app Δ pq =
      (((toUnit A ≫ ForgetEnrichment.homTo SSet.{0} f) ⊗ₘ
        (toUnit B ≫ ForgetEnrichment.homTo SSet.{0} g)) ≫ eComp SSet.{0} X Y Z).app Δ pq := by
  subst hfg
  exact homTo_comp_app f g Δ

private lemma dgPathDiagonalMap_pos_pos {K : ComplexCategory} {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌))
    {i j : SimplicialThickening (ULift.{0, 0} (Fin (n + 2)))}
    (h0i : i.as.down ≠ 0) (h0j : j.as.down ≠ 0) (hij : i.as ≤ j.as)
    {a b : Fin (n + 1)} (ha : i.as.down = a.succ) (hb : j.as.down = b.succ) (hab : a ≤ b)
    (hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj (x.nerveSimplex.obj a)))
    (hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (x.nerveSimplex.obj b))) :
    dgPathDiagonalMap K x i j =
      toUnit _ ≫ ForgetEnrichment.homTo SSet.{0}
        (eqToHom hobj_i ≫ directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hab) ≫
          eqToHom hobj_j.symm) := by
  unfold dgPathDiagonalMap
  simp only [h0i, h0j, hij, ↓reduceDIte]
  have ha' : i.as.down.pred h0i = a := by
    apply Fin.succ_injective; rw [Fin.succ_pred, ha]
  have hb' : j.as.down.pred h0j = b := by
    apply Fin.succ_injective; rw [Fin.succ_pred, hb]
  subst ha'; subst hb'; rfl

/-- The homotopy-coherent `(n + 1)`-simplex in `directDGHomotopyCoherentNerve` associated to
`x : DGPathDiagonalSimplex K (op ⦋n⦌)`. -/
private def dgPathDiagonalCoherentSimplex (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    directDGHomotopyCoherentNerve _⦋n + 1⦌ where
  obj := dgPathDiagonalObj K x
  map := dgPathDiagonalMap K x
  map_id i := by
    unfold dgPathDiagonalMap
    by_cases h0i : i.as.down = 0
    · simp only [h0i, ↓reduceDIte]
      have he : CategoryTheory.eId SSet.{0} i ≫ toUnit (CategoryTheory.nerve (i ⟶ i)) =
          𝟙 (𝟙_ SSet.{0}) := toUnit_unique _ _
      erw [← Category.assoc, he, Category.id_comp, eqToHom_refl,
        CategoryTheory.ForgetEnrichment.homTo_id]; rfl
    · simp only [h0i, ↓reduceDIte, le_rfl]
      have he : CategoryTheory.eId SSet.{0} i ≫ toUnit (CategoryTheory.nerve (i ⟶ i)) =
          𝟙 (𝟙_ SSet.{0}) := toUnit_unique _ _
      erw [← Category.assoc, he, Category.id_comp]
      have hid : dgPathDiagonalInvArrow x (le_refl (i.as.down.pred h0i)) = 𝟙 _ :=
        dgPathDiagonalInvArrow_id x _
      have hmor : directDGMorphismOfComplexHom
          (dgPathDiagonalInvArrow x (le_refl (i.as.down.pred h0i))) = 𝟙 _ := by
        rw [hid, directDGMorphismOfComplexHom_id]
      rw [hmor, Category.id_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.ForgetEnrichment.homTo_id]; rfl
  map_comp i j k := by
    apply NatTrans.ext
    funext Δ
    cases Δ with | op Δ =>
    apply ConcreteCategory.hom_ext
    intro pq
    have hij : i.as ≤ j.as := CategoryTheory.SimplicialThickening.Path.le (pq.1.obj 0)
    have hjk : j.as ≤ k.as := CategoryTheory.SimplicialThickening.Path.le (pq.2.obj 0)
    have hik : i.as ≤ k.as := hij.trans hjk
    by_cases h0i : i.as.down = 0
    · by_cases h0j : j.as.down = 0
      · by_cases h0k : k.as.down = 0
        · -- Case (0, 0, 0)
          have h0ij : dgPathDiagonalObj K x i = dgPathDiagonalObj K x j := by
            dsimp only [dgPathDiagonalObj]; rw [h0i, h0j]
          have h0jk : dgPathDiagonalObj K x j = dgPathDiagonalObj K x k := by
            dsimp only [dgPathDiagonalObj]; rw [h0j, h0k]
          simp only [dgPathDiagonalMap, h0i, h0j, h0k, ↓reduceDIte,
            NatTrans.comp_app, ConcreteCategory.comp_apply]
          have happ := homTo_comp_app (eqToHom h0ij) (eqToHom h0jk) (op Δ)
          rw [eqToHom_trans] at happ
          exact happ
        · -- Case (0, 0, c.succ): left multiplication by `𝟙`
          have h0i_eq : dgPathDiagonalObj K x i = dgPathDiagonalObj K x j := by
            dsimp only [dgPathDiagonalObj]; rw [h0i, h0j]
          have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj K) := by
            dsimp only [dgPathDiagonalObj]; rw [h0i]; rfl
          have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj K) := by
            dsimp only [dgPathDiagonalObj]; rw [h0j]; rfl
          have hμ : thickeningPathOrderHom (Fin.pos_of_ne_zero h0k)
              ((eComp SSet.{0} i j k).app (op Δ) pq) =
              thickeningPathOrderHom (Fin.pos_of_ne_zero h0k) pq.2 := by
            apply SimplexCategory.Hom.ext
            ext r
            change ((thickeningPathFirstPos (Fin.pos_of_ne_zero h0k) (pq.1.obj r ≫ pq.2.obj r)).rev : ℕ) =
              ((thickeningPathFirstPos (Fin.pos_of_ne_zero h0k) (pq.2.obj r)).rev : ℕ)
            congr 2
            apply le_antisymm
            · apply thickeningPathFirstPos_le_of_mem (Fin.pos_of_ne_zero h0k)
              exact Or.inr (thickeningPathFirstPos_succ_mem (Fin.pos_of_ne_zero h0k) (pq.2.obj r))
            · have hmem := thickeningPathFirstPos_succ_mem (Fin.pos_of_ne_zero h0k)
                (pq.1.obj r ≫ pq.2.obj r)
              rcases hmem with h1 | h2
              · exfalso
                have hle0 : (thickeningPathFirstPos (Fin.pos_of_ne_zero h0k)
                    (pq.1.obj r ≫ pq.2.obj r)).succ ≤ 0 := by
                  have := OrdinaryToSimplicialNerve.uliftFin_down_mono ((pq.1.obj r).le_right _ h1)
                  simpa only [h0j] using this
                exact Fin.succ_ne_zero _ (Fin.le_zero_iff.mp hle0)
              · exact thickeningPathFirstPos_le_of_mem (Fin.pos_of_ne_zero h0k) (pq.2.obj r) h2
          simp only [dgPathDiagonalMap, h0i, h0j, h0k, ↓reduceDIte,
            NatTrans.comp_app, ConcreteCategory.comp_apply]
          erw [NatTrans.comp_app, ConcreteCategory.comp_apply, sset_tensorHom_app,
            sset_toUnit_comp_app]
          dsimp only
          erw [typeCat_ofHom_apply, typeCat_ofHom_apply]
          erw [hμ]
          erw [eComp_eqToHom_left h0i_eq (op Δ)]
          erw [typeCat_ofHom_apply]
          have hcast_eq : ∀ {α β γ : Type} (h1 : α = β) (h2 : β = γ) (x : α),
              cast h2 (cast h1 x) = cast (h1.trans h2) x := by
            rintro α _ _ rfl rfl x; rfl
          exact (hcast_eq _ _ _).symm
      · -- Case (0, b.succ, c.succ): post-composition!
        rcases Δ with ⟨m⟩
        have h0k : k.as.down ≠ 0 := by
          intro hk
          have : j.as.down ≤ 0 := by
            simpa only [hk] using OrdinaryToSimplicialNerve.uliftFin_down_mono hjk
          exact h0j (Fin.le_zero_iff.mp this)
        let b : Fin (n + 1) := j.as.down.pred h0j
        let c : Fin (n + 1) := k.as.down.pred h0k
        have hb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
        have hc : k.as.down = c.succ := (Fin.succ_pred _ h0k).symm
        have hbc : b ≤ c := Fin.succ_le_succ_iff.mp
          (by simpa only [b, c, Fin.succ_pred] using OrdinaryToSimplicialNerve.uliftFin_down_mono hjk)
        have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj K) := by
          dsimp only [dgPathDiagonalObj]; rw [h0i]; rfl
        have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (x.nerveSimplex.obj b)) := by
          dsimp only [dgPathDiagonalObj]; rw [hb]; rfl
        have hobj_k : dgPathDiagonalObj K x k = directDGObject (dgInvObj (x.nerveSimplex.obj c)) := by
          dsimp only [dgPathDiagonalObj]; rw [hc]; rfl
        have h1 : (zModuleSimplicialForget.obj
            (dgMappingDirectZModuleSimplicialModule (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj b)))).obj (op ⦋m⦌) =
            (dgPathDiagonalObj K x i ⟶[SSet.{0}] dgPathDiagonalObj K x j).obj (op ⦋m⦌) := by
          rw [hobj_i, hobj_j]; rfl
        have h2 : (zModuleSimplicialForget.obj
            (dgMappingDirectZModuleSimplicialModule (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj c)))).obj (op ⦋m⦌) =
            (dgPathDiagonalObj K x i ⟶[SSet.{0}] dgPathDiagonalObj K x k).obj (op ⦋m⦌) := by
          rw [hobj_i, hobj_k]; rfl
        rw [dgPathDiagonalMap_pos_pos x h0j h0k hjk hb hc hbc hobj_j hobj_k]
        erw [NatTrans.comp_app, ConcreteCategory.comp_apply,
          NatTrans.comp_app, ConcreteCategory.comp_apply,
          sset_tensorHom_app, sset_toUnit_comp_app]
        dsimp only
        erw [dgPathDiagonalMap_zero_pos x h0i h0k hc hobj_i hobj_k ⦋m⦌ h2,
          dgPathDiagonalMap_zero_pos x h0i h0j hb hobj_i hobj_j ⦋m⦌ h1]
        have hμ := thickeningPathOrderHom_comp (Fin.pos_of_ne_zero h0j) (Fin.pos_of_ne_zero h0k)
          pq.1 pq.2
        erw [hμ]
        let α₀ := (dgMappingDirectZModuleSSet (dgInvObj K)
          (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
            (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) pq.1).op
            (dgPathDiagonalRevSimplex K x)
        let α_b := (zModuleSimplicialForget.map
          (dgMappingDirectZModulePostcomp (dgInvObj K)
            (dgPathDiagonalInvArrow x (Fin.zero_le b)))).app (op ⦋m⦌) α₀
        have hcomp_val :
            (eComp SSet.{0}
              (directDGObject (dgInvObj K))
              (directDGObject (dgInvObj (x.nerveSimplex.obj b)))
              (directDGObject (dgInvObj (x.nerveSimplex.obj c)))).app (op ⦋m⦌)
              (α_b, (ForgetEnrichment.homTo SSet.{0}
                (directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hbc))).app (op ⦋m⦌) PUnit.unit) =
            (zModuleSimplicialForget.map
              (dgMappingDirectZModulePostcomp (dgInvObj K)
                (dgPathDiagonalInvArrow x (Fin.zero_le c)))).app (op ⦋m⦌) α₀ := by
          erw [dgMappingDirectZModulePostcomp_forget]
          have hpc := congrArg (fun (φ : (dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).obj (op ⦋m⦌) ⟶
              (dgMappingDirectZModuleSSet (dgInvObj K)
                (dgInvObj (x.nerveSimplex.obj c))).obj (op ⦋m⦌)) ↦ φ α₀)
            (NatTrans.congr_app
              (by rw [← zModuleSimplicialForget.map_comp,
                    ← dgMappingDirectZModulePostcomp_comp,
                    dgPathDiagonalInvArrow_comp x (Fin.zero_le b) hbc] :
                zModuleSimplicialForget.map
                  (dgMappingDirectZModulePostcomp (dgInvObj K)
                    (dgPathDiagonalInvArrow x (Fin.zero_le b))) ≫
                zModuleSimplicialForget.map
                  (dgMappingDirectZModulePostcomp (dgInvObj K)
                    (dgPathDiagonalInvArrow x hbc)) =
                zModuleSimplicialForget.map
                  (dgMappingDirectZModulePostcomp (dgInvObj K)
                    (dgPathDiagonalInvArrow x (Fin.zero_le c)))) (op ⦋m⦌))
          exact hpc
        have hmain := eComp_cast_eqToHom_eq hobj_i hobj_j hobj_k (op ⦋m⦌) h1 h2 α_b
          (directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hbc))
          ((zModuleSimplicialForget.map
            (dgMappingDirectZModulePostcomp (dgInvObj K)
              (dgPathDiagonalInvArrow x (Fin.zero_le c)))).app (op ⦋m⦌) α₀)
          hcomp_val.symm
        dsimp only [α_b, α₀] at hmain
        exact hmain.trans (by congr 1)
    · -- Case (a.succ, b.succ, c.succ): ordinary composition in `DirectDGSimplicialCategory`
      have h0j : j.as.down ≠ 0 := by
        intro hj
        exact h0i (Fin.le_zero_iff.mp
          (by simpa only [hj] using OrdinaryToSimplicialNerve.uliftFin_down_mono hij))
      have h0k : k.as.down ≠ 0 := by
        intro hk
        exact h0i (Fin.le_zero_iff.mp
          (by simpa only [hk] using OrdinaryToSimplicialNerve.uliftFin_down_mono hik))
      let a : Fin (n + 1) := i.as.down.pred h0i
      let b : Fin (n + 1) := j.as.down.pred h0j
      let c : Fin (n + 1) := k.as.down.pred h0k
      have ha : i.as.down = a.succ := (Fin.succ_pred _ h0i).symm
      have hb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
      have hc : k.as.down = c.succ := (Fin.succ_pred _ h0k).symm
      have hab : a ≤ b := Fin.succ_le_succ_iff.mp
        (by simpa only [a, b, Fin.succ_pred] using OrdinaryToSimplicialNerve.uliftFin_down_mono hij)
      have hbc : b ≤ c := Fin.succ_le_succ_iff.mp
        (by simpa only [b, c, Fin.succ_pred] using OrdinaryToSimplicialNerve.uliftFin_down_mono hjk)
      have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj (x.nerveSimplex.obj a)) := by
        dsimp only [dgPathDiagonalObj]; rw [ha]; rfl
      have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (x.nerveSimplex.obj b)) := by
        dsimp only [dgPathDiagonalObj]; rw [hb]; rfl
      have hobj_k : dgPathDiagonalObj K x k = directDGObject (dgInvObj (x.nerveSimplex.obj c)) := by
        dsimp only [dgPathDiagonalObj]; rw [hc]; rfl
      let fij : dgPathDiagonalObj K x i ⟶ dgPathDiagonalObj K x j :=
        eqToHom hobj_i ≫ directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hab) ≫
          eqToHom hobj_j.symm
      let fjk : dgPathDiagonalObj K x j ⟶ dgPathDiagonalObj K x k :=
        eqToHom hobj_j ≫ directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hbc) ≫
          eqToHom hobj_k.symm
      let fik : dgPathDiagonalObj K x i ⟶ dgPathDiagonalObj K x k :=
        eqToHom hobj_i ≫ directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x (hab.trans hbc)) ≫
          eqToHom hobj_k.symm
      change (eComp SSet.{0} i j k ≫ dgPathDiagonalMap K x i k).app (op Δ) pq =
        ((dgPathDiagonalMap K x i j ⊗ₘ dgPathDiagonalMap K x j k) ≫
          eComp SSet.{0} (dgPathDiagonalObj K x i) (dgPathDiagonalObj K x j)
            (dgPathDiagonalObj K x k)).app (op Δ) pq
      rw [dgPathDiagonalMap_pos_pos x h0i h0j hij ha hb hab hobj_i hobj_j,
        dgPathDiagonalMap_pos_pos x h0j h0k hjk hb hc hbc hobj_j hobj_k,
        dgPathDiagonalMap_pos_pos x h0i h0k hik ha hc (hab.trans hbc) hobj_i hobj_k]
      have hdg_comp :
          directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hab) ≫
            directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hbc) =
          directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x (hab.trans hbc)) := by
        rw [directDGMorphismOfComplexHom_comp, dgPathDiagonalInvArrow_comp x hab hbc]
      have hmor_eq : fij ≫ fjk = fik := by
        dsimp only [fij, fjk, fik]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (directDGMorphismOfComplexHom _), hdg_comp]
      convert eComp_toUnit_homTo_eq (eComp SSet.{0} i j k) fij fjk fik hmor_eq (op Δ) pq

private lemma dgPathDiagonalRevSimplex_map (K : ComplexCategory) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    dgPathDiagonalRevSimplex K (dgPathSimpDiagonalMap K θ.op x) =
      (zModuleSimplicialForget.map
        (dgMappingDirectZModulePostcomp (dgInvObj K)
          (dgPathDiagonalInvArrow x (Fin.zero_le (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩))))).app
        (op ⦋m⦌)
        ((dgMappingDirectZModuleSSet (dgInvObj K)
          (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
            (SimplexCategory.rev.map θ).op
            (dgPathDiagonalRevSimplex K x)) := by
  let L₀ := x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩
  let L'₀ := x.nerveSimplex.obj (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩)
  let f : L₀ ⟶ L'₀ := x.nerveSimplex.map (homOfLE (Fin.zero_le (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩)))
  let f_inv : dgInvObj L₀ ⟶ dgInvObj L'₀ :=
    dgPathDiagonalInvArrow x (Fin.zero_le (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩))
  let α_conj : dgInvObj K ⟶ (dgPathSimp.obj (op ⦋n⦌)).obj (dgInvObj L₀) :=
    (dgInvCounitIso K).hom ≫ x.pathArrow ≫ (dgPathSimp.obj (op ⦋n⦌)).map (dgInvCounitIso L₀).inv
  have hconj :
      (dgInvCounitIso K).hom ≫ (dgPathSimpDiagonalMap K θ.op x).pathArrow ≫
        (dgPathSimp.obj (op ⦋m⦌)).map (dgInvCounitIso L'₀).inv =
      (dgPathSimpHomZModulePostcomp (dgInvObj K) f_inv).app (op ⦋m⦌)
        ((dgPathSimpHomZModule (dgInvObj K) (dgInvObj L₀)).map θ.op α_conj) := by
    change (dgInvCounitIso K).hom ≫
        (x.pathArrow ≫ (dgPathSimp.map θ.op).app L₀ ≫ (dgPathSimp.obj (op ⦋m⦌)).map f) ≫
        (dgPathSimp.obj (op ⦋m⦌)).map (dgInvCounitIso L'₀).inv =
      (((dgInvCounitIso K).hom ≫ x.pathArrow ≫ (dgPathSimp.obj (op ⦋n⦌)).map (dgInvCounitIso L₀).inv) ≫
        (dgPathSimp.map θ.op).app (dgInvObj L₀)) ≫ (dgPathSimp.obj (op ⦋m⦌)).map f_inv
    simp only [Category.assoc]
    congr 1; congr 1
    have hnat_θ := (dgPathSimp.map θ.op).naturality (dgInvCounitIso L₀).inv
    rw [← Category.assoc ((dgPathSimp.obj (op ⦋n⦌)).map _), hnat_θ, Category.assoc]
    congr 1
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    dsimp only [f_inv, f, L₀, L'₀, dgPathDiagonalInvArrow]
    simp only [Iso.inv_hom_id_assoc]
  have hiso_post := congrArg (fun (φ : (dgPathSimpHomZModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋m⦌) ⟶
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L'₀)).obj (op ⦋m⦌)) ↦
      φ ((dgPathSimpHomZModule (dgInvObj K) (dgInvObj L₀)).map θ.op α_conj))
    (NatTrans.congr_app (dgPathSimp_homZModuleIso_natural_postcomp (dgInvObj K) f_inv) (op ⦋m⦌))
  have hiso_θ := congrArg (fun (φ : (dgPathSimpHomZModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋n⦌) ⟶
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋m⦌)) ↦
      φ α_conj)
    ((dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.naturality θ.op)
  have hrev_post := congrArg (fun (φ :
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋m⦌) ⟶
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L'₀)).obj (op ⦋m⦌)) ↦
      φ ((dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).map θ.op
        ((dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋n⦌) α_conj)))
    (NatTrans.congr_app
      (simplicialAbRevIso_inv_naturality (dgMappingDirectZModulePostcomp (dgInvObj K) f_inv))
      (op ⦋m⦌))
  have hrev_θ := congrArg (fun (φ :
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋n⦌) ⟶
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋m⦌)) ↦
      φ ((dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋n⦌) α_conj))
    ((simplicialAbRevIso
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀))).inv.naturality θ.op)
  change (simplicialAbRevIso _).inv.app (op ⦋m⦌)
      ((dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L'₀)).hom.app (op ⦋m⦌)
        ((dgInvCounitIso K).hom ≫ (dgPathSimpDiagonalMap K θ.op x).pathArrow ≫
          (dgPathSimp.obj (op ⦋m⦌)).map (dgInvCounitIso L'₀).inv)) = _
  erw [hconj]
  change (simplicialAbRevIso _).inv.app (op ⦋m⦌)
      (((dgPathSimpHomZModulePostcomp (dgInvObj K) f_inv ≫
        (dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L'₀)).hom).app (op ⦋m⦌))
        ((dgPathSimpHomZModule (dgInvObj K) (dgInvObj L₀)).map θ.op α_conj)) = _
  erw [← hiso_post]
  change (simplicialAbRevIso _).inv.app (op ⦋m⦌)
      ((dgMappingDirectZModulePostcomp (dgInvObj K) f_inv).app (op ⦋m⦌)
        (((dgPathSimpHomZModule (dgInvObj K) (dgInvObj L₀)).map θ.op ≫
          (dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋m⦌)) α_conj)) = _
  erw [hiso_θ]
  change (((dgMappingDirectZModulePostcomp (dgInvObj K) f_inv ≫
      (simplicialAbRevIso _).inv).app (op ⦋m⦌))
        ((dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).map θ.op
          ((dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋n⦌) α_conj))) = _
  erw [hrev_post]
  change (dgMappingDirectZModulePostcomp (dgInvObj K) f_inv).app (op ⦋m⦌)
      ((((dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).map θ.op ≫
        (simplicialAbRevIso _).inv.app (op ⦋m⦌)))
        ((dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋n⦌) α_conj)) = _
  erw [hrev_θ]
  rfl

private lemma homTo_eqToHom_natural_zero {A B : SSet.{0}} {X Y X' Y' : DirectDGSimplicialCategory}
    (g : A ⟶ B) (hX : X = X') (hY : Y = Y') (hXY : X = Y) (hXY' : X' = Y') :
    (g ≫ toUnit B ≫ ForgetEnrichment.homTo SSet.{0} (eqToHom hXY)) ≫
        eqToHom (by rw [hX, hY]) =
      toUnit A ≫ ForgetEnrichment.homTo SSet.{0} (eqToHom hXY') := by
  subst hX; subst hY; subst hXY
  simp only [eqToHom_refl, Category.comp_id]
  rw [← Category.assoc]
  congr 1

/-- Simplicial naturality of `dgPathDiagonalCoherentSimplex K` along `initialAdjoinHom θ`. -/
private lemma dgPathDiagonalCoherentSimplex_naturality (K : ComplexCategory) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    (directDGHomotopyCoherentNerve.map (initialAdjoinHom θ).op)
        (dgPathDiagonalCoherentSimplex K x) =
      dgPathDiagonalCoherentSimplex K ((dgPathSimpDiagonal K).map θ.op x) := by
  have hobj : ∀ i : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (m + 2))),
      dgPathDiagonalObj K x
        ((CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom θ).toOrderHom.uliftMap).obj i) =
      dgPathDiagonalObj K (dgPathSimpDiagonalMap K θ.op x) i := by
    intro i
    rcases i with ⟨⟨i⟩⟩
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · change dgPathDiagonalObj K x ⟨⟨(initialAdjoinHom θ).toOrderHom 0⟩⟩ =
        dgPathDiagonalObj K (dgPathSimpDiagonalMap K θ.op x) ⟨⟨0⟩⟩
      rw [initialAdjoinHom_zero]; rfl
    · change dgPathDiagonalObj K x ⟨⟨(initialAdjoinHom θ).toOrderHom a.succ⟩⟩ =
        dgPathDiagonalObj K (dgPathSimpDiagonalMap K θ.op x) ⟨⟨a.succ⟩⟩
      rw [initialAdjoinHom_succ]; rfl
  apply CategoryTheory.EnrichedFunctor.ext SSet.{0} hobj
  intro i j
  let F := CategoryTheory.SimplicialThickening.functor (initialAdjoinHom θ).toOrderHom.uliftMap
  change (CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (initialAdjoinHom θ).toOrderHom.uliftMap i j) ≫
      dgPathDiagonalMap K x (F.obj i) (F.obj j)) ≫ eqToHom _ =
    dgPathDiagonalMap K (dgPathSimpDiagonalMap K θ.op x) i j
  by_cases h0i : i.as.down = 0
  · have h0i' : (F.obj i).as.down = 0 := by
      change (initialAdjoinHom θ).toOrderHom i.as.down = 0
      rw [h0i, initialAdjoinHom_zero]
    by_cases h0j : j.as.down = 0
    · have h0j' : (F.obj j).as.down = 0 := by
        change (initialAdjoinHom θ).toOrderHom j.as.down = 0
        rw [h0j, initialAdjoinHom_zero]
      unfold dgPathDiagonalMap
      simp only [h0i, h0j, h0i', h0j', ↓reduceDIte]
      exact homTo_eqToHom_natural_zero _ (hobj i) (hobj j) _ _
    · let b : Fin (m + 1) := j.as.down.pred h0j
      have hb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
      have hFj : (F.obj j).as.down = (θ.toOrderHom b).succ := by
        change (initialAdjoinHom θ).toOrderHom j.as.down = (θ.toOrderHom b).succ
        rw [hb, initialAdjoinHom_succ]
      have h0j' : (F.obj j).as.down ≠ 0 := by rw [hFj]; exact Fin.succ_ne_zero _
      apply NatTrans.ext; funext Δ; cases Δ with | op Δ =>
      apply ConcreteCategory.hom_ext; intro p
      unfold dgPathDiagonalMap
      simp only [h0i, h0j, h0i', h0j', ↓reduceDIte]
      have h1 := hobj i; have h2 := hobj j
      have hcast_eq : ∀ {A B : SSet.{0}} (hAB : A = B) (u : A.obj (op Δ)),
          (eqToHom hAB).app (op Δ) u = cast (congrArg (fun S : SSet.{0} ↦ S.obj (op Δ)) hAB) u := by
        rintro A _ rfl u; rfl
      erw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
        ConcreteCategory.comp_apply, hcast_eq, typeCat_ofHom_apply, typeCat_ofHom_apply]
      have hcast_comp : ∀ {α β γ : Type} (h1 : α = β) (h2 : β = γ) (u : α),
          cast h2 (cast h1 u) = cast (h1.trans h2) u := by
        rintro α _ _ rfl rfl u; rfl
      rw [hcast_comp]
      have hpred : (F.obj j).as.down.pred h0j' = θ.toOrderHom b := by
        apply Fin.succ_injective; rw [Fin.succ_pred, hFj]
      have hord : thickeningPathOrderHom (Fin.pos_of_ne_zero h0j')
            ((CategoryTheory.nerveMap
              (CategoryTheory.SimplicialThickening.functorMap
                (initialAdjoinHom θ).toOrderHom.uliftMap i j)).app (op Δ) p) =
          thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p ≫ SimplexCategory.rev.map θ :=
        thickeningPathOrderHom_functorMap θ (Fin.pos_of_ne_zero h0j) p
      have hval :
          (zModuleSimplicialForget.map
            (dgMappingDirectZModulePostcomp (dgInvObj K)
              (dgPathDiagonalInvArrow x (Fin.zero_le ((F.obj j).as.down.pred h0j'))))).app (op Δ)
            ((dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
                (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j')
                  ((CategoryTheory.nerveMap
                    (CategoryTheory.SimplicialThickening.functorMap
                      (initialAdjoinHom θ).toOrderHom.uliftMap i j)).app (op Δ) p)).op
                (dgPathDiagonalRevSimplex K x)) =
          cast (by rw [hpred]; rfl)
            ((zModuleSimplicialForget.map
              (dgMappingDirectZModulePostcomp (dgInvObj K)
                (dgPathDiagonalInvArrow (dgPathSimpDiagonalMap K θ.op x) (Fin.zero_le b)))).app (op Δ)
              ((dgMappingDirectZModuleSSet (dgInvObj K)
                (dgInvObj ((dgPathSimpDiagonalMap K θ.op x).nerveSimplex.obj ⟨0, Nat.zero_lt_succ m⟩))).map
                  (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op
                  (dgPathDiagonalRevSimplex K (dgPathSimpDiagonalMap K θ.op x)))) := by
        rw [dgPathDiagonalRevSimplex_map K θ x]
        have hnat_post := congrArg (fun (φ :
            (dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).obj (op ⦋m⦌) ⟶
            (dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩)))).obj (op Δ)) ↦
            φ ((dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
                (SimplexCategory.rev.map θ).op (dgPathDiagonalRevSimplex K x)))
          ((zModuleSimplicialForget.map
            (dgMappingDirectZModulePostcomp (dgInvObj K)
              (dgPathDiagonalInvArrow x (Fin.zero_le (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩))))).naturality
            (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op)
        change _ = cast _ ((zModuleSimplicialForget.map _).app (op Δ)
            (((zModuleSimplicialForget.map _).app (op ⦋m⦌) ≫
              (dgMappingDirectZModuleSSet _ _).map (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op)
              _))
        erw [← hnat_post]
        have hcomp_post :
            (zModuleSimplicialForget.map
              (dgMappingDirectZModulePostcomp (dgInvObj K)
                (dgPathDiagonalInvArrow x (Fin.zero_le (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩)))) ≫
            zModuleSimplicialForget.map
              (dgMappingDirectZModulePostcomp (dgInvObj K)
                (dgPathDiagonalInvArrow (dgPathSimpDiagonalMap K θ.op x) (Fin.zero_le b)))) =
            zModuleSimplicialForget.map
              (dgMappingDirectZModulePostcomp (dgInvObj K)
                (dgPathDiagonalInvArrow x (Fin.zero_le (θ.toOrderHom b)))) := by
          erw [← zModuleSimplicialForget.map_comp, ← dgMappingDirectZModulePostcomp_comp]
          have harrow :
              dgPathDiagonalInvArrow x (Fin.zero_le (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩)) ≫
                dgPathDiagonalInvArrow (dgPathSimpDiagonalMap K θ.op x) (Fin.zero_le b) =
              dgPathDiagonalInvArrow x (Fin.zero_le (θ.toOrderHom b)) :=
            dgPathDiagonalInvArrow_comp x (Fin.zero_le (θ.toOrderHom ⟨0, Nat.zero_lt_succ m⟩))
              (θ.toOrderHom.monotone (Fin.zero_le b))
          rw [harrow]
          rfl
        have hcomp_app := congrArg (fun (φ :
            (dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).obj (op Δ) ⟶
            (dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj (θ.toOrderHom b)))).obj (op Δ)) ↦
            φ ((dgMappingDirectZModuleSSet (dgInvObj K)
              (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
                (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op
                ((dgMappingDirectZModuleSSet (dgInvObj K)
                  (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map
                    (SimplexCategory.rev.map θ).op (dgPathDiagonalRevSimplex K x))))
          (NatTrans.congr_app hcomp_post (op Δ))
        change _ = cast _ (((zModuleSimplicialForget.map _ ≫ zModuleSimplicialForget.map _).app (op Δ)) _)
        erw [hcomp_app]
        erw [hord]
        have hmap_comp := congrArg (fun φ ↦ φ (dgPathDiagonalRevSimplex K x))
          ((dgMappingDirectZModuleSSet (dgInvObj K)
            (dgInvObj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ n⟩))).map_comp
            (SimplexCategory.rev.map θ).op (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op)
        change _ = cast _ ((zModuleSimplicialForget.map _).app (op Δ)
            (((dgMappingDirectZModuleSSet _ _).map (SimplexCategory.rev.map θ).op ≫
              (dgMappingDirectZModuleSSet _ _).map (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op)
              (dgPathDiagonalRevSimplex K x)))
        erw [← hmap_comp]
        generalize hq : (F.obj j).as.down.pred h0j' = q at hpred ⊢
        subst hpred; rfl
      erw [hval, hcast_comp]; rfl
  · let a : Fin (m + 1) := i.as.down.pred h0i
    have ha : i.as.down = a.succ := (Fin.succ_pred _ h0i).symm
    have hFi : (F.obj i).as.down = (θ.toOrderHom a).succ := by
      change (initialAdjoinHom θ).toOrderHom i.as.down = (θ.toOrderHom a).succ
      rw [ha, initialAdjoinHom_succ]
    have h0i' : (F.obj i).as.down ≠ 0 := by rw [hFi]; exact Fin.succ_ne_zero _
    by_cases h0j : j.as.down = 0
    · apply NatTrans.ext; funext Δ; ext p
      exfalso
      have hle := OrdinaryToSimplicialNerve.uliftFin_down_mono
        (CategoryTheory.SimplicialThickening.Path.le (p.obj 0))
      rw [h0j] at hle
      exact h0i (Fin.le_zero_iff.mp hle)
    · let b : Fin (m + 1) := j.as.down.pred h0j
      have hb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
      have hFj : (F.obj j).as.down = (θ.toOrderHom b).succ := by
        change (initialAdjoinHom θ).toOrderHom j.as.down = (θ.toOrderHom b).succ
        rw [hb, initialAdjoinHom_succ]
      have h0j' : (F.obj j).as.down ≠ 0 := by rw [hFj]; exact Fin.succ_ne_zero _
      by_cases hij : i.as ≤ j.as
      · have hab : a ≤ b := Fin.succ_le_succ_iff.mp
          (by simpa only [a, b, Fin.succ_pred] using OrdinaryToSimplicialNerve.uliftFin_down_mono hij)
        have hij' : (F.obj i).as ≤ (F.obj j).as := by
          show (initialAdjoinHom θ).toOrderHom i.as.down ≤ (initialAdjoinHom θ).toOrderHom j.as.down
          exact (initialAdjoinHom θ).toOrderHom.monotone
            (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)
        have hobj_i : dgPathDiagonalObj K (dgPathSimpDiagonalMap K θ.op x) i =
            directDGObject (dgInvObj ((dgPathSimpDiagonalMap K θ.op x).nerveSimplex.obj a)) := by
          dsimp only [dgPathDiagonalObj]; rw [ha]; rfl
        have hobj_j : dgPathDiagonalObj K (dgPathSimpDiagonalMap K θ.op x) j =
            directDGObject (dgInvObj ((dgPathSimpDiagonalMap K θ.op x).nerveSimplex.obj b)) := by
          dsimp only [dgPathDiagonalObj]; rw [hb]; rfl
        have hobj_i' : dgPathDiagonalObj K x (F.obj i) =
            directDGObject (dgInvObj (x.nerveSimplex.obj (θ.toOrderHom a))) := by
          dsimp only [dgPathDiagonalObj]; rw [hFi]; rfl
        have hobj_j' : dgPathDiagonalObj K x (F.obj j) =
            directDGObject (dgInvObj (x.nerveSimplex.obj (θ.toOrderHom b))) := by
          dsimp only [dgPathDiagonalObj]; rw [hFj]; rfl
        rw [dgPathDiagonalMap_pos_pos x h0i' h0j' hij' hFi hFj (θ.toOrderHom.monotone hab) hobj_i' hobj_j',
          dgPathDiagonalMap_pos_pos (dgPathSimpDiagonalMap K θ.op x) h0i h0j hij ha hb hab hobj_i hobj_j]
        have h1 := hobj i; have h2 := hobj j
        have harrow : dgPathDiagonalInvArrow (dgPathSimpDiagonalMap K θ.op x) hab =
            dgPathDiagonalInvArrow x (θ.toOrderHom.monotone hab) := rfl
        rw [harrow]
        have htu : CategoryTheory.nerveMap
            (CategoryTheory.SimplicialThickening.functorMap
              (initialAdjoinHom θ).toOrderHom.uliftMap i j) ≫
            toUnit (CategoryTheory.nerve (F.obj i ⟶ F.obj j)) =
            toUnit (CategoryTheory.nerve (i ⟶ j)) := toUnit_unique _ _
        have hhom : ∀ {X Y X' Y' : DirectDGSimplicialCategory}
            (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y'),
            (CategoryTheory.nerveMap
              (CategoryTheory.SimplicialThickening.functorMap
                (initialAdjoinHom θ).toOrderHom.uliftMap i j) ≫
              toUnit (CategoryTheory.nerve (F.obj i ⟶ F.obj j)) ≫
              ForgetEnrichment.homTo SSet.{0} (eqToHom hX ≫ f ≫ eqToHom hY.symm)) ≫
              eqToHom (by rw [hX, hY]) =
            toUnit (CategoryTheory.nerve (i ⟶ j)) ≫ ForgetEnrichment.homTo SSet.{0} f := by
          rintro X Y _ _ rfl rfl f
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          erw [← Category.assoc, htu]
        have heq_mor :
            eqToHom hobj_i' ≫
              directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x (θ.toOrderHom.monotone hab)) ≫
              eqToHom hobj_j'.symm =
            eqToHom h1 ≫
              (eqToHom hobj_i ≫
                directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x (θ.toOrderHom.monotone hab)) ≫
                eqToHom hobj_j.symm) ≫
              eqToHom h2.symm := by
          simp only [Category.assoc, eqToHom_trans_assoc]
          congr 2
          exact (eqToHom_trans _ _).symm
        rw [heq_mor]
        exact hhom h1 h2 _
      · apply NatTrans.ext; funext Δ; ext p
        exact (hij (CategoryTheory.SimplicialThickening.Path.le (p.obj 0))).elim

/-- The `0`-th vertex of `dgPathDiagonalCoherentSimplex K x` is `dgDirectNerveVertex K`. -/
private lemma dgPathDiagonalCoherentSimplex_zeroVertex (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    directDGHomotopyCoherentNerve.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
        (dgPathDiagonalCoherentSimplex K x) =
      dgDirectNerveVertex K := by
  have hobj : ∀ i : CategoryTheory.SimplicialThickening (ULift.{0} (Fin 1)),
      dgPathDiagonalObj K x
        ((CategoryTheory.SimplicialThickening.functor
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).toOrderHom.uliftMap).obj i) =
      (dgDirectNerveVertex K).obj i := fun _ ↦ rfl
  apply CategoryTheory.EnrichedFunctor.ext SSet.{0} hobj
  intro i j
  have hi : i = ⟨⟨0⟩⟩ := by rcases i with ⟨⟨i⟩⟩; congr 2; exact Fin.eq_zero i
  have hj : j = ⟨⟨0⟩⟩ := by rcases j with ⟨⟨j⟩⟩; congr 2; exact Fin.eq_zero j
  subst hi; subst hj
  apply NatTrans.ext; funext Δ; ext p
  have huniq : p = (CategoryTheory.eId SSet.{0}
      (⟨⟨0⟩⟩ : CategoryTheory.SimplicialThickening (ULift.{0} (Fin 1)))).app Δ PUnit.unit := by
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun _ _ _ ↦ by
      rcases p.map _ with ⟨⟨_⟩⟩; rfl)
    apply CategoryTheory.SimplicialThickening.Path.ext
    ext ⟨v⟩
    have hv : v = 0 := Fin.eq_zero v
    subst hv
    have h1 : (⟨0⟩ : ULift (Fin 1)) ∈ (p.obj r).I := (p.obj r).left
    have h2 : (⟨0⟩ : ULift (Fin 1)) ∈
        (((CategoryTheory.eId SSet.{0}
          (⟨⟨0⟩⟩ : CategoryTheory.SimplicialThickening (ULift.{0} (Fin 1)))).app Δ PUnit.unit).obj r).I :=
      (((CategoryTheory.eId SSet.{0}
        (⟨⟨0⟩⟩ : CategoryTheory.SimplicialThickening (ULift.{0} (Fin 1)))).app Δ PUnit.unit).obj r).left
    exact iff_of_true h1 h2
  rw [huniq]
  have hl := congrArg (fun (φ : 𝟙_ SSet.{0} ⟶ _) ↦ φ.app Δ PUnit.unit)
    ((directDGHomotopyCoherentNerve.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
        (dgPathDiagonalCoherentSimplex K x)).map_id ⟨⟨0⟩⟩)
  have hr := congrArg (fun (φ : 𝟙_ SSet.{0} ⟶ _) ↦ φ.app Δ PUnit.unit)
    ((dgDirectNerveVertex K).map_id ⟨⟨0⟩⟩)
  change (((directDGHomotopyCoherentNerve.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
      (dgPathDiagonalCoherentSimplex K x)).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫ eqToHom rfl).app Δ) _ = _
  simp only [eqToHom_refl, Category.comp_id]
  exact hl.trans hr.symm

/-- The `d₀`-face of `dgPathDiagonalCoherentSimplex K x` is
`metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n⦌) x.nerveSimplex`. -/
private lemma dgPathDiagonalCoherentSimplex_d0 (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    directDGHomotopyCoherentNerve.map (SimplexCategory.δ (0 : Fin (n + 2))).op
        (dgPathDiagonalCoherentSimplex K x) =
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n⦌) x.nerveSimplex := by
  have hobj : ∀ i : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 1))),
      dgPathDiagonalObj K x
        ((CategoryTheory.SimplicialThickening.functor
          (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap).obj i) =
      (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n⦌) x.nerveSimplex).obj i :=
    fun _ ↦ rfl
  apply CategoryTheory.EnrichedFunctor.ext SSet.{0} hobj
  intro i j
  let F := CategoryTheory.SimplicialThickening.functor
    (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap
  have hFi : (F.obj i).as.down = i.as.down.succ := rfl
  have hFj : (F.obj j).as.down = j.as.down.succ := rfl
  have h0i' : (F.obj i).as.down ≠ 0 := Fin.succ_ne_zero _
  have h0j' : (F.obj j).as.down ≠ 0 := Fin.succ_ne_zero _
  by_cases hij : i.as ≤ j.as
  · have hij' : (F.obj i).as ≤ (F.obj j).as :=
      Fin.succ_le_succ_iff.mpr (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)
    have hobj_i' : dgPathDiagonalObj K x (F.obj i) =
        directDGObject (dgInvObj (x.nerveSimplex.obj i.as.down)) := rfl
    have hobj_j' : dgPathDiagonalObj K x (F.obj j) =
        directDGObject (dgInvObj (x.nerveSimplex.obj j.as.down)) := rfl
    change (CategoryTheory.nerveMap
          (CategoryTheory.SimplicialThickening.functorMap
            (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap i j) ≫
        dgPathDiagonalMap K x (F.obj i) (F.obj j)) ≫ eqToHom rfl = _
    rw [dgPathDiagonalMap_pos_pos x h0i' h0j' hij' hFi hFj
      (OrdinaryToSimplicialNerve.uliftFin_down_mono hij) hobj_i' hobj_j']
    simp only [eqToHom_refl, Category.comp_id, ← Category.assoc]
    have hmor : directDGMorphismOfComplexHom
        (dgPathDiagonalInvArrow x (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)) =
      directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
        (x.nerveSimplex.map (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij))) := by
      apply (directDGToComplexHomEquiv _ _).injective
      erw [Equiv.apply_symm_apply]
      dsimp only [dgPathDiagonalInvArrow, dgInvCounitIso]
      have hnat := directDGSimplicialCategoryOrdinaryEquivalence.counitIso.hom.naturality
        (x.nerveSimplex.map (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)))
      have hnat' : directDGToComplexFunctor.map
            (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
              (x.nerveSimplex.map (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)))) ≫
          (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app _).hom =
        (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app _).hom ≫
          x.nerveSimplex.map (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)) := hnat
      erw [← Category.assoc, ← hnat', Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [hmor]
    erw [eqToHom_refl, Category.id_comp, Category.comp_id]
    have htu : CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap i j) ≫
        toUnit (CategoryTheory.nerve (F.obj i ⟶ F.obj j)) =
        toUnit (CategoryTheory.nerve (i ⟶ j)) := toUnit_unique _ _
    erw [← Category.assoc (CategoryTheory.nerveMap _), htu]
    change _ = OrdinaryToSimplicialNerve.coherentMapOfChain DirectDGSimplicialCategory
      ((CategoryTheory.nerveMap directDGSimplicialCategoryOrdinaryEquivalence.inverse).app (op ⦋n⦌)
        x.nerveSimplex) i j
    dsimp only [OrdinaryToSimplicialNerve.coherentMapOfChain]
    simp only [hij, ↓reduceDIte]
    rfl
  · apply NatTrans.ext; funext Δ; ext p
    exact (hij (CategoryTheory.SimplicialThickening.Path.le (p.obj 0))).elim

private lemma yonedaEquiv_stdSimplex_map_comp_local {X : SSet.{1}} {m n : SimplexCategory}
    (θ : m ⟶ n) (f : SSet.stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.map θ ≫ f) = X.map θ.op (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  change (f.app (op m)) ((SSet.stdSimplex.obj n).map θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 n))) = _
  exact congrArg (fun g ↦ g (SSet.stdSimplex.objEquiv.symm (𝟙 n))) (f.naturality θ.op)

private lemma dgPathDiagonalCoherentSimplex_join_left (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    leftConeVertex n ≫
      ((leftConeStdSimplexIso n).hom ≫
        (SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm
          (dgPathDiagonalCoherentSimplex K x)) =
      (SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm (dgDirectNerveVertex K) := by
  rw [← Category.assoc, leftConeVertex_comp_leftConeStdSimplexIso n]
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_stdSimplex_map_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact dgPathDiagonalCoherentSimplex_zeroVertex K x

/-- The under-slice `n`-simplex of `underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K)`
associated to `x : DGPathDiagonalSimplex K (op ⦋n⦌)`. -/
private noncomputable def dgPathDiagonalUnderSliceSimplex (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    (underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K)).obj (op ⦋n⦌) := by
  let F0 := emptyAugmentation.{1}.obj (Δ[0] : SSet.{1})
  let GN := emptyAugmentation.{1}.obj directDGHomotopyCoherentNerve
  let a0 := emptyAugmentation.{1}.map
    ((SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm (dgDirectNerveVertex K))
  let φ : simplicialJoin (Δ[0] : SSet.{1}) (Δ[n] : SSet.{1}) ⟶ directDGHomotopyCoherentNerve :=
    (leftConeStdSimplexIso n).hom ≫
      (SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm
        (dgPathDiagonalCoherentSimplex K x)
  let cone := fixedBaseDayConvolutionMapOfJoin φ
    ((SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm (dgDirectNerveVertex K))
    (dgPathDiagonalCoherentSimplex_join_left K x)
  exact SSet.yonedaEquiv
    ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) a0).symm cone)

/-- Simplicial morphism `dgPathSimpDiagonal K ⟶ underSlice directDGHomotopyCoherentNerve (η K)`. -/
noncomputable def dgPathSimpDiagonalToUnderSlice (K : ComplexCategory) :
    dgPathSimpDiagonal K ⟶
      underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K) where
  app U := by
    rcases U with ⟨⟨n⟩⟩
    exact TypeCat.ofHom fun x ↦ dgPathDiagonalUnderSliceSimplex K x
  naturality U V f := by
    rcases U with ⟨⟨n⟩⟩
    rcases V with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    change dgPathDiagonalUnderSliceSimplex K ((dgPathSimpDiagonal K).map f x) =
      (underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K)).map f
        (dgPathDiagonalUnderSliceSimplex K x)
    apply SSet.yonedaEquiv.symm.injective
    unfold dgPathDiagonalUnderSliceSimplex
    simp only [Equiv.symm_apply_apply]
    have hf : f = f.unop.op := rfl
    rw [hf, ← SSet.yonedaEquiv_symm_naturality_left]
    simp only [Equiv.symm_apply_apply]
    let F0 := emptyAugmentation.{1}.obj (Δ[0] : SSet.{1})
    let GN := emptyAugmentation.{1}.obj directDGHomotopyCoherentNerve
    let a0 := emptyAugmentation.{1}.map
      ((SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm (dgDirectNerveVertex K))
    let g : (Δ[m] : SSet.{1}) ⟶ (Δ[n] : SSet.{1}) := SSet.stdSimplex.map f.unop
    let _ := augmentedDayConvolution F0 (emptyAugmentation.{1}.obj (Δ[m] : SSet.{1}))
    let _ := augmentedDayConvolution F0 (emptyAugmentation.{1}.obj (Δ[n] : SSet.{1}))
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[m] : SSet.{1}) a0).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0 GN a0 g
      ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) a0).symm
        (fixedBaseDayConvolutionMapOfJoin
          ((leftConeStdSimplexIso n).hom ≫
            (SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm
              (dgPathDiagonalCoherentSimplex K x))
          ((SSet.yonedaEquiv (X := directDGHomotopyCoherentNerve)).symm (dgDirectNerveVertex K))
          (dgPathDiagonalCoherentSimplex_join_left K x)))
    rw [hpre, Equiv.apply_symm_apply]
    dsimp only [fixedBaseDayConvolutionMapOfJoin, FixedBaseDayConvolutionMap,
      augmentedDayTensorLeft, id]
    rw [← emptyAugmentation.map_id,
      ← leftCone_augmentedJoinMapOfUnderlying_precomp (𝟙 (Δ[0] : SSet.{1})) g _]
    apply congrArg (augmentedJoinMapOfUnderlying (Δ[0] : SSet.{1}) (Δ[m] : SSet.{1})
      directDGHomotopyCoherentNerve)
    rw [← Category.assoc, leftConeStdSimplexIso_map f.unop, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (dgPathDiagonalCoherentSimplex_naturality K f.unop x).symm

lemma dgPathSimpDiagonalToUnderSlice_comp_proj (K : ComplexCategory) :
    dgPathSimpDiagonalToUnderSlice K ≫
        underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K) =
      dgPathSimpDiagonalProj K ≫ metrizableComplexNerveToDirectDGHomotopyCoherentNerve := by
  apply NatTrans.ext; funext U; rcases U with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext; intro x
  have hproj := congrArg SSet.yonedaEquiv
    (underSliceProjection_comp_eq_fixedBaseCone
      directDGHomotopyCoherentNerve (dgDirectNerveVertex K) (Δ[n] : SSet.{1})
      (SSet.yonedaEquiv.symm (dgPathDiagonalUnderSliceSimplex K x)))
  change (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K)).app (op ⦋n⦌)
      (dgPathDiagonalUnderSliceSimplex K x) = _
  have hl : (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K)).app (op ⦋n⦌)
      (dgPathDiagonalUnderSliceSimplex K x) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (dgPathDiagonalUnderSliceSimplex K x) ≫
        underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K)) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hl, hproj]
  dsimp only [dgPathDiagonalUnderSliceSimplex]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  dsimp only [fixedBaseDayConvolutionMapOfJoin, FixedBaseDayConvolutionMap]
  erw [forgetAugmentation_augmentedJoinMapOfUnderlying]
  erw [← Category.assoc, simplicialJoinRightInclusion_leftConeStdSimplexIso n,
    yonedaEquiv_stdSimplex_map_comp_local, Equiv.apply_symm_apply]
  exact dgPathDiagonalCoherentSimplex_d0 K x

/-- **The fiberwise comparison morphism `Φ : dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K`**
over `nerve ComplexCategory`. -/
noncomputable def dgPathSimpDiagonalToPullback (K : ComplexCategory) :
    dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K :=
  pullback.lift
    (dgPathSimpDiagonalProj K)
    (dgPathSimpDiagonalToUnderSlice K)
    (dgPathSimpDiagonalToUnderSlice_comp_proj K).symm

@[reassoc (attr := simp)]
lemma dgPathSimpDiagonalToPullback_comp_proj (K : ComplexCategory) :
    dgPathSimpDiagonalToPullback K ≫ dgPathUnderSlicePullbackProj K =
      dgPathSimpDiagonalProj K :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma dgPathSimpDiagonalToPullback_comp_toDirect (K : ComplexCategory) :
    dgPathSimpDiagonalToPullback K ≫ dgPathUnderSlicePullbackToDirect K =
      dgPathSimpDiagonalToUnderSlice K :=
  pullback.lift_snd _ _ _

lemma dgPathSimpDiagonalToPullback_preservesMarking (K : ComplexCategory) :
    ∀ e : (dgPathSimpDiagonal K) _⦋1⦌,
      (dgPathSimpDiagonalMarking K).marked e →
        (dgPathUnderSlicePullbackMarking K).marked
          ((dgPathSimpDiagonalToPullback K).app (op ⦋1⦌) e) := by
  intro e he
  change chainHomotopyEquivalenceEdgeMarking.marked
    (((dgPathSimpDiagonalToPullback K) ≫ dgPathUnderSlicePullbackProj K).app (op ⦋1⦌) e)
  rw [dgPathSimpDiagonalToPullback_comp_proj]
  exact he

/-- **Bisimplicial `(p, q)` upgrade into `dgPathSimpDiagonal K`**:
given `σ : (nerve ComplexCategory)_p` and `α : K ⟶ (dgPathSimp.obj (op ⦋q⦌)).obj (σ.obj 0)`,
produces a simplicial morphism `Δ[p] ⊗ Δ[q] ⟶ dgPathSimpDiagonal K` over `fst ≫ σ`. -/
def dgPathBisimplicialToDiagonal (K : ComplexCategory) {p q : ℕ}
    (σ : (CategoryTheory.nerve ComplexCategory).obj (op ⦋p⦌))
    (α : K ⟶ (dgPathSimp.obj (op ⦋q⦌)).obj (σ.obj ⟨0, Nat.zero_lt_succ p⟩)) :
    (Δ[p] : SSet.{1}) ⊗ (Δ[q] : SSet.{1}) ⟶ dgPathSimpDiagonal K where
  app Δ := TypeCat.ofHom fun θ ↦
    let θ₁ : Δ.unop ⟶ ⦋p⦌ := SSet.stdSimplex.objEquiv θ.1
    let θ₂ : Δ.unop ⟶ ⦋q⦌ := SSet.stdSimplex.objEquiv θ.2
    { nerveSimplex := (CategoryTheory.nerve ComplexCategory).map θ₁.op σ
      pathArrow :=
        α ≫ (dgPathSimp.map θ₂.op).app (σ.obj ⟨0, Nat.zero_lt_succ p⟩) ≫
          (dgPathSimp.obj Δ).map
            (σ.map (homOfLE (Fin.zero_le (θ₁.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)))) }
  naturality Δ₁ Δ₂ η := by
    ext θ
    let θ₁ : Δ₁.unop ⟶ ⦋p⦌ := SSet.stdSimplex.objEquiv θ.1
    let θ₂ : Δ₁.unop ⟶ ⦋q⦌ := SSet.stdSimplex.objEquiv θ.2
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · exact (congrArg (fun φ ↦ φ σ)
        ((CategoryTheory.nerve ComplexCategory).map_comp θ₁.op η)).symm
    · change (α ≫ (dgPathSimp.map (η.unop ≫ θ₂).op).app (σ.obj ⟨0, Nat.zero_lt_succ p⟩) ≫
          (dgPathSimp.obj Δ₂).map
            (σ.map (homOfLE (Fin.zero_le ((η.unop ≫ θ₁).toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))) ≫
          eqToHom rfl =
        (α ≫ (dgPathSimp.map θ₂.op).app (σ.obj ⟨0, Nat.zero_lt_succ p⟩) ≫
          (dgPathSimp.obj Δ₁).map
            (σ.map (homOfLE (Fin.zero_le (θ₁.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))) ≫
        (dgPathSimp.map η).app (σ.obj (θ₁.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)) ≫
        (dgPathSimp.obj Δ₂).map
          (σ.map (homOfLE (θ₁.toOrderHom.monotone (Fin.zero_le (η.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)))))
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
      rw [← Category.assoc ((dgPathSimp.obj Δ₁).map _), (dgPathSimp.map η).naturality,
        Category.assoc, ← Functor.map_comp (dgPathSimp.obj Δ₂), ← σ.map_comp]
      have hmap : dgPathSimp.map (η.unop ≫ θ₂).op = dgPathSimp.map θ₂.op ≫ dgPathSimp.map η :=
        dgPathSimp.map_comp θ₂.op η
      rw [hmap, NatTrans.comp_app, Category.assoc]
      rfl

/-- **Bisimplicial `(p, q)` cotensor comparison `Δ[p] ⊗ Δ[q] ⟶ dgPathUnderSlicePullback K`**:
maps `(σ : N(C)_p, α : K ⟶ Path_q(σ(0)))` to `Δ[p] ⊗ Δ[q] ⟶ dgPathUnderSlicePullback K`
over `fst ≫ σ`, restricting on the diagonal `p = q` to `dgPathSimpDiagonalToPullback K`. -/
noncomputable def dgPathBisimplicialToCotensor (K : ComplexCategory) {p q : ℕ}
    (σ : (CategoryTheory.nerve ComplexCategory).obj (op ⦋p⦌))
    (α : K ⟶ (dgPathSimp.obj (op ⦋q⦌)).obj (σ.obj ⟨0, Nat.zero_lt_succ p⟩)) :
    (Δ[p] : SSet.{1}) ⊗ (Δ[q] : SSet.{1}) ⟶ dgPathUnderSlicePullback K :=
  dgPathBisimplicialToDiagonal K σ α ≫ dgPathSimpDiagonalToPullback K

lemma dgPathBisimplicialToCotensor_comp_proj (K : ComplexCategory) {p q : ℕ}
    (σ : (CategoryTheory.nerve ComplexCategory).obj (op ⦋p⦌))
    (α : K ⟶ (dgPathSimp.obj (op ⦋q⦌)).obj (σ.obj ⟨0, Nat.zero_lt_succ p⟩)) :
    dgPathBisimplicialToCotensor K σ α ≫ dgPathUnderSlicePullbackProj K =
      CategoryTheory.CartesianMonoidalCategory.fst (Δ[p] : SSet.{1}) (Δ[q] : SSet.{1}) ≫
        SSet.yonedaEquiv.symm σ := by
  dsimp only [dgPathBisimplicialToCotensor]
  rw [Category.assoc, dgPathSimpDiagonalToPullback_comp_proj]
  ext Δ θ; rfl

lemma dgPathBisimplicialToCotensor_diag (K : ComplexCategory) {n : ℕ}
    (x : DGPathDiagonalSimplex K (op ⦋n⦌)) :
    CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (Δ[n] : SSet.{1})) (𝟙 (Δ[n] : SSet.{1})) ≫
        dgPathBisimplicialToCotensor K x.nerveSimplex x.pathArrow =
      SSet.yonedaEquiv.symm ((dgPathSimpDiagonalToPullback K).app (op ⦋n⦌) x) := by
  dsimp only [dgPathBisimplicialToCotensor]
  rw [← Category.assoc]
  have hdiag :
      CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (Δ[n] : SSet.{1})) (𝟙 (Δ[n] : SSet.{1})) ≫
          dgPathBisimplicialToDiagonal K x.nerveSimplex x.pathArrow =
        SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    erw [Equiv.apply_symm_apply]
  rw [hdiag]
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply]

lemma dgPathBisimplicialToCotensor_naturality_right (K : ComplexCategory) {p q q' : ℕ}
    (σ : (CategoryTheory.nerve ComplexCategory).obj (op ⦋p⦌))
    (α : K ⟶ (dgPathSimp.obj (op ⦋q⦌)).obj (σ.obj ⟨0, Nat.zero_lt_succ p⟩))
    (η : ⦋q'⦌ ⟶ ⦋q⦌) :
    (𝟙 (Δ[p] : SSet.{1}) ⊗ₘ SSet.stdSimplex.map η) ≫
        dgPathBisimplicialToCotensor K σ α =
      dgPathBisimplicialToCotensor K σ
        (α ≫ (dgPathSimp.map η.op).app (σ.obj ⟨0, Nat.zero_lt_succ p⟩)) := by
  dsimp only [dgPathBisimplicialToCotensor]
  rw [← Category.assoc]
  congr 1
  ext Δ θ
  refine DGPathDiagonalSimplex.ext rfl ?_
  change (α ≫ (dgPathSimp.map (SSet.stdSimplex.objEquiv θ.2 ≫ η).op).app _ ≫ _) ≫ eqToHom rfl =
    ((α ≫ (dgPathSimp.map η.op).app _) ≫ (dgPathSimp.map (SSet.stdSimplex.objEquiv θ.2).op).app _ ≫ _)
  have hcomp : dgPathSimp.map (SSet.stdSimplex.objEquiv θ.2 ≫ η).op =
      dgPathSimp.map η.op ≫ dgPathSimp.map (SSet.stdSimplex.objEquiv θ.2).op :=
    dgPathSimp.map_comp η.op (SSet.stdSimplex.objEquiv θ.2).op
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  erw [hcomp]
  change α ≫ ((dgPathSimp.map η.op).app (σ.obj ⟨0, Nat.zero_lt_succ p⟩) ≫
      (dgPathSimp.map (SSet.stdSimplex.objEquiv θ.2).op).app (σ.obj ⟨0, Nat.zero_lt_succ p⟩)) ≫
      (dgPathSimp.obj Δ).map (σ.map (homOfLE _)) = _
  rw [Category.assoc]
  rfl

lemma dgPathBisimplicialToCotensor_naturality_left (K : ComplexCategory) {p p' q : ℕ}
    (σ : (CategoryTheory.nerve ComplexCategory).obj (op ⦋p⦌))
    (α : K ⟶ (dgPathSimp.obj (op ⦋q⦌)).obj (σ.obj ⟨0, Nat.zero_lt_succ p⟩))
    (η : ⦋p'⦌ ⟶ ⦋p⦌) :
    (SSet.stdSimplex.map η ⊗ₘ 𝟙 (Δ[q] : SSet.{1})) ≫
        dgPathBisimplicialToCotensor K σ α =
      dgPathBisimplicialToCotensor K
        ((CategoryTheory.nerve ComplexCategory).map η.op σ)
        (α ≫ (dgPathSimp.obj (op ⦋q⦌)).map
          (σ.map (homOfLE (Fin.zero_le (η.toOrderHom ⟨0, Nat.zero_lt_succ p'⟩))))) := by
  dsimp only [dgPathBisimplicialToCotensor]
  rw [← Category.assoc]
  congr 1
  ext Δ θ
  let θ₁ : Δ.unop ⟶ ⦋p'⦌ := SSet.stdSimplex.objEquiv θ.1
  let θ₂ : Δ.unop ⟶ ⦋q⦌ := SSet.stdSimplex.objEquiv θ.2
  refine DGPathDiagonalSimplex.ext ?_ ?_
  · exact (congrArg (fun φ ↦ φ σ)
      ((CategoryTheory.nerve ComplexCategory).map_comp η.op θ₁.op)).symm
  · change (α ≫ (dgPathSimp.map θ₂.op).app (σ.obj ⟨0, Nat.zero_lt_succ p⟩) ≫
        (dgPathSimp.obj Δ).map
          (σ.map (homOfLE (Fin.zero_le ((θ₁ ≫ η).toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))) ≫
        eqToHom rfl =
      (α ≫ (dgPathSimp.obj (op ⦋q⦌)).map
        (σ.map (homOfLE (Fin.zero_le (η.toOrderHom ⟨0, Nat.zero_lt_succ p'⟩))))) ≫
      (dgPathSimp.map θ₂.op).app (σ.obj (η.toOrderHom ⟨0, Nat.zero_lt_succ p'⟩)) ≫
      (dgPathSimp.obj Δ).map
        (σ.map (homOfLE (η.toOrderHom.monotone (Fin.zero_le (θ₁.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)))))
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    rw [← Category.assoc ((dgPathSimp.obj (op ⦋q⦌)).map _), (dgPathSimp.map θ₂.op).naturality,
      Category.assoc, ← Functor.map_comp (dgPathSimp.obj Δ), ← σ.map_comp]
    rfl

/-- On `dgPathSimpDiagonalIncl K`, the reversed simplex `dgPathDiagonalRevSimplex K` is
the constant (degenerate) simplex of the `0`-th morphism `f₀ : K ⟶ (σ.obj 0).right`. -/
private lemma dgPathDiagonalRevSimplex_incl (K : ComplexCategory) {n : ℕ}
    (σ : (CategoryTheory.nerve (Under K)).obj (op ⦋n⦌)) :
    dgPathDiagonalRevSimplex K ((dgPathSimpDiagonalIncl K).app (op ⦋n⦌) σ) =
      (ForgetEnrichment.homTo SSet.{0}
        (directDGMorphismOfComplexHom
          ((dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫
            (dgInvCounitIso (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right).inv))).app
        (op ⦋n⦌) PUnit.unit := by
  let L₀ : ComplexCategory := (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right
  let f₀_inv : dgInvObj K ⟶ dgInvObj L₀ :=
    (dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫ (dgInvCounitIso L₀).inv
  have hconj :
      (dgInvCounitIso K).hom ≫
        ((dgPathSimpDiagonalIncl K).app (op ⦋n⦌) σ).pathArrow ≫
        (dgPathSimp.obj (op ⦋n⦌)).map (dgInvCounitIso L₀).inv =
      f₀_inv ≫ (dgPathSimpAug (op ⦋n⦌)).app (dgInvObj L₀) := by
    dsimp only [dgPathSimpDiagonalIncl, f₀_inv]
    have hnat := (dgPathSimpAug (op ⦋n⦌)).naturality (dgInvCounitIso L₀).inv
    dsimp only [Functor.id_map] at hnat
    erw [Category.assoc, Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc]
  have haug_n :
      (dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋n⦌)
          (f₀_inv ≫ (dgPathSimpAug (op ⦋n⦌)).app (dgInvObj L₀)) =
        (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f₀_inv)).app (op ⦋n⦌)
          PUnit.unit :=
    dgPathSimp_homSSetIso_aug f₀_inv (op ⦋n⦌)
  have hconst_hom :
      (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f₀_inv)).app (op ⦋n⦌)
          PUnit.unit =
        (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).map
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          ((ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f₀_inv)).app (op ⦋0⦌)
            PUnit.unit) := by
    have hnat := congrArg (fun φ ↦ φ PUnit.unit)
      ((ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f₀_inv)).naturality
        (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
    exact hnat
  have hrev_const :
      SimplexCategory.rev.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) =
        SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 := by
    ext i
    exact congrArg Fin.val (Fin.eq_zero _)
  have hrev_nat := congrArg (fun (φ :
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋0⦌) ⟶
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).obj (op ⦋n⦌)) ↦
      φ ((ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f₀_inv)).app (op ⦋0⦌)
        PUnit.unit))
    ((simplicialAbRevIso
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀))).inv.naturality
        (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
  change (simplicialAbRevIso _).inv.app (op ⦋n⦌)
      ((dgPathSimp_homZModuleIso (dgInvObj K) (dgInvObj L₀)).hom.app (op ⦋n⦌)
        ((dgInvCounitIso K).hom ≫ ((dgPathSimpDiagonalIncl K).app (op ⦋n⦌) σ).pathArrow ≫
          (dgPathSimp.obj (op ⦋n⦌)).map (dgInvCounitIso L₀).inv)) = _
  erw [hconj, haug_n, hconst_hom]
  change (((dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).map
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op ≫
      (simplicialAbRevIso _).inv.app (op ⦋n⦌)) _) = _
  erw [hrev_nat]
  change ((simplicialRevFunctor (ModuleCat.{0} ℤ)).obj
      (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀))).map
        (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      ((simplicialAbRevIso _).inv.app (op ⦋0⦌) _) = _
  rw [simplicialAbRevIso_inv_app_zero]
  change (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L₀)).map
      (SimplexCategory.rev.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).op _ = _
  rw [hrev_const]
  rfl

/-- On `dgPathSimpDiagonalIncl K`, `dgPathDiagonalCoherentSimplex K` agrees with
`metrizableComplexNerveToDirectDGHomotopyCoherentNerve` evaluated on `underArrowToConeArrow K σ`. -/
private lemma underArrowToConeArrow_map_eq_zero_succ (K : ComplexCategory) {n : ℕ}
    (σ : (CategoryTheory.nerve (Under K)).obj (op ⦋n⦌))
    {i' j' : Fin (n + 2)} {b : Fin (n + 1)}
    (hi' : i' = 0) (hj' : j' = b.succ) (hle : i' ≤ j') :
    (underArrowToConeArrow K σ).map (homOfLE hle) =
      eqToHom (by rw [hi']; rfl) ≫ (σ.obj b).hom ≫ eqToHom (by rw [hj']; rfl) := by
  subst hi'; subst hj'
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact underArrowToConeArrow_map_zero_succ K σ b

private lemma underArrowToConeArrow_map_eq_succ_succ (K : ComplexCategory) {n : ℕ}
    (σ : (CategoryTheory.nerve (Under K)).obj (op ⦋n⦌))
    {i' j' : Fin (n + 2)} {a b : Fin (n + 1)}
    (hi' : i' = a.succ) (hj' : j' = b.succ) (hle : i' ≤ j') (hab : a ≤ b) :
    (underArrowToConeArrow K σ).map (homOfLE hle) =
      eqToHom (by rw [hi']; rfl) ≫ (σ.map (homOfLE hab)).right ≫ eqToHom (by rw [hj']; rfl) := by
  subst hi'; subst hj'
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact underArrowToConeArrow_map_succ_succ K σ hab

set_option maxRecDepth 2000 in
private lemma dgPathDiagonalCoherentSimplex_incl (K : ComplexCategory) {n : ℕ}
    (σ : (CategoryTheory.nerve (Under K)).obj (op ⦋n⦌)) :
    dgPathDiagonalCoherentSimplex K ((dgPathSimpDiagonalIncl K).app (op ⦋n⦌) σ) =
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n + 1⦌)
        (underArrowToConeArrow K σ) := by
  let x := (dgPathSimpDiagonalIncl K).app (op ⦋n⦌) σ
  have hobj : ∀ i : CategoryTheory.SimplicialThickening (ULift.{0} (Fin (n + 2))),
      dgPathDiagonalObj K x i =
      (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n + 1⦌)
        (underArrowToConeArrow K σ)).obj i := by
    intro i
    change Fin.cases (directDGObject (dgInvObj K))
        (fun j ↦ directDGObject (dgInvObj (x.nerveSimplex.obj j))) i.as.down =
      directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj
        ((underArrowToConeArrow K σ).obj i.as.down)
    by_cases h0 : i.as.down = 0
    · rw [h0]; rfl
    · let b := i.as.down.pred h0
      have hb : i.as.down = b.succ := (Fin.succ_pred _ h0).symm
      rw [hb]; rfl
  apply CategoryTheory.EnrichedFunctor.ext SSet.{0} hobj
  intro i j
  by_cases h0i : i.as.down = 0
  · by_cases h0j : j.as.down = 0
    · have hij : i.as ≤ j.as := by
        show i.as.down ≤ j.as.down; rw [h0i, h0j]
      have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj K) := by
        dsimp only [dgPathDiagonalObj]; rw [h0i]; rfl
      have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj K) := by
        dsimp only [dgPathDiagonalObj]; rw [h0j]; rfl
      have hmap_id :
          (underArrowToConeArrow K σ).map
            (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)) =
          eqToHom (by rw [h0i, h0j]) := by
        have h : homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij) =
            eqToHom (by rw [h0i, h0j]) := Subsingleton.elim _ _
        rw [h, eqToHom_map]
      apply NatTrans.ext; funext Δ; ext p
      have hR : ((metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n + 1⦌)
            (underArrowToConeArrow K σ)).map i j).app Δ p =
        (toUnit _ ≫ ForgetEnrichment.homTo SSet.{0}
          (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
            ((underArrowToConeArrow K σ).map
              (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij))))).app Δ p := by
        change (OrdinaryToSimplicialNerve.coherentMapOfChain DirectDGSimplicialCategory
          ((CategoryTheory.nerveMap directDGSimplicialCategoryOrdinaryEquivalence.inverse).app
            (op ⦋n + 1⦌) (underArrowToConeArrow K σ)) i j).app Δ p = _
        dsimp only [OrdinaryToSimplicialNerve.coherentMapOfChain]
        simp only [hij, ↓reduceDIte]
        rfl
      refine Eq.trans ?_ hR.symm
      rw [hmap_id, eqToHom_map]
      dsimp only [dgPathDiagonalCoherentSimplex, dgPathDiagonalMap]
      simp only [h0i, h0j, ↓reduceDIte]
      have hgen : ∀ {X Y X' Y' : DirectDGSimplicialCategory}
          (hX : X = X') (hY : Y = Y') (hXY : X = Y) (hXY' : X' = Y'),
          (((toUnit (CategoryTheory.nerve (i ⟶ j)) ≫
              ForgetEnrichment.homTo SSet.{0} (eqToHom hXY)) ≫
              eqToHom (by rw [hX, hY])).app Δ) p =
          (toUnit (CategoryTheory.nerve (i ⟶ j)) ≫
            ForgetEnrichment.homTo SSet.{0} (eqToHom hXY')).app Δ p := by
        rintro X Y _ _ rfl rfl hXY hXY'; subst hXY
        simp only [eqToHom_refl, Category.comp_id]
      exact hgen (hobj i) (hobj j) _ _
    · let b : Fin (n + 1) := j.as.down.pred h0j
      have hb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
      have hij : i.as ≤ j.as := by
        show i.as.down ≤ j.as.down; rw [h0i]; exact Fin.zero_le _
      have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj K) := by
        dsimp only [dgPathDiagonalObj]; rw [h0i]; rfl
      have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (σ.obj b).right) := by
        dsimp only [dgPathDiagonalObj]; rw [hb]; rfl
      let f_b_inv : dgInvObj K ⟶ dgInvObj (σ.obj b).right :=
        (dgInvCounitIso K).hom ≫ (σ.obj b).hom ≫ (dgInvCounitIso (σ.obj b).right).inv
      have hf_comp :
          ((dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫
            (dgInvCounitIso (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right).inv) ≫
            dgPathDiagonalInvArrow x (Fin.zero_le b) = f_b_inv := by
        dsimp only [dgPathDiagonalInvArrow, f_b_inv, x, dgPathSimpDiagonalIncl]
        erw [Category.assoc, Category.assoc, ← Category.assoc (dgInvCounitIso _).inv,
          Iso.inv_hom_id, Category.id_comp, ← Category.assoc ((σ.obj _).hom), Under.w]
        rfl
      have hmor_b :
          directDGMorphismOfComplexHom f_b_inv =
            eqToHom (by rw [h0i]; rfl) ≫
            directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
              ((underArrowToConeArrow K σ).map
                (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij))) ≫
            eqToHom (by rw [hb]; rfl) := by
        have hcone :
            (underArrowToConeArrow K σ).map
              (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)) =
            eqToHom (by rw [h0i]; rfl) ≫ (σ.obj b).hom ≫ eqToHom (by rw [hb]; rfl) :=
          underArrowToConeArrow_map_eq_zero_succ K σ h0i hb
            (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)
        rw [hcone, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
          Category.assoc, Category.assoc]
        simp only [eqToHom_trans_assoc, eqToHom_trans]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        apply (directDGToComplexHomEquiv _ _).injective
        erw [Equiv.apply_symm_apply]
        dsimp only [f_b_inv, dgInvCounitIso]
        have hnat := directDGSimplicialCategoryOrdinaryEquivalence.counitIso.hom.naturality
          (σ.obj b).hom
        change directDGToComplexFunctor.map
              (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map (σ.obj b).hom) ≫
            (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app _).hom =
          (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app _).hom ≫ (σ.obj b).hom
          at hnat
        erw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rfl
      apply NatTrans.ext; funext Δ; ext p
      cases Δ with
      | op Δ =>
      have hR : ((metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n + 1⦌)
            (underArrowToConeArrow K σ)).map i j).app (op Δ) p =
        (toUnit (CategoryTheory.nerve (i ⟶ j)) ≫ ForgetEnrichment.homTo SSet.{0}
          (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
            ((underArrowToConeArrow K σ).map
              (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij))))).app (op Δ) p := by
        change (OrdinaryToSimplicialNerve.coherentMapOfChain DirectDGSimplicialCategory
          ((CategoryTheory.nerveMap directDGSimplicialCategoryOrdinaryEquivalence.inverse).app
            (op ⦋n + 1⦌) (underArrowToConeArrow K σ)) i j).app (op Δ) p = _
        dsimp only [OrdinaryToSimplicialNerve.coherentMapOfChain]
        simp only [hij, ↓reduceDIte]
        rfl
      refine Eq.trans ?_ hR.symm
      change (eqToHom (by rw [hobj i, hobj j] :
          (dgPathDiagonalObj K x i ⟶[SSet.{0}] dgPathDiagonalObj K x j) = _) :
          (dgPathDiagonalObj K x i ⟶[SSet.{0}] dgPathDiagonalObj K x j) ⟶ _).app (op Δ)
          ((dgPathDiagonalMap K x i j).app (op Δ) p) = _
      rw [dgPathDiagonalMap_zero_pos x h0i h0j hb hobj_i hobj_j Δ (by rw [hobj_i, hobj_j]; rfl),
        dgPathDiagonalRevSimplex_incl K σ]
      have hnat_hom := congrArg (fun φ ↦ φ PUnit.unit)
        ((ForgetEnrichment.homTo SSet.{0}
          (directDGMorphismOfComplexHom
            ((dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫
              (dgInvCounitIso (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right).inv))).naturality
          (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j) p).op)
      erw [← hnat_hom]
      have hpost_val :
          (zModuleSimplicialForget.map
            (dgMappingDirectZModulePostcomp (dgInvObj K)
              (dgPathDiagonalInvArrow x (Fin.zero_le b)))).app (op Δ)
            ((ForgetEnrichment.homTo SSet.{0}
              (directDGMorphismOfComplexHom
                ((dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫
                  (dgInvCounitIso (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right).inv))).app (op Δ)
              PUnit.unit) =
          (ForgetEnrichment.homTo SSet.{0} (directDGMorphismOfComplexHom f_b_inv)).app (op Δ)
            PUnit.unit := by
        have hcomp_dg :
            directDGMorphismOfComplexHom
                ((dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫
                  (dgInvCounitIso (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right).inv) ≫
              directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x (Fin.zero_le b)) =
            directDGMorphismOfComplexHom f_b_inv := by
          exact (directDGMorphismOfComplexHom_comp _ _).trans
            (congrArg directDGMorphismOfComplexHom hf_comp)
        have hcomp_hom :=
          homTo_comp_app
            (directDGMorphismOfComplexHom
              ((dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫
                (dgInvCounitIso (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right).inv))
            (directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x (Fin.zero_le b)))
            (op Δ)
        rw [hcomp_dg] at hcomp_hom
        let α_hom : (dgMappingDirectZModuleSSet (dgInvObj K)
            (dgInvObj (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right)).obj (op Δ) :=
          (ForgetEnrichment.homTo SSet.{0}
            (directDGMorphismOfComplexHom
              ((dgInvCounitIso K).hom ≫ (σ.obj ⟨0, Nat.zero_lt_succ n⟩).hom ≫
                (dgInvCounitIso (σ.obj ⟨0, Nat.zero_lt_succ n⟩).right).inv))).app (op Δ)
            PUnit.unit
        have hpf := (dgMappingDirectZModulePostcomp_forget (dgInvObj K)
          (dgPathDiagonalInvArrow x (Fin.zero_le b)) (op Δ) α_hom).symm
        exact hpf.trans hcomp_hom.symm
      erw [hpost_val]
      have hgen : ∀ {X Y X' Y' : DirectDGSimplicialCategory}
          {A B : ComplexCategory}
          (hXA : X = directDGObject A) (hYB : Y = directDGObject B)
          (hX : X = X') (hY : Y = Y')
          (h1 : (dgMappingDirectZModuleSSet A B).obj (op Δ) = (X ⟶[SSet.{0}] Y).obj (op Δ))
          (g : directDGObject A ⟶ directDGObject B)
          (g' : X' ⟶ Y')
          (hg : g = eqToHom (hX.symm.trans hXA).symm ≫ g' ≫ eqToHom (hY.symm.trans hYB)),
          (eqToHom (by rw [hX, hY] : (X ⟶[SSet.{0}] Y) = (X' ⟶[SSet.{0}] Y')) :
            (X ⟶[SSet.{0}] Y) ⟶ (X' ⟶[SSet.{0}] Y')).app (op Δ)
            (cast h1 ((ForgetEnrichment.homTo SSet.{0} g).app (op Δ) PUnit.unit)) =
          (toUnit (CategoryTheory.nerve (i ⟶ j)) ≫
            ForgetEnrichment.homTo SSet.{0} g').app (op Δ) p := by
        rintro _ _ _ _ A B rfl rfl rfl rfl h1 g g' hg
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
        subst hg
        rfl
      exact hgen hobj_i hobj_j (hobj i) (hobj j) _ _ _ hmor_b
  · by_cases h0j : j.as.down = 0
    · apply NatTrans.ext; funext Δ; ext p
      exfalso
      have hle := OrdinaryToSimplicialNerve.uliftFin_down_mono
        (CategoryTheory.SimplicialThickening.Path.le (p.obj 0))
      rw [h0j] at hle
      exact h0i (Fin.le_zero_iff.mp hle)
    · let a : Fin (n + 1) := i.as.down.pred h0i
      let b : Fin (n + 1) := j.as.down.pred h0j
      have ha : i.as.down = a.succ := (Fin.succ_pred _ h0i).symm
      have hb : j.as.down = b.succ := (Fin.succ_pred _ h0j).symm
      by_cases hij : i.as ≤ j.as
      · have hab : a ≤ b := Fin.succ_le_succ_iff.mp
          (by simpa only [a, b, Fin.succ_pred] using
            OrdinaryToSimplicialNerve.uliftFin_down_mono hij)
        have hobj_i : dgPathDiagonalObj K x i = directDGObject (dgInvObj (σ.obj a).right) := by
          dsimp only [dgPathDiagonalObj]; rw [ha]; rfl
        have hobj_j : dgPathDiagonalObj K x j = directDGObject (dgInvObj (σ.obj b).right) := by
          dsimp only [dgPathDiagonalObj]; rw [hb]; rfl
        change dgPathDiagonalMap K x i j ≫ eqToHom (by rw [hobj i, hobj j]; rfl) = _
        rw [dgPathDiagonalMap_pos_pos x h0i h0j hij ha hb hab hobj_i hobj_j]
        have hmor_ab :
            directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hab) =
              eqToHom (by rw [ha]; rfl) ≫
              directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
                ((underArrowToConeArrow K σ).map
                  (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij))) ≫
              eqToHom (by rw [hb]; rfl) := by
          have hcone :
              (underArrowToConeArrow K σ).map
                (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)) =
              eqToHom (by rw [ha]; rfl) ≫ (σ.map (homOfLE hab)).right ≫ eqToHom (by rw [hb]; rfl) :=
            underArrowToConeArrow_map_eq_succ_succ K σ ha hb
              (OrdinaryToSimplicialNerve.uliftFin_down_mono hij) hab
          rw [hcone, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
            Category.assoc, Category.assoc]
          simp only [eqToHom_trans_assoc, eqToHom_trans]
          erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          apply (directDGToComplexHomEquiv _ _).injective
          erw [Equiv.apply_symm_apply]
          dsimp only [dgPathDiagonalInvArrow, dgInvCounitIso, x, dgPathSimpDiagonalIncl]
          have hnat := directDGSimplicialCategoryOrdinaryEquivalence.counitIso.hom.naturality
            (σ.map (homOfLE hab)).right
          change directDGToComplexFunctor.map
                (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
                  (σ.map (homOfLE hab)).right) ≫
              (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app _).hom =
            (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app _).hom ≫
              (σ.map (homOfLE hab)).right at hnat
          erw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rfl
        have hR : (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋n + 1⦌)
              (underArrowToConeArrow K σ)).map i j =
          toUnit (CategoryTheory.nerve (i ⟶ j)) ≫ ForgetEnrichment.homTo SSet.{0}
            (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
              ((underArrowToConeArrow K σ).map
                (homOfLE (OrdinaryToSimplicialNerve.uliftFin_down_mono hij)))) := by
          change OrdinaryToSimplicialNerve.coherentMapOfChain DirectDGSimplicialCategory
            ((CategoryTheory.nerveMap directDGSimplicialCategoryOrdinaryEquivalence.inverse).app
              (op ⦋n + 1⦌) (underArrowToConeArrow K σ)) i j = _
          dsimp only [OrdinaryToSimplicialNerve.coherentMapOfChain]
          simp only [hij, ↓reduceDIte]
          rfl
        rw [hR]
        have hgen : ∀ {X Y X' Y' : DirectDGSimplicialCategory}
            {A B : DirectDGSimplicialCategory}
            (hXA : X = A) (hYB : Y = B) (hX : X = X') (hY : Y = Y')
            (g : A ⟶ B) (g' : X' ⟶ Y')
            (hg : g = eqToHom (hX.symm.trans hXA).symm ≫ g' ≫ eqToHom (hY.symm.trans hYB)),
            (toUnit (CategoryTheory.nerve (i ⟶ j)) ≫
              ForgetEnrichment.homTo SSet.{0} (eqToHom hXA ≫ g ≫ eqToHom hYB.symm)) ≫
              eqToHom (by rw [hX, hY]) =
            toUnit (CategoryTheory.nerve (i ⟶ j)) ≫ ForgetEnrichment.homTo SSet.{0} g' := by
          rintro _ _ _ _ _ _ rfl rfl rfl rfl g g' hg
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
          subst hg; rfl
        exact hgen hobj_i hobj_j (hobj i) (hobj j) _ _ hmor_ab
      · apply NatTrans.ext; funext Δ; ext p
        exact (hij (CategoryTheory.SimplicialThickening.Path.le (p.obj 0))).elim

/-- **Commutative triangle factoring `dgPathUnderSliceComparison K`**:
`dgPathUnderSliceComparison K = (underSliceNerveIso ComplexCategory K).hom ≫
  dgPathSimpDiagonalIncl K ≫ dgPathSimpDiagonalToPullback K`. -/
theorem dgPathUnderSliceComparison_eq_comp_dgPathSimpDiagonalToPullback (K : ComplexCategory) :
    dgPathUnderSliceComparison K =
      (underSliceNerveIso.{1, 0} ComplexCategory K).hom ≫
        dgPathSimpDiagonalIncl K ≫ dgPathSimpDiagonalToPullback K := by
  apply pullback.hom_ext
  · erw [dgPathUnderSliceComparison_comp_proj, Category.assoc, Category.assoc,
      dgPathSimpDiagonalToPullback_comp_proj, dgPathSimpDiagonalIncl_comp_proj]
    exact (underSliceNerveIso_hom_comp_forget.{1, 0}
      ComplexCategory K).symm
  · erw [dgPathUnderSliceComparison_comp_toDirect, Category.assoc, Category.assoc,
      dgPathSimpDiagonalToPullback_comp_toDirect]
    erw [← Iso.inv_comp_eq]
    apply NatTrans.ext; funext U; rcases U with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext; intro σ
    apply SSet.yonedaEquiv.symm.injective
    let F0 := emptyAugmentation.{1}.obj (Δ[0] : SSet.{1})
    let GC := emptyAugmentation.{1}.obj (CategoryTheory.nerve ComplexCategory)
    let GN := emptyAugmentation.{1}.obj directDGHomotopyCoherentNerve
    let aC := emptyAugmentation.{1}.map
      ((SSet.yonedaEquiv (X := CategoryTheory.nerve ComplexCategory)).symm
        (CategoryTheory.nerveEquiv.symm K))
    let aN := emptyAugmentation.{1}.map
      (SSet.yonedaEquiv.symm (dgDirectNerveVertex K))
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) aN).injective
    apply Subtype.ext
    have hL :
        SSet.yonedaEquiv.symm
          (((underSliceNerveIso.{1, 0} ComplexCategory K).inv ≫
            underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve
              (CategoryTheory.nerveEquiv.symm K)).app (op ⦋n⦌) σ) =
        SSet.yonedaEquiv.symm
          ((underSliceNerveIso.{1, 0} ComplexCategory K).inv.app
            (op ⦋n⦌) σ) ≫
          underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve
            (CategoryTheory.nerveEquiv.symm K) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hempty_ext : ∀ {A : AugmentedSSet.{1}} {B : SSet.{1}}
        {u v : A ⟶ emptyAugmentation.{1}.obj B},
        forgetAugmentation.{1}.map u = forgetAugmentation.{1}.map v → u = v := by
      intro A B u v h
      apply NatTrans.ext; funext x; rcases x with ⟨Δ | _⟩
      · exact congrArg (fun (f : forgetAugmentation.{1}.obj A ⟶ B) ↦ f.app (op Δ)) h
      · exact (emptyAugmentationStarIsTerminal B).hom_ext _ _
    apply hempty_ext
    rw [hL]
    erw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst]
    erw [Functor.map_comp]
    have hR_map :
        forgetAugmentation.{1}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 GN
              (underSlice (CategoryTheory.nerve ComplexCategory)
                (CategoryTheory.nerveEquiv.symm K)) aN)
            (underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve
              (CategoryTheory.nerveEquiv.symm K))).1 =
        forgetAugmentation.{1}.map
          (underSliceUniversalCone (CategoryTheory.nerve ComplexCategory)
            (CategoryTheory.nerveEquiv.symm K)).1 ≫
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve := by
      unfold underSliceMap
      erw [Equiv.apply_symm_apply]
      exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
    erw [hR_map]
    erw [← Category.assoc, ← Functor.map_comp]
    have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0 GC aC
      (SSet.yonedaEquiv.symm ((underSliceNerveIso.{1, 0} ComplexCategory K).inv.app (op ⦋n⦌) σ))
      (𝟙 _)
    rw [Category.comp_id] at hpre
    erw [← hpre]
    have hinv :
        (relativeDaySliceOverMapFixedBaseEquiv F0 GC (Δ[n] : SSet.{1}) aC)
          (SSet.yonedaEquiv.symm
            ((underSliceNerveIso.{1, 0} ComplexCategory K).inv.app
              (op ⦋n⦌) σ)) =
        fixedBaseDayConvolutionMapOfJoin
          ((leftConeStdSimplexIso n).hom ≫
            (SSet.yonedaEquiv (X := CategoryTheory.nerve ComplexCategory)).symm
              (underArrowToConeArrow K σ))
          (SSet.yonedaEquiv.symm (CategoryTheory.nerveEquiv.symm K))
          (by
            erw [← Category.assoc, leftConeVertex_comp_leftConeStdSimplexIso n]
            apply SSet.yonedaEquiv.injective
            erw [yonedaEquiv_stdSimplex_map_comp_local]) := by
      dsimp only [underSliceNerveIso, underSliceNerveInv]
      erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    erw [hinv]
    dsimp only [dgPathSimpDiagonalToUnderSlice, NatTrans.comp_app, types_comp_apply]
    erw [Equiv.symm_apply_apply SSet.yonedaEquiv,
      Equiv.apply_symm_apply (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) aN)]
    erw [forgetAugmentation_augmentedJoinMapOfUnderlying,
      forgetAugmentation_augmentedJoinMapOfUnderlying]
    erw [Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (dgPathDiagonalCoherentSimplex_incl K σ).symm

end DGPathFiberwiseComparisonMap

/-!
## Section 3A: Opposite Simplicial Category & Left Mapping Space Equivalence
-/

section LeftMappingSpaceEquivalence

open CoherentNerveMappingComparison

/-- Opposite `SSet`-enriched category structure on a simplicial category `C`:
objects are wrapped elements of `C`, with `Hom_{C^op}(X, Y) = Hom_C(Y, X)` and braided
composition. -/
structure OpSSetEnriched (C : Type u) : Type u where
  unop : C

noncomputable instance opSSetEnrichedCategory
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C] :
    EnrichedCategory SSet.{u} (OpSSetEnriched C) where
  Hom X Y := Y.unop ⟶[SSet.{u}] X.unop
  id X := CategoryTheory.eId SSet.{u} X.unop
  comp X Y Z :=
    (β_ (Y.unop ⟶[SSet.{u}] X.unop) (Z.unop ⟶[SSet.{u}] Y.unop)).hom ≫
      CategoryTheory.eComp SSet.{u} Z.unop Y.unop X.unop
  id_comp X Y := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (e_comp_id SSet.{u} Y.unop X.unop) U) x
  comp_id X Y := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (e_id_comp SSet.{u} Y.unop X.unop) U) x
  assoc W X Y Z := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨f, g, h⟩
    have ha := congrArg (fun φ ↦ φ.app U (h, (g, f)))
      (e_assoc SSet.{u} Z.unop Y.unop X.unop W.unop)
    exact ha.symm

/-- The opposite simplicial category `OpSimplicialCategory C`. -/
abbrev OpSimplicialCategory (C : Type u) [Category.{u} C]
    [CategoryTheory.SimplicialCategory C] :=
  ForgetEnrichment SSet.{u} (OpSSetEnriched C)

noncomputable instance opSimplicialCategory_simplicialCategory
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C] :
    CategoryTheory.SimplicialCategory (OpSimplicialCategory C) :=
  inferInstance

/-- View an object `X : C` as an object of `OpSimplicialCategory C`. -/
def opSimpObj {C : Type u} [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    (X : C) : OpSimplicialCategory C :=
  ForgetEnrichment.of SSet.{u} ⟨X⟩

noncomputable instance opSimplicialCategory_kanComplex
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{u}] Y)]
    (X Y : OpSimplicialCategory C) :
    SSet.KanComplex (X ⟶[SSet.{u}] Y) := by
  change SSet.KanComplex ((ForgetEnrichment.to SSet.{u} Y).unop ⟶[SSet.{u}]
    (ForgetEnrichment.to SSet.{u} X).unop)
  infer_instance

/-- Reverse a vertex in `SimplicialThickening (ULift.{u} (Fin (n + 1)))`. -/
private def revThickeningObj {n : ℕ}
    (i : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1))) :=
  CategoryTheory.SimplicialThickening.mk (ULift.up i.as.down.rev)

private lemma revThickeningObj_rev {n : ℕ}
    (i : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    revThickeningObj (revThickeningObj i) = i := by
  cases i with
  | mk x =>
    cases x with
    | up a =>
      simp [revThickeningObj]

/-- Reverse a thick path `i ⟶ j` to a thick path `rev j ⟶ rev i`. -/
private def revThickeningPath {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (p : i ⟶ j) : revThickeningObj j ⟶ revThickeningObj i where
  I := (fun k : ULift.{u} (Fin (n + 1)) ↦ ULift.up k.down.rev) '' p.I
  left := ⟨j.as, p.right, rfl⟩
  right := ⟨i.as, p.left, rfl⟩
  left_le _ hk := by
    rcases hk with ⟨k, hk, rfl⟩
    exact Fin.rev_le_rev.mpr (p.le_right k hk)
  le_right _ hk := by
    rcases hk with ⟨k, hk, rfl⟩
    exact Fin.rev_le_rev.mpr (p.left_le k hk)

private def revThickeningPath_mono {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    {p q : i ⟶ j} (h : p ⟶ q) : revThickeningPath p ⟶ revThickeningPath q :=
  InducedCategory.homMk (homOfLE (Set.image_mono (leOfHom h.hom)))

private def revThickeningPathFunctor {n : ℕ}
    (i j : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    (i ⟶ j) ⥤ (revThickeningObj j ⟶ revThickeningObj i) where
  obj := revThickeningPath
  map := revThickeningPath_mono
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

private lemma revThickeningPath_id {n : ℕ}
    (i : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    revThickeningPath (𝟙 i) = 𝟙 (revThickeningObj i) := by
  apply CategoryTheory.SimplicialThickening.Path.ext
  ext x
  simp only [revThickeningPath, Set.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k = i.as := hk
    subst hk'; rfl
  · intro hx
    have hx' : x = ULift.up i.as.down.rev := hx
    subst hx'
    exact ⟨i.as, rfl, rfl⟩

private lemma revThickeningPath_comp {n : ℕ}
    {i j k : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (p : i ⟶ j) (q : j ⟶ k) :
    revThickeningPath (p ≫ q) = revThickeningPath q ≫ revThickeningPath p := by
  apply CategoryTheory.SimplicialThickening.Path.ext
  ext x
  change x ∈ (fun z : ULift.{u} (Fin (n + 1)) ↦ ULift.up z.down.rev) '' (p.I ∪ q.I) ↔
    x ∈ ((fun z : ULift.{u} (Fin (n + 1)) ↦ ULift.up z.down.rev) '' q.I) ∪
      ((fun z : ULift.{u} (Fin (n + 1)) ↦ ULift.up z.down.rev) '' p.I)
  rw [Set.image_union, Set.union_comm]

private lemma revThickeningPath_rev {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (p : i ⟶ j) :
    (revThickeningPath (revThickeningPath p)).I = p.I := by
  ext x
  simp only [revThickeningPath, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa [Fin.rev_rev] using hz
  · intro hx
    refine ⟨ULift.up x.down.rev, ⟨x, hx, rfl⟩, ?_⟩
    cases x; simp [Fin.rev_rev]

/-- Forward simplex map `SimplicialNerve (OpSimplicialCategory C) _⦋n⦌ → SimplicialNerve C _⦋n⦌`. -/
private def opSimplicialNerveToFun {C : Type u} [Category.{u} C]
    [CategoryTheory.SimplicialCategory C] {n : ℕ}
    (F : EnrichedFunctor SSet.{u}
      (CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (OpSimplicialCategory C)) :
    EnrichedFunctor SSet.{u}
      (CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))) C where
  obj i := (ForgetEnrichment.to SSet.{u} (F.obj (revThickeningObj i))).unop
  map i j :=
    CategoryTheory.nerveMap (revThickeningPathFunctor i j) ≫
      F.map (revThickeningObj j) (revThickeningObj i)
  map_id i := by
    ext U u
    have hid := ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.map_id (revThickeningObj i)) U) u
    refine Eq.trans ?_ hid
    change (F.map (revThickeningObj i) (revThickeningObj i)).app U _ =
      (F.map (revThickeningObj i) (revThickeningObj i)).app U _
    congr 1
    apply CategoryTheory.Functor.ext (fun _ ↦ revThickeningPath_id i)
      (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
  map_comp i j k := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨p, q⟩
    let q' : (revThickeningObj k ⟶[SSet.{u}] revThickeningObj j).obj U :=
      (CategoryTheory.nerveMap (revThickeningPathFunctor j k)).app U q
    let p' : (revThickeningObj j ⟶[SSet.{u}] revThickeningObj i).obj U :=
      (CategoryTheory.nerveMap (revThickeningPathFunctor i j)).app U p
    have hcomp := congrArg (fun φ ↦ φ.app U (q', p'))
      (F.map_comp (revThickeningObj k) (revThickeningObj j) (revThickeningObj i))
    refine Eq.trans ?_ hcomp
    change (F.map (revThickeningObj k) (revThickeningObj i)).app U _ =
      (F.map (revThickeningObj k) (revThickeningObj i)).app U _
    congr 1
    apply CategoryTheory.Functor.ext
      (fun a ↦ revThickeningPath_comp (p.obj a) (q.obj a))
      (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))

/-- Inverse simplex map `SimplicialNerve C _⦋n⦌ → SimplicialNerve (OpSimplicialCategory C) _⦋n⦌`. -/
private def opSimplicialNerveFromFun {C : Type u} [Category.{u} C]
    [CategoryTheory.SimplicialCategory C] {n : ℕ}
    (G : EnrichedFunctor SSet.{u}
      (CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))) C) :
    EnrichedFunctor SSet.{u}
      (CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (OpSimplicialCategory C) where
  obj i := opSimpObj (G.obj (revThickeningObj i))
  map i j :=
    CategoryTheory.nerveMap (revThickeningPathFunctor i j) ≫
      G.map (revThickeningObj j) (revThickeningObj i)
  map_id i := by
    ext U u
    have hid := ConcreteCategory.congr_hom
      (NatTrans.congr_app (G.map_id (revThickeningObj i)) U) u
    refine Eq.trans ?_ hid
    change (G.map (revThickeningObj i) (revThickeningObj i)).app U _ =
      (G.map (revThickeningObj i) (revThickeningObj i)).app U _
    congr 1
    apply CategoryTheory.Functor.ext (fun _ ↦ revThickeningPath_id i)
      (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
  map_comp i j k := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨p, q⟩
    let q' : (revThickeningObj k ⟶[SSet.{u}] revThickeningObj j).obj U :=
      (CategoryTheory.nerveMap (revThickeningPathFunctor j k)).app U q
    let p' : (revThickeningObj j ⟶[SSet.{u}] revThickeningObj i).obj U :=
      (CategoryTheory.nerveMap (revThickeningPathFunctor i j)).app U p
    have hcomp := congrArg (fun φ ↦ φ.app U (q', p'))
      (G.map_comp (revThickeningObj k) (revThickeningObj j) (revThickeningObj i))
    refine Eq.trans ?_ hcomp
    change (G.map (revThickeningObj k) (revThickeningObj i)).app U _ =
      (G.map (revThickeningObj k) (revThickeningObj i)).app U _
    congr 1
    apply CategoryTheory.Functor.ext
      (fun a ↦ revThickeningPath_comp (p.obj a) (q.obj a))
      (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))

/-- Canonical strict isomorphism `SimplicialNerve (OpSimplicialCategory C) ≅ (SimplicialNerve C).op`. -/
def opSimplicialNerveIso (C : Type u) [Category.{u} C]
    [CategoryTheory.SimplicialCategory C] :
    CategoryTheory.SimplicialNerve (OpSimplicialCategory C) ≅
      (CategoryTheory.SimplicialNerve C).op where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun F ↦ SSet.opObjEquiv.symm (opSimplicialNerveToFun F)
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        rcases Δ₁ with ⟨⟨m⟩⟩; rcases Δ₂ with ⟨⟨n⟩⟩
        apply ConcreteCategory.hom_ext; intro F
        apply SSet.opObjEquiv.injective
        dsimp only [NatTrans.comp_app, types_comp_apply]
        erw [Equiv.apply_symm_apply]
        refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) ?_
        · change (ForgetEnrichment.to SSet.{u}
              (F.obj (CategoryTheory.SimplicialThickening.mk
                (ULift.up (θ.unop.toOrderHom i.as.down.rev))))).unop =
            (ForgetEnrichment.to SSet.{u}
              (F.obj (CategoryTheory.SimplicialThickening.mk
                (ULift.up ((SimplexCategory.rev.map θ.unop).toOrderHom i.as.down).rev)))).unop
          congr 3; apply congrArg CategoryTheory.SimplicialThickening.mk; apply ULift.ext
          change (θ.unop.toOrderHom i.as.down.rev) = ((θ.unop.toOrderHom i.as.down.rev).rev).rev
          exact (Fin.rev_rev _).symm
        · intro i j
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          have h1 : revThickeningObj ((CategoryTheory.SimplicialThickening.functor
              (SimplexCategory.rev.map θ.unop).toOrderHom.uliftMap).obj i) =
            (CategoryTheory.SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).obj
              (revThickeningObj i) := by
            cases i with | mk x => cases x with | up a =>
              apply congrArg CategoryTheory.SimplicialThickening.mk; apply ULift.ext
              change ((θ.unop.toOrderHom a.rev).rev).rev = θ.unop.toOrderHom a.rev
              exact Fin.rev_rev _
          have h2 : revThickeningObj ((CategoryTheory.SimplicialThickening.functor
              (SimplexCategory.rev.map θ.unop).toOrderHom.uliftMap).obj j) =
            (CategoryTheory.SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).obj
              (revThickeningObj j) := by
            cases j with | mk x => cases x with | up a =>
              apply congrArg CategoryTheory.SimplicialThickening.mk; apply ULift.ext
              change ((θ.unop.toOrderHom a.rev).rev).rev = θ.unop.toOrderHom a.rev
              exact Fin.rev_rev _
          -- Both sides apply `F.map` to the same path chain up to `h1, h2`
          have hcast : ∀ {a₁ a₂ b₁ b₂ : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (m + 1)))}
              (ha : a₁ = a₂) (hb : b₁ = b₂)
              (q₁ : (CategoryTheory.nerve (a₁ ⟶ b₁)).obj U)
              (q₂ : (CategoryTheory.nerve (a₂ ⟶ b₂)).obj U)
              (hq : ∀ r, (q₁.obj r).I = (q₂.obj r).I),
              (F.map a₁ b₁).app U q₁ =
                (eqToHom (by rw [ha, hb] : (F.obj a₂ ⟶[SSet.{u}] F.obj b₂) =
                  (F.obj a₁ ⟶[SSet.{u}] F.obj b₁))).app U ((F.map a₂ b₂).app U q₂) := by
            rintro a₁ _ b₁ _ rfl rfl q₁ q₂ hq
            simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
            congr 1
            apply CategoryTheory.Functor.ext
              (fun r ↦ CategoryTheory.SimplicialThickening.Path.ext (hq r))
              (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
          change (eqToHom (C := SSet.{u}) _).app U ((F.map _ _).app U _) = (F.map _ _).app U _
          refine (hcast h2 h1 _ _ fun r ↦ ?_).symm
          ext z
          simp only [revThickeningPathFunctor]
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            refine ⟨ULift.up w.down.rev, ⟨w, hw, rfl⟩, ?_⟩
            apply ULift.ext; dsimp [SimplexCategory.rev]; exact (Fin.rev_rev _).symm
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            refine ⟨ULift.up ((SimplexCategory.rev.map θ.unop).toOrderHom w.down),
              ⟨w, hw, rfl⟩, ?_⟩
            apply ULift.ext; dsimp [SimplexCategory.rev, OrderHom.uliftMap]; exact Fin.rev_rev _ }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun G ↦ opSimplicialNerveFromFun (SSet.opObjEquiv G)
      naturality := fun {Δ₁ Δ₂} θ ↦ by
        rcases Δ₁ with ⟨⟨m⟩⟩; rcases Δ₂ with ⟨⟨n⟩⟩
        apply ConcreteCategory.hom_ext; intro G
        refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) ?_
        · change opSimpObj ((SSet.opObjEquiv G).obj (CategoryTheory.SimplicialThickening.mk
              (ULift.up ((SimplexCategory.rev.map θ.unop).toOrderHom i.as.down.rev)))) =
            opSimpObj ((SSet.opObjEquiv G).obj (CategoryTheory.SimplicialThickening.mk
              (ULift.up (θ.unop.toOrderHom i.as.down).rev)))
          congr 3; apply ULift.ext
          change (θ.unop.toOrderHom i.as.down.rev.rev).rev = (θ.unop.toOrderHom i.as.down).rev
          rw [Fin.rev_rev]
        · intro i j
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          have h1 : revThickeningObj ((CategoryTheory.SimplicialThickening.functor
              θ.unop.toOrderHom.uliftMap).obj i) =
            (CategoryTheory.SimplicialThickening.functor
              (SimplexCategory.rev.map θ.unop).toOrderHom.uliftMap).obj (revThickeningObj i) := by
            cases i with | mk x => cases x with | up a =>
              apply congrArg CategoryTheory.SimplicialThickening.mk
              apply ULift.ext
              change (θ.unop.toOrderHom a).rev = (θ.unop.toOrderHom a.rev.rev).rev
              rw [Fin.rev_rev]
          have h2 : revThickeningObj ((CategoryTheory.SimplicialThickening.functor
              θ.unop.toOrderHom.uliftMap).obj j) =
            (CategoryTheory.SimplicialThickening.functor
              (SimplexCategory.rev.map θ.unop).toOrderHom.uliftMap).obj (revThickeningObj j) := by
            cases j with | mk x => cases x with | up a =>
              apply congrArg CategoryTheory.SimplicialThickening.mk
              apply ULift.ext
              change (θ.unop.toOrderHom a).rev = (θ.unop.toOrderHom a.rev.rev).rev
              rw [Fin.rev_rev]
          have hcast : ∀ {a₁ a₂ b₁ b₂ : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (m + 1)))}
              (ha : a₁ = a₂) (hb : b₁ = b₂)
              (q₁ : (CategoryTheory.nerve (a₁ ⟶ b₁)).obj U)
              (q₂ : (CategoryTheory.nerve (a₂ ⟶ b₂)).obj U)
              (hq : ∀ r, (q₁.obj r).I = (q₂.obj r).I),
              ((SSet.opObjEquiv G).map a₁ b₁).app U q₁ =
                (eqToHom (by rw [ha, hb] :
                  ((SSet.opObjEquiv G).obj a₂ ⟶[SSet.{u}] (SSet.opObjEquiv G).obj b₂) =
                  ((SSet.opObjEquiv G).obj a₁ ⟶[SSet.{u}] (SSet.opObjEquiv G).obj b₁))).app U
                  (((SSet.opObjEquiv G).map a₂ b₂).app U q₂) := by
            rintro a₁ _ b₁ _ rfl rfl q₁ q₂ hq
            simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
            congr 1
            apply CategoryTheory.Functor.ext
              (fun r ↦ CategoryTheory.SimplicialThickening.Path.ext (hq r))
              (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
          change (eqToHom (C := SSet.{u}) _).app U (((SSet.opObjEquiv G).map _ _).app U _) =
            ((SSet.opObjEquiv G).map _ _).app U _
          refine (hcast h2 h1 _ _ fun r ↦ ?_).symm
          ext z
          simp only [revThickeningPathFunctor]
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            refine ⟨ULift.up w.down.rev, ⟨w, hw, rfl⟩, ?_⟩
            apply ULift.ext
            change (θ.unop.toOrderHom w.down.rev.rev).rev = (θ.unop.toOrderHom w.down).rev
            rw [Fin.rev_rev]
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            refine ⟨ULift.up (θ.unop.toOrderHom w.down), ⟨w, hw, rfl⟩, ?_⟩
            apply ULift.ext
            change (θ.unop.toOrderHom w.down).rev = (θ.unop.toOrderHom w.down.rev.rev).rev
            rw [Fin.rev_rev] }
  hom_inv_id := by
    apply NatTrans.ext; funext Δ; rcases Δ with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext; intro F
    refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) ?_
    · change opSimpObj (ForgetEnrichment.to SSet.{u} (F.obj (revThickeningObj (revThickeningObj i)))).unop =
        F.obj i
      rw [revThickeningObj_rev]; rfl
    · intro i j
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hi := revThickeningObj_rev i
      have hj := revThickeningObj_rev j
      have hcast : ∀ {a₁ a₂ b₁ b₂ : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))}
          (ha : a₁ = a₂) (hb : b₁ = b₂)
          (q₁ : (CategoryTheory.nerve (a₁ ⟶ b₁)).obj U)
          (q₂ : (CategoryTheory.nerve (a₂ ⟶ b₂)).obj U)
          (hq : ∀ r, (q₁.obj r).I = (q₂.obj r).I),
          (F.map a₁ b₁).app U q₁ =
            (eqToHom (by rw [ha, hb] : (F.obj a₂ ⟶[SSet.{u}] F.obj b₂) =
              (F.obj a₁ ⟶[SSet.{u}] F.obj b₁))).app U ((F.map a₂ b₂).app U q₂) := by
        rintro a₁ _ b₁ _ rfl rfl q₁ q₂ hq
        simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
        congr 1
        apply CategoryTheory.Functor.ext
          (fun r ↦ CategoryTheory.SimplicialThickening.Path.ext (hq r))
          (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
      exact (hcast hi.symm hj.symm _ _ fun r ↦ (revThickeningPath_rev (p.obj r)).symm).symm
  inv_hom_id := by
    apply NatTrans.ext; funext Δ; rcases Δ with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext; intro G
    apply SSet.opObjEquiv.injective
    dsimp only [NatTrans.comp_app, types_comp_apply]
    erw [Equiv.apply_symm_apply]
    refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) ?_
    · change (SSet.opObjEquiv G).obj (revThickeningObj (revThickeningObj i)) = (SSet.opObjEquiv G).obj i
      rw [revThickeningObj_rev]
    · intro i j
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hi := revThickeningObj_rev i
      have hj := revThickeningObj_rev j
      have hcast : ∀ {a₁ a₂ b₁ b₂ : CategoryTheory.SimplicialThickening (ULift.{u} (Fin (n + 1)))}
          (ha : a₁ = a₂) (hb : b₁ = b₂)
          (q₁ : (CategoryTheory.nerve (a₁ ⟶ b₁)).obj U)
          (q₂ : (CategoryTheory.nerve (a₂ ⟶ b₂)).obj U)
          (hq : ∀ r, (q₁.obj r).I = (q₂.obj r).I),
          ((SSet.opObjEquiv G).map a₁ b₁).app U q₁ =
            (eqToHom (by rw [ha, hb] :
              ((SSet.opObjEquiv G).obj a₂ ⟶[SSet.{u}] (SSet.opObjEquiv G).obj b₂) =
              ((SSet.opObjEquiv G).obj a₁ ⟶[SSet.{u}] (SSet.opObjEquiv G).obj b₁))).app U
              (((SSet.opObjEquiv G).map a₂ b₂).app U q₂) := by
        rintro a₁ _ b₁ _ rfl rfl q₁ q₂ hq
        simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
        congr 1
        apply CategoryTheory.Functor.ext
          (fun r ↦ CategoryTheory.SimplicialThickening.Path.ext (hq r))
          (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
      exact (hcast hi.symm hj.symm _ _ fun r ↦ (revThickeningPath_rev (p.obj r)).symm).symm

/-- Opposite strict isomorphism `(SimplicialNerve (OpSimplicialCategory C)).op ≅ SimplicialNerve C`. -/
def opSimplicialNerveOpIso (C : Type u) [Category.{u} C]
    [CategoryTheory.SimplicialCategory C] :
    (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op ≅
      CategoryTheory.SimplicialNerve C :=
  SSet.opFunctor.mapIso (opSimplicialNerveIso C) ≪≫
    SSet.opFunctorCompOpFunctorIso.app (CategoryTheory.SimplicialNerve C)

private lemma opSimplicialNerveOpIso_inv_app {C : Type u} [Category.{u} C]
    [CategoryTheory.SimplicialCategory C] {n : ℕ}
    (G : (CategoryTheory.SimplicialNerve C).obj (op ⦋n⦌)) :
    (opSimplicialNerveOpIso C).inv.app (op ⦋n⦌) G =
      SSet.opObjEquiv.symm (opSimplicialNerveFromFun G) := by
  apply SSet.opObjEquiv.injective
  erw [Equiv.apply_symm_apply]

/-- Any two `SSet`-enriched functors out of `SimplicialThickening (ULift (Fin 1))` that agree on
objects are equal, since every hom-simplicial set in the domain is generated by `eId`. -/
private lemma enrichedFunctor_uliftFin1_ext {C : Type u} [Category.{u} C]
    [CategoryTheory.SimplicialCategory C]
    {F G : CategoryTheory.EnrichedFunctor SSet.{u} (CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin 1))) C}
    (hobj : ∀ i, F.obj i = G.obj i) : F = G := by
  refine EnrichedFunctor.ext SSet.{u} hobj ?_
  intro i j
  have hij : i = j := by
    cases i; cases j; congr 1; apply ULift.ext; exact Subsingleton.elim _ _
  subst hij
  have hmap : ∀ (H : CategoryTheory.EnrichedFunctor SSet.{u} (CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin 1))) C)
      (U : SimplexCategoryᵒᵖ) (p : (i ⟶[SSet.{u}] i).obj U),
      (H.map i i).app U p =
        ((H.obj i ⟶[SSet.{u}] H.obj i).map (SimplexCategory.const U.unop ⦋0⦌ 0).op)
          ((CategoryTheory.eId SSet.{u} (H.obj i)).app (op ⦋0⦌) PUnit.unit) := by
    intro H U p
    have hp : p = ((i ⟶[SSet.{u}] i).map (SimplexCategory.const U.unop ⦋0⦌ 0).op)
        ((CategoryTheory.eId SSet.{u} i).app (op ⦋0⦌) PUnit.unit) := by
      refine CategoryTheory.Functor.ext (fun a ↦ ?_)
        (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
      apply CategoryTheory.SimplicialThickening.Path.ext
      ext z
      have hz : z = i.as := ULift.ext (Subsingleton.elim _ _)
      subst hz
      exact ⟨fun _ ↦ (((((i ⟶[SSet.{u}] i).map (SimplexCategory.const U.unop ⦋0⦌ 0).op)
          ((CategoryTheory.eId SSet.{u} i).app (op ⦋0⦌) PUnit.unit)).obj a)).left,
        fun _ ↦ (p.obj a).left⟩
    rw [hp, NatTrans.naturality_apply (H.map i i)]
    congr 1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_id i) (op ⦋0⦌)) PUnit.unit
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
  simp only [NatTrans.comp_app, types_comp_apply]
  rw [hmap F U p, hmap G U p]
  have hcast : ∀ {X Y : C} (hXY : X = Y),
      (eqToHom (by rw [hXY] : (X ⟶[SSet.{u}] X) = (Y ⟶[SSet.{u}] Y))).app U
        (((X ⟶[SSet.{u}] X).map (SimplexCategory.const U.unop ⦋0⦌ 0).op)
          ((CategoryTheory.eId SSet.{u} X).app (op ⦋0⦌) PUnit.unit)) =
      ((Y ⟶[SSet.{u}] Y).map (SimplexCategory.const U.unop ⦋0⦌ 0).op)
        ((CategoryTheory.eId SSet.{u} Y).app (op ⦋0⦌) PUnit.unit) := by
    rintro X _ rfl; simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
  exact hcast (hobj i)

private lemma opSimplicialNerveOpIso_inv_vertex {C : Type u} [Category.{u} C]
    [CategoryTheory.SimplicialCategory C] (X : C) :
    (opSimplicialNerveOpIso C).inv.app (op ⦋0⦌) (coherentNerveVertex C X) =
      (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X) :
        (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌) := by
  rw [opSimplicialNerveOpIso_inv_app]
  apply SSet.opObjEquiv.injective
  erw [Equiv.apply_symm_apply]
  change opSimplicialNerveFromFun (coherentNerveVertex C X) =
    coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X)
  exact enrichedFunctor_uliftFin1_ext (fun _ ↦ rfl)

/-- Reversing `leftConeCoordinate` recovers `rightConeCoordinate` on a reversed thick path. -/
private lemma leftConeCoordinate_revThickeningPath {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0)
    (_hj : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0)
    (P : i ⟶ j) :
    have hi_rev : (revThickeningObj i).as.down ≠ 0 := by
      intro h0
      have hlast : i.as.down = Fin.last (n + 1) := by
        have := congrArg Fin.rev h0
        simpa [revThickeningObj] using this
      change (if i.as.down.val = n + 1 then (1 : Fin 2) else 0) = 0 at hi
      rw [hlast] at hi
      simp at hi
    leftConeCoordinate hi_rev (revThickeningPath P) =
      ULift.up ((rightConeProjection n).toOrderHom
        (lastZero (rightConeIntervalSimplex n) hi P).down) := by
  intro hi_rev
  apply ULift.ext
  -- Let `k_last = lastZero P` (max element of `P.I` with `≠ last`), and `k_first = leftConeFirstOne (rev P)` (min element of `(rev P).I` with `≠ 0`).
  -- We prove `k_first.down = k_last.down.rev`.
  have hlast_ne : (lastZero (rightConeIntervalSimplex n) hi P).down ≠ Fin.last (n + 1) := by
    intro hlast
    have hv : intervalValue (rightConeIntervalSimplex n)
        (lastZero (rightConeIntervalSimplex n) hi P) = 0 :=
      (lastZero_mem (rightConeIntervalSimplex n) hi P).2
    change finalStepOrderHom n (lastZero (rightConeIntervalSimplex n) hi P).down = 0 at hv
    rw [hlast] at hv
    change (if (Fin.last (n + 1)).val = n + 1 then (1 : Fin 2) else 0) = 0 at hv
    simp at hv
  have hfirst_eq : (leftConeFirstOne hi_rev (revThickeningPath P)).down =
      (lastZero (rightConeIntervalSimplex n) hi P).down.rev := by
    apply le_antisymm
    · -- `leftConeFirstOne ≤ k_last.rev` since `k_last.rev ∈ (rev P).I` and `k_last.rev ≠ 0`.
      have hmem : ULift.up (lastZero (rightConeIntervalSimplex n) hi P).down.rev ∈
          leftConeOneVertices (revThickeningPath P) := by
        simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨lastZero (rightConeIntervalSimplex n) hi P,
          (lastZero_mem (rightConeIntervalSimplex n) hi P).1, rfl⟩, ?_⟩
        intro h0
        apply hlast_ne
        have := congrArg Fin.rev h0
        simpa using this
      exact Finset.min'_le _ _ hmem
    · -- `k_last.rev ≤ leftConeFirstOne` ↔ `leftConeFirstOne.rev ≤ k_last`.
      rw [← Fin.rev_le_rev, Fin.rev_rev]
      have hmem_rev := (leftConeFirstOne_mem hi_rev (revThickeningPath P))
      rcases hmem_rev.1 with ⟨z, hzP, hz_eq⟩
      have hz_val : z.down = (leftConeFirstOne hi_rev (revThickeningPath P)).down.rev := by
        have := congrArg (fun u : ULift.{u} (Fin (n + 2)) ↦ u.down.rev) hz_eq
        simpa [Fin.rev_rev] using this
      rw [← hz_val]
      have hz_zero : intervalValue (rightConeIntervalSimplex n) z = 0 := by
        have hne_last : z.down ≠ Fin.last (n + 1) := by
          intro hl
          apply hmem_rev.2
          have h1 : (leftConeFirstOne hi_rev (revThickeningPath P)).down = z.down.rev :=
            (congrArg ULift.down hz_eq).symm
          rw [h1, hl]
          simp
        change (if z.down.val = n + 1 then (1 : Fin 2) else 0) = 0
        have hne_val : z.down.val ≠ n + 1 := fun hv ↦ hne_last (Fin.ext hv)
        simp [hne_val]
      exact Finset.le_max' (zeroVertices (rightConeIntervalSimplex n) P) z
        (by simp only [zeroVertices, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hzP, hz_zero⟩)
  change ((leftConeFirstOne hi_rev (revThickeningPath P)).down.pred _).rev =
    (rightConeProjection n).toOrderHom (lastZero (rightConeIntervalSimplex n) hi P).down
  apply Fin.ext
  have hlt : (lastZero (rightConeIntervalSimplex n) hi P).down.val < n + 1 :=
    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (lastZero (rightConeIntervalSimplex n) hi P).down.isLt)
      (fun h ↦ hlast_ne (Fin.ext h))
  have hle : (lastZero (rightConeIntervalSimplex n) hi P).down ≤ (Fin.last n).castSucc :=
    Fin.le_def.mpr (Nat.le_of_lt_succ hlt)
  have hpred_val : ((rightConeProjection n).toOrderHom
      (lastZero (rightConeIntervalSimplex n) hi P).down).val =
      (lastZero (rightConeIntervalSimplex n) hi P).down.val := by
    change ((Fin.last n).predAbove (lastZero (rightConeIntervalSimplex n) hi P).down).val = _
    rw [Fin.predAbove_of_le_castSucc _ _ hle]
    rfl
  rw [hpred_val]
  simp only [Fin.val_rev, Fin.val_pred, hfirst_eq]
  omega

/-- Pointwise identification of the reversed coherent left cone simplex with the coherent right
cone simplex of `OpSimplicialCategory C`. -/
private lemma opSimplicialNerveFromFun_leftConeSimplex
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    {n : ℕ} {X Y : C} (h : (X ⟶[SSet.{u}] Y).obj (op ⦋n⦌)) :
    opSimplicialNerveFromFun (coherentLeftConeSimplex C h) =
      coherentArrowRightConeSimplex (OpSimplicialCategory C)
        (X := opSimpObj Y) (Y := opSimpObj X) h := by
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) ?_
  · change opSimpObj (leftConeObject C X Y (revThickeningObj i)) =
      coherentArrowObject (OpSimplicialCategory C) (opSimpObj Y) (opSimpObj X)
        (rightConeIntervalSimplex n) i
    dsimp only [leftConeObject, coherentArrowObject]
    by_cases hi : i.as.down = Fin.last (n + 1)
    · have hrev : (revThickeningObj i).as.down = 0 := by
        simp [revThickeningObj, hi]
      have hiv : intervalValue (rightConeIntervalSimplex n) i.as ≠ 0 := by
        change (if i.as.down.val = n + 1 then (1 : Fin 2) else 0) ≠ 0
        rw [hi]; simp
      split_ifs <;> first | rfl | contradiction
    · have hrev : (revThickeningObj i).as.down ≠ 0 := by
        intro h0; apply hi
        have := congrArg Fin.rev h0
        simpa [revThickeningObj] using this
      have hiv : intervalValue (rightConeIntervalSimplex n) i.as = 0 := by
        change (if i.as.down.val = n + 1 then (1 : Fin 2) else 0) = 0
        have hne : i.as.down.val ≠ n + 1 := fun hv ↦ hi (Fin.ext hv)
        simp [hne]
      split_ifs <;> first | rfl | contradiction
  · intro i j
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have heq_app : ∀ {A₁ A₂ B : SSet.{u}} (h1 : A₁ = A₂) (h2 : A₂ = B) (x : A₁.obj U),
        (eqToHom h2).app U ((eqToHom h1).app U x) = (eqToHom (h1.trans h2)).app U x := by
      rintro A _ _ rfl rfl x; rfl
    by_cases hij : i.as ≤ j.as
    · by_cases hi : i.as.down = Fin.last (n + 1)
      · have hj : j.as.down = Fin.last (n + 1) :=
          le_antisymm (Fin.le_last _) (hi ▸ hij)
        have hi_rev : (revThickeningObj i).as.down = 0 := by simp [revThickeningObj, hi]
        have hj_rev : (revThickeningObj j).as.down = 0 := by simp [revThickeningObj, hj]
        have hiv : intervalValue (rightConeIntervalSimplex n) i.as ≠ 0 := by
          change (if i.as.down.val = n + 1 then (1 : Fin 2) else 0) ≠ 0
          rw [hi]; simp
        have hjv : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0 := by
          change (if j.as.down.val = n + 1 then (1 : Fin 2) else 0) ≠ 0
          rw [hj]; simp
        change (leftConeMap C h (revThickeningObj j) (revThickeningObj i) ≫ eqToHom _).app U _ =
          (coherentArrowMap (OpSimplicialCategory C) _ (rightConeIntervalSimplex n) i j).app U p
        rw [leftConeMap_left_left C h _ _ hj_rev hi_rev]
        dsimp only [coherentArrowMap]
        rw [dite_eq_right hiv, dite_eq_right hjv]
        simp only [NatTrans.comp_app, types_comp_apply]
        exact heq_app _ _ _
      · have hiv : intervalValue (rightConeIntervalSimplex n) i.as = 0 := by
          change (if i.as.down.val = n + 1 then (1 : Fin 2) else 0) = 0
          have hne : i.as.down.val ≠ n + 1 := fun hv ↦ hi (Fin.ext hv)
          simp [hne]
        have hi_rev : (revThickeningObj i).as.down ≠ 0 := by
          intro h0; apply hi; have := congrArg Fin.rev h0; simpa [revThickeningObj] using this
        by_cases hj : j.as.down = Fin.last (n + 1)
        · have hjv : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0 := by
            change (if j.as.down.val = n + 1 then (1 : Fin 2) else 0) ≠ 0
            rw [hj]; simp
          have hj_rev : (revThickeningObj j).as.down = 0 := by simp [revThickeningObj, hj]
          change (leftConeMap C h (revThickeningObj j) (revThickeningObj i) ≫ eqToHom _).app U _ =
            (coherentArrowMap (OpSimplicialCategory C) _ (rightConeIntervalSimplex n) i j).app U p
          rw [leftConeMap_left_right C h _ _ hj_rev hi_rev]
          dsimp only [coherentArrowMap]
          rw [dite_eq_left hiv, dite_eq_right hjv]
          simp only [NatTrans.comp_app, types_comp_apply]
          erw [heq_app]
          congr 1
          -- Both sides evaluate `h` at the same order-preserving map `U.unop ⟶ ⦋n⦌`
          have hmap_eq :
              (leftConeCoordinateSimplexMap hi_rev).app U
                ((CategoryTheory.nerveMap (revThickeningPathFunctor i j)).app U p) =
              (rightConeCoordinateSimplexMap hiv).app U p := by
            apply SSet.stdSimplex.ext; intro a
            have hc := leftConeCoordinate_revThickeningPath hiv hjv (p.obj a)
            exact congrArg ULift.down hc
          change (SSet.yonedaEquiv.symm h).app U
              ((leftConeCoordinateSimplexMap hi_rev).app U
                ((CategoryTheory.nerveMap (revThickeningPathFunctor i j)).app U p)) =
            (SSet.yonedaEquiv.symm ((X ⟶[SSet.{u}] Y).map (rightConeProjection n).op h)).app U
              ((lastZeroSimplexMap (rightConeIntervalSimplex n) i j hiv).app U p)
          rw [hmap_eq]
          dsimp only [rightConeCoordinateSimplexMap]
          change (SSet.yonedaEquiv.symm h).app U
              ((SSet.stdSimplex.map (rightConeProjection n)).app U _) = _
          have hyon : SSet.yonedaEquiv.symm ((X ⟶[SSet.{u}] Y).map (rightConeProjection n).op h) =
              SSet.stdSimplex.map (rightConeProjection n) ≫ SSet.yonedaEquiv.symm h := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
            have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map (rightConeProjection n)) =
                (SSet.stdSimplex.obj ⦋n⦌).map (rightConeProjection n).op
                  (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) := by
              apply SSet.stdSimplex.ext; intro a; rfl
            rw [h0]
            rw [NatTrans.naturality_apply (SSet.yonedaEquiv.symm h) (rightConeProjection n).op]
            congr 1
            exact (Equiv.apply_symm_apply SSet.yonedaEquiv h).symm
          rw [hyon]; rfl
        · have hjv : intervalValue (rightConeIntervalSimplex n) j.as = 0 := by
            change (if j.as.down.val = n + 1 then (1 : Fin 2) else 0) = 0
            have hne : j.as.down.val ≠ n + 1 := fun hv ↦ hj (Fin.ext hv)
            simp [hne]
          have hj_rev : (revThickeningObj j).as.down ≠ 0 := by
            intro h0; apply hj; have := congrArg Fin.rev h0; simpa [revThickeningObj] using this
          change (leftConeMap C h (revThickeningObj j) (revThickeningObj i) ≫ eqToHom _).app U _ =
            (coherentArrowMap (OpSimplicialCategory C) _ (rightConeIntervalSimplex n) i j).app U p
          rw [leftConeMap_right_right C h _ _ hj_rev hi_rev]
          dsimp only [coherentArrowMap]
          rw [dite_eq_left hiv, dite_eq_left hjv]
          simp only [NatTrans.comp_app, types_comp_apply]
          exact heq_app _ _ _
    · exfalso
      exact hij ((p.obj ⟨0, Nat.zero_lt_succ _⟩).left_le _ (p.obj ⟨0, Nat.zero_lt_succ _⟩).right)

private lemma forgetAugmentation_relativeDaySlice_eqToHom
    {Q : SSet.{u}} {v₁ v₂ : Q _⦋0⦌} (hv : v₁ = v₂) {n : ℕ}
    (ψ : (Δ[n] : SSet.{u}) ⟶ underSlice Q v₁) :
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm v₂)))
        (ψ ≫ eqToHom (by rw [hv]))).1 =
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm v₁))) ψ).1 := by
  subst hv
  simp

private lemma forgetAugmentation_relativeDaySlice_comp_underSliceMap
    {P Q : SSet.{u}} (F : P ⟶ Q) (v : P _⦋0⦌) {n : ℕ}
    (φ : (Δ[n] : SSet.{u}) ⟶ underSlice P v) :
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) v))))
        (φ ≫ underSliceMap F v)).1 =
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj P) (Δ[n] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm v))) φ).1 ≫ F := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let GP := emptyAugmentation.{u}.obj P
  let GQ := emptyAugmentation.{u}.obj Q
  let aP : F0 ⟶ GP := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm v)
  let aQ : F0 ⟶ GQ := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) v))
  have h1 := congrArg forgetAugmentation.{u}.map
    (relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0 GQ aQ φ (underSliceMap F v))
  have h2 : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 GQ (underSlice P v) aQ)
        (underSliceMap F v)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone P v).1 ≫ F := by
    unfold underSliceMap
    refine (congrArg (fun p ↦ forgetAugmentation.{u}.map p.1)
      (Equiv.apply_symm_apply (relativeDaySliceOverMapFixedBaseEquiv F0 GQ (underSlice P v) aQ) _)).trans ?_
    dsimp only [fixedBaseDayConvolutionMapOfJoin]
    exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
  have h3 := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0 GP aP φ (𝟙 _)
  rw [Category.comp_id] at h3
  exact h1.trans <| (forgetAugmentation.{u}.map_comp _ _).trans <|
    (congrArg (_ ≫ ·) h2).trans <| (Category.assoc _ _ _).symm.trans <|
    congrArg (· ≫ F) ((forgetAugmentation.{u}.map_comp _ _).symm.trans
      (congrArg forgetAugmentation.{u}.map h3.symm))

private lemma yonedaEquiv_symm_comp_apply {A B : SSet.{u}} (f : A ⟶ B) {n : ℕ}
    (x : A.obj (op ⦋n⦌)) :
    SSet.yonedaEquiv.symm (f.app (op ⦋n⦌) x) = SSet.yonedaEquiv.symm x ≫ f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Transporting `coherentArrowLeftMappingSpaceMap C` across `opSimplicialNerveOpIso C` and
`rightMappingSpaceOpIso` recovers `coherentArrowRightMappingSpaceMap (OpSimplicialCategory C)`. -/
private lemma coherentArrowLeftMappingSpaceMap_op_eq_right
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C] (X Y : C) :
    SSet.opFunctor.map
        (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y) ≫
          leftMappingSpaceMap (opSimplicialNerveOpIso C).inv
            (coherentNerveVertex C X) (coherentNerveVertex C Y) ≫
          eqToHom (by
            rw [opSimplicialNerveOpIso_inv_vertex (C := C) X,
              opSimplicialNerveOpIso_inv_vertex (C := C) Y])) ≫
      (rightMappingSpaceOpIso (CategoryTheory.SimplicialNerve (OpSimplicialCategory C))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X))).hom =
    (SSet.opFunctorCompOpFunctorIso.app (X ⟶[SSet.{u}] Y)).hom ≫
      coherentArrowRightMappingSpaceMap (OpSimplicialCategory C)
        (X := opSimpObj Y) (Y := opSimpObj X) := by
  apply pullback.hom_ext
  · -- First projection to `overSlice` = `(underSlice Q.op _).op`
    have hop_fst : (rightMappingSpaceOpIso (CategoryTheory.SimplicialNerve (OpSimplicialCategory C))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X))).hom ≫
        pullback.fst
          (overSliceProjection (CategoryTheory.SimplicialNerve (OpSimplicialCategory C))
            (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X)))
          (endpointVertex _ (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y))) =
        SSet.opFunctor.map (leftMappingSpaceToUnderSlice
          (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
          (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X) :
            (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌)
          (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y) :
            (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌)) := by
      dsimp only [rightMappingSpaceOpIso, rightMappingSpaceToOverSlice]
      exact pullback.lift_fst _ _ _
    simp only [Category.assoc]
    rw [hop_fst]
    let fIso : SSet.opFunctor.obj (SSet.opFunctor.obj (X ⟶[SSet.{u}] Y)) ⟶
        (opSimpObj Y ⟶[SSet.{u}] opSimpObj X) :=
      (SSet.opFunctorCompOpFunctorIso.app (X ⟶[SSet.{u}] Y)).hom
    have hR : (fIso ≫
          coherentArrowRightMappingSpaceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X)) ≫
        pullback.fst
          (overSliceProjection (CategoryTheory.SimplicialNerve (OpSimplicialCategory C))
            (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X)))
          (endpointVertex _ (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y))) =
        fIso ≫
          coherentArrowRightConeOverSliceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X) := by
      rw [Category.assoc]
      exact congrArg (fIso ≫ ·) (coherentArrowRightMappingSpaceMap_fst (OpSimplicialCategory C)
        (X := opSimpObj Y) (Y := opSimpObj X))
    refine Eq.trans ?_ hR.symm
    have hfst_eq : ∀ {vX vY : (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌}
        (hX : vX = coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X))
        (hY : vY = coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y)),
        eqToHom (by rw [hX, hY]) ≫
          leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
            (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X))
            (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y)) =
          leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op vX vY ≫
            eqToHom (by rw [hX]) := by
      rintro _ _ rfl rfl; simp
    have hmap_fst : leftMappingSpaceMap (opSimplicialNerveOpIso C).inv
          (coherentNerveVertex C X) (coherentNerveVertex C Y) ≫
        leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _ _ =
        leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y) ≫
        underSliceMap (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X) :=
      pullback.lift_fst _ _ _
    have hL_inner : (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y) ≫
          leftMappingSpaceMap (opSimplicialNerveOpIso C).inv
            (coherentNerveVertex C X) (coherentNerveVertex C Y) ≫
          eqToHom (by
            rw [opSimplicialNerveOpIso_inv_vertex (C := C) X,
              opSimplicialNerveOpIso_inv_vertex (C := C) Y])) ≫
        leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
          (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X))
          (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y)) =
        coherentArrowLeftConeUnderSliceMap C ≫
          underSliceMap (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X) ≫
          eqToHom (by rw [opSimplicialNerveOpIso_inv_vertex (C := C) X]) := by
      rw [Category.assoc, Category.assoc,
        hfst_eq (opSimplicialNerveOpIso_inv_vertex (C := C) X)
          (opSimplicialNerveOpIso_inv_vertex (C := C) Y),
        ← Category.assoc (leftMappingSpaceMap _ _ _), hmap_fst,
        ← Category.assoc, coherentArrowLeftMappingSpaceMap_fst_assoc, Category.assoc]
    rw [← SSet.opFunctor.map_comp, hL_inner]
    apply NatTrans.ext; funext U; rcases U with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext; intro h
    apply SSet.opObjEquiv.injective
    let h₀ : (X ⟶[SSet.{u}] Y).obj (op ⦋n⦌) :=
      (SSet.opFunctorCompOpFunctorIso.app (X ⟶[SSet.{u}] Y)).hom.app (op ⦋n⦌) h
    let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
    let GOp := emptyAugmentation.{u}.obj
      (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
    let aOp : F0 ⟶ GOp := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm
      (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X) :
        (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌))
    apply SSet.yonedaEquiv.symm.injective
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 GOp (Δ[n] : SSet.{u}) aOp).injective
    apply Subtype.ext
    -- Both sides are determined by their underlying `(n+1)`-simplices in `(SimplicialNerve (OpSimplicialCategory C)).op`
    have hempty : ∀ {A : AugmentedSSet.{u}} {B : SSet.{u}} {u v : A ⟶ emptyAugmentation.{u}.obj B},
        forgetAugmentation.{u}.map u = forgetAugmentation.{u}.map v → u = v := by
      intro A B u v huv
      apply NatTrans.ext; funext t; rcases t with ⟨t⟩
      cases t with
      | star =>
        exact (emptyAugmentationStarIsTerminal B).hom_ext _ _
      | of Δ =>
        exact congrArg (fun (f : _ ⟶ B) ↦ f.app (op Δ)) huv
    apply hempty
    let fMap : (underSlice (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X) :
          (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌)).obj (op ⦋n⦌) →
        (forgetAugmentation.{u}.obj
          ((augmentedDayTensorLeft F0).obj (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u}))) ⟶
          (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op) := fun u ↦
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 GOp (Δ[n] : SSet.{u}) aOp)
          (SSet.yonedaEquiv.symm u)).1
    let uL : (underSlice (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X) :
          (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌)).obj (op ⦋n⦌) :=
      (underSliceMap (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X) ≫
          eqToHom (by rw [opSimplicialNerveOpIso_inv_vertex (C := C) X])).app (op ⦋n⦌)
        ((coherentArrowLeftConeUnderSliceMap C).app (op ⦋n⦌) (SSet.opObjEquiv.symm h₀))
    let uR : (underSlice (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X) :
          (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌)).obj (op ⦋n⦌) :=
      SSet.opObjEquiv ((coherentArrowRightConeOverSliceMap (OpSimplicialCategory C)
        (X := opSimpObj Y) (Y := opSimpObj X)).app (op ⦋n⦌) h₀)
    have hL := congrArg (fun (f : (Δ[n + 1] : SSet.{u}) ⟶ _) ↦
        (leftConeStdSimplexIso n).hom ≫ f)
      (show SSet.yonedaEquiv.symm (coherentLeftConeSimplex C h₀) ≫
          (opSimplicialNerveOpIso C).inv =
        SSet.yonedaEquiv.symm
          (SSet.opObjEquiv.symm (coherentArrowRightConeSimplex (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X) h₀)) by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [opSimplicialNerveOpIso_inv_app]
        exact congrArg SSet.opObjEquiv.symm (opSimplicialNerveFromFun_leftConeSimplex C h₀))
    have hLHS : fMap uL =
        (leftConeStdSimplexIso n).hom ≫
          SSet.yonedaEquiv.symm (coherentLeftConeSimplex C h₀) ≫
          (opSimplicialNerveOpIso C).inv := by
      let φ : (Δ[n] : SSet.{u}) ⟶
          underSlice (CategoryTheory.SimplicialNerve C) (coherentNerveVertex C X) :=
        SSet.yonedaEquiv.symm ((coherentArrowLeftConeUnderSliceMap C).app (op ⦋n⦌)
          (SSet.opObjEquiv.symm h₀))
      have hcomp : SSet.yonedaEquiv.symm uL =
          (φ ≫ underSliceMap (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X)) ≫
            eqToHom (by rw [opSimplicialNerveOpIso_inv_vertex (C := C) X]) :=
        (yonedaEquiv_symm_comp_apply _ _).trans (Category.assoc _ _ _).symm
      have hφ : φ = coherentLeftConeUnderSliceMap C h₀ := by
        change SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv (coherentLeftConeUnderSliceMap C
            (SSet.opObjEquiv (SSet.opObjEquiv.symm h₀)))) = _
        rw [Equiv.apply_symm_apply SSet.opObjEquiv, Equiv.symm_apply_apply SSet.yonedaEquiv]
      have hbase : forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0
            (emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C)) (Δ[n] : SSet.{u})
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (coherentNerveVertex C X)))) φ).1 =
          (leftConeStdSimplexIso n).hom ≫
            SSet.yonedaEquiv.symm (coherentLeftConeSimplex C h₀) := by
        refine (congrArg (fun ψ ↦ forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0
              (emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C)) (Δ[n] : SSet.{u})
              (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (coherentNerveVertex C X)))) ψ).1)
            hφ).trans ?_
        dsimp only [coherentLeftConeUnderSliceMap]
        refine (congrArg (fun p ↦ forgetAugmentation.{u}.map p.1)
          (Equiv.apply_symm_apply (relativeDaySliceOverMapFixedBaseEquiv F0
            (emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C)) (Δ[n] : SSet.{u})
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (coherentNerveVertex C X))))
            (fixedBaseDayConvolutionMapOfJoin (coherentLeftConeJoinMap C h₀)
              (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
              (coherentLeftConeJoinMap_left C h₀)))).trans ?_
        dsimp only [fixedBaseDayConvolutionMapOfJoin]
        exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
      exact (congrArg (fun ψ ↦ forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 GOp (Δ[n] : SSet.{u}) aOp) ψ).1) hcomp).trans <|
        (forgetAugmentation_relativeDaySlice_eqToHom
          (opSimplicialNerveOpIso_inv_vertex (C := C) X)
          (φ ≫ underSliceMap (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X))).trans <|
        (forgetAugmentation_relativeDaySlice_comp_underSliceMap
          (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X) φ).trans <|
        (congrArg (· ≫ (opSimplicialNerveOpIso C).inv) hbase).trans (Category.assoc _ _ _)
    have hRHS : fMap uR =
        (leftConeStdSimplexIso n).hom ≫
          SSet.yonedaEquiv.symm
            (SSet.opObjEquiv.symm (coherentArrowRightConeSimplex (OpSimplicialCategory C)
              (X := opSimpObj Y) (Y := opSimpObj X) h₀)) := by
      dsimp only [fMap, uR]
      have h1 : SSet.opObjEquiv ((coherentArrowRightConeOverSliceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X)).app (op ⦋n⦌) h₀) =
          SSet.yonedaEquiv (coherentArrowRightConeUnderSliceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X) h₀) :=
        Equiv.apply_symm_apply SSet.opObjEquiv _
      have h2 : SSet.yonedaEquiv.symm
          (SSet.opObjEquiv ((coherentArrowRightConeOverSliceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X)).app (op ⦋n⦌) h₀)) =
          coherentArrowRightConeUnderSliceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X) h₀ :=
        (congrArg SSet.yonedaEquiv.symm h1).trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)
      refine (congrArg (fun φ ↦ forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 GOp (Δ[n] : SSet.{u}) aOp) φ).1) h2).trans ?_
      dsimp only [coherentArrowRightConeUnderSliceMap]
      refine (congrArg (fun p ↦ forgetAugmentation.{u}.map p.1)
        (Equiv.apply_symm_apply (relativeDaySliceOverMapFixedBaseEquiv F0 GOp (Δ[n] : SSet.{u}) aOp)
          (fixedBaseDayConvolutionMapOfJoin
            (coherentArrowRightConeUnderSliceJoinMap (OpSimplicialCategory C)
              (X := opSimpObj Y) (Y := opSimpObj X) h₀)
            (SSet.yonedaEquiv.symm
              (coherentNerveOppositeVertex (OpSimplicialCategory C) (opSimpObj X)))
            (coherentArrowRightConeUnderSliceJoinMap_left (OpSimplicialCategory C)
              (X := opSimpObj Y) (Y := opSimpObj X) h₀)))).trans ?_
      dsimp only [fixedBaseDayConvolutionMapOfJoin]
      exact forgetAugmentation_augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})
        (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
        (coherentArrowRightConeUnderSliceJoinMap (OpSimplicialCategory C)
          (X := opSimpObj Y) (Y := opSimpObj X) h₀)
    have hop_app : ∀ {A B : SSet.{u}} (f : A ⟶ B) (x : A.op _⦋n⦌),
        SSet.opObjEquiv ((SSet.opFunctor.map f).app (op ⦋n⦌) x) = f.app (op ⦋n⦌) (SSet.opObjEquiv x) :=
      fun _ _ ↦ Equiv.apply_symm_apply SSet.opObjEquiv _
    have h_op_h0 : SSet.opObjEquiv h = SSet.opObjEquiv.symm h₀ := by
      dsimp only [h₀, SSet.opFunctorCompOpFunctorIso]
      exact (Equiv.symm_apply_apply SSet.opObjEquiv _).symm
    have hcomp_app : ∀ {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) (x : A _⦋n⦌),
        (f ≫ g).app (op ⦋n⦌) x = g.app (op ⦋n⦌) (f.app (op ⦋n⦌) x) :=
      fun _ _ _ ↦ rfl
    have hL_arg : SSet.opObjEquiv
        ((SSet.opFunctor.map (coherentArrowLeftConeUnderSliceMap C ≫
            underSliceMap (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X) ≫
            eqToHom (by rw [opSimplicialNerveOpIso_inv_vertex (C := C) X]))).app (op ⦋n⦌) h) = uL :=
      (hop_app _ h).trans <|
        (hcomp_app (coherentArrowLeftConeUnderSliceMap C) _ (SSet.opObjEquiv h)).trans <|
          congrArg (fun x ↦
            (underSliceMap (opSimplicialNerveOpIso C).inv (coherentNerveVertex C X) ≫
              eqToHom (by rw [opSimplicialNerveOpIso_inv_vertex (C := C) X])).app (op ⦋n⦌)
            ((coherentArrowLeftConeUnderSliceMap C).app (op ⦋n⦌) x)) h_op_h0
    have hR_arg : SSet.opObjEquiv ((fIso ≫ coherentArrowRightConeOverSliceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X)).app (op ⦋n⦌) h) = uR := rfl
    exact (congrArg fMap hL_arg).trans <| hLHS.trans <| hL.trans <|
      hRHS.symm.trans (congrArg fMap hR_arg).symm
  · -- Second projection to `Δ[0]`
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact Subsingleton.elim _ _

private lemma underSliceMap_id_local {X : SSet.{u}} (x : X _⦋0⦌) :
    underSliceMap (𝟙 X) x = 𝟙 (underSlice X x) := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj X)
    (underSlice X x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))).injective
  apply Subtype.ext
  have hempty : ∀ {A : AugmentedSSet.{u}} {B : SSet.{u}} {u v : A ⟶ emptyAugmentation.{u}.obj B},
      forgetAugmentation.{u}.map u = forgetAugmentation.{u}.map v → u = v := by
    intro A B u v huv
    apply NatTrans.ext; funext t; rcases t with ⟨t⟩
    cases t with
    | star => exact (emptyAugmentationStarIsTerminal B).hom_ext _ _
    | of Δ => exact congrArg (fun (f : _ ⟶ B) ↦ f.app (op Δ)) huv
  apply hempty
  unfold underSliceMap
  erw [Equiv.apply_symm_apply, forgetAugmentation_augmentedJoinMapOfUnderlying, Category.comp_id]
  rfl

private lemma underSliceMap_comp_local {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X _⦋0⦌) :
    underSliceMap f x ≫ underSliceMap g (f.app (op ⦋0⦌) x) =
      underSliceMap (f ≫ g) x := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
    (underSlice X x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm
      ((f ≫ g).app (op ⦋0⦌) x)))).injective
  apply Subtype.ext
  have hempty : ∀ {A : AugmentedSSet.{u}} {B : SSet.{u}} {u v : A ⟶ emptyAugmentation.{u}.obj B},
      forgetAugmentation.{u}.map u = forgetAugmentation.{u}.map v → u = v := by
    intro A B u v huv
    apply NatTrans.ext; funext t; rcases t with ⟨t⟩
    cases t with
    | star => exact (emptyAugmentationStarIsTerminal B).hom_ext _ _
    | of Δ => exact congrArg (fun (f : _ ⟶ B) ↦ f.app (op Δ)) huv
  apply hempty
  erw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
  have hR1 : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
        (underSlice Y (f.app (op ⦋0⦌) x))
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm ((f ≫ g).app (op ⦋0⦌) x))))
        (underSliceMap g (f.app (op ⦋0⦌) x))).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone Y (f.app (op ⦋0⦌) x)).1 ≫ g := by
    unfold underSliceMap
    erw [Equiv.apply_symm_apply, forgetAugmentation_augmentedJoinMapOfUnderlying]
    rfl
  have hR2 : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
        (underSlice X x)
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm ((f ≫ g).app (op ⦋0⦌) x))))
        (underSliceMap (f ≫ g) x)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone X x).1 ≫ (f ≫ g) := by
    unfold underSliceMap
    erw [Equiv.apply_symm_apply, forgetAugmentation_augmentedJoinMapOfUnderlying]
    rfl
  have hR3 : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Y)
        (underSlice X x)
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x))))
        (underSliceMap f x)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone X x).1 ≫ f := by
    unfold underSliceMap
    erw [Equiv.apply_symm_apply, forgetAugmentation_augmentedJoinMapOfUnderlying]
    rfl
  erw [hR1, hR2, ← Category.assoc, ← Functor.map_comp]
  have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0 (emptyAugmentation.{u}.obj Y)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x)))
    (underSliceMap f x) (𝟙 (underSlice Y (f.app (op ⦋0⦌) x)))
  rw [Category.comp_id] at hpre
  erw [← hpre, hR3, Category.assoc]

private lemma underSliceMap_comp_eqToHom_local {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {p : X ⟶ Z} (hfg : f ≫ g = p) (x : X _⦋0⦌) :
    underSliceMap f x ≫ underSliceMap g (f.app (op ⦋0⦌) x) ≫
        eqToHom (by rw [hfg] : underSlice Z ((f ≫ g).app (op ⦋0⦌) x) =
          underSlice Z (p.app (op ⦋0⦌) x)) =
      underSliceMap p x := by
  rw [← Category.assoc, underSliceMap_comp_local]
  subst hfg; simp

/-- Strict isomorphism on `leftMappingSpace` induced by a simplicial isomorphism `e : Q₁ ≅ Q₂`
matching vertices `x ↦ x'` and `y ↦ y'`. -/
def leftMappingSpaceIsoOfIso {Q₁ Q₂ : SSet.{u}} (e : Q₁ ≅ Q₂)
    {x y : Q₁ _⦋0⦌} {x' y' : Q₂ _⦋0⦌}
    (hx : e.hom.app (op ⦋0⦌) x = x') (hy : e.hom.app (op ⦋0⦌) y = y') :
    leftMappingSpace Q₁ x y ≅ leftMappingSpace Q₂ x' y' :=
  have hx' : e.inv.app (op ⦋0⦌) x' = x := by
    rw [← hx]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  have hy' : e.inv.app (op ⦋0⦌) y' = y := by
    rw [← hy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y
  { hom := leftMappingSpaceMap e.hom x y ≫ eqToHom (by rw [hx, hy])
    inv := leftMappingSpaceMap e.inv x' y' ≫ eqToHom (by rw [hx', hy'])
    hom_inv_id := by
      subst hx; subst hy
      apply pullback.hom_ext
      · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
        have hfst : ∀ (h : leftMappingSpace Q₁ (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x))
              (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y)) = leftMappingSpace Q₁ x y),
            eqToHom h ≫
            leftMappingSpaceToUnderSlice Q₁ x y =
            leftMappingSpaceToUnderSlice Q₁ _ _ ≫ eqToHom (by rw [hx']) := by
          intro h
          generalize e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x₀ at hx' h ⊢
          generalize e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y) = y₀ at hy' h ⊢
          subst hx'; subst hy'; simp
        have hmap_fst_assoc : ∀ {A B C : SSet.{u}} (f : A ⟶ B) (a b : A _⦋0⦌)
            (g : underSlice B (f.app (op ⦋0⦌) a) ⟶ C),
            leftMappingSpaceMap f a b ≫ leftMappingSpaceToUnderSlice B _ _ ≫ g =
              leftMappingSpaceToUnderSlice A a b ≫ underSliceMap f a ≫ g :=
          fun _ _ _ _ ↦ by
            dsimp only [leftMappingSpaceMap, leftMappingSpaceToUnderSlice]
            rw [← Category.assoc]
            erw [pullback.lift_fst]
            rw [Category.assoc]
        change leftMappingSpaceMap e.hom x y ≫ leftMappingSpaceMap e.inv _ _ ≫
            eqToHom (by rw [hx', hy']) ≫
            leftMappingSpaceToUnderSlice Q₁ x y = leftMappingSpaceToUnderSlice Q₁ x y
        rw [hfst, hmap_fst_assoc, hmap_fst_assoc]
        have hcomp := underSliceMap_comp_eqToHom_local e.hom_inv_id x
        rw [underSliceMap_id_local] at hcomp
        rw [hcomp, Category.comp_id]
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        exact Subsingleton.elim _ _
    inv_hom_id := by
      subst hx'; subst hy'
      apply pullback.hom_ext
      · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
        have hfst : ∀ (h : leftMappingSpace Q₂ (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x'))
              (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y')) = leftMappingSpace Q₂ x' y'),
            eqToHom h ≫
            leftMappingSpaceToUnderSlice Q₂ x' y' =
            leftMappingSpaceToUnderSlice Q₂ _ _ ≫ eqToHom (by rw [hx]) := by
          intro h
          generalize e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x') = x₀ at hx h ⊢
          generalize e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y') = y₀ at hy h ⊢
          subst hx; subst hy; simp
        have hmap_fst_assoc : ∀ {A B C : SSet.{u}} (f : A ⟶ B) (a b : A _⦋0⦌)
            (g : underSlice B (f.app (op ⦋0⦌) a) ⟶ C),
            leftMappingSpaceMap f a b ≫ leftMappingSpaceToUnderSlice B _ _ ≫ g =
              leftMappingSpaceToUnderSlice A a b ≫ underSliceMap f a ≫ g :=
          fun _ _ _ _ ↦ by
            dsimp only [leftMappingSpaceMap, leftMappingSpaceToUnderSlice]
            rw [← Category.assoc]
            erw [pullback.lift_fst]
            rw [Category.assoc]
        change leftMappingSpaceMap e.inv x' y' ≫ leftMappingSpaceMap e.hom _ _ ≫
            eqToHom (by rw [hx, hy]) ≫
            leftMappingSpaceToUnderSlice Q₂ x' y' = leftMappingSpaceToUnderSlice Q₂ x' y'
        rw [hfst, hmap_fst_assoc, hmap_fst_assoc]
        have hcomp := underSliceMap_comp_eqToHom_local e.inv_hom_id x'
        rw [underSliceMap_id_local] at hcomp
        rw [hcomp, Category.comp_id]
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
        exact Subsingleton.elim _ _ }

/-- **Unconditional Left Mapping Space Bicategorical Equivalence**:
For every Kan-enriched simplicial category `C` and objects `X, Y : C`, the direct all-dimensional
comparison `coherentArrowLeftMappingSpaceMap C : (X ⟶[SSet] Y).op ⟶ leftMappingSpace (SimplicialNerve C) X Y`
is a bicategorical equivalence of quasicategories. -/
theorem coherentArrowLeftMappingSpaceMap_isBicategoricalEquivalence
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{u}] Y)]
    (X Y : C) :
    have : SSet.Quasicategory (X ⟶[SSet.{u}] Y).op :=
      (opQCat ⟨X ⟶[SSet.{u}] Y, inferInstance⟩).property
    have : SSet.Quasicategory (leftMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)) :=
      (coherentLeftMappingSpaceQCat C X Y).property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y)) :
        (⟨(X ⟶[SSet.{u}] Y).op, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y), inferInstance⟩) := by
  have : SSet.Quasicategory (X ⟶[SSet.{u}] Y).op :=
    (opQCat ⟨X ⟶[SSet.{u}] Y, inferInstance⟩).property
  have : SSet.Quasicategory (leftMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)) :=
    (coherentLeftMappingSpaceQCat C X Y).property
  let Q_op : SSet.QCat.{u} := ⟨CategoryTheory.SimplicialNerve (OpSimplicialCategory C), inferInstance⟩
  let f_left : (⟨(X ⟶[SSet.{u}] Y).op, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨leftMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y), inferInstance⟩ :=
    ObjectProperty.homMk (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y))
  -- Build the strict QCat isos conjugating `opQCatMap f_left` to `coherentArrowRightMappingSpaceQCatMap (OpSimplicialCategory C)`
  let isoNerve : leftMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y) ≅
      leftMappingSpace (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X) :
          (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌)
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y) :
          (CategoryTheory.SimplicialNerve (OpSimplicialCategory C)).op _⦋0⦌) :=
    leftMappingSpaceIsoOfIso (opSimplicialNerveOpIso C).symm
      (opSimplicialNerveOpIso_inv_vertex (C := C) X) (opSimplicialNerveOpIso_inv_vertex (C := C) Y)
  let isoRight : (leftMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).op ≅
      rightMappingSpace (CategoryTheory.SimplicialNerve (OpSimplicialCategory C))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X)) :=
    SSet.opFunctor.mapIso isoNerve ≪≫
      rightMappingSpaceOpIso (CategoryTheory.SimplicialNerve (OpSimplicialCategory C))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y))
        (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X))
  let isoDom : ((X ⟶[SSet.{u}] Y).op).op ≅ (X ⟶[SSet.{u}] Y) :=
    SSet.opFunctorCompOpFunctorIso.app (X ⟶[SSet.{u}] Y)
  have hR : IsBicategoricalEquivalence
      (coherentArrowRightMappingSpaceQCatMap (OpSimplicialCategory C)
        (opSimpObj Y) (opSimpObj X)) :=
    coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence
      (OpSimplicialCategory C) (opSimpObj Y) (opSimpObj X)
  have hOp : IsBicategoricalEquivalence (opQCatMap f_left) := by
    let eDom : opQCat ⟨(X ⟶[SSet.{u}] Y).op, inferInstance⟩ ≅
        coherentHomQCat (OpSimplicialCategory C) (opSimpObj Y) (opSimpObj X) :=
      { hom := ObjectProperty.homMk isoDom.hom
        inv := ObjectProperty.homMk isoDom.inv
        hom_inv_id := by apply ObjectProperty.hom_ext; exact isoDom.hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext; exact isoDom.inv_hom_id }
    let eCod : opQCat ⟨leftMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y), inferInstance⟩ ≅
        coherentRightMappingSpaceQCat (OpSimplicialCategory C) (opSimpObj Y) (opSimpObj X) :=
      { hom := ObjectProperty.homMk isoRight.hom
        inv := ObjectProperty.homMk isoRight.inv
        hom_inv_id := by apply ObjectProperty.hom_ext; exact isoRight.hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext; exact isoRight.inv_hom_id }
    have hEq : opQCatMap f_left =
        eDom.hom ≫
          coherentArrowRightMappingSpaceQCatMap (OpSimplicialCategory C)
            (opSimpObj Y) (opSimpObj X) ≫
          eCod.inv := by
      apply ObjectProperty.hom_ext
      change SSet.opFunctor.map (coherentArrowLeftMappingSpaceMap C) =
        isoDom.hom ≫
          coherentArrowRightMappingSpaceMap (OpSimplicialCategory C) ≫ isoRight.inv
      erw [← Category.assoc, Iso.eq_comp_inv]
      dsimp only [isoRight, isoNerve, leftMappingSpaceIsoOfIso, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom]
      change SSet.opFunctor.map (coherentArrowLeftMappingSpaceMap C) ≫
          SSet.opFunctor.map (leftMappingSpaceMap (opSimplicialNerveOpIso C).inv
            (coherentNerveVertex C X) (coherentNerveVertex C Y) ≫ eqToHom _) ≫
          (rightMappingSpaceOpIso (CategoryTheory.SimplicialNerve (OpSimplicialCategory C))
            (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj Y))
            (coherentNerveVertex (OpSimplicialCategory C) (opSimpObj X))).hom =
        (SSet.opFunctorCompOpFunctorIso.app (X ⟶[SSet.{u}] Y)).hom ≫
          coherentArrowRightMappingSpaceMap (OpSimplicialCategory C)
            (X := opSimpObj Y) (Y := opSimpObj X)
      rw [← Category.assoc, ← SSet.opFunctor.map_comp]
      exact coherentArrowLeftMappingSpaceMap_op_eq_right C X Y
    rw [hEq]
    exact (isBicategoricalEquivalence_of_strictIso eDom).comp
      (hR.comp (isBicategoricalEquivalence_of_strictIso eCod.symm))
  -- Apply `isBicategoricalEquivalence_opQCatMap` a second time and cancel `opFunctorCompOpFunctorIso`.
  have hOpOp : IsBicategoricalEquivalence (opQCatMap (opQCatMap f_left)) :=
    isBicategoricalEquivalence_opQCatMap hOp
  let eX : (⟨(X ⟶[SSet.{u}] Y).op, inferInstance⟩ : SSet.QCat.{u}) ≅
      opQCat (opQCat ⟨(X ⟶[SSet.{u}] Y).op, inferInstance⟩) :=
    { hom := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).inv
      inv := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).hom
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        exact (SSet.opFunctorCompOpFunctorIso.app _).inv_hom_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        exact (SSet.opFunctorCompOpFunctorIso.app _).hom_inv_id }
  let eY : opQCat (opQCat ⟨leftMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y), inferInstance⟩) ≅
      ⟨leftMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y), inferInstance⟩ :=
    { hom := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).hom
      inv := ObjectProperty.homMk (SSet.opFunctorCompOpFunctorIso.app _).inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        exact (SSet.opFunctorCompOpFunctorIso.app _).hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        exact (SSet.opFunctorCompOpFunctorIso.app _).inv_hom_id }
  have hEq2 : f_left = eX.hom ≫ opQCatMap (opQCatMap f_left) ≫ eY.hom := by
    apply ObjectProperty.hom_ext
    have hnat := (SSet.opFunctorCompOpFunctorIso.inv.naturality
      (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y)))
    change coherentArrowLeftMappingSpaceMap C =
      (SSet.opFunctorCompOpFunctorIso.app _).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (coherentArrowLeftMappingSpaceMap C)) ≫
        (SSet.opFunctorCompOpFunctorIso.app _).hom
    erw [← Category.assoc, ← hnat, Category.assoc,
      (SSet.opFunctorCompOpFunctorIso.app _).inv_hom_id, Category.comp_id]
    rfl
  change IsBicategoricalEquivalence f_left
  rw [hEq2]
  exact (isBicategoricalEquivalence_of_strictIso eX).comp
    (hOpOp.comp (isBicategoricalEquivalence_of_strictIso eY))

end LeftMappingSpaceEquivalence

/-!
## Section 3B: Fiberwise Comparison Equivalence
-/

section FiberwiseComparisonEquivalence

open CoherentNerveMappingComparison
open MetrizableBoundedComplexes

private theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [SSet.Quasicategory Y] :
    SSet.Quasicategory X where
  hornFilling' n i σ h0 hn := by
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ e.hom)
    exact ⟨τ ≫ e.inv, by rw [← Category.assoc, ← hτ, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

/-- `dgPathUnderSlicePullbackProj K` is a left fibration (pullback of `underSliceProjection`). -/
private lemma dgPathUnderSlicePullbackProj_leftFibration (K : ComplexCategory) :
    LeftFibration (dgPathUnderSlicePullbackProj K) :=
  leftFibration_of_isPullback
    (IsPullback.of_hasPullback metrizableComplexNerveToDirectDGHomotopyCoherentNerve
      (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K)))

/-- Canonical strict isomorphism between `simplexFiber π b` and `pullback π (endpointVertex B b)`. -/
def simplexFiberToPullbackIso {E B : SSet.{u}} (π : E ⟶ B) (b : B _⦋0⦌) :
    simplexFiber π b ≅ pullback π (endpointVertex B b) where
  hom :=
    pullback.lift (simplexFiberIncl π b) (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨e, he⟩
        exact he)
  inv :=
    { app := fun Δ ↦ TypeCat.ofHom fun p ↦
        ⟨(pullback.fst π (endpointVertex B b)).app Δ p, by
          have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := π) (g := endpointVertex B b)) Δ) p
          simp only [NatTrans.comp_app, types_comp_apply] at hcond
          rw [hcond]
          have huniq : (pullback.snd π (endpointVertex B b)).app Δ p =
              SSet.stdSimplex.objMk (SimplexCategory.const Δ.unop ⦋0⦌ 0).toOrderHom :=
            Subsingleton.elim _ _
          rw [huniq]; rfl⟩
      naturality := fun {_ _} θ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        exact NatTrans.naturality_apply (pullback.fst π (endpointVertex B b)) θ p }
  hom_inv_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨e, he⟩
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_fst (f := π) (g := endpointVertex B b)
        (simplexFiberIncl π b) (SSet.stdSimplex.isTerminalObj₀.from _) _) Δ) ⟨e, he⟩
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p; rfl
    · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      exact Subsingleton.elim _ _

/-- The fiber map induced by `dgPathSimpDiagonalToPullback K` over `L : ComplexCategory`. -/
def dgPathSimpDiagonalToPullbackFiber (K L : ComplexCategory) :
    simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L) ⟶
      simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L) where
  app Δ := TypeCat.ofHom fun ⟨x, hx⟩ ↦
    ⟨(dgPathSimpDiagonalToPullback K).app Δ x, by
      have hproj := ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPathSimpDiagonalToPullback_comp_proj K) Δ) x
      simp only [NatTrans.comp_app, types_comp_apply] at hproj
      exact hproj.trans hx⟩
  naturality {_ _} θ := by
    apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩; apply Subtype.ext
    exact NatTrans.naturality_apply (dgPathSimpDiagonalToPullback K) θ x

/-- Conjugating `dgPathSimpHomSSet K L` by `dgInvCounitIso` gives a strict isomorphism
`dgPathSimpHomSSet K L ≅ dgPathSimpHomSSet (dgInvObj K) (dgInvObj L)`. -/
private def dgPathSimpHomConjIso (K L : ComplexCategory) :
    dgPathSimpHomSSet K L ≅ dgPathSimpHomSSet (dgInvObj K) (dgInvObj L) where
  hom :=
    { app := fun Δ ↦ TypeCat.ofHom fun f ↦
        (dgInvCounitIso K).hom ≫ f ≫ (dgPathSimp.obj Δ).map (dgInvCounitIso L).inv
      naturality := fun {_ _} θ ↦ by
        apply ConcreteCategory.hom_ext; intro f
        change (dgInvCounitIso K).hom ≫ (f ≫ (dgPathSimp.map θ).app L) ≫
            (dgPathSimp.obj _).map (dgInvCounitIso L).inv =
          ((dgInvCounitIso K).hom ≫ f ≫ (dgPathSimp.obj _).map (dgInvCounitIso L).inv) ≫
            (dgPathSimp.map θ).app (dgInvObj L)
        erw [Category.assoc, Category.assoc, Category.assoc,
          ← (dgPathSimp.map θ).naturality (dgInvCounitIso L).inv]
        rfl }
  inv :=
    { app := fun Δ ↦ TypeCat.ofHom fun g ↦
        (dgInvCounitIso K).inv ≫ g ≫ (dgPathSimp.obj Δ).map (dgInvCounitIso L).hom
      naturality := fun {_ _} θ ↦ by
        apply ConcreteCategory.hom_ext; intro g
        change (dgInvCounitIso K).inv ≫ (g ≫ (dgPathSimp.map θ).app (dgInvObj L)) ≫
            (dgPathSimp.obj _).map (dgInvCounitIso L).hom =
          ((dgInvCounitIso K).inv ≫ g ≫ (dgPathSimp.obj _).map (dgInvCounitIso L).hom) ≫
            (dgPathSimp.map θ).app L
        erw [Category.assoc, Category.assoc, Category.assoc,
          ← (dgPathSimp.map θ).naturality (dgInvCounitIso L).hom]
        rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro f
    change (dgInvCounitIso K).inv ≫
        ((dgInvCounitIso K).hom ≫ f ≫ (dgPathSimp.obj Δ).map (dgInvCounitIso L).inv) ≫
        (dgPathSimp.obj Δ).map (dgInvCounitIso L).hom = f
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [Category.assoc, ← (dgPathSimp.obj Δ).map_comp, Iso.inv_hom_id,
      (dgPathSimp.obj Δ).map_id, Category.comp_id]
  inv_hom_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro g
    change (dgInvCounitIso K).hom ≫
        ((dgInvCounitIso K).inv ≫ g ≫ (dgPathSimp.obj Δ).map (dgInvCounitIso L).hom) ≫
        (dgPathSimp.obj Δ).map (dgInvCounitIso L).inv = g
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    erw [Category.assoc, ← (dgPathSimp.obj Δ).map_comp, Iso.hom_inv_id,
      (dgPathSimp.obj Δ).map_id, Category.comp_id]

/-- Strict isomorphism `ULift (dgPathSimpHomSSet K L) ≅ (directDGULiftObject (dgInvObj K) ⟶[SSet] directDGULiftObject (dgInvObj L)).op`. -/
def dgPathSimpHomToULiftEnrichedOpIso (K L : ComplexCategory) :
    SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L) ≅
      (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op :=
  let iso0 : dgPathSimpHomSSet K L ≅
      zModuleSimplicialForget.obj
        ((simplicialRevFunctor (ModuleCat.{0} ℤ)).obj
          (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L))) :=
    dgPathSimpHomConjIso K L ≪≫
      dgPathSimp_homSSetIso (dgInvObj K) (dgInvObj L) ≪≫
      zModuleSimplicialForget.mapIso
        (simplicialAbRevIso (dgMappingDirectZModuleSimplicialModule (dgInvObj K) (dgInvObj L))).symm
  SSet.uliftFunctor.{1, 0}.mapIso iso0 ≪≫
    { hom :=
        { app := fun _ ↦ TypeCat.ofHom fun u ↦ SSet.opObjEquiv.symm u
          naturality := fun {_ _} _ ↦ by apply ConcreteCategory.hom_ext; intro u; rfl }
      inv :=
        { app := fun _ ↦ TypeCat.ofHom fun u ↦ SSet.opObjEquiv u
          naturality := fun {_ _} _ ↦ by apply ConcreteCategory.hom_ext; intro u; rfl }
      hom_inv_id := by ext Δ u; rfl
      inv_hom_id := by ext Δ u; rfl }

private lemma directDGHomotopyCoherentNerveIsoULift_hom_vertex (K : ComplexCategory) :
    directDGHomotopyCoherentNerveIsoULift.hom.app (op ⦋0⦌) (dgDirectNerveVertex K) =
      coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)) := by
  exact enrichedFunctor_uliftFin1_ext (fun _ ↦ rfl)

private lemma directDGHomotopyCoherentNerveIsoULift_inv_vertex (K : ComplexCategory) :
    directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋0⦌)
        (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K))) =
      dgDirectNerveVertex K := by
  rw [← directDGHomotopyCoherentNerveIsoULift_hom_vertex K]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app directDGHomotopyCoherentNerveIsoULift.hom_inv_id (op ⦋0⦌))
    (dgDirectNerveVertex K)

/-- Strict isomorphism transporting the left mapping space of `directDGULiftHomotopyCoherentNerve`
to the left mapping space of `directDGHomotopyCoherentNerve`. -/
def directDGULiftLeftMappingSpaceIso (K L : ComplexCategory) :
    leftMappingSpace directDGULiftHomotopyCoherentNerve
        (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))
        (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L))) ≅
      leftMappingSpace directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L) :=
  leftMappingSpaceIsoOfIso directDGHomotopyCoherentNerveIsoULift.symm
    (directDGHomotopyCoherentNerveIsoULift_inv_vertex K)
    (directDGHomotopyCoherentNerveIsoULift_inv_vertex L)

/-- The fiber comparison map transported to `ULift (dgPathSimpHomSSet K L) ⟶ leftMappingSpace`. -/
def dgPathSimpHomToLeftMappingSpace (K L : ComplexCategory) :
    SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L) ⟶
      leftMappingSpace directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L) :=
  (dgPathSimpDiagonalFiberIso K L).inv ≫
    (simplexFiberToPullbackIso (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L)).inv ≫
    dgPathSimpDiagonalToPullbackFiber K L ≫
    (simplexFiberToPullbackIso (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L)).hom ≫
    (dgPathUnderSlicePullbackFiberIso K L).hom

private def dgPathThickeningUp {n : ℕ}
    {i j : SimplicialThickening (ULift.{0, 0} (Fin n))}
    (f : i ⟶ j) :
    SimplicialThickening.mk (ULift.up i.as.down : ULift.{1, 0} (Fin n)) ⟶
      SimplicialThickening.mk (ULift.up j.as.down : ULift.{1, 0} (Fin n)) where
  I := (fun x : ULift.{0, 0} (Fin n) ↦ (ULift.up x.down : ULift.{1, 0} (Fin n))) '' f.I
  left := Set.mem_image_of_mem _ f.left
  right := Set.mem_image_of_mem _ f.right
  left_le x hx := by rcases hx with ⟨y, hy, rfl⟩; exact f.left_le y hy
  le_right x hx := by rcases hx with ⟨y, hy, rfl⟩; exact f.le_right y hy

private def dgPathThickeningUpFunctor {n : ℕ}
    (i j : SimplicialThickening (ULift.{0, 0} (Fin n))) :
    (i ⟶ j) ⥤
      (SimplicialThickening.mk (ULift.up i.as.down : ULift.{1, 0} (Fin n)) ⟶
        SimplicialThickening.mk (ULift.up j.as.down : ULift.{1, 0} (Fin n))) where
  obj := dgPathThickeningUp
  map {a b} h := InducedCategory.homMk (homOfLE (Set.image_mono (leOfHom h.hom)))

private theorem dgPathDiagonalCoherentSimplex_eq_leftCone
    (K L : ComplexCategory) (n : ℕ)
    (u : (SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L)).obj (op ⦋n⦌)) :
    let x : DGPathDiagonalSimplex K (op ⦋n⦌) :=
      { nerveSimplex := (CategoryTheory.nerve ComplexCategory).map
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (CategoryTheory.nerveEquiv.symm L)
        pathArrow := u.down }
    let hUL : (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
        directDGULiftObject (dgInvObj L)).op.obj (op ⦋n⦌) :=
      (dgPathSimpHomToULiftEnrichedOpIso K L).hom.app (op ⦋n⦌) u
    let cRHS : directDGULiftHomotopyCoherentNerve.obj (op ⦋n + 1⦌) :=
      coherentLeftConeSimplex DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL)
    dgPathDiagonalCoherentSimplex K x =
      directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋n + 1⦌) cRHS := by
  intro x hUL cRHS
  let F_L : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (n + 2))))
      DirectDGSimplicialCategory := dgPathDiagonalCoherentSimplex K x
  let F_R : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (n + 2))))
      DirectDGSimplicialCategory :=
    directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋n + 1⦌) cRHS
  change F_L = F_R
  refine EnrichedFunctor.ext SSet.{0} (fun i ↦ ?_) ?_
  · -- Objects
    rcases i with ⟨⟨i⟩⟩
    dsimp only [F_L, F_R, dgPathDiagonalCoherentSimplex, dgPathDiagonalObj,
      directDGHomotopyCoherentNerveIsoULift, cRHS, leftConeObject]
    refine Fin.cases rfl (fun b ↦ rfl) i
  · -- Enriched hom maps
    intro i j
    rcases i with ⟨⟨i⟩⟩; rcases j with ⟨⟨j⟩⟩
    have heq_app : ∀ {A B : SSet.{0}} (f : A ⟶ B) (h : B = B) (Δ : SimplexCategoryᵒᵖ) (p : A.obj Δ),
        (f ≫ eqToHom h).app Δ p = f.app Δ p := by
      intro A B f h Δ p; rw [eqToHom_refl, Category.comp_id]
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · refine Fin.cases ?_ (fun b ↦ ?_) j
      · -- Case (0, 0)
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
        refine (heq_app _ _ _ _).trans ?_
        change (dgPathDiagonalMap K x ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app Δ p = _
        unfold dgPathDiagonalMap
        simp only [↓reduceDIte]
        have hL : (SemiCartesianMonoidalCategory.toUnit
              (CategoryTheory.nerve (SimplicialThickening.mk (ULift.up (0 : Fin (n + 2))) ⟶
                SimplicialThickening.mk (ULift.up (0 : Fin (n + 2))))) ≫
              CategoryTheory.eId SSet.{0} (directDGObject (dgInvObj K)) ≫ eqToHom rfl).app Δ p =
            (SemiCartesianMonoidalCategory.toUnit
              (CategoryTheory.nerve (SimplicialThickening.mk (ULift.up (0 : Fin (n + 2))) ⟶
                SimplicialThickening.mk (ULift.up (0 : Fin (n + 2))))) ≫
              CategoryTheory.eId SSet.{0} (directDGObject (dgInvObj K))).app Δ p := by
          rw [eqToHom_refl]; rfl
        have hR : (F_R.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app Δ p =
            (SemiCartesianMonoidalCategory.toUnit
              (CategoryTheory.nerve (SimplicialThickening.mk (ULift.up (0 : Fin (n + 2))) ⟶
                SimplicialThickening.mk (ULift.up (0 : Fin (n + 2))))) ≫
              CategoryTheory.eId SSet.{0} (directDGObject (dgInvObj K))).app Δ p := by
          have hlc := congrArg (fun g ↦ (g.app Δ (p ⋙ dgPathThickeningUpFunctor
              (SimplicialThickening.mk (ULift.up 0))
              (SimplicialThickening.mk (ULift.up 0)))).down)
            (leftConeMap_left_left DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL)
              (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 0)) rfl rfl)
          exact hlc.trans (by
            simp only [NatTrans.comp_app]
            rfl)
        exact hL.trans hR.symm
      · -- Case (0, b.succ)
        apply NatTrans.ext; funext Δ; rcases Δ with ⟨m⟩; apply ConcreteCategory.hom_ext; intro p
        refine (heq_app _ _ _ _).trans ?_
        have h0j : (SimplicialThickening.mk (ULift.up b.succ : ULift.{1, 0} (Fin (n + 2)))).as.down ≠ 0 :=
          Fin.succ_ne_zero b
        have h0j0 : (b.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero b
        change (dgPathDiagonalMap K x ⟨⟨0⟩⟩ ⟨⟨b.succ⟩⟩).app (op m) p = _
        rw [dgPathDiagonalMap_zero_pos x (i := ⟨⟨0⟩⟩) (j := ⟨⟨b.succ⟩⟩) rfl h0j0 rfl rfl rfl m rfl p]
        have hinv_id : dgPathDiagonalInvArrow x (Fin.zero_le b) = 𝟙 (dgInvObj L) := by
          dsimp only [dgPathDiagonalInvArrow]
          change (dgInvCounitIso L).hom ≫ 𝟙 L ≫ (dgInvCounitIso L).inv = 𝟙 (dgInvObj L)
          simp
        have hpost_id : ∀ (f : dgInvObj L ⟶ dgInvObj L), f = 𝟙 (dgInvObj L) →
            ∀ z : (dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).obj (op m),
            (zModuleSimplicialForget.map (dgMappingDirectZModulePostcomp (dgInvObj K) f)).app (op m) z = z := by
          rintro _ rfl z
          rw [dgMappingDirectZModulePostcomp_id, zModuleSimplicialForget.map_id]; rfl
        have hL : cast (rfl : ((dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).obj (op m)) =
              ((dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).obj (op m)))
            ((zModuleSimplicialForget.map
                (dgMappingDirectZModulePostcomp (dgInvObj K) (dgPathDiagonalInvArrow x (Fin.zero_le b)))).app (op m)
              ((dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).map
                (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j0) p).op
                (dgPathDiagonalRevSimplex K x))) =
            (dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).map
              (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j0) p).op
              (dgPathDiagonalRevSimplex K x) :=
          hpost_id _ hinv_id _
        have hord : (SSet.stdSimplex.objEquiv ((leftConeCoordinateSimplexMap h0j).app (op m)
            (p ⋙ dgPathThickeningUpFunctor (SimplicialThickening.mk (ULift.up 0))
              (SimplicialThickening.mk (ULift.up b.succ))))) =
            thickeningPathOrderHom (Fin.pos_of_ne_zero h0j0) p := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext r
          change ((leftConeFirstOne h0j (dgPathThickeningUp (p.obj r))).down.pred _).rev =
            (thickeningPathFirstPos (Fin.pos_of_ne_zero h0j0) (p.obj r)).rev
          congr 1
          apply Fin.ext
          have hmin : (leftConeFirstOne h0j (dgPathThickeningUp (p.obj r))).down =
              (thickeningPathFirstPos (Fin.pos_of_ne_zero h0j0) (p.obj r)).succ := by
            apply le_antisymm
            · exact Finset.min'_le (leftConeOneVertices (dgPathThickeningUp (p.obj r)))
                (ULift.up (thickeningPathFirstPos (Fin.pos_of_ne_zero h0j0) (p.obj r)).succ) (by
                  simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨⟨ULift.up (thickeningPathFirstPos (Fin.pos_of_ne_zero h0j0) (p.obj r)).succ,
                    thickeningPathFirstPos_succ_mem (hj := Fin.pos_of_ne_zero h0j0) (p.obj r), rfl⟩,
                    Fin.succ_ne_zero _⟩)
            · have hm := leftConeFirstOne_mem h0j (dgPathThickeningUp (p.obj r))
              rcases hm.1 with ⟨z, hz, hz_eq⟩
              have hz_ne : z.down ≠ 0 := by
                intro h0; apply hm.2; rw [← congrArg ULift.down hz_eq]; exact h0
              have hle := thickeningPathFirstPos_le_of_mem (hj := Fin.pos_of_ne_zero h0j0)
                (q := p.obj r) (t := z.down.pred hz_ne) (by simpa [Fin.succ_pred] using hz)
              have hle' : (thickeningPathFirstPos (Fin.pos_of_ne_zero h0j0) (p.obj r)).succ ≤ z.down := by
                simpa [Fin.succ_pred] using Fin.succ_le_succ_iff.mpr hle
              simpa [← congrArg ULift.down hz_eq] using hle'
          simp [hmin]
        have hrev_eq : (SSet.opObjEquiv hUL).down = dgPathDiagonalRevSimplex K x := rfl
        have hyon : (SSet.yonedaEquiv.symm (SSet.opObjEquiv hUL)).app (op m)
            ((leftConeCoordinateSimplexMap h0j).app (op m)
              (p ⋙ dgPathThickeningUpFunctor (SimplicialThickening.mk (ULift.up 0))
                (SimplicialThickening.mk (ULift.up b.succ)))) =
            ULift.up ((dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).map
              (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j0) p).op
              (dgPathDiagonalRevSimplex K x)) := by
          rw [SSet.yonedaEquiv_symm_app, hord]
          exact congrArg ULift.up (congrArg
            ((dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).map
              (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j0) p).op) hrev_eq)
        have hR : (F_R.map ⟨⟨0⟩⟩ ⟨⟨b.succ⟩⟩).app (op m) p =
            (dgMappingDirectZModuleSSet (dgInvObj K) (dgInvObj L)).map
              (thickeningPathOrderHom (Fin.pos_of_ne_zero h0j0) p).op
              (dgPathDiagonalRevSimplex K x) := by
          have hlc := congrArg (fun g ↦ (g.app (op m) (p ⋙ dgPathThickeningUpFunctor
              (SimplicialThickening.mk (ULift.up 0))
              (SimplicialThickening.mk (ULift.up b.succ)))).down)
            (leftConeMap_left_right DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL)
              (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up b.succ)) rfl h0j)
          exact hlc.trans (by
            simp only [NatTrans.comp_app]
            exact congrArg ULift.down hyon)
        exact hL.trans hR.symm
    · refine Fin.cases ?_ (fun b ↦ ?_) j
      · -- Case (a.succ, 0): empty hom
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
        exfalso
        exact Fin.succ_ne_zero a (Fin.le_zero_iff.mp
          (OrdinaryToSimplicialNerve.uliftFin_down_mono
            ((p.obj ⟨0, Nat.zero_lt_succ _⟩).left_le _ (p.obj ⟨0, Nat.zero_lt_succ _⟩).right)))
      · -- Case (a.succ, b.succ)
        apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
        have hij : ULift.up a.succ ≤ ULift.up b.succ :=
          (p.obj ⟨0, Nat.zero_lt_succ _⟩).left_le _ (p.obj ⟨0, Nat.zero_lt_succ _⟩).right
        have hab : a ≤ b := Fin.succ_le_succ_iff.mp (OrdinaryToSimplicialNerve.uliftFin_down_mono.{0} hij)
        refine (heq_app _ _ _ _).trans ?_
        change (dgPathDiagonalMap K x ⟨⟨a.succ⟩⟩ ⟨⟨b.succ⟩⟩).app Δ p = _
        rw [congrArg (fun f ↦ f.app Δ p)
          (dgPathDiagonalMap_pos_pos x (i := ⟨⟨a.succ⟩⟩) (j := ⟨⟨b.succ⟩⟩)
            (Fin.succ_ne_zero a) (Fin.succ_ne_zero b) hij rfl rfl hab rfl rfl)]
        have hinv_id : dgPathDiagonalInvArrow x hab = 𝟙 (dgInvObj L) := by
          dsimp only [dgPathDiagonalInvArrow]
          change (dgInvCounitIso L).hom ≫ 𝟙 L ≫ (dgInvCounitIso L).inv = 𝟙 (dgInvObj L)
          simp
        have hconj_id : ∀ {A B : DirectDGSimplicialCategory} (h1 : A = B) (h2 : B = A)
            (f : B ⟶ B), f = 𝟙 B → eqToHom h1 ≫ f ≫ eqToHom h2 = 𝟙 A := by
          rintro A _ rfl h2 _ rfl; simp
        have hL_mor :
            eqToHom (rfl : dgPathDiagonalObj K x ⟨⟨a.succ⟩⟩ =
                directDGObject (dgInvObj (x.nerveSimplex.obj a))) ≫
              directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hab) ≫
              eqToHom (rfl : dgPathDiagonalObj K x ⟨⟨b.succ⟩⟩ =
                directDGObject (dgInvObj (x.nerveSimplex.obj b))).symm =
            𝟙 (directDGObject (dgInvObj L)) :=
          hconj_id rfl rfl _
            ((congrArg directDGMorphismOfComplexHom hinv_id).trans
              (directDGMorphismOfComplexHom_id (dgInvObj L)))
        have hL_e : ForgetEnrichment.homTo SSet.{0}
            (eqToHom (rfl : dgPathDiagonalObj K x ⟨⟨a.succ⟩⟩ =
                directDGObject (dgInvObj (x.nerveSimplex.obj a))) ≫
              directDGMorphismOfComplexHom (dgPathDiagonalInvArrow x hab) ≫
              eqToHom (rfl : dgPathDiagonalObj K x ⟨⟨b.succ⟩⟩ =
                directDGObject (dgInvObj (x.nerveSimplex.obj b))).symm) =
            CategoryTheory.eId SSet.{0} (directDGObject (dgInvObj L)) :=
          (congrArg (ForgetEnrichment.homTo SSet.{0}) hL_mor).trans
            (ForgetEnrichment.homTo_id SSet.{0} (directDGObject (dgInvObj L)))
        have hR : (F_R.map ⟨⟨a.succ⟩⟩ ⟨⟨b.succ⟩⟩).app Δ p =
            (CategoryTheory.eId SSet.{0} (directDGObject (dgInvObj L))).app Δ PUnit.unit := by
          have hlc := congrArg (fun g ↦ (g.app Δ (p ⋙ dgPathThickeningUpFunctor
              (SimplicialThickening.mk (ULift.up a.succ))
              (SimplicialThickening.mk (ULift.up b.succ)))).down)
            (leftConeMap_right_right DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL)
              (SimplicialThickening.mk (ULift.up a.succ))
              (SimplicialThickening.mk (ULift.up b.succ))
              (Fin.succ_ne_zero a) (Fin.succ_ne_zero b))
          exact hlc.trans (by
            simp only [NatTrans.comp_app]
            rfl)
        rw [hR]
        simp only [NatTrans.comp_app, types_comp_apply]
        have hunit : (SemiCartesianMonoidalCategory.toUnit
            (CategoryTheory.nerve (SimplicialThickening.mk (ULift.up a.succ : ULift.{0, 0} (Fin (n + 2))) ⟶
              SimplicialThickening.mk (ULift.up b.succ : ULift.{0, 0} (Fin (n + 2)))))).app Δ p =
            PUnit.unit := rfl
        rw [hunit]
        exact congrArg (fun φ : (𝟙_ SSet.{0} ⟶
            (dgPathDiagonalObj K x ⟨⟨a.succ⟩⟩ ⟶[SSet.{0}] dgPathDiagonalObj K x ⟨⟨b.succ⟩⟩)) ↦
            φ.app Δ PUnit.unit) hL_e


theorem dgPathSimpHomToLeftMappingSpace_eq_factorization (K L : ComplexCategory) :
    dgPathSimpHomToLeftMappingSpace K L =
      (dgPathSimpHomToULiftEnrichedOpIso K L).hom ≫
        coherentArrowLeftMappingSpaceMap DirectDGULiftSimplicialCategory
          (X := directDGULiftObject (dgInvObj K)) (Y := directDGULiftObject (dgInvObj L)) ≫
        (directDGULiftLeftMappingSpaceIso K L).hom := by
  apply pullback.hom_ext
  · -- First projection to `underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K)`
    change dgPathSimpHomToLeftMappingSpace K L ≫
        leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
          (dgDirectNerveVertex K) (dgDirectNerveVertex L) =
      ((dgPathSimpHomToULiftEnrichedOpIso K L).hom ≫
        coherentArrowLeftMappingSpaceMap DirectDGULiftSimplicialCategory
          (X := directDGULiftObject (dgInvObj K)) (Y := directDGULiftObject (dgInvObj L)) ≫
        (directDGULiftLeftMappingSpaceIso K L).hom) ≫
        leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
          (dgDirectNerveVertex K) (dgDirectNerveVertex L)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    apply NatTrans.ext; funext U; rcases U with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext; intro u
    let F0 := emptyAugmentation.{1}.obj (Δ[0] : SSet.{1})
    let GN := emptyAugmentation.{1}.obj directDGHomotopyCoherentNerve
    let aN : F0 ⟶ GN := emptyAugmentation.{1}.map (SSet.yonedaEquiv.symm (dgDirectNerveVertex K))
    have hempty : ∀ {A : AugmentedSSet.{1}} {B : SSet.{1}} {f g : A ⟶ emptyAugmentation.{1}.obj B},
        forgetAugmentation.{1}.map f = forgetAugmentation.{1}.map g → f = g := by
      intro A B f g hfg
      apply NatTrans.ext; funext t; rcases t with ⟨t⟩
      cases t with
      | star => exact (emptyAugmentationStarIsTerminal B).hom_ext _ _
      | of Δ => exact congrArg (fun (h : _ ⟶ B) ↦ h.app (op Δ)) hfg
    let fMap : (underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K)).obj (op ⦋n⦌) →
        (forgetAugmentation.{1}.obj
          ((augmentedDayTensorLeft F0).obj (emptyAugmentation.{1}.obj (Δ[n] : SSet.{1}))) ⟶
          directDGHomotopyCoherentNerve) := fun w ↦
      forgetAugmentation.{1}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) aN)
          (SSet.yonedaEquiv.symm w)).1
    have hfMap_inj : Function.Injective fMap := fun w₁ w₂ hw ↦
      SSet.yonedaEquiv.symm.injective <|
        (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) aN).injective <|
          Subtype.ext (hempty hw)
    apply hfMap_inj
    let x : DGPathDiagonalSimplex K (op ⦋n⦌) :=
      { nerveSimplex := (CategoryTheory.nerve ComplexCategory).map
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (CategoryTheory.nerveEquiv.symm L)
        pathArrow := u.down }
    let hUL : (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
        directDGULiftObject (dgInvObj L)).op.obj (op ⦋n⦌) :=
      (dgPathSimpHomToULiftEnrichedOpIso K L).hom.app (op ⦋n⦌) u
    let cRHS : directDGULiftHomotopyCoherentNerve.obj (op ⦋n + 1⦌) :=
      coherentLeftConeSimplex DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL)
    have hLHS : fMap ((dgPathSimpHomToLeftMappingSpace K L ≫
          leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
            (dgDirectNerveVertex K) (dgDirectNerveVertex L)).app (op ⦋n⦌) u) =
        (leftConeStdSimplexIso n).hom ≫
          SSet.yonedaEquiv.symm (dgPathDiagonalCoherentSimplex K x) := by
      have hfst : dgPathSimpHomToLeftMappingSpace K L ≫
          leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
            (dgDirectNerveVertex K) (dgDirectNerveVertex L) =
          (dgPathSimpDiagonalFiberIso K L).inv ≫
            pullback.fst (dgPathSimpDiagonalProj K)
              (endpointVertex (CategoryTheory.nerve ComplexCategory)
                (CategoryTheory.nerveEquiv.symm L)) ≫
            dgPathSimpDiagonalToUnderSlice K := by
        unfold dgPathSimpHomToLeftMappingSpace
        have h1 : (dgPathUnderSlicePullbackFiberIso K L).hom ≫
            leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
              (dgDirectNerveVertex K) (dgDirectNerveVertex L) =
            pullback.fst (dgPathUnderSlicePullbackProj K)
              (endpointVertex (CategoryTheory.nerve ComplexCategory)
                (CategoryTheory.nerveEquiv.symm L)) ≫
            pullback.snd metrizableComplexNerveToDirectDGHomotopyCoherentNerve
              (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K)) := by
          dsimp only [dgPathUnderSlicePullbackFiberIso, leftMappingSpaceToUnderSlice]
          exact pullback.lift_fst _ _ _
        have h2 : (simplexFiberToPullbackIso (dgPathUnderSlicePullbackProj K)
              (CategoryTheory.nerveEquiv.symm L)).hom ≫
            pullback.fst (dgPathUnderSlicePullbackProj K)
              (endpointVertex (CategoryTheory.nerve ComplexCategory)
                (CategoryTheory.nerveEquiv.symm L)) =
            simplexFiberIncl (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L) := by
          dsimp only [simplexFiberToPullbackIso]
          exact pullback.lift_fst _ _ _
        have h3 : dgPathSimpDiagonalToPullbackFiber K L ≫
            simplexFiberIncl (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L) =
            simplexFiberIncl (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L) ≫
              dgPathSimpDiagonalToPullback K := rfl
        have h4 : (simplexFiberToPullbackIso (dgPathSimpDiagonalProj K)
              (CategoryTheory.nerveEquiv.symm L)).inv ≫
            simplexFiberIncl (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L) =
            pullback.fst (dgPathSimpDiagonalProj K)
              (endpointVertex (CategoryTheory.nerve ComplexCategory)
                (CategoryTheory.nerveEquiv.symm L)) := rfl
        have h5 : dgPathSimpDiagonalToPullback K ≫
            pullback.snd metrizableComplexNerveToDirectDGHomotopyCoherentNerve
              (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K)) =
            dgPathSimpDiagonalToUnderSlice K := by
          dsimp only [dgPathSimpDiagonalToPullback]
          exact pullback.lift_snd _ _ _
        simp only [Category.assoc]
        rw [h1, reassoc_of% h2, reassoc_of% h3, h5, reassoc_of% h4]
      have hx_app : ((dgPathSimpDiagonalFiberIso K L).inv ≫
          pullback.fst (dgPathSimpDiagonalProj K)
            (endpointVertex (CategoryTheory.nerve ComplexCategory)
              (CategoryTheory.nerveEquiv.symm L))).app (op ⦋n⦌) u = x := by
        erw [pullback.lift_fst]; rfl
      have harg : (dgPathSimpHomToLeftMappingSpace K L ≫
          leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
            (dgDirectNerveVertex K) (dgDirectNerveVertex L)).app (op ⦋n⦌) u =
          (dgPathSimpDiagonalToUnderSlice K).app (op ⦋n⦌) x := by
        rw [hfst, ← Category.assoc, NatTrans.comp_app, types_comp_apply, hx_app]
      refine (congrArg fMap harg).trans ?_
      dsimp only [fMap, dgPathSimpDiagonalToUnderSlice, dgPathDiagonalUnderSliceSimplex]
      refine (congrArg (fun ψ ↦ forgetAugmentation.{1}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) aN) ψ).1)
        (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans ?_
      refine (congrArg (fun p ↦ forgetAugmentation.{1}.map p.1)
        (Equiv.apply_symm_apply (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) aN) _)).trans ?_
      dsimp only [fixedBaseDayConvolutionMapOfJoin]
      exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
    have hRHS : fMap (((dgPathSimpHomToULiftEnrichedOpIso K L).hom ≫
            coherentArrowLeftMappingSpaceMap DirectDGULiftSimplicialCategory
              (X := directDGULiftObject (dgInvObj K)) (Y := directDGULiftObject (dgInvObj L)) ≫
            (directDGULiftLeftMappingSpaceIso K L).hom ≫
            leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
              (dgDirectNerveVertex K) (dgDirectNerveVertex L)).app (op ⦋n⦌) u) =
        (leftConeStdSimplexIso n).hom ≫
          SSet.yonedaEquiv.symm (directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋n + 1⦌) cRHS) := by
      have hfst : coherentArrowLeftMappingSpaceMap DirectDGULiftSimplicialCategory
            (X := directDGULiftObject (dgInvObj K)) (Y := directDGULiftObject (dgInvObj L)) ≫
          (directDGULiftLeftMappingSpaceIso K L).hom ≫
          leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
            (dgDirectNerveVertex K) (dgDirectNerveVertex L) =
          coherentArrowLeftConeUnderSliceMap DirectDGULiftSimplicialCategory
              (X := directDGULiftObject (dgInvObj K))
              (Y := directDGULiftObject (dgInvObj L)) ≫
            underSliceMap directDGHomotopyCoherentNerveIsoULift.inv
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K))) ≫
            eqToHom (congrArg (underSlice directDGHomotopyCoherentNerve)
              (directDGHomotopyCoherentNerveIsoULift_inv_vertex K)) := by
        have h1 : ∀ {vK vL : directDGHomotopyCoherentNerve _⦋0⦌}
            (hK : vK = dgDirectNerveVertex K) (hL : vL = dgDirectNerveVertex L),
            eqToHom (by rw [hK, hL]) ≫
            leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
              (dgDirectNerveVertex K) (dgDirectNerveVertex L) =
            leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve vK vL ≫
              eqToHom (by rw [hK]) := by
          rintro _ _ rfl rfl; simp
        have h2 : leftMappingSpaceMap directDGHomotopyCoherentNerveIsoULift.inv
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L))) ≫
            leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
              (directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋0⦌)
                (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K))))
              (directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋0⦌)
                (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L)))) =
            leftMappingSpaceToUnderSlice directDGULiftHomotopyCoherentNerve
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L))) ≫
            underSliceMap directDGHomotopyCoherentNerveIsoULift.inv
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K))) :=
          pullback.lift_fst _ _ _
        have hmid : (leftMappingSpaceMap directDGHomotopyCoherentNerveIsoULift.inv
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))
              (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L))) ≫
            eqToHom (by
              rw [directDGHomotopyCoherentNerveIsoULift_inv_vertex K,
                directDGHomotopyCoherentNerveIsoULift_inv_vertex L])) ≫
          leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
            (dgDirectNerveVertex K) (dgDirectNerveVertex L) =
          leftMappingSpaceToUnderSlice directDGULiftHomotopyCoherentNerve
            (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))
            (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L))) ≫
          underSliceMap directDGHomotopyCoherentNerveIsoULift.inv
            (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K))) ≫
          eqToHom (by rw [directDGHomotopyCoherentNerveIsoULift_inv_vertex K]) := by
          rw [Category.assoc,
            h1 (directDGHomotopyCoherentNerveIsoULift_inv_vertex K)
              (directDGHomotopyCoherentNerveIsoULift_inv_vertex L),
            ← Category.assoc]
          exact (congrArg (· ≫ _) h2).trans (Category.assoc _ _ _)
        exact (congrArg (_ ≫ ·) hmid).trans <|
          (Category.assoc _ _ _).symm.trans <|
            congrArg (· ≫ _) (coherentArrowLeftMappingSpaceMap_fst DirectDGULiftSimplicialCategory)
      have hcomp_app : ∀ {A B C : SSet.{1}} (f : A ⟶ B) (g : B ⟶ C) (z : A.obj (op ⦋n⦌)),
          (f ≫ g).app (op ⦋n⦌) z = g.app (op ⦋n⦌) (f.app (op ⦋n⦌) z) :=
        fun _ _ _ ↦ rfl
      let uR_mid : (underSlice directDGULiftHomotopyCoherentNerve
          (coherentNerveVertex DirectDGULiftSimplicialCategory
            (directDGULiftObject (dgInvObj K)))).obj (op ⦋n⦌) :=
        (coherentArrowLeftConeUnderSliceMap DirectDGULiftSimplicialCategory
            (X := directDGULiftObject (dgInvObj K))
            (Y := directDGULiftObject (dgInvObj L))).app (op ⦋n⦌) hUL
      let uR : (underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K)).obj (op ⦋n⦌) :=
        (underSliceMap directDGHomotopyCoherentNerveIsoULift.inv
            (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K))) ≫
          eqToHom (congrArg (underSlice directDGHomotopyCoherentNerve)
            (directDGHomotopyCoherentNerveIsoULift_inv_vertex K))).app (op ⦋n⦌) uR_mid
      have hargR : ((dgPathSimpHomToULiftEnrichedOpIso K L).hom ≫
            coherentArrowLeftMappingSpaceMap DirectDGULiftSimplicialCategory
              (X := directDGULiftObject (dgInvObj K)) (Y := directDGULiftObject (dgInvObj L)) ≫
            (directDGULiftLeftMappingSpaceIso K L).hom ≫
            leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
              (dgDirectNerveVertex K) (dgDirectNerveVertex L)).app (op ⦋n⦌) u = uR :=
        (hcomp_app _ _ u).trans <|
          (congrArg (fun f ↦ f.app (op ⦋n⦌) hUL) hfst).trans (hcomp_app _ _ hUL)
      refine (congrArg fMap hargR).trans ?_
      let φ : (Δ[n] : SSet.{1}) ⟶
          underSlice directDGULiftHomotopyCoherentNerve
            (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K))) :=
        SSet.yonedaEquiv.symm uR_mid
      have hcomp : SSet.yonedaEquiv.symm uR =
          (φ ≫ underSliceMap directDGHomotopyCoherentNerveIsoULift.inv
            (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))) ≫
            eqToHom (congrArg (underSlice directDGHomotopyCoherentNerve)
              (directDGHomotopyCoherentNerveIsoULift_inv_vertex K)) :=
        (yonedaEquiv_symm_comp_apply _ uR_mid).trans (Category.assoc _ _ _).symm
      have hφ : φ = coherentLeftConeUnderSliceMap DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL) := by
        change SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv (coherentLeftConeUnderSliceMap DirectDGULiftSimplicialCategory
            (SSet.opObjEquiv hUL))) = _
        exact Equiv.symm_apply_apply SSet.yonedaEquiv _
      have hbase : forgetAugmentation.{1}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0
            (emptyAugmentation.{1}.obj directDGULiftHomotopyCoherentNerve) (Δ[n] : SSet.{1})
            (emptyAugmentation.{1}.map (SSet.yonedaEquiv.symm
              (coherentNerveVertex DirectDGULiftSimplicialCategory
                (directDGULiftObject (dgInvObj K)))))) φ).1 =
          (leftConeStdSimplexIso n).hom ≫
            SSet.yonedaEquiv.symm (coherentLeftConeSimplex DirectDGULiftSimplicialCategory
              (SSet.opObjEquiv hUL)) := by
        refine (congrArg (fun ψ ↦ forgetAugmentation.{1}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0
              (emptyAugmentation.{1}.obj directDGULiftHomotopyCoherentNerve) (Δ[n] : SSet.{1})
              (emptyAugmentation.{1}.map (SSet.yonedaEquiv.symm
                (coherentNerveVertex DirectDGULiftSimplicialCategory
                  (directDGULiftObject (dgInvObj K)))))) ψ).1) hφ).trans ?_
        dsimp only [coherentLeftConeUnderSliceMap]
        refine (congrArg (fun p ↦ forgetAugmentation.{1}.map p.1)
          (Equiv.apply_symm_apply (relativeDaySliceOverMapFixedBaseEquiv F0
            (emptyAugmentation.{1}.obj directDGULiftHomotopyCoherentNerve) (Δ[n] : SSet.{1})
            (emptyAugmentation.{1}.map (SSet.yonedaEquiv.symm
              (coherentNerveVertex DirectDGULiftSimplicialCategory
                (directDGULiftObject (dgInvObj K))))))
            (fixedBaseDayConvolutionMapOfJoin
              (coherentLeftConeJoinMap DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL))
              (SSet.yonedaEquiv.symm (coherentNerveVertex DirectDGULiftSimplicialCategory
                (directDGULiftObject (dgInvObj K))))
              (coherentLeftConeJoinMap_left DirectDGULiftSimplicialCategory
                (SSet.opObjEquiv hUL))))).trans ?_
        dsimp only [fixedBaseDayConvolutionMapOfJoin]
        exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
      have hyon_inv : SSet.yonedaEquiv.symm
            (coherentLeftConeSimplex DirectDGULiftSimplicialCategory (SSet.opObjEquiv hUL)) ≫
          directDGHomotopyCoherentNerveIsoULift.inv =
          SSet.yonedaEquiv.symm (directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋n + 1⦌) cRHS) :=
        (yonedaEquiv_symm_comp_apply directDGHomotopyCoherentNerveIsoULift.inv _).symm
      exact (congrArg (fun ψ ↦ forgetAugmentation.{1}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{1}) aN) ψ).1) hcomp).trans <|
        (forgetAugmentation_relativeDaySlice_eqToHom
          (directDGHomotopyCoherentNerveIsoULift_inv_vertex K) _).trans <|
        (forgetAugmentation_relativeDaySlice_comp_underSliceMap
          directDGHomotopyCoherentNerveIsoULift.inv _ φ).trans <|
        (congrArg (· ≫ directDGHomotopyCoherentNerveIsoULift.inv) hbase).trans <|
        (Category.assoc _ _ _).trans (congrArg ((leftConeStdSimplexIso n).hom ≫ ·) hyon_inv)
    have hmid : (leftConeStdSimplexIso n).hom ≫
          SSet.yonedaEquiv.symm (dgPathDiagonalCoherentSimplex K x) =
        (leftConeStdSimplexIso n).hom ≫
          SSet.yonedaEquiv.symm (directDGHomotopyCoherentNerveIsoULift.inv.app (op ⦋n + 1⦌) cRHS) := by
      exact congrArg ((leftConeStdSimplexIso n).hom ≫ SSet.yonedaEquiv.symm ·)
        (dgPathDiagonalCoherentSimplex_eq_leftCone K L n u)
    exact (hLHS.trans hmid).trans hRHS.symm
  · -- Second projection to `Δ[0]`
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    exact Subsingleton.elim _ _



/-- `dgPathSimpHomToLeftMappingSpace K L` is a bicategorical equivalence of quasicategories. -/
theorem dgPathSimpHomToLeftMappingSpace_isBicategoricalEquivalence (K L : ComplexCategory) :
    have : SSet.Quasicategory (SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L)) := by
      have : SSet.Quasicategory
          (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op :=
        (opQCat ⟨directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
          directDGULiftObject (dgInvObj L), inferInstance⟩).property
      exact quasicategory_of_iso (dgPathSimpHomToULiftEnrichedOpIso K L)
    have : SSet.Quasicategory (leftMappingSpace directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L)) :=
      leftMappingSpace_quasicategory directDGHomotopyCoherentNerve _ _
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (dgPathSimpHomToLeftMappingSpace K L) :
        (⟨SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L), inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨leftMappingSpace directDGHomotopyCoherentNerve
            (dgDirectNerveVertex K) (dgDirectNerveVertex L), inferInstance⟩) := by
  have : SSet.Quasicategory
      (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op :=
    (opQCat ⟨directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
      directDGULiftObject (dgInvObj L), inferInstance⟩).property
  have : SSet.Quasicategory (SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L)) :=
    quasicategory_of_iso (dgPathSimpHomToULiftEnrichedOpIso K L)
  have : SSet.Quasicategory (leftMappingSpace directDGHomotopyCoherentNerve
      (dgDirectNerveVertex K) (dgDirectNerveVertex L)) :=
    leftMappingSpace_quasicategory directDGHomotopyCoherentNerve _ _
  have : SSet.Quasicategory (leftMappingSpace directDGULiftHomotopyCoherentNerve
      (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))
      (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L)))) :=
    (coherentLeftMappingSpaceQCat DirectDGULiftSimplicialCategory
      (directDGULiftObject (dgInvObj K)) (directDGULiftObject (dgInvObj L))).property
  let eDom : (⟨SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L), inferInstance⟩ : SSet.QCat.{1}) ≅
      ⟨(directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op, inferInstance⟩ :=
    { hom := ObjectProperty.homMk (dgPathSimpHomToULiftEnrichedOpIso K L).hom
      inv := ObjectProperty.homMk (dgPathSimpHomToULiftEnrichedOpIso K L).inv
      hom_inv_id := by apply ObjectProperty.hom_ext; exact (dgPathSimpHomToULiftEnrichedOpIso K L).hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext; exact (dgPathSimpHomToULiftEnrichedOpIso K L).inv_hom_id }
  let eCod : (⟨leftMappingSpace directDGULiftHomotopyCoherentNerve
        (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj K)))
        (coherentNerveVertex DirectDGULiftSimplicialCategory (directDGULiftObject (dgInvObj L))),
        inferInstance⟩ : SSet.QCat.{1}) ≅
      ⟨leftMappingSpace directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L), inferInstance⟩ :=
    { hom := ObjectProperty.homMk (directDGULiftLeftMappingSpaceIso K L).hom
      inv := ObjectProperty.homMk (directDGULiftLeftMappingSpaceIso K L).inv
      hom_inv_id := by apply ObjectProperty.hom_ext; exact (directDGULiftLeftMappingSpaceIso K L).hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext; exact (directDGULiftLeftMappingSpaceIso K L).inv_hom_id }
  have hEq : (ObjectProperty.homMk (dgPathSimpHomToLeftMappingSpace K L) :
        (⟨SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L), inferInstance⟩ : SSet.QCat.{1}) ⟶
        (⟨leftMappingSpace directDGHomotopyCoherentNerve
          (dgDirectNerveVertex K) (dgDirectNerveVertex L), inferInstance⟩ : SSet.QCat.{1})) =
      eDom.hom ≫
        ObjectProperty.homMk (coherentArrowLeftMappingSpaceMap DirectDGULiftSimplicialCategory
          (X := directDGULiftObject (dgInvObj K)) (Y := directDGULiftObject (dgInvObj L))) ≫
        eCod.hom := by
    apply ObjectProperty.hom_ext
    exact dgPathSimpHomToLeftMappingSpace_eq_factorization K L
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk (dgPathSimpHomToLeftMappingSpace K L) :
      (⟨SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L), inferInstance⟩ : SSet.QCat.{1}) ⟶
      (⟨leftMappingSpace directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L), inferInstance⟩ : SSet.QCat.{1}))
  rw [hEq]
  exact (isBicategoricalEquivalence_of_strictIso eDom).comp
    ((coherentArrowLeftMappingSpaceMap_isBicategoricalEquivalence
      DirectDGULiftSimplicialCategory
      (directDGULiftObject (dgInvObj K)) (directDGULiftObject (dgInvObj L))).comp
      (isBicategoricalEquivalence_of_strictIso eCod))

/-- **Fiberwise Bicategorical Equivalence**: For every `K L : ComplexCategory`, the fiber map
`dgPathSimpDiagonalToPullbackFiber K L` is a bicategorical equivalence of quasicategories. -/
theorem dgPathSimpDiagonalToPullbackFiber_isBicategoricalEquivalence (K L : ComplexCategory) :
    have : SSet.Quasicategory
        (simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L)) := by
      have : SSet.Quasicategory
          (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op :=
        (opQCat ⟨directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
          directDGULiftObject (dgInvObj L), inferInstance⟩).property
      have : SSet.Quasicategory (SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L)) :=
        quasicategory_of_iso (dgPathSimpHomToULiftEnrichedOpIso K L)
      exact quasicategory_of_iso
        (simplexFiberToPullbackIso (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L) ≪≫
          dgPathSimpDiagonalFiberIso K L)
    have : SSet.Quasicategory
        (simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L)) :=
      have : LeftFibration (dgPathUnderSlicePullbackProj K) :=
        dgPathUnderSlicePullbackProj_leftFibration K
      simplexFiber_quasicategory (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (dgPathSimpDiagonalToPullbackFiber K L) :
        (⟨simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L),
          inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L),
            inferInstance⟩) := by
  have : LeftFibration (dgPathUnderSlicePullbackProj K) :=
    dgPathUnderSlicePullbackProj_leftFibration K
  have : SSet.Quasicategory
      (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op :=
    (opQCat ⟨directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
      directDGULiftObject (dgInvObj L), inferInstance⟩).property
  have : SSet.Quasicategory (SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L)) :=
    quasicategory_of_iso (dgPathSimpHomToULiftEnrichedOpIso K L)
  let isoDom := simplexFiberToPullbackIso (dgPathSimpDiagonalProj K)
      (CategoryTheory.nerveEquiv.symm L) ≪≫ dgPathSimpDiagonalFiberIso K L
  let isoCod := simplexFiberToPullbackIso (dgPathUnderSlicePullbackProj K)
      (CategoryTheory.nerveEquiv.symm L) ≪≫ dgPathUnderSlicePullbackFiberIso K L
  have : SSet.Quasicategory
      (simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L)) :=
    quasicategory_of_iso isoDom
  have : SSet.Quasicategory
      (simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L)) :=
    simplexFiber_quasicategory (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L)
  have : SSet.Quasicategory (leftMappingSpace directDGHomotopyCoherentNerve
      (dgDirectNerveVertex K) (dgDirectNerveVertex L)) :=
    leftMappingSpace_quasicategory directDGHomotopyCoherentNerve _ _
  let eDom : (⟨simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L),
        inferInstance⟩ : SSet.QCat.{1}) ≅
      ⟨SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L), inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoDom.hom
      inv := ObjectProperty.homMk isoDom.inv
      hom_inv_id := by apply ObjectProperty.hom_ext; exact isoDom.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext; exact isoDom.inv_hom_id }
  let eCod : (⟨leftMappingSpace directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L), inferInstance⟩ : SSet.QCat.{1}) ≅
      ⟨simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L),
        inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoCod.inv
      inv := ObjectProperty.homMk isoCod.hom
      hom_inv_id := by apply ObjectProperty.hom_ext; exact isoCod.inv_hom_id
      inv_hom_id := by apply ObjectProperty.hom_ext; exact isoCod.hom_inv_id }
  have hEq : (ObjectProperty.homMk (dgPathSimpDiagonalToPullbackFiber K L) :
        (⟨simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L),
          inferInstance⟩ : SSet.QCat.{1}) ⟶
        (⟨simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L),
          inferInstance⟩ : SSet.QCat.{1})) =
      eDom.hom ≫ ObjectProperty.homMk (dgPathSimpHomToLeftMappingSpace K L) ≫ eCod.hom := by
    apply ObjectProperty.hom_ext
    change dgPathSimpDiagonalToPullbackFiber K L =
      isoDom.hom ≫ dgPathSimpHomToLeftMappingSpace K L ≫ isoCod.inv
    dsimp only [dgPathSimpHomToLeftMappingSpace, isoDom, isoCod, Iso.trans_hom, Iso.trans_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk (dgPathSimpDiagonalToPullbackFiber K L) :
      (⟨simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L),
        inferInstance⟩ : SSet.QCat.{1}) ⟶
      (⟨simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L),
        inferInstance⟩ : SSet.QCat.{1}))
  rw [hEq]
  exact (isBicategoricalEquivalence_of_strictIso eDom).comp
    ((dgPathSimpHomToLeftMappingSpace_isBicategoricalEquivalence K L).comp
      (isBicategoricalEquivalence_of_strictIso eCod))

end FiberwiseComparisonEquivalence

/-!
## Section 3C & Section 4: Bisimplicial Cotensor Bridge & Unconditional Obligation A Closure
-/

section ObligationAClosureSection

open MetrizableBoundedComplexes

/-- General bisimplicial cotensor lift: any morphism `ψ : bisimplicialDiagonal X ⟶ E` over `B`
canonically lifts to a bisimplicial map `X ⟶ leftFibrationCotensorBiSSet π` over `B` whose
diagonal evaluation recovers `ψ`. -/
def bisimplicialCotensorLift {E B : SSet.{u}} (π : E ⟶ B)
    (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (pX : X ⟶ constBisimplicial B)
    (ψ : bisimplicialDiagonal X ⟶ E)
    (hψπ : ψ ≫ π = bisimplicialDiagonalProj X B pX) :
    X ⟶ leftFibrationCotensorBiSSet π where
  app q :=
    { app := fun p ↦ TypeCat.ofHom fun x ↦
        ⟨(SSet.yonedaEquiv.symm ((pX.app q).app p x),
          { app := fun Δ ↦ TypeCat.ofHom fun pair ↦
              ψ.app Δ (((X.map (SSet.stdSimplex.objEquiv pair.2).op).app Δ)
                ((X.obj q).map (SSet.stdSimplex.objEquiv pair.1).op x))
            naturality := fun {Δ₁ Δ₂} θ ↦ by
              apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
              change ψ.app Δ₂ _ = E.map θ (ψ.app Δ₁ _)
              have hnatψ := NatTrans.naturality_apply ψ θ
                (((X.map (SSet.stdSimplex.objEquiv β).op).app Δ₁)
                  ((X.obj q).map (SSet.stdSimplex.objEquiv α).op x))
              rw [← hnatψ]
              apply congrArg (ψ.app Δ₂)
              have hα : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj p.unop).map θ α)).op =
                  (SSet.stdSimplex.objEquiv α).op ≫ θ := rfl
              have hβ : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj q.unop).map θ β)).op =
                  (SSet.stdSimplex.objEquiv β).op ≫ θ := rfl
              change ((X.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj q.unop).map θ β)).op).app Δ₂)
                  ((X.obj q).map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj p.unop).map θ α)).op x) = _
              rw [hα, hβ, (X.obj q).map_comp, X.map_comp]
              simp only [NatTrans.comp_app, types_comp_apply]
              have hnatβ := NatTrans.naturality_apply
                (X.map (SSet.stdSimplex.objEquiv β).op) θ
                ((X.obj q).map (SSet.stdSimplex.objEquiv α).op x)
              rw [hnatβ]
              exact NatTrans.naturality_apply (X.map θ) θ _ }),
         by
          apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
          have hproj := ConcreteCategory.congr_hom (NatTrans.congr_app hψπ Δ)
            (((X.map (SSet.stdSimplex.objEquiv β).op).app Δ)
              ((X.obj q).map (SSet.stdSimplex.objEquiv α).op x))
          change π.app Δ (ψ.app Δ (((X.map (SSet.stdSimplex.objEquiv β).op).app Δ)
              ((X.obj q).map (SSet.stdSimplex.objEquiv α).op x))) =
            (bisimplicialDiagonalProj X B pX).app Δ _ at hproj
          change π.app Δ (ψ.app Δ (((X.map (SSet.stdSimplex.objEquiv β).op).app Δ)
              ((X.obj q).map (SSet.stdSimplex.objEquiv α).op x))) =
            (SSet.yonedaEquiv.symm ((pX.app q).app p x)).app Δ α
          rw [hproj]
          have hnatpX := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pX.naturality (SSet.stdSimplex.objEquiv β).op) Δ)
            ((X.obj q).map (SSet.stdSimplex.objEquiv α).op x)
          simp only [NatTrans.comp_app, types_comp_apply] at hnatpX
          change (pX.app Δ).app Δ _ = B.map (SSet.stdSimplex.objEquiv α).op ((pX.app q).app p x)
          rw [hnatpX]
          exact NatTrans.naturality_apply (pX.app q) (SSet.stdSimplex.objEquiv α).op x⟩
      naturality := fun {p₁ p₂} f ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; apply Prod.ext
        · apply SSet.yonedaEquiv.injective
          change SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((pX.app q).app p₂ ((X.obj q).map f x))) =
            SSet.yonedaEquiv (SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm ((pX.app q).app p₁ x))
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map f.unop) =
              (SSet.stdSimplex.obj p₁.unop).map f (SSet.stdSimplex.objEquiv.symm (𝟙 p₁.unop)) := by
            apply SSet.stdSimplex.ext; intro a; rfl
          rw [h0, NatTrans.naturality_apply (SSet.yonedaEquiv.symm ((pX.app q).app p₁ x)) f]
          erw [Equiv.apply_symm_apply SSet.yonedaEquiv]
          exact NatTrans.naturality_apply (pX.app q) f x
        · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
          apply congrArg (ψ.app Δ); apply congrArg ((X.map (SSet.stdSimplex.objEquiv β).op).app Δ)
          have hf : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map f.unop).app Δ α)).op =
              f ≫ (SSet.stdSimplex.objEquiv α).op := rfl
          change (X.obj q).map (SSet.stdSimplex.objEquiv α).op ((X.obj q).map f x) =
            (X.obj q).map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map f.unop).app Δ α)).op x
          rw [hf, (X.obj q).map_comp]; rfl }
  naturality {q₁ q₂} g := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; apply Prod.ext
    · have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (pX.naturality g) p) x
      simp only [NatTrans.comp_app, types_comp_apply] at hnat
      exact congrArg SSet.yonedaEquiv.symm hnat
    · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
      apply congrArg (ψ.app Δ)
      have hg : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map g.unop).app Δ β)).op =
          g ≫ (SSet.stdSimplex.objEquiv β).op := rfl
      change ((X.map (SSet.stdSimplex.objEquiv β).op).app Δ)
          ((X.obj q₂).map (SSet.stdSimplex.objEquiv α).op ((X.map g).app p x)) =
        ((X.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map g.unop).app Δ β)).op).app Δ)
          ((X.obj q₁).map (SSet.stdSimplex.objEquiv α).op x)
      rw [hg, X.map_comp]
      simp only [NatTrans.comp_app, types_comp_apply]
      rw [NatTrans.naturality_apply (X.map g) (SSet.stdSimplex.objEquiv α).op x]

lemma bisimplicialCotensorLift_comp_proj {E B : SSet.{u}} (π : E ⟶ B)
    (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (pX : X ⟶ constBisimplicial B)
    (ψ : bisimplicialDiagonal X ⟶ E)
    (hψπ : ψ ≫ π = bisimplicialDiagonalProj X B pX) :
    bisimplicialCotensorLift π X pX ψ hψπ ≫ leftFibrationCotensorProj π = pX := by
  apply NatTrans.ext; funext q; apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((pX.app q).app p x)) = (pX.app q).app p x
  exact Equiv.apply_symm_apply _ _

lemma bisimplicialCotensorLift_diagEval {E B : SSet.{u}} (π : E ⟶ B)
    (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (pX : X ⟶ constBisimplicial B)
    (ψ : bisimplicialDiagonal X ⟶ E)
    (hψπ : ψ ≫ π = bisimplicialDiagonalProj X B pX) :
    bisimplicialDiagonalMap (bisimplicialCotensorLift π X pX ψ hψπ) ≫
      leftFibrationCotensorDiagEval π = ψ := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
  change ψ.app Δ (((X.map (𝟙 Δ)).app Δ) ((X.obj Δ).map (𝟙 Δ) x)) = ψ.app Δ x
  rw [X.map_id, (X.obj Δ).map_id]; rfl

private lemma structuredArrow_obj_ext {K : ComplexCategory}
    {F : ComplexCategory ⥤ ComplexCategory} {A B : StructuredArrow K F}
    (hr : A.right = B.right) (hh : A.hom ≫ F.map (eqToHom hr) = B.hom) : A = B := by
  rcases A with ⟨⟨⟩, r₁, h₁⟩
  rcases B with ⟨⟨⟩, r₂, h₂⟩
  change r₁ = r₂ at hr
  subst hr
  simp only [eqToHom_refl, F.map_id, Category.comp_id] at hh
  subst hh
  rfl

/-- Row-fiber identification for `dgPathUnderSliceBisimp K` over any `p`-simplex `σ` of
`nerve ComplexCategory`: canonically isomorphic to the fiber of `dgPathSimpDiagonalProj K`
over `L := σ.obj 0`. -/
def dgPathRowFiberIso (K : ComplexCategory) (p : SimplexCategoryᵒᵖ)
    (σ : (CategoryTheory.nerve ComplexCategory).obj p) :
    bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ ≅
      simplexFiber (dgPathSimpDiagonalProj K)
        (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩)) where
  hom :=
    { app := fun q ↦ TypeCat.ofHom fun ⟨τ, hτ⟩ ↦
        ⟨{ nerveSimplex := (CategoryTheory.nerve ComplexCategory).map
              (SimplexCategory.const q.unop ⦋0⦌ 0).op
              (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩))
           pathArrow := (τ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
              (dgPathSimp.obj q).map (eqToHom (congrArg
                (fun (s : (CategoryTheory.nerve ComplexCategory).obj p) ↦
                  s.obj ⟨0, Nat.zero_lt_succ _⟩) hτ)) },
         rfl⟩
      naturality := fun {q₁ q₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨τ, hτ⟩
        apply Subtype.ext; refine DGPathDiagonalSimplex.ext rfl ?_
        change ((τ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
              (dgPathSimp.map θ).app (τ.obj ⟨0, Nat.zero_lt_succ _⟩).right) ≫
            (dgPathSimp.obj q₂).map (eqToHom _) =
          (((τ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
              (dgPathSimp.obj q₁).map (eqToHom _)) ≫
            (dgPathSimp.map θ).app (σ.obj ⟨0, Nat.zero_lt_succ _⟩)) ≫
            (dgPathSimp.obj q₂).map (𝟙 _)
        rw [(dgPathSimp.obj q₂).map_id, Category.comp_id, Category.assoc, Category.assoc]
        congr 1
        exact ((dgPathSimp.map θ).naturality (eqToHom _)).symm }
  inv :=
    { app := fun q ↦ TypeCat.ofHom fun ⟨x, hx⟩ ↦
        let L := σ.obj ⟨0, Nat.zero_lt_succ _⟩
        let hx0 : x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩ = L :=
          congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q) ↦
            s.obj ⟨0, Nat.zero_lt_succ _⟩) hx
        let f0 : K ⟶ (dgPathSimp.obj q).obj L :=
          x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom hx0)
        ⟨{ obj := fun a ↦ StructuredArrow.mk
              (f0 ≫ (dgPathSimp.obj q).map (σ.map (homOfLE (Fin.zero_le a))))
           map := fun {a b} hab ↦ StructuredArrow.homMk (σ.map hab) (by
              dsimp only [StructuredArrow.mk]
              have hσ : σ.map (homOfLE (Fin.zero_le a)) ≫ σ.map hab =
                  σ.map (homOfLE (Fin.zero_le b)) := by
                erw [← CategoryTheory.Functor.map_comp]; rfl
              dsimp only [f0]
              change ((x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom hx0)) ≫
                  (dgPathSimp.obj q).map (σ.map (homOfLE (Fin.zero_le a)))) ≫
                  (dgPathSimp.obj q).map (σ.map hab) =
                (x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom hx0)) ≫
                  (dgPathSimp.obj q).map (σ.map (homOfLE (Fin.zero_le b)))
              rw [Category.assoc]; congr 1
              exact ((dgPathSimp.obj q).map_comp _ _).symm.trans (congrArg (dgPathSimp.obj q).map hσ))
           map_id := fun a ↦ by apply StructuredArrow.hom_ext; exact σ.map_id a
           map_comp := fun f g ↦ by apply StructuredArrow.hom_ext; exact σ.map_comp f g },
         by
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
            rfl)⟩
      naturality := fun {q₁ q₂} θ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
        have hproj_eq : ∀ {τ₁ τ₂ : (bisimplicialRowFiber (dgPathUnderSliceBisimp K)
              (dgPathUnderSliceBisimpProj K) p σ).obj q₂}
            (hobj : ∀ c, τ₁.1.obj c = τ₂.1.obj c), τ₁ = τ₂ := by
          rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ hobj
          apply Subtype.ext
          refine CategoryTheory.Functor.ext hobj (fun a b hab ↦ ?_)
          apply StructuredArrow.hom_ext
          rw [StructuredArrow.comp_right, StructuredArrow.comp_right]
          have hr : ∀ {A B : StructuredArrow K (dgPathSimp.obj q₂)} (h : A = B),
              (eqToHom h).right = eqToHom (congrArg StructuredArrow.right h) := by
            rintro A _ rfl; rfl
          rw [hr, hr]
          have h12 : τ₁ ⋙ StructuredArrow.proj K (dgPathSimp.obj q₂) =
              τ₂ ⋙ StructuredArrow.proj K (dgPathSimp.obj q₂) := hτ₁.trans hτ₂.symm
          have h : ∀ {s₁ s₂ : (CategoryTheory.nerve ComplexCategory).obj p} (hs : s₁ = s₂),
              s₁.map hab = eqToHom (congrArg (fun s ↦ s.obj a) hs) ≫ s₂.map hab ≫
                eqToHom (congrArg (fun s ↦ s.obj b) hs).symm := by
            rintro s _ rfl
            exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (eqToHom_refl _ _).symm)).trans <|
              congrArg (eqToHom rfl ≫ ·)
                ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ _).symm))
          exact h h12
        refine hproj_eq (fun a ↦ ?_)
        refine structuredArrow_obj_ext rfl ?_
        have hx' : x.nerveSimplex = (CategoryTheory.nerve ComplexCategory).map
            (SimplexCategory.const q₁.unop ⦋0⦌ 0).op
            (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩)) := hx
        have hnat1 := (dgPathSimp.map θ).naturality
          (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q₁) ↦
            s.obj ⟨0, Nat.zero_lt_succ _⟩) hx') ≫ σ.map (homOfLE (Fin.zero_le a)))
        have hmap_x : x.nerveSimplex.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))) ≫
            eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q₂) ↦
              s.obj ⟨0, Nat.zero_lt_succ _⟩)
              (show ((CategoryTheory.nerve ComplexCategory).map θ x.nerveSimplex) =
                  (CategoryTheory.nerve ComplexCategory).map (SimplexCategory.const q₂.unop ⦋0⦌ 0).op
                    (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩)) from by
                rw [hx']; rfl)) =
            eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q₁) ↦
              s.obj ⟨0, Nat.zero_lt_succ _⟩) hx') := by
          generalize x.nerveSimplex = s at hx' ⊢
          subst hx'
          change (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩)).map (𝟙 (0 : Fin 1)) ≫
              eqToHom _ = eqToHom _
          rw [CategoryTheory.Functor.map_id]; simp
        have hgoal :
            (x.pathArrow ≫ (dgPathSimp.obj q₁).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q₁) ↦
                s.obj ⟨0, Nat.zero_lt_succ _⟩) hx')) ≫
              (dgPathSimp.obj q₁).map (σ.map (homOfLE (Fin.zero_le a)))) ≫
              (dgPathSimp.map θ).app (σ.obj a) =
            (((x.pathArrow ≫ (dgPathSimp.map θ).app (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩)) ≫
              (dgPathSimp.obj q₂).map (x.nerveSimplex.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))) ≫
              (dgPathSimp.obj q₂).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q₂) ↦
                s.obj ⟨0, Nat.zero_lt_succ _⟩)
                (show ((CategoryTheory.nerve ComplexCategory).map θ x.nerveSimplex) =
                    (CategoryTheory.nerve ComplexCategory).map (SimplexCategory.const q₂.unop ⦋0⦌ 0).op
                      (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩)) from by
                  rw [hx']; rfl)))) ≫
              (dgPathSimp.obj q₂).map (σ.map (homOfLE (Fin.zero_le a))) := by
          simp only [Category.assoc]
          have hmap1 :
              (dgPathSimp.obj q₁).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q₁) ↦
                  s.obj ⟨0, Nat.zero_lt_succ _⟩) hx')) ≫
                (dgPathSimp.obj q₁).map (σ.map (homOfLE (Fin.zero_le a))) =
              (dgPathSimp.obj q₁).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q₁) ↦
                  s.obj ⟨0, Nat.zero_lt_succ _⟩) hx') ≫ σ.map (homOfLE (Fin.zero_le a))) :=
            ((dgPathSimp.obj q₁).map_comp _ _).symm
          rw [← Category.assoc ((dgPathSimp.obj q₁).map _), hmap1, hnat1]
          congr 2
          exact ((dgPathSimp.obj q₂).map_comp _ _).trans <|
            (congrArg (· ≫ _) ((congrArg (dgPathSimp.obj q₂).map hmap_x.symm).trans
              ((dgPathSimp.obj q₂).map_comp _ _))).trans (Category.assoc _ _ _)
        have htriv : ∀ {A B : ComplexCategory} (f : A ⟶ (dgPathSimp.obj q₂).obj B),
            f ≫ (dgPathSimp.obj q₂).map (eqToHom rfl) = f := fun f ↦ by
          rw [eqToHom_refl, (dgPathSimp.obj q₂).map_id, Category.comp_id]
        exact (htriv _).trans hgoal.symm }
  hom_inv_id := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨τ, hτ⟩
    apply Subtype.ext
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b hab ↦ ?_)
    · refine structuredArrow_obj_ext
        (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj p) ↦ s.obj a) hτ).symm ?_
      have hτa : (τ.obj a).hom =
          (τ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
            (dgPathSimp.obj q).map (τ.map (homOfLE (Fin.zero_le a))).right :=
        (StructuredArrow.w (τ.map (homOfLE (Fin.zero_le a)))).symm
      have hτ' : (τ ⋙ StructuredArrow.proj K (dgPathSimp.obj q)) = σ := hτ
      have hgoal :
          (((τ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
              (dgPathSimp.obj q).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj p) ↦
                s.obj ⟨0, Nat.zero_lt_succ _⟩) hτ'))) ≫
            (dgPathSimp.obj q).map (eqToHom rfl)) ≫
            (dgPathSimp.obj q).map (σ.map (homOfLE (Fin.zero_le a))) =
          (τ.obj a).hom ≫
            (dgPathSimp.obj q).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj p) ↦
              s.obj a) hτ')) := by
        rw [hτa, Category.assoc, Category.assoc, Category.assoc]
        congr 1
        rw [eqToHom_refl, (dgPathSimp.obj q).map_id, Category.id_comp]
        have h : ∀ {s₁ s₂ : (CategoryTheory.nerve ComplexCategory).obj p} (hs : s₁ = s₂),
            eqToHom (congrArg (fun s ↦ s.obj ⟨0, Nat.zero_lt_succ _⟩) hs) ≫
              s₂.map (homOfLE (Fin.zero_le a)) =
            s₁.map (homOfLE (Fin.zero_le a)) ≫
              eqToHom (congrArg (fun s ↦ s.obj a) hs) := by
          rintro s _ rfl
          exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans <|
            (Category.id_comp _).trans <|
              (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ _).symm)
        exact ((dgPathSimp.obj q).map_comp _ _).symm.trans <|
          (congrArg (dgPathSimp.obj q).map (h hτ')).trans ((dgPathSimp.obj q).map_comp _ _)
      exact (congrArg (· ≫ (dgPathSimp.obj q).map (eqToHom (congrArg (fun s ↦ s.obj a) hτ).symm))
        hgoal).trans (by
          exact (Category.assoc _ _ _).trans <|
            (congrArg ((τ.obj a).hom ≫ ·)
              (((dgPathSimp.obj q).map_comp _ _).symm.trans <|
                (congrArg (dgPathSimp.obj q).map (eqToHom_trans _ _)).trans <|
                  (congrArg (dgPathSimp.obj q).map (eqToHom_refl _ _)).trans
                    ((dgPathSimp.obj q).map_id _))).trans
              (Category.comp_id _))
    · apply StructuredArrow.hom_ext
      have hright_conj : ∀ {X₁ X₂ Y₁ Y₂ : StructuredArrow K (dgPathSimp.obj q)}
          (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : X₂ ⟶ Y₁),
          (eqToHom hX ≫ f ≫ eqToHom hY).right =
            eqToHom (congrArg Comma.right hX) ≫ f.right ≫ eqToHom (congrArg Comma.right hY) := by
        rintro X _ Y _ rfl rfl f; simp
      have h : ∀ {s₁ s₂ : (CategoryTheory.nerve ComplexCategory).obj p} (hs : s₁ = s₂),
          eqToHom (congrArg (fun s ↦ s.obj a) hs).symm ≫ s₁.map hab ≫
            eqToHom (congrArg (fun s ↦ s.obj b) hs) = s₂.map hab := by
        rintro s _ rfl; simp
      refine Eq.trans ?_ (hright_conj _ _ (τ.map hab)).symm
      exact (h hτ).symm
  inv_hom_id := by
    apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
    apply Subtype.ext
    have hnerve : (CategoryTheory.nerve ComplexCategory).map
        (SimplexCategory.const q.unop ⦋0⦌ 0).op
        (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩)) = x.nerveSimplex :=
      hx.symm
    refine DGPathDiagonalSimplex.ext hnerve ?_
    have hx' : x.nerveSimplex = (CategoryTheory.nerve ComplexCategory).map
        (SimplexCategory.const q.unop ⦋0⦌ 0).op
        (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩)) := hx
    have hgoal :
        ((x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q) ↦
            s.obj ⟨0, Nat.zero_lt_succ _⟩) hx'))) ≫
          (dgPathSimp.obj q).map (σ.map (homOfLE (Fin.zero_le (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.unop.len + 1)))))) ≫
          (dgPathSimp.obj q).map (eqToHom rfl) =
        x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q) ↦
          s.obj ⟨0, Nat.zero_lt_succ _⟩) hnerve).symm) := by
      have hid : (homOfLE (Fin.zero_le (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.unop.len + 1)))) = 𝟙 _ :=
        Subsingleton.elim _ _
      have h1 : (dgPathSimp.obj q).map (σ.map (homOfLE (Fin.zero_le (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.unop.len + 1))))) =
          𝟙 _ :=
        (congrArg (fun f ↦ (dgPathSimp.obj q).map (σ.map f)) hid).trans
          ((congrArg (dgPathSimp.obj q).map (σ.map_id _)).trans ((dgPathSimp.obj q).map_id _))
      have hstep :
          ((x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q) ↦
              s.obj ⟨0, Nat.zero_lt_succ _⟩) hx'))) ≫
            (dgPathSimp.obj q).map (σ.map (homOfLE (Fin.zero_le (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.unop.len + 1)))))) ≫
            (dgPathSimp.obj q).map (eqToHom rfl) =
          ((x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj q) ↦
              s.obj ⟨0, Nat.zero_lt_succ _⟩) hx'))) ≫ 𝟙 _) ≫ 𝟙 _ :=
        congrArg₂ (· ≫ ·) (congrArg (_ ≫ ·) h1)
          ((congrArg (dgPathSimp.obj q).map (eqToHom_refl _ _)).trans ((dgPathSimp.obj q).map_id _))
      exact hstep.trans (by rw [Category.comp_id, Category.comp_id])
    exact (congrArg (· ≫ eqToHom (congrArg (fun s ↦ (dgPathSimp.obj q).obj (s.obj ⟨0, Nat.zero_lt_succ _⟩))
        hnerve)) hgoal).trans (by
          change (x.pathArrow ≫ (dgPathSimp.obj q).map (eqToHom _)) ≫ eqToHom _ = x.pathArrow
          rw [Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- The bisimplicial comparison `dgPathUnderSliceBisimp K ⟶ leftFibrationCotensorBiSSet (dgPathUnderSlicePullbackProj K)`. -/
def dgPathUnderSliceBisimpToCotensor (K : ComplexCategory) :
    dgPathUnderSliceBisimp K ⟶ leftFibrationCotensorBiSSet (dgPathUnderSlicePullbackProj K) :=
  bisimplicialCotensorLift (dgPathUnderSlicePullbackProj K)
    (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K)
    ((dgPathSimpDiagonalIsoBisimp K).hom ≫ dgPathSimpDiagonalToPullback K)
    (by
      rw [Category.assoc, dgPathSimpDiagonalToPullback_comp_proj]
      ext Δ σ; rfl)

lemma dgPathUnderSliceBisimpToCotensor_comp_proj (K : ComplexCategory) :
    dgPathUnderSliceBisimpToCotensor K ≫
      leftFibrationCotensorProj (dgPathUnderSlicePullbackProj K) =
    dgPathUnderSliceBisimpProj K :=
  bisimplicialCotensorLift_comp_proj _ _ _ _ _

/-- Row-fiber `evalZero` compatibility for `dgPathUnderSliceBisimpToCotensor K`. -/
lemma dgPathUnderSliceBisimpToCotensor_evalZero (K : ComplexCategory)
    (p : SimplexCategoryᵒᵖ) (σ : (CategoryTheory.nerve ComplexCategory).obj p) :
    have hv : vertexZeroOfSimplex σ =
        CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩) := by
      exact CategoryTheory.Functor.ext (fun i ↦ by
        have hi : i = 0 := Fin.eq_zero i; subst hi; rfl) (fun a b f ↦ by
        have ha : a = 0 := Fin.eq_zero a; have hb : b = 0 := Fin.eq_zero b
        subst ha; subst hb
        have hf : f = 𝟙 0 := Subsingleton.elim _ _
        subst hf; erw [CategoryTheory.Functor.map_id]; rfl)
    bisimplicialRowFiberMap (dgPathUnderSliceBisimpToCotensor K)
        (dgPathUnderSliceBisimpToCotensor_comp_proj K) p σ ≫
      leftFibrationCotensorRowFiberEvalZero (dgPathUnderSlicePullbackProj K) p σ ≫
      eqToHom (by rw [hv]) =
    (dgPathRowFiberIso K p σ).hom ≫
      dgPathSimpDiagonalToPullbackFiber K (σ.obj ⟨0, Nat.zero_lt_succ _⟩) := by
  intro hv
  apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; rintro ⟨τ, hτ⟩
  apply Subtype.ext
  have harg : (dgPathSimpDiagonalIsoBisimp K).hom.app q
        (((dgPathUnderSliceBisimp K).obj q).map (SimplexCategory.const q.unop p.unop 0).op τ) =
      ((dgPathRowFiberIso K p σ).hom.app q ⟨τ, hτ⟩).1 := by
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b hab ↦ ?_)
      · exact congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj p) ↦
          s.obj ⟨0, Nat.zero_lt_succ _⟩) hτ
      · have hconst : ∀ {s₁ s₂ : (CategoryTheory.nerve ComplexCategory).obj p} (hs : s₁ = s₂),
            eqToHom (congrArg (fun s ↦ s.obj ⟨0, Nat.zero_lt_succ _⟩) hs) ≫
              𝟙 (s₂.obj ⟨0, Nat.zero_lt_succ _⟩) ≫
              eqToHom (congrArg (fun s ↦ s.obj ⟨0, Nat.zero_lt_succ _⟩) hs).symm =
            s₁.map (𝟙 ⟨0, Nat.zero_lt_succ _⟩) := by
          rintro s _ rfl; erw [CategoryTheory.Functor.map_id]; simp only [eqToHom_refl, Category.id_comp]
        have hid : ((SimplexCategory.const q.unop p.unop 0).toOrderHom.monotone (leOfHom hab) |> homOfLE) =
            𝟙 (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.unop.len + 1)) := Subsingleton.elim _ _
        change (τ.map ((SimplexCategory.const q.unop p.unop 0).toOrderHom.monotone (leOfHom hab) |> homOfLE)).right =
          eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj p) ↦
            s.obj ⟨0, Nat.zero_lt_succ _⟩) hτ) ≫
            𝟙 (σ.obj ⟨0, Nat.zero_lt_succ _⟩) ≫
            eqToHom (congrArg (fun (s : (CategoryTheory.nerve ComplexCategory).obj p) ↦
              s.obj ⟨0, Nat.zero_lt_succ _⟩) hτ).symm
        rw [hid]
        exact (hconst hτ).symm
    · dsimp only [dgPathSimpDiagonalIsoBisimp, dgPathRowFiberIso, dgPathUnderSliceBisimp]
      exact congrArg ((τ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫ ·)
        (eqToHom_map (dgPathSimp.obj q) _).symm
  change ((eqToHom (by rw [hv]) :
      simplexFiber (dgPathUnderSlicePullbackProj K) (vertexZeroOfSimplex σ) ⟶
      simplexFiber (dgPathUnderSlicePullbackProj K)
        (CategoryTheory.nerveEquiv.symm (σ.obj ⟨0, Nat.zero_lt_succ _⟩))).app q _).1 =
    (dgPathSimpDiagonalToPullback K).app q ((dgPathRowFiberIso K p σ).hom.app q ⟨τ, hτ⟩).1
  have hcast_val : ∀ {b₁ b₂ : (CategoryTheory.nerve ComplexCategory) _⦋0⦌} (hb : b₁ = b₂)
      (e : (simplexFiber (dgPathUnderSlicePullbackProj K) b₁).obj q),
      ((eqToHom (by rw [hb]) :
        simplexFiber (dgPathUnderSlicePullbackProj K) b₁ ⟶
        simplexFiber (dgPathUnderSlicePullbackProj K) b₂).app q e).1 = e.1 := by
    rintro b _ rfl e; rfl
  rw [hcast_val hv]
  change (dgPathSimpDiagonalToPullback K).app q
      ((dgPathSimpDiagonalIsoBisimp K).hom.app q
        (((dgPathUnderSliceBisimp K).map (𝟙 q)).app q
          (((dgPathUnderSliceBisimp K).obj q).map (SimplexCategory.const q.unop p.unop 0).op τ))) = _
  rw [(dgPathUnderSliceBisimp K).map_id]
  exact congrArg ((dgPathSimpDiagonalToPullback K).app q) harg

/-- **Unconditional `W`-Localization Equivalence of `dgPathSimpDiagonalToPullback K`**:
for every bounded complex `K` and quasicategory `Q : SSet.QCat.{1}`, precomposition along
`dgPathSimpDiagonalToPullback K` on `W_K`-inverting functor quasicategories is a bicategorical
equivalence. -/
theorem dgPathSimpDiagonalToPullback_isWLocalizationEquivalence
    (K : ComplexCategory) (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := dgPathSimpDiagonalMarking K)
        (WY := dgPathUnderSlicePullbackMarking K)
        (dgPathSimpDiagonalToPullback K)
        (dgPathSimpDiagonalToPullback_preservesMarking K) Q) := by
  have : LeftFibration (dgPathUnderSlicePullbackProj K) :=
    dgPathUnderSlicePullbackProj_leftFibration K
  let B : SSet.QCat.{1} := ⟨CategoryTheory.nerve ComplexCategory, inferInstance⟩
  let ψ : bisimplicialDiagonal (dgPathUnderSliceBisimp K) ⟶ dgPathUnderSlicePullback K :=
    (dgPathSimpDiagonalIsoBisimp K).hom ≫ dgPathSimpDiagonalToPullback K
  have hψ : ψ = bisimplicialDiagonalMap (dgPathUnderSliceBisimpToCotensor K) ≫
      leftFibrationCotensorDiagEval (dgPathUnderSlicePullbackProj K) :=
    (bisimplicialCotensorLift_diagEval _ _ _ _ _).symm
  have hXfib : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      SSet.Quasicategory
        (bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ) := by
    intro p σ
    let L := σ.obj ⟨0, Nat.zero_lt_succ _⟩
    have : SSet.Quasicategory
        (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op :=
      (opQCat ⟨directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
        directDGULiftObject (dgInvObj L), inferInstance⟩).property
    have : SSet.Quasicategory (SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L)) :=
      quasicategory_of_iso (dgPathSimpHomToULiftEnrichedOpIso K L)
    exact quasicategory_of_iso
      ((dgPathRowFiberIso K p σ) ≪≫
        simplexFiberToPullbackIso (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L) ≪≫
        dgPathSimpDiagonalFiberIso K L)
  have hRowFiber : ∀ (p : SimplexCategoryᵒᵖ) (σ : B.obj.obj p),
      have : SSet.Quasicategory
          (bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ) :=
        hXfib p σ
      have : SSet.Quasicategory
          (bisimplicialRowFiber
            (leftFibrationCotensorBiSSet (dgPathUnderSlicePullbackProj K))
            (leftFibrationCotensorProj (dgPathUnderSlicePullbackProj K)) p σ) :=
        leftFibrationCotensorRowFiber_quasicategory (dgPathUnderSlicePullbackProj K) p σ
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (bisimplicialRowFiberMap (dgPathUnderSliceBisimpToCotensor K)
          (dgPathUnderSliceBisimpToCotensor_comp_proj K) p σ) :
          (⟨bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ,
            inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨bisimplicialRowFiber
              (leftFibrationCotensorBiSSet (dgPathUnderSlicePullbackProj K))
              (leftFibrationCotensorProj (dgPathUnderSlicePullbackProj K)) p σ,
              inferInstance⟩) := by
    intro p σ
    let L := σ.obj ⟨0, Nat.zero_lt_succ _⟩
    have : SSet.Quasicategory
        (bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ) :=
      hXfib p σ
    have : SSet.Quasicategory
        (bisimplicialRowFiber
          (leftFibrationCotensorBiSSet (dgPathUnderSlicePullbackProj K))
          (leftFibrationCotensorProj (dgPathUnderSlicePullbackProj K)) p σ) :=
      leftFibrationCotensorRowFiber_quasicategory (dgPathUnderSlicePullbackProj K) p σ
    have : SSet.Quasicategory
        (simplexFiber (dgPathUnderSlicePullbackProj K) (vertexZeroOfSimplex σ)) :=
      simplexFiber_quasicategory (dgPathUnderSlicePullbackProj K) (vertexZeroOfSimplex σ)
    have : SSet.Quasicategory
        (simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L)) :=
      simplexFiber_quasicategory (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L)
    have : SSet.Quasicategory
        (directDGULiftObject (dgInvObj K) ⟶[SSet.{1}] directDGULiftObject (dgInvObj L)).op :=
      (opQCat ⟨directDGULiftObject (dgInvObj K) ⟶[SSet.{1}]
        directDGULiftObject (dgInvObj L), inferInstance⟩).property
    have : SSet.Quasicategory (SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L)) :=
      quasicategory_of_iso (dgPathSimpHomToULiftEnrichedOpIso K L)
    have : SSet.Quasicategory
        (simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L)) :=
      quasicategory_of_iso
        (simplexFiberToPullbackIso (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L) ≪≫
          dgPathSimpDiagonalFiberIso K L)
    have hv : vertexZeroOfSimplex σ = CategoryTheory.nerveEquiv.symm L :=
      CategoryTheory.Functor.ext (fun i ↦ by
        have hi : i = 0 := Fin.eq_zero i; subst hi; rfl) (fun a b f ↦ by
        have ha : a = 0 := Fin.eq_zero a; have hb : b = 0 := Fin.eq_zero b
        subst ha; subst hb
        have hf : f = 𝟙 0 := Subsingleton.elim _ _
        subst hf; erw [CategoryTheory.Functor.map_id]; rfl)
    have hfib_eq : simplexFiber (dgPathUnderSlicePullbackProj K) (vertexZeroOfSimplex σ) =
        simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L) :=
      congrArg (simplexFiber (dgPathUnderSlicePullbackProj K)) hv
    let eV : (⟨simplexFiber (dgPathUnderSlicePullbackProj K) (vertexZeroOfSimplex σ),
          inferInstance⟩ : SSet.QCat.{1}) ≅
        ⟨simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L),
          inferInstance⟩ :=
      { hom := ObjectProperty.homMk (eqToHom hfib_eq)
        inv := ObjectProperty.homMk (eqToHom hfib_eq.symm)
        hom_inv_id := by apply ObjectProperty.hom_ext; simp
        inv_hom_id := by apply ObjectProperty.hom_ext; simp }
    let eR : (⟨bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ,
          inferInstance⟩ : SSet.QCat.{1}) ≅
        ⟨simplexFiber (dgPathSimpDiagonalProj K) (CategoryTheory.nerveEquiv.symm L),
          inferInstance⟩ :=
      { hom := ObjectProperty.homMk (dgPathRowFiberIso K p σ).hom
        inv := ObjectProperty.homMk (dgPathRowFiberIso K p σ).inv
        hom_inv_id := by apply ObjectProperty.hom_ext; exact (dgPathRowFiberIso K p σ).hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext; exact (dgPathRowFiberIso K p σ).inv_hom_id }
    let g_ev : (⟨bisimplicialRowFiber
          (leftFibrationCotensorBiSSet (dgPathUnderSlicePullbackProj K))
          (leftFibrationCotensorProj (dgPathUnderSlicePullbackProj K)) p σ,
          inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨simplexFiber (dgPathUnderSlicePullbackProj K) (CategoryTheory.nerveEquiv.symm L),
          inferInstance⟩ :=
      ObjectProperty.homMk (leftFibrationCotensorRowFiberEvalZero (dgPathUnderSlicePullbackProj K) p σ) ≫
        eV.hom
    have hg : IsBicategoricalEquivalence g_ev :=
      (leftFibrationCotensorRowFiberEvalZero_isBicategoricalEquivalence
        (dgPathUnderSlicePullbackProj K) p σ).comp (isBicategoricalEquivalence_of_strictIso eV)
    have hfg : IsBicategoricalEquivalence
        ((ObjectProperty.homMk (bisimplicialRowFiberMap (dgPathUnderSliceBisimpToCotensor K)
          (dgPathUnderSliceBisimpToCotensor_comp_proj K) p σ) :
          (⟨bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ,
            inferInstance⟩ : SSet.QCat.{1}) ⟶ _) ≫ g_ev) := by
      have hcomm : (ObjectProperty.homMk (bisimplicialRowFiberMap (dgPathUnderSliceBisimpToCotensor K)
            (dgPathUnderSliceBisimpToCotensor_comp_proj K) p σ) :
            (⟨bisimplicialRowFiber (dgPathUnderSliceBisimp K) (dgPathUnderSliceBisimpProj K) p σ,
              inferInstance⟩ : SSet.QCat.{1}) ⟶ _) ≫ g_ev =
          eR.hom ≫ ObjectProperty.homMk (dgPathSimpDiagonalToPullbackFiber K L) := by
        apply ObjectProperty.hom_ext
        exact dgPathUnderSliceBisimpToCotensor_evalZero K p σ
      rw [hcomm]
      exact (isBicategoricalEquivalence_of_strictIso eR).comp
        (dgPathSimpDiagonalToPullbackFiber_isBicategoricalEquivalence K L)
    exact IsBicategoricalEquivalence.of_comp_right hg hfg
  have hψ_eq := isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise_evalZero
    (B := B) chainHomotopyEquivalenceEdgeMarking (dgPathUnderSlicePullbackProj K)
    (dgPathUnderSliceBisimpProj K) (dgPathUnderSliceBisimpToCotensor K)
    (dgPathUnderSliceBisimpToCotensor_comp_proj K) ψ hψ hXfib hRowFiber Q
  have hiso_m : ∀ e : (bisimplicialDiagonal (dgPathUnderSliceBisimp K)) _⦋1⦌,
      (bisimplicialDiagonalMarking (dgPathUnderSliceBisimp K) B.obj
        chainHomotopyEquivalenceEdgeMarking (dgPathUnderSliceBisimpProj K)).marked e →
      (dgPathSimpDiagonalMarking K).marked ((dgPathSimpDiagonalIsoBisimp K).hom.app (op ⦋1⦌) e) :=
    fun _ he ↦ he
  have hiso_inv_m : ∀ e : (dgPathSimpDiagonal K) _⦋1⦌,
      (dgPathSimpDiagonalMarking K).marked e →
      (bisimplicialDiagonalMarking (dgPathUnderSliceBisimp K) B.obj
        chainHomotopyEquivalenceEdgeMarking (dgPathUnderSliceBisimpProj K)).marked
        ((dgPathSimpDiagonalIsoBisimp K).inv.app (op ⦋1⦌) e) := by
    intro e he
    have hproj : (bisimplicialDiagonalProj (dgPathUnderSliceBisimp K) B.obj
        (dgPathUnderSliceBisimpProj K)).app (op ⦋1⦌)
        ((dgPathSimpDiagonalIsoBisimp K).inv.app (op ⦋1⦌) e) =
        (dgPathSimpDiagonalProj K).app (op ⦋1⦌) e := rfl
    change chainHomotopyEquivalenceEdgeMarking.marked _
    rw [hproj]; exact he
  have hcongr : ∀ {X Y : SSet.{1}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
      {f g : X ⟶ Y} (hfg : f = g) (hf) (hg),
      relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) f hf Q =
        relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) g hg Q := by
    rintro _ _ _ _ _ _ rfl _ _; rfl
  let eIso : relativeInternalHomQCat (dgPathSimpDiagonalMarking K) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) ≅
      relativeInternalHomQCat
        (bisimplicialDiagonalMarking (dgPathUnderSliceBisimp K) B.obj
          chainHomotopyEquivalenceEdgeMarking (dgPathUnderSliceBisimpProj K)) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) :=
    { hom := relativeInternalHomPrecompQCatOfMarking (dgPathSimpDiagonalIsoBisimp K).hom hiso_m Q
      inv := relativeInternalHomPrecompQCatOfMarking (dgPathSimpDiagonalIsoBisimp K).inv hiso_inv_m Q
      hom_inv_id := by
        erw [relativeInternalHomPrecompQCatOfMarking_comp]
        exact (hcongr (dgPathSimpDiagonalIsoBisimp K).inv_hom_id _ _).trans
          (relativeInternalHomPrecompQCatOfMarking_id (dgPathSimpDiagonalMarking K) Q)
      inv_hom_id := by
        erw [relativeInternalHomPrecompQCatOfMarking_comp]
        exact (hcongr (dgPathSimpDiagonalIsoBisimp K).hom_inv_id _ _).trans
          (relativeInternalHomPrecompQCatOfMarking_id
            (bisimplicialDiagonalMarking (dgPathUnderSliceBisimp K) B.obj
              chainHomotopyEquivalenceEdgeMarking (dgPathUnderSliceBisimpProj K)) Q) }
  have hfac : relativeInternalHomPrecompQCatOfMarking
        (WX := dgPathSimpDiagonalMarking K) (WY := dgPathUnderSlicePullbackMarking K)
        (dgPathSimpDiagonalToPullback K) (dgPathSimpDiagonalToPullback_preservesMarking K) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking (dgPathUnderSliceBisimp K) B.obj
          chainHomotopyEquivalenceEdgeMarking (dgPathUnderSliceBisimpProj K))
        (WY := dgPathUnderSlicePullbackMarking K) ψ
        (fun e he ↦ dgPathSimpDiagonalToPullback_preservesMarking K _ (hiso_m e he)) Q ≫ eIso.inv := by
    refine (CategoryTheory.Iso.eq_comp_inv eIso).mpr ?_
    exact relativeInternalHomPrecompQCatOfMarking_comp
      (dgPathSimpDiagonalIsoBisimp K).hom hiso_m
      (dgPathSimpDiagonalToPullback K) (dgPathSimpDiagonalToPullback_preservesMarking K) Q
  rw [hfac]
  exact hψ_eq.comp (isBicategoricalEquivalence_of_strictIso eIso.symm)

/-- **Unconditional `dgPathUnderSliceComparisonPrecomp` Equivalence**:
for every bounded complex `K : ComplexCategory` and quasicategory `Q : SSet.QCat.{1}`,
`dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence. -/
theorem dgPathUnderSliceComparisonPrecomp_isBicategoricalEquivalence
    (K : ComplexCategory) (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q) :=
  dgPathUnderSliceComparison_isWLocalizationEquivalence_of_fiberwiseComparison K Q
    (dgPathSimpDiagonalToPullback K)
    (dgPathSimpDiagonalToPullback_preservesMarking K)
    (dgPathUnderSliceComparison_eq_comp_dgPathSimpDiagonalToPullback K)
    (dgPathSimpDiagonalToPullback_isWLocalizationEquivalence K Q)

/-- **Unconditional Obligation A Closure (`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`)**:
the base-change map from the ordinary localization of bounded metrizable complexes to the direct
DG homotopy-coherent nerve is a bicategorical equivalence. -/
theorem metrizableOrdinaryToDirectDGBaseChangeIsEquivalence :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_dgPathUnderSliceComparison
    dgPathUnderSliceComparisonPrecomp_isBicategoricalEquivalence

/-- **Unconditional Obligation A Closure (`MetrizableDirectDGMappingLocalizationProperty`)**:
the direct DG homotopy-coherent nerve satisfies the universal mapping-localization property. -/
theorem metrizableDirectDGMappingLocalizationProperty :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_dgPathUnderSliceComparison
    dgPathUnderSliceComparisonPrecomp_isBicategoricalEquivalence

end ObligationAClosureSection

end LeanLCAExactChallenge.Infinity
