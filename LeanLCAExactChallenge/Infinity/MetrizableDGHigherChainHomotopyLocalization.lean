/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGChainHomotopyLocalization
import LeanLCAExactChallenge.Infinity.InternalHomPointwiseEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Higher-dimensional simplicial path object for bounded metrizable complexes

This module upgrades the `1`-dimensional cylinder `dgCylinder` from
`MetrizableDGChainHomotopyLocalization` to the full simplicial path object
`dgPathSimp : SimplexCategoryᵒᵖ ⥤ ComplexCategory ⥤ ComplexCategory` via Dold--Kan `Γ₀`
applied to the disc-resolved chain complex `dgPathChainComplex`:

1. `dgDiscShift L k` (`k : ℕ`, `k ≥ 1`) is the bounded contractible disc complex with
   `(dgDiscShift L k).X p = L.X (p - k) ⊞ L.X (p + 1 - k)` and differential `biprod.snd ≫ biprod.inl`.
   It satisfies `Hom_{ComplexCategory}(K, dgDiscShift L k) ≃+ Cochain K L (-k)` naturally in `K, L`
   and is chain-homotopy contractible (`Homotopy (𝟙 _) 0`).
2. `dgPathChainComplex : ComplexCategory ⥤ ChainComplex ComplexCategory ℕ` places `L` in degree `0`
   and `dgDiscShift L k` in degree `k ≥ 1`, with differentials representing `CochainComplex.HomComplex.δ`.
   Applying `Hom_{ComplexCategory}(K, -)` recovers `dgMappingDirectZModuleChainComplex K L` up to
   canonical isomorphism of chain complexes in `ModuleCat.{0} ℤ`.
3. `dgPathSimp : SimplexCategoryᵒᵖ ⥤ ComplexCategory ⥤ ComplexCategory` is obtained by applying
   `AlgebraicTopology.DoldKan.Γ₀` to `dgPathChainComplex`. Every augmentation
   `dgPathSimpAug n L : L ⟶ (dgPathSimp.obj (op ⦋n⦌)).obj L` is a chain homotopy equivalence in
   `ComplexCategory`, and the simplicial hom set `n ↦ Hom_{ComplexCategory}(K, (dgPathSimp.obj (op ⦋n⦌)).obj L)`
   is naturally isomorphic to `dgMappingDirectZModuleSSet K L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

open CategoryTheory CategoryTheory.Limits
open Opposite Simplicial

/-! ## Section 1: Contractible shifted disc complexes `dgDiscShift` -/

private lemma isZero_biprod_of {A B : MetrizableLCA.{0}} (hA : IsZero A) (hB : IsZero B) :
    IsZero (A ⊞ B) := by
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · simp only [Category.id_comp, Limits.zero_comp]; exact hA.eq_of_tgt _ 0
  · simp only [Category.id_comp, Limits.zero_comp]; exact hB.eq_of_tgt _ 0

private lemma eqToHom_comp_d {L : CochainComplex MetrizableLCA.{0} ℤ}
    {a b c : ℤ} (h : a = b) :
    eqToHom (congrArg L.X h) ≫ L.d b c = L.d a c := by
  subst h; simp

private lemma d_comp_eqToHom {L : CochainComplex MetrizableLCA.{0} ℤ}
    {a b c : ℤ} (h : b = c) :
    L.d a b ≫ eqToHom (congrArg L.X h) = L.d a c := by
  subst h; simp

@[reassoc]
private lemma f_comp_eqToHom {L₁ L₂ : CochainComplex MetrizableLCA.{0} ℤ}
    (g : L₁ ⟶ L₂) {a b : ℤ} (h : a = b) :
    g.f a ≫ eqToHom (congrArg L₂.X h) = eqToHom (congrArg L₁.X h) ≫ g.f b := by
  subst h; simp

/-- Underlying cochain complex of the shifted disc complex `Disc(L⟦-k⟧)` for `k : ℕ`.
In degree `p : ℤ`, it is `L.X (p - k) ⊞ L.X (p + 1 - k)` with differential
`d p (p + 1) = biprod.snd ≫ biprod.inl`. -/
def dgDiscShiftCochain (L : CochainComplex MetrizableLCA.{0} ℤ) (k : ℕ) :
    CochainComplex MetrizableLCA.{0} ℤ where
  X p := L.X (p - (k : ℤ)) ⊞ L.X (p + 1 - (k : ℤ))
  d p q :=
    if h : p + 1 = q then
      biprod.snd ≫ eqToHom (congrArg (fun n : ℤ ↦ L.X (n - (k : ℤ))) h) ≫ biprod.inl
    else
      0
  shape p q h := by
    change (if h' : p + 1 = q then _ else 0) = 0
    exact dite_eq_right_iff.mpr fun h' ↦ (h h').elim
  d_comp_d' p q r hpq hqr := by
    have hpq' : p + 1 = q := hpq
    have hqr' : q + 1 = r := hqr
    simp only [hpq', hqr', ↓reduceDIte, Category.assoc]
    rw [biprod.inl_snd_assoc, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]

@[simp]
theorem dgDiscShiftCochain_X (L : CochainComplex MetrizableLCA.{0} ℤ) (k : ℕ) (p : ℤ) :
    (dgDiscShiftCochain L k).X p = (L.X (p - (k : ℤ)) ⊞ L.X (p + 1 - (k : ℤ))) :=
  rfl

theorem dgDiscShiftCochain_d_succ (L : CochainComplex MetrizableLCA.{0} ℤ) (k : ℕ) (p : ℤ) :
    (dgDiscShiftCochain L k).d p (p + 1) = biprod.snd ≫ biprod.inl := by
  change (if h : p + 1 = p + 1 then _ else 0) = _
  simp

/-- Functorial action of `dgDiscShiftCochain` on morphisms of cochain complexes. -/
def dgDiscShiftCochainMap {L₁ L₂ : CochainComplex MetrizableLCA.{0} ℤ}
    (g : L₁ ⟶ L₂) (k : ℕ) :
    dgDiscShiftCochain L₁ k ⟶ dgDiscShiftCochain L₂ k where
  f p := biprod.map (g.f (p - (k : ℤ))) (g.f (p + 1 - (k : ℤ)))
  comm' p q hpq := by
    have hpq' : p + 1 = q := hpq
    subst hpq'
    rw [dgDiscShiftCochain_d_succ, dgDiscShiftCochain_d_succ]
    simp

/-- `dgDiscShiftCochain` preserves boundedness of cochain complexes. -/
theorem dgDiscShiftCochain_bounded (L : ComplexCategory) (k : ℕ) :
    boundedCochainComplex MetrizableLCA.{0} (dgDiscShiftCochain (underlyingComplex L) k) := by
  obtain ⟨a, b, ha, hb⟩ := L.property
  refine ⟨a + (k : ℤ) - 1, b + (k : ℤ), ⟨fun p hp ↦ ?_⟩, ⟨fun p hp ↦ ?_⟩⟩
  · simp only [ComplexShape.embeddingUpIntGE_f] at hp
    have hp' : p < a + (k : ℤ) - 1 := by
      by_contra h
      exact hp (p - (a + (k : ℤ) - 1)).toNat (by omega)
    have h1 : IsZero ((underlyingComplex L).X (p - (k : ℤ))) :=
      ha.isZero (p - (k : ℤ)) (by
        simp only [ComplexShape.embeddingUpIntGE_f]
        intro i; omega)
    have h2 : IsZero ((underlyingComplex L).X (p + 1 - (k : ℤ))) :=
      ha.isZero (p + 1 - (k : ℤ)) (by
        simp only [ComplexShape.embeddingUpIntGE_f]
        intro i; omega)
    exact isZero_biprod_of h1 h2
  · simp only [ComplexShape.embeddingUpIntLE_f] at hp
    have hp' : b + (k : ℤ) < p := by
      by_contra h
      exact hp ((b + (k : ℤ)) - p).toNat (by omega)
    have h1 : IsZero ((underlyingComplex L).X (p - (k : ℤ))) :=
      hb.isZero (p - (k : ℤ)) (by
        simp only [ComplexShape.embeddingUpIntLE_f]
        intro i; omega)
    have h2 : IsZero ((underlyingComplex L).X (p + 1 - (k : ℤ))) :=
      hb.isZero (p + 1 - (k : ℤ)) (by
        simp only [ComplexShape.embeddingUpIntLE_f]
        intro i; omega)
    exact isZero_biprod_of h1 h2

/-- The shifted disc complex in `ComplexCategory`. -/
def dgDiscShift (L : ComplexCategory) (k : ℕ) : ComplexCategory :=
  ⟨dgDiscShiftCochain (underlyingComplex L) k, dgDiscShiftCochain_bounded L k⟩

/-- Functorial action of `dgDiscShift` on morphisms in `ComplexCategory`. -/
def dgDiscShiftMap {L₁ L₂ : ComplexCategory} (g : L₁ ⟶ L₂) (k : ℕ) :
    dgDiscShift L₁ k ⟶ dgDiscShift L₂ k :=
  ObjectProperty.homMk (dgDiscShiftCochainMap g.hom k)

@[simp]
theorem dgDiscShiftMap_id (L : ComplexCategory) (k : ℕ) :
    dgDiscShiftMap (𝟙 L) k = 𝟙 (dgDiscShift L k) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro p
  apply biprod.hom_ext <;> simp [dgDiscShiftMap, dgDiscShiftCochainMap]

@[simp]
theorem dgDiscShiftMap_comp {L₁ L₂ L₃ : ComplexCategory} (g₁ : L₁ ⟶ L₂) (g₂ : L₂ ⟶ L₃) (k : ℕ) :
    dgDiscShiftMap (g₁ ≫ g₂) k = dgDiscShiftMap g₁ k ≫ dgDiscShiftMap g₂ k := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro p
  apply biprod.hom_ext <;> simp [dgDiscShiftMap, dgDiscShiftCochainMap]

/-- `dgDiscShift L k` is chain-homotopy contractible (`𝟙 ~ 0`). -/
def dgDiscShiftContractingHomotopy (L : ComplexCategory) (k : ℕ) :
    Homotopy (𝟙 (underlyingComplex (dgDiscShift L k))) 0 where
  hom p q :=
    if h : q + 1 = p then
      biprod.fst ≫ eqToHom (congrArg (fun n : ℤ ↦ (underlyingComplex L).X (n - (k : ℤ))) h.symm) ≫
        biprod.inr
    else
      0
  zero p q h := by
    change (if h' : q + 1 = p then _ else 0) = 0
    exact dite_eq_right_iff.mpr fun h' ↦ (h h').elim
  comm p := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from by simp)]
    have hd_succ : (underlyingComplex (dgDiscShift L k)).d p (p + 1) = biprod.snd ≫ biprod.inl :=
      dgDiscShiftCochain_d_succ (underlyingComplex L) k p
    have hd_prev : (underlyingComplex (dgDiscShift L k)).d (p - 1) p =
        biprod.snd ≫
          eqToHom (congrArg (fun n : ℤ ↦ (underlyingComplex L).X (n - (k : ℤ))) (by omega)) ≫
          biprod.inl := by
      change (if h : p - 1 + 1 = p then _ else 0) = _
      simp [show p - 1 + 1 = p by omega]
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, hd_succ, hd_prev,
      show p - 1 + 1 = p by omega, ↓reduceDIte, Category.assoc, biprod.inl_fst_assoc,
      biprod.inr_snd_assoc, eqToHom_refl, Category.id_comp]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, add_comm]
    exact (biprod.total (X := (underlyingComplex L).X (p - (k : ℤ)))
      (Y := (underlyingComplex L).X (p + 1 - (k : ℤ)))).symm

/-- Universal property of `dgDiscShift`: morphisms `K ⟶ dgDiscShift L k` are in bijection
with degree `-k` cochains `Cochain (underlyingComplex K) (underlyingComplex L) (-k)`. -/
def dgDiscShiftHomEquiv (K L : ComplexCategory) (k : ℕ) :
    (K ⟶ dgDiscShift L k) ≃+
      CochainComplex.HomComplex.Cochain (underlyingComplex K) (underlyingComplex L) (-(k : ℤ)) where
  toFun f :=
    CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
      f.hom.f p ≫
        biprod.fst ≫ eqToHom (congrArg (underlyingComplex L).X (by omega))
  invFun c :=
    ObjectProperty.homMk
      { f := fun p ↦
          biprod.lift
            (c.v p (p - (k : ℤ)) (by omega))
            ((underlyingComplex K).d p (p + 1) ≫ c.v (p + 1) (p + 1 - (k : ℤ)) (by omega))
        comm' := fun p q hpq ↦ by
          have hpq' : p + 1 = q := hpq
          subst hpq'
          change _ ≫ (dgDiscShiftCochain (underlyingComplex L) k).d p (p + 1) = _
          rw [dgDiscShiftCochain_d_succ]
          apply biprod.hom_ext
          · simp
          · simp }
  left_inv f := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro p
    apply biprod.hom_ext
    · simp
    · have hcomm := f.hom.comm p (p + 1)
      change f.hom.f p ≫ (dgDiscShiftCochain (underlyingComplex L) k).d p (p + 1) = _ at hcomm
      rw [dgDiscShiftCochain_d_succ] at hcomm
      have hfst := congrArg (· ≫ biprod.fst) hcomm
      simp only [Category.assoc, biprod.inl_fst, Category.comp_id] at hfst
      simpa using hfst.symm
  right_inv c := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    have hq : p - (k : ℤ) = q := by omega
    subst hq
    simp
  map_add' f g := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    have hq : p - (k : ℤ) = q := by omega
    subst hq
    change (f.hom.f p + g.hom.f p) ≫ biprod.fst ≫ eqToHom _ = _
    simp

/-! ## Section 2: Disc-resolved path chain complex `dgPathChainComplex` -/

/-- Degree-`k` object of `dgPathChainComplex L`: `L` in degree `0` and `dgDiscShift L k`
in degree `k ≥ 1`. -/
def dgPathChainComplexObj (L : ComplexCategory) : ℕ → ComplexCategory
  | 0 => L
  | k + 1 => dgDiscShift L (k + 1)

/-- Functorial action on objects of `dgPathChainComplex`. -/
def dgPathChainComplexObjMap {L₁ L₂ : ComplexCategory} (g : L₁ ⟶ L₂) :
    ∀ k : ℕ, dgPathChainComplexObj L₁ k ⟶ dgPathChainComplexObj L₂ k
  | 0 => g
  | k + 1 => dgDiscShiftMap g (k + 1)

/-- Differential `d (k + 1) k : dgPathChainComplexObj L (k + 1) ⟶ dgPathChainComplexObj L k`. -/
def dgPathChainComplexDiff (L : ComplexCategory) :
    ∀ k : ℕ, dgPathChainComplexObj L (k + 1) ⟶ dgPathChainComplexObj L k
  | 0 =>
      ObjectProperty.homMk
        { f := fun p ↦
            biprod.fst ≫ (underlyingComplex L).d (p - ((1 : ℕ) : ℤ)) p +
              biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by push_cast; omega))
          comm' := fun p q hpq ↦ by
            have hpq' : p + 1 = q := hpq
            subst hpq'
            change _ ≫ (underlyingComplex L).d p (p + 1) =
              (dgDiscShiftCochain (underlyingComplex L) 1).d p (p + 1) ≫ _
            rw [dgDiscShiftCochain_d_succ]
            have hd0 : (underlyingComplex L).d (p - ((1 : ℕ) : ℤ)) p ≫
                (underlyingComplex L).d p (p + 1) = 0 :=
              (underlyingComplex L).d_comp_d (p - ((1 : ℕ) : ℤ)) p (p + 1)
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
              hd0, Limits.comp_zero, zero_add]
            rw [biprod.inl_fst_assoc, biprod.inl_snd_assoc, Limits.zero_comp,
              Limits.comp_zero, add_zero,
              eqToHom_comp_d (by push_cast; omega : p + 1 - ((1 : ℕ) : ℤ) = p)] }
  | r + 1 =>
      ObjectProperty.homMk
        { f := fun p ↦
            biprod.lift
              (biprod.fst ≫ (underlyingComplex L).d (p - ((r + 2 : ℕ) : ℤ)) (p - ((r + 1 : ℕ) : ℤ)) +
                ((-((r + 1 : ℕ) : ℤ)).negOnePow : ℤ) •
                  (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega))))
              (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega)) ≫
                (underlyingComplex L).d (p - ((r + 1 : ℕ) : ℤ)) (p + 1 - ((r + 1 : ℕ) : ℤ)))
          comm' := fun p q hpq ↦ by
            have hpq' : p + 1 = q := hpq
            subst hpq'
            change _ ≫ (dgDiscShiftCochain (underlyingComplex L) (r + 1)).d p (p + 1) =
              (dgDiscShiftCochain (underlyingComplex L) (r + 2)).d p (p + 1) ≫ _
            rw [dgDiscShiftCochain_d_succ, dgDiscShiftCochain_d_succ]
            apply biprod.hom_ext
            · simp only [Category.assoc, biprod.inl_fst, Category.comp_id, biprod.lift_snd_assoc,
                biprod.lift_fst, Preadditive.comp_add, Preadditive.comp_zsmul]
              rw [biprod.inl_fst_assoc, biprod.inl_snd_assoc, Limits.zero_comp,
                Limits.comp_zero, smul_zero, add_zero,
                eqToHom_comp_d (by omega : p + 1 - ((r + 2 : ℕ) : ℤ) = p - ((r + 1 : ℕ) : ℤ))]
            · simp only [Category.assoc, biprod.inl_snd, Limits.comp_zero, biprod.lift_snd]
              rw [biprod.inl_snd_assoc, Limits.zero_comp, Limits.comp_zero] }

/-- Consecutive differentials in `dgPathChainComplex` compose to zero. -/
theorem dgPathChainComplexDiff_comp (L : ComplexCategory) (k : ℕ) :
    dgPathChainComplexDiff L (k + 1) ≫ dgPathChainComplexDiff L k = 0 := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro p
  cases k with
  | zero =>
      change (biprod.lift
        (biprod.fst ≫ (underlyingComplex L).d (p - ((2 : ℕ) : ℤ)) (p - ((1 : ℕ) : ℤ)) +
          ((-((1 : ℕ) : ℤ)).negOnePow : ℤ) •
            (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by push_cast; omega))))
        (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by push_cast; omega)) ≫
          (underlyingComplex L).d (p - ((1 : ℕ) : ℤ)) (p + 1 - ((1 : ℕ) : ℤ)))) ≫
        (biprod.fst ≫ (underlyingComplex L).d (p - ((1 : ℕ) : ℤ)) p +
          biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by push_cast; omega))) = 0
      simp only [Preadditive.comp_add, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc]
      have hd0 : (underlyingComplex L).d (p - ((2 : ℕ) : ℤ)) (p - ((1 : ℕ) : ℤ)) ≫
          (underlyingComplex L).d (p - ((1 : ℕ) : ℤ)) p = 0 :=
        (underlyingComplex L).d_comp_d _ _ _
      have h2 := d_comp_eqToHom (L := underlyingComplex L)
        (a := p - ((1 : ℕ) : ℤ)) (by push_cast; omega : p + 1 - ((1 : ℕ) : ℤ) = p)
      simp only [hd0, Limits.comp_zero, zero_add, h2]
      have hneg : ((-((1 : ℕ) : ℤ)).negOnePow : ℤ) = -1 := by decide
      rw [hneg]
      simp
  | succ r =>
      change (biprod.lift
        (biprod.fst ≫ (underlyingComplex L).d (p - ((r + 3 : ℕ) : ℤ)) (p - ((r + 2 : ℕ) : ℤ)) +
          ((-((r + 2 : ℕ) : ℤ)).negOnePow : ℤ) •
            (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega))))
        (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega)) ≫
          (underlyingComplex L).d (p - ((r + 2 : ℕ) : ℤ)) (p + 1 - ((r + 2 : ℕ) : ℤ)))) ≫
        biprod.lift
          (biprod.fst ≫ (underlyingComplex L).d (p - ((r + 2 : ℕ) : ℤ)) (p - ((r + 1 : ℕ) : ℤ)) +
            ((-((r + 1 : ℕ) : ℤ)).negOnePow : ℤ) •
              (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega))))
          (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega)) ≫
            (underlyingComplex L).d (p - ((r + 1 : ℕ) : ℤ)) (p + 1 - ((r + 1 : ℕ) : ℤ))) = 0
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, Preadditive.comp_add,
          Preadditive.comp_zsmul, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
          Preadditive.add_comp, Preadditive.zsmul_comp, Limits.zero_comp]
        have hd0 : (underlyingComplex L).d (p - ((r + 3 : ℕ) : ℤ)) (p - ((r + 2 : ℕ) : ℤ)) ≫
            (underlyingComplex L).d (p - ((r + 2 : ℕ) : ℤ)) (p - ((r + 1 : ℕ) : ℤ)) = 0 :=
          (underlyingComplex L).d_comp_d _ _ _
        rw [hd0, Limits.comp_zero, zero_add,
          d_comp_eqToHom (by omega : p + 1 - ((r + 2 : ℕ) : ℤ) = p - ((r + 1 : ℕ) : ℤ))]
        have hneg : ((-((r + 2 : ℕ) : ℤ)).negOnePow : ℤ) =
            -((-((r + 1 : ℕ) : ℤ)).negOnePow : ℤ) := by
          rw [show -((r + 2 : ℕ) : ℤ) = -((r + 1 : ℕ) : ℤ) + (-1) by omega, Int.negOnePow_add]
          simp
        rw [hneg, neg_zsmul, neg_add_cancel]
      · simp only [Category.assoc, biprod.lift_snd, biprod.lift_snd_assoc, Limits.zero_comp]
        rw [eqToHom_comp_d (by omega : p + 1 - ((r + 2 : ℕ) : ℤ) = p - ((r + 1 : ℕ) : ℤ)),
          (underlyingComplex L).d_comp_d, Limits.comp_zero, Limits.comp_zero]

/-- Naturality of `dgPathChainComplexDiff` with respect to morphisms `g : L₁ ⟶ L₂`. -/
theorem dgPathChainComplexDiff_naturality {L₁ L₂ : ComplexCategory} (g : L₁ ⟶ L₂) (k : ℕ) :
    dgPathChainComplexObjMap g (k + 1) ≫ dgPathChainComplexDiff L₂ k =
      dgPathChainComplexDiff L₁ k ≫ dgPathChainComplexObjMap g k := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro p
  let g' : underlyingComplex L₁ ⟶ underlyingComplex L₂ := g.hom
  cases k with
  | zero =>
      change biprod.map (g'.f (p - ((1 : ℕ) : ℤ))) (g'.f (p + 1 - ((1 : ℕ) : ℤ))) ≫
        (biprod.fst ≫ (underlyingComplex L₂).d (p - ((1 : ℕ) : ℤ)) p +
          biprod.snd ≫ eqToHom (congrArg (underlyingComplex L₂).X (by push_cast; omega))) =
        (biprod.fst ≫ (underlyingComplex L₁).d (p - ((1 : ℕ) : ℤ)) p +
          biprod.snd ≫ eqToHom (congrArg (underlyingComplex L₁).X (by push_cast; omega))) ≫ g'.f p
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        biprod.map_fst_assoc, biprod.map_snd_assoc]
      congr 1
      · rw [g'.comm (p - ((1 : ℕ) : ℤ)) p]
      · rw [f_comp_eqToHom g' (by push_cast; omega : p + 1 - ((1 : ℕ) : ℤ) = p)]
  | succ r =>
      change biprod.map (g'.f (p - ((r + 2 : ℕ) : ℤ))) (g'.f (p + 1 - ((r + 2 : ℕ) : ℤ))) ≫
        biprod.lift
          (biprod.fst ≫ (underlyingComplex L₂).d (p - ((r + 2 : ℕ) : ℤ)) (p - ((r + 1 : ℕ) : ℤ)) +
            ((-((r + 1 : ℕ) : ℤ)).negOnePow : ℤ) •
              (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L₂).X (by omega))))
          (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L₂).X (by omega)) ≫
            (underlyingComplex L₂).d (p - ((r + 1 : ℕ) : ℤ)) (p + 1 - ((r + 1 : ℕ) : ℤ))) =
        biprod.lift
          (biprod.fst ≫ (underlyingComplex L₁).d (p - ((r + 2 : ℕ) : ℤ)) (p - ((r + 1 : ℕ) : ℤ)) +
            ((-((r + 1 : ℕ) : ℤ)).negOnePow : ℤ) •
              (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L₁).X (by omega))))
          (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L₁).X (by omega)) ≫
            (underlyingComplex L₁).d (p - ((r + 1 : ℕ) : ℤ)) (p + 1 - ((r + 1 : ℕ) : ℤ))) ≫
        biprod.map (g'.f (p - ((r + 1 : ℕ) : ℤ))) (g'.f (p + 1 - ((r + 1 : ℕ) : ℤ)))
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
          Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
          Preadditive.zsmul_comp, biprod.map_fst_assoc, biprod.map_snd_assoc]
        congr 1
        · rw [g'.comm (p - ((r + 2 : ℕ) : ℤ)) (p - ((r + 1 : ℕ) : ℤ))]
        · congr 1
          rw [f_comp_eqToHom g' (by omega : p + 1 - ((r + 2 : ℕ) : ℤ) = p - ((r + 1 : ℕ) : ℤ))]
      · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
          biprod.map_snd_assoc]
        rw [f_comp_eqToHom_assoc g' (by omega : p + 1 - ((r + 2 : ℕ) : ℤ) = p - ((r + 1 : ℕ) : ℤ)),
          g'.comm (p - ((r + 1 : ℕ) : ℤ)) (p + 1 - ((r + 1 : ℕ) : ℤ))]

/-- The disc-resolved chain complex `dgPathChainComplex L : ChainComplex ComplexCategory ℕ`,
functorial in `L : ComplexCategory`. -/
def dgPathChainComplex : ComplexCategory ⥤ ChainComplex ComplexCategory ℕ where
  obj L :=
    { X := dgPathChainComplexObj L
      d := fun i j ↦
        if h : j + 1 = i then
          eqToHom (congrArg (dgPathChainComplexObj L) h.symm) ≫ dgPathChainComplexDiff L j
        else
          0
      shape := fun i j h ↦ by
        change (if h' : j + 1 = i then _ else 0) = 0
        exact dite_eq_right_iff.mpr fun h' ↦ (h h').elim
      d_comp_d' := fun i j k hij hjk ↦ by
        have hij' : j + 1 = i := hij
        have hjk' : k + 1 = j := hjk
        subst hij'
        subst hjk'
        simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
        exact dgPathChainComplexDiff_comp L k }
  map g :=
    { f := dgPathChainComplexObjMap g
      comm' := fun i j hij ↦ by
        have hij' : j + 1 = i := hij
        subst hij'
        change dgPathChainComplexObjMap g (j + 1) ≫
            (if h : j + 1 = j + 1 then _ else 0) =
          (if h : j + 1 = j + 1 then _ else 0) ≫ dgPathChainComplexObjMap g j
        simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
        exact dgPathChainComplexDiff_naturality g j }
  map_id L := by
    apply HomologicalComplex.hom_ext
    intro k
    cases k with
    | zero => rfl
    | succ r => exact dgDiscShiftMap_id L (r + 1)
  map_comp g₁ g₂ := by
    apply HomologicalComplex.hom_ext
    intro k
    cases k with
    | zero => rfl
    | succ r => exact dgDiscShiftMap_comp g₁ g₂ (r + 1)

/-! ### Hom-complex identification `Hom(K, dgPathChainComplex L) ≅ dgMappingDirectZModuleChainComplex K L` -/

/-- The additive `ℤ`-module-valued coyoneda functor `L ↦ Hom_{ComplexCategory}(K, L)`. -/
def coyonedaZModule (K : ComplexCategory) : ComplexCategory ⥤ ModuleCat.{0} ℤ where
  obj L := ModuleCat.of ℤ (K ⟶ L)
  map {L₁ L₂} g := ModuleCat.ofHom
    { toFun := fun f ↦ f ≫ g
      map_add' := fun f₁ f₂ ↦ Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun n f ↦ by
        simp only [RingHom.id_apply, Preadditive.zsmul_comp] }
  map_id L := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact Category.comp_id f
  map_comp g₁ g₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (Category.assoc f g₁ g₂).symm

instance coyonedaZModule_additive (K : ComplexCategory) : (coyonedaZModule K).Additive where
  map_add := by
    intro L₁ L₂ g₁ g₂
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change (f : K ⟶ L₁) ≫ (g₁ + g₂) = (f : K ⟶ L₁) ≫ g₁ + (f : K ⟶ L₁) ≫ g₂
    exact Preadditive.comp_add _ _ _ _ _ _

private lemma boundaryLE_embeddingDownNat_iff' (n : ℕ) :
    ComplexShape.embeddingDownNat.BoundaryLE n ↔ n = 0 := by
  simpa [ComplexShape.embeddingDownNat, ComplexShape.embeddingUpIntLE] using
    ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 n

private lemma complexHom_zsmul_f {K L : ComplexCategory} (n : ℤ) (f : K ⟶ L) (p : ℤ) :
    (n • f).hom.f p = n • f.hom.f p := by
  have h : (n • f).hom = n • f.hom :=
    Functor.map_zsmul (BoundedComplexCategory.ι MetrizableLCA)
  exact congrArg (fun φ : underlyingComplex K ⟶ underlyingComplex L ↦ φ.f p) h

/-- Canonical `ℤ`-module isomorphism identifying `Hom_{ComplexCategory}(K, L)` with
the `0`-cycles of `dgHomZModuleCochainComplex K L`. -/
def dgHomToCyclesZeroIso (K L : ComplexCategory) :
    ModuleCat.of ℤ (K ⟶ L) ≅ (dgHomZModuleCochainComplex K L).cycles 0 := by
  let H := dgHomZModuleCochainComplex K L
  let toX0 : ModuleCat.of ℤ (K ⟶ L) ⟶ H.X 0 := ModuleCat.ofHom
    { toFun := fun f ↦ CochainComplex.HomComplex.Cochain.ofHom f.hom
      map_add' := fun f₁ f₂ ↦ by
        apply CochainComplex.HomComplex.Cochain.ext₀
        intro p
        simp [CochainComplex.HomComplex.Cochain.ofHom]
        rfl
      map_smul' := fun n f ↦ by
        apply CochainComplex.HomComplex.Cochain.ext₀
        intro p
        simp [CochainComplex.HomComplex.Cochain.ofHom]
        exact complexHom_zsmul_f n f p }
  have htoX0 : toX0 ≫ H.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change CochainComplex.HomComplex.δ 0 1 (CochainComplex.HomComplex.Cochain.ofHom f.hom) = 0
    simp
  let fwd : ModuleCat.of ℤ (K ⟶ L) ⟶ H.cycles 0 := H.liftCycles toX0 1 (by simp) htoX0
  let bwd : H.cycles 0 ⟶ ModuleCat.of ℤ (K ⟶ L) := ModuleCat.ofHom
    { toFun := fun x ↦
        let z : CochainComplex.HomComplex.Cochain (underlyingComplex K) (underlyingComplex L) 0 :=
          H.iCycles 0 x
        have hz : CochainComplex.HomComplex.δ 0 1 z = 0 := by
          have h := congrArg (fun φ : H.cycles 0 ⟶ H.X 1 ↦ φ x) (H.iCycles_d 0 1)
          exact h
        ObjectProperty.homMk
          (CochainComplex.HomComplex.Cocycle.homOf
            (CochainComplex.HomComplex.Cocycle.mk z 1 (zero_add 1) hz))
      map_add' := fun x₁ x₂ ↦ by
        apply ObjectProperty.hom_ext
        apply HomologicalComplex.hom_ext
        intro p
        change (H.iCycles 0 (x₁ + x₂)).v p p (add_zero p) =
          (H.iCycles 0 x₁).v p p (add_zero p) + (H.iCycles 0 x₂).v p p (add_zero p)
        rw [map_add]
        rfl
      map_smul' := fun n x ↦ by
        apply ObjectProperty.hom_ext
        apply HomologicalComplex.hom_ext
        intro p
        simp only [RingHom.id_apply]
        rw [complexHom_zsmul_f]
        change (CochainComplex.HomComplex.Cocycle.homOf _).f p =
          n • (CochainComplex.HomComplex.Cocycle.homOf _).f p
        simp only [CochainComplex.HomComplex.Cocycle.homOf_f]
        have hv : ∀ (z : CochainComplex.HomComplex.Cochain
            (underlyingComplex K) (underlyingComplex L) 0) (hz),
            (↑(CochainComplex.HomComplex.Cocycle.mk z 1 (zero_add 1) hz) :
              CochainComplex.HomComplex.Cochain (underlyingComplex K) (underlyingComplex L) 0) = z :=
          fun _ _ ↦ rfl
        rw [hv, hv]
        exact congrArg (fun z : CochainComplex.HomComplex.Cochain
            (underlyingComplex K) (underlyingComplex L) 0 ↦ z.v p p (add_zero p))
          ((H.iCycles 0).hom.map_smul n x) }
  refine
    { hom := fwd
      inv := bwd
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro p
    change (H.iCycles 0 (fwd f)).v p p (add_zero p) = f.hom.f p
    have hcomp : fwd ≫ H.iCycles 0 = toX0 := H.liftCycles_i toX0 1 (by simp) htoX0
    have hval := congrArg (fun φ : ModuleCat.of ℤ (K ⟶ L) ⟶ H.X 0 ↦ φ f) hcomp
    change (H.iCycles 0 (fwd f)) = CochainComplex.HomComplex.Cochain.ofHom f.hom at hval
    rw [hval]
    simp [CochainComplex.HomComplex.Cochain.ofHom]
  · apply (cancel_mono (H.iCycles 0)).1
    rw [Category.assoc, Category.id_comp]
    have hcomp : fwd ≫ H.iCycles 0 = toX0 := H.liftCycles_i toX0 1 (by simp) htoX0
    rw [hcomp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change CochainComplex.HomComplex.Cochain.ofHom _ = H.iCycles 0 x
    apply CochainComplex.HomComplex.Cochain.ext₀
    intro p
    change (H.iCycles 0 x).v p p (add_zero p) = (H.iCycles 0 x).v p p (add_zero p)
    rfl

private lemma dgHomToCyclesZeroIso_hom_comp_iCycles (K L : ComplexCategory) (f : K ⟶ L) :
    (dgHomZModuleCochainComplex K L).iCycles 0 ((dgHomToCyclesZeroIso K L).hom f) =
      CochainComplex.HomComplex.Cochain.ofHom f.hom := by
  let H := dgHomZModuleCochainComplex K L
  have hcomp : (dgHomToCyclesZeroIso K L).hom ≫ H.iCycles 0 =
      ModuleCat.ofHom
        { toFun := fun f : K ⟶ L ↦ CochainComplex.HomComplex.Cochain.ofHom f.hom
          map_add' := fun f₁ f₂ ↦ by
            apply CochainComplex.HomComplex.Cochain.ext₀; intro p
            simp [CochainComplex.HomComplex.Cochain.ofHom]; rfl
          map_smul' := fun n f ↦ by
            apply CochainComplex.HomComplex.Cochain.ext₀; intro p
            simp [CochainComplex.HomComplex.Cochain.ofHom]; exact complexHom_zsmul_f n f p } := by
    dsimp [dgHomToCyclesZeroIso]
    exact H.liftCycles_i _ 1 (by simp) _
  exact congrArg (fun φ : ModuleCat.of ℤ (K ⟶ L) ⟶ H.X 0 ↦ φ f) hcomp

/-- Canonical `ℤ`-module isomorphism `Hom_{ComplexCategory}(K, dgDiscShift L k) ≅ Cochain K L (-k)`. -/
def dgDiscShiftHomModuleIso (K L : ComplexCategory) (k : ℕ) :
    ModuleCat.of ℤ (K ⟶ dgDiscShift L k) ≅
      (dgHomZModuleCochainComplex K L).X (-(k : ℤ)) :=
  (dgDiscShiftHomEquiv K L k).toIntLinearEquiv.toModuleIso

private lemma dgDiscShift_hom_snd_eq {K L : ComplexCategory} {k : ℕ}
    (f : K ⟶ dgDiscShift L k) (p : ℤ) :
    f.hom.f p ≫ biprod.snd ≫
      eqToHom (congrArg (fun n : ℤ ↦ (underlyingComplex L).X (n - (k : ℤ))) (rfl : p + 1 = p + 1)) =
      (underlyingComplex K).d p (p + 1) ≫ f.hom.f (p + 1) ≫ biprod.fst := by
  have hcomm := congrArg (· ≫ biprod.fst) (f.hom.comm p (p + 1))
  dsimp only [dgDiscShift, dgDiscShiftCochain] at hcomm
  simp only [↓reduceDIte, Category.assoc, biprod.inl_fst, Category.comp_id] at hcomm
  exact hcomm

private def dgPathChainComplex_homIsoComponent (K L : ComplexCategory) :
    ∀ n : ℕ,
      (((coyonedaZModule K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (dgPathChainComplex.obj L)).X n ≅
        (dgMappingDirectZModuleChainComplex K L).X n
  | 0 =>
      have hb : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
        (boundaryLE_embeddingDownNat_iff' 0).2 rfl
      dgHomToCyclesZeroIso K L ≪≫
        ((dgHomZModuleCochainComplex K L).truncLE'XIsoCycles
          ComplexShape.embeddingDownNat rfl hb).symm
  | r + 1 =>
      have hn : ¬ ComplexShape.embeddingDownNat.BoundaryLE (r + 1) := fun h ↦
        Nat.succ_ne_zero r ((boundaryLE_embeddingDownNat_iff' (r + 1)).1 h)
      dgDiscShiftHomModuleIso K L (r + 1) ≪≫
        ((dgHomZModuleCochainComplex K L).truncLE'XIso
          ComplexShape.embeddingDownNat rfl hn).symm

/-- Natural chain-complex isomorphism identifying `Hom_{ComplexCategory}(K, dgPathChainComplex L)`
with `dgMappingDirectZModuleChainComplex K L`. -/
def dgPathChainComplex_homIso (K L : ComplexCategory) :
    ((coyonedaZModule K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (dgPathChainComplex.obj L) ≅
      dgMappingDirectZModuleChainComplex K L := by
  let H := dgHomZModuleCochainComplex K L
  refine HomologicalComplex.Hom.isoOfComponents (dgPathChainComplex_homIsoComponent K L)
    (fun i j hij ↦ ?_)
  · have hij' : j + 1 = i := hij
    subst hij'
    cases j with
    | zero =>
        have hb : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
          (boundaryLE_embeddingDownNat_iff' 0).2 rfl
        have hn1 : ¬ ComplexShape.embeddingDownNat.BoundaryLE 1 := fun h ↦
          Nat.succ_ne_zero 0 ((boundaryLE_embeddingDownNat_iff' 1).1 h)
        symm
        change ((coyonedaZModule K).map ((dgPathChainComplex.obj L).d 1 0)) ≫
            (dgHomToCyclesZeroIso K L ≪≫
              (H.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb).symm).hom =
          (dgDiscShiftHomModuleIso K L 1 ≪≫
              (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn1).symm).hom ≫
            (dgMappingDirectZModuleChainComplex K L).d 1 0
        apply (cancel_mono ((H.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb).hom ≫
          H.iCycles 0)).1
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
          dsimp [HomologicalComplex.truncLE'XIsoCycles, HomologicalComplex.iCycles,
            HomologicalComplex.pOpcycles]
          rw [Category.assoc]
          congr 1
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
        have htr1 : (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f 1 =
            (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn1).hom := by
          dsimp [HomologicalComplex.truncLE'ToRestriction]
          have hn1' : ¬ ComplexShape.embeddingDownNat.op.BoundaryGE 1 := by simpa using hn1
          rw [(H.op).restrictionToTruncGE'_f_eq_iso_hom_iso_inv
            ComplexShape.embeddingDownNat.op rfl hn1']
          dsimp [HomologicalComplex.restrictionXIso, HomologicalComplex.truncLE'XIso]
          simp
        have hcomm_tr := (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).comm 1 0
        rw [htr0, htr1] at hcomm_tr
        dsimp only [dgMappingDirectZModuleChainComplex]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        slice_rhs 3 5 => rw [← hcomm_tr]
        slice_rhs 2 3 => rw [Iso.inv_hom_id]
        rw [Category.id_comp]
        slice_lhs 3 4 => rw [Iso.inv_hom_id]
        rw [Category.id_comp]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change H.iCycles 0 ((dgHomToCyclesZeroIso K L).hom
          (((coyonedaZModule K).map ((dgPathChainComplex.obj L).d 1 0)) f)) =
          H.d (-1) 0 ((dgDiscShiftHomModuleIso K L 1).hom f)
        rw [dgHomToCyclesZeroIso_hom_comp_iCycles]
        apply CochainComplex.HomComplex.Cochain.ext
        intro p q hpq
        have hpq' : p = q := by omega
        subst hpq'
        have hd10 : (dgPathChainComplex.obj L).d 1 0 = dgPathChainComplexDiff L 0 := by
          dsimp [dgPathChainComplex]
          simp
        rw [hd10]
        change (f ≫ dgPathChainComplexDiff L 0).hom.f p =
          (CochainComplex.HomComplex.δ (-1) 0 (dgDiscShiftHomEquiv K L 1 f)).v p p (add_zero p)
        rw [CochainComplex.HomComplex.δ_v (-1) 0 (by omega) (dgDiscShiftHomEquiv K L 1 f) p p
          (add_zero p) (p - 1) (p + 1) (by omega) (by omega)]
        have h0neg : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
        rw [Units.smul_def, h0neg, one_zsmul]
        let f' : underlyingComplex K ⟶ underlyingComplex (dgDiscShift L 1) := f.hom
        change f'.f p ≫ (biprod.fst ≫ (underlyingComplex L).d (p - ((1 : ℕ) : ℤ)) p +
            biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by push_cast; omega))) =
          (f'.f p ≫ biprod.fst ≫ eqToHom (congrArg (underlyingComplex L).X (by push_cast; omega))) ≫
            (underlyingComplex L).d (p - 1) p +
          (underlyingComplex K).d p (p + 1) ≫ f'.f (p + 1) ≫ biprod.fst ≫
            eqToHom (congrArg (underlyingComplex L).X (by push_cast; omega : p + 1 - ((1 : ℕ) : ℤ) = p))
        simp only [Preadditive.comp_add, Category.assoc]
        congr 1
        have hsnd := dgDiscShift_hom_snd_eq f p
        have h1 : p + 1 - ((1 : ℕ) : ℤ) = p := by push_cast; omega
        have heq : f'.f p ≫ biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X h1) =
            (underlyingComplex K).d p (p + 1) ≫ f'.f (p + 1) ≫ biprod.fst ≫
              eqToHom (congrArg (underlyingComplex L).X h1) := by
          have := congrArg (· ≫ eqToHom (congrArg (underlyingComplex L).X h1)) hsnd
          simpa only [Category.assoc, eqToHom_refl, Category.id_comp] using this
        exact heq
    | succ r =>
        have hn1 : ¬ ComplexShape.embeddingDownNat.BoundaryLE (r + 1) := fun h ↦
          Nat.succ_ne_zero r ((boundaryLE_embeddingDownNat_iff' (r + 1)).1 h)
        have hn2 : ¬ ComplexShape.embeddingDownNat.BoundaryLE (r + 2) := fun h ↦
          Nat.succ_ne_zero (r + 1) ((boundaryLE_embeddingDownNat_iff' (r + 2)).1 h)
        symm
        change ((coyonedaZModule K).map ((dgPathChainComplex.obj L).d (r + 2) (r + 1))) ≫
            (dgDiscShiftHomModuleIso K L (r + 1) ≪≫
              (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn1).symm).hom =
          (dgDiscShiftHomModuleIso K L (r + 2) ≪≫
              (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn2).symm).hom ≫
            (dgMappingDirectZModuleChainComplex K L).d (r + 2) (r + 1)
        apply (cancel_mono (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn1).hom).1
        have htr1 : (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f (r + 1) =
            (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn1).hom := by
          dsimp [HomologicalComplex.truncLE'ToRestriction]
          have hn1' : ¬ ComplexShape.embeddingDownNat.op.BoundaryGE (r + 1) := by simpa using hn1
          rw [(H.op).restrictionToTruncGE'_f_eq_iso_hom_iso_inv
            ComplexShape.embeddingDownNat.op rfl hn1']
          dsimp [HomologicalComplex.restrictionXIso, HomologicalComplex.truncLE'XIso]
          simp
        have htr2 : (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).f (r + 2) =
            (H.truncLE'XIso ComplexShape.embeddingDownNat rfl hn2).hom := by
          dsimp [HomologicalComplex.truncLE'ToRestriction]
          have hn2' : ¬ ComplexShape.embeddingDownNat.op.BoundaryGE (r + 2) := by simpa using hn2
          rw [(H.op).restrictionToTruncGE'_f_eq_iso_hom_iso_inv
            ComplexShape.embeddingDownNat.op rfl hn2']
          dsimp [HomologicalComplex.restrictionXIso, HomologicalComplex.truncLE'XIso]
          simp
        have hcomm_tr := (H.truncLE'ToRestriction ComplexShape.embeddingDownNat).comm (r + 2) (r + 1)
        rw [htr1, htr2] at hcomm_tr
        dsimp only [dgMappingDirectZModuleChainComplex]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        slice_rhs 3 4 => rw [← hcomm_tr]
        slice_rhs 2 3 => rw [Iso.inv_hom_id]
        rw [Category.id_comp]
        slice_lhs 3 4 => rw [Iso.inv_hom_id]
        rw [Category.comp_id]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change (dgDiscShiftHomModuleIso K L (r + 1)).hom
          (((coyonedaZModule K).map ((dgPathChainComplex.obj L).d (r + 2) (r + 1))) f) =
          H.d (-((r + 2 : ℕ) : ℤ)) (-((r + 1 : ℕ) : ℤ))
            ((dgDiscShiftHomModuleIso K L (r + 2)).hom f)
        have hd : (dgPathChainComplex.obj L).d (r + 2) (r + 1) =
            dgPathChainComplexDiff L (r + 1) := by
          dsimp [dgPathChainComplex]
          simp
        rw [hd]
        apply CochainComplex.HomComplex.Cochain.ext
        intro p q hpq
        change (f ≫ dgPathChainComplexDiff L (r + 1)).hom.f p ≫ biprod.fst ≫
            eqToHom (congrArg (underlyingComplex L).X (by omega)) =
          (CochainComplex.HomComplex.δ (-((r + 2 : ℕ) : ℤ)) (-((r + 1 : ℕ) : ℤ))
            (dgDiscShiftHomEquiv K L (r + 2) f)).v p q hpq
        rw [CochainComplex.HomComplex.δ_v (-((r + 2 : ℕ) : ℤ)) (-((r + 1 : ℕ) : ℤ))
          (by push_cast; omega) (dgDiscShiftHomEquiv K L (r + 2) f) p q hpq
          (q - 1) (p + 1) (by omega) (by omega)]
        rw [Units.smul_def]
        let f' : underlyingComplex K ⟶ underlyingComplex (dgDiscShift L (r + 2)) := f.hom
        change f'.f p ≫
          (biprod.lift
            (biprod.fst ≫ (underlyingComplex L).d (p - ((r + 2 : ℕ) : ℤ)) (p - ((r + 1 : ℕ) : ℤ)) +
              ((-((r + 1 : ℕ) : ℤ)).negOnePow : ℤ) •
                (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega))))
            (biprod.snd ≫ eqToHom (congrArg (underlyingComplex L).X (by omega)) ≫
              (underlyingComplex L).d (p - ((r + 1 : ℕ) : ℤ)) (p + 1 - ((r + 1 : ℕ) : ℤ)))) ≫
          biprod.fst ≫ eqToHom (congrArg (underlyingComplex L).X (by omega : p - ((r + 1 : ℕ) : ℤ) = q)) =
          (f'.f p ≫ biprod.fst ≫ eqToHom (congrArg (underlyingComplex L).X (by omega : p - ((r + 2 : ℕ) : ℤ) = q - 1))) ≫
            (underlyingComplex L).d (q - 1) q +
          ((-((r + 1 : ℕ) : ℤ)).negOnePow : ℤ) •
            ((underlyingComplex K).d p (p + 1) ≫ f'.f (p + 1) ≫ biprod.fst ≫
              eqToHom (congrArg (underlyingComplex L).X (by omega : p + 1 - ((r + 2 : ℕ) : ℤ) = q)))
        simp only [biprod.lift_fst_assoc, Preadditive.comp_add, Preadditive.add_comp,
          Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
        congr 1
        · rw [d_comp_eqToHom (by omega : p - ((r + 1 : ℕ) : ℤ) = q),
            eqToHom_comp_d (by omega : p - ((r + 2 : ℕ) : ℤ) = q - 1)]
        · congr 1
          have hsnd := dgDiscShift_hom_snd_eq f p
          have h1 : p + 1 - ((r + 2 : ℕ) : ℤ) = q := by omega
          have := congrArg (· ≫ eqToHom (congrArg (underlyingComplex L).X h1)) hsnd
          simpa only [Category.assoc, eqToHom_refl, Category.id_comp, eqToHom_trans] using this

/-! ## Section 3: Simplicial path object `dgPathSimp` via Dold--Kan `Γ₀` -/

section FiniteBiproductsAndGamma

local instance complexCategoryHasFiniteProducts : HasFiniteProducts ComplexCategory :=
  hasFiniteProducts_of_has_binary_and_terminal

local instance complexCategoryHasFiniteBiproducts : HasFiniteBiproducts ComplexCategory :=
  HasFiniteBiproducts.of_hasFiniteProducts

open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialObject

/-- Projection from `(Γ₀.obj K).obj Δ` onto the `A`-th summand `K.X A.1.unop.len`. -/
def gammaSplittingProj {C : Type*} [Category C] [Preadditive C] [HasFiniteCoproducts C]
    (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) (A : Splitting.IndexSet Δ) :
    (Γ₀.obj K).obj Δ ⟶ K.X A.1.unop.len := by
  classical
  exact (Γ₀.splitting K).desc Δ fun B ↦
    if h : B = A then eqToHom (by subst h; rfl) else 0

@[reassoc (attr := simp)]
lemma gammaSplittingProj_inj_self {C : Type*} [Category C] [Preadditive C] [HasFiniteCoproducts C]
    (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) (A : Splitting.IndexSet Δ) :
    ((Γ₀.splitting K).cofan Δ).inj A ≫ gammaSplittingProj K Δ A = 𝟙 _ := by
  classical
  dsimp [gammaSplittingProj]
  rw [(Γ₀.splitting K).ι_desc]
  simp

@[reassoc]
lemma gammaSplittingProj_inj_ne {C : Type*} [Category C] [Preadditive C] [HasFiniteCoproducts C]
    (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) {A B : Splitting.IndexSet Δ} (h : B ≠ A) :
    ((Γ₀.splitting K).cofan Δ).inj B ≫ gammaSplittingProj K Δ A = 0 := by
  classical
  dsimp [gammaSplittingProj]
  rw [(Γ₀.splitting K).ι_desc]
  simp [h]

lemma gammaSplittingProj_sum_eq_id {C : Type*} [Category C] [Preadditive C] [HasFiniteCoproducts C]
    (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) :
    ∑ A : Splitting.IndexSet Δ,
      gammaSplittingProj K Δ A ≫ ((Γ₀.splitting K).cofan Δ).inj A = 𝟙 _ := by
  classical
  apply (Γ₀.splitting K).hom_ext'
  intro B
  rw [Preadditive.comp_sum]
  erw [Category.comp_id]
  rw [Finset.sum_eq_single B]
  · rw [gammaSplittingProj_inj_self_assoc]
  · intro A _ hAB
    rw [gammaSplittingProj_inj_ne_assoc K Δ hAB.symm, Limits.zero_comp]
  · intro hB
    exact (hB (Finset.mem_univ B)).elim

lemma map_termwise_mapMono {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) {Δ' Δ : SimplexCategory} (i : Δ' ⟶ Δ) [Mono i] :
    F.map (Γ₀.Obj.Termwise.mapMono K i) =
      Γ₀.Obj.Termwise.mapMono ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) i := by
  unfold Γ₀.Obj.Termwise.mapMono
  split_ifs with h₁ h₂
  · subst h₁
    simp only [eqToHom_refl]
    exact CategoryTheory.Functor.map_id F _
  · rfl
  · exact F.map_zero _ _

private def mapΓ₀IsoComponent {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasFiniteCoproducts C] [HasFiniteCoproducts D]
    (F : C ⥤ D) [F.Additive] (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) :
    F.obj ((Γ₀.obj K).obj Δ) ≅
      (Γ₀.obj ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)).obj Δ := by
  let FK := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  refine
    { hom := ∑ A : Splitting.IndexSet Δ,
        F.map (gammaSplittingProj K Δ A) ≫ ((Γ₀.splitting FK).cofan Δ).inj A
      inv := (Γ₀.splitting FK).desc Δ fun A ↦ F.map (((Γ₀.splitting K).cofan Δ).inj A)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [Preadditive.sum_comp]
    calc
      ∑ A : Splitting.IndexSet Δ,
          (F.map (gammaSplittingProj K Δ A) ≫ ((Γ₀.splitting FK).cofan Δ).inj A) ≫
            (Γ₀.splitting FK).desc Δ (fun A ↦ F.map (((Γ₀.splitting K).cofan Δ).inj A))
        = ∑ A : Splitting.IndexSet Δ,
            F.map (gammaSplittingProj K Δ A ≫ ((Γ₀.splitting K).cofan Δ).inj A) := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Category.assoc, (Γ₀.splitting FK).ι_desc, ← Functor.map_comp]
      _ = F.map (∑ A : Splitting.IndexSet Δ,
            gammaSplittingProj K Δ A ≫ ((Γ₀.splitting K).cofan Δ).inj A) :=
          (F.map_sum _ _).symm
      _ = 𝟙 _ := by
          rw [gammaSplittingProj_sum_eq_id]
          exact CategoryTheory.Functor.map_id F _
  · apply (Γ₀.splitting FK).hom_ext'
    intro B
    erw [Category.comp_id]
    rw [(Γ₀.splitting FK).ι_desc_assoc, Preadditive.comp_sum]
    rw [Finset.sum_eq_single B]
    · rw [← Functor.map_comp_assoc, gammaSplittingProj_inj_self]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    · intro A _ hAB
      rw [← Functor.map_comp_assoc, gammaSplittingProj_inj_ne K Δ hAB.symm, F.map_zero,
        Limits.zero_comp]
    · intro hB
      exact (hB (Finset.mem_univ B)).elim

/-- Any additive functor between preadditive categories with finite coproducts commutes
canonically with Dold--Kan `Γ₀`. -/
def mapΓ₀Iso {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasFiniteCoproducts C] [HasFiniteCoproducts D]
    (F : C ⥤ D) [F.Additive] (K : ChainComplex C ℕ) :
    Γ₀.obj K ⋙ F ≅ Γ₀.obj ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) := by
  let FK := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  refine NatIso.ofComponents (mapΓ₀IsoComponent F K) (fun {Δ₁ Δ₂} θ ↦ ?_)
  have hinv_nat :
      (mapΓ₀IsoComponent F K Δ₁).inv ≫ F.map ((Γ₀.obj K).map θ) =
        (Γ₀.obj FK).map θ ≫ (mapΓ₀IsoComponent F K Δ₂).inv := by
    apply (Γ₀.splitting FK).hom_ext'
    intro A
    dsimp [mapΓ₀IsoComponent]
    rw [(Γ₀.splitting FK).ι_desc_assoc, ← Functor.map_comp,
      Γ₀.Obj.map_on_summand' K A θ, Functor.map_comp, map_termwise_mapMono F K,
      Γ₀.Obj.map_on_summand'_assoc FK A θ, Category.assoc, (Γ₀.splitting FK).ι_desc]
  change F.map ((Γ₀.obj K).map θ) ≫ (mapΓ₀IsoComponent F K Δ₂).hom =
    (mapΓ₀IsoComponent F K Δ₁).hom ≫ (Γ₀.obj FK).map θ
  calc
    F.map ((Γ₀.obj K).map θ) ≫ (mapΓ₀IsoComponent F K Δ₂).hom
      = ((mapΓ₀IsoComponent F K Δ₁).hom ≫ (mapΓ₀IsoComponent F K Δ₁).inv) ≫
          F.map ((Γ₀.obj K).map θ) ≫ (mapΓ₀IsoComponent F K Δ₂).hom := by
        rw [(mapΓ₀IsoComponent F K Δ₁).hom_inv_id, Category.id_comp]
    _ = (mapΓ₀IsoComponent F K Δ₁).hom ≫
          ((mapΓ₀IsoComponent F K Δ₁).inv ≫ F.map ((Γ₀.obj K).map θ)) ≫
          (mapΓ₀IsoComponent F K Δ₂).hom := by simp only [Category.assoc]
    _ = (mapΓ₀IsoComponent F K Δ₁).hom ≫
          ((Γ₀.obj FK).map θ ≫ (mapΓ₀IsoComponent F K Δ₂).inv) ≫
          (mapΓ₀IsoComponent F K Δ₂).hom := by rw [hinv_nat]
    _ = (mapΓ₀IsoComponent F K Δ₁).hom ≫ (Γ₀.obj FK).map θ := by
        simp only [Category.assoc, (mapΓ₀IsoComponent F K Δ₂).inv_hom_id]
        rw [Category.comp_id]

/-- The simplicial path object of a bounded complex `L`, defined as `Γ₀(dgPathChainComplex L)`. -/
def dgPathSimpObj (L : ComplexCategory) : SimplicialObject ComplexCategory :=
  Γ₀.obj (dgPathChainComplex.obj L)

/-- The functorial simplicial path object `dgPathSimp : SimplexCategoryᵒᵖ ⥤ ComplexCategory ⥤ ComplexCategory`. -/
def dgPathSimp : SimplexCategoryᵒᵖ ⥤ ComplexCategory ⥤ ComplexCategory :=
  (dgPathChainComplex ⋙ Γ₀).flip

/-- The simplicial `ℤ`-module `Δ ↦ Hom_{ComplexCategory}(K, (dgPathSimp.obj Δ).obj L)`. -/
def dgPathSimpHomZModule (K L : ComplexCategory) : SimplicialObject (ModuleCat.{0} ℤ) :=
  dgPathSimpObj L ⋙ coyonedaZModule K

/-- The simplicial set `Δ ↦ Hom_{ComplexCategory}(K, (dgPathSimp.obj Δ).obj L)`. -/
def dgPathSimpHomSSet (K L : ComplexCategory) : SSet.{0} :=
  zModuleSimplicialForget.obj (dgPathSimpHomZModule K L)

/-- Canonical isomorphism of simplicial sets identifying `Hom(K, dgPathSimp_• L)` with
`dgMappingDirectZModuleSSet K L`. -/
def dgPathSimp_homSSetIso (K L : ComplexCategory) :
    dgPathSimpHomSSet K L ≅ dgMappingDirectZModuleSSet K L :=
  zModuleSimplicialForget.mapIso
    (mapΓ₀Iso (coyonedaZModule K) (dgPathChainComplex.obj L) ≪≫
      Γ₀.mapIso (dgPathChainComplex_homIso K L))

private lemma epi_const_zero (Δ : SimplexCategory) :
    Epi (SimplexCategory.const Δ ⦋0⦌ 0) := by
  rw [SimplexCategory.epi_iff_surjective]
  intro y
  refine ⟨0, ?_⟩
  apply Fin.ext
  have h1 := ((SimplexCategory.const Δ ⦋0⦌ 0).toOrderHom 0).isLt
  have h2 := y.isLt
  have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
  omega

/-- The unique degree-`0` index in `Splitting.IndexSet Δ`, given by the unique map `Δ ⟶ ⦋0⦌`. -/
def dgPathZeroIndex (Δ : SimplexCategoryᵒᵖ) : Splitting.IndexSet Δ :=
  haveI : Epi (SimplexCategory.const Δ.unop ⦋0⦌ 0) := epi_const_zero Δ.unop
  Splitting.IndexSet.mk (SimplexCategory.const Δ.unop ⦋0⦌ 0)

private lemma dgPathZeroIndex_eq_of_len_zero {Δ : SimplexCategoryᵒᵖ}
    (A : Splitting.IndexSet Δ) (hA : A.1.unop.len = 0) :
    A = dgPathZeroIndex Δ := by
  have hobj : A.1 = op ⦋0⦌ := by
    apply Opposite.unop_injective
    change A.1.unop = ⦋0⦌
    exact SimplexCategory.ext hA
  cases A with
  | mk fst snd =>
      dsimp only at hobj
      subst hobj
      dsimp [dgPathZeroIndex, Splitting.IndexSet.mk]
      congr 1
      apply Subtype.ext
      apply SimplexCategory.Hom.ext
      ext i
      have h1 := ((SimplexCategory.const (unop Δ) ⦋0⦌ 0).toOrderHom i).isLt
      have h2 := (snd.1.toOrderHom i).isLt
      have h0 : (unop (op ⦋0⦌)).len = 0 := rfl
      omega

/-- The augmentation `L ⟶ (dgPathSimp.obj Δ).obj L`, including `L` as the unique degree-`0`
summand of `Γ₀(dgPathChainComplex L)_Δ`. -/
def dgPathSimpAug (Δ : SimplexCategoryᵒᵖ) : 𝟭 ComplexCategory ⟶ dgPathSimp.obj Δ where
  app L := ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan Δ).inj (dgPathZeroIndex Δ)
  naturality {L₁ L₂} g := by
    dsimp [dgPathSimp, dgPathChainComplex]
    change g ≫ ((Γ₀.splitting (dgPathChainComplex.obj L₂)).cofan Δ).inj (dgPathZeroIndex Δ) =
      ((Γ₀.splitting (dgPathChainComplex.obj L₁)).cofan Δ).inj (dgPathZeroIndex Δ) ≫
        (Γ₀.map (dgPathChainComplex.map g)).app Δ
    rw [Γ₀.map_app, (Γ₀.splitting (dgPathChainComplex.obj L₁)).ι_desc]
    rfl

/-- The retraction `(dgPathSimp.obj Δ).obj L ⟶ L` projecting onto the unique degree-`0` summand. -/
def dgPathSimpRet (Δ : SimplexCategoryᵒᵖ) (L : ComplexCategory) :
    (dgPathSimp.obj Δ).obj L ⟶ L :=
  gammaSplittingProj (dgPathChainComplex.obj L) Δ (dgPathZeroIndex Δ)

@[reassoc (attr := simp)]
lemma dgPathSimpAug_comp_ret (Δ : SimplexCategoryᵒᵖ) (L : ComplexCategory) :
    (dgPathSimpAug Δ).app L ≫ dgPathSimpRet Δ L = 𝟙 L :=
  gammaSplittingProj_inj_self (dgPathChainComplex.obj L) Δ (dgPathZeroIndex Δ)

/-- Every augmentation `L ⟶ (dgPathSimp.obj Δ).obj L` is a chain homotopy equivalence in
`ComplexCategory`. -/
theorem dgPathSimpAug_isChainHomotopyEquivalence (Δ : SimplexCategoryᵒᵖ) (L : ComplexCategory) :
    chainHomotopyEquivalencesProp ((dgPathSimpAug Δ).app L) := by
  classical
  let K := dgPathChainComplex.obj L
  let X := (dgPathSimp.obj Δ).obj L
  let aug : L ⟶ X := (dgPathSimpAug Δ).app L
  let ret : X ⟶ L := dgPathSimpRet Δ L
  let ι (A : Splitting.IndexSet Δ) : K.X A.1.unop.len ⟶ X := ((Γ₀.splitting K).cofan Δ).inj A
  -- For each summand `A`, build a homotopy `hA : Homotopy (ι_A ≫ ret ≫ aug) ι_A`
  have hA : ∀ A : Splitting.IndexSet Δ,
      Homotopy
        ((ι A ≫ ret ≫ aug).hom)
        ((ι A).hom) := fun A ↦ by
    by_cases h0 : A = dgPathZeroIndex Δ
    · subst h0
      have heq : ι (dgPathZeroIndex Δ) ≫ ret ≫ aug = ι (dgPathZeroIndex Δ) := by
        change aug ≫ ret ≫ aug = aug
        rw [← Category.assoc, dgPathSimpAug_comp_ret, Category.id_comp]
      rw [heq]
    · have hne_zero : A.1.unop.len ≠ 0 := fun hz ↦ h0 (dgPathZeroIndex_eq_of_len_zero A hz)
      have hcomp0 : ι A ≫ ret ≫ aug = 0 := by
        rw [← Category.assoc]
        have hret0 : ι A ≫ ret = 0 :=
          gammaSplittingProj_inj_ne K Δ h0
        rw [hret0, Limits.zero_comp]
      rw [hcomp0]
      change Homotopy (0 : underlyingComplex (K.X A.1.unop.len) ⟶ underlyingComplex X) (ι A).hom
      let r : ℕ := A.1.unop.len - 1
      have hlen : A.1.unop.len = r + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne_zero)).symm
      have hXeq : K.X A.1.unop.len = dgDiscShift L (r + 1) := by
        change dgPathChainComplexObj L A.1.unop.len = dgDiscShift L (r + 1)
        rw [hlen]
        rfl
      let e : K.X A.1.unop.len ≅ dgDiscShift L (r + 1) := eqToIso hXeq
      have hcontr : Homotopy (0 : underlyingComplex (K.X A.1.unop.len) ⟶
            underlyingComplex (K.X A.1.unop.len)) (𝟙 _) := by
        have h1 := (dgDiscShiftContractingHomotopy L (r + 1)).symm
        have h2 := (h1.compLeft e.hom.hom).compRight e.inv.hom
        have heid : (e.hom.hom ≫ 𝟙 (underlyingComplex (dgDiscShift L (r + 1)))) ≫ e.inv.hom =
            𝟙 (underlyingComplex (K.X A.1.unop.len)) := by
          exact (congrArg (· ≫ e.inv.hom) (Category.comp_id e.hom.hom)).trans
            (congrArg InducedCategory.Hom.hom e.hom_inv_id)
        simpa only [Limits.comp_zero, Limits.zero_comp, heid] using h2
      have h3 := hcontr.compRight (ι A).hom
      simpa only [Limits.zero_comp, Category.id_comp] using h3
  -- Assemble the summand homotopies via the projections `π_A`
  let π (A : Splitting.IndexSet Δ) : X ⟶ K.X A.1.unop.len := gammaSplittingProj K Δ A
  have hsum : ∑ A : Splitting.IndexSet Δ, π A ≫ ι A = 𝟙 X :=
    gammaSplittingProj_sum_eq_id K Δ
  have hHomInv : Homotopy ((aug ≫ ret).hom) (𝟙 (underlyingComplex L)) := by
    rw [dgPathSimpAug_comp_ret]
    exact Homotopy.refl _
  have hInvHom : Homotopy ((ret ≫ aug).hom) (𝟙 (underlyingComplex X)) := by
    refine
      { hom := fun i j ↦ ∑ A : Splitting.IndexSet Δ, (π A).hom.f i ≫ (hA A).hom i j
        zero := fun i j hij ↦ by
          refine Finset.sum_eq_zero fun A _ ↦ ?_
          rw [(hA A).zero i j hij, Limits.comp_zero]
        comm := fun p ↦ ?_ }
    have hcomm_sum :
        dNext p (fun i j ↦ ∑ A : Splitting.IndexSet Δ, (π A).hom.f i ≫ (hA A).hom i j) +
        prevD p (fun i j ↦ ∑ A : Splitting.IndexSet Δ, (π A).hom.f i ≫ (hA A).hom i j) =
        ∑ A : Splitting.IndexSet Δ,
          (π A).hom.f p ≫ (dNext p (hA A).hom + prevD p (hA A).hom) := by
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)]
      rw [Preadditive.comp_sum, Preadditive.sum_comp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1),
        Preadditive.comp_add, Category.assoc]
      refine congrArg (· + _) ?_
      have hcomm := congrArg (· ≫ (hA A).hom (p + 1) p) ((π A).hom.comm p (p + 1)).symm
      exact (Category.assoc _ _ _).symm.trans (hcomm.trans (Category.assoc _ _ _))
    have hsum_f : ∑ A : Splitting.IndexSet Δ,
        (π A).hom.f p ≫ (ι A).hom.f p = 𝟙 (X.obj.X p) := by
      have h1 := congrArg (fun φ : X ⟶ X ↦ φ.hom.f p) hsum
      have h2 : (∑ A : Splitting.IndexSet Δ,
          π A ≫ ι A).hom.f p =
          ∑ A : Splitting.IndexSet Δ,
            (π A).hom.f p ≫ (ι A).hom.f p := by
        have hm := (BoundedComplexCategory.ι MetrizableLCA).map_sum
          (fun A : Splitting.IndexSet Δ ↦ π A ≫ ι A) Finset.univ
        have heval := (HomologicalComplex.eval MetrizableLCA (ComplexShape.up ℤ) p).map_sum
          (fun A : Splitting.IndexSet Δ ↦ (π A ≫ ι A).hom) Finset.univ
        exact (congrArg (fun φ : underlyingComplex X ⟶ underlyingComplex X ↦ φ.f p) hm).trans heval
      exact h2.symm.trans h1
    have hgoal : (ret ≫ aug).hom.f p =
        ∑ A : Splitting.IndexSet Δ, (π A).hom.f p ≫ (dNext p (hA A).hom + prevD p (hA A).hom) +
          𝟙 (X.obj.X p) := by
      have hA_eq : ∀ A : Splitting.IndexSet Δ,
          dNext p (hA A).hom + prevD p (hA A).hom +
            (ι A).hom.f p =
          (ι A).hom.f p ≫ (ret ≫ aug).hom.f p := fun A ↦
        ((hA A).comm p).symm
      calc
        (ret ≫ aug).hom.f p
          = 𝟙 (X.obj.X p) ≫ (ret ≫ aug).hom.f p := (Category.id_comp _).symm
        _ = (∑ A : Splitting.IndexSet Δ,
              (π A).hom.f p ≫ (ι A).hom.f p) ≫
              (ret ≫ aug).hom.f p := by rw [hsum_f]
        _ = ∑ A : Splitting.IndexSet Δ,
              (π A).hom.f p ≫ ((ι A).hom.f p ≫ (ret ≫ aug).hom.f p) := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun A _ ↦ Category.assoc _ _ _
        _ = ∑ A : Splitting.IndexSet Δ,
              (π A).hom.f p ≫ (dNext p (hA A).hom + prevD p (hA A).hom +
                (ι A).hom.f p) := by
            refine Finset.sum_congr rfl fun A _ ↦ by rw [hA_eq A]
        _ = (∑ A : Splitting.IndexSet Δ,
              (π A).hom.f p ≫ (dNext p (hA A).hom + prevD p (hA A).hom)) +
            (∑ A : Splitting.IndexSet Δ,
              (π A).hom.f p ≫ (ι A).hom.f p) := by
            simp_rw [Preadditive.comp_add]
            exact Finset.sum_add_distrib
        _ = ∑ A : Splitting.IndexSet Δ,
              (π A).hom.f p ≫ (dNext p (hA A).hom + prevD p (hA A).hom) +
            𝟙 (X.obj.X p) := by rw [hsum_f]
    rw [hcomm_sum]
    exact hgoal
  exact ⟨{ hom := aug.hom
           inv := ret.hom
           homotopyHomInvId := hHomInv
           homotopyInvHomId := hInvHom }, rfl⟩

end FiniteBiproductsAndGamma

/-! ## Section 4: Simplicial path-object localization invariance -/

section PathObjectLocalizationInvariance

open AlgebraicTopology.DoldKan SimplicialObject
open scoped Bicategory MonoidalCategory MonoidalClosed

/-- Right-cancellation (2-of-3) for chain homotopy equivalences in `ComplexCategory`:
if `f` and `f ≫ g` are chain homotopy equivalences, then so is `g`. -/
theorem chainHomotopyEquivalencesProp_of_comp_left {A B C : ComplexCategory}
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : chainHomotopyEquivalencesProp f)
    (hfg : chainHomotopyEquivalencesProp (f ≫ g)) :
    chainHomotopyEquivalencesProp g := by
  obtain ⟨ef, hfe⟩ := hf
  obtain ⟨efg, hfge⟩ := hfg
  have hf_eq : ef.hom = f.hom := hfe
  have hfg_eq : efg.hom = f.hom ≫ g.hom := hfge
  have hHomInv : Homotopy (g.hom ≫ (efg.inv ≫ f.hom)) (𝟙 (underlyingComplex B)) := by
    have h1 : Homotopy g.hom (ef.inv ≫ f.hom ≫ g.hom) := by
      have h0 := (ef.homotopyInvHomId.symm).compRight g.hom
      rw [hf_eq, Category.id_comp, Category.assoc] at h0
      exact h0
    have h2 : Homotopy (g.hom ≫ (efg.inv ≫ f.hom))
        ((ef.inv ≫ f.hom ≫ g.hom) ≫ (efg.inv ≫ f.hom)) :=
      h1.compRight (efg.inv ≫ f.hom)
    have h3 : Homotopy ((ef.inv ≫ f.hom ≫ g.hom) ≫ (efg.inv ≫ f.hom))
        (ef.inv ≫ f.hom) := by
      have hmid : Homotopy ((f.hom ≫ g.hom) ≫ efg.inv) (𝟙 (underlyingComplex A)) := by
        rw [← hfg_eq]
        exact efg.homotopyHomInvId
      have hmid' := (hmid.compLeft ef.inv).compRight f.hom
      have hmid_rhs : (ef.inv ≫ 𝟙 (underlyingComplex A)) ≫ f.hom = ef.inv ≫ f.hom := by
        rw [Category.assoc, Category.id_comp]
      simpa only [Category.assoc, hmid_rhs] using hmid'
    have h4 : Homotopy (ef.inv ≫ f.hom) (𝟙 (underlyingComplex B)) := by
      rw [← hf_eq]
      exact ef.homotopyInvHomId
    exact (h2.trans h3).trans h4
  have hInvHom : Homotopy ((efg.inv ≫ f.hom) ≫ g.hom) (𝟙 (underlyingComplex C)) := by
    rw [Category.assoc, ← hfg_eq]
    exact efg.homotopyInvHomId
  exact ⟨{ hom := g.hom
           inv := efg.inv ≫ f.hom
           homotopyHomInvId := hHomInv
           homotopyInvHomId := hInvHom }, rfl⟩

/-- Left-cancellation (2-of-3) for chain homotopy equivalences in `ComplexCategory`:
if `g` and `f ≫ g` are chain homotopy equivalences, then so is `f`. -/
theorem chainHomotopyEquivalencesProp_of_comp_right {A B C : ComplexCategory}
    {f : A ⟶ B} {g : B ⟶ C}
    (hg : chainHomotopyEquivalencesProp g)
    (hfg : chainHomotopyEquivalencesProp (f ≫ g)) :
    chainHomotopyEquivalencesProp f := by
  obtain ⟨eg, hge⟩ := hg
  obtain ⟨efg, hfge⟩ := hfg
  have hg_eq : eg.hom = g.hom := hge
  have hfg_eq : efg.hom = f.hom ≫ g.hom := hfge
  have hHomInv : Homotopy (f.hom ≫ (g.hom ≫ efg.inv)) (𝟙 (underlyingComplex A)) := by
    rw [← Category.assoc, ← hfg_eq]
    exact efg.homotopyHomInvId
  have hInvHom : Homotopy ((g.hom ≫ efg.inv) ≫ f.hom) (𝟙 (underlyingComplex B)) := by
    have h1 : Homotopy f.hom ((f.hom ≫ g.hom) ≫ eg.inv) := by
      have h0 := (eg.homotopyHomInvId.symm).compLeft f.hom
      rw [hg_eq, Category.comp_id, ← Category.assoc] at h0
      exact h0
    have h2 : Homotopy ((g.hom ≫ efg.inv) ≫ f.hom)
        ((g.hom ≫ efg.inv) ≫ ((f.hom ≫ g.hom) ≫ eg.inv)) :=
      h1.compLeft (g.hom ≫ efg.inv)
    have h3 : Homotopy ((g.hom ≫ efg.inv) ≫ ((f.hom ≫ g.hom) ≫ eg.inv))
        (g.hom ≫ eg.inv) := by
      have hmid : Homotopy (efg.inv ≫ (f.hom ≫ g.hom)) (𝟙 (underlyingComplex C)) := by
        rw [← hfg_eq]
        exact efg.homotopyInvHomId
      have hmid' := (hmid.compLeft g.hom).compRight eg.inv
      have hmid_rhs : (g.hom ≫ 𝟙 (underlyingComplex C)) ≫ eg.inv = g.hom ≫ eg.inv := by
        rw [Category.assoc]
        exact congrArg (g.hom ≫ ·) (Category.id_comp eg.inv)
      simpa only [Category.assoc, hmid_rhs] using hmid'
    have h4 : Homotopy (g.hom ≫ eg.inv) (𝟙 (underlyingComplex B)) := by
      rw [← hg_eq]
      exact eg.homotopyHomInvId
    exact (h2.trans h3).trans h4
  exact ⟨{ hom := f.hom
           inv := g.hom ≫ efg.inv
           homotopyHomInvId := hHomInv
           homotopyInvHomId := hInvHom }, rfl⟩

/-- Every `Splitting.IndexSet (op ⦋0⦌)` equals `dgPathZeroIndex (op ⦋0⦌)`. -/
private lemma dgPathZeroIndex_eq_of_zero (A : Splitting.IndexSet (op ⦋0⦌)) :
    A = dgPathZeroIndex (op ⦋0⦌) := by
  apply dgPathZeroIndex_eq_of_len_zero
  have : Epi A.2.1 := A.2.2
  have hle : A.1.unop.len ≤ (⦋0⦌ : SimplexCategory).len :=
    SimplexCategory.len_le_of_epi A.2.1
  have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
  omega

/-- At degree `0`, `dgPathSimpAug (op ⦋0⦌)` and `dgPathSimpRet (op ⦋0⦌)` form an isomorphism
`L ≅ (dgPathSimp.obj (op ⦋0⦌)).obj L`. -/
def dgPathSimpDegZeroIsoComponent (L : ComplexCategory) :
    L ≅ (dgPathSimp.obj (op ⦋0⦌)).obj L where
  hom := (dgPathSimpAug (op ⦋0⦌)).app L
  inv := dgPathSimpRet (op ⦋0⦌) L
  hom_inv_id := dgPathSimpAug_comp_ret (op ⦋0⦌) L
  inv_hom_id := by
    let K := dgPathChainComplex.obj L
    have hsum := gammaSplittingProj_sum_eq_id K (op ⦋0⦌)
    rw [Finset.sum_eq_single (dgPathZeroIndex (op ⦋0⦌))] at hsum
    · exact hsum
    · intro A _ hne
      exact (hne (dgPathZeroIndex_eq_of_zero A)).elim
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- Natural isomorphism `𝟭 ComplexCategory ≅ dgPathSimp.obj (op ⦋0⦌)`. -/
def dgPathSimpDegZeroIso : 𝟭 ComplexCategory ≅ dgPathSimp.obj (op ⦋0⦌) :=
  NatIso.ofComponents dgPathSimpDegZeroIsoComponent fun {_ _} g ↦
    (dgPathSimpAug (op ⦋0⦌)).naturality g

/-- Compatibility of `dgPathSimpAug` with all simplicial structure maps `θ : Δ₁ ⟶ Δ₂`. -/
@[reassoc (attr := simp)]
theorem dgPathSimpAug_natural_simplex {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ : Δ₁ ⟶ Δ₂)
    (L : ComplexCategory) :
    (dgPathSimpAug Δ₁).app L ≫ (dgPathSimp.map θ).app L = (dgPathSimpAug Δ₂).app L := by
  let K := dgPathChainComplex.obj L
  change ((Γ₀.splitting K).cofan Δ₁).inj (dgPathZeroIndex Δ₁) ≫ (Γ₀.obj K).map θ =
    ((Γ₀.splitting K).cofan Δ₂).inj (dgPathZeroIndex Δ₂)
  rw [Γ₀.Obj.map_on_summand' K (dgPathZeroIndex Δ₁) θ]
  let f : Δ₂.unop ⟶ ⦋0⦌ := θ.unop ≫ (dgPathZeroIndex Δ₁).e
  have hlen : (image f).len = 0 := by
    have hle : (image f).len ≤ (⦋0⦌ : SimplexCategory).len :=
      SimplexCategory.len_le_of_mono (image.ι f)
    have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
    omega
  have hobj : ⦋0⦌ = image f := (SimplexCategory.ext hlen).symm
  have hidx : Splitting.IndexSet.mk (factorThruImage f) = dgPathZeroIndex Δ₂ :=
    dgPathZeroIndex_eq_of_len_zero _ hlen
  have hmap : Γ₀.Obj.Termwise.mapMono K (image.ι f) =
      eqToHom (congrArg (fun n : SimplexCategory ↦ K.X n.len) hobj) := by
    simp only [Γ₀.Obj.Termwise.mapMono, hobj, ↓reduceDIte]
  change Γ₀.Obj.Termwise.mapMono K (image.ι f) ≫
      ((Γ₀.splitting K).cofan Δ₂).inj (Splitting.IndexSet.mk (factorThruImage f)) = _
  rw [hmap]
  have hco : ∀ (B : Splitting.IndexSet Δ₂) (hB : B = dgPathZeroIndex Δ₂)
      (h0 : ⦋0⦌ = B.1.unop),
      eqToHom (congrArg (fun n : SimplexCategory ↦ K.X n.len) h0) ≫
        ((Γ₀.splitting K).cofan Δ₂).inj B =
      ((Γ₀.splitting K).cofan Δ₂).inj (dgPathZeroIndex Δ₂) := by
    rintro _ rfl h0
    simp
  exact hco (Splitting.IndexSet.mk (factorThruImage f)) hidx hobj

/-- Every simplicial structure map `(dgPathSimp.map θ).app L` is a chain homotopy equivalence
in `ComplexCategory`. -/
theorem dgPathSimp_map_isChainHomotopyEquivalence {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ : Δ₁ ⟶ Δ₂)
    (L : ComplexCategory) :
    chainHomotopyEquivalencesProp ((dgPathSimp.map θ).app L) :=
  chainHomotopyEquivalencesProp_of_comp_left
    (dgPathSimpAug_isChainHomotopyEquivalence Δ₁ L)
    (by rw [dgPathSimpAug_natural_simplex]; exact dgPathSimpAug_isChainHomotopyEquivalence Δ₂ L)

/-- Every level functor `dgPathSimp.obj Δ : ComplexCategory ⥤ ComplexCategory` preserves
chain homotopy equivalences. -/
theorem dgPathSimp_obj_preserves_chainHomotopyEquivalences (Δ : SimplexCategoryᵒᵖ)
    {L₁ L₂ : ComplexCategory} {f : L₁ ⟶ L₂}
    (hf : chainHomotopyEquivalencesProp f) :
    chainHomotopyEquivalencesProp ((dgPathSimp.obj Δ).map f) := by
  have hnat : (dgPathSimpAug Δ).app L₁ ≫ (dgPathSimp.obj Δ).map f =
      f ≫ (dgPathSimpAug Δ).app L₂ :=
    ((dgPathSimpAug Δ).naturality f).symm
  apply chainHomotopyEquivalencesProp_of_comp_left (dgPathSimpAug_isChainHomotopyEquivalence Δ L₁)
  rw [hnat]
  exact chainHomotopyEquivalencesProp_isMultiplicative.comp_mem _ _ hf
    (dgPathSimpAug_isChainHomotopyEquivalence Δ L₂)

/-- Functor `Fin 2 × C ⥤ D` associated to a natural transformation `α : F ⟶ G`. -/
private def natTransArrowFunctor {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) : Fin 2 × C ⥤ D where
  obj x := if x.1 = 0 then F.obj x.2 else G.obj x.2
  map {x y} f :=
    match hx : x.1, hy : y.1 with
    | ⟨0, _⟩, ⟨0, _⟩ => F.map f.2
    | ⟨0, _⟩, ⟨1, _⟩ => F.map f.2 ≫ α.app y.2
    | ⟨1, _⟩, ⟨0, _⟩ => by
        have hle : (1 : ℕ) ≤ 0 := by simpa [hx, hy] using f.1.le
        omega
    | ⟨1, _⟩, ⟨1, _⟩ => G.map f.2
  map_id x := by
    rcases x with ⟨⟨i, hi⟩, c⟩
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
  map_comp {x y z} f g := by
    rcases x with ⟨⟨i, hi⟩, cx⟩
    rcases y with ⟨⟨j, hj⟩, cy⟩
    rcases z with ⟨⟨k, hk⟩, cz⟩
    match i, hi, j, hj, k, hk with
    | 0, _, 0, _, 0, _ => simp
    | 0, _, 0, _, 1, _ => simp [Category.assoc]
    | 0, _, 1, _, 0, _ =>
        have hle : (1 : ℕ) ≤ 0 := by simpa using g.1.le
        omega
    | 0, _, 1, _, 1, _ => simp [Category.assoc, α.naturality]
    | 1, _, 0, _, _, _ =>
        have hle : (1 : ℕ) ≤ 0 := by simpa using f.1.le
        omega
    | 1, _, 1, _, 0, _ =>
        have hle : (1 : ℕ) ≤ 0 := by simpa using g.1.le
        omega
    | 1, _, 1, _, 1, _ => simp

private lemma natTransArrowFunctor_map_zero {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) {x y : Fin 2 × C} (f : x ⟶ y)
    (hx : x.1 = 0) (hy : y.1 = 0) :
    (natTransArrowFunctor α).map f =
      eqToHom (by simp [natTransArrowFunctor, hx]) ≫ F.map f.2 ≫
        eqToHom (by simp [natTransArrowFunctor, hy]) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  dsimp only at hx hy; subst hx; subst hy; simp [natTransArrowFunctor]

private lemma natTransArrowFunctor_map_one {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) {x y : Fin 2 × C} (f : x ⟶ y)
    (hx : x.1 = 1) (hy : y.1 = 1) :
    (natTransArrowFunctor α).map f =
      eqToHom (by simp [natTransArrowFunctor, hx]) ≫ G.map f.2 ≫
        eqToHom (by simp [natTransArrowFunctor, hy]) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  dsimp only at hx hy; subst hx; subst hy; simp [natTransArrowFunctor]

/-- Simplicial homotopy `(Δ[1] ⊗ nerve C) ⟶ nerve D` induced by a natural transformation
`α : F ⟶ G`. -/
private def nerveNatTransHomotopy {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    (Δ[1] : SSet.{1}) ⊗ CategoryTheory.nerve C ⟶ CategoryTheory.nerve D where
  app U := TypeCat.ofHom fun p ↦
    ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone.functor.prod' p.2) ⋙
      natTransArrowFunctor α
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

/-- For any quasicategory `Q` and any `F : metrizableComplexNerveQCat ⟶ Q` that inverts
chain homotopy equivalences, precomposing `F` with `nerveMap (dgPathSimp.obj Δ)` produces a
morphism `2`-isomorphic to `F` in `SSet.QCat`. -/
noncomputable def dgPathSimp_precomp_twoIso (Δ : SimplexCategoryᵒᵖ)
    {Q : SSet.QCat.{1}} (F : metrizableComplexNerveQCat ⟶ Q)
    (hF : InvertsMarkedEdges chainHomotopyEquivalenceEdgeMarking F.hom) :
    letI : Category (metrizableComplexNerveQCat ⟶ Q) :=
      SSet.QCat.bicategory.homCategory metrizableComplexNerveQCat Q
    F ≅ (ObjectProperty.homMk (CategoryTheory.nerveMap (dgPathSimp.obj Δ)) :
      metrizableComplexNerveQCat ⟶ metrizableComplexNerveQCat) ≫ F := by
  letI : Category (metrizableComplexNerveQCat ⟶ Q) :=
    SSet.QCat.bicategory.homCategory metrizableComplexNerveQCat Q
  let P : ComplexCategory ⥤ ComplexCategory := dgPathSimp.obj Δ
  let H : (Δ[1] : SSet.{1}) ⊗ CategoryTheory.nerve ComplexCategory ⟶ Q.obj :=
    nerveNatTransHomotopy (dgPathSimpAug Δ) ≫ F.hom
  let Hcurry : (Δ[1] : SSet.{1}) ⟶ (ihom (CategoryTheory.nerve ComplexCategory)).obj Q.obj :=
    MonoidalClosed.curry ((β_ (CategoryTheory.nerve ComplexCategory) (Δ[1] : SSet.{1})).hom ≫ H)
  have hH0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ Hcurry =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom (CategoryTheory.nerve ComplexCategory)).obj Q.obj)
          (MonoidalClosed.curry' F.hom)) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    rcases p with ⟨c, t⟩
    change F.hom.app U _ = F.hom.app U c
    congr 1
    have ht0 : ∀ i, (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 := fun i ↦
      Fin.ext (by
        have hlt := ((SSet.stdSimplex.objEquiv t).toOrderHom i).isLt
        have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
        omega)
    have hδ1 : ∀ i, (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 0 := fun i ↦ by
      rw [ht0 i]; rfl
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 0 then c.obj i else P.obj (c.obj i)) = c.obj i
      rw [hδ1 i]; rfl
    · exact natTransArrowFunctor_map_zero (dgPathSimpAug Δ) _ (hδ1 i) (hδ1 j)
  have hH1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ Hcurry =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom (CategoryTheory.nerve ComplexCategory)).obj Q.obj)
          (MonoidalClosed.curry' (CategoryTheory.nerveMap P ≫ F.hom))) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    rcases p with ⟨c, t⟩
    change F.hom.app U _ = F.hom.app U ((CategoryTheory.nerveMap P).app U c)
    congr 1
    have ht0 : ∀ i, (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 := fun i ↦
      Fin.ext (by
        have hlt := ((SSet.stdSimplex.objEquiv t).toOrderHom i).isLt
        have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
        omega)
    have hδ0 : ∀ i, (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 1 := fun i ↦ by
      rw [ht0 i]; rfl
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 0 then c.obj i else P.obj (c.obj i)) =
        P.obj (c.obj i)
      rw [hδ0 i]; rfl
    · exact natTransArrowFunctor_map_one (dgPathSimpAug Δ) _ (hδ0 i) (hδ0 j)
  let e : SSet.Edge
      (SSet.unitHomEquiv
        ((ihom metrizableComplexNerveQCat.obj).obj Q.obj)
        (MonoidalClosed.curry' F.hom))
      (SSet.unitHomEquiv
        ((ihom metrizableComplexNerveQCat.obj).obj Q.obj)
        (MonoidalClosed.curry'
          (((ObjectProperty.homMk (CategoryTheory.nerveMap P) :
              metrizableComplexNerveQCat ⟶ metrizableComplexNerveQCat) ≫ F).hom))) :=
    { edge := SSet.yonedaEquiv Hcurry
      src_eq := by
        change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ Hcurry) = _
        rw [hH0, Equiv.apply_symm_apply]; rfl
      tgt_eq := by
        change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ Hcurry) = _
        rw [hH1, Equiv.apply_symm_apply]; rfl }
  refine twoIsoOfInternalHomPointwiseEquivalence e fun x ↦ ?_
  obtain ⟨L, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective x
  have hmarked : chainHomotopyEquivalenceEdgeMarking.1
      ((CategoryTheory.nerve.edgeMk ((dgPathSimpAug Δ).app L)).edge) := by
    rw [← relativeNerveEdgeMarking_chainHomotopy_eq]
    exact ⟨L, P.obj L, (dgPathSimpAug Δ).app L,
      dgPathSimpAug_isChainHomotopyEquivalence Δ L, rfl⟩
  have hinv := hF _ hmarked
  have hedge : (internalHomEdgeApp e (CategoryTheory.nerveEquiv.symm L)).edge =
      ((SSet.Edge.mk' (CategoryTheory.nerve.edgeMk ((dgPathSimpAug Δ).app L)).edge).map F.hom).edge := by
    change F.hom.app (op ⦋1⦌) _ =
      F.hom.app (op ⦋1⦌) (CategoryTheory.nerve.edgeMk ((dgPathSimpAug Δ).app L)).edge
    congr 1
    apply ComposableArrows.ext
    · intro i hi
      have hi0 : i = 0 := by
        change i < 1 at hi
        omega
      subst hi0
      change 𝟙 L ≫ (dgPathSimpAug Δ).app L = (dgPathSimpAug Δ).app L
      exact Category.id_comp _
    · intro i
      fin_cases i <;> rfl
  have hcast :
      SSet.Edge.castEndpoints
        (by rw [← (internalHomEdgeApp e (CategoryTheory.nerveEquiv.symm L)).src_eq, hedge];
            exact ((SSet.Edge.mk' (CategoryTheory.nerve.edgeMk ((dgPathSimpAug Δ).app L)).edge).map F.hom).src_eq)
        (by rw [← (internalHomEdgeApp e (CategoryTheory.nerveEquiv.symm L)).tgt_eq, hedge];
            exact ((SSet.Edge.mk' (CategoryTheory.nerve.edgeMk ((dgPathSimpAug Δ).app L)).edge).map F.hom).tgt_eq)
        ((SSet.Edge.mk' (CategoryTheory.nerve.edgeMk ((dgPathSimpAug Δ).app L)).edge).map F.hom) =
      internalHomEdgeApp e (CategoryTheory.nerveEquiv.symm L) := by
    apply SSet.Edge.ext
    rw [SSet.Edge.castEndpoints_edge]
    exact hedge.symm
  rw [← hcast]
  exact hinv.castEndpoints _ _

/-- In `chainHomotopyLocalizationQCat`, precomposing with `nerveMap (dgPathSimp.obj Δ)` is
`2`-isomorphic to `chainHomotopyLocalizationQCatMap`. -/
noncomputable def dgPathSimp_chainHomotopyLocalization_twoIso (Δ : SimplexCategoryᵒᵖ) :
    letI : Category (metrizableComplexNerveQCat ⟶ chainHomotopyLocalizationQCat) :=
      SSet.QCat.bicategory.homCategory metrizableComplexNerveQCat chainHomotopyLocalizationQCat
    chainHomotopyLocalizationQCatMap ≅
      (ObjectProperty.homMk (CategoryTheory.nerveMap (dgPathSimp.obj Δ)) :
        metrizableComplexNerveQCat ⟶ metrizableComplexNerveQCat) ≫
        chainHomotopyLocalizationQCatMap :=
  dgPathSimp_precomp_twoIso Δ chainHomotopyLocalizationQCatMap
    chainHomotopyLocalizationMap_invertsMarkedEdges

/-- In `directDGHomotopyCoherentNerveQCat`, precomposing with `nerveMap (dgPathSimp.obj Δ)` is
`2`-isomorphic to `metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap`. -/
noncomputable def dgPathSimp_directDG_twoIso (Δ : SimplexCategoryᵒᵖ) :
    letI : Category (metrizableComplexNerveQCat ⟶ directDGHomotopyCoherentNerveQCat) :=
      SSet.QCat.bicategory.homCategory metrizableComplexNerveQCat directDGHomotopyCoherentNerveQCat
    metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap ≅
      (ObjectProperty.homMk (CategoryTheory.nerveMap (dgPathSimp.obj Δ)) :
        metrizableComplexNerveQCat ⟶ metrizableComplexNerveQCat) ≫
        metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap :=
  dgPathSimp_precomp_twoIso Δ
    metrizableComplexNerveToDirectDGHomotopyCoherentNerveQCatMap
    metrizableComplexNerveToDirectDGHomotopyCoherentNerve_invertsChainHomotopyEquivalences

end PathObjectLocalizationInvariance

end LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
