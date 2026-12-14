/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatArrowBaseChangeLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGDerivedPackageAssembly
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStableExport

/-!
# Homotopy Invariance of Direct-DG Pullback/Pushout Squares and Vertical Arrow Localization

This file develops two key pieces for closing Obligation B
(`StableSquareCalculus directDGEquivalenceForcingQCat`):

1. **Part A — Homotopy-commutative mapping cone, cospan pullback, and span pushout invariance**:
   - Generalizes `CochainComplex.mappingCone.map` and `doubleMappingConeSwapIso` from strictly
     commutative squares to homotopy-commutative squares `h : Homotopy (u ≫ f₂) (f₁ ≫ v)` via
     the upper-triangular cone map `(a, b) ↦ (f₁ a, h(a) + f₂ b)`.
   - Proves `correctedWeakEquivalence_dgMappingConeHomotopyMap`,
     `correctedWeakEquivalence_dgMappingCoconeHomotopyMap`,
     `correctedWeakEquivalence_dgCospanPullbackHomotopyMap`, and
     `correctedWeakEquivalence_dgSpanPushoutHomotopyMap`, together with their localized
     `EdgeIsEquivalence` consequences in `directDGEquivalenceForcingQCat`.
   - Proves `generatedWeakEquivalence_eq_correctedWeakEquivalence` (closing the gap between
     generated and raw corrected weak equivalences via 2-of-3).
   - Provides clean pointwise reductions for `InvertsMarkedEdges` on the direct-DG pullback and
     pushout Kan extensions.

2. **Part B — Vertical-target and vertical-source markings for `arrowVertexBaseChangeFirstMap`**:
   - Defines the vertical-target and vertical-source edge markings on `Fun(Δ[1], A)`.
   - Proves that `arrowVertexBaseChangeFirstMap` strictly inverts these vertical markings.
   - Reduces `IsWLocalizationEquivalence` for the pointwise-to-base-change map (and hence full
     arrow localization via `QCatArrowBaseChangeLocalization`) to vertical localization plus
     reflection of base-change markings.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalClosed
open Opposite
open Simplicial

/-! ## Part A: Homotopy-commutative mapping cone, cospan pullback, and span pushout invariance -/

section HomotopyMappingCone

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- Degree-`(-1)` cochain associated to a chain homotopy `h : Homotopy φ ψ` between
`ℤ`-indexed cochain complexes. -/
def homotopyToCochain {K L : CochainComplex C ℤ} {φ ψ : K ⟶ L}
    (h : Homotopy φ ψ) : CochainComplex.HomComplex.Cochain K L (-1) :=
  CochainComplex.HomComplex.Cochain.ofHomotopy h

/-- Explicit mapping-cone morphism induced by a homotopy-commutative square
`h : Homotopy (u ≫ f₂) (f₁ ≫ v)` between cochain complexes:
on `K₁^{n+1} ⊕ L₁^n` it acts by `(a, b) ↦ (f₁ a, h(a) + f₂ b)`. -/
def cochainMappingConeHomotopyMap
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) :
    CochainComplex.mappingCone u ⟶ CochainComplex.mappingCone v :=
  CochainComplex.mappingCone.desc u
    ((CochainComplex.HomComplex.Cochain.ofHom f₁).comp
        (CochainComplex.mappingCone.inl v) (zero_add (-1)) +
      (CochainComplex.HomComplex.Cochain.ofHomotopy h).comp
        (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr v))
        (add_zero (-1)))
    (f₂ ≫ CochainComplex.mappingCone.inr v)
    (by
      have hδ1 : CochainComplex.HomComplex.δ (-1) 0
          ((CochainComplex.HomComplex.Cochain.ofHom f₁).comp
            (CochainComplex.mappingCone.inl v) (zero_add (-1))) =
          CochainComplex.HomComplex.Cochain.ofHom (f₁ ≫ v ≫ CochainComplex.mappingCone.inr v) := by
        rw [CochainComplex.HomComplex.δ_comp _ _ (zero_add (-1)) 1 0 0 (by omega) (by omega)
          (by omega), CochainComplex.HomComplex.δ_ofHom,
          CochainComplex.HomComplex.Cochain.zero_comp, smul_zero, add_zero,
          CochainComplex.mappingCone.δ_inl]
        simp [CochainComplex.HomComplex.Cochain.ofHom_comp]
      have hδ2 : CochainComplex.HomComplex.δ (-1) 0
          ((CochainComplex.HomComplex.Cochain.ofHomotopy h).comp
            (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr v))
            (add_zero (-1))) =
          CochainComplex.HomComplex.Cochain.ofHom (u ≫ f₂ ≫ CochainComplex.mappingCone.inr v) -
            CochainComplex.HomComplex.Cochain.ofHom
              (f₁ ≫ v ≫ CochainComplex.mappingCone.inr v) := by
        rw [CochainComplex.HomComplex.δ_comp _ _ (add_zero (-1)) 0 1 0 (by omega) (by omega)
          (by omega), CochainComplex.HomComplex.δ_ofHom,
          CochainComplex.HomComplex.Cochain.comp_zero, zero_add, Int.negOnePow_zero, one_smul,
          CochainComplex.HomComplex.δ_ofHomotopy]
        simp [CochainComplex.HomComplex.Cochain.sub_comp,
          CochainComplex.HomComplex.Cochain.ofHom_comp]
      rw [CochainComplex.HomComplex.δ_add, hδ1, hδ2]
      ext p
      simp)

@[reassoc]
theorem cochainMappingConeHomotopyMap_inl_v
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (p q : ℤ) (hpq : p + (-1) = q) :
    (CochainComplex.mappingCone.inl u).v p q hpq ≫
      (cochainMappingConeHomotopyMap h).f q =
    f₁.f p ≫ (CochainComplex.mappingCone.inl v).v p q hpq +
      h.hom p q ≫ (CochainComplex.mappingCone.inr v).f q := by
  dsimp [cochainMappingConeHomotopyMap]
  rw [CochainComplex.mappingCone.inl_v_desc_f]
  simp only [CochainComplex.HomComplex.Cochain.add_v,
    CochainComplex.HomComplex.Cochain.comp_v
      (CochainComplex.HomComplex.Cochain.ofHom f₁) (CochainComplex.mappingCone.inl v)
      (zero_add (-1)) p p q (add_zero p) hpq,
    CochainComplex.HomComplex.Cochain.comp_v
      (CochainComplex.HomComplex.Cochain.ofHomotopy h)
      (CochainComplex.HomComplex.Cochain.ofHom (CochainComplex.mappingCone.inr v))
      (add_zero (-1)) p q q hpq (add_zero q),
    CochainComplex.HomComplex.Cochain.ofHom_v]
  rfl

@[reassoc]
theorem cochainMappingConeHomotopyMap_inr_f
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inr u).f n ≫ (cochainMappingConeHomotopyMap h).f n =
      f₂.f n ≫ (CochainComplex.mappingCone.inr v).f n := by
  dsimp [cochainMappingConeHomotopyMap]
  rw [CochainComplex.mappingCone.inr_f_desc_f]
  rfl

theorem cochainMappingConeHomotopyMap_inr
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) :
    CochainComplex.mappingCone.inr u ≫ cochainMappingConeHomotopyMap h =
      f₂ ≫ CochainComplex.mappingCone.inr v := by
  ext n
  exact cochainMappingConeHomotopyMap_inr_f h n

/-! ### Iterated mapping-cone swap isomorphism for homotopy-commutative squares -/

/-- Forward degree-`n` map between the two iterated mapping cones of a homotopy-commutative square
`h : Homotopy (u ≫ f₂) (f₁ ≫ v)`, negating the top-left `K₁^{n+2}` summand and preserving the
other three summands. -/
private def doubleMappingConeHomotopySwapX
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h)).X n ⟶
      (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h.symm)).X n :=
  let Φ := cochainMappingConeHomotopyMap h
  let Ψ := cochainMappingConeHomotopyMap h.symm
  let a₁ := (CochainComplex.mappingCone.fst Φ).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.fst u).1.v (n + 1) (n + 2) (by omega)
  let a₂ := (CochainComplex.mappingCone.fst Φ).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.snd u).v (n + 1) (n + 1) (add_zero (n + 1))
  let a₃ := (CochainComplex.mappingCone.snd Φ).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.fst v).1.v n (n + 1) rfl
  let a₄ := (CochainComplex.mappingCone.snd Φ).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.snd v).v n n (add_zero n)
  (-(a₁ ≫ (CochainComplex.mappingCone.inl f₁).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl Ψ).v (n + 1) n (by omega)) +
    a₂ ≫ (CochainComplex.mappingCone.inl f₂).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr Ψ).f n +
    a₃ ≫ (CochainComplex.mappingCone.inr f₁).f (n + 1) ≫
      (CochainComplex.mappingCone.inl Ψ).v (n + 1) n (by omega) +
    a₄ ≫ (CochainComplex.mappingCone.inr f₂).f n ≫
      (CochainComplex.mappingCone.inr Ψ).f n)

@[reassoc]
private theorem doubleMappingConeHomotopySwapX_inl_inl
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
        (n + 1) n (by omega) ≫
      doubleMappingConeHomotopySwapX h n =
    -((CochainComplex.mappingCone.inl f₁).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h.symm)).v
        (n + 1) n (by omega)) := by
  simp [doubleMappingConeHomotopySwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

@[reassoc]
private theorem doubleMappingConeHomotopySwapX_inr_inl
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inr u).f (n + 1) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
        (n + 1) n (by omega) ≫
      doubleMappingConeHomotopySwapX h n =
    (CochainComplex.mappingCone.inl f₂).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h.symm)).f n := by
  simp [doubleMappingConeHomotopySwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

@[reassoc]
private theorem doubleMappingConeHomotopySwapX_inl_inr
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n ≫
      doubleMappingConeHomotopySwapX h n =
    (CochainComplex.mappingCone.inr f₁).f (n + 1) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h.symm)).v
        (n + 1) n (by omega) := by
  simp [doubleMappingConeHomotopySwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

@[reassoc]
private theorem doubleMappingConeHomotopySwapX_inr_inr
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inr v).f n ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n ≫
      doubleMappingConeHomotopySwapX h n =
    (CochainComplex.mappingCone.inr f₂).f n ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h.symm)).f n := by
  simp [doubleMappingConeHomotopySwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

private theorem doubleMappingConeHomotopy_ext_from
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) {T : C}
    {g₁ g₂ : (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h)).X n ⟶ T}
    (h1 : (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
        (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
          (n + 1) n (by omega) ≫ g₁ =
      (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
        (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
          (n + 1) n (by omega) ≫ g₂)
    (h2 : (CochainComplex.mappingCone.inr u).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
          (n + 1) n (by omega) ≫ g₁ =
      (CochainComplex.mappingCone.inr u).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
          (n + 1) n (by omega) ≫ g₂)
    (h3 : (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n ≫ g₁ =
      (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n ≫ g₂)
    (h4 : (CochainComplex.mappingCone.inr v).f n ≫
        (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n ≫ g₁ =
      (CochainComplex.mappingCone.inr v).f n ≫
        (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n ≫ g₂) :
    g₁ = g₂ := by
  apply CochainComplex.mappingCone.ext_from (cochainMappingConeHomotopyMap h) (n + 1) n rfl
  · apply CochainComplex.mappingCone.ext_from u (n + 2) (n + 1) (by omega)
    · exact h1
    · exact h2
  · apply CochainComplex.mappingCone.ext_from v (n + 1) n rfl
    · exact h3
    · exact h4

private theorem doubleMappingConeHomotopySwapX_comm
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    doubleMappingConeHomotopySwapX h n ≫
      (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h.symm)).d n (n + 1) =
    (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h)).d n (n + 1) ≫
      doubleMappingConeHomotopySwapX h (n + 1) := by
  let Φ := cochainMappingConeHomotopyMap h
  let Ψ := cochainMappingConeHomotopyMap h.symm
  apply doubleMappingConeHomotopy_ext_from h n
  · have hL : (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
        (CochainComplex.mappingCone.inl Φ).v (n + 1) n (by omega) ≫
        doubleMappingConeHomotopySwapX h n ≫ (CochainComplex.mappingCone Ψ).d n (n + 1) =
        -K₁.d (n + 2) (n + 3) ≫ (CochainComplex.mappingCone.inl f₁).v (n + 3) (n + 2) (by omega) ≫
            (CochainComplex.mappingCone.inl Ψ).v (n + 2) (n + 1) (by omega) +
          f₁.f (n + 2) ≫ (CochainComplex.mappingCone.inr f₁).f (n + 2) ≫
            (CochainComplex.mappingCone.inl Ψ).v (n + 2) (n + 1) (by omega) -
          u.f (n + 2) ≫ (CochainComplex.mappingCone.inl f₂).v (n + 2) (n + 1) (by omega) ≫
            (CochainComplex.mappingCone.inr Ψ).f (n + 1) +
          h.hom (n + 2) (n + 1) ≫ (CochainComplex.mappingCone.inr f₂).f (n + 1) ≫
            (CochainComplex.mappingCone.inr Ψ).f (n + 1) := by
      rw [doubleMappingConeHomotopySwapX_inl_inl_assoc h n, Preadditive.neg_comp,
        Category.assoc, CochainComplex.mappingCone.inl_v_d Ψ (n + 1) n (n + 2) (by omega)
          (by omega),
        Preadditive.comp_sub,
        CochainComplex.mappingCone.inl_v_d_assoc f₁ (n + 2) (n + 1) (n + 3) (by omega) (by omega),
        cochainMappingConeHomotopyMap_inl_v_assoc h.symm (n + 2) (n + 1) (by omega)]
      have hsymm : h.symm.hom (n + 2) (n + 1) = -h.hom (n + 2) (n + 1) := rfl
      rw [hsymm]
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.neg_comp, Category.assoc]
      abel
    have hR : (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
        (CochainComplex.mappingCone.inl Φ).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone Φ).d n (n + 1) ≫
        doubleMappingConeHomotopySwapX h (n + 1) =
        -K₁.d (n + 2) (n + 3) ≫ (CochainComplex.mappingCone.inl f₁).v (n + 3) (n + 2) (by omega) ≫
            (CochainComplex.mappingCone.inl Ψ).v (n + 2) (n + 1) (by omega) +
          f₁.f (n + 2) ≫ (CochainComplex.mappingCone.inr f₁).f (n + 2) ≫
            (CochainComplex.mappingCone.inl Ψ).v (n + 2) (n + 1) (by omega) -
          u.f (n + 2) ≫ (CochainComplex.mappingCone.inl f₂).v (n + 2) (n + 1) (by omega) ≫
            (CochainComplex.mappingCone.inr Ψ).f (n + 1) +
          h.hom (n + 2) (n + 1) ≫ (CochainComplex.mappingCone.inr f₂).f (n + 1) ≫
            (CochainComplex.mappingCone.inr Ψ).f (n + 1) := by
      rw [CochainComplex.mappingCone.inl_v_d_assoc Φ (n + 1) n (n + 2) (by omega) (by omega),
        Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.assoc,
        CochainComplex.mappingCone.inl_v_d_assoc u (n + 2) (n + 1) (n + 3) (by omega) (by omega),
        cochainMappingConeHomotopyMap_inl_v_assoc h (n + 2) (n + 1) (by omega)]
      have h1 := doubleMappingConeHomotopySwapX_inl_inl h (n + 1)
      have h2 := doubleMappingConeHomotopySwapX_inr_inl h (n + 1)
      have h3 := doubleMappingConeHomotopySwapX_inl_inr h (n + 1)
      have h4 := doubleMappingConeHomotopySwapX_inr_inr h (n + 1)
      have h1' : (CochainComplex.mappingCone.inl u).v (n + 3) (n + 2) (by omega) ≫
          (CochainComplex.mappingCone.inl Φ).v (n + 2) (n + 1) (by omega) ≫
          doubleMappingConeHomotopySwapX h (n + 1) =
          -((CochainComplex.mappingCone.inl f₁).v (n + 3) (n + 2) (by omega) ≫
            (CochainComplex.mappingCone.inl Ψ).v (n + 2) (n + 1) (by omega)) := by
        have aux : ∀ a b : ℤ, a = n + 1 + 2 → b = n + 1 + 1 →
            ∀ (p1 : a + -1 = b) (p2 : b + -1 = n + 1),
            (CochainComplex.mappingCone.inl u).v a b p1 ≫
              (CochainComplex.mappingCone.inl Φ).v b (n + 1) p2 ≫
              doubleMappingConeHomotopySwapX h (n + 1) =
            -((CochainComplex.mappingCone.inl f₁).v a b p1 ≫
              (CochainComplex.mappingCone.inl Ψ).v b (n + 1) p2) := by
          rintro _ _ rfl rfl _ _; exact h1
        exact aux (n + 3) (n + 2) (by omega) (by omega) _ _
      have h2' : (CochainComplex.mappingCone.inr u).f (n + 2) ≫
          (CochainComplex.mappingCone.inl Φ).v (n + 2) (n + 1) (by omega) ≫
          doubleMappingConeHomotopySwapX h (n + 1) =
          (CochainComplex.mappingCone.inl f₂).v (n + 2) (n + 1) (by omega) ≫
            (CochainComplex.mappingCone.inr Ψ).f (n + 1) := by
        have aux : ∀ b : ℤ, b = n + 1 + 1 → ∀ (p2 : b + -1 = n + 1),
            (CochainComplex.mappingCone.inr u).f b ≫
              (CochainComplex.mappingCone.inl Φ).v b (n + 1) p2 ≫
              doubleMappingConeHomotopySwapX h (n + 1) =
            (CochainComplex.mappingCone.inl f₂).v b (n + 1) p2 ≫
              (CochainComplex.mappingCone.inr Ψ).f (n + 1) := by
          rintro _ rfl _; exact h2
        exact aux (n + 2) (by omega) _
      have h3' : (CochainComplex.mappingCone.inl v).v (n + 2) (n + 1) (by omega) ≫
          (CochainComplex.mappingCone.inr Φ).f (n + 1) ≫
          doubleMappingConeHomotopySwapX h (n + 1) =
          (CochainComplex.mappingCone.inr f₁).f (n + 2) ≫
            (CochainComplex.mappingCone.inl Ψ).v (n + 2) (n + 1) (by omega) := by
        have aux : ∀ b : ℤ, b = n + 1 + 1 → ∀ (p2 : b + -1 = n + 1),
            (CochainComplex.mappingCone.inl v).v b (n + 1) p2 ≫
              (CochainComplex.mappingCone.inr Φ).f (n + 1) ≫
              doubleMappingConeHomotopySwapX h (n + 1) =
            (CochainComplex.mappingCone.inr f₁).f b ≫
              (CochainComplex.mappingCone.inl Ψ).v b (n + 1) p2 := by
          rintro _ rfl _; exact h3
        exact aux (n + 2) (by omega) _
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc]
      rw [h1', h2', h3', h4]
      simp only [Preadditive.comp_neg]
      abel
    exact hL.trans hR.symm
  · rw [doubleMappingConeHomotopySwapX_inr_inl_assoc h n,
      CochainComplex.mappingCone.inr_f_d Ψ n (n + 1),
      CochainComplex.mappingCone.inl_v_d_assoc f₂ (n + 1) n (n + 2) (by omega) (by omega),
      CochainComplex.mappingCone.inl_v_d_assoc Φ (n + 1) n (n + 2) (by omega) (by omega),
      Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.comp_sub]
    simp only [Category.assoc]
    rw [CochainComplex.mappingCone.inr_f_d_assoc u (n + 1) (n + 2),
      cochainMappingConeHomotopyMap_inr_f_assoc h (n + 1)]
    have h2' : (CochainComplex.mappingCone.inr u).f (n + 2) ≫
        (CochainComplex.mappingCone.inl Φ).v (n + 2) (n + 1) (by omega) ≫
        doubleMappingConeHomotopySwapX h (n + 1) =
        (CochainComplex.mappingCone.inl f₂).v (n + 2) (n + 1) (by omega) ≫
          (CochainComplex.mappingCone.inr Ψ).f (n + 1) := by
      have aux : ∀ b : ℤ, b = n + 1 + 1 → ∀ (p2 : b + -1 = n + 1),
          (CochainComplex.mappingCone.inr u).f b ≫
            (CochainComplex.mappingCone.inl Φ).v b (n + 1) p2 ≫
            doubleMappingConeHomotopySwapX h (n + 1) =
          (CochainComplex.mappingCone.inl f₂).v b (n + 1) p2 ≫
            (CochainComplex.mappingCone.inr Ψ).f (n + 1) := by
        rintro _ rfl _; exact doubleMappingConeHomotopySwapX_inr_inl h (n + 1)
      exact aux (n + 2) (by omega) _
    rw [h2', doubleMappingConeHomotopySwapX_inr_inr h (n + 1)]
  · rw [doubleMappingConeHomotopySwapX_inl_inr_assoc h n,
      CochainComplex.mappingCone.inl_v_d Ψ (n + 1) n (n + 2) (by omega) (by omega),
      Preadditive.comp_sub,
      CochainComplex.mappingCone.inr_f_d_assoc f₁ (n + 1) (n + 2),
      cochainMappingConeHomotopyMap_inr_f_assoc h.symm (n + 1),
      CochainComplex.mappingCone.inr_f_d_assoc Φ n (n + 1),
      CochainComplex.mappingCone.inl_v_d_assoc v (n + 1) n (n + 2) (by omega) (by omega)]
    have h3' : (CochainComplex.mappingCone.inl v).v (n + 2) (n + 1) (by omega) ≫
        (CochainComplex.mappingCone.inr Φ).f (n + 1) ≫
        doubleMappingConeHomotopySwapX h (n + 1) =
        (CochainComplex.mappingCone.inr f₁).f (n + 2) ≫
          (CochainComplex.mappingCone.inl Ψ).v (n + 2) (n + 1) (by omega) := by
      have aux : ∀ b : ℤ, b = n + 1 + 1 → ∀ (p2 : b + -1 = n + 1),
          (CochainComplex.mappingCone.inl v).v b (n + 1) p2 ≫
            (CochainComplex.mappingCone.inr Φ).f (n + 1) ≫
            doubleMappingConeHomotopySwapX h (n + 1) =
          (CochainComplex.mappingCone.inr f₁).f b ≫
            (CochainComplex.mappingCone.inl Ψ).v b (n + 1) p2 := by
        rintro _ rfl _; exact doubleMappingConeHomotopySwapX_inl_inr h (n + 1)
      exact aux (n + 2) (by omega) _
    simp only [Preadditive.sub_comp, Category.assoc]
    rw [h3', doubleMappingConeHomotopySwapX_inr_inr h (n + 1)]
  · rw [doubleMappingConeHomotopySwapX_inr_inr_assoc h n,
      CochainComplex.mappingCone.inr_f_d Ψ n (n + 1),
      CochainComplex.mappingCone.inr_f_d_assoc f₂ n (n + 1),
      CochainComplex.mappingCone.inr_f_d_assoc Φ n (n + 1),
      CochainComplex.mappingCone.inr_f_d_assoc v n (n + 1),
      doubleMappingConeHomotopySwapX_inr_inr h (n + 1)]

/-- Cochain-complex morphism between the two iterated mapping cones of a homotopy-commutative
square `h : Homotopy (u ≫ f₂) (f₁ ≫ v)`. -/
def doubleMappingConeHomotopySwapHom
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) :
    CochainComplex.mappingCone (cochainMappingConeHomotopyMap h) ⟶
      CochainComplex.mappingCone (cochainMappingConeHomotopyMap h.symm) where
  f := doubleMappingConeHomotopySwapX h
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    exact doubleMappingConeHomotopySwapX_comm h i

/-- Inverse degree-`n` map between the two iterated mapping cones of `h`. -/
private def doubleMappingConeHomotopySwapInvX
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h.symm)).X n ⟶
      (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h)).X n :=
  let Φ := cochainMappingConeHomotopyMap h
  let Ψ := cochainMappingConeHomotopyMap h.symm
  let b₁ := (CochainComplex.mappingCone.fst Ψ).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.fst f₁).1.v (n + 1) (n + 2) (by omega)
  let b₂ := (CochainComplex.mappingCone.fst Ψ).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.snd f₁).v (n + 1) (n + 1) (add_zero (n + 1))
  let b₃ := (CochainComplex.mappingCone.snd Ψ).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.fst f₂).1.v n (n + 1) rfl
  let b₄ := (CochainComplex.mappingCone.snd Ψ).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.snd f₂).v n n (add_zero n)
  (-(b₁ ≫ (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl Φ).v (n + 1) n (by omega)) +
    b₂ ≫ (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr Φ).f n +
    b₃ ≫ (CochainComplex.mappingCone.inr u).f (n + 1) ≫
      (CochainComplex.mappingCone.inl Φ).v (n + 1) n (by omega) +
    b₄ ≫ (CochainComplex.mappingCone.inr v).f n ≫
      (CochainComplex.mappingCone.inr Φ).f n)

@[reassoc]
private theorem doubleMappingConeHomotopySwapInvX_inl_inl
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inl f₁).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h.symm)).v
        (n + 1) n (by omega) ≫
      doubleMappingConeHomotopySwapInvX h n =
    -((CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
        (n + 1) n (by omega)) := by
  simp [doubleMappingConeHomotopySwapInvX, Preadditive.comp_add, Preadditive.comp_neg,
    Category.assoc]

@[reassoc]
private theorem doubleMappingConeHomotopySwapInvX_inr_inl
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inr f₁).f (n + 1) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h.symm)).v
        (n + 1) n (by omega) ≫
      doubleMappingConeHomotopySwapInvX h n =
    (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n := by
  simp [doubleMappingConeHomotopySwapInvX, Preadditive.comp_add, Preadditive.comp_neg,
    Category.assoc]

@[reassoc]
private theorem doubleMappingConeHomotopySwapInvX_inl_inr
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inl f₂).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h.symm)).f n ≫
      doubleMappingConeHomotopySwapInvX h n =
    (CochainComplex.mappingCone.inr u).f (n + 1) ≫
      (CochainComplex.mappingCone.inl (cochainMappingConeHomotopyMap h)).v
        (n + 1) n (by omega) := by
  simp [doubleMappingConeHomotopySwapInvX, Preadditive.comp_add, Preadditive.comp_neg,
    Category.assoc]

@[reassoc]
private theorem doubleMappingConeHomotopySwapInvX_inr_inr
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) (n : ℤ) :
    (CochainComplex.mappingCone.inr f₂).f n ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h.symm)).f n ≫
      doubleMappingConeHomotopySwapInvX h n =
    (CochainComplex.mappingCone.inr v).f n ≫
      (CochainComplex.mappingCone.inr (cochainMappingConeHomotopyMap h)).f n := by
  simp [doubleMappingConeHomotopySwapInvX, Preadditive.comp_add, Preadditive.comp_neg,
    Category.assoc]

/-- **Exact iterated mapping-cone swap isomorphism for homotopy-commutative squares**:
for any chain homotopy `h : Homotopy (u ≫ f₂) (f₁ ≫ v)`,
`Cone(cochainMappingConeHomotopyMap h) ≅ Cone(cochainMappingConeHomotopyMap h.symm)`. -/
def doubleMappingConeHomotopySwapIso
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u ≫ f₂) (f₁ ≫ v)) :
    CochainComplex.mappingCone (cochainMappingConeHomotopyMap h) ≅
      CochainComplex.mappingCone (cochainMappingConeHomotopyMap h.symm) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := doubleMappingConeHomotopySwapX h n
        inv := doubleMappingConeHomotopySwapInvX h n
        hom_inv_id := by
          apply doubleMappingConeHomotopy_ext_from h n
          · rw [doubleMappingConeHomotopySwapX_inl_inl_assoc h n, Preadditive.neg_comp,
              Category.assoc,
              doubleMappingConeHomotopySwapInvX_inl_inl h n, neg_neg, Category.comp_id]
          · rw [doubleMappingConeHomotopySwapX_inr_inl_assoc h n,
              doubleMappingConeHomotopySwapInvX_inl_inr h n, Category.comp_id]
          · rw [doubleMappingConeHomotopySwapX_inl_inr_assoc h n,
              doubleMappingConeHomotopySwapInvX_inr_inl h n, Category.comp_id]
          · rw [doubleMappingConeHomotopySwapX_inr_inr_assoc h n,
              doubleMappingConeHomotopySwapInvX_inr_inr h n, Category.comp_id]
        inv_hom_id := by
          apply doubleMappingConeHomotopy_ext_from h.symm n
          · rw [doubleMappingConeHomotopySwapInvX_inl_inl_assoc h n, Preadditive.neg_comp,
              Category.assoc,
              doubleMappingConeHomotopySwapX_inl_inl h n, neg_neg, Category.comp_id]
          · rw [doubleMappingConeHomotopySwapInvX_inr_inl_assoc h n,
              doubleMappingConeHomotopySwapX_inl_inr h n, Category.comp_id]
          · rw [doubleMappingConeHomotopySwapInvX_inl_inr_assoc h n,
              doubleMappingConeHomotopySwapX_inr_inl h n, Category.comp_id]
          · rw [doubleMappingConeHomotopySwapInvX_inr_inr_assoc h n,
              doubleMappingConeHomotopySwapX_inr_inr h n, Category.comp_id] })
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      exact doubleMappingConeHomotopySwapX_comm h i)

end HomotopyMappingCone

/-! ### Closure of `CorrectedWeakEquivalence` under homotopy-commutative cones, pullbacks,
and pushouts -/

section DirectDGHomotopyInvariance

open DrinfeldWord

private local instance : HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- Mapping-cone morphism in `ComplexCategory` induced by a homotopy-commutative square
`h : Homotopy (u.hom ≫ f₂.hom) (f₁.hom ≫ v.hom)`. -/
def dgMappingConeHomotopyMap
    {K₁ L₁ K₂ L₂ : ComplexCategory}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u.hom ≫ f₂.hom) (f₁.hom ≫ v.hom)) :
    dgMappingConeObject u ⟶ dgMappingConeObject v :=
  ObjectProperty.homMk (cochainMappingConeHomotopyMap h)

/-- **`CorrectedWeakEquivalence` is closed under homotopy-commutative mapping cones**:
if `f₁` and `f₂` are `CorrectedWeakEquivalence`s in a homotopy-commutative square
`h : Homotopy (u.hom ≫ f₂.hom) (f₁.hom ≫ v.hom)`, then `dgMappingConeHomotopyMap h` is a
`CorrectedWeakEquivalence`. -/
theorem correctedWeakEquivalence_dgMappingConeHomotopyMap
    {K₁ L₁ K₂ L₂ : ComplexCategory}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u.hom ≫ f₂.hom) (f₁.hom ≫ v.hom))
    (hL : CorrectedWeakEquivalence f₁)
    (hR : CorrectedWeakEquivalence f₂) :
    CorrectedWeakEquivalence (dgMappingConeHomotopyMap h) := by
  change exactAcyclicWithCycles MetrizableLCA.{0}
    (CochainComplex.mappingCone (cochainMappingConeHomotopyMap h))
  exact exactAcyclicWithCycles_of_iso MetrizableLCA.{0}
    (doubleMappingConeHomotopySwapIso h).symm
    (MetrizableLCA.exactAcyclicWithCycles_mappingCone
      (cochainMappingConeHomotopyMap h.symm) hL hR)

/-- Mapping-cocone morphism in `ComplexCategory` induced by a homotopy-commutative square
`h : Homotopy (u.hom ≫ f₂.hom) (f₁.hom ≫ v.hom)`. -/
def dgMappingCoconeHomotopyMap
    {K₁ L₁ K₂ L₂ : ComplexCategory}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u.hom ≫ f₂.hom) (f₁.hom ≫ v.hom)) :
    dgEnrichedShiftObject (dgMappingConeObject u) (-1) ⟶
      dgEnrichedShiftObject (dgMappingConeObject v) (-1) :=
  ObjectProperty.homMk
    ((shiftFunctor (CochainComplex MetrizableLCA.{0} ℤ) (-1 : ℤ)).map
      (dgMappingConeHomotopyMap h).hom)

/-- **`CorrectedWeakEquivalence` is closed under homotopy-commutative mapping cocones**. -/
theorem correctedWeakEquivalence_dgMappingCoconeHomotopyMap
    {K₁ L₁ K₂ L₂ : ComplexCategory}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (h : Homotopy (u.hom ≫ f₂.hom) (f₁.hom ≫ v.hom))
    (hL : CorrectedWeakEquivalence f₁)
    (hR : CorrectedWeakEquivalence f₂) :
    CorrectedWeakEquivalence (dgMappingCoconeHomotopyMap h) := by
  have hcone : CorrectedWeakEquivalence (dgMappingConeHomotopyMap h) :=
    correctedWeakEquivalence_dgMappingConeHomotopyMap h hL hR
  exact (exactAcyclicWithCycles_mappingCone_shift_iff MetrizableLCA.{0}
    (dgMappingConeHomotopyMap h).hom (-1)).2 hcone

/-- Chain homotopy between `dgCospanPullbackMorphism f g ≫ w` and
`biprod.map u v ≫ dgCospanPullbackMorphism f' g'` assembled from cospan homotopies
`hf : Homotopy (f.hom ≫ w.hom) (u.hom ≫ f'.hom)` and
`hg : Homotopy (g.hom ≫ w.hom) (v.hom ≫ g'.hom)`. -/
def dgCospanPullbackMorphismHomotopy
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ w.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (v.hom ≫ g'.hom)) :
    Homotopy ((dgCospanPullbackMorphism f g).hom ≫ w.hom)
      ((Limits.biprod.map u v).hom ≫ (dgCospanPullbackMorphism f' g').hom) where
  hom i j :=
    (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f i ≫ hf.hom i j -
      (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f i ≫ hg.hom i j
  zero i j hij := by
    rw [hf.zero i j hij, hg.zero i j hij]
    simp
  comm i := by
    have hι : ∀ {A B C' : ComplexCategory} (a : A ⟶ C') (b : B ⟶ C'),
        (Limits.biprod.desc a b).hom =
          (Limits.biprod.fst : Limits.biprod A B ⟶ A).hom ≫ a.hom +
            (Limits.biprod.snd : Limits.biprod A B ⟶ B).hom ≫ b.hom := by
      intro A B C' a b
      have hdesc : Limits.biprod.desc a b =
          Limits.biprod.fst ≫ a + Limits.biprod.snd ≫ b := by
        apply Limits.biprod.hom_ext' <;> simp
      exact congrArg (·.hom) hdesc
    have hfst : ∀ k l : ℤ,
        (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f k ≫ X.obj.d k l =
          (Limits.biprod X Y).obj.d k l ≫
            (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f l :=
      fun k l ↦ (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.comm k l
    have hsnd : ∀ k l : ℤ,
        (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f k ≫ Y.obj.d k l =
          (Limits.biprod X Y).obj.d k l ≫
            (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f l :=
      fun k l ↦ (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.comm k l
    have hcf := hf.comm i
    have hcg := hg.comm i
    have hrel1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hrel0 : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
    rw [dNext_eq _ hrel1, prevD_eq _ hrel0] at hcf hcg ⊢
    have hL : ((dgCospanPullbackMorphism f g).hom ≫ w.hom).f i =
        (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f i ≫ (f.hom ≫ w.hom).f i -
          (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f i ≫ (g.hom ≫ w.hom).f i := by
      change (dgCospanPullbackMorphism f g).hom.f i ≫ w.hom.f i = _
      dsimp only [dgCospanPullbackMorphism]
      rw [hι f (-g)]
      change ((Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f i ≫ f.hom.f i +
          (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f i ≫ (-g.hom.f i)) ≫ w.hom.f i = _
      simp [Preadditive.add_comp, Category.assoc, sub_eq_add_neg]
    have hR : ((Limits.biprod.map u v).hom ≫ (dgCospanPullbackMorphism f' g').hom).f i =
        (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f i ≫ (u.hom ≫ f'.hom).f i -
          (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f i ≫ (v.hom ≫ g'.hom).f i := by
      have hcomp : Limits.biprod.map u v ≫ dgCospanPullbackMorphism f' g' =
          Limits.biprod.desc (u ≫ f') (-(v ≫ g')) := by
        apply Limits.biprod.hom_ext' <;> simp [dgCospanPullbackMorphism]
      have hcomp' := congrArg (fun k ↦ k.hom.f i) hcomp
      change (Limits.biprod.map u v ≫ dgCospanPullbackMorphism f' g').hom.f i = _
      rw [hcomp', hι (u ≫ f') (-(v ≫ g'))]
      change (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f i ≫ (u ≫ f').hom.f i +
          (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f i ≫ (-(v ≫ g').hom.f i) = _
      simp [sub_eq_add_neg]
    rw [hL, hR, hcf, hcg]
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp,
      Category.assoc]
    have hfst' : (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f i ≫
        X.obj.d i (i + 1) ≫ hf.hom (i + 1) i =
        (Limits.biprod X Y).obj.d i (i + 1) ≫
          (Limits.biprod.fst : Limits.biprod X Y ⟶ X).hom.f (i + 1) ≫ hf.hom (i + 1) i := by
      rw [← Category.assoc, hfst i (i + 1), Category.assoc]
    have hsnd' : (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f i ≫
        Y.obj.d i (i + 1) ≫ hg.hom (i + 1) i =
        (Limits.biprod X Y).obj.d i (i + 1) ≫
          (Limits.biprod.snd : Limits.biprod X Y ⟶ Y).hom.f (i + 1) ≫ hg.hom (i + 1) i := by
      rw [← Category.assoc, hsnd i (i + 1), Category.assoc]
    rw [hfst', hsnd']
    abel

/-- Cospan-pullback morphism induced by a homotopy-commutative morphism of cospans
`(u, v, w, hf, hg)` in `ComplexCategory`. -/
def dgCospanPullbackHomotopyMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ w.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (v.hom ≫ g'.hom)) :
    dgCospanPullbackObject f g ⟶ dgCospanPullbackObject f' g' :=
  dgMappingCoconeHomotopyMap (dgCospanPullbackMorphismHomotopy u v w hf hg)

/-- **Homotopy invariance of direct-DG cospan pullbacks**: if `u, v, w` are
`CorrectedWeakEquivalence`s in a homotopy-commutative morphism of cospans `(f, g) ⟶ (f', g')`,
then `dgCospanPullbackHomotopyMap u v w hf hg` is a `CorrectedWeakEquivalence`. -/
theorem correctedWeakEquivalence_dgCospanPullbackHomotopyMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ w.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (v.hom ≫ g'.hom))
    (hu : CorrectedWeakEquivalence u)
    (hv : CorrectedWeakEquivalence v)
    (hw : CorrectedWeakEquivalence w) :
    CorrectedWeakEquivalence (dgCospanPullbackHomotopyMap u v w hf hg) :=
  correctedWeakEquivalence_dgMappingCoconeHomotopyMap
    (dgCospanPullbackMorphismHomotopy u v w hf hg)
    (correctedWeakEquivalence_biprodMap hu hv) hw

/-- Chain homotopy between `dgSpanPushoutMorphism f g ≫ biprod.map v w` and
`u ≫ dgSpanPushoutMorphism f' g'` assembled from span homotopies
`hf : Homotopy (f.hom ≫ v.hom) (u.hom ≫ f'.hom)` and
`hg : Homotopy (g.hom ≫ w.hom) (u.hom ≫ g'.hom)`. -/
def dgSpanPushoutMorphismHomotopy
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ v.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (u.hom ≫ g'.hom)) :
    Homotopy ((dgSpanPushoutMorphism f g).hom ≫ (Limits.biprod.map v w).hom)
      (u.hom ≫ (dgSpanPushoutMorphism f' g').hom) where
  hom i j :=
    hf.hom i j ≫ (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.f j -
      hg.hom i j ≫ (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.f j
  zero i j hij := by
    rw [hf.zero i j hij, hg.zero i j hij]
    simp
  comm i := by
    have hι : ∀ {A B C' : ComplexCategory} (a : A ⟶ B) (b : A ⟶ C'),
        (Limits.biprod.lift a b).hom =
          a.hom ≫ (Limits.biprod.inl : B ⟶ Limits.biprod B C').hom +
            b.hom ≫ (Limits.biprod.inr : C' ⟶ Limits.biprod B C').hom := by
      intro A B C' a b
      have hlift : Limits.biprod.lift a b =
          a ≫ Limits.biprod.inl + b ≫ Limits.biprod.inr := by
        apply Limits.biprod.hom_ext <;> simp
      exact congrArg (·.hom) hlift
    have hinl : ∀ k l : ℤ,
        (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.f k ≫
            (Limits.biprod Y' Z').obj.d k l =
          Y'.obj.d k l ≫
            (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.f l :=
      fun k l ↦ (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.comm k l
    have hinr : ∀ k l : ℤ,
        (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.f k ≫
            (Limits.biprod Y' Z').obj.d k l =
          Z'.obj.d k l ≫
            (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.f l :=
      fun k l ↦ (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.comm k l
    have hcf := hf.comm i
    have hcg := hg.comm i
    have hrel1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hrel0 : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
    rw [dNext_eq _ hrel1, prevD_eq _ hrel0] at hcf hcg ⊢
    have hL : ((dgSpanPushoutMorphism f g).hom ≫ (Limits.biprod.map v w).hom).f i =
        (f.hom ≫ v.hom).f i ≫ (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.f i -
          (g.hom ≫ w.hom).f i ≫ (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.f i := by
      have hcomp : dgSpanPushoutMorphism f g ≫ Limits.biprod.map v w =
          Limits.biprod.lift (f ≫ v) (-(g ≫ w)) := by
        apply Limits.biprod.hom_ext <;> simp [dgSpanPushoutMorphism]
      have hcomp' := congrArg (fun k ↦ k.hom.f i) hcomp
      change (dgSpanPushoutMorphism f g ≫ Limits.biprod.map v w).hom.f i = _
      rw [hcomp', hι (f ≫ v) (-(g ≫ w))]
      change (f ≫ v).hom.f i ≫ (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.f i +
          (-(g ≫ w).hom.f i) ≫ (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.f i = _
      simp [sub_eq_add_neg]
    have hR : (u.hom ≫ (dgSpanPushoutMorphism f' g').hom).f i =
        (u.hom ≫ f'.hom).f i ≫ (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.f i -
          (u.hom ≫ g'.hom).f i ≫ (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.f i := by
      have hcomp : u ≫ dgSpanPushoutMorphism f' g' =
          Limits.biprod.lift (u ≫ f') (-(u ≫ g')) := by
        apply Limits.biprod.hom_ext <;> simp [dgSpanPushoutMorphism]
      have hcomp' := congrArg (fun k ↦ k.hom.f i) hcomp
      change (u ≫ dgSpanPushoutMorphism f' g').hom.f i = _
      rw [hcomp', hι (u ≫ f') (-(u ≫ g'))]
      change (u ≫ f').hom.f i ≫ (Limits.biprod.inl : Y' ⟶ Limits.biprod Y' Z').hom.f i +
          (-(u ≫ g').hom.f i) ≫ (Limits.biprod.inr : Z' ⟶ Limits.biprod Y' Z').hom.f i = _
      simp [sub_eq_add_neg]
    rw [hL, hR, hcf, hcg]
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_sub,
      Category.assoc]
    rw [hinl (i - 1) i, hinr (i - 1) i]
    abel

/-- Span-pushout morphism induced by a homotopy-commutative morphism of spans
`(u, v, w, hf, hg)` in `ComplexCategory`. -/
def dgSpanPushoutHomotopyMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ v.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (u.hom ≫ g'.hom)) :
    dgSpanPushoutObject f g ⟶ dgSpanPushoutObject f' g' :=
  dgMappingConeHomotopyMap (dgSpanPushoutMorphismHomotopy u v w hf hg)

/-- **Homotopy invariance of direct-DG span pushouts**: if `u, v, w` are
`CorrectedWeakEquivalence`s in a homotopy-commutative morphism of spans `(f, g) ⟶ (f', g')`,
then `dgSpanPushoutHomotopyMap u v w hf hg` is a `CorrectedWeakEquivalence`. -/
theorem correctedWeakEquivalence_dgSpanPushoutHomotopyMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ v.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (u.hom ≫ g'.hom))
    (hu : CorrectedWeakEquivalence u)
    (hv : CorrectedWeakEquivalence v)
    (hw : CorrectedWeakEquivalence w) :
    CorrectedWeakEquivalence (dgSpanPushoutHomotopyMap u v w hf hg) :=
  correctedWeakEquivalence_dgMappingConeHomotopyMap
    (dgSpanPushoutMorphismHomotopy u v w hf hg) hu
    (correctedWeakEquivalence_biprodMap hv hw)

/-- **Equality of generated and raw corrected weak equivalences**: since
`CorrectedWeakEquivalence` contains all identities (`boundedExactWeakEquivalenceWithCycles_id`)
and satisfies 2-of-3 under homotopy-equivalence invariance of `exactAcyclicWithCycles`
(`correctedWeakEquivalence_hasTwoOutOfThreeProperty`), its multiplicative closure
`GeneratedWeakEquivalence` coincides with `CorrectedWeakEquivalence`. -/
theorem generatedWeakEquivalence_eq_correctedWeakEquivalence
    (hIso : (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsClosedUnderIsomorphisms) :
    GeneratedWeakEquivalence = CorrectedWeakEquivalence := by
  apply le_antisymm _ correctedWeakEquivalence_le_generated
  have h23 : CorrectedWeakEquivalence.HasTwoOutOfThreeProperty :=
    correctedWeakEquivalence_hasTwoOutOfThreeProperty hIso
  have : CorrectedWeakEquivalence.IsStableUnderComposition := ⟨fun _ _ hf hg ↦ h23.comp_mem _ _ hf hg⟩
  have : CorrectedWeakEquivalence.IsMultiplicative := ⟨⟩
  exact (MorphismProperty.multiplicativeClosure_le_iff _ _).2 le_rfl

/-- Localized `EdgeIsEquivalence` for `dgCospanPullbackHomotopyMap` in
`directDGEquivalenceForcingQCat`. -/
theorem directDG_cospanPullbackHomotopyMap_localizedIsEquivalence
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ w.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (v.hom ≫ g'.hom))
    (hu : CorrectedWeakEquivalence u)
    (hv : CorrectedWeakEquivalence v)
    (hw : CorrectedWeakEquivalence w) :
    EdgeIsEquivalence
      ((CategoryTheory.nerve.edgeMk (dgCospanPullbackHomotopyMap u v w hf hg)).map
        metrizableComplexNerveToLocalizedDirectDGQCat) := by
  exact metrizableComplexNerveToLocalizedDirectDGQCat_generatedIsEquivalence
    (dgCospanPullbackHomotopyMap u v w hf hg)
    (correctedWeakEquivalence_le_generated _
      (correctedWeakEquivalence_dgCospanPullbackHomotopyMap u v w hf hg hu hv hw))

/-- Localized `EdgeIsEquivalence` for `dgSpanPushoutHomotopyMap` in
`directDGEquivalenceForcingQCat`. -/
theorem directDG_spanPushoutHomotopyMap_localizedIsEquivalence
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : Homotopy (f.hom ≫ v.hom) (u.hom ≫ f'.hom))
    (hg : Homotopy (g.hom ≫ w.hom) (u.hom ≫ g'.hom))
    (hu : CorrectedWeakEquivalence u)
    (hv : CorrectedWeakEquivalence v)
    (hw : CorrectedWeakEquivalence w) :
    EdgeIsEquivalence
      ((CategoryTheory.nerve.edgeMk (dgSpanPushoutHomotopyMap u v w hf hg)).map
        metrizableComplexNerveToLocalizedDirectDGQCat) := by
  exact metrizableComplexNerveToLocalizedDirectDGQCat_generatedIsEquivalence
    (dgSpanPushoutHomotopyMap u v w hf hg)
    (correctedWeakEquivalence_le_generated _
      (correctedWeakEquivalence_dgSpanPushoutHomotopyMap u v w hf hg hu hv hw))

end DirectDGHomotopyInvariance

end MetrizableBoundedComplexes

/-! ## Section 1B: Pointwise Reduction for Pullback and Pushout Kan-Extension Invariance -/

universe u

section KanExtensionPointwiseReduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory Simplicial MonoidalCategory

attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

/-- The initial vertex `(0, 0)` of `SquareShape.{u}`. -/
def squareShapeVertex00 : SquareShape.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (C := SquareIndex.{u}) (ULift.up ((0 : Fin 2), (0 : Fin 2)))

/-- The terminal vertex `(1, 1)` of `SquareShape.{u}`. -/
def squareShapeVertex11 : SquareShape.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (C := SquareIndex.{u}) (ULift.up ((1 : Fin 2), (1 : Fin 2)))

private lemma squareShape_vertex_eq_or_mem_pullbackCorner (k : SquareShape.{u} _⦋0⦌) :
    k = squareShapeVertex00.{u} ∨
      ∃ c : PullbackCornerShape.{u} _⦋0⦌,
        pullbackCornerInclusion.app (op ⦋0⦌) c = k := by
  rcases h : k.obj 0 with ⟨⟨a, b⟩⟩
  fin_cases a <;> fin_cases b
  · left
    apply ComposableArrows.ext₀
    simpa [squareShapeVertex00] using h
  · right
    refine ⟨ComposableArrows.mk₀ (C := PullbackCornerIndex.{u}) (ULift.up WalkingCospan.right), ?_⟩
    apply ComposableArrows.ext₀
    change ULift.up ((0 : Fin 2), (1 : Fin 2)) = k.obj 0
    exact h.symm
  · right
    refine ⟨ComposableArrows.mk₀ (C := PullbackCornerIndex.{u}) (ULift.up WalkingCospan.left), ?_⟩
    apply ComposableArrows.ext₀
    change ULift.up ((1 : Fin 2), (0 : Fin 2)) = k.obj 0
    exact h.symm
  · right
    refine ⟨ComposableArrows.mk₀ (C := PullbackCornerIndex.{u}) (ULift.up WalkingCospan.one), ?_⟩
    apply ComposableArrows.ext₀
    change ULift.up ((1 : Fin 2), (1 : Fin 2)) = k.obj 0
    exact h.symm

private lemma squareShape_vertex_eq_or_mem_pushoutCorner (k : SquareShape.{u} _⦋0⦌) :
    k = squareShapeVertex11.{u} ∨
      ∃ c : PushoutCornerShape.{u} _⦋0⦌,
        pushoutCornerInclusion.app (op ⦋0⦌) c = k := by
  rcases h : k.obj 0 with ⟨⟨a, b⟩⟩
  fin_cases a <;> fin_cases b
  · right
    refine ⟨ComposableArrows.mk₀ (C := PushoutCornerIndex.{u}) (ULift.up WalkingSpan.zero), ?_⟩
    apply ComposableArrows.ext₀
    change ULift.up ((0 : Fin 2), (0 : Fin 2)) = k.obj 0
    exact h.symm
  · right
    refine ⟨ComposableArrows.mk₀ (C := PushoutCornerIndex.{u}) (ULift.up WalkingSpan.right), ?_⟩
    apply ComposableArrows.ext₀
    change ULift.up ((0 : Fin 2), (1 : Fin 2)) = k.obj 0
    exact h.symm
  · right
    refine ⟨ComposableArrows.mk₀ (C := PushoutCornerIndex.{u}) (ULift.up WalkingSpan.left), ?_⟩
    apply ComposableArrows.ext₀
    change ULift.up ((1 : Fin 2), (0 : Fin 2)) = k.obj 0
    exact h.symm
  · left
    apply ComposableArrows.ext₀
    simpa [squareShapeVertex11] using h

private lemma edgeIsEquivalence_of_edge_eq_vert {X : SSet.{u}} {a b c d : X _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h₂ : EdgeIsEquivalence e₂) (heq : e₁.edge = e₂.edge) : EdgeIsEquivalence e₁ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, heq]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, heq]
  subst ha; subst hb
  exact (SSet.Edge.ext heq) ▸ h₂

private lemma edgeIsEquivalence_of_twoIso {X Y : SSet.QCat.{u}}
    {F G : X ⟶ Y}
    (eIso :
      letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
      F ≅ G)
    (a : X.obj _⦋1⦌)
    (hF : EdgeIsEquivalence ((SSet.Edge.mk' a).map F.hom)) :
    EdgeIsEquivalence ((SSet.Edge.mk' a).map G.hom) := by
  have _ : SSet.Quasicategory X.obj := X.property
  have _ : SSet.Quasicategory Y.obj := Y.property
  let _ : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  let ec := internalHomEdgeOfTwoIso eIso
  have hec : EdgeIsEquivalence ec := internalHomEdgeOfTwoIso_isEquivalence eIso
  let W : EdgeMarking X.obj :=
    { marked := fun s ↦ s = a ∨ ∃ v, s = (SSet.Edge.id v).edge
      id_marked := fun v ↦ Or.inr ⟨v, rfl⟩ }
  have hF_inv : InvertsMarkedEdges W F.hom := by
    intro s hs
    rcases hs with rfl | ⟨v, rfl⟩
    · exact hF
    · have hmap := congrArg SSet.Edge.edge (SSet.Edge.map_id v F.hom)
      exact edgeIsEquivalence_of_edge_eq_vert (edgeIsEquivalence_id (F.hom.app (op ⦋0⦌) v)) hmap
  have hrep := invertsMarkedEdges_isReplete W Y ec hec
  have hF_v : InvertsMarkedEdges W
      (internalHomVertexMap X.obj Y.obj
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' F.hom))) := by
    simpa [internalHomVertexMap, MonoidalClosed.uncurry'_curry', Equiv.symm_apply_apply] using hF_inv
  have hG_v := hrep.1 hF_v
  have hG_inv : InvertsMarkedEdges W G.hom := by
    simpa [internalHomVertexMap, MonoidalClosed.uncurry'_curry', Equiv.symm_apply_apply] using hG_v
  exact hG_inv a (Or.inl rfl)

/-- **Single-vertex reduction for pullback Kan-extension marked-edge invariance**:
if a right Kan extension `R : Fun(PullbackCornerShape, A) ⟶ Fun(SquareShape, A)` satisfies
`R ≫ pullbackRestriction A ≅ 𝟙` and `ell : A ⟶ L` inverts `W`, then
`R ≫ functorQCatPostcomp SquareShape ell` inverts `pointwiseEdgeMarking PullbackCornerShape W`
as soon as its evaluation at the single initial vertex `(0, 0)` sends every marked edge to an
equivalence in `L`. -/
theorem pullbackKanExtension_invertsMarkedEdges_of_vertexZero
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom)
    (R :
      functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶
        functorQCat SquareShape.{u} A
          (canonicalFunctorQuasicategory SquareShape.{u} A))
    (eCounit :
      letI : Category
          (functorQCat PullbackCornerShape.{u} A
              (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶
            functorQCat PullbackCornerShape.{u} A
              (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)) :=
        SSet.QCat.bicategory.homCategory _ _
      R ≫ pullbackRestriction A
          (canonicalFunctorQuasicategory SquareShape.{u} A)
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ≅
        𝟙 _)
    (h00 : ∀ e : (functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋1⦌,
      (pointwiseEdgeMarking PullbackCornerShape.{u} W).marked e →
        EdgeIsEquivalence
          ((SSet.Edge.mk' e).map
            ((R ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
              internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex00.{u}))) :
    InvertsMarkedEdges (pointwiseEdgeMarking PullbackCornerShape.{u} W)
      (R ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  let _ (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  intro e he
  refine internalHomPointwiseEquivalence_general
    ((SSet.Edge.mk' e).map
      (R ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom) (fun k ↦ ?_)
  have hEvalEq : ∀ (k : SquareShape.{u} _⦋0⦌),
      SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm
            (((SSet.Edge.mk' e).map
              (R ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom).edge) ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj k) =
      ((SSet.Edge.mk' e).map
        ((R ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj k)).edge := by
    intro k'
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rcases squareShape_vertex_eq_or_mem_pullbackCorner k with rfl | ⟨c, rfl⟩
  · exact edgeIsEquivalence_of_edge_eq_vert (h00 e he) (hEvalEq squareShapeVertex00.{u})
  · -- At a corner vertex `pullbackCornerInclusion(c)`, factor through `R ≫ pullbackRestriction ≅ 𝟙`.
    let evCorner :
        functorQCat PullbackCornerShape.{u} A
            (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶ L :=
      ObjectProperty.homMk
        (internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj c ≫ ell.hom)
    have hFactor :
        (R ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj
            (pullbackCornerInclusion.app (op ⦋0⦌) c) =
        (R ≫ pullbackRestriction A
            (canonicalFunctorQuasicategory SquareShape.{u} A)
            (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ≫ evCorner).hom := by
      change R.hom ≫ ((ihom SquareShape.{u}).map ell.hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj
            (pullbackCornerInclusion.app (op ⦋0⦌) c)) =
        R.hom ≫ (internalHomPrecomp pullbackCornerInclusion A.obj ≫
          internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj c ≫ ell.hom)
      rw [internalHomEvaluationAtVertex_comp_map,
        ← Category.assoc (internalHomPrecomp pullbackCornerInclusion A.obj),
        internalHomPrecomp_comp_evaluationAtVertex]
    have hIso :
        evCorner ≅
          (R ≫ pullbackRestriction A
            (canonicalFunctorQuasicategory SquareShape.{u} A)
            (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ≫ evCorner) :=
      (Bicategory.leftUnitor evCorner).symm ≪≫
        Bicategory.whiskerRightIso eCounit.symm evCorner ≪≫
        Bicategory.associator _ _ _
    have hCornerEq : EdgeIsEquivalence ((SSet.Edge.mk' e).map evCorner.hom) := by
      have hEc : W.marked ((internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj c).app
          (op ⦋1⦌) e) := he c
      have hInv := hEll _ hEc
      exact edgeIsEquivalence_of_edge_eq_vert hInv rfl
    have hMoved := edgeIsEquivalence_of_twoIso hIso e hCornerEq
    refine edgeIsEquivalence_of_edge_eq_vert ?_ (hEvalEq _)
    exact edgeIsEquivalence_of_edge_eq_vert hMoved
      (congrArg (fun m ↦ m.app (op ⦋1⦌) e) hFactor)

/-- **Single-vertex reduction for pushout Kan-extension marked-edge invariance**:
if a left Kan extension `L_kan : Fun(PushoutCornerShape, A) ⟶ Fun(SquareShape, A)` satisfies
`𝟙 ≅ L_kan ≫ pushoutRestriction A` and `ell : A ⟶ L` inverts `W`, then
`L_kan ≫ functorQCatPostcomp SquareShape ell` inverts `pointwiseEdgeMarking PushoutCornerShape W`
as soon as its evaluation at the single terminal vertex `(1, 1)` sends every marked edge to an
equivalence in `L`. -/
theorem pushoutKanExtension_invertsMarkedEdges_of_vertexOne
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom)
    (L_kan :
      functorQCat PushoutCornerShape.{u} A
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) ⟶
        functorQCat SquareShape.{u} A
          (canonicalFunctorQuasicategory SquareShape.{u} A))
    (eUnit :
      letI : Category
          (functorQCat PushoutCornerShape.{u} A
              (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) ⟶
            functorQCat PushoutCornerShape.{u} A
              (canonicalFunctorQuasicategory PushoutCornerShape.{u} A)) :=
        SSet.QCat.bicategory.homCategory _ _
      𝟙 _ ≅
        L_kan ≫ pushoutRestriction A
          (canonicalFunctorQuasicategory SquareShape.{u} A)
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} A))
    (h11 : ∀ e : (functorQCat PushoutCornerShape.{u} A
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} A)).obj _⦋1⦌,
      (pointwiseEdgeMarking PushoutCornerShape.{u} W).marked e →
        EdgeIsEquivalence
          ((SSet.Edge.mk' e).map
            ((L_kan ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
              internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex11.{u}))) :
    InvertsMarkedEdges (pointwiseEdgeMarking PushoutCornerShape.{u} W)
      (L_kan ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  let _ (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  intro e he
  refine internalHomPointwiseEquivalence_general
    ((SSet.Edge.mk' e).map
      (L_kan ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom) (fun k ↦ ?_)
  have hEvalEq : ∀ (k : SquareShape.{u} _⦋0⦌),
      SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm
            (((SSet.Edge.mk' e).map
              (L_kan ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom).edge) ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj k) =
      ((SSet.Edge.mk' e).map
        ((L_kan ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj k)).edge := by
    intro k'
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rcases squareShape_vertex_eq_or_mem_pushoutCorner k with rfl | ⟨c, rfl⟩
  · exact edgeIsEquivalence_of_edge_eq_vert (h11 e he) (hEvalEq squareShapeVertex11.{u})
  · let evCorner :
        functorQCat PushoutCornerShape.{u} A
            (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) ⟶ L :=
      ObjectProperty.homMk
        (internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj c ≫ ell.hom)
    have hFactor :
        (L_kan ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj
            (pushoutCornerInclusion.app (op ⦋0⦌) c) =
        (L_kan ≫ pushoutRestriction A
            (canonicalFunctorQuasicategory SquareShape.{u} A)
            (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) ≫ evCorner).hom := by
      change L_kan.hom ≫ ((ihom SquareShape.{u}).map ell.hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj
            (pushoutCornerInclusion.app (op ⦋0⦌) c)) =
        L_kan.hom ≫ (internalHomPrecomp pushoutCornerInclusion A.obj ≫
          internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj c ≫ ell.hom)
      rw [internalHomEvaluationAtVertex_comp_map,
        ← Category.assoc (internalHomPrecomp pushoutCornerInclusion A.obj),
        internalHomPrecomp_comp_evaluationAtVertex]
    have hIso :
        evCorner ≅
          (L_kan ≫ pushoutRestriction A
            (canonicalFunctorQuasicategory SquareShape.{u} A)
            (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) ≫ evCorner) :=
      (Bicategory.leftUnitor evCorner).symm ≪≫
        Bicategory.whiskerRightIso eUnit evCorner ≪≫
        Bicategory.associator _ _ _
    have hCornerEq : EdgeIsEquivalence ((SSet.Edge.mk' e).map evCorner.hom) := by
      have hEc : W.marked ((internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj c).app
          (op ⦋1⦌) e) := he c
      have hInv := hEll _ hEc
      exact edgeIsEquivalence_of_edge_eq_vert hInv rfl
    have hMoved := edgeIsEquivalence_of_twoIso hIso e hCornerEq
    refine edgeIsEquivalence_of_edge_eq_vert ?_ (hEvalEq _)
    exact edgeIsEquivalence_of_edge_eq_vert hMoved
      (congrArg (fun m ↦ m.app (op ⦋1⦌) e) hFactor)

private lemma sset_map_δ_naturality {X Y : SSet.{u}} (φ : X ⟶ Y) {n : ℕ}
    (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    Y.δ i (φ.app (op ⦋n + 1⦌) x) = φ.app (op ⦋n⦌) (X.δ i x) :=
  (ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ i).op) x).symm

private lemma internalHom_arrow_eval_face {Q : SSet.QCat.{u}}
    (s : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) (i j : Fin 2) :
    Q.obj.δ i
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
        (SSet.stdSimplex.obj₀Equiv.symm j)).app (op ⦋1⦌) s) =
    Q.obj.δ (1 - j)
      (SSet.yonedaEquiv
        (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{u})) Q
          (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i s))) := by
  rw [sset_map_δ_naturality (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
    (SSet.stdSimplex.obj₀Equiv.symm j)) i s]
  let v : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋0⦌ :=
    ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i s
  let f : (Δ[1] : SSet.{u}) ⟶ Q.obj :=
    functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{u})) Q v
  have hv : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
        (SSet.stdSimplex.obj₀Equiv.symm j)).app (op ⦋0⦌) v =
      f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j) := by
    apply (SSet.unitHomEquiv Q.obj).symm.injective
    have h1 : (SSet.unitHomEquiv Q.obj).symm
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
          (SSet.stdSimplex.obj₀Equiv.symm j)).app (op ⦋0⦌) v) =
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm j) := by
      apply (SSet.unitHomEquiv Q.obj).injective
      simp [SSet.unitHomEquiv]
    have h2 : (SSet.unitHomEquiv Q.obj).symm
        (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j)) =
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (SSet.stdSimplex.obj₀Equiv.symm j) ≫ f := by
      apply (SSet.unitHomEquiv Q.obj).injective
      simp [SSet.unitHomEquiv]
    rw [h1, h2]
    dsimp only [internalHomEvaluationAtVertex, f, functorQCatDiagramOfVertex,
      MonoidalClosed.uncurry']
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.leftUnitor_inv_naturality_assoc,
      MonoidalCategory.rightUnitor_inv_naturality_assoc]
    simp only [← MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id, MonoidalCategory.unitors_inv_equal]
  rw [hv]
  have hδj : Q.obj.δ (1 - j) (SSet.yonedaEquiv f) =
      f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j) := by
    have hcomp : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 - j) ≫ f) =
        f.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 - j))) :=
      SSet.yonedaEquiv_comp _ _
    have hδeq : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 - j)) =
        SSet.stdSimplex.obj₀Equiv.symm j := by
      apply SSet.stdSimplex.objEquiv.injective
      ext k; fin_cases k; fin_cases j <;> rfl
    have hlhs : Q.obj.δ (1 - j) (SSet.yonedaEquiv f) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 - j) ≫ f) := by
      rw [SSet.yonedaEquiv_comp]
      have h1 := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 - j)).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact h1.symm
    rw [hlhs, hcomp, hδeq]
  exact hδj.symm

/-- Any `1`-simplex `s` in `Fun(Δ[1], Q)` induces a commuting square in `ho(Q)`:
`ho(f₁) ≫ ho(w) = ho(u) ≫ ho(f₂)`, where `f₁ = δ₁(s)`, `f₂ = δ₀(s)` (as edges in `Q`),
and `u = ev₀(s)`, `w = ev₁(s)`. -/
theorem internalHom_arrow_comm_in_ho
    {Q : SSet.QCat.{u}}
    (s : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    {x₀ x₁ y₀ y₁ : Q.obj _⦋0⦌}
    (f₁ : SSet.Edge x₀ y₀) (f₂ : SSet.Edge x₁ y₁)
    (u : SSet.Edge x₀ x₁) (w : SSet.Edge y₀ y₁)
    (hf₁ : f₁.edge = SSet.yonedaEquiv
      (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{u})) Q
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) s)))
    (hf₂ : f₂.edge = SSet.yonedaEquiv
      (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{u})) Q
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) s)))
    (hu : u.edge = (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) s)
    (hw : w.edge = (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) s) :
    edgeHomotopyClass f₁ ≫ edgeHomotopyClass w =
      edgeHomotopyClass u ≫ edgeHomotopyClass f₂ := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  let F : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s)
  let pairMap : ∀ (a b : (Δ[1] : SSet.{u}) _⦋1⦌),
      (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    fun a b ↦ CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
  have hpair_yoneda : ∀ (a b : (Δ[1] : SSet.{u}) _⦋1⦌),
      SSet.yonedaEquiv (pairMap a b ≫ F) = F.app (op ⦋1⦌) (a, b) := by
    intro a b
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply Prod.ext
    · have hf := SSet.yonedaEquiv_comp (pairMap a b) (CartesianMonoidalCategory.fst _ _)
      dsimp only [pairMap] at hf
      rw [CartesianMonoidalCategory.lift_fst, Equiv.apply_symm_apply] at hf
      exact hf.symm
    · have hs := SSet.yonedaEquiv_comp (pairMap a b) (CartesianMonoidalCategory.snd _ _)
      dsimp only [pairMap] at hs
      rw [CartesianMonoidalCategory.lift_snd, Equiv.apply_symm_apply] at hs
      exact hs.symm
  let σ₀ : Q.obj _⦋2⦌ :=
    F.app (op ⦋2⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
  let σ₁ : Q.obj _⦋2⦌ :=
    F.app (op ⦋2⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
       SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)))
  have hnat : ∀ (i : Fin 3) (a b : (Δ[1] : SSet.{u}) _⦋2⦌),
      Q.obj.δ i (F.app (op ⦋2⦌) (a, b)) =
        F.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ i a, (Δ[1] : SSet.{u}).δ i b) := fun i a b ↦
    sset_map_δ_naturality F i ((a, b) : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌)
  have hdiag : Q.obj.δ (1 : Fin 3) σ₀ = Q.obj.δ (1 : Fin 3) σ₁ := by
    dsimp only [σ₀, σ₁]
    rw [hnat, hnat]
    congr 1
    apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      ext k <;> fin_cases k <;> rfl
  have hconst_eq : ∀ (j : Fin 2),
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (SSet.stdSimplex.obj₀Equiv.symm j) =
      SSet.yonedaEquiv.symm
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ j)) := by
    intro j
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> fin_cases j <;> rfl
  have hEv : ∀ (j : Fin 2),
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
        (SSet.stdSimplex.obj₀Equiv.symm j)).app (op ⦋1⦌) s =
      F.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ j),
         SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    intro j
    have h1 : SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm s ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm j)) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
          (SSet.stdSimplex.obj₀Equiv.symm j)).app (op ⦋1⦌) s := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← h1]
    have hcomp : SSet.yonedaEquiv.symm s ≫
        internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
          (SSet.stdSimplex.obj₀Equiv.symm j) =
        pairMap
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ j))
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ≫ F := by
      have hleft : (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (SSet.stdSimplex.obj₀Equiv.symm j) ⊗ₘ
            𝟙 (Δ[1] : SSet.{u})) =
          pairMap
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ j))
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [pairMap]
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
            CartesianMonoidalCategory.leftUnitor_inv_fst_assoc,
            CartesianMonoidalCategory.lift_fst, hconst_eq]
        · dsimp only [pairMap]
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
            CartesianMonoidalCategory.leftUnitor_inv_snd_assoc,
            CartesianMonoidalCategory.lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
      rw [← hleft]
      dsimp only [internalHomEvaluationAtVertex, F]
      rw [MonoidalClosed.uncurry_eq, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.leftUnitor_inv_naturality_assoc]
      simp only [Category.assoc, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
    rw [hcomp, hpair_yoneda]
  have hFace : ∀ (i : Fin 2),
      SSet.yonedaEquiv
        (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{u})) Q
          (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i s)) =
      F.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ (i.succAbove 0))) := by
    intro i
    have hδ : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
          (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i s) =
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm
          (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0)) ≫
          SSet.yonedaEquiv.symm s := by
      apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).injective
      rw [Equiv.apply_symm_apply]
      change ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i s =
        ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌))
          (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0))
      rw [SSet.yonedaEquiv_symm_app]
      have hmorph : SimplexCategory.δ i =
          SSet.stdSimplex.objEquiv (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0)) := by
        ext k; fin_cases k; fin_cases i <;> rfl
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((ihom (Δ[1] : SSet.{u})).obj Q.obj).map g.op s) hmorph
    have hdiagEq : functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{u})) Q
          (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i s) =
        pairMap
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ (i.succAbove 0))) ≫ F := by
      have hright : (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).inv ≫
          (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ
            (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm
              (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0))) =
          pairMap
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ (i.succAbove 0))) := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [pairMap]
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
            CartesianMonoidalCategory.rightUnitor_inv_fst_assoc,
            CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        · dsimp only [pairMap]
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
            CartesianMonoidalCategory.rightUnitor_inv_snd_assoc,
            CartesianMonoidalCategory.lift_snd, hconst_eq]
      rw [← hright]
      dsimp only [functorQCatDiagramOfVertex, F]
      rw [hδ]
      dsimp only [MonoidalClosed.uncurry']
      rw [MonoidalClosed.uncurry_natural_left, ← MonoidalCategory.id_tensorHom, Category.assoc]
    rw [hdiagEq, hpair_yoneda]
  have hσ0_d2 : Q.obj.δ (2 : Fin 3) σ₀ = f₁.edge := by
    rw [hf₁, hFace 1]
    dsimp only [σ₀]
    rw [hnat]
    congr 1
    apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      ext k <;> fin_cases k <;> rfl
  have hσ0_d0 : Q.obj.δ (0 : Fin 3) σ₀ = w.edge := by
    rw [hw, hEv 1]
    dsimp only [σ₀]
    rw [hnat]
    congr 1
    apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      ext k <;> fin_cases k <;> rfl
  have hσ1_d2 : Q.obj.δ (2 : Fin 3) σ₁ = u.edge := by
    rw [hu, hEv 0]
    dsimp only [σ₁]
    rw [hnat]
    congr 1
    apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      ext k <;> fin_cases k <;> rfl
  have hσ1_d0 : Q.obj.δ (0 : Fin 3) σ₁ = f₂.edge := by
    rw [hf₂, hFace 0]
    dsimp only [σ₁]
    rw [hnat]
    congr 1
    apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;>
      ext k <;> fin_cases k <;> rfl
  let diag : SSet.Edge x₀ y₁ :=
    { edge := Q.obj.δ (1 : Fin 3) σ₀
      src_eq := by
        have hdd := ConcreteCategory.congr_hom
          (Q.obj.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)) σ₀
        change Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σ₀) =
          Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σ₀) at hdd
        change Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σ₀) = x₀
        rw [← hdd, hσ0_d2, f₁.src_eq]
      tgt_eq := by
        have hdd := ConcreteCategory.congr_hom
          (Q.obj.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) σ₀
        change Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σ₀) =
          Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σ₀) at hdd
        change Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σ₀) = y₁
        rw [hdd, hσ0_d0, w.tgt_eq] }
  let cs₀ : SSet.Edge.CompStruct f₁ w diag :=
    SSet.Edge.CompStruct.mk σ₀ hσ0_d2 hσ0_d0 rfl
  let cs₁ : SSet.Edge.CompStruct u f₂ diag :=
    SSet.Edge.CompStruct.mk σ₁ hσ1_d2 hσ1_d0 hdiag.symm
  exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs₀.toTruncated).trans
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs₁.toTruncated).symm

/-- If two `1`-simplices `a, b` in a quasicategory `Q` represent isomorphic arrows in `ho(Q)`,
and `b` is an equivalence, then `a` is an equivalence. -/
theorem edgeIsEquivalence_of_hoArrowIso
    {Q : SSet.QCat.{u}} {a b : Q.obj _⦋1⦌}
    (φ₁ : homotopyObject (Q.obj.δ (1 : Fin 2) a) ≅ homotopyObject (Q.obj.δ (1 : Fin 2) b))
    (φ₂ : homotopyObject (Q.obj.δ (0 : Fin 2) a) ≅ homotopyObject (Q.obj.δ (0 : Fin 2) b))
    (hcomm : edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
      φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b))
    (hb : EdgeIsEquivalence (SSet.Edge.mk' b)) :
    EdgeIsEquivalence (SSet.Edge.mk' a) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : IsIso (edgeHomotopyClass (SSet.Edge.mk' b)) := hb
  change IsIso (edgeHomotopyClass (SSet.Edge.mk' a))
  have heq : edgeHomotopyClass (SSet.Edge.mk' a) =
      φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b) ≫ φ₂.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  infer_instance

/-- If two `1`-simplices `a, b` in a quasicategory `X` represent isomorphic arrows in `ho(X)`
and `F : X ⟶ Y` sends `b` to an equivalence in `Y`, then `F` sends `a` to an equivalence in `Y`. -/
theorem edgeIsEquivalence_map_of_hoArrowIso
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) {a b : X.obj _⦋1⦌}
    (φ₁ : homotopyObject (X.obj.δ (1 : Fin 2) a) ≅ homotopyObject (X.obj.δ (1 : Fin 2) b))
    (φ₂ : homotopyObject (X.obj.δ (0 : Fin 2) a) ≅ homotopyObject (X.obj.δ (0 : Fin 2) b))
    (hcomm : edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
      φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b))
    (hb : EdgeIsEquivalence ((SSet.Edge.mk' b).map F.hom)) :
    EdgeIsEquivalence ((SSet.Edge.mk' a).map F.hom) := by
  have _ : SSet.Quasicategory X.obj := X.property
  have _ : SSet.Quasicategory Y.obj := Y.property
  let G := (SSet.hoFunctor.map F.hom).toFunctor
  have hmap : ∀ c : X.obj _⦋1⦌,
      G.map (edgeHomotopyClass (SSet.Edge.mk' c)) =
        edgeHomotopyClass ((SSet.Edge.mk' c).map F.hom) :=
    fun c ↦ SSet.Truncated.mapHomotopyCategory_homMk ((SSet.truncation 2).map F.hom)
      (SSet.Edge.mk' c).toTruncated
  have hcommG : edgeHomotopyClass ((SSet.Edge.mk' a).map F.hom) ≫ (G.mapIso φ₂).hom =
      (G.mapIso φ₁).hom ≫ edgeHomotopyClass ((SSet.Edge.mk' b).map F.hom) := by
    have hc := congrArg G.map hcomm
    rw [G.map_comp, G.map_comp, hmap a, hmap b] at hc
    exact hc
  have _ : IsIso (edgeHomotopyClass ((SSet.Edge.mk' b).map F.hom)) := hb
  change IsIso (edgeHomotopyClass ((SSet.Edge.mk' a).map F.hom))
  have heq : edgeHomotopyClass ((SSet.Edge.mk' a).map F.hom) =
      (G.mapIso φ₁).hom ≫ edgeHomotopyClass ((SSet.Edge.mk' b).map F.hom) ≫ (G.mapIso φ₂).inv := by
    rw [← Category.assoc, ← hcommG, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  infer_instance

/-- **Pullback Kan-extension `(0, 0)`-vertex equivalence from a `ho`-level arrow isomorphism**
in `Fun(SquareShape, A)`: if `R(e)` is isomorphic as an arrow in `ho(Fun(SquareShape, A))`
to a square morphism `α` whose `(0, 0)` edge maps to an equivalence in `L`, then the `(0, 0)` edge
of `R(e)` also maps to an equivalence in `L`. -/
theorem pullbackKanExtension_vertexZero_edgeIsEquivalence_of_hoArrowIso
    {A L : SSet.QCat.{u}} {ell : A ⟶ L}
    (R :
      functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶
        functorQCat SquareShape.{u} A
          (canonicalFunctorQuasicategory SquareShape.{u} A))
    (e : (functorQCat PullbackCornerShape.{u} A
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋1⦌)
    (α : (functorQCat SquareShape.{u} A
      (canonicalFunctorQuasicategory SquareShape.{u} A)).obj _⦋1⦌)
    (φ₁ : homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (1 : Fin 2)
          (R.hom.app (op ⦋1⦌) e)) ≅
      homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (1 : Fin 2) α))
    (φ₂ : homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (0 : Fin 2)
          (R.hom.app (op ⦋1⦌) e)) ≅
      homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (0 : Fin 2) α))
    (hcomm : edgeHomotopyClass (SSet.Edge.mk' (R.hom.app (op ⦋1⦌) e)) ≫ φ₂.hom =
      φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' α))
    (hα00 : EdgeIsEquivalence
      ((SSet.Edge.mk' α).map
        ((MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex00.{u}))) :
    EdgeIsEquivalence
      ((SSet.Edge.mk' e).map
        ((R ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex00.{u})) := by
  let ev00 :
      functorQCat SquareShape.{u} A (canonicalFunctorQuasicategory SquareShape.{u} A) ⟶ L :=
    ObjectProperty.homMk
      ((MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
        internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex00.{u})
  have h := edgeIsEquivalence_map_of_hoArrowIso ev00 φ₁ φ₂ hcomm hα00
  exact edgeIsEquivalence_of_edge_eq_vert h rfl

/-- **Pushout Kan-extension `(1, 1)`-vertex equivalence from a `ho`-level arrow isomorphism**
in `Fun(SquareShape, A)`: dual to
`pullbackKanExtension_vertexZero_edgeIsEquivalence_of_hoArrowIso`. -/
theorem pushoutKanExtension_vertexOne_edgeIsEquivalence_of_hoArrowIso
    {A L : SSet.QCat.{u}} {ell : A ⟶ L}
    (L_kan :
      functorQCat PushoutCornerShape.{u} A
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) ⟶
        functorQCat SquareShape.{u} A
          (canonicalFunctorQuasicategory SquareShape.{u} A))
    (e : (functorQCat PushoutCornerShape.{u} A
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} A)).obj _⦋1⦌)
    (α : (functorQCat SquareShape.{u} A
      (canonicalFunctorQuasicategory SquareShape.{u} A)).obj _⦋1⦌)
    (φ₁ : homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (1 : Fin 2)
          (L_kan.hom.app (op ⦋1⦌) e)) ≅
      homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (1 : Fin 2) α))
    (φ₂ : homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (0 : Fin 2)
          (L_kan.hom.app (op ⦋1⦌) e)) ≅
      homotopyObject ((functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A)).obj.δ (0 : Fin 2) α))
    (hcomm : edgeHomotopyClass (SSet.Edge.mk' (L_kan.hom.app (op ⦋1⦌) e)) ≫ φ₂.hom =
      φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' α))
    (hα11 : EdgeIsEquivalence
      ((SSet.Edge.mk' α).map
        ((MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex11.{u}))) :
    EdgeIsEquivalence
      ((SSet.Edge.mk' e).map
        ((L_kan ≫ MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
          internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex11.{u})) := by
  let ev11 :
      functorQCat SquareShape.{u} A (canonicalFunctorQuasicategory SquareShape.{u} A) ⟶ L :=
    ObjectProperty.homMk
      ((MetrizableBoundedComplexes.functorQCatPostcomp SquareShape.{u} ell).hom ≫
        internalHomEvaluationAtVertex SquareShape.{u} L.obj squareShapeVertex11.{u})
  have h := edgeIsEquivalence_map_of_hoArrowIso ev11 φ₁ φ₂ hcomm hα11
  exact edgeIsEquivalence_of_edge_eq_vert h rfl

end KanExtensionPointwiseReduction

/-! ## Section 2 (Part B): Vertical-Target and Vertical-Source Localization for Arrow Base Change -/

section VerticalArrowLocalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory Simplicial

/-- **Vertical edge marking over a vertex `v : Δ[0] ⟶ Δ[1]`** on `Fun(Δ[1], A)`:
an edge `e` in `Fun(Δ[1], A)` is vertically `W`-marked over `v` iff it is pointwise `W`-marked
and its restriction along `v` to `Fun(Δ[0], A)` is an `EdgeIsEquivalence`. -/
noncomputable def arrowVerticalEdgeMarking
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    {A : SSet.QCat.{u}} (W : EdgeMarking A.obj) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj) where
  marked e :=
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e ∧
      EdgeIsEquivalence (SSet.Edge.mk' ((internalHomPrecomp v A.obj).app (op ⦋1⦌) e))
  id_marked x := by
    refine ⟨(pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).id_marked x, ?_⟩
    refine edgeIsEquivalence_of_edge_eq_vert
      ((edgeIsEquivalence_id x).map (internalHomPrecomp v A.obj)) ?_
    rw [SSet.Edge.map_edge, SSet.Edge.id_edge, SSet.Edge.mk'_edge]

/-- Vertical-target (`v = δ 0`, fixed target up to equivalence) edge marking on `Fun(Δ[1], A)`. -/
noncomputable abbrev arrowVerticalTargetEdgeMarking
    {A : SSet.QCat.{u}} (W : EdgeMarking A.obj) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj) :=
  arrowVerticalEdgeMarking
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) W

/-- Vertical-source (`v = δ 1`, fixed source up to equivalence) edge marking on `Fun(Δ[1], A)`. -/
noncomputable abbrev arrowVerticalSourceEdgeMarking
    {A : SSet.QCat.{u}} (W : EdgeMarking A.obj) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj) :=
  arrowVerticalEdgeMarking
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) W

/-- Every vertically marked edge in `Fun(Δ[1], A)` is pointwise `W`-marked. -/
theorem arrowVerticalEdgeMarking_le_pointwise
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    {A : SSet.QCat.{u}} (W : EdgeMarking A.obj)
    (e : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌)
    (he : (arrowVerticalEdgeMarking v W).marked e) :
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e :=
  he.1

/-- **`arrowVertexBaseChangeFirstMap v ell` strictly inverts `arrowVerticalEdgeMarking v W`**:
proved unconditionally from `edgeIsEquivalence_pullback_functorRestriction` and
`functorQCatPostcomp_invertsPointwiseMarkedEdges`. -/
theorem arrowVertexBaseChangeFirstMap_invertsVerticalMarking
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom) :
    InvertsMarkedEdges (arrowVerticalEdgeMarking v W)
      (arrowVertexBaseChangeFirstMap v ell).hom := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  intro e he
  let g := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫
    internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  have hfst :
      (arrowVertexBaseChangeFirstMap v ell).hom ≫
        pullback.fst g (internalHomPrecomp v L.obj) =
      internalHomPrecomp v A.obj := by
    dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap, ObjectProperty.homMk]
    exact pullback.lift_fst _ _ _
  have hsnd :
      (arrowVertexBaseChangeFirstMap v ell).hom ≫
        pullback.snd g (internalHomPrecomp v L.obj) =
      internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom := by
    dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap, ObjectProperty.homMk]
    exact pullback.lift_snd _ _ _
  have hX : EdgeIsEquivalence
      (SSet.Edge.mk'
        ((pullback.fst g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
          ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e))) := by
    refine edgeIsEquivalence_of_edge_eq_vert he.2 ?_
    exact congrArg (fun m ↦ m.app (op ⦋1⦌) e) hfst
  have hE : EdgeIsEquivalence
      (SSet.Edge.mk'
        ((pullback.snd g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
          ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e))) := by
    have hPost := functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{u}) hEll e he.1
    have hid : internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj = 𝟙 _ := by
      apply MonoidalClosed.uncurry_injective
      simp [internalHomPrecomp, MonoidalClosed.uncurry_eq, MonoidalClosed.pre]
    refine edgeIsEquivalence_of_edge_eq_vert hPost ?_
    have hcomp := congrArg (fun m ↦ m.app (op ⦋1⦌) e) hsnd
    rw [hid, Category.id_comp] at hcomp
    exact hcomp
  have hPb := edgeIsEquivalence_pullback_functorRestriction
    (X := internalHomQCat (Δ[0] : SSet.{u}) A.obj inferInstance)
    (L := L) v g ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) hX hE
  exact edgeIsEquivalence_of_edge_eq_vert hPb rfl

/-- **Two-stage submarking localization theorem**:
if `u : A ⟶ B` is a quasicategory localization at a smaller marking `W₀ ≤ W₁`
(`MappingQuasicategoryLocalizationProperty W₀ u`), maps `W₁` into `WB`, and reflects
`InvertsMarkedEdges` from `W₁` back to `WB` for every target quasicategory `Q`, then `u` is a
`W`-localization equivalence from `(A, W₁)` to `(B, WB)`. -/
theorem isWLocalizationEquivalence_of_submarking_localization_and_reflection
    {A B : SSet.QCat.{u}}
    {W₀ W₁ : EdgeMarking A.obj} {WB : EdgeMarking B.obj}
    (hW : ∀ e : A.obj _⦋1⦌, W₀.marked e → W₁.marked e)
    (u : A ⟶ B)
    (hPres : ∀ e : A.obj _⦋1⦌, W₁.marked e → WB.marked (u.hom.app (op ⦋1⦌) e))
    (hLoc : MappingQuasicategoryLocalizationProperty W₀ u)
    (hReflect : ∀ (Q : SSet.QCat.{u}) (F : B.obj ⟶ Q.obj),
      InvertsMarkedEdges W₁ (u.hom ≫ F) → InvertsMarkedEdges WB F) :
    IsWLocalizationEquivalence W₁ WB u.hom hPres := by
  intro Q
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom B.obj).obj Q.obj) := quasicategory_ihom
  obtain ⟨hLocAt⟩ := hLoc.universal Q
  -- Build the canonical equivalence `f : Fun(B, Q) ⟶ Fun_{W₀}(A, Q)` from `hLocAt`.
  let X₀ : SSet.QCat.{u} :=
    internalHomQCat B.obj Q.obj (@quasicategory_ihom B.obj Q.obj Q.property)
  let Y₀ : SSet.QCat.{u} :=
    relativeInternalHomQCat W₀ Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W₀)
  let f : X₀ ⟶ Y₀ :=
    ObjectProperty.homMk (internalHomPrecompToRelative W₀ u.hom Q.obj hLoc.inverts)
  have hf_eq : IsBicategoricalEquivalence f := by
    have hcomp : hLocAt.comparison =
        internalHomPrecompToRelative W₀ u.hom Q.obj hLoc.inverts := by
      apply (cancel_mono (relativeInternalHom W₀ Q.obj).ι).1
      rw [hLocAt.comparison_comp_inclusion, internalHomPrecompToRelative_comp_inclusion]
    have hEq' :
        (ObjectProperty.homMk hLocAt.comparison :
          internalHomQCat B.obj Q.obj hLocAt.sourceQuasicategory ⟶
            relativeInternalHomQCat W₀ Q.obj hLocAt.targetQuasicategory) = f := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hcomp
    rw [← hEq']
    exact hLocAt.isEquivalence
  -- Restrict `f` along the replete vertex predicate `P` cutting out `W₁`-inverting functors.
  let P : Y₀.obj _⦋0⦌ → Prop :=
    fun y ↦ InvertsMarkedEdges W₁ (internalHomVertexMap A.obj Q.obj y.1)
  have hP : IsRepleteVertexPredicate P := by
    intro y₁ y₂ e he
    have he' : EdgeIsEquivalence (e.map (relativeInternalHom W₀ Q.obj).ι) := he.map _
    exact invertsMarkedEdges_isReplete W₁ Q (e.map (relativeInternalHom W₀ Q.obj).ι) he'
  let PX : X₀.obj _⦋0⦌ → Prop := fun x ↦ P (f.hom.app (op ⦋0⦌) x)
  have hPX_iff : ∀ x : X₀.obj _⦋0⦌,
      PX x ↔ InvertsMarkedEdges WB (internalHomVertexMap B.obj Q.obj x) := by
    intro x
    have hmap : internalHomVertexMap A.obj Q.obj (f.hom.app (op ⦋0⦌) x).1 =
        u.hom ≫ internalHomVertexMap B.obj Q.obj x := by
      have h1 : (f.hom.app (op ⦋0⦌) x).1 =
          (internalHomPrecomp u.hom Q.obj).app (op ⦋0⦌) x := by
        have := ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (internalHomPrecompToRelative_comp_inclusion W₀ u.hom Q.obj hLoc.inverts) (op ⦋0⦌)) x
        exact this
      rw [h1]
      exact internalHomVertexMap_precomp u.hom x
    constructor
    · intro hx
      exact hReflect Q (internalHomVertexMap B.obj Q.obj x) (hmap ▸ hx)
    · intro hx e he
      rw [hmap]
      exact edgeIsEquivalence_of_edge_eq_vert (hx (u.hom.app (op ⦋1⦌) e) (hPres e he)) rfl
  have hf_range : SSet.Subcomplex.range ((fullSubcomplexOnVertices X₀.obj PX).ι ≫ f.hom) ≤
      fullSubcomplexOnVertices Y₀.obj P := by
    rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
    change P (Y₀.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op (f.hom.app U s))
    rw [← NatTrans.naturality_apply]
    exact hs i
  let f' : fullSubcomplexOnVerticesQCat X₀ PX ⟶ fullSubcomplexOnVerticesQCat Y₀ P :=
    ObjectProperty.homMk
      (SSet.Subcomplex.lift ((fullSubcomplexOnVertices X₀.obj PX).ι ≫ f.hom) hf_range)
  have hf'_eq : IsBicategoricalEquivalence f' :=
    fullSubcomplexOnVertices_isBicategoricalEquivalence_of_replete f hf_eq P hP
  -- Identify `fullSubcomplexOnVerticesQCat X₀ PX` with `Fun_{WB}(B, Q)` and
  -- `fullSubcomplexOnVerticesQCat Y₀ P` with `Fun_{W₁}(A, Q)`.
  let eX :
      relativeInternalHomQCat WB Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB) ≅
        fullSubcomplexOnVerticesQCat X₀ PX :=
    { hom := ObjectProperty.homMk
        (SSet.Subcomplex.lift (relativeInternalHom WB Q.obj).ι (by
          rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
          exact (hPX_iff _).2 (hs i)))
      inv := ObjectProperty.homMk
        (SSet.Subcomplex.lift (fullSubcomplexOnVertices X₀.obj PX).ι (by
          rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
          exact (hPX_iff _).1 (hs i)))
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
        simp
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (fullSubcomplexOnVertices X₀.obj PX).ι).1
        simp }
  let eY :
      fullSubcomplexOnVerticesQCat Y₀ P ≅
        relativeInternalHomQCat W₁ Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W₁) :=
    { hom := ObjectProperty.homMk
        (SSet.Subcomplex.lift
          ((fullSubcomplexOnVertices Y₀.obj P).ι ≫ (relativeInternalHom W₀ Q.obj).ι) (by
            rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
            exact hs i))
      inv := ObjectProperty.homMk
        (SSet.Subcomplex.lift
          (SSet.Subcomplex.lift (relativeInternalHom W₁ Q.obj).ι (by
            rintro U _ ⟨⟨s, hs⟩, rfl⟩ i e he
            exact hs i e (hW e he))) (by
            rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
            exact hs i))
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (fullSubcomplexOnVertices Y₀.obj P).ι).1
        apply (cancel_mono (relativeInternalHom W₀ Q.obj).ι).1
        simp
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
        simp }
  have hFac :
      eX.hom ≫ f' ≫ eY.hom = relativeInternalHomPrecompQCatOfMarking u.hom hPres Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    change ((eX.hom.hom ≫ f'.hom ≫ eY.hom.hom) ≫ (relativeInternalHom W₁ Q.obj).ι) =
      relativeInternalHomPrecompOfMarking u.hom hPres Q ≫ (relativeInternalHom W₁ Q.obj).ι
    simp [eX, eY, f', f, relativeInternalHomPrecompOfMarking_comp_ι,
      internalHomPrecompToRelative_comp_inclusion]
  rw [← hFac]
  exact IsBicategoricalEquivalence.comp
    (isBicategoricalEquivalence_of_strictIso eX)
    (IsBicategoricalEquivalence.comp hf'_eq (isBicategoricalEquivalence_of_strictIso eY))

/-- **Vertical-localization reduction for `arrowVertexBaseChangeFirstMap v ell`**:
reduces `IsWLocalizationEquivalence` from `pointwiseEdgeMarking Δ[1] W` to
`arrowVertexBaseChangeEdgeMarking v W ell` to:
1. `MappingQuasicategoryLocalizationProperty (arrowVerticalEdgeMarking v W) (arrowVertexBaseChangeFirstMap v ell)`,
   and
2. reflection of `InvertsMarkedEdges` from `pointwiseEdgeMarking Δ[1] W` to
   `arrowVertexBaseChangeEdgeMarking v W ell`. -/
theorem isWLocalizationEquivalence_arrowVertexBaseChangeFirstMap_of_verticalLocalization
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom)
    (hVertLoc : MappingQuasicategoryLocalizationProperty
      (arrowVerticalEdgeMarking v W) (arrowVertexBaseChangeFirstMap v ell))
    (hReflect : ∀ (Q : SSet.QCat.{u}) (F : (arrowVertexBaseChangeQCat v ell).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
        ((arrowVertexBaseChangeFirstMap v ell).hom ≫ F) →
      InvertsMarkedEdges (arrowVertexBaseChangeEdgeMarking v W ell) F) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (arrowVertexBaseChangeEdgeMarking v W ell)
      (arrowVertexBaseChangeFirstMap v ell).hom
      (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll) :=
  isWLocalizationEquivalence_of_submarking_localization_and_reflection
    (arrowVerticalEdgeMarking_le_pointwise v W)
    (arrowVertexBaseChangeFirstMap v ell)
    (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll)
    hVertLoc hReflect

end VerticalArrowLocalization

namespace MetrizableBoundedComplexes

section DirectDGKanAndVerticalExports

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory Simplicial MonoidalCategory

attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

/-- Direct-DG specialization of `pullbackKanExtension_invertsMarkedEdges_of_vertexZero`:
reduces the `hPbInv` obligation in `directDG_diagramLocalizationInput_of_mappingLocalizations`
to checking marked-edge invariance at the single initial vertex `(0, 0)`. -/
theorem directDG_pullbackKanExtension_invertsMarkedEdges_of_vertexZero
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (eCounit :
      letI := hDirect.pullbackKanExtension
      letI : Category
          (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat) ≅
        𝟙 _)
    (h00 :
      letI := hDirect.pullbackKanExtension
      ∀ e : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌,
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1}).marked e →
          EdgeIsEquivalence
            ((SSet.Edge.mk' e).map
              ((Bicategory.rightAdjoint
                  (pullbackRestriction directDGHomotopyCoherentNerveQCat
                    (canonicalFunctorQuasicategory SquareShape.{1}
                      directDGHomotopyCoherentNerveQCat)
                    (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                      directDGHomotopyCoherentNerveQCat)) ≫
                functorQCatPostcomp SquareShape.{1}
                  directDGCoherentNerveToLocalizedQCatMap).hom ≫
                internalHomEvaluationAtVertex SquareShape.{1}
                  directDGEquivalenceForcingQCat.obj squareShapeVertex00.{1}))) :
    letI := hDirect.pullbackKanExtension
    InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  let _ := hDirect.pullbackKanExtension
  exact pullbackKanExtension_invertsMarkedEdges_of_vertexZero
    directDGQCat_invertsMarkedEdges
    (Bicategory.rightAdjoint
      (pullbackRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)))
    eCounit h00

/-- Direct-DG specialization of `pushoutKanExtension_invertsMarkedEdges_of_vertexOne`:
reduces the `hPoInv` obligation in `directDG_diagramLocalizationInput_of_mappingLocalizations`
to checking marked-edge invariance at the single terminal vertex `(1, 1)`. -/
theorem directDG_pushoutKanExtension_invertsMarkedEdges_of_vertexOne
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (eUnit :
      letI := hDirect.pushoutKanExtension
      letI : Category
          (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      𝟙 _ ≅
        Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat))
    (h11 :
      letI := hDirect.pushoutKanExtension
      ∀ e : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌,
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1}).marked e →
          EdgeIsEquivalence
            ((SSet.Edge.mk' e).map
              ((Bicategory.leftAdjoint
                  (pushoutRestriction directDGHomotopyCoherentNerveQCat
                    (canonicalFunctorQuasicategory SquareShape.{1}
                      directDGHomotopyCoherentNerveQCat)
                    (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                      directDGHomotopyCoherentNerveQCat)) ≫
                functorQCatPostcomp SquareShape.{1}
                  directDGCoherentNerveToLocalizedQCatMap).hom ≫
                internalHomEvaluationAtVertex SquareShape.{1}
                  directDGEquivalenceForcingQCat.obj squareShapeVertex11.{1}))) :
    letI := hDirect.pushoutKanExtension
    InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  let _ := hDirect.pushoutKanExtension
  exact pushoutKanExtension_invertsMarkedEdges_of_vertexOne
    directDGQCat_invertsMarkedEdges
    (Bicategory.leftAdjoint
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)))
    eUnit h11

private lemma edge_homotopicR_of_edgeHomotopyClass_eq_vert
    (Q : SSet.QCat.{1}) {x y : Q.obj _⦋0⦌} (e₁ e₂ : SSet.Edge x y)
    (h : edgeHomotopyClass e₁ = edgeHomotopyClass e₂) :
    Nonempty (SSet.Truncated.Edge.HomotopyR e₁.toTruncated e₂.toTruncated) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  have h2 := congrArg (Truncated.homotopyCategoryToHomotopyCategory₂
    ((SSet.truncation 2).obj Q.obj)).map h
  rw [edgeHomotopyClass, edgeHomotopyClass,
    Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk,
    Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk] at h2
  exact (SSet.Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR).mp h2

/-- `directDGCoherentEdgeSimplex f` agrees strictly with the image of `nerve.edgeMk (directDGMorphism f)`
under `directDGOrdinaryNerveToHomotopyCoherentNerve`. -/
theorem directDGCoherentEdgeSimplex_eq_ordinaryNerveMap {K L : ComplexCategory} (f : K ⟶ L) :
    directDGCoherentEdgeSimplex f =
      ((CategoryTheory.nerve.edgeMk (directDGMorphism f)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
  rfl

/-- `directDGCoherentEdge f` has the same underlying `1`-simplex as `directDGOrdinaryHomotopyFunctor.map (directDGMorphism f)`. -/
private lemma directDGOrdinaryHomotopyFunctor_map_directDGMorphism_eq
    {K L : ComplexCategory} (f : K ⟶ L) :
    directDGOrdinaryHomotopyFunctor.map (directDGMorphism f) =
      edgeHomotopyClass ((CategoryTheory.nerve.edgeMk (directDGMorphism f)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve) :=
  rfl

/-- Any strict morphism `f : K ⟶ L` whose coherent-nerve `1`-simplex is marked by
`directDGCoherentNerveEdgeMarking` is a `GeneratedWeakEquivalence`. -/
theorem directDGCoherentEdge_generatedWeakEquivalence_of_marked
    {K L : ComplexCategory} (f : K ⟶ L)
    (hmarked : directDGCoherentNerveEdgeMarking.marked (directDGCoherentEdgeSimplex f)) :
    GeneratedWeakEquivalence f := by
  rcases hmarked with ⟨x, hx⟩ | ⟨K', L', f', hf', hfeq⟩
  · have hK : directDGCoherentVertex K = x := by
      rw [← directDGCoherentEdgeSimplex_delta_one f, hx]
      exact (SSet.Edge.id x).src_eq
    have hL : directDGCoherentVertex L = x := by
      rw [← directDGCoherentEdgeSimplex_delta_zero f, hx]
      exact (SSet.Edge.id x).tgt_eq
    have hKL : K = L := directDGCoherentVertexEquiv.injective (hK.trans hL.symm)
    subst hKL
    have hid : directDGCoherentEdgeSimplex (𝟙 K) = (SSet.Edge.id (directDGCoherentVertex K)).edge := by
      have hdm : directDGMorphism (𝟙 K) = 𝟙 (directDGObject K) := by
        apply directDGToComplexFunctor.map_injective
        rw [directDGToComplexFunctor_map_directDGMorphism, directDGToComplexFunctor.map_id]
        rfl
      change CoherentNerveHomotopyInverse.TriangleData.coherentEdgeSimplex
        DirectDGSimplicialCategory (directDGMorphism (𝟙 K)) = _
      rw [hdm, directDGCoherentVertex_eq_triangleVertex]
      exact congrArg SSet.Edge.edge
        (CoherentNerveHomotopyInverse.TriangleData.coherentEdge_id
          DirectDGSimplicialCategory (directDGObject K))
    have hf_id : f = 𝟙 K := by
      apply (directDGCoherentEdgeEquiv K K).injective
      apply SSet.Edge.ext
      change directDGCoherentEdgeSimplex f = directDGCoherentEdgeSimplex (𝟙 K)
      rw [hx, ← hK, hid]
    rw [hf_id]
    exact correctedWeakEquivalence_le_generated _ (boundedExactWeakEquivalenceWithCycles_id K)
  · let E := directDGSimplicialCategoryOrdinaryEquivalence
    have hord : ((CategoryTheory.nerve.edgeMk f').map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge =
        ((CategoryTheory.nerve.edgeMk (E.inverse.map f')).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
      change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
          ((CategoryTheory.nerveMap E.inverse).app (op ⦋1⦌) (CategoryTheory.nerve.edgeMk f').edge) =
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
          (CategoryTheory.nerve.edgeMk (E.inverse.map f')).edge
      congr 1
      exact CategoryTheory.ComposableArrows.ext₁ rfl rfl
        (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    rw [hord] at hfeq
    have hX : directDGObject K = E.inverse.obj K' := by
      have h1 : directDGHomotopyCoherentNerve.δ (1 : Fin 2) (directDGCoherentEdgeSimplex f) =
          directDGHomotopyCoherentNerve.δ (1 : Fin 2)
            ((CategoryTheory.nerve.edgeMk (E.inverse.map f')).map
              directDGOrdinaryNerveToHomotopyCoherentNerve).edge :=
        congrArg (directDGHomotopyCoherentNerve.δ (1 : Fin 2)) hfeq
      have h2 := congrArg (fun F : directDGHomotopyCoherentNerve _⦋0⦌ ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) h1
      exact h2
    have hY : directDGObject L = E.inverse.obj L' := by
      have h1 : directDGHomotopyCoherentNerve.δ (0 : Fin 2) (directDGCoherentEdgeSimplex f) =
          directDGHomotopyCoherentNerve.δ (0 : Fin 2)
            ((CategoryTheory.nerve.edgeMk (E.inverse.map f')).map
              directDGOrdinaryNerveToHomotopyCoherentNerve).edge :=
        congrArg (directDGHomotopyCoherentNerve.δ (0 : Fin 2)) hfeq
      have h2 := congrArg (fun F : directDGHomotopyCoherentNerve _⦋0⦌ ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) h1
      exact h2
    have hK_eq : K = directDGToComplexFunctor.obj (E.inverse.obj K') := by
      rw [← hX]; rfl
    have hL_eq : L = directDGToComplexFunctor.obj (E.inverse.obj L') := by
      rw [← hY]; rfl
    have hF' : ∀ {A B : DirectDGSimplicialCategory} (g : A ⟶ B)
        (hA : directDGObject K = A) (hB : directDGObject L = B),
        directDGCoherentEdgeSimplex
          (eqToHom (congrArg directDGToComplexFunctor.obj hA) ≫
            directDGToComplexFunctor.map g ≫
            eqToHom (congrArg directDGToComplexFunctor.obj hB).symm) =
        ((CategoryTheory.nerve.edgeMk g).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
      intro A B g hA hB
      subst hA; subst hB
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [directDGCoherentEdgeSimplex_eq_ordinaryNerveMap]
      have hdm : directDGMorphism (directDGToComplexFunctor.map g) = g :=
        directDGToComplexFunctor.map_injective (directDGToComplexFunctor_map_directDGMorphism _)
      rw [hdm]
    have hfe : f = eqToHom hK_eq ≫ directDGToComplexFunctor.map (E.inverse.map f') ≫
        eqToHom hL_eq.symm := by
      apply (directDGCoherentEdgeEquiv K L).injective
      apply SSet.Edge.ext
      change directDGCoherentEdgeSimplex f =
        directDGCoherentEdgeSimplex (eqToHom hK_eq ≫
          directDGToComplexFunctor.map (E.inverse.map f') ≫ eqToHom hL_eq.symm)
      rw [hfeq]
      exact (hF' (E.inverse.map f') hX hY).symm
    have hf_iso : f = (eqToHom hK_eq ≫ (E.counitIso.app K').hom) ≫ f' ≫
        ((E.counitIso.app L').inv ≫ eqToHom hL_eq.symm) := by
      have hnat : directDGToComplexFunctor.map (E.inverse.map f') ≫ (E.counitIso.app L').hom =
          (E.counitIso.app K').hom ≫ f' := E.counitIso.hom.naturality f'
      have hmid : directDGToComplexFunctor.map (E.inverse.map f') =
          (E.counitIso.app K').hom ≫ f' ≫ (E.counitIso.app L').inv := by
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hfe, hmid]
      simp only [Category.assoc]
    rw [hf_iso]
    have hgen_iso : ∀ {A B : ComplexCategory} (i : A ≅ B), GeneratedWeakEquivalence i.hom :=
      fun i ↦ correctedWeakEquivalence_le_generated _
        (boundedExactWeakEquivalenceWithCycles_of_homotopyEquiv (C := MetrizableLCA.{0})
          ⟨HomotopyEquiv.ofIso ((BoundedComplexCategory.ι MetrizableLCA.{0}).mapIso i), rfl⟩)
    let iK : K ≅ K' := eqToIso hK_eq ≪≫ E.counitIso.app K'
    let iL : L' ≅ L := (E.counitIso.app L').symm ≪≫ eqToIso hL_eq.symm
    exact MorphismProperty.comp_mem _ _ _ (hgen_iso iK)
      (MorphismProperty.comp_mem _ _ _ hf' (hgen_iso iL))

/-- **Faithfulness up to chain homotopy of `directDGOrdinaryHomotopyFunctor` on `directDGMorphism`**:
if two strict morphisms `f, g : K ⟶ L` in `ComplexCategory` induce the same morphism in
`ho(directDGHomotopyCoherentNerve)`, then `f.hom` and `g.hom` are chain homotopic. -/
theorem directDGCoherentEdge_nonempty_homotopy_of_ho_eq
    {K L : ComplexCategory} {f g : K ⟶ L}
    (h : directDGOrdinaryHomotopyFunctor.map (directDGMorphism f) =
      directDGOrdinaryHomotopyFunctor.map (directDGMorphism g)) :
    Nonempty (Homotopy f.hom g.hom) := by
  have hed :
      edgeHomotopyClass
          (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
            DirectDGSimplicialCategory (directDGMorphism f)) =
        edgeHomotopyClass
          (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
            DirectDGSimplicialCategory (directDGMorphism g)) :=
    h
  obtain ⟨hR⟩ :=
    edge_homotopicR_of_edgeHomotopyClass_eq_vert directDGHomotopyCoherentNerveQCat _ _ hed
  let edgeFG := mappingEdgeOfHomotopyR hR
  let Hfg_raw := homotopyOfDirectDGMappingEdge edgeFG
  rw [directDGToComplexFunctor_map_directDGMorphism,
    directDGToComplexFunctor_map_directDGMorphism] at Hfg_raw
  exact ⟨Hfg_raw⟩

/-- **Strict homotopy-commutative cospan extraction**: every pointwise-marked `1`-simplex `e` in
`Fun(PullbackCornerShape, N_dg)` is represented by a homotopy-commutative morphism of strict
cospans `(u, v, w, hf, hg) : (f₁, g₁) ⟶ (f₂, g₂)` in `ComplexCategory` whose components `u, v, w`
are `GeneratedWeakEquivalence`s. -/
theorem directDG_markedCospanEdge_extract_homotopyMorphism
    (e : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PullbackCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
    (he : (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1}).marked e) :
    ∃ (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory)
      (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Z₂) (g₂ : Y₂ ⟶ Z₂)
      (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂),
      GeneratedWeakEquivalence u ∧
      GeneratedWeakEquivalence v ∧
      GeneratedWeakEquivalence w ∧
      Nonempty (Homotopy (f₁.hom ≫ w.hom) (u.hom ≫ f₂.hom)) ∧
      Nonempty (Homotopy (g₁.hom ≫ w.hom) (v.hom ≫ g₂.hom)) ∧
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
        directDGCospanCornerVertex f₁ g₁ ∧
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
        directDGCospanCornerVertex f₂ g₂ ∧
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.left))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex u ∧
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.right))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex v ∧
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.one))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex w := by
  obtain ⟨X₁, Y₁, Z₁, f₁, g₁, hc₁⟩ :=
    directDGCospanVertex_strictRepresentable
      (((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e)
  obtain ⟨X₂, Y₂, Z₂, f₂, g₂, hc₂⟩ :=
    directDGCospanVertex_strictRepresentable
      (((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e)
  let eL : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve) _⦋1⦌ :=
    (internalHomPrecomp pullbackCornerLeftInclusion.{1} directDGHomotopyCoherentNerve).app
      (op ⦋1⦌) e
  let eR : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve) _⦋1⦌ :=
    (internalHomPrecomp pullbackCornerRightInclusion.{1} directDGHomotopyCoherentNerve).app
      (op ⦋1⦌) e
  have hdiag_eL : ∀ (i : Fin 2) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z),
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ i e =
        directDGCospanCornerVertex f g →
      SSet.yonedaEquiv
        (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1})) directDGHomotopyCoherentNerveQCat
          (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eL)) =
        directDGCoherentEdgeSimplex f := by
    intro i X Y Z f g hδ
    have hnat : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eL =
        (internalHomPrecomp pullbackCornerLeftInclusion.{1} directDGHomotopyCoherentNerve).app
          (op ⦋0⦌) (directDGCospanCornerVertex f g) := by
      rw [← hδ]
      exact sset_map_δ_naturality
        (internalHomPrecomp pullbackCornerLeftInclusion.{1} directDGHomotopyCoherentNerve) i e
    rw [hnat]
    have hcomp : functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat
          ((internalHomPrecomp pullbackCornerLeftInclusion.{1} directDGHomotopyCoherentNerve).app
            (op ⦋0⦌) (directDGCospanCornerVertex f g)) =
        pullbackCornerLeftInclusion.{1} ≫ directDGCospanCornerDiagram f g := by
      have hpf : functorQCatDiagramOfVertex (K := PullbackCornerShape.{1})
          directDGHomotopyCoherentNerveQCat (directDGCospanCornerVertex f g) =
          directDGCospanCornerDiagram f g :=
        functorQCatDiagramOfVertex_pullbackCornerVertexOfEdges _ _ _ _
      exact (functorQCatDiagramOfVertex_mapVertex_restriction pullbackCornerLeftInclusion.{1}
        directDGHomotopyCoherentNerveQCat (directDGCospanCornerVertex f g)).trans
        (by rw [hpf])
    rw [hcomp]
    dsimp only [directDGCospanCornerDiagram, pullbackCornerDiagramOfEdges]
    rw [pullbackCornerShape_isPushout.{1}.inl_desc]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv (directDGCoherentEdgeSimplex f)
  have hdiag_eR : ∀ (i : Fin 2) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z),
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ i e =
        directDGCospanCornerVertex f g →
      SSet.yonedaEquiv
        (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1})) directDGHomotopyCoherentNerveQCat
          (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eR)) =
        directDGCoherentEdgeSimplex g := by
    intro i X Y Z f g hδ
    have hnat : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eR =
        (internalHomPrecomp pullbackCornerRightInclusion.{1} directDGHomotopyCoherentNerve).app
          (op ⦋0⦌) (directDGCospanCornerVertex f g) := by
      rw [← hδ]
      exact sset_map_δ_naturality
        (internalHomPrecomp pullbackCornerRightInclusion.{1} directDGHomotopyCoherentNerve) i e
    rw [hnat]
    have hcomp : functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat
          ((internalHomPrecomp pullbackCornerRightInclusion.{1} directDGHomotopyCoherentNerve).app
            (op ⦋0⦌) (directDGCospanCornerVertex f g)) =
        pullbackCornerRightInclusion.{1} ≫ directDGCospanCornerDiagram f g := by
      have hpf : functorQCatDiagramOfVertex (K := PullbackCornerShape.{1})
          directDGHomotopyCoherentNerveQCat (directDGCospanCornerVertex f g) =
          directDGCospanCornerDiagram f g :=
        functorQCatDiagramOfVertex_pullbackCornerVertexOfEdges _ _ _ _
      exact (functorQCatDiagramOfVertex_mapVertex_restriction pullbackCornerRightInclusion.{1}
        directDGHomotopyCoherentNerveQCat (directDGCospanCornerVertex f g)).trans
        (by rw [hpf])
    rw [hcomp]
    dsimp only [directDGCospanCornerDiagram, pullbackCornerDiagramOfEdges]
    rw [pullbackCornerShape_isPushout.{1}.inr_desc]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv (directDGCoherentEdgeSimplex g)
  -- Extract strict edges `u, v, w` from the three vertex evaluations of `e`.
  let vL : PullbackCornerShape.{1} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.left)
  let vR : PullbackCornerShape.{1} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.right)
  let vO : PullbackCornerShape.{1} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.one)
  have hevL0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve vL).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pullbackCornerLeftInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  have hevL1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve vO).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pullbackCornerLeftInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  have hevR0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) eR =
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve vR).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pullbackCornerRightInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  have hevR1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) eR =
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve vO).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pullbackCornerRightInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  let edgeU : SSet.Edge (directDGCoherentVertex X₁) (directDGCoherentVertex X₂) :=
    { edge := (internalHomEvaluationAtVertex PullbackCornerShape.{1}
        directDGHomotopyCoherentNerve vL).app (op ⦋1⦌) e
      src_eq := by
        change directDGHomotopyCoherentNerve.δ (1 : Fin 2) _ = _
        rw [← hevL0]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 1 0]
        erw [hdiag_eL 1 f₁ g₁ hc₁.symm]
        exact directDGCoherentEdgeSimplex_delta_one f₁
      tgt_eq := by
        change directDGHomotopyCoherentNerve.δ (0 : Fin 2) _ = _
        rw [← hevL0]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 0 0]
        erw [hdiag_eL 0 f₂ g₂ hc₂.symm]
        exact directDGCoherentEdgeSimplex_delta_one f₂ }
  let edgeV : SSet.Edge (directDGCoherentVertex Y₁) (directDGCoherentVertex Y₂) :=
    { edge := (internalHomEvaluationAtVertex PullbackCornerShape.{1}
        directDGHomotopyCoherentNerve vR).app (op ⦋1⦌) e
      src_eq := by
        change directDGHomotopyCoherentNerve.δ (1 : Fin 2) _ = _
        rw [← hevR0]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eR 1 0]
        erw [hdiag_eR 1 f₁ g₁ hc₁.symm]
        exact directDGCoherentEdgeSimplex_delta_one g₁
      tgt_eq := by
        change directDGHomotopyCoherentNerve.δ (0 : Fin 2) _ = _
        rw [← hevR0]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eR 0 0]
        erw [hdiag_eR 0 f₂ g₂ hc₂.symm]
        exact directDGCoherentEdgeSimplex_delta_one g₂ }
  let edgeW : SSet.Edge (directDGCoherentVertex Z₁) (directDGCoherentVertex Z₂) :=
    { edge := (internalHomEvaluationAtVertex PullbackCornerShape.{1}
        directDGHomotopyCoherentNerve vO).app (op ⦋1⦌) e
      src_eq := by
        change directDGHomotopyCoherentNerve.δ (1 : Fin 2) _ = _
        rw [← hevL1]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 1 1]
        erw [hdiag_eL 1 f₁ g₁ hc₁.symm]
        exact directDGCoherentEdgeSimplex_delta_zero f₁
      tgt_eq := by
        change directDGHomotopyCoherentNerve.δ (0 : Fin 2) _ = _
        rw [← hevL1]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 0 1]
        erw [hdiag_eL 0 f₂ g₂ hc₂.symm]
        exact directDGCoherentEdgeSimplex_delta_zero f₂ }
  let u : X₁ ⟶ X₂ := (directDGCoherentEdgeEquiv X₁ X₂).symm edgeU
  let v : Y₁ ⟶ Y₂ := (directDGCoherentEdgeEquiv Y₁ Y₂).symm edgeV
  let w : Z₁ ⟶ Z₂ := (directDGCoherentEdgeEquiv Z₁ Z₂).symm edgeW
  have hu_eq : directDGCoherentEdgeSimplex u = edgeU.edge :=
    congrArg SSet.Edge.edge ((directDGCoherentEdgeEquiv X₁ X₂).apply_symm_apply edgeU)
  have hv_eq : directDGCoherentEdgeSimplex v = edgeV.edge :=
    congrArg SSet.Edge.edge ((directDGCoherentEdgeEquiv Y₁ Y₂).apply_symm_apply edgeV)
  have hw_eq : directDGCoherentEdgeSimplex w = edgeW.edge :=
    congrArg SSet.Edge.edge ((directDGCoherentEdgeEquiv Z₁ Z₂).apply_symm_apply edgeW)
  have hu_gen : GeneratedWeakEquivalence u :=
    directDGCoherentEdge_generatedWeakEquivalence_of_marked u (hu_eq.symm ▸ he vL)
  have hv_gen : GeneratedWeakEquivalence v :=
    directDGCoherentEdge_generatedWeakEquivalence_of_marked v (hv_eq.symm ▸ he vR)
  have hw_gen : GeneratedWeakEquivalence w :=
    directDGCoherentEdge_generatedWeakEquivalence_of_marked w (hw_eq.symm ▸ he vO)
  have hdm_comp : ∀ {A B C : ComplexCategory} (a : A ⟶ B) (b : B ⟶ C),
      directDGMorphism (a ≫ b) = directDGMorphism a ≫ directDGMorphism b := fun a b ↦ by
    apply directDGToComplexFunctor.map_injective
    rw [directDGToComplexFunctor_map_directDGMorphism, directDGToComplexFunctor.map_comp,
      directDGToComplexFunctor_map_directDGMorphism, directDGToComplexFunctor_map_directDGMorphism]
  have hcommL : directDGOrdinaryHomotopyFunctor.map (directDGMorphism (f₁ ≫ w)) =
      directDGOrdinaryHomotopyFunctor.map (directDGMorphism (u ≫ f₂)) := by
    rw [hdm_comp, hdm_comp, directDGOrdinaryHomotopyFunctor.map_comp,
      directDGOrdinaryHomotopyFunctor.map_comp]
    exact internalHom_arrow_comm_in_ho (Q := directDGHomotopyCoherentNerveQCat) eL
      ((CategoryTheory.nerve.edgeMk (directDGMorphism f₁)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism f₂)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism u)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism w)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      (hdiag_eL 1 f₁ g₁ hc₁.symm).symm
      (hdiag_eL 0 f₂ g₂ hc₂.symm).symm
      (hu_eq.trans hevL0.symm)
      (hw_eq.trans hevL1.symm)
  have hcommR : directDGOrdinaryHomotopyFunctor.map (directDGMorphism (g₁ ≫ w)) =
      directDGOrdinaryHomotopyFunctor.map (directDGMorphism (v ≫ g₂)) := by
    rw [hdm_comp, hdm_comp, directDGOrdinaryHomotopyFunctor.map_comp,
      directDGOrdinaryHomotopyFunctor.map_comp]
    exact internalHom_arrow_comm_in_ho (Q := directDGHomotopyCoherentNerveQCat) eR
      ((CategoryTheory.nerve.edgeMk (directDGMorphism g₁)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism g₂)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism v)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism w)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      (hdiag_eR 1 f₁ g₁ hc₁.symm).symm
      (hdiag_eR 0 f₂ g₂ hc₂.symm).symm
      (hv_eq.trans hevR0.symm)
      (hw_eq.trans hevR1.symm)
  exact ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, f₁, g₁, f₂, g₂, u, v, w,
    hu_gen, hv_gen, hw_gen,
    directDGCoherentEdge_nonempty_homotopy_of_ho_eq hcommL,
    directDGCoherentEdge_nonempty_homotopy_of_ho_eq hcommR,
    hc₁.symm, hc₂.symm, hu_eq.symm, hv_eq.symm, hw_eq.symm⟩

/-- **Strict homotopy-commutative span extraction**: dual to
`directDG_markedCospanEdge_extract_homotopyMorphism`, extracting a homotopy-commutative morphism
of strict spans `(u, v, w, hf, hg) : (f₁, g₁) ⟶ (f₂, g₂)` in `ComplexCategory` from any
pointwise-marked `1`-simplex `e` in `Fun(PushoutCornerShape, N_dg)`. -/
theorem directDG_markedSpanEdge_extract_homotopyMorphism
    (e : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PushoutCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
    (he : (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1}).marked e) :
    ∃ (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory)
      (f₁ : X₁ ⟶ Y₁) (g₁ : X₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : X₂ ⟶ Z₂)
      (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂),
      GeneratedWeakEquivalence u ∧
      GeneratedWeakEquivalence v ∧
      GeneratedWeakEquivalence w ∧
      Nonempty (Homotopy (f₁.hom ≫ v.hom) (u.hom ≫ f₂.hom)) ∧
      Nonempty (Homotopy (g₁.hom ≫ w.hom) (u.hom ≫ g₂.hom)) ∧
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
        directDGSpanCornerVertex f₁ g₁ ∧
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
        directDGSpanCornerVertex f₂ g₂ ∧
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.zero))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex u ∧
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.left))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex v ∧
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.right))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex w := by
  obtain ⟨X₁, Y₁, Z₁, f₁, g₁, hs₁⟩ :=
    directDGSpanVertex_strictRepresentable
      (((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e)
  obtain ⟨X₂, Y₂, Z₂, f₂, g₂, hs₂⟩ :=
    directDGSpanVertex_strictRepresentable
      (((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e)
  let eL : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve) _⦋1⦌ :=
    (internalHomPrecomp pushoutCornerLeftInclusion.{1} directDGHomotopyCoherentNerve).app
      (op ⦋1⦌) e
  let eR : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve) _⦋1⦌ :=
    (internalHomPrecomp pushoutCornerRightInclusion.{1} directDGHomotopyCoherentNerve).app
      (op ⦋1⦌) e
  have hdiag_eL : ∀ (i : Fin 2) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z),
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ i e =
        directDGSpanCornerVertex f g →
      SSet.yonedaEquiv
        (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1})) directDGHomotopyCoherentNerveQCat
          (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eL)) =
        directDGCoherentEdgeSimplex f := by
    intro i X Y Z f g hδ
    have hnat : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eL =
        (internalHomPrecomp pushoutCornerLeftInclusion.{1} directDGHomotopyCoherentNerve).app
          (op ⦋0⦌) (directDGSpanCornerVertex f g) := by
      rw [← hδ]
      exact sset_map_δ_naturality
        (internalHomPrecomp pushoutCornerLeftInclusion.{1} directDGHomotopyCoherentNerve) i e
    rw [hnat]
    have hcomp : functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat
          ((internalHomPrecomp pushoutCornerLeftInclusion.{1} directDGHomotopyCoherentNerve).app
            (op ⦋0⦌) (directDGSpanCornerVertex f g)) =
        pushoutCornerLeftInclusion.{1} ≫ directDGSpanCornerDiagram f g := by
      have hpf : functorQCatDiagramOfVertex (K := PushoutCornerShape.{1})
          directDGHomotopyCoherentNerveQCat (directDGSpanCornerVertex f g) =
          directDGSpanCornerDiagram f g :=
        functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges _ _ _ _
      exact (functorQCatDiagramOfVertex_mapVertex_restriction pushoutCornerLeftInclusion.{1}
        directDGHomotopyCoherentNerveQCat (directDGSpanCornerVertex f g)).trans
        (by rw [hpf])
    rw [hcomp]
    dsimp only [directDGSpanCornerDiagram, pushoutCornerDiagramOfEdges]
    rw [pushoutCornerShape_isPushout.{1}.inl_desc]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv (directDGCoherentEdgeSimplex f)
  have hdiag_eR : ∀ (i : Fin 2) {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z),
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ i e =
        directDGSpanCornerVertex f g →
      SSet.yonedaEquiv
        (functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1})) directDGHomotopyCoherentNerveQCat
          (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eR)) =
        directDGCoherentEdgeSimplex g := by
    intro i X Y Z f g hδ
    have hnat : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve).δ i eR =
        (internalHomPrecomp pushoutCornerRightInclusion.{1} directDGHomotopyCoherentNerve).app
          (op ⦋0⦌) (directDGSpanCornerVertex f g) := by
      rw [← hδ]
      exact sset_map_δ_naturality
        (internalHomPrecomp pushoutCornerRightInclusion.{1} directDGHomotopyCoherentNerve) i e
    rw [hnat]
    have hcomp : functorQCatDiagramOfVertex (K := (Δ[1] : SSet.{1}))
        directDGHomotopyCoherentNerveQCat
          ((internalHomPrecomp pushoutCornerRightInclusion.{1} directDGHomotopyCoherentNerve).app
            (op ⦋0⦌) (directDGSpanCornerVertex f g)) =
        pushoutCornerRightInclusion.{1} ≫ directDGSpanCornerDiagram f g := by
      have hpf : functorQCatDiagramOfVertex (K := PushoutCornerShape.{1})
          directDGHomotopyCoherentNerveQCat (directDGSpanCornerVertex f g) =
          directDGSpanCornerDiagram f g :=
        functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges _ _ _ _
      exact (functorQCatDiagramOfVertex_mapVertex_restriction pushoutCornerRightInclusion.{1}
        directDGHomotopyCoherentNerveQCat (directDGSpanCornerVertex f g)).trans
        (by rw [hpf])
    rw [hcomp]
    dsimp only [directDGSpanCornerDiagram, pushoutCornerDiagramOfEdges]
    rw [pushoutCornerShape_isPushout.{1}.inr_desc]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv (directDGCoherentEdgeSimplex g)
  let vZ : PushoutCornerShape.{1} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.zero)
  let vL : PushoutCornerShape.{1} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.left)
  let vR : PushoutCornerShape.{1} _⦋0⦌ :=
    ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.right)
  have hevL0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve vZ).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pushoutCornerLeftInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  have hevL1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve vL).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pushoutCornerLeftInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  have hevR0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) eR =
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve vZ).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pushoutCornerRightInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  have hevR1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerve
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) eR =
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve vR).app
        (op ⦋1⦌) e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (internalHomPrecomp_comp_evaluationAtVertex (Q := directDGHomotopyCoherentNerve)
        pushoutCornerRightInclusion.{1} (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (op ⦋1⦌)) e
    refine h.trans ?_
    congr 2
  let edgeU : SSet.Edge (directDGCoherentVertex X₁) (directDGCoherentVertex X₂) :=
    { edge := (internalHomEvaluationAtVertex PushoutCornerShape.{1}
        directDGHomotopyCoherentNerve vZ).app (op ⦋1⦌) e
      src_eq := by
        change directDGHomotopyCoherentNerve.δ (1 : Fin 2) _ = _
        rw [← hevL0]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 1 0]
        erw [hdiag_eL 1 f₁ g₁ hs₁.symm]
        exact directDGCoherentEdgeSimplex_delta_one f₁
      tgt_eq := by
        change directDGHomotopyCoherentNerve.δ (0 : Fin 2) _ = _
        rw [← hevL0]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 0 0]
        erw [hdiag_eL 0 f₂ g₂ hs₂.symm]
        exact directDGCoherentEdgeSimplex_delta_one f₂ }
  let edgeV : SSet.Edge (directDGCoherentVertex Y₁) (directDGCoherentVertex Y₂) :=
    { edge := (internalHomEvaluationAtVertex PushoutCornerShape.{1}
        directDGHomotopyCoherentNerve vL).app (op ⦋1⦌) e
      src_eq := by
        change directDGHomotopyCoherentNerve.δ (1 : Fin 2) _ = _
        rw [← hevL1]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 1 1]
        erw [hdiag_eL 1 f₁ g₁ hs₁.symm]
        exact directDGCoherentEdgeSimplex_delta_zero f₁
      tgt_eq := by
        change directDGHomotopyCoherentNerve.δ (0 : Fin 2) _ = _
        rw [← hevL1]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eL 0 1]
        erw [hdiag_eL 0 f₂ g₂ hs₂.symm]
        exact directDGCoherentEdgeSimplex_delta_zero f₂ }
  let edgeW : SSet.Edge (directDGCoherentVertex Z₁) (directDGCoherentVertex Z₂) :=
    { edge := (internalHomEvaluationAtVertex PushoutCornerShape.{1}
        directDGHomotopyCoherentNerve vR).app (op ⦋1⦌) e
      src_eq := by
        change directDGHomotopyCoherentNerve.δ (1 : Fin 2) _ = _
        rw [← hevR1]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eR 1 1]
        erw [hdiag_eR 1 f₁ g₁ hs₁.symm]
        exact directDGCoherentEdgeSimplex_delta_zero g₁
      tgt_eq := by
        change directDGHomotopyCoherentNerve.δ (0 : Fin 2) _ = _
        rw [← hevR1]
        erw [internalHom_arrow_eval_face (Q := directDGHomotopyCoherentNerveQCat) eR 0 1]
        erw [hdiag_eR 0 f₂ g₂ hs₂.symm]
        exact directDGCoherentEdgeSimplex_delta_zero g₂ }
  let u : X₁ ⟶ X₂ := (directDGCoherentEdgeEquiv X₁ X₂).symm edgeU
  let v : Y₁ ⟶ Y₂ := (directDGCoherentEdgeEquiv Y₁ Y₂).symm edgeV
  let w : Z₁ ⟶ Z₂ := (directDGCoherentEdgeEquiv Z₁ Z₂).symm edgeW
  have hu_eq : directDGCoherentEdgeSimplex u = edgeU.edge :=
    congrArg SSet.Edge.edge ((directDGCoherentEdgeEquiv X₁ X₂).apply_symm_apply edgeU)
  have hv_eq : directDGCoherentEdgeSimplex v = edgeV.edge :=
    congrArg SSet.Edge.edge ((directDGCoherentEdgeEquiv Y₁ Y₂).apply_symm_apply edgeV)
  have hw_eq : directDGCoherentEdgeSimplex w = edgeW.edge :=
    congrArg SSet.Edge.edge ((directDGCoherentEdgeEquiv Z₁ Z₂).apply_symm_apply edgeW)
  have hu_gen : GeneratedWeakEquivalence u :=
    directDGCoherentEdge_generatedWeakEquivalence_of_marked u (hu_eq.symm ▸ he vZ)
  have hv_gen : GeneratedWeakEquivalence v :=
    directDGCoherentEdge_generatedWeakEquivalence_of_marked v (hv_eq.symm ▸ he vL)
  have hw_gen : GeneratedWeakEquivalence w :=
    directDGCoherentEdge_generatedWeakEquivalence_of_marked w (hw_eq.symm ▸ he vR)
  have hdm_comp : ∀ {A B C : ComplexCategory} (a : A ⟶ B) (b : B ⟶ C),
      directDGMorphism (a ≫ b) = directDGMorphism a ≫ directDGMorphism b := fun a b ↦ by
    apply directDGToComplexFunctor.map_injective
    rw [directDGToComplexFunctor_map_directDGMorphism, directDGToComplexFunctor.map_comp,
      directDGToComplexFunctor_map_directDGMorphism, directDGToComplexFunctor_map_directDGMorphism]
  have hcommL : directDGOrdinaryHomotopyFunctor.map (directDGMorphism (f₁ ≫ v)) =
      directDGOrdinaryHomotopyFunctor.map (directDGMorphism (u ≫ f₂)) := by
    rw [hdm_comp, hdm_comp, directDGOrdinaryHomotopyFunctor.map_comp,
      directDGOrdinaryHomotopyFunctor.map_comp]
    exact internalHom_arrow_comm_in_ho (Q := directDGHomotopyCoherentNerveQCat) eL
      ((CategoryTheory.nerve.edgeMk (directDGMorphism f₁)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism f₂)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism u)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism v)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      (hdiag_eL 1 f₁ g₁ hs₁.symm).symm
      (hdiag_eL 0 f₂ g₂ hs₂.symm).symm
      (hu_eq.trans hevL0.symm)
      (hv_eq.trans hevL1.symm)
  have hcommR : directDGOrdinaryHomotopyFunctor.map (directDGMorphism (g₁ ≫ w)) =
      directDGOrdinaryHomotopyFunctor.map (directDGMorphism (u ≫ g₂)) := by
    rw [hdm_comp, hdm_comp, directDGOrdinaryHomotopyFunctor.map_comp,
      directDGOrdinaryHomotopyFunctor.map_comp]
    exact internalHom_arrow_comm_in_ho (Q := directDGHomotopyCoherentNerveQCat) eR
      ((CategoryTheory.nerve.edgeMk (directDGMorphism g₁)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism g₂)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism u)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      ((CategoryTheory.nerve.edgeMk (directDGMorphism w)).map
        directDGOrdinaryNerveToHomotopyCoherentNerve)
      (hdiag_eR 1 f₁ g₁ hs₁.symm).symm
      (hdiag_eR 0 f₂ g₂ hs₂.symm).symm
      (hu_eq.trans hevR0.symm)
      (hw_eq.trans hevR1.symm)
  exact ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, f₁, g₁, f₂, g₂, u, v, w,
    hu_gen, hv_gen, hw_gen,
    directDGCoherentEdge_nonempty_homotopy_of_ho_eq hcommL,
    directDGCoherentEdge_nonempty_homotopy_of_ho_eq hcommR,
    hs₁.symm, hs₂.symm, hu_eq.symm, hv_eq.symm, hw_eq.symm⟩

/-- **Direct-DG pullback Kan-extension marked-edge invariance from strict universal-square
comparison**: combines `directDG_pullbackKanExtension_invertsMarkedEdges_of_vertexZero`,
`directDG_markedCospanEdge_extract_homotopyMorphism`,
`generatedWeakEquivalence_eq_correctedWeakEquivalence`, and
`directDG_cospanPullbackHomotopyMap_localizedIsEquivalence` to discharge `hPbInv` once the
`(0, 0)`-vertex of `R(e)` is identified in `ho(directDGEquivalenceForcingQCat)` with
`dgCospanPullbackHomotopyMap u v w hf hg`. -/
theorem directDG_pullbackKanExtension_invertsMarkedEdges
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hIso : (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsClosedUnderIsomorphisms)
    (eCounit :
      letI := hDirect.pullbackKanExtension
      letI : Category
          (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat) ≅
        𝟙 _)
    (hPbStrict :
      letI := hDirect.pullbackKanExtension
      ∀ (e : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
        {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory}
        (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Z₂) (g₂ : Y₂ ⟶ Z₂)
        (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂)
        (hf : Homotopy (f₁.hom ≫ w.hom) (u.hom ≫ f₂.hom))
        (hg : Homotopy (g₁.hom ≫ w.hom) (v.hom ≫ g₂.hom)),
        ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
          directDGCospanCornerVertex f₁ g₁ →
        ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
          directDGCospanCornerVertex f₂ g₂ →
        (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
          (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.left))).app
            (op ⦋1⦌) e = directDGCoherentEdgeSimplex u →
        (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
          (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.right))).app
            (op ⦋1⦌) e = directDGCoherentEdgeSimplex v →
        (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
          (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.one))).app
            (op ⦋1⦌) e = directDGCoherentEdgeSimplex w →
        let a := ((SSet.Edge.mk' e).map
          ((Bicategory.rightAdjoint
              (pullbackRestriction directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory SquareShape.{1}
                  directDGHomotopyCoherentNerveQCat)
                (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                  directDGHomotopyCoherentNerveQCat)) ≫
            functorQCatPostcomp SquareShape.{1}
              directDGCoherentNerveToLocalizedQCatMap).hom ≫
            internalHomEvaluationAtVertex SquareShape.{1}
              directDGEquivalenceForcingQCat.obj squareShapeVertex00.{1})).edge
        let b := ((CategoryTheory.nerve.edgeMk
          (dgCospanPullbackHomotopyMap u v w hf hg)).map
            metrizableComplexNerveToLocalizedDirectDGQCat).edge
        ∃ (φ₁ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) b))
          (φ₂ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) b)),
          edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
            φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b)) :
    letI := hDirect.pullbackKanExtension
    InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  let _ := hDirect.pullbackKanExtension
  refine directDG_pullbackKanExtension_invertsMarkedEdges_of_vertexZero hDirect eCounit ?_
  intro e he
  obtain ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, f₁, g₁, f₂, g₂, u, v, w,
    hu_gen, hv_gen, hw_gen, ⟨hf⟩, ⟨hg⟩, hc₁, hc₂, heu, hev, hew⟩ :=
    directDG_markedCospanEdge_extract_homotopyMorphism e he
  have hGenEq := generatedWeakEquivalence_eq_correctedWeakEquivalence hIso
  have hu : CorrectedWeakEquivalence u := hGenEq ▸ hu_gen
  have hv : CorrectedWeakEquivalence v := hGenEq ▸ hv_gen
  have hw : CorrectedWeakEquivalence w := hGenEq ▸ hw_gen
  obtain ⟨φ₁, φ₂, hcomm⟩ := hPbStrict e f₁ g₁ f₂ g₂ u v w hf hg hc₁ hc₂ heu hev hew
  have hb : EdgeIsEquivalence
      (SSet.Edge.mk' ((CategoryTheory.nerve.edgeMk
        (dgCospanPullbackHomotopyMap u v w hf hg)).map
          metrizableComplexNerveToLocalizedDirectDGQCat).edge) :=
    edgeIsEquivalence_of_edge_eq_vert
      (directDG_cospanPullbackHomotopyMap_localizedIsEquivalence u v w hf hg hu hv hw) rfl
  exact edgeIsEquivalence_of_edge_eq_vert
    (edgeIsEquivalence_of_hoArrowIso (Q := directDGEquivalenceForcingQCat) φ₁ φ₂ hcomm hb) rfl

/-- **Direct-DG pushout Kan-extension marked-edge invariance from strict universal-square
comparison**: dual to `directDG_pullbackKanExtension_invertsMarkedEdges`. -/
theorem directDG_pushoutKanExtension_invertsMarkedEdges
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hIso : (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsClosedUnderIsomorphisms)
    (eUnit :
      letI := hDirect.pushoutKanExtension
      letI : Category
          (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      𝟙 _ ≅
        Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat))
    (hPoStrict :
      letI := hDirect.pushoutKanExtension
      ∀ (e : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
        {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory}
        (f₁ : X₁ ⟶ Y₁) (g₁ : X₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : X₂ ⟶ Z₂)
        (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂)
        (hf : Homotopy (f₁.hom ≫ v.hom) (u.hom ≫ f₂.hom))
        (hg : Homotopy (g₁.hom ≫ w.hom) (u.hom ≫ g₂.hom)),
        ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
          directDGSpanCornerVertex f₁ g₁ →
        ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
          directDGSpanCornerVertex f₂ g₂ →
        (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
          (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.zero))).app
            (op ⦋1⦌) e = directDGCoherentEdgeSimplex u →
        (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
          (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.left))).app
            (op ⦋1⦌) e = directDGCoherentEdgeSimplex v →
        (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
          (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.right))).app
            (op ⦋1⦌) e = directDGCoherentEdgeSimplex w →
        let a := ((SSet.Edge.mk' e).map
          ((Bicategory.leftAdjoint
              (pushoutRestriction directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory SquareShape.{1}
                  directDGHomotopyCoherentNerveQCat)
                (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                  directDGHomotopyCoherentNerveQCat)) ≫
            functorQCatPostcomp SquareShape.{1}
              directDGCoherentNerveToLocalizedQCatMap).hom ≫
            internalHomEvaluationAtVertex SquareShape.{1}
              directDGEquivalenceForcingQCat.obj squareShapeVertex11.{1})).edge
        let b := ((CategoryTheory.nerve.edgeMk
          (dgSpanPushoutHomotopyMap u v w hf hg)).map
            metrizableComplexNerveToLocalizedDirectDGQCat).edge
        ∃ (φ₁ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) b))
          (φ₂ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) b)),
          edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
            φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b)) :
    letI := hDirect.pushoutKanExtension
    InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  let _ := hDirect.pushoutKanExtension
  refine directDG_pushoutKanExtension_invertsMarkedEdges_of_vertexOne hDirect eUnit ?_
  intro e he
  obtain ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, f₁, g₁, f₂, g₂, u, v, w,
    hu_gen, hv_gen, hw_gen, ⟨hf⟩, ⟨hg⟩, hs₁, hs₂, heu, hev, hew⟩ :=
    directDG_markedSpanEdge_extract_homotopyMorphism e he
  have hGenEq := generatedWeakEquivalence_eq_correctedWeakEquivalence hIso
  have hu : CorrectedWeakEquivalence u := hGenEq ▸ hu_gen
  have hv : CorrectedWeakEquivalence v := hGenEq ▸ hv_gen
  have hw : CorrectedWeakEquivalence w := hGenEq ▸ hw_gen
  obtain ⟨φ₁, φ₂, hcomm⟩ := hPoStrict e f₁ g₁ f₂ g₂ u v w hf hg hs₁ hs₂ heu hev hew
  have hb : EdgeIsEquivalence
      (SSet.Edge.mk' ((CategoryTheory.nerve.edgeMk
        (dgSpanPushoutHomotopyMap u v w hf hg)).map
          metrizableComplexNerveToLocalizedDirectDGQCat).edge) :=
    edgeIsEquivalence_of_edge_eq_vert
      (directDG_spanPushoutHomotopyMap_localizedIsEquivalence u v w hf hg hu hv hw) rfl
  exact edgeIsEquivalence_of_edge_eq_vert
    (edgeIsEquivalence_of_hoArrowIso (Q := directDGEquivalenceForcingQCat) φ₁ φ₂ hcomm hb) rfl

/-- Direct-DG vertical-target edge marking on `Fun(Δ[1], N_dg)`. -/
noncomputable abbrev directDGArrowVerticalTargetEdgeMarking :
    EdgeMarking ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) :=
  arrowVerticalTargetEdgeMarking (A := directDGHomotopyCoherentNerveQCat) directDGQCatEdgeMarking

/-- Direct-DG vertical-source edge marking on `Fun(Δ[1], N_dg)`. -/
noncomputable abbrev directDGArrowVerticalSourceEdgeMarking :
    EdgeMarking ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) :=
  arrowVerticalSourceEdgeMarking (A := directDGHomotopyCoherentNerveQCat) directDGQCatEdgeMarking

/-- Direct-DG target base-change first map strictly inverts vertical-target marked edges. -/
theorem directDG_targetBaseChangeFirstMap_invertsVerticalMarking :
    InvertsMarkedEdges directDGArrowVerticalTargetEdgeMarking
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom :=
  arrowVertexBaseChangeFirstMap_invertsVerticalMarking
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    directDGQCat_invertsMarkedEdges

/-- Direct-DG source base-change first map strictly inverts vertical-source marked edges. -/
theorem directDG_sourceBaseChangeFirstMap_invertsVerticalMarking :
    InvertsMarkedEdges directDGArrowVerticalSourceEdgeMarking
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom :=
  arrowVertexBaseChangeFirstMap_invertsVerticalMarking
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    directDGQCat_invertsMarkedEdges

/-- Vertical-target localization reduction for the direct-DG target base-change first map. -/
theorem directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization_vert
    (hVertLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowVerticalTargetEdgeMarking
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
        ((arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges) :=
  isWLocalizationEquivalence_arrowVertexBaseChangeFirstMap_of_verticalLocalization
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    directDGQCat_invertsMarkedEdges hVertLoc hReflect

/-- Vertical-source localization reduction for the direct-DG source base-change first map. -/
theorem directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization_vert
    (hVertLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowVerticalSourceEdgeMarking
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
        ((arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges) :=
  isWLocalizationEquivalence_arrowVertexBaseChangeFirstMap_of_verticalLocalization
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    directDGQCat_invertsMarkedEdges hVertLoc hReflect

/-- **End-to-end direct-DG arrow localization from vertical-target localization,
base-change reflection, and simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_verticalTargetLocalization_and_simplex_horn
    (hVertLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowVerticalTargetEdgeMarking
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
        ((arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_targetBaseChange
    (directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization_vert
      hVertLoc hReflect)
    (directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hhorn)

/-- **End-to-end direct-DG arrow localization from vertical-source localization,
base-change reflection, and simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_verticalSourceLocalization_and_simplex_horn
    (hVertLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowVerticalSourceEdgeMarking
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
        ((arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_sourceBaseChange
    (directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization_vert
      hVertLoc hReflect)
    (directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hhorn)

end DirectDGKanAndVerticalExports

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
