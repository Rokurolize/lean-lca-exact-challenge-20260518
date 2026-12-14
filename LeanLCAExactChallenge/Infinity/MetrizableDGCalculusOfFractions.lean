/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationStability

/-!
# Exact/Verdier calculus of fractions for `CorrectedWeakEquivalence`

This module develops the strict two-sided calculus of fractions for `CorrectedWeakEquivalence`
in `ComplexCategory`, together with roof representation in the homotopy category of
`directDGEquivalenceForcingQCat` and diagram-level essential surjectivity and pointwise
localization criteria for `functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap`.

## Main results

1. **Strict mapping-cone shear isomorphisms & two-sided stability of `CorrectedWeakEquivalence`**:
   - `correctedWeakEquivalence_dgMappingCone_acyclic_iff`: a chain map `f : K ⟶ L` is a
     `CorrectedWeakEquivalence` if and only if `(dgMappingConeObject f).obj` is exact-acyclic
     with cycle objects.
   - `mappingCone_dgSpanPushoutInr_iso`, `mappingCone_dgSpanPushoutInl_iso`: strict cochain-complex
     isomorphisms identifying `Cone(dgSpanPushoutInr f g) ≅ Cone(f) ⊞ Cone(𝟙 Z)` and
     `Cone(dgSpanPushoutInl f g) ≅ Cone(-g) ⊞ Cone(𝟙 Y)`.
   - `mappingCone_dgCospanPullbackFst_iso`, `mappingCone_dgCospanPullbackSnd_iso`: strict
     cochain-complex isomorphisms identifying `Cone(dgCospanPullbackFst f g) ≅ Cone(𝟙 X) ⊞ Cone(-g)`
     and `Cone(dgCospanPullbackSnd f g) ≅ Cone(𝟙 Y) ⊞ Cone(f)`.
   - `correctedWeakEquivalence_dgCospanPullbackFst`, `correctedWeakEquivalence_dgCospanPullbackSnd`,
     `correctedWeakEquivalence_dgSpanPushoutInr` (aliased as `correctedWeakEquivalence_dgSpanPushoutSnd`),
     `correctedWeakEquivalence_dgSpanPushoutInl` (aliased as `correctedWeakEquivalence_dgSpanPushoutFst`):
     unconditional base-change and cobase-change stability of `CorrectedWeakEquivalence`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped ZeroObject

local instance dgCalcFrac_hasBinaryBiproducts : HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

local instance dgCalcFrac_cochainHasBinaryBiproducts :
    HasBinaryBiproducts (CochainComplex MetrizableLCA.{0} ℤ) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-! ## Section 1: Strict two-sided calculus of fractions for `CorrectedWeakEquivalence` -/

section StrictMappingConeCalculus

/-- A chain map `f : K ⟶ L` in `ComplexCategory` is a `CorrectedWeakEquivalence` if and only if
its mapping cone `dgMappingConeObject f` is exact-acyclic with cycle objects. -/
theorem correctedWeakEquivalence_dgMappingCone_acyclic_iff
    {K L : ComplexCategory} (f : K ⟶ L) :
    CorrectedWeakEquivalence f ↔
      exactAcyclicWithCycles MetrizableLCA.{0} (dgMappingConeObject f).obj :=
  Iff.rfl

/-- `CorrectedWeakEquivalence` is invariant under negation of morphisms. -/
theorem correctedWeakEquivalence_neg_iff
    {K L : ComplexCategory} (f : K ⟶ L) :
    CorrectedWeakEquivalence (-f) ↔ CorrectedWeakEquivalence f := by
  let ι := (boundedCochainComplex MetrizableLCA.{0}).ι
  let eK : ι.obj K ≅ ι.obj K :=
    { hom := -𝟙 (ι.obj K)
      inv := -𝟙 (ι.obj K)
      hom_inv_id := by simp
      inv_hom_id := by simp }
  have hcomm : ι.map (-f) ≫ (Iso.refl (ι.obj L)).hom = eK.hom ≫ ι.map f := by
    simp only [Iso.refl_hom, Category.comp_id, eK, Preadditive.neg_comp, Category.id_comp]
    change (-f).hom = -f.hom
    rfl
  exact exactAcyclicWithCycles_mappingCone_congr_iff MetrizableLCA.{0} eK (Iso.refl _) hcomm

section GeneralCochainShear

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

private theorem mc_inl_v_d {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (CochainComplex.mappingCone.inl φ).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone φ).d n (n + 1) =
    -(K.d (n + 1) (n + 2) ≫ (CochainComplex.mappingCone.inl φ).v (n + 2) (n + 1) (by omega)) +
      φ.f (n + 1) ≫ (CochainComplex.mappingCone.inr φ).f (n + 1) := by
  have h := CochainComplex.mappingCone.inl_v_d φ (n + 1) n (n + 2) (by omega) (by omega)
  rw [h]
  abel

private lemma cochainBiprod_ext_from
    {A B : CochainComplex C ℤ} (n : ℤ) {T : C} {u₁ u₂ : (A ⊞ B).X n ⟶ T}
    (hL : (Limits.biprod.inl : A ⟶ A ⊞ B).f n ≫ u₁ = (Limits.biprod.inl : A ⟶ A ⊞ B).f n ≫ u₂)
    (hR : (Limits.biprod.inr : B ⟶ A ⊞ B).f n ≫ u₁ = (Limits.biprod.inr : B ⟶ A ⊞ B).f n ≫ u₂) :
    u₁ = u₂ := by
  have htot : (Limits.biprod.fst : A ⊞ B ⟶ A).f n ≫ (Limits.biprod.inl : A ⟶ A ⊞ B).f n +
      (Limits.biprod.snd : A ⊞ B ⟶ B).f n ≫ (Limits.biprod.inr : B ⟶ A ⊞ B).f n =
      𝟙 ((A ⊞ B).X n) := by
    have h := congrArg (fun φ : A ⊞ B ⟶ A ⊞ B ↦ φ.f n) (Limits.biprod.total (X := A) (Y := B))
    simp at h ⊢
  calc u₁ = 𝟙 _ ≫ u₁ := (Category.id_comp _).symm
    _ = ((Limits.biprod.fst : A ⊞ B ⟶ A).f n ≫ (Limits.biprod.inl : A ⟶ A ⊞ B).f n +
          (Limits.biprod.snd : A ⊞ B ⟶ B).f n ≫ (Limits.biprod.inr : B ⟶ A ⊞ B).f n) ≫ u₁ := by
        rw [htot]
    _ = (Limits.biprod.fst : A ⊞ B ⟶ A).f n ≫ ((Limits.biprod.inl : A ⟶ A ⊞ B).f n ≫ u₁) +
          (Limits.biprod.snd : A ⊞ B ⟶ B).f n ≫ ((Limits.biprod.inr : B ⟶ A ⊞ B).f n ≫ u₁) := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    _ = (Limits.biprod.fst : A ⊞ B ⟶ A).f n ≫ ((Limits.biprod.inl : A ⟶ A ⊞ B).f n ≫ u₂) +
          (Limits.biprod.snd : A ⊞ B ⟶ B).f n ≫ ((Limits.biprod.inr : B ⟶ A ⊞ B).f n ≫ u₂) := by
        rw [hL, hR]
    _ = ((Limits.biprod.fst : A ⊞ B ⟶ A).f n ≫ (Limits.biprod.inl : A ⟶ A ⊞ B).f n +
          (Limits.biprod.snd : A ⊞ B ⟶ B).f n ≫ (Limits.biprod.inr : B ⟶ A ⊞ B).f n) ≫ u₂ := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    _ = u₂ := by rw [htot, Category.id_comp]

@[simp]
private lemma cochainBiprod_inl_fst_f (A B : CochainComplex C ℤ) (n : ℤ) :
    (Limits.biprod.inl : A ⟶ A ⊞ B).f n ≫ (Limits.biprod.fst : A ⊞ B ⟶ A).f n = 𝟙 (A.X n) := by
  simp

@[simp]
private lemma cochainBiprod_inl_snd_f (A B : CochainComplex C ℤ) (n : ℤ) :
    (Limits.biprod.inl : A ⟶ A ⊞ B).f n ≫ (Limits.biprod.snd : A ⊞ B ⟶ B).f n = 0 := by
  simp

@[simp]
private lemma cochainBiprod_inr_fst_f (A B : CochainComplex C ℤ) (n : ℤ) :
    (Limits.biprod.inr : B ⟶ A ⊞ B).f n ≫ (Limits.biprod.fst : A ⊞ B ⟶ A).f n = 0 := by
  simp

@[simp]
private lemma cochainBiprod_inr_snd_f (A B : CochainComplex C ℤ) (n : ℤ) :
    (Limits.biprod.inr : B ⟶ A ⊞ B).f n ≫ (Limits.biprod.snd : A ⊞ B ⟶ B).f n = 𝟙 (B.X n) := by
  simp

/-! ### Pushout-leg mapping-cone shear isomorphism -/

private def spanInrShearForwardX
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) (n : ℤ) :
    (CochainComplex.mappingCone
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).X n ⟶
      (CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).X n :=
  let m : X ⟶ Y ⊞ Z := Limits.biprod.lift f h
  let r : Z ⟶ CochainComplex.mappingCone m := Limits.biprod.inr ≫ CochainComplex.mappingCone.inr m
  let pZ1 := (CochainComplex.mappingCone.fst r).1.v n (n + 1) rfl
  let pX1 := (CochainComplex.mappingCone.snd r).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.fst m).1.v n (n + 1) rfl
  let pY0 := (CochainComplex.mappingCone.snd r).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.snd m).v n n (add_zero n) ≫ (Limits.biprod.fst : Y ⊞ Z ⟶ Y).f n
  let pZ0 := (CochainComplex.mappingCone.snd r).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.snd m).v n n (add_zero n) ≫ (Limits.biprod.snd : Y ⊞ Z ⟶ Z).f n
  let inlT := (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
    CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n
  let inrT := (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
    CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n
  pZ1 ≫ (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 1) n (by omega) ≫ inrT +
    pX1 ≫ ((CochainComplex.mappingCone.inl f).v (n + 1) n (by omega) ≫ inlT +
      h.f (n + 1) ≫ (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 1) n (by omega) ≫ inrT) +
    pY0 ≫ (CochainComplex.mappingCone.inr f).f n ≫ inlT +
    pZ0 ≫ (CochainComplex.mappingCone.inr (𝟙 Z)).f n ≫ inrT

private def spanInrShearBackwardX
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) (n : ℤ) :
    (CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).X n ⟶
      (CochainComplex.mappingCone
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).X n :=
  let m : X ⟶ Y ⊞ Z := Limits.biprod.lift f h
  let r : Z ⟶ CochainComplex.mappingCone m := Limits.biprod.inr ≫ CochainComplex.mappingCone.inr m
  let fstT := (Limits.biprod.fst : CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z) ⟶
    CochainComplex.mappingCone f).f n
  let sndT := (Limits.biprod.snd : CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z) ⟶
    CochainComplex.mappingCone (𝟙 Z)).f n
  let qX1 := fstT ≫ (CochainComplex.mappingCone.fst f).1.v n (n + 1) rfl
  let qY0 := fstT ≫ (CochainComplex.mappingCone.snd f).v n n (add_zero n)
  let qZ1 := sndT ≫ (CochainComplex.mappingCone.fst (𝟙 Z)).1.v n (n + 1) rfl
  let qZ0 := sndT ≫ (CochainComplex.mappingCone.snd (𝟙 Z)).v n n (add_zero n)
  qX1 ≫ ((CochainComplex.mappingCone.inl m).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr r).f n -
    h.f (n + 1) ≫ (CochainComplex.mappingCone.inl r).v (n + 1) n (by omega)) +
    qY0 ≫ (Limits.biprod.inl : Y ⟶ Y ⊞ Z).f n ≫ (CochainComplex.mappingCone.inr m).f n ≫
      (CochainComplex.mappingCone.inr r).f n +
    qZ1 ≫ (CochainComplex.mappingCone.inl r).v (n + 1) n (by omega) +
    qZ0 ≫ (Limits.biprod.inr : Z ⟶ Y ⊞ Z).f n ≫ (CochainComplex.mappingCone.inr m).f n ≫
      (CochainComplex.mappingCone.inr r).f n

private lemma spanInrShear_ext_from
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) (n : ℤ)
    {T : C} {u₁ u₂ : (CochainComplex.mappingCone
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).X n ⟶ T}
    (h1 : (CochainComplex.mappingCone.inl
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).v
          (n + 1) n (by omega) ≫ u₁ =
      (CochainComplex.mappingCone.inl
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).v
          (n + 1) n (by omega) ≫ u₂)
    (h2 : (CochainComplex.mappingCone.inl (Limits.biprod.lift f h)).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫ u₁ =
      (CochainComplex.mappingCone.inl (Limits.biprod.lift f h)).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫ u₂)
    (h3 : (Limits.biprod.inl : Y ⟶ Y ⊞ Z).f n ≫
        (CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫ u₁ =
      (Limits.biprod.inl : Y ⟶ Y ⊞ Z).f n ≫
        (CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫ u₂)
    (h4 : (Limits.biprod.inr : Z ⟶ Y ⊞ Z).f n ≫
        (CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫ u₁ =
      (Limits.biprod.inr : Z ⟶ Y ⊞ Z).f n ≫
        (CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫ u₂) :
    u₁ = u₂ := by
  apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
  · exact h1
  · apply CochainComplex.mappingCone.ext_from (Limits.biprod.lift f h) (n + 1) n rfl
    · simpa only [Category.assoc] using h2
    · apply cochainBiprod_ext_from n
      · simpa only [Category.assoc] using h3
      · simpa only [Category.assoc] using h4

private lemma spanInrShear_rhs_ext_from
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ)
    {T : C} {u₁ u₂ : (CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).X n ⟶ T}
    (h1 : (CochainComplex.mappingCone.inl f).v (n + 1) n (by omega) ≫
        (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₁ =
      (CochainComplex.mappingCone.inl f).v (n + 1) n (by omega) ≫
        (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₂)
    (h2 : (CochainComplex.mappingCone.inr f).f n ≫
        (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₁ =
      (CochainComplex.mappingCone.inr f).f n ≫
        (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₂)
    (h3 : (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 1) n (by omega) ≫
        (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₁ =
      (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 1) n (by omega) ≫
        (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₂)
    (h4 : (CochainComplex.mappingCone.inr (𝟙 Z)).f n ≫
        (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₁ =
      (CochainComplex.mappingCone.inr (𝟙 Z)).f n ≫
        (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n ≫ u₂) :
    u₁ = u₂ := by
  apply cochainBiprod_ext_from n
  · apply CochainComplex.mappingCone.ext_from f (n + 1) n rfl
    · simpa only [Category.assoc] using h1
    · simpa only [Category.assoc] using h2
  · apply CochainComplex.mappingCone.ext_from (𝟙 Z) (n + 1) n rfl
    · simpa only [Category.assoc] using h3
    · simpa only [Category.assoc] using h4

@[reassoc]
private lemma spanInrShearForwardX_Z1
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) (n : ℤ) :
    (CochainComplex.mappingCone.inl
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).v
        (n + 1) n (by omega) ≫ spanInrShearForwardX f h n =
      (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 1) n (by omega) ≫
        (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n := by
  simp [spanInrShearForwardX, Preadditive.comp_add, Category.assoc]

@[reassoc]
private lemma spanInrShearForwardX_X1
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) (n : ℤ) :
    (CochainComplex.mappingCone.inl (Limits.biprod.lift f h)).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫
        spanInrShearForwardX f h n =
      (CochainComplex.mappingCone.inl f).v (n + 1) n (by omega) ≫
          (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
            CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n +
        h.f (n + 1) ≫ (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 1) n (by omega) ≫
          (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
            CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n := by
  simp [spanInrShearForwardX, Preadditive.comp_add, Category.assoc]

@[reassoc]
private lemma spanInrShearForwardX_Y0
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) (n : ℤ) :
    (Limits.biprod.inl : Y ⟶ Y ⊞ Z).f n ≫
        (CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫
        spanInrShearForwardX f h n =
      (CochainComplex.mappingCone.inr f).f n ≫
        (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n := by
  simp [spanInrShearForwardX, Preadditive.comp_add, Category.assoc]

@[reassoc]
private lemma spanInrShearForwardX_Z0
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) (n : ℤ) :
    (Limits.biprod.inr : Z ⟶ Y ⊞ Z).f n ≫
        (CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n ≫
        (CochainComplex.mappingCone.inr
          (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h))).f n ≫
        spanInrShearForwardX f h n =
      (CochainComplex.mappingCone.inr (𝟙 Z)).f n ≫
        (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
          CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f n := by
  simp [spanInrShearForwardX, Preadditive.comp_add, Category.assoc]

/-- Strict cochain-complex isomorphism
`Cone(biprod.inr ≫ inr (biprod.lift f h)) ≅ Cone(f) ⊞ Cone(𝟙 Z)`. -/
def mappingConeBiprodInrCompConeInrIso
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (h : X ⟶ Z) :
    CochainComplex.mappingCone
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift f h)) ≅
      CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z) := by
  let m := Limits.biprod.lift f h
  let r := Limits.biprod.inr ≫ CochainComplex.mappingCone.inr m
  let hom : CochainComplex.mappingCone r ⟶
      CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z) :=
    { f := spanInrShearForwardX f h
      comm' := fun n k hnk ↦ by
        simp only [ComplexShape.up_Rel] at hnk
        subst hnk
        apply spanInrShear_ext_from f h n
        · -- Z^{n+1}
          rw [spanInrShearForwardX_Z1_assoc,
            ← Category.assoc _ (CochainComplex.mappingCone r |>.d n (n + 1)),
            mc_inl_v_d r n, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
            Category.assoc]
          have h1 : (CochainComplex.mappingCone.inl r).v (n + 2) (n + 1) (by omega) ≫
              spanInrShearForwardX f h (n + 1) =
            (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 2) (n + 1) (by omega) ≫
              (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
                CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f (n + 1) := by
            have h1' := spanInrShearForwardX_Z1 f h (n + 1)
            have heq : n + 1 + 1 = n + 2 := by omega
            grind
          have h2 : r.f (n + 1) ≫ (CochainComplex.mappingCone.inr r).f (n + 1) ≫
              spanInrShearForwardX f h (n + 1) =
            (CochainComplex.mappingCone.inr (𝟙 Z)).f (n + 1) ≫
              (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
                CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f (n + 1) := by
            simpa [r, m, Category.assoc] using spanInrShearForwardX_Z0 f h (n + 1)
          rw [h1, h2]
          rw [(Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
              CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).comm n (n + 1),
            ← Category.assoc, mc_inl_v_d (𝟙 Z) n]
          simp [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc]
        · -- X^{n+1}
          rw [← Category.assoc ((CochainComplex.mappingCone.inl m).v (n + 1) n _),
            ← Category.assoc _ (spanInrShearForwardX f h n),
            Category.assoc ((CochainComplex.mappingCone.inl m).v (n + 1) n _),
            spanInrShearForwardX_X1]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr r).f n),
            (CochainComplex.mappingCone.inr r).comm n (n + 1),
            Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inl (Limits.biprod.lift f h)).v (n + 1) n _),
            mc_inl_v_d m n]
          simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc]
          have h1 : (CochainComplex.mappingCone.inl m).v (n + 2) (n + 1) (by omega) ≫
              (CochainComplex.mappingCone.inr r).f (n + 1) ≫ spanInrShearForwardX f h (n + 1) =
            (CochainComplex.mappingCone.inl f).v (n + 2) (n + 1) (by omega) ≫
                (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
                  CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f (n + 1) +
              h.f (n + 2) ≫ (CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 2) (n + 1) (by omega) ≫
                (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
                  CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f (n + 1) := by
            have h1' := spanInrShearForwardX_X1 f h (n + 1)
            have heq : n + 1 + 1 = n + 2 := by omega
            grind
          have h2 : m.f (n + 1) ≫ (CochainComplex.mappingCone.inr m).f (n + 1) ≫
              (CochainComplex.mappingCone.inr r).f (n + 1) ≫ spanInrShearForwardX f h (n + 1) =
            f.f (n + 1) ≫ (CochainComplex.mappingCone.inr f).f (n + 1) ≫
                (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
                  CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f (n + 1) +
              h.f (n + 1) ≫ (CochainComplex.mappingCone.inr (𝟙 Z)).f (n + 1) ≫
                (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
                  CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).f (n + 1) := by
            have hm_hom : m = f ≫ Limits.biprod.inl + h ≫ Limits.biprod.inr := by
              apply Limits.biprod.hom_ext <;> simp [m]
            have hm : m.f (n + 1) = f.f (n + 1) ≫ (Limits.biprod.inl : Y ⟶ Y ⊞ Z).f (n + 1) +
                h.f (n + 1) ≫ (Limits.biprod.inr : Z ⟶ Y ⊞ Z).f (n + 1) := by
              simpa using congrArg (fun φ : X ⟶ Y ⊞ Z ↦ φ.f (n + 1)) hm_hom
            rw [hm, Preadditive.add_comp, Category.assoc, Category.assoc]
            rw [spanInrShearForwardX_Y0 f h (n + 1), spanInrShearForwardX_Z0 f h (n + 1)]
          rw [h1, h2]
          rw [(Limits.biprod.inl : CochainComplex.mappingCone f ⟶
              CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).comm n (n + 1),
            ← Category.assoc ((CochainComplex.mappingCone.inl f).v (n + 1) n _),
            mc_inl_v_d f n]
          rw [(Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
              CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).comm n (n + 1),
            ← Category.assoc ((CochainComplex.mappingCone.inl (𝟙 Z)).v (n + 1) n _),
            mc_inl_v_d (𝟙 Z) n]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
            Preadditive.comp_neg, Category.assoc, HomologicalComplex.id_f, Category.id_comp]
          rw [← Category.assoc (X.d (n + 1) (n + 2)) (h.f (n + 2)), ← h.comm (n + 1) (n + 2)]
          simp only [Category.assoc]
          abel
        · -- Y^n
          rw [spanInrShearForwardX_Y0_assoc,
            (Limits.biprod.inl : CochainComplex.mappingCone f ⟶
              CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).comm n (n + 1),
            ← Category.assoc, (CochainComplex.mappingCone.inr f).comm n (n + 1), Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr r).f n),
            (CochainComplex.mappingCone.inr r).comm n (n + 1),
            Category.assoc,
            ← Category.assoc ((CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n)
              ((CochainComplex.mappingCone m).d n (n + 1)),
            (CochainComplex.mappingCone.inr m).comm n (n + 1),
            Category.assoc,
            ← Category.assoc ((Limits.biprod.inl : Y ⟶ Y ⊞ Z).f n) ((Y ⊞ Z).d n (n + 1)),
            (Limits.biprod.inl : Y ⟶ Y ⊞ Z).comm n (n + 1),
            Category.assoc, spanInrShearForwardX_Y0 f h (n + 1)]
        · -- Z^n
          rw [spanInrShearForwardX_Z0_assoc,
            (Limits.biprod.inr : CochainComplex.mappingCone (𝟙 Z) ⟶
              CochainComplex.mappingCone f ⊞ CochainComplex.mappingCone (𝟙 Z)).comm n (n + 1),
            ← Category.assoc, (CochainComplex.mappingCone.inr (𝟙 Z)).comm n (n + 1), Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr r).f n),
            (CochainComplex.mappingCone.inr r).comm n (n + 1),
            Category.assoc,
            ← Category.assoc ((CochainComplex.mappingCone.inr (Limits.biprod.lift f h)).f n)
              ((CochainComplex.mappingCone m).d n (n + 1)),
            (CochainComplex.mappingCone.inr m).comm n (n + 1),
            Category.assoc,
            ← Category.assoc ((Limits.biprod.inr : Z ⟶ Y ⊞ Z).f n) ((Y ⊞ Z).d n (n + 1)),
            (Limits.biprod.inr : Z ⟶ Y ⊞ Z).comm n (n + 1),
            Category.assoc, spanInrShearForwardX_Z0 f h (n + 1)] }
  have hcompL : ∀ n : ℤ, spanInrShearForwardX f h n ≫ spanInrShearBackwardX f h n = 𝟙 _ := by
    intro n
    apply spanInrShear_ext_from f h n
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Category.assoc]
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Preadditive.add_comp,
        Preadditive.comp_sub, Category.assoc]
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Category.assoc]
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Category.assoc]
  have hcompR : ∀ n : ℤ, spanInrShearBackwardX f h n ≫ spanInrShearForwardX f h n = 𝟙 _ := by
    intro n
    apply spanInrShear_rhs_ext_from f n
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Preadditive.add_comp,
        Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Category.assoc]
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Category.assoc]
    · simp [spanInrShearForwardX, spanInrShearBackwardX, Preadditive.comp_add, Category.assoc]
  exact
    { hom := hom
      inv :=
        { f := spanInrShearBackwardX f h
          comm' := fun n k hnk ↦ by
            have h1 := hom.comm n k
            have h2 := congrArg (fun φ ↦ spanInrShearBackwardX f h n ≫ φ ≫ spanInrShearBackwardX f h k) h1
            dsimp [hom] at h2
            simp only [← Category.assoc, hcompR n, Category.id_comp] at h2
            rw [Category.assoc, Category.assoc, hcompL k, Category.comp_id] at h2
            exact h2.symm }
      hom_inv_id := by ext n; exact hcompL n
      inv_hom_id := by
        apply HomologicalComplex.hom_ext
        intro n
        exact hcompR n }

/-! ### Pullback-leg mapping-cone shear isomorphism -/

omit [Limits.HasBinaryBiproducts C] in
private lemma cochain_shiftNegOne_d_hom (M : CochainComplex C ℤ) (p q p' q' : ℤ)
    (hp : p' = p + (-1)) (hq : q' = q + (-1)) :
    (M⟦(-1 : ℤ)⟧).d p q ≫ (M.shiftFunctorObjXIso (-1) q q' hq).hom =
    -((M.shiftFunctorObjXIso (-1) p p' hp).hom ≫ M.d p' q') := by
  subst hp
  subst hq
  simp only [CochainComplex.shiftFunctor_obj_d', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Int.negOnePow_neg, Int.negOnePow_one,
    Units.smul_def, Units.val_neg, Units.val_one, neg_zsmul, one_zsmul]
  rw [Preadditive.neg_comp]
  congr 1
  simp

omit [Limits.HasBinaryBiproducts C] in
private lemma cochain_shiftNegOne_d_inv (M : CochainComplex C ℤ) (p q p' q' : ℤ)
    (hp : p' = p + (-1)) (hq : q' = q + (-1)) :
    (M.shiftFunctorObjXIso (-1) p p' hp).inv ≫ (M⟦(-1 : ℤ)⟧).d p q =
    -(M.d p' q' ≫ (M.shiftFunctorObjXIso (-1) q q' hq).inv) := by
  have h := congrArg
    (fun φ ↦ (M.shiftFunctorObjXIso (-1) p p' hp).inv ≫ φ ≫ (M.shiftFunctorObjXIso (-1) q q' hq).inv)
    (cochain_shiftNegOne_d_hom M p q p' q' hp hq)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
    Preadditive.comp_neg, Preadditive.neg_comp] at h
  exact h

/-- The canonical cocone projection `Cone(m)[-1] ⟶ A` in `CochainComplex C ℤ`. -/
private def coconeFstHom {A B : CochainComplex C ℤ} (m : A ⟶ B) :
    (CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧ ⟶ A where
  f p :=
    ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
      (CochainComplex.mappingCone.fst m).1.v (p - 1) p (by omega)
  comm' p q hpq := by
    simp only [ComplexShape.up_Rel] at hpq
    subst hpq
    have hd :
        ((CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧).d p (p + 1) ≫
          ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (p + 1) p (by omega)).hom =
        -((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone m).d (p - 1) p := by
      simpa [Preadditive.neg_comp] using
        cochain_shiftNegOne_d_hom (CochainComplex.mappingCone m) p (p + 1) (p - 1) p
          (by omega) (by omega)
    have hcocycle := CochainComplex.HomComplex.Cocycle.δ_eq_zero
      (CochainComplex.mappingCone.fst m) (m := 2)
    have hv := congrArg (fun γ ↦ γ.v (p - 1) (p + 1) (by omega)) hcocycle
    rw [CochainComplex.HomComplex.δ_v 1 2 (by omega) _ (p - 1) (p + 1) (by omega)
      p p (by omega) (by omega)] at hv
    simp only [CochainComplex.HomComplex.Cochain.zero_v,
      show (2 : ℤ).negOnePow = 1 by decide, one_smul] at hv
    have hiso :
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (p + 1) (p + 1 - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone.fst m).1.v (p + 1 - 1) (p + 1) (by omega) =
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (p + 1) p (by omega)).hom ≫
          (CochainComplex.mappingCone.fst m).1.v p (p + 1) (by omega) := by
      have hp1 : p + 1 - 1 = p := by omega
      grind
    rw [hiso, ← Category.assoc, hd, Preadditive.neg_comp, Category.assoc]
    have hneg : -((CochainComplex.mappingCone m).d (p - 1) p ≫
        (CochainComplex.mappingCone.fst m).1.v p (p + 1) (by omega)) =
      (CochainComplex.mappingCone.fst m).1.v (p - 1) p (by omega) ≫ A.d p (p + 1) :=
      neg_eq_of_add_eq_zero_right ((add_comm _ _).trans hv)
    rw [Category.assoc, ← Preadditive.comp_neg, hneg]

private def cospanFstShearForwardX
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Z) (h : Y ⟶ Z) (n : ℤ) :
    (CochainComplex.mappingCone
        (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).X n ⟶
      (CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).X n :=
  let m : X ⊞ Y ⟶ Z := Limits.biprod.desc f h
  let p₁ : (CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧ ⟶ X :=
    coconeFstHom m ≫ Limits.biprod.fst
  let eQ := ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).hom
  let qQ := (CochainComplex.mappingCone.fst p₁).1.v n (n + 1) rfl ≫ eQ
  let pX1 := qQ ≫ (CochainComplex.mappingCone.fst m).1.v n (n + 1) rfl ≫
    (Limits.biprod.fst : X ⊞ Y ⟶ X).f (n + 1)
  let pY1 := qQ ≫ (CochainComplex.mappingCone.fst m).1.v n (n + 1) rfl ≫
    (Limits.biprod.snd : X ⊞ Y ⟶ Y).f (n + 1)
  let pZ0 := qQ ≫ (CochainComplex.mappingCone.snd m).v n n (add_zero n)
  let pX0 := (CochainComplex.mappingCone.snd p₁).v n n (add_zero n)
  let inlT := (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
    CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n
  let inrT := (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
    CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n
  pX1 ≫ (CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n (by omega) ≫ inlT +
    pY1 ≫ (CochainComplex.mappingCone.inl h).v (n + 1) n (by omega) ≫ inrT +
    pZ0 ≫ (CochainComplex.mappingCone.inr h).f n ≫ inrT +
    pX0 ≫ ((CochainComplex.mappingCone.inr (𝟙 X)).f n ≫ inlT -
      f.f n ≫ (CochainComplex.mappingCone.inr h).f n ≫ inrT)

private def cospanFstShearBackwardX
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Z) (h : Y ⟶ Z) (n : ℤ) :
    (CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).X n ⟶
      (CochainComplex.mappingCone
        (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).X n :=
  let m : X ⊞ Y ⟶ Z := Limits.biprod.desc f h
  let p₁ : (CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧ ⟶ X :=
    coconeFstHom m ≫ Limits.biprod.fst
  let eQinv := ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv
  let toQ := eQinv ≫ (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega)
  let fstT := (Limits.biprod.fst : CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h ⟶
    CochainComplex.mappingCone (𝟙 X)).f n
  let sndT := (Limits.biprod.snd : CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h ⟶
    CochainComplex.mappingCone h).f n
  let qX1 := fstT ≫ (CochainComplex.mappingCone.fst (𝟙 X)).1.v n (n + 1) rfl
  let qX0 := fstT ≫ (CochainComplex.mappingCone.snd (𝟙 X)).v n n (add_zero n)
  let qY1 := sndT ≫ (CochainComplex.mappingCone.fst h).1.v n (n + 1) rfl
  let qZ0 := sndT ≫ (CochainComplex.mappingCone.snd h).v n n (add_zero n)
  qX1 ≫ (Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1) ≫
      (CochainComplex.mappingCone.inl m).v (n + 1) n (by omega) ≫ toQ +
    qX0 ≫ ((CochainComplex.mappingCone.inr p₁).f n +
      f.f n ≫ (CochainComplex.mappingCone.inr m).f n ≫ toQ) +
    qY1 ≫ (Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1) ≫
      (CochainComplex.mappingCone.inl m).v (n + 1) n (by omega) ≫ toQ +
    qZ0 ≫ (CochainComplex.mappingCone.inr m).f n ≫ toQ

private lemma cospanFstShear_rhs_ext_from
    {X Y Z : CochainComplex C ℤ} (h : Y ⟶ Z) (n : ℤ)
    {T : C} {u₁ u₂ : (CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).X n ⟶ T}
    (h1 : (CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n (by omega) ≫
        (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₁ =
      (CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n (by omega) ≫
        (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₂)
    (h2 : (CochainComplex.mappingCone.inr (𝟙 X)).f n ≫
        (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₁ =
      (CochainComplex.mappingCone.inr (𝟙 X)).f n ≫
        (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₂)
    (h3 : (CochainComplex.mappingCone.inl h).v (n + 1) n (by omega) ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₁ =
      (CochainComplex.mappingCone.inl h).v (n + 1) n (by omega) ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₂)
    (h4 : (CochainComplex.mappingCone.inr h).f n ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₁ =
      (CochainComplex.mappingCone.inr h).f n ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫ u₂) :
    u₁ = u₂ := by
  apply cochainBiprod_ext_from n
  · apply CochainComplex.mappingCone.ext_from (𝟙 X) (n + 1) n rfl
    · simpa only [Category.assoc] using h1
    · simpa only [Category.assoc] using h2
  · apply CochainComplex.mappingCone.ext_from h (n + 1) n rfl
    · simpa only [Category.assoc] using h3
    · simpa only [Category.assoc] using h4

private lemma cospanFstShear_lhs_ext_from
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Z) (h : Y ⟶ Z) (n : ℤ)
    {T : C} {u₁ u₂ : (CochainComplex.mappingCone
        (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).X n ⟶ T}
    (h1 : (Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (Limits.biprod.desc f h)).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone (Limits.biprod.desc f h)).shiftFunctorObjXIso (-1) (n + 1) n
          (by omega)).inv ≫
        (CochainComplex.mappingCone.inl
          (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).v
            (n + 1) n (by omega) ≫ u₁ =
      (Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (Limits.biprod.desc f h)).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone (Limits.biprod.desc f h)).shiftFunctorObjXIso (-1) (n + 1) n
          (by omega)).inv ≫
        (CochainComplex.mappingCone.inl
          (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).v
            (n + 1) n (by omega) ≫ u₂)
    (h2 : (Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (Limits.biprod.desc f h)).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone (Limits.biprod.desc f h)).shiftFunctorObjXIso (-1) (n + 1) n
          (by omega)).inv ≫
        (CochainComplex.mappingCone.inl
          (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).v
            (n + 1) n (by omega) ≫ u₁ =
      (Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (Limits.biprod.desc f h)).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone (Limits.biprod.desc f h)).shiftFunctorObjXIso (-1) (n + 1) n
          (by omega)).inv ≫
        (CochainComplex.mappingCone.inl
          (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).v
            (n + 1) n (by omega) ≫ u₂)
    (h3 : (CochainComplex.mappingCone.inr (Limits.biprod.desc f h)).f n ≫
        ((CochainComplex.mappingCone (Limits.biprod.desc f h)).shiftFunctorObjXIso (-1) (n + 1) n
          (by omega)).inv ≫
        (CochainComplex.mappingCone.inl
          (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).v
            (n + 1) n (by omega) ≫ u₁ =
      (CochainComplex.mappingCone.inr (Limits.biprod.desc f h)).f n ≫
        ((CochainComplex.mappingCone (Limits.biprod.desc f h)).shiftFunctorObjXIso (-1) (n + 1) n
          (by omega)).inv ≫
        (CochainComplex.mappingCone.inl
          (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).v
            (n + 1) n (by omega) ≫ u₂)
    (h4 : (CochainComplex.mappingCone.inr
        (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).f n ≫ u₁ =
      (CochainComplex.mappingCone.inr
        (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X))).f n ≫ u₂) :
    u₁ = u₂ := by
  apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
  · apply (cancel_epi (((CochainComplex.mappingCone (Limits.biprod.desc f h)).shiftFunctorObjXIso
      (-1) (n + 1) n (by omega)).inv)).1
    apply CochainComplex.mappingCone.ext_from (Limits.biprod.desc f h) (n + 1) n rfl
    · apply cochainBiprod_ext_from (n + 1)
      · simpa only [Category.assoc] using h1
      · simpa only [Category.assoc] using h2
    · simpa only [Category.assoc] using h3
  · exact h4

/-- Strict cochain-complex isomorphism
`Cone(coconeFstHom (biprod.desc f h) ≫ biprod.fst) ≅ Cone(𝟙 X) ⊞ Cone(h)`. -/
def mappingConeCoconeBiprodFstIso
    {X Y Z : CochainComplex C ℤ} (f : X ⟶ Z) (h : Y ⟶ Z) :
    CochainComplex.mappingCone
        (coconeFstHom (Limits.biprod.desc f h) ≫ (Limits.biprod.fst : X ⊞ Y ⟶ X)) ≅
      CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h := by
  let m : X ⊞ Y ⟶ Z := Limits.biprod.desc f h
  let p₁ : (CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧ ⟶ X :=
    coconeFstHom m ≫ Limits.biprod.fst
  have hB_X1 : ∀ n : ℤ,
      (CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n (by omega) ≫
        (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫
        cospanFstShearBackwardX f h n =
      (Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl m).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega) := by
    intro n
    simp [cospanFstShearBackwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hB_X0 : ∀ n : ℤ,
      (CochainComplex.mappingCone.inr (𝟙 X)).f n ≫
        (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫
        cospanFstShearBackwardX f h n =
      (CochainComplex.mappingCone.inr p₁).f n +
        f.f n ≫ (CochainComplex.mappingCone.inr m).f n ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega) := by
    intro n
    simp [cospanFstShearBackwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hB_Y1 : ∀ n : ℤ,
      (CochainComplex.mappingCone.inl h).v (n + 1) n (by omega) ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫
        cospanFstShearBackwardX f h n =
      (Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl m).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega) := by
    intro n
    simp [cospanFstShearBackwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hB_Z0 : ∀ n : ℤ,
      (CochainComplex.mappingCone.inr h).f n ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n ≫
        cospanFstShearBackwardX f h n =
      (CochainComplex.mappingCone.inr m).f n ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega) := by
    intro n
    simp [cospanFstShearBackwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hd_shift : ∀ n : ℤ,
      ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        ((CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧).d (n + 1) (n + 2) =
      -((CochainComplex.mappingCone m).d n (n + 1) ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 2) (n + 1) (by omega)).inv) := by
    intro n
    exact cochain_shiftNegOne_d_inv (CochainComplex.mappingCone m) (n + 1) (n + 2) n (n + 1)
      (by omega) (by omega)
  have hp1_f : ∀ n : ℤ,
      ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        p₁.f (n + 1) =
      (CochainComplex.mappingCone.fst m).1.v n (n + 1) (by omega) ≫
        (Limits.biprod.fst : X ⊞ Y ⟶ X).f (n + 1) := by
    intro n
    have heq : n + 1 - 1 = n := by omega
    have hhom :
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) (n + 1 - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone.fst m).1.v (n + 1 - 1) (n + 1) (by omega) =
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).hom ≫
          (CochainComplex.mappingCone.fst m).1.v n (n + 1) (by omega) := by
      grind
    change ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) (n + 1 - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone.fst m).1.v (n + 1 - 1) (n + 1) (by omega)) ≫
        (Limits.biprod.fst : X ⊞ Y ⟶ X).f (n + 1) = _
    rw [hhom]
    rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hF_X1 : ∀ n : ℤ,
      (Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl m).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega) ≫
        cospanFstShearForwardX f h n =
      (CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n (by omega) ≫
        (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n := by
    intro n
    simp [cospanFstShearForwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hF_Y1 : ∀ n : ℤ,
      (Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1) ≫
        (CochainComplex.mappingCone.inl m).v (n + 1) n (by omega) ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega) ≫
        cospanFstShearForwardX f h n =
      (CochainComplex.mappingCone.inl h).v (n + 1) n (by omega) ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n := by
    intro n
    simp [cospanFstShearForwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hF_Z0 : ∀ n : ℤ,
      (CochainComplex.mappingCone.inr m).f n ≫
        ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 1) n (by omega)).inv ≫
        (CochainComplex.mappingCone.inl p₁).v (n + 1) n (by omega) ≫
        cospanFstShearForwardX f h n =
      (CochainComplex.mappingCone.inr h).f n ≫
        (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
          CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n := by
    intro n
    simp [cospanFstShearForwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hF_X0 : ∀ n : ℤ,
      (CochainComplex.mappingCone.inr p₁).f n ≫ cospanFstShearForwardX f h n =
      (CochainComplex.mappingCone.inr (𝟙 X)).f n ≫
          (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
            CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n -
        f.f n ≫ (CochainComplex.mappingCone.inr h).f n ≫
          (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
            CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n := by
    intro n
    simp [cospanFstShearForwardX, m, p₁, Preadditive.comp_add, Category.assoc]
  have hF_X0_assoc : ∀ n : ℤ, ∀ {W : C} (g : _ ⟶ W),
      (CochainComplex.mappingCone.inr p₁).f n ≫ cospanFstShearForwardX f h n ≫ g =
      ((CochainComplex.mappingCone.inr (𝟙 X)).f n ≫
          (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
            CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n -
        f.f n ≫ (CochainComplex.mappingCone.inr h).f n ≫
          (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
            CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n) ≫ g := by
    intro n W g; rw [← Category.assoc, hF_X0 n]
  have hshift_inl_eq : ∀ (n k₁ k₂ : ℤ) (h : k₁ = k₂)
      (h1 : n + 1 = k₁ + (-1)) (h2 : n + 1 = k₂ + (-1))
      (h1' : k₁ + (-1) = n + 1) (h2' : k₂ + (-1) = n + 1),
      ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) k₁ (n + 1) h1).inv ≫
        (CochainComplex.mappingCone.inl p₁).v k₁ (n + 1) h1' =
      ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) k₂ (n + 1) h2).inv ≫
        (CochainComplex.mappingCone.inl p₁).v k₂ (n + 1) h2' := by
    rintro n k₁ _ rfl _ _ _ _; rfl
  let inv : CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h ⟶
      CochainComplex.mappingCone p₁ :=
    { f := cospanFstShearBackwardX f h
      comm' := fun n k hnk ↦ by
        simp only [ComplexShape.up_Rel] at hnk
        subst hnk
        apply cospanFstShear_rhs_ext_from h n
        · -- X^{n+1}
          rw [← Category.assoc ((CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n _),
            ← Category.assoc _ (cospanFstShearBackwardX f h n),
            Category.assoc ((CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n _),
            hB_X1 n, Category.assoc, Category.assoc, Category.assoc,
            mc_inl_v_d p₁ n, Preadditive.comp_add, Preadditive.comp_neg,
            ← Category.assoc _ (((CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧).d (n + 1) (n + 2)),
            hd_shift n, Preadditive.neg_comp, neg_neg,
            Preadditive.comp_add, Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inl m).v (n + 1) n _),
            mc_inl_v_d m n,
            ← Category.assoc _ (p₁.f (n + 1)), hp1_f n]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
            Preadditive.comp_neg, Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc]
          have hmf : (Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1) ≫ m.f (n + 1) = f.f (n + 1) := by
            simp [m]
          rw [← Category.assoc ((Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1)) (m.f (n + 1)), hmf]
          rw [← Category.assoc ((Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1)) ((X ⊞ Y).d (n + 1) (n + 2)),
            (Limits.biprod.inl : X ⟶ X ⊞ Y).comm (n + 1) (n + 2)]
          -- Now expand RHS
          rw [← Category.assoc ((Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n),
            (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).comm n (n + 1)]
          simp only [Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inl (𝟙 X)).v (n + 1) n _)
              ((CochainComplex.mappingCone (𝟙 X)).d n (n + 1)),
            mc_inl_v_d (𝟙 X) n]
          simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
            HomologicalComplex.id_f, Category.id_comp]
          have hX1_next := hB_X1 (n + 1)
          have hX0_next := hB_X0 (n + 1)
          have hX1_next' : (CochainComplex.mappingCone.inl (𝟙 X)).v (n + 2) (n + 1) (by omega) ≫
              (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
                CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f (n + 1) ≫
              cospanFstShearBackwardX f h (n + 1) =
            (Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 2) ≫
              (CochainComplex.mappingCone.inl m).v (n + 2) (n + 1) (by omega) ≫
              ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 2) (n + 1) (by omega)).inv ≫
              (CochainComplex.mappingCone.inl p₁).v (n + 2) (n + 1) (by omega) := by
            have aux : ∀ k : ℤ, (hk : n + 1 + 1 = k) →
                (CochainComplex.mappingCone.inl (𝟙 X)).v k (n + 1) (by omega) ≫
                  (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
                    CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f (n + 1) ≫
                  cospanFstShearBackwardX f h (n + 1) =
                (Limits.biprod.inl : X ⟶ X ⊞ Y).f k ≫
                  (CochainComplex.mappingCone.inl m).v k (n + 1) (by omega) ≫
                  ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) k (n + 1) (by omega)).inv ≫
                  (CochainComplex.mappingCone.inl p₁).v k (n + 1) (by omega) := by
              intro k hk; subst hk; exact hX1_next
            exact aux (n + 2) (by omega)
          rw [hX1_next', hX0_next]
          rw [← Category.assoc ((Limits.biprod.inl : X ⟶ X ⊞ Y).f (n + 1))
              ((Limits.biprod.fst : X ⊞ Y ⟶ X).f (n + 1)),
            cochainBiprod_inl_fst_f, Category.id_comp,
            hshift_inl_eq n (n + 1 + 1) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)]
          abel
        · -- X^n
          rw [← Category.assoc ((CochainComplex.mappingCone.inr (𝟙 X)).f n),
            ← Category.assoc _ (cospanFstShearBackwardX f h n),
            Category.assoc ((CochainComplex.mappingCone.inr (𝟙 X)).f n),
            hB_X0 n, Preadditive.add_comp, (CochainComplex.mappingCone.inr p₁).comm n (n + 1),
            Category.assoc, Category.assoc, Category.assoc,
            mc_inl_v_d p₁ n, Preadditive.comp_add, Preadditive.comp_neg,
            ← Category.assoc _ (((CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧).d (n + 1) (n + 2)),
            hd_shift n, Preadditive.neg_comp, neg_neg,
            Preadditive.comp_add, Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr m).f n),
            (CochainComplex.mappingCone.inr m).comm n (n + 1), Category.assoc,
            ← Category.assoc _ (p₁.f (n + 1)), hp1_f n]
          simp only [Category.assoc, CochainComplex.mappingCone.inr_f_fst_v_assoc,
            Limits.zero_comp, add_zero]
          rw [← Category.assoc (f.f n) (Z.d n (n + 1)), f.comm n (n + 1)]
          -- Now expand RHS
          rw [← Category.assoc ((Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n),
            (Limits.biprod.inl : CochainComplex.mappingCone (𝟙 X) ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).comm n (n + 1)]
          simp only [Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr (𝟙 X)).f n)
              ((CochainComplex.mappingCone (𝟙 X)).d n (n + 1)),
            (CochainComplex.mappingCone.inr (𝟙 X)).comm n (n + 1),
            Category.assoc, hB_X0 (n + 1)]
          rw [Preadditive.comp_add,
            hshift_inl_eq n (n + 1 + 1) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)]
        · -- Y^{n+1}
          rw [← Category.assoc ((CochainComplex.mappingCone.inl h).v (n + 1) n _),
            ← Category.assoc _ (cospanFstShearBackwardX f h n),
            Category.assoc ((CochainComplex.mappingCone.inl h).v (n + 1) n _),
            hB_Y1 n, Category.assoc, Category.assoc, Category.assoc,
            mc_inl_v_d p₁ n, Preadditive.comp_add, Preadditive.comp_neg,
            ← Category.assoc _ (((CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧).d (n + 1) (n + 2)),
            hd_shift n, Preadditive.neg_comp, neg_neg,
            Preadditive.comp_add, Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inl m).v (n + 1) n _),
            mc_inl_v_d m n,
            ← Category.assoc _ (p₁.f (n + 1)), hp1_f n]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
            Preadditive.comp_neg, Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc]
          have hmh : (Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1) ≫ m.f (n + 1) = h.f (n + 1) := by
            simp [m]
          rw [← Category.assoc ((Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1)) (m.f (n + 1)), hmh]
          rw [← Category.assoc ((Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1)) ((X ⊞ Y).d (n + 1) (n + 2)),
            (Limits.biprod.inr : Y ⟶ X ⊞ Y).comm (n + 1) (n + 2)]
          -- Now expand RHS
          rw [← Category.assoc ((Limits.biprod.inr : CochainComplex.mappingCone h ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n),
            (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).comm n (n + 1)]
          simp only [Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inl h).v (n + 1) n _)
              ((CochainComplex.mappingCone h).d n (n + 1)),
            mc_inl_v_d h n]
          simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc]
          have hY1_next := hB_Y1 (n + 1)
          have hY1_next' : (CochainComplex.mappingCone.inl h).v (n + 2) (n + 1) (by omega) ≫
              (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
                CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f (n + 1) ≫
              cospanFstShearBackwardX f h (n + 1) =
            (Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 2) ≫
              (CochainComplex.mappingCone.inl m).v (n + 2) (n + 1) (by omega) ≫
              ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) (n + 2) (n + 1) (by omega)).inv ≫
              (CochainComplex.mappingCone.inl p₁).v (n + 2) (n + 1) (by omega) := by
            have aux : ∀ k : ℤ, (hk : n + 1 + 1 = k) →
                (CochainComplex.mappingCone.inl h).v k (n + 1) (by omega) ≫
                  (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
                    CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f (n + 1) ≫
                  cospanFstShearBackwardX f h (n + 1) =
                (Limits.biprod.inr : Y ⟶ X ⊞ Y).f k ≫
                  (CochainComplex.mappingCone.inl m).v k (n + 1) (by omega) ≫
                  ((CochainComplex.mappingCone m).shiftFunctorObjXIso (-1) k (n + 1) (by omega)).inv ≫
                  (CochainComplex.mappingCone.inl p₁).v k (n + 1) (by omega) := by
              intro k hk; subst hk; exact hY1_next
            exact aux (n + 2) (by omega)
          rw [hY1_next', hB_Z0 (n + 1)]
          rw [← Category.assoc ((Limits.biprod.inr : Y ⟶ X ⊞ Y).f (n + 1))
              ((Limits.biprod.fst : X ⊞ Y ⟶ X).f (n + 1)),
            cochainBiprod_inr_fst_f, Limits.zero_comp, add_zero,
            hshift_inl_eq n (n + 1 + 1) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)]
        · -- Z^n
          rw [← Category.assoc ((CochainComplex.mappingCone.inr h).f n),
            ← Category.assoc _ (cospanFstShearBackwardX f h n),
            Category.assoc ((CochainComplex.mappingCone.inr h).f n),
            hB_Z0 n, Category.assoc, Category.assoc,
            mc_inl_v_d p₁ n, Preadditive.comp_add, Preadditive.comp_neg,
            ← Category.assoc _ (((CochainComplex.mappingCone m)⟦(-1 : ℤ)⟧).d (n + 1) (n + 2)),
            hd_shift n, Preadditive.neg_comp, neg_neg,
            Preadditive.comp_add, Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr m).f n),
            (CochainComplex.mappingCone.inr m).comm n (n + 1), Category.assoc,
            ← Category.assoc _ (p₁.f (n + 1)), hp1_f n]
          simp only [Category.assoc, CochainComplex.mappingCone.inr_f_fst_v_assoc,
            Limits.zero_comp, add_zero]
          rw [← Category.assoc ((Limits.biprod.inr : CochainComplex.mappingCone h ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).f n),
            (Limits.biprod.inr : CochainComplex.mappingCone h ⟶
              CochainComplex.mappingCone (𝟙 X) ⊞ CochainComplex.mappingCone h).comm n (n + 1)]
          simp only [Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr h).f n)
              ((CochainComplex.mappingCone h).d n (n + 1)),
            (CochainComplex.mappingCone.inr h).comm n (n + 1),
            Category.assoc, hB_Z0 (n + 1)]
          rw [hshift_inl_eq n (n + 1 + 1) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)] }
  have hcompR : ∀ n : ℤ, cospanFstShearBackwardX f h n ≫ cospanFstShearForwardX f h n = 𝟙 _ := by
    intro n
    apply cospanFstShear_rhs_ext_from h n
    · have h1 := congrArg (· ≫ cospanFstShearForwardX f h n) (hB_X1 n)
      simpa only [Category.assoc, hF_X1 n, Category.comp_id] using h1
    · have h0 := congrArg (· ≫ cospanFstShearForwardX f h n) (hB_X0 n)
      simp only [Category.assoc, Preadditive.add_comp, hF_X0 n, hF_Z0 n, Category.comp_id] at h0 ⊢
      rw [h0]
      abel
    · have h2 := congrArg (· ≫ cospanFstShearForwardX f h n) (hB_Y1 n)
      simpa only [Category.assoc, hF_Y1 n, Category.comp_id] using h2
    · have h3 := congrArg (· ≫ cospanFstShearForwardX f h n) (hB_Z0 n)
      simpa only [Category.assoc, hF_Z0 n, Category.comp_id] using h3
  have hcompL : ∀ n : ℤ, cospanFstShearForwardX f h n ≫ cospanFstShearBackwardX f h n = 𝟙 _ := by
    intro n
    apply cospanFstShear_lhs_ext_from f h n
    · have h1 := congrArg (· ≫ cospanFstShearBackwardX f h n) (hF_X1 n)
      simpa only [Category.assoc, hB_X1 n, Category.comp_id] using h1
    · have h2 := congrArg (· ≫ cospanFstShearBackwardX f h n) (hF_Y1 n)
      simpa only [Category.assoc, hB_Y1 n, Category.comp_id] using h2
    · have h3 := congrArg (· ≫ cospanFstShearBackwardX f h n) (hF_Z0 n)
      simpa only [Category.assoc, hB_Z0 n, Category.comp_id] using h3
    · have h0 := congrArg (· ≫ cospanFstShearBackwardX f h n) (hF_X0 n)
      simp only [Category.assoc, Preadditive.sub_comp, hB_X0 n, hB_Z0 n, Category.comp_id] at h0 ⊢
      rw [h0]
      abel
  exact
    { hom :=
        { f := cospanFstShearForwardX f h
          comm' := fun n k hnk ↦ by
            have h1 := inv.comm n k
            have h2 := congrArg (fun φ ↦
              cospanFstShearForwardX f h n ≫ φ ≫ cospanFstShearForwardX f h k) h1
            dsimp [inv] at h2
            simp only [← Category.assoc, hcompL n, Category.id_comp] at h2
            rw [Category.assoc, Category.assoc, hcompR k, Category.comp_id] at h2
            exact h2.symm }
      inv := inv
      hom_inv_id := by
        apply HomologicalComplex.hom_ext
        intro n
        exact hcompL n
      inv_hom_id := by
        apply HomologicalComplex.hom_ext
        intro n
        exact hcompR n }

end GeneralCochainShear

/-! ### Unconditional stability of `CorrectedWeakEquivalence` under strict pushouts & pullbacks -/

private def boundedBiprodIso (A B : ComplexCategory) :
    (boundedCochainComplex MetrizableLCA.{0}).ι.obj (A ⊞ B) ≅
      (boundedCochainComplex MetrizableLCA.{0}).ι.obj A ⊞
        (boundedCochainComplex MetrizableLCA.{0}).ι.obj B :=
  let ι := (boundedCochainComplex MetrizableLCA.{0}).ι
  { hom := Limits.biprod.lift (ι.map Limits.biprod.fst) (ι.map Limits.biprod.snd)
    inv := Limits.biprod.desc (ι.map Limits.biprod.inl) (ι.map Limits.biprod.inr)
    hom_inv_id := by
      rw [Limits.biprod.lift_desc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_add,
        Limits.biprod.total, CategoryTheory.Functor.map_id]
    inv_hom_id := by
      apply Limits.biprod.hom_ext <;> apply Limits.biprod.hom_ext' <;>
        simp [← CategoryTheory.Functor.map_comp] <;> rfl }

/-- **Unconditional cobase-change stability (`dgSpanPushoutInr`)**: for any span
`Y ←f-- X --g→ Z` in `ComplexCategory`, if `f` is a `CorrectedWeakEquivalence`, then the right
pushout leg `dgSpanPushoutInr f g : Z ⟶ dgSpanPushoutObject f g` is a `CorrectedWeakEquivalence`. -/
theorem correctedWeakEquivalence_dgSpanPushoutInr
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z)
    (hf : CorrectedWeakEquivalence f) :
    CorrectedWeakEquivalence (DrinfeldWord.dgSpanPushoutInr f g) := by
  let ι := (boundedCochainComplex MetrizableLCA.{0}).ι
  let eYZ := boundedBiprodIso Y Z
  have hlift : ι.map (DrinfeldWord.dgSpanPushoutMorphism f g) ≫ eYZ.hom =
      Limits.biprod.lift (ι.map f) (ι.map (-g)) := by
    apply Limits.biprod.hom_ext
    · simp only [eYZ, boundedBiprodIso, DrinfeldWord.dgSpanPushoutMorphism, Category.assoc,
        Limits.biprod.lift_fst]
      rw [← CategoryTheory.Functor.map_comp, Limits.biprod.lift_fst]
      exact (Limits.biprod.lift_fst (ι.map f) (ι.map (-g))).symm
    · simp only [eYZ, boundedBiprodIso, DrinfeldWord.dgSpanPushoutMorphism, Category.assoc,
        Limits.biprod.lift_snd]
      rw [← CategoryTheory.Functor.map_comp, Limits.biprod.lift_snd]
      exact (Limits.biprod.lift_snd (ι.map f) (ι.map (-g))).symm
  let eCone : CochainComplex.mappingCone (ι.map (DrinfeldWord.dgSpanPushoutMorphism f g)) ≅
      CochainComplex.mappingCone (Limits.biprod.lift (ι.map f) (ι.map (-g))) :=
    { hom := CochainComplex.mappingCone.map _ _ (𝟙 (ι.obj X)) eYZ.hom (by simpa using hlift)
      inv := CochainComplex.mappingCone.map _ _ (𝟙 (ι.obj X)) eYZ.inv (by
        simpa [Category.assoc] using congrArg (· ≫ eYZ.inv) hlift.symm)
      hom_inv_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (ι.map (DrinfeldWord.dgSpanPushoutMorphism f g))
      inv_hom_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (Limits.biprod.lift (ι.map f) (ι.map (-g))) }
  have hcomm : ι.map (DrinfeldWord.dgSpanPushoutInr f g) ≫ eCone.hom =
      (Iso.refl (ι.obj Z)).hom ≫
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift (ι.map f) (ι.map (-g)))) := by
    simp only [Iso.refl_hom, Category.id_comp, DrinfeldWord.dgSpanPushoutInr,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rw [boundedInclusion_map_dgMappingConeInr]
    have hinr : CochainComplex.mappingCone.inr (ι.map (DrinfeldWord.dgSpanPushoutMorphism f g)) ≫
        eCone.hom =
      eYZ.hom ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift (ι.map f) (ι.map (-g))) := by
      apply HomologicalComplex.hom_ext; intro n
      simp [eCone, CochainComplex.mappingCone.map]
    rw [hinr, ← Category.assoc]
    have he : ι.map (Limits.biprod.inr : Z ⟶ Y ⊞ Z) ≫ eYZ.hom = Limits.biprod.inr := by
      apply Limits.biprod.hom_ext
      · simp only [eYZ, boundedBiprodIso, Category.assoc, Limits.biprod.lift_fst]
        rw [← CategoryTheory.Functor.map_comp, Limits.biprod.inr_fst,
          CategoryTheory.Functor.map_zero]
        exact Limits.biprod.inr_fst.symm
      · simp only [eYZ, boundedBiprodIso, Category.assoc, Limits.biprod.lift_snd]
        rw [← CategoryTheory.Functor.map_comp, Limits.biprod.inr_snd,
          CategoryTheory.Functor.map_id]
        exact Limits.biprod.inr_snd.symm
    rw [he]
  have htarget : exactAcyclicWithCycles MetrizableLCA.{0}
      (CochainComplex.mappingCone (ι.map f) ⊞ CochainComplex.mappingCone (𝟙 (ι.obj Z))) :=
    MetrizableLCA.exactAcyclicWithCycles_biprod _ _ hf
      (exactAcyclicWithCycles_of_contractingHomotopy MetrizableLCA.{0} _
        (CochainComplex.mappingCone.homotopyToZeroOfId (ι.obj Z)))
  have hcone := exactAcyclicWithCycles_of_iso MetrizableLCA.{0}
    (mappingConeBiprodInrCompConeInrIso (ι.map f) (ι.map (-g))).symm htarget
  exact (exactAcyclicWithCycles_mappingCone_congr_iff MetrizableLCA.{0}
    (Iso.refl _) eCone hcomm).2 hcone

/-- Alias for `correctedWeakEquivalence_dgSpanPushoutInr`. -/
theorem correctedWeakEquivalence_dgSpanPushoutSnd
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z)
    (hf : CorrectedWeakEquivalence f) :
    CorrectedWeakEquivalence (DrinfeldWord.dgSpanPushoutInr f g) :=
  correctedWeakEquivalence_dgSpanPushoutInr f g hf

/-- **Unconditional cobase-change stability (`dgSpanPushoutInl`)**: for any span
`Y ←f-- X --g→ Z` in `ComplexCategory`, if `g` is a `CorrectedWeakEquivalence`, then the left
pushout leg `dgSpanPushoutInl f g : Y ⟶ dgSpanPushoutObject f g` is a `CorrectedWeakEquivalence`. -/
theorem correctedWeakEquivalence_dgSpanPushoutInl
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z)
    (hg : CorrectedWeakEquivalence g) :
    CorrectedWeakEquivalence (DrinfeldWord.dgSpanPushoutInl f g) := by
  let ι := (boundedCochainComplex MetrizableLCA.{0}).ι
  let eYZ := boundedBiprodIso Y Z ≪≫ Limits.biprod.braiding (ι.obj Y) (ι.obj Z)
  have hlift : ι.map (DrinfeldWord.dgSpanPushoutMorphism f g) ≫ eYZ.hom =
      Limits.biprod.lift (ι.map (-g)) (ι.map f) := by
    apply Limits.biprod.hom_ext
    · simp only [eYZ, boundedBiprodIso, Iso.trans_hom, Limits.biprod.braiding_hom,
        DrinfeldWord.dgSpanPushoutMorphism, Category.assoc, Limits.biprod.lift_fst]
      rw [Limits.biprod.lift_snd, ← CategoryTheory.Functor.map_comp, Limits.biprod.lift_snd]
    · simp only [eYZ, boundedBiprodIso, Iso.trans_hom, Limits.biprod.braiding_hom,
        DrinfeldWord.dgSpanPushoutMorphism, Category.assoc, Limits.biprod.lift_snd]
      rw [Limits.biprod.lift_fst, ← CategoryTheory.Functor.map_comp, Limits.biprod.lift_fst]
  let eCone : CochainComplex.mappingCone (ι.map (DrinfeldWord.dgSpanPushoutMorphism f g)) ≅
      CochainComplex.mappingCone (Limits.biprod.lift (ι.map (-g)) (ι.map f)) :=
    { hom := CochainComplex.mappingCone.map _ _ (𝟙 (ι.obj X)) eYZ.hom (by simpa using hlift)
      inv := CochainComplex.mappingCone.map _ _ (𝟙 (ι.obj X)) eYZ.inv (by
        simpa [Category.assoc] using congrArg (· ≫ eYZ.inv) hlift.symm)
      hom_inv_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (ι.map (DrinfeldWord.dgSpanPushoutMorphism f g))
      inv_hom_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (Limits.biprod.lift (ι.map (-g)) (ι.map f)) }
  have hcomm : ι.map (DrinfeldWord.dgSpanPushoutInl f g) ≫ eCone.hom =
      (Iso.refl (ι.obj Y)).hom ≫
        (Limits.biprod.inr ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift (ι.map (-g)) (ι.map f))) := by
    simp only [Iso.refl_hom, Category.id_comp, DrinfeldWord.dgSpanPushoutInl,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rw [boundedInclusion_map_dgMappingConeInr]
    have hinr : CochainComplex.mappingCone.inr (ι.map (DrinfeldWord.dgSpanPushoutMorphism f g)) ≫
        eCone.hom =
      eYZ.hom ≫ CochainComplex.mappingCone.inr (Limits.biprod.lift (ι.map (-g)) (ι.map f)) := by
      apply HomologicalComplex.hom_ext; intro n
      simp [eCone, CochainComplex.mappingCone.map]
    rw [hinr, ← Category.assoc]
    have he : ι.map (Limits.biprod.inl : Y ⟶ Y ⊞ Z) ≫ eYZ.hom = Limits.biprod.inr := by
      apply Limits.biprod.hom_ext
      · simp only [eYZ, boundedBiprodIso, Iso.trans_hom, Limits.biprod.braiding_hom,
          Category.assoc, Limits.biprod.lift_fst, Limits.biprod.inr_fst]
        rw [Limits.biprod.lift_snd, ← CategoryTheory.Functor.map_comp, Limits.biprod.inl_snd,
          CategoryTheory.Functor.map_zero]
      · simp only [eYZ, boundedBiprodIso, Iso.trans_hom, Limits.biprod.braiding_hom,
          Category.assoc, Limits.biprod.lift_snd, Limits.biprod.inr_snd]
        rw [Limits.biprod.lift_fst, ← CategoryTheory.Functor.map_comp, Limits.biprod.inl_fst,
          CategoryTheory.Functor.map_id]
    rw [he]
  have hneg : CorrectedWeakEquivalence (-g) := (correctedWeakEquivalence_neg_iff g).2 hg
  have htarget : exactAcyclicWithCycles MetrizableLCA.{0}
      (CochainComplex.mappingCone (ι.map (-g)) ⊞ CochainComplex.mappingCone (𝟙 (ι.obj Y))) :=
    MetrizableLCA.exactAcyclicWithCycles_biprod _ _ hneg
      (exactAcyclicWithCycles_of_contractingHomotopy MetrizableLCA.{0} _
        (CochainComplex.mappingCone.homotopyToZeroOfId (ι.obj Y)))
  have hcone := exactAcyclicWithCycles_of_iso MetrizableLCA.{0}
    (mappingConeBiprodInrCompConeInrIso (ι.map (-g)) (ι.map f)).symm htarget
  exact (exactAcyclicWithCycles_mappingCone_congr_iff MetrizableLCA.{0}
    (Iso.refl _) eCone hcomm).2 hcone

/-- Alias for `correctedWeakEquivalence_dgSpanPushoutInl`. -/
theorem correctedWeakEquivalence_dgSpanPushoutFst
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z)
    (hg : CorrectedWeakEquivalence g) :
    CorrectedWeakEquivalence (DrinfeldWord.dgSpanPushoutInl f g) :=
  correctedWeakEquivalence_dgSpanPushoutInl f g hg

private lemma boundedInclusion_map_dgMappingCoconeFst_f
    {K L : ComplexCategory} (f : K ⟶ L) (p : ℤ) :
    ((boundedCochainComplex MetrizableLCA.{0}).ι.map (DrinfeldWord.dgMappingCoconeFst f)).f p =
      ((CochainComplex.mappingCone ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).shiftFunctorObjXIso
        (-1) p (p - 1) (by omega)).hom ≫
        (CochainComplex.mappingCone.fst
          ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1.v (p - 1) p (by omega) := by
  exact congrArg (fun φ ↦ φ.f p)
    ((boundedCochainComplex MetrizableLCA.{0}).ι.map_preimage
      (X := DrinfeldWord.dgMappingCoconeObject f) (Y := K) (f := _))

/-- **Unconditional base-change stability (`dgCospanPullbackFst`)**: for any cospan
`X --f→ Z ←g-- Y` in `ComplexCategory`, if `g` is a `CorrectedWeakEquivalence`, then the left
pullback projection `dgCospanPullbackFst f g : dgCospanPullbackObject f g ⟶ X` is a
`CorrectedWeakEquivalence`. -/
theorem correctedWeakEquivalence_dgCospanPullbackFst
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hg : CorrectedWeakEquivalence g) :
    CorrectedWeakEquivalence (DrinfeldWord.dgCospanPullbackFst f g) := by
  let ι := (boundedCochainComplex MetrizableLCA.{0}).ι
  let eXY := boundedBiprodIso X Y
  have hdesc : ι.map (DrinfeldWord.dgCospanPullbackMorphism f g) =
      eXY.hom ≫ Limits.biprod.desc (ι.map f) (ι.map (-g)) := by
    apply (cancel_epi eXY.inv).1
    rw [Iso.inv_hom_id_assoc]
    apply Limits.biprod.hom_ext'
    · simp only [eXY, boundedBiprodIso, Limits.biprod.inl_desc_assoc, Limits.biprod.inl_desc]
      rw [← CategoryTheory.Functor.map_comp]
      simp [DrinfeldWord.dgCospanPullbackMorphism, ι]
    · simp only [eXY, boundedBiprodIso, Limits.biprod.inr_desc_assoc, Limits.biprod.inr_desc]
      rw [← CategoryTheory.Functor.map_comp]
      simp [DrinfeldWord.dgCospanPullbackMorphism, ι]
  let eCone : CochainComplex.mappingCone (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g)) ≅
      CochainComplex.mappingCone (Limits.biprod.desc (ι.map f) (ι.map (-g))) :=
    { hom := CochainComplex.mappingCone.map _ _ eXY.hom (𝟙 (ι.obj Z)) (by
        rw [Category.comp_id]; exact hdesc)
      inv := CochainComplex.mappingCone.map _ _ eXY.inv (𝟙 (ι.obj Z)) (by
        rw [Category.comp_id]
        rw [hdesc, Iso.inv_hom_id_assoc])
      hom_inv_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))
      inv_hom_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (Limits.biprod.desc (ι.map f) (ι.map (-g))) }
  let eCocone : ι.obj (DrinfeldWord.dgCospanPullbackObject f g) ≅
      (CochainComplex.mappingCone (Limits.biprod.desc (ι.map f) (ι.map (-g))))⟦(-1 : ℤ)⟧ :=
    (shiftFunctor (CochainComplex MetrizableLCA.{0} ℤ) (-1 : ℤ)).mapIso eCone
  have hcomm : ι.map (DrinfeldWord.dgCospanPullbackFst f g) ≫ (Iso.refl (ι.obj X)).hom =
      eCocone.hom ≫ (coconeFstHom (Limits.biprod.desc (ι.map f) (ι.map (-g))) ≫
        (Limits.biprod.fst : ι.obj X ⊞ ι.obj Y ⟶ ι.obj X)) := by
    apply HomologicalComplex.hom_ext
    intro p
    have hshift :
        (eCocone.hom).f p ≫
          ((CochainComplex.mappingCone (Limits.biprod.desc (ι.map f) (ι.map (-g)))).shiftFunctorObjXIso
            (-1) p (p - 1) (by omega)).hom =
        ((CochainComplex.mappingCone (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))).shiftFunctorObjXIso
          (-1) p (p - 1) (by omega)).hom ≫ eCone.hom.f (p - 1) := by
      have hp : p - 1 = p + (-1) := by omega
      have aux : ∀ q : ℤ, (hq : q = p + (-1)) →
          (eCocone.hom).f p ≫
            ((CochainComplex.mappingCone (Limits.biprod.desc (ι.map f) (ι.map (-g)))).shiftFunctorObjXIso
              (-1) p q hq).hom =
          ((CochainComplex.mappingCone (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))).shiftFunctorObjXIso
            (-1) p q hq).hom ≫ eCone.hom.f q := by
        intro q hq
        subst hq
        simp [eCocone, CochainComplex.shiftFunctorObjXIso]
      exact aux (p - 1) hp
    have hfst :
        eCone.hom.f (p - 1) ≫
          (CochainComplex.mappingCone.fst (Limits.biprod.desc (ι.map f) (ι.map (-g)))).1.v
            (p - 1) p (by omega) =
        (CochainComplex.mappingCone.fst
          (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))).1.v (p - 1) p (by omega) ≫
          eXY.hom.f p := by
      apply CochainComplex.mappingCone.ext_from _ p (p - 1) (by omega)
      · dsimp [eCone, CochainComplex.mappingCone.map]
        rw [CochainComplex.mappingCone.inl_v_desc_f_assoc]
        simp [CochainComplex.HomComplex.Cochain.comp_v
          (CochainComplex.HomComplex.Cochain.ofHom eXY.hom)
          (CochainComplex.mappingCone.inl (Limits.biprod.desc (ι.map f) (ι.map (-g))))
          (zero_add (-1)) p p (p - 1) (add_zero p) (by omega)]
      · dsimp [eCone, CochainComplex.mappingCone.map]
        rw [CochainComplex.mappingCone.inr_f_desc_f_assoc]
        simp
    have he : eXY.hom.f p ≫ (Limits.biprod.fst : ι.obj X ⊞ ι.obj Y ⟶ ι.obj X).f p =
        (ι.map (Limits.biprod.fst : X ⊞ Y ⟶ X)).f p := by
      have he' : eXY.hom ≫ (Limits.biprod.fst : ι.obj X ⊞ ι.obj Y ⟶ ι.obj X) =
          ι.map (Limits.biprod.fst : X ⊞ Y ⟶ X) := by
        simp [eXY, boundedBiprodIso, ι]
      exact congrArg (fun φ : ι.obj (X ⊞ Y) ⟶ ι.obj X ↦ φ.f p) he'
    change (ι.map (DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g))).f p ≫
        (ι.map (Limits.biprod.fst : X ⊞ Y ⟶ X)).f p =
      (eCocone.hom).f p ≫
        (((CochainComplex.mappingCone (Limits.biprod.desc (ι.map f) (ι.map (-g)))).shiftFunctorObjXIso
            (-1) p (p - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone.fst (Limits.biprod.desc (ι.map f) (ι.map (-g)))).1.v
            (p - 1) p (by omega)) ≫
        (Limits.biprod.fst : ι.obj X ⊞ ι.obj Y ⟶ ι.obj X).f p
    simp only [Category.assoc]
    rw [← Category.assoc (eCocone.hom.f p), hshift, Category.assoc,
      ← Category.assoc (eCone.hom.f (p - 1)), hfst, Category.assoc, he]
    rw [← Category.assoc]
    congr 1
    exact boundedInclusion_map_dgMappingCoconeFst_f (DrinfeldWord.dgCospanPullbackMorphism f g) p
  have hneg : CorrectedWeakEquivalence (-g) := (correctedWeakEquivalence_neg_iff g).2 hg
  have htarget : exactAcyclicWithCycles MetrizableLCA.{0}
      (CochainComplex.mappingCone (𝟙 (ι.obj X)) ⊞ CochainComplex.mappingCone (ι.map (-g))) :=
    MetrizableLCA.exactAcyclicWithCycles_biprod _ _
      (exactAcyclicWithCycles_of_contractingHomotopy MetrizableLCA.{0} _
        (CochainComplex.mappingCone.homotopyToZeroOfId (ι.obj X)))
      hneg
  have hcone := exactAcyclicWithCycles_of_iso MetrizableLCA.{0}
    (mappingConeCoconeBiprodFstIso (ι.map f) (ι.map (-g))).symm htarget
  exact (exactAcyclicWithCycles_mappingCone_congr_iff MetrizableLCA.{0}
    eCocone (Iso.refl _) hcomm).2 hcone

/-- **Unconditional base-change stability (`dgCospanPullbackSnd`)**: for any cospan
`X --f→ Z ←g-- Y` in `ComplexCategory`, if `f` is a `CorrectedWeakEquivalence`, then the right
pullback projection `dgCospanPullbackSnd f g : dgCospanPullbackObject f g ⟶ Y` is a
`CorrectedWeakEquivalence`. -/
theorem correctedWeakEquivalence_dgCospanPullbackSnd
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : CorrectedWeakEquivalence f) :
    CorrectedWeakEquivalence (DrinfeldWord.dgCospanPullbackSnd f g) := by
  let ι := (boundedCochainComplex MetrizableLCA.{0}).ι
  let eXY := boundedBiprodIso X Y ≪≫ Limits.biprod.braiding (ι.obj X) (ι.obj Y)
  have hdesc : ι.map (DrinfeldWord.dgCospanPullbackMorphism f g) =
      eXY.hom ≫ Limits.biprod.desc (ι.map (-g)) (ι.map f) := by
    apply (cancel_epi eXY.inv).1
    rw [Iso.inv_hom_id_assoc]
    have hbr_inl : (Limits.biprod.inl : ι.obj Y ⟶ ι.obj Y ⊞ ι.obj X) ≫
        (Limits.biprod.braiding (ι.obj X) (ι.obj Y)).inv = Limits.biprod.inr := by
      apply Limits.biprod.hom_ext <;> simp
    have hbr_inr : (Limits.biprod.inr : ι.obj X ⟶ ι.obj Y ⊞ ι.obj X) ≫
        (Limits.biprod.braiding (ι.obj X) (ι.obj Y)).inv = Limits.biprod.inl := by
      apply Limits.biprod.hom_ext <;> simp
    apply Limits.biprod.hom_ext'
    · simp only [eXY, Iso.trans_inv, Limits.biprod.inl_desc]
      rw [← Category.assoc, ← Category.assoc, hbr_inl]
      dsimp only [boundedBiprodIso]
      rw [Limits.biprod.inr_desc, ← CategoryTheory.Functor.map_comp]
      simp [DrinfeldWord.dgCospanPullbackMorphism, ι]
    · simp only [eXY, Iso.trans_inv, Limits.biprod.inr_desc]
      rw [← Category.assoc, ← Category.assoc, hbr_inr]
      dsimp only [boundedBiprodIso]
      rw [Limits.biprod.inl_desc, ← CategoryTheory.Functor.map_comp]
      simp [DrinfeldWord.dgCospanPullbackMorphism, ι]
  let eCone : CochainComplex.mappingCone (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g)) ≅
      CochainComplex.mappingCone (Limits.biprod.desc (ι.map (-g)) (ι.map f)) :=
    { hom := CochainComplex.mappingCone.map _ _ eXY.hom (𝟙 (ι.obj Z)) (by
        rw [Category.comp_id]; exact hdesc)
      inv := CochainComplex.mappingCone.map _ _ eXY.inv (𝟙 (ι.obj Z)) (by
        rw [Category.comp_id]
        rw [hdesc, Iso.inv_hom_id_assoc])
      hom_inv_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))
      inv_hom_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simpa using CochainComplex.mappingCone.map_id (Limits.biprod.desc (ι.map (-g)) (ι.map f)) }
  let eCocone : ι.obj (DrinfeldWord.dgCospanPullbackObject f g) ≅
      (CochainComplex.mappingCone (Limits.biprod.desc (ι.map (-g)) (ι.map f)))⟦(-1 : ℤ)⟧ :=
    (shiftFunctor (CochainComplex MetrizableLCA.{0} ℤ) (-1 : ℤ)).mapIso eCone
  have hcomm : ι.map (DrinfeldWord.dgCospanPullbackSnd f g) ≫ (Iso.refl (ι.obj Y)).hom =
      eCocone.hom ≫ (coconeFstHom (Limits.biprod.desc (ι.map (-g)) (ι.map f)) ≫
        (Limits.biprod.fst : ι.obj Y ⊞ ι.obj X ⟶ ι.obj Y)) := by
    apply HomologicalComplex.hom_ext
    intro p
    have hshift :
        (eCocone.hom).f p ≫
          ((CochainComplex.mappingCone (Limits.biprod.desc (ι.map (-g)) (ι.map f))).shiftFunctorObjXIso
            (-1) p (p - 1) (by omega)).hom =
        ((CochainComplex.mappingCone (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))).shiftFunctorObjXIso
          (-1) p (p - 1) (by omega)).hom ≫ eCone.hom.f (p - 1) := by
      have hp : p - 1 = p + (-1) := by omega
      have aux : ∀ q : ℤ, (hq : q = p + (-1)) →
          (eCocone.hom).f p ≫
            ((CochainComplex.mappingCone (Limits.biprod.desc (ι.map (-g)) (ι.map f))).shiftFunctorObjXIso
              (-1) p q hq).hom =
          ((CochainComplex.mappingCone (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))).shiftFunctorObjXIso
            (-1) p q hq).hom ≫ eCone.hom.f q := by
        intro q hq
        subst hq
        simp [eCocone, CochainComplex.shiftFunctorObjXIso]
      exact aux (p - 1) hp
    have hfst :
        eCone.hom.f (p - 1) ≫
          (CochainComplex.mappingCone.fst (Limits.biprod.desc (ι.map (-g)) (ι.map f))).1.v
            (p - 1) p (by omega) =
        (CochainComplex.mappingCone.fst
          (ι.map (DrinfeldWord.dgCospanPullbackMorphism f g))).1.v (p - 1) p (by omega) ≫
          eXY.hom.f p := by
      apply CochainComplex.mappingCone.ext_from _ p (p - 1) (by omega)
      · dsimp [eCone, CochainComplex.mappingCone.map]
        rw [CochainComplex.mappingCone.inl_v_desc_f_assoc]
        simp [CochainComplex.HomComplex.Cochain.comp_v
          (CochainComplex.HomComplex.Cochain.ofHom eXY.hom)
          (CochainComplex.mappingCone.inl (Limits.biprod.desc (ι.map (-g)) (ι.map f)))
          (zero_add (-1)) p p (p - 1) (add_zero p) (by omega)]
      · dsimp [eCone, CochainComplex.mappingCone.map]
        rw [CochainComplex.mappingCone.inr_f_desc_f_assoc]
        simp
    have he : eXY.hom.f p ≫ (Limits.biprod.fst : ι.obj Y ⊞ ι.obj X ⟶ ι.obj Y).f p =
        (ι.map (Limits.biprod.snd : X ⊞ Y ⟶ Y)).f p := by
      have he' : eXY.hom ≫ (Limits.biprod.fst : ι.obj Y ⊞ ι.obj X ⟶ ι.obj Y) =
          ι.map (Limits.biprod.snd : X ⊞ Y ⟶ Y) := by
        simp [eXY, boundedBiprodIso, ι]
      exact congrArg (fun φ : ι.obj (X ⊞ Y) ⟶ ι.obj Y ↦ φ.f p) he'
    change (ι.map (DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g))).f p ≫
        (ι.map (Limits.biprod.snd : X ⊞ Y ⟶ Y)).f p =
      (eCocone.hom).f p ≫
        (((CochainComplex.mappingCone (Limits.biprod.desc (ι.map (-g)) (ι.map f))).shiftFunctorObjXIso
            (-1) p (p - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone.fst (Limits.biprod.desc (ι.map (-g)) (ι.map f))).1.v
            (p - 1) p (by omega)) ≫
        (Limits.biprod.fst : ι.obj Y ⊞ ι.obj X ⟶ ι.obj Y).f p
    simp only [Category.assoc]
    rw [← Category.assoc (eCocone.hom.f p), hshift, Category.assoc,
      ← Category.assoc (eCone.hom.f (p - 1)), hfst, Category.assoc, he]
    rw [← Category.assoc]
    congr 1
    exact boundedInclusion_map_dgMappingCoconeFst_f (DrinfeldWord.dgCospanPullbackMorphism f g) p
  have htarget : exactAcyclicWithCycles MetrizableLCA.{0}
      (CochainComplex.mappingCone (𝟙 (ι.obj Y)) ⊞ CochainComplex.mappingCone (ι.map f)) :=
    MetrizableLCA.exactAcyclicWithCycles_biprod _ _
      (exactAcyclicWithCycles_of_contractingHomotopy MetrizableLCA.{0} _
        (CochainComplex.mappingCone.homotopyToZeroOfId (ι.obj Y)))
      hf
  have hcone := exactAcyclicWithCycles_of_iso MetrizableLCA.{0}
    (mappingConeCoconeBiprodFstIso (ι.map (-g)) (ι.map f)).symm htarget
  exact (exactAcyclicWithCycles_mappingCone_congr_iff MetrizableLCA.{0}
    eCocone (Iso.refl _) hcomm).2 hcone

end StrictMappingConeCalculus

/-! ## Section 2: Strict Ore conditions and two-sided roof representation in `ho(directDGEquivalenceForcingQCat)` -/

section HomotopyOreAndRoofRepresentation

open CoherentNervePathFiltration

/-- The strict pushout square in `ComplexCategory` commutes up to an explicit chain homotopy
between `f ≫ dgSpanPushoutInl f g` and `g ≫ dgSpanPushoutInr f g`. -/
noncomputable def dgSpanPushoutSquare_homotopy {X Y Z : ComplexCategory}
    (f : Z ⟶ X) (g : Z ⟶ Y) :
    Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map
        (f ≫ DrinfeldWord.dgSpanPushoutInl f g))
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map
        (g ≫ DrinfeldWord.dgSpanPushoutInr f g)) := by
  let ι := BoundedComplexCategory.ι MetrizableLCA.{0}
  let φ := ι.map (DrinfeldWord.dgSpanPushoutMorphism f g)
  let u : ι.obj Z ⟶ CochainComplex.mappingCone φ :=
    ι.map (f ≫ DrinfeldWord.dgSpanPushoutInl f g)
  let v : ι.obj Z ⟶ CochainComplex.mappingCone φ :=
    ι.map (g ≫ DrinfeldWord.dgSpanPushoutInr f g)
  have hdiff :
      CochainComplex.HomComplex.Cochain.ofHom u =
      CochainComplex.HomComplex.δ (-1) 0 (CochainComplex.mappingCone.inl φ) +
        CochainComplex.HomComplex.Cochain.ofHom v := by
    rw [CochainComplex.mappingCone.δ_inl]
    have hφinr : φ ≫ CochainComplex.mappingCone.inr φ = u - v := by
      have h1 : φ ≫ CochainComplex.mappingCone.inr φ =
          ι.map (DrinfeldWord.dgSpanPushoutMorphism f g ≫
            dgMappingConeInr (DrinfeldWord.dgSpanPushoutMorphism f g)) := by
        rw [ι.map_comp, boundedInclusion_map_dgMappingConeInr]
      rw [h1]
      have h2 : DrinfeldWord.dgSpanPushoutMorphism f g ≫
            dgMappingConeInr (DrinfeldWord.dgSpanPushoutMorphism f g) =
          f ≫ DrinfeldWord.dgSpanPushoutInl f g - g ≫ DrinfeldWord.dgSpanPushoutInr f g := by
        have h3 : DrinfeldWord.dgSpanPushoutMorphism f g =
            f ≫ Limits.biprod.inl - g ≫ Limits.biprod.inr := by
          apply Limits.biprod.hom_ext <;> simp [DrinfeldWord.dgSpanPushoutMorphism]
        conv_lhs => arg 1; rw [h3]
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc]
        rfl
      rw [h2, ι.map_sub]
    rw [hφinr, CochainComplex.HomComplex.Cochain.ofHom_sub, sub_add_cancel]
  exact (CochainComplex.HomComplex.Cochain.equivHomotopy u v).symm
    ⟨CochainComplex.mappingCone.inl φ, hdiff⟩

/-- The strict pullback square in `ComplexCategory` commutes up to an explicit chain homotopy
between `dgCospanPullbackFst f g ≫ f` and `dgCospanPullbackSnd f g ≫ g`. -/
noncomputable def dgCospanPullbackSquare_homotopy {X Y Z : ComplexCategory}
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map
        (DrinfeldWord.dgCospanPullbackFst f g ≫ f))
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map
        (DrinfeldWord.dgCospanPullbackSnd f g ≫ g)) := by
  let ι := BoundedComplexCategory.ι MetrizableLCA.{0}
  let φ := ι.map (DrinfeldWord.dgCospanPullbackMorphism f g)
  let u : (CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧ ⟶ ι.obj Z :=
    ι.map (DrinfeldWord.dgCospanPullbackFst f g ≫ f)
  let v : (CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧ ⟶ ι.obj Z :=
    ι.map (DrinfeldWord.dgCospanPullbackSnd f g ≫ g)
  let c : CochainComplex.HomComplex.Cochain
      ((CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧) (ι.obj Z) (-1) :=
    CochainComplex.HomComplex.Cochain.mk (fun p q hpq ↦
      ((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) p q hpq.symm).hom ≫
        (CochainComplex.mappingCone.snd φ).v q q (add_zero q))
  have hc_eq :
      CochainComplex.HomComplex.Cochain.ofHom u =
      CochainComplex.HomComplex.δ (-1) 0 (-c) +
        CochainComplex.HomComplex.Cochain.ofHom v := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    change p + 0 = q at hpq
    have hq : p = q := by omega
    subst hq
    have hδ := CochainComplex.HomComplex.δ_v (-1) 0 (by omega) (-c) p p (add_zero p)
      (p - 1) (p + 1) (by omega) (by omega)
    simp only [CochainComplex.HomComplex.Cochain.add_v,
      CochainComplex.HomComplex.Cochain.ofHom_v, hδ,
      CochainComplex.HomComplex.Cochain.neg_v, Int.negOnePow_zero,
      Preadditive.neg_comp, Preadditive.comp_neg]
    have hshift_d :
        ((CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧).d p (p + 1) ≫
          ((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) (p + 1) p (by omega)).hom =
        -((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone φ).d (p - 1) p := by
      have h1 : (p + 1) + (-1 : ℤ) = p := by omega
      have h2 : p + (-1 : ℤ) = p - 1 := by omega
      have aux : ∀ (a b : ℤ) (ha : a = (p + 1) + (-1)) (hb : b = p + (-1)),
          ((CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧).d p (p + 1) ≫
            ((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) (p + 1) a ha).hom =
          -((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) p b hb).hom ≫
            (CochainComplex.mappingCone φ).d b a := by
        intro a b ha hb
        subst ha; subst hb
        simp [CochainComplex.shiftFunctorObjXIso]
      exact aux p (p - 1) h1.symm h2.symm
    have hcv1 : c.v (p + 1) p (by omega) =
        ((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) (p + 1) p (by omega)).hom ≫
          (CochainComplex.mappingCone.snd φ).v p p (add_zero p) := rfl
    have hcv2 : c.v p (p - 1) (by omega) =
        ((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
          (CochainComplex.mappingCone.snd φ).v (p - 1) (p - 1) (add_zero (p - 1)) := rfl
    rw [hcv1, hcv2, ← Category.assoc, hshift_d, Preadditive.neg_comp, Category.assoc,
      one_smul, neg_neg, Category.assoc,
      CochainComplex.mappingCone.d_snd_v φ (p - 1) p (by omega),
      Preadditive.comp_add]
    have hfst_φ :
        ((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
            (CochainComplex.mappingCone.fst φ).1.v (p - 1) p (by omega) ≫ φ.f p =
          u.f p - v.f p := by
      rw [← Category.assoc,
        ← boundedInclusion_map_dgMappingCoconeFst_f (DrinfeldWord.dgCospanPullbackMorphism f g) p]
      change (ι.map (DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g) ≫
          DrinfeldWord.dgCospanPullbackMorphism f g)).f p = _
      have hdesc : DrinfeldWord.dgCospanPullbackMorphism f g =
          Limits.biprod.fst ≫ f - Limits.biprod.snd ≫ g := by
        apply Limits.biprod.hom_ext' <;> simp [DrinfeldWord.dgCospanPullbackMorphism]
      have hcomp_eq :
          DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g) ≫
              DrinfeldWord.dgCospanPullbackMorphism f g =
            DrinfeldWord.dgCospanPullbackFst f g ≫ f -
              DrinfeldWord.dgCospanPullbackSnd f g ≫ g := by
        calc
          DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g) ≫
              DrinfeldWord.dgCospanPullbackMorphism f g
            = DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g) ≫
                (Limits.biprod.fst ≫ f - Limits.biprod.snd ≫ g) :=
              congrArg (DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g) ≫ ·) hdesc
          _ = (DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g) ≫
                  Limits.biprod.fst) ≫ f -
                (DrinfeldWord.dgMappingCoconeFst (DrinfeldWord.dgCospanPullbackMorphism f g) ≫
                  Limits.biprod.snd) ≫ g := by
              rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc]
          _ = DrinfeldWord.dgCospanPullbackFst f g ≫ f -
                DrinfeldWord.dgCospanPullbackSnd f g ≫ g := rfl
      rw [hcomp_eq, ι.map_sub]
      rfl
    have hfst_φ' :
        ((CochainComplex.mappingCone φ).shiftFunctorObjXIso (-1) p (p - 1) (by omega)).hom ≫
            ((CochainComplex.mappingCone.fst φ :
              CochainComplex.HomComplex.Cochain (CochainComplex.mappingCone φ)
                (ι.obj (X ⊞ Y)) 1).v (p - 1) p (by omega) ≫ φ.f p) =
          u.f p - v.f p := hfst_φ
    rw [hfst_φ']
    abel
  exact (CochainComplex.HomComplex.Cochain.equivHomotopy u v).symm ⟨-c, hc_eq⟩

/-- Every `1`-simplex of the homotopy-coherent nerve of a simplicial category `C` is in the
image of `ordinaryNerveToSimplicialNerve C`. -/
theorem ordinaryNerveToSimplicialNerve_edge_surjective.{v, u}
    (C : Type u) [Category.{v} C] [CategoryTheory.SimplicialCategory C] :
    Function.Surjective
      ((OrdinaryToSimplicialNerve.ordinaryNerveToSimplicialNerve C).app (op ⦋1⦌)) := by
  intro F
  change CategoryTheory.EnrichedFunctor SSet.{v}
    (CategoryTheory.SimplicialThickening (ULift.{v, 0} (Fin 2))) C at F
  let i₀ : CategoryTheory.SimplicialThickening (ULift.{v, 0} (Fin 2)) :=
    OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 2)
  let i₁ : CategoryTheory.SimplicialThickening (ULift.{v, 0} (Fin 2)) :=
    OrdinaryToSimplicialNerve.thickeningVertex (1 : Fin 2)
  let P₀₁ : CategoryTheory.SimplicialThickening.Path i₀.as i₁.as :=
    { I := {i₀.as, i₁.as}
      left := by simp
      right := by simp
      left_le := fun x hx ↦ by
        rcases (by simpa using hx : x = i₀.as ∨ x = i₁.as) with rfl | rfl
        · exact le_rfl
        · decide
      le_right := fun x hx ↦ by
        rcases (by simpa using hx : x = i₀.as ∨ x = i₁.as) with rfl | rfl
        · decide
        · exact le_rfl }
  have hP₀₁_unique : ∀ P : CategoryTheory.SimplicialThickening.Path i₀.as i₁.as, P = P₀₁ := by
    intro P
    rcases P with ⟨I, hleft, hright, _, _⟩
    congr
    ext x
    constructor
    · intro _
      rcases x with ⟨x⟩
      fin_cases x <;> simp [i₀, i₁, OrdinaryToSimplicialNerve.thickeningVertex]
    · intro _
      rcases x with ⟨x⟩
      fin_cases x
      · exact hleft
      · exact hright
  let v₀₁ : (CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as)) _⦋0⦌ :=
    CategoryTheory.ComposableArrows.mk₀ P₀₁
  let f₀ : (F.obj i₀ ⟶[SSet.{v}] F.obj i₁) _⦋0⦌ :=
    (F.map i₀ i₁).app (op ⦋0⦌) v₀₁
  let f : CategoryTheory.ForgetEnrichment.of SSet.{v} (F.obj i₀) ⟶
      CategoryTheory.ForgetEnrichment.of SSet.{v} (F.obj i₁) :=
    CategoryTheory.ForgetEnrichment.homOf SSet.{v}
      ((SSet.unitHomEquiv (F.obj i₀ ⟶[SSet.{v}] F.obj i₁)).symm f₀)
  refine ⟨CategoryTheory.ComposableArrows.mk₁ f, ?_⟩
  let G := OrdinaryToSimplicialNerve.coherentSimplexOfChain C
    (CategoryTheory.ComposableArrows.mk₁ f)
  change G = F
  have hobj : ∀ i, G.obj i = F.obj i := by
    rintro ⟨⟨i⟩⟩
    fin_cases i <;> rfl
  apply CategoryTheory.EnrichedFunctor.ext SSet.{v} hobj
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  fin_cases i <;> fin_cases j
  · have : IsIso (CategoryTheory.eId SSet.{v} i₀) :=
      (Path.thickPathSelfEIdIso i₀).isIso_hom
    change G.map i₀ i₀ ≫ 𝟙 _ = F.map i₀ i₀
    rw [Category.comp_id]
    apply (cancel_epi (CategoryTheory.eId SSet.{v} i₀)).1
    rw [G.map_id, F.map_id]
    rfl
  · have hG : G.map i₀ i₁ =
        CategoryTheory.SemiCartesianMonoidalCategory.toUnit _ ≫
          CategoryTheory.ForgetEnrichment.homTo SSet.{v} f :=
      OrdinaryToSimplicialNerve.ordinaryNerveToSimplicialNerve_edge C f
    change G.map i₀ i₁ ≫ 𝟙 _ = 𝟙 _ ≫ F.map i₀ i₁
    rw [Category.comp_id, Category.id_comp, hG]
    ext m φ
    have hsub : ∀ x y : CategoryTheory.SimplicialThickening.Path i₀.as i₁.as,
        Subsingleton (x ⟶ y) := fun _ _ ↦ inferInstance
    have hφ : φ = (CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as)).map
        (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op v₀₁ := by
      refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
        (h_map := fun a b g ↦ (hsub _ _).elim _ _)
      exact hP₀₁_unique (φ.obj a)
    rw [hφ]
    have hnatF := ConcreteCategory.congr_hom
      ((F.map i₀ i₁).naturality (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op) v₀₁
    have hnatG := ConcreteCategory.congr_hom
      ((CategoryTheory.SemiCartesianMonoidalCategory.toUnit
          (CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as)) ≫
        CategoryTheory.ForgetEnrichment.homTo SSet.{v} f).naturality
        (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op) v₀₁
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnatF hnatG
    change ((F.map i₀ i₁).app (op ⦋m.unop.len⦌))
        (((CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as)).map
          (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op) v₀₁) =
      ((F.obj i₀ ⟶[SSet.{v}] F.obj i₁).map
        (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op)
        (((F.map i₀ i₁).app (op ⦋0⦌)) v₀₁) at hnatF
    change ((CategoryTheory.SemiCartesianMonoidalCategory.toUnit
        (CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as)) ≫
      CategoryTheory.ForgetEnrichment.homTo SSet.{v} f).app (op ⦋m.unop.len⦌))
        (((CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as)).map
          (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op) v₀₁) =
      ((F.map i₀ i₁).app (op ⦋m.unop.len⦌))
        (((CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as)).map
          (SimplexCategory.const ⦋m.unop.len⦌ ⦋0⦌ 0).op) v₀₁)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hnatG, hnatF]
    congr 1
    change ((CategoryTheory.ForgetEnrichment.homTo SSet.{v} f).app (op ⦋0⦌))
        ((CategoryTheory.SemiCartesianMonoidalCategory.toUnit
          (CategoryTheory.nerve (CategoryTheory.SimplicialThickening.Path i₀.as i₁.as))).app
          (op ⦋0⦌) v₀₁) = f₀
    have hhomTo : CategoryTheory.ForgetEnrichment.homTo SSet.{v} f =
        (SSet.unitHomEquiv (F.obj i₀ ⟶[SSet.{v}] F.obj i₁)).symm f₀ := by
      simp [f]
    rw [hhomTo]
    exact Equiv.apply_symm_apply (SSet.unitHomEquiv (F.obj i₀ ⟶[SSet.{v}] F.obj i₁)) f₀
  · ext m φ
    exact ((by decide : ¬ i₁.as ≤ i₀.as)
      (CategoryTheory.SimplicialThickening.Path.le (φ.obj 0))).elim
  · have : IsIso (CategoryTheory.eId SSet.{v} i₁) :=
      (Path.thickPathSelfEIdIso i₁).isIso_hom
    change G.map i₁ i₁ ≫ 𝟙 _ = F.map i₁ i₁
    rw [Category.comp_id]
    apply (cancel_epi (CategoryTheory.eId SSet.{v} i₁)).1
    rw [G.map_id, F.map_id]
    rfl

/-- The canonical functor from `ComplexCategory` to the homotopy category of
`directDGHomotopyCoherentNerve`. -/
noncomputable def directDGCoherentHomotopyFunctor :
    ComplexCategory ⥤ SSet.hoFunctor.obj directDGHomotopyCoherentNerve where
  obj K :=
    homotopyObject (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm K))
  map {K L} f :=
    edgeHomotopyClass ((CategoryTheory.nerve.edgeMk f).map
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve)
  map_id K := by
    have h1 : (CategoryTheory.nerve.edgeMk (𝟙 K)).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve =
        SSet.Edge.id (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm K)) := by
      rw [CategoryTheory.nerve.edgeMk_id, SSet.Edge.map_id]
    rw [h1]
    exact SSet.Truncated.HomotopyCategory.homMk_id _
  map_comp {K L M} f g := by
    have hcomp : SSet.Edge.CompStruct
        ((CategoryTheory.nerve.edgeMk f).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve)
        ((CategoryTheory.nerve.edgeMk g).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve)
        ((CategoryTheory.nerve.edgeMk (f ≫ g)).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve) :=
      (SSet.Edge.CompStruct.mk (e₀₁ := CategoryTheory.nerve.edgeMk f)
        (e₁₂ := CategoryTheory.nerve.edgeMk g) (e₀₂ := CategoryTheory.nerve.edgeMk (f ≫ g))
        (CategoryTheory.ComposableArrows.mk₂ f g)
        (CategoryTheory.ComposableArrows.ext₁ rfl rfl (by
          change (CategoryTheory.ComposableArrows.mk₂ f g).map' 0 1 = f; simp))
        (CategoryTheory.ComposableArrows.ext₁ rfl rfl (by
          change (CategoryTheory.ComposableArrows.mk₂ f g).map' 1 2 = g; simp))
        (CategoryTheory.ComposableArrows.ext₁ rfl rfl (by
          change (CategoryTheory.ComposableArrows.mk₂ f g).map' 0 2 = f ≫ g
          simp [CategoryTheory.ComposableArrows.mk₂, CategoryTheory.ComposableArrows.Precomp.map,
            CategoryTheory.ComposableArrows.mk₁]))).map
        metrizableComplexNerveToDirectDGHomotopyCoherentNerve
    exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated).symm

/-- The canonical functor from `DirectDGSimplicialCategory` to the homotopy category of
`directDGHomotopyCoherentNerve`. -/
noncomputable def directDGOrdinaryHomotopyFunctor :
    DirectDGSimplicialCategory ⥤ SSet.hoFunctor.obj directDGHomotopyCoherentNerve where
  obj X :=
    homotopyObject (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X))
  map {X Y} f :=
    edgeHomotopyClass ((CategoryTheory.nerve.edgeMk f).map
      directDGOrdinaryNerveToHomotopyCoherentNerve)
  map_id X := by
    have h1 : (CategoryTheory.nerve.edgeMk (𝟙 X)).map
          directDGOrdinaryNerveToHomotopyCoherentNerve =
        SSet.Edge.id (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm X)) := by
      rw [CategoryTheory.nerve.edgeMk_id, SSet.Edge.map_id]
    rw [h1]
    exact SSet.Truncated.HomotopyCategory.homMk_id _
  map_comp {X Y Z} f g := by
    have hcomp : SSet.Edge.CompStruct
        ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve)
        ((CategoryTheory.nerve.edgeMk g).map directDGOrdinaryNerveToHomotopyCoherentNerve)
        ((CategoryTheory.nerve.edgeMk (f ≫ g)).map directDGOrdinaryNerveToHomotopyCoherentNerve) :=
      (SSet.Edge.CompStruct.mk (e₀₁ := CategoryTheory.nerve.edgeMk f)
        (e₁₂ := CategoryTheory.nerve.edgeMk g) (e₀₂ := CategoryTheory.nerve.edgeMk (f ≫ g))
        (CategoryTheory.ComposableArrows.mk₂ f g)
        (CategoryTheory.ComposableArrows.ext₁ rfl rfl (by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          change (CategoryTheory.ComposableArrows.mk₂ f g).map' 0 1 = f; simp))
        (CategoryTheory.ComposableArrows.ext₁ rfl rfl (by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          change (CategoryTheory.ComposableArrows.mk₂ f g).map' 1 2 = g; simp))
        (CategoryTheory.ComposableArrows.ext₁ rfl rfl (by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          change (CategoryTheory.ComposableArrows.mk₂ f g).map' 0 2 = f ≫ g
          simp [CategoryTheory.ComposableArrows.mk₂, CategoryTheory.ComposableArrows.Precomp.map,
            CategoryTheory.ComposableArrows.mk₁]))).map
        directDGOrdinaryNerveToHomotopyCoherentNerve
    exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated).symm

/-- `directDGCoherentHomotopyFunctor` factors strictly through `directDGOrdinaryHomotopyFunctor`. -/
theorem directDGCoherentHomotopyFunctor_eq_comp :
    directDGCoherentHomotopyFunctor =
      directDGSimplicialCategoryOrdinaryEquivalence.inverse ⋙
        directDGOrdinaryHomotopyFunctor := by
  have hobj : ∀ K : ComplexCategory,
      (CategoryTheory.nerveMap directDGSimplicialCategoryOrdinaryEquivalence.inverse).app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm K) =
        CategoryTheory.nerveEquiv.symm
          (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj K) :=
    fun _ ↦ CategoryTheory.ComposableArrows.ext₀ rfl
  refine CategoryTheory.Functor.ext
    (h_obj := fun K ↦ congrArg (fun x ↦ homotopyObject
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌) x)) (hobj K))
    (h_map := fun {K L} f ↦ ?_)
  simp only [Functor.comp_map]
  have hhom :
      ((CategoryTheory.nerve.edgeMk f).map metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge =
      ((CategoryTheory.nerve.edgeMk
        (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f)).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
    change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
        ((CategoryTheory.nerveMap directDGSimplicialCategoryOrdinaryEquivalence.inverse).app
          (op ⦋1⦌) (CategoryTheory.nerve.edgeMk f).edge) =
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
        (CategoryTheory.nerve.edgeMk
          (directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f)).edge
    congr 1
    exact CategoryTheory.ComposableArrows.ext₁ rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hcast : ∀ {x₁ x₂ y₁ y₂ : directDGHomotopyCoherentNerve _⦋0⦌}
      (hx : x₁ = x₂) (hy : y₁ = y₂) (e₁ : SSet.Edge x₁ y₁) (e₂ : SSet.Edge x₂ y₂),
      e₁.edge = e₂.edge →
      edgeHomotopyClass e₁ =
        eqToHom (congrArg homotopyObject hx) ≫ edgeHomotopyClass e₂ ≫
          eqToHom (congrArg homotopyObject hy.symm) := by
    rintro x₁ _ y₁ _ rfl rfl e₁ e₂ he
    have : e₁ = e₂ := SSet.Edge.ext he
    subst this
    simp
  exact hcast
    (congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)) (hobj K))
    (congrArg (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)) (hobj L))
    _ _ hhom

/-- Chain-homotopic morphisms in `DirectDGSimplicialCategory` induce equal morphisms in
`ho(directDGHomotopyCoherentNerve)`. -/
theorem directDGOrdinaryHomotopyFunctor_map_eq_of_homotopy
    {X Y : DirectDGSimplicialCategory} {f g : X ⟶ Y}
    (H : Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map (directDGToComplexFunctor.map g))
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map (directDGToComplexFunctor.map f))) :
    directDGOrdinaryHomotopyFunctor.map f = directDGOrdinaryHomotopyFunctor.map g := by
  let ι := BoundedComplexCategory.ι MetrizableLCA.{0}
  have hH' : Homotopy
      (ι.map (directDGToComplexFunctor.map (f ≫ 𝟙 Y)))
      (ι.map (directDGToComplexFunctor.map g)) := by
    rw [Category.comp_id]
    exact H.symm
  have hscomp :
      (CategoryTheory.SimplicialCategory.sHomComp X Y Y).app (op ⦋0⦌)
        (CategoryTheory.SimplicialCategory.homEquiv' X Y f,
          CategoryTheory.SimplicialCategory.homEquiv' Y Y (𝟙 Y)) =
      CategoryTheory.SimplicialCategory.homEquiv' X Y (f ≫ 𝟙 Y) := by
    exact (directDG_homEquiv_comp f (𝟙 Y)).symm
  let d : CoherentNerveHomotopyInverse.TriangleData DirectDGSimplicialCategory :=
    { X₀ := X
      X₁ := Y
      X₂ := Y
      f₀₁ := f
      f₁₂ := 𝟙 Y
      f₀₂ := g
      path := SSet.Edge.mk
        (directDGMappingEdgeOfHomotopy (a := g) (b := f ≫ 𝟙 Y) hH').edge
        (directDGMappingEdgeOfHomotopy (a := g) (b := f ≫ 𝟙 Y) hH').src_eq
        ((directDGMappingEdgeOfHomotopy (a := g) (b := f ≫ 𝟙 Y) hH').tgt_eq.trans hscomp.symm) }
  let sr := CoherentNerveHomotopyInverse.TriangleData.triangleCompStruct
    DirectDGSimplicialCategory d
  have htri :
      edgeHomotopyClass (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
          DirectDGSimplicialCategory f) ≫
        edgeHomotopyClass (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
          DirectDGSimplicialCategory (𝟙 Y)) =
      edgeHomotopyClass (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
          DirectDGSimplicialCategory g) :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk sr.toTruncated
  have hid :
      edgeHomotopyClass (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
          DirectDGSimplicialCategory (𝟙 Y)) =
        𝟙 (homotopyObject (CoherentNerveHomotopyInverse.TriangleData.coherentVertex
          DirectDGSimplicialCategory Y)) := by
    change SSet.Truncated.HomotopyCategory.homMk
        (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
          DirectDGSimplicialCategory (𝟙 Y)).toTruncated = _
    rw [CoherentNerveHomotopyInverse.TriangleData.coherentEdge_id]
    exact SSet.Truncated.HomotopyCategory.homMk_id _
  rw [hid, Category.comp_id] at htri
  have hedge : ∀ h : X ⟶ Y,
      ((CategoryTheory.nerve.edgeMk h).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge =
        (CoherentNerveHomotopyInverse.TriangleData.coherentEdge
          DirectDGSimplicialCategory h).edge := by
    intro h
    change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
        (CategoryTheory.nerve.edgeMk h).edge =
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌))
        (CategoryTheory.nerve.edgeMk
          (CategoryTheory.ForgetEnrichment.homOf SSet
            (CategoryTheory.eHomEquiv SSet h))).edge
    rfl
  have hEq : ∀ h : X ⟶ Y,
      (CategoryTheory.nerve.edgeMk h).map directDGOrdinaryNerveToHomotopyCoherentNerve =
        CoherentNerveHomotopyInverse.TriangleData.coherentEdge DirectDGSimplicialCategory h := by
    intro h
    apply SSet.Edge.ext
    exact hedge h
  change edgeHomotopyClass _ = edgeHomotopyClass _
  rw [hEq f, hEq g]
  exact htri

/-- Chain-homotopic morphisms in `ComplexCategory` induce equal morphisms in
`ho(directDGHomotopyCoherentNerve)`. -/
theorem directDGCoherentHomotopyFunctor_map_eq_of_homotopy
    {K L : ComplexCategory} {f g : K ⟶ L}
    (H : Homotopy
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map g)
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)) :
    directDGCoherentHomotopyFunctor.map f = directDGCoherentHomotopyFunctor.map g := by
  rw [directDGCoherentHomotopyFunctor_eq_comp]
  dsimp only [Functor.comp_map]
  apply directDGOrdinaryHomotopyFunctor_map_eq_of_homotopy
  let E := directDGSimplicialCategoryOrdinaryEquivalence
  let F := E.inverse
  let X := F.obj K
  let Y := F.obj L
  let ι := BoundedComplexCategory.ι MetrizableLCA.{0}
  let εK : directDGToComplexFunctor.obj X ≅ K := E.counitIso.app K
  let εL : directDGToComplexFunctor.obj Y ≅ L := E.counitIso.app L
  have hconj : ∀ h : K ⟶ L,
      directDGToComplexFunctor.map (F.map h) = εK.hom ≫ h ≫ εL.inv := by
    intro h
    have hn : directDGToComplexFunctor.map (F.map h) ≫ εL.hom = εK.hom ≫ h :=
      E.counitIso.hom.naturality h
    calc
      directDGToComplexFunctor.map (F.map h)
          = directDGToComplexFunctor.map (F.map h) ≫ (εL.hom ≫ εL.inv) := by
              rw [εL.hom_inv_id, Category.comp_id]
      _ = (directDGToComplexFunctor.map (F.map h) ≫ εL.hom) ≫ εL.inv :=
            (Category.assoc _ _ _).symm
      _ = (εK.hom ≫ h) ≫ εL.inv := congrArg (· ≫ εL.inv) hn
      _ = εK.hom ≫ h ≫ εL.inv := Category.assoc _ _ _
  rw [hconj f, hconj g, ι.map_comp, ι.map_comp, ι.map_comp, ι.map_comp]
  exact ((H.compRight (ι.map εL.inv)).compLeft (ι.map εK.hom))

/-- `directDGOrdinaryHomotopyFunctor` is injective on objects. -/
theorem directDGOrdinaryHomotopyFunctor_obj_injective :
    Function.Injective directDGOrdinaryHomotopyFunctor.obj := by
  intro X Y hXY
  have hv : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X) =
      directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y) :=
    congrArg (fun z : SSet.hoFunctor.obj directDGHomotopyCoherentNerve ↦ z.as.as) hXY
  exact congrArg
    (fun F : directDGHomotopyCoherentNerve _⦋0⦌ ↦
      F.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1)))
    hv

/-- `directDGOrdinaryHomotopyFunctor` is surjective on objects. -/
theorem directDGOrdinaryHomotopyFunctor_obj_surjective :
    Function.Surjective directDGOrdinaryHomotopyFunctor.obj := by
  intro x
  rcases x with ⟨⟨v⟩⟩
  obtain ⟨c, hc⟩ := OrdinaryToSimplicialNerve.ordinaryNerveToSimplicialNerve_vertex_surjective
    DirectDGSimplicialCategory v
  refine ⟨c.obj 0, ?_⟩
  dsimp only [directDGOrdinaryHomotopyFunctor, homotopyObject]
  congr 2
  rw [← hc]
  congr 1
  exact CategoryTheory.ComposableArrows.ext₀ rfl

/-- `directDGOrdinaryHomotopyFunctor` is full: every morphism in `ho(directDGHomotopyCoherentNerve)`
is represented by a strict morphism in `DirectDGSimplicialCategory`. -/
theorem directDGOrdinaryHomotopyFunctor_full :
    directDGOrdinaryHomotopyFunctor.Full := by
  refine ⟨fun {X Y} α ↦ ?_⟩
  have _ : SSet.Quasicategory directDGHomotopyCoherentNerve :=
    directDGHomotopyCoherentNerveQCat.property
  obtain ⟨e, he⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj directDGHomotopyCoherentNerve) α
  obtain ⟨c, hc⟩ := ordinaryNerveToSimplicialNerve_edge_surjective
    DirectDGSimplicialCategory e.edge
  change (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)) c = e.edge at hc
  have hX : c.obj 0 = X := by
    have hsrc : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm (c.obj 0)) =
        directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm X) := by
      have hnat := ConcreteCategory.congr_hom
        (directDGOrdinaryNerveToHomotopyCoherentNerve.naturality
          (SimplexCategory.δ (1 : Fin 2)).op) c
      have hnat' : (directDGHomotopyCoherentNerve.δ (1 : Fin 2))
            (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) c) =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            ((CategoryTheory.nerve DirectDGSimplicialCategory).δ (1 : Fin 2) c) := hnat.symm
      rw [hc] at hnat'
      have hesrc : (directDGHomotopyCoherentNerve.δ (1 : Fin 2)) e.edge =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            (CategoryTheory.nerveEquiv.symm X) := e.src_eq
      rw [hesrc] at hnat'
      have hc0 : (CategoryTheory.nerve DirectDGSimplicialCategory).δ (1 : Fin 2) c =
          CategoryTheory.nerveEquiv.symm (c.obj 0) :=
        CategoryTheory.ComposableArrows.ext₀ rfl
      rw [hc0] at hnat'
      exact hnat'.symm
    exact congrArg
      (fun F : directDGHomotopyCoherentNerve _⦋0⦌ ↦
        F.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1)))
      hsrc
  have hY : c.obj 1 = Y := by
    have htgt : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm (c.obj 1)) =
        directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm Y) := by
      have hnat := ConcreteCategory.congr_hom
        (directDGOrdinaryNerveToHomotopyCoherentNerve.naturality
          (SimplexCategory.δ (0 : Fin 2)).op) c
      have hnat' : (directDGHomotopyCoherentNerve.δ (0 : Fin 2))
            (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) c) =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            ((CategoryTheory.nerve DirectDGSimplicialCategory).δ (0 : Fin 2) c) := hnat.symm
      rw [hc] at hnat'
      have hetgt : (directDGHomotopyCoherentNerve.δ (0 : Fin 2)) e.edge =
          directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
            (CategoryTheory.nerveEquiv.symm Y) := e.tgt_eq
      rw [hetgt] at hnat'
      have hc1 : (CategoryTheory.nerve DirectDGSimplicialCategory).δ (0 : Fin 2) c =
          CategoryTheory.nerveEquiv.symm (c.obj 1) :=
        CategoryTheory.ComposableArrows.ext₀ rfl
      rw [hc1] at hnat'
      exact hnat'.symm
    exact congrArg
      (fun F : directDGHomotopyCoherentNerve _⦋0⦌ ↦
        F.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1)))
      htgt
  let f : X ⟶ Y := eqToHom hX.symm ≫ c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hY
  refine ⟨f, ?_⟩
  rw [← he]
  change SSet.Truncated.HomotopyCategory.homMk
      (((CategoryTheory.nerve.edgeMk f).map
        directDGOrdinaryNerveToHomotopyCoherentNerve).toTruncated) =
    SSet.Truncated.HomotopyCategory.homMk e
  congr 1
  ext
  change directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)
      (CategoryTheory.ComposableArrows.mk₁ f) = e.edge
  rw [← hc]
  congr 1
  refine CategoryTheory.ComposableArrows.ext₁ hX.symm hY.symm ?_
  simp [f]

/-- Every isomorphism in `ComplexCategory` is a `GeneratedWeakEquivalence`. -/
theorem generatedWeakEquivalence_of_isIso {K L : ComplexCategory} (f : K ⟶ L) [IsIso f] :
    GeneratedWeakEquivalence f := by
  let ι := BoundedComplexCategory.ι MetrizableLCA.{0}
  exact correctedWeakEquivalence_le_generated f
    (boundedExactWeakEquivalenceWithCycles_of_homotopyEquiv (C := MetrizableLCA.{0})
      ⟨HomotopyEquiv.ofIso (ι.mapIso (asIso f)), rfl⟩)

/-- Generated weak equivalences pulled back to `DirectDGSimplicialCategory` along
`directDGToComplexFunctor`. -/
def DirectDGGeneratedWeakEquivalence : MorphismProperty DirectDGSimplicialCategory :=
  fun _ _ f ↦ GeneratedWeakEquivalence (directDGToComplexFunctor.map f)

instance : DirectDGGeneratedWeakEquivalence.IsMultiplicative where
  id_mem X := by
    change GeneratedWeakEquivalence (directDGToComplexFunctor.map (𝟙 X))
    rw [directDGToComplexFunctor.map_id]
    exact MorphismProperty.id_mem _ _
  comp_mem f g hf hg := by
    change GeneratedWeakEquivalence (directDGToComplexFunctor.map (f ≫ g))
    rw [directDGToComplexFunctor.map_comp]
    exact MorphismProperty.comp_mem _ _ _ hf hg

/-- **Right Ore condition** for `GeneratedWeakEquivalence` in `ho(directDGHomotopyCoherentNerve)`:
every cospan `K --f→ M ←w-- L` with `GeneratedWeakEquivalence w` completes to a homotopy-commutative
square `P --w'→ K`, `P --f'→ L` with `GeneratedWeakEquivalence w'`. -/
theorem directDGCoherentHomotopy_rightOre {K L M : ComplexCategory}
    (f : K ⟶ M) (w : L ⟶ M) (hw : GeneratedWeakEquivalence w) :
    ∃ (P : ComplexCategory) (w' : P ⟶ K) (f' : P ⟶ L),
      GeneratedWeakEquivalence w' ∧
        directDGCoherentHomotopyFunctor.map w' ≫ directDGCoherentHomotopyFunctor.map f =
          directDGCoherentHomotopyFunctor.map f' ≫ directDGCoherentHomotopyFunctor.map w := by
  have hstep : ∀ {X Y Z : ComplexCategory} (u : X ⟶ Z) (v : Y ⟶ Z),
      CorrectedWeakEquivalence v →
        ∃ (P : ComplexCategory) (w' : P ⟶ X) (f' : P ⟶ Y),
          GeneratedWeakEquivalence w' ∧
            directDGCoherentHomotopyFunctor.map w' ≫ directDGCoherentHomotopyFunctor.map u =
              directDGCoherentHomotopyFunctor.map f' ≫ directDGCoherentHomotopyFunctor.map v := by
    intro X Y Z u v hv
    refine ⟨DrinfeldWord.dgCospanPullbackObject u v,
      DrinfeldWord.dgCospanPullbackFst u v,
      DrinfeldWord.dgCospanPullbackSnd u v,
      correctedWeakEquivalence_le_generated _
        (correctedWeakEquivalence_dgCospanPullbackFst u v hv), ?_⟩
    rw [← directDGCoherentHomotopyFunctor.map_comp, ← directDGCoherentHomotopyFunctor.map_comp]
    exact directDGCoherentHomotopyFunctor_map_eq_of_homotopy
      (dgCospanPullbackSquare_homotopy u v).symm
  induction hw generalizing K with
  | of w hw₀ =>
    exact hstep f w hw₀
  | id X =>
    refine ⟨K, 𝟙 K, f, MorphismProperty.id_mem _ K, ?_⟩
    simp
  | comp_of w₁ w₂ _ hw₂ ih₁ =>
    obtain ⟨P₂, w₂', f₂', hw₂', hsq₂⟩ := hstep f w₂ hw₂
    obtain ⟨P₁, w₁', f₁', hw₁', hsq₁⟩ := ih₁ f₂'
    refine ⟨P₁, w₁' ≫ w₂', f₁', MorphismProperty.comp_mem _ _ _ hw₁' hw₂', ?_⟩
    rw [directDGCoherentHomotopyFunctor.map_comp, directDGCoherentHomotopyFunctor.map_comp,
      Category.assoc, hsq₂, ← Category.assoc, hsq₁, Category.assoc]

/-- **Left Ore condition** for `GeneratedWeakEquivalence` in `ho(directDGHomotopyCoherentNerve)`:
every span `K ←f-- M --w→ L` with `GeneratedWeakEquivalence w` completes to a homotopy-commutative
square `K --w'→ Q`, `L --f'→ Q` with `GeneratedWeakEquivalence w'`. -/
theorem directDGCoherentHomotopy_leftOre {K L M : ComplexCategory}
    (f : M ⟶ K) (w : M ⟶ L) (hw : GeneratedWeakEquivalence w) :
    ∃ (Q : ComplexCategory) (w' : K ⟶ Q) (f' : L ⟶ Q),
      GeneratedWeakEquivalence w' ∧
        directDGCoherentHomotopyFunctor.map f ≫ directDGCoherentHomotopyFunctor.map w' =
          directDGCoherentHomotopyFunctor.map w ≫ directDGCoherentHomotopyFunctor.map f' := by
  have hstep : ∀ {X Y Z : ComplexCategory} (u : Z ⟶ X) (v : Z ⟶ Y),
      CorrectedWeakEquivalence v →
        ∃ (Q : ComplexCategory) (w' : X ⟶ Q) (f' : Y ⟶ Q),
          GeneratedWeakEquivalence w' ∧
            directDGCoherentHomotopyFunctor.map u ≫ directDGCoherentHomotopyFunctor.map w' =
              directDGCoherentHomotopyFunctor.map v ≫ directDGCoherentHomotopyFunctor.map f' := by
    intro X Y Z u v hv
    refine ⟨DrinfeldWord.dgSpanPushoutObject u v,
      DrinfeldWord.dgSpanPushoutInl u v,
      DrinfeldWord.dgSpanPushoutInr u v,
      correctedWeakEquivalence_le_generated _
        (correctedWeakEquivalence_dgSpanPushoutInl u v hv), ?_⟩
    rw [← directDGCoherentHomotopyFunctor.map_comp, ← directDGCoherentHomotopyFunctor.map_comp]
    exact directDGCoherentHomotopyFunctor_map_eq_of_homotopy
      (dgSpanPushoutSquare_homotopy u v).symm
  induction hw generalizing K with
  | of w hw₀ =>
    exact hstep f w hw₀
  | id X =>
    refine ⟨K, 𝟙 K, f, MorphismProperty.id_mem _ K, ?_⟩
    simp
  | comp_of w₁ w₂ _ hw₂ ih₁ =>
    obtain ⟨Q₁, w₁', f₁', hw₁', hsq₁⟩ := ih₁ f
    obtain ⟨Q₂, w₂', f₂', hw₂', hsq₂⟩ := hstep f₁' w₂ hw₂
    refine ⟨Q₂, w₁' ≫ w₂', f₂', MorphismProperty.comp_mem _ _ _ hw₁' hw₂', ?_⟩
    rw [directDGCoherentHomotopyFunctor.map_comp, directDGCoherentHomotopyFunctor.map_comp,
      ← Category.assoc, hsq₁, Category.assoc, hsq₂, ← Category.assoc]

/-- **Right Ore condition** for `DirectDGGeneratedWeakEquivalence` in
`ho(directDGHomotopyCoherentNerve)`. -/
theorem directDGOrdinaryHomotopy_rightOre {X Y Z : DirectDGSimplicialCategory}
    (f : X ⟶ Z) (w : Y ⟶ Z) (hw : DirectDGGeneratedWeakEquivalence w) :
    ∃ (P : DirectDGSimplicialCategory) (w' : P ⟶ X) (f' : P ⟶ Y),
      DirectDGGeneratedWeakEquivalence w' ∧
        directDGOrdinaryHomotopyFunctor.map w' ≫ directDGOrdinaryHomotopyFunctor.map f =
          directDGOrdinaryHomotopyFunctor.map f' ≫ directDGOrdinaryHomotopyFunctor.map w := by
  let E := directDGSimplicialCategoryOrdinaryEquivalence
  let K := E.functor.obj X
  obtain ⟨P₀, w₀', f₀', hw₀', hsq₀⟩ :=
    directDGCoherentHomotopy_rightOre (E.functor.map f) (E.functor.map w) hw
  let P := E.inverse.obj P₀
  let w' : P ⟶ X := E.inverse.map w₀' ≫ (E.unitIso.app X).inv
  let f' : P ⟶ Y := E.inverse.map f₀' ≫ (E.unitIso.app Y).inv
  have hw' : DirectDGGeneratedWeakEquivalence w' := by
    refine MorphismProperty.comp_mem DirectDGGeneratedWeakEquivalence _ _ ?_
      (generatedWeakEquivalence_of_isIso (directDGToComplexFunctor.map (E.unitIso.app X).inv))
    change GeneratedWeakEquivalence (E.functor.map (E.inverse.map w₀'))
    have hnat : E.functor.map (E.inverse.map w₀') ≫ (E.counitIso.app K).hom =
        (E.counitIso.app P₀).hom ≫ w₀' := E.counitIso.hom.naturality w₀'
    have h1 : E.functor.map (E.inverse.map w₀') =
        ((E.counitIso.app P₀).hom ≫ w₀') ≫ (E.counitIso.app K).inv :=
      (Iso.eq_comp_inv _).mpr hnat
    rw [h1]
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.comp_mem _ _ _ (generatedWeakEquivalence_of_isIso _) hw₀')
      (generatedWeakEquivalence_of_isIso _)
  refine ⟨P, w', f', hw', ?_⟩
  have hsq₁ : directDGOrdinaryHomotopyFunctor.map (E.inverse.map w₀') ≫
        directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map f)) =
      directDGOrdinaryHomotopyFunctor.map (E.inverse.map f₀') ≫
        directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map w)) := by
    rw [directDGCoherentHomotopyFunctor_eq_comp] at hsq₀
    exact hsq₀
  have hnat_f : (E.unitIso.app X).inv ≫ f =
      E.inverse.map (E.functor.map f) ≫ (E.unitIso.app Z).inv :=
    (E.unitIso.inv.naturality f).symm
  have hnat_w : (E.unitIso.app Y).inv ≫ w =
      E.inverse.map (E.functor.map w) ≫ (E.unitIso.app Z).inv :=
    (E.unitIso.inv.naturality w).symm
  dsimp only [w', f']
  calc
    directDGOrdinaryHomotopyFunctor.map (E.inverse.map w₀' ≫ (E.unitIso.app X).inv) ≫
        directDGOrdinaryHomotopyFunctor.map f
      = directDGOrdinaryHomotopyFunctor.map (E.inverse.map w₀') ≫
          directDGOrdinaryHomotopyFunctor.map ((E.unitIso.app X).inv ≫ f) := by
        rw [directDGOrdinaryHomotopyFunctor.map_comp, directDGOrdinaryHomotopyFunctor.map_comp,
          Category.assoc]
    _ = (directDGOrdinaryHomotopyFunctor.map (E.inverse.map w₀') ≫
          directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map f))) ≫
          directDGOrdinaryHomotopyFunctor.map (E.unitIso.app Z).inv := by
        rw [hnat_f, directDGOrdinaryHomotopyFunctor.map_comp, ← Category.assoc]
    _ = (directDGOrdinaryHomotopyFunctor.map (E.inverse.map f₀') ≫
          directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map w))) ≫
          directDGOrdinaryHomotopyFunctor.map (E.unitIso.app Z).inv := by rw [hsq₁]
    _ = directDGOrdinaryHomotopyFunctor.map (E.inverse.map f₀') ≫
          directDGOrdinaryHomotopyFunctor.map ((E.unitIso.app Y).inv ≫ w) := by
        rw [Category.assoc, ← directDGOrdinaryHomotopyFunctor.map_comp, ← hnat_w]
    _ = directDGOrdinaryHomotopyFunctor.map (E.inverse.map f₀' ≫ (E.unitIso.app Y).inv) ≫
          directDGOrdinaryHomotopyFunctor.map w := by
        rw [directDGOrdinaryHomotopyFunctor.map_comp, directDGOrdinaryHomotopyFunctor.map_comp,
          Category.assoc]

/-- **Left Ore condition** for `DirectDGGeneratedWeakEquivalence` in
`ho(directDGHomotopyCoherentNerve)`. -/
theorem directDGOrdinaryHomotopy_leftOre {X Y Z : DirectDGSimplicialCategory}
    (f : Z ⟶ X) (w : Z ⟶ Y) (hw : DirectDGGeneratedWeakEquivalence w) :
    ∃ (Q : DirectDGSimplicialCategory) (w' : X ⟶ Q) (f' : Y ⟶ Q),
      DirectDGGeneratedWeakEquivalence w' ∧
        directDGOrdinaryHomotopyFunctor.map f ≫ directDGOrdinaryHomotopyFunctor.map w' =
          directDGOrdinaryHomotopyFunctor.map w ≫ directDGOrdinaryHomotopyFunctor.map f' := by
  let E := directDGSimplicialCategoryOrdinaryEquivalence
  let K := E.functor.obj X
  obtain ⟨Q₀, w₀', f₀', hw₀', hsq₀⟩ :=
    directDGCoherentHomotopy_leftOre (E.functor.map f) (E.functor.map w) hw
  let Q := E.inverse.obj Q₀
  let w' : X ⟶ Q := (E.unitIso.app X).hom ≫ E.inverse.map w₀'
  let f' : Y ⟶ Q := (E.unitIso.app Y).hom ≫ E.inverse.map f₀'
  have hw' : DirectDGGeneratedWeakEquivalence w' := by
    refine MorphismProperty.comp_mem DirectDGGeneratedWeakEquivalence _ _
      (generatedWeakEquivalence_of_isIso (directDGToComplexFunctor.map (E.unitIso.app X).hom)) ?_
    change GeneratedWeakEquivalence (E.functor.map (E.inverse.map w₀'))
    have hnat : E.functor.map (E.inverse.map w₀') ≫ (E.counitIso.app Q₀).hom =
        (E.counitIso.app K).hom ≫ w₀' := E.counitIso.hom.naturality w₀'
    have h1 : E.functor.map (E.inverse.map w₀') =
        ((E.counitIso.app K).hom ≫ w₀') ≫ (E.counitIso.app Q₀).inv :=
      (Iso.eq_comp_inv _).mpr hnat
    rw [h1]
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.comp_mem _ _ _ (generatedWeakEquivalence_of_isIso _) hw₀')
      (generatedWeakEquivalence_of_isIso _)
  refine ⟨Q, w', f', hw', ?_⟩
  have hsq₁ : directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map f)) ≫
        directDGOrdinaryHomotopyFunctor.map (E.inverse.map w₀') =
      directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map w)) ≫
        directDGOrdinaryHomotopyFunctor.map (E.inverse.map f₀') := by
    rw [directDGCoherentHomotopyFunctor_eq_comp] at hsq₀
    exact hsq₀
  have hnat_f : f ≫ (E.unitIso.app X).hom =
      (E.unitIso.app Z).hom ≫ E.inverse.map (E.functor.map f) :=
    E.unitIso.hom.naturality f
  have hnat_w : w ≫ (E.unitIso.app Y).hom =
      (E.unitIso.app Z).hom ≫ E.inverse.map (E.functor.map w) :=
    E.unitIso.hom.naturality w
  dsimp only [w', f']
  calc
    directDGOrdinaryHomotopyFunctor.map f ≫
        directDGOrdinaryHomotopyFunctor.map ((E.unitIso.app X).hom ≫ E.inverse.map w₀')
      = directDGOrdinaryHomotopyFunctor.map (f ≫ (E.unitIso.app X).hom) ≫
          directDGOrdinaryHomotopyFunctor.map (E.inverse.map w₀') := by
        rw [directDGOrdinaryHomotopyFunctor.map_comp, directDGOrdinaryHomotopyFunctor.map_comp,
          ← Category.assoc]
    _ = directDGOrdinaryHomotopyFunctor.map (E.unitIso.app Z).hom ≫
          (directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map f)) ≫
            directDGOrdinaryHomotopyFunctor.map (E.inverse.map w₀')) := by
        rw [hnat_f, directDGOrdinaryHomotopyFunctor.map_comp, Category.assoc]
    _ = directDGOrdinaryHomotopyFunctor.map (E.unitIso.app Z).hom ≫
          (directDGOrdinaryHomotopyFunctor.map (E.inverse.map (E.functor.map w)) ≫
            directDGOrdinaryHomotopyFunctor.map (E.inverse.map f₀')) := by rw [hsq₁]
    _ = directDGOrdinaryHomotopyFunctor.map (w ≫ (E.unitIso.app Y).hom) ≫
          directDGOrdinaryHomotopyFunctor.map (E.inverse.map f₀') := by
        rw [← Category.assoc, ← directDGOrdinaryHomotopyFunctor.map_comp, ← hnat_w]
    _ = directDGOrdinaryHomotopyFunctor.map w ≫
          directDGOrdinaryHomotopyFunctor.map ((E.unitIso.app Y).hom ≫ E.inverse.map f₀') := by
        rw [directDGOrdinaryHomotopyFunctor.map_comp, directDGOrdinaryHomotopyFunctor.map_comp,
          ← Category.assoc]

/-- Every morphism in `markedHomotopyMorphismProperty directDGCoherentNerveEdgeMarking` is
represented by a `DirectDGGeneratedWeakEquivalence` in `DirectDGSimplicialCategory`. -/
theorem markedHomotopyMorphismProperty_directDG_exists_ordinary
    {X Y : DirectDGSimplicialCategory}
    {α : directDGOrdinaryHomotopyFunctor.obj X ⟶ directDGOrdinaryHomotopyFunctor.obj Y}
    (hα : markedHomotopyMorphismProperty directDGCoherentNerveEdgeMarking α) :
    ∃ w : X ⟶ Y, DirectDGGeneratedWeakEquivalence w ∧
      α = directDGOrdinaryHomotopyFunctor.map w := by
  have harrow_mk' : ∀ {x y : directDGHomotopyCoherentNerve _⦋0⦌}
      (e : SSet.Edge x y),
      Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e.edge)) =
        Arrow.mk (edgeHomotopyClass e) := by
    rintro x y ⟨edge, rfl, rfl⟩
    rfl
  obtain ⟨a, ha, harr⟩ := hα
  rcases ha with ⟨x, rfl⟩ | ⟨K', L', w', hw', rfl⟩
  · have harr' : Arrow.mk α = Arrow.mk (𝟙 (homotopyObject x)) := by
      have h1 : Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' (SSet.Edge.id x).edge)) =
          Arrow.mk (𝟙 (homotopyObject x)) := by
        have hid_cast : edgeHomotopyClass (SSet.Edge.id x) = 𝟙 (homotopyObject x) :=
          SSet.Truncated.HomotopyCategory.homMk_id _
        rw [← hid_cast]
        exact harrow_mk' (SSet.Edge.id x)
      exact harr.trans h1
    have hsrc : directDGOrdinaryHomotopyFunctor.obj X = homotopyObject x :=
      congrArg Arrow.left harr'
    have htgt : directDGOrdinaryHomotopyFunctor.obj Y = homotopyObject x :=
      congrArg Arrow.right harr'
    have hXY : X = Y := directDGOrdinaryHomotopyFunctor_obj_injective (hsrc.trans htgt.symm)
    subst hXY
    refine ⟨𝟙 X, MorphismProperty.id_mem _ X, ?_⟩
    rw [directDGOrdinaryHomotopyFunctor.map_id]
    have h2 : Arrow.mk (𝟙 (directDGOrdinaryHomotopyFunctor.obj X)) =
        Arrow.mk (𝟙 (homotopyObject x)) := by rw [hsrc]
    have h3 : Arrow.mk α = Arrow.mk (𝟙 (directDGOrdinaryHomotopyFunctor.obj X)) :=
      harr'.trans h2.symm
    injection h3 with _ _ hhom
  · let E := directDGSimplicialCategoryOrdinaryEquivalence
    have harr' : Arrow.mk α =
        Arrow.mk (directDGOrdinaryHomotopyFunctor.map (E.inverse.map w')) := by
      have harr_eq : Arrow.mk (directDGCoherentHomotopyFunctor.map w') =
          Arrow.mk (directDGOrdinaryHomotopyFunctor.map (E.inverse.map w')) := by
        rw [directDGCoherentHomotopyFunctor_eq_comp]
        rfl
      rw [← harr_eq]
      exact harr.trans (harrow_mk' ((CategoryTheory.nerve.edgeMk w').map
        metrizableComplexNerveToDirectDGHomotopyCoherentNerve))
    have hX : X = E.inverse.obj K' :=
      directDGOrdinaryHomotopyFunctor_obj_injective (congrArg Arrow.left harr')
    have hY : Y = E.inverse.obj L' :=
      directDGOrdinaryHomotopyFunctor_obj_injective (congrArg Arrow.right harr')
    subst hX; subst hY
    have hw_ord : DirectDGGeneratedWeakEquivalence (E.inverse.map w') := by
      change GeneratedWeakEquivalence (E.functor.map (E.inverse.map w'))
      have h1 : E.functor.map (E.inverse.map w') =
          (E.counitIso.app K').hom ≫ w' ≫ (E.counitIso.app L').inv := by
        have hnat : E.functor.map (E.inverse.map w') ≫ (E.counitIso.app L').hom =
            (E.counitIso.app K').hom ≫ w' := E.counitIso.hom.naturality w'
        rw [← Category.assoc]
        exact (Iso.eq_comp_inv _).mpr hnat
      rw [h1]
      exact MorphismProperty.comp_mem _ _ _ (generatedWeakEquivalence_of_isIso _)
        (MorphismProperty.comp_mem _ _ _ hw' (generatedWeakEquivalence_of_isIso _))
    refine ⟨E.inverse.map w', hw_ord, ?_⟩
    injection harr' with _ _ hhom

/-- **Right roof representation** in `ho(directDGEquivalenceForcingQCat)`: every morphism
`L_ho(F(X)) ⟶ L_ho(F(Y))` is represented as `L_ho(F(w))⁻¹ ≫ L_ho(F(f))` for a strict right roof
`X ←w-- P --f→ Y` with `DirectDGGeneratedWeakEquivalence w`. -/
theorem directDGEquivalenceForcing_ho_rightRoof_ordinary {X Y : DirectDGSimplicialCategory}
    (α : (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.obj
        (directDGOrdinaryHomotopyFunctor.obj X) ⟶
      (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.obj
        (directDGOrdinaryHomotopyFunctor.obj Y)) :
    ∃ (P : DirectDGSimplicialCategory) (w : P ⟶ X) (f : P ⟶ Y),
      DirectDGGeneratedWeakEquivalence w ∧
        (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.map
            (directDGOrdinaryHomotopyFunctor.map w) ≫ α =
          (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.map
            (directDGOrdinaryHomotopyFunctor.map f) := by
  let W := markedHomotopyMorphismProperty directDGCoherentNerveEdgeMarking
  let L_ho := (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor
  have hLoc : L_ho.IsLocalization W :=
    mappingLocalizationHomotopyFunctor_isLocalization
      directDGEquivalenceForcingMappingLocalizationProperty_direct
  let P_right : MorphismProperty W.Localization := fun A B β ↦
    ∀ (X' Y' : DirectDGSimplicialCategory)
      (hX' : W.Q.obj (directDGOrdinaryHomotopyFunctor.obj X') = A)
      (hY' : W.Q.obj (directDGOrdinaryHomotopyFunctor.obj Y') = B),
      ∃ (P : DirectDGSimplicialCategory) (w : P ⟶ X') (f : P ⟶ Y'),
        DirectDGGeneratedWeakEquivalence w ∧
          W.Q.map (directDGOrdinaryHomotopyFunctor.map w) ≫ eqToHom hX' ≫ β =
            W.Q.map (directDGOrdinaryHomotopyFunctor.map f) ≫ eqToHom hY'
  have : P_right.IsStableUnderComposition := by
    refine ⟨fun {A B C} β₁ β₂ h₁ h₂ X' Z' hX' hZ' ↦ ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, W.Q.obj y = B :=
      ⟨(Localization.Construction.objEquiv W).symm B,
        (Localization.Construction.objEquiv W).apply_symm_apply B⟩
    obtain ⟨Y', rfl⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective y
    obtain ⟨P₁, w₁, f₁, hw₁, hroof₁⟩ := h₁ X' Y' hX' hy
    obtain ⟨P₂, w₂, f₂, hw₂, hroof₂⟩ := h₂ Y' Z' hy hZ'
    obtain ⟨P, w₂', f₁', hw₂', hsq⟩ := directDGOrdinaryHomotopy_rightOre f₁ w₂ hw₂
    refine ⟨P, w₂' ≫ w₁, f₁' ≫ f₂, MorphismProperty.comp_mem _ _ _ hw₂' hw₁, ?_⟩
    rw [directDGOrdinaryHomotopyFunctor.map_comp, W.Q.map_comp,
      directDGOrdinaryHomotopyFunctor.map_comp, W.Q.map_comp]
    simp only [Category.assoc]
    calc
      W.Q.map (directDGOrdinaryHomotopyFunctor.map w₂') ≫
          W.Q.map (directDGOrdinaryHomotopyFunctor.map w₁) ≫ eqToHom hX' ≫ β₁ ≫ β₂
          = W.Q.map (directDGOrdinaryHomotopyFunctor.map w₂') ≫
              (W.Q.map (directDGOrdinaryHomotopyFunctor.map w₁) ≫ eqToHom hX' ≫ β₁) ≫ β₂ := by
              simp only [Category.assoc]
      _ = W.Q.map (directDGOrdinaryHomotopyFunctor.map w₂') ≫
            (W.Q.map (directDGOrdinaryHomotopyFunctor.map f₁) ≫ eqToHom hy) ≫ β₂ := by
            rw [hroof₁]
      _ = (W.Q.map (directDGOrdinaryHomotopyFunctor.map w₂' ≫
            directDGOrdinaryHomotopyFunctor.map f₁)) ≫ eqToHom hy ≫ β₂ := by
            rw [W.Q.map_comp]; simp only [Category.assoc]
      _ = (W.Q.map (directDGOrdinaryHomotopyFunctor.map f₁' ≫
            directDGOrdinaryHomotopyFunctor.map w₂)) ≫ eqToHom hy ≫ β₂ := by
            rw [hsq]
      _ = W.Q.map (directDGOrdinaryHomotopyFunctor.map f₁') ≫
            (W.Q.map (directDGOrdinaryHomotopyFunctor.map w₂) ≫ eqToHom hy ≫ β₂) := by
            rw [W.Q.map_comp]; simp only [Category.assoc]
      _ = W.Q.map (directDGOrdinaryHomotopyFunctor.map f₁') ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map f₂) ≫ eqToHom hZ' := by
            rw [hroof₂]
  have hP_top : P_right = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P_right ?_ ?_
    · intro A B g X' Y' hX' hY'
      have hA : directDGOrdinaryHomotopyFunctor.obj X' = A :=
        (Localization.Construction.objEquiv W).injective hX'
      have hB : directDGOrdinaryHomotopyFunctor.obj Y' = B :=
        (Localization.Construction.objEquiv W).injective hY'
      subst hA; subst hB
      have := directDGOrdinaryHomotopyFunctor_full
      obtain ⟨f, hf⟩ := directDGOrdinaryHomotopyFunctor.map_surjective g
      refine ⟨X', 𝟙 X', f, MorphismProperty.id_mem _ X', ?_⟩
      simp [hf]
    · intro A B w hw X' Y' hX' hY'
      have hA : directDGOrdinaryHomotopyFunctor.obj Y' = A :=
        (Localization.Construction.objEquiv W).injective hY'
      have hB : directDGOrdinaryHomotopyFunctor.obj X' = B :=
        (Localization.Construction.objEquiv W).injective hX'
      subst hA; subst hB
      obtain ⟨w₀, hw₀, rfl⟩ := markedHomotopyMorphismProperty_directDG_exists_ordinary hw
      refine ⟨Y', w₀, 𝟙 Y', hw₀, ?_⟩
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        directDGOrdinaryHomotopyFunctor.map_id, W.Q.map_id]
      exact (Localization.Construction.wIso (directDGOrdinaryHomotopyFunctor.map w₀) hw).hom_inv_id
  let E := Localization.uniq W.Q L_ho W
  let e := Localization.compUniqFunctor W.Q L_ho W
  let β : W.Q.obj (directDGOrdinaryHomotopyFunctor.obj X) ⟶
      W.Q.obj (directDGOrdinaryHomotopyFunctor.obj Y) :=
    E.functor.preimage ((e.app _).hom ≫ α ≫ (e.app _).inv)
  have hβ : E.functor.map β = (e.app _).hom ≫ α ≫ (e.app _).inv :=
    E.functor.map_preimage _
  have hmem : P_right β := by rw [hP_top]; trivial
  obtain ⟨P, w, f, hw, hroof⟩ := hmem X Y rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hroof
  refine ⟨P, w, f, hw, ?_⟩
  have hmap := congrArg E.functor.map hroof
  rw [E.functor.map_comp, hβ] at hmap
  have hnat_w : E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map w)) ≫
      (e.app (directDGOrdinaryHomotopyFunctor.obj X)).hom =
      (e.app (directDGOrdinaryHomotopyFunctor.obj P)).hom ≫
        L_ho.map (directDGOrdinaryHomotopyFunctor.map w) :=
    e.hom.naturality (directDGOrdinaryHomotopyFunctor.map w)
  have hnat_f : E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map f)) ≫
      (e.app (directDGOrdinaryHomotopyFunctor.obj Y)).hom =
      (e.app (directDGOrdinaryHomotopyFunctor.obj P)).hom ≫
        L_ho.map (directDGOrdinaryHomotopyFunctor.map f) :=
    e.hom.naturality (directDGOrdinaryHomotopyFunctor.map f)
  apply (cancel_epi (e.app (directDGOrdinaryHomotopyFunctor.obj P)).hom).1
  apply (cancel_mono (e.app (directDGOrdinaryHomotopyFunctor.obj Y)).inv).1
  simp only [Category.assoc]
  calc
    (e.app _).hom ≫ L_ho.map (directDGOrdinaryHomotopyFunctor.map w) ≫ α ≫ (e.app _).inv
        = ((e.app _).hom ≫ L_ho.map (directDGOrdinaryHomotopyFunctor.map w)) ≫
            α ≫ (e.app _).inv := by simp only [Category.assoc]
    _ = (E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map w)) ≫ (e.app _).hom) ≫
          α ≫ (e.app _).inv := by rw [← hnat_w]
    _ = E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map w)) ≫
          ((e.app _).hom ≫ α ≫ (e.app _).inv) := by simp only [Category.assoc]
    _ = E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map f)) := hmap
    _ = (E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map f)) ≫ (e.app _).hom) ≫
          (e.app _).inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (e.app _).hom ≫ L_ho.map (directDGOrdinaryHomotopyFunctor.map f) ≫ (e.app _).inv := by
          rw [hnat_f, Category.assoc]

/-- **Left roof representation** in `ho(directDGEquivalenceForcingQCat)`: every morphism
`L_ho(F(X)) ⟶ L_ho(F(Y))` is represented as `L_ho(F(f)) ≫ L_ho(F(w))⁻¹` for a strict left roof
`X --f→ Q ←w-- Y` with `DirectDGGeneratedWeakEquivalence w`. -/
theorem directDGEquivalenceForcing_ho_leftRoof_ordinary {X Y : DirectDGSimplicialCategory}
    (α : (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.obj
        (directDGOrdinaryHomotopyFunctor.obj X) ⟶
      (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.obj
        (directDGOrdinaryHomotopyFunctor.obj Y)) :
    ∃ (Q : DirectDGSimplicialCategory) (f : X ⟶ Q) (w : Y ⟶ Q),
      DirectDGGeneratedWeakEquivalence w ∧
        α ≫ (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.map
            (directDGOrdinaryHomotopyFunctor.map w) =
          (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.map
            (directDGOrdinaryHomotopyFunctor.map f) := by
  let W := markedHomotopyMorphismProperty directDGCoherentNerveEdgeMarking
  let L_ho := (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor
  have hLoc : L_ho.IsLocalization W :=
    mappingLocalizationHomotopyFunctor_isLocalization
      directDGEquivalenceForcingMappingLocalizationProperty_direct
  let P_left : MorphismProperty W.Localization := fun A B β ↦
    ∀ (X' Y' : DirectDGSimplicialCategory)
      (hX' : W.Q.obj (directDGOrdinaryHomotopyFunctor.obj X') = A)
      (hY' : W.Q.obj (directDGOrdinaryHomotopyFunctor.obj Y') = B),
      ∃ (Q : DirectDGSimplicialCategory) (f : X' ⟶ Q) (w : Y' ⟶ Q),
        DirectDGGeneratedWeakEquivalence w ∧
          eqToHom hX' ≫ β ≫ eqToHom hY'.symm ≫ W.Q.map (directDGOrdinaryHomotopyFunctor.map w) =
            W.Q.map (directDGOrdinaryHomotopyFunctor.map f)
  have : P_left.IsStableUnderComposition := by
    refine ⟨fun {A B C} β₁ β₂ h₁ h₂ X' Z' hX' hZ' ↦ ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, W.Q.obj y = B :=
      ⟨(Localization.Construction.objEquiv W).symm B,
        (Localization.Construction.objEquiv W).apply_symm_apply B⟩
    obtain ⟨Y', rfl⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective y
    obtain ⟨Q₁, f₁, w₁, hw₁, hroof₁⟩ := h₁ X' Y' hX' hy
    obtain ⟨Q₂, f₂, w₂, hw₂, hroof₂⟩ := h₂ Y' Z' hy hZ'
    obtain ⟨Q, w₁', f₂', hw₁', hsq⟩ := directDGOrdinaryHomotopy_leftOre f₂ w₁ hw₁
    refine ⟨Q, f₁ ≫ f₂', w₂ ≫ w₁', MorphismProperty.comp_mem _ _ _ hw₂ hw₁', ?_⟩
    rw [directDGOrdinaryHomotopyFunctor.map_comp, W.Q.map_comp,
      directDGOrdinaryHomotopyFunctor.map_comp, W.Q.map_comp]
    simp only [Category.assoc]
    calc
      eqToHom hX' ≫ β₁ ≫ β₂ ≫ eqToHom hZ'.symm ≫
          W.Q.map (directDGOrdinaryHomotopyFunctor.map w₂) ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map w₁')
          = eqToHom hX' ≫ β₁ ≫ eqToHom hy.symm ≫
              (eqToHom hy ≫ β₂ ≫ eqToHom hZ'.symm ≫
                W.Q.map (directDGOrdinaryHomotopyFunctor.map w₂)) ≫
              W.Q.map (directDGOrdinaryHomotopyFunctor.map w₁') := by
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = eqToHom hX' ≫ β₁ ≫ eqToHom hy.symm ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map f₂) ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map w₁') := by
            rw [hroof₂]
      _ = eqToHom hX' ≫ β₁ ≫ eqToHom hy.symm ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map f₂ ≫
              directDGOrdinaryHomotopyFunctor.map w₁') := by
            rw [W.Q.map_comp]
      _ = eqToHom hX' ≫ β₁ ≫ eqToHom hy.symm ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map w₁ ≫
              directDGOrdinaryHomotopyFunctor.map f₂') := by
            rw [hsq]
      _ = (eqToHom hX' ≫ β₁ ≫ eqToHom hy.symm ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map w₁)) ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map f₂') := by
            rw [W.Q.map_comp]; simp only [Category.assoc]
      _ = W.Q.map (directDGOrdinaryHomotopyFunctor.map f₁) ≫
            W.Q.map (directDGOrdinaryHomotopyFunctor.map f₂') := by
            rw [hroof₁]
  have hP_top : P_left = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P_left ?_ ?_
    · intro A B g X' Y' hX' hY'
      have hA : directDGOrdinaryHomotopyFunctor.obj X' = A :=
        (Localization.Construction.objEquiv W).injective hX'
      have hB : directDGOrdinaryHomotopyFunctor.obj Y' = B :=
        (Localization.Construction.objEquiv W).injective hY'
      subst hA; subst hB
      have := directDGOrdinaryHomotopyFunctor_full
      obtain ⟨f, hf⟩ := directDGOrdinaryHomotopyFunctor.map_surjective g
      refine ⟨Y', f, 𝟙 Y', MorphismProperty.id_mem _ Y', ?_⟩
      simp [hf]
    · intro A B w hw X' Y' hX' hY'
      have hA : directDGOrdinaryHomotopyFunctor.obj Y' = A :=
        (Localization.Construction.objEquiv W).injective hY'
      have hB : directDGOrdinaryHomotopyFunctor.obj X' = B :=
        (Localization.Construction.objEquiv W).injective hX'
      subst hA; subst hB
      obtain ⟨w₀, hw₀, rfl⟩ := markedHomotopyMorphismProperty_directDG_exists_ordinary hw
      refine ⟨X', 𝟙 X', w₀, hw₀, ?_⟩
      simp only [eqToHom_refl, Category.id_comp, directDGOrdinaryHomotopyFunctor.map_id,
        W.Q.map_id]
      exact (Localization.Construction.wIso (directDGOrdinaryHomotopyFunctor.map w₀) hw).inv_hom_id
  let E := Localization.uniq W.Q L_ho W
  let e := Localization.compUniqFunctor W.Q L_ho W
  let β : W.Q.obj (directDGOrdinaryHomotopyFunctor.obj X) ⟶
      W.Q.obj (directDGOrdinaryHomotopyFunctor.obj Y) :=
    E.functor.preimage ((e.app _).hom ≫ α ≫ (e.app _).inv)
  have hβ : E.functor.map β = (e.app _).hom ≫ α ≫ (e.app _).inv :=
    E.functor.map_preimage _
  have hmem : P_left β := by rw [hP_top]; trivial
  obtain ⟨Q, f, w, hw, hroof⟩ := hmem X Y rfl rfl
  simp only [eqToHom_refl, Category.id_comp] at hroof
  refine ⟨Q, f, w, hw, ?_⟩
  have hmap := congrArg E.functor.map hroof
  rw [E.functor.map_comp, hβ] at hmap
  have hnat_w : E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map w)) ≫
      (e.app (directDGOrdinaryHomotopyFunctor.obj Q)).hom =
      (e.app (directDGOrdinaryHomotopyFunctor.obj Y)).hom ≫
        L_ho.map (directDGOrdinaryHomotopyFunctor.map w) :=
    e.hom.naturality (directDGOrdinaryHomotopyFunctor.map w)
  have hnat_f : E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map f)) ≫
      (e.app (directDGOrdinaryHomotopyFunctor.obj Q)).hom =
      (e.app (directDGOrdinaryHomotopyFunctor.obj X)).hom ≫
        L_ho.map (directDGOrdinaryHomotopyFunctor.map f) :=
    e.hom.naturality (directDGOrdinaryHomotopyFunctor.map f)
  apply (cancel_epi (e.app (directDGOrdinaryHomotopyFunctor.obj X)).hom).1
  apply (cancel_mono (e.app (directDGOrdinaryHomotopyFunctor.obj Q)).inv).1
  simp only [Category.assoc]
  calc
    (e.app _).hom ≫ α ≫ L_ho.map (directDGOrdinaryHomotopyFunctor.map w) ≫ (e.app _).inv
        = ((e.app _).hom ≫ α ≫ (e.app _).inv) ≫
            ((e.app _).hom ≫ L_ho.map (directDGOrdinaryHomotopyFunctor.map w)) ≫
            (e.app _).inv := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = ((e.app _).hom ≫ α ≫ (e.app _).inv) ≫
          (E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map w)) ≫ (e.app _).hom) ≫
          (e.app _).inv := by rw [← hnat_w]
    _ = ((e.app _).hom ≫ α ≫ (e.app _).inv) ≫
          E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map w)) := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map f)) := hmap
    _ = (E.functor.map (W.Q.map (directDGOrdinaryHomotopyFunctor.map f)) ≫ (e.app _).hom) ≫
          (e.app _).inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (e.app _).hom ≫ L_ho.map (directDGOrdinaryHomotopyFunctor.map f) ≫ (e.app _).inv := by
          rw [hnat_f, Category.assoc]

/-- Every `DirectDGGeneratedWeakEquivalence` becomes an equivalence edge in
`directDGEquivalenceForcingQCat` under `directDGOrdinaryNerveToHomotopyCoherentNerve ≫
directDGCoherentNerveToLocalizedQCat`. -/
theorem directDGOrdinaryNerveToLocalizedQCat_inverts_generated
    {X Y : DirectDGSimplicialCategory} (w : X ⟶ Y)
    (hw : DirectDGGeneratedWeakEquivalence w) :
    EdgeIsEquivalence
      (((CategoryTheory.nerve.edgeMk w).map directDGOrdinaryNerveToHomotopyCoherentNerve).map
        directDGCoherentNerveToLocalizedQCat) := by
  let E := directDGSimplicialCategoryOrdinaryEquivalence
  have _ : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  let L_ho := (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor
  have hw_eq : w = (E.unitIso.app X).hom ≫ E.inverse.map (E.functor.map w) ≫
      (E.unitIso.app Y).inv := by
    have hnat : w ≫ (E.unitIso.app Y).hom =
        (E.unitIso.app X).hom ≫ E.inverse.map (E.functor.map w) := E.unitIso.hom.naturality w
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr hnat
  have hiso_unit : ∀ Z : DirectDGSimplicialCategory,
      IsIso (L_ho.map (directDGOrdinaryHomotopyFunctor.map (E.unitIso.app Z).hom)) ∧
      IsIso (L_ho.map (directDGOrdinaryHomotopyFunctor.map (E.unitIso.app Z).inv)) := by
    intro Z
    exact ⟨inferInstance, inferInstance⟩
  have hiso_mid : IsIso (L_ho.map (directDGCoherentHomotopyFunctor.map (E.functor.map w))) := by
    have hmark : directDGCoherentNerveEdgeMarking.marked
        ((CategoryTheory.nerve.edgeMk (E.functor.map w)).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge :=
      Or.inr ⟨E.functor.obj X, E.functor.obj Y, E.functor.map w, hw, rfl⟩
    have heq := directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges _ hmark
    have hmap : L_ho.map (directDGCoherentHomotopyFunctor.map (E.functor.map w)) =
        edgeHomotopyClass (((CategoryTheory.nerve.edgeMk (E.functor.map w)).map
          metrizableComplexNerveToDirectDGHomotopyCoherentNerve).map
            directDGCoherentNerveToLocalizedQCat) :=
      SSet.Truncated.mapHomotopyCategory_homMk _ _
    rw [hmap]
    exact edgeIsEquivalence_of_edge_eq _ _ (by simp [SSet.Edge.map_edge]) heq
  have hiso_w : IsIso (L_ho.map (directDGOrdinaryHomotopyFunctor.map w)) := by
    rw [hw_eq, directDGOrdinaryHomotopyFunctor.map_comp, directDGOrdinaryHomotopyFunctor.map_comp,
      L_ho.map_comp, L_ho.map_comp]
    have hmid' : IsIso (L_ho.map (directDGOrdinaryHomotopyFunctor.map
        (E.inverse.map (E.functor.map w)))) := by
      rw [directDGCoherentHomotopyFunctor_eq_comp] at hiso_mid
      exact hiso_mid
    have := (hiso_unit X).1
    have := (hiso_unit Y).2
    infer_instance
  have hmap_w : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) =
      edgeHomotopyClass (((CategoryTheory.nerve.edgeMk w).map
        directDGOrdinaryNerveToHomotopyCoherentNerve).map directDGCoherentNerveToLocalizedQCat) :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hmap_w] at hiso_w
  exact hiso_w

end HomotopyOreAndRoofRepresentation

/-! ### Section 3: Unconditional Essential Surjectivity on `Δ[1]`, `PullbackCornerShape`, `PushoutCornerShape`, and Pointwise Localization Criteria -/

section DiagramEssentialSurjectivityAndPointwiseLocalization

universe u

open CategoryTheory.MonoidalClosed
open scoped MonoidalCategory

local instance baseSquareIndexCategorySection3 : Category.{0} BaseSquareIndex :=
  Preorder.smallCategory BaseSquareIndex

local instance squareIndexCategorySection3 : Category.{0} SquareIndex.{u} :=
  CategoryTheory.uliftCategory BaseSquareIndex

local instance pullbackCornerIndexCategorySection3 : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance pushoutCornerIndexCategorySection3 : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

private theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [SSet.Quasicategory Y] :
    SSet.Quasicategory X where
  hornFilling' n i σ h0 hn := by
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ e.hom)
    exact ⟨τ ≫ e.inv, by rw [← Category.assoc, ← hτ, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

private theorem stdSimplex_quasicategory (d : ℕ) : SSet.Quasicategory (Δ[d] : SSet.{u}) :=
  quasicategory_of_iso (SSet.stdSimplex.isoNerve d)

private theorem delta_yonedaEquiv {Q : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (g : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    Q.δ i (SSet.yonedaEquiv g) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ g) := by
  have h := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  rw [SSet.yonedaEquiv_comp]
  change (g.app (op ⦋n + 1⦌) ≫ Q.map (SimplexCategory.δ i).op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
    g.app (op ⦋n⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ i))
  rw [← h]
  change g.app (op ⦋n⦌)
      ((Δ[n + 1].map (SimplexCategory.δ i).op) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) = _
  congr 1

/-- In a quasicategory `Q`, a homotopy-category composition equality
`edgeHomotopyClass e₀₁ ≫ edgeHomotopyClass e₁₂ = edgeHomotopyClass e₀₂` lifts to a `2`-simplex
witnessing `SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂`. -/
noncomputable def compStructOfHomotopyCompEq {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₀ x₁ x₂ : Q _⦋0⦌}
    (e₀₁ : SSet.Edge x₀ x₁) (e₁₂ : SSet.Edge x₁ x₂) (e₀₂ : SSet.Edge x₀ x₂)
    (h : edgeHomotopyClass e₀₁ ≫ edgeHomotopyClass e₁₂ = edgeHomotopyClass e₀₂) :
    SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ := by
  refine SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac ?_)
  have hmap := congrArg (hoFunctorToHomotopyCategory₂ Q).map h
  have hmk : ∀ {a b : SSet.OneTruncation₂ ((SSet.truncation 2).obj Q)} (e : a ⟶ b),
      (hoFunctorToHomotopyCategory₂ Q).map (SSet.Truncated.HomotopyCategory.homMk e) =
        SSet.Truncated.HomotopyCategory₂.homMk e := fun e ↦ by
    simp [hoFunctorToHomotopyCategory₂, SSet.Truncated.HomotopyCategory.lift,
      SSet.Truncated.HomotopyCategory.homMk, SSet.Truncated.HomotopyCategory.quotientFunctor,
      Cat.FreeRefl.lift', Cat.FreeRefl.lift, Cat.FreeRefl.homMk,
      Cat.FreeRefl.quotientFunctor, CategoryTheory.Quotient.lift_map_functor_map]
  rw [Functor.map_comp] at hmap
  simpa only [edgeHomotopyClass, hmk] using hmap

/-- Explicit isomorphism `SquareShape ≅ Δ[1] ⊗ Δ[1]`. -/
private def squareShapeIsoProdLocal :
    SquareShape.{u} ≅ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom (fun φ ↦
        (SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ (φ.obj i).down.1,
              fun _ _ hij ↦ (leOfHom (ULift.downFunctor.map (φ.map (homOfLE hij)))).1⟩),
         SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ (φ.obj i).down.2,
              fun _ _ hij ↦ (leOfHom (ULift.downFunctor.map (φ.map (homOfLE hij)))).2⟩)))
      naturality := fun _ _ _ ↦ by
        ext φ
        apply Prod.ext
        · apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
        · apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom (fun p ↦
        { obj := fun i ↦ ULift.up
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom i,
             (SSet.stdSimplex.objEquiv p.2).toOrderHom i)
          map := fun {i j} f ↦
            ULift.upFunctor.map
              (homOfLE ⟨(SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (leOfHom f),
                        (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom f)⟩)
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ })
      naturality := fun _ _ _ ↦ by
        ext p <;> rfl }
  hom_inv_id := by
    ext m φ <;> rfl
  inv_hom_id := by
    ext m p
    · apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
    · apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

/-- Casting the endpoints of an edge preserves its underlying `1`-simplex. -/
private theorem castEndpoints_edge {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) (e : SSet.Edge y₀ y₁) :
    (SSet.Edge.castEndpoints h₀ h₁ e).edge = e.edge := by
  subst h₀; subst h₁; rfl

/-- Pointwise equivalence detection for an arbitrary edge in `(ihom K).obj Q.obj` when `K` is a
quasicategory. -/
private theorem ihom_edgeIsEquivalence_of_pointwise {K : SSet.{u}} [SSet.Quasicategory K]
    {Q : SSet.QCat.{u}} {v₀ v₁ : (ihom K).obj Q.obj _⦋0⦌}
    (e : SSet.Edge v₀ v₁)
    (h : ∀ k : K _⦋0⦌, EdgeIsEquivalence (e.map (internalHomEvaluationAtVertex K Q.obj k))) :
    EdgeIsEquivalence e := by
  let KQ : SSet.QCat.{u} := ⟨K, inferInstance⟩
  let f : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₀))
  let g : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₁))
  have hf : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom) = v₀ := by
    change SSet.unitHomEquiv ((ihom K).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₀))) = v₀
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hg : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom) = v₁ := by
    change SSet.unitHomEquiv ((ihom K).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₁))) = v₁
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.mk e.edge (e.src_eq.trans hf.symm) (e.tgt_eq.trans hg.symm)
  have he' : EdgeIsEquivalence e' := (internalHomEdge_isEquivalence_iff_pointwise e').2 (fun k ↦ by
    refine edgeIsEquivalence_of_edge_eq _ (e.map (internalHomEvaluationAtVertex K Q.obj k)) ?_ (h k)
    exact castEndpoints_edge _ _ _)
  exact edgeIsEquivalence_of_edge_eq _ e' rfl he'

/-- Naturality of `internalHomEvaluationAtVertex` with respect to precomposition `(ihom.pre i)`. -/
private theorem pre_comp_internalHomEvaluationAtVertex {J K Q : SSet.{u}}
    (i : J ⟶ K) (j : J _⦋0⦌) :
    (MonoidalClosed.pre i).app Q ≫ internalHomEvaluationAtVertex J Q j =
      internalHomEvaluationAtVertex K Q (i.app (op ⦋0⦌) j) := by
  unfold internalHomEvaluationAtVertex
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
        rw [← Category.assoc]
        congr 1
    _ = (J.unitHomEquiv.symm j ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫
          (i ▷ (ihom K).obj Q) ≫ (ihom.ev K).app Q := by
        rw [Category.assoc, hpre]
    _ = (K.unitHomEquiv.symm (i.app (op ⦋0⦌) j) ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫
          (ihom.ev K).app Q := by
        rw [← Category.assoc, ← hunit, MonoidalCategory.tensorHom_def,
          MonoidalCategory.tensorHom_def]
        simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id,
          ← MonoidalCategory.comp_whiskerRight]

/-- Naturality of `internalHomEvaluationAtVertex` with respect to postcomposition `(ihom K).map f`. -/
private theorem internalHomEvaluationAtVertex_comp_map {K X Y : SSet.{u}}
    (f : X ⟶ Y) (k : K _⦋0⦌) :
    internalHomEvaluationAtVertex K X k ≫ f =
      (ihom K).map f ≫ internalHomEvaluationAtVertex K Y k := by
  unfold internalHomEvaluationAtVertex
  rw [Category.assoc, Category.assoc]
  have hev : (ihom.ev K).app X ≫ f = (K ◁ (ihom K).map f) ≫ (ihom.ev K).app Y := by simp
  rw [hev]
  have hcomm : (K.unitHomEquiv.symm k ⊗ₘ 𝟙 ((ihom K).obj X)) ≫ (K ◁ (ihom K).map f) =
      ((𝟙_ SSet.{u}) ◁ (ihom K).map f) ≫ (K.unitHomEquiv.symm k ⊗ₘ 𝟙 ((ihom K).obj Y)) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.id_comp,
      ← MonoidalCategory.whisker_exchange, ← Category.assoc, Category.assoc]
    simp
  rw [← Category.assoc (K.unitHomEquiv.symm k ⊗ₘ _), hcomm, Category.assoc,
    ← Category.assoc (λ_ _).inv, ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]

/-- Curried square map `Δ[1] ⟶ (ihom Δ[1]).obj Q` built from two `2`-simplices with matching
diagonal `δ 1`. -/
private def squareArrowMap {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  MonoidalClosed.curry (squareShapeIsoProdLocal.{u}.inv ≫ squareDiagramOfTriangles σTop σBot h)

private theorem squareArrowMap_src {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 2) (SSet.yonedaEquiv (squareArrowMap σTop σBot h)) =
      SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q)
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm (Q.δ (2 : Fin 3) σTop))) := by
  have h1 : ((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 2)
        (SSet.yonedaEquiv (squareArrowMap σTop σBot h)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ squareArrowMap σTop σBot h) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [h1]
  let δ1 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)))
  have hδ1 : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ squareArrowMap σTop σBot h) =
      SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q) (δ1 ≫ squareArrowMap σTop σBot h) := by
    rw [SSet.yonedaEquiv_comp]
    change (squareArrowMap σTop σBot h).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) =
      (squareArrowMap σTop σBot h).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).unitHomEquiv δ1)
    rw [Equiv.apply_symm_apply]
  rw [hδ1]
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold squareArrowMap MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  change ((Δ[1] : SSet.{u}) ◁ δ1) ≫
      squareShapeIsoProdLocal.{u}.inv ≫ squareDiagramOfTriangles σTop σBot h =
    (ρ_ (Δ[1] : SSet.{u})).hom ≫ SSet.yonedaEquiv.symm (Q.δ (2 : Fin 3) σTop)
  have htri : ((Δ[1] : SSet.{u}) ◁ δ1) ≫
        squareShapeIsoProdLocal.{u}.inv =
      (ρ_ (Δ[1] : SSet.{u})).hom ≫ SSet.stdSimplex.δ (2 : Fin 3) ≫
        squareUpperTriangleInclusion.{u} := by
    apply CategoryTheory.NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hval : ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 0 ∨
        ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 1 :=
      Fin.eq_zero_or_eq_succ _ |>.imp_right (fun ⟨k, hk⟩ ↦ by fin_cases k; exact hk)
    change ULift.up ((SSet.stdSimplex.objEquiv p.1).toOrderHom i,
        Fin.succAbove (1 : Fin 2) (0 : Fin 1)) =
      squareUpperTriangleFunctor.{u}.obj
        (ULift.up (Fin.succAbove (2 : Fin 3) ((SSet.stdSimplex.objEquiv p.1).toOrderHom i)))
    rcases hval with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  rw [← Category.assoc, htri, Category.assoc, Category.assoc,
    squareUpperTriangleInclusion_comp_squareDiagramOfTriangles]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

private theorem squareArrowMap_tgt {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 2) (SSet.yonedaEquiv (squareArrowMap σTop σBot h)) =
      SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q)
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm (Q.δ (0 : Fin 3) σBot))) := by
  have h1 : ((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 2)
        (SSet.yonedaEquiv (squareArrowMap σTop σBot h)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ squareArrowMap σTop σBot h) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [h1]
  let δ0 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)))
  have hδ0 : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ squareArrowMap σTop σBot h) =
      SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q) (δ0 ≫ squareArrowMap σTop σBot h) := by
    rw [SSet.yonedaEquiv_comp]
    change (squareArrowMap σTop σBot h).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) =
      (squareArrowMap σTop σBot h).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).unitHomEquiv δ0)
    rw [Equiv.apply_symm_apply]
  rw [hδ0]
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold squareArrowMap MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  change ((Δ[1] : SSet.{u}) ◁ δ0) ≫
      squareShapeIsoProdLocal.{u}.inv ≫ squareDiagramOfTriangles σTop σBot h =
    (ρ_ (Δ[1] : SSet.{u})).hom ≫ SSet.yonedaEquiv.symm (Q.δ (0 : Fin 3) σBot)
  have htri : ((Δ[1] : SSet.{u}) ◁ δ0) ≫
        squareShapeIsoProdLocal.{u}.inv =
      (ρ_ (Δ[1] : SSet.{u})).hom ≫ SSet.stdSimplex.δ (0 : Fin 3) ≫
        squareLowerTriangleInclusion.{u} := by
    apply CategoryTheory.NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hval : ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 0 ∨
        ((SSet.stdSimplex.objEquiv p.1).toOrderHom i) = 1 :=
      Fin.eq_zero_or_eq_succ _ |>.imp_right (fun ⟨k, hk⟩ ↦ by fin_cases k; exact hk)
    change ULift.up ((SSet.stdSimplex.objEquiv p.1).toOrderHom i, (1 : Fin 2)) =
      squareLowerTriangleFunctor.obj
        (ULift.up (Fin.succ ((SSet.stdSimplex.objEquiv p.1).toOrderHom i)))
    rcases hval with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  rw [← Category.assoc, htri, Category.assoc, Category.assoc,
    squareLowerTriangleInclusion_comp_squareDiagramOfTriangles]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

private theorem squareArrowMap_pre_delta0 {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    squareArrowMap σTop σBot h ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q =
      MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm (Q.δ (0 : Fin 3) σTop)) := by
  apply MonoidalClosed.uncurry_injective
  unfold squareArrowMap
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
  have htri : (SSet.stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫
        squareShapeIsoProdLocal.{u}.inv =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        SSet.stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
    apply CategoryTheory.NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hval : ((SSet.stdSimplex.objEquiv p.2).toOrderHom i) = 0 ∨
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom i) = 1 :=
      Fin.eq_zero_or_eq_succ _ |>.imp_right (fun ⟨k, hk⟩ ↦ by fin_cases k; exact hk)
    have hp1 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 := Fin.eq_zero _
    change ULift.up (Fin.succ ((SSet.stdSimplex.objEquiv p.1).toOrderHom i),
        (SSet.stdSimplex.objEquiv p.2).toOrderHom i) =
      squareUpperTriangleFunctor.{u}.obj
        (ULift.up (Fin.succ ((SSet.stdSimplex.objEquiv p.2).toOrderHom i)))
    rw [hp1]
    rcases hval with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  rw [← Category.assoc, htri, Category.assoc, Category.assoc,
    squareUpperTriangleInclusion_comp_squareDiagramOfTriangles]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

private theorem squareArrowMap_pre_delta1 {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    squareArrowMap σTop σBot h ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q =
      MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm (Q.δ (2 : Fin 3) σBot)) := by
  apply MonoidalClosed.uncurry_injective
  unfold squareArrowMap
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
  have htri : (SSet.stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u})) ≫
        squareShapeIsoProdLocal.{u}.inv =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        SSet.stdSimplex.δ (2 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
    apply CategoryTheory.NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hval : ((SSet.stdSimplex.objEquiv p.2).toOrderHom i) = 0 ∨
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom i) = 1 :=
      Fin.eq_zero_or_eq_succ _ |>.imp_right (fun ⟨k, hk⟩ ↦ by fin_cases k; exact hk)
    have hp1 : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 := Fin.eq_zero _
    change ULift.up (Fin.succAbove (1 : Fin 2) ((SSet.stdSimplex.objEquiv p.1).toOrderHom i),
        (SSet.stdSimplex.objEquiv p.2).toOrderHom i) =
      squareLowerTriangleFunctor.{u}.obj
        (ULift.up (Fin.succAbove (2 : Fin 3) ((SSet.stdSimplex.objEquiv p.2).toOrderHom i)))
    rw [hp1]
    rcases hval with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  rw [← Category.assoc, htri, Category.assoc, Category.assoc,
    squareLowerTriangleInclusion_comp_squareDiagramOfTriangles]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

private theorem squareArrowMap_eval_vertex {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot)
    (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q k).app (op ⦋1⦌))
        (SSet.yonedaEquiv (squareArrowMap σTop σBot h)) =
      if (SSet.stdSimplex.objEquiv k).toOrderHom 0 = (0 : Fin 2) then
        Q.δ (2 : Fin 3) σBot
      else
        Q.δ (0 : Fin 3) σTop := by
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hval : (SSet.stdSimplex.objEquiv k).toOrderHom 0 = (0 : Fin 2) ∨
      (SSet.stdSimplex.objEquiv k).toOrderHom 0 = (1 : Fin 2) := by
    rcases h0 : (SSet.stdSimplex.objEquiv k).toOrderHom 0 with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
  have hpre_eval : ∀ (δ : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) (e : Q _⦋1⦌),
      k = δ.app (op ⦋0⦌) v₀ →
      squareArrowMap σTop σBot h ≫ (MonoidalClosed.pre δ).app Q =
        MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
          SSet.yonedaEquiv.symm e) →
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q k).app (op ⦋1⦌))
        (SSet.yonedaEquiv (squareArrowMap σTop σBot h)) = e := by
    intro δ e hk hpre
    rw [hk]
    have h1 : ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q (δ.app (op ⦋0⦌) v₀)).app (op ⦋1⦌))
          (SSet.yonedaEquiv (squareArrowMap σTop σBot h)) =
        SSet.yonedaEquiv (squareArrowMap σTop σBot h ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q (δ.app (op ⦋0⦌) v₀)) := by
      rw [SSet.yonedaEquiv_comp]
    rw [h1, ← pre_comp_internalHomEvaluationAtVertex δ v₀, ← Category.assoc, hpre]
    have heval : MonoidalClosed.curry
          (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
            SSet.yonedaEquiv.symm e) ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q v₀ =
        SSet.yonedaEquiv.symm e := by
      unfold internalHomEvaluationAtVertex
      rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
      have h2 : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry
            (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
              SSet.yonedaEquiv.symm e)) ≫
          (((Δ[0] : SSet.{u}).unitHomEquiv.symm v₀ ⊗ₘ 𝟙 _) ≫ (ihom.ev (Δ[0] : SSet.{u})).app Q) =
          (((Δ[0] : SSet.{u}).unitHomEquiv.symm v₀ ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
            CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) ≫
            SSet.yonedaEquiv.symm e := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
          ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
        change ((Δ[0] : SSet.{u}).unitHomEquiv.symm v₀ ▷ (Δ[1] : SSet.{u})) ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
        rw [MonoidalClosed.uncurry_curry, MonoidalCategory.tensorHom_def,
          MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc]
      rw [h2, ← Category.assoc]
      have h3 : (λ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[0] : SSet.{u}).unitHomEquiv.symm v₀ ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) =
          𝟙 (Δ[1] : SSet.{u}) := by
        ext m x; rfl
      rw [h3, Category.id_comp]
    rw [heval, Equiv.apply_symm_apply]
  rcases hval with h0 | h1
  · simp only [h0, ↓reduceIte]
    refine hpre_eval (SSet.stdSimplex.δ (1 : Fin 2)) (Q.δ (2 : Fin 3) σBot) ?_
      (squareArrowMap_pre_delta1 σTop σBot h)
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    exact h0
  · simp only [h1, Fin.one_eq_zero_iff]
    refine hpre_eval (SSet.stdSimplex.δ (0 : Fin 2)) (Q.δ (0 : Fin 3) σTop) ?_
      (squareArrowMap_pre_delta0 σTop σBot h)
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    exact h1

/-- Lift any vertex of `directDGEquivalenceForcingQCat` to an object of
`DirectDGSimplicialCategory` whose localized image is strictly equal to that vertex. -/
private theorem exists_directDG_vertex_lift (x : directDGEquivalenceForcingQCat.obj _⦋0⦌) :
    ∃ X : DirectDGSimplicialCategory,
      directDGCoherentNerveToLocalizedQCat.app (op ⦋0⦌)
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm X)) = x := by
  obtain ⟨x₀, hx₀⟩ := directDGCoherentNerveToLocalizedQCat_vertex_bijective.2 x
  obtain ⟨X, hX⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject x₀)
  refine ⟨X, ?_⟩
  have hx₀' : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X) = x₀ := by
    exact congrArg (fun a ↦ a.as.as) hX
  rw [hx₀', hx₀]

/-- Right-roof square for an edge `e : x ⟶ y` in `directDGEquivalenceForcingQCat` with prescribed
target lift `Y : DirectDGSimplicialCategory`: produces `f : P ⟶ Y` and an equivalence square
`Δ[1] ⟶ (ihom Δ[1]).obj L` from `ell(f)` to `e` whose `1`-endpoint evaluation is `id y`. -/
private theorem exists_rightRoof_square_for_edge
    {x y : directDGEquivalenceForcingQCat.obj _⦋0⦌}
    (e : SSet.Edge x y) (Y : DirectDGSimplicialCategory)
    (hY : directDGCoherentNerveToLocalizedQCat.app (op ⦋0⦌)
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y)) = y) :
    ∃ (P : DirectDGSimplicialCategory) (f : P ⟶ Y)
      (sq : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj).δ (1 : Fin 2)
          (SSet.yonedaEquiv sq) =
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom.app
          (op ⦋0⦌)
          (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve)
            (MonoidalClosed.curry' (SSet.yonedaEquiv.symm
              ((CategoryTheory.nerve.edgeMk f).map
                directDGOrdinaryNerveToHomotopyCoherentNerve).edge))) ∧
      ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj).δ (0 : Fin 2)
          (SSet.yonedaEquiv sq) =
        SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj)
          (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge)) ∧
      sq ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app
          directDGEquivalenceForcingQCat.obj =
        MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{1}) (Δ[1] : SSet.{1}) ≫
          SSet.yonedaEquiv.symm (SSet.Edge.id y).edge) ∧
      (∀ k : (Δ[1] : SSet.{1}) _⦋0⦌,
        EdgeIsEquivalence
          ((SSet.Edge.mk' (SSet.yonedaEquiv sq)).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1})
              directDGEquivalenceForcingQCat.obj k))) := by
  have _ : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  obtain ⟨X, hX⟩ := exists_directDG_vertex_lift x
  subst hX; subst hY
  let L_ho := (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor
  obtain ⟨P, w, f, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_rightRoof_ordinary (X := X) (Y := Y) (edgeHomotopyClass e)
  let ew := ((CategoryTheory.nerve.edgeMk w).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map directDGCoherentNerveToLocalizedQCat
  let ef := ((CategoryTheory.nerve.edgeMk f).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map directDGCoherentNerveToLocalizedQCat
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csBot : SSet.Edge.CompStruct ew e ef := compStructOfHomotopyCompEq ew e ef hroof
  let csTop : SSet.Edge.CompStruct ef (SSet.Edge.id _) ef := SSet.Edge.CompStruct.compId ef
  have hdiag : directDGEquivalenceForcingQCat.obj.δ (1 : Fin 3) csTop.simplex =
      directDGEquivalenceForcingQCat.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sq := squareArrowMap csTop.simplex csBot.simplex hdiag
  refine ⟨P, f, sq, ?_, ?_, ?_, ?_⟩
  · rw [squareArrowMap_src, csTop.d₂]
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm ef.edge)) =
      SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm
        ((CategoryTheory.nerve.edgeMk f).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).edge) ≫
        (ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCat)
    congr 1
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right]
    unfold MonoidalClosed.curry'
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [squareArrowMap_tgt, csBot.d₀]
  · rw [squareArrowMap_pre_delta0, csTop.d₀]
  · intro k
    have heval := squareArrowMap_eval_vertex csTop.simplex csBot.simplex hdiag k
    by_cases hk : (SSet.stdSimplex.objEquiv k).toOrderHom 0 = (0 : Fin 2)
    · simp only [hk, ↓reduceIte, csBot.d₂] at heval
      exact edgeIsEquivalence_of_edge_eq _ ew heval
        (directDGOrdinaryNerveToLocalizedQCat_inverts_generated w hw)
    · simp only [hk, ↓reduceIte, csTop.d₀] at heval
      exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.id _) heval (edgeIsEquivalence_id _)

/-- Left-roof square for an edge `e : x ⟶ y` in `directDGEquivalenceForcingQCat` with prescribed
source lift `X : DirectDGSimplicialCategory`: produces `f : X ⟶ Q` and an equivalence square
`Δ[1] ⟶ (ihom Δ[1]).obj L` from `e` to `ell(f)` whose `0`-endpoint evaluation is `id x`. -/
private theorem exists_leftRoof_square_for_edge
    {x y : directDGEquivalenceForcingQCat.obj _⦋0⦌}
    (e : SSet.Edge x y) (X : DirectDGSimplicialCategory)
    (hX : directDGCoherentNerveToLocalizedQCat.app (op ⦋0⦌)
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)) = x) :
    ∃ (Q : DirectDGSimplicialCategory) (f : X ⟶ Q)
      (sq : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj).δ (1 : Fin 2)
          (SSet.yonedaEquiv sq) =
        SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj)
          (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge)) ∧
      ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj).δ (0 : Fin 2)
          (SSet.yonedaEquiv sq) =
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom.app
          (op ⦋0⦌)
          (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve)
            (MonoidalClosed.curry' (SSet.yonedaEquiv.symm
              ((CategoryTheory.nerve.edgeMk f).map
                directDGOrdinaryNerveToHomotopyCoherentNerve).edge))) ∧
      sq ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app
          directDGEquivalenceForcingQCat.obj =
        MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{1}) (Δ[1] : SSet.{1}) ≫
          SSet.yonedaEquiv.symm (SSet.Edge.id x).edge) ∧
      (∀ k : (Δ[1] : SSet.{1}) _⦋0⦌,
        EdgeIsEquivalence
          ((SSet.Edge.mk' (SSet.yonedaEquiv sq)).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1})
              directDGEquivalenceForcingQCat.obj k))) := by
  have _ : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  obtain ⟨Y, hY⟩ := exists_directDG_vertex_lift y
  subst hX; subst hY
  let L_ho := (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor
  obtain ⟨Q, f, w, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_leftRoof_ordinary (X := X) (Y := Y) (edgeHomotopyClass e)
  let ew := ((CategoryTheory.nerve.edgeMk w).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map directDGCoherentNerveToLocalizedQCat
  let ef := ((CategoryTheory.nerve.edgeMk f).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map directDGCoherentNerveToLocalizedQCat
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csTop : SSet.Edge.CompStruct e ew ef := compStructOfHomotopyCompEq e ew ef hroof
  let csBot : SSet.Edge.CompStruct (SSet.Edge.id _) ef ef := SSet.Edge.CompStruct.idComp ef
  have hdiag : directDGEquivalenceForcingQCat.obj.δ (1 : Fin 3) csTop.simplex =
      directDGEquivalenceForcingQCat.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sq := squareArrowMap csTop.simplex csBot.simplex hdiag
  refine ⟨Q, f, sq, ?_, ?_, ?_, ?_⟩
  · rw [squareArrowMap_src, csTop.d₂]
  · rw [squareArrowMap_tgt, csBot.d₀]
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm ef.edge)) =
      SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm
        ((CategoryTheory.nerve.edgeMk f).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).edge) ≫
        (ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCat)
    congr 1
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right]
    unfold MonoidalClosed.curry'
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · rw [squareArrowMap_pre_delta1, csBot.d₂]
  · intro k
    have heval := squareArrowMap_eval_vertex csTop.simplex csBot.simplex hdiag k
    by_cases hk : (SSet.stdSimplex.objEquiv k).toOrderHom 0 = (0 : Fin 2)
    · simp only [hk, ↓reduceIte, csBot.d₂] at heval
      exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.id _) heval (edgeIsEquivalence_id _)
    · simp only [hk, ↓reduceIte, csTop.d₀] at heval
      exact edgeIsEquivalence_of_edge_eq _ ew heval
        (directDGOrdinaryNerveToLocalizedQCat_inverts_generated w hw)

/-- **Unconditional essential surjectivity on `Δ[1]`**: postcomposition along
`directDGCoherentNerveToLocalizedQCatMap` is essentially surjective on arrow quasicategories
`Fun(Δ[1], A) ⟶ Fun(Δ[1], L)`. -/
theorem functorQCatPostcomp_arrow_essSurj :
    (SSet.hoFunctor.map
      (functorQCatPostcomp (Δ[1] : SSet.{1})
        directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj := by
  have _ : SSet.Quasicategory (Δ[1] : SSet.{1}) := stdSimplex_quasicategory 1
  let post := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
  refine ⟨fun Y ↦ ?_⟩
  let v : (ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj _⦋0⦌ := Y.as.as
  let e0 : directDGEquivalenceForcingQCat.obj _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm v))
  let e : SSet.Edge (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) e0)
      (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) e0) := SSet.Edge.mk' e0
  obtain ⟨Y₀, hY₀⟩ := exists_directDG_vertex_lift (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) e0)
  obtain ⟨P, f, sq, hsrc, htgt, _, heval⟩ := exists_rightRoof_square_for_edge e Y₀ hY₀
  let u : (ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerve)
      (MonoidalClosed.curry' (SSet.yonedaEquiv.symm
        ((CategoryTheory.nerve.edgeMk f).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).edge))
  have htgt' : ((ihom (Δ[1] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj).δ (0 : Fin 2)
      (SSet.yonedaEquiv sq) = v := by
    rw [htgt]
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e0)) = v
    simp only [e0, Equiv.symm_apply_apply, MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let sqEdge : SSet.Edge (post.hom.app (op ⦋0⦌) u) v :=
    SSet.Edge.mk (SSet.yonedaEquiv sq) hsrc htgt'
  have hsqEq : EdgeIsEquivalence sqEdge := by
    refine ihom_edgeIsEquivalence_of_pointwise sqEdge (fun k ↦ ?_)
    exact edgeIsEquivalence_of_edge_eq _
      ((SSet.Edge.mk' (SSet.yonedaEquiv sq)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat.obj k))
      rfl (heval k)
  have : IsIso (edgeHomotopyClass sqEdge) := hsqEq
  exact ⟨homotopyObject u, ⟨asIso (edgeHomotopyClass sqEdge)⟩⟩

/-- Uncurrying a `0`-simplex of `(ihom J).obj Q` obtained by precomposition along `i : J ⟶ K`. -/
private theorem uncurry'_pre_app_zero {J K Q : SSet.{u}} (i : J ⟶ K) (v : (ihom K).obj Q _⦋0⦌) :
    MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom J).obj Q)).symm
      (((MonoidalClosed.pre i).app Q).app (op ⦋0⦌) v)) =
      i ≫ MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q)).symm v) := by
  have hsymm : (SSet.unitHomEquiv ((ihom J).obj Q)).symm
        (((MonoidalClosed.pre i).app Q).app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv ((ihom K).obj Q)).symm v ≫ (MonoidalClosed.pre i).app Q := by
    apply (SSet.unitHomEquiv ((ihom J).obj Q)).injective
    rw [Equiv.apply_symm_apply]
    change (((MonoidalClosed.pre i).app Q).app (op ⦋0⦌)) v =
      (((MonoidalClosed.pre i).app Q).app (op ⦋0⦌))
        ((SSet.unitHomEquiv ((ihom K).obj Q)) ((SSet.unitHomEquiv ((ihom K).obj Q)).symm v))
    rw [Equiv.apply_symm_apply]
  rw [hsymm]
  apply MonoidalClosed.curry'_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.curry'_uncurry', MonoidalClosed.uncurry_pre_app]
  unfold MonoidalClosed.curry' MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc, ← Category.assoc,
    ← MonoidalCategory.rightUnitor_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Uncurrying a `0`-simplex of `(ihom K).obj Y` obtained by postcomposition along `f : X ⟶ Y`. -/
private theorem uncurry'_ihom_map_zero {K X Y : SSet.{u}} (f : X ⟶ Y) (v : (ihom K).obj X _⦋0⦌) :
    MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Y)).symm
      (((ihom K).map f).app (op ⦋0⦌) v)) =
      MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj X)).symm v) ≫ f := by
  have hsymm : (SSet.unitHomEquiv ((ihom K).obj Y)).symm
        (((ihom K).map f).app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv ((ihom K).obj X)).symm v ≫ (ihom K).map f := by
    apply (SSet.unitHomEquiv ((ihom K).obj Y)).injective
    rw [Equiv.apply_symm_apply]
    change (((ihom K).map f).app (op ⦋0⦌)) v =
      (((ihom K).map f).app (op ⦋0⦌))
        ((SSet.unitHomEquiv ((ihom K).obj X)) ((SSet.unitHomEquiv ((ihom K).obj X)).symm v))
    rw [Equiv.apply_symm_apply]
  rw [hsymm]
  unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- **Unconditional essential surjectivity on `PullbackCornerShape`**: postcomposition along
`directDGCoherentNerveToLocalizedQCatMap` is essentially surjective on cospan diagram
quasicategories `Fun(PullbackCornerShape, A) ⟶ Fun(PullbackCornerShape, L)`. -/
theorem functorQCatPostcomp_pullbackCorner_essSurj :
    (SSet.hoFunctor.map
      (functorQCatPostcomp PullbackCornerShape.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj := by
  let post := functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let L := directDGEquivalenceForcingQCat
  let A := directDGHomotopyCoherentNerveQCat
  let hpbL := functorQCatPullbackCorner_isPullback L
  refine ⟨fun Y ↦ ?_⟩
  let v : (ihom PullbackCornerShape.{1}).obj L.obj _⦋0⦌ := Y.as.as
  let diagV : PullbackCornerShape.{1} ⟶ L.obj :=
    MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm v)
  let eL0 : L.obj _⦋1⦌ := SSet.yonedaEquiv (pullbackCornerLeftInclusion.{1} ≫ diagV)
  let eR0 : L.obj _⦋1⦌ := SSet.yonedaEquiv (pullbackCornerRightInclusion.{1} ≫ diagV)
  have hcommon : L.obj.δ (0 : Fin 2) eL0 = L.obj.δ (0 : Fin 2) eR0 := by
    have hL := delta_yonedaEquiv (0 : Fin 2) (pullbackCornerLeftInclusion.{1} ≫ diagV)
    have hR := delta_yonedaEquiv (0 : Fin 2) (pullbackCornerRightInclusion.{1} ≫ diagV)
    rw [hL, hR, ← Category.assoc, ← Category.assoc, pullbackCornerShape_isPushout.{1}.w]
  let z : L.obj _⦋0⦌ := L.obj.δ (0 : Fin 2) eL0
  let eL : SSet.Edge (L.obj.δ (1 : Fin 2) eL0) z := SSet.Edge.mk' eL0
  let eR : SSet.Edge (L.obj.δ (1 : Fin 2) eR0) z :=
    SSet.Edge.mk eR0 rfl hcommon.symm
  obtain ⟨Z, hZ⟩ := exists_directDG_vertex_lift z
  obtain ⟨PL, fL, sqL, hsrcL, htgtL, hpreL, hevalL⟩ := exists_rightRoof_square_for_edge eL Z hZ
  obtain ⟨PR, fR, sqR, hsrcR, htgtR, hpreR, hevalR⟩ := exists_rightRoof_square_for_edge eR Z hZ
  have _ : SSet.Quasicategory (Δ[1] : SSet.{1}) := stdSimplex_quasicategory 1
  let Δ1Q : SSet.QCat.{1} := ⟨(Δ[1] : SSet.{1}), inferInstance⟩
  have hcompat :
      ObjectProperty.homMk (X := Δ1Q) sqL ≫ functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) L =
      ObjectProperty.homMk (X := Δ1Q) sqR ≫ functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) L := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hpreL.trans hpreR.symm
  let sqQCat : Δ1Q ⟶ functorQCat PullbackCornerShape.{1} L (canonicalFunctorQuasicategory _ _) :=
    hpbL.lift (ObjectProperty.homMk (X := Δ1Q) sqL) (ObjectProperty.homMk (X := Δ1Q) sqR) hcompat
  let sqMap : (Δ[1] : SSet.{1}) ⟶ (ihom PullbackCornerShape.{1}).obj L.obj := sqQCat.hom
  have hsqL : sqMap ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj = sqL :=
    congrArg (fun k ↦ k.hom) (hpbL.lift_fst (ObjectProperty.homMk (X := Δ1Q) sqL) (ObjectProperty.homMk (X := Δ1Q) sqR) hcompat)
  have hsqR : sqMap ≫ (MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj = sqR :=
    congrArg (fun k ↦ k.hom) (hpbL.lift_snd (ObjectProperty.homMk (X := Δ1Q) sqL) (ObjectProperty.homMk (X := Δ1Q) sqR) hcompat)
  let eL_A := ((CategoryTheory.nerve.edgeMk fL).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let eR_A := ((CategoryTheory.nerve.edgeMk fR).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  have hcommonA : A.obj.δ (0 : Fin 2) eL_A = A.obj.δ (0 : Fin 2) eR_A :=
    ((CategoryTheory.nerve.edgeMk fL).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq.trans
      ((CategoryTheory.nerve.edgeMk fR).map directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq.symm
  let u : (ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve _⦋0⦌ :=
    pullbackCornerVertexOfEdges A eL_A eR_A hcommonA
  have hsrc : ((ihom PullbackCornerShape.{1}).obj L.obj).δ (1 : Fin 2)
      (SSet.yonedaEquiv sqMap) = post.hom.app (op ⦋0⦌) u := by
    apply (SSet.unitHomEquiv _).symm.injective
    apply MonoidalClosed.uncurry'_injective
    apply pullbackCornerShape_isPushout.{1}.hom_ext
    · have h1 : pullbackCornerLeftInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PullbackCornerShape.{1}).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqL))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hleft_val : ((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqL := by
          rw [← hsqL, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PullbackCornerShape.{1}).obj L.obj).δ (1 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2)
            (((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hleft_val] at h0
        exact h0
      rw [h1, hsrcL]
      change MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌)
              (SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm eL_A))))) =
        pullbackCornerLeftInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom PullbackCornerShape.{1}).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌) u))
      have hL_u : pullbackCornerLeftInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm u) =
          SSet.yonedaEquiv.symm eL_A := by
        change pullbackCornerLeftInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (SSet.unitHomEquiv _ (MonoidalClosed.curry' (pullbackCornerDiagramOfEdges eL_A eR_A hcommonA)))) = _
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
        exact pullbackCornerShape_isPushout.{1}.inl_desc _ _ _
      rw [uncurry'_ihom_map_zero, uncurry'_ihom_map_zero, ← Category.assoc, hL_u,
        Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
    · have h1 : pullbackCornerRightInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PullbackCornerShape.{1}).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqR))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hright_val : ((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqR := by
          rw [← hsqR, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PullbackCornerShape.{1}).obj L.obj).δ (1 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2)
            (((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hright_val] at h0
        exact h0
      rw [h1, hsrcR]
      have hR_u : pullbackCornerRightInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm u) =
          SSet.yonedaEquiv.symm eR_A := by
        change pullbackCornerRightInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (SSet.unitHomEquiv _ (MonoidalClosed.curry' (pullbackCornerDiagramOfEdges eL_A eR_A hcommonA)))) = _
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
        exact pullbackCornerShape_isPushout.{1}.inr_desc _ _ _
      change MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌)
              (SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm eR_A))))) =
        pullbackCornerRightInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom PullbackCornerShape.{1}).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌) u))
      rw [uncurry'_ihom_map_zero, uncurry'_ihom_map_zero, ← Category.assoc, hR_u,
        Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  have htgt : ((ihom PullbackCornerShape.{1}).obj L.obj).δ (0 : Fin 2)
      (SSet.yonedaEquiv sqMap) = v := by
    apply (SSet.unitHomEquiv _).symm.injective
    apply MonoidalClosed.uncurry'_injective
    apply pullbackCornerShape_isPushout.{1}.hom_ext
    · apply SSet.yonedaEquiv.injective
      have h1 : pullbackCornerLeftInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PullbackCornerShape.{1}).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqL))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hleft_val : ((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqL := by
          rw [← hsqL, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PullbackCornerShape.{1}).obj L.obj).δ (0 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2)
            (((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hleft_val] at h0
        exact h0
      rw [h1, htgtL, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry',
        Equiv.apply_symm_apply]
      rfl
    · apply SSet.yonedaEquiv.injective
      have h1 : pullbackCornerRightInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PullbackCornerShape.{1}).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqR))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hright_val : ((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqR := by
          rw [← hsqR, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PullbackCornerShape.{1}).obj L.obj).δ (0 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2)
            (((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hright_val] at h0
        exact h0
      rw [h1, htgtR, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry',
        Equiv.apply_symm_apply]
      rfl
  let sqEdge : SSet.Edge (post.hom.app (op ⦋0⦌) u) v :=
    SSet.Edge.mk (SSet.yonedaEquiv sqMap) hsrc htgt
  have hsqEq : EdgeIsEquivalence sqEdge := by
    refine ihom_edgeIsEquivalence_of_pointwise sqEdge (fun k ↦ ?_)
    have hk_cases : (∃ j : (Δ[1] : SSet.{1}) _⦋0⦌,
          k = pullbackCornerLeftInclusion.{1}.app (op ⦋0⦌) j) ∨
        (∃ j : (Δ[1] : SSet.{1}) _⦋0⦌,
          k = pullbackCornerRightInclusion.{1}.app (op ⦋0⦌) j) := by
      rcases hk0 : (k.obj 0).down with _ | (_ | _)
      · refine Or.inl ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1), ?_⟩
        exact CategoryTheory.ComposableArrows.ext₀ (ULift.ext hk0)
      · refine Or.inl ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0), ?_⟩
        exact CategoryTheory.ComposableArrows.ext₀ (ULift.ext hk0)
      · refine Or.inr ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0), ?_⟩
        exact CategoryTheory.ComposableArrows.ext₀ (ULift.ext hk0)
    rcases hk_cases with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine edgeIsEquivalence_of_edge_eq _
        ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j)) ?_ (hevalL j)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (fun f : (ihom PullbackCornerShape.{1}).obj L.obj ⟶ L.obj ↦ f.app (op ⦋1⦌))
          (pre_comp_internalHomEvaluationAtVertex (Q := L.obj) pullbackCornerLeftInclusion.{1} j))
        (SSet.yonedaEquiv sqMap)
      change ((internalHomEvaluationAtVertex PullbackCornerShape.{1} L.obj
            (pullbackCornerLeftInclusion.{1}.app (op ⦋0⦌) j)).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqMap) =
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqL)
      rw [← hcomp]
      change ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (((MonoidalClosed.pre pullbackCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap)) = _
      rw [← hsqL, SSet.yonedaEquiv_comp]
    · refine edgeIsEquivalence_of_edge_eq _
        ((SSet.Edge.mk' (SSet.yonedaEquiv sqR)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j)) ?_ (hevalR j)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (fun f : (ihom PullbackCornerShape.{1}).obj L.obj ⟶ L.obj ↦ f.app (op ⦋1⦌))
          (pre_comp_internalHomEvaluationAtVertex (Q := L.obj) pullbackCornerRightInclusion.{1} j))
        (SSet.yonedaEquiv sqMap)
      change ((internalHomEvaluationAtVertex PullbackCornerShape.{1} L.obj
            (pullbackCornerRightInclusion.{1}.app (op ⦋0⦌) j)).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqMap) =
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqR)
      rw [← hcomp]
      change ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (((MonoidalClosed.pre pullbackCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap)) = _
      rw [← hsqR, SSet.yonedaEquiv_comp]
  have : IsIso (edgeHomotopyClass sqEdge) := hsqEq
  exact ⟨homotopyObject u, ⟨asIso (edgeHomotopyClass sqEdge)⟩⟩

/-- **Unconditional essential surjectivity on `PushoutCornerShape`**: postcomposition along
`directDGCoherentNerveToLocalizedQCatMap` is essentially surjective on span diagram
quasicategories `Fun(PushoutCornerShape, A) ⟶ Fun(PushoutCornerShape, L)`. -/
theorem functorQCatPostcomp_pushoutCorner_essSurj :
    (SSet.hoFunctor.map
      (functorQCatPostcomp PushoutCornerShape.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj := by
  let post := functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let L := directDGEquivalenceForcingQCat
  let A := directDGHomotopyCoherentNerveQCat
  let hpbL := functorQCatPushoutCorner_isPullback L
  refine ⟨fun Y ↦ ?_⟩
  let v : (ihom PushoutCornerShape.{1}).obj L.obj _⦋0⦌ := Y.as.as
  let diagV : PushoutCornerShape.{1} ⟶ L.obj :=
    MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm v)
  let eL0 : L.obj _⦋1⦌ := SSet.yonedaEquiv (pushoutCornerLeftInclusion.{1} ≫ diagV)
  let eR0 : L.obj _⦋1⦌ := SSet.yonedaEquiv (pushoutCornerRightInclusion.{1} ≫ diagV)
  have hcommon : L.obj.δ (1 : Fin 2) eL0 = L.obj.δ (1 : Fin 2) eR0 := by
    have hL := delta_yonedaEquiv (1 : Fin 2) (pushoutCornerLeftInclusion.{1} ≫ diagV)
    have hR := delta_yonedaEquiv (1 : Fin 2) (pushoutCornerRightInclusion.{1} ≫ diagV)
    rw [hL, hR, ← Category.assoc, ← Category.assoc, pushoutCornerShape_isPushout.{1}.w]
  let x : L.obj _⦋0⦌ := L.obj.δ (1 : Fin 2) eL0
  let eL : SSet.Edge x (L.obj.δ (0 : Fin 2) eL0) := SSet.Edge.mk' eL0
  let eR : SSet.Edge x (L.obj.δ (0 : Fin 2) eR0) :=
    SSet.Edge.mk eR0 hcommon.symm rfl
  obtain ⟨X, hX⟩ := exists_directDG_vertex_lift x
  obtain ⟨QL, fL, sqL, hsrcL, htgtL, hpreL, hevalL⟩ := exists_leftRoof_square_for_edge eL X hX
  obtain ⟨QR, fR, sqR, hsrcR, htgtR, hpreR, hevalR⟩ := exists_leftRoof_square_for_edge eR X hX
  have _ : SSet.Quasicategory (Δ[1] : SSet.{1}) := stdSimplex_quasicategory 1
  let Δ1Q : SSet.QCat.{1} := ⟨(Δ[1] : SSet.{1}), inferInstance⟩
  have hcompat :
      ObjectProperty.homMk (X := Δ1Q) sqL ≫ functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) L =
      ObjectProperty.homMk (X := Δ1Q) sqR ≫ functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) L := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hpreL.trans hpreR.symm
  let sqQCat : Δ1Q ⟶ functorQCat PushoutCornerShape.{1} L (canonicalFunctorQuasicategory _ _) :=
    hpbL.lift (ObjectProperty.homMk (X := Δ1Q) sqL) (ObjectProperty.homMk (X := Δ1Q) sqR) hcompat
  let sqMap : (Δ[1] : SSet.{1}) ⟶ (ihom PushoutCornerShape.{1}).obj L.obj := sqQCat.hom
  have hsqL : sqMap ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj = sqL :=
    congrArg (fun k ↦ k.hom) (hpbL.lift_fst (ObjectProperty.homMk (X := Δ1Q) sqL) (ObjectProperty.homMk (X := Δ1Q) sqR) hcompat)
  have hsqR : sqMap ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj = sqR :=
    congrArg (fun k ↦ k.hom) (hpbL.lift_snd (ObjectProperty.homMk (X := Δ1Q) sqL) (ObjectProperty.homMk (X := Δ1Q) sqR) hcompat)
  let eL_A := ((CategoryTheory.nerve.edgeMk fL).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let eR_A := ((CategoryTheory.nerve.edgeMk fR).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  have hcommonA : A.obj.δ (1 : Fin 2) eL_A = A.obj.δ (1 : Fin 2) eR_A :=
    ((CategoryTheory.nerve.edgeMk fL).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq.trans
      ((CategoryTheory.nerve.edgeMk fR).map directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq.symm
  let u : (ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve _⦋0⦌ :=
    pushoutCornerVertexOfEdges A eL_A eR_A hcommonA
  have hsrc : ((ihom PushoutCornerShape.{1}).obj L.obj).δ (1 : Fin 2)
      (SSet.yonedaEquiv sqMap) = v := by
    apply (SSet.unitHomEquiv _).symm.injective
    apply MonoidalClosed.uncurry'_injective
    apply pushoutCornerShape_isPushout.{1}.hom_ext
    · apply SSet.yonedaEquiv.injective
      have h1 : pushoutCornerLeftInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PushoutCornerShape.{1}).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqL))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hleft_val : ((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqL := by
          rw [← hsqL, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PushoutCornerShape.{1}).obj L.obj).δ (1 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2)
            (((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hleft_val] at h0
        exact h0
      rw [h1, hsrcL, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry',
        Equiv.apply_symm_apply]
      rfl
    · apply SSet.yonedaEquiv.injective
      have h1 : pushoutCornerRightInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PushoutCornerShape.{1}).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2) (SSet.yonedaEquiv sqR))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hright_val : ((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqR := by
          rw [← hsqR, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PushoutCornerShape.{1}).obj L.obj).δ (1 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2)
            (((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hright_val] at h0
        exact h0
      rw [h1, hsrcR, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry',
        Equiv.apply_symm_apply]
      rfl
  have htgt : ((ihom PushoutCornerShape.{1}).obj L.obj).δ (0 : Fin 2)
      (SSet.yonedaEquiv sqMap) = post.hom.app (op ⦋0⦌) u := by
    apply (SSet.unitHomEquiv _).symm.injective
    apply MonoidalClosed.uncurry'_injective
    apply pushoutCornerShape_isPushout.{1}.hom_ext
    · have h1 : pushoutCornerLeftInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PushoutCornerShape.{1}).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqL))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hleft_val : ((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqL := by
          rw [← hsqL, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PushoutCornerShape.{1}).obj L.obj).δ (0 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2)
            (((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hleft_val] at h0
        exact h0
      rw [h1, htgtL]
      have hL_u : pushoutCornerLeftInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm u) =
          SSet.yonedaEquiv.symm eL_A := by
        change pushoutCornerLeftInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (SSet.unitHomEquiv _ (MonoidalClosed.curry' (pushoutCornerDiagramOfEdges eL_A eR_A hcommonA)))) = _
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
        exact pushoutCornerShape_isPushout.{1}.inl_desc _ _ _
      change MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌)
              (SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm eL_A))))) =
        pushoutCornerLeftInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom PushoutCornerShape.{1}).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌) u))
      rw [uncurry'_ihom_map_zero, uncurry'_ihom_map_zero, ← Category.assoc, hL_u,
        Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
    · have h1 : pushoutCornerRightInclusion.{1} ≫
            MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
              (((ihom PushoutCornerShape.{1}).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqMap))) =
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2) (SSet.yonedaEquiv sqR))) := by
        rw [← uncurry'_pre_app_zero]
        congr 2
        have hnat := ConcreteCategory.congr_hom
          (((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).naturality
            (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv sqMap)
        have hright_val : ((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap) = SSet.yonedaEquiv sqR := by
          rw [← hsqR, SSet.yonedaEquiv_comp]
        have h0 := hnat
        change ((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).app (op ⦋0⦌)
            (((ihom PushoutCornerShape.{1}).obj L.obj).δ (0 : Fin 2)
              (SSet.yonedaEquiv sqMap)) =
          ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2)
            (((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
              (SSet.yonedaEquiv sqMap)) at h0
        rw [hright_val] at h0
        exact h0
      rw [h1, htgtR]
      have hR_u : pushoutCornerRightInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm u) =
          SSet.yonedaEquiv.symm eR_A := by
        change pushoutCornerRightInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (SSet.unitHomEquiv _ (MonoidalClosed.curry' (pushoutCornerDiagramOfEdges eL_A eR_A hcommonA)))) = _
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
        exact pushoutCornerShape_isPushout.{1}.inr_desc _ _ _
      change MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌)
              (SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm eR_A))))) =
        pushoutCornerRightInclusion.{1} ≫
          MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom PushoutCornerShape.{1}).map directDGCoherentNerveToLocalizedQCat).app (op ⦋0⦌) u))
      rw [uncurry'_ihom_map_zero, uncurry'_ihom_map_zero, ← Category.assoc, hR_u,
        Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  let sqEdge : SSet.Edge v (post.hom.app (op ⦋0⦌) u) :=
    SSet.Edge.mk (SSet.yonedaEquiv sqMap) hsrc htgt
  have hsqEq : EdgeIsEquivalence sqEdge := by
    refine ihom_edgeIsEquivalence_of_pointwise sqEdge (fun k ↦ ?_)
    have hk_cases : (∃ j : (Δ[1] : SSet.{1}) _⦋0⦌,
          k = pushoutCornerLeftInclusion.{1}.app (op ⦋0⦌) j) ∨
        (∃ j : (Δ[1] : SSet.{1}) _⦋0⦌,
          k = pushoutCornerRightInclusion.{1}.app (op ⦋0⦌) j) := by
      rcases hk0 : (k.obj 0).down with _ | _ | _
      · refine Or.inl ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0), ?_⟩
        exact CategoryTheory.ComposableArrows.ext₀ (ULift.ext hk0)
      · refine Or.inl ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1), ?_⟩
        exact CategoryTheory.ComposableArrows.ext₀ (ULift.ext hk0)
      · refine Or.inr ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1), ?_⟩
        exact CategoryTheory.ComposableArrows.ext₀ (ULift.ext hk0)
    rcases hk_cases with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine edgeIsEquivalence_of_edge_eq _
        ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j)) ?_ (hevalL j)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (fun f : (ihom PushoutCornerShape.{1}).obj L.obj ⟶ L.obj ↦ f.app (op ⦋1⦌))
          (pre_comp_internalHomEvaluationAtVertex (Q := L.obj) pushoutCornerLeftInclusion.{1} j))
        (SSet.yonedaEquiv sqMap)
      change ((internalHomEvaluationAtVertex PushoutCornerShape.{1} L.obj
            (pushoutCornerLeftInclusion.{1}.app (op ⦋0⦌) j)).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqMap) =
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqL)
      rw [← hcomp]
      change ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (((MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap)) = _
      rw [← hsqL, SSet.yonedaEquiv_comp]
    · refine edgeIsEquivalence_of_edge_eq _
        ((SSet.Edge.mk' (SSet.yonedaEquiv sqR)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j)) ?_ (hevalR j)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (fun f : (ihom PushoutCornerShape.{1}).obj L.obj ⟶ L.obj ↦ f.app (op ⦋1⦌))
          (pre_comp_internalHomEvaluationAtVertex (Q := L.obj) pushoutCornerRightInclusion.{1} j))
        (SSet.yonedaEquiv sqMap)
      change ((internalHomEvaluationAtVertex PushoutCornerShape.{1} L.obj
            (pushoutCornerRightInclusion.{1}.app (op ⦋0⦌) j)).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqMap) =
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (SSet.yonedaEquiv sqR)
      rw [← hcomp]
      change ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj j).app (op ⦋1⦌))
          (((MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app L.obj).app (op ⦋1⦌)
            (SSet.yonedaEquiv sqMap)) = _
      rw [← hsqR, SSet.yonedaEquiv_comp]
  have : IsIso (edgeHomotopyClass sqEdge) := hsqEq
  exact ⟨homotopyObject u, ⟨(asIso (edgeHomotopyClass sqEdge)).symm⟩⟩

/-- Pointwise direct-DG weak equivalence edge marking on the diagram quasicategory
`(ihom K).obj directDGHomotopyCoherentNerve`: an edge is marked iff its evaluation at every
vertex `k : K _⦋0⦌` is marked in `directDGCoherentNerveEdgeMarking`. -/
def pointwiseDirectDGEdgeMarking (K : SSet.{1}) :
    EdgeMarking ((ihom K).obj directDGHomotopyCoherentNerve) where
  marked e := ∀ k : K _⦋0⦌,
    directDGCoherentNerveEdgeMarking.marked
      ((internalHomEvaluationAtVertex K directDGHomotopyCoherentNerve k).app (op ⦋1⦌) e)
  id_marked v := fun k ↦ by
    have hdeg :
        ((internalHomEvaluationAtVertex K directDGHomotopyCoherentNerve k).app (op ⦋1⦌))
          (SSet.Edge.id v).edge =
        (SSet.Edge.id ((internalHomEvaluationAtVertex K directDGHomotopyCoherentNerve k).app
          (op ⦋0⦌) v)).edge := by
      have hmap := SSet.Edge.map_id v (internalHomEvaluationAtVertex K directDGHomotopyCoherentNerve k)
      exact congrArg SSet.Edge.edge hmap
    rw [hdeg]
    exact directDGCoherentNerveEdgeMarking.id_marked _

/-- Postcomposition `functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap` inverts all
pointwise marked edges in `pointwiseDirectDGEdgeMarking K` whenever `K` is a quasicategory. -/
theorem directDG_functorQCatPostcomp_invertsPointwiseMarkedEdges (K : SSet.{1}) [SSet.Quasicategory K] :
    InvertsMarkedEdges (pointwiseDirectDGEdgeMarking K)
      (functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap).hom := by
  intro e he
  refine ihom_edgeIsEquivalence_of_pointwise
    ((SSet.Edge.mk' e).map (functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap).hom)
    (fun k ↦ ?_)
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun f : (ihom K).obj directDGHomotopyCoherentNerve ⟶ directDGEquivalenceForcingQCat.obj ↦
        f.app (op ⦋1⦌))
      (internalHomEvaluationAtVertex_comp_map (K := K) directDGCoherentNerveToLocalizedQCat k)) e
  refine edgeIsEquivalence_of_edge_eq _
    ((SSet.Edge.mk' ((internalHomEvaluationAtVertex K directDGHomotopyCoherentNerve k).app
      (op ⦋1⦌) e)).map directDGCoherentNerveToLocalizedQCat) ?_
    (directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges _ (he k))
  exact hnat.symm

/-- Any diagram shape `K` for which `functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap`
satisfies the mapping localization property for `pointwiseDirectDGEdgeMarking K` is automatically
left-whiskering fully faithful. -/
theorem directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization (K : SSet.{1})
    (hLoc : MappingQuasicategoryLocalizationProperty (pointwiseDirectDGEdgeMarking K)
      (functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap) :=
  mappingLocalization_isWhiskerLeftFullyFaithful hLoc

end DiagramEssentialSurjectivityAndPointwiseLocalization

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
