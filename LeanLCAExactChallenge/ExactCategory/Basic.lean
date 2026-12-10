/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Quillen Exact Categories

This file formalizes the standard notion of an exact category in the sense of
Quillen (1973) and Bühler (*Exact Categories*, 2010, Definition 2.1).

## Axiom Formulation

An exact category is an additive category `C` (`[Category.{v} C] [Preadditive C]
[HasFiniteBiproducts C]`) equipped with a class `Conflation : ShortComplex C → Prop`
of short complexes `A ─i→ B ─p→ C` satisfying:

- **Iso-closure**: `Conflation` is closed under isomorphism of short complexes.
- **Split conflations**: Every split short complex (`S.Splitting`) is a conflation.
- **Kernel–cokernel pairs in `C`**: For every conflation `S`, `S.f` is a kernel of
  `S.g` and `S.g` is a cokernel of `S.f` in `C` itself.
- **(E1) / (E1ᵒᵖ)**: Composites of inflations (first maps of conflations) are
  inflations, and composites of deflations (second maps of conflations) are deflations.
- **(E2) / (E2ᵒᵖ)**: Pushouts of inflations along arbitrary morphisms exist in `C`
  and the induced map is an inflation forming a conflation; dually, pullbacks of
  deflations along arbitrary morphisms exist in `C` and the induced map is a deflation
  forming a conflation.

Quillen's condition **(E0)** (identities are inflations and deflations) is derived from
`split_conflation` (`inflation_id`, `deflation_id`).

## Sanity Checks

- `QuillenExactCategory.splitExactCategory`: The split exact structure on any
  additive category (`Conflation S := Nonempty S.Splitting`).
- `QuillenExactCategory.abelianExactCategory`: The canonical exact structure on any
  abelian category (`Conflation S := S.ShortExact`).
- `MetrizableLCA.instQuillenExactCategory` (in `LCA.ExactCategory`): Strict short
  exact sequences of metrizable locally compact abelian groups.
-/

set_option autoImplicit false

universe v u

namespace LeanLCAExactChallenge

open CategoryTheory
open CategoryTheory.Limits
open scoped ZeroObject

/-- A Quillen exact category (Quillen 1973; Bühler 2010, Def. 2.1): an additive
category equipped with a class of conflations (kernel–cokernel pairs in `C`)
closed under isomorphism, containing all split short complexes, with inflations
and deflations closed under composition and arbitrary pushouts/pullbacks
(which are required to exist in `C`). -/
class QuillenExactCategory (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] where
  /-- The distinguished kernel–cokernel pairs (conflations), represented as short complexes. -/
  Conflation : ShortComplex C → Prop
  /-- Conflations are invariant under isomorphism of short complexes. -/
  conflation_iso {S T : ShortComplex C} (e : S ≅ T) :
    Conflation S → Conflation T
  /-- Every split short complex is a conflation. -/
  split_conflation (S : ShortComplex C) : S.Splitting → Conflation S
  /-- In every conflation, the first map is a kernel of the second map in `C`. -/
  isKernel_of_conflation {S : ShortComplex C} (hS : Conflation S) :
    Nonempty (IsLimit (KernelFork.ofι S.f S.zero))
  /-- In every conflation, the second map is a cokernel of the first map in `C`. -/
  isCokernel_of_conflation {S : ShortComplex C} (hS : Conflation S) :
    Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))
  /-- (E2 existence) Pushouts of inflations along arbitrary morphisms exist in `C`. -/
  hasPushout_of_inflation {S : ShortComplex C} (hS : Conflation S) {Y : C}
    (a : S.X₁ ⟶ Y) : HasPushout S.f a
  /-- (E2 stability) Pushouts of inflations remain inflations forming a conflation. -/
  pushout_inflation {S : ShortComplex C} (hS : Conflation S) {Y : C}
    (a : S.X₁ ⟶ Y) [HasPushout S.f a] :
    ∃ (Z : C) (g : pushout S.f a ⟶ Z) (zero : pushout.inr S.f a ≫ g = 0),
      Conflation (ShortComplex.mk (pushout.inr S.f a) g zero)
  /-- (E2ᵒᵖ existence) Pullbacks of deflations along arbitrary morphisms exist in `C`. -/
  hasPullback_of_deflation {S : ShortComplex C} (hS : Conflation S) {Y : C}
    (a : Y ⟶ S.X₃) : HasPullback a S.g
  /-- (E2ᵒᵖ stability) Pullbacks of deflations remain deflations forming a conflation. -/
  pullback_deflation {S : ShortComplex C} (hS : Conflation S) {Y : C}
    (a : Y ⟶ S.X₃) [HasPullback a S.g] :
    ∃ (X : C) (f : X ⟶ pullback a S.g) (zero : f ≫ pullback.fst a S.g = 0),
      Conflation (ShortComplex.mk f (pullback.fst a S.g) zero)
  /-- (E1) Composites of inflations remain inflations. -/
  comp_inflation {X Y Z : C} {i : X ⟶ Y} {j : Y ⟶ Z} :
    (∃ (Zi : C) (gi : Y ⟶ Zi) (zeroi : i ≫ gi = 0),
      Conflation (ShortComplex.mk i gi zeroi)) →
    (∃ (Zj : C) (gj : Z ⟶ Zj) (zeroj : j ≫ gj = 0),
      Conflation (ShortComplex.mk j gj zeroj)) →
    ∃ (Zij : C) (gij : Z ⟶ Zij) (zeroij : (i ≫ j) ≫ gij = 0),
      Conflation (ShortComplex.mk (i ≫ j) gij zeroij)
  /-- (E1ᵒᵖ) Composites of deflations remain deflations. -/
  comp_deflation {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z} :
    (∃ (Wp : C) (fp : Wp ⟶ X) (zerop : fp ≫ p = 0),
      Conflation (ShortComplex.mk fp p zerop)) →
    (∃ (Wq : C) (fq : Wq ⟶ Y) (zeroq : fq ≫ q = 0),
      Conflation (ShortComplex.mk fq q zeroq)) →
    ∃ (Wpq : C) (fpq : Wpq ⟶ X) (zeropq : fpq ≫ (p ≫ q) = 0),
      Conflation (ShortComplex.mk fpq (p ≫ q) zeropq)

namespace QuillenExactCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [QuillenExactCategory C]

/-- Transport a conflation across an isomorphism of short complexes. -/
theorem conflation_iso_transport {S T : ShortComplex C} (e : S ≅ T)
    (hS : QuillenExactCategory.Conflation S) :
    QuillenExactCategory.Conflation T :=
  QuillenExactCategory.conflation_iso e hS

/-- Conflations are invariant under isomorphism in both directions. -/
theorem conflation_iff_of_iso {S T : ShortComplex C} (e : S ≅ T) :
    QuillenExactCategory.Conflation S ↔ QuillenExactCategory.Conflation T :=
  ⟨conflation_iso_transport e, conflation_iso_transport e.symm⟩

/-- An inflation is the first map of a conflation. -/
def inflation {X Y : C} (i : X ⟶ Y) : Prop :=
  ∃ (Z : C) (g : Y ⟶ Z) (zero : i ≫ g = 0),
    QuillenExactCategory.Conflation (ShortComplex.mk i g zero)

/-- A deflation is the second map of a conflation. -/
def deflation {X Y : C} (p : X ⟶ Y) : Prop :=
  ∃ (W : C) (f : W ⟶ X) (zero : f ≫ p = 0),
    QuillenExactCategory.Conflation (ShortComplex.mk f p zero)

/-- The first map of a conflation is an inflation. -/
theorem inflation_of_conflation {S : ShortComplex C}
    (hS : QuillenExactCategory.Conflation S) : inflation S.f :=
  ⟨S.X₃, S.g, S.zero, hS⟩

/-- The second map of a conflation is a deflation. -/
theorem deflation_of_conflation {S : ShortComplex C}
    (hS : QuillenExactCategory.Conflation S) : deflation S.g :=
  ⟨S.X₁, S.f, S.zero, hS⟩

/-- Split short complexes are conflations. -/
theorem conflation_of_splitting (S : ShortComplex C) (hS : S.Splitting) :
    QuillenExactCategory.Conflation S :=
  QuillenExactCategory.split_conflation S hS

/-- The first map of a split short complex is an inflation. -/
theorem inflation_of_splitting (S : ShortComplex C) (hS : S.Splitting) :
    inflation S.f :=
  inflation_of_conflation (conflation_of_splitting S hS)

/-- The second map of a split short complex is a deflation. -/
theorem deflation_of_splitting (S : ShortComplex C) (hS : S.Splitting) :
    deflation S.g :=
  deflation_of_conflation (conflation_of_splitting S hS)

/-- The canonical split short complex `A ⟶ A ⊞ B ⟶ B` is a conflation. -/
theorem conflation_biproduct (A B : C) :
    haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
    QuillenExactCategory.Conflation
      (ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B)
        biprod.inl_snd) := by
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  refine conflation_of_splitting _ ?_
  exact
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }

/-- Quillen's (E0): every identity morphism is an inflation (derived from split conflations). -/
theorem inflation_id (X : C) : inflation (𝟙 X) := by
  let S : ShortComplex C := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)
  refine ⟨0, 0, by simp, conflation_of_splitting S ?_⟩
  exact
    { r := 𝟙 X
      s := 0
      f_r := by simp [S]
      s_g := by simp [S]
      id := by simp [S] }

/-- Quillen's (E0ᵒᵖ): every identity morphism is a deflation (derived from split conflations). -/
theorem deflation_id (X : C) : deflation (𝟙 X) := by
  let S : ShortComplex C := ShortComplex.mk (0 : 0 ⟶ X) (𝟙 X) (by simp)
  refine ⟨0, 0, by simp, conflation_of_splitting S ?_⟩
  exact
    { r := 0
      s := 𝟙 X
      f_r := by simp [S]
      s_g := by simp [S]
      id := by simp [S] }

/-- Every isomorphism is an inflation. -/
theorem inflation_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : inflation f := by
  rcases inflation_id X with ⟨Z, g, zero, hS⟩
  have hg : g = 0 := by simpa using zero
  refine ⟨Z, inv f ≫ g, by simp [hg], ?_⟩
  refine conflation_iso_transport ?_ hS
  exact ShortComplex.isoMk (Iso.refl X) (asIso f) (Iso.refl Z) (by simp) (by simp)

/-- Every isomorphism is a deflation. -/
theorem deflation_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : deflation f := by
  rcases deflation_id Y with ⟨W, k, zero, hS⟩
  refine ⟨W, k ≫ inv f, by simp [zero], ?_⟩
  refine conflation_iso_transport ?_ hS
  exact ShortComplex.isoMk (Iso.refl W) (asIso f).symm (Iso.refl Y) (by simp) (by simp)

/-- The first map of a conflation is a monomorphism in `C`. -/
theorem mono_of_conflation {S : ShortComplex C}
    (hS : QuillenExactCategory.Conflation S) : Mono S.f := by
  obtain ⟨hlim⟩ := QuillenExactCategory.isKernel_of_conflation hS
  exact mono_of_isLimit_fork hlim

/-- The second map of a conflation is an epimorphism in `C`. -/
theorem epi_of_conflation {S : ShortComplex C}
    (hS : QuillenExactCategory.Conflation S) : Epi S.g := by
  obtain ⟨hcolim⟩ := QuillenExactCategory.isCokernel_of_conflation hS
  exact epi_of_isColimit_cofork hcolim

/-- Every inflation is a monomorphism in `C`. -/
theorem mono_of_inflation {X Y : C} {i : X ⟶ Y} (hi : inflation i) : Mono i := by
  rcases hi with ⟨Z, g, zero, hS⟩
  exact mono_of_conflation (S := ShortComplex.mk i g zero) hS

/-- Every deflation is an epimorphism in `C`. -/
theorem epi_of_deflation {X Y : C} {p : X ⟶ Y} (hp : deflation p) : Epi p := by
  rcases hp with ⟨W, f, zero, hS⟩
  exact epi_of_conflation (S := ShortComplex.mk f p zero) hS

/-- Every deflation has a kernel in `C`. -/
theorem hasKernel_of_deflation {X Y : C} {p : X ⟶ Y} (hp : deflation p) :
    HasKernel p := by
  rcases hp with ⟨W, f, zero, hS⟩
  obtain ⟨hlim⟩ := QuillenExactCategory.isKernel_of_conflation
    (S := ShortComplex.mk f p zero) hS
  exact HasLimit.mk ⟨KernelFork.ofι f zero, hlim⟩

/-- Every inflation has a cokernel in `C`. -/
theorem hasCokernel_of_inflation {X Y : C} {i : X ⟶ Y} (hi : inflation i) :
    HasCokernel i := by
  rcases hi with ⟨Z, g, zero, hS⟩
  obtain ⟨hcolim⟩ := QuillenExactCategory.isCokernel_of_conflation
    (S := ShortComplex.mk i g zero) hS
  exact HasColimit.mk ⟨CokernelCofork.ofπ g zero, hcolim⟩

/-- Composites preserve the first-class inflation predicate. -/
theorem inflation_comp {X Y Z : C} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : inflation i) (hj : inflation j) : inflation (i ≫ j) :=
  QuillenExactCategory.comp_inflation hi hj

/-- Composites preserve the first-class deflation predicate. -/
theorem deflation_comp {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : deflation p) (hq : deflation q) : deflation (p ≫ q) :=
  QuillenExactCategory.comp_deflation hp hq

/-- Pushouts of inflations along arbitrary morphisms exist in `C`. -/
theorem hasPushout_of_inflation' {X Y : C} {i : X ⟶ Y}
    (hi : inflation i) {Y' : C} (a : X ⟶ Y') : HasPushout i a := by
  rcases hi with ⟨Z, g, zero, hS⟩
  exact QuillenExactCategory.hasPushout_of_inflation
    (S := ShortComplex.mk i g zero) hS a

/-- Pullbacks of deflations along arbitrary morphisms exist in `C`. -/
theorem hasPullback_of_deflation' {X Y : C} {p : X ⟶ Y}
    (hp : deflation p) {Y' : C} (a : Y' ⟶ Y) : HasPullback a p := by
  rcases hp with ⟨W, f, zero, hS⟩
  exact QuillenExactCategory.hasPullback_of_deflation
    (S := ShortComplex.mk f p zero) hS a

/-- Pushouts preserve the first-class inflation predicate. -/
theorem pushout_inflation_of_inflation {X Y : C} {i : X ⟶ Y}
    (hi : inflation i) {Y' : C} (a : X ⟶ Y') [HasPushout i a] :
    inflation (pushout.inr i a) := by
  rcases hi with ⟨Z, g, zero, hS⟩
  simpa [inflation] using
    (QuillenExactCategory.pushout_inflation
      (S := ShortComplex.mk i g zero) hS (Y := Y') a)

/-- Pullbacks preserve the first-class deflation predicate. -/
theorem pullback_deflation_of_deflation {X Y : C} {p : X ⟶ Y}
    (hp : deflation p) {Y' : C} (a : Y' ⟶ Y) [HasPullback a p] :
    deflation (pullback.fst a p) := by
  rcases hp with ⟨W, f, zero, hS⟩
  simpa [deflation] using
    (QuillenExactCategory.pullback_deflation
      (S := ShortComplex.mk f p zero) hS (Y := Y') a)

/-- Unconditional pushout stability for an arbitrary pushout square (`IsPushout`):
if the left arrow is an inflation, then the induced right arrow is an inflation. -/
theorem isPushout_inflation {X Y Y' P : C} {i : X ⟶ Y} {a : X ⟶ Y'}
    {f : Y ⟶ P} {i' : Y' ⟶ P} (hP : IsPushout i a f i') (hi : inflation i) :
    inflation i' := by
  have : HasPushout i a := hasPushout_of_inflation' hi a
  rcases pushout_inflation_of_inflation hi a with ⟨Z, g, zero, hS⟩
  let e : pushout i a ≅ P := hP.isoPushout.symm
  have hi' : pushout.inr i a ≫ e.hom = i' := by
    simp [e]
  refine ⟨Z, e.inv ≫ g, ?_, ?_⟩
  · rw [← hi', Category.assoc, Iso.hom_inv_id_assoc, zero]
  · refine conflation_iso_transport ?_ hS
    exact ShortComplex.isoMk (Iso.refl Y') e (Iso.refl Z) (by simpa using hi'.symm) (by simp)

/-- Unconditional pullback stability for an arbitrary pullback square (`IsPullback`):
if the right arrow is a deflation, then the induced left arrow is a deflation. -/
theorem isPullback_deflation {P Y' X Y : C} {p' : P ⟶ Y'} {g : P ⟶ X}
    {a : Y' ⟶ Y} {p : X ⟶ Y} (hP : IsPullback p' g a p) (hp : deflation p) :
    deflation p' := by
  have : HasPullback a p := hasPullback_of_deflation' hp a
  rcases pullback_deflation_of_deflation hp a with ⟨W, f, zero, hS⟩
  let e : P ≅ pullback a p := hP.isoPullback
  have hp' : e.hom ≫ pullback.fst a p = p' := by
    simp [e]
  refine ⟨W, f ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hp', Iso.inv_hom_id_assoc, zero]
  · refine conflation_iso_transport ?_ hS
    exact ShortComplex.isoMk (Iso.refl W) e.symm (Iso.refl Y') (by simp)
      (by simp [← hp'])

section SanityChecks

/-- Sanity check 1: The split exact structure on any additive category, where
conflations are split short complexes (`Nonempty S.Splitting`). -/
@[instance_reducible]
noncomputable def splitExactCategory (D : Type u) [Category.{v} D]
    [Preadditive D] [HasFiniteBiproducts D] : QuillenExactCategory D where
  Conflation S := Nonempty S.Splitting
  conflation_iso {S T} e hS := by
    rcases hS with ⟨sp⟩
    exact ⟨sp.ofIso e⟩
  split_conflation _ sp := ⟨sp⟩
  isKernel_of_conflation {S} hS := by
    rcases hS with ⟨sp⟩
    refine ⟨KernelFork.IsLimit.ofι S.f S.zero (fun k _ => k ≫ sp.r) ?_ ?_⟩
    · intro W k hk
      calc
        (k ≫ sp.r) ≫ S.f = k ≫ (sp.r ≫ S.f + S.g ≫ sp.s) := by
          rw [Preadditive.comp_add, Category.assoc, ← Category.assoc k S.g, hk,
            zero_comp, add_zero]
        _ = k := by rw [sp.id, Category.comp_id]
    · intro W k hk m hm
      rw [← hm, Category.assoc, sp.f_r, Category.comp_id]
  isCokernel_of_conflation {S} hS := by
    rcases hS with ⟨sp⟩
    refine ⟨CokernelCofork.IsColimit.ofπ S.g S.zero (fun k _ => sp.s ≫ k) ?_ ?_⟩
    · intro W k hk
      calc
        S.g ≫ (sp.s ≫ k) = (sp.r ≫ S.f + S.g ≫ sp.s) ≫ k := by
          rw [Preadditive.add_comp, Category.assoc, hk, comp_zero, zero_add,
            Category.assoc]
        _ = k := by rw [sp.id, Category.id_comp]
    · intro W k hk m hm
      rw [← hm, ← Category.assoc, sp.s_g, Category.id_comp]
  hasPushout_of_inflation {S} hS {Y} a := by
    have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
    rcases hS with ⟨sp⟩
    let inl : S.X₂ ⟶ Y ⊞ S.X₃ := sp.r ≫ a ≫ biprod.inl + S.g ≫ biprod.inr
    let inr : Y ⟶ Y ⊞ S.X₃ := biprod.inl
    have w : S.f ≫ inl = a ≫ inr := by
      dsimp [inl, inr]
      rw [Preadditive.comp_add, ← Category.assoc, sp.f_r, Category.id_comp,
        ← Category.assoc, S.zero, zero_comp, add_zero]
    let c : PushoutCocone S.f a := PushoutCocone.mk inl inr w
    refine HasColimit.mk ⟨c, PushoutCocone.IsColimit.mk w
      (fun s => biprod.desc s.inr (sp.s ≫ s.inl)) ?_ ?_ ?_⟩
    · intro s
      dsimp [inl]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.inl_desc,
        Category.assoc, biprod.inr_desc, ← s.condition, ← Category.assoc,
        ← Category.assoc, ← Preadditive.add_comp, sp.id, Category.id_comp]
    · intro s
      dsimp [inr]
      exact biprod.inl_desc _ _
    · intro s m h1 h2
      apply biprod.hom_ext'
      · simpa [inr] using h2
      · have h1' := congrArg (fun k => sp.s ≫ k) h1
        dsimp [inl] at h1'
        rw [← Category.assoc, Preadditive.comp_add, ← Category.assoc, sp.s_r,
          zero_comp, zero_add, ← Category.assoc, sp.s_g, Category.id_comp] at h1'
        simpa using h1'
  pushout_inflation {S} hS {Y} a _ := by
    have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
    rcases hS with ⟨sp⟩
    let inl : S.X₂ ⟶ Y ⊞ S.X₃ := sp.r ≫ a ≫ biprod.inl + S.g ≫ biprod.inr
    let inr : Y ⟶ Y ⊞ S.X₃ := biprod.inl
    have w : S.f ≫ inl = a ≫ inr := by
      dsimp [inl, inr]
      rw [Preadditive.comp_add, ← Category.assoc, sp.f_r, Category.id_comp,
        ← Category.assoc, S.zero, zero_comp, add_zero]
    let hc : IsColimit (PushoutCocone.mk inl inr w) :=
      PushoutCocone.IsColimit.mk w
        (fun s => biprod.desc s.inr (sp.s ≫ s.inl))
        (fun s => by
          dsimp [inl]
          rw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.inl_desc,
            Category.assoc, biprod.inr_desc, ← s.condition, ← Category.assoc,
            ← Category.assoc, ← Preadditive.add_comp, sp.id, Category.id_comp])
        (fun s => biprod.inl_desc _ _)
        (fun s m h1 h2 => by
          apply biprod.hom_ext'
          · simpa [inr] using h2
          · have h1' := congrArg (fun k => sp.s ≫ k) h1
            dsimp [inl] at h1'
            rw [← Category.assoc, Preadditive.comp_add, ← Category.assoc, sp.s_r,
              zero_comp, zero_add, ← Category.assoc, sp.s_g, Category.id_comp] at h1'
            simpa using h1')
    let e : Y ⊞ S.X₃ ≅ pushout S.f a :=
      IsColimit.coconePointUniqueUpToIso hc (colimit.isColimit _)
    have he : biprod.inl ≫ e.hom = pushout.inr S.f a := by
      simpa [e, inr] using
        IsColimit.comp_coconePointUniqueUpToIso_hom hc (colimit.isColimit _)
          WalkingSpan.right
    refine ⟨S.X₃, e.inv ≫ biprod.snd, ?_, ?_⟩
    · rw [← he, Category.assoc, Iso.hom_inv_id_assoc, biprod.inl_snd]
    · refine ⟨{
        r := e.inv ≫ biprod.fst
        s := biprod.inr ≫ e.hom
        f_r := by simp [← he]
        s_g := by simp
        id := by
          dsimp only
          calc
            (e.inv ≫ biprod.fst) ≫ pushout.inr S.f a +
                (e.inv ≫ biprod.snd) ≫ (biprod.inr ≫ e.hom)
                = e.inv ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.hom) := by
                  rw [← he]; simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
            _ = 𝟙 (pushout S.f a) := by rw [biprod.total, Category.id_comp, Iso.inv_hom_id] }⟩
  hasPullback_of_deflation {S} hS {Y} a := by
    have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
    rcases hS with ⟨sp⟩
    let fst : S.X₁ ⊞ Y ⟶ Y := biprod.snd
    let snd : S.X₁ ⊞ Y ⟶ S.X₂ := biprod.fst ≫ S.f + biprod.snd ≫ a ≫ sp.s
    have w : fst ≫ a = snd ≫ S.g := by
      dsimp [fst, snd]
      rw [Preadditive.add_comp, Category.assoc, S.zero, comp_zero, zero_add,
        Category.assoc, Category.assoc, sp.s_g, Category.comp_id]
    let c : PullbackCone a S.g := PullbackCone.mk fst snd w
    refine HasLimit.mk ⟨c, PullbackCone.IsLimit.mk w
      (fun s => biprod.lift (s.snd ≫ sp.r) s.fst) ?_ ?_ ?_⟩
    · intro s
      dsimp [fst]
      exact biprod.lift_snd _ _
    · intro s
      dsimp [snd]
      rw [Preadditive.comp_add, ← Category.assoc, biprod.lift_fst,
        ← Category.assoc, biprod.lift_snd, Category.assoc, ← Category.assoc s.fst,
        s.condition, Category.assoc, ← Preadditive.comp_add, sp.id, Category.comp_id]
    · intro s m h1 h2
      apply biprod.hom_ext
      · have h2' := congrArg (fun k => k ≫ sp.r) h2
        dsimp [snd] at h2'
        rw [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.assoc,
          sp.f_r, Category.comp_id, Category.assoc, Category.assoc, Category.assoc,
          sp.s_r, comp_zero, comp_zero, comp_zero, add_zero] at h2'
        simpa using h2'
      · simpa [fst] using h1
  pullback_deflation {S} hS {Y} a _ := by
    have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
    rcases hS with ⟨sp⟩
    let fst : S.X₁ ⊞ Y ⟶ Y := biprod.snd
    let snd : S.X₁ ⊞ Y ⟶ S.X₂ := biprod.fst ≫ S.f + biprod.snd ≫ a ≫ sp.s
    have w : fst ≫ a = snd ≫ S.g := by
      dsimp [fst, snd]
      rw [Preadditive.add_comp, Category.assoc, S.zero, comp_zero, zero_add,
        Category.assoc, Category.assoc, sp.s_g, Category.comp_id]
    let hc : IsLimit (PullbackCone.mk fst snd w) :=
      PullbackCone.IsLimit.mk w
        (fun s => biprod.lift (s.snd ≫ sp.r) s.fst)
        (fun s => biprod.lift_snd _ _)
        (fun s => by
          dsimp [snd]
          rw [Preadditive.comp_add, ← Category.assoc, biprod.lift_fst,
            ← Category.assoc, biprod.lift_snd, Category.assoc, ← Category.assoc s.fst,
            s.condition, Category.assoc, ← Preadditive.comp_add, sp.id, Category.comp_id])
        (fun s m h1 h2 => by
          apply biprod.hom_ext
          · have h2' := congrArg (fun k => k ≫ sp.r) h2
            dsimp [snd] at h2'
            rw [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.assoc,
              sp.f_r, Category.comp_id, Category.assoc, Category.assoc, Category.assoc,
              sp.s_r, comp_zero, comp_zero, comp_zero, add_zero] at h2'
            simpa using h2'
          · simpa [fst] using h1)
    let e : pullback a S.g ≅ S.X₁ ⊞ Y :=
      IsLimit.conePointUniqueUpToIso (limit.isLimit _) hc
    have he : e.hom ≫ biprod.snd = pullback.fst a S.g := by
      simpa [e, fst] using
        IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) hc
          WalkingCospan.left
    refine ⟨S.X₁, biprod.inl ≫ e.inv, ?_, ?_⟩
    · rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, biprod.inl_snd]
    · refine ⟨{
        r := e.hom ≫ biprod.fst
        s := biprod.inr ≫ e.inv
        f_r := by simp
        s_g := by simp [← he]
        id := by
          dsimp only
          calc
            (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
                pullback.fst a S.g ≫ (biprod.inr ≫ e.inv)
                = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
                  rw [← he]; simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
            _ = 𝟙 (pullback a S.g) := by rw [biprod.total, Category.id_comp, Iso.hom_inv_id] }⟩
  comp_inflation {X Y Z} {i j} hi hj := by
    have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
    rcases hi with ⟨Zi, gi, zeroi, ⟨spi⟩⟩
    rcases hj with ⟨Zj, gj, zeroj, ⟨spj⟩⟩
    let g : Z ⟶ Zi ⊞ Zj := spj.r ≫ gi ≫ biprod.inl + gj ≫ biprod.inr
    have zero : (i ≫ j) ≫ g = 0 := by
      dsimp [g]
      rw [Category.assoc, Preadditive.comp_add, ← Category.assoc j, spj.f_r,
        Category.id_comp, Preadditive.comp_add, ← Category.assoc i, zeroi, zero_comp,
        zero_add, ← Category.assoc j, zeroj, zero_comp, comp_zero]
    refine ⟨Zi ⊞ Zj, g, zero, ⟨{
      r := spj.r ≫ spi.r
      s := biprod.desc (spi.s ≫ j) spj.s
      f_r := by
        dsimp only
        rw [Category.assoc, ← Category.assoc j, spj.f_r, Category.id_comp, spi.f_r]
      s_g := by
        dsimp only
        apply biprod.hom_ext'
        · dsimp [g]
          rw [Category.comp_id, ← Category.assoc, biprod.inl_desc, Category.assoc,
            Preadditive.comp_add, ← Category.assoc j, spj.f_r, Category.id_comp,
            Preadditive.comp_add, ← Category.assoc spi.s, spi.s_g, Category.id_comp,
            ← Category.assoc j, zeroj, zero_comp, comp_zero, add_zero]
        · dsimp [g]
          rw [Category.comp_id, ← Category.assoc, biprod.inr_desc,
            Preadditive.comp_add, ← Category.assoc spj.s, spj.s_r, zero_comp,
            zero_add, ← Category.assoc spj.s, spj.s_g, Category.id_comp]
      id := by
        dsimp only [g]
        calc
          (spj.r ≫ spi.r) ≫ (i ≫ j) +
              (spj.r ≫ gi ≫ biprod.inl + gj ≫ biprod.inr) ≫ biprod.desc (spi.s ≫ j) spj.s
              = spj.r ≫ (spi.r ≫ i + gi ≫ spi.s) ≫ j + gj ≫ spj.s := by
                  simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, add_assoc]
          _ = spj.r ≫ j + gj ≫ spj.s := by rw [spi.id, Category.id_comp]
          _ = 𝟙 Z := spj.id }⟩⟩
  comp_deflation {X Y Z} {p q} hp hq := by
    have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
    rcases hp with ⟨Wp, fp, zerop, ⟨spp⟩⟩
    rcases hq with ⟨Wq, fq, zeroq, ⟨spq⟩⟩
    let f : Wp ⊞ Wq ⟶ X := biprod.desc fp (fq ≫ spp.s)
    have zero : f ≫ (p ≫ q) = 0 := by
      apply biprod.hom_ext'
      · dsimp [f]
        rw [comp_zero, ← Category.assoc, ← Category.assoc, biprod.inl_desc,
          zerop, zero_comp]
      · dsimp [f]
        rw [comp_zero, ← Category.assoc, ← Category.assoc, biprod.inr_desc,
          Category.assoc, Category.assoc, ← Category.assoc spp.s, spp.s_g,
          Category.id_comp, zeroq]
    refine ⟨Wp ⊞ Wq, f, zero, ⟨{
      r := spp.r ≫ biprod.inl + p ≫ spq.r ≫ biprod.inr
      s := spq.s ≫ spp.s
      f_r := by
        dsimp only
        apply biprod.hom_ext'
        · dsimp [f]
          rw [Category.comp_id, ← Category.assoc, biprod.inl_desc,
            Preadditive.comp_add, ← Category.assoc fp, spp.f_r, Category.id_comp,
            ← Category.assoc fp, zerop, zero_comp, add_zero]
        · dsimp [f]
          rw [Category.comp_id, ← Category.assoc, biprod.inr_desc,
            Preadditive.comp_add, Category.assoc, ← Category.assoc spp.s, spp.s_r,
            zero_comp, comp_zero, zero_add, Category.assoc, ← Category.assoc spp.s,
            spp.s_g, Category.id_comp, ← Category.assoc, spq.f_r, Category.id_comp]
      s_g := by
        dsimp only
        rw [Category.assoc, ← Category.assoc spp.s, spp.s_g, Category.id_comp, spq.s_g]
      id := by
        dsimp only [f]
        calc
          (spp.r ≫ biprod.inl + p ≫ spq.r ≫ biprod.inr) ≫ biprod.desc fp (fq ≫ spp.s) +
              (p ≫ q) ≫ (spq.s ≫ spp.s)
              = spp.r ≫ fp + p ≫ (spq.r ≫ fq + q ≫ spq.s) ≫ spp.s := by
                  simp [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, add_assoc]
          _ = spp.r ≫ fp + p ≫ spp.s := by rw [spq.id, Category.id_comp]
          _ = 𝟙 X := spp.id }⟩⟩

/-- Sanity check 2: Every abelian category is a Quillen exact category with
conflations given by all short exact sequences (`ShortComplex.ShortExact`). -/
@[instance_reducible]
noncomputable def abelianExactCategory (D : Type u) [Category.{v} D] [Abelian D] :
    letI : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
    QuillenExactCategory D := by
  letI : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  exact
    { Conflation := fun S => S.ShortExact
      conflation_iso := fun e hS => ShortComplex.shortExact_of_iso e hS
      split_conflation := fun _ sp => sp.shortExact
      isKernel_of_conflation := fun hS => ⟨hS.fIsKernel⟩
      isCokernel_of_conflation := fun hS => ⟨hS.gIsCokernel⟩
      hasPushout_of_inflation := fun _ _ => inferInstance
      pushout_inflation := fun {S} hS {Y} a _ => by
        have : Mono S.f := hS.mono_f
        have : Mono (pushout.inr S.f a) := Abelian.mono_pushout_of_mono_f S.f a
        refine ⟨cokernel (pushout.inr S.f a), cokernel.π (pushout.inr S.f a),
          cokernel.condition (pushout.inr S.f a), ?_⟩
        exact ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
          inferInstance inferInstance
      hasPullback_of_deflation := fun _ _ => inferInstance
      pullback_deflation := fun {S} hS {Y} a _ => by
        have : Epi S.g := hS.epi_g
        have : Epi (pullback.fst a S.g) := Abelian.epi_pullback_of_epi_g a S.g
        refine ⟨kernel (pullback.fst a S.g), kernel.ι (pullback.fst a S.g),
          kernel.condition (pullback.fst a S.g), ?_⟩
        exact ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
          inferInstance inferInstance
      comp_inflation := fun {X Y Z} {i j} hi hj => by
        rcases hi with ⟨Zi, gi, zeroi, hSi⟩
        rcases hj with ⟨Zj, gj, zeroj, hSj⟩
        have : Mono i := hSi.mono_f
        have : Mono j := hSj.mono_f
        have : Mono (i ≫ j) := mono_comp i j
        refine ⟨cokernel (i ≫ j), cokernel.π (i ≫ j), cokernel.condition (i ≫ j), ?_⟩
        exact ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
          inferInstance inferInstance
      comp_deflation := fun {X Y Z} {p q} hp hq => by
        rcases hp with ⟨Wp, fp, zerop, hSp⟩
        rcases hq with ⟨Wq, fq, zeroq, hSq⟩
        have : Epi p := hSp.epi_g
        have : Epi q := hSq.epi_g
        have : Epi (p ≫ q) := epi_comp p q
        refine ⟨kernel (p ≫ q), kernel.ι (p ≫ q), kernel.condition (p ≫ q), ?_⟩
        exact ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
          inferInstance inferInstance }

end SanityChecks

end QuillenExactCategory

end LeanLCAExactChallenge
