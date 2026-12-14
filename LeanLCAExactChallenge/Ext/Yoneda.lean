/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.DepRewrite
import LeanLCAExactChallenge.LCA.ExactCategory

/-!
Yoneda extension groups for the local Quillen exact-category interface.

Positive-degree generators are finite chains of conflations. Degree zero is the
hom group, so the usual `Ext⁰(X,Y) ≃ Hom(X,Y)` comparison is definitional.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v u

namespace LeanLCAExactChallenge

open CategoryTheory
open CategoryTheory.Limits
open Topology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [QuillenExactCategory C]

/-- A one-fold extension of `X` by `Y`, represented by a conflation
`0 ⟶ Y ⟶ middle ⟶ X ⟶ 0`. -/
structure ShortExactExtension (X Y : C) where
  middle : C
  i : Y ⟶ middle
  p : middle ⟶ X
  zero : i ≫ p = 0
  conflation : QuillenExactCategory.Conflation (ShortComplex.mk i p zero)

namespace ShortExactExtension

/-- The short complex underlying a one-fold extension. -/
def shortComplex {X Y : C} (e : ShortExactExtension X Y) : ShortComplex C :=
  ShortComplex.mk e.i e.p e.zero

@[simp]
lemma conflation_shortComplex {X Y : C} (e : ShortExactExtension X Y) :
    QuillenExactCategory.Conflation e.shortComplex :=
  e.conflation

/-- The kernel map in a one-fold Yoneda extension is an inflation in the ambient exact category. -/
theorem inflation_i {X Y : C} (e : ShortExactExtension X Y) :
    QuillenExactCategory.inflation e.i :=
  QuillenExactCategory.inflation_of_conflation e.conflation

/-- The quotient map in a one-fold Yoneda extension is a deflation in the ambient exact category. -/
theorem deflation_p {X Y : C} (e : ShortExactExtension X Y) :
    QuillenExactCategory.deflation e.p :=
  QuillenExactCategory.deflation_of_conflation e.conflation

/-- An isomorphism of one-fold extensions with fixed endpoints. -/
structure Iso {X Y : C} (e e' : ShortExactExtension X Y) where
  middleIso : e.middle ≅ e'.middle
  i_hom : e.i ≫ middleIso.hom = e'.i
  hom_p : middleIso.hom ≫ e'.p = e.p

namespace Iso

/-- Reflexivity for isomorphism of one-fold extensions. -/
def refl {X Y : C} (e : ShortExactExtension X Y) : Iso e e where
  middleIso := CategoryTheory.Iso.refl e.middle
  i_hom := by simp
  hom_p := by simp

/-- Symmetry for isomorphism of one-fold extensions. -/
def symm {X Y : C} {e e' : ShortExactExtension X Y} (h : Iso e e') : Iso e' e where
  middleIso := h.middleIso.symm
  i_hom := by
    rw [← h.i_hom]
    simp [Category.assoc]
  hom_p := by
    rw [← h.hom_p]
    simp

/-- Transitivity for isomorphism of one-fold extensions. -/
def trans {X Y : C} {e₁ e₂ e₃ : ShortExactExtension X Y}
    (h₁₂ : Iso e₁ e₂) (h₂₃ : Iso e₂ e₃) : Iso e₁ e₃ where
  middleIso := h₁₂.middleIso.trans h₂₃.middleIso
  i_hom := by
    change e₁.i ≫ h₁₂.middleIso.hom ≫ h₂₃.middleIso.hom = e₃.i
    rw [← Category.assoc, h₁₂.i_hom, h₂₃.i_hom]
  hom_p := by
    simp [CategoryTheory.Iso.trans_hom, h₂₃.hom_p, h₁₂.hom_p]

end Iso

/-- An isomorphism of one-fold extensions over chosen endpoint isomorphisms. -/
structure IsoBetween {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y')
    (e : ShortExactExtension X Y) (e' : ShortExactExtension X' Y') where
  middleIso : e.middle ≅ e'.middle
  i_hom : e.i ≫ middleIso.hom = β.hom ≫ e'.i
  hom_p : middleIso.hom ≫ e'.p = e.p ≫ α.hom

namespace IsoBetween

/-- Reflexivity for isomorphism of one-fold extensions over endpoint identities. -/
def refl {X Y : C} (e : ShortExactExtension X Y) :
    IsoBetween (CategoryTheory.Iso.refl X) (CategoryTheory.Iso.refl Y) e e where
  middleIso := CategoryTheory.Iso.refl e.middle
  i_hom := by simp
  hom_p := by simp

end IsoBetween

/-- Diagrammatic data identifying a one-fold extension as a Baer sum.

The data records the standard route: product extension, pullback along the
diagonal, pushout along the codiagonal, and an isomorphism to the chosen sum.
-/
structure BaerSumData {X Y : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    (e₁ e₂ sum : ShortExactExtension X Y) where
  productExtension : ShortExactExtension (X ⊞ X) (Y ⊞ Y)
  productFst : productExtension.middle ⟶ e₁.middle
  productSnd : productExtension.middle ⟶ e₂.middle
  product_i_fst : productExtension.i ≫ productFst = biprod.fst ≫ e₁.i
  product_i_snd : productExtension.i ≫ productSnd = biprod.snd ≫ e₂.i
  product_p_fst : productFst ≫ e₁.p = productExtension.p ≫ biprod.fst
  product_p_snd : productSnd ≫ e₂.p = productExtension.p ≫ biprod.snd
  pullbackExtension : ShortExactExtension X (Y ⊞ Y)
  pullbackMap : pullbackExtension.middle ⟶ productExtension.middle
  pullback_i : pullbackExtension.i ≫ pullbackMap = productExtension.i
  pullback_p :
    pullbackMap ≫ productExtension.p =
      pullbackExtension.p ≫ biprod.lift (𝟙 X) (𝟙 X)
  pushoutExtension : ShortExactExtension X Y
  pushoutMap : pullbackExtension.middle ⟶ pushoutExtension.middle
  pushout_i :
    biprod.desc (𝟙 Y) (𝟙 Y) ≫ pushoutExtension.i =
      pullbackExtension.i ≫ pushoutMap
  pushout_p : pushoutMap ≫ pushoutExtension.p = pullbackExtension.p
  sumIso : Iso pushoutExtension sum

namespace BaerSumData

/-- Replace the chosen representative of a Baer sum by an isomorphic extension. -/
def isoSum {X Y : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum sum' : ShortExactExtension X Y}
    (h : BaerSumData e₁ e₂ sum) (hsum : Iso sum sum') :
    BaerSumData e₁ e₂ sum' where
  productExtension := h.productExtension
  productFst := h.productFst
  productSnd := h.productSnd
  product_i_fst := h.product_i_fst
  product_i_snd := h.product_i_snd
  product_p_fst := h.product_p_fst
  product_p_snd := h.product_p_snd
  pullbackExtension := h.pullbackExtension
  pullbackMap := h.pullbackMap
  pullback_i := h.pullback_i
  pullback_p := h.pullback_p
  pushoutExtension := h.pushoutExtension
  pushoutMap := h.pushoutMap
  pushout_i := h.pushout_i
  pushout_p := h.pushout_p
  sumIso := h.sumIso.trans hsum

end BaerSumData

/-- Diagrammatic data identifying an extension pulled back along a quotient-endpoint map. -/
structure PullbackData {X X' Y : C}
    (e : ShortExactExtension X Y) (a : X' ⟶ X) (out : ShortExactExtension X' Y) where
  middleMap : out.middle ⟶ e.middle
  i_map : out.i ≫ middleMap = e.i
  map_p : middleMap ≫ e.p = out.p ≫ a
  isPullback : IsPullback middleMap out.p e.p a

namespace PullbackData

/-- Pullback data transports an isomorphism of input one-fold extensions. -/
noncomputable def iso {X X' Y : C} {e e' : ShortExactExtension X Y}
    {a : X' ⟶ X} {out out' : ShortExactExtension X' Y}
    (d : PullbackData e a out) (d' : PullbackData e' a out') (h : Iso e e') :
    Iso out out' := by
  have h_hom_comm : (d.middleMap ≫ h.middleIso.hom) ≫ e'.p = out.p ≫ a := by
    rw [Category.assoc, h.hom_p, d.map_p]
  have h_inv_p : h.middleIso.inv ≫ e.p = e'.p := by
    rw [← h.hom_p]
    simp
  have h_inv_comm : (d'.middleMap ≫ h.middleIso.inv) ≫ e.p = out'.p ≫ a := by
    rw [Category.assoc, h_inv_p, d'.map_p]
  let homMap : out.middle ⟶ out'.middle :=
    d'.isPullback.lift (d.middleMap ≫ h.middleIso.hom) out.p h_hom_comm
  let invMap : out'.middle ⟶ out.middle :=
    d.isPullback.lift (d'.middleMap ≫ h.middleIso.inv) out'.p h_inv_comm
  have hom_fst : homMap ≫ d'.middleMap = d.middleMap ≫ h.middleIso.hom := by
    change d'.isPullback.lift (d.middleMap ≫ h.middleIso.hom) out.p h_hom_comm ≫
        d'.middleMap =
      d.middleMap ≫ h.middleIso.hom
    exact d'.isPullback.lift_fst (d.middleMap ≫ h.middleIso.hom) out.p h_hom_comm
  have hom_snd : homMap ≫ out'.p = out.p := by
    change d'.isPullback.lift (d.middleMap ≫ h.middleIso.hom) out.p h_hom_comm ≫
        out'.p =
      out.p
    exact d'.isPullback.lift_snd (d.middleMap ≫ h.middleIso.hom) out.p h_hom_comm
  have inv_fst : invMap ≫ d.middleMap = d'.middleMap ≫ h.middleIso.inv := by
    change d.isPullback.lift (d'.middleMap ≫ h.middleIso.inv) out'.p h_inv_comm ≫
        d.middleMap =
      d'.middleMap ≫ h.middleIso.inv
    exact d.isPullback.lift_fst (d'.middleMap ≫ h.middleIso.inv) out'.p h_inv_comm
  have inv_snd : invMap ≫ out.p = out'.p := by
    change d.isPullback.lift (d'.middleMap ≫ h.middleIso.inv) out'.p h_inv_comm ≫
        out.p =
      out'.p
    exact d.isPullback.lift_snd (d'.middleMap ≫ h.middleIso.inv) out'.p h_inv_comm
  refine
    { middleIso :=
        { hom := homMap
          inv := invMap
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      i_hom := ?_
      hom_p := hom_snd }
  · apply d.isPullback.hom_ext
    · rw [Category.assoc, inv_fst, ← Category.assoc, hom_fst, Category.assoc,
        h.middleIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, inv_snd, hom_snd, Category.id_comp]
  · apply d'.isPullback.hom_ext
    · rw [Category.assoc, hom_fst, ← Category.assoc, inv_fst, Category.assoc,
        h.middleIso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hom_snd, inv_snd, Category.id_comp]
  · apply d'.isPullback.hom_ext
    · rw [Category.assoc, hom_fst, ← Category.assoc, d.i_map, h.i_hom, d'.i_map]
    · rw [Category.assoc, hom_snd, out.zero, out'.zero]

/-- Pullback data transports an isomorphism of output one-fold extensions. -/
noncomputable def isoOut {X X' Y : C} {e : ShortExactExtension X Y}
    {a : X' ⟶ X} {out out' : ShortExactExtension X' Y}
    (d : PullbackData e a out) (h : Iso out out') : PullbackData e a out' where
  middleMap := h.middleIso.inv ≫ d.middleMap
  i_map := by
    have hi : out'.i ≫ h.middleIso.inv = out.i := by
      rw [← h.i_hom, Category.assoc, h.middleIso.hom_inv_id, Category.comp_id]
    calc
      out'.i ≫ (h.middleIso.inv ≫ d.middleMap) =
          (out'.i ≫ h.middleIso.inv) ≫ d.middleMap := by rw [Category.assoc]
      _ = out.i ≫ d.middleMap := by rw [hi]
      _ = e.i := d.i_map
  map_p := by
    have hp : h.middleIso.inv ≫ out.p = out'.p := by
      rw [← h.hom_p, ← Category.assoc, h.middleIso.inv_hom_id, Category.id_comp]
    rw [Category.assoc, d.map_p, ← Category.assoc, hp]
  isPullback := by
    refine d.isPullback.of_iso' h.middleIso.symm (CategoryTheory.Iso.refl _)
      (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · have hp : h.middleIso.inv ≫ out.p = out'.p := by
        rw [← h.hom_p, ← Category.assoc, h.middleIso.inv_hom_id, Category.id_comp]
      simpa using hp
    · simp
    · simp

end PullbackData

/-- Diagrammatic data identifying an extension pushed out along a kernel-endpoint map. -/
structure PushoutData {X Y Y' : C}
    (e : ShortExactExtension X Y) (a : Y ⟶ Y') (out : ShortExactExtension X Y') where
  middleMap : e.middle ⟶ out.middle
  i_map : a ≫ out.i = e.i ≫ middleMap
  map_p : middleMap ≫ out.p = e.p
  isPushout : IsPushout e.i a middleMap out.i

namespace PushoutData

/-- Pushout data transports an isomorphism of input one-fold extensions. -/
noncomputable def iso {X Y Y' : C} {e e' : ShortExactExtension X Y}
    {a : Y ⟶ Y'} {out out' : ShortExactExtension X Y'}
    (d : PushoutData e a out) (d' : PushoutData e' a out') (h : Iso e e') :
    Iso out out' := by
  have h_hom_comm : e.i ≫ h.middleIso.hom ≫ d'.middleMap = a ≫ out'.i := by
    rw [← Category.assoc, h.i_hom, ← d'.i_map]
  have h_inv_i : e'.i ≫ h.middleIso.inv = e.i := by
    rw [← h.i_hom]
    simp [Category.assoc]
  have h_inv_comm : e'.i ≫ h.middleIso.inv ≫ d.middleMap = a ≫ out.i := by
    rw [← Category.assoc, h_inv_i, ← d.i_map]
  let homMap : out.middle ⟶ out'.middle :=
    d.isPushout.desc (h.middleIso.hom ≫ d'.middleMap) out'.i h_hom_comm
  let invMap : out'.middle ⟶ out.middle :=
    d'.isPushout.desc (h.middleIso.inv ≫ d.middleMap) out.i h_inv_comm
  have hom_inl : d.middleMap ≫ homMap = h.middleIso.hom ≫ d'.middleMap := by
    change d.middleMap ≫
        d.isPushout.desc (h.middleIso.hom ≫ d'.middleMap) out'.i h_hom_comm =
      h.middleIso.hom ≫ d'.middleMap
    exact d.isPushout.inl_desc (h.middleIso.hom ≫ d'.middleMap) out'.i h_hom_comm
  have hom_inr : out.i ≫ homMap = out'.i := by
    change out.i ≫
        d.isPushout.desc (h.middleIso.hom ≫ d'.middleMap) out'.i h_hom_comm =
      out'.i
    exact d.isPushout.inr_desc (h.middleIso.hom ≫ d'.middleMap) out'.i h_hom_comm
  have inv_inl : d'.middleMap ≫ invMap = h.middleIso.inv ≫ d.middleMap := by
    change d'.middleMap ≫
        d'.isPushout.desc (h.middleIso.inv ≫ d.middleMap) out.i h_inv_comm =
      h.middleIso.inv ≫ d.middleMap
    exact d'.isPushout.inl_desc (h.middleIso.inv ≫ d.middleMap) out.i h_inv_comm
  have inv_inr : out'.i ≫ invMap = out.i := by
    change out'.i ≫
        d'.isPushout.desc (h.middleIso.inv ≫ d.middleMap) out.i h_inv_comm =
      out.i
    exact d'.isPushout.inr_desc (h.middleIso.inv ≫ d.middleMap) out.i h_inv_comm
  refine
    { middleIso :=
        { hom := homMap
          inv := invMap
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      i_hom := hom_inr
      hom_p := ?_ }
  · apply d.isPushout.hom_ext
    · rw [Category.comp_id, ← Category.assoc, hom_inl, Category.assoc, inv_inl,
        ← Category.assoc, h.middleIso.hom_inv_id, Category.id_comp]
    · rw [Category.comp_id, ← Category.assoc, hom_inr, inv_inr]
  · apply d'.isPushout.hom_ext
    · rw [Category.comp_id, ← Category.assoc, inv_inl, Category.assoc, hom_inl,
        ← Category.assoc, h.middleIso.inv_hom_id, Category.id_comp]
    · rw [Category.comp_id, ← Category.assoc, inv_inr, hom_inr]
  · apply d.isPushout.hom_ext
    · rw [← Category.assoc, hom_inl, Category.assoc, d'.map_p, h.hom_p, d.map_p]
    · rw [← Category.assoc, hom_inr, out'.zero, out.zero]

/-- Pushout data transports an isomorphism of output one-fold extensions. -/
noncomputable def isoOut {X Y Y' : C} {e : ShortExactExtension X Y}
    {a : Y ⟶ Y'} {out out' : ShortExactExtension X Y'}
    (d : PushoutData e a out) (h : Iso out out') : PushoutData e a out' where
  middleMap := d.middleMap ≫ h.middleIso.hom
  i_map := by
    calc
      a ≫ out'.i = a ≫ (out.i ≫ h.middleIso.hom) := by rw [h.i_hom]
      _ = (a ≫ out.i) ≫ h.middleIso.hom := by rw [Category.assoc]
      _ = (e.i ≫ d.middleMap) ≫ h.middleIso.hom := by rw [d.i_map]
      _ = e.i ≫ d.middleMap ≫ h.middleIso.hom := by rw [Category.assoc]
  map_p := by
    rw [Category.assoc, h.hom_p, d.map_p]
  isPushout := by
    refine d.isPushout.of_iso (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
      (CategoryTheory.Iso.refl _) h.middleIso ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simpa using h.i_hom

end PushoutData

end ShortExactExtension

namespace MetrizableLCA

/--
Build a one-fold exact-category extension from a strict short exact sequence in
the canonical metrizable LCA exact category.
-/
def shortExactExtensionOfStrictShortExact
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0) (h : strictShortExact (ShortComplex.mk i p zero)) :
    ShortExactExtension (C := MetrizableLCA.{u}) X Y where
  middle := M
  i := i
  p := p
  zero := zero
  conflation := quillenConflation_of_strictShortExact h

/--
Build a one-fold exact-category extension directly from a canonical Quillen
conflation in metrizable LCA groups.
-/
def shortExactExtensionOfQuillenConflation
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : QuillenExactCategory.Conflation (ShortComplex.mk i p zero)) :
    ShortExactExtension (C := MetrizableLCA.{u}) X Y where
  middle := M
  i := i
  p := p
  zero := zero
  conflation := h

/--
Build a one-fold exact-category extension from the closed-inclusion/open-
surjection algebraically exact data in the LCA challenge statement.
-/
def shortExactExtensionOfClosedInclusionOpenSurjectionAlgebraicExact
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (hclosed : IsClosedEmbedding (i : Y → M))
    (hopen : IsOpenMap (p : M → X))
    (hsurj : Function.Surjective (p : M → X))
    (hexact : ∀ m : M, p m = 0 → ∃ y : Y, i y = m) :
    ShortExactExtension (C := MetrizableLCA.{u}) X Y :=
  shortExactExtensionOfQuillenConflation i p zero
    (quillenConflation_of_closed_inclusion_open_surjection_algebraic_exact
      (S := ShortComplex.mk i p zero) hclosed hopen hsurj hexact)

@[simp]
lemma shortExactExtensionOfStrictShortExact_shortComplex
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0) (h : strictShortExact (ShortComplex.mk i p zero)) :
    (shortExactExtensionOfStrictShortExact i p zero h).shortComplex =
      ShortComplex.mk i p zero :=
  rfl

@[simp]
lemma shortExactExtensionOfQuillenConflation_shortComplex
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : QuillenExactCategory.Conflation (ShortComplex.mk i p zero)) :
    (shortExactExtensionOfQuillenConflation i p zero h).shortComplex =
      ShortComplex.mk i p zero :=
  rfl

@[simp]
lemma shortExactExtensionOfClosedInclusionOpenSurjectionAlgebraicExact_shortComplex
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (hclosed : IsClosedEmbedding (i : Y → M))
    (hopen : IsOpenMap (p : M → X))
    (hsurj : Function.Surjective (p : M → X))
    (hexact : ∀ m : M, p m = 0 → ∃ y : Y, i y = m) :
    (shortExactExtensionOfClosedInclusionOpenSurjectionAlgebraicExact i p zero
        hclosed hopen hsurj hexact).shortComplex =
      ShortComplex.mk i p zero :=
  rfl

/-- A one-fold extension over `MetrizableLCA` recovers a strict short exact sequence. -/
theorem strictShortExact_of_shortExactExtension
    {X Y : MetrizableLCA.{u}} (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    strictShortExact e.shortComplex :=
  strictShortExact_of_quillenConflation e.conflation

/-- The strict sequence used to build the one-fold extension is recovered immediately. -/
theorem strictShortExact_shortExactExtensionOfStrictShortExact
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0) (h : strictShortExact (ShortComplex.mk i p zero)) :
    strictShortExact (shortExactExtensionOfStrictShortExact i p zero h).shortComplex := by
  simpa using h

/-- The Quillen conflation extension recovers a strict short exact sequence. -/
theorem strictShortExact_shortExactExtensionOfQuillenConflation
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : QuillenExactCategory.Conflation (ShortComplex.mk i p zero)) :
    strictShortExact (shortExactExtensionOfQuillenConflation i p zero h).shortComplex := by
  simpa using strictShortExact_of_quillenConflation h

/--
The challenge's closed-inclusion/open-surjection algebraically exact data
recovers a strict short exact sequence.
-/
theorem strictShortExact_shortExactExtensionOfClosedInclusionOpenSurjectionAlgebraicExact
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (hclosed : IsClosedEmbedding (i : Y → M))
    (hopen : IsOpenMap (p : M → X))
    (hsurj : Function.Surjective (p : M → X))
    (hexact : ∀ m : M, p m = 0 → ∃ y : Y, i y = m) :
    strictShortExact
      (shortExactExtensionOfClosedInclusionOpenSurjectionAlgebraicExact i p zero
        hclosed hopen hsurj hexact).shortComplex := by
  exact strictShortExact_shortExactExtensionOfQuillenConflation i p zero
    (quillenConflation_of_closed_inclusion_open_surjection_algebraic_exact
      (S := ShortComplex.mk i p zero) hclosed hopen hsurj hexact)

/-- The strict short exact sequence extension has an inflation as its left map. -/
theorem shortExactExtensionOfStrictShortExact_inflation_i
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0) (h : strictShortExact (ShortComplex.mk i p zero)) :
    QuillenExactCategory.inflation i :=
  (shortExactExtensionOfStrictShortExact i p zero h).inflation_i

/-- The strict short exact sequence extension has a deflation as its right map. -/
theorem shortExactExtensionOfStrictShortExact_deflation_p
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0) (h : strictShortExact (ShortComplex.mk i p zero)) :
    QuillenExactCategory.deflation p :=
  (shortExactExtensionOfStrictShortExact i p zero h).deflation_p

/-- Coordinatewise product of one-fold short exact extensions in `MetrizableLCA`. -/
noncomputable def shortExactExtensionBiprod
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    ShortExactExtension (C := MetrizableLCA.{u}) (biprodObj X₁ X₂) (biprodObj Y₁ Y₂) where
  middle := biprodObj e₁.middle e₂.middle
  i := biprodMap e₁.i e₂.i
  p := biprodMap e₁.p e₂.p
  zero := by
    ext p
    · exact congrArg (fun h : Y₁ ⟶ X₁ => h p.1) e₁.zero
    · exact congrArg (fun h : Y₂ ⟶ X₂ => h p.2) e₂.zero
  conflation := by
    apply quillenConflation_of_strictShortExact
    simpa [ShortExactExtension.shortComplex, strictShortExactBiprodComplex]
      using strictShortExact_biprod e₁.conflation e₂.conflation

@[simp]
lemma shortExactExtensionBiprod_i_fst
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    (shortExactExtensionBiprod e₁ e₂).i ≫ biprodFst e₁.middle e₂.middle =
      biprodFst Y₁ Y₂ ≫ e₁.i := by
  ext p
  rfl

@[simp]
lemma shortExactExtensionBiprod_i_snd
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    (shortExactExtensionBiprod e₁ e₂).i ≫ biprodSnd e₁.middle e₂.middle =
      biprodSnd Y₁ Y₂ ≫ e₂.i := by
  ext p
  rfl

@[simp]
lemma shortExactExtensionBiprod_p_fst
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    biprodFst e₁.middle e₂.middle ≫ e₁.p =
      (shortExactExtensionBiprod e₁ e₂).p ≫ biprodFst X₁ X₂ := by
  ext p
  rfl

@[simp]
lemma shortExactExtensionBiprod_p_snd
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    biprodSnd e₁.middle e₂.middle ≫ e₂.p =
      (shortExactExtensionBiprod e₁ e₂).p ≫ biprodSnd X₁ X₂ := by
  ext p
  rfl

/-- Product of one-fold extensions, transported to mathlib's chosen binary biproduct endpoints. -/
noncomputable def shortExactExtensionBinaryBiproduct
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    ShortExactExtension (C := MetrizableLCA.{u}) (X₁ ⊞ X₂) (Y₁ ⊞ Y₂) where
  middle := biprodObj e₁.middle e₂.middle
  i := (biprodObjIsoBiprod Y₁ Y₂).inv ≫ (shortExactExtensionBiprod e₁ e₂).i
  p := (shortExactExtensionBiprod e₁ e₂).p ≫ (biprodObjIsoBiprod X₁ X₂).hom
  zero := by
    change (biprodObjIsoBiprod Y₁ Y₂).inv ≫
        ((shortExactExtensionBiprod e₁ e₂).i ≫ (shortExactExtensionBiprod e₁ e₂).p) ≫
          (biprodObjIsoBiprod X₁ X₂).hom = 0
    rw [(shortExactExtensionBiprod e₁ e₂).zero]
    simp
  conflation := by
    let prod := shortExactExtensionBiprod e₁ e₂
    let αY := biprodObjIsoBiprod Y₁ Y₂
    let αX := biprodObjIsoBiprod X₁ X₂
    let T : ShortComplex MetrizableLCA.{u} :=
      ShortComplex.mk (αY.inv ≫ prod.i) (prod.p ≫ αX.hom) (by
        change αY.inv ≫ (prod.i ≫ prod.p) ≫ αX.hom = 0
        rw [prod.zero]
        simp)
    have hIso : prod.shortComplex ≅ T :=
      ShortComplex.isoMk αY (Iso.refl prod.middle) αX (by
        simp [T, ShortExactExtension.shortComplex]) (by
        simp [T, ShortExactExtension.shortComplex])
    apply quillenConflation_of_strictShortExact
    simpa [prod, T, ShortExactExtension.shortComplex] using
      strictShortExact_iso hIso prod.conflation

@[simp]
lemma shortExactExtensionBinaryBiproduct_i_fst
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    (shortExactExtensionBinaryBiproduct e₁ e₂).i ≫ biprodFst e₁.middle e₂.middle =
      biprod.fst ≫ e₁.i := by
  change ((biprodObjIsoBiprod Y₁ Y₂).inv ≫ (shortExactExtensionBiprod e₁ e₂).i) ≫
      biprodFst e₁.middle e₂.middle = biprod.fst ≫ e₁.i
  rw [Category.assoc, shortExactExtensionBiprod_i_fst]
  rw [← Category.assoc, biprodObjIsoBiprod_inv_fst]

@[simp]
lemma shortExactExtensionBinaryBiproduct_i_snd
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    (shortExactExtensionBinaryBiproduct e₁ e₂).i ≫ biprodSnd e₁.middle e₂.middle =
      biprod.snd ≫ e₂.i := by
  change ((biprodObjIsoBiprod Y₁ Y₂).inv ≫ (shortExactExtensionBiprod e₁ e₂).i) ≫
      biprodSnd e₁.middle e₂.middle = biprod.snd ≫ e₂.i
  rw [Category.assoc, shortExactExtensionBiprod_i_snd]
  rw [← Category.assoc, biprodObjIsoBiprod_inv_snd]

@[simp]
lemma shortExactExtensionBinaryBiproduct_p_fst
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    biprodFst e₁.middle e₂.middle ≫ e₁.p =
      (shortExactExtensionBinaryBiproduct e₁ e₂).p ≫ biprod.fst := by
  change biprodFst e₁.middle e₂.middle ≫ e₁.p =
      ((shortExactExtensionBiprod e₁ e₂).p ≫ (biprodObjIsoBiprod X₁ X₂).hom) ≫ biprod.fst
  rw [Category.assoc, biprodObjIsoBiprod_hom_fst]
  exact shortExactExtensionBiprod_p_fst e₁ e₂

@[simp]
lemma shortExactExtensionBinaryBiproduct_p_snd
    {X₁ Y₁ X₂ Y₂ : MetrizableLCA.{u}}
    (e₁ : ShortExactExtension (C := MetrizableLCA.{u}) X₁ Y₁)
    (e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X₂ Y₂) :
    biprodSnd e₁.middle e₂.middle ≫ e₂.p =
      (shortExactExtensionBinaryBiproduct e₁ e₂).p ≫ biprod.snd := by
  change biprodSnd e₁.middle e₂.middle ≫ e₂.p =
      ((shortExactExtensionBiprod e₁ e₂).p ≫ (biprodObjIsoBiprod X₁ X₂).hom) ≫ biprod.snd
  rw [Category.assoc, biprodObjIsoBiprod_hom_snd]
  exact shortExactExtensionBiprod_p_snd e₁ e₂

/-- Pull back a one-fold extension along a map on the quotient endpoint. -/
noncomputable def shortExactExtensionPullback
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : X' ⟶ X) :
    ShortExactExtension (C := MetrizableLCA.{u}) X' Y where
  middle := pullbackObj a e.p
  i := pullbackKernelMap a e.p e.i e.zero
  p := pullbackFst a e.p
  zero := pullbackKernelMap_fst a e.p e.i e.zero
  conflation := strictShortExact_pullback e.conflation a

@[simp]
lemma shortExactExtensionPullback_i_map
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : X' ⟶ X) :
    (shortExactExtensionPullback e a).i ≫ pullbackSnd a e.p = e.i :=
  pullbackKernelMap_snd a e.p e.i e.zero

@[simp]
lemma shortExactExtensionPullback_map_p
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : X' ⟶ X) :
    pullbackSnd a e.p ≫ e.p = (shortExactExtensionPullback e a).p ≫ a :=
  (pullback_condition a e.p).symm

/-- Diagrammatic witness for the canonical pullback of a one-fold extension. -/
noncomputable def shortExactExtensionPullbackData
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : X' ⟶ X) :
    ShortExactExtension.PullbackData e a (shortExactExtensionPullback e a) where
  middleMap := pullbackSnd a e.p
  i_map := shortExactExtensionPullback_i_map e a
  map_p := shortExactExtensionPullback_map_p e a
  isPullback := (IsPullback.of_isLimit (pullbackIsLimit a e.p)).flip

/-- The identity pullback square of a one-fold extension. -/
noncomputable def shortExactExtensionPullbackIdData
    {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    ShortExactExtension.PullbackData e (𝟙 X) e where
  middleMap := 𝟙 e.middle
  i_map := by simp
  map_p := by simp
  isPullback := by
    simpa using (IsPullback.of_id_fst (f := e.p))

/-- Canonical pullback along the identity is isomorphic to the original one-fold extension. -/
noncomputable def shortExactExtensionPullbackIdIso
    {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    ShortExactExtension.Iso (shortExactExtensionPullback e (𝟙 X)) e :=
  ShortExactExtension.PullbackData.iso
    (shortExactExtensionPullbackData e (𝟙 X))
    (shortExactExtensionPullbackIdData e)
    (ShortExactExtension.Iso.refl e)

/-- Canonical pullback preserves isomorphism of one-fold extensions. -/
noncomputable def shortExactExtensionPullbackIso
    {X X' Y : MetrizableLCA.{u}}
    {e e' : ShortExactExtension (C := MetrizableLCA.{u}) X Y}
    (a : X' ⟶ X) (h : ShortExactExtension.Iso e e') :
    ShortExactExtension.Iso (shortExactExtensionPullback e a)
      (shortExactExtensionPullback e' a) := by
  let homMap : pullbackObj a e.p ⟶ pullbackObj a e'.p :=
    pullbackLift a e'.p (pullbackFst a e.p) (pullbackSnd a e.p ≫ h.middleIso.hom) (by
      rw [Category.assoc, h.hom_p]
      exact pullback_condition a e.p)
  have h_inv_p : h.middleIso.inv ≫ e.p = e'.p := by
    rw [← h.hom_p, ← Category.assoc, h.middleIso.inv_hom_id, Category.id_comp]
  let invMap : pullbackObj a e'.p ⟶ pullbackObj a e.p :=
    pullbackLift a e.p (pullbackFst a e'.p) (pullbackSnd a e'.p ≫ h.middleIso.inv) (by
      rw [Category.assoc, h_inv_p]
      exact pullback_condition a e'.p)
  have hom_fst : homMap ≫ pullbackFst a e'.p = pullbackFst a e.p := by
    dsimp [homMap]
    rw [pullbackLift_fst]
  have hom_snd : homMap ≫ pullbackSnd a e'.p = pullbackSnd a e.p ≫ h.middleIso.hom := by
    dsimp [homMap]
    rw [pullbackLift_snd]
  have inv_fst : invMap ≫ pullbackFst a e.p = pullbackFst a e'.p := by
    dsimp [invMap]
    rw [pullbackLift_fst]
  have inv_snd : invMap ≫ pullbackSnd a e.p = pullbackSnd a e'.p ≫ h.middleIso.inv := by
    dsimp [invMap]
    rw [pullbackLift_snd]
  refine
    { middleIso :=
        { hom := homMap
          inv := invMap
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      i_hom := ?_
      hom_p := ?_ }
  · apply pullback_hom_ext a e.p
    · change homMap ≫ (invMap ≫ pullbackFst a e.p) = pullbackFst a e.p
      rw [inv_fst, hom_fst]
    · change homMap ≫ (invMap ≫ pullbackSnd a e.p) = pullbackSnd a e.p
      rw [inv_snd]
      change (homMap ≫ pullbackSnd a e'.p) ≫ h.middleIso.inv = pullbackSnd a e.p
      rw [hom_snd]
      simp [Category.assoc]
  · apply pullback_hom_ext a e'.p
    · change invMap ≫ (homMap ≫ pullbackFst a e'.p) = pullbackFst a e'.p
      rw [hom_fst, inv_fst]
    · change invMap ≫ (homMap ≫ pullbackSnd a e'.p) = pullbackSnd a e'.p
      rw [hom_snd]
      change (invMap ≫ pullbackSnd a e.p) ≫ h.middleIso.hom = pullbackSnd a e'.p
      rw [inv_snd]
      simp [Category.assoc]
  · apply pullback_hom_ext a e'.p
    · calc
        ((shortExactExtensionPullback e a).i ≫ homMap) ≫ pullbackFst a e'.p =
            (shortExactExtensionPullback e a).i ≫ (homMap ≫ pullbackFst a e'.p) :=
              Category.assoc _ _ _
        _ = (shortExactExtensionPullback e a).i ≫ pullbackFst a e.p := by
              exact congrArg (fun k => (shortExactExtensionPullback e a).i ≫ k) hom_fst
        _ = 0 :=
              (shortExactExtensionPullback e a).zero
        _ = (shortExactExtensionPullback e' a).i ≫ pullbackFst a e'.p :=
              ((shortExactExtensionPullback e' a).zero).symm
    · calc
        ((shortExactExtensionPullback e a).i ≫ homMap) ≫ pullbackSnd a e'.p =
            (shortExactExtensionPullback e a).i ≫ (homMap ≫ pullbackSnd a e'.p) :=
              Category.assoc _ _ _
        _ = (shortExactExtensionPullback e a).i ≫
              (pullbackSnd a e.p ≫ h.middleIso.hom) := by
              exact congrArg (fun k => (shortExactExtensionPullback e a).i ≫ k) hom_snd
        _ = ((shortExactExtensionPullback e a).i ≫ pullbackSnd a e.p) ≫
              h.middleIso.hom :=
              (Category.assoc _ _ _).symm
        _ = e.i ≫ h.middleIso.hom := by
              exact congrArg (fun k => k ≫ h.middleIso.hom)
                (shortExactExtensionPullback_i_map e a)
        _ = e'.i := h.i_hom
        _ = (shortExactExtensionPullback e' a).i ≫ pullbackSnd a e'.p :=
              (shortExactExtensionPullback_i_map e' a).symm
  · exact hom_fst

/-- Canonical pullback preserves isomorphism of one-fold extensions over endpoint isomorphisms. -/
noncomputable def shortExactExtensionPullbackIsoBetween
    {X X' Y Y' : MetrizableLCA.{u}} {β : Y ≅ Y'}
    {e : ShortExactExtension (C := MetrizableLCA.{u}) X Y}
    {e' : ShortExactExtension (C := MetrizableLCA.{u}) X Y'}
    (a : X' ⟶ X)
    (h : ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X) β e e') :
    ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X') β
      (shortExactExtensionPullback e a) (shortExactExtensionPullback e' a) := by
  have h_hom_p : h.middleIso.hom ≫ e'.p = e.p := by
    simpa using h.hom_p
  let homMap : pullbackObj a e.p ⟶ pullbackObj a e'.p :=
    pullbackLift a e'.p (pullbackFst a e.p) (pullbackSnd a e.p ≫ h.middleIso.hom) (by
      rw [Category.assoc, h_hom_p]
      exact pullback_condition a e.p)
  have h_inv_p : h.middleIso.inv ≫ e.p = e'.p := by
    rw [← h_hom_p, ← Category.assoc, h.middleIso.inv_hom_id, Category.id_comp]
  let invMap : pullbackObj a e'.p ⟶ pullbackObj a e.p :=
    pullbackLift a e.p (pullbackFst a e'.p) (pullbackSnd a e'.p ≫ h.middleIso.inv) (by
      rw [Category.assoc, h_inv_p]
      exact pullback_condition a e'.p)
  have hom_fst : homMap ≫ pullbackFst a e'.p = pullbackFst a e.p := by
    dsimp [homMap]
    rw [pullbackLift_fst]
  have hom_snd : homMap ≫ pullbackSnd a e'.p = pullbackSnd a e.p ≫ h.middleIso.hom := by
    dsimp [homMap]
    rw [pullbackLift_snd]
  have inv_fst : invMap ≫ pullbackFst a e.p = pullbackFst a e'.p := by
    dsimp [invMap]
    rw [pullbackLift_fst]
  have inv_snd : invMap ≫ pullbackSnd a e.p = pullbackSnd a e'.p ≫ h.middleIso.inv := by
    dsimp [invMap]
    rw [pullbackLift_snd]
  refine
    { middleIso :=
        { hom := homMap
          inv := invMap
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      i_hom := ?_
      hom_p := ?_ }
  · apply pullback_hom_ext a e.p
    · change homMap ≫ (invMap ≫ pullbackFst a e.p) = pullbackFst a e.p
      rw [inv_fst, hom_fst]
    · change homMap ≫ (invMap ≫ pullbackSnd a e.p) = pullbackSnd a e.p
      rw [inv_snd]
      change (homMap ≫ pullbackSnd a e'.p) ≫ h.middleIso.inv = pullbackSnd a e.p
      rw [hom_snd]
      simp [Category.assoc]
  · apply pullback_hom_ext a e'.p
    · change invMap ≫ (homMap ≫ pullbackFst a e'.p) = pullbackFst a e'.p
      rw [hom_fst, inv_fst]
    · change invMap ≫ (homMap ≫ pullbackSnd a e'.p) = pullbackSnd a e'.p
      rw [hom_snd]
      change (invMap ≫ pullbackSnd a e.p) ≫ h.middleIso.hom = pullbackSnd a e'.p
      rw [inv_snd]
      simp [Category.assoc]
  · apply pullback_hom_ext a e'.p
    · calc
        ((shortExactExtensionPullback e a).i ≫ homMap) ≫ pullbackFst a e'.p =
            (shortExactExtensionPullback e a).i ≫ (homMap ≫ pullbackFst a e'.p) :=
              Category.assoc _ _ _
        _ = (shortExactExtensionPullback e a).i ≫ pullbackFst a e.p := by
              exact congrArg (fun k => (shortExactExtensionPullback e a).i ≫ k) hom_fst
        _ = 0 :=
              (shortExactExtensionPullback e a).zero
        _ = β.hom ≫ 0 := by
              rw [comp_zero]
        _ = β.hom ≫ ((shortExactExtensionPullback e' a).i ≫ pullbackFst a e'.p) := by
              exact congrArg (fun k => β.hom ≫ k)
                ((shortExactExtensionPullback e' a).zero).symm
        _ = (β.hom ≫ (shortExactExtensionPullback e' a).i) ≫ pullbackFst a e'.p :=
              (Category.assoc _ _ _).symm
    · calc
        ((shortExactExtensionPullback e a).i ≫ homMap) ≫ pullbackSnd a e'.p =
            (shortExactExtensionPullback e a).i ≫ (homMap ≫ pullbackSnd a e'.p) :=
              Category.assoc _ _ _
        _ = (shortExactExtensionPullback e a).i ≫
              (pullbackSnd a e.p ≫ h.middleIso.hom) := by
              exact congrArg (fun k => (shortExactExtensionPullback e a).i ≫ k) hom_snd
        _ = ((shortExactExtensionPullback e a).i ≫ pullbackSnd a e.p) ≫
              h.middleIso.hom :=
              (Category.assoc _ _ _).symm
        _ = e.i ≫ h.middleIso.hom := by
              exact congrArg (fun k => k ≫ h.middleIso.hom)
                (shortExactExtensionPullback_i_map e a)
        _ = β.hom ≫ e'.i := h.i_hom
        _ = β.hom ≫ ((shortExactExtensionPullback e' a).i ≫ pullbackSnd a e'.p) := by
              rw [shortExactExtensionPullback_i_map]
  · change homMap ≫ pullbackFst a e'.p = pullbackFst a e.p
    exact hom_fst

/--
Canonical pullbacks along maps related by a quotient-endpoint isomorphism are
isomorphic over that endpoint isomorphism.
-/
noncomputable def shortExactExtensionPullbackDomainIsoBetween
    {X X' Y W : MetrizableLCA.{u}} (α : X ≅ X')
    (e : ShortExactExtension (C := MetrizableLCA.{u}) Y W)
    (f : X ⟶ Y) (g : X' ⟶ Y) (hfg : f = α.hom ≫ g) :
    ShortExactExtension.IsoBetween α (CategoryTheory.Iso.refl W)
      (shortExactExtensionPullback e f) (shortExactExtensionPullback e g) := by
  have hgf : α.inv ≫ f = g := by
    rw [hfg]
    simp
  let homMap : pullbackObj f e.p ⟶ pullbackObj g e.p :=
    pullbackLift g e.p (pullbackFst f e.p ≫ α.hom) (pullbackSnd f e.p) (by
      rw [Category.assoc, ← hfg]
      exact pullback_condition f e.p)
  let invMap : pullbackObj g e.p ⟶ pullbackObj f e.p :=
    pullbackLift f e.p (pullbackFst g e.p ≫ α.inv) (pullbackSnd g e.p) (by
      rw [Category.assoc, hgf]
      exact pullback_condition g e.p)
  have hom_fst : homMap ≫ pullbackFst g e.p = pullbackFst f e.p ≫ α.hom := by
    dsimp [homMap]
    rw [pullbackLift_fst]
  have hom_snd : homMap ≫ pullbackSnd g e.p = pullbackSnd f e.p := by
    dsimp [homMap]
    rw [pullbackLift_snd]
  have inv_fst : invMap ≫ pullbackFst f e.p = pullbackFst g e.p ≫ α.inv := by
    dsimp [invMap]
    rw [pullbackLift_fst]
  have inv_snd : invMap ≫ pullbackSnd f e.p = pullbackSnd g e.p := by
    dsimp [invMap]
    rw [pullbackLift_snd]
  refine
    { middleIso :=
        { hom := homMap
          inv := invMap
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      i_hom := ?_
      hom_p := ?_ }
  · apply pullback_hom_ext f e.p
    · change homMap ≫ (invMap ≫ pullbackFst f e.p) = pullbackFst f e.p
      rw [inv_fst]
      simpa [Category.assoc] using congrArg (fun q => q ≫ α.inv) hom_fst
    · change homMap ≫ (invMap ≫ pullbackSnd f e.p) = pullbackSnd f e.p
      rw [inv_snd, hom_snd]
  · apply pullback_hom_ext g e.p
    · change invMap ≫ (homMap ≫ pullbackFst g e.p) = pullbackFst g e.p
      rw [hom_fst]
      simpa [Category.assoc] using congrArg (fun q => q ≫ α.hom) inv_fst
    · change invMap ≫ (homMap ≫ pullbackSnd g e.p) = pullbackSnd g e.p
      rw [hom_snd, inv_snd]
  · apply pullback_hom_ext g e.p
    · change ((shortExactExtensionPullback e f).i ≫
          (shortExactExtensionPullback e f).p) ≫ α.hom =
        ((CategoryTheory.Iso.refl W).hom ≫
          (shortExactExtensionPullback e g).i) ≫
            (shortExactExtensionPullback e g).p
      rw [(shortExactExtensionPullback e f).zero]
      simp only [zero_comp]
      change 0 = (shortExactExtensionPullback e g).i ≫
        (shortExactExtensionPullback e g).p
      exact (shortExactExtensionPullback e g).zero.symm
    · calc
        ((shortExactExtensionPullback e f).i ≫ homMap) ≫ pullbackSnd g e.p =
            (shortExactExtensionPullback e f).i ≫ pullbackSnd f e.p := by
              simpa [Category.assoc] using
                congrArg (fun q => (shortExactExtensionPullback e f).i ≫ q) hom_snd
        _ = e.i := shortExactExtensionPullback_i_map e f
        _ = (shortExactExtensionPullback e g).i ≫ pullbackSnd g e.p :=
              (shortExactExtensionPullback_i_map e g).symm
        _ = ((CategoryTheory.Iso.refl W).hom ≫ (shortExactExtensionPullback e g).i) ≫
              pullbackSnd g e.p := by simp
  · exact hom_fst

/-- The explicit pullback of a split short complex is split. -/
noncomputable def pullbackSplitting
    {S : ShortComplex MetrizableLCA.{u}} {Y : MetrizableLCA.{u}}
    (a : Y ⟶ S.X₃) (s : S.Splitting) :
    (ShortComplex.mk (pullbackKernelMap a S.g S.f S.zero) (pullbackFst a S.g)
      (pullbackKernelMap_fst a S.g S.f S.zero)).Splitting := by
  let r : pullbackObj a S.g ⟶ S.X₁ :=
    pullbackSnd a S.g ≫ s.r
  let sec : Y ⟶ pullbackObj a S.g :=
    pullbackLift a S.g (𝟙 Y) (a ≫ s.s) (by
      rw [Category.id_comp, Category.assoc, s.s_g, Category.comp_id])
  refine
    { r := r
      s := sec
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · dsimp [r]
    rw [← Category.assoc, pullbackKernelMap_snd, s.f_r]
  · dsimp [sec]
    rw [pullbackLift_fst]
  · dsimp [r, sec]
    apply pullback_hom_ext a S.g
    · rw [CategoryTheory.Preadditive.add_comp (C := MetrizableLCA.{u})]
      rw [Category.assoc, pullbackKernelMap_fst]
      rw [comp_zero, zero_add]
      simp [Category.assoc, pullbackLift_fst]
    · rw [CategoryTheory.Preadditive.add_comp (C := MetrizableLCA.{u})]
      rw [Category.assoc, pullbackKernelMap_snd]
      simp only [Category.assoc, pullbackLift_snd]
      change (pullbackSnd a S.g ≫ s.r) ≫ S.f + (pullbackFst a S.g ≫ a) ≫ s.s =
        𝟙 (pullbackObj a S.g) ≫ pullbackSnd a S.g
      rw [pullback_condition]
      rw [Category.assoc, Category.assoc]
      rw [← CategoryTheory.Preadditive.comp_add (C := MetrizableLCA.{u})
        (pullbackObj a S.g) S.X₂ S.X₂ (pullbackSnd a S.g)
        (s.r ≫ S.f) (S.g ≫ s.s)]
      rw [s.id]
      simp

/-- The canonical pullback of a split one-fold extension is split. -/
noncomputable def shortExactExtensionPullbackSplitting
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : X' ⟶ X)
    (s : e.shortComplex.Splitting) :
    (shortExactExtensionPullback e a).shortComplex.Splitting := by
  simpa [shortExactExtensionPullback, ShortExactExtension.shortComplex] using
    pullbackSplitting (S := e.shortComplex) a s

/-- Push out a one-fold extension along a map on the kernel endpoint. -/
noncomputable def shortExactExtensionPushout
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : Y ⟶ Y') :
    ShortExactExtension (C := MetrizableLCA.{u}) X Y' where
  middle := pushoutObj (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)
  i := pushoutInr (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)
  p := pushoutCokernelMap (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)
  zero := pushoutInr_cokernel (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)
  conflation := by
    apply quillenConflation_of_strictShortExact
    simpa [ShortExactExtension.shortComplex] using
      strictShortExact_pushout (S := e.shortComplex) e.conflation a

@[simp]
lemma shortExactExtensionPushout_i
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : Y ⟶ Y') :
    a ≫ (shortExactExtensionPushout e a).i =
      e.i ≫ pushoutInl (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a) :=
  (pushout_condition (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)).symm

@[simp]
lemma shortExactExtensionPushout_map_p
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : Y ⟶ Y') :
    pushoutInl (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a) ≫
        (shortExactExtensionPushout e a).p = e.p :=
  pushoutInl_cokernel (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)

@[simp]
lemma shortExactExtensionPushout_inr_p
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : Y ⟶ Y') :
    pushoutInr (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a) ≫
        (shortExactExtensionPushout e a).p = 0 :=
  pushoutInr_cokernel (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)

/-- The pushed-out one-fold extension has kernel of `p` equal to range of `i`. -/
theorem shortExactExtensionPushout_kernel_iff_range_i
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : Y ⟶ Y')
    (q : (shortExactExtensionPushout e a).middle) :
    (shortExactExtensionPushout e a).p q = 0 ↔
      ∃ y : Y', (shortExactExtensionPushout e a).i y = q := by
  change
    pushoutCokernelMap (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a) q = 0 ↔
      ∃ y : Y',
        pushoutInr (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a) y = q
  exact pushoutCokernelMap_kernel_iff_range_inr (S := e.shortComplex) e.conflation a
    (pushoutSubgroup_closed e.conflation a) q

/-- Diagrammatic witness for the canonical pushout of a one-fold extension. -/
noncomputable def shortExactExtensionPushoutData
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : Y ⟶ Y') :
    ShortExactExtension.PushoutData e a (shortExactExtensionPushout e a) where
  middleMap :=
    pushoutInl (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a)
  i_map := shortExactExtensionPushout_i e a
  map_p := shortExactExtensionPushout_map_p e a
  isPushout :=
    IsPushout.of_isColimit
      (pushoutIsColimit (S := e.shortComplex) a
        (pushoutSubgroup_closed e.conflation a))

/-- Canonical pushout along the identity is the original one-fold extension. -/
noncomputable def shortExactExtensionPushoutIdData
    {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    ShortExactExtension.PushoutData e (𝟙 Y) e where
  middleMap := 𝟙 e.middle
  i_map := by simp
  map_p := by simp
  isPushout := by
    simpa using (IsPushout.of_id_snd (f := e.i))

/-- Canonical pushout along the identity is isomorphic to the original one-fold extension. -/
noncomputable def shortExactExtensionPushoutIdIso
    {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    ShortExactExtension.Iso (shortExactExtensionPushout e (𝟙 Y)) e :=
  ShortExactExtension.PushoutData.iso
    (shortExactExtensionPushoutData e (𝟙 Y))
    (shortExactExtensionPushoutIdData e)
    (ShortExactExtension.Iso.refl e)

/-- Pullback preserves the canonical identity-tail pushout up to the existing input isomorphism. -/
noncomputable def shortExactExtensionPullbackPushoutIdIso
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) :
    ShortExactExtension.Iso
      (shortExactExtensionPullback (shortExactExtensionPushout e (𝟙 Y)) f)
      (shortExactExtensionPullback e f) :=
  shortExactExtensionPullbackIso f (shortExactExtensionPushoutIdIso e)

/-- Pulling back an identity-tail pushout supplies the expected identity pushout data. -/
noncomputable def shortExactExtensionPullbackPushoutIdData
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) :
    ShortExactExtension.PushoutData
      (shortExactExtensionPullback e f) (𝟙 Y)
      (shortExactExtensionPullback (shortExactExtensionPushout e (𝟙 Y)) f) :=
  ShortExactExtension.PushoutData.isoOut
    (shortExactExtensionPushoutIdData (shortExactExtensionPullback e f))
    (shortExactExtensionPullbackPushoutIdIso e f).symm

/-- The canonical comparison map from pulling back before a tail pushout
to pulling back after it. -/
noncomputable def shortExactExtensionPullbackPushoutMiddleMap
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    (shortExactExtensionPullback e f).middle ⟶
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle :=
  let q : e.middle ⟶ (shortExactExtensionPushout e g).middle :=
    pushoutInl (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)
  pullbackLift f (shortExactExtensionPushout e g).p
    (pullbackFst f e.p)
    (pullbackSnd f e.p ≫ q)
    (by
      have hp : q ≫ (shortExactExtensionPushout e g).p = e.p :=
        shortExactExtensionPushout_map_p e g
      exact (pullback_condition f e.p).trans
        ((congrArg (fun k => pullbackSnd f e.p ≫ k) hp.symm).trans
          (Category.assoc (pullbackSnd f e.p) q (shortExactExtensionPushout e g).p).symm))

@[simp]
lemma shortExactExtensionPullbackPushoutMiddleMap_fst
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    shortExactExtensionPullbackPushoutMiddleMap e f g ≫
        pullbackFst f (shortExactExtensionPushout e g).p =
      pullbackFst f e.p := by
  dsimp [shortExactExtensionPullbackPushoutMiddleMap]
  exact pullbackLift_fst f (shortExactExtensionPushout e g).p (pullbackFst f e.p)
    (pullbackSnd f e.p ≫ pushoutInl (S := e.shortComplex) g
      (pushoutSubgroup_closed e.conflation g)) _

@[simp]
lemma shortExactExtensionPullbackPushoutMiddleMap_snd
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    shortExactExtensionPullbackPushoutMiddleMap e f g ≫
        pullbackSnd f (shortExactExtensionPushout e g).p =
      pullbackSnd f e.p ≫
        pushoutInl (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) := by
  dsimp [shortExactExtensionPullbackPushoutMiddleMap]
  exact pullbackLift_snd f (shortExactExtensionPushout e g).p (pullbackFst f e.p)
    (pullbackSnd f e.p ≫ pushoutInl (S := e.shortComplex) g
      (pushoutSubgroup_closed e.conflation g)) _

@[simp]
lemma shortExactExtensionPullbackPushoutMiddleMap_p
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    shortExactExtensionPullbackPushoutMiddleMap e f g ≫
        (shortExactExtensionPullback (shortExactExtensionPushout e g) f).p =
      (shortExactExtensionPullback e f).p := by
  exact shortExactExtensionPullbackPushoutMiddleMap_fst e f g

@[simp]
lemma shortExactExtensionPullbackPushoutMiddleMap_i
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    g ≫ (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i =
      (shortExactExtensionPullback e f).i ≫
        shortExactExtensionPullbackPushoutMiddleMap e f g := by
  apply pullback_hom_ext f (shortExactExtensionPushout e g).p
  · ext y
    rfl
  · let q : e.middle ⟶ (shortExactExtensionPushout e g).middle :=
      pushoutInl (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)
    calc
      (g ≫ (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) ≫
          pullbackSnd f (shortExactExtensionPushout e g).p =
          g ≫ ((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
            pullbackSnd f (shortExactExtensionPushout e g).p) :=
        Category.assoc _ _ _
      _ = g ≫ (shortExactExtensionPushout e g).i := by
        exact congrArg (fun k => g ≫ k)
          (shortExactExtensionPullback_i_map (shortExactExtensionPushout e g) f)
      _ = e.i ≫ q := shortExactExtensionPushout_i e g
      _ = ((shortExactExtensionPullback e f).i ≫ pullbackSnd f e.p) ≫ q := by
        exact congrArg (fun k => k ≫ q) (shortExactExtensionPullback_i_map e f).symm
      _ = (shortExactExtensionPullback e f).i ≫ (pullbackSnd f e.p ≫ q) :=
        Category.assoc _ _ _
      _ = (shortExactExtensionPullback e f).i ≫
            (shortExactExtensionPullbackPushoutMiddleMap e f g ≫
              pullbackSnd f (shortExactExtensionPushout e g).p) := by
        exact congrArg (fun k => (shortExactExtensionPullback e f).i ≫ k)
          (shortExactExtensionPullbackPushoutMiddleMap_snd e f g).symm
      _ = ((shortExactExtensionPullback e f).i ≫
              shortExactExtensionPullbackPushoutMiddleMap e f g) ≫
            pullbackSnd f (shortExactExtensionPushout e g).p :=
        (Category.assoc _ _ _).symm

/-- Reassociate the product of a pulled-back middle term with the pullback of
the pushout quotient product map. -/
noncomputable def shortExactExtensionPullbackPushoutProductHomeomorph
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y' ≃ₜ
      pullbackObj f
        (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) ≫
          pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)) where
  toEquiv :=
    { toFun := fun p => ⟨(p.1.1.1, (p.1.1.2, p.2)), by
        change f p.1.1.1 =
          (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) ≫
            pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g))
              (p.1.1.2, p.2)
        rw [pushoutQuotientMap_cokernel]
        change f p.1.1.1 = e.p p.1.1.2
        exact p.1.2⟩
      invFun := fun z => (⟨(z.1.1, z.1.2.1), by
        change f z.1.1 = e.p z.1.2.1
        rw [z.2]
        change (pushoutProductToCokernel e.shortComplex Y') z.1.2 = e.p z.1.2.1
        rfl⟩, z.1.2.2)
      left_inv := by
        intro p
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext <;> rfl
        · rfl
      right_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> rfl }
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((pullbackFst f e.p).hom.continuous.comp continuous_fst).prodMk
      (((pullbackSnd f e.p).hom.continuous.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := by
    have hfirst : Continuous (fun z : pullbackObj f
        (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) ≫
          pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)) =>
        (⟨(z.1.1, z.1.2.1), by
          change f z.1.1 = e.p z.1.2.1
          rw [z.2]
          change (pushoutProductToCokernel e.shortComplex Y') z.1.2 = e.p z.1.2.1
          rfl⟩ : pullbackObj f e.p)) := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.fst.prodMk (continuous_fst.comp continuous_subtype_val.snd)
    exact hfirst.prodMk (continuous_snd.comp continuous_subtype_val.snd)

/-- The induced map from the canonical pushout of the pulled-back extension
to the pullback of the canonical pushout. -/
noncomputable def shortExactExtensionPullbackPushoutComparisonMap
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    (shortExactExtensionPushout (shortExactExtensionPullback e f) g).middle ⟶
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle :=
  pushoutDesc (S := (shortExactExtensionPullback e f).shortComplex) g
    (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g)
    (shortExactExtensionPullbackPushoutMiddleMap e f g)
    (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i
    (shortExactExtensionPullbackPushoutMiddleMap_i e f g).symm

@[simp]
lemma shortExactExtensionPullbackPushoutComparisonMap_inl
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    pushoutInl (S := (shortExactExtensionPullback e f).shortComplex) g
        (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g) ≫
        shortExactExtensionPullbackPushoutComparisonMap e f g =
      shortExactExtensionPullbackPushoutMiddleMap e f g := by
  dsimp [shortExactExtensionPullbackPushoutComparisonMap]
  exact pushoutInl_desc (S := (shortExactExtensionPullback e f).shortComplex) g
    (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g)
    (shortExactExtensionPullbackPushoutMiddleMap e f g)
    (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i _

@[simp]
lemma shortExactExtensionPullbackPushoutComparisonMap_inr
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    pushoutInr (S := (shortExactExtensionPullback e f).shortComplex) g
        (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g) ≫
        shortExactExtensionPullbackPushoutComparisonMap e f g =
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i := by
  dsimp [shortExactExtensionPullbackPushoutComparisonMap]
  exact pushoutInr_desc (S := (shortExactExtensionPullback e f).shortComplex) g
    (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g)
    (shortExactExtensionPullbackPushoutMiddleMap e f g)
    (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i _

@[simp]
lemma shortExactExtensionPullbackPushoutComparisonMap_i
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    (shortExactExtensionPushout (shortExactExtensionPullback e f) g).i ≫
        shortExactExtensionPullbackPushoutComparisonMap e f g =
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i :=
  shortExactExtensionPullbackPushoutComparisonMap_inr e f g

@[simp]
lemma shortExactExtensionPullbackPushoutComparisonMap_p
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    shortExactExtensionPullbackPushoutComparisonMap e f g ≫
        (shortExactExtensionPullback (shortExactExtensionPushout e g) f).p =
      (shortExactExtensionPushout (shortExactExtensionPullback e f) g).p := by
  apply pushout_hom_ext (S := (shortExactExtensionPullback e f).shortComplex) g
    (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g)
  · let inl := pushoutInl (S := (shortExactExtensionPullback e f).shortComplex) g
      (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g)
    let cmp := shortExactExtensionPullbackPushoutComparisonMap e f g
    let tp := (shortExactExtensionPullback (shortExactExtensionPushout e g) f).p
    have hassoc : inl ≫ (cmp ≫ tp) = (inl ≫ cmp) ≫ tp :=
      (Category.assoc inl cmp tp).symm
    have hinl : (inl ≫ cmp) ≫ tp =
        shortExactExtensionPullbackPushoutMiddleMap e f g ≫ tp := by
      exact congrArg (fun k => k ≫ tp)
        (shortExactExtensionPullbackPushoutComparisonMap_inl e f g)
    have hp : shortExactExtensionPullbackPushoutMiddleMap e f g ≫ tp =
        (shortExactExtensionPullback e f).p :=
      shortExactExtensionPullbackPushoutMiddleMap_p e f g
    have hpush : (shortExactExtensionPullback e f).p =
        pushoutInl (S := (shortExactExtensionPullback e f).shortComplex) g
          (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g) ≫
        (shortExactExtensionPushout (shortExactExtensionPullback e f) g).p :=
      (shortExactExtensionPushout_map_p (shortExactExtensionPullback e f) g).symm
    exact hassoc.trans (hinl.trans (hp.trans hpush))
  · let inr := pushoutInr (S := (shortExactExtensionPullback e f).shortComplex) g
      (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g)
    let cmp := shortExactExtensionPullbackPushoutComparisonMap e f g
    let tp := (shortExactExtensionPullback (shortExactExtensionPushout e g) f).p
    have hassoc : inr ≫ (cmp ≫ tp) = (inr ≫ cmp) ≫ tp :=
      (Category.assoc inr cmp tp).symm
    have hinr : (inr ≫ cmp) ≫ tp =
        (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫ tp := by
      exact congrArg (fun k => k ≫ tp)
        (shortExactExtensionPullbackPushoutComparisonMap_inr e f g)
    have hp : (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
        tp = 0 :=
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f).zero
    have hpush : 0 =
        pushoutInr (S := (shortExactExtensionPullback e f).shortComplex) g
          (pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g) ≫
        (shortExactExtensionPushout (shortExactExtensionPullback e f) g).p :=
      (shortExactExtensionPushout_inr_p (shortExactExtensionPullback e f) g).symm
    exact hassoc.trans (hinr.trans (hp.trans hpush))

/-- The product map inducing the comparison map is open. -/
lemma shortExactExtensionPullbackPushoutProductDesc_openMap
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    IsOpenMap
      (pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
        (shortExactExtensionPullbackPushoutMiddleMap e f g)
        (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i :
          pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y' →
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle) := by
  have hqopen : IsOpenMap
      (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) :
        pushoutProductObj e.shortComplex Y' → (shortExactExtensionPushout e g).middle) := by
    exact quotientMap_openMap (pushoutProductObj e.shortComplex Y')
      (pushoutSubgroup (S := e.shortComplex) g) (pushoutSubgroup_closed e.conflation g)
  have hpb : IsOpenMap
      (pullbackMapSnd f
        (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g))
        (pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)) :
          pullbackObj f
            (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) ≫
              pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)) →
            pullbackObj f
              (pushoutCokernelMap (S := e.shortComplex) g
                (pushoutSubgroup_closed e.conflation g))) :=
    pullbackMapSnd_openMap_of_openMap f
      (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g))
      (pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g))
      hqopen
  have hcomp : IsOpenMap (fun p : pushoutProductObj
        (shortExactExtensionPullback e f).shortComplex Y' =>
      (pullbackMapSnd f
        (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g))
        (pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)))
        ((shortExactExtensionPullbackPushoutProductHomeomorph e f g) p)) := by
    simpa [Function.comp_def] using
      hpb.comp (shortExactExtensionPullbackPushoutProductHomeomorph e f g).isOpenMap
  have hfun :
      (fun p : pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y' =>
        (pullbackMapSnd f
          (pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g))
          (pushoutCokernelMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)))
          ((shortExactExtensionPullbackPushoutProductHomeomorph e f g) p)) =
      (fun p : pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y' =>
        (pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
          (shortExactExtensionPullbackPushoutMiddleMap e f g)
          (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) p) := by
    funext p
    apply Subtype.ext
    apply Prod.ext
    · change p.1.1.1 =
        (pullbackFst f (shortExactExtensionPushout e g).p)
          ((shortExactExtensionPullbackPushoutMiddleMap e f g) p.1 +
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i p.2)
      have hfstadd := map_add (pullbackFst f (shortExactExtensionPushout e g).p).hom
        ((shortExactExtensionPullbackPushoutMiddleMap e f g) p.1)
        ((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i p.2)
      have hsum : p.1.1.1 =
          (pullbackFst f (shortExactExtensionPushout e g).p)
              ((shortExactExtensionPullbackPushoutMiddleMap e f g) p.1) +
            (pullbackFst f (shortExactExtensionPushout e g).p)
              ((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i p.2) := by
        change p.1.1.1 =
          ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
              pullbackFst f (shortExactExtensionPushout e g).p) p.1) +
            (((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
              pullbackFst f (shortExactExtensionPushout e g).p) p.2)
        have hizero : (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
            pullbackFst f (shortExactExtensionPushout e g).p = 0 :=
          (shortExactExtensionPullback (shortExactExtensionPushout e g) f).zero
        rw [shortExactExtensionPullbackPushoutMiddleMap_fst, hizero]
        change p.1.1.1 = (pullbackFst f e.p) p.1 + (0 : X')
        rw [add_zero]
        rfl
      exact hsum.trans hfstadd.symm
    · change pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)
          (p.1.1.2, p.2) =
        (pullbackSnd f (shortExactExtensionPushout e g).p)
          ((shortExactExtensionPullbackPushoutMiddleMap e f g) p.1 +
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i p.2)
      have hsndadd := map_add (pullbackSnd f (shortExactExtensionPushout e g).p).hom
        ((shortExactExtensionPullbackPushoutMiddleMap e f g) p.1)
        ((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i p.2)
      have hsum : pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)
            (p.1.1.2, p.2) =
          (pullbackSnd f (shortExactExtensionPushout e g).p)
              ((shortExactExtensionPullbackPushoutMiddleMap e f g) p.1) +
            (pullbackSnd f (shortExactExtensionPushout e g).p)
              ((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i p.2) := by
        change pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)
            (p.1.1.2, p.2) =
          ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
              pullbackSnd f (shortExactExtensionPushout e g).p) p.1) +
            (((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
              pullbackSnd f (shortExactExtensionPushout e g).p) p.2)
        rw [shortExactExtensionPullbackPushoutMiddleMap_snd, shortExactExtensionPullback_i_map]
        change pushoutQuotientMap (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g)
            (p.1.1.2, p.2) =
          pushoutInl (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) p.1.1.2 +
            pushoutInr (S := e.shortComplex) g (pushoutSubgroup_closed e.conflation g) p.2
        rw [pushoutQuotientMap_eq_inl_add_inr]
      exact hsum.trans hsndadd.symm
  rw [hfun] at hcomp
  simpa using hcomp

/-- The canonical comparison map is open on the underlying carrier. -/
theorem shortExactExtensionPullbackPushoutComparisonMap_openMap
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    IsOpenMap
      (shortExactExtensionPullbackPushoutComparisonMap e f g :
        (shortExactExtensionPushout (shortExactExtensionPullback e f) g).middle →
          (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle) := by
  let hNsrc := pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g
  let qsrc : pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y' ⟶
      (shortExactExtensionPushout (shortExactExtensionPullback e f) g).middle :=
    pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex) g hNsrc
  let cmp := shortExactExtensionPullbackPushoutComparisonMap e f g
  refine isOpenMap_of_comp_surjective qsrc cmp ?_ ?_
  · dsimp [qsrc]
    exact quotientMap_surjective
      (pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y')
      (pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g) hNsrc
  · have hdesc : qsrc ≫ cmp =
        pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
          (shortExactExtensionPullbackPushoutMiddleMap e f g)
          (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i := by
      dsimp [qsrc, cmp, shortExactExtensionPullbackPushoutComparisonMap, pushoutDesc,
        pushoutQuotientMap]
      exact quotientLift_quotientMap
          (pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y')
          (pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g)
          hNsrc
          (pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
            (shortExactExtensionPullbackPushoutMiddleMap e f g)
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i)
          (pushoutProductDesc_relation_le_ker
            (S := (shortExactExtensionPullback e f).shortComplex)
            g (shortExactExtensionPullbackPushoutMiddleMap_i e f g).symm)
    change IsOpenMap ((qsrc ≫ cmp : pushoutProductObj
      (shortExactExtensionPullback e f).shortComplex Y' ⟶
        (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle) :
          pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y' →
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle)
    rw [hdesc]
    exact shortExactExtensionPullbackPushoutProductDesc_openMap e f g

/-- The canonical comparison map is surjective on the underlying carrier.  This
is the representative-lifting half of the eventual inverse construction. -/
theorem shortExactExtensionPullbackPushoutComparisonMap_surjective
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    Function.Surjective
      (shortExactExtensionPullbackPushoutComparisonMap e f g :
        (shortExactExtensionPushout (shortExactExtensionPullback e f) g).middle →
          (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle) := by
  intro t
  let hNg := pushoutSubgroup_closed e.conflation g
  rcases quotientMap_surjective (pushoutProductObj e.shortComplex Y')
      (pushoutSubgroup (S := e.shortComplex) g) hNg
      ((pullbackSnd f (shortExactExtensionPushout e g).p) t) with ⟨p, hp⟩
  let m : (shortExactExtensionPullback e f).middle :=
    ⟨((pullbackFst f (shortExactExtensionPushout e g).p t), p.1), by
      have ht : f (pullbackFst f (shortExactExtensionPushout e g).p t) =
          (shortExactExtensionPushout e g).p
            (pullbackSnd f (shortExactExtensionPushout e g).p t) := by
        exact t.2
      have hpq : (shortExactExtensionPushout e g).p
            (pullbackSnd f (shortExactExtensionPushout e g).p t) = e.p p.1 := by
        rw [← hp]
        change (pushoutQuotientMap (S := e.shortComplex) g hNg ≫
            pushoutCokernelMap (S := e.shortComplex) g hNg) p = e.p p.1
        rw [pushoutQuotientMap_cokernel]
        rfl
      exact ht.trans hpq⟩
  let hNsrc := pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g
  let s : (shortExactExtensionPushout (shortExactExtensionPullback e f) g).middle :=
    pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex) g hNsrc
      (m, p.2)
  refine ⟨s, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change (shortExactExtensionPullbackPushoutComparisonMap e f g ≫
        (shortExactExtensionPullback (shortExactExtensionPushout e g) f).p) s =
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f).p t
    rw [shortExactExtensionPullbackPushoutComparisonMap_p]
    dsimp [s]
    change (pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex)
        g hNsrc ≫
        pushoutCokernelMap (S := (shortExactExtensionPullback e f).shortComplex) g hNsrc)
        (m, p.2) = (shortExactExtensionPullback (shortExactExtensionPushout e g) f).p t
    rw [pushoutQuotientMap_cokernel]
    rfl
  · have hdesc :
        pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex)
            g hNsrc ≫ shortExactExtensionPullbackPushoutComparisonMap e f g =
          pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
            (shortExactExtensionPullbackPushoutMiddleMap e f g)
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i := by
      dsimp [shortExactExtensionPullbackPushoutComparisonMap, pushoutDesc,
        pushoutQuotientMap]
      exact quotientLift_quotientMap
          (pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y')
          (pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g)
          hNsrc
          (pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
            (shortExactExtensionPullbackPushoutMiddleMap e f g)
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i)
          (pushoutProductDesc_relation_le_ker
            (S := (shortExactExtensionPullback e f).shortComplex)
            g (shortExactExtensionPullbackPushoutMiddleMap_i e f g).symm)
    change (((pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex)
            g hNsrc ≫ shortExactExtensionPullbackPushoutComparisonMap e f g) ≫
            pullbackSnd f (shortExactExtensionPushout e g).p) (m, p.2)) =
      (pullbackSnd f (shortExactExtensionPushout e g).p) t
    rw [hdesc]
    change ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
            pullbackSnd f (shortExactExtensionPushout e g).p) m +
          ((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
            pullbackSnd f (shortExactExtensionPushout e g).p) p.2) = _
    have hleft : ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
            pullbackSnd f (shortExactExtensionPushout e g).p) m) =
          (pushoutInl (S := e.shortComplex) g hNg p.1 :
            (shortExactExtensionPushout e g).middle) := by
      have h := congrArg
        (fun h : (shortExactExtensionPullback e f).middle ⟶
            (shortExactExtensionPushout e g).middle => h m)
        (shortExactExtensionPullbackPushoutMiddleMap_snd e f g)
      exact h
    have hright : (((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
            pullbackSnd f (shortExactExtensionPushout e g).p) p.2) =
          (pushoutInr (S := e.shortComplex) g hNg p.2 :
            (shortExactExtensionPushout e g).middle) := by
      have h := congrArg
        (fun h : Y' ⟶ (shortExactExtensionPushout e g).middle => h p.2)
        (shortExactExtensionPullback_i_map (shortExactExtensionPushout e g) f)
      exact h
    rw [hleft, hright]
    rw [← hp]
    change (pushoutInl (S := e.shortComplex) g hNg p.1 +
        pushoutInr (S := e.shortComplex) g hNg p.2) =
      pushoutQuotientMap (S := e.shortComplex) g hNg p
    rw [pushoutQuotientMap_eq_inl_add_inr]

/-- The canonical comparison map is injective on the underlying carrier.  This
uses equality in the target pushout quotient to show that the source
representatives differ by the pulled-back pushout relation. -/
theorem shortExactExtensionPullbackPushoutComparisonMap_injective
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    Function.Injective
      (shortExactExtensionPullbackPushoutComparisonMap e f g :
        (shortExactExtensionPushout (shortExactExtensionPullback e f) g).middle →
          (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle) := by
  intro s t h
  let hNsrc := pushoutSubgroup_closed (shortExactExtensionPullback e f).conflation g
  let hNg := pushoutSubgroup_closed e.conflation g
  haveI hNsrcNormal :
      (pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g).Normal :=
    AddSubgroup.normal_of_isAddCommutative _
  haveI hNgNormal : (pushoutSubgroup (S := e.shortComplex) g).Normal :=
    AddSubgroup.normal_of_isAddCommutative _
  rcases quotientMap_surjective
      (pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y')
      (pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g)
      hNsrc s with ⟨p, rfl⟩
  rcases quotientMap_surjective
      (pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y')
      (pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g)
      hNsrc t with ⟨q, rfl⟩
  have hdesc :
        pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex)
            g hNsrc ≫ shortExactExtensionPullbackPushoutComparisonMap e f g =
          pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
            (shortExactExtensionPullbackPushoutMiddleMap e f g)
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i := by
      dsimp [shortExactExtensionPullbackPushoutComparisonMap, pushoutDesc,
        pushoutQuotientMap]
      exact quotientLift_quotientMap
          (pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y')
          (pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g)
          hNsrc
          (pushoutProductDesc (S := (shortExactExtensionPullback e f).shortComplex)
            (shortExactExtensionPullbackPushoutMiddleMap e f g)
            (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i)
          (pushoutProductDesc_relation_le_ker
            (S := (shortExactExtensionPullback e f).shortComplex)
            g (shortExactExtensionPullbackPushoutMiddleMap_i e f g).symm)
  change ((pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex)
      g hNsrc ≫ shortExactExtensionPullbackPushoutComparisonMap e f g) p) =
    ((pushoutQuotientMap (S := (shortExactExtensionPullback e f).shortComplex)
      g hNsrc ≫ shortExactExtensionPullbackPushoutComparisonMap e f g) q) at h
  rw [hdesc] at h
  have hfst0 := congrArg (fun z => pullbackFst f (shortExactExtensionPushout e g).p z) h
  change (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) p.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) p.2) =
    (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) q.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) q.2) at hfst0
  have hpadd : (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) p.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) p.2) =
      (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) p.1) +
      (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) p.2) := by
    exact map_add (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p)) _ _
  have hqadd : (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) q.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) q.2) =
      (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) q.1) +
      (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) q.2) := by
    exact map_add (Hom.hom (pullbackFst f (shortExactExtensionPushout e g).p)) _ _
  rw [hpadd, hqadd] at hfst0
  have hfst : (shortExactExtensionPullback e f).p p.1 =
      (shortExactExtensionPullback e f).p q.1 := by
    change ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
          pullbackFst f (shortExactExtensionPushout e g).p) p.1 +
        (((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
          pullbackFst f (shortExactExtensionPushout e g).p) p.2)) =
      ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
          pullbackFst f (shortExactExtensionPushout e g).p) q.1 +
        (((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
          pullbackFst f (shortExactExtensionPushout e g).p) q.2)) at hfst0
    have hizero : (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
        pullbackFst f (shortExactExtensionPushout e g).p = 0 := by
      exact (shortExactExtensionPullback (shortExactExtensionPushout e g) f).zero
    rw [shortExactExtensionPullbackPushoutMiddleMap_fst, hizero] at hfst0
    change pullbackFst f e.p p.1 = pullbackFst f e.p q.1
    simpa [shortExactExtensionPullback] using hfst0
  have hsnd0 := congrArg (fun z => pullbackSnd f (shortExactExtensionPushout e g).p z) h
  change (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) p.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) p.2) =
    (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) q.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) q.2) at hsnd0
  have hpadd' : (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) p.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) p.2) =
      (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) p.1) +
      (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) p.2) := by
    exact map_add (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p)) _ _
  have hqadd' : (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
      ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) q.1 +
        (Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) q.2) =
      (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullbackPushoutMiddleMap e f g)) q.1) +
      (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p))
        ((Hom.hom (shortExactExtensionPullback (shortExactExtensionPushout e g) f).i) q.2) := by
    exact map_add (Hom.hom (pullbackSnd f (shortExactExtensionPushout e g).p)) _ _
  rw [hpadd', hqadd'] at hsnd0
  have hsnd :
      pushoutInl (S := e.shortComplex) g hNg (pullbackSnd f e.p p.1) +
        pushoutInr (S := e.shortComplex) g hNg p.2 =
      pushoutInl (S := e.shortComplex) g hNg (pullbackSnd f e.p q.1) +
        pushoutInr (S := e.shortComplex) g hNg q.2 := by
    change ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
          pullbackSnd f (shortExactExtensionPushout e g).p) p.1 +
        (((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
          pullbackSnd f (shortExactExtensionPushout e g).p) p.2)) =
      ((shortExactExtensionPullbackPushoutMiddleMap e f g ≫
          pullbackSnd f (shortExactExtensionPushout e g).p) q.1 +
        (((shortExactExtensionPullback (shortExactExtensionPushout e g) f).i ≫
          pullbackSnd f (shortExactExtensionPushout e g).p) q.2)) at hsnd0
    rw [shortExactExtensionPullbackPushoutMiddleMap_snd,
      shortExactExtensionPullback_i_map] at hsnd0
    change
      pushoutInl (S := e.shortComplex) g hNg (pullbackSnd f e.p p.1) +
          pushoutInr (S := e.shortComplex) g hNg p.2 =
        pushoutInl (S := e.shortComplex) g hNg (pullbackSnd f e.p q.1) +
          pushoutInr (S := e.shortComplex) g hNg q.2 at hsnd0
    exact hsnd0
  have hquot : pushoutQuotientMap (S := e.shortComplex) g hNg
        (pullbackSnd f e.p p.1, p.2) =
      pushoutQuotientMap (S := e.shortComplex) g hNg
        (pullbackSnd f e.p q.1, q.2) := by
    rw [pushoutQuotientMap_eq_inl_add_inr, pushoutQuotientMap_eq_inl_add_inr]
    exact hsnd
  have hrel : (((pullbackSnd f e.p p.1, p.2) : e.middle × Y') -
      ((pullbackSnd f e.p q.1, q.2) : e.middle × Y')) ∈
      pushoutSubgroup (S := e.shortComplex) g := by
    exact (QuotientAddGroup.eq_iff_sub_mem (N := pushoutSubgroup (S := e.shortComplex) g)).mp (by
      change pushoutQuotientMap (S := e.shortComplex) g hNg
          (pullbackSnd f e.p p.1, p.2) =
        pushoutQuotientMap (S := e.shortComplex) g hNg
          (pullbackSnd f e.p q.1, q.2)
      exact hquot)
  rcases hrel with ⟨y, hy⟩
  change (p : (pushoutProductObj (shortExactExtensionPullback e f).shortComplex Y').carrier ⧸
      pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g) = q
  apply (QuotientAddGroup.eq_iff_sub_mem
    (N := pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g)).mpr
  change (p - q) ∈ pushoutSubgroup (S := (shortExactExtensionPullback e f).shortComplex) g
  refine ⟨y, ?_⟩
  ext
  · apply Subtype.ext
    ext
    · change (0 : X') = (shortExactExtensionPullback e f).p p.1 -
        (shortExactExtensionPullback e f).p q.1
      rw [hfst]
      simp
    · have hyfst := congrArg Prod.fst hy
      change (pushoutRelationMap (S := e.shortComplex) g y).1 =
        pullbackSnd f e.p p.1 - pullbackSnd f e.p q.1
      exact hyfst
  · have hysnd := congrArg Prod.snd hy
    change (pushoutRelationMap (S := e.shortComplex) g y).2 = p.2 - q.2
    exact hysnd

/-- The canonical comparison map is bijective on the underlying carrier.  This
is still weaker than an isomorphism in `MetrizableLCA`, because the continuous
inverse has not yet been constructed. -/
theorem shortExactExtensionPullbackPushoutComparisonMap_bijective
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    Function.Bijective
      (shortExactExtensionPullbackPushoutComparisonMap e f g :
        (shortExactExtensionPushout (shortExactExtensionPullback e f) g).middle →
          (shortExactExtensionPullback (shortExactExtensionPushout e g) f).middle) :=
  ⟨shortExactExtensionPullbackPushoutComparisonMap_injective e f g,
    shortExactExtensionPullbackPushoutComparisonMap_surjective e f g⟩

/-- The canonical comparison map is an isomorphism in `MetrizableLCA`. -/
theorem shortExactExtensionPullbackPushoutComparisonMap_isIso
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    IsIso (shortExactExtensionPullbackPushoutComparisonMap e f g) :=
  isIso_of_bijective_openMap (shortExactExtensionPullbackPushoutComparisonMap e f g)
    (shortExactExtensionPullbackPushoutComparisonMap_bijective e f g)
    (shortExactExtensionPullbackPushoutComparisonMap_openMap e f g)

/-- If the canonical comparison map is an isomorphism, it identifies the two
candidate one-fold extensions. -/
noncomputable def shortExactExtensionPullbackPushoutComparisonIsoOfIsIso
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y')
    [IsIso (shortExactExtensionPullbackPushoutComparisonMap e f g)] :
    ShortExactExtension.Iso
      (shortExactExtensionPushout (shortExactExtensionPullback e f) g)
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f) where
  middleIso := asIso (shortExactExtensionPullbackPushoutComparisonMap e f g)
  i_hom := by
    simp
  hom_p := by
    simp

/-- If the canonical comparison map is an isomorphism, the pulled-back pushout
is the expected pushout extension. -/
noncomputable def shortExactExtensionPullbackPushoutDataOfIsIsoComparison
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y')
    [IsIso (shortExactExtensionPullbackPushoutComparisonMap e f g)] :
    ShortExactExtension.PushoutData
      (shortExactExtensionPullback e f) g
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f) :=
  ShortExactExtension.PushoutData.isoOut
    (shortExactExtensionPushoutData (shortExactExtensionPullback e f) g)
    (shortExactExtensionPullbackPushoutComparisonIsoOfIsIso e f g)

/-- The pullback of a canonical pushout is the expected pushout of the pulled-back extension. -/
noncomputable def shortExactExtensionPullbackPushoutData
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    ShortExactExtension.PushoutData
      (shortExactExtensionPullback e f) g
      (shortExactExtensionPullback (shortExactExtensionPushout e g) f) := by
  haveI : IsIso (shortExactExtensionPullbackPushoutComparisonMap e f g) :=
    shortExactExtensionPullbackPushoutComparisonMap_isIso e f g
  exact shortExactExtensionPullbackPushoutDataOfIsIsoComparison e f g

/-- Pullback preserves any pushout square of one-fold extensions, by comparing
the chosen output with the canonical pushout. -/
noncomputable def shortExactExtensionPullbackPushoutDataOfPushoutData
    {X X' Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) (g : Y ⟶ Y')
    {out : ShortExactExtension (C := MetrizableLCA.{u}) X Y'}
    (h : ShortExactExtension.PushoutData e g out) :
    ShortExactExtension.PushoutData
      (shortExactExtensionPullback e f) g
      (shortExactExtensionPullback out f) :=
  ShortExactExtension.PushoutData.isoOut
    (shortExactExtensionPullbackPushoutData e f g)
    (shortExactExtensionPullbackIso f
      (ShortExactExtension.PushoutData.iso (shortExactExtensionPushoutData e g) h
        (ShortExactExtension.Iso.refl e)))

/-- Canonical pushout of one-fold extensions preserves isomorphism of the input extension. -/
noncomputable def shortExactExtensionPushoutIso
    {X Y Y' : MetrizableLCA.{u}} (a : Y ⟶ Y')
    {e e' : ShortExactExtension (C := MetrizableLCA.{u}) X Y}
    (h : ShortExactExtension.Iso e e') :
    ShortExactExtension.Iso
      (shortExactExtensionPushout e a) (shortExactExtensionPushout e' a) :=
  ShortExactExtension.PushoutData.iso
    (shortExactExtensionPushoutData e a) (shortExactExtensionPushoutData e' a) h

/-- Successive pushouts of a one-fold extension agree with the direct pushout. -/
noncomputable def shortExactExtensionPushoutAssocIso
    {X Y Y' Y'' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y)
    (g : Y ⟶ Y') (f : Y' ⟶ Y'')
    {out : ShortExactExtension (C := MetrizableLCA.{u}) X Y'}
    (h : ShortExactExtension.PushoutData e g out) :
    ShortExactExtension.Iso (shortExactExtensionPushout e (g ≫ f))
      (shortExactExtensionPushout out f) := by
  let direct := shortExactExtensionPushoutData e (g ≫ f)
  let second := shortExactExtensionPushoutData out f
  let pastedCocone := h.isPushout.cocone.pasteHoriz second.isPushout.cocone rfl
  have hpasted : IsColimit pastedCocone := by
    dsimp [pastedCocone]
    exact pasteHorizIsPushout rfl h.isPushout.isColimit second.isPushout.isColimit
  let middleIso :
      (shortExactExtensionPushout e (g ≫ f)).middle ≅
        (shortExactExtensionPushout out f).middle :=
    IsColimit.coconePointUniqueUpToIso direct.isPushout.isColimit hpasted
  refine
    { middleIso := middleIso
      i_hom := ?_
      hom_p := ?_ }
  · simpa [middleIso, direct, pastedCocone] using
      IsColimit.comp_coconePointUniqueUpToIso_hom direct.isPushout.isColimit
        hpasted WalkingSpan.right
  · apply direct.isPushout.hom_ext
    · have hinl :
          direct.middleMap ≫ middleIso.hom = h.middleMap ≫ second.middleMap := by
        simpa [middleIso, direct, pastedCocone] using
          IsColimit.comp_coconePointUniqueUpToIso_hom direct.isPushout.isColimit
            hpasted WalkingSpan.left
      rw [← Category.assoc, hinl, Category.assoc, second.map_p, h.map_p, direct.map_p]
    · have hinr :
          (shortExactExtensionPushout e (g ≫ f)).i ≫ middleIso.hom =
            (shortExactExtensionPushout out f).i := by
        simpa [middleIso, direct, pastedCocone] using
          IsColimit.comp_coconePointUniqueUpToIso_hom direct.isPushout.isColimit
            hpasted WalkingSpan.right
      rw [← Category.assoc, hinr, (shortExactExtensionPushout out f).zero,
        (shortExactExtensionPushout e (g ≫ f)).zero]

/-- The explicit pushout of a split short complex is split. -/
noncomputable def pushoutSplitting
    {S : ShortComplex MetrizableLCA.{u}} {Y : MetrizableLCA.{u}}
    (a : S.X₁ ⟶ Y) (hN : IsClosed (pushoutSubgroup a : Set (S.X₂ × Y)))
    (s : S.Splitting) :
    (ShortComplex.mk (pushoutInr a hN) (pushoutCokernelMap a hN)
      (pushoutInr_cokernel a hN)).Splitting := by
  let r : pushoutObj a hN ⟶ Y :=
    pushoutDesc (S := S) a hN (s.r ≫ a) (𝟙 Y) (by
      rw [← Category.assoc, s.f_r, Category.id_comp, Category.comp_id])
  let sec : S.X₃ ⟶ pushoutObj a hN :=
    s.s ≫ pushoutInl a hN
  refine
    { r := r
      s := sec
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · dsimp [r]
    rw [pushoutInr_desc]
  · dsimp [sec]
    rw [Category.assoc, pushoutInl_cokernel]
    exact s.s_g
  · dsimp [r, sec]
    apply pushout_hom_ext (S := S) a hN
    · have hcomp :
          pushoutInl a hN ≫
              (pushoutDesc a hN (s.r ≫ a) (𝟙 Y) (by
                  rw [← Category.assoc, s.f_r, Category.id_comp, Category.comp_id]) ≫
                pushoutInr a hN +
                pushoutCokernelMap a hN ≫ s.s ≫ pushoutInl a hN) =
            pushoutInl a hN ≫
                (pushoutDesc a hN (s.r ≫ a) (𝟙 Y) (by
                    rw [← Category.assoc, s.f_r, Category.id_comp, Category.comp_id]) ≫
                  pushoutInr a hN) +
              pushoutInl a hN ≫
                (pushoutCokernelMap a hN ≫ s.s ≫ pushoutInl a hN) :=
        CategoryTheory.Preadditive.comp_add (C := MetrizableLCA.{u}) S.X₂
          (pushoutObj a hN) (pushoutObj a hN) (pushoutInl a hN)
          (pushoutDesc a hN (s.r ≫ a) (𝟙 Y) (by
            rw [← Category.assoc, s.f_r, Category.id_comp, Category.comp_id]) ≫
            pushoutInr a hN)
          (pushoutCokernelMap a hN ≫ s.s ≫ pushoutInl a hN)
      rw [hcomp]
      rw [← Category.assoc, pushoutInl_desc]
      rw [← Category.assoc, pushoutInl_cokernel]
      rw [Category.assoc, ← pushout_condition]
      rw [← Category.assoc, ← Category.assoc]
      rw [← CategoryTheory.Preadditive.add_comp (C := MetrizableLCA.{u}) S.X₂ S.X₂
        (pushoutObj a hN) (s.r ≫ S.f) (S.g ≫ s.s) (pushoutInl a hN)]
      rw [s.id]
      simp
    · have hcomp :
          pushoutInr a hN ≫
              (pushoutDesc a hN (s.r ≫ a) (𝟙 Y) (by
                  rw [← Category.assoc, s.f_r, Category.id_comp, Category.comp_id]) ≫
                pushoutInr a hN +
                pushoutCokernelMap a hN ≫ s.s ≫ pushoutInl a hN) =
            pushoutInr a hN ≫
                (pushoutDesc a hN (s.r ≫ a) (𝟙 Y) (by
                    rw [← Category.assoc, s.f_r, Category.id_comp, Category.comp_id]) ≫
                  pushoutInr a hN) +
              pushoutInr a hN ≫
                (pushoutCokernelMap a hN ≫ s.s ≫ pushoutInl a hN) :=
        CategoryTheory.Preadditive.comp_add (C := MetrizableLCA.{u}) Y
          (pushoutObj a hN) (pushoutObj a hN) (pushoutInr a hN)
          (pushoutDesc a hN (s.r ≫ a) (𝟙 Y) (by
            rw [← Category.assoc, s.f_r, Category.id_comp, Category.comp_id]) ≫
            pushoutInr a hN)
          (pushoutCokernelMap a hN ≫ s.s ≫ pushoutInl a hN)
      rw [hcomp]
      rw [← Category.assoc, pushoutInr_desc]
      rw [← Category.assoc, pushoutInr_cokernel]
      simp

/-- The canonical pushout of a split one-fold extension is split. -/
noncomputable def shortExactExtensionPushoutSplitting
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (a : Y ⟶ Y')
    (s : e.shortComplex.Splitting) :
    (shortExactExtensionPushout e a).shortComplex.Splitting := by
  simpa [shortExactExtensionPushout, ShortExactExtension.shortComplex] using
    pushoutSplitting (S := e.shortComplex) a (pushoutSubgroup_closed e.conflation a) s

/-- The canonical Baer sum extension built by product, diagonal pullback, and codiagonal pushout. -/
noncomputable def shortExactExtensionBaerSum
    {X Y : MetrizableLCA.{u}}
    (e₁ e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    ShortExactExtension (C := MetrizableLCA.{u}) X Y :=
  shortExactExtensionPushout
    (shortExactExtensionPullback (shortExactExtensionBinaryBiproduct e₁ e₂) (biprodDiag X))
    (biprodCodiag Y)

/-- Diagrammatic Baer-sum witness for the canonical MetrizableLCA Baer sum extension. -/
noncomputable def shortExactExtensionBaerSumData
    {X Y : MetrizableLCA.{u}}
    (e₁ e₂ : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    ShortExactExtension.BaerSumData e₁ e₂ (shortExactExtensionBaerSum e₁ e₂) where
  productExtension := shortExactExtensionBinaryBiproduct e₁ e₂
  productFst := biprodFst e₁.middle e₂.middle
  productSnd := biprodSnd e₁.middle e₂.middle
  product_i_fst := shortExactExtensionBinaryBiproduct_i_fst e₁ e₂
  product_i_snd := shortExactExtensionBinaryBiproduct_i_snd e₁ e₂
  product_p_fst := shortExactExtensionBinaryBiproduct_p_fst e₁ e₂
  product_p_snd := shortExactExtensionBinaryBiproduct_p_snd e₁ e₂
  pullbackExtension :=
    shortExactExtensionPullback (shortExactExtensionBinaryBiproduct e₁ e₂) (biprodDiag X)
  pullbackMap := pullbackSnd (biprodDiag X) (shortExactExtensionBinaryBiproduct e₁ e₂).p
  pullback_i :=
    shortExactExtensionPullback_i_map (shortExactExtensionBinaryBiproduct e₁ e₂) (biprodDiag X)
  pullback_p :=
    shortExactExtensionPullback_map_p (shortExactExtensionBinaryBiproduct e₁ e₂) (biprodDiag X)
  pushoutExtension := shortExactExtensionBaerSum e₁ e₂
  pushoutMap :=
    pushoutInl
      (S := (shortExactExtensionPullback (shortExactExtensionBinaryBiproduct e₁ e₂)
        (biprodDiag X)).shortComplex)
      (biprodCodiag Y)
      (pushoutSubgroup_closed
        (shortExactExtensionPullback (shortExactExtensionBinaryBiproduct e₁ e₂)
          (biprodDiag X)).conflation
        (biprodCodiag Y))
  pushout_i :=
    shortExactExtensionPushout_i
      (shortExactExtensionPullback (shortExactExtensionBinaryBiproduct e₁ e₂) (biprodDiag X))
      (biprodCodiag Y)
  pushout_p :=
    shortExactExtensionPushout_map_p
      (shortExactExtensionPullback (shortExactExtensionBinaryBiproduct e₁ e₂) (biprodDiag X))
      (biprodCodiag Y)
  sumIso := ShortExactExtension.Iso.refl (shortExactExtensionBaerSum e₁ e₂)

/-- Pushing out a one-fold Baer-sum diagram preserves the Baer-sum diagram. -/
noncomputable def shortExactExtensionPushoutBaerSumData
    {X Y Y' : MetrizableLCA.{u}}
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y] [HasBinaryBiproduct Y' Y']
    {e₁ e₂ sum : ShortExactExtension (C := MetrizableLCA.{u}) X Y}
    (f : Y ⟶ Y') (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
    ShortExactExtension.BaerSumData
      (shortExactExtensionPushout e₁ f)
      (shortExactExtensionPushout e₂ f)
      (shortExactExtensionPushout sum f) := by
  let ff : Y ⊞ Y ⟶ Y' ⊞ Y' := biprod.map f f
  let productPush := shortExactExtensionPushout h.productExtension ff
  let productPushData := shortExactExtensionPushoutData h.productExtension ff
  let e₁PushData := shortExactExtensionPushoutData e₁ f
  let e₂PushData := shortExactExtensionPushoutData e₂ f
  let pullPush := shortExactExtensionPushout h.pullbackExtension ff
  let pullPushData := shortExactExtensionPushoutData h.pullbackExtension ff
  let finalPush := shortExactExtensionPushout h.pushoutExtension f
  let finalPushData := shortExactExtensionPushoutData h.pushoutExtension f
  have h_codiag_map : ff ≫ biprodCodiag Y' = biprodCodiag Y ≫ f := by
    apply biprod.hom_ext'
    · simp [ff, biprodCodiag]
    · simp [ff, biprodCodiag]
  have productFst_condition :
      h.productExtension.i ≫ (h.productFst ≫ e₁PushData.middleMap) =
        ff ≫ (biprod.fst ≫ (shortExactExtensionPushout e₁ f).i) := by
    calc
      h.productExtension.i ≫ (h.productFst ≫ e₁PushData.middleMap) =
          (h.productExtension.i ≫ h.productFst) ≫ e₁PushData.middleMap := by
            rw [Category.assoc]
      _ = (biprod.fst ≫ e₁.i) ≫ e₁PushData.middleMap := by
            rw [h.product_i_fst]
      _ = biprod.fst ≫ (e₁.i ≫ e₁PushData.middleMap) := by
            rw [Category.assoc]
      _ = biprod.fst ≫ (f ≫ (shortExactExtensionPushout e₁ f).i) := by
            rw [← e₁PushData.i_map]
      _ = (biprod.fst ≫ f) ≫ (shortExactExtensionPushout e₁ f).i := by
            rw [Category.assoc]
      _ = (ff ≫ biprod.fst) ≫ (shortExactExtensionPushout e₁ f).i := by
            rw [biprod.map_fst]
      _ = ff ≫ (biprod.fst ≫ (shortExactExtensionPushout e₁ f).i) := by
            rw [Category.assoc]
  have productSnd_condition :
      h.productExtension.i ≫ (h.productSnd ≫ e₂PushData.middleMap) =
        ff ≫ (biprod.snd ≫ (shortExactExtensionPushout e₂ f).i) := by
    calc
      h.productExtension.i ≫ (h.productSnd ≫ e₂PushData.middleMap) =
          (h.productExtension.i ≫ h.productSnd) ≫ e₂PushData.middleMap := by
            rw [Category.assoc]
      _ = (biprod.snd ≫ e₂.i) ≫ e₂PushData.middleMap := by
            rw [h.product_i_snd]
      _ = biprod.snd ≫ (e₂.i ≫ e₂PushData.middleMap) := by
            rw [Category.assoc]
      _ = biprod.snd ≫ (f ≫ (shortExactExtensionPushout e₂ f).i) := by
            rw [← e₂PushData.i_map]
      _ = (biprod.snd ≫ f) ≫ (shortExactExtensionPushout e₂ f).i := by
            rw [Category.assoc]
      _ = (ff ≫ biprod.snd) ≫ (shortExactExtensionPushout e₂ f).i := by
            rw [biprod.map_snd]
      _ = ff ≫ (biprod.snd ≫ (shortExactExtensionPushout e₂ f).i) := by
            rw [Category.assoc]
  let productFst : productPush.middle ⟶ (shortExactExtensionPushout e₁ f).middle :=
    productPushData.isPushout.desc
      (h.productFst ≫ e₁PushData.middleMap)
      (biprod.fst ≫ (shortExactExtensionPushout e₁ f).i)
      productFst_condition
  let productSnd : productPush.middle ⟶ (shortExactExtensionPushout e₂ f).middle :=
    productPushData.isPushout.desc
      (h.productSnd ≫ e₂PushData.middleMap)
      (biprod.snd ≫ (shortExactExtensionPushout e₂ f).i)
      productSnd_condition
  have productFst_inl :
      productPushData.middleMap ≫ productFst =
        h.productFst ≫ e₁PushData.middleMap := by
    simp [productFst]
  have productFst_inr :
      productPush.i ≫ productFst =
        biprod.fst ≫ (shortExactExtensionPushout e₁ f).i := by
    simp [productFst]
  have productSnd_inl :
      productPushData.middleMap ≫ productSnd =
        h.productSnd ≫ e₂PushData.middleMap := by
    simp [productSnd]
  have productSnd_inr :
      productPush.i ≫ productSnd =
        biprod.snd ≫ (shortExactExtensionPushout e₂ f).i := by
    simp [productSnd]
  have pullbackMap_condition :
      h.pullbackExtension.i ≫ (h.pullbackMap ≫ productPushData.middleMap) =
        ff ≫ productPush.i := by
    rw [← Category.assoc, h.pullback_i, ← productPushData.i_map]
  let pullbackMap : pullPush.middle ⟶ productPush.middle :=
    pullPushData.isPushout.desc
      (h.pullbackMap ≫ productPushData.middleMap)
      productPush.i
      pullbackMap_condition
  have pullbackMap_inl :
      pullPushData.middleMap ≫ pullbackMap =
        h.pullbackMap ≫ productPushData.middleMap := by
    simp [pullbackMap]
  have pullbackMap_inr : pullPush.i ≫ pullbackMap = productPush.i := by
    simp [pullbackMap]
  have pushoutMap_condition :
      h.pullbackExtension.i ≫ (h.pushoutMap ≫ finalPushData.middleMap) =
        ff ≫ (biprodCodiag Y' ≫ finalPush.i) := by
    calc
      h.pullbackExtension.i ≫ (h.pushoutMap ≫ finalPushData.middleMap) =
          (h.pullbackExtension.i ≫ h.pushoutMap) ≫ finalPushData.middleMap := by
            rw [Category.assoc]
      _ = (biprodCodiag Y ≫ h.pushoutExtension.i) ≫
            finalPushData.middleMap := by
            rw [← h.pushout_i]
      _ = biprodCodiag Y ≫
            (h.pushoutExtension.i ≫ finalPushData.middleMap) := by
            rw [Category.assoc]
      _ = biprodCodiag Y ≫ (f ≫ finalPush.i) := by
            rw [← finalPushData.i_map]
      _ = (biprodCodiag Y ≫ f) ≫ finalPush.i := by
            rw [Category.assoc]
      _ = (ff ≫ biprodCodiag Y') ≫ finalPush.i := by
            rw [h_codiag_map]
      _ = ff ≫ (biprodCodiag Y' ≫ finalPush.i) := by
            rw [Category.assoc]
  let pushoutMap : pullPush.middle ⟶ finalPush.middle :=
    pullPushData.isPushout.desc
      (h.pushoutMap ≫ finalPushData.middleMap)
      (biprodCodiag Y' ≫ finalPush.i)
      pushoutMap_condition
  have pushoutMap_inl :
      pullPushData.middleMap ≫ pushoutMap =
        h.pushoutMap ≫ finalPushData.middleMap := by
    simp [pushoutMap]
  have pushoutMap_inr : pullPush.i ≫ pushoutMap = biprodCodiag Y' ≫ finalPush.i := by
    simp [pushoutMap]
  refine
    { productExtension := productPush
      productFst := productFst
      productSnd := productSnd
      product_i_fst := productFst_inr
      product_i_snd := productSnd_inr
      product_p_fst := ?_
      product_p_snd := ?_
      pullbackExtension := pullPush
      pullbackMap := pullbackMap
      pullback_i := pullbackMap_inr
      pullback_p := ?_
      pushoutExtension := finalPush
      pushoutMap := pushoutMap
      pushout_i := pushoutMap_inr.symm
      pushout_p := ?_
      sumIso := shortExactExtensionPushoutIso f h.sumIso }
  · apply productPushData.isPushout.hom_ext
    · calc
        productPushData.middleMap ≫
            (productFst ≫ (shortExactExtensionPushout e₁ f).p) =
            (productPushData.middleMap ≫ productFst) ≫
              (shortExactExtensionPushout e₁ f).p := by
              rw [Category.assoc]
        _ = (h.productFst ≫ e₁PushData.middleMap) ≫
              (shortExactExtensionPushout e₁ f).p := by
              rw [productFst_inl]
        _ = h.productFst ≫
              (e₁PushData.middleMap ≫ (shortExactExtensionPushout e₁ f).p) := by
              rw [Category.assoc]
        _ = h.productFst ≫ e₁.p := by
              rw [e₁PushData.map_p]
        _ = h.productExtension.p ≫ biprod.fst := h.product_p_fst
        _ = (productPushData.middleMap ≫ productPush.p) ≫ biprod.fst := by
              rw [productPushData.map_p]
        _ = productPushData.middleMap ≫ (productPush.p ≫ biprod.fst) := by
              rw [Category.assoc]
    · calc
        productPush.i ≫ (productFst ≫ (shortExactExtensionPushout e₁ f).p) =
            (productPush.i ≫ productFst) ≫
              (shortExactExtensionPushout e₁ f).p := by
              rw [Category.assoc]
        _ = (biprod.fst ≫ (shortExactExtensionPushout e₁ f).i) ≫
              (shortExactExtensionPushout e₁ f).p := by
              rw [productFst_inr]
        _ = biprod.fst ≫
              ((shortExactExtensionPushout e₁ f).i ≫
                (shortExactExtensionPushout e₁ f).p) := by
              rw [Category.assoc]
        _ = 0 := by
              rw [(shortExactExtensionPushout e₁ f).zero, comp_zero]
        _ = productPush.i ≫ (productPush.p ≫ biprod.fst) := by
              rw [← Category.assoc, productPush.zero, zero_comp]
  · apply productPushData.isPushout.hom_ext
    · calc
        productPushData.middleMap ≫
            (productSnd ≫ (shortExactExtensionPushout e₂ f).p) =
            (productPushData.middleMap ≫ productSnd) ≫
              (shortExactExtensionPushout e₂ f).p := by
              rw [Category.assoc]
        _ = (h.productSnd ≫ e₂PushData.middleMap) ≫
              (shortExactExtensionPushout e₂ f).p := by
              rw [productSnd_inl]
        _ = h.productSnd ≫
              (e₂PushData.middleMap ≫ (shortExactExtensionPushout e₂ f).p) := by
              rw [Category.assoc]
        _ = h.productSnd ≫ e₂.p := by
              rw [e₂PushData.map_p]
        _ = h.productExtension.p ≫ biprod.snd := h.product_p_snd
        _ = (productPushData.middleMap ≫ productPush.p) ≫ biprod.snd := by
              rw [productPushData.map_p]
        _ = productPushData.middleMap ≫ (productPush.p ≫ biprod.snd) := by
              rw [Category.assoc]
    · calc
        productPush.i ≫ (productSnd ≫ (shortExactExtensionPushout e₂ f).p) =
            (productPush.i ≫ productSnd) ≫
              (shortExactExtensionPushout e₂ f).p := by
              rw [Category.assoc]
        _ = (biprod.snd ≫ (shortExactExtensionPushout e₂ f).i) ≫
              (shortExactExtensionPushout e₂ f).p := by
              rw [productSnd_inr]
        _ = biprod.snd ≫
              ((shortExactExtensionPushout e₂ f).i ≫
                (shortExactExtensionPushout e₂ f).p) := by
              rw [Category.assoc]
        _ = 0 := by
              rw [(shortExactExtensionPushout e₂ f).zero, comp_zero]
        _ = productPush.i ≫ (productPush.p ≫ biprod.snd) := by
              rw [← Category.assoc, productPush.zero, zero_comp]
  · apply pullPushData.isPushout.hom_ext
    · calc
        pullPushData.middleMap ≫ (pullbackMap ≫ productPush.p) =
            (pullPushData.middleMap ≫ pullbackMap) ≫ productPush.p := by
              rw [Category.assoc]
        _ = (h.pullbackMap ≫ productPushData.middleMap) ≫ productPush.p := by
              rw [pullbackMap_inl]
        _ = h.pullbackMap ≫ (productPushData.middleMap ≫ productPush.p) := by
              rw [Category.assoc]
        _ = h.pullbackMap ≫ h.productExtension.p := by
              rw [productPushData.map_p]
        _ = h.pullbackExtension.p ≫ biprodDiag X := h.pullback_p
        _ = (pullPushData.middleMap ≫ pullPush.p) ≫ biprodDiag X := by
              rw [pullPushData.map_p]
        _ = pullPushData.middleMap ≫ (pullPush.p ≫ biprodDiag X) := by
              rw [Category.assoc]
    · calc
        pullPush.i ≫ (pullbackMap ≫ productPush.p) =
            (pullPush.i ≫ pullbackMap) ≫ productPush.p := by
              rw [Category.assoc]
        _ = productPush.i ≫ productPush.p := by
              rw [pullbackMap_inr]
        _ = 0 := productPush.zero
        _ = pullPush.i ≫ (pullPush.p ≫ biprodDiag X) := by
              rw [← Category.assoc, pullPush.zero, zero_comp]
  · apply pullPushData.isPushout.hom_ext
    · calc
        pullPushData.middleMap ≫ (pushoutMap ≫ finalPush.p) =
            (pullPushData.middleMap ≫ pushoutMap) ≫ finalPush.p := by
              rw [Category.assoc]
        _ = (h.pushoutMap ≫ finalPushData.middleMap) ≫ finalPush.p := by
              rw [pushoutMap_inl]
        _ = h.pushoutMap ≫ (finalPushData.middleMap ≫ finalPush.p) := by
              rw [Category.assoc]
        _ = h.pushoutMap ≫ h.pushoutExtension.p := by
              rw [finalPushData.map_p]
        _ = h.pullbackExtension.p := h.pushout_p
        _ = pullPushData.middleMap ≫ pullPush.p := by
              rw [pullPushData.map_p]
    · calc
        pullPush.i ≫ (pushoutMap ≫ finalPush.p) =
            (pullPush.i ≫ pushoutMap) ≫ finalPush.p := by
              rw [Category.assoc]
        _ = (biprodCodiag Y' ≫ finalPush.i) ≫ finalPush.p := by
              rw [pushoutMap_inr]
        _ = biprodCodiag Y' ≫ (finalPush.i ≫ finalPush.p) := by
              rw [Category.assoc]
        _ = 0 := by
              rw [finalPush.zero, comp_zero]
        _ = pullPush.i ≫ pullPush.p := by
              rw [pullPush.zero]

/-- Pulling back a one-fold Baer-sum diagram preserves the Baer-sum diagram. -/
noncomputable def shortExactExtensionPullbackBaerSumData
    {X X' Y : MetrizableLCA.{u}}
    [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X'] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension (C := MetrizableLCA.{u}) X Y}
    (f : X' ⟶ X) (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
    ShortExactExtension.BaerSumData
      (shortExactExtensionPullback e₁ f)
      (shortExactExtensionPullback e₂ f)
      (shortExactExtensionPullback sum f) := by
  let ff : X' ⊞ X' ⟶ X ⊞ X := biprod.map f f
  let productPull := shortExactExtensionPullback h.productExtension ff
  let productPullData := shortExactExtensionPullbackData h.productExtension ff
  let e₁PullData := shortExactExtensionPullbackData e₁ f
  let e₂PullData := shortExactExtensionPullbackData e₂ f
  let stagePull := shortExactExtensionPullback h.pullbackExtension f
  let stagePullData := shortExactExtensionPullbackData h.pullbackExtension f
  let finalPull := shortExactExtensionPullback h.pushoutExtension f
  let finalPullData := shortExactExtensionPullbackData h.pushoutExtension f
  have h_diag_map : biprodDiag X' ≫ ff = f ≫ biprodDiag X := by
    apply biprod.hom_ext
    · simp [ff, biprodDiag, Category.assoc]
    · simp [ff, biprodDiag, Category.assoc]
  have productFst_condition :
      (productPullData.middleMap ≫ h.productFst) ≫ e₁.p =
        (productPull.p ≫ biprod.fst) ≫ f := by
    calc
      (productPullData.middleMap ≫ h.productFst) ≫ e₁.p =
          productPullData.middleMap ≫ (h.productFst ≫ e₁.p) := by
            rw [Category.assoc]
      _ = productPullData.middleMap ≫ (h.productExtension.p ≫ biprod.fst) := by
            rw [h.product_p_fst]
      _ = (productPullData.middleMap ≫ h.productExtension.p) ≫ biprod.fst := by
            rw [Category.assoc]
      _ = (productPull.p ≫ ff) ≫ biprod.fst := by
            rw [productPullData.map_p]
      _ = productPull.p ≫ (ff ≫ biprod.fst) := by
            rw [Category.assoc]
      _ = productPull.p ≫ (biprod.fst ≫ f) := by
            rw [biprod.map_fst]
      _ = (productPull.p ≫ biprod.fst) ≫ f := by
            rw [Category.assoc]
  have productSnd_condition :
      (productPullData.middleMap ≫ h.productSnd) ≫ e₂.p =
        (productPull.p ≫ biprod.snd) ≫ f := by
    calc
      (productPullData.middleMap ≫ h.productSnd) ≫ e₂.p =
          productPullData.middleMap ≫ (h.productSnd ≫ e₂.p) := by
            rw [Category.assoc]
      _ = productPullData.middleMap ≫ (h.productExtension.p ≫ biprod.snd) := by
            rw [h.product_p_snd]
      _ = (productPullData.middleMap ≫ h.productExtension.p) ≫ biprod.snd := by
            rw [Category.assoc]
      _ = (productPull.p ≫ ff) ≫ biprod.snd := by
            rw [productPullData.map_p]
      _ = productPull.p ≫ (ff ≫ biprod.snd) := by
            rw [Category.assoc]
      _ = productPull.p ≫ (biprod.snd ≫ f) := by
            rw [biprod.map_snd]
      _ = (productPull.p ≫ biprod.snd) ≫ f := by
            rw [Category.assoc]
  let productFst : productPull.middle ⟶ (shortExactExtensionPullback e₁ f).middle :=
    e₁PullData.isPullback.lift
      (productPullData.middleMap ≫ h.productFst)
      (productPull.p ≫ biprod.fst)
      productFst_condition
  let productSnd : productPull.middle ⟶ (shortExactExtensionPullback e₂ f).middle :=
    e₂PullData.isPullback.lift
      (productPullData.middleMap ≫ h.productSnd)
      (productPull.p ≫ biprod.snd)
      productSnd_condition
  have productFst_middle :
      productFst ≫ e₁PullData.middleMap =
        productPullData.middleMap ≫ h.productFst := by
    simp [productFst]
  have productFst_p :
      productFst ≫ (shortExactExtensionPullback e₁ f).p =
        productPull.p ≫ biprod.fst := by
    simp [productFst]
  have productSnd_middle :
      productSnd ≫ e₂PullData.middleMap =
        productPullData.middleMap ≫ h.productSnd := by
    simp [productSnd]
  have productSnd_p :
      productSnd ≫ (shortExactExtensionPullback e₂ f).p =
        productPull.p ≫ biprod.snd := by
    simp [productSnd]
  have productFst_i :
      productPull.i ≫ productFst =
        biprod.fst ≫ (shortExactExtensionPullback e₁ f).i := by
    apply e₁PullData.isPullback.hom_ext
    · calc
        (productPull.i ≫ productFst) ≫ e₁PullData.middleMap =
            productPull.i ≫ (productFst ≫ e₁PullData.middleMap) := by
              rw [Category.assoc]
        _ = productPull.i ≫ (productPullData.middleMap ≫ h.productFst) := by
              rw [productFst_middle]
        _ = (productPull.i ≫ productPullData.middleMap) ≫ h.productFst := by
              rw [Category.assoc]
        _ = h.productExtension.i ≫ h.productFst := by
              rw [productPullData.i_map]
        _ = biprod.fst ≫ e₁.i := h.product_i_fst
        _ = biprod.fst ≫
              ((shortExactExtensionPullback e₁ f).i ≫ e₁PullData.middleMap) := by
              rw [← e₁PullData.i_map]
        _ = (biprod.fst ≫ (shortExactExtensionPullback e₁ f).i) ≫
              e₁PullData.middleMap := by
              rw [Category.assoc]
    · calc
        (productPull.i ≫ productFst) ≫ (shortExactExtensionPullback e₁ f).p =
            productPull.i ≫
              (productFst ≫ (shortExactExtensionPullback e₁ f).p) := by
              rw [Category.assoc]
        _ = productPull.i ≫ (productPull.p ≫ biprod.fst) := by
              rw [productFst_p]
        _ = 0 := by
              rw [← Category.assoc, productPull.zero, zero_comp]
        _ = (biprod.fst ≫ (shortExactExtensionPullback e₁ f).i) ≫
              (shortExactExtensionPullback e₁ f).p := by
              rw [Category.assoc, (shortExactExtensionPullback e₁ f).zero, comp_zero]
  have productSnd_i :
      productPull.i ≫ productSnd =
        biprod.snd ≫ (shortExactExtensionPullback e₂ f).i := by
    apply e₂PullData.isPullback.hom_ext
    · calc
        (productPull.i ≫ productSnd) ≫ e₂PullData.middleMap =
            productPull.i ≫ (productSnd ≫ e₂PullData.middleMap) := by
              rw [Category.assoc]
        _ = productPull.i ≫ (productPullData.middleMap ≫ h.productSnd) := by
              rw [productSnd_middle]
        _ = (productPull.i ≫ productPullData.middleMap) ≫ h.productSnd := by
              rw [Category.assoc]
        _ = h.productExtension.i ≫ h.productSnd := by
              rw [productPullData.i_map]
        _ = biprod.snd ≫ e₂.i := h.product_i_snd
        _ = biprod.snd ≫
              ((shortExactExtensionPullback e₂ f).i ≫ e₂PullData.middleMap) := by
              rw [← e₂PullData.i_map]
        _ = (biprod.snd ≫ (shortExactExtensionPullback e₂ f).i) ≫
              e₂PullData.middleMap := by
              rw [Category.assoc]
    · calc
        (productPull.i ≫ productSnd) ≫ (shortExactExtensionPullback e₂ f).p =
            productPull.i ≫
              (productSnd ≫ (shortExactExtensionPullback e₂ f).p) := by
              rw [Category.assoc]
        _ = productPull.i ≫ (productPull.p ≫ biprod.snd) := by
              rw [productSnd_p]
        _ = 0 := by
              rw [← Category.assoc, productPull.zero, zero_comp]
        _ = (biprod.snd ≫ (shortExactExtensionPullback e₂ f).i) ≫
              (shortExactExtensionPullback e₂ f).p := by
              rw [Category.assoc, (shortExactExtensionPullback e₂ f).zero, comp_zero]
  have pullbackMap_condition :
      (stagePullData.middleMap ≫ h.pullbackMap) ≫ h.productExtension.p =
        (stagePull.p ≫ biprodDiag X') ≫ ff := by
    calc
      (stagePullData.middleMap ≫ h.pullbackMap) ≫ h.productExtension.p =
          stagePullData.middleMap ≫ (h.pullbackMap ≫ h.productExtension.p) := by
            rw [Category.assoc]
      _ = stagePullData.middleMap ≫ (h.pullbackExtension.p ≫ biprodDiag X) := by
            rw [h.pullback_p]
      _ = (stagePullData.middleMap ≫ h.pullbackExtension.p) ≫ biprodDiag X := by
            rw [Category.assoc]
      _ = (stagePull.p ≫ f) ≫ biprodDiag X := by
            rw [stagePullData.map_p]
      _ = stagePull.p ≫ (f ≫ biprodDiag X) := by
            rw [Category.assoc]
      _ = stagePull.p ≫ (biprodDiag X' ≫ ff) := by
            rw [h_diag_map]
      _ = (stagePull.p ≫ biprodDiag X') ≫ ff := by
            rw [Category.assoc]
  let pullbackMap : stagePull.middle ⟶ productPull.middle :=
    productPullData.isPullback.lift
      (stagePullData.middleMap ≫ h.pullbackMap)
      (stagePull.p ≫ biprodDiag X')
      pullbackMap_condition
  have pullbackMap_middle :
      pullbackMap ≫ productPullData.middleMap =
        stagePullData.middleMap ≫ h.pullbackMap := by
    simp [pullbackMap]
  have pullbackMap_p :
      pullbackMap ≫ productPull.p = stagePull.p ≫ biprodDiag X' := by
    change productPullData.isPullback.lift
        (stagePullData.middleMap ≫ h.pullbackMap)
        (stagePull.p ≫ biprodDiag X') pullbackMap_condition ≫
        productPull.p =
      stagePull.p ≫ biprodDiag X'
    exact productPullData.isPullback.lift_snd
      (stagePullData.middleMap ≫ h.pullbackMap)
      (stagePull.p ≫ biprodDiag X') pullbackMap_condition
  have pullbackMap_i : stagePull.i ≫ pullbackMap = productPull.i := by
    apply productPullData.isPullback.hom_ext
    · calc
        (stagePull.i ≫ pullbackMap) ≫ productPullData.middleMap =
            stagePull.i ≫ (pullbackMap ≫ productPullData.middleMap) := by
              rw [Category.assoc]
        _ = stagePull.i ≫ (stagePullData.middleMap ≫ h.pullbackMap) := by
              rw [pullbackMap_middle]
        _ = (stagePull.i ≫ stagePullData.middleMap) ≫ h.pullbackMap := by
              rw [Category.assoc]
        _ = h.pullbackExtension.i ≫ h.pullbackMap := by
              rw [stagePullData.i_map]
        _ = h.productExtension.i := h.pullback_i
        _ = productPull.i ≫ productPullData.middleMap := by
              rw [productPullData.i_map]
    · calc
        (stagePull.i ≫ pullbackMap) ≫ productPull.p =
            stagePull.i ≫ (pullbackMap ≫ productPull.p) := by
              rw [Category.assoc]
        _ = stagePull.i ≫ (stagePull.p ≫ biprodDiag X') := by
              rw [pullbackMap_p]
        _ = 0 := by
              rw [← Category.assoc, stagePull.zero, zero_comp]
        _ = productPull.i ≫ productPull.p := productPull.zero.symm
  have pushoutMap_condition :
      (stagePullData.middleMap ≫ h.pushoutMap) ≫ h.pushoutExtension.p =
        stagePull.p ≫ f := by
    calc
      (stagePullData.middleMap ≫ h.pushoutMap) ≫ h.pushoutExtension.p =
          stagePullData.middleMap ≫ (h.pushoutMap ≫ h.pushoutExtension.p) := by
            rw [Category.assoc]
      _ = stagePullData.middleMap ≫ h.pullbackExtension.p := by
            rw [h.pushout_p]
      _ = stagePull.p ≫ f := stagePullData.map_p
  let pushoutMap : stagePull.middle ⟶ finalPull.middle :=
    finalPullData.isPullback.lift
      (stagePullData.middleMap ≫ h.pushoutMap)
      stagePull.p
      pushoutMap_condition
  have pushoutMap_middle :
      pushoutMap ≫ finalPullData.middleMap =
        stagePullData.middleMap ≫ h.pushoutMap := by
    simp [pushoutMap]
  have pushoutMap_p : pushoutMap ≫ finalPull.p = stagePull.p := by
    change finalPullData.isPullback.lift
        (stagePullData.middleMap ≫ h.pushoutMap)
        stagePull.p pushoutMap_condition ≫ finalPull.p =
      stagePull.p
    exact finalPullData.isPullback.lift_snd
      (stagePullData.middleMap ≫ h.pushoutMap)
      stagePull.p pushoutMap_condition
  have pushoutMap_i : biprodCodiag Y ≫ finalPull.i = stagePull.i ≫ pushoutMap := by
    apply finalPullData.isPullback.hom_ext
    · calc
        (biprodCodiag Y ≫ finalPull.i) ≫ finalPullData.middleMap =
            biprodCodiag Y ≫ (finalPull.i ≫ finalPullData.middleMap) := by
              rw [Category.assoc]
        _ = biprodCodiag Y ≫ h.pushoutExtension.i := by
              rw [finalPullData.i_map]
        _ = h.pullbackExtension.i ≫ h.pushoutMap := h.pushout_i
        _ = (stagePull.i ≫ stagePullData.middleMap) ≫ h.pushoutMap := by
              rw [stagePullData.i_map]
        _ = stagePull.i ≫ (stagePullData.middleMap ≫ h.pushoutMap) := by
              rw [Category.assoc]
        _ = stagePull.i ≫ (pushoutMap ≫ finalPullData.middleMap) := by
              rw [pushoutMap_middle]
        _ = (stagePull.i ≫ pushoutMap) ≫ finalPullData.middleMap := by
              rw [Category.assoc]
    · calc
        (biprodCodiag Y ≫ finalPull.i) ≫ finalPull.p =
            biprodCodiag Y ≫ (finalPull.i ≫ finalPull.p) := by
              rw [Category.assoc]
        _ = 0 := by
              rw [finalPull.zero, comp_zero]
        _ = stagePull.i ≫ stagePull.p := stagePull.zero.symm
        _ = (stagePull.i ≫ pushoutMap) ≫ finalPull.p := by
              rw [Category.assoc, pushoutMap_p]
  refine
    { productExtension := productPull
      productFst := productFst
      productSnd := productSnd
      product_i_fst := productFst_i
      product_i_snd := productSnd_i
      product_p_fst := productFst_p
      product_p_snd := productSnd_p
      pullbackExtension := stagePull
      pullbackMap := pullbackMap
      pullback_i := pullbackMap_i
      pullback_p := pullbackMap_p
      pushoutExtension := finalPull
      pushoutMap := pushoutMap
      pushout_i := pushoutMap_i
      pushout_p := pushoutMap_p
      sumIso := shortExactExtensionPullbackIso f h.sumIso }

end MetrizableLCA

/-- A finite Yoneda extension chain from `X` to `Y`.

The successor constructor prepends a one-fold extension
`0 ⟶ Z ⟶ E ⟶ X ⟶ 0` to an `n`-fold extension from `Z` to `Y`.
-/
inductive YonedaExtension : C → C → ℕ → Type (max u v)
  | ofHom {X Y : C} (f : X ⟶ Y) : YonedaExtension X Y 0
| cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      (tail : YonedaExtension Z Y n) : YonedaExtension X Y (n + 1)

namespace ShortExactExtension

/-- The one-fold Yoneda extension chain represented by a short exact extension. -/
def toYonedaExtension {X Y : C} (e : ShortExactExtension X Y) : YonedaExtension X Y 1 :=
  YonedaExtension.cons e (YonedaExtension.ofHom (𝟙 Y))

end ShortExactExtension

namespace YonedaExtension

/-- Splice a one-fold extension on the left of a positive-degree Yoneda chain. -/
def consLeftMap {X Y Z : C} (e : ShortExactExtension X Y) (n : ℕ) :
    YonedaExtension Y Z (n + 1) → YonedaExtension X Z ((n + 1) + 1) :=
  fun a => YonedaExtension.cons e a

/-- The head one-fold extension of a positive-degree Yoneda chain. -/
def headExtension :
    {X Y : C} → {n : ℕ} → YonedaExtension X Y (n + 1) →
      Σ Z : C, ShortExactExtension X Z
  | _, _, _, YonedaExtension.cons e _ => ⟨_, e⟩

/-- The head left map of a positive-degree Yoneda chain is an inflation. -/
theorem head_inflation_i {X Y : C} {n : ℕ} (a : YonedaExtension X Y (n + 1)) :
    QuillenExactCategory.inflation (headExtension a).2.i :=
  (headExtension a).2.inflation_i

/-- The head right map of a positive-degree Yoneda chain is a deflation. -/
theorem head_deflation_p {X Y : C} {n : ℕ} (a : YonedaExtension X Y (n + 1)) :
    QuillenExactCategory.deflation (headExtension a).2.p :=
  (headExtension a).2.deflation_p

/-- Pull back the head one-fold extension using a supplied pullback operation. -/
def pullbackHeadWith {X X' Y : C} (_f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z) :
    {n : ℕ} → YonedaExtension X Y (n + 1) → YonedaExtension X' Y (n + 1)
  | _, YonedaExtension.cons e tail => YonedaExtension.cons (pull e) tail

/-- Compose a degree-zero hom onto the right end of a positive Yoneda chain. -/
def composeTailHom {X Y Y' : C} (f : Y ⟶ Y') :
    {n : ℕ} → YonedaExtension X Y (n + 1) → YonedaExtension X Y' (n + 1)
  | 0, YonedaExtension.cons e (YonedaExtension.ofHom g) =>
      YonedaExtension.cons e (YonedaExtension.ofHom (g ≫ f))
  | n + 1, YonedaExtension.cons e tail =>
      YonedaExtension.cons e (composeTailHom f tail)

/-- Normalize right composition by recursively pushing out the tail extension. -/
def pushoutTailWith {X Y Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y') :
    {n : ℕ} → YonedaExtension X Y (n + 1) → YonedaExtension X Y' (n + 1)
  | 0, YonedaExtension.cons e (YonedaExtension.ofHom g) =>
      (push e (g ≫ f)).toYonedaExtension
  | n + 1, YonedaExtension.cons e tail =>
      YonedaExtension.cons e (pushoutTailWith f push tail)

/-- The chain relation generated by hom equality and termwise isomorphism of extensions. -/
inductive Rel :
    {X Y : C} → {n : ℕ} → YonedaExtension X Y n → YonedaExtension X Y n → Prop
  | ofHom {X Y : C} {f g : X ⟶ Y} (h : f = g) :
      Rel (YonedaExtension.ofHom f) (YonedaExtension.ofHom g)
  | cons {X Y Z : C} {n : ℕ} {e e' : ShortExactExtension X Z}
      {tail tail' : YonedaExtension Z Y n}
      (he : ShortExactExtension.Iso e e') (ht : Rel tail tail') :
      Rel (YonedaExtension.cons e tail) (YonedaExtension.cons e' tail')

/-- Reflexivity for the termwise Yoneda-chain relation. -/
def Rel.refl : {X Y : C} → {n : ℕ} → (a : YonedaExtension X Y n) → Rel a a
  | _, _, 0, YonedaExtension.ofHom _ => Rel.ofHom rfl
  | _, _, _ + 1, YonedaExtension.cons e tail =>
      Rel.cons (ShortExactExtension.Iso.refl e) (Rel.refl tail)

/-- Tail hom composition preserves termwise relations of positive chains. -/
def Rel.composeTailHom {X Y Y' : C} (f : Y ⟶ Y') :
    {n : ℕ} → {a b : YonedaExtension X Y (n + 1)} → Rel a b →
      Rel (YonedaExtension.composeTailHom f a) (YonedaExtension.composeTailHom f b)
  | 0, YonedaExtension.cons e (YonedaExtension.ofHom g),
      YonedaExtension.cons e' (YonedaExtension.ofHom g'), Rel.cons he (Rel.ofHom h) => by
      refine Rel.cons he (Rel.ofHom ?_)
      rw [h]
  | n + 1, YonedaExtension.cons e tail, YonedaExtension.cons e' tail',
      Rel.cons he htail =>
      Rel.cons he (Rel.composeTailHom f htail)

/-- Head pullback preserves termwise relations when one-fold pullback preserves isomorphisms. -/
def Rel.pullbackHeadWith {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → (e : ShortExactExtension X Z) → ShortExactExtension X' Z)
    (pullIso : ∀ {Z : C} {e e' : ShortExactExtension X Z},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull e) (pull e')) :
    {n : ℕ} → {a b : YonedaExtension X Y (n + 1)} → Rel a b →
      Rel (YonedaExtension.pullbackHeadWith f pull a)
        (YonedaExtension.pullbackHeadWith f pull b)
  | _, _, _, Rel.cons he htail =>
      Rel.cons (pullIso he) htail

/-- Recursive isomorphism of extension chains, allowing isomorphic intermediate objects. -/
inductive RelIso :
    {X X' Y : C} → (α : X ≅ X') → {n : ℕ} →
      YonedaExtension X Y n → YonedaExtension X' Y n → Prop
  | ofHom {X X' Y : C} (α : X ≅ X') {f : X ⟶ Y} {g : X' ⟶ Y}
      (h : f = α.hom ≫ g) :
      RelIso α (YonedaExtension.ofHom f) (YonedaExtension.ofHom g)
  | cons {X X' Y Z Z' : C} {n : ℕ} {α : X ≅ X'} {β : Z ≅ Z'}
      {e : ShortExactExtension X Z} {e' : ShortExactExtension X' Z'}
      {tail : YonedaExtension Z Y n} {tail' : YonedaExtension Z' Y n}
      (he : ShortExactExtension.IsoBetween α β e e') (ht : RelIso β tail tail') :
      RelIso α (YonedaExtension.cons e tail) (YonedaExtension.cons e' tail')

/-- Reflexivity for recursive chain isomorphism. -/
def RelIso.refl : {X Y : C} → {n : ℕ} → (a : YonedaExtension X Y n) →
    RelIso (CategoryTheory.Iso.refl X) a a
  | _, _, 0, YonedaExtension.ofHom _ => RelIso.ofHom _ (by simp)
  | _, _, _ + 1, YonedaExtension.cons e tail =>
      RelIso.cons (ShortExactExtension.IsoBetween.refl e) (RelIso.refl tail)

/-- Tail hom composition preserves recursive isomorphism of positive chains. -/
def RelIso.composeTailHom {X X' Y Y' : C} {α : X ≅ X'} (f : Y ⟶ Y') :
    {n : ℕ} → {a : YonedaExtension X Y (n + 1)} →
      {b : YonedaExtension X' Y (n + 1)} → RelIso α a b →
        RelIso α (YonedaExtension.composeTailHom f a) (YonedaExtension.composeTailHom f b)
  | 0, YonedaExtension.cons e (YonedaExtension.ofHom g),
      YonedaExtension.cons e' (YonedaExtension.ofHom g'), RelIso.cons he htail => by
      cases htail with
      | ofHom β h =>
          refine RelIso.cons he (RelIso.ofHom _ ?_)
          rw [h, Category.assoc]
  | n + 1, YonedaExtension.cons e tail, YonedaExtension.cons e' tail',
      RelIso.cons he htail =>
      RelIso.cons he (RelIso.composeTailHom f htail)

/--
Head pullback preserves recursive chain isomorphisms when one-fold pullback
preserves `IsoBetween` over identity quotient endpoints.
-/
def RelIso.pullbackHeadWith {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → (e : ShortExactExtension X Z) → ShortExactExtension X' Z)
    (pullIsoBetween :
      ∀ {Z Z' : C} {β : Z ≅ Z'} {e : ShortExactExtension X Z}
        {e' : ShortExactExtension X Z'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X') β (pull e) (pull e')) :
    {n : ℕ} → {a b : YonedaExtension X Y (n + 1)} →
      RelIso (CategoryTheory.Iso.refl X) a b →
        RelIso (CategoryTheory.Iso.refl X')
          (YonedaExtension.pullbackHeadWith f pull a)
          (YonedaExtension.pullbackHeadWith f pull b)
  | _, _, _, RelIso.cons he htail =>
      RelIso.cons (pullIsoBetween he) htail

/-- Witnessed Baer sums of positive-degree extension chains. -/
inductive BaerSumData :
    {X Y : C} → {n : ℕ} →
      YonedaExtension X Y (n + 1) →
      YonedaExtension X Y (n + 1) →
      YonedaExtension X Y (n + 1) → Type (max u v)
  | one {X Y : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
      {e₁ e₂ sum : ShortExactExtension X Y}
      (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
      BaerSumData e₁.toYonedaExtension e₂.toYonedaExtension sum.toYonedaExtension
  | head {X Y Z : C} {n : ℕ} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
      {e₁ e₂ sum : ShortExactExtension X Y}
      (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
      (tail : YonedaExtension Y Z (n + 1)) :
      BaerSumData (YonedaExtension.cons e₁ tail) (YonedaExtension.cons e₂ tail)
        (YonedaExtension.cons sum tail)
  | cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      {a b sum : YonedaExtension Z Y (n + 1)}
      (h : BaerSumData a b sum) :
      BaerSumData (YonedaExtension.cons e a) (YonedaExtension.cons e b)
        (YonedaExtension.cons e sum)

/-- Positive-degree extension chains whose rightmost one-fold extension is split. -/
inductive RightSplitData :
    {X Y : C} → {n : ℕ} → YonedaExtension X Y (n + 1) → Type (max u v)
  | one {X Y : C} (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting) :
      RightSplitData e.toYonedaExtension
  | cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      {tail : YonedaExtension Z Y (n + 1)}
      (h : RightSplitData tail) :
      RightSplitData (YonedaExtension.cons e tail)

/-- Positive-degree extension chains containing a split one-fold factor. -/
inductive SplitFactorData :
    {X Y : C} → {n : ℕ} → YonedaExtension X Y (n + 1) → Type (max u v)
  | head {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      (s : e.shortComplex.Splitting) (tail : YonedaExtension Z Y n) :
      SplitFactorData (YonedaExtension.cons e tail)
  | cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      {tail : YonedaExtension Z Y (n + 1)}
      (h : SplitFactorData tail) :
      SplitFactorData (YonedaExtension.cons e tail)

/-- A chain whose rightmost factor is split also contains a split factor. -/
def RightSplitData.toSplitFactorData :
    {X Y : C} → {n : ℕ} → {a : YonedaExtension X Y (n + 1)} →
      RightSplitData a → SplitFactorData a
  | _, _, 0, _, RightSplitData.one e s =>
      SplitFactorData.head e s (YonedaExtension.ofHom (𝟙 _))
  | _, _, _ + 1, _, RightSplitData.cons e h =>
      SplitFactorData.cons e h.toSplitFactorData

/-- Data reducing a degree-zero hom tail by pushing out the preceding extension. -/
inductive HomTailData :
    {X Y : C} → {n : ℕ} →
      YonedaExtension X Y (n + 1) →
      YonedaExtension X Y (n + 1) → Type (max u v)
  | one {X Y Y' : C} (e : ShortExactExtension X Y) (f : Y ⟶ Y')
      {out : ShortExactExtension X Y'}
      (h : ShortExactExtension.PushoutData e f out) :
      HomTailData (YonedaExtension.cons e (YonedaExtension.ofHom f)) out.toYonedaExtension
  | cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      {tail tail' : YonedaExtension Z Y (n + 1)}
      (h : HomTailData tail tail') :
      HomTailData (YonedaExtension.cons e tail) (YonedaExtension.cons e tail')

/-- Data describing the action of a degree-zero hom on the head of a positive chain. -/
inductive HomHeadData {X X' : C} (f : X' ⟶ X) :
    {Y : C} → {n : ℕ} →
      YonedaExtension X Y (n + 1) →
      YonedaExtension X' Y (n + 1) → Type (max u v)
  | cons {Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      {out : ShortExactExtension X' Z}
      (h : ShortExactExtension.PullbackData e f out)
      (tail : YonedaExtension Z Y n) :
      HomHeadData f (YonedaExtension.cons e tail) (YonedaExtension.cons out tail)

/-- Supplied pullback data witnesses the induced head action on a positive chain. -/
def pullbackHeadWithData {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → (e : ShortExactExtension X Z) → ShortExactExtension X' Z)
    (h : ∀ {Z : C} (e : ShortExactExtension X Z),
      ShortExactExtension.PullbackData e f (pull e)) :
    {n : ℕ} → (a : YonedaExtension X Y (n + 1)) →
      HomHeadData f a (pullbackHeadWith f pull a)
  | _, YonedaExtension.cons e tail => HomHeadData.cons e (h e) tail

/-- Pulling back the head of a chain preserves hom-tail data, provided
one-fold pullbacks preserve the supplied pushout data. -/
def HomTailData.pullbackHeadWith {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullPushoutData :
      ∀ {Z W : C} (e : ShortExactExtension X Z) (g : Z ⟶ W)
        {out : ShortExactExtension X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull e) g (pull out)) :
    {n : ℕ} → {a b : YonedaExtension X Y (n + 1)} →
      HomTailData a b →
        HomTailData (YonedaExtension.pullbackHeadWith f pull a)
          (YonedaExtension.pullbackHeadWith f pull b)
  | _, _, _, HomTailData.one e g h =>
      HomTailData.one (pull e) g (pullPushoutData e g h)
  | _, _, _, HomTailData.cons e h =>
      HomTailData.cons (pull e) h

/--
Pulling back the head of a chain preserves the right-split marker, provided
one-fold pullbacks preserve the chosen splitting.
-/
def RightSplitData.pullbackHeadWith {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → (e : ShortExactExtension X Z) → ShortExactExtension X' Z)
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting) :
    {n : ℕ} → {a : YonedaExtension X Y (n + 1)} →
      RightSplitData a → RightSplitData (YonedaExtension.pullbackHeadWith f pull a)
  | 0, _, RightSplitData.one e s => by
      simpa [ShortExactExtension.toYonedaExtension, YonedaExtension.pullbackHeadWith] using
        RightSplitData.one (pull e) (pullSplit e s)
  | n + 1, _, RightSplitData.cons e h => by
      simpa [YonedaExtension.pullbackHeadWith] using
        RightSplitData.cons (pull e) h

/--
Pulling back the head of a chain preserves the existence of a split factor,
provided one-fold pullbacks preserve the chosen splitting.
-/
def SplitFactorData.pullbackHeadWith {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → (e : ShortExactExtension X Z) → ShortExactExtension X' Z)
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting) :
    {n : ℕ} → {a : YonedaExtension X Y (n + 1)} →
      SplitFactorData a → SplitFactorData (YonedaExtension.pullbackHeadWith f pull a)
  | _, _, SplitFactorData.head e s tail => by
      simpa [YonedaExtension.pullbackHeadWith] using
        SplitFactorData.head (pull e) (pullSplit e s) tail
  | _, _, SplitFactorData.cons e h => by
      simpa [YonedaExtension.pullbackHeadWith] using
        SplitFactorData.cons (pull e) h

/-- Recursive pushout data identifies tail-hom composition with its pushout normal form. -/
def pushoutTailWithData {X Y Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (h : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g)) :
    {n : ℕ} → (a : YonedaExtension X Y (n + 1)) →
      HomTailData (composeTailHom f a) (pushoutTailWith f push a)
  | 0, YonedaExtension.cons e (YonedaExtension.ofHom g) =>
      HomTailData.one e (g ≫ f) (h e (g ≫ f))
  | n + 1, YonedaExtension.cons e tail =>
      HomTailData.cons e (pushoutTailWithData f push h tail)

/--
Pushing out the right end of a chain preserves the right-split marker, provided
one-fold pushouts preserve the chosen splitting.
-/
def RightSplitData.pushoutTailWith {X Y Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting) :
    {n : ℕ} → {a : YonedaExtension X Y (n + 1)} →
      RightSplitData a → RightSplitData (YonedaExtension.pushoutTailWith f push a)
  | 0, _, RightSplitData.one e s => by
      simpa [ShortExactExtension.toYonedaExtension, YonedaExtension.pushoutTailWith,
        Category.id_comp] using
        RightSplitData.one (push e f) (pushSplit e f s)
  | n + 1, _, RightSplitData.cons e h => by
      simpa [YonedaExtension.pushoutTailWith] using
        RightSplitData.cons e (RightSplitData.pushoutTailWith f push pushSplit h)

/--
Pushing out the right end of a chain preserves the existence of a split factor,
provided one-fold pushouts preserve the chosen splitting.
-/
def SplitFactorData.pushoutTailWith {X Y Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting) :
    {n : ℕ} → {a : YonedaExtension X Y (n + 1)} →
      SplitFactorData a → SplitFactorData (YonedaExtension.pushoutTailWith f push a)
  | 0, _, SplitFactorData.head e s (YonedaExtension.ofHom g) => by
      simpa [ShortExactExtension.toYonedaExtension, YonedaExtension.pushoutTailWith] using
        SplitFactorData.head (push e (g ≫ f)) (pushSplit e (g ≫ f) s)
          (YonedaExtension.ofHom (𝟙 Y'))
  | n + 1, _, SplitFactorData.head e s tail => by
      simpa [YonedaExtension.pushoutTailWith] using
        SplitFactorData.head e s (YonedaExtension.pushoutTailWith f push tail)
  | n + 1, _, SplitFactorData.cons e h => by
      simpa [YonedaExtension.pushoutTailWith] using
        SplitFactorData.cons e (SplitFactorData.pushoutTailWith f push pushSplit h)

/-- Positive chains whose factors are all one-fold extensions. -/
inductive PositiveChain : C → C → ℕ → Type (max u v)
  | one {X Y : C} (e : ShortExactExtension X Y) : PositiveChain X Y 0
  | cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      (tail : PositiveChain Z Y n) : PositiveChain X Y (n + 1)

namespace PositiveChain

/-- View a positive one-fold chain as a Yoneda extension chain. -/
def toYonedaExtension :
    {X Y : C} → {n : ℕ} → PositiveChain X Y n → YonedaExtension X Y (n + 1)
  | _, _, 0, one e => e.toYonedaExtension
  | _, _, _ + 1, cons e tail => YonedaExtension.cons e (toYonedaExtension tail)

/-- Splice a positive one-fold chain on the left of a positive Yoneda chain. -/
def consLeftMap :
    {X Y Z : C} → {m n : ℕ} →
      PositiveChain X Y m → YonedaExtension Y Z (n + 1) →
        YonedaExtension X Z ((n + (m + 1)) + 1)
  | _, _, _, 0, _, one e, a => YonedaExtension.cons e a
  | _, _, _, m + 1, n, cons e tail, a => by
      simpa [Nat.add_assoc] using
        YonedaExtension.cons e (consLeftMap (m := m) (n := n) tail a)

/-- The head one-fold extension of a positive chain. -/
def headExtension :
    {X Y : C} → {n : ℕ} → PositiveChain X Y n → Σ Z : C, ShortExactExtension X Z
  | _, _, 0, one e => ⟨_, e⟩
  | _, _, _ + 1, cons e _ => ⟨_, e⟩

/-- The head left map of a positive chain is an inflation. -/
theorem head_inflation_i {X Y : C} {n : ℕ} (p : PositiveChain X Y n) :
    QuillenExactCategory.inflation (headExtension p).2.i :=
  (headExtension p).2.inflation_i

/-- The head right map of a positive chain is a deflation. -/
theorem head_deflation_p {X Y : C} {n : ℕ} (p : PositiveChain X Y n) :
    QuillenExactCategory.deflation (headExtension p).2.p :=
  (headExtension p).2.deflation_p

/-- Positive one-fold chains containing a split factor. -/
inductive SplitFactorData :
    {X Y : C} → {n : ℕ} → PositiveChain X Y n → Type (max u v)
  | one {X Y : C} (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting) :
      SplitFactorData (one e)
  | head {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      (s : e.shortComplex.Splitting) (tail : PositiveChain Z Y n) :
      SplitFactorData (cons e tail)
  | cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      {tail : PositiveChain Z Y n} (h : SplitFactorData tail) :
      SplitFactorData (cons e tail)

/-- A split factor in a positive one-fold chain gives a split factor in its Yoneda chain. -/
def SplitFactorData.toYonedaExtension :
    {X Y : C} → {n : ℕ} → {p : PositiveChain X Y n} →
      SplitFactorData p → YonedaExtension.SplitFactorData p.toYonedaExtension
  | _, _, 0, _, one e s =>
      YonedaExtension.SplitFactorData.head e s (YonedaExtension.ofHom (𝟙 _))
  | _, _, _ + 1, _, head e s tail =>
      YonedaExtension.SplitFactorData.head e s tail.toYonedaExtension
  | _, _, _ + 1, _, cons e h =>
      YonedaExtension.SplitFactorData.cons e h.toYonedaExtension

/-- A split factor in a positive one-fold chain remains after left splicing. -/
def SplitFactorData.consLeftMap :
    {X Y Z : C} → {m n : ℕ} → {p : PositiveChain X Y m} →
      SplitFactorData p → (a : YonedaExtension Y Z (n + 1)) →
        YonedaExtension.SplitFactorData (p.consLeftMap a)
  | _, _, _, 0, _, _, one e s, a =>
      YonedaExtension.SplitFactorData.head e s a
  | _, _, _, _ + 1, _, _, head e s tail, a =>
      YonedaExtension.SplitFactorData.head e s (tail.consLeftMap a)
  | _, _, _, _ + 1, _, _, cons e h, a =>
      YonedaExtension.SplitFactorData.cons e (h.consLeftMap a)

/-- Termwise isomorphism relation for positive chains. -/
inductive Rel :
    {X Y : C} → {n : ℕ} → PositiveChain X Y n → PositiveChain X Y n → Prop
  | one {X Y : C} {e e' : ShortExactExtension X Y}
      (h : ShortExactExtension.Iso e e') :
      Rel (one e) (one e')
  | cons {X Y Z : C} {n : ℕ} {e e' : ShortExactExtension X Z}
      {tail tail' : PositiveChain Z Y n}
      (he : ShortExactExtension.Iso e e') (ht : Rel tail tail') :
      Rel (cons e tail) (cons e' tail')

/-- Termwise-related positive chains give termwise-related Yoneda chains. -/
def Rel.toYonedaExtension :
    {X Y : C} → {n : ℕ} → {p q : PositiveChain X Y n} →
      Rel p q → YonedaExtension.Rel p.toYonedaExtension q.toYonedaExtension
  | _, _, 0, _, _, Rel.one h => by
      simpa [PositiveChain.toYonedaExtension, ShortExactExtension.toYonedaExtension] using
        YonedaExtension.Rel.cons h (YonedaExtension.Rel.ofHom rfl)
  | _, _, _ + 1, _, _, Rel.cons he ht => by
      simpa [PositiveChain.toYonedaExtension] using
        YonedaExtension.Rel.cons he ht.toYonedaExtension

/-- Termwise-related positive chains remain related after left splicing. -/
def Rel.consLeftMap :
    {X Y Z : C} → {m n : ℕ} → {p q : PositiveChain X Y m} →
      Rel p q → (a : YonedaExtension Y Z (n + 1)) →
        YonedaExtension.Rel (p.consLeftMap a) (q.consLeftMap a)
  | _, _, _, 0, _, _, _, Rel.one h, a => by
      simpa [PositiveChain.consLeftMap] using
        YonedaExtension.Rel.cons h (YonedaExtension.Rel.refl a)
  | _, _, _, _ + 1, _, _, _, Rel.cons he ht, a => by
      simpa [PositiveChain.consLeftMap, Nat.add_assoc] using
        YonedaExtension.Rel.cons he (ht.consLeftMap a)

/-- Witnessed Baer sums of positive chains. -/
inductive BaerSumData :
    {X Y : C} → {n : ℕ} →
      PositiveChain X Y n →
      PositiveChain X Y n →
      PositiveChain X Y n → Type (max u v)
  | one {X Y : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
      {e₁ e₂ sum : ShortExactExtension X Y}
      (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
      BaerSumData (one e₁) (one e₂) (one sum)
  | head {X Y Z : C} {n : ℕ} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
      {e₁ e₂ sum : ShortExactExtension X Y}
      (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
      (tail : PositiveChain Y Z n) :
      BaerSumData (cons e₁ tail) (cons e₂ tail) (cons sum tail)
  | cons {X Y Z : C} {n : ℕ} (e : ShortExactExtension X Z)
      {a b sum : PositiveChain Z Y n}
      (h : BaerSumData a b sum) :
      BaerSumData (cons e a) (cons e b) (cons e sum)

/-- Positive-chain Baer sums give Yoneda-chain Baer sums. -/
def BaerSumData.toYonedaExtension :
    {X Y : C} → {n : ℕ} → {a b sum : PositiveChain X Y n} →
      BaerSumData a b sum →
        YonedaExtension.BaerSumData a.toYonedaExtension b.toYonedaExtension
          sum.toYonedaExtension
  | _, _, _, _, _, _, BaerSumData.one h => by
      simpa [PositiveChain.toYonedaExtension, ShortExactExtension.toYonedaExtension] using
        YonedaExtension.BaerSumData.one h
  | _, _, _, _, _, _, BaerSumData.head h tail => by
      simpa [PositiveChain.toYonedaExtension] using
        YonedaExtension.BaerSumData.head h tail.toYonedaExtension
  | _, _, _, _, _, _, BaerSumData.cons e h => by
      simpa [PositiveChain.toYonedaExtension] using
        YonedaExtension.BaerSumData.cons e h.toYonedaExtension

/-- Positive-chain Baer sums remain Baer sums after left splicing. -/
def BaerSumData.consLeftMap :
    {X Y Z : C} → {m n : ℕ} → {a b sum : PositiveChain X Y m} →
      BaerSumData a b sum → (tail : YonedaExtension Y Z (n + 1)) →
        YonedaExtension.BaerSumData (a.consLeftMap tail) (b.consLeftMap tail)
          (sum.consLeftMap tail)
  | _, _, _, 0, _, _, _, _, BaerSumData.one h, tail => by
      simpa [PositiveChain.consLeftMap] using
        YonedaExtension.BaerSumData.head h tail
  | _, _, _, _ + 1, _, _, _, _, BaerSumData.head h p, tail => by
      simpa [PositiveChain.consLeftMap, Nat.add_assoc] using
        YonedaExtension.BaerSumData.head h (p.consLeftMap tail)
  | _, _, _, _ + 1, _, _, _, _, BaerSumData.cons e h, tail => by
      simpa [PositiveChain.consLeftMap, Nat.add_assoc] using
        YonedaExtension.BaerSumData.cons e (h.consLeftMap tail)

end PositiveChain

/--
Splice an arbitrary left Yoneda chain against a positive right chain.

When the left chain ends in a degree-zero morphism, the head one-fold extension
of the right chain is pulled back along that morphism using the supplied
one-fold pullback operation.
-/
def spliceLeftWith
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W) :
    {X Y Z : C} → {m n : ℕ} →
      YonedaExtension X Y m → YonedaExtension Y Z (n + 1) →
        YonedaExtension X Z (n + m + 1)
  | _, _, _, 0, _, YonedaExtension.ofHom f, right =>
      YonedaExtension.pullbackHeadWith f (fun {_} e => pull f e) right
  | _, _, _, m + 1, n, YonedaExtension.cons e tail, right => by
      simpa [Nat.add_assoc] using
        YonedaExtension.cons e (spliceLeftWith pull (m := m) (n := n) tail right)

@[simp]
theorem spliceLeftWith_ofHom
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    {X Y Z : C} {n : ℕ} (f : X ⟶ Y) (right : YonedaExtension Y Z (n + 1)) :
    spliceLeftWith pull (YonedaExtension.ofHom f) right =
      YonedaExtension.pullbackHeadWith f (fun {_} e => pull f e) right :=
  rfl

@[simp]
theorem spliceLeftWith_cons
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    {X Y W Z : C} {m n : ℕ} (e : ShortExactExtension X W)
    (tail : YonedaExtension W Y m) (right : YonedaExtension Y Z (n + 1)) :
    spliceLeftWith pull (YonedaExtension.cons e tail) right =
      YonedaExtension.cons e (spliceLeftWith pull tail right) := by
  simp [spliceLeftWith]

@[simp]
theorem pullbackHeadWith_spliceLeftWith
    (pullLeft : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    {X X' Y Z : C} {m n : ℕ} (f : X' ⟶ X)
    (pullHead : {W : C} → ShortExactExtension X W → ShortExactExtension X' W)
    (left : YonedaExtension X Y (m + 1))
    (right : YonedaExtension Y Z (n + 1)) :
    YonedaExtension.pullbackHeadWith f pullHead
        (YonedaExtension.spliceLeftWith pullLeft left right) =
      YonedaExtension.spliceLeftWith pullLeft
        (YonedaExtension.pullbackHeadWith f pullHead left) right := by
  cases left with
  | cons e tail =>
      simp [YonedaExtension.pullbackHeadWith]

@[simp]
theorem composeTailHom_pullbackHeadWith
    {X X' Y Y' : C} {n : ℕ} (f : X' ⟶ X) (g : Y ⟶ Y')
    (pull : {W : C} → ShortExactExtension X W → ShortExactExtension X' W)
    (right : YonedaExtension X Y (n + 1)) :
    YonedaExtension.composeTailHom g (YonedaExtension.pullbackHeadWith f pull right) =
      YonedaExtension.pullbackHeadWith f pull (YonedaExtension.composeTailHom g right) := by
  cases right with
  | cons e tail =>
      cases tail with
      | ofHom h => rfl
      | cons e' tail' => rfl

@[simp]
theorem composeTailHom_spliceLeftWith
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    {X Y Z Z' : C} {m n : ℕ}
    (left : YonedaExtension X Y m) (right : YonedaExtension Y Z (n + 1))
    (f : Z ⟶ Z') :
    YonedaExtension.composeTailHom f (YonedaExtension.spliceLeftWith pull left right) =
      YonedaExtension.spliceLeftWith pull left (YonedaExtension.composeTailHom f right) := by
  induction left with
  | ofHom g =>
      exact composeTailHom_pullbackHeadWith g f (fun {_} e => pull g e) right
  | cons e tail ih =>
      simp [YonedaExtension.composeTailHom, ih]

/-- Two successive left splices are heterogeneously equal after reassociating their degree. -/
theorem spliceLeftWith_assoc_heq
    (pull₁ pull₂ : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    {X W Y Z : C} {m n l : ℕ}
    (a : YonedaExtension X W (m + 1))
    (b : YonedaExtension W Y (n + 1))
    (c : YonedaExtension Y Z (l + 1)) :
    HEq
      (YonedaExtension.spliceLeftWith pull₂
        (YonedaExtension.spliceLeftWith pull₁ a b) c)
      (YonedaExtension.spliceLeftWith pull₁ a
        (YonedaExtension.spliceLeftWith pull₂ b c)) := by
  cases a with
  | cons e tail =>
      induction tail generalizing X with
      | ofHom f =>
          simp [YonedaExtension.spliceLeftWith]
      | cons e' tail' ih =>
          simp only [spliceLeftWith_cons]
          congr! 1
          · omega
          · exact ih (X := _) b e'

/-- Termwise-related arbitrary left chains remain related after splicing. -/
def Rel.spliceLeftWith
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W) :
    {X Y Z : C} → {m n : ℕ} → {a b : YonedaExtension X Y m} →
      Rel a b → (right : YonedaExtension Y Z (n + 1)) →
        Rel (spliceLeftWith pull a right) (spliceLeftWith pull b right)
  | _, _, _, 0, _, YonedaExtension.ofHom f, YonedaExtension.ofHom _, Rel.ofHom h, right => by
      cases h
      exact Rel.refl (YonedaExtension.spliceLeftWith pull (YonedaExtension.ofHom f) right)
  | _, _, _, m + 1, n, _, _, Rel.cons he ht, right => by
      simpa [spliceLeftWith, Nat.add_assoc] using
        Rel.cons he (Rel.spliceLeftWith pull ht right)

/-- Arbitrary left Baer relations remain Baer relations after splicing. -/
def BaerSumData.spliceLeftWith
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W) :
    {X Y Z : C} → {m n : ℕ} →
      {a b sum : YonedaExtension X Y (m + 1)} →
        BaerSumData a b sum → (right : YonedaExtension Y Z (n + 1)) →
          BaerSumData (spliceLeftWith pull a right) (spliceLeftWith pull b right)
            (spliceLeftWith pull sum right)
  | _, _, _, 0, _, _, _, _, BaerSumData.one h, right => by
      simpa [ShortExactExtension.toYonedaExtension, YonedaExtension.spliceLeftWith] using
        BaerSumData.head h
          (YonedaExtension.spliceLeftWith pull (YonedaExtension.ofHom (𝟙 _)) right)
  | _, _, _, _ + 1, _, _, _, _, BaerSumData.head h tail, right => by
      simpa [YonedaExtension.spliceLeftWith, Nat.add_assoc] using
        BaerSumData.head h (YonedaExtension.spliceLeftWith pull tail right)
  | _, _, _, _ + 1, _, _, _, _, BaerSumData.cons e h, right => by
      simpa [YonedaExtension.spliceLeftWith, Nat.add_assoc] using
        BaerSumData.cons e (BaerSumData.spliceLeftWith pull h right)

/-- Arbitrary left chains with a split factor still have one after splicing. -/
def SplitFactorData.spliceLeftWith
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W) :
    {X Y Z : C} → {m n : ℕ} → {a : YonedaExtension X Y (m + 1)} →
      SplitFactorData a → (right : YonedaExtension Y Z (n + 1)) →
        SplitFactorData (spliceLeftWith pull a right)
  | _, _, _, _, _, _, SplitFactorData.head e s tail, right => by
      simpa [YonedaExtension.spliceLeftWith, Nat.add_assoc] using
        SplitFactorData.head e s (YonedaExtension.spliceLeftWith pull tail right)
  | _, _, _, _, _, _, SplitFactorData.cons e h, right => by
      simpa [YonedaExtension.spliceLeftWith, Nat.add_assoc] using
        SplitFactorData.cons e (SplitFactorData.spliceLeftWith pull h right)

end YonedaExtension

namespace MetrizableLCA

/-- Pull back the head one-fold extension of a positive Yoneda chain in `MetrizableLCA`. -/
noncomputable def yonedaExtensionPullbackHead
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) {n : ℕ} :
    YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1) →
      YonedaExtension (C := MetrizableLCA.{u}) X' Y (n + 1) :=
  YonedaExtension.pullbackHeadWith (C := MetrizableLCA.{u}) f
    (fun {_} e => shortExactExtensionPullback e f)

/-- The canonical MetrizableLCA head pullback carries diagrammatic pullback data. -/
noncomputable def yonedaExtensionPullbackHeadData
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) {n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)) :
    YonedaExtension.HomHeadData (C := MetrizableLCA.{u}) f a
      (yonedaExtensionPullbackHead f a) :=
  YonedaExtension.pullbackHeadWithData (C := MetrizableLCA.{u}) f
    (fun {_} e => shortExactExtensionPullback e f)
    (fun {_} e => shortExactExtensionPullbackData e f)
    a

/-- Canonical MetrizableLCA head pullback preserves a right-split marker. -/
noncomputable def yonedaExtensionPullbackHeadRightSplitData
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) {n : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)}
    (h : YonedaExtension.RightSplitData (C := MetrizableLCA.{u}) a) :
    YonedaExtension.RightSplitData (C := MetrizableLCA.{u})
      (yonedaExtensionPullbackHead f a) :=
  YonedaExtension.RightSplitData.pullbackHeadWith (C := MetrizableLCA.{u}) f
    (fun {_} e => shortExactExtensionPullback e f)
    (fun {_} e s => shortExactExtensionPullbackSplitting e f s)
    h

/-- Canonical MetrizableLCA head pullback preserves a split-factor marker. -/
noncomputable def yonedaExtensionPullbackHeadSplitFactorData
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) {n : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)}
    (h : YonedaExtension.SplitFactorData (C := MetrizableLCA.{u}) a) :
    YonedaExtension.SplitFactorData (C := MetrizableLCA.{u})
      (yonedaExtensionPullbackHead f a) :=
  YonedaExtension.SplitFactorData.pullbackHeadWith (C := MetrizableLCA.{u}) f
    (fun {_} e => shortExactExtensionPullback e f)
    (fun {_} e s => shortExactExtensionPullbackSplitting e f s)
    h

/-- Canonical MetrizableLCA head pullback preserves termwise chain relations. -/
noncomputable def yonedaExtensionPullbackHeadRel
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) {n : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)}
    (h : YonedaExtension.Rel a b) :
    YonedaExtension.Rel (C := MetrizableLCA.{u})
      (yonedaExtensionPullbackHead f a) (yonedaExtensionPullbackHead f b) :=
  YonedaExtension.Rel.pullbackHeadWith (C := MetrizableLCA.{u}) f
    (fun {_} e => shortExactExtensionPullback e f)
    (fun {_} {_ _} h => shortExactExtensionPullbackIso f h)
    h

/-- Canonical MetrizableLCA head pullback preserves recursive chain isomorphisms. -/
noncomputable def yonedaExtensionPullbackHeadRelIso
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) {n : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)}
    (h : YonedaExtension.RelIso (CategoryTheory.Iso.refl X) a b) :
    YonedaExtension.RelIso (C := MetrizableLCA.{u}) (CategoryTheory.Iso.refl X')
      (yonedaExtensionPullbackHead f a) (yonedaExtensionPullbackHead f b) :=
  YonedaExtension.RelIso.pullbackHeadWith (C := MetrizableLCA.{u}) f
    (fun {_} e => shortExactExtensionPullback e f)
    (fun {_ _} {_} {_ _} h => shortExactExtensionPullbackIsoBetween f h)
    h

/-- Pulling back a positive MetrizableLCA chain along the identity is termwise related to it. -/
noncomputable def yonedaExtensionPullbackHeadIdRel
    {X Y : MetrizableLCA.{u}} :
    {n : ℕ} → (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)) →
      YonedaExtension.Rel (C := MetrizableLCA.{u})
        (YonedaExtension.pullbackHeadWith (C := MetrizableLCA.{u}) (𝟙 X)
          (fun {_} e => shortExactExtensionPullback e (𝟙 X)) a)
        a
  | _, YonedaExtension.cons e tail =>
      YonedaExtension.Rel.cons (shortExactExtensionPullbackIdIso e)
        (YonedaExtension.Rel.refl tail)

/-- Push out the tail of a positive Yoneda chain in `MetrizableLCA`. -/
noncomputable def yonedaExtensionPushoutTail
    {X Y Y' : MetrizableLCA.{u}} (f : Y ⟶ Y') {n : ℕ} :
    YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1) →
      YonedaExtension (C := MetrizableLCA.{u}) X Y' (n + 1) :=
  YonedaExtension.pushoutTailWith (C := MetrizableLCA.{u}) f
    (fun {_ _} e g => shortExactExtensionPushout e g)

/-- The canonical MetrizableLCA tail pushout carries recursive hom-tail data. -/
noncomputable def yonedaExtensionPushoutTailData
    {X Y Y' : MetrizableLCA.{u}} (f : Y ⟶ Y') {n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)) :
    YonedaExtension.HomTailData (C := MetrizableLCA.{u})
      (YonedaExtension.composeTailHom f a) (yonedaExtensionPushoutTail f a) :=
  YonedaExtension.pushoutTailWithData (C := MetrizableLCA.{u}) f
    (fun {_ _} e g => shortExactExtensionPushout e g)
    (fun {_ _} e g => shortExactExtensionPushoutData e g)
    a

/-- Pushing out a one-fold MetrizableLCA extension along the identity does not change it. -/
noncomputable def yonedaExtensionPushoutTailIdRel
    {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    YonedaExtension.Rel (C := MetrizableLCA.{u})
      (shortExactExtensionPushout e (𝟙 Y)).toYonedaExtension e.toYonedaExtension :=
  YonedaExtension.Rel.cons (shortExactExtensionPushoutIdIso e)
    (YonedaExtension.Rel.ofHom rfl)

/-- Pulling back an identity-tail pushout does not change the pulled-back one-fold chain. -/
noncomputable def yonedaExtensionPullbackPushoutTailIdRel
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) :
    YonedaExtension.Rel (C := MetrizableLCA.{u})
      (shortExactExtensionPullback (shortExactExtensionPushout e (𝟙 Y)) f).toYonedaExtension
      (shortExactExtensionPullback e f).toYonedaExtension :=
  YonedaExtension.Rel.cons (shortExactExtensionPullbackPushoutIdIso e f)
    (YonedaExtension.Rel.ofHom rfl)

/-- Canonical MetrizableLCA tail pushout preserves a right-split marker. -/
noncomputable def yonedaExtensionPushoutTailRightSplitData
    {X Y Y' : MetrizableLCA.{u}} (f : Y ⟶ Y') {n : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)}
    (h : YonedaExtension.RightSplitData (C := MetrizableLCA.{u}) a) :
    YonedaExtension.RightSplitData (C := MetrizableLCA.{u})
      (yonedaExtensionPushoutTail f a) :=
  YonedaExtension.RightSplitData.pushoutTailWith (C := MetrizableLCA.{u}) f
    (fun {_ _} e g => shortExactExtensionPushout e g)
    (fun {_ _} e g s => shortExactExtensionPushoutSplitting e g s)
    h

/-- Canonical MetrizableLCA tail pushout preserves a split-factor marker. -/
noncomputable def yonedaExtensionPushoutTailSplitFactorData
    {X Y Y' : MetrizableLCA.{u}} (f : Y ⟶ Y') {n : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)}
    (h : YonedaExtension.SplitFactorData (C := MetrizableLCA.{u}) a) :
    YonedaExtension.SplitFactorData (C := MetrizableLCA.{u})
      (yonedaExtensionPushoutTail f a) :=
  YonedaExtension.SplitFactorData.pushoutTailWith (C := MetrizableLCA.{u}) f
    (fun {_ _} e g => shortExactExtensionPushout e g)
    (fun {_ _} e g s => shortExactExtensionPushoutSplitting e g s)
    h

end MetrizableLCA

namespace YonedaExtension

/--
Canonical MetrizableLCA head pullbacks along isomorphic quotient-endpoint maps
produce recursively isomorphic pulled-back chains.
-/
noncomputable def RelIso.pullbackHeadDomain_metrizable
    {X X' Y Z : MetrizableLCA.{u}} {α : X ≅ X'}
    {f : X ⟶ Y} {g : X' ⟶ Y} (hfg : f = α.hom ≫ g) :
    {n : ℕ} → (right : YonedaExtension (C := MetrizableLCA.{u}) Y Z (n + 1)) →
      RelIso (C := MetrizableLCA.{u}) α
        (YonedaExtension.pullbackHeadWith (C := MetrizableLCA.{u}) f
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) right)
        (YonedaExtension.pullbackHeadWith (C := MetrizableLCA.{u}) g
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e g) right)
  | _, YonedaExtension.cons e tail =>
      RelIso.cons
        (MetrizableLCA.shortExactExtensionPullbackDomainIsoBetween α e f g hfg)
        (RelIso.refl tail)

/-- MetrizableLCA left splicing preserves recursive chain isomorphisms. -/
noncomputable def RelIso.spliceLeftWith_metrizable :
    {X X' Y Z : MetrizableLCA.{u}} → {α : X ≅ X'} → {m n : ℕ} →
      {a : YonedaExtension (C := MetrizableLCA.{u}) X Y m} →
      {b : YonedaExtension (C := MetrizableLCA.{u}) X' Y m} →
      RelIso (C := MetrizableLCA.{u}) α a b →
      (right : YonedaExtension (C := MetrizableLCA.{u}) Y Z (n + 1)) →
        RelIso (C := MetrizableLCA.{u}) α
          (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
            (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a right)
          (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
            (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) b right)
  | _, _, _, _, _, 0, _, YonedaExtension.ofHom f, YonedaExtension.ofHom g,
      RelIso.ofHom α hfg, right =>
      RelIso.pullbackHeadDomain_metrizable hfg right
  | _, _, _, _, _, _ + 1, _, _, _, RelIso.cons he htail, right => by
      simpa [YonedaExtension.spliceLeftWith, Nat.add_assoc] using
        RelIso.cons he (RelIso.spliceLeftWith_metrizable htail right)

end YonedaExtension

/-- The positive-degree free abelian group generated by `n + 1`-fold Yoneda extensions. -/
abbrev PositiveYonedaExtFree (X Y : C) (n : ℕ) : Type (max u v) :=
  FreeAbelianGroup (YonedaExtension X Y (n + 1))

/-- Relation generators imposed on positive-degree Yoneda extension chains. -/
inductive YonedaRelGenerator (X Y : C) :
    (n : ℕ) → PositiveYonedaExtFree X Y n → Prop
  | iso {n : ℕ} {a b : YonedaExtension X Y (n + 1)}
      (h : YonedaExtension.Rel a b) :
      YonedaRelGenerator X Y n (FreeAbelianGroup.of a - FreeAbelianGroup.of b)
  | chainIso {n : ℕ} {a b : YonedaExtension X Y (n + 1)}
      (h : YonedaExtension.RelIso (CategoryTheory.Iso.refl X) a b) :
      YonedaRelGenerator X Y n (FreeAbelianGroup.of a - FreeAbelianGroup.of b)
  | split (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting) :
      YonedaRelGenerator X Y 0 (FreeAbelianGroup.of e.toYonedaExtension)
  | baer [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
      {e₁ e₂ sum : ShortExactExtension X Y}
      (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
      YonedaRelGenerator X Y 0
        (FreeAbelianGroup.of sum.toYonedaExtension -
          FreeAbelianGroup.of e₁.toYonedaExtension -
          FreeAbelianGroup.of e₂.toYonedaExtension)
  | baerChain {n : ℕ} {a b sum : YonedaExtension X Y (n + 1)}
      (h : YonedaExtension.BaerSumData a b sum) :
      YonedaRelGenerator X Y n
        (FreeAbelianGroup.of sum - FreeAbelianGroup.of a - FreeAbelianGroup.of b)
  | leftSplit {Z : C} (e : ShortExactExtension X Z) (f : ShortExactExtension Z Y)
      (s : f.shortComplex.Splitting) :
      YonedaRelGenerator X Y 1
        (FreeAbelianGroup.of (YonedaExtension.cons e f.toYonedaExtension))
  | rightSplit {n : ℕ} {a : YonedaExtension X Y (n + 1)}
      (h : YonedaExtension.RightSplitData a) :
      YonedaRelGenerator X Y n (FreeAbelianGroup.of a)
  | splitFactor {n : ℕ} {a : YonedaExtension X Y (n + 1)}
      (h : YonedaExtension.SplitFactorData a) :
      YonedaRelGenerator X Y n (FreeAbelianGroup.of a)
  | homTail {n : ℕ} {a b : YonedaExtension X Y (n + 1)}
      (h : YonedaExtension.HomTailData a b) :
      YonedaRelGenerator X Y n (FreeAbelianGroup.of a - FreeAbelianGroup.of b)
  | homTailLeft {W : C} {m n : ℕ}
      (pull : {A B V : C} → (f : A ⟶ B) → ShortExactExtension B V →
        ShortExactExtension A V)
      (pullData : ∀ {A B V : C} (f : A ⟶ B) (e : ShortExactExtension B V),
        ShortExactExtension.PullbackData e f (pull f e))
      {a b : YonedaExtension X W (m + 1)}
      (h : YonedaExtension.HomTailData a b)
      (c : YonedaExtension W Y (n + 1)) :
      YonedaRelGenerator X Y (n + (m + 1))
        (FreeAbelianGroup.of (YonedaExtension.spliceLeftWith pull a c) -
          FreeAbelianGroup.of (YonedaExtension.spliceLeftWith pull b c))

/-- The subgroup generated by the local Yoneda relation generators. -/
@[reducible]
def yonedaRelationSubgroup (X Y : C) (n : ℕ) : AddSubgroup (PositiveYonedaExtFree X Y n) :=
  AddSubgroup.closure {z | YonedaRelGenerator X Y n z}

/-- Every generating Yoneda relation belongs to the generated relation subgroup. -/
theorem YonedaRelGenerator.mem_relationSubgroup {X Y : C} {n : ℕ}
    {z : PositiveYonedaExtFree X Y n} (h : YonedaRelGenerator X Y n z) :
    z ∈ yonedaRelationSubgroup X Y n := by
  change z ∈ AddSubgroup.closure {z | YonedaRelGenerator X Y n z}
  exact AddSubgroup.subset_closure h

/--
The positive-degree Yoneda Ext group obtained by quotienting formal extension
chains by the local relation generators.
-/
abbrev PositiveYonedaExt (X Y : C) (n : ℕ) : Type (max u v) :=
  PositiveYonedaExtFree X Y n ⧸ yonedaRelationSubgroup X Y n

/-- Exact-category Yoneda Ext groups for the local Quillen exact-category interface. -/
def YonedaExt (X Y : C) : ℕ → Type (max u v)
  | 0 => ULift.{max u v, v} (X ⟶ Y)
  | n + 1 => PositiveYonedaExt X Y n

namespace YonedaExt

variable {X Y : C} {n : ℕ}

/-- Degree-zero Yoneda Ext is the hom group. -/
noncomputable def zero_equiv_hom : YonedaExt X Y 0 ≃ (X ⟶ Y) :=
  Equiv.ulift

/-- The generator associated to a positive-degree extension chain. -/
def ofExtension (e : YonedaExtension X Y (n + 1)) : YonedaExt X Y (n + 1) :=
  QuotientAddGroup.mk' (yonedaRelationSubgroup X Y n) (FreeAbelianGroup.of e)

/-- The generator associated to a positive chain whose factors are one-fold extensions. -/
def ofPositiveChain (p : YonedaExtension.PositiveChain X Y n) : YonedaExt X Y (n + 1) :=
  ofExtension p.toYonedaExtension

@[simp]
theorem ofPositiveChain_eq_ofExtension (p : YonedaExtension.PositiveChain X Y n) :
    ofPositiveChain (X := X) (Y := Y) p =
      ofExtension (X := X) (Y := Y) p.toYonedaExtension :=
  rfl

@[simp]
theorem positiveYonedaExt_mk_zero {X Y : C} {n : ℕ} :
    (((0 : PositiveYonedaExtFree (C := C) X Y n) :
      PositiveYonedaExt (C := C) X Y n)) = 0 :=
  QuotientAddGroup.mk_zero (yonedaRelationSubgroup X Y n)

@[simp]
theorem positiveYonedaExt_mk_neg {X Y : C} {n : ℕ}
    (x : PositiveYonedaExtFree (C := C) X Y n) :
    (((-x : PositiveYonedaExtFree (C := C) X Y n) :
      PositiveYonedaExt (C := C) X Y n)) =
      -((x : PositiveYonedaExtFree (C := C) X Y n) :
        PositiveYonedaExt (C := C) X Y n) :=
  QuotientAddGroup.mk_neg (yonedaRelationSubgroup X Y n) x

@[simp]
theorem positiveYonedaExt_mk_add {X Y : C} {n : ℕ}
    (x y : PositiveYonedaExtFree (C := C) X Y n) :
    (((x + y : PositiveYonedaExtFree (C := C) X Y n) :
      PositiveYonedaExt (C := C) X Y n)) =
      ((x : PositiveYonedaExtFree (C := C) X Y n) :
        PositiveYonedaExt (C := C) X Y n) +
        ((y : PositiveYonedaExtFree (C := C) X Y n) :
          PositiveYonedaExt (C := C) X Y n) :=
  QuotientAddGroup.mk_add (yonedaRelationSubgroup X Y n) x y

/--
The `Ext¹` class represented by a strict short exact sequence of metrizable
LCA groups, using the canonical exact-category structure.
-/
noncomputable def ofStrictShortExact {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    YonedaExt (C := MetrizableLCA.{u}) X Y 1 :=
  ofExtension (C := MetrizableLCA.{u})
    ((MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension)

@[simp]
theorem ofStrictShortExact_eq_ofExtension
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    ofStrictShortExact i p zero h =
      ofExtension (C := MetrizableLCA.{u})
        ((MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension) :=
  rfl

/-- Transport formal positive-degree generators across propositionally equal degrees. -/
def positiveYonedaExtFreeCast {X Y : C} {n n' : ℕ} (h : n = n') :
    PositiveYonedaExtFree X Y n →+ PositiveYonedaExtFree X Y n' :=
  FreeAbelianGroup.map (fun a => cast (by rw [h]) a)

/-- The local relation subgroup is stable under degree transports. -/
theorem positiveYonedaExtFreeCast_relationSubgroup_mem {X Y : C} {n n' : ℕ}
    (h : n = n') {x : PositiveYonedaExtFree X Y n}
    (hx : x ∈ yonedaRelationSubgroup X Y n) :
    positiveYonedaExtFreeCast (C := C) (X := X) (Y := Y) h x ∈
      yonedaRelationSubgroup X Y n' := by
  cases h
  change (FreeAbelianGroup.map id) x ∈ yonedaRelationSubgroup X Y n
  simpa [FreeAbelianGroup.map_id_apply] using hx

/-- Quotient-level positive-degree Yoneda Ext cast induced by a degree equality. -/
noncomputable def positiveYonedaExtCast {X Y : C} {n n' : ℕ} (h : n = n') :
    PositiveYonedaExt X Y n →+ PositiveYonedaExt X Y n' :=
  QuotientAddGroup.map (yonedaRelationSubgroup X Y n) (yonedaRelationSubgroup X Y n')
    (positiveYonedaExtFreeCast (C := C) (X := X) (Y := Y) h)
    (by
      intro x hx
      exact positiveYonedaExtFreeCast_relationSubgroup_mem
        (C := C) (X := X) (Y := Y) h hx)

@[simp]
theorem positiveYonedaExtCast_mk {X Y : C} {n n' : ℕ} (h : n = n')
    (x : PositiveYonedaExtFree X Y n) :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) h
        ((x : PositiveYonedaExtFree X Y n) : PositiveYonedaExt X Y n) =
      ((positiveYonedaExtFreeCast (C := C) (X := X) (Y := Y) h x :
        PositiveYonedaExtFree X Y n') : PositiveYonedaExt X Y n') := by
  exact QuotientAddGroup.map_mk (yonedaRelationSubgroup X Y n)
    (yonedaRelationSubgroup X Y n')
    (positiveYonedaExtFreeCast (C := C) (X := X) (Y := Y) h)
    (by
      intro y hy
      exact positiveYonedaExtFreeCast_relationSubgroup_mem
        (C := C) (X := X) (Y := Y) h hy)
    x

@[simp]
theorem positiveYonedaExtCast_ofExtension {X Y : C} {n n' : ℕ} (h : n = n')
    (a : YonedaExtension X Y (n + 1)) :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) h
        (ofExtension (C := C) (X := X) (Y := Y) (n := n) a) =
      ofExtension (C := C) (X := X) (Y := Y) (n := n') (cast (by rw [h]) a) := by
  exact positiveYonedaExtCast_mk (C := C) (X := X) (Y := Y) h (FreeAbelianGroup.of a)

@[simp]
theorem positiveYonedaExtCast_refl {X Y : C} {n : ℕ}
    (a : PositiveYonedaExt (C := C) X Y n) :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) (by rfl : n = n) a = a := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
      rw [positiveYonedaExtCast_mk]
      change ((FreeAbelianGroup.map id x :
        PositiveYonedaExtFree (C := C) X Y n) : PositiveYonedaExt (C := C) X Y n) =
        (x : PositiveYonedaExt (C := C) X Y n)
      simp [FreeAbelianGroup.map_id_apply]

@[simp]
theorem positiveYonedaExtCast_zero {X Y : C} {n n' : ℕ} (h : n = n') :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) h
        (0 : PositiveYonedaExt (C := C) X Y n) =
      0 :=
  map_zero (positiveYonedaExtCast (C := C) (X := X) (Y := Y) h)

theorem positiveYonedaExtCast_add {X Y : C} {n n' : ℕ} (h : n = n')
    (a b : PositiveYonedaExt (C := C) X Y n) :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) h (a + b) =
      positiveYonedaExtCast (C := C) (X := X) (Y := Y) h a +
        positiveYonedaExtCast (C := C) (X := X) (Y := Y) h b :=
  map_add (positiveYonedaExtCast (C := C) (X := X) (Y := Y) h) a b

theorem positiveYonedaExtCast_neg {X Y : C} {n n' : ℕ} (h : n = n')
    (a : PositiveYonedaExt (C := C) X Y n) :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) h (-a) =
      -positiveYonedaExtCast (C := C) (X := X) (Y := Y) h a :=
  map_neg (positiveYonedaExtCast (C := C) (X := X) (Y := Y) h) a

theorem positiveYonedaExtCast_sub {X Y : C} {n n' : ℕ} (h : n = n')
    (a b : PositiveYonedaExt (C := C) X Y n) :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) h (a - b) =
      positiveYonedaExtCast (C := C) (X := X) (Y := Y) h a -
        positiveYonedaExtCast (C := C) (X := X) (Y := Y) h b :=
  map_sub (positiveYonedaExtCast (C := C) (X := X) (Y := Y) h) a b

/-- Generator-level pullback action by a degree-zero head hom, before quotient descent. -/
noncomputable def pullbackHeadOfExtensionWith {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    {n : ℕ} (a : YonedaExtension X Y (n + 1)) : YonedaExt X' Y (n + 1) :=
  ofExtension (YonedaExtension.pullbackHeadWith f pull a)

/-- Generator-level pushout action by a degree-zero tail hom, before quotient descent. -/
noncomputable def pushoutTailOfExtensionWith {X Y Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    {n : ℕ} (a : YonedaExtension X Y (n + 1)) : YonedaExt X Y' (n + 1) :=
  ofExtension (YonedaExtension.pushoutTailWith f push a)

/-- The free abelian group map induced by composing a degree-zero hom on the tail. -/
def composeTailHomFreeHom {X Y Y' : C} (f : Y ⟶ Y') (n : ℕ) :
    PositiveYonedaExtFree X Y n →+ PositiveYonedaExtFree X Y' n :=
  FreeAbelianGroup.map (YonedaExtension.composeTailHom f)

@[simp]
theorem composeTailHomFreeHom_of {Y' : C} (f : Y ⟶ Y')
    (a : YonedaExtension X Y (n + 1)) :
    composeTailHomFreeHom (X := X) f n (FreeAbelianGroup.of a) =
      FreeAbelianGroup.of (YonedaExtension.composeTailHom f a) :=
  rfl

theorem composeTailHomFreeHom_rel_mem {Y' : C} (f : Y ⟶ Y')
    {a b : YonedaExtension X Y (n + 1)} (h : YonedaExtension.Rel a b) :
    composeTailHomFreeHom (X := X) f n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X Y' n := by
  simpa [composeTailHomFreeHom, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.iso (X := X) (Y := Y')
        (YonedaExtension.Rel.composeTailHom f h))

theorem composeTailHomFreeHom_relIso_mem {Y' : C} (f : Y ⟶ Y')
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RelIso (CategoryTheory.Iso.refl X) a b) :
    composeTailHomFreeHom (X := X) f n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X Y' n := by
  simpa [composeTailHomFreeHom, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.chainIso (X := X) (Y := Y')
        (YonedaExtension.RelIso.composeTailHom f h))

theorem composeTailHomFreeHom_rightSplit_mem {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting)
    {a : YonedaExtension X Y (n + 1)} (h : YonedaExtension.RightSplitData a) :
    composeTailHomFreeHom (X := X) f n (FreeAbelianGroup.of a) ∈
      yonedaRelationSubgroup X Y' n := by
  let pushed := YonedaExtension.pushoutTailWith f push a
  have hdiff :
      FreeAbelianGroup.of (YonedaExtension.composeTailHom f a) -
          FreeAbelianGroup.of pushed ∈
        yonedaRelationSubgroup X Y' n := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X) (Y := Y')
        (YonedaExtension.pushoutTailWithData f push pushData a))
  have hpushed : FreeAbelianGroup.of pushed ∈ yonedaRelationSubgroup X Y' n := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.rightSplit (X := X) (Y := Y')
        (YonedaExtension.RightSplitData.pushoutTailWith f push pushSplit h))
  have hsum := (yonedaRelationSubgroup X Y' n).add_mem hdiff hpushed
  simpa [composeTailHomFreeHom, pushed, sub_eq_add_neg, add_assoc] using hsum

theorem composeTailHomFreeHom_split_mem {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting)
    (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting) :
    composeTailHomFreeHom (X := X) f 0 (FreeAbelianGroup.of e.toYonedaExtension) ∈
      yonedaRelationSubgroup X Y' 0 :=
  composeTailHomFreeHom_rightSplit_mem (X := X) f push pushData pushSplit
    (YonedaExtension.RightSplitData.one e s)

theorem composeTailHomFreeHom_leftSplit_mem {Y' Z : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting)
    (e : ShortExactExtension X Z) (g : ShortExactExtension Z Y)
    (s : g.shortComplex.Splitting) :
    composeTailHomFreeHom (X := X) f 1
        (FreeAbelianGroup.of (YonedaExtension.cons e g.toYonedaExtension)) ∈
      yonedaRelationSubgroup X Y' 1 :=
  composeTailHomFreeHom_rightSplit_mem (X := X) f push pushData pushSplit
    (YonedaExtension.RightSplitData.cons e (YonedaExtension.RightSplitData.one g s))

theorem composeTailHomFreeHom_splitFactor_mem {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting)
    {a : YonedaExtension X Y (n + 1)} (h : YonedaExtension.SplitFactorData a) :
    composeTailHomFreeHom (X := X) f n (FreeAbelianGroup.of a) ∈
      yonedaRelationSubgroup X Y' n := by
  let pushed := YonedaExtension.pushoutTailWith f push a
  have hdiff :
      FreeAbelianGroup.of (YonedaExtension.composeTailHom f a) -
          FreeAbelianGroup.of pushed ∈
        yonedaRelationSubgroup X Y' n := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X) (Y := Y')
        (YonedaExtension.pushoutTailWithData f push pushData a))
  have hpushed : FreeAbelianGroup.of pushed ∈ yonedaRelationSubgroup X Y' n := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.splitFactor (X := X) (Y := Y')
        (YonedaExtension.SplitFactorData.pushoutTailWith f push pushSplit h))
  have hsum := (yonedaRelationSubgroup X Y' n).add_mem hdiff hpushed
  simpa [composeTailHomFreeHom, pushed, sub_eq_add_neg, add_assoc] using hsum

theorem composeTailHomFreeHom_baer_mem {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y] [HasBinaryBiproduct Y' Y']
    {e₁ e₂ sum : ShortExactExtension X Y}
    (_h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (pushBaer : ShortExactExtension.BaerSumData (push e₁ f) (push e₂ f) (push sum f)) :
    composeTailHomFreeHom (X := X) f 0
        (FreeAbelianGroup.of sum.toYonedaExtension -
          FreeAbelianGroup.of e₁.toYonedaExtension -
          FreeAbelianGroup.of e₂.toYonedaExtension) ∈
      yonedaRelationSubgroup X Y' 0 := by
  let R := yonedaRelationSubgroup X Y' 0
  have hsum :
      FreeAbelianGroup.of (YonedaExtension.cons sum (YonedaExtension.ofHom f)) -
          FreeAbelianGroup.of (push sum f).toYonedaExtension ∈ R := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X) (Y := Y')
        (YonedaExtension.HomTailData.one sum f (pushData sum f)))
  have he₁ :
      FreeAbelianGroup.of (YonedaExtension.cons e₁ (YonedaExtension.ofHom f)) -
          FreeAbelianGroup.of (push e₁ f).toYonedaExtension ∈ R := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X) (Y := Y')
        (YonedaExtension.HomTailData.one e₁ f (pushData e₁ f)))
  have he₂ :
      FreeAbelianGroup.of (YonedaExtension.cons e₂ (YonedaExtension.ofHom f)) -
          FreeAbelianGroup.of (push e₂ f).toYonedaExtension ∈ R := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X) (Y := Y')
        (YonedaExtension.HomTailData.one e₂ f (pushData e₂ f)))
  have hbaer :
      FreeAbelianGroup.of (push sum f).toYonedaExtension -
          FreeAbelianGroup.of (push e₁ f).toYonedaExtension -
          FreeAbelianGroup.of (push e₂ f).toYonedaExtension ∈ R := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.baer (X := X) (Y := Y') pushBaer)
  have htotal := R.sub_mem (R.sub_mem (R.add_mem hsum hbaer) he₁) he₂
  simpa [R, composeTailHomFreeHom, ShortExactExtension.toYonedaExtension,
    YonedaExtension.composeTailHom, map_sub, Category.id_comp, sub_eq_add_neg,
    add_assoc, add_comm, add_left_comm] using htotal

theorem composeTailHomFreeHom_homTail_one_mem {Y' Z : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (e : ShortExactExtension X Z) (g : Z ⟶ Y)
    {out : ShortExactExtension X Y}
    (_h : ShortExactExtension.PushoutData e g out)
    (pushAssocIso : ShortExactExtension.Iso (push e (g ≫ f)) (push out f)) :
    composeTailHomFreeHom (X := X) f 0
        (FreeAbelianGroup.of (YonedaExtension.cons e (YonedaExtension.ofHom g)) -
          FreeAbelianGroup.of out.toYonedaExtension) ∈
      yonedaRelationSubgroup X Y' 0 := by
  let R := yonedaRelationSubgroup X Y' 0
  have hleft :
      FreeAbelianGroup.of (YonedaExtension.cons e (YonedaExtension.ofHom (g ≫ f))) -
          FreeAbelianGroup.of (push e (g ≫ f)).toYonedaExtension ∈ R := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X) (Y := Y')
        (YonedaExtension.HomTailData.one e (g ≫ f) (pushData e (g ≫ f))))
  have hright :
      FreeAbelianGroup.of (YonedaExtension.cons out (YonedaExtension.ofHom f)) -
          FreeAbelianGroup.of (push out f).toYonedaExtension ∈ R := by
    exact YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X) (Y := Y')
        (YonedaExtension.HomTailData.one out f (pushData out f)))
  have hiso :
      FreeAbelianGroup.of (push e (g ≫ f)).toYonedaExtension -
          FreeAbelianGroup.of (push out f).toYonedaExtension ∈ R := by
    simpa [R, ShortExactExtension.toYonedaExtension, map_sub] using
      YonedaRelGenerator.mem_relationSubgroup
        (YonedaRelGenerator.iso (X := X) (Y := Y')
          (YonedaExtension.Rel.cons pushAssocIso (YonedaExtension.Rel.ofHom rfl)))
  have htotal := R.sub_mem (R.add_mem hleft hiso) hright
  simpa [R, composeTailHomFreeHom, ShortExactExtension.toYonedaExtension,
    YonedaExtension.composeTailHom, map_sub, Category.id_comp, sub_eq_add_neg,
    add_assoc, add_comm, add_left_comm] using htotal

theorem composeTailHomFreeHom_baerChain_head_mem {Y' Z : C} (f : Y ⟶ Y')
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Z Z]
    {e₁ e₂ sum : ShortExactExtension X Z}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (tail : YonedaExtension Z Y (n + 1)) :
    composeTailHomFreeHom (X := X) f (n + 1)
        (FreeAbelianGroup.of (YonedaExtension.cons sum tail) -
          FreeAbelianGroup.of (YonedaExtension.cons e₁ tail) -
          FreeAbelianGroup.of (YonedaExtension.cons e₂ tail)) ∈
      yonedaRelationSubgroup X Y' (n + 1) := by
  simpa [composeTailHomFreeHom, YonedaExtension.composeTailHom, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.baerChain (X := X) (Y := Y')
        (YonedaExtension.BaerSumData.head h (YonedaExtension.composeTailHom f tail)))

/-- The free abelian group map induced by pulling back the head one-fold extension. -/
def pullbackHeadFreeHomWith {X X' Y : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z) (n : ℕ) :
    PositiveYonedaExtFree X Y n →+ PositiveYonedaExtFree X' Y n :=
  FreeAbelianGroup.map (YonedaExtension.pullbackHeadWith f pull)

@[simp]
theorem pullbackHeadFreeHomWith_of {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (a : YonedaExtension X Y (n + 1)) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n (FreeAbelianGroup.of a) =
      FreeAbelianGroup.of (YonedaExtension.pullbackHeadWith f pull a) :=
  rfl

theorem pullbackHeadFreeHomWith_rel_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullIso : ∀ {Z : C} {e e' : ShortExactExtension X Z},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull e) (pull e'))
    {a b : YonedaExtension X Y (n + 1)} (h : YonedaExtension.Rel a b) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X' Y n := by
  simpa [pullbackHeadFreeHomWith, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.iso (X := X') (Y := Y)
        (YonedaExtension.Rel.pullbackHeadWith f pull pullIso h))

theorem pullbackHeadFreeHomWith_relIso_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullIsoBetween : ∀ {Z Z' : C} {β : Z ≅ Z'} {e : ShortExactExtension X Z}
        {e' : ShortExactExtension X Z'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X') β (pull e) (pull e'))
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RelIso (CategoryTheory.Iso.refl X) a b) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X' Y n := by
  simpa [pullbackHeadFreeHomWith, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.chainIso (X := X') (Y := Y)
        (YonedaExtension.RelIso.pullbackHeadWith f pull pullIsoBetween h))

theorem pullbackHeadFreeHomWith_split_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting)
    (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull 0
        (FreeAbelianGroup.of e.toYonedaExtension) ∈
      yonedaRelationSubgroup X' Y 0 := by
  simpa [pullbackHeadFreeHomWith, ShortExactExtension.toYonedaExtension,
    YonedaExtension.pullbackHeadWith] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.split (X := X') (Y := Y) (pull e) (pullSplit e s))

theorem pullbackHeadFreeHomWith_leftSplit_mem {X' Z : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (e : ShortExactExtension X Z) (g : ShortExactExtension Z Y)
    (s : g.shortComplex.Splitting) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull 1
        (FreeAbelianGroup.of (YonedaExtension.cons e g.toYonedaExtension)) ∈
      yonedaRelationSubgroup X' Y 1 := by
  simpa [pullbackHeadFreeHomWith, YonedaExtension.pullbackHeadWith] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.leftSplit (X := X') (Y := Y) (pull e) g s)

theorem pullbackHeadFreeHomWith_rightSplit_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting)
    {a : YonedaExtension X Y (n + 1)} (h : YonedaExtension.RightSplitData a) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n (FreeAbelianGroup.of a) ∈
      yonedaRelationSubgroup X' Y n := by
  simpa [pullbackHeadFreeHomWith] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.rightSplit (X := X') (Y := Y)
        (YonedaExtension.RightSplitData.pullbackHeadWith f pull pullSplit h))

theorem pullbackHeadFreeHomWith_splitFactor_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting)
    {a : YonedaExtension X Y (n + 1)} (h : YonedaExtension.SplitFactorData a) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n (FreeAbelianGroup.of a) ∈
      yonedaRelationSubgroup X' Y n := by
  simpa [pullbackHeadFreeHomWith] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.splitFactor (X := X') (Y := Y)
        (YonedaExtension.SplitFactorData.pullbackHeadWith f pull pullSplit h))

theorem pullbackHeadFreeHomWith_baer_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X'] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y}
    (_h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (pullBaer : ShortExactExtension.BaerSumData (pull e₁) (pull e₂) (pull sum)) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull 0
        (FreeAbelianGroup.of sum.toYonedaExtension -
          FreeAbelianGroup.of e₁.toYonedaExtension -
          FreeAbelianGroup.of e₂.toYonedaExtension) ∈
      yonedaRelationSubgroup X' Y 0 := by
  simpa [pullbackHeadFreeHomWith, ShortExactExtension.toYonedaExtension,
    YonedaExtension.pullbackHeadWith, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.baer (X := X') (Y := Y) pullBaer)

theorem pullbackHeadFreeHomWith_homTail_one_mem {X' Z : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (e : ShortExactExtension X Z) (g : Z ⟶ Y)
    {out : ShortExactExtension X Y}
    (_h : ShortExactExtension.PushoutData e g out)
    (pullPushoutData : ShortExactExtension.PushoutData (pull e) g (pull out)) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull 0
        (FreeAbelianGroup.of (YonedaExtension.cons e (YonedaExtension.ofHom g)) -
          FreeAbelianGroup.of out.toYonedaExtension) ∈
      yonedaRelationSubgroup X' Y 0 := by
  simpa [pullbackHeadFreeHomWith, ShortExactExtension.toYonedaExtension,
    YonedaExtension.pullbackHeadWith, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X') (Y := Y)
        (YonedaExtension.HomTailData.one (pull e) g pullPushoutData))

theorem pullbackHeadFreeHomWith_baerChain_cons_mem {X' Z : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (e : ShortExactExtension X Z)
    {a b sum : YonedaExtension Z Y (n + 1)}
    (h : YonedaExtension.BaerSumData a b sum) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull (n + 1)
        (FreeAbelianGroup.of (YonedaExtension.cons e sum) -
          FreeAbelianGroup.of (YonedaExtension.cons e a) -
          FreeAbelianGroup.of (YonedaExtension.cons e b)) ∈
      yonedaRelationSubgroup X' Y (n + 1) := by
  simpa [pullbackHeadFreeHomWith, YonedaExtension.pullbackHeadWith, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.baerChain (X := X') (Y := Y)
        (YonedaExtension.BaerSumData.cons (pull e) h))

theorem pullbackHeadFreeHomWith_homTail_cons_mem {X' Z : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (e : ShortExactExtension X Z)
    {tail tail' : YonedaExtension Z Y (n + 1)}
    (h : YonedaExtension.HomTailData tail tail') :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull (n + 1)
        (FreeAbelianGroup.of (YonedaExtension.cons e tail) -
          FreeAbelianGroup.of (YonedaExtension.cons e tail')) ∈
      yonedaRelationSubgroup X' Y (n + 1) := by
  simpa [pullbackHeadFreeHomWith, YonedaExtension.pullbackHeadWith, map_sub] using
    YonedaRelGenerator.mem_relationSubgroup
      (YonedaRelGenerator.homTail (X := X') (Y := Y)
        (YonedaExtension.HomTailData.cons (pull e) h))

theorem pullbackHeadFreeHomWith_baerChain_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    [HasBinaryBiproduct X' X']
    (pullBaer :
      ∀ {Z : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X']
        [HasBinaryBiproduct Z Z] {e₁ e₂ sum : ShortExactExtension X Z},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull e₁) (pull e₂) (pull sum))
    {a b sum : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.BaerSumData a b sum) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n
        (FreeAbelianGroup.of sum - FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X' Y n := by
  cases h with
  | one h =>
      exact pullbackHeadFreeHomWith_baer_mem (X := X) (Y := Y) f pull h (pullBaer h)
  | head h tail =>
      simpa [pullbackHeadFreeHomWith, YonedaExtension.pullbackHeadWith, map_sub] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.baerChain (X := X') (Y := Y)
            (YonedaExtension.BaerSumData.head (pullBaer h) tail))
  | cons e h =>
      exact pullbackHeadFreeHomWith_baerChain_cons_mem (X := X) (Y := Y) f pull e h

theorem pullbackHeadFreeHomWith_homTail_mem {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullPushoutData :
      ∀ {Z W : C} (e : ShortExactExtension X Z) (g : Z ⟶ W)
        {out : ShortExactExtension X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull e) g (pull out))
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.HomTailData a b) :
    pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X' Y n := by
  cases h with
  | one e g h =>
      exact pullbackHeadFreeHomWith_homTail_one_mem (X := X) f pull e g h
        (pullPushoutData e g h)
  | cons e h =>
      exact pullbackHeadFreeHomWith_homTail_cons_mem (X := X) (Y := Y) f pull e h

/--
Under the expected pullback compatibility data, pulling back the head one-fold
extension preserves every positive-degree Yoneda relation generator.
-/
theorem pullbackHead_relationSubgroup_le {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullIso : ∀ {Z : C} {e e' : ShortExactExtension X Z},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull e) (pull e'))
    (pullIsoBetween : ∀ {Z Z' : C} {β : Z ≅ Z'} {e : ShortExactExtension X Z}
        {e' : ShortExactExtension X Z'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X') β (pull e) (pull e'))
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting)
    [HasBinaryBiproduct X' X']
    (pullBaer :
      ∀ {Z : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X']
        [HasBinaryBiproduct Z Z] {e₁ e₂ sum : ShortExactExtension X Z},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull e₁) (pull e₂) (pull sum))
    (pullPushoutData :
      ∀ {Z W : C} (e : ShortExactExtension X Z) (g : Z ⟶ W)
        {out : ShortExactExtension X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull e) g (pull out)) :
    yonedaRelationSubgroup X Y n ≤
      (yonedaRelationSubgroup X' Y n).comap
        (pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n) := by
  rw [yonedaRelationSubgroup]
  refine (AddSubgroup.closure_le _).mpr ?_
  intro z hz
  change pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n z ∈
    yonedaRelationSubgroup X' Y n
  cases hz with
  | iso h =>
      exact pullbackHeadFreeHomWith_rel_mem (X := X) (Y := Y) f pull pullIso h
  | chainIso h =>
      exact pullbackHeadFreeHomWith_relIso_mem (X := X) (Y := Y) f pull
        pullIsoBetween h
  | split e s =>
      exact pullbackHeadFreeHomWith_split_mem (X := X) (Y := Y) f pull pullSplit e s
  | baer h =>
      exact pullbackHeadFreeHomWith_baer_mem (X := X) (Y := Y) f pull h (pullBaer h)
  | baerChain h =>
      exact pullbackHeadFreeHomWith_baerChain_mem (X := X) (Y := Y) f pull pullBaer h
  | leftSplit e g s =>
      exact pullbackHeadFreeHomWith_leftSplit_mem (X := X) (Y := Y) f pull e g s
  | rightSplit h =>
      exact pullbackHeadFreeHomWith_rightSplit_mem (X := X) (Y := Y) f pull pullSplit h
  | splitFactor h =>
      exact pullbackHeadFreeHomWith_splitFactor_mem (X := X) (Y := Y) f pull pullSplit h
  | homTail h =>
      exact pullbackHeadFreeHomWith_homTail_mem (X := X) (Y := Y) f pull
        pullPushoutData h
  | homTailLeft pullLeft pullLeftData h c =>
      simpa [pullbackHeadFreeHomWith, map_sub, Nat.add_assoc] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.homTailLeft (X := X') (Y := Y) pullLeft pullLeftData
            (YonedaExtension.HomTailData.pullbackHeadWith f pull pullPushoutData h) c)

/-- The additive group structure on exact-category Yoneda Ext. -/
noncomputable instance instAddCommGroup : AddCommGroup (YonedaExt X Y n) := by
  cases n with
  | zero =>
      dsimp [YonedaExt]
      infer_instance
  | succ n =>
      dsimp [YonedaExt, PositiveYonedaExt]
      infer_instance

/--
Positive-degree head pullback, descended from formal chains to the local
Yoneda Ext quotient under the same compatibility data.
-/
noncomputable def pullbackHeadMapWith {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullIso : ∀ {Z : C} {e e' : ShortExactExtension X Z},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull e) (pull e'))
    (pullIsoBetween : ∀ {Z Z' : C} {β : Z ≅ Z'} {e : ShortExactExtension X Z}
        {e' : ShortExactExtension X Z'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X') β (pull e) (pull e'))
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting)
    [HasBinaryBiproduct X' X']
    (pullBaer :
      ∀ {Z : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X']
        [HasBinaryBiproduct Z Z] {e₁ e₂ sum : ShortExactExtension X Z},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull e₁) (pull e₂) (pull sum))
    (pullPushoutData :
      ∀ {Z W : C} (e : ShortExactExtension X Z) (g : Z ⟶ W)
        {out : ShortExactExtension X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull e) g (pull out)) :
    YonedaExt X Y (n + 1) →+ YonedaExt X' Y (n + 1) :=
  QuotientAddGroup.map (yonedaRelationSubgroup X Y n) (yonedaRelationSubgroup X' Y n)
    (pullbackHeadFreeHomWith (X := X) (Y := Y) f pull n)
    (pullbackHead_relationSubgroup_le (X := X) (Y := Y) f pull pullIso
      pullIsoBetween pullSplit pullBaer pullPushoutData)

@[simp]
theorem pullbackHeadMapWith_ofExtension {X' : C} (f : X' ⟶ X)
    (pull : {Z : C} → ShortExactExtension X Z → ShortExactExtension X' Z)
    (pullIso : ∀ {Z : C} {e e' : ShortExactExtension X Z},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull e) (pull e'))
    (pullIsoBetween : ∀ {Z Z' : C} {β : Z ≅ Z'} {e : ShortExactExtension X Z}
        {e' : ShortExactExtension X Z'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl X') β (pull e) (pull e'))
    (pullSplit : ∀ {Z : C} (e : ShortExactExtension X Z)
      (_ : e.shortComplex.Splitting), (pull e).shortComplex.Splitting)
    [HasBinaryBiproduct X' X']
    (pullBaer :
      ∀ {Z : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X']
        [HasBinaryBiproduct Z Z] {e₁ e₂ sum : ShortExactExtension X Z},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull e₁) (pull e₂) (pull sum))
    (pullPushoutData :
      ∀ {Z W : C} (e : ShortExactExtension X Z) (g : Z ⟶ W)
        {out : ShortExactExtension X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull e) g (pull out))
    (a : YonedaExtension X Y (n + 1)) :
    pullbackHeadMapWith f pull pullIso pullIsoBetween pullSplit pullBaer pullPushoutData
        (ofExtension (X := X) (Y := Y) (n := n) a) =
      ofExtension (X := X') (Y := Y) (n := n)
        (YonedaExtension.pullbackHeadWith f pull a) :=
  rfl

/--
For canonical MetrizableLCA pullbacks, head pullback preserves positive-degree
Yoneda relations once the remaining pullback-pushout exchange data is supplied.
-/
theorem pullbackHead_relationSubgroup_le_metrizableWithPushoutData
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) (n : ℕ)
    [HasBinaryBiproduct X' X']
    (pullPushoutData :
      ∀ {Z W : MetrizableLCA.{u}}
        (e : ShortExactExtension (C := MetrizableLCA.{u}) X Z) (g : Z ⟶ W)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f)) :
    yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y n ≤
      (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X' Y n).comap
        (pullbackHeadFreeHomWith (C := MetrizableLCA.{u}) (X := X) (Y := Y) f
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) n) :=
  pullbackHead_relationSubgroup_le (C := MetrizableLCA.{u}) (X := X) (Y := Y) f
    (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_} {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _} {_} {_} {_} h => MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_} e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {Z} [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X']
        [HasBinaryBiproduct Z Z] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _} e g {_} h => pullPushoutData e g h)

/--
Canonical MetrizableLCA head pullback on positive-degree Yoneda Ext, conditional
only on the pullback-pushout exchange data.
-/
noncomputable def pullbackHeadMap_metrizableWithPushoutData
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) (n : ℕ)
    [HasBinaryBiproduct X' X']
    (pullPushoutData :
      ∀ {Z W : MetrizableLCA.{u}}
        (e : ShortExactExtension (C := MetrizableLCA.{u}) X Z) (g : Z ⟶ W)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f)) :
    YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1) →+
      YonedaExt (C := MetrizableLCA.{u}) X' Y (n + 1) :=
  pullbackHeadMapWith (C := MetrizableLCA.{u}) (X := X) (Y := Y) f
    (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_} {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _} {_} {_} {_} h => MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_} e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {Z} [HasBinaryBiproduct X X] [HasBinaryBiproduct X' X']
        [HasBinaryBiproduct Z Z] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _} e g {_} h => pullPushoutData e g h)

@[simp]
theorem pullbackHeadMap_metrizableWithPushoutData_ofExtension
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) (n : ℕ)
    [HasBinaryBiproduct X' X']
    (pullPushoutData :
      ∀ {Z W : MetrizableLCA.{u}}
        (e : ShortExactExtension (C := MetrizableLCA.{u}) X Z) (g : Z ⟶ W)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) X W},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f))
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)) :
    pullbackHeadMap_metrizableWithPushoutData (X := X) f n pullPushoutData
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := n) a) =
      ofExtension (C := MetrizableLCA.{u}) (X := X') (Y := Y) (n := n)
        (YonedaExtension.pullbackHeadWith f
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) a) :=
  rfl

/-- Canonical MetrizableLCA head pullback preserves positive-degree Yoneda relations. -/
theorem pullbackHead_relationSubgroup_le_metrizable
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) (n : ℕ)
    [HasBinaryBiproduct X' X'] :
    yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y n ≤
      (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X' Y n).comap
        (pullbackHeadFreeHomWith (C := MetrizableLCA.{u}) (X := X) (Y := Y) f
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) n) :=
  pullbackHead_relationSubgroup_le_metrizableWithPushoutData (X := X) (Y := Y) f n
    (fun {_ _} e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)

/-- Canonical MetrizableLCA head pullback on positive-degree Yoneda Ext. -/
noncomputable def pullbackHeadMap_metrizable
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) (n : ℕ)
    [HasBinaryBiproduct X' X'] :
    YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1) →+
      YonedaExt (C := MetrizableLCA.{u}) X' Y (n + 1) :=
  pullbackHeadMap_metrizableWithPushoutData (X := X) (Y := Y) f n
    (fun {_ _} e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)

@[simp]
theorem pullbackHeadMap_metrizable_ofExtension
    {X X' Y : MetrizableLCA.{u}} (f : X' ⟶ X) (n : ℕ)
    [HasBinaryBiproduct X' X']
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)) :
    pullbackHeadMap_metrizable (X := X) f n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := n) a) =
      ofExtension (C := MetrizableLCA.{u}) (X := X') (Y := Y) (n := n)
        (YonedaExtension.pullbackHeadWith f
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) a) :=
  pullbackHeadMap_metrizableWithPushoutData_ofExtension (X := X) (Y := Y) f n
    (fun {_ _} e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)
    a

/-- Head pullback on Ext sends the strict-sequence constructor to the pulled-back generator. -/
@[simp]
theorem pullbackHeadMap_metrizable_ofStrictShortExact
    {X X' Y M : MetrizableLCA.{u}} (f : X' ⟶ X)
    [HasBinaryBiproduct X' X'] (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    pullbackHeadMap_metrizable (X := X) f 0
        (ofStrictShortExact (X := X) (Y := Y) i p zero h) =
      ofExtension (C := MetrizableLCA.{u}) (X := X') (Y := Y) (n := 0)
        (YonedaExtension.pullbackHeadWith (C := MetrizableLCA.{u}) f
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f)
          (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension) := by
  rw [ofStrictShortExact_eq_ofExtension]
  exact pullbackHeadMap_metrizable_ofExtension (X := X) (Y := Y) f 0
    ((MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension)

/-- Termwise-related extension chains define equal classes in positive-degree Ext. -/
theorem ofExtension_eq_ofExtension_of_rel {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.Rel a b) :
    ofExtension (X := X) (Y := Y) (n := n) a =
      ofExtension (X := X) (Y := Y) (n := n) b := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of a : PositiveYonedaExtFree X Y n) : PositiveYonedaExt X Y n) =
    ((FreeAbelianGroup.of b : PositiveYonedaExtFree X Y n) : PositiveYonedaExt X Y n)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.iso (X := X) (Y := Y) h)

/-- Termwise-related positive chains represent the same Yoneda Ext class. -/
theorem ofPositiveChain_eq_ofPositiveChain_of_rel
    {p q : YonedaExtension.PositiveChain X Y n}
    (h : YonedaExtension.PositiveChain.Rel p q) :
    ofPositiveChain (X := X) (Y := Y) p =
      ofPositiveChain (X := X) (Y := Y) q :=
  ofExtension_eq_ofExtension_of_rel h.toYonedaExtension

/-- Isomorphic extension chains define equal classes in positive-degree Ext. -/
theorem ofExtension_eq_ofExtension_of_relIso {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RelIso (CategoryTheory.Iso.refl X) a b) :
    ofExtension (X := X) (Y := Y) (n := n) a =
      ofExtension (X := X) (Y := Y) (n := n) b := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of a : PositiveYonedaExtFree X Y n) : PositiveYonedaExt X Y n) =
    ((FreeAbelianGroup.of b : PositiveYonedaExtFree X Y n) : PositiveYonedaExt X Y n)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.chainIso (X := X) (Y := Y) h)

/-- A split one-fold extension represents zero in local Yoneda Ext. -/
theorem ofExtension_eq_zero_of_split (e : ShortExactExtension X Y)
    (s : e.shortComplex.Splitting) :
    ofExtension (X := X) (Y := Y) (n := 0) e.toYonedaExtension =
      (0 : YonedaExt X Y 1) := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of e.toYonedaExtension : PositiveYonedaExtFree X Y 0) :
    PositiveYonedaExt X Y 0) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.split e s)

/-- A split strict short exact sequence represents zero under the strict `Ext¹` constructor. -/
theorem ofStrictShortExact_eq_zero_of_split
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero))
    (s : (ShortComplex.mk i p zero).Splitting) :
    ofStrictShortExact (X := X) (Y := Y) i p zero h =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X Y 1) := by
  rw [ofStrictShortExact_eq_ofExtension]
  exact ofExtension_eq_zero_of_split
    (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h)
    (by simpa using s)

/-- Splicing a split right-hand one-fold extension after another one-fold extension is zero. -/
theorem ofExtension_cons_eq_zero_of_right_split {Z : C}
    (e : ShortExactExtension X Z) (f : ShortExactExtension Z Y)
    (s : f.shortComplex.Splitting) :
    ofExtension (X := X) (Y := Y) (n := 1)
        (YonedaExtension.cons e f.toYonedaExtension) =
      (0 : YonedaExt X Y 2) := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of (YonedaExtension.cons e f.toYonedaExtension) :
    PositiveYonedaExtFree X Y 1) : PositiveYonedaExt X Y 1) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.leftSplit e f s)

/-- An extension chain whose rightmost one-fold extension is split represents zero. -/
theorem ofExtension_eq_zero_of_rightSplitData {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RightSplitData a) :
    ofExtension (X := X) (Y := Y) (n := n) a =
      (0 : YonedaExt X Y (n + 1)) := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of a : PositiveYonedaExtFree X Y n) :
    PositiveYonedaExt X Y n) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.rightSplit h)

/-- An extension chain containing a split one-fold factor represents zero. -/
theorem ofExtension_eq_zero_of_splitFactorData {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.SplitFactorData a) :
    ofExtension (X := X) (Y := Y) (n := n) a =
      (0 : YonedaExt X Y (n + 1)) := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of a : PositiveYonedaExtFree X Y n) :
    PositiveYonedaExt X Y n) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.splitFactor h)

/-- A positive chain with a split factor represents zero in Yoneda Ext. -/
theorem ofPositiveChain_eq_zero_of_splitFactor
    {p : YonedaExtension.PositiveChain X Y n}
    (h : YonedaExtension.PositiveChain.SplitFactorData p) :
    ofPositiveChain (X := X) (Y := Y) p = 0 :=
  ofExtension_eq_zero_of_splitFactorData h.toYonedaExtension

/-- Hom-tail pushout data identifies a chain with the pushed-out chain in local Yoneda Ext. -/
theorem ofExtension_eq_ofExtension_of_homTailData
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.HomTailData a b) :
    ofExtension (X := X) (Y := Y) (n := n) a =
      ofExtension (X := X) (Y := Y) (n := n) b := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of a : PositiveYonedaExtFree X Y n) : PositiveYonedaExt X Y n) =
    ((FreeAbelianGroup.of b : PositiveYonedaExtFree X Y n) : PositiveYonedaExt X Y n)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.homTail (X := X) (Y := Y) h)

/-- A hom-tail relation in the left chain remains an equality after right splicing. -/
theorem ofExtension_eq_ofExtension_of_homTailLeftWith
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullData : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W),
      ShortExactExtension.PullbackData e f (pull f e))
    {W : C} {m n : ℕ} {a b : YonedaExtension X W (m + 1)}
    (h : YonedaExtension.HomTailData a b) (c : YonedaExtension W Y (n + 1)) :
    ofExtension (X := X) (Y := Y) (n := n + (m + 1))
        (YonedaExtension.spliceLeftWith pull a c) =
      ofExtension (X := X) (Y := Y) (n := n + (m + 1))
        (YonedaExtension.spliceLeftWith pull b c) := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of (YonedaExtension.spliceLeftWith pull a c) :
      PositiveYonedaExtFree X Y (n + (m + 1))) : PositiveYonedaExt X Y (n + (m + 1))) =
    ((FreeAbelianGroup.of (YonedaExtension.spliceLeftWith pull b c) :
      PositiveYonedaExtFree X Y (n + (m + 1))) : PositiveYonedaExt X Y (n + (m + 1)))
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact YonedaRelGenerator.mem_relationSubgroup
    (YonedaRelGenerator.homTailLeft (X := X) (Y := Y) pull pullData h c)

/-- A one-fold extension followed by a hom tail equals its pushed-out extension. -/
theorem ofExtension_cons_ofHom_eq_of_pushoutData
    {Z : C} (e : ShortExactExtension X Z) (f : Z ⟶ Y)
    {out : ShortExactExtension X Y}
    (h : ShortExactExtension.PushoutData e f out) :
    ofExtension (X := X) (Y := Y) (n := 0)
        (YonedaExtension.cons e (YonedaExtension.ofHom f)) =
      ofExtension (X := X) (Y := Y) (n := 0) out.toYonedaExtension :=
  ofExtension_eq_ofExtension_of_homTailData
    (YonedaExtension.HomTailData.one e f h)

/-- Composing a tail hom equals recursively pushing out the tail extension. -/
theorem ofExtension_composeTailHom_eq_pushoutTailWith
    {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (h : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (a : YonedaExtension X Y (n + 1)) :
    ofExtension (X := X) (Y := Y') (n := n) (YonedaExtension.composeTailHom f a) =
      ofExtension (X := X) (Y := Y') (n := n) (YonedaExtension.pushoutTailWith f push a) :=
  ofExtension_eq_ofExtension_of_homTailData
    (YonedaExtension.pushoutTailWithData f push h a)

/-- Tail hom composition respects termwise related chains in Ext. -/
theorem ofExtension_composeTailHom_eq_of_rel {Y' : C} (f : Y ⟶ Y')
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.Rel a b) :
    ofExtension (X := X) (Y := Y') (n := n) (YonedaExtension.composeTailHom f a) =
      ofExtension (X := X) (Y := Y') (n := n) (YonedaExtension.composeTailHom f b) :=
  ofExtension_eq_ofExtension_of_rel (YonedaExtension.Rel.composeTailHom f h)

/-- Tail hom composition respects recursively isomorphic chains in Ext. -/
theorem ofExtension_composeTailHom_eq_of_relIso {Y' : C} (f : Y ⟶ Y')
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RelIso (CategoryTheory.Iso.refl X) a b) :
    ofExtension (X := X) (Y := Y') (n := n) (YonedaExtension.composeTailHom f a) =
      ofExtension (X := X) (Y := Y') (n := n) (YonedaExtension.composeTailHom f b) :=
  ofExtension_eq_ofExtension_of_relIso (YonedaExtension.RelIso.composeTailHom f h)

/-- A tail hom composed after a split one-fold MetrizableLCA extension is zero in Ext. -/
theorem ofExtension_composeTailHom_eq_zero_of_metrizable_split
    {X Y Y' : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y)
    (s : e.shortComplex.Splitting) (f : Y ⟶ Y') :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (YonedaExtension.composeTailHom f e.toYonedaExtension) =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X Y' 1) := by
  rw [YonedaExt.ofExtension_composeTailHom_eq_pushoutTailWith f
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g)
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushoutData e g)
    e.toYonedaExtension]
  simpa [ShortExactExtension.toYonedaExtension, YonedaExtension.pushoutTailWith,
    Category.id_comp] using
    (YonedaExt.ofExtension_eq_zero_of_split
      (MetrizableLCA.shortExactExtensionPushout e f)
      (MetrizableLCA.shortExactExtensionPushoutSplitting e f s))

/-- Pulling back a split one-fold MetrizableLCA extension is zero in Ext. -/
theorem pullbackHeadOfExtension_eq_zero_of_metrizable_split
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y)
    (s : e.shortComplex.Splitting) (f : X' ⟶ X) :
    YonedaExt.pullbackHeadOfExtensionWith (C := MetrizableLCA.{u}) f
        (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f)
        e.toYonedaExtension =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X' Y 1) := by
  simpa [YonedaExt.pullbackHeadOfExtensionWith, ShortExactExtension.toYonedaExtension,
    YonedaExtension.pullbackHeadWith] using
    (YonedaExt.ofExtension_eq_zero_of_split
      (MetrizableLCA.shortExactExtensionPullback e f)
      (MetrizableLCA.shortExactExtensionPullbackSplitting e f s))

/-- Head pullback respects termwise related MetrizableLCA chains in Ext. -/
theorem pullbackHeadOfExtension_eq_of_metrizable_rel
    {X X' Y : MetrizableLCA.{u}} {n : ℕ}
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.Rel a b) (f : X' ⟶ X) :
    YonedaExt.pullbackHeadOfExtensionWith (C := MetrizableLCA.{u}) f
        (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) a =
      YonedaExt.pullbackHeadOfExtensionWith (C := MetrizableLCA.{u}) f
        (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) b :=
  YonedaExt.ofExtension_eq_ofExtension_of_rel
    (MetrizableLCA.yonedaExtensionPullbackHeadRel f h)

/-- Head pullback respects recursively isomorphic MetrizableLCA chains in Ext. -/
theorem pullbackHeadOfExtension_eq_of_metrizable_relIso
    {X X' Y : MetrizableLCA.{u}} {n : ℕ}
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RelIso (CategoryTheory.Iso.refl X) a b) (f : X' ⟶ X) :
    YonedaExt.pullbackHeadOfExtensionWith (C := MetrizableLCA.{u}) f
        (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) a =
      YonedaExt.pullbackHeadOfExtensionWith (C := MetrizableLCA.{u}) f
        (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) b :=
  YonedaExt.ofExtension_eq_ofExtension_of_relIso
    (MetrizableLCA.yonedaExtensionPullbackHeadRelIso f h)

/-- Pulling back along the identity does not change the Ext class of a MetrizableLCA chain. -/
theorem ofExtension_pullbackHeadId_eq
    {X Y : MetrizableLCA.{u}} {n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)) :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (YonedaExtension.pullbackHeadWith (C := MetrizableLCA.{u}) (𝟙 X)
          (fun {_} e => MetrizableLCA.shortExactExtensionPullback e (𝟙 X)) a) =
      YonedaExt.ofExtension (C := MetrizableLCA.{u}) a :=
  YonedaExt.ofExtension_eq_ofExtension_of_rel
    (MetrizableLCA.yonedaExtensionPullbackHeadIdRel a)

/-- Pushing out a one-fold MetrizableLCA extension along the identity preserves its Ext class. -/
theorem ofExtension_pushoutTailId_eq
    {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (MetrizableLCA.shortExactExtensionPushout e (𝟙 Y)).toYonedaExtension =
      YonedaExt.ofExtension (C := MetrizableLCA.{u}) e.toYonedaExtension :=
  YonedaExt.ofExtension_eq_ofExtension_of_rel
    (MetrizableLCA.yonedaExtensionPushoutTailIdRel e)

/-- Pulling back an identity-tail pushout preserves the pulled-back Ext generator. -/
theorem ofExtension_pullbackPushoutTailId_eq
    {X X' Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) (f : X' ⟶ X) :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (MetrizableLCA.shortExactExtensionPullback
          (MetrizableLCA.shortExactExtensionPushout e (𝟙 Y)) f).toYonedaExtension =
      YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (MetrizableLCA.shortExactExtensionPullback e f).toYonedaExtension :=
  YonedaExt.ofExtension_eq_ofExtension_of_rel
    (MetrizableLCA.yonedaExtensionPullbackPushoutTailIdRel e f)

/-- Head pullback sends a MetrizableLCA right-split chain to zero in Ext. -/
theorem pullbackHeadOfExtension_eq_zero_of_metrizable_rightSplitData
    {X X' Y : MetrizableLCA.{u}} {n : ℕ}
    {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RightSplitData a) (f : X' ⟶ X) :
    YonedaExt.pullbackHeadOfExtensionWith (C := MetrizableLCA.{u}) f
        (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) a =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X' Y (n + 1)) :=
  YonedaExt.ofExtension_eq_zero_of_rightSplitData
    (YonedaExtension.RightSplitData.pullbackHeadWith f
      (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f)
      (fun {_} e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s) h)

/-- Head pullback sends a MetrizableLCA chain with a split factor to zero in Ext. -/
theorem pullbackHeadOfExtension_eq_zero_of_metrizable_splitFactorData
    {X X' Y : MetrizableLCA.{u}} {n : ℕ}
    {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.SplitFactorData a) (f : X' ⟶ X) :
    YonedaExt.pullbackHeadOfExtensionWith (C := MetrizableLCA.{u}) f
        (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f) a =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X' Y (n + 1)) :=
  YonedaExt.ofExtension_eq_zero_of_splitFactorData
    (YonedaExtension.SplitFactorData.pullbackHeadWith f
      (fun {_} e => MetrizableLCA.shortExactExtensionPullback e f)
      (fun {_} e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s) h)

/-- Canonical tail pushout sends a MetrizableLCA right-split chain to zero in Ext. -/
theorem ofExtension_pushoutTailWith_eq_zero_of_metrizable_rightSplitData
    {X Y Y' : MetrizableLCA.{u}} {n : ℕ}
    {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RightSplitData a) (f : Y ⟶ Y') :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (YonedaExtension.pushoutTailWith f
          (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g) a) =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X Y' (n + 1)) :=
  YonedaExt.ofExtension_eq_zero_of_rightSplitData
    (YonedaExtension.RightSplitData.pushoutTailWith f
      (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g)
      (fun {_ _} e g s => MetrizableLCA.shortExactExtensionPushoutSplitting e g s) h)

/-- Canonical tail pushout sends a MetrizableLCA chain with a split factor to zero in Ext. -/
theorem ofExtension_pushoutTailWith_eq_zero_of_metrizable_splitFactorData
    {X Y Y' : MetrizableLCA.{u}} {n : ℕ}
    {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.SplitFactorData a) (f : Y ⟶ Y') :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (YonedaExtension.pushoutTailWith f
          (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g) a) =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X Y' (n + 1)) :=
  YonedaExt.ofExtension_eq_zero_of_splitFactorData
    (YonedaExtension.SplitFactorData.pushoutTailWith f
      (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g)
      (fun {_ _} e g s => MetrizableLCA.shortExactExtensionPushoutSplitting e g s) h)

/-- Tail hom composition sends a MetrizableLCA right-split chain to zero in Ext. -/
theorem ofExtension_composeTailHom_eq_zero_of_metrizable_rightSplitData
    {X Y Y' : MetrizableLCA.{u}} {n : ℕ}
    {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.RightSplitData a) (f : Y ⟶ Y') :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (YonedaExtension.composeTailHom f a) =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X Y' (n + 1)) := by
  rw [YonedaExt.ofExtension_composeTailHom_eq_pushoutTailWith f
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g)
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushoutData e g)
    a]
  exact ofExtension_pushoutTailWith_eq_zero_of_metrizable_rightSplitData h f

/-- Tail hom composition sends a MetrizableLCA chain with a split factor to zero in Ext. -/
theorem ofExtension_composeTailHom_eq_zero_of_metrizable_splitFactorData
    {X Y Y' : MetrizableLCA.{u}} {n : ℕ}
    {a : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.SplitFactorData a) (f : Y ⟶ Y') :
    YonedaExt.ofExtension (C := MetrizableLCA.{u})
        (YonedaExtension.composeTailHom f a) =
      (0 : YonedaExt (C := MetrizableLCA.{u}) X Y' (n + 1)) := by
  rw [YonedaExt.ofExtension_composeTailHom_eq_pushoutTailWith f
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g)
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushoutData e g)
    a]
  exact ofExtension_pushoutTailWith_eq_zero_of_metrizable_splitFactorData h f

/-- A positive-degree relation of the form `sum - a - b` gives addition in local Yoneda Ext. -/
theorem ofExtension_eq_add_of_relation_mem {a b sum : YonedaExtension X Y (n + 1)}
    (h : FreeAbelianGroup.of sum - FreeAbelianGroup.of a - FreeAbelianGroup.of b ∈
      yonedaRelationSubgroup X Y n) :
    ofExtension (X := X) (Y := Y) (n := n) sum =
      ofExtension (X := X) (Y := Y) (n := n) a +
        ofExtension (X := X) (Y := Y) (n := n) b := by
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of sum : PositiveYonedaExtFree X Y n) :
    PositiveYonedaExt X Y n) =
      ((FreeAbelianGroup.of a + FreeAbelianGroup.of b : PositiveYonedaExtFree X Y n) :
        PositiveYonedaExt X Y n)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h

/-- A witnessed Baer sum is addition in local one-fold Yoneda Ext. -/
theorem ofExtension_eq_add_of_baer [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
    ofExtension (X := X) (Y := Y) (n := 0) sum.toYonedaExtension =
      ofExtension (X := X) (Y := Y) (n := 0) e₁.toYonedaExtension +
        ofExtension (X := X) (Y := Y) (n := 0) e₂.toYonedaExtension := by
  exact ofExtension_eq_add_of_relation_mem (X := X) (Y := Y) (n := 0)
    (a := e₁.toYonedaExtension) (b := e₂.toYonedaExtension) (sum := sum.toYonedaExtension) <|
    YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.baer (X := X) (Y := Y) h)

/-- A witnessed positive-degree Baer sum is addition in local Yoneda Ext. -/
theorem ofExtension_eq_add_of_baerChain {a b sum : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.BaerSumData a b sum) :
    ofExtension (X := X) (Y := Y) (n := n) sum =
      ofExtension (X := X) (Y := Y) (n := n) a +
        ofExtension (X := X) (Y := Y) (n := n) b := by
  exact ofExtension_eq_add_of_relation_mem (X := X) (Y := Y) (n := n) (a := a) (b := b)
    (sum := sum) <|
    YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.baerChain (X := X) (Y := Y) h)

/-- A witnessed Baer sum of positive chains is addition in local Yoneda Ext. -/
theorem ofPositiveChain_eq_add_of_baerChain
    {a b sum : YonedaExtension.PositiveChain X Y n}
    (h : YonedaExtension.PositiveChain.BaerSumData a b sum) :
    ofPositiveChain (X := X) (Y := Y) sum =
      ofPositiveChain (X := X) (Y := Y) a +
        ofPositiveChain (X := X) (Y := Y) b :=
  ofExtension_eq_add_of_baerChain h.toYonedaExtension

/-- A Baer sum in the leftmost one-fold factor remains addition after a fixed positive tail. -/
theorem ofExtension_eq_add_of_baerHead [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {Z : C} {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (tail : YonedaExtension Y Z (n + 1)) :
    ofExtension (X := X) (Y := Z) (n := n + 1) (YonedaExtension.cons sum tail) =
      ofExtension (X := X) (Y := Z) (n := n + 1) (YonedaExtension.cons e₁ tail) +
        ofExtension (X := X) (Y := Z) (n := n + 1) (YonedaExtension.cons e₂ tail) := by
  exact ofExtension_eq_add_of_baerChain
    (YonedaExtension.BaerSumData.head h tail)

/-- Baer addition, represented by the additive group operation on the local Ext group. -/
noncomputable def baer_sum (a b : YonedaExt X Y n) : YonedaExt X Y n :=
  a + b

theorem baer_sum_eq_add (a b : YonedaExt X Y n) :
    baer_sum a b = a + b :=
  rfl

@[simp]
theorem baer_sum_zero_left (a : YonedaExt X Y n) :
    baer_sum 0 a = a := by
  simp [baer_sum]

@[simp]
theorem baer_sum_zero_right (a : YonedaExt X Y n) :
    baer_sum a 0 = a := by
  simp [baer_sum]

theorem baer_sum_comm (a b : YonedaExt X Y n) :
    baer_sum a b = baer_sum b a := by
  simp [baer_sum, add_comm]

theorem baer_sum_assoc (a b c : YonedaExt X Y n) :
    baer_sum (baer_sum a b) c = baer_sum a (baer_sum b c) := by
  simp [baer_sum, add_assoc]

@[simp]
theorem baer_sum_neg_left (a : YonedaExt X Y n) :
    baer_sum (-a) a = 0 := by
  simp [baer_sum]

@[simp]
theorem baer_sum_neg_right (a : YonedaExt X Y n) :
    baer_sum a (-a) = 0 := by
  simp [baer_sum]

theorem baer_sum_neg_right_eq_sub (a b : YonedaExt X Y n) :
    baer_sum a (-b) = a - b := by
  simp [baer_sum, sub_eq_add_neg]

theorem baer_sum_neg_left_eq_sub (a b : YonedaExt X Y n) :
    baer_sum (-a) b = b - a := by
  simp [baer_sum, sub_eq_add_neg, add_comm]

theorem baer_sum_sub_left (a b c : YonedaExt X Y n) :
    baer_sum (a - b) c = baer_sum a c - b := by
  simp [baer_sum, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

theorem baer_sum_sub_right (a b c : YonedaExt X Y n) :
    baer_sum a (b - c) = baer_sum a b - c := by
  simp [baer_sum, sub_eq_add_neg, add_assoc]

theorem positiveYonedaExtCast_baer_sum {X Y : C} {n n' : ℕ} (h : n = n')
    (a b : YonedaExt (C := C) X Y (Nat.succ n)) :
    positiveYonedaExtCast (C := C) (X := X) (Y := Y) h
        (baer_sum a b) =
      (by
        exact baer_sum (C := C) (X := X) (Y := Y) (n := Nat.succ n')
          (by
            change PositiveYonedaExt (C := C) X Y n'
            exact positiveYonedaExtCast (C := C) (X := X) (Y := Y) h
              (a : PositiveYonedaExt (C := C) X Y n))
          (by
            change PositiveYonedaExt (C := C) X Y n'
            exact positiveYonedaExtCast (C := C) (X := X) (Y := Y) h
              (b : PositiveYonedaExt (C := C) X Y n))) := by
  dsimp [baer_sum]
  exact positiveYonedaExtCast_add h a b

/-- A relation of the form `sum - a - b` computes the `baer_sum` operation. -/
theorem baer_sum_ofExtension_eq_of_relation_mem {a b sum : YonedaExtension X Y (n + 1)}
    (h : FreeAbelianGroup.of sum - FreeAbelianGroup.of a - FreeAbelianGroup.of b ∈
      yonedaRelationSubgroup X Y n) :
    baer_sum
        (ofExtension (X := X) (Y := Y) (n := n) a)
        (ofExtension (X := X) (Y := Y) (n := n) b) =
      ofExtension (X := X) (Y := Y) (n := n) sum := by
  dsimp [baer_sum]
  exact (ofExtension_eq_add_of_relation_mem h).symm

/-- A witnessed Baer sum computes the `baer_sum` operation on one-fold extensions. -/
theorem baer_sum_ofExtension_eq_of_baer [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
    baer_sum
        (ofExtension (X := X) (Y := Y) (n := 0) e₁.toYonedaExtension)
        (ofExtension (X := X) (Y := Y) (n := 0) e₂.toYonedaExtension) =
      ofExtension (X := X) (Y := Y) (n := 0) sum.toYonedaExtension := by
  dsimp [baer_sum]
  exact (ofExtension_eq_add_of_baer h).symm

/-- A witnessed Baer sum of strict short exact sequences is addition in `Ext¹`. -/
theorem ofStrictShortExact_eq_add_of_baer
    {X Y M₁ M₂ Msum : MetrizableLCA.{u}}
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    (i₁ : Y ⟶ M₁) (p₁ : M₁ ⟶ X) (zero₁ : i₁ ≫ p₁ = 0)
    (h₁ : MetrizableLCA.strictShortExact (ShortComplex.mk i₁ p₁ zero₁))
    (i₂ : Y ⟶ M₂) (p₂ : M₂ ⟶ X) (zero₂ : i₂ ≫ p₂ = 0)
    (h₂ : MetrizableLCA.strictShortExact (ShortComplex.mk i₂ p₂ zero₂))
    (isum : Y ⟶ Msum) (psum : Msum ⟶ X) (zerosum : isum ≫ psum = 0)
    (hsum : MetrizableLCA.strictShortExact (ShortComplex.mk isum psum zerosum))
    (hBaer :
      ShortExactExtension.BaerSumData
        (C := MetrizableLCA.{u})
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i₁ p₁ zero₁ h₁)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i₂ p₂ zero₂ h₂)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact isum psum zerosum hsum)) :
    ofStrictShortExact (X := X) (Y := Y) isum psum zerosum hsum =
      ofStrictShortExact (X := X) (Y := Y) i₁ p₁ zero₁ h₁ +
        ofStrictShortExact (X := X) (Y := Y) i₂ p₂ zero₂ h₂ := by
  simpa [ofStrictShortExact_eq_ofExtension] using
    (ofExtension_eq_add_of_baer (C := MetrizableLCA.{u}) hBaer)

/-- The public `baer_sum` operation computes witnessed Baer sums of strict short exact sequences. -/
theorem baer_sum_ofStrictShortExact_eq_of_baer
    {X Y M₁ M₂ Msum : MetrizableLCA.{u}}
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    (i₁ : Y ⟶ M₁) (p₁ : M₁ ⟶ X) (zero₁ : i₁ ≫ p₁ = 0)
    (h₁ : MetrizableLCA.strictShortExact (ShortComplex.mk i₁ p₁ zero₁))
    (i₂ : Y ⟶ M₂) (p₂ : M₂ ⟶ X) (zero₂ : i₂ ≫ p₂ = 0)
    (h₂ : MetrizableLCA.strictShortExact (ShortComplex.mk i₂ p₂ zero₂))
    (isum : Y ⟶ Msum) (psum : Msum ⟶ X) (zerosum : isum ≫ psum = 0)
    (hsum : MetrizableLCA.strictShortExact (ShortComplex.mk isum psum zerosum))
    (hBaer :
      ShortExactExtension.BaerSumData
        (C := MetrizableLCA.{u})
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i₁ p₁ zero₁ h₁)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i₂ p₂ zero₂ h₂)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact isum psum zerosum hsum)) :
    baer_sum
        (ofStrictShortExact (X := X) (Y := Y) i₁ p₁ zero₁ h₁)
        (ofStrictShortExact (X := X) (Y := Y) i₂ p₂ zero₂ h₂) =
      ofStrictShortExact (X := X) (Y := Y) isum psum zerosum hsum := by
  dsimp [baer_sum]
  exact (ofStrictShortExact_eq_add_of_baer i₁ p₁ zero₁ h₁ i₂ p₂ zero₂ h₂
    isum psum zerosum hsum hBaer).symm

/--
The Baer sum of two strict short exact sequences is represented by the canonical
Baer-sum extension.
-/
theorem baer_sum_ofStrictShortExact_eq_canonicalBaerSum
    {X Y M₁ M₂ : MetrizableLCA.{u}}
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    (i₁ : Y ⟶ M₁) (p₁ : M₁ ⟶ X) (zero₁ : i₁ ≫ p₁ = 0)
    (h₁ : MetrizableLCA.strictShortExact (ShortComplex.mk i₁ p₁ zero₁))
    (i₂ : Y ⟶ M₂) (p₂ : M₂ ⟶ X) (zero₂ : i₂ ≫ p₂ = 0)
    (h₂ : MetrizableLCA.strictShortExact (ShortComplex.mk i₂ p₂ zero₂)) :
    baer_sum
        (ofStrictShortExact (X := X) (Y := Y) i₁ p₁ zero₁ h₁)
        (ofStrictShortExact (X := X) (Y := Y) i₂ p₂ zero₂ h₂) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := 0)
        (ShortExactExtension.toYonedaExtension
          (MetrizableLCA.shortExactExtensionBaerSum
            (MetrizableLCA.shortExactExtensionOfStrictShortExact i₁ p₁ zero₁ h₁)
            (MetrizableLCA.shortExactExtensionOfStrictShortExact i₂ p₂ zero₂ h₂))) := by
  simpa [ofStrictShortExact_eq_ofExtension] using
    (baer_sum_ofExtension_eq_of_baer (C := MetrizableLCA.{u})
      (MetrizableLCA.shortExactExtensionBaerSumData
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i₁ p₁ zero₁ h₁)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i₂ p₂ zero₂ h₂)))

/-- A witnessed positive-degree Baer sum computes the `baer_sum` operation. -/
theorem baer_sum_ofExtension_eq_of_baerChain
    {a b sum : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.BaerSumData a b sum) :
    baer_sum
        (ofExtension (X := X) (Y := Y) (n := n) a)
        (ofExtension (X := X) (Y := Y) (n := n) b) =
      ofExtension (X := X) (Y := Y) (n := n) sum := by
  dsimp [baer_sum]
  exact (ofExtension_eq_add_of_baerChain h).symm

/-- A witnessed Baer sum of positive chains computes the public `baer_sum` operation. -/
theorem baer_sum_ofPositiveChain_eq_of_baerChain
    {a b sum : YonedaExtension.PositiveChain X Y n}
    (h : YonedaExtension.PositiveChain.BaerSumData a b sum) :
    baer_sum
        (ofPositiveChain (X := X) (Y := Y) a)
        (ofPositiveChain (X := X) (Y := Y) b) =
      ofPositiveChain (X := X) (Y := Y) sum := by
  dsimp [baer_sum]
  exact (ofPositiveChain_eq_add_of_baerChain h).symm

/-- A Baer sum in the leftmost one-fold factor computes `baer_sum` after a fixed positive tail. -/
theorem baer_sum_ofExtension_eq_of_baerHead [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {Z : C} {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (tail : YonedaExtension Y Z (n + 1)) :
    baer_sum
        (ofExtension (X := X) (Y := Z) (n := n + 1) (YonedaExtension.cons e₁ tail))
        (ofExtension (X := X) (Y := Z) (n := n + 1) (YonedaExtension.cons e₂ tail)) =
      ofExtension (X := X) (Y := Z) (n := n + 1) (YonedaExtension.cons sum tail) := by
  dsimp [baer_sum]
  exact (ofExtension_eq_add_of_baerHead h tail).symm

section LeftProduct

variable {Z : C}

/-- The free abelian group map induced by splicing a one-fold extension on the left. -/
def consLeftFreeHom (e : ShortExactExtension X Y) (n : ℕ) :
    PositiveYonedaExtFree Y Z n →+ PositiveYonedaExtFree X Z (n + 1) :=
  FreeAbelianGroup.map (YonedaExtension.consLeftMap e n)

private theorem consLeft_homTailLeft_mem {W : C} {m n : ℕ}
    (e : ShortExactExtension X Y)
    (pull : {A B V : C} → (A ⟶ B) → ShortExactExtension B V →
      ShortExactExtension A V)
    (pullData : ∀ {A B V : C} (f : A ⟶ B) (e : ShortExactExtension B V),
      ShortExactExtension.PullbackData e f (pull f e))
    {a b : YonedaExtension Y W (m + 1)}
    (h : YonedaExtension.HomTailData a b)
    (c : YonedaExtension W Z (n + 1)) :
    FreeAbelianGroup.of (YonedaExtension.cons e
        (YonedaExtension.spliceLeftWith pull a c)) -
      FreeAbelianGroup.of (YonedaExtension.cons e
        (YonedaExtension.spliceLeftWith pull b c)) ∈
      yonedaRelationSubgroup X Z (n + (m + 1) + 1) := by
  have hmem := YonedaRelGenerator.mem_relationSubgroup
    (YonedaRelGenerator.homTailLeft (X := X) (Y := Z) pull pullData
      (YonedaExtension.HomTailData.cons e h) c)
  exact hmem

/-- Left splicing by a fixed one-fold extension preserves the local Yoneda relations. -/
theorem consLeft_relationSubgroup_le (e : ShortExactExtension X Y) (n : ℕ) :
    yonedaRelationSubgroup Y Z n ≤
      (yonedaRelationSubgroup X Z (n + 1)).comap
        (consLeftFreeHom (X := X) (Y := Y) (Z := Z) e n) := by
  rw [yonedaRelationSubgroup]
  refine (AddSubgroup.closure_le _).mpr ?_
  intro z hz
  change consLeftFreeHom (X := X) (Y := Y) (Z := Z) e n z ∈
    yonedaRelationSubgroup X Z (n + 1)
  cases hz with
  | iso h =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap, map_sub] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.iso (X := X) (Y := Z)
            (YonedaExtension.Rel.cons (ShortExactExtension.Iso.refl e) h))
  | chainIso h =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap, map_sub] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.chainIso (X := X) (Y := Z)
            (YonedaExtension.RelIso.cons (ShortExactExtension.IsoBetween.refl e) h))
  | split f s =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap] using
        YonedaRelGenerator.mem_relationSubgroup (YonedaRelGenerator.leftSplit e f s)
  | leftSplit g f s =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.rightSplit (X := X) (Y := Z)
            (YonedaExtension.RightSplitData.cons e
              (YonedaExtension.RightSplitData.cons g
                (YonedaExtension.RightSplitData.one f s))))
  | rightSplit h =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.rightSplit (X := X) (Y := Z)
            (YonedaExtension.RightSplitData.cons e h))
  | splitFactor h =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.splitFactor (X := X) (Y := Z)
            (YonedaExtension.SplitFactorData.cons e h))
  | homTail h =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap, map_sub] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.homTail (X := X) (Y := Z)
            (YonedaExtension.HomTailData.cons e h))
  | homTailLeft pull pullData h c =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap, map_sub,
        YonedaExtension.spliceLeftWith] using
        consLeft_homTailLeft_mem (X := X) (Z := Z) e pull pullData h c
  | baer h =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap, map_sub] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.baerChain (X := X) (Y := Z)
            (YonedaExtension.BaerSumData.cons e (YonedaExtension.BaerSumData.one h)))
  | baerChain h =>
      simpa [consLeftFreeHom, YonedaExtension.consLeftMap, map_sub] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.baerChain (X := X) (Y := Z)
            (YonedaExtension.BaerSumData.cons e h))

/-- The free abelian group map induced by splicing a fixed arbitrary left chain. -/
def leftProductByYonedaExtensionFreeHomWith
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    {X Y Z : C} : {m : ℕ} →
      YonedaExtension X Y m → (n : ℕ) →
        PositiveYonedaExtFree Y Z n →+ PositiveYonedaExtFree X Z (n + m)
  | 0, YonedaExtension.ofHom f, n =>
      pullbackHeadFreeHomWith (X := Y) (Y := Z) f (fun {_} e => pull f e) n
  | m + 1, YonedaExtension.cons e tail, n => by
      have hidx : n + m + 1 = n + (m + 1) := by omega
      exact hidx ▸ ((consLeftFreeHom e (n + m)).comp
        (leftProductByYonedaExtensionFreeHomWith (Z := Z) pull tail n))

@[simp]
theorem leftProductByYonedaExtensionFreeHomWith_of
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    {m : ℕ} (a : YonedaExtension X Y m) (b : YonedaExtension Y Z (n + 1)) :
    leftProductByYonedaExtensionFreeHomWith (Z := Z) pull a n
        (FreeAbelianGroup.of b) =
      FreeAbelianGroup.of (YonedaExtension.spliceLeftWith pull a b) :=
  by
    induction a with
    | ofHom f =>
        rfl
    | cons e tail ih =>
        simp only [leftProductByYonedaExtensionFreeHomWith]
        change consLeftFreeHom e _
          ((leftProductByYonedaExtensionFreeHomWith (Z := Z) pull tail n)
            (FreeAbelianGroup.of b)) = _
        rw [ih]
        rfl

/--
Under the same head-pullback compatibility data used for degree-zero maps,
splicing a fixed arbitrary left Yoneda chain preserves all right-variable
Yoneda relations.
-/
theorem leftProductByYonedaExtension_relationSubgroup_leWith
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out)) :
    {X Y Z : C} → {m : ℕ} →
      (a : YonedaExtension X Y m) → (n : ℕ) →
        yonedaRelationSubgroup Y Z n ≤
          (yonedaRelationSubgroup X Z (n + m)).comap
            (leftProductByYonedaExtensionFreeHomWith (Z := Z) pull a n)
  | X, Y, Z, 0, YonedaExtension.ofHom f, n => by
      simpa [leftProductByYonedaExtensionFreeHomWith, YonedaExtension.spliceLeftWith] using
        (pullbackHead_relationSubgroup_le (C := C) (X := Y) (Y := Z) (X' := X) f
          (fun {_} e => pull f e)
          (fun {_} {_ _} h => pullIso f h)
          (fun {_ _} {_} {_} {_} h => pullIsoBetween f h)
          (fun {_} e s => pullSplit f e s)
          (fun {W} [HasBinaryBiproduct Y Y] [HasBinaryBiproduct X X]
              [HasBinaryBiproduct W W] {_ _ _} h => pullBaer f h)
          (fun {_ _} e g {_} h => pullPushoutData f e g h))
  | X, Y, Z, m + 1, YonedaExtension.cons e tail, n => by
      intro z hz
      have htail :=
        leftProductByYonedaExtension_relationSubgroup_leWith pull pullIso
          pullIsoBetween pullSplit pullBaer pullPushoutData tail n hz
      have hhead := consLeft_relationSubgroup_le (X := X) (Z := Z) e (n + m) htail
      exact hhead

/--
Splicing by a fixed arbitrary left Yoneda chain, descended to the right Ext
quotient under the supplied head-pullback compatibility data.
-/
noncomputable def leftProductByYonedaExtensionWith
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} (a : YonedaExtension X Y m) (n : ℕ) :
    YonedaExt Y Z (n + 1) →+ YonedaExt X Z ((n + m) + 1) :=
  QuotientAddGroup.map (yonedaRelationSubgroup Y Z n) (yonedaRelationSubgroup X Z (n + m))
    (leftProductByYonedaExtensionFreeHomWith (Z := Z) pull a n)
    (leftProductByYonedaExtension_relationSubgroup_leWith pull pullIso pullIsoBetween
      pullSplit pullBaer pullPushoutData a n)

@[simp]
theorem leftProductByYonedaExtensionWith_ofExtension
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} (a : YonedaExtension X Y m) (b : YonedaExtension Y Z (n + 1)) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n (ofExtension (X := Y) (Y := Z) (n := n) b) =
      ofExtension (X := X) (Y := Z) (n := n + m)
        (YonedaExtension.spliceLeftWith pull a b) :=
  by
    dsimp [leftProductByYonedaExtensionWith, ofExtension]
    calc
      (QuotientAddGroup.map (yonedaRelationSubgroup Y Z n)
            (yonedaRelationSubgroup X Z (n + m))
            (leftProductByYonedaExtensionFreeHomWith (Z := Z) pull a n)
            (leftProductByYonedaExtension_relationSubgroup_leWith pull pullIso
              pullIsoBetween pullSplit pullBaer pullPushoutData a n))
          ((FreeAbelianGroup.of b : PositiveYonedaExtFree Y Z n) :
            PositiveYonedaExt Y Z n) =
          ((leftProductByYonedaExtensionFreeHomWith (Z := Z) pull a n
              (FreeAbelianGroup.of b) : PositiveYonedaExtFree X Z (n + m)) :
            PositiveYonedaExt X Z (n + m)) := by
            simp
      _ = ((FreeAbelianGroup.of (YonedaExtension.spliceLeftWith pull a b) :
            PositiveYonedaExtFree X Z (n + m)) :
            PositiveYonedaExt X Z (n + m)) := by
            rw [leftProductByYonedaExtensionFreeHomWith_of]

/-- Termwise-related arbitrary left chains give the same spliced class on generators. -/
theorem leftProductByYonedaExtensionWith_ofExtension_eq_of_rel
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a a' : YonedaExtension X Y m}
    (h : YonedaExtension.Rel a a') (b : YonedaExtension Y Z (n + 1)) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n (ofExtension (X := Y) (Y := Z) (n := n) b) =
      leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a' n (ofExtension (X := Y) (Y := Z) (n := n) b) := by
  rw [leftProductByYonedaExtensionWith_ofExtension,
    leftProductByYonedaExtensionWith_ofExtension]
  exact ofExtension_eq_ofExtension_of_rel (h.spliceLeftWith pull b)

/-- Termwise-related arbitrary left chains induce the same conditional homomorphism. -/
theorem leftProductByYonedaExtensionWith_eq_of_rel
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a a' : YonedaExtension X Y m}
    (h : YonedaExtension.Rel a a') (n : ℕ) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n =
      leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a' n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro b
  change leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
      pullBaer pullPushoutData a n
      (ofExtension (X := Y) (Y := Z) (n := n) b) =
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
      pullBaer pullPushoutData a' n
      (ofExtension (X := Y) (Y := Z) (n := n) b)
  exact leftProductByYonedaExtensionWith_ofExtension_eq_of_rel
    pull pullIso pullIsoBetween pullSplit pullBaer pullPushoutData h b

/-- An arbitrary fixed left chain with a split factor acts by zero on generators. -/
theorem leftProductByYonedaExtensionWith_ofExtension_eq_zero_of_splitFactor
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a : YonedaExtension X Y (m + 1)}
    (h : YonedaExtension.SplitFactorData a) (b : YonedaExtension Y Z (n + 1)) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n
        (ofExtension (X := Y) (Y := Z) (n := n) b) =
      (0 : YonedaExt X Z ((n + (m + 1)) + 1)) := by
  rw [leftProductByYonedaExtensionWith_ofExtension]
  exact ofExtension_eq_zero_of_splitFactorData (h.spliceLeftWith pull b)

/-- An arbitrary fixed left chain with a split factor induces the zero homomorphism. -/
theorem leftProductByYonedaExtensionWith_eq_zero_of_splitFactor
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a : YonedaExtension X Y (m + 1)}
    (h : YonedaExtension.SplitFactorData a) (n : ℕ) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n = 0 := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro b
  change leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
      pullBaer pullPushoutData a n
      (ofExtension (X := Y) (Y := Z) (n := n) b) = 0
  exact leftProductByYonedaExtensionWith_ofExtension_eq_zero_of_splitFactor
    pull pullIso pullIsoBetween pullSplit pullBaer pullPushoutData h b

/-- Arbitrary fixed-left Baer relations remain additive on generators. -/
theorem leftProductByYonedaExtensionWith_ofExtension_eq_add_of_baerLeftChain
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a b sum : YonedaExtension X Y (m + 1)}
    (h : YonedaExtension.BaerSumData a b sum) (c : YonedaExtension Y Z (n + 1)) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData sum n
        (ofExtension (X := Y) (Y := Z) (n := n) c) =
      leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
          pullBaer pullPushoutData a n
          (ofExtension (X := Y) (Y := Z) (n := n) c) +
        leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
          pullBaer pullPushoutData b n
          (ofExtension (X := Y) (Y := Z) (n := n) c) := by
  rw [leftProductByYonedaExtensionWith_ofExtension,
    leftProductByYonedaExtensionWith_ofExtension,
    leftProductByYonedaExtensionWith_ofExtension]
  exact ofExtension_eq_add_of_baerChain (h.spliceLeftWith pull c)

/-- Arbitrary fixed-left Baer relations give additive conditional homomorphisms. -/
theorem leftProductByYonedaExtensionWith_eq_add_of_baerLeftChain
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a b sum : YonedaExtension X Y (m + 1)}
    (h : YonedaExtension.BaerSumData a b sum) (n : ℕ) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData sum n =
      leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
          pullBaer pullPushoutData a n +
        leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
          pullBaer pullPushoutData b n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro c
  change leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
      pullBaer pullPushoutData sum n
      (ofExtension (X := Y) (Y := Z) (n := n) c) =
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n
        (ofExtension (X := Y) (Y := Z) (n := n) c) +
      leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData b n
        (ofExtension (X := Y) (Y := Z) (n := n) c)
  exact leftProductByYonedaExtensionWith_ofExtension_eq_add_of_baerLeftChain
    pull pullIso pullIsoBetween pullSplit pullBaer pullPushoutData h c

/--
For canonical MetrizableLCA pullbacks, a fixed arbitrary left Yoneda extension
acts on the right Ext quotient once the remaining pullback-pushout exchange data
is supplied for degree-zero left tails.
-/
noncomputable def leftProductByYonedaExtension_metrizableWithPushoutData
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y m) (n : ℕ)
    (pullPushoutData :
      ∀ {A B W V : MetrizableLCA.{u}} (f : A ⟶ B)
        (e : ShortExactExtension (C := MetrizableLCA.{u}) B W) (g : W ⟶ V)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f)) :
    YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1) →+
      YonedaExt (C := MetrizableLCA.{u}) X Z ((n + m) + 1) :=
  leftProductByYonedaExtensionWith (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_ _ _} f {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _ _ _} f {_} {_} {_} h =>
      MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_ _ _} f e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {_ _ W} f [HasBinaryBiproduct _ _] [HasBinaryBiproduct _ _]
        [HasBinaryBiproduct W W] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _ _ _} f e g {_} h => pullPushoutData f e g h)
    a n

@[simp]
theorem leftProductByYonedaExtension_metrizableWithPushoutData_ofExtension
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y m)
    (pullPushoutData :
      ∀ {A B W V : MetrizableLCA.{u}} (f : A ⟶ B)
        (e : ShortExactExtension (C := MetrizableLCA.{u}) B W) (g : W ⟶ V)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f))
    (b : YonedaExtension (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    leftProductByYonedaExtension_metrizableWithPushoutData
        (X := X) (Y := Y) (Z := Z) a n pullPushoutData
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) b) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := n + m)
        (YonedaExtension.spliceLeftWith
          (C := MetrizableLCA.{u})
          (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a b) :=
  leftProductByYonedaExtensionWith_ofExtension
    (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_ _ _} f {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _ _ _} f {_} {_} {_} h =>
      MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_ _ _} f e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {_ _ W} f [HasBinaryBiproduct _ _] [HasBinaryBiproduct _ _]
        [HasBinaryBiproduct W W] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _ _ _} f e g {_} h => pullPushoutData f e g h)
    a b

/-- Termwise-related arbitrary left MetrizableLCA chains induce the same conditional map. -/
theorem leftProductByYonedaExtension_metrizableWithPushoutData_eq_of_rel
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a a' : YonedaExtension (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.Rel a a') (n : ℕ)
    (pullPushoutData :
      ∀ {A B W V : MetrizableLCA.{u}} (f : A ⟶ B)
        (e : ShortExactExtension (C := MetrizableLCA.{u}) B W) (g : W ⟶ V)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f)) :
    leftProductByYonedaExtension_metrizableWithPushoutData
        (X := X) (Y := Y) (Z := Z) a n pullPushoutData =
      leftProductByYonedaExtension_metrizableWithPushoutData
        (X := X) (Y := Y) (Z := Z) a' n pullPushoutData :=
  leftProductByYonedaExtensionWith_eq_of_rel
    (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_ _ _} f {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _ _ _} f {_} {_} {_} h =>
      MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_ _ _} f e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {_ _ W} f [HasBinaryBiproduct _ _] [HasBinaryBiproduct _ _]
        [HasBinaryBiproduct W W] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _ _ _} f e g {_} h => pullPushoutData f e g h)
    h n

/-- A fixed arbitrary left MetrizableLCA chain with a split factor acts by zero. -/
theorem leftProductByYonedaExtension_metrizableWithPushoutData_eq_zero_of_splitFactor
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.SplitFactorData a) (n : ℕ)
    (pullPushoutData :
      ∀ {A B W V : MetrizableLCA.{u}} (f : A ⟶ B)
        (e : ShortExactExtension (C := MetrizableLCA.{u}) B W) (g : W ⟶ V)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f)) :
    leftProductByYonedaExtension_metrizableWithPushoutData
        (X := X) (Y := Y) (Z := Z) a n pullPushoutData = 0 :=
  leftProductByYonedaExtensionWith_eq_zero_of_splitFactor
    (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_ _ _} f {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _ _ _} f {_} {_} {_} h =>
      MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_ _ _} f e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {_ _ W} f [HasBinaryBiproduct _ _] [HasBinaryBiproduct _ _]
        [HasBinaryBiproduct W W] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _ _ _} f e g {_} h => pullPushoutData f e g h)
    h n

/-- Fixed arbitrary left MetrizableLCA Baer relations give additive conditional maps. -/
theorem leftProductByYonedaExtension_metrizableWithPushoutData_eq_add_of_baerLeftChain
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a b sum : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.BaerSumData a b sum) (n : ℕ)
    (pullPushoutData :
      ∀ {A B W V : MetrizableLCA.{u}} (f : A ⟶ B)
        (e : ShortExactExtension (C := MetrizableLCA.{u}) B W) (g : W ⟶ V)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f)) :
    leftProductByYonedaExtension_metrizableWithPushoutData
        (X := X) (Y := Y) (Z := Z) sum n pullPushoutData =
      leftProductByYonedaExtension_metrizableWithPushoutData
          (X := X) (Y := Y) (Z := Z) a n pullPushoutData +
        leftProductByYonedaExtension_metrizableWithPushoutData
          (X := X) (Y := Y) (Z := Z) b n pullPushoutData :=
  leftProductByYonedaExtensionWith_eq_add_of_baerLeftChain
    (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_ _ _} f {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _ _ _} f {_} {_} {_} h =>
      MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_ _ _} f e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {_ _ W} f [HasBinaryBiproduct _ _] [HasBinaryBiproduct _ _]
        [HasBinaryBiproduct W W] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _ _ _} f e g {_} h => pullPushoutData f e g h)
    h n

/-- A fixed arbitrary left MetrizableLCA chain acts on positive-degree right Ext. -/
noncomputable def leftProductByYonedaExtension_metrizable
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y m) (n : ℕ) :
    YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1) →+
      YonedaExt (C := MetrizableLCA.{u}) X Z ((n + m) + 1) :=
  leftProductByYonedaExtension_metrizableWithPushoutData (X := X) (Y := Y) (Z := Z) a n
    (fun {_ _ _ _} f e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)

@[simp]
theorem leftProductByYonedaExtension_metrizable_ofExtension
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y m)
    (b : YonedaExtension (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    leftProductByYonedaExtension_metrizable (X := X) (Y := Y) (Z := Z) a n
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) b) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := n + m)
        (YonedaExtension.spliceLeftWith
          (C := MetrizableLCA.{u})
          (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a b) :=
  leftProductByYonedaExtension_metrizableWithPushoutData_ofExtension
    (X := X) (Y := Y) (Z := Z) a
    (fun {_ _ _ _} f e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)
    b

/-- Termwise-related arbitrary left MetrizableLCA chains induce the same map. -/
theorem leftProductByYonedaExtension_metrizable_eq_of_rel
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a a' : YonedaExtension (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.Rel a a') (n : ℕ) :
    leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) a n =
      leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) a' n :=
  leftProductByYonedaExtension_metrizableWithPushoutData_eq_of_rel
    (X := X) (Y := Y) (Z := Z) h n
    (fun {_ _ _ _} f e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)

/-- Recursively isomorphic arbitrary left MetrizableLCA chains induce the same map. -/
theorem leftProductByYonedaExtension_metrizable_eq_of_relIso
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.RelIso (C := MetrizableLCA.{u}) (CategoryTheory.Iso.refl X) a b)
    (n : ℕ) :
    leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) a n =
      leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) b n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro c
  change leftProductByYonedaExtension_metrizable
      (X := X) (Y := Y) (Z := Z) a n
      (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) c) =
    leftProductByYonedaExtension_metrizable
      (X := X) (Y := Y) (Z := Z) b n
      (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) c)
  rw [leftProductByYonedaExtension_metrizable_ofExtension,
    leftProductByYonedaExtension_metrizable_ofExtension]
  exact ofExtension_eq_ofExtension_of_relIso
    (YonedaExtension.RelIso.spliceLeftWith_metrizable h c)

/-- A fixed arbitrary left MetrizableLCA chain with a split factor acts by zero. -/
theorem leftProductByYonedaExtension_metrizable_eq_zero_of_splitFactor
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.SplitFactorData a) (n : ℕ) :
    leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) a n = 0 :=
  leftProductByYonedaExtension_metrizableWithPushoutData_eq_zero_of_splitFactor
    (X := X) (Y := Y) (Z := Z) h n
    (fun {_ _ _ _} f e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)

/-- Fixed arbitrary left MetrizableLCA Baer relations give additive maps. -/
theorem leftProductByYonedaExtension_metrizable_eq_add_of_baerLeftChain
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a b sum : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.BaerSumData a b sum) (n : ℕ) :
    leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) sum n =
      leftProductByYonedaExtension_metrizable
          (X := X) (Y := Y) (Z := Z) a n +
        leftProductByYonedaExtension_metrizable
          (X := X) (Y := Y) (Z := Z) b n :=
  leftProductByYonedaExtension_metrizableWithPushoutData_eq_add_of_baerLeftChain
    (X := X) (Y := Y) (Z := Z) h n
    (fun {_ _ _ _} f e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)

theorem composeTailHomFreeHom_baerChain_mem {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    [HasBinaryBiproduct Y' Y']
    (pushBaer : ∀ {Z : C} [HasBinaryBiproduct Z Z] [HasBinaryBiproduct Y Y]
      [HasBinaryBiproduct Y' Y'] {e₁ e₂ sum : ShortExactExtension Z Y},
      ShortExactExtension.BaerSumData e₁ e₂ sum →
        ShortExactExtension.BaerSumData (push e₁ f) (push e₂ f) (push sum f))
    {a b sum : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.BaerSumData a b sum) :
    composeTailHomFreeHom (X := X) f n
        (FreeAbelianGroup.of sum - FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X Y' n := by
  induction h with
  | one h =>
      exact composeTailHomFreeHom_baer_mem f push pushData h (pushBaer h)
  | head h tail =>
      exact composeTailHomFreeHom_baerChain_head_mem f h tail
  | cons e h ih =>
      have htail := ih f pushBaer
      have hlift := consLeft_relationSubgroup_le (Z := Y') e _ htail
      simpa [composeTailHomFreeHom, consLeftFreeHom, YonedaExtension.consLeftMap,
        YonedaExtension.composeTailHom, map_sub] using hlift

theorem composeTailHomFreeHom_homTail_mem {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushAssocIso : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y)
      {out : ShortExactExtension Z Y},
      ShortExactExtension.PushoutData e g out →
        ShortExactExtension.Iso (push e (g ≫ f)) (push out f))
    {a b : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.HomTailData a b) :
    composeTailHomFreeHom (X := X) f n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup X Y' n := by
  induction h with
  | one e g h =>
      exact composeTailHomFreeHom_homTail_one_mem f push pushData e g h
        (pushAssocIso e g h)
  | cons e h ih =>
      have htail := ih f pushAssocIso
      have hlift := consLeft_relationSubgroup_le (Z := Y') e _ htail
      simpa [composeTailHomFreeHom, consLeftFreeHom, YonedaExtension.consLeftMap,
        YonedaExtension.composeTailHom, map_sub] using hlift

/--
For the canonical MetrizableLCA pushout model, tail composition sends every
hom-tail relation generator to the target relation subgroup.
-/
theorem composeTailHomFreeHom_homTail_mem_metrizable
    {X Y Y' : MetrizableLCA.{u}} {n : ℕ} (f : Y ⟶ Y')
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)}
    (h : YonedaExtension.HomTailData (C := MetrizableLCA.{u}) a b) :
    composeTailHomFreeHom (C := MetrizableLCA.{u}) (X := X) f n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) ∈
      yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y' n :=
  composeTailHomFreeHom_homTail_mem (C := MetrizableLCA.{u}) (X := X) (Y := Y) f
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g)
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushoutData e g)
    (fun {_ _} e g {_} h => MetrizableLCA.shortExactExtensionPushoutAssocIso e g f h)
    h

/--
Under the expected pushout compatibility data, composing a hom on the tail
preserves every positive-degree Yoneda relation generator.
-/
theorem composeTailHom_relationSubgroup_le {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting)
    [HasBinaryBiproduct Y' Y']
    (pushBaer : ∀ {Z : C} [HasBinaryBiproduct Z Z] [HasBinaryBiproduct Y Y]
      [HasBinaryBiproduct Y' Y'] {e₁ e₂ sum : ShortExactExtension Z Y},
      ShortExactExtension.BaerSumData e₁ e₂ sum →
        ShortExactExtension.BaerSumData (push e₁ f) (push e₂ f) (push sum f))
    (pushAssocIso : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y)
      {out : ShortExactExtension Z Y},
      ShortExactExtension.PushoutData e g out →
        ShortExactExtension.Iso (push e (g ≫ f)) (push out f)) :
    yonedaRelationSubgroup X Y n ≤
      (yonedaRelationSubgroup X Y' n).comap
        (composeTailHomFreeHom (X := X) f n) := by
  rw [yonedaRelationSubgroup]
  refine (AddSubgroup.closure_le _).mpr ?_
  intro z hz
  change composeTailHomFreeHom (X := X) f n z ∈ yonedaRelationSubgroup X Y' n
  cases hz with
  | iso h =>
      exact composeTailHomFreeHom_rel_mem (X := X) f h
  | chainIso h =>
      exact composeTailHomFreeHom_relIso_mem (X := X) f h
  | split e s =>
      exact composeTailHomFreeHom_split_mem (X := X) f push pushData pushSplit e s
  | baer h =>
      exact composeTailHomFreeHom_baer_mem (X := X) f push pushData h (pushBaer h)
  | baerChain h =>
      exact composeTailHomFreeHom_baerChain_mem (X := X) f push pushData pushBaer h
  | leftSplit e g s =>
      exact composeTailHomFreeHom_leftSplit_mem (X := X) f push pushData pushSplit e g s
  | rightSplit h =>
      exact composeTailHomFreeHom_rightSplit_mem (X := X) f push pushData pushSplit h
  | splitFactor h =>
      exact composeTailHomFreeHom_splitFactor_mem (X := X) f push pushData pushSplit h
  | homTail h =>
      exact composeTailHomFreeHom_homTail_mem (X := X) f push pushData pushAssocIso h
  | homTailLeft pullLeft pullLeftData h c =>
      simpa [composeTailHomFreeHom, map_sub, Nat.add_assoc] using
        YonedaRelGenerator.mem_relationSubgroup
          (YonedaRelGenerator.homTailLeft (X := X) (Y := Y') pullLeft pullLeftData h
            (YonedaExtension.composeTailHom f c))

/--
Positive-degree tail hom composition, descended from formal chains to the
local Yoneda Ext quotient under the same compatibility data.
-/
noncomputable def composeTailHomMapWith {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting)
    [HasBinaryBiproduct Y' Y']
    (pushBaer : ∀ {Z : C} [HasBinaryBiproduct Z Z] [HasBinaryBiproduct Y Y]
      [HasBinaryBiproduct Y' Y'] {e₁ e₂ sum : ShortExactExtension Z Y},
      ShortExactExtension.BaerSumData e₁ e₂ sum →
        ShortExactExtension.BaerSumData (push e₁ f) (push e₂ f) (push sum f))
    (pushAssocIso : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y)
      {out : ShortExactExtension Z Y},
      ShortExactExtension.PushoutData e g out →
        ShortExactExtension.Iso (push e (g ≫ f)) (push out f)) :
    YonedaExt X Y (n + 1) →+ YonedaExt X Y' (n + 1) :=
  QuotientAddGroup.map (yonedaRelationSubgroup X Y n) (yonedaRelationSubgroup X Y' n)
    (composeTailHomFreeHom (X := X) f n)
    (composeTailHom_relationSubgroup_le (X := X) (Y := Y) f push pushData pushSplit
      pushBaer pushAssocIso)

@[simp]
theorem composeTailHomMapWith_ofExtension {Y' : C} (f : Y ⟶ Y')
    (push : {Z W : C} → (e : ShortExactExtension Z W) → (g : W ⟶ Y') →
      ShortExactExtension Z Y')
    (pushData : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y'),
      ShortExactExtension.PushoutData e g (push e g))
    (pushSplit : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y')
      (_ : e.shortComplex.Splitting), (push e g).shortComplex.Splitting)
    [HasBinaryBiproduct Y' Y']
    (pushBaer : ∀ {Z : C} [HasBinaryBiproduct Z Z] [HasBinaryBiproduct Y Y]
      [HasBinaryBiproduct Y' Y'] {e₁ e₂ sum : ShortExactExtension Z Y},
      ShortExactExtension.BaerSumData e₁ e₂ sum →
        ShortExactExtension.BaerSumData (push e₁ f) (push e₂ f) (push sum f))
    (pushAssocIso : ∀ {Z W : C} (e : ShortExactExtension Z W) (g : W ⟶ Y)
      {out : ShortExactExtension Z Y},
      ShortExactExtension.PushoutData e g out →
        ShortExactExtension.Iso (push e (g ≫ f)) (push out f))
    (a : YonedaExtension X Y (n + 1)) :
    composeTailHomMapWith f push pushData pushSplit pushBaer pushAssocIso
        (ofExtension (X := X) (Y := Y) (n := n) a) =
      ofExtension (X := X) (Y := Y') (n := n) (YonedaExtension.composeTailHom f a) :=
  rfl

/--
For the canonical MetrizableLCA pushout model, tail composition sends every
positive-degree Yoneda relation into the target relation subgroup.
-/
theorem composeTailHom_relationSubgroup_le_metrizable
    {X Y Y' : MetrizableLCA.{u}} (f : Y ⟶ Y') (n : ℕ)
    [HasBinaryBiproduct Y' Y'] :
    yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y n ≤
      (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y' n).comap
        (composeTailHomFreeHom (C := MetrizableLCA.{u}) (X := X) f n) :=
  composeTailHom_relationSubgroup_le (C := MetrizableLCA.{u}) (X := X) (Y := Y) f
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushout e g)
    (fun {_ _} e g => MetrizableLCA.shortExactExtensionPushoutData e g)
    (fun {_ _} e g s => MetrizableLCA.shortExactExtensionPushoutSplitting e g s)
    (fun {Z} [HasBinaryBiproduct Z Z] [HasBinaryBiproduct Y Y]
        [HasBinaryBiproduct Y' Y'] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPushoutBaerSumData f h)
    (fun {_ _} e g {_} h => MetrizableLCA.shortExactExtensionPushoutAssocIso e g f h)

/-- Positive-degree tail composition for canonical MetrizableLCA pushouts. -/
noncomputable def composeTailHomMap_metrizable
    {X Y Y' : MetrizableLCA.{u}} (f : Y ⟶ Y') (n : ℕ)
    [HasBinaryBiproduct Y' Y'] :
    YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1) →+
      YonedaExt (C := MetrizableLCA.{u}) X Y' (n + 1) :=
  QuotientAddGroup.map
    (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y n)
    (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y' n)
    (composeTailHomFreeHom (C := MetrizableLCA.{u}) (X := X) f n)
    (composeTailHom_relationSubgroup_le_metrizable (X := X) f n)

@[simp]
theorem composeTailHomMap_metrizable_ofExtension
    {X Y Y' : MetrizableLCA.{u}} (f : Y ⟶ Y') (n : ℕ)
    [HasBinaryBiproduct Y' Y'] (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (n + 1)) :
    composeTailHomMap_metrizable (X := X) f n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := n) a) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y') (n := n)
        (YonedaExtension.composeTailHom f a) :=
  rfl

/-- Tail hom composition on Ext sends the strict-sequence constructor to the composed generator. -/
@[simp]
theorem composeTailHomMap_metrizable_ofStrictShortExact
    {X Y Y' M : MetrizableLCA.{u}} (f : Y ⟶ Y')
    [HasBinaryBiproduct Y' Y'] (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    composeTailHomMap_metrizable (X := X) f 0
        (ofStrictShortExact (X := X) (Y := Y) i p zero h) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y') (n := 0)
        (YonedaExtension.composeTailHom f
          (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension) := by
  rw [ofStrictShortExact_eq_ofExtension]
  exact composeTailHomMap_metrizable_ofExtension (X := X) f 0
    ((MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension)

/-- Left Yoneda product by a fixed one-fold extension, descended to the quotient group. -/
noncomputable def leftProductByExtension (e : ShortExactExtension X Y) (n : ℕ) :
    YonedaExt Y Z (n + 1) →+ YonedaExt X Z ((n + 1) + 1) :=
  QuotientAddGroup.map (yonedaRelationSubgroup Y Z n) (yonedaRelationSubgroup X Z (n + 1))
    (consLeftFreeHom (X := X) (Y := Y) (Z := Z) e n)
    (consLeft_relationSubgroup_le (X := X) (Y := Y) (Z := Z) e n)

@[simp]
theorem leftProductByExtension_ofExtension (e : ShortExactExtension X Y)
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      ofExtension (X := X) (Y := Z) (n := n + 1)
        (YonedaExtension.consLeftMap e n a) := by
  rfl

/-- A split left one-fold factor gives zero after left splicing. -/
theorem leftProductByExtension_ofExtension_eq_zero_of_split
    (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting)
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      (0 : YonedaExt X Z ((n + 1) + 1)) := by
  rw [leftProductByExtension_ofExtension]
  exact ofExtension_eq_zero_of_splitFactorData
    (YonedaExtension.SplitFactorData.head e s a)

/-- Left splicing respects isomorphism of the fixed one-fold left factor. -/
theorem leftProductByExtension_ofExtension_eq_of_isoLeft
    {e e' : ShortExactExtension X Y} (h : ShortExactExtension.Iso e e')
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      leftProductByExtension (X := X) (Y := Y) (Z := Z) e' n
        (ofExtension (X := Y) (Y := Z) (n := n) a) := by
  rw [leftProductByExtension_ofExtension, leftProductByExtension_ofExtension]
  exact ofExtension_eq_ofExtension_of_rel
    (YonedaExtension.Rel.cons h (YonedaExtension.Rel.refl a))

/-- Left splicing respects a Baer relation in the fixed one-fold left factor. -/
theorem leftProductByExtension_ofExtension_eq_add_of_baerLeft
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) sum n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      leftProductByExtension (X := X) (Y := Y) (Z := Z) e₁ n
          (ofExtension (X := Y) (Y := Z) (n := n) a) +
        leftProductByExtension (X := X) (Y := Y) (Z := Z) e₂ n
          (ofExtension (X := Y) (Y := Z) (n := n) a) := by
  rw [leftProductByExtension_ofExtension, leftProductByExtension_ofExtension,
    leftProductByExtension_ofExtension]
  simpa [YonedaExtension.consLeftMap] using ofExtension_eq_add_of_baerHead h a

/-- The public `baer_sum` API agrees with left-product additivity for a Baer left factor. -/
theorem leftProductByExtension_baer_sum_ofExtension_eq_of_baerLeft
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (a : YonedaExtension Y Z (n + 1)) :
    baer_sum
        (leftProductByExtension (X := X) (Y := Y) (Z := Z) e₁ n
          (ofExtension (X := Y) (Y := Z) (n := n) a))
        (leftProductByExtension (X := X) (Y := Y) (Z := Z) e₂ n
          (ofExtension (X := Y) (Y := Z) (n := n) a)) =
      leftProductByExtension (X := X) (Y := Y) (Z := Z) sum n
        (ofExtension (X := Y) (Y := Z) (n := n) a) := by
  dsimp [baer_sum]
  exact (leftProductByExtension_ofExtension_eq_add_of_baerLeft h a).symm

/-- A split one-fold left factor gives the zero homomorphism on right Ext. -/
theorem leftProductByExtension_eq_zero_of_split
    (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting) (n : ℕ) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e n = 0 := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByExtension (X := X) (Y := Y) (Z := Z) e n
      (ofExtension (X := Y) (Y := Z) (n := n) a) = 0
  exact leftProductByExtension_ofExtension_eq_zero_of_split e s a

/--
Left splicing by a strict short exact sequence sends a generator to the
corresponding cons extension.
-/
theorem leftProductByStrictShortExact_ofExtension
    {X Y Z M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero))
    (n : ℕ) (a : YonedaExtension (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    leftProductByExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h) n
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) a) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := n + 1)
        (YonedaExtension.consLeftMap
          (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h) n a) :=
  leftProductByExtension_ofExtension
    (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h) a

/--
Left splicing by a strict short exact sequence sends a strict right `Ext¹`
generator to the corresponding two-fold Yoneda extension.
-/
theorem leftProductByStrictShortExact_ofStrictShortExact
    {X Y Z M N : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero))
    (j : Z ⟶ N) (q : N ⟶ Y) (zero' : j ≫ q = 0)
    (h' : MetrizableLCA.strictShortExact (ShortComplex.mk j q zero')) :
    leftProductByExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h) 0
        (ofStrictShortExact (X := Y) (Y := Z) j q zero' h') =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := 1)
        (YonedaExtension.consLeftMap
          (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h) 0
          (ShortExactExtension.toYonedaExtension
            (MetrizableLCA.shortExactExtensionOfStrictShortExact j q zero' h'))) := by
  rw [ofStrictShortExact_eq_ofExtension]
  exact leftProductByStrictShortExact_ofExtension i p zero h 0
    ((MetrizableLCA.shortExactExtensionOfStrictShortExact j q zero' h').toYonedaExtension)

/-- A split strict short exact sequence gives the zero left-product map. -/
theorem leftProductByStrictShortExact_eq_zero_of_split
    {X Y Z M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero))
    (s : (ShortComplex.mk i p zero).Splitting) (n : ℕ) :
    leftProductByExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
        (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h) n = 0 := by
  exact leftProductByExtension_eq_zero_of_split
    (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h)
    (by simpa using s) n

/-- Isomorphic one-fold left factors induce the same homomorphism on right Ext. -/
theorem leftProductByExtension_eq_of_isoLeft
    {e e' : ShortExactExtension X Y} (h : ShortExactExtension.Iso e e') (n : ℕ) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e n =
      leftProductByExtension (X := X) (Y := Y) (Z := Z) e' n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByExtension (X := X) (Y := Y) (Z := Z) e n
      (ofExtension (X := Y) (Y := Z) (n := n) a) =
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e' n
      (ofExtension (X := Y) (Y := Z) (n := n) a)
  exact leftProductByExtension_ofExtension_eq_of_isoLeft h a

/-- A Baer relation in a one-fold left factor is additive as a homomorphism. -/
theorem leftProductByExtension_eq_add_of_baerLeft
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum) (n : ℕ) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) sum n =
      leftProductByExtension (X := X) (Y := Y) (Z := Z) e₁ n +
        leftProductByExtension (X := X) (Y := Y) (Z := Z) e₂ n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByExtension (X := X) (Y := Y) (Z := Z) sum n
      (ofExtension (X := Y) (Y := Z) (n := n) a) =
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e₁ n
        (ofExtension (X := Y) (Y := Z) (n := n) a) +
      leftProductByExtension (X := X) (Y := Y) (Z := Z) e₂ n
        (ofExtension (X := Y) (Y := Z) (n := n) a)
  exact leftProductByExtension_ofExtension_eq_add_of_baerLeft h a

/-- Left splicing by a fixed one-fold extension is additive in the right Ext variable. -/
theorem leftProductByExtension_add (e : ShortExactExtension X Y) (n : ℕ)
    (a b : YonedaExt Y Z (n + 1)) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e n (a + b) =
      leftProductByExtension (X := X) (Y := Y) (Z := Z) e n a +
        leftProductByExtension (X := X) (Y := Y) (Z := Z) e n b :=
  (leftProductByExtension (X := X) (Y := Y) (Z := Z) e n).map_add a b

/-- The public `baer_sum` API is preserved by left splicing in the right Ext variable. -/
theorem leftProductByExtension_baer_sum (e : ShortExactExtension X Y) (n : ℕ)
    (a b : YonedaExt Y Z (n + 1)) :
    leftProductByExtension (X := X) (Y := Y) (Z := Z) e n (baer_sum a b) =
      baer_sum
        (leftProductByExtension (X := X) (Y := Y) (Z := Z) e n a)
        (leftProductByExtension (X := X) (Y := Y) (Z := Z) e n b) := by
  dsimp [baer_sum]
  exact leftProductByExtension_add (X := X) (Y := Y) (Z := Z) e n a b

/-- Arbitrary fixed-left hom-tail relations induce equal maps on generators. -/
theorem leftProductByYonedaExtensionWith_ofExtension_eq_of_homTailLeftChain
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullData : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W),
      ShortExactExtension.PullbackData e f (pull f e))
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a b : YonedaExtension X Y (m + 1)}
    (h : YonedaExtension.HomTailData a b) (c : YonedaExtension Y Z (n + 1)) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n
        (ofExtension (X := Y) (Y := Z) (n := n) c) =
      leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData b n
        (ofExtension (X := Y) (Y := Z) (n := n) c) := by
  rw [leftProductByYonedaExtensionWith_ofExtension,
    leftProductByYonedaExtensionWith_ofExtension]
  exact ofExtension_eq_ofExtension_of_homTailLeftWith pull pullData h c

/-- Conditional HomTail left descent gives equality of arbitrary fixed-left maps. -/
theorem leftProductByYonedaExtensionWith_eq_of_homTailLeftChain
    [HasBinaryBiproducts C]
    (pull : {A B W : C} → (f : A ⟶ B) → ShortExactExtension B W →
      ShortExactExtension A W)
    (pullData : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W),
      ShortExactExtension.PullbackData e f (pull f e))
    (pullIso : ∀ {A B W : C} (f : A ⟶ B)
      {e e' : ShortExactExtension B W},
      ShortExactExtension.Iso e e' → ShortExactExtension.Iso (pull f e) (pull f e'))
    (pullIsoBetween : ∀ {A B W W' : C} (f : A ⟶ B) {β : W ≅ W'}
        {e : ShortExactExtension B W} {e' : ShortExactExtension B W'},
        ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl B) β e e' →
          ShortExactExtension.IsoBetween (CategoryTheory.Iso.refl A) β (pull f e) (pull f e'))
    (pullSplit : ∀ {A B W : C} (f : A ⟶ B) (e : ShortExactExtension B W)
      (_ : e.shortComplex.Splitting), (pull f e).shortComplex.Splitting)
    (pullBaer :
      ∀ {A B W : C} (f : A ⟶ B) [HasBinaryBiproduct B B]
        [HasBinaryBiproduct A A] [HasBinaryBiproduct W W]
        {e₁ e₂ sum : ShortExactExtension B W},
        ShortExactExtension.BaerSumData e₁ e₂ sum →
          ShortExactExtension.BaerSumData (pull f e₁) (pull f e₂) (pull f sum))
    (pullPushoutData :
      ∀ {A B W V : C} (f : A ⟶ B) (e : ShortExactExtension B W) (g : W ⟶ V)
        {out : ShortExactExtension B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData (pull f e) g (pull f out))
    {m : ℕ} {a b : YonedaExtension X Y (m + 1)}
    (h : YonedaExtension.HomTailData a b) (n : ℕ) :
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData a n =
      leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
        pullBaer pullPushoutData b n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro c
  change leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
      pullBaer pullPushoutData a n
      (ofExtension (X := Y) (Y := Z) (n := n) c) =
    leftProductByYonedaExtensionWith (Z := Z) pull pullIso pullIsoBetween pullSplit
      pullBaer pullPushoutData b n
      (ofExtension (X := Y) (Y := Z) (n := n) c)
  exact leftProductByYonedaExtensionWith_ofExtension_eq_of_homTailLeftChain
    pull pullData pullIso pullIsoBetween pullSplit pullBaer pullPushoutData h c

/-- MetrizableLCA HomTail left descent for arbitrary fixed-left maps. -/
theorem leftProductByYonedaExtension_metrizableWithPushoutData_eq_of_homTailLeftChain
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.HomTailData (C := MetrizableLCA.{u}) a b) (n : ℕ)
    (pullPushoutData :
      ∀ {A B W V : MetrizableLCA.{u}} (f : A ⟶ B)
        (e : ShortExactExtension (C := MetrizableLCA.{u}) B W) (g : W ⟶ V)
        {out : ShortExactExtension (C := MetrizableLCA.{u}) B V},
        ShortExactExtension.PushoutData e g out →
          ShortExactExtension.PushoutData
            (MetrizableLCA.shortExactExtensionPullback e f) g
            (MetrizableLCA.shortExactExtensionPullback out f)) :
    leftProductByYonedaExtension_metrizableWithPushoutData
        (X := X) (Y := Y) (Z := Z) a n pullPushoutData =
      leftProductByYonedaExtension_metrizableWithPushoutData
        (X := X) (Y := Y) (Z := Z) b n pullPushoutData :=
  leftProductByYonedaExtensionWith_eq_of_homTailLeftChain
    (C := MetrizableLCA.{u}) (X := X) (Y := Y) (Z := Z)
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullbackData e f)
    (fun {_ _ _} f {_ _} h => MetrizableLCA.shortExactExtensionPullbackIso f h)
    (fun {_ _ _ _} f {_} {_} {_} h =>
      MetrizableLCA.shortExactExtensionPullbackIsoBetween f h)
    (fun {_ _ _} f e s => MetrizableLCA.shortExactExtensionPullbackSplitting e f s)
    (fun {_ _ W} f [HasBinaryBiproduct _ _] [HasBinaryBiproduct _ _]
        [HasBinaryBiproduct W W] {_ _ _} h =>
      MetrizableLCA.shortExactExtensionPullbackBaerSumData f h)
    (fun {_ _ _ _} f e g {_} h => pullPushoutData f e g h)
    h n

/-- MetrizableLCA HomTail left descent for arbitrary fixed-left maps. -/
theorem leftProductByYonedaExtension_metrizable_eq_of_homTailLeftChain
    {X Y Z : MetrizableLCA.{u}} {m : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.HomTailData (C := MetrizableLCA.{u}) a b) (n : ℕ) :
    leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) a n =
      leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) b n :=
  leftProductByYonedaExtension_metrizableWithPushoutData_eq_of_homTailLeftChain
    (X := X) (Y := Y) (Z := Z) h n
    (fun {_ _ _ _} f e g {_} h =>
      MetrizableLCA.shortExactExtensionPullbackPushoutDataOfPushoutData e f g h)

/--
Free left-variable Yoneda product: a formal left extension chain is sent to the
homomorphism that splices it with the right Ext quotient.
-/
noncomputable def yonedaProductLeftFreeHom
    {X Y Z : MetrizableLCA.{u}} (m n : ℕ) :
    PositiveYonedaExtFree (C := MetrizableLCA.{u}) X Y m →+
      (YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1) →+
        YonedaExt (C := MetrizableLCA.{u}) X Z ((n + (m + 1)) + 1)) :=
  FreeAbelianGroup.lift
    (fun a => leftProductByYonedaExtension_metrizable
      (X := X) (Y := Y) (Z := Z) a n)

@[simp]
theorem yonedaProductLeftFreeHom_of
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n
        (FreeAbelianGroup.of a) =
      leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) a n :=
  FreeAbelianGroup.lift_apply_of
    (fun a => leftProductByYonedaExtension_metrizable
      (X := X) (Y := Y) (Z := Z) a n) a

/-- Termwise-related left representatives map to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_rel_eq_zero
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.Rel (C := MetrizableLCA.{u}) a b) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) = 0 := by
  rw [map_sub, yonedaProductLeftFreeHom_of, yonedaProductLeftFreeHom_of, sub_eq_zero]
  exact leftProductByYonedaExtension_metrizable_eq_of_rel (X := X) (Y := Y) (Z := Z) h n

/-- Recursively isomorphic left representatives map to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_relIso_eq_zero
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.RelIso (C := MetrizableLCA.{u}) (CategoryTheory.Iso.refl X) a b) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) = 0 := by
  rw [map_sub, yonedaProductLeftFreeHom_of, yonedaProductLeftFreeHom_of, sub_eq_zero]
  exact leftProductByYonedaExtension_metrizable_eq_of_relIso
    (X := X) (Y := Y) (Z := Z) h n

/-- A split one-fold left representative maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_split_eq_zero
    {X Y Z : MetrizableLCA.{u}} {n : ℕ}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y)
    (s : e.shortComplex.Splitting) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) 0 n
        (FreeAbelianGroup.of e.toYonedaExtension) = 0 := by
  rw [yonedaProductLeftFreeHom_of]
  exact leftProductByYonedaExtension_metrizable_eq_zero_of_splitFactor
    (X := X) (Y := Y) (Z := Z)
    (YonedaExtension.SplitFactorData.head e s (YonedaExtension.ofHom (𝟙 Y))) n

/-- A right-split left representative maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_rightSplit_eq_zero
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.RightSplitData (C := MetrizableLCA.{u}) a) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n
        (FreeAbelianGroup.of a) = 0 := by
  rw [yonedaProductLeftFreeHom_of]
  exact leftProductByYonedaExtension_metrizable_eq_zero_of_splitFactor
    (X := X) (Y := Y) (Z := Z) h.toSplitFactorData n

/-- A split-factor left representative maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_splitFactor_eq_zero
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {a : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.SplitFactorData (C := MetrizableLCA.{u}) a) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n
        (FreeAbelianGroup.of a) = 0 := by
  rw [yonedaProductLeftFreeHom_of]
  exact leftProductByYonedaExtension_metrizable_eq_zero_of_splitFactor
    (X := X) (Y := Y) (Z := Z) h n

/-- A one-fold Baer left relation maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_baer_eq_zero
    {X Y Z : MetrizableLCA.{u}} {n : ℕ}
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension (C := MetrizableLCA.{u}) X Y}
    (h : ShortExactExtension.BaerSumData (C := MetrizableLCA.{u}) e₁ e₂ sum) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) 0 n
        (FreeAbelianGroup.of sum.toYonedaExtension -
          FreeAbelianGroup.of e₁.toYonedaExtension -
          FreeAbelianGroup.of e₂.toYonedaExtension) = 0 := by
  rw [map_sub, map_sub, yonedaProductLeftFreeHom_of, yonedaProductLeftFreeHom_of,
    yonedaProductLeftFreeHom_of]
  rw [leftProductByYonedaExtension_metrizable_eq_add_of_baerLeftChain
    (X := X) (Y := Y) (Z := Z) (YonedaExtension.BaerSumData.one h) n]
  abel

/-- A positive-chain Baer left relation maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_baerChain_eq_zero
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {a b sum : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.BaerSumData (C := MetrizableLCA.{u}) a b sum) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n
        (FreeAbelianGroup.of sum - FreeAbelianGroup.of a - FreeAbelianGroup.of b) = 0 := by
  rw [map_sub, map_sub, yonedaProductLeftFreeHom_of, yonedaProductLeftFreeHom_of,
    yonedaProductLeftFreeHom_of]
  rw [leftProductByYonedaExtension_metrizable_eq_add_of_baerLeftChain
    (X := X) (Y := Y) (Z := Z) h n]
  abel

/-- A left-split two-fold representative maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_leftSplit_eq_zero
    {X Y W Z : MetrizableLCA.{u}} {n : ℕ}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X W)
    (f : ShortExactExtension (C := MetrizableLCA.{u}) W Y)
    (s : f.shortComplex.Splitting) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) 1 n
        (FreeAbelianGroup.of (YonedaExtension.cons e f.toYonedaExtension)) = 0 := by
  rw [yonedaProductLeftFreeHom_of]
  exact leftProductByYonedaExtension_metrizable_eq_zero_of_splitFactor
    (X := X) (Y := Y) (Z := Z)
    (YonedaExtension.SplitFactorData.cons e
      (YonedaExtension.SplitFactorData.head f s (YonedaExtension.ofHom (𝟙 Y)))) n

/-- A hom-tail left relation maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_homTail_eq_zero
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)}
    (h : YonedaExtension.HomTailData (C := MetrizableLCA.{u}) a b) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n
        (FreeAbelianGroup.of a - FreeAbelianGroup.of b) = 0 := by
  rw [map_sub, yonedaProductLeftFreeHom_of, yonedaProductLeftFreeHom_of, sub_eq_zero]
  exact leftProductByYonedaExtension_metrizable_eq_of_homTailLeftChain
    (X := X) (Y := Y) (Z := Z) h n

/-- A spliced hom-tail left relation maps to zero in the free-left product target. -/
theorem yonedaProductLeftFreeHom_homTailLeft_eq_zero
    {X Y W Z : MetrizableLCA.{u}} {m n k : ℕ}
    (pull : {A B V : MetrizableLCA.{u}} → (f : A ⟶ B) →
      ShortExactExtension (C := MetrizableLCA.{u}) B V →
        ShortExactExtension (C := MetrizableLCA.{u}) A V)
    (pullData : ∀ {A B V : MetrizableLCA.{u}} (f : A ⟶ B)
      (e : ShortExactExtension (C := MetrizableLCA.{u}) B V),
        ShortExactExtension.PullbackData e f (pull f e))
    {a b : YonedaExtension (C := MetrizableLCA.{u}) X W (m + 1)}
    (h : YonedaExtension.HomTailData (C := MetrizableLCA.{u}) a b)
    (c : YonedaExtension (C := MetrizableLCA.{u}) W Y (n + 1)) :
    yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) (n + (m + 1)) k
        (FreeAbelianGroup.of (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u}) pull a c) -
          FreeAbelianGroup.of (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u}) pull b c)) =
      0 := by
  rw [map_sub, yonedaProductLeftFreeHom_of, yonedaProductLeftFreeHom_of, sub_eq_zero]
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro r
  change leftProductByYonedaExtension_metrizable
      (X := X) (Y := Y) (Z := Z)
      (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u}) pull a c) k
      (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := k) r) =
    leftProductByYonedaExtension_metrizable
      (X := X) (Y := Y) (Z := Z)
      (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u}) pull b c) k
      (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := k) r)
  rw [leftProductByYonedaExtension_metrizable_ofExtension,
    leftProductByYonedaExtension_metrizable_ofExtension]
  dsimp [ofExtension]
  change ((FreeAbelianGroup.of (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
      (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
      (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u}) pull a c) r) :
      PositiveYonedaExtFree (C := MetrizableLCA.{u}) X Z (k + (n + (m + 1) + 1))) :
      PositiveYonedaExt (C := MetrizableLCA.{u}) X Z (k + (n + (m + 1) + 1))) =
    ((FreeAbelianGroup.of (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
      (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
      (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u}) pull b c) r) :
      PositiveYonedaExtFree (C := MetrizableLCA.{u}) X Z (k + (n + (m + 1) + 1))) :
      PositiveYonedaExt (C := MetrizableLCA.{u}) X Z (k + (n + (m + 1) + 1)))
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have ha := YonedaExtension.spliceLeftWith_assoc_heq pull
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a c r
  have hb := YonedaExtension.spliceLeftWith_assoc_heq pull
    (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) b c r
  have gen := YonedaRelGenerator.mem_relationSubgroup
    (YonedaRelGenerator.homTailLeft (C := MetrizableLCA.{u}) (X := X) (Y := Z) pull pullData h
      (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
        (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) c r))
  rw! [ha, hb]
  have hdeg : k + (n + 1) + (m + 1) = k + (n + (m + 1) + 1) := by omega
  have hcast := positiveYonedaExtFreeCast_relationSubgroup_mem
    (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg gen
  simpa [positiveYonedaExtFreeCast, map_sub] using hcast

/-- The free-left product kills the full left-variable relation subgroup. -/
theorem yonedaProductLeft_relationSubgroup_le
    {X Y Z : MetrizableLCA.{u}} (m n : ℕ) :
    yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y m ≤
      (yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n).ker := by
  rw [yonedaRelationSubgroup]
  refine (AddSubgroup.closure_le _).mpr ?_
  intro z hz
  change yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n z = 0
  cases hz with
  | iso h =>
      exact yonedaProductLeftFreeHom_rel_eq_zero (X := X) (Y := Y) (Z := Z) h
  | chainIso h =>
      exact yonedaProductLeftFreeHom_relIso_eq_zero (X := X) (Y := Y) (Z := Z) h
  | split e s =>
      exact yonedaProductLeftFreeHom_split_eq_zero (X := X) (Y := Y) (Z := Z) e s
  | baer h =>
      exact yonedaProductLeftFreeHom_baer_eq_zero (X := X) (Y := Y) (Z := Z) h
  | baerChain h =>
      exact yonedaProductLeftFreeHom_baerChain_eq_zero (X := X) (Y := Y) (Z := Z) h
  | leftSplit e f s =>
      exact yonedaProductLeftFreeHom_leftSplit_eq_zero (X := X) (Y := Y) (Z := Z) e f s
  | rightSplit h =>
      exact yonedaProductLeftFreeHom_rightSplit_eq_zero (X := X) (Y := Y) (Z := Z) h
  | splitFactor h =>
      exact yonedaProductLeftFreeHom_splitFactor_eq_zero (X := X) (Y := Y) (Z := Z) h
  | homTail h =>
      exact yonedaProductLeftFreeHom_homTail_eq_zero (X := X) (Y := Y) (Z := Z) h
  | homTailLeft pull pullData h c =>
      exact yonedaProductLeftFreeHom_homTailLeft_eq_zero
        (X := X) (Y := Y) (Z := Z) pull pullData h c

/-- Quotient-wide positive-degree Yoneda product, additive in both variables. -/
noncomputable def yonedaProduct
    {X Y Z : MetrizableLCA.{u}} (m n : ℕ) :
    YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1) →+
      (YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1) →+
        YonedaExt (C := MetrizableLCA.{u}) X Z ((n + (m + 1)) + 1)) :=
  QuotientAddGroup.lift (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y m)
    (yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n)
    (yonedaProductLeft_relationSubgroup_le (X := X) (Y := Y) (Z := Z) m n)

@[simp]
theorem yonedaProduct_ofExtension
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m) a) =
      leftProductByYonedaExtension_metrizable (X := X) (Y := Y) (Z := Z) a n := by
  dsimp [yonedaProduct, ofExtension]
  calc
    (QuotientAddGroup.lift (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y m)
        (yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n)
        (yonedaProductLeft_relationSubgroup_le (X := X) (Y := Y) (Z := Z) m n))
        ((FreeAbelianGroup.of a :
          PositiveYonedaExtFree (C := MetrizableLCA.{u}) X Y m) :
          PositiveYonedaExt (C := MetrizableLCA.{u}) X Y m) =
      yonedaProductLeftFreeHom (X := X) (Y := Y) (Z := Z) m n (FreeAbelianGroup.of a) := by
        exact QuotientAddGroup.lift_mk (yonedaRelationSubgroup (C := MetrizableLCA.{u}) X Y m)
          (yonedaProductLeft_relationSubgroup_le (X := X) (Y := Y) (Z := Z) m n)
          (FreeAbelianGroup.of a)
    _ = leftProductByYonedaExtension_metrizable (X := X) (Y := Y) (Z := Z) a n := by
        exact yonedaProductLeftFreeHom_of (X := X) (Y := Y) (Z := Z) a

@[simp]
theorem yonedaProduct_ofExtension_ofExtension
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X Y (m + 1))
    (b : YonedaExtension (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m) a)
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) b) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := n + (m + 1))
        (YonedaExtension.spliceLeftWith
          (C := MetrizableLCA.{u})
          (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a b) := by
  rw [yonedaProduct_ofExtension, leftProductByYonedaExtension_metrizable_ofExtension]

/-- Yoneda product on two strict short exact sequence generators. -/
theorem yonedaProduct_ofStrictShortExact_ofStrictShortExact
    {X Y Z M N : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero))
    (j : Z ⟶ N) (q : N ⟶ Y) (zero' : j ≫ q = 0)
    (h' : MetrizableLCA.strictShortExact (ShortComplex.mk j q zero')) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) 0 0
        (ofStrictShortExact (X := X) (Y := Y) i p zero h)
        (ofStrictShortExact (X := Y) (Y := Z) j q zero' h') =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := 1)
        (YonedaExtension.spliceLeftWith
          (C := MetrizableLCA.{u})
          (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
          (ShortExactExtension.toYonedaExtension
            (MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h))
          (ShortExactExtension.toYonedaExtension
            (MetrizableLCA.shortExactExtensionOfStrictShortExact j q zero' h'))) := by
  rw [ofStrictShortExact_eq_ofExtension, ofStrictShortExact_eq_ofExtension]
  exact yonedaProduct_ofExtension_ofExtension
    ((MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension)
    ((MetrizableLCA.shortExactExtensionOfStrictShortExact j q zero' h').toYonedaExtension)

/-- The quotient cast bridges the two parenthesizations of a triple splice. -/
theorem positiveYonedaExtCast_spliceLeftWith_assoc
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X W (m + 1))
    (b : YonedaExtension (C := MetrizableLCA.{u}) W Y (n + 1))
    (c : YonedaExtension (C := MetrizableLCA.{u}) Y Z (l + 1))
    (hdeg : l + (n + (m + 1) + 1) = (l + (n + 1)) + (m + 1)) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z)
          (n := l + (n + (m + 1) + 1))
          (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
            (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
            (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
              (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a b) c)) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z)
        (n := (l + (n + 1)) + (m + 1))
        (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
          (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a
          (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
            (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) b c)) := by
  dsimp [positiveYonedaExtCast, ofExtension]
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have hfree :
      positiveYonedaExtFreeCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg
          (FreeAbelianGroup.of
            (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
              (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
              (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
                (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a b) c) :
            PositiveYonedaExtFree (C := MetrizableLCA.{u}) X Z
              (l + (n + (m + 1) + 1))) =
        (FreeAbelianGroup.of
          (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
            (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a
            (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
              (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) b c)) :
          PositiveYonedaExtFree (C := MetrizableLCA.{u}) X Z
            ((l + (n + 1)) + (m + 1))) := by
    dsimp [positiveYonedaExtFreeCast]
    rw! [YonedaExtension.spliceLeftWith_assoc_heq
      (C := MetrizableLCA.{u})
      (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
      (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f) a b c]
    simp
  rw [hfree, sub_self]
  exact AddSubgroup.zero_mem _

/-- Product-level associativity on generators after casting the target degree. -/
theorem yonedaProduct_ofExtension_assoc_cast
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{u}) X W (m + 1))
    (b : YonedaExtension (C := MetrizableLCA.{u}) W Y (n + 1))
    (c : YonedaExtension (C := MetrizableLCA.{u}) Y Z (l + 1))
    (hdeg : l + (n + (m + 1) + 1) = (l + (n + 1)) + (m + 1)) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg
        (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n
            (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := W) (n := m) a)
            (ofExtension (C := MetrizableLCA.{u}) (X := W) (Y := Y) (n := n) b))
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l) c)) =
      yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1))
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := W) (n := m) a)
        (yonedaProduct (X := W) (Y := Y) (Z := Z) n l
          (ofExtension (C := MetrizableLCA.{u}) (X := W) (Y := Y) (n := n) b)
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l) c)) := by
  rw [yonedaProduct_ofExtension_ofExtension,
    yonedaProduct_ofExtension_ofExtension,
    yonedaProduct_ofExtension_ofExtension,
    yonedaProduct_ofExtension_ofExtension]
  exact positiveYonedaExtCast_spliceLeftWith_assoc (a := a) (b := b) (c := c) (hdeg := hdeg)

/-- Product-level associativity on strict short exact sequence generators. -/
theorem yonedaProduct_ofStrictShortExact_assoc_cast
    {X W Y Z M N P : MetrizableLCA.{u}} (i : W ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero))
    (j : Y ⟶ N) (q : N ⟶ W) (zero' : j ≫ q = 0)
    (h' : MetrizableLCA.strictShortExact (ShortComplex.mk j q zero'))
    (k : Z ⟶ P) (r : P ⟶ Y) (zero'' : k ≫ r = 0)
    (h'' : MetrizableLCA.strictShortExact (ShortComplex.mk k r zero'')) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z)
        (show 0 + (0 + (0 + 1) + 1) = (0 + (0 + 1)) + (0 + 1) by rfl)
        (yonedaProduct (X := X) (Y := Y) (Z := Z) 1 0
          (yonedaProduct (X := X) (Y := W) (Z := Y) 0 0
            (ofStrictShortExact (X := X) (Y := W) i p zero h)
            (ofStrictShortExact (X := W) (Y := Y) j q zero' h'))
          (ofStrictShortExact (X := Y) (Y := Z) k r zero'' h'')) =
      yonedaProduct (X := X) (Y := W) (Z := Z) 0 1
        (ofStrictShortExact (X := X) (Y := W) i p zero h)
        (yonedaProduct (X := W) (Y := Y) (Z := Z) 0 0
          (ofStrictShortExact (X := W) (Y := Y) j q zero' h')
          (ofStrictShortExact (X := Y) (Y := Z) k r zero'' h'')) := by
  rw [ofStrictShortExact_eq_ofExtension, ofStrictShortExact_eq_ofExtension,
    ofStrictShortExact_eq_ofExtension]
  exact yonedaProduct_ofExtension_assoc_cast
    (a := ((MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension))
    (b := ((MetrizableLCA.shortExactExtensionOfStrictShortExact j q zero' h').toYonedaExtension))
    (c := ((MetrizableLCA.shortExactExtensionOfStrictShortExact k r zero'' h'').toYonedaExtension))
    (hdeg := by rfl)

/-- Product-level associativity on strict `Ext¹` generators without a visible degree cast. -/
theorem yonedaProduct_ofStrictShortExact_assoc
    {X W Y Z M N P : MetrizableLCA.{u}} (i : W ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero))
    (j : Y ⟶ N) (q : N ⟶ W) (zero' : j ≫ q = 0)
    (h' : MetrizableLCA.strictShortExact (ShortComplex.mk j q zero'))
    (k : Z ⟶ P) (r : P ⟶ Y) (zero'' : k ≫ r = 0)
    (h'' : MetrizableLCA.strictShortExact (ShortComplex.mk k r zero'')) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) 1 0
        (yonedaProduct (X := X) (Y := W) (Z := Y) 0 0
          (ofStrictShortExact (X := X) (Y := W) i p zero h)
          (ofStrictShortExact (X := W) (Y := Y) j q zero' h'))
        (ofStrictShortExact (X := Y) (Y := Z) k r zero'' h'') =
      yonedaProduct (X := X) (Y := W) (Z := Z) 0 1
        (ofStrictShortExact (X := X) (Y := W) i p zero h)
        (yonedaProduct (X := W) (Y := Y) (Z := Z) 0 0
          (ofStrictShortExact (X := W) (Y := Y) j q zero' h')
          (ofStrictShortExact (X := Y) (Y := Z) k r zero'' h'')) := by
  simpa using
    yonedaProduct_ofStrictShortExact_assoc_cast i p zero h j q zero' h' k r zero'' h''

/--
Product-level associativity on positive-chain representatives after casting the
target degree.
-/
theorem yonedaProduct_ofPositiveChain_assoc_cast
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X W m)
    (q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) W Y n)
    (r : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z l)
    (hdeg : l + (n + (m + 1) + 1) = (l + (n + 1)) + (m + 1)) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg
        (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n
            (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := W) (n := m)
              p.toYonedaExtension)
            (ofExtension (C := MetrizableLCA.{u}) (X := W) (Y := Y) (n := n)
              q.toYonedaExtension))
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l)
            r.toYonedaExtension)) =
      yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1))
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := W) (n := m)
          p.toYonedaExtension)
        (yonedaProduct (X := W) (Y := Y) (Z := Z) n l
          (ofExtension (C := MetrizableLCA.{u}) (X := W) (Y := Y) (n := n)
            q.toYonedaExtension)
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l)
            r.toYonedaExtension)) := by
  exact yonedaProduct_ofExtension_assoc_cast
    (a := p.toYonedaExtension) (b := q.toYonedaExtension) (c := r.toYonedaExtension)
    (hdeg := hdeg)

/-- Product-level associativity on positive-chain Ext classes after casting the target degree. -/
theorem yonedaProduct_ofPositiveChainClass_assoc_cast
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X W m)
    (q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) W Y n)
    (r : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z l)
    (hdeg : l + (n + (m + 1) + 1) = (l + (n + 1)) + (m + 1)) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg
        (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n
            (ofPositiveChain (X := X) (Y := W) p)
            (ofPositiveChain (X := W) (Y := Y) q))
          (ofPositiveChain (X := Y) (Y := Z) r)) =
      yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1))
        (ofPositiveChain (X := X) (Y := W) p)
        (yonedaProduct (X := W) (Y := Y) (Z := Z) n l
          (ofPositiveChain (X := W) (Y := Y) q)
          (ofPositiveChain (X := Y) (Y := Z) r)) := by
  rw [ofPositiveChain_eq_ofExtension p, ofPositiveChain_eq_ofExtension q,
    ofPositiveChain_eq_ofExtension r]
  exact yonedaProduct_ofPositiveChain_assoc_cast p q r hdeg

/--
Product-level associativity on positive-chain representatives, using the
canonical arithmetic cast between the two target degrees.
-/
theorem yonedaProduct_ofPositiveChain_assoc
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X W m)
    (q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) W Y n)
    (r : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z l) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) (by omega)
        (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n
            (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := W) (n := m)
              p.toYonedaExtension)
            (ofExtension (C := MetrizableLCA.{u}) (X := W) (Y := Y) (n := n)
              q.toYonedaExtension))
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l)
            r.toYonedaExtension)) =
      yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1))
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := W) (n := m)
          p.toYonedaExtension)
        (yonedaProduct (X := W) (Y := Y) (Z := Z) n l
          (ofExtension (C := MetrizableLCA.{u}) (X := W) (Y := Y) (n := n)
            q.toYonedaExtension)
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l)
            r.toYonedaExtension)) := by
  exact yonedaProduct_ofPositiveChain_assoc_cast p q r (by omega)

/--
Product-level associativity on positive-chain Ext classes, using the canonical
arithmetic cast between the two target degrees.
-/
theorem yonedaProduct_ofPositiveChainClass_assoc
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X W m)
    (q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) W Y n)
    (r : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z l) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) (by omega)
        (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n
            (ofPositiveChain (X := X) (Y := W) p)
            (ofPositiveChain (X := W) (Y := Y) q))
          (ofPositiveChain (X := Y) (Y := Z) r)) =
      yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1))
        (ofPositiveChain (X := X) (Y := W) p)
    (yonedaProduct (X := W) (Y := Y) (Z := Z) n l
      (ofPositiveChain (X := W) (Y := Y) q)
      (ofPositiveChain (X := Y) (Y := Z) r)) := by
  exact yonedaProduct_ofPositiveChainClass_assoc_cast p q r (by omega)

/--
Quotient-wide product-level associativity in positive degrees after casting the
target degree.
-/
theorem yonedaProduct_assoc_cast
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X W (m + 1))
    (b : YonedaExt (C := MetrizableLCA.{u}) W Y (n + 1))
    (c : YonedaExt (C := MetrizableLCA.{u}) Y Z (l + 1))
    (hdeg : l + (n + (m + 1) + 1) = (l + (n + 1)) + (m + 1)) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg
        (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n a b) c) =
      yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1)) a
        (yonedaProduct (X := W) (Y := Y) (Z := Z) n l b c) := by
  let lhsA : YonedaExt (C := MetrizableLCA.{u}) X W (m + 1) →+
      PositiveYonedaExt (C := MetrizableLCA.{u}) X Z ((l + (n + 1)) + (m + 1)) :=
    (positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg).comp
      (((yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l).flip c).comp
        ((yonedaProduct (X := X) (Y := W) (Z := Y) m n).flip b))
  let rhsA : YonedaExt (C := MetrizableLCA.{u}) X W (m + 1) →+
      PositiveYonedaExt (C := MetrizableLCA.{u}) X Z ((l + (n + 1)) + (m + 1)) :=
    (yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1))).flip
      (yonedaProduct (X := W) (Y := Y) (Z := Z) n l b c)
  have hA : lhsA = rhsA := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro a'
    let a₀ := ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := W) (n := m) a'
    let lhsB : YonedaExt (C := MetrizableLCA.{u}) W Y (n + 1) →+
        PositiveYonedaExt (C := MetrizableLCA.{u}) X Z ((l + (n + 1)) + (m + 1)) :=
      (positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg).comp
        (((yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l).flip c).comp
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n a₀))
    let rhsB : YonedaExt (C := MetrizableLCA.{u}) W Y (n + 1) →+
        PositiveYonedaExt (C := MetrizableLCA.{u}) X Z ((l + (n + 1)) + (m + 1)) :=
      (yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1)) a₀).comp
        ((yonedaProduct (X := W) (Y := Y) (Z := Z) n l).flip c)
    have hB : lhsB = rhsB := by
      apply QuotientAddGroup.addMonoidHom_ext
      apply FreeAbelianGroup.lift_ext
      intro b'
      let b₀ := ofExtension (C := MetrizableLCA.{u}) (X := W) (Y := Y) (n := n) b'
      let lhsC : YonedaExt (C := MetrizableLCA.{u}) Y Z (l + 1) →+
          PositiveYonedaExt (C := MetrizableLCA.{u}) X Z ((l + (n + 1)) + (m + 1)) :=
        (positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg).comp
          (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
            (yonedaProduct (X := X) (Y := W) (Z := Y) m n a₀ b₀))
      let rhsC : YonedaExt (C := MetrizableLCA.{u}) Y Z (l + 1) →+
          PositiveYonedaExt (C := MetrizableLCA.{u}) X Z ((l + (n + 1)) + (m + 1)) :=
        (yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1)) a₀).comp
          (yonedaProduct (X := W) (Y := Y) (Z := Z) n l b₀)
      have hC : lhsC = rhsC := by
        apply QuotientAddGroup.addMonoidHom_ext
        apply FreeAbelianGroup.lift_ext
        intro c'
        change
          positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) hdeg
              (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
                (yonedaProduct (X := X) (Y := W) (Z := Y) m n a₀ b₀)
                (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l) c')) =
            yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1)) a₀
              (yonedaProduct (X := W) (Y := Y) (Z := Z) n l b₀
                (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := l) c'))
        exact yonedaProduct_ofExtension_assoc_cast
          (a := a') (b := b') (c := c') (hdeg := hdeg)
      exact congrArg (fun f => f c) hC
    exact congrArg (fun f => f b) hB
  exact congrArg (fun f => f a) hA

/--
Quotient-wide product-level associativity in positive degrees, using the
canonical arithmetic cast between the two target degrees.
-/
theorem yonedaProduct_assoc
    {X W Y Z : MetrizableLCA.{u}} {m n l : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X W (m + 1))
    (b : YonedaExt (C := MetrizableLCA.{u}) W Y (n + 1))
    (c : YonedaExt (C := MetrizableLCA.{u}) Y Z (l + 1)) :
    positiveYonedaExtCast (C := MetrizableLCA.{u}) (X := X) (Y := Z) (by omega)
        (yonedaProduct (X := X) (Y := Y) (Z := Z) (n + (m + 1)) l
          (yonedaProduct (X := X) (Y := W) (Z := Y) m n a b) c) =
      yonedaProduct (X := X) (Y := W) (Z := Z) m (l + (n + 1)) a
        (yonedaProduct (X := W) (Y := Y) (Z := Z) n l b c) := by
  exact yonedaProduct_assoc_cast a b c (by omega)

theorem yonedaProduct_add_left
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a b : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n (a + b) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a +
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n b :=
  map_add (yonedaProduct (X := X) (Y := Y) (Z := Z) m n) a b

theorem yonedaProduct_add_right
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (b c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a (b + c) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a b +
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c :=
  map_add (yonedaProduct (X := X) (Y := Y) (Z := Z) m n a) b c

theorem yonedaProduct_neg_left
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n (-a) =
      -yonedaProduct (X := X) (Y := Y) (Z := Z) m n a :=
  map_neg (yonedaProduct (X := X) (Y := Y) (Z := Z) m n) a

theorem yonedaProduct_neg_right
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (b : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a (-b) =
      -yonedaProduct (X := X) (Y := Y) (Z := Z) m n a b :=
  map_neg (yonedaProduct (X := X) (Y := Y) (Z := Z) m n a) b

theorem yonedaProduct_sub_left
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a b : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n (a - b) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a -
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n b :=
  map_sub (yonedaProduct (X := X) (Y := Y) (Z := Z) m n) a b

theorem yonedaProduct_sub_right
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (b c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a (b - c) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a b -
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c :=
  map_sub (yonedaProduct (X := X) (Y := Y) (Z := Z) m n a) b c

/-- Zero in the left Ext variable gives the zero Yoneda product homomorphism. -/
theorem yonedaProduct_zero_left
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ} :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (0 : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1)) =
      0 :=
  map_zero (yonedaProduct (X := X) (Y := Y) (Z := Z) m n)

/-- Zero in the right Ext variable is killed by the Yoneda product. -/
theorem yonedaProduct_zero_right
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (0 : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) =
      0 :=
  map_zero (yonedaProduct (X := X) (Y := Y) (Z := Z) m n a)

/-- The public `baer_sum` API is additive in the left Ext variable of the Yoneda product. -/
theorem yonedaProduct_baer_sum_left
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a b : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n (baer_sum a b) c =
      baer_sum
        (yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c)
        (yonedaProduct (X := X) (Y := Y) (Z := Z) m n b c) := by
  simp [baer_sum]

/-- The public `baer_sum` API is additive in the right Ext variable of the Yoneda product. -/
theorem yonedaProduct_baer_sum_right
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (b c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a (baer_sum b c) =
      baer_sum
        (yonedaProduct (X := X) (Y := Y) (Z := Z) m n a b)
        (yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c) := by
  simp [baer_sum]

/-- The public `baer_sum` API with a negative right summand is subtraction in the left variable. -/
theorem yonedaProduct_baer_sum_neg_left
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a b : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n (baer_sum a (-b)) c =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c -
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n b c := by
  simp [baer_sum, sub_eq_add_neg]

/-- The public `baer_sum` API with a negative right summand is subtraction in the right variable. -/
theorem yonedaProduct_baer_sum_neg_right
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (b c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a (baer_sum b (-c)) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a b -
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c := by
  simp [baer_sum, sub_eq_add_neg]

/-- The public `baer_sum` API with a negative left summand is subtraction in the left variable. -/
theorem yonedaProduct_baer_sum_neg_left_summand_left
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a b : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n (baer_sum (-a) b) c =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n b c -
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c := by
  rw [baer_sum_neg_left_eq_sub]
  exact congrArg (fun f => f c)
    (yonedaProduct_sub_left (X := X) (Y := Y) (Z := Z) (m := m) (n := n) b a)

/-- The public `baer_sum` API with a negative left summand is subtraction in the right variable. -/
theorem yonedaProduct_baer_sum_neg_left_summand_right
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt (C := MetrizableLCA.{u}) X Y (m + 1))
    (b c : YonedaExt (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a (baer_sum (-b) c) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a c -
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n a b := by
  rw [baer_sum_neg_left_eq_sub]
  exact yonedaProduct_sub_right (X := X) (Y := Y) (Z := Z) (m := m) (n := n) a c b

/-- The free abelian group map induced by splicing a positive one-fold chain on the left. -/
def positiveChainLeftFreeHom :
    {X Y Z : C} → {m : ℕ} →
      YonedaExtension.PositiveChain X Y m → (n : ℕ) →
        PositiveYonedaExtFree Y Z n →+ PositiveYonedaExtFree X Z (n + (m + 1))
  | _, _, _, 0, YonedaExtension.PositiveChain.one e, n => consLeftFreeHom e n
  | _, _, _, m + 1, YonedaExtension.PositiveChain.cons e tail, n => by
      have hidx : n + (m + 1) + 1 = n + (m + 1 + 1) := by omega
      exact hidx ▸ ((consLeftFreeHom e (n + (m + 1))).comp
        (positiveChainLeftFreeHom tail n))

/--
Splicing by a fixed positive one-fold chain preserves the local Yoneda
relations in the right variable.
-/
theorem positiveChainLeft_relationSubgroup_le :
    {X Y Z : C} → {m : ℕ} →
      (p : YonedaExtension.PositiveChain X Y m) → (n : ℕ) →
        yonedaRelationSubgroup Y Z n ≤
          (yonedaRelationSubgroup X Z (n + (m + 1))).comap
            (positiveChainLeftFreeHom p n)
  | X, Y, Z, 0, YonedaExtension.PositiveChain.one e, n => by
      simpa [positiveChainLeftFreeHom] using
        consLeft_relationSubgroup_le (X := X) (Y := Y) (Z := Z) e n
  | _, _, Z, m + 1, YonedaExtension.PositiveChain.cons e tail, n => by
      intro z hz
      have htail := positiveChainLeft_relationSubgroup_le (Z := Z) tail n hz
      have hhead := consLeft_relationSubgroup_le e (n + (m + 1)) htail
      exact hhead

/-- A fixed positive one-fold chain acts on the right by Yoneda splicing. -/
noncomputable def leftProductByPositiveChain {m : ℕ}
    (p : YonedaExtension.PositiveChain X Y m) (n : ℕ) :
    YonedaExt Y Z (n + 1) →+ YonedaExt X Z ((n + (m + 1)) + 1) :=
  QuotientAddGroup.map (yonedaRelationSubgroup Y Z n)
    (yonedaRelationSubgroup X Z (n + (m + 1)))
    (positiveChainLeftFreeHom (Z := Z) p n)
    (positiveChainLeft_relationSubgroup_le (Z := Z) p n)

@[simp]
theorem positiveChainLeftFreeHom_of {m : ℕ}
    (p : YonedaExtension.PositiveChain X Y m)
    (a : YonedaExtension Y Z (n + 1)) :
    positiveChainLeftFreeHom (Z := Z) p n (FreeAbelianGroup.of a) =
      FreeAbelianGroup.of (YonedaExtension.PositiveChain.consLeftMap p a) := by
  induction p with
  | one e =>
      rfl
  | cons e tail ih =>
      simp only [positiveChainLeftFreeHom]
      change consLeftFreeHom e _
        (positiveChainLeftFreeHom tail n (FreeAbelianGroup.of a)) = _
      rw [ih]
      rfl

@[simp]
theorem leftProductByPositiveChain_ofExtension {m : ℕ}
    (p : YonedaExtension.PositiveChain X Y m)
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      ofExtension (X := X) (Y := Z) (n := n + (m + 1))
        (YonedaExtension.PositiveChain.consLeftMap p a) := by
  dsimp [leftProductByPositiveChain, ofExtension]
  calc
    (QuotientAddGroup.map (yonedaRelationSubgroup Y Z n)
          (yonedaRelationSubgroup X Z (n + (m + 1)))
          (positiveChainLeftFreeHom (Z := Z) p n)
          (positiveChainLeft_relationSubgroup_le (Z := Z) p n))
        ((FreeAbelianGroup.of a : PositiveYonedaExtFree Y Z n) :
          PositiveYonedaExt Y Z n) =
        ((positiveChainLeftFreeHom (Z := Z) p n (FreeAbelianGroup.of a) :
          PositiveYonedaExtFree X Z (n + (m + 1))) :
          PositiveYonedaExt X Z (n + (m + 1))) := by
          simp
    _ = ((FreeAbelianGroup.of (YonedaExtension.PositiveChain.consLeftMap p a) :
          PositiveYonedaExtFree X Z (n + (m + 1))) :
          PositiveYonedaExt X Z (n + (m + 1))) := by
          rw [positiveChainLeftFreeHom_of]

/--
MetrizableLCA left splicing by a positive chain agrees in Ext with the
canonical arbitrary-left splice representative.
-/
theorem ofExtension_spliceLeftWith_positiveChain_eq
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m)
    (a : YonedaExtension (C := MetrizableLCA.{u}) Y Z (n + 1)) :
    ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := n + (m + 1))
        (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
          (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
          p.toYonedaExtension a) =
      ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Z) (n := n + (m + 1))
        (YonedaExtension.PositiveChain.consLeftMap p a) := by
  induction p generalizing Z n with
  | @one X0 Y0 e =>
      change ofExtension (C := MetrizableLCA.{u}) (X := X0) (Y := Z) (n := n + 1)
          (YonedaExtension.cons e
            (YonedaExtension.pullbackHeadWith (C := MetrizableLCA.{u}) (𝟙 Y0)
              (fun {_} e => MetrizableLCA.shortExactExtensionPullback e (𝟙 Y0)) a)) =
        ofExtension (C := MetrizableLCA.{u}) (X := X0) (Y := Z) (n := n + 1)
          (YonedaExtension.cons e a)
      exact ofExtension_eq_ofExtension_of_rel
        (YonedaExtension.Rel.cons (ShortExactExtension.Iso.refl e)
          (MetrizableLCA.yonedaExtensionPullbackHeadIdRel a))
  | @cons X0 Y0 W0 m0 e tail ih =>
      calc
        ofExtension (C := MetrizableLCA.{u}) (X := X0) (Y := Z)
            (n := n + ((m0 + 1) + 1))
            (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
              (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
              (YonedaExtension.PositiveChain.cons e tail).toYonedaExtension a) =
          leftProductByExtension (C := MetrizableLCA.{u}) (X := X0) (Y := W0)
            (Z := Z) e (n + (m0 + 1))
            (ofExtension (C := MetrizableLCA.{u}) (X := W0) (Y := Z)
              (n := n + (m0 + 1))
              (YonedaExtension.spliceLeftWith (C := MetrizableLCA.{u})
                (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
                tail.toYonedaExtension a)) := by
            rw [leftProductByExtension_ofExtension]
            simp [YonedaExtension.PositiveChain.toYonedaExtension, YonedaExtension.consLeftMap]
        _ = leftProductByExtension (C := MetrizableLCA.{u}) (X := X0) (Y := W0)
            (Z := Z) e (n + (m0 + 1))
            (ofExtension (C := MetrizableLCA.{u}) (X := W0) (Y := Z)
              (n := n + (m0 + 1))
              (YonedaExtension.PositiveChain.consLeftMap tail a)) := by
            rw [ih]
        _ = ofExtension (C := MetrizableLCA.{u}) (X := X0) (Y := Z)
            (n := n + ((m0 + 1) + 1))
            (YonedaExtension.PositiveChain.consLeftMap
              (YonedaExtension.PositiveChain.cons e tail) a) := by
            rw [leftProductByExtension_ofExtension]
            simp [YonedaExtension.PositiveChain.consLeftMap, YonedaExtension.consLeftMap]

/-- Arbitrary-left MetrizableLCA product by a positive chain equals the positive-chain action. -/
theorem leftProductByYonedaExtension_metrizable_ofPositiveChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m) :
    leftProductByYonedaExtension_metrizable
        (X := X) (Y := Y) (Z := Z) p.toYonedaExtension n =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByYonedaExtension_metrizable
      (X := X) (Y := Y) (Z := Z) p.toYonedaExtension n
      (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) a) =
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n
      (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n) a)
  rw [leftProductByYonedaExtension_metrizable_ofExtension,
    leftProductByPositiveChain_ofExtension]
  exact ofExtension_spliceLeftWith_positiveChain_eq p a

/-- Yoneda product by a positive one-fold chain agrees with the positive-chain action. -/
theorem yonedaProduct_ofPositiveChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
          p.toYonedaExtension) =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n := by
  rw [yonedaProduct_ofExtension]
  exact leftProductByYonedaExtension_metrizable_ofPositiveChain p

/-- Termwise-related positive left chains give the same spliced class on generators. -/
theorem leftProductByPositiveChain_ofExtension_eq_of_rel {m : ℕ}
    {p q : YonedaExtension.PositiveChain X Y m}
    (h : YonedaExtension.PositiveChain.Rel p q)
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) q n
        (ofExtension (X := Y) (Y := Z) (n := n) a) := by
  rw [leftProductByPositiveChain_ofExtension, leftProductByPositiveChain_ofExtension]
  exact ofExtension_eq_ofExtension_of_rel (h.consLeftMap a)

/-- A positive-chain Baer sum in the left factor is additive after splicing a generator. -/
theorem leftProductByPositiveChain_ofExtension_eq_add_of_baerLeftChain {m : ℕ}
    {p₁ p₂ sum : YonedaExtension.PositiveChain X Y m}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum)
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) sum n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₁ n
          (ofExtension (X := Y) (Y := Z) (n := n) a) +
        leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₂ n
          (ofExtension (X := Y) (Y := Z) (n := n) a) := by
  rw [leftProductByPositiveChain_ofExtension, leftProductByPositiveChain_ofExtension,
    leftProductByPositiveChain_ofExtension]
  exact ofExtension_eq_add_of_baerChain (h.consLeftMap a)

/-- The public `baer_sum` API agrees with positive-chain left-factor additivity. -/
theorem leftProductByPositiveChain_baer_sum_ofExtension_eq_of_baerLeftChain {m : ℕ}
    {p₁ p₂ sum : YonedaExtension.PositiveChain X Y m}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum)
    (a : YonedaExtension Y Z (n + 1)) :
    baer_sum
        (leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₁ n
          (ofExtension (X := Y) (Y := Z) (n := n) a))
        (leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₂ n
          (ofExtension (X := Y) (Y := Z) (n := n) a)) =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) sum n
        (ofExtension (X := Y) (Y := Z) (n := n) a) := by
  dsimp [baer_sum]
  exact (leftProductByPositiveChain_ofExtension_eq_add_of_baerLeftChain h a).symm

/-- A fixed positive left chain with a split factor gives zero after splicing. -/
theorem leftProductByPositiveChain_ofExtension_eq_zero_of_splitFactor {m : ℕ}
    {p : YonedaExtension.PositiveChain X Y m}
    (h : YonedaExtension.PositiveChain.SplitFactorData p)
    (a : YonedaExtension Y Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n
        (ofExtension (X := Y) (Y := Z) (n := n) a) =
      (0 : YonedaExt X Z ((n + (m + 1)) + 1)) := by
  rw [leftProductByPositiveChain_ofExtension]
  exact ofExtension_eq_zero_of_splitFactorData (h.consLeftMap a)

/-- A head isomorphism of positive left chains gives the same spliced class. -/
theorem leftProductByPositiveChain_cons_ofExtension_eq_of_isoHead
    {W : C} {m : ℕ} {e e' : ShortExactExtension X Y}
    (h : ShortExactExtension.Iso e e')
    (p : YonedaExtension.PositiveChain Y W m)
    (a : YonedaExtension W Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons e p) n
        (ofExtension (X := W) (Y := Z) (n := n) a) =
      leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons e' p) n
        (ofExtension (X := W) (Y := Z) (n := n) a) := by
  rw [leftProductByPositiveChain_ofExtension, leftProductByPositiveChain_ofExtension]
  exact ofExtension_eq_ofExtension_of_rel
    (YonedaExtension.Rel.cons h
      (YonedaExtension.Rel.refl (YonedaExtension.PositiveChain.consLeftMap p a)))

/-- A Baer relation in the head of a positive left chain remains additive after splicing. -/
theorem leftProductByPositiveChain_cons_ofExtension_eq_add_of_baerHead
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {W : C} {m : ℕ} {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (p : YonedaExtension.PositiveChain Y W m)
    (a : YonedaExtension W Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons sum p) n
        (ofExtension (X := W) (Y := Z) (n := n) a) =
      leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
          (YonedaExtension.PositiveChain.cons e₁ p) n
          (ofExtension (X := W) (Y := Z) (n := n) a) +
        leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
          (YonedaExtension.PositiveChain.cons e₂ p) n
          (ofExtension (X := W) (Y := Z) (n := n) a) := by
  rw [leftProductByPositiveChain_ofExtension, leftProductByPositiveChain_ofExtension,
    leftProductByPositiveChain_ofExtension]
  simpa [YonedaExtension.PositiveChain.consLeftMap, Nat.add_assoc] using
    ofExtension_eq_add_of_baerHead h (YonedaExtension.PositiveChain.consLeftMap p a)

/-- The public `baer_sum` API agrees with head-Baer additivity for positive left chains. -/
theorem leftProductByPositiveChain_cons_baer_sum_ofExtension_eq_of_baerHead
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {W : C} {m : ℕ} {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (p : YonedaExtension.PositiveChain Y W m)
    (a : YonedaExtension W Z (n + 1)) :
    baer_sum
        (leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
          (YonedaExtension.PositiveChain.cons e₁ p) n
          (ofExtension (X := W) (Y := Z) (n := n) a))
        (leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
          (YonedaExtension.PositiveChain.cons e₂ p) n
          (ofExtension (X := W) (Y := Z) (n := n) a)) =
      leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons sum p) n
        (ofExtension (X := W) (Y := Z) (n := n) a) := by
  dsimp [baer_sum]
  exact (leftProductByPositiveChain_cons_ofExtension_eq_add_of_baerHead h p a).symm

/-- A fixed positive left chain with a split factor gives the zero homomorphism. -/
theorem leftProductByPositiveChain_eq_zero_of_splitFactor {m : ℕ}
    {p : YonedaExtension.PositiveChain X Y m}
    (h : YonedaExtension.PositiveChain.SplitFactorData p) (n : ℕ) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n = 0 := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n
      (ofExtension (X := Y) (Y := Z) (n := n) a) = 0
  exact leftProductByPositiveChain_ofExtension_eq_zero_of_splitFactor h a

/-- Termwise-related positive left chains induce the same homomorphism. -/
theorem leftProductByPositiveChain_eq_of_rel {m : ℕ}
    {p q : YonedaExtension.PositiveChain X Y m}
    (h : YonedaExtension.PositiveChain.Rel p q) (n : ℕ) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) q n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n
      (ofExtension (X := Y) (Y := Z) (n := n) a) =
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) q n
      (ofExtension (X := Y) (Y := Z) (n := n) a)
  exact leftProductByPositiveChain_ofExtension_eq_of_rel h a

/-- Isomorphic heads of positive left chains induce the same homomorphism on right Ext. -/
theorem leftProductByPositiveChain_cons_eq_of_isoHead
    {W : C} {m : ℕ} {e e' : ShortExactExtension X Y}
    (h : ShortExactExtension.Iso e e') (p : YonedaExtension.PositiveChain Y W m) (n : ℕ) :
    leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons e p) n =
      leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons e' p) n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
      (YonedaExtension.PositiveChain.cons e p) n
      (ofExtension (X := W) (Y := Z) (n := n) a) =
    leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
      (YonedaExtension.PositiveChain.cons e' p) n
      (ofExtension (X := W) (Y := Z) (n := n) a)
  exact leftProductByPositiveChain_cons_ofExtension_eq_of_isoHead h p a

/-- A positive-chain Baer sum in the left factor is additive as a homomorphism. -/
theorem leftProductByPositiveChain_eq_add_of_baerLeftChain {m : ℕ}
    {p₁ p₂ sum : YonedaExtension.PositiveChain X Y m}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) (n : ℕ) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) sum n =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₁ n +
        leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₂ n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) sum n
      (ofExtension (X := Y) (Y := Z) (n := n) a) =
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₁ n
        (ofExtension (X := Y) (Y := Z) (n := n) a) +
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p₂ n
        (ofExtension (X := Y) (Y := Z) (n := n) a)
  exact leftProductByPositiveChain_ofExtension_eq_add_of_baerLeftChain h a

/-- A Baer relation in the head of a positive left chain is additive as a homomorphism. -/
theorem leftProductByPositiveChain_cons_eq_add_of_baerHead
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {W : C} {m : ℕ} {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum)
    (p : YonedaExtension.PositiveChain Y W m) (n : ℕ) :
    leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons sum p) n =
      leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
          (YonedaExtension.PositiveChain.cons e₁ p) n +
        leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
          (YonedaExtension.PositiveChain.cons e₂ p) n := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro a
  change leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
      (YonedaExtension.PositiveChain.cons sum p) n
      (ofExtension (X := W) (Y := Z) (n := n) a) =
    leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons e₁ p) n
        (ofExtension (X := W) (Y := Z) (n := n) a) +
      leftProductByPositiveChain (X := X) (Y := W) (Z := Z)
        (YonedaExtension.PositiveChain.cons e₂ p) n
        (ofExtension (X := W) (Y := Z) (n := n) a)
  exact leftProductByPositiveChain_cons_ofExtension_eq_add_of_baerHead h p a

/-- Left splicing by a fixed positive chain is additive in the right Ext variable. -/
theorem leftProductByPositiveChain_add {m : ℕ}
    (p : YonedaExtension.PositiveChain X Y m) (n : ℕ)
    (a b : YonedaExt Y Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n (a + b) =
      leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n a +
        leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n b :=
  (leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n).map_add a b

/-- The public `baer_sum` API is preserved by fixed positive-chain left splicing. -/
theorem leftProductByPositiveChain_baer_sum {m : ℕ}
    (p : YonedaExtension.PositiveChain X Y m) (n : ℕ)
    (a b : YonedaExt Y Z (n + 1)) :
    leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n (baer_sum a b) =
      baer_sum
        (leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n a)
        (leftProductByPositiveChain (X := X) (Y := Y) (Z := Z) p n b) := by
  dsimp [baer_sum]
  exact leftProductByPositiveChain_add (X := X) (Y := Y) (Z := Z) p n a b

/-- Termwise-related positive left chains give the same public Yoneda product. -/
theorem yonedaProduct_ofPositiveChain_eq_of_rel
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.Rel p q) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
          p.toYonedaExtension) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
          q.toYonedaExtension) := by
  rw [yonedaProduct_ofPositiveChain, yonedaProduct_ofPositiveChain]
  exact leftProductByPositiveChain_eq_of_rel h n

/-- Termwise-related positive-chain Ext classes give the same public Yoneda product. -/
theorem yonedaProduct_ofPositiveChainClass_eq_of_rel
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.Rel p q) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofPositiveChain (X := X) (Y := Y) p) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofPositiveChain (X := X) (Y := Y) q) := by
  rw [ofPositiveChain_eq_ofExtension, ofPositiveChain_eq_ofExtension]
  exact yonedaProduct_ofPositiveChain_eq_of_rel h

/-- A positive left chain with a split factor gives the zero public Yoneda product. -/
theorem yonedaProduct_ofPositiveChain_eq_zero_of_splitFactor
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.SplitFactorData p) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
          p.toYonedaExtension) =
      0 := by
  rw [yonedaProduct_ofPositiveChain]
  exact leftProductByPositiveChain_eq_zero_of_splitFactor h n

/-- A positive-chain Ext class with a split factor gives the zero public Yoneda product. -/
theorem yonedaProduct_ofPositiveChainClass_eq_zero_of_splitFactor
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.SplitFactorData p) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofPositiveChain (X := X) (Y := Y) p) =
      0 := by
  rw [ofPositiveChain_eq_ofExtension]
  exact yonedaProduct_ofPositiveChain_eq_zero_of_splitFactor h

/-- A positive-chain Baer sum in the left factor is additive for the public Yoneda product. -/
theorem yonedaProduct_ofPositiveChain_eq_add_of_baerLeftChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
          sum.toYonedaExtension) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n
          (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
            p₁.toYonedaExtension) +
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n
          (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
            p₂.toYonedaExtension) := by
  rw [yonedaProduct_ofPositiveChain, yonedaProduct_ofPositiveChain,
    yonedaProduct_ofPositiveChain]
  exact leftProductByPositiveChain_eq_add_of_baerLeftChain h n

/-- A positive-chain Baer sum is additive for the public Yoneda product on Ext classes. -/
theorem yonedaProduct_ofPositiveChainClass_eq_add_of_baerLeftChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofPositiveChain (X := X) (Y := Y) sum) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n
          (ofPositiveChain (X := X) (Y := Y) p₁) +
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n
          (ofPositiveChain (X := X) (Y := Y) p₂) := by
  rw [ofPositiveChain_eq_ofExtension, ofPositiveChain_eq_ofExtension,
    ofPositiveChain_eq_ofExtension]
  exact yonedaProduct_ofPositiveChain_eq_add_of_baerLeftChain h

/-- The public `baer_sum` API in the left Ext variable respects positive-chain Baer sums. -/
theorem yonedaProduct_baer_sum_left_ofPositiveChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (baer_sum
          (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
            p₁.toYonedaExtension)
          (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
            p₂.toYonedaExtension)) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofExtension (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := m)
          sum.toYonedaExtension) := by
  rw [baer_sum_ofExtension_eq_of_baerChain h.toYonedaExtension]

/-- The public `baer_sum` API in the left Ext variable respects `ofPositiveChain` Baer sums. -/
theorem yonedaProduct_baer_sum_left_ofPositiveChainClass
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) X Y m}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (baer_sum
          (ofPositiveChain (X := X) (Y := Y) p₁)
          (ofPositiveChain (X := X) (Y := Y) p₂)) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n
        (ofPositiveChain (X := X) (Y := Y) sum) := by
  rw [ofPositiveChain_eq_ofExtension, ofPositiveChain_eq_ofExtension,
    ofPositiveChain_eq_ofExtension]
  exact yonedaProduct_baer_sum_left_ofPositiveChain h

/-- Termwise-related positive-chain Ext classes in the right variable give the same product. -/
theorem yonedaProduct_right_ofPositiveChainClass_eq_of_rel
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.Rel p q) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofPositiveChain (X := Y) (Y := Z) p) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofPositiveChain (X := Y) (Y := Z) q) := by
  rw [ofPositiveChain_eq_ofPositiveChain_of_rel h]

/-- A right positive-chain Ext class with a split factor gives the zero product. -/
theorem yonedaProduct_right_ofPositiveChainClass_eq_zero_of_splitFactor
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.SplitFactorData p) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofPositiveChain (X := Y) (Y := Z) p) =
      0 := by
  rw [ofPositiveChain_eq_zero_of_splitFactor h]
  exact yonedaProduct_zero_right (X := X) (Y := Y) (Z := Z) (m := m) (n := n) a

/-- A right positive-chain Baer sum is additive for the public Yoneda product. -/
theorem yonedaProduct_right_ofPositiveChainClass_eq_add_of_baerRightChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofPositiveChain (X := Y) (Y := Z) sum) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
          (ofPositiveChain (X := Y) (Y := Z) p₁) +
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
          (ofPositiveChain (X := Y) (Y := Z) p₂) := by
  rw [ofPositiveChain_eq_add_of_baerChain h]
  exact yonedaProduct_add_right (X := X) (Y := Y) (Z := Z) (m := m) (n := n)
    a (ofPositiveChain (X := Y) (Y := Z) p₁) (ofPositiveChain (X := Y) (Y := Z) p₂)

/-- The public `baer_sum` API in the right Ext variable respects `ofPositiveChain` Baer sums. -/
theorem yonedaProduct_baer_sum_right_ofPositiveChainClass
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (baer_sum
          (ofPositiveChain (X := Y) (Y := Z) p₁)
          (ofPositiveChain (X := Y) (Y := Z) p₂)) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofPositiveChain (X := Y) (Y := Z) sum) := by
  rw [baer_sum_ofPositiveChain_eq_of_baerChain h]

/-- Termwise-related positive-chain representatives in the right variable give the same product. -/
theorem yonedaProduct_right_ofPositiveChain_eq_of_rel
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p q : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.Rel p q) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
          p.toYonedaExtension) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
          q.toYonedaExtension) := by
  rw [← ofPositiveChain_eq_ofExtension p, ← ofPositiveChain_eq_ofExtension q]
  exact yonedaProduct_right_ofPositiveChainClass_eq_of_rel a h

/-- A right positive-chain representative with a split factor gives the zero product. -/
theorem yonedaProduct_right_ofPositiveChain_eq_zero_of_splitFactor
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.SplitFactorData p) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
          p.toYonedaExtension) =
      0 := by
  rw [← ofPositiveChain_eq_ofExtension p]
  exact yonedaProduct_right_ofPositiveChainClass_eq_zero_of_splitFactor a h

/-- A right positive-chain representative Baer sum is additive for the public Yoneda product. -/
theorem yonedaProduct_right_ofPositiveChain_eq_add_of_baerRightChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
          sum.toYonedaExtension) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
            p₁.toYonedaExtension) +
        yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
            p₂.toYonedaExtension) := by
  rw [← ofPositiveChain_eq_ofExtension sum, ← ofPositiveChain_eq_ofExtension p₁,
    ← ofPositiveChain_eq_ofExtension p₂]
  exact yonedaProduct_right_ofPositiveChainClass_eq_add_of_baerRightChain a h

/--
The public `baer_sum` API in the right Ext variable respects positive-chain
representative Baer sums.
-/
theorem yonedaProduct_baer_sum_right_ofPositiveChain
    {X Y Z : MetrizableLCA.{u}} {m n : ℕ}
    (a : YonedaExt X Y (m + 1))
    {p₁ p₂ sum : YonedaExtension.PositiveChain (C := MetrizableLCA.{u}) Y Z n}
    (h : YonedaExtension.PositiveChain.BaerSumData p₁ p₂ sum) :
    yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (baer_sum
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
            p₁.toYonedaExtension)
          (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
            p₂.toYonedaExtension)) =
      yonedaProduct (X := X) (Y := Y) (Z := Z) m n a
        (ofExtension (C := MetrizableLCA.{u}) (X := Y) (Y := Z) (n := n)
          sum.toYonedaExtension) := by
  rw [← ofPositiveChain_eq_ofExtension p₁, ← ofPositiveChain_eq_ofExtension p₂,
    ← ofPositiveChain_eq_ofExtension sum]
  exact yonedaProduct_baer_sum_right_ofPositiveChainClass a h

end LeftProduct

end YonedaExt

/-!
## General Exact-Category Ext¹ Model, Additive Inverses, Bifunctoriality, and Long Exact Sequences
-/

namespace ShortExactExtension

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [QuillenExactCategory C]

section GeneralExact

local instance : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C

/-- Any section of the deflation of a one-fold extension produces a full splitting. -/
noncomputable def splittingOfSection {X Y : C} (e : ShortExactExtension X Y)
    (s : X ⟶ e.middle) (hs : s ≫ e.p = 𝟙 X) : e.shortComplex.Splitting := by
  let hlim := Classical.choice (QuillenExactCategory.isKernel_of_conflation e.conflation)
  have hmono : Mono e.i := QuillenExactCategory.mono_of_conflation e.conflation
  have hker : (𝟙 e.middle - e.p ≫ s) ≫ e.p = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self]
  let r : e.middle ⟶ Y := hlim.lift (KernelFork.ofι (𝟙 e.middle - e.p ≫ s) hker)
  have hr : r ≫ e.i = 𝟙 e.middle - e.p ≫ s :=
    hlim.fac (KernelFork.ofι (𝟙 e.middle - e.p ≫ s) hker) WalkingParallelPair.zero
  have hfr : e.i ≫ r = 𝟙 Y := by
    rw [← cancel_mono e.i, Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, e.zero, zero_comp, sub_zero, Category.id_comp]
  exact
    { r := r
      s := s
      f_r := hfr
      s_g := hs
      id := by
        change r ≫ e.i + e.p ≫ s = 𝟙 e.middle
        rw [hr, sub_add_cancel] }

/-- Any retraction of the inflation of a one-fold extension produces a full splitting. -/
noncomputable def splittingOfRetraction {X Y : C} (e : ShortExactExtension X Y)
    (r : e.middle ⟶ Y) (hr : e.i ≫ r = 𝟙 Y) : e.shortComplex.Splitting := by
  let hcolim := Classical.choice (QuillenExactCategory.isCokernel_of_conflation e.conflation)
  have hepi : Epi e.p := QuillenExactCategory.epi_of_conflation e.conflation
  have hcoker : e.i ≫ (𝟙 e.middle - r ≫ e.i) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
  let s : X ⟶ e.middle := hcolim.desc (CokernelCofork.ofπ (𝟙 e.middle - r ≫ e.i) hcoker)
  have hs : e.p ≫ s = 𝟙 e.middle - r ≫ e.i :=
    hcolim.fac (CokernelCofork.ofπ (𝟙 e.middle - r ≫ e.i) hcoker) WalkingParallelPair.one
  have hsg : s ≫ e.p = 𝟙 X := by
    rw [← cancel_epi e.p, ← Category.assoc, hs, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, e.zero, comp_zero, sub_zero, Category.comp_id]
  exact
    { r := r
      s := s
      f_r := hr
      s_g := hsg
      id := by
        change r ≫ e.i + e.p ≫ s = 𝟙 e.middle
        rw [hs, add_sub_cancel] }

/-- Short Five Lemma for one-fold extensions with fixed endpoints in any Quillen exact category:
any middle morphism commuting with `i` and `p` is an isomorphism. -/
noncomputable def isoOfHom {X Y : C} {e₁ e₂ : ShortExactExtension X Y}
    (f : e₁.middle ⟶ e₂.middle) (hi : e₁.i ≫ f = e₂.i) (hp : f ≫ e₂.p = e₁.p) :
    Iso e₁ e₂ := by
  haveI : HasPullback e₁.p e₂.p :=
    QuillenExactCategory.hasPullback_of_deflation e₂.conflation e₁.p
  let P := pullback e₁.p e₂.p
  let π₁ : P ⟶ e₁.middle := pullback.fst e₁.p e₂.p
  let π₂ : P ⟶ e₂.middle := pullback.snd e₁.p e₂.p
  let k₁ : Y ⟶ P := pullback.lift e₁.i 0 (by simp [e₁.zero])
  let k₂ : Y ⟶ P := pullback.lift 0 e₂.i (by simp [e₂.zero])
  let s : e₁.middle ⟶ P := pullback.lift (𝟙 e₁.middle) f (by simp [hp])
  have hk₁_π₁ : k₁ ≫ π₁ = e₁.i := pullback.lift_fst _ _ _
  have hk₁_π₂ : k₁ ≫ π₂ = 0 := pullback.lift_snd _ _ _
  have hk₂_π₁ : k₂ ≫ π₁ = 0 := pullback.lift_fst _ _ _
  have hk₂_π₂ : k₂ ≫ π₂ = e₂.i := pullback.lift_snd _ _ _
  have hs_π₁ : s ≫ π₁ = 𝟙 e₁.middle := pullback.lift_fst _ _ _
  have hs_π₂ : s ≫ π₂ = f := pullback.lift_snd _ _ _
  let hlim₁ := Classical.choice (QuillenExactCategory.isKernel_of_conflation e₁.conflation)
  let hlim₂ := Classical.choice (QuillenExactCategory.isKernel_of_conflation e₂.conflation)
  have hmono₁ : Mono e₁.i := QuillenExactCategory.mono_of_conflation e₁.conflation
  have hmono₂ : Mono e₂.i := QuillenExactCategory.mono_of_conflation e₂.conflation
  -- `k₂` is a kernel of `π₁`
  have hk₂_isKernel : IsLimit (KernelFork.ofι k₂ hk₂_π₁) := by
    refine KernelFork.IsLimit.ofι k₂ hk₂_π₁ (fun {T} t ht => ?_) ?_ ?_
    · have ht₂ : (t ≫ π₂) ≫ e₂.p = 0 := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht, zero_comp]
      exact hlim₂.lift (KernelFork.ofι (t ≫ π₂) ht₂)
    · intro T t ht
      have ht₂ : (t ≫ π₂) ≫ e₂.p = 0 := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht, zero_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hk₂_π₁, comp_zero, ht]
      · rw [Category.assoc, hk₂_π₂]
        exact hlim₂.fac (KernelFork.ofι (t ≫ π₂) ht₂) WalkingParallelPair.zero
    · intro T t ht m hm
      rw [← cancel_mono e₂.i]
      have ht₂ : (t ≫ π₂) ≫ e₂.p = 0 := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht, zero_comp]
      calc
        m ≫ e₂.i = m ≫ (k₂ ≫ π₂) := by rw [hk₂_π₂]
        _ = (m ≫ k₂) ≫ π₂ := by rw [Category.assoc]
        _ = t ≫ π₂ := by rw [hm]
        _ = hlim₂.lift (KernelFork.ofι (t ≫ π₂) ht₂) ≫ e₂.i :=
            (hlim₂.fac (KernelFork.ofι (t ≫ π₂) ht₂) WalkingParallelPair.zero).symm
  have hmonok₂ : Mono k₂ := mono_of_isLimit_fork hk₂_isKernel
  -- `k₁` is a kernel of `π₂`
  have hk₁_isKernel : IsLimit (KernelFork.ofι k₁ hk₁_π₂) := by
    refine KernelFork.IsLimit.ofι k₁ hk₁_π₂ (fun {T} t ht => ?_) ?_ ?_
    · have ht₁ : (t ≫ π₁) ≫ e₁.p = 0 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ht, zero_comp]
      exact hlim₁.lift (KernelFork.ofι (t ≫ π₁) ht₁)
    · intro T t ht
      have ht₁ : (t ≫ π₁) ≫ e₁.p = 0 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ht, zero_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hk₁_π₁]
        exact hlim₁.fac (KernelFork.ofι (t ≫ π₁) ht₁) WalkingParallelPair.zero
      · rw [Category.assoc, hk₁_π₂, comp_zero, ht]
    · intro T t ht m hm
      rw [← cancel_mono e₁.i]
      have ht₁ : (t ≫ π₁) ≫ e₁.p = 0 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ht, zero_comp]
      calc
        m ≫ e₁.i = m ≫ (k₁ ≫ π₁) := by rw [hk₁_π₁]
        _ = (m ≫ k₁) ≫ π₁ := by rw [Category.assoc]
        _ = t ≫ π₁ := by rw [hm]
        _ = hlim₁.lift (KernelFork.ofι (t ≫ π₁) ht₁) ≫ e₁.i :=
            (hlim₁.fac (KernelFork.ofι (t ≫ π₁) ht₁) WalkingParallelPair.zero).symm
  -- `π₂` is a deflation, hence a cokernel of its kernel `k₁`
  have hπ₂_defl : QuillenExactCategory.deflation π₂ :=
    QuillenExactCategory.isPullback_deflation (IsPullback.of_hasPullback e₁.p e₂.p).flip
      e₁.deflation_p
  have hπ₂_isCokernel_nonempty : Nonempty (IsColimit (CokernelCofork.ofπ π₂ hk₁_π₂)) := by
    rcases hπ₂_defl with ⟨W, g, hg_zero, hW_conf⟩
    obtain ⟨hW_ker⟩ := QuillenExactCategory.isKernel_of_conflation hW_conf
    obtain ⟨hW_coker⟩ := QuillenExactCategory.isCokernel_of_conflation hW_conf
    let isoWY : W ≅ Y := IsLimit.conePointUniqueUpToIso hW_ker hk₁_isKernel
    have hisoWY : isoWY.hom ≫ k₁ = g := by
      simpa [isoWY] using
        IsLimit.conePointUniqueUpToIso_hom_comp hW_ker hk₁_isKernel WalkingParallelPair.zero
    refine ⟨CokernelCofork.IsColimit.ofπ π₂ hk₁_π₂ (fun {T} t ht => ?_) ?_ ?_⟩
    · have hgt : g ≫ t = 0 := by rw [← hisoWY, Category.assoc, ht, comp_zero]
      exact hW_coker.desc (CokernelCofork.ofπ t hgt)
    · intro T t ht
      have hgt : g ≫ t = 0 := by rw [← hisoWY, Category.assoc, ht, comp_zero]
      exact hW_coker.fac (CokernelCofork.ofπ t hgt) WalkingParallelPair.one
    · intro T t ht m hm
      have hgt : g ≫ t = 0 := by rw [← hisoWY, Category.assoc, ht, comp_zero]
      have hepiW : Epi π₂ := QuillenExactCategory.epi_of_conflation hW_conf
      rw [← cancel_epi π₂, hm]
      exact (hW_coker.fac (CokernelCofork.ofπ t hgt) WalkingParallelPair.one).symm
  let hπ₂_isCokernel := Classical.choice hπ₂_isCokernel_nonempty
  -- Splitting retraction `r : P ⟶ Y` for `k₂`
  have h_id_sub : (𝟙 P - π₁ ≫ s) ≫ π₁ = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs_π₁, Category.comp_id, sub_self]
  let r : P ⟶ Y := hk₂_isKernel.lift (KernelFork.ofι (𝟙 P - π₁ ≫ s) h_id_sub)
  have hr_k₂ : r ≫ k₂ = 𝟙 P - π₁ ≫ s :=
    hk₂_isKernel.fac (KernelFork.ofι (𝟙 P - π₁ ≫ s) h_id_sub) WalkingParallelPair.zero
  have hk₂_r : k₂ ≫ r = 𝟙 Y := by
    rw [← cancel_mono k₂, Category.assoc, hr_k₂, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hk₂_π₁, zero_comp, sub_zero, Category.id_comp]
  have hs_r : s ≫ r = 0 := by
    rw [← cancel_mono k₂, Category.assoc, hr_k₂, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hs_π₁, Category.id_comp, sub_self, zero_comp]
  have htotal : r ≫ k₂ + π₁ ≫ s = 𝟙 P := by rw [hr_k₂, sub_add_cancel]
  have he₁s : e₁.i ≫ s = k₁ + k₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hs_π₁, Category.comp_id, Preadditive.add_comp, hk₁_π₁, hk₂_π₁, add_zero]
    · rw [Category.assoc, hs_π₂, hi, Preadditive.add_comp, hk₁_π₂, hk₂_π₂, zero_add]
  have hk₁_r : k₁ ≫ r = -𝟙 Y := by
    rw [← cancel_mono k₂, Category.assoc, hr_k₂, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hk₁_π₁, he₁s, Preadditive.neg_comp, Category.id_comp]
    abel
  -- `q := r ≫ e₁.i + π₁ : P ⟶ e₁.middle` is also a cokernel of `k₁`, with `q ≫ f = π₂`
  let q : P ⟶ e₁.middle := r ≫ e₁.i + π₁
  have hk₁_q : k₁ ≫ q = 0 := by
    dsimp [q]
    rw [Preadditive.comp_add, ← Category.assoc, hk₁_r, Preadditive.neg_comp, Category.id_comp,
      hk₁_π₁, neg_add_cancel]
  have hs_q : s ≫ q = 𝟙 e₁.middle := by
    dsimp [q]
    rw [Preadditive.comp_add, ← Category.assoc, hs_r, zero_comp, zero_add, hs_π₁]
  have hk₂_q : k₂ ≫ q = e₁.i := by
    dsimp [q]
    rw [Preadditive.comp_add, ← Category.assoc, hk₂_r, Category.id_comp, hk₂_π₁, add_zero]
  have hP_ext : ∀ {T : C} (α β : P ⟶ T), k₂ ≫ α = k₂ ≫ β → s ≫ α = s ≫ β → α = β := by
    intro T α β h1 h2
    calc
      α = (r ≫ k₂ + π₁ ≫ s) ≫ α := by rw [htotal, Category.id_comp]
      _ = r ≫ (k₂ ≫ α) + π₁ ≫ (s ≫ α) := by simp [Preadditive.add_comp, Category.assoc]
      _ = r ≫ (k₂ ≫ β) + π₁ ≫ (s ≫ β) := by rw [h1, h2]
      _ = (r ≫ k₂ + π₁ ≫ s) ≫ β := by simp [Preadditive.add_comp, Category.assoc]
      _ = β := by rw [htotal, Category.id_comp]
  have hq_f : q ≫ f = π₂ := by
    apply hP_ext
    · rw [← Category.assoc, hk₂_q, hi, hk₂_π₂]
    · rw [← Category.assoc, hs_q, Category.id_comp, hs_π₂]
  have hq_isCokernel : IsColimit (CokernelCofork.ofπ q hk₁_q) := by
    refine CokernelCofork.IsColimit.ofπ q hk₁_q (fun {T} t _ => s ≫ t) ?_ ?_
    · intro T t ht
      apply hP_ext
      · rw [← Category.assoc, hk₂_q, ← Category.assoc, he₁s, Preadditive.add_comp, ht, zero_add]
      · rw [← Category.assoc, hs_q, Category.id_comp]
    · intro T t _ m hm
      rw [← hm, ← Category.assoc, hs_q, Category.id_comp]
  let eIso : e₁.middle ≅ e₂.middle :=
    IsColimit.coconePointUniqueUpToIso hq_isCokernel hπ₂_isCokernel
  have heIso_hom : eIso.hom = f := by
    have h1 : q ≫ eIso.hom = π₂ := by
      simpa [eIso] using
        IsColimit.comp_coconePointUniqueUpToIso_hom hq_isCokernel hπ₂_isCokernel
          WalkingParallelPair.one
    have hepi_q : Epi q := epi_of_isColimit_cofork hq_isCokernel
    rw [← cancel_epi q, h1, hq_f]
  exact
    { middleIso := eIso
      i_hom := by rw [heIso_hom, hi]
      hom_p := by rw [heIso_hom, hp] }

/-- The canonical split one-fold extension `0 ⟶ Y ⟶ Y ⊞ X ⟶ X ⟶ 0`. -/
noncomputable def splitExt (X Y : C) : ShortExactExtension X Y :=
  { middle := Y ⊞ X
    i := biprod.inl
    p := biprod.snd
    zero := biprod.inl_snd
    conflation := QuillenExactCategory.conflation_biproduct Y X }

@[simp] lemma splitExt_i (X Y : C) : (splitExt X Y).i = biprod.inl := rfl
@[simp] lemma splitExt_p (X Y : C) : (splitExt X Y).p = biprod.snd := rfl

/-- The canonical splitting of `splitExt X Y`. -/
noncomputable def splitExt_splitting (X Y : C) : (splitExt X Y).shortComplex.Splitting := by
  exact
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }

/-- Every split one-fold extension is isomorphic to `splitExt X Y`. -/
noncomputable def isoSplitExtOfSplitting {X Y : C} (e : ShortExactExtension X Y)
    (s : e.shortComplex.Splitting) : Iso e (splitExt X Y) := by
  exact isoOfHom (biprod.lift s.r e.p)
    (by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst]
        change e.i ≫ s.r = biprod.inl ≫ biprod.fst
        rw [show e.i ≫ s.r = 𝟙 Y from s.f_r, biprod.inl_fst]
      · rw [Category.assoc, biprod.lift_snd]
        change e.i ≫ e.p = biprod.inl ≫ biprod.snd
        rw [e.zero, biprod.inl_snd])
    (by simp [splitExt])

/-- Canonical pullback of a one-fold extension along any morphism `a : X' ⟶ X` in any
Quillen exact category. -/
noncomputable def pullback {X X' Y : C} (e : ShortExactExtension X Y) (a : X' ⟶ X) :
    ShortExactExtension X' Y := by
  haveI : HasPullback a e.p := QuillenExactCategory.hasPullback_of_deflation e.conflation a
  let i' : Y ⟶ Limits.pullback a e.p := Limits.pullback.lift 0 e.i (by simp [e.zero])
  have hi'_p : i' ≫ Limits.pullback.fst a e.p = 0 := Limits.pullback.lift_fst _ _ _
  have hi'_snd : i' ≫ Limits.pullback.snd a e.p = e.i := Limits.pullback.lift_snd _ _ _
  have hconf : QuillenExactCategory.Conflation (ShortComplex.mk i' (Limits.pullback.fst a e.p) hi'_p) := by
    obtain ⟨hlim⟩ := QuillenExactCategory.isKernel_of_conflation e.conflation
    have hmono : Mono e.i := QuillenExactCategory.mono_of_conflation e.conflation
    have hi'_isKernel : IsLimit (KernelFork.ofι i' hi'_p) := by
      refine KernelFork.IsLimit.ofι i' hi'_p (fun {T} t ht => ?_) ?_ ?_
      · have ht₂ : (t ≫ Limits.pullback.snd a e.p) ≫ e.p = 0 := by
          rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, ht, zero_comp]
        exact hlim.lift (KernelFork.ofι (t ≫ Limits.pullback.snd a e.p) ht₂)
      · intro T t ht
        have ht₂ : (t ≫ Limits.pullback.snd a e.p) ≫ e.p = 0 := by
          rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, ht, zero_comp]
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, hi'_p, comp_zero, ht]
        · rw [Category.assoc, hi'_snd]
          exact hlim.fac (KernelFork.ofι (t ≫ Limits.pullback.snd a e.p) ht₂)
            WalkingParallelPair.zero
      · intro T t ht m hm
        have ht₂ : (t ≫ Limits.pullback.snd a e.p) ≫ e.p = 0 := by
          rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, ht, zero_comp]
        rw [← cancel_mono e.i]
        calc
          m ≫ e.i = m ≫ (i' ≫ Limits.pullback.snd a e.p) := by rw [hi'_snd]
          _ = (m ≫ i') ≫ Limits.pullback.snd a e.p := by rw [Category.assoc]
          _ = t ≫ Limits.pullback.snd a e.p := by rw [hm]
          _ = hlim.lift (KernelFork.ofι (t ≫ Limits.pullback.snd a e.p) ht₂) ≫ e.i :=
              (hlim.fac (KernelFork.ofι (t ≫ Limits.pullback.snd a e.p) ht₂)
                WalkingParallelPair.zero).symm
    rcases QuillenExactCategory.pullback_deflation e.conflation a with ⟨W, f, hf_zero, hW_conf⟩
    obtain ⟨hW_ker⟩ := QuillenExactCategory.isKernel_of_conflation hW_conf
    let isoWY : W ≅ Y := IsLimit.conePointUniqueUpToIso hW_ker hi'_isKernel
    have hisoWY : isoWY.hom ≫ i' = f := by
      simpa [isoWY] using
        IsLimit.conePointUniqueUpToIso_hom_comp hW_ker hi'_isKernel WalkingParallelPair.zero
    refine QuillenExactCategory.conflation_iso_transport ?_ hW_conf
    exact ShortComplex.isoMk isoWY (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
      (by simpa using hisoWY) (by simp)
  exact
    { middle := Limits.pullback a e.p
      i := i'
      p := Limits.pullback.fst a e.p
      zero := hi'_p
      conflation := hconf }

/-- Diagrammatic witness for the canonical pullback of a one-fold extension. -/
noncomputable def pullbackData {X X' Y : C} (e : ShortExactExtension X Y) (a : X' ⟶ X) :
    PullbackData e a (e.pullback a) := by
  haveI : HasPullback a e.p := QuillenExactCategory.hasPullback_of_deflation e.conflation a
  exact
    { middleMap := Limits.pullback.snd a e.p
      i_map := Limits.pullback.lift_snd _ _ _
      map_p := Limits.pullback.condition.symm
      isPullback := by
        simpa [ShortExactExtension.pullback] using (IsPullback.of_hasPullback a e.p).flip }

/-- Canonical pushout of a one-fold extension along any morphism `a : Y ⟶ Y'` in any
Quillen exact category. -/
noncomputable def pushout {X Y Y' : C} (e : ShortExactExtension X Y) (a : Y ⟶ Y') :
    ShortExactExtension X Y' := by
  haveI : HasPushout e.i a := QuillenExactCategory.hasPushout_of_inflation e.conflation a
  let p' : Limits.pushout e.i a ⟶ X := Limits.pushout.desc e.p 0 (by simp [e.zero])
  have hi'_p : Limits.pushout.inr e.i a ≫ p' = 0 := Limits.pushout.inr_desc _ _ _
  have hinl_p : Limits.pushout.inl e.i a ≫ p' = e.p := Limits.pushout.inl_desc _ _ _
  have hconf : QuillenExactCategory.Conflation (ShortComplex.mk (Limits.pushout.inr e.i a) p' hi'_p) := by
    obtain ⟨hcolim⟩ := QuillenExactCategory.isCokernel_of_conflation e.conflation
    have hepi : Epi e.p := QuillenExactCategory.epi_of_conflation e.conflation
    have hp'_isCokernel : IsColimit (CokernelCofork.ofπ p' hi'_p) := by
      refine CokernelCofork.IsColimit.ofπ p' hi'_p (fun {T} t ht => ?_) ?_ ?_
      · have ht₁ : e.i ≫ (Limits.pushout.inl e.i a ≫ t) = 0 := by
          rw [← Category.assoc, Limits.pushout.condition, Category.assoc, ht, comp_zero]
        exact hcolim.desc (CokernelCofork.ofπ (Limits.pushout.inl e.i a ≫ t) ht₁)
      · intro T t ht
        have ht₁ : e.i ≫ (Limits.pushout.inl e.i a ≫ t) = 0 := by
          rw [← Category.assoc, Limits.pushout.condition, Category.assoc, ht, comp_zero]
        apply Limits.pushout.hom_ext
        · rw [← Category.assoc, hinl_p]
          exact hcolim.fac (CokernelCofork.ofπ (Limits.pushout.inl e.i a ≫ t) ht₁)
            WalkingParallelPair.one
        · rw [← Category.assoc, hi'_p, zero_comp, ht]
      · intro T t ht m hm
        have ht₁ : e.i ≫ (Limits.pushout.inl e.i a ≫ t) = 0 := by
          rw [← Category.assoc, Limits.pushout.condition, Category.assoc, ht, comp_zero]
        rw [← cancel_epi e.p]
        calc
          e.p ≫ m = (Limits.pushout.inl e.i a ≫ p') ≫ m := by rw [hinl_p]
          _ = Limits.pushout.inl e.i a ≫ (p' ≫ m) := by rw [Category.assoc]
          _ = Limits.pushout.inl e.i a ≫ t := by rw [hm]
          _ = e.p ≫ hcolim.desc (CokernelCofork.ofπ (Limits.pushout.inl e.i a ≫ t) ht₁) :=
              (hcolim.fac (CokernelCofork.ofπ (Limits.pushout.inl e.i a ≫ t) ht₁)
                WalkingParallelPair.one).symm
    rcases QuillenExactCategory.pushout_inflation e.conflation a with ⟨Z, g, hg_zero, hZ_conf⟩
    obtain ⟨hZ_coker⟩ := QuillenExactCategory.isCokernel_of_conflation hZ_conf
    let isoZX : Z ≅ X := IsColimit.coconePointUniqueUpToIso hZ_coker hp'_isCokernel
    have hisoZX : g ≫ isoZX.hom = p' := by
      simpa [isoZX] using
        IsColimit.comp_coconePointUniqueUpToIso_hom hZ_coker hp'_isCokernel WalkingParallelPair.one
    refine QuillenExactCategory.conflation_iso_transport ?_ hZ_conf
    exact ShortComplex.isoMk (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _) isoZX
      (by simp) (by simpa using hisoZX.symm)
  exact
    { middle := Limits.pushout e.i a
      i := Limits.pushout.inr e.i a
      p := p'
      zero := hi'_p
      conflation := hconf }

/-- Diagrammatic witness for the canonical pushout of a one-fold extension. -/
noncomputable def pushoutData {X Y Y' : C} (e : ShortExactExtension X Y) (a : Y ⟶ Y') :
    PushoutData e a (e.pushout a) := by
  haveI : HasPushout e.i a := QuillenExactCategory.hasPushout_of_inflation e.conflation a
  exact
    { middleMap := Limits.pushout.inl e.i a
      i_map := Limits.pushout.condition.symm
      map_p := Limits.pushout.inl_desc _ _ _
      isPushout := by
        simpa [ShortExactExtension.pushout] using IsPushout.of_hasPushout e.i a }

/-- Direct sum (binary biproduct) of two one-fold extensions in any Quillen exact category. -/
noncomputable def biprod {X₁ Y₁ X₂ Y₂ : C}
    (e₁ : ShortExactExtension X₁ Y₁) (e₂ : ShortExactExtension X₂ Y₂) :
    ShortExactExtension (X₁ ⊞ X₂) (Y₁ ⊞ Y₂) := by
  have hzero : Limits.biprod.map e₁.i e₂.i ≫ Limits.biprod.map e₁.p e₂.p = 0 := by
    apply Limits.biprod.hom_ext'
    · rw [← Category.assoc, Limits.biprod.inl_map, Category.assoc, Limits.biprod.inl_map,
        ← Category.assoc, e₁.zero, zero_comp, comp_zero]
    · rw [← Category.assoc, Limits.biprod.inr_map, Category.assoc, Limits.biprod.inr_map,
        ← Category.assoc, e₂.zero, zero_comp, comp_zero]
  have hconf : QuillenExactCategory.Conflation
      (ShortComplex.mk (Limits.biprod.map e₁.i e₂.i) (Limits.biprod.map e₁.p e₂.p) hzero) := by
    have hpo₁ : IsPushout e₁.i (Limits.biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂)
        (Limits.biprod.inl : e₁.middle ⟶ e₁.middle ⊞ Y₂)
        (Limits.biprod.map e₁.i (𝟙 Y₂)) := by
      refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
        (Limits.biprod.inl_map e₁.i (𝟙 Y₂)).symm
        (fun s => Limits.biprod.desc s.inl (Limits.biprod.inr ≫ s.inr))
        (fun s => Limits.biprod.inl_desc _ _)
        (fun s => by
          apply Limits.biprod.hom_ext'
          · rw [← Category.assoc, Limits.biprod.inl_map, Category.assoc, Limits.biprod.inl_desc,
              s.condition]
          · rw [← Category.assoc, Limits.biprod.inr_map, Category.id_comp, Limits.biprod.inr_desc])
        (fun s m h1 h2 => by
          apply Limits.biprod.hom_ext'
          · rw [Limits.biprod.inl_desc]; exact h1
          · have h2' := congrArg (fun k => Limits.biprod.inr ≫ k) h2
            rw [← Category.assoc, Limits.biprod.inr_map, Category.id_comp] at h2'
            rw [Limits.biprod.inr_desc]; exact h2'))
    have hpo₂ : IsPushout e₂.i (Limits.biprod.inr : Y₂ ⟶ e₁.middle ⊞ Y₂)
        (Limits.biprod.inr : e₂.middle ⟶ e₁.middle ⊞ e₂.middle)
        (Limits.biprod.map (𝟙 e₁.middle) e₂.i) := by
      refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
        (Limits.biprod.inr_map (𝟙 e₁.middle) e₂.i).symm
        (fun s => Limits.biprod.desc (Limits.biprod.inl ≫ s.inr) s.inl)
        (fun s => Limits.biprod.inr_desc _ _)
        (fun s => by
          apply Limits.biprod.hom_ext'
          · rw [← Category.assoc, Limits.biprod.inl_map, Category.id_comp, Limits.biprod.inl_desc]
          · rw [← Category.assoc, Limits.biprod.inr_map, Category.assoc, Limits.biprod.inr_desc,
              s.condition])
        (fun s m h1 h2 => by
          apply Limits.biprod.hom_ext'
          · have h2' := congrArg (fun k => Limits.biprod.inl ≫ k) h2
            rw [← Category.assoc, Limits.biprod.inl_map, Category.id_comp] at h2'
            rw [Limits.biprod.inl_desc]; exact h2'
          · rw [Limits.biprod.inr_desc]; exact h1))
    have hinfl₁ : QuillenExactCategory.inflation (Limits.biprod.map e₁.i (𝟙 Y₂)) :=
      QuillenExactCategory.isPushout_inflation hpo₁ e₁.inflation_i
    have hinfl₂ : QuillenExactCategory.inflation (Limits.biprod.map (𝟙 e₁.middle) e₂.i) :=
      QuillenExactCategory.isPushout_inflation hpo₂ e₂.inflation_i
    have hinfl : QuillenExactCategory.inflation (Limits.biprod.map e₁.i e₂.i) := by
      have hcomp : Limits.biprod.map e₁.i (𝟙 Y₂) ≫ Limits.biprod.map (𝟙 e₁.middle) e₂.i =
          Limits.biprod.map e₁.i e₂.i := by
        apply Limits.biprod.hom_ext'
        · rw [← Category.assoc, Limits.biprod.inl_map, Category.assoc, Limits.biprod.inl_map,
            Category.id_comp]
          exact (Limits.biprod.inl_map e₁.i e₂.i).symm
        · rw [← Category.assoc, Limits.biprod.inr_map, Category.id_comp, Limits.biprod.inr_map]
          exact (Limits.biprod.inr_map e₁.i e₂.i).symm
      rw [← hcomp]
      exact QuillenExactCategory.inflation_comp hinfl₁ hinfl₂
    obtain ⟨hcolim₁⟩ := QuillenExactCategory.isCokernel_of_conflation e₁.conflation
    obtain ⟨hcolim₂⟩ := QuillenExactCategory.isCokernel_of_conflation e₂.conflation
    have hepi₁ : Epi e₁.p := QuillenExactCategory.epi_of_conflation e₁.conflation
    have hepi₂ : Epi e₂.p := QuillenExactCategory.epi_of_conflation e₂.conflation
    have hcoker : IsColimit (CokernelCofork.ofπ (Limits.biprod.map e₁.p e₂.p) hzero) := by
      refine CokernelCofork.IsColimit.ofπ (Limits.biprod.map e₁.p e₂.p) hzero
        (fun {T} t ht => ?_) ?_ ?_
      · have ht₁ : e₁.i ≫ (Limits.biprod.inl ≫ t) = 0 := by
          have := congrArg (fun k => Limits.biprod.inl ≫ k) ht
          rw [← Category.assoc, Limits.biprod.inl_map, Category.assoc, comp_zero] at this
          exact this
        have ht₂ : e₂.i ≫ (Limits.biprod.inr ≫ t) = 0 := by
          have := congrArg (fun k => Limits.biprod.inr ≫ k) ht
          rw [← Category.assoc, Limits.biprod.inr_map, Category.assoc, comp_zero] at this
          exact this
        exact Limits.biprod.desc
          (hcolim₁.desc (CokernelCofork.ofπ (Limits.biprod.inl ≫ t) ht₁))
          (hcolim₂.desc (CokernelCofork.ofπ (Limits.biprod.inr ≫ t) ht₂))
      · intro T t ht
        have ht₁ : e₁.i ≫ (Limits.biprod.inl ≫ t) = 0 := by
          have := congrArg (fun k => Limits.biprod.inl ≫ k) ht
          rw [← Category.assoc, Limits.biprod.inl_map, Category.assoc, comp_zero] at this
          exact this
        have ht₂ : e₂.i ≫ (Limits.biprod.inr ≫ t) = 0 := by
          have := congrArg (fun k => Limits.biprod.inr ≫ k) ht
          rw [← Category.assoc, Limits.biprod.inr_map, Category.assoc, comp_zero] at this
          exact this
        apply Limits.biprod.hom_ext'
        · simp only [← Category.assoc, Limits.biprod.inl_map, Category.assoc, Limits.biprod.inl_desc]
          simpa using hcolim₁.fac (CokernelCofork.ofπ (Limits.biprod.inl ≫ t) ht₁)
            WalkingParallelPair.one
        · simp only [← Category.assoc, Limits.biprod.inr_map, Category.assoc, Limits.biprod.inr_desc]
          simpa using hcolim₂.fac (CokernelCofork.ofπ (Limits.biprod.inr ≫ t) ht₂)
            WalkingParallelPair.one
      · intro T t ht m hm
        have ht₁ : e₁.i ≫ (Limits.biprod.inl ≫ t) = 0 := by
          have := congrArg (fun k => Limits.biprod.inl ≫ k) ht
          rw [← Category.assoc, Limits.biprod.inl_map, Category.assoc, comp_zero] at this
          exact this
        have ht₂ : e₂.i ≫ (Limits.biprod.inr ≫ t) = 0 := by
          have := congrArg (fun k => Limits.biprod.inr ≫ k) ht
          rw [← Category.assoc, Limits.biprod.inr_map, Category.assoc, comp_zero] at this
          exact this
        apply Limits.biprod.hom_ext'
        · rw [Limits.biprod.inl_desc, ← cancel_epi e₁.p]
          have hm₁ := congrArg (fun k => Limits.biprod.inl ≫ k) hm
          rw [← Category.assoc, Limits.biprod.inl_map, Category.assoc] at hm₁
          rw [hm₁]
          simpa using (hcolim₁.fac (CokernelCofork.ofπ (Limits.biprod.inl ≫ t) ht₁)
            WalkingParallelPair.one).symm
        · rw [Limits.biprod.inr_desc, ← cancel_epi e₂.p]
          have hm₂ := congrArg (fun k => Limits.biprod.inr ≫ k) hm
          rw [← Category.assoc, Limits.biprod.inr_map, Category.assoc] at hm₂
          rw [hm₂]
          simpa using (hcolim₂.fac (CokernelCofork.ofπ (Limits.biprod.inr ≫ t) ht₂)
            WalkingParallelPair.one).symm
    rcases hinfl with ⟨Z, g, hg_zero, hZ_conf⟩
    obtain ⟨hZ_coker⟩ := QuillenExactCategory.isCokernel_of_conflation hZ_conf
    let isoZX : Z ≅ X₁ ⊞ X₂ := IsColimit.coconePointUniqueUpToIso hZ_coker hcoker
    have hisoZX : g ≫ isoZX.hom = Limits.biprod.map e₁.p e₂.p := by
      simpa [isoZX] using
        IsColimit.comp_coconePointUniqueUpToIso_hom hZ_coker hcoker WalkingParallelPair.one
    refine QuillenExactCategory.conflation_iso_transport ?_ hZ_conf
    exact ShortComplex.isoMk (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _) isoZX
      (by simp) (by simpa using hisoZX.symm)
  exact
    { middle := e₁.middle ⊞ e₂.middle
      i := Limits.biprod.map e₁.i e₂.i
      p := Limits.biprod.map e₁.p e₂.p
      zero := hzero
      conflation := hconf }

@[simp] lemma biprod_i {X₁ Y₁ X₂ Y₂ : C}
    (e₁ : ShortExactExtension X₁ Y₁) (e₂ : ShortExactExtension X₂ Y₂) :
    (e₁.biprod e₂).i = Limits.biprod.map e₁.i e₂.i := rfl

@[simp] lemma biprod_p {X₁ Y₁ X₂ Y₂ : C}
    (e₁ : ShortExactExtension X₁ Y₁) (e₂ : ShortExactExtension X₂ Y₂) :
    (e₁.biprod e₂).p = Limits.biprod.map e₁.p e₂.p := rfl

/-- Canonical Baer sum of two one-fold extensions in any Quillen exact category. -/
noncomputable def baerSum {X Y : C} (e₁ e₂ : ShortExactExtension X Y) :
    ShortExactExtension X Y :=
  haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  ((e₁.biprod e₂).pullback (Limits.biprod.lift (𝟙 X) (𝟙 X))).pushout
    (Limits.biprod.desc (𝟙 Y) (𝟙 Y))

/-- Canonical `BaerSumData` witnessing `baerSum e₁ e₂`. -/
noncomputable def baerSumData {X Y : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    (e₁ e₂ : ShortExactExtension X Y) : BaerSumData e₁ e₂ (e₁.baerSum e₂) := by
  haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  let prod := e₁.biprod e₂
  let pb := prod.pullback (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let po := pb.pushout (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let dpb := prod.pullbackData (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let dpo := pb.pushoutData (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  exact
    { productExtension := prod
      productFst := Limits.biprod.fst
      productSnd := Limits.biprod.snd
      product_i_fst := by simp [prod, ShortExactExtension.biprod]
      product_i_snd := by simp [prod, ShortExactExtension.biprod]
      product_p_fst := by simp [prod, ShortExactExtension.biprod]
      product_p_snd := by simp [prod, ShortExactExtension.biprod]
      pullbackExtension := pb
      pullbackMap := dpb.middleMap
      pullback_i := dpb.i_map
      pullback_p := dpb.map_p
      pushoutExtension := po
      pushoutMap := dpo.middleMap
      pushout_i := dpo.i_map
      pushout_p := dpo.map_p
      sumIso := Iso.refl po }

/-- Any `BaerSumData` witness identifies `sum` up to isomorphism with `baerSum e₁ e₂`. -/
noncomputable def baerSumData_iso {X Y : C} [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y} (h : BaerSumData e₁ e₂ sum) :
    Iso sum (e₁.baerSum e₂) := by
  haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  let prod := e₁.biprod e₂
  let pb := prod.pullback (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let po := pb.pushout (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let dpb := prod.pullbackData (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let dpo := pb.pushoutData (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  -- 1. `h.productExtension ⟶ prod`
  let fProd : h.productExtension.middle ⟶ prod.middle :=
    Limits.biprod.lift h.productFst h.productSnd
  have hfProd_i : h.productExtension.i ≫ fProd = prod.i := by
    apply Limits.biprod.hom_ext
    · simp [fProd, prod, ShortExactExtension.biprod, h.product_i_fst]
    · simp [fProd, prod, ShortExactExtension.biprod, h.product_i_snd]
  have hfProd_p : fProd ≫ prod.p = h.productExtension.p := by
    apply Limits.biprod.hom_ext
    · simp [fProd, prod, ShortExactExtension.biprod, h.product_p_fst]
    · simp [fProd, prod, ShortExactExtension.biprod, h.product_p_snd]
  -- 2. `h.pullbackExtension ⟶ pb`
  have hpb_comm : (h.pullbackMap ≫ fProd) ≫ prod.p =
      h.pullbackExtension.p ≫ Limits.biprod.lift (𝟙 X) (𝟙 X) := by
    rw [Category.assoc, hfProd_p, h.pullback_p]
  let fPb : h.pullbackExtension.middle ⟶ pb.middle :=
    dpb.isPullback.lift (h.pullbackMap ≫ fProd) h.pullbackExtension.p hpb_comm
  have hfPb_i : h.pullbackExtension.i ≫ fPb = pb.i := by
    apply dpb.isPullback.hom_ext
    · rw [Category.assoc, dpb.isPullback.lift_fst, ← Category.assoc, h.pullback_i, hfProd_i,
        dpb.i_map]
    · rw [Category.assoc, dpb.isPullback.lift_snd, h.pullbackExtension.zero, pb.zero]
  have hfPb_p : fPb ≫ pb.p = h.pullbackExtension.p :=
    dpb.isPullback.lift_snd _ _ _
  have hPbIso : Iso h.pullbackExtension pb := isoOfHom fPb hfPb_i hfPb_p
  -- 3. `po ⟶ h.pushoutExtension`
  have hpo_comm : pb.i ≫ (hPbIso.middleIso.inv ≫ h.pushoutMap) =
      Limits.biprod.desc (𝟙 Y) (𝟙 Y) ≫ h.pushoutExtension.i := by
    have hi_inv : pb.i ≫ hPbIso.middleIso.inv = h.pullbackExtension.i := by
      rw [← hPbIso.i_hom, Category.assoc, hPbIso.middleIso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, hi_inv, ← h.pushout_i]
  let fPo : po.middle ⟶ h.pushoutExtension.middle :=
    dpo.isPushout.desc (hPbIso.middleIso.inv ≫ h.pushoutMap) h.pushoutExtension.i hpo_comm
  have hfPo_i : po.i ≫ fPo = h.pushoutExtension.i := dpo.isPushout.inr_desc _ _ _
  have hfPo_p : fPo ≫ h.pushoutExtension.p = po.p := by
    apply dpo.isPushout.hom_ext
    · rw [← Category.assoc, dpo.isPushout.inl_desc, Category.assoc, h.pushout_p, dpo.map_p]
      rw [← hPbIso.hom_p, ← Category.assoc, hPbIso.middleIso.inv_hom_id, Category.id_comp]
    · rw [← Category.assoc, dpo.isPushout.inr_desc, h.pushoutExtension.zero, po.zero]
  have hPoIso : Iso po h.pushoutExtension := isoOfHom fPo hfPo_i hfPo_p
  exact h.sumIso.symm.trans hPoIso.symm

/-- Negate the inflation of a one-fold extension (`-e.i`); this represents `-e` in `Ext¹`. -/
def negI {X Y : C} (e : ShortExactExtension X Y) : ShortExactExtension X Y where
  middle := e.middle
  i := -e.i
  p := e.p
  zero := by simp [e.zero]
  conflation := by
    refine QuillenExactCategory.conflation_iso_transport ?_ e.conflation
    exact ShortComplex.isoMk
      { hom := -𝟙 Y, inv := -𝟙 Y, hom_inv_id := by simp, inv_hom_id := by simp }
      (CategoryTheory.Iso.refl e.middle)
      (CategoryTheory.Iso.refl X)
      (by simp) (by simp)

/-- `negI e` is the pushout of `e` along `-𝟙 Y`. -/
def negI_pushoutData {X Y : C} (e : ShortExactExtension X Y) :
    PushoutData e (-𝟙 Y) e.negI where
  middleMap := 𝟙 e.middle
  i_map := by simp [negI]
  map_p := by simp [negI]
  isPushout := by
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (by simp [negI])
      (fun s => s.inl)
      (fun s => by simp)
      (fun s => by
        have := s.condition
        simpa [negI] using congrArg Neg.neg this)
      (fun s m h1 _ => by simpa using h1))

/-- Negate the deflation of a one-fold extension (`-e.p`); this represents pullback along `-𝟙 X`. -/
def negP {X Y : C} (e : ShortExactExtension X Y) : ShortExactExtension X Y where
  middle := e.middle
  i := e.i
  p := -e.p
  zero := by simp [e.zero]
  conflation := by
    refine QuillenExactCategory.conflation_iso_transport ?_ e.conflation
    exact ShortComplex.isoMk
      (CategoryTheory.Iso.refl Y)
      (CategoryTheory.Iso.refl e.middle)
      { hom := -𝟙 X, inv := -𝟙 X, hom_inv_id := by simp, inv_hom_id := by simp }
      (by simp) (by simp)

/-- `negP e` is the pullback of `e` along `-𝟙 X`. -/
def negP_pullbackData {X Y : C} (e : ShortExactExtension X Y) :
    PullbackData e (-𝟙 X) e.negP where
  middleMap := 𝟙 e.middle
  i_map := by simp [negP]
  map_p := by simp [negP]
  isPullback := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp [negP])
      (fun s => s.fst)
      (fun s => by simp)
      (fun s => by
        have := s.condition
        simpa [negP] using congrArg Neg.neg this)
      (fun s m h1 _ => by simpa using h1))

/-- Pushout along `-𝟙 Y` and pullback along `-𝟙 X` produce isomorphic extensions. -/
def negI_iso_negP {X Y : C} (e : ShortExactExtension X Y) : Iso e.negI e.negP where
  middleIso :=
    { hom := -𝟙 e.middle
      inv := -𝟙 e.middle
      hom_inv_id := by simp [negI]
      inv_hom_id := by simp [negP] }
  i_hom := by simp [negI, negP]
  hom_p := by simp [negI, negP]

/-- The Baer sum `e + e.negI` splits in any Quillen exact category, showing that pushout
along `-𝟙 Y` (and pullback along `-𝟙 X`) yields the additive inverse in `Ext¹`. -/
noncomputable def baerSum_negI_splits {X Y : C} (e : ShortExactExtension X Y) :
    (e.baerSum e.negI).shortComplex.Splitting := by
  haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  let prod := e.biprod e.negI
  let pb := prod.pullback (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let po := pb.pushout (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let dpb := prod.pullbackData (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let dpo := pb.pushoutData (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  have hdiag_comm : Limits.biprod.lift (𝟙 e.middle) (𝟙 e.middle) ≫ prod.p =
      e.p ≫ Limits.biprod.lift (𝟙 X) (𝟙 X) := by
    apply Limits.biprod.hom_ext
    · simp [prod, negI, biprod]
    · simp [prod, negI, biprod]
  let Δ : e.middle ⟶ pb.middle :=
    dpb.isPullback.lift (Limits.biprod.lift (𝟙 e.middle) (𝟙 e.middle)) e.p hdiag_comm
  have hΔ_p : Δ ≫ pb.p = e.p := dpb.isPullback.lift_snd _ _ _
  have hΔ_i : e.i ≫ Δ = (Limits.biprod.inl - Limits.biprod.inr) ≫ pb.i := by
    apply dpb.isPullback.hom_ext
    · rw [Category.assoc, dpb.isPullback.lift_fst, Category.assoc, dpb.i_map]
      apply Limits.biprod.hom_ext
      · rw [Category.assoc, Limits.biprod.lift_fst, Category.comp_id, Preadditive.sub_comp,
          Preadditive.sub_comp, Category.assoc, Category.assoc]
        simp [prod, negI]
      · rw [Category.assoc, Limits.biprod.lift_snd, Category.comp_id, Preadditive.sub_comp,
          Preadditive.sub_comp, Category.assoc, Category.assoc]
        simp [prod, negI]
    · rw [Category.assoc, hΔ_p, e.zero, Category.assoc, pb.zero, comp_zero]
  have hcomp_zero : e.i ≫ (Δ ≫ dpo.middleMap) = 0 := by
    rw [← Category.assoc, hΔ_i, Category.assoc, ← dpo.i_map, ← Category.assoc]
    have hdiff : (Limits.biprod.inl - Limits.biprod.inr : Y ⟶ Y ⊞ Y) ≫
        Limits.biprod.desc (𝟙 Y) (𝟙 Y) = 0 := by
      rw [Preadditive.sub_comp, Limits.biprod.inl_desc, Limits.biprod.inr_desc, sub_self]
    rw [hdiff, zero_comp]
  let hcolim := Classical.choice (QuillenExactCategory.isCokernel_of_conflation e.conflation)
  have hepi : Epi e.p := QuillenExactCategory.epi_of_conflation e.conflation
  let s : X ⟶ po.middle := hcolim.desc (CokernelCofork.ofπ (Δ ≫ dpo.middleMap) hcomp_zero)
  have hs_fac : e.p ≫ s = Δ ≫ dpo.middleMap :=
    hcolim.fac (CokernelCofork.ofπ (Δ ≫ dpo.middleMap) hcomp_zero) WalkingParallelPair.one
  have hs_p : s ≫ po.p = 𝟙 X := by
    rw [← cancel_epi e.p, ← Category.assoc, hs_fac, Category.assoc, dpo.map_p, hΔ_p, Category.comp_id]
  exact po.splittingOfSection s hs_p

/-- Canonical pushout preserves isomorphism of one-fold extensions. -/
noncomputable def pushout_iso {X Y Y' : C} {e₁ e₂ : ShortExactExtension X Y}
    (h : Iso e₁ e₂) (f : Y ⟶ Y') : Iso (e₁.pushout f) (e₂.pushout f) :=
  PushoutData.iso (e₁.pushoutData f) (e₂.pushoutData f) h

/-- Canonical pushout respects `IsoBetween` over an endpoint isomorphism. -/
noncomputable def pushout_isoBetween {X Y Y' Z : C} {β : Y ≅ Y'}
    {e₁ : ShortExactExtension X Y} {e₂ : ShortExactExtension X Y'}
    (h : IsoBetween (CategoryTheory.Iso.refl X) β e₁ e₂)
    {f : Y ⟶ Z} {f' : Y' ⟶ Z} (hf : β.hom ≫ f' = f) :
    Iso (e₁.pushout f) (e₂.pushout f') := by
  let d₁ := e₁.pushoutData f
  let d₂ := e₂.pushoutData f'
  have hcomm : e₁.i ≫ (h.middleIso.hom ≫ d₂.middleMap) = f ≫ (e₂.pushout f').i := by
    rw [← Category.assoc, h.i_hom, Category.assoc, ← d₂.i_map, ← Category.assoc, hf]
  let φ : (e₁.pushout f).middle ⟶ (e₂.pushout f').middle :=
    d₁.isPushout.desc (h.middleIso.hom ≫ d₂.middleMap) (e₂.pushout f').i hcomm
  refine isoOfHom φ (d₁.isPushout.inr_desc _ _ _) ?_
  apply d₁.isPushout.hom_ext
  · dsimp [φ]
    rw [← Category.assoc, d₁.isPushout.inl_desc, Category.assoc, d₂.map_p, h.hom_p,
      CategoryTheory.Iso.refl_hom, Category.comp_id, d₁.map_p]
  · dsimp [φ]
    rw [← Category.assoc, d₁.isPushout.inr_desc, (e₂.pushout f').zero, (e₁.pushout f).zero]

/-- Canonical pushout along `𝟙 Y` is isomorphic to the original extension. -/
noncomputable def pushout_id_iso {X Y : C} (e : ShortExactExtension X Y) :
    Iso (e.pushout (𝟙 Y)) e := by
  let d := e.pushoutData (𝟙 Y)
  let φ : (e.pushout (𝟙 Y)).middle ⟶ e.middle :=
    d.isPushout.desc (𝟙 e.middle) e.i (by simp)
  refine isoOfHom φ (d.isPushout.inr_desc _ _ _) ?_
  apply d.isPushout.hom_ext
  · dsimp [φ]
    rw [← Category.assoc, d.isPushout.inl_desc, Category.id_comp, d.map_p]
  · dsimp [φ]
    rw [← Category.assoc, d.isPushout.inr_desc, e.zero, (e.pushout (𝟙 Y)).zero]

/-- Iterated canonical pushout agrees with pushout along the composite morphism. -/
noncomputable def pushout_comp_iso {X Y Y' Y'' : C} (e : ShortExactExtension X Y)
    (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    Iso ((e.pushout f).pushout g) (e.pushout (f ≫ g)) := by
  let df := e.pushoutData f
  let dg := (e.pushout f).pushoutData g
  let dfg := e.pushoutData (f ≫ g)
  have h1 : e.i ≫ dfg.middleMap = f ≫ (g ≫ (e.pushout (f ≫ g)).i) := by
    rw [← Category.assoc, dfg.i_map]
  let ψ : (e.pushout f).middle ⟶ (e.pushout (f ≫ g)).middle :=
    df.isPushout.desc dfg.middleMap (g ≫ (e.pushout (f ≫ g)).i) h1
  have h2 : (e.pushout f).i ≫ ψ = g ≫ (e.pushout (f ≫ g)).i := df.isPushout.inr_desc _ _ _
  let φ : ((e.pushout f).pushout g).middle ⟶ (e.pushout (f ≫ g)).middle :=
    dg.isPushout.desc ψ (e.pushout (f ≫ g)).i h2
  refine isoOfHom φ (dg.isPushout.inr_desc _ _ _) ?_
  apply dg.isPushout.hom_ext
  · dsimp [φ]
    rw [← Category.assoc, dg.isPushout.inl_desc, dg.map_p]
    apply df.isPushout.hom_ext
    · dsimp [ψ]
      rw [← Category.assoc, df.isPushout.inl_desc, dfg.map_p, df.map_p]
    · dsimp [ψ]
      rw [← Category.assoc, df.isPushout.inr_desc, Category.assoc, (e.pushout (f ≫ g)).zero,
        comp_zero, (e.pushout f).zero]
  · dsimp [φ]
    rw [← Category.assoc, dg.isPushout.inr_desc, (e.pushout (f ≫ g)).zero,
      ((e.pushout f).pushout g).zero]

/-- Pushout of a split extension splits. -/
noncomputable def pushout_splitting {X Y Y' : C} (e : ShortExactExtension X Y)
    (s : e.shortComplex.Splitting) (f : Y ⟶ Y') :
    (e.pushout f).shortComplex.Splitting := by
  let d := e.pushoutData f
  have hcomm : e.i ≫ (s.r ≫ f) = f ≫ 𝟙 Y' := by
    rw [← Category.assoc, show e.i ≫ s.r = 𝟙 Y from s.f_r, Category.id_comp, Category.comp_id]
  let r : (e.pushout f).middle ⟶ Y' := d.isPushout.desc (s.r ≫ f) (𝟙 Y') hcomm
  exact (e.pushout f).splittingOfRetraction r (d.isPushout.inr_desc _ _ _)

/-- Canonical pullback preserves isomorphism of one-fold extensions. -/
noncomputable def pullback_iso {X X' Y : C} {e₁ e₂ : ShortExactExtension X Y}
    (h : Iso e₁ e₂) (f : X' ⟶ X) : Iso (e₁.pullback f) (e₂.pullback f) :=
  PullbackData.iso (e₁.pullbackData f) (e₂.pullbackData f) h

/-- Canonical pullback along `𝟙 X` is isomorphic to the original extension. -/
noncomputable def pullback_id_iso {X Y : C} (e : ShortExactExtension X Y) :
    Iso (e.pullback (𝟙 X)) e := by
  let d := e.pullbackData (𝟙 X)
  exact isoOfHom d.middleMap d.i_map (by simpa using d.map_p)

/-- Iterated canonical pullback agrees with pullback along the composite morphism. -/
noncomputable def pullback_comp_iso {X X' X'' Y : C} (e : ShortExactExtension X Y)
    (f : X' ⟶ X) (g : X'' ⟶ X') :
    Iso ((e.pullback f).pullback g) (e.pullback (g ≫ f)) := by
  let df := e.pullbackData f
  let dg := (e.pullback f).pullbackData g
  let dgf := e.pullbackData (g ≫ f)
  have hcomm : (dg.middleMap ≫ df.middleMap) ≫ e.p =
      ((e.pullback f).pullback g).p ≫ (g ≫ f) := by
    rw [Category.assoc, df.map_p, ← Category.assoc, dg.map_p, Category.assoc]
  let φ : ((e.pullback f).pullback g).middle ⟶ (e.pullback (g ≫ f)).middle :=
    dgf.isPullback.lift (dg.middleMap ≫ df.middleMap) ((e.pullback f).pullback g).p hcomm
  refine isoOfHom φ ?_ (dgf.isPullback.lift_snd _ _ _)
  apply dgf.isPullback.hom_ext
  · dsimp [φ]
    rw [Category.assoc, dgf.isPullback.lift_fst, ← Category.assoc, dg.i_map, df.i_map, dgf.i_map]
  · dsimp [φ]
    rw [Category.assoc, dgf.isPullback.lift_snd, ((e.pullback f).pullback g).zero,
      (e.pullback (g ≫ f)).zero]

/-- Pullback of a split extension splits. -/
noncomputable def pullback_splitting {X X' Y : C} (e : ShortExactExtension X Y)
    (s : e.shortComplex.Splitting) (f : X' ⟶ X) :
    (e.pullback f).shortComplex.Splitting := by
  let d := e.pullbackData f
  have hcomm : (f ≫ s.s) ≫ e.p = 𝟙 X' ≫ f := by
    rw [Category.assoc, show s.s ≫ e.p = 𝟙 X from s.s_g, Category.comp_id, Category.id_comp]
  let sec : X' ⟶ (e.pullback f).middle := d.isPullback.lift (f ≫ s.s) (𝟙 X') hcomm
  exact (e.pullback f).splittingOfSection sec (d.isPullback.lift_snd _ _ _)

/-- Pullback and pushout of a one-fold extension commute up to canonical isomorphism. -/
noncomputable def pullback_pushout_comm_iso {X X' Y Y' : C}
    (e : ShortExactExtension X Y) (f : X' ⟶ X) (g : Y ⟶ Y') :
    Iso ((e.pullback f).pushout g) ((e.pushout g).pullback f) := by
  let df := e.pullbackData f
  let dpg := (e.pullback f).pushoutData g
  let dg := e.pushoutData g
  let dgf := (e.pushout g).pullbackData f
  have hpb : (df.middleMap ≫ dg.middleMap) ≫ (e.pushout g).p = (e.pullback f).p ≫ f := by
    rw [Category.assoc, dg.map_p, df.map_p]
  let ψ : (e.pullback f).middle ⟶ ((e.pushout g).pullback f).middle :=
    dgf.isPullback.lift (df.middleMap ≫ dg.middleMap) (e.pullback f).p hpb
  have hpo : (e.pullback f).i ≫ ψ = g ≫ ((e.pushout g).pullback f).i := by
    apply dgf.isPullback.hom_ext
    · rw [Category.assoc, dgf.isPullback.lift_fst, ← Category.assoc, df.i_map, ← dg.i_map,
        Category.assoc, dgf.i_map]
    · rw [Category.assoc, dgf.isPullback.lift_snd, (e.pullback f).zero, Category.assoc,
        ((e.pushout g).pullback f).zero, comp_zero]
  let φ : ((e.pullback f).pushout g).middle ⟶ ((e.pushout g).pullback f).middle :=
    dpg.isPushout.desc ψ ((e.pushout g).pullback f).i hpo
  refine isoOfHom φ (dpg.isPushout.inr_desc _ _ _) ?_
  apply dpg.isPushout.hom_ext
  · dsimp [φ]
    rw [← Category.assoc, dpg.isPushout.inl_desc]
    dsimp [ψ]
    rw [dgf.isPullback.lift_snd, dpg.map_p]
  · dsimp [φ]
    rw [← Category.assoc, dpg.isPushout.inr_desc, ((e.pushout g).pullback f).zero,
      ((e.pullback f).pushout g).zero]

/-- Canonical Baer sum preserves isomorphism in both arguments. -/
noncomputable def baerSum_iso {X Y : C} {e₁ e₁' e₂ e₂' : ShortExactExtension X Y}
    (h₁ : Iso e₁ e₁') (h₂ : Iso e₂ e₂') : Iso (e₁.baerSum e₂) (e₁'.baerSum e₂') := by
  have hprod : Iso (e₁.biprod e₂) (e₁'.biprod e₂') := by
    refine isoOfHom (Limits.biprod.map h₁.middleIso.hom h₂.middleIso.hom) ?_ ?_
    · apply Limits.biprod.hom_ext'
      · rw [biprod_i, biprod_i, ← Category.assoc, Limits.biprod.inl_map, Category.assoc,
          Limits.biprod.inl_map, ← Category.assoc, h₁.i_hom, Limits.biprod.inl_map]
      · rw [biprod_i, biprod_i, ← Category.assoc, Limits.biprod.inr_map, Category.assoc,
          Limits.biprod.inr_map, ← Category.assoc, h₂.i_hom, Limits.biprod.inr_map]
    · apply Limits.biprod.hom_ext'
      · rw [biprod_p, biprod_p, ← Category.assoc, Limits.biprod.inl_map, Category.assoc,
          Limits.biprod.inl_map, ← Category.assoc, h₁.hom_p, Limits.biprod.inl_map]
      · rw [biprod_p, biprod_p, ← Category.assoc, Limits.biprod.inr_map, Category.assoc,
          Limits.biprod.inr_map, ← Category.assoc, h₂.hom_p, Limits.biprod.inr_map]
  exact pushout_iso (pullback_iso hprod _) _

/-- `splitExt X Y` is a right identity for Baer sum. -/
noncomputable def baerSum_zero_right_iso {X Y : C} (e : ShortExactExtension X Y) :
    Iso (e.baerSum (splitExt X Y)) e := by
  let prod := e.biprod (splitExt X Y)
  let pb := prod.pullback (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let po := pb.pushout (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let dpb := prod.pullbackData (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let dpo := pb.pushoutData (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  have hcomm : Limits.biprod.lift (𝟙 e.middle) (e.p ≫ Limits.biprod.inr) ≫ prod.p =
      e.p ≫ Limits.biprod.lift (𝟙 X) (𝟙 X) := by
    apply Limits.biprod.hom_ext
    · simp [prod, splitExt, biprod]
    · simp [prod, splitExt, biprod]
  let ψ : e.middle ⟶ pb.middle :=
    dpb.isPullback.lift (Limits.biprod.lift (𝟙 e.middle) (e.p ≫ Limits.biprod.inr)) e.p hcomm
  have hψ_i : e.i ≫ ψ = Limits.biprod.inl ≫ pb.i := by
    apply dpb.isPullback.hom_ext
    · dsimp [ψ]
      rw [Category.assoc, dpb.isPullback.lift_fst, Category.assoc, dpb.i_map]
      apply Limits.biprod.hom_ext
      · simp [prod, Category.assoc]
      · simp [prod, Category.assoc, ← Category.assoc e.i e.p, e.zero]
    · dsimp [ψ]
      rw [Category.assoc, dpb.isPullback.lift_snd, e.zero, Category.assoc, pb.zero, comp_zero]
  have hφ_i : e.i ≫ (ψ ≫ dpo.middleMap) = po.i := by
    rw [← Category.assoc, hψ_i, Category.assoc, ← dpo.i_map, ← Category.assoc,
      Limits.biprod.inl_desc, Category.id_comp]
  have hφ_p : (ψ ≫ dpo.middleMap) ≫ po.p = e.p := by
    rw [Category.assoc, dpo.map_p]
    exact dpb.isPullback.lift_snd _ _ _
  exact (isoOfHom (ψ ≫ dpo.middleMap) hφ_i hφ_p).symm

/-- Baer sum is commutative up to canonical isomorphism. -/
noncomputable def baerSum_comm_iso {X Y : C} (e₁ e₂ : ShortExactExtension X Y) :
    Iso (e₁.baerSum e₂) (e₂.baerSum e₁) := by
  let prod₁ := e₁.biprod e₂
  let prod₂ := e₂.biprod e₁
  let pb₁ := prod₁.pullback (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let pb₂ := prod₂.pullback (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let po₁ := pb₁.pushout (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let po₂ := pb₂.pushout (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let dpb₁ := prod₁.pullbackData (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let dpb₂ := prod₂.pullbackData (Limits.biprod.lift (𝟙 X) (𝟙 X))
  let dpo₁ := pb₁.pushoutData (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let dpo₂ := pb₂.pushoutData (Limits.biprod.desc (𝟙 Y) (𝟙 Y))
  let swapM : prod₁.middle ⟶ prod₂.middle :=
    Limits.biprod.lift Limits.biprod.snd Limits.biprod.fst
  have hpb_comm : (dpb₁.middleMap ≫ swapM) ≫ prod₂.p =
      pb₁.p ≫ Limits.biprod.lift (𝟙 X) (𝟙 X) := by
    apply Limits.biprod.hom_ext
    · rw [Category.assoc, Category.assoc]
      have h1 : swapM ≫ prod₂.p ≫ Limits.biprod.fst = prod₁.p ≫ Limits.biprod.snd := by
        simp [swapM, prod₁, prod₂]
      rw [h1, ← Category.assoc, dpb₁.map_p]
      simp [pb₁]
    · rw [Category.assoc, Category.assoc]
      have h2 : swapM ≫ prod₂.p ≫ Limits.biprod.snd = prod₁.p ≫ Limits.biprod.fst := by
        simp [swapM, prod₁, prod₂]
      rw [h2, ← Category.assoc, dpb₁.map_p]
      simp [pb₁]
  let ψ : pb₁.middle ⟶ pb₂.middle :=
    dpb₂.isPullback.lift (dpb₁.middleMap ≫ swapM) pb₁.p hpb_comm
  let swapY : Y ⊞ Y ⟶ Y ⊞ Y := Limits.biprod.lift Limits.biprod.snd Limits.biprod.fst
  have hψ_i : pb₁.i ≫ ψ = swapY ≫ pb₂.i := by
    apply dpb₂.isPullback.hom_ext
    · dsimp [ψ]
      rw [Category.assoc, dpb₂.isPullback.lift_fst, ← Category.assoc, dpb₁.i_map, Category.assoc,
        dpb₂.i_map]
      apply Limits.biprod.hom_ext <;> simp [swapM, swapY, prod₁, prod₂]
    · dsimp [ψ]
      rw [Category.assoc, dpb₂.isPullback.lift_snd, pb₁.zero, Category.assoc, pb₂.zero, comp_zero]
  have hswapY : swapY ≫ Limits.biprod.desc (𝟙 Y) (𝟙 Y) = Limits.biprod.desc (𝟙 Y) (𝟙 Y) := by
    apply Limits.biprod.hom_ext' <;> simp [swapY]
  have hpo_comm : pb₁.i ≫ (ψ ≫ dpo₂.middleMap) = Limits.biprod.desc (𝟙 Y) (𝟙 Y) ≫ po₂.i := by
    rw [← Category.assoc, hψ_i, Category.assoc, ← dpo₂.i_map, ← Category.assoc, hswapY]
  let φ : po₁.middle ⟶ po₂.middle := dpo₁.isPushout.desc (ψ ≫ dpo₂.middleMap) po₂.i hpo_comm
  refine isoOfHom φ (dpo₁.isPushout.inr_desc _ _ _) ?_
  apply dpo₁.isPushout.hom_ext
  · change dpo₁.middleMap ≫ (φ ≫ po₂.p) = dpo₁.middleMap ≫ po₁.p
    dsimp [φ]
    rw [← Category.assoc, dpo₁.isPushout.inl_desc, Category.assoc, dpo₂.map_p]
    have hψp : ψ ≫ pb₂.p = pb₁.p := dpb₂.isPullback.lift_snd _ _ _
    rw [hψp, dpo₁.map_p]
  · change po₁.i ≫ (φ ≫ po₂.p) = po₁.i ≫ po₁.p
    dsimp [φ]
    rw [← Category.assoc, dpo₁.isPushout.inr_desc, po₂.zero, po₁.zero]

/-- Baer sum is associative up to canonical isomorphism. -/
noncomputable def baerSum_assoc_iso {X Y : C} (e₁ e₂ e₃ : ShortExactExtension X Y) :
    Iso ((e₁.baerSum e₂).baerSum e₃) (e₁.baerSum (e₂.baerSum e₃)) := by
  -- Bridge both parenthesizations to the 3-fold Baer sum of `(e₁ ⊞ e₂) ⊞ e₃`.
  let Δ₂ : X ⟶ X ⊞ X := Limits.biprod.lift (𝟙 X) (𝟙 X)
  let codiag₂ : Y ⊞ Y ⟶ Y := Limits.biprod.desc (𝟙 Y) (𝟙 Y)
  let Δ₃ : X ⟶ (X ⊞ X) ⊞ X := Limits.biprod.lift Δ₂ (𝟙 X)
  let codiag₃ : (Y ⊞ Y) ⊞ Y ⟶ Y := Limits.biprod.desc codiag₂ (𝟙 Y)
  let prod3 := (e₁.biprod e₂).biprod e₃
  let pb3 := prod3.pullback Δ₃
  let po3 := pb3.pushout codiag₃
  let dpb3 := prod3.pullbackData Δ₃
  let dpo3 := pb3.pushoutData codiag₃
  -- Left parenthesization: `po3 ⟶ (e₁.baerSum e₂).baerSum e₃`
  have hLeft : Iso po3 ((e₁.baerSum e₂).baerSum e₃) := by
    let prod12 := e₁.biprod e₂
    let pb12 := prod12.pullback Δ₂
    let po12 := pb12.pushout codiag₂
    let dpb12 := prod12.pullbackData Δ₂
    let dpo12 := pb12.pushoutData codiag₂
    let prodL := po12.biprod e₃
    let pbL := prodL.pullback Δ₂
    let poL := pbL.pushout codiag₂
    let dpbL := prodL.pullbackData Δ₂
    let dpoL := pbL.pushoutData codiag₂
    have h12_comm : (dpb3.middleMap ≫ Limits.biprod.fst) ≫ prod12.p = pb3.p ≫ Δ₂ := by
      rw [Category.assoc]
      have h1 : Limits.biprod.fst ≫ prod12.p = prod3.p ≫ Limits.biprod.fst := by
        simp [prod3, prod12]
      rw [h1, ← Category.assoc, dpb3.map_p, Category.assoc, Limits.biprod.lift_fst]
    let q12 : pb3.middle ⟶ pb12.middle :=
      dpb12.isPullback.lift (dpb3.middleMap ≫ Limits.biprod.fst) pb3.p h12_comm
    have hL_comm : Limits.biprod.lift (q12 ≫ dpo12.middleMap)
        (dpb3.middleMap ≫ Limits.biprod.snd) ≫ prodL.p = pb3.p ≫ Δ₂ := by
      apply Limits.biprod.hom_ext
      · have h1 : Limits.biprod.lift (q12 ≫ dpo12.middleMap) (dpb3.middleMap ≫ Limits.biprod.snd) ≫
            prodL.p ≫ Limits.biprod.fst = q12 ≫ dpo12.middleMap ≫ po12.p := by
          simp [prodL, biprod, ← Category.assoc]
        have hq12p : q12 ≫ pb12.p = pb3.p := dpb12.isPullback.lift_snd _ _ _
        rw [Category.assoc, h1, dpo12.map_p, hq12p]
        simp [Δ₂]
      · have h2 : Limits.biprod.lift (q12 ≫ dpo12.middleMap) (dpb3.middleMap ≫ Limits.biprod.snd) ≫
            prodL.p ≫ Limits.biprod.snd = dpb3.middleMap ≫ prod3.p ≫ Limits.biprod.snd := by
          dsimp [prodL, prod3, biprod]
          rw [Limits.biprod.map_snd, ← Category.assoc, Limits.biprod.lift_snd,
            Limits.biprod.map_snd, Category.assoc]
        rw [Category.assoc, h2, ← Category.assoc, dpb3.map_p, Category.assoc]
        simp [Δ₂, Δ₃, pb3]
    let qL : pb3.middle ⟶ pbL.middle :=
      dpbL.isPullback.lift
        (Limits.biprod.lift (q12 ≫ dpo12.middleMap) (dpb3.middleMap ≫ Limits.biprod.snd))
        pb3.p hL_comm
    have hq12_i : pb3.i ≫ q12 = Limits.biprod.fst ≫ pb12.i := by
      apply dpb12.isPullback.hom_ext
      · dsimp [q12]
        rw [Category.assoc, dpb12.isPullback.lift_fst, ← Category.assoc, dpb3.i_map,
          Category.assoc, dpb12.i_map]
        simp [prod3, prod12]
      · dsimp [q12]
        rw [Category.assoc, dpb12.isPullback.lift_snd, pb3.zero, Category.assoc, pb12.zero,
          comp_zero]
    have hqL_i : pb3.i ≫ qL = Limits.biprod.map codiag₂ (𝟙 Y) ≫ pbL.i := by
      apply dpbL.isPullback.hom_ext
      · dsimp [qL]
        rw [Category.assoc, dpbL.isPullback.lift_fst, Category.assoc, dpbL.i_map]
        apply Limits.biprod.hom_ext
        · rw [Category.assoc, Limits.biprod.lift_fst, ← Category.assoc, hq12_i, Category.assoc,
            ← dpo12.i_map]
          simp [prodL, po12, Category.assoc]
        · rw [Category.assoc, Limits.biprod.lift_snd, ← Category.assoc, dpb3.i_map]
          simp [prodL, prod3, Category.assoc]
      · dsimp [qL]
        rw [Category.assoc, dpbL.isPullback.lift_snd, pb3.zero, Category.assoc, pbL.zero, comp_zero]
    have hcodiagL : Limits.biprod.map codiag₂ (𝟙 Y) ≫ codiag₂ = codiag₃ := by
      apply Limits.biprod.hom_ext' <;> simp [codiag₂, codiag₃]
    have hpoL_comm : pb3.i ≫ (qL ≫ dpoL.middleMap) = codiag₃ ≫ poL.i := by
      rw [← Category.assoc, hqL_i, Category.assoc, ← dpoL.i_map, ← Category.assoc, hcodiagL]
    let φL : po3.middle ⟶ poL.middle := dpo3.isPushout.desc (qL ≫ dpoL.middleMap) poL.i hpoL_comm
    refine isoOfHom φL (dpo3.isPushout.inr_desc _ _ _) ?_
    apply dpo3.isPushout.hom_ext
    · change dpo3.middleMap ≫ (φL ≫ poL.p) = dpo3.middleMap ≫ po3.p
      dsimp [φL]
      rw [← Category.assoc, dpo3.isPushout.inl_desc, Category.assoc, dpoL.map_p]
      have hqLp : qL ≫ pbL.p = pb3.p := dpbL.isPullback.lift_snd _ _ _
      rw [hqLp, dpo3.map_p]
    · change po3.i ≫ (φL ≫ poL.p) = po3.i ≫ po3.p
      dsimp [φL]
      rw [← Category.assoc, dpo3.isPushout.inr_desc, poL.zero, po3.zero]
  -- Right parenthesization: `po3 ⟶ e₁.baerSum (e₂.baerSum e₃)`
  have hRight : Iso po3 (e₁.baerSum (e₂.baerSum e₃)) := by
    let prod23 := e₂.biprod e₃
    let pb23 := prod23.pullback Δ₂
    let po23 := pb23.pushout codiag₂
    let dpb23 := prod23.pullbackData Δ₂
    let dpo23 := pb23.pushoutData codiag₂
    let prodR := e₁.biprod po23
    let pbR := prodR.pullback Δ₂
    let poR := pbR.pushout codiag₂
    let dpbR := prodR.pullbackData Δ₂
    let dpoR := pbR.pushoutData codiag₂
    let m23 : pb3.middle ⟶ prod23.middle :=
      Limits.biprod.lift (dpb3.middleMap ≫ Limits.biprod.fst ≫ Limits.biprod.snd)
        (dpb3.middleMap ≫ Limits.biprod.snd)
    have h23_comm : m23 ≫ prod23.p = pb3.p ≫ Δ₂ := by
      apply Limits.biprod.hom_ext
      · have h1 : m23 ≫ prod23.p ≫ Limits.biprod.fst =
            dpb3.middleMap ≫ (prod3.p ≫ Limits.biprod.fst ≫ Limits.biprod.snd) := by
          simp [m23, prod23, prod3, biprod, Category.assoc]
        rw [Category.assoc, h1, ← Category.assoc, dpb3.map_p, Category.assoc]
        simp [Δ₃, Δ₂, pb3]
      · have h2 : m23 ≫ prod23.p ≫ Limits.biprod.snd =
            dpb3.middleMap ≫ (prod3.p ≫ Limits.biprod.snd) := by
          simp [m23, prod23, prod3, biprod, Category.assoc]
        rw [Category.assoc, h2, ← Category.assoc, dpb3.map_p, Category.assoc]
        simp [Δ₃, Δ₂, pb3]
    let q23 : pb3.middle ⟶ pb23.middle := dpb23.isPullback.lift m23 pb3.p h23_comm
    have hR_comm : Limits.biprod.lift (dpb3.middleMap ≫ Limits.biprod.fst ≫ Limits.biprod.fst)
        (q23 ≫ dpo23.middleMap) ≫ prodR.p = pb3.p ≫ Δ₂ := by
      apply Limits.biprod.hom_ext
      · have h1 : Limits.biprod.lift (dpb3.middleMap ≫ Limits.biprod.fst ≫ Limits.biprod.fst)
            (q23 ≫ dpo23.middleMap) ≫ prodR.p ≫ Limits.biprod.fst =
            dpb3.middleMap ≫ (prod3.p ≫ Limits.biprod.fst ≫ Limits.biprod.fst) := by
          have hpR : prodR.p ≫ Limits.biprod.fst = Limits.biprod.fst ≫ e₁.p := by
            simp [prodR, biprod]
          have hp3 : prod3.p ≫ Limits.biprod.fst ≫ Limits.biprod.fst =
              (Limits.biprod.fst ≫ Limits.biprod.fst) ≫ e₁.p := by
            simp [prod3, biprod]
          rw [hpR, hp3, ← Category.assoc, Limits.biprod.lift_fst, Category.assoc, Category.assoc,
            Category.assoc]
          rfl
        rw [Category.assoc, h1, ← Category.assoc, dpb3.map_p, Category.assoc]
        simp [Δ₃, Δ₂, pb3]
      · have h2 : Limits.biprod.lift (dpb3.middleMap ≫ Limits.biprod.fst ≫ Limits.biprod.fst)
            (q23 ≫ dpo23.middleMap) ≫ prodR.p ≫ Limits.biprod.snd =
            q23 ≫ dpo23.middleMap ≫ po23.p := by
          simp [prodR, biprod, ← Category.assoc]
        have hq23p : q23 ≫ pb23.p = pb3.p := dpb23.isPullback.lift_snd _ _ _
        rw [Category.assoc, h2, dpo23.map_p, hq23p]
        simp [Δ₂]
    let qR : pb3.middle ⟶ pbR.middle :=
      dpbR.isPullback.lift
        (Limits.biprod.lift (dpb3.middleMap ≫ Limits.biprod.fst ≫ Limits.biprod.fst)
          (q23 ≫ dpo23.middleMap))
        pb3.p hR_comm
    let y23 : (Y ⊞ Y) ⊞ Y ⟶ Y ⊞ Y :=
      Limits.biprod.lift (Limits.biprod.fst ≫ Limits.biprod.snd) Limits.biprod.snd
    have hq23_i : pb3.i ≫ q23 = y23 ≫ pb23.i := by
      apply dpb23.isPullback.hom_ext
      · dsimp [q23]
        rw [Category.assoc, dpb23.isPullback.lift_fst, Category.assoc, dpb23.i_map]
        apply Limits.biprod.hom_ext
        · rw [Category.assoc, Limits.biprod.lift_fst, ← Category.assoc, dpb3.i_map]
          simp [y23, prod23, prod3]
        · rw [Category.assoc, Limits.biprod.lift_snd, ← Category.assoc, dpb3.i_map]
          simp [y23, prod23, prod3]
      · dsimp [q23]
        rw [Category.assoc, dpb23.isPullback.lift_snd, pb3.zero, Category.assoc, pb23.zero,
          comp_zero]
    let yR : (Y ⊞ Y) ⊞ Y ⟶ Y ⊞ Y :=
      Limits.biprod.lift (Limits.biprod.fst ≫ Limits.biprod.fst) (y23 ≫ codiag₂)
    have hqR_i : pb3.i ≫ qR = yR ≫ pbR.i := by
      apply dpbR.isPullback.hom_ext
      · dsimp [qR]
        rw [Category.assoc, dpbR.isPullback.lift_fst, Category.assoc, dpbR.i_map]
        apply Limits.biprod.hom_ext
        · rw [Category.assoc, Limits.biprod.lift_fst, ← Category.assoc, dpb3.i_map]
          simp [yR, prodR, prod3]
        · rw [Category.assoc, Limits.biprod.lift_snd, ← Category.assoc, hq23_i, Category.assoc,
            ← dpo23.i_map]
          simp [yR, prodR, po23, Category.assoc]
      · dsimp [qR]
        rw [Category.assoc, dpbR.isPullback.lift_snd, pb3.zero, Category.assoc, pbR.zero, comp_zero]
    have hcodiagR : yR ≫ codiag₂ = codiag₃ := by
      apply Limits.biprod.hom_ext'
      · apply Limits.biprod.hom_ext'
        · simp [yR, y23, codiag₂, codiag₃, Limits.biprod.desc_eq]
        · simp [yR, y23, codiag₂, codiag₃, Limits.biprod.desc_eq]
      · simp [yR, y23, codiag₂, codiag₃, Limits.biprod.desc_eq]
    have hpoR_comm : pb3.i ≫ (qR ≫ dpoR.middleMap) = codiag₃ ≫ poR.i := by
      rw [← Category.assoc, hqR_i, Category.assoc, ← dpoR.i_map, ← Category.assoc, hcodiagR]
    let φR : po3.middle ⟶ poR.middle := dpo3.isPushout.desc (qR ≫ dpoR.middleMap) poR.i hpoR_comm
    refine isoOfHom φR (dpo3.isPushout.inr_desc _ _ _) ?_
    apply dpo3.isPushout.hom_ext
    · change dpo3.middleMap ≫ (φR ≫ poR.p) = dpo3.middleMap ≫ po3.p
      dsimp [φR]
      rw [← Category.assoc, dpo3.isPushout.inl_desc, Category.assoc, dpoR.map_p]
      have hqRp : qR ≫ pbR.p = pb3.p := dpbR.isPullback.lift_snd _ _ _
      rw [hqRp, dpo3.map_p]
    · change po3.i ≫ (φR ≫ poR.p) = po3.i ≫ po3.p
      dsimp [φR]
      rw [← Category.assoc, dpo3.isPushout.inr_desc, poR.zero, po3.zero]
  exact hLeft.symm.trans hRight

/-- Pushout distributes over Baer sum of one-fold extensions. -/
noncomputable def pushout_baerSum_iso {X Y Y' : C}
    (e₁ e₂ : ShortExactExtension X Y) (f : Y ⟶ Y') :
    Iso ((e₁.baerSum e₂).pushout f) ((e₁.pushout f).baerSum (e₂.pushout f)) := by
  let ΔX : X ⟶ X ⊞ X := Limits.biprod.lift (𝟙 X) (𝟙 X)
  let codiagY : Y ⊞ Y ⟶ Y := Limits.biprod.desc (𝟙 Y) (𝟙 Y)
  let codiagY' : Y' ⊞ Y' ⟶ Y' := Limits.biprod.desc (𝟙 Y') (𝟙 Y')
  let prod := e₁.biprod e₂
  let pb := prod.pullback ΔX
  let po := pb.pushout codiagY
  let dpb := prod.pullbackData ΔX
  let dpo := pb.pushoutData codiagY
  let df₁ := e₁.pushoutData f
  let df₂ := e₂.pushoutData f
  let prod' := (e₁.pushout f).biprod (e₂.pushout f)
  let pb' := prod'.pullback ΔX
  let po' := pb'.pushout codiagY'
  let dpb' := prod'.pullbackData ΔX
  let dpo' := pb'.pushoutData codiagY'
  have hpb_comm : (dpb.middleMap ≫ Limits.biprod.map df₁.middleMap df₂.middleMap) ≫ prod'.p =
      pb.p ≫ ΔX := by
    rw [Category.assoc]
    have h1 : Limits.biprod.map df₁.middleMap df₂.middleMap ≫ prod'.p = prod.p := by
      apply Limits.biprod.hom_ext'
      · rw [biprod_p, biprod_p, ← Category.assoc, Limits.biprod.inl_map, Category.assoc,
          Limits.biprod.inl_map, ← Category.assoc, df₁.map_p, Limits.biprod.inl_map]
      · rw [biprod_p, biprod_p, ← Category.assoc, Limits.biprod.inr_map, Category.assoc,
          Limits.biprod.inr_map, ← Category.assoc, df₂.map_p, Limits.biprod.inr_map]
    rw [h1, dpb.map_p]
  let qPb : pb.middle ⟶ pb'.middle :=
    dpb'.isPullback.lift (dpb.middleMap ≫ Limits.biprod.map df₁.middleMap df₂.middleMap)
      pb.p hpb_comm
  have hqPb_i : pb.i ≫ qPb = Limits.biprod.map f f ≫ pb'.i := by
    apply dpb'.isPullback.hom_ext
    · dsimp [qPb]
      rw [Category.assoc, dpb'.isPullback.lift_fst, ← Category.assoc, dpb.i_map, Category.assoc,
        dpb'.i_map]
      apply Limits.biprod.hom_ext'
      · simp [prod, prod', biprod, Category.assoc, ← Category.assoc e₁.i, ← df₁.i_map]
      · simp [prod, prod', biprod, Category.assoc, ← Category.assoc e₂.i, ← df₂.i_map]
    · dsimp [qPb]
      rw [Category.assoc, dpb'.isPullback.lift_snd, pb.zero, Category.assoc, pb'.zero, comp_zero]
  have hcodiag : Limits.biprod.map f f ≫ codiagY' = codiagY ≫ f := by
    apply Limits.biprod.hom_ext' <;> simp [codiagY, codiagY']
  have hpo_comm : pb.i ≫ (qPb ≫ dpo'.middleMap) = codiagY ≫ (f ≫ po'.i) := by
    rw [← Category.assoc, hqPb_i, Category.assoc, ← dpo'.i_map, ← Category.assoc, hcodiag,
      Category.assoc]
  let qPo : po.middle ⟶ po'.middle :=
    dpo.isPushout.desc (qPb ≫ dpo'.middleMap) (f ≫ po'.i) hpo_comm
  let dpf := po.pushoutData f
  let φ : (po.pushout f).middle ⟶ po'.middle :=
    dpf.isPushout.desc qPo po'.i (dpo.isPushout.inr_desc _ _ _)
  refine isoOfHom φ (dpf.isPushout.inr_desc _ _ _) ?_
  apply dpf.isPushout.hom_ext
  · change dpf.middleMap ≫ (φ ≫ po'.p) = dpf.middleMap ≫ (po.pushout f).p
    dsimp [φ]
    rw [← Category.assoc, dpf.isPushout.inl_desc, dpf.map_p]
    apply dpo.isPushout.hom_ext
    · dsimp [qPo]
      rw [← Category.assoc, dpo.isPushout.inl_desc, Category.assoc, dpo'.map_p]
      have hqPbp : qPb ≫ pb'.p = pb.p := dpb'.isPullback.lift_snd _ _ _
      rw [hqPbp, dpo.map_p]
    · dsimp [qPo]
      rw [← Category.assoc, dpo.isPushout.inr_desc, Category.assoc, po'.zero, comp_zero, po.zero]
  · change (po.pushout f).i ≫ (φ ≫ po'.p) = (po.pushout f).i ≫ (po.pushout f).p
    dsimp [φ]
    rw [← Category.assoc, dpf.isPushout.inr_desc, po'.zero, (po.pushout f).zero]

/-- Pushout is additive in the morphism (`e.pushout (f + g) ≅ (e.pushout f) + (e.pushout g)`). -/
noncomputable def pushout_add_iso {X Y Y' : C} (e : ShortExactExtension X Y) (f g : Y ⟶ Y') :
    Iso (e.pushout (f + g)) ((e.pushout f).baerSum (e.pushout g)) := by
  let ΔX : X ⟶ X ⊞ X := Limits.biprod.lift (𝟙 X) (𝟙 X)
  let codiagY' : Y' ⊞ Y' ⟶ Y' := Limits.biprod.desc (𝟙 Y') (𝟙 Y')
  let df := e.pushoutData f
  let dg := e.pushoutData g
  let prod := (e.pushout f).biprod (e.pushout g)
  let pb := prod.pullback ΔX
  let po := pb.pushout codiagY'
  let dpb := prod.pullbackData ΔX
  let dpo := pb.pushoutData codiagY'
  have hpb_comm : Limits.biprod.lift df.middleMap dg.middleMap ≫ prod.p = e.p ≫ ΔX := by
    apply Limits.biprod.hom_ext
    · simp [ΔX, prod, biprod, df.map_p]
    · simp [ΔX, prod, biprod, dg.map_p]
  let ψ : e.middle ⟶ pb.middle :=
    dpb.isPullback.lift (Limits.biprod.lift df.middleMap dg.middleMap) e.p hpb_comm
  have hψ_i : e.i ≫ ψ = Limits.biprod.lift f g ≫ pb.i := by
    apply dpb.isPullback.hom_ext
    · dsimp [ψ]
      rw [Category.assoc, dpb.isPullback.lift_fst, Category.assoc, dpb.i_map]
      apply Limits.biprod.hom_ext
      · rw [Category.assoc, Limits.biprod.lift_fst, ← df.i_map]
        simp [prod]
      · rw [Category.assoc, Limits.biprod.lift_snd, ← dg.i_map]
        simp [prod]
    · dsimp [ψ]
      rw [Category.assoc, dpb.isPullback.lift_snd, e.zero, Category.assoc, pb.zero, comp_zero]
  have hfg : Limits.biprod.lift f g ≫ codiagY' = f + g := by
    rw [Limits.biprod.lift_desc, Category.comp_id, Category.comp_id]
  have hpo_comm : e.i ≫ (ψ ≫ dpo.middleMap) = (f + g) ≫ po.i := by
    rw [← Category.assoc, hψ_i, Category.assoc, ← dpo.i_map, ← Category.assoc, hfg]
  let dfg := e.pushoutData (f + g)
  let φ : (e.pushout (f + g)).middle ⟶ po.middle :=
    dfg.isPushout.desc (ψ ≫ dpo.middleMap) po.i hpo_comm
  refine isoOfHom φ (dfg.isPushout.inr_desc _ _ _) ?_
  apply dfg.isPushout.hom_ext
  · change dfg.middleMap ≫ (φ ≫ po.p) = dfg.middleMap ≫ (e.pushout (f + g)).p
    dsimp [φ]
    rw [← Category.assoc, dfg.isPushout.inl_desc, Category.assoc, dpo.map_p]
    have hψp : ψ ≫ pb.p = e.p := dpb.isPullback.lift_snd _ _ _
    rw [hψp, dfg.map_p]
  · change (e.pushout (f + g)).i ≫ (φ ≫ po.p) = (e.pushout (f + g)).i ≫ (e.pushout (f + g)).p
    dsimp [φ]
    rw [← Category.assoc, dfg.isPushout.inr_desc, po.zero, (e.pushout (f + g)).zero]

/-- Pullback distributes over Baer sum of one-fold extensions. -/
noncomputable def pullback_baerSum_iso {X X' Y : C}
    (e₁ e₂ : ShortExactExtension X Y) (f : X' ⟶ X) :
    Iso ((e₁.baerSum e₂).pullback f) ((e₁.pullback f).baerSum (e₂.pullback f)) := by
  let ΔX : X ⟶ X ⊞ X := Limits.biprod.lift (𝟙 X) (𝟙 X)
  let ΔX' : X' ⟶ X' ⊞ X' := Limits.biprod.lift (𝟙 X') (𝟙 X')
  let codiagY : Y ⊞ Y ⟶ Y := Limits.biprod.desc (𝟙 Y) (𝟙 Y)
  let prod := e₁.biprod e₂
  let pb := prod.pullback ΔX
  let po := pb.pushout codiagY
  let dpb := prod.pullbackData ΔX
  let dpo := pb.pushoutData codiagY
  let df₁ := e₁.pullbackData f
  let df₂ := e₂.pullbackData f
  let prod' := (e₁.pullback f).biprod (e₂.pullback f)
  let pb' := prod'.pullback ΔX'
  let po' := pb'.pushout codiagY
  let dpb' := prod'.pullbackData ΔX'
  let dpo' := pb'.pushoutData codiagY
  let dpf := po.pullbackData f
  have hpb_comm : (dpb'.middleMap ≫ Limits.biprod.map df₁.middleMap df₂.middleMap) ≫ prod.p =
      (pb'.p ≫ f) ≫ ΔX := by
    rw [Category.assoc]
    have h1 : Limits.biprod.map df₁.middleMap df₂.middleMap ≫ prod.p =
        prod'.p ≫ Limits.biprod.map f f := by
      apply Limits.biprod.hom_ext'
      · simp [prod, prod', biprod, Category.assoc, ← Category.assoc df₁.middleMap, df₁.map_p]
      · simp [prod, prod', biprod, Category.assoc, ← Category.assoc df₂.middleMap, df₂.map_p]
    rw [h1, ← Category.assoc, dpb'.map_p, Category.assoc, Category.assoc]
    apply Limits.biprod.hom_ext <;> simp [ΔX, ΔX', pb']
  let qPb : pb'.middle ⟶ pb.middle :=
    dpb.isPullback.lift (dpb'.middleMap ≫ Limits.biprod.map df₁.middleMap df₂.middleMap)
      (pb'.p ≫ f) hpb_comm
  have hqPb_i : pb'.i ≫ qPb = pb.i := by
    apply dpb.isPullback.hom_ext
    · dsimp [qPb]
      rw [Category.assoc, dpb.isPullback.lift_fst, ← Category.assoc, dpb'.i_map, dpb.i_map]
      apply Limits.biprod.hom_ext'
      · rw [biprod_i, biprod_i, ← Category.assoc, Limits.biprod.inl_map, Category.assoc,
          Limits.biprod.inl_map, ← Category.assoc, df₁.i_map, Limits.biprod.inl_map]
      · rw [biprod_i, biprod_i, ← Category.assoc, Limits.biprod.inr_map, Category.assoc,
          Limits.biprod.inr_map, ← Category.assoc, df₂.i_map, Limits.biprod.inr_map]
    · dsimp [qPb]
      rw [Category.assoc, dpb.isPullback.lift_snd, ← Category.assoc, pb'.zero, zero_comp, pb.zero]
  have hpo_comm : pb'.i ≫ (qPb ≫ dpo.middleMap) = codiagY ≫ po.i := by
    rw [← Category.assoc, hqPb_i, dpo.i_map]
  let qPo : po'.middle ⟶ po.middle := dpo'.isPushout.desc (qPb ≫ dpo.middleMap) po.i hpo_comm
  have hqPo_p : qPo ≫ po.p = po'.p ≫ f := by
    apply dpo'.isPushout.hom_ext
    · dsimp [qPo]
      rw [← Category.assoc, dpo'.isPushout.inl_desc, Category.assoc, dpo.map_p]
      have hqPbp : qPb ≫ pb.p = pb'.p ≫ f := dpb.isPullback.lift_snd _ _ _
      rw [hqPbp, ← Category.assoc, dpo'.map_p]
    · dsimp [qPo]
      rw [← Category.assoc, dpo'.isPushout.inr_desc, po.zero, ← Category.assoc, po'.zero, zero_comp]
  let φ : po'.middle ⟶ (po.pullback f).middle := dpf.isPullback.lift qPo po'.p hqPo_p
  refine (isoOfHom φ ?_ (dpf.isPullback.lift_snd _ _ _)).symm
  apply dpf.isPullback.hom_ext
  · dsimp [φ]
    rw [Category.assoc, dpf.isPullback.lift_fst]
    dsimp [qPo]
    rw [dpo'.isPushout.inr_desc, dpf.i_map]
  · dsimp [φ]
    rw [Category.assoc, dpf.isPullback.lift_snd, po'.zero, (po.pullback f).zero]

/-- Pullback is additive in the morphism (`e.pullback (f + g) ≅ (e.pullback f) + (e.pullback g)`). -/
noncomputable def pullback_add_iso {X X' Y : C} (e : ShortExactExtension X Y) (f g : X' ⟶ X) :
    Iso (e.pullback (f + g)) ((e.pullback f).baerSum (e.pullback g)) := by
  let ΔX' : X' ⟶ X' ⊞ X' := Limits.biprod.lift (𝟙 X') (𝟙 X')
  let codiagY : Y ⊞ Y ⟶ Y := Limits.biprod.desc (𝟙 Y) (𝟙 Y)
  let df := e.pullbackData f
  let dg := e.pullbackData g
  let prod := (e.pullback f).biprod (e.pullback g)
  let pb := prod.pullback ΔX'
  let po := pb.pushout codiagY
  let dpb := prod.pullbackData ΔX'
  let dpo := pb.pushoutData codiagY
  let dfg := e.pullbackData (f + g)
  let sumMap : prod.middle ⟶ e.middle := Limits.biprod.desc df.middleMap dg.middleMap
  have hsum_p : (dpb.middleMap ≫ sumMap) ≫ e.p = pb.p ≫ (f + g) := by
    rw [Category.assoc]
    have h1 : sumMap ≫ e.p = prod.p ≫ Limits.biprod.desc f g := by
      apply Limits.biprod.hom_ext'
      · dsimp [sumMap]
        rw [← Category.assoc, Limits.biprod.inl_desc, df.map_p, biprod_p, ← Category.assoc,
          Limits.biprod.inl_map, Category.assoc, Limits.biprod.inl_desc]
      · dsimp [sumMap]
        rw [← Category.assoc, Limits.biprod.inr_desc, dg.map_p, biprod_p, ← Category.assoc,
          Limits.biprod.inr_map, Category.assoc, Limits.biprod.inr_desc]
    rw [h1, ← Category.assoc, dpb.map_p, Category.assoc]
    have hfg : ΔX' ≫ Limits.biprod.desc f g = f + g := by
      rw [Limits.biprod.lift_desc, Category.id_comp, Category.id_comp]
    rw [hfg]
  let ψ : pb.middle ⟶ (e.pullback (f + g)).middle := dfg.isPullback.lift (dpb.middleMap ≫ sumMap) pb.p hsum_p
  have hψ_i : pb.i ≫ ψ = codiagY ≫ (e.pullback (f + g)).i := by
    apply dfg.isPullback.hom_ext
    · dsimp [ψ]
      rw [Category.assoc, dfg.isPullback.lift_fst, ← Category.assoc, dpb.i_map, Category.assoc,
        dfg.i_map]
      apply Limits.biprod.hom_ext'
      · dsimp [sumMap, codiagY]
        rw [biprod_i, ← Category.assoc, Limits.biprod.inl_map, Category.assoc,
          Limits.biprod.inl_desc, df.i_map, ← Category.assoc, Limits.biprod.inl_desc,
          Category.id_comp]
      · dsimp [sumMap, codiagY]
        rw [biprod_i, ← Category.assoc, Limits.biprod.inr_map, Category.assoc,
          Limits.biprod.inr_desc, dg.i_map, ← Category.assoc, Limits.biprod.inr_desc,
          Category.id_comp]
    · dsimp [ψ]
      rw [Category.assoc, dfg.isPullback.lift_snd, pb.zero, Category.assoc,
        (e.pullback (f + g)).zero, comp_zero]
  let φ : po.middle ⟶ (e.pullback (f + g)).middle :=
    dpo.isPushout.desc ψ (e.pullback (f + g)).i hψ_i
  refine (isoOfHom φ (dpo.isPushout.inr_desc _ _ _) ?_).symm
  apply dpo.isPushout.hom_ext
  · dsimp [φ]
    rw [← Category.assoc, dpo.isPushout.inl_desc]
    dsimp [ψ]
    rw [dfg.isPullback.lift_snd, dpo.map_p]
  · dsimp [φ]
    rw [← Category.assoc, dpo.isPushout.inr_desc, (e.pullback (f + g)).zero, po.zero]

end GeneralExact

end ShortExactExtension

namespace YonedaExt

section GeneralExt1

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [QuillenExactCategory C]

/-- Degree-zero Yoneda Ext is additively equivalent to the hom group `X ⟶ Y`. -/
noncomputable def zero_addEquiv_hom {X Y : C} : YonedaExt X Y 0 ≃+ (X ⟶ Y) where
  toFun := Equiv.ulift
  invFun := Equiv.ulift.symm
  left_inv := Equiv.ulift.left_inv
  right_inv := Equiv.ulift.right_inv
  map_add' _ _ := rfl

/-- Isomorphism of one-fold extensions as a `Setoid` on `ShortExactExtension X Y`. -/
def ext1Setoid (X Y : C) : Setoid (ShortExactExtension X Y) where
  r e₁ e₂ := Nonempty (ShortExactExtension.Iso e₁ e₂)
  iseqv :=
    { refl := fun e => ⟨ShortExactExtension.Iso.refl e⟩
      symm := fun ⟨h⟩ => ⟨h.symm⟩
      trans := fun ⟨h₁⟩ ⟨h₂⟩ => ⟨h₁.trans h₂⟩ }

/-- Isomorphism classes of one-fold extensions `0 ⟶ Y ⟶ M ⟶ X ⟶ 0` in a Quillen exact category. -/
abbrev Ext1Set (X Y : C) : Type (max u v) :=
  Quotient (ext1Setoid (C := C) X Y)

namespace Ext1Set

variable {X Y : C}

/-- Class of a one-fold extension in `Ext1Set X Y`. -/
def mk (e : ShortExactExtension X Y) : Ext1Set X Y :=
  Quotient.mk (ext1Setoid X Y) e

theorem sound {e₁ e₂ : ShortExactExtension X Y} (h : ShortExactExtension.Iso e₁ e₂) :
    mk e₁ = mk e₂ :=
  Quotient.sound ⟨h⟩

theorem exact {e₁ e₂ : ShortExactExtension X Y} (h : mk e₁ = mk e₂) :
    Nonempty (ShortExactExtension.Iso e₁ e₂) :=
  Quotient.exact h

/-- Baer sum on isomorphism classes of one-fold extensions. -/
noncomputable def add : Ext1Set X Y → Ext1Set X Y → Ext1Set X Y :=
  Quotient.lift₂ (fun e₁ e₂ => mk (e₁.baerSum e₂))
    (fun _ _ _ _ ⟨h₁⟩ ⟨h₂⟩ => sound (ShortExactExtension.baerSum_iso h₁ h₂))

/-- Zero element represented by the split extension `0 ⟶ Y ⟶ Y ⊞ X ⟶ X ⟶ 0`. -/
noncomputable def zero : Ext1Set X Y :=
  mk (ShortExactExtension.splitExt X Y)

/-- Additive inverse represented by pushout along `-𝟙 Y` (equivalently pullback along `-𝟙 X`). -/
noncomputable def neg : Ext1Set X Y → Ext1Set X Y :=
  Quotient.lift (fun e => mk e.negI)
    (fun _ _ ⟨h⟩ => sound (ShortExactExtension.PushoutData.iso
      (ShortExactExtension.negI_pushoutData _) (ShortExactExtension.negI_pushoutData _) h))

noncomputable instance : AddCommGroup (Ext1Set X Y) where
  add := add
  zero := zero
  neg := neg
  nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero⟩ ⟨add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by
    induction a using Quotient.inductionOn with | h e₁ =>
    induction b using Quotient.inductionOn with | h e₂ =>
    induction c using Quotient.inductionOn with | h e₃ =>
    exact sound (ShortExactExtension.baerSum_assoc_iso e₁ e₂ e₃)
  zero_add a := by
    induction a using Quotient.inductionOn with | h e =>
    exact sound ((ShortExactExtension.baerSum_comm_iso _ _).trans e.baerSum_zero_right_iso)
  add_zero a := by
    induction a using Quotient.inductionOn with | h e =>
    exact sound e.baerSum_zero_right_iso
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with | h e =>
    exact sound ((ShortExactExtension.baerSum_comm_iso _ _).trans
      ((e.baerSum e.negI).isoSplitExtOfSplitting e.baerSum_negI_splits))
  add_comm a b := by
    induction a using Quotient.inductionOn with | h e₁ =>
    induction b using Quotient.inductionOn with | h e₂ =>
    exact sound (ShortExactExtension.baerSum_comm_iso e₁ e₂)

@[simp]
theorem mk_baerSum (e₁ e₂ : ShortExactExtension X Y) :
    mk (e₁.baerSum e₂) = mk e₁ + mk e₂ := rfl

@[simp]
theorem mk_splitExt : mk (ShortExactExtension.splitExt X Y) = 0 := rfl

@[simp]
theorem mk_negI (e : ShortExactExtension X Y) : mk e.negI = -mk e := rfl

theorem mk_eq_zero_of_splitting (e : ShortExactExtension X Y)
    (s : e.shortComplex.Splitting) : mk e = 0 :=
  sound (e.isoSplitExtOfSplitting s)

end Ext1Set

/-- Free-group homomorphism sending a degree-1 Yoneda extension `cons e (ofHom f)` to
the isomorphism class of `e.pushout f` in `Ext1Set X Y`. -/
noncomputable def ext1FreeToSet (X Y : C) :
    PositiveYonedaExtFree X Y 0 →+ Ext1Set X Y :=
  FreeAbelianGroup.lift fun a =>
    match a with
    | YonedaExtension.cons e (YonedaExtension.ofHom f) => Ext1Set.mk (e.pushout f)

@[simp]
theorem ext1FreeToSet_of {X Y Z : C} (e : ShortExactExtension X Z) (f : Z ⟶ Y) :
    ext1FreeToSet X Y (FreeAbelianGroup.of (YonedaExtension.cons e (YonedaExtension.ofHom f))) =
      Ext1Set.mk (e.pushout f) := by
  simp [ext1FreeToSet]

theorem ext1FreeToSet_vanishes_on_rel {X Y : C} {z : PositiveYonedaExtFree X Y 0}
    (hz : z ∈ yonedaRelationSubgroup X Y 0) :
    ext1FreeToSet X Y z = 0 := by
  refine AddSubgroup.closure_induction (p := fun w _ => ext1FreeToSet X Y w = 0)
    (fun w hw => ?_) (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun x _ hx => by rw [map_neg, hx, neg_zero]) hz
  cases hw with
  | iso h =>
      cases h with
      | cons he ht =>
          cases ht with
          | ofHom hf =>
              subst hf
              simp only [map_sub, ext1FreeToSet_of]
              exact sub_eq_zero.mpr (Ext1Set.sound (ShortExactExtension.pushout_iso he _))
  | chainIso h =>
      cases h with
      | cons he ht =>
          cases ht with
          | ofHom _ hf =>
              simp only [map_sub, ext1FreeToSet_of]
              exact sub_eq_zero.mpr
                (Ext1Set.sound (ShortExactExtension.pushout_isoBetween he hf.symm))
  | split e s =>
      simp only [ShortExactExtension.toYonedaExtension, ext1FreeToSet_of]
      exact Ext1Set.mk_eq_zero_of_splitting _ (e.pushout_splitting s (𝟙 Y))
  | baer h =>
      simp only [map_sub, ShortExactExtension.toYonedaExtension, ext1FreeToSet_of]
      rw [Ext1Set.sound (ShortExactExtension.pushout_id_iso _),
        Ext1Set.sound (ShortExactExtension.pushout_id_iso _),
        Ext1Set.sound (ShortExactExtension.pushout_id_iso _),
        Ext1Set.sound (ShortExactExtension.baerSumData_iso h),
        Ext1Set.mk_baerSum]
      abel
  | baerChain h =>
      cases h with
      | one h =>
          simp only [map_sub, ShortExactExtension.toYonedaExtension, ext1FreeToSet_of]
          rw [Ext1Set.sound (ShortExactExtension.pushout_id_iso _),
            Ext1Set.sound (ShortExactExtension.pushout_id_iso _),
            Ext1Set.sound (ShortExactExtension.pushout_id_iso _),
            Ext1Set.sound (ShortExactExtension.baerSumData_iso h),
            Ext1Set.mk_baerSum]
          abel
  | rightSplit h =>
      cases h with
      | one e s =>
          simp only [ShortExactExtension.toYonedaExtension, ext1FreeToSet_of]
          exact Ext1Set.mk_eq_zero_of_splitting _ (e.pushout_splitting s (𝟙 Y))
  | splitFactor h =>
      cases h with
      | head e s tail =>
          cases tail with
          | ofHom f =>
              simp only [ext1FreeToSet_of]
              exact Ext1Set.mk_eq_zero_of_splitting _ (e.pushout_splitting s f)
  | homTail h =>
      cases h with
      | one e f d =>
          simp only [map_sub, ShortExactExtension.toYonedaExtension, ext1FreeToSet_of]
          refine sub_eq_zero.mpr (Ext1Set.sound ?_)
          exact (ShortExactExtension.PushoutData.iso (e.pushoutData f) d
            (ShortExactExtension.Iso.refl e)).trans
            (ShortExactExtension.pushout_id_iso _).symm

/-- Canonical group isomorphism between `YonedaExt X Y 1` and isomorphism classes of
one-fold extensions `Ext1Set X Y` under Baer sum. -/
noncomputable def ext1AddEquiv (X Y : C) : YonedaExt X Y 1 ≃+ Ext1Set X Y :=
  let toFun : YonedaExt X Y 1 →+ Ext1Set X Y :=
    QuotientAddGroup.lift (yonedaRelationSubgroup X Y 0) (ext1FreeToSet X Y)
      (fun _ hz => ext1FreeToSet_vanishes_on_rel hz)
  let invFun : Ext1Set X Y → YonedaExt X Y 1 :=
    Quotient.lift (fun e => ofExtension e.toYonedaExtension) (fun e₁ e₂ ⟨h⟩ => by
      apply QuotientAddGroup.eq.mpr
      have hgen : YonedaRelGenerator X Y 0
          (FreeAbelianGroup.of e₁.toYonedaExtension - FreeAbelianGroup.of e₂.toYonedaExtension) :=
        YonedaRelGenerator.iso (YonedaExtension.Rel.cons h (YonedaExtension.Rel.ofHom (rfl : 𝟙 Y = 𝟙 Y)))
      have hneg := (yonedaRelationSubgroup X Y 0).neg_mem hgen.mem_relationSubgroup
      have heq : -(FreeAbelianGroup.of e₁.toYonedaExtension - FreeAbelianGroup.of e₂.toYonedaExtension) =
          -FreeAbelianGroup.of e₁.toYonedaExtension + FreeAbelianGroup.of e₂.toYonedaExtension := by abel
      rw [heq] at hneg
      exact hneg)
  { toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      induction x using QuotientAddGroup.induction_on with | H z =>
      induction z using FreeAbelianGroup.induction_on with
      | zero =>
          change invFun (toFun 0) = 0
          rw [map_zero]
          change ofExtension (ShortExactExtension.splitExt X Y).toYonedaExtension = 0
          exact (QuotientAddGroup.eq_zero_iff _).mpr
            (YonedaRelGenerator.split _ (ShortExactExtension.splitExt_splitting X Y)).mem_relationSubgroup
      | of a =>
          cases a with
          | cons e tail =>
              cases tail with
              | ofHom f =>
                  have htf : toFun (QuotientAddGroup.mk (FreeAbelianGroup.of
                      (YonedaExtension.cons e (YonedaExtension.ofHom f)))) =
                      Ext1Set.mk (e.pushout f) := by
                    change ext1FreeToSet X Y (FreeAbelianGroup.of _) = _
                    exact ext1FreeToSet_of e f
                  rw [htf]
                  change ofExtension (e.pushout f).toYonedaExtension =
                    ofExtension (YonedaExtension.cons e (YonedaExtension.ofHom f))
                  symm
                  apply QuotientAddGroup.eq.mpr
                  have hgen := YonedaRelGenerator.homTail
                    (YonedaExtension.HomTailData.one e f (e.pushoutData f))
                  have hneg := (yonedaRelationSubgroup X Y 0).neg_mem hgen.mem_relationSubgroup
                  have heq : -(FreeAbelianGroup.of (YonedaExtension.cons e (YonedaExtension.ofHom f)) -
                      FreeAbelianGroup.of (e.pushout f).toYonedaExtension) =
                      -FreeAbelianGroup.of (YonedaExtension.cons e (YonedaExtension.ofHom f)) +
                      FreeAbelianGroup.of (e.pushout f).toYonedaExtension := by abel
                  rw [heq] at hneg
                  exact hneg
      | neg a ih =>
          have hinv_neg : ∀ u : Ext1Set X Y, invFun (-u) = -invFun u := fun u => by
            induction u using Quotient.inductionOn with | h e =>
            change ofExtension e.negI.toYonedaExtension = -ofExtension e.toYonedaExtension
            have hsum_zero : ofExtension (e.baerSum e.negI).toYonedaExtension = 0 :=
              (QuotientAddGroup.eq_zero_iff _).mpr
                (YonedaRelGenerator.split _ e.baerSum_negI_splits).mem_relationSubgroup
            have hbaer : ofExtension (e.baerSum e.negI).toYonedaExtension =
                ofExtension e.toYonedaExtension + ofExtension e.negI.toYonedaExtension := by
              haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
              have hgen := YonedaRelGenerator.baer (e.baerSumData e.negI)
              have h0 : ofExtension (e.baerSum e.negI).toYonedaExtension -
                  ofExtension e.toYonedaExtension -
                  ofExtension e.negI.toYonedaExtension = 0 := by
                have := (QuotientAddGroup.eq_zero_iff _).mpr hgen.mem_relationSubgroup
                simpa [ofExtension, map_sub] using this
              exact sub_eq_zero.mp (by rw [sub_sub] at h0; exact h0)
            rw [hbaer] at hsum_zero
            exact eq_neg_of_add_eq_zero_right hsum_zero
          change invFun (toFun (-QuotientAddGroup.mk _)) = -QuotientAddGroup.mk _
          rw [map_neg, hinv_neg, ih]
      | add x y ihx ihy =>
          have hinv_add : ∀ u v : Ext1Set X Y, invFun (u + v) = invFun u + invFun v := by
            intro u v
            induction u using Quotient.inductionOn with | h e₁ =>
            induction v using Quotient.inductionOn with | h e₂ =>
            change ofExtension (e₁.baerSum e₂).toYonedaExtension =
              ofExtension e₁.toYonedaExtension + ofExtension e₂.toYonedaExtension
            haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
            have hgen := YonedaRelGenerator.baer (e₁.baerSumData e₂)
            have h0 : ofExtension (e₁.baerSum e₂).toYonedaExtension -
                ofExtension e₁.toYonedaExtension -
                ofExtension e₂.toYonedaExtension = 0 := by
              have := (QuotientAddGroup.eq_zero_iff _).mpr hgen.mem_relationSubgroup
              simpa [ofExtension, map_sub] using this
            exact sub_eq_zero.mp (by rw [sub_sub] at h0; exact h0)
          change invFun (toFun (QuotientAddGroup.mk _ + QuotientAddGroup.mk _)) =
            QuotientAddGroup.mk _ + QuotientAddGroup.mk _
          rw [map_add, hinv_add, ihx, ihy]
    right_inv := fun u => by
      induction u using Quotient.inductionOn with | h e =>
      dsimp [toFun, invFun]
      change ext1FreeToSet X Y (FreeAbelianGroup.of e.toYonedaExtension) = Ext1Set.mk e
      rw [ShortExactExtension.toYonedaExtension, ext1FreeToSet_of]
      exact Ext1Set.sound e.pushout_id_iso
    map_add' := toFun.map_add }

@[simp]
theorem ext1AddEquiv_ofExtension {X Y : C} (e : ShortExactExtension X Y) :
    ext1AddEquiv X Y (ofExtension e.toYonedaExtension) = Ext1Set.mk e := by
  change ext1FreeToSet X Y (FreeAbelianGroup.of e.toYonedaExtension) = Ext1Set.mk e
  rw [ShortExactExtension.toYonedaExtension, ext1FreeToSet_of]
  exact Ext1Set.sound e.pushout_id_iso

@[simp]
theorem ext1AddEquiv_symm_mk {X Y : C} (e : ShortExactExtension X Y) :
    (ext1AddEquiv X Y).symm (Ext1Set.mk e) = ofExtension e.toYonedaExtension := rfl

/-- Every element of `YonedaExt X Y 1` is represented by a single conflation `ShortExactExtension X Y`. -/
theorem exists_shortExactExtension_of_ext1 {X Y : C} (x : YonedaExt X Y 1) :
    ∃ e : ShortExactExtension X Y, x = ofExtension e.toYonedaExtension := by
  obtain ⟨e, he⟩ := Quotient.exists_rep (ext1AddEquiv X Y x)
  refine ⟨e, ?_⟩
  apply (ext1AddEquiv X Y).injective
  rw [ext1AddEquiv_ofExtension]
  exact he.symm

/-- Two one-fold extensions define the same class in `Ext¹(X, Y)` if and only if they are isomorphic. -/
theorem ofExtension_eq_ofExtension_iff_iso {X Y : C}
    (e₁ e₂ : ShortExactExtension X Y) :
    ofExtension e₁.toYonedaExtension = ofExtension e₂.toYonedaExtension ↔
      Nonempty (ShortExactExtension.Iso e₁ e₂) := by
  constructor
  · intro h
    have h' := congrArg (ext1AddEquiv X Y) h
    rw [ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension] at h'
    exact Ext1Set.exact h'
  · rintro ⟨h⟩
    apply (ext1AddEquiv X Y).injective
    rw [ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension]
    exact Ext1Set.sound h

/-- A one-fold extension vanishes in `Ext¹(X, Y)` if and only if it splits. -/
theorem ofExtension_eq_zero_iff_splitting {X Y : C} (e : ShortExactExtension X Y) :
    ofExtension e.toYonedaExtension = 0 ↔ Nonempty e.shortComplex.Splitting := by
  constructor
  · intro h
    have h0 : ofExtension e.toYonedaExtension =
        ofExtension (ShortExactExtension.splitExt X Y).toYonedaExtension := by
      rw [h]
      symm
      apply (ext1AddEquiv X Y).injective
      rw [ext1AddEquiv_ofExtension, map_zero, Ext1Set.mk_splitExt]
    obtain ⟨iso⟩ := (ofExtension_eq_ofExtension_iff_iso e (ShortExactExtension.splitExt X Y)).mp h0
    let s := ShortExactExtension.splitExt_splitting X Y
    refine ⟨e.splittingOfSection (s.s ≫ iso.middleIso.inv) ?_⟩
    have hinv : iso.middleIso.inv ≫ e.p = (ShortExactExtension.splitExt X Y).p := iso.symm.hom_p
    rw [Category.assoc, hinv]
    exact s.s_g
  · rintro ⟨s⟩
    apply (ext1AddEquiv X Y).injective
    rw [ext1AddEquiv_ofExtension, map_zero]
    exact Ext1Set.mk_eq_zero_of_splitting e s

/-- Covariant functorial action `f_* : Ext¹(X, Y) →+ Ext¹(X, Y')` via pushout along `f : Y ⟶ Y'`. -/
noncomputable def ext1PushoutMap {X Y Y' : C} (f : Y ⟶ Y') :
    YonedaExt X Y 1 →+ YonedaExt X Y' 1 :=
  (ext1AddEquiv X Y').symm.toAddMonoidHom.comp
    ((AddMonoidHom.mk'
      (Quotient.lift (s := ext1Setoid X Y) (fun e => Ext1Set.mk (e.pushout f))
        (fun _ _ ⟨h⟩ => Ext1Set.sound (ShortExactExtension.pushout_iso h f)))
      (fun a b => by
        induction a using Quotient.inductionOn with | h e₁ =>
        induction b using Quotient.inductionOn with | h e₂ =>
        exact Ext1Set.sound (ShortExactExtension.pushout_baerSum_iso e₁ e₂ f))).comp
      (ext1AddEquiv X Y).toAddMonoidHom)

/-- Contravariant functorial action `f^* : Ext¹(X, Y) →+ Ext¹(X', Y)` via pullback along `f : X' ⟶ X`. -/
noncomputable def ext1PullbackMap {X X' Y : C} (f : X' ⟶ X) :
    YonedaExt X Y 1 →+ YonedaExt X' Y 1 :=
  (ext1AddEquiv X' Y).symm.toAddMonoidHom.comp
    ((AddMonoidHom.mk'
      (Quotient.lift (s := ext1Setoid X Y) (fun e => Ext1Set.mk (e.pullback f))
        (fun _ _ ⟨h⟩ => Ext1Set.sound (ShortExactExtension.pullback_iso h f)))
      (fun a b => by
        induction a using Quotient.inductionOn with | h e₁ =>
        induction b using Quotient.inductionOn with | h e₂ =>
        exact Ext1Set.sound (ShortExactExtension.pullback_baerSum_iso e₁ e₂ f))).comp
      (ext1AddEquiv X Y).toAddMonoidHom)

@[simp]
theorem ext1PushoutMap_ofExtension {X Y Y' : C} (f : Y ⟶ Y') (e : ShortExactExtension X Y) :
    ext1PushoutMap f (ofExtension e.toYonedaExtension) =
      ofExtension (e.pushout f).toYonedaExtension := by
  dsimp only [ext1PushoutMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.mk'_apply]
  change (ext1AddEquiv X Y').symm
    (Quotient.lift _ _ (ext1AddEquiv X Y (ofExtension e.toYonedaExtension))) = _
  rw [ext1AddEquiv_ofExtension]
  rfl

@[simp]
theorem ext1PullbackMap_ofExtension {X X' Y : C} (f : X' ⟶ X) (e : ShortExactExtension X Y) :
    ext1PullbackMap f (ofExtension e.toYonedaExtension) =
      ofExtension (e.pullback f).toYonedaExtension := by
  dsimp only [ext1PullbackMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.mk'_apply]
  change (ext1AddEquiv X' Y).symm
    (Quotient.lift _ _ (ext1AddEquiv X Y (ofExtension e.toYonedaExtension))) = _
  rw [ext1AddEquiv_ofExtension]
  rfl

/-- Additive inverse in `Ext¹(X, Y)` equals pushout along `-𝟙 Y`. -/
theorem neg_ofExtension_eq_pushout_neg_id {X Y : C} (e : ShortExactExtension X Y) :
    -ofExtension e.toYonedaExtension = ofExtension (e.pushout (-𝟙 Y)).toYonedaExtension := by
  apply (ext1AddEquiv X Y).injective
  rw [map_neg, ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension, ← Ext1Set.mk_negI]
  exact Ext1Set.sound (ShortExactExtension.PushoutData.iso e.negI_pushoutData
    (e.pushoutData (-𝟙 Y)) (ShortExactExtension.Iso.refl e))

/-- Additive inverse in `Ext¹(X, Y)` equals pullback along `-𝟙 X`. -/
theorem neg_ofExtension_eq_pullback_neg_id {X Y : C} (e : ShortExactExtension X Y) :
    -ofExtension e.toYonedaExtension = ofExtension (e.pullback (-𝟙 X)).toYonedaExtension := by
  apply (ext1AddEquiv X Y).injective
  rw [map_neg, ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension, ← Ext1Set.mk_negI]
  exact Ext1Set.sound (e.negI_iso_negP.trans
    (ShortExactExtension.PullbackData.iso e.negP_pullbackData
      (e.pullbackData (-𝟙 X)) (ShortExactExtension.Iso.refl e)))

/-- Pushout along `-𝟙 Y` is negation on `Ext¹(X, Y)`. -/
theorem ext1PushoutMap_neg_id {X Y : C} (x : YonedaExt X Y 1) :
    ext1PushoutMap (-𝟙 Y) x = -x := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  rw [ext1PushoutMap_ofExtension, neg_ofExtension_eq_pushout_neg_id]

/-- Pullback along `-𝟙 X` is negation on `Ext¹(X, Y)`. -/
theorem ext1PullbackMap_neg_id {X Y : C} (x : YonedaExt X Y 1) :
    ext1PullbackMap (-𝟙 X) x = -x := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  rw [ext1PullbackMap_ofExtension, neg_ofExtension_eq_pullback_neg_id]

/-- Covariant identity law for `Ext¹`. -/
theorem ext1PushoutMap_id {X Y : C} (x : YonedaExt X Y 1) :
    ext1PushoutMap (𝟙 Y) x = x := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  rw [ext1PushoutMap_ofExtension]
  exact (ofExtension_eq_ofExtension_iff_iso _ _).mpr ⟨e.pushout_id_iso⟩

/-- Covariant composition law for `Ext¹`. -/
theorem ext1PushoutMap_comp {X Y Y' Y'' : C} (f : Y ⟶ Y') (g : Y' ⟶ Y'')
    (x : YonedaExt X Y 1) :
    ext1PushoutMap (f ≫ g) x = ext1PushoutMap g (ext1PushoutMap f x) := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  rw [ext1PushoutMap_ofExtension, ext1PushoutMap_ofExtension, ext1PushoutMap_ofExtension]
  exact (ofExtension_eq_ofExtension_iff_iso _ _).mpr ⟨(e.pushout_comp_iso f g).symm⟩

/-- Additivity of covariant pushout action in the morphism variable. -/
theorem ext1PushoutMap_add {X Y Y' : C} (f g : Y ⟶ Y') (x : YonedaExt X Y 1) :
    ext1PushoutMap (f + g) x = ext1PushoutMap f x + ext1PushoutMap g x := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  apply (ext1AddEquiv X Y').injective
  rw [map_add, ext1PushoutMap_ofExtension, ext1PushoutMap_ofExtension, ext1PushoutMap_ofExtension,
    ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension, ← Ext1Set.mk_baerSum]
  exact Ext1Set.sound (e.pushout_add_iso f g)

/-- Pushout along `0 : Y ⟶ Y'` is the zero map on `Ext¹`. -/
theorem ext1PushoutMap_zero {X Y Y' : C} (x : YonedaExt X Y 1) :
    ext1PushoutMap (0 : Y ⟶ Y') x = 0 := by
  have h := ext1PushoutMap_add (0 : Y ⟶ Y') (0 : Y ⟶ Y') x
  rw [zero_add] at h
  have h' : ext1PushoutMap (0 : Y ⟶ Y') x + ext1PushoutMap (0 : Y ⟶ Y') x =
      ext1PushoutMap (0 : Y ⟶ Y') x + 0 := by
    rw [← h, add_zero]
  exact add_left_cancel h'

/-- Contravariant identity law for `Ext¹`. -/
theorem ext1PullbackMap_id {X Y : C} (x : YonedaExt X Y 1) :
    ext1PullbackMap (𝟙 X) x = x := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  rw [ext1PullbackMap_ofExtension]
  exact (ofExtension_eq_ofExtension_iff_iso _ _).mpr ⟨e.pullback_id_iso⟩

/-- Contravariant composition law for `Ext¹`. -/
theorem ext1PullbackMap_comp {X X' X'' Y : C} (f : X' ⟶ X) (g : X'' ⟶ X')
    (x : YonedaExt X Y 1) :
    ext1PullbackMap (g ≫ f) x = ext1PullbackMap g (ext1PullbackMap f x) := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  rw [ext1PullbackMap_ofExtension, ext1PullbackMap_ofExtension, ext1PullbackMap_ofExtension]
  exact (ofExtension_eq_ofExtension_iff_iso _ _).mpr ⟨(e.pullback_comp_iso f g).symm⟩

/-- Additivity of contravariant pullback action in the morphism variable. -/
theorem ext1PullbackMap_add {X X' Y : C} (f g : X' ⟶ X) (x : YonedaExt X Y 1) :
    ext1PullbackMap (f + g) x = ext1PullbackMap f x + ext1PullbackMap g x := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  apply (ext1AddEquiv X' Y).injective
  rw [map_add, ext1PullbackMap_ofExtension, ext1PullbackMap_ofExtension, ext1PullbackMap_ofExtension,
    ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension, ext1AddEquiv_ofExtension, ← Ext1Set.mk_baerSum]
  exact Ext1Set.sound (e.pullback_add_iso f g)

/-- Pullback along `0 : X' ⟶ X` is the zero map on `Ext¹`. -/
theorem ext1PullbackMap_zero {X X' Y : C} (x : YonedaExt X Y 1) :
    ext1PullbackMap (0 : X' ⟶ X) x = 0 := by
  have h := ext1PullbackMap_add (0 : X' ⟶ X) (0 : X' ⟶ X) x
  rw [zero_add] at h
  have h' : ext1PullbackMap (0 : X' ⟶ X) x + ext1PullbackMap (0 : X' ⟶ X) x =
      ext1PullbackMap (0 : X' ⟶ X) x + 0 := by
    rw [← h, add_zero]
  exact add_left_cancel h'

/-- Bifunctoriality: covariant pushout and contravariant pullback commute on `Ext¹`. -/
theorem ext1PullbackMap_ext1PushoutMap_comm {X X' Y Y' : C}
    (f : X' ⟶ X) (g : Y ⟶ Y') (x : YonedaExt X Y 1) :
    ext1PushoutMap g (ext1PullbackMap f x) = ext1PullbackMap f (ext1PushoutMap g x) := by
  obtain ⟨e, rfl⟩ := exists_shortExactExtension_of_ext1 x
  rw [ext1PullbackMap_ofExtension, ext1PushoutMap_ofExtension,
    ext1PushoutMap_ofExtension, ext1PullbackMap_ofExtension]
  exact (ofExtension_eq_ofExtension_iff_iso _ _).mpr ⟨e.pullback_pushout_comm_iso f g⟩

end GeneralExt1

section LongExactSequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [QuillenExactCategory C]

/-- Covariant `Hom(X, A) →+ Hom(X, B)` induced by `e.i : A ⟶ B`. -/
def covHomMap_i {A B : C} (e : ShortExactExtension B A) (X : C) :
    (X ⟶ A) →+ (X ⟶ e.middle) where
  toFun f := f ≫ e.i
  map_zero' := zero_comp
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

/-- Covariant `Hom(X, B) →+ Hom(X, C)` induced by `e.p : B ⟶ C`. -/
def covHomMap_p {A B : C} (e : ShortExactExtension B A) (X : C) :
    (X ⟶ e.middle) →+ (X ⟶ B) where
  toFun g := g ≫ e.p
  map_zero' := zero_comp
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

/-- Covariant connecting homomorphism `δ⁰ : Hom(X, C) →+ Ext¹(X, A)` given by pullback
of `e : 0 ⟶ A ⟶ B ⟶ C ⟶ 0`. -/
noncomputable def covConnectingZero {A B : C} (e : ShortExactExtension B A) (X : C) :
    (X ⟶ B) →+ YonedaExt X A 1 where
  toFun h := ext1PullbackMap h (ofExtension e.toYonedaExtension)
  map_zero' := ext1PullbackMap_zero _
  map_add' f g := ext1PullbackMap_add f g _

/-- Covariant `Ext¹(X, A) →+ Ext¹(X, B)` induced by `e.i`. -/
noncomputable def covExt1Map_i {A B : C} (e : ShortExactExtension B A) (X : C) :
    YonedaExt X A 1 →+ YonedaExt X e.middle 1 :=
  ext1PushoutMap e.i

/-- Covariant `Ext¹(X, B) →+ Ext¹(X, C)` induced by `e.p`. -/
noncomputable def covExt1Map_p {A B : C} (e : ShortExactExtension B A) (X : C) :
    YonedaExt X e.middle 1 →+ YonedaExt X B 1 :=
  ext1PushoutMap e.p

/-- Exactness at `Hom(X, A)`: `covHomMap_i e X` is injective. -/
theorem covLongExact_exact_hom_A {A B : C} (e : ShortExactExtension B A) (X : C)
    {f : X ⟶ A} (hf : covHomMap_i e X f = 0) : f = 0 := by
  haveI : Mono e.i := QuillenExactCategory.mono_of_conflation e.conflation
  rw [← cancel_mono e.i, zero_comp]
  exact hf

/-- Exactness at `Hom(X, B)`: `ker (covHomMap_p e X) = im (covHomMap_i e X)`. -/
theorem covLongExact_exact_hom_B {A B : C} (e : ShortExactExtension B A) (X : C)
    (g : X ⟶ e.middle) :
    covHomMap_p e X g = 0 ↔ ∃ f : X ⟶ A, covHomMap_i e X f = g := by
  constructor
  · intro hg
    obtain ⟨hlim⟩ := QuillenExactCategory.isKernel_of_conflation e.conflation
    obtain ⟨f, hf⟩ := KernelFork.IsLimit.lift' hlim g hg
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    change (f ≫ e.i) ≫ e.p = 0
    rw [Category.assoc, e.zero, comp_zero]

/-- Exactness at `Hom(X, C)`: `ker (covConnectingZero e X) = im (covHomMap_p e X)`. -/
theorem covLongExact_exact_hom_C {A B : C} (e : ShortExactExtension B A) (X : C)
    (h : X ⟶ B) :
    covConnectingZero e X h = 0 ↔ ∃ g : X ⟶ e.middle, covHomMap_p e X g = h := by
  change ext1PullbackMap h (ofExtension e.toYonedaExtension) = 0 ↔ _
  rw [ext1PullbackMap_ofExtension, ofExtension_eq_zero_iff_splitting]
  let dpb := e.pullbackData h
  constructor
  · rintro ⟨s⟩
    refine ⟨s.s ≫ dpb.middleMap, ?_⟩
    change (s.s ≫ dpb.middleMap) ≫ e.p = h
    have hsg : (s.s : X ⟶ (e.pullback h).middle) ≫ (e.pullback h).p = 𝟙 X := s.s_g
    rw [Category.assoc, dpb.map_p, ← Category.assoc, hsg]
    exact Category.id_comp h
  · rintro ⟨g, hg⟩
    have hcomm : g ≫ e.p = 𝟙 X ≫ h := by rw [Category.id_comp]; exact hg
    let sec : X ⟶ (e.pullback h).middle := dpb.isPullback.lift g (𝟙 X) hcomm
    exact ⟨(e.pullback h).splittingOfSection sec (dpb.isPullback.lift_snd _ _ _)⟩

/-- Exactness at `Ext¹(X, A)`: `ker (covExt1Map_i e X) = im (covConnectingZero e X)`. -/
theorem covLongExact_exact_ext1_A {A B : C} (e : ShortExactExtension B A) (X : C)
    (x : YonedaExt X A 1) :
    covExt1Map_i e X x = 0 ↔ ∃ h : X ⟶ B, covConnectingZero e X h = x := by
  obtain ⟨d, rfl⟩ := exists_shortExactExtension_of_ext1 x
  change ext1PushoutMap e.i (ofExtension d.toYonedaExtension) = 0 ↔ _
  rw [ext1PushoutMap_ofExtension, ofExtension_eq_zero_iff_splitting]
  constructor
  · rintro ⟨s⟩
    let dpo := d.pushoutData e.i
    let q : d.middle ⟶ e.middle := dpo.middleMap ≫ s.r
    have hfr : (d.pushout e.i).i ≫ (s.r : (d.pushout e.i).middle ⟶ e.middle) = 𝟙 e.middle := s.f_r
    have hq_i : d.i ≫ q = e.i := by
      dsimp [q]
      rw [← Category.assoc, ← dpo.i_map, Category.assoc, hfr, Category.comp_id]
    have hcomp_zero : d.i ≫ (q ≫ e.p) = 0 := by
      rw [← Category.assoc, hq_i, e.zero]
    obtain ⟨hcolim⟩ := QuillenExactCategory.isCokernel_of_conflation d.conflation
    let h : X ⟶ B := hcolim.desc (CokernelCofork.ofπ (q ≫ e.p) hcomp_zero)
    have hh : d.p ≫ h = q ≫ e.p :=
      hcolim.fac (CokernelCofork.ofπ (q ≫ e.p) hcomp_zero) WalkingParallelPair.one
    refine ⟨h, ?_⟩
    change ext1PullbackMap h (ofExtension e.toYonedaExtension) = ofExtension d.toYonedaExtension
    rw [ext1PullbackMap_ofExtension]
    refine (ofExtension_eq_ofExtension_iff_iso _ _).mpr ⟨?_⟩
    let dpb := e.pullbackData h
    let φ : d.middle ⟶ (e.pullback h).middle := dpb.isPullback.lift q d.p hh.symm
    refine (ShortExactExtension.isoOfHom φ ?_ (dpb.isPullback.lift_snd _ _ _)).symm
    apply dpb.isPullback.hom_ext
    · dsimp [φ]
      rw [Category.assoc, dpb.isPullback.lift_fst, hq_i, dpb.i_map]
    · dsimp [φ]
      rw [Category.assoc, dpb.isPullback.lift_snd, d.zero, (e.pullback h).zero]
  · rintro ⟨h, hh⟩
    have hiso : Nonempty (ShortExactExtension.Iso (e.pullback h) d) := by
      rw [← ofExtension_eq_ofExtension_iff_iso]
      simpa [covConnectingZero] using hh
    obtain ⟨iso⟩ := hiso
    have hpo_iso : ShortExactExtension.Iso ((e.pullback h).pushout e.i) (d.pushout e.i) :=
      ShortExactExtension.pushout_iso iso e.i
    let dpb := e.pullbackData h
    let dpo := (e.pullback h).pushoutData e.i
    have hcomm : (e.pullback h).i ≫ dpb.middleMap = e.i ≫ 𝟙 e.middle := by
      rw [dpb.i_map, Category.comp_id]
    let r : ((e.pullback h).pushout e.i).middle ⟶ e.middle :=
      dpo.isPushout.desc dpb.middleMap (𝟙 e.middle) hcomm
    have hr : ((e.pullback h).pushout e.i).i ≫ r = 𝟙 e.middle := dpo.isPushout.inr_desc _ _ _
    have hinv_i : (d.pushout e.i).i ≫ hpo_iso.middleIso.inv = ((e.pullback h).pushout e.i).i :=
      hpo_iso.symm.i_hom
    refine ⟨(d.pushout e.i).splittingOfRetraction (hpo_iso.middleIso.inv ≫ r) ?_⟩
    rw [← Category.assoc, hinv_i, hr]

/-- Exactness at `Ext¹(X, B)`: `ker (covExt1Map_p e X) = im (covExt1Map_i e X)`. -/
theorem covLongExact_exact_ext1_B {A B : C} (e : ShortExactExtension B A) (X : C)
    (x : YonedaExt X e.middle 1) :
    covExt1Map_p e X x = 0 ↔ ∃ y : YonedaExt X A 1, covExt1Map_i e X y = x := by
  constructor
  · intro hx
    obtain ⟨d, rfl⟩ := exists_shortExactExtension_of_ext1 x
    change ext1PushoutMap e.p (ofExtension d.toYonedaExtension) = 0 at hx
    rw [ext1PushoutMap_ofExtension, ofExtension_eq_zero_iff_splitting] at hx
    obtain ⟨s⟩ := hx
    let dpo := d.pushoutData e.p
    let P := (d.pushout e.p).middle
    let q : d.middle ⟶ P := dpo.middleMap
    have hcomp_infl :=
      QuillenExactCategory.inflation_comp e.inflation_i d.inflation_i
    have hq_zero : (e.i ≫ d.i) ≫ q = 0 := by
      dsimp [q]
      rw [Category.assoc, ← dpo.i_map, ← Category.assoc, e.zero, zero_comp]
    have hepi_ep : Epi e.p := QuillenExactCategory.epi_of_conflation e.conflation
    obtain ⟨hcolim_e⟩ := QuillenExactCategory.isCokernel_of_conflation e.conflation
    have hcolim_q : IsColimit (CokernelCofork.ofπ q hq_zero) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} t ht => by
          have ht' : e.i ≫ (d.i ≫ t) = 0 := by rw [← Category.assoc]; exact ht
          let u : B ⟶ W := hcolim_e.desc (CokernelCofork.ofπ (d.i ≫ t) ht')
          have hu : e.p ≫ u = d.i ≫ t :=
            hcolim_e.fac (CokernelCofork.ofπ (d.i ≫ t) ht') WalkingParallelPair.one
          exact dpo.isPushout.desc t u hu.symm)
        (fun {W} t ht => dpo.isPushout.inl_desc _ _ _)
        (fun {W} t ht m hm => by
          apply dpo.isPushout.hom_ext
          · rw [hm, dpo.isPushout.inl_desc]
          · dsimp only
            rw [dpo.isPushout.inr_desc, ← cancel_epi e.p, ← Category.assoc, dpo.i_map,
              Category.assoc, hm]
            have hfac : e.p ≫ hcolim_e.desc (CokernelCofork.ofπ (d.i ≫ t)
                (by rw [← Category.assoc]; exact ht)) = d.i ≫ t :=
              hcolim_e.fac _ WalkingParallelPair.one
            exact hfac.symm)
    obtain ⟨Q, q', hzero', hconf'⟩ := hcomp_infl
    obtain ⟨hcolim_q'⟩ := QuillenExactCategory.isCokernel_of_conflation hconf'
    let isoQP : Q ≅ P := hcolim_q'.coconePointUniqueUpToIso hcolim_q
    have hq_fac : q' ≫ isoQP.hom = q :=
      hcolim_q'.comp_coconePointUniqueUpToIso_hom hcolim_q WalkingParallelPair.one
    let scM : ShortComplex C := ShortComplex.mk (e.i ≫ d.i) q hq_zero
    have hconfM : QuillenExactCategory.Conflation scM := by
      let scIso : ShortComplex.mk (e.i ≫ d.i) q' hzero' ≅ scM :=
        ShortComplex.isoMk (CategoryTheory.Iso.refl A) (CategoryTheory.Iso.refl d.middle) isoQP
          (by simp [scM]) (by simpa [scM] using hq_fac.symm)
      exact QuillenExactCategory.conflation_iso_transport scIso hconf'
    let extM : ShortExactExtension P A :=
      { middle := d.middle, i := e.i ≫ d.i, p := q, zero := hq_zero, conflation := hconfM }
    let sec : X ⟶ P := s.s
    have hsec : sec ≫ (d.pushout e.p).p = 𝟙 X := s.s_g
    let dA : ShortExactExtension X A := extM.pullback sec
    let dpb := extM.pullbackData sec
    let dpoA := dA.pushoutData e.i
    have hcommA : dA.i ≫ dpb.middleMap = e.i ≫ d.i := dpb.i_map
    let φ : (dA.pushout e.i).middle ⟶ d.middle :=
      dpoA.isPushout.desc dpb.middleMap d.i hcommA
    have hφ_p : φ ≫ d.p = (dA.pushout e.i).p := by
      apply dpoA.isPushout.hom_ext
      · dsimp [φ]
        rw [← Category.assoc, dpoA.isPushout.inl_desc, dpoA.map_p,
          ← dpo.map_p, ← Category.assoc]
        change (dpb.middleMap ≫ extM.p) ≫ (d.pushout e.p).p = dA.p
        rw [dpb.map_p, Category.assoc, hsec, Category.comp_id]
      · dsimp [φ]
        rw [← Category.assoc, dpoA.isPushout.inr_desc, d.zero, (dA.pushout e.i).zero]
    refine ⟨ofExtension dA.toYonedaExtension, ?_⟩
    change ext1PushoutMap e.i (ofExtension dA.toYonedaExtension) = ofExtension d.toYonedaExtension
    rw [ext1PushoutMap_ofExtension]
    exact (ofExtension_eq_ofExtension_iff_iso _ _).mpr
      ⟨ShortExactExtension.isoOfHom φ (dpoA.isPushout.inr_desc _ _ _) hφ_p⟩
  · rintro ⟨y, rfl⟩
    change ext1PushoutMap e.p (ext1PushoutMap e.i y) = 0
    rw [← ext1PushoutMap_comp, e.zero, ext1PushoutMap_zero]

/-- Contravariant `Hom(C, Y) →+ Hom(B, Y)` induced by `e.p : B ⟶ C`. -/
def contraHomMap_p {A B : C} (e : ShortExactExtension B A) (Y : C) :
    (B ⟶ Y) →+ (e.middle ⟶ Y) where
  toFun f := e.p ≫ f
  map_zero' := comp_zero
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

/-- Contravariant `Hom(B, Y) →+ Hom(A, Y)` induced by `e.i : A ⟶ B`. -/
def contraHomMap_i {A B : C} (e : ShortExactExtension B A) (Y : C) :
    (e.middle ⟶ Y) →+ (A ⟶ Y) where
  toFun g := e.i ≫ g
  map_zero' := comp_zero
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

/-- Contravariant connecting homomorphism `δ⁰ : Hom(A, Y) →+ Ext¹(C, Y)` given by pushout
of `e : 0 ⟶ A ⟶ B ⟶ C ⟶ 0`. -/
noncomputable def contraConnectingZero {A B : C} (e : ShortExactExtension B A) (Y : C) :
    (A ⟶ Y) →+ YonedaExt B Y 1 where
  toFun h := ext1PushoutMap h (ofExtension e.toYonedaExtension)
  map_zero' := ext1PushoutMap_zero _
  map_add' f g := ext1PushoutMap_add f g _

/-- Contravariant `Ext¹(C, Y) →+ Ext¹(B, Y)` induced by `e.p`. -/
noncomputable def contraExt1Map_p {A B : C} (e : ShortExactExtension B A) (Y : C) :
    YonedaExt B Y 1 →+ YonedaExt e.middle Y 1 :=
  ext1PullbackMap e.p

/-- Contravariant `Ext¹(B, Y) →+ Ext¹(A, Y)` induced by `e.i`. -/
noncomputable def contraExt1Map_i {A B : C} (e : ShortExactExtension B A) (Y : C) :
    YonedaExt e.middle Y 1 →+ YonedaExt A Y 1 :=
  ext1PullbackMap e.i

/-- Contravariant exactness at `Hom(C, Y)`: `contraHomMap_p e Y` is injective. -/
theorem contraLongExact_exact_hom_C {A B : C} (e : ShortExactExtension B A) (Y : C)
    {f : B ⟶ Y} (hf : contraHomMap_p e Y f = 0) : f = 0 := by
  haveI : Epi e.p := QuillenExactCategory.epi_of_conflation e.conflation
  rw [← cancel_epi e.p, comp_zero]
  exact hf

/-- Contravariant exactness at `Hom(B, Y)`: `ker (contraHomMap_i e Y) = im (contraHomMap_p e Y)`. -/
theorem contraLongExact_exact_hom_B {A B : C} (e : ShortExactExtension B A) (Y : C)
    (g : e.middle ⟶ Y) :
    contraHomMap_i e Y g = 0 ↔ ∃ f : B ⟶ Y, contraHomMap_p e Y f = g := by
  constructor
  · intro hg
    obtain ⟨hcolim⟩ := QuillenExactCategory.isCokernel_of_conflation e.conflation
    obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' hcolim g hg
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    change e.i ≫ e.p ≫ f = 0
    rw [← Category.assoc, e.zero, zero_comp]

/-- Contravariant exactness at `Hom(A, Y)`: `ker (contraConnectingZero e Y) = im (contraHomMap_i e Y)`. -/
theorem contraLongExact_exact_hom_A {A B : C} (e : ShortExactExtension B A) (Y : C)
    (h : A ⟶ Y) :
    contraConnectingZero e Y h = 0 ↔ ∃ g : e.middle ⟶ Y, contraHomMap_i e Y g = h := by
  change ext1PushoutMap h (ofExtension e.toYonedaExtension) = 0 ↔ _
  rw [ext1PushoutMap_ofExtension, ofExtension_eq_zero_iff_splitting]
  let dpo := e.pushoutData h
  constructor
  · rintro ⟨s⟩
    refine ⟨dpo.middleMap ≫ s.r, ?_⟩
    have hfr : (e.pushout h).i ≫ (s.r : (e.pushout h).middle ⟶ Y) = 𝟙 Y := s.f_r
    change e.i ≫ dpo.middleMap ≫ s.r = h
    rw [← Category.assoc, ← dpo.i_map, Category.assoc, hfr, Category.comp_id]
  · rintro ⟨g, hg⟩
    have hcomm : e.i ≫ g = h ≫ 𝟙 Y := by rw [Category.comp_id]; exact hg
    let ret : (e.pushout h).middle ⟶ Y := dpo.isPushout.desc g (𝟙 Y) hcomm
    exact ⟨(e.pushout h).splittingOfRetraction ret (dpo.isPushout.inr_desc _ _ _)⟩

/-- Contravariant exactness at `Ext¹(C, Y)`: `ker (contraExt1Map_p e Y) = im (contraConnectingZero e Y)`. -/
theorem contraLongExact_exact_ext1_C {A B : C} (e : ShortExactExtension B A) (Y : C)
    (x : YonedaExt B Y 1) :
    contraExt1Map_p e Y x = 0 ↔ ∃ h : A ⟶ Y, contraConnectingZero e Y h = x := by
  obtain ⟨d, rfl⟩ := exists_shortExactExtension_of_ext1 x
  change ext1PullbackMap e.p (ofExtension d.toYonedaExtension) = 0 ↔ _
  rw [ext1PullbackMap_ofExtension, ofExtension_eq_zero_iff_splitting]
  constructor
  · rintro ⟨s⟩
    let dpb := d.pullbackData e.p
    let q : e.middle ⟶ d.middle := s.s ≫ dpb.middleMap
    have hq_p : q ≫ d.p = e.p := by
      dsimp [q]
      rw [Category.assoc, dpb.map_p, ← Category.assoc,
        show s.s ≫ (d.pullback e.p).p = 𝟙 e.middle from s.s_g, Category.id_comp]
    have hcomp_zero : (e.i ≫ q) ≫ d.p = 0 := by
      rw [Category.assoc, hq_p, e.zero]
    obtain ⟨hlim⟩ := QuillenExactCategory.isKernel_of_conflation d.conflation
    let h : A ⟶ Y := hlim.lift (KernelFork.ofι (e.i ≫ q) hcomp_zero)
    have hh : h ≫ d.i = e.i ≫ q :=
      hlim.fac (KernelFork.ofι (e.i ≫ q) hcomp_zero) WalkingParallelPair.zero
    refine ⟨h, ?_⟩
    change ext1PushoutMap h (ofExtension e.toYonedaExtension) = ofExtension d.toYonedaExtension
    rw [ext1PushoutMap_ofExtension]
    refine (ofExtension_eq_ofExtension_iff_iso _ _).mpr ⟨?_⟩
    let dpo := e.pushoutData h
    let φ : (e.pushout h).middle ⟶ d.middle := dpo.isPushout.desc q d.i hh.symm
    refine ShortExactExtension.isoOfHom φ (dpo.isPushout.inr_desc _ _ _) ?_
    apply dpo.isPushout.hom_ext
    · dsimp [φ]
      rw [← Category.assoc, dpo.isPushout.inl_desc, hq_p, dpo.map_p]
    · dsimp [φ]
      rw [← Category.assoc, dpo.isPushout.inr_desc, d.zero, (e.pushout h).zero]
  · rintro ⟨h, hh⟩
    have hiso : Nonempty (ShortExactExtension.Iso (e.pushout h) d) := by
      rw [← ofExtension_eq_ofExtension_iff_iso]
      simpa [contraConnectingZero] using hh
    obtain ⟨iso⟩ := hiso
    have hpb_iso : ShortExactExtension.Iso ((e.pushout h).pullback e.p) (d.pullback e.p) :=
      ShortExactExtension.pullback_iso iso e.p
    let dpo := e.pushoutData h
    let dpb := (e.pushout h).pullbackData e.p
    have hcomm : dpo.middleMap ≫ (e.pushout h).p = 𝟙 e.middle ≫ e.p := by
      rw [dpo.map_p, Category.id_comp]
    let sec : e.middle ⟶ ((e.pushout h).pullback e.p).middle :=
      dpb.isPullback.lift dpo.middleMap (𝟙 e.middle) hcomm
    have hsec : sec ≫ ((e.pushout h).pullback e.p).p = 𝟙 e.middle := dpb.isPullback.lift_snd _ _ _
    refine ⟨(d.pullback e.p).splittingOfSection (sec ≫ hpb_iso.middleIso.hom) ?_⟩
    rw [Category.assoc, hpb_iso.hom_p, hsec]

/-- Contravariant exactness at `Ext¹(B, Y)`: `ker (contraExt1Map_i e Y) = im (contraExt1Map_p e Y)`. -/
theorem contraLongExact_exact_ext1_B {A B : C} (e : ShortExactExtension B A) (Y : C)
    (x : YonedaExt e.middle Y 1) :
    contraExt1Map_i e Y x = 0 ↔ ∃ y : YonedaExt B Y 1, contraExt1Map_p e Y y = x := by
  constructor
  · intro hx
    obtain ⟨d, rfl⟩ := exists_shortExactExtension_of_ext1 x
    change ext1PullbackMap e.i (ofExtension d.toYonedaExtension) = 0 at hx
    rw [ext1PullbackMap_ofExtension, ofExtension_eq_zero_iff_splitting] at hx
    obtain ⟨s⟩ := hx
    let dpb := d.pullbackData e.i
    let P := (d.pullback e.i).middle
    let q : P ⟶ d.middle := dpb.middleMap
    have hcomp_defl :=
      QuillenExactCategory.deflation_comp d.deflation_p e.deflation_p
    have hq_zero : q ≫ (d.p ≫ e.p) = 0 := by
      rw [← Category.assoc, dpb.map_p, Category.assoc, e.zero, comp_zero]
    have hmono_ei : Mono e.i := QuillenExactCategory.mono_of_conflation e.conflation
    obtain ⟨hlim_e⟩ := QuillenExactCategory.isKernel_of_conflation e.conflation
    have hlim_q : IsLimit (KernelFork.ofι q hq_zero) :=
      KernelFork.IsLimit.ofι _ _
        (fun {W} t ht => by
          have ht' : (t ≫ d.p) ≫ e.p = 0 := by rw [Category.assoc]; exact ht
          let u : W ⟶ A := hlim_e.lift (KernelFork.ofι (t ≫ d.p) ht')
          have hu : u ≫ e.i = t ≫ d.p :=
            hlim_e.fac (KernelFork.ofι (t ≫ d.p) ht') WalkingParallelPair.zero
          exact dpb.isPullback.lift t u hu.symm)
        (fun {W} t ht => dpb.isPullback.lift_fst _ _ _)
        (fun {W} t ht m hm => by
          apply dpb.isPullback.hom_ext
          · rw [hm, dpb.isPullback.lift_fst]
          · dsimp only
            rw [dpb.isPullback.lift_snd, ← cancel_mono e.i, Category.assoc, ← dpb.map_p,
              ← Category.assoc, hm]
            have hfac : hlim_e.lift (KernelFork.ofι (t ≫ d.p)
                (by rw [Category.assoc]; exact ht)) ≫ e.i = t ≫ d.p :=
              hlim_e.fac _ WalkingParallelPair.zero
            exact hfac.symm)
    obtain ⟨K, k', hzero', hconf'⟩ := hcomp_defl
    obtain ⟨hlim_k'⟩ := QuillenExactCategory.isKernel_of_conflation hconf'
    let isoKP : K ≅ P := hlim_k'.conePointUniqueUpToIso hlim_q
    have hq_fac : isoKP.hom ≫ q = k' :=
      hlim_k'.conePointUniqueUpToIso_hom_comp hlim_q WalkingParallelPair.zero
    let scM : ShortComplex C := ShortComplex.mk q (d.p ≫ e.p) hq_zero
    have hconfM : QuillenExactCategory.Conflation scM := by
      let scIso : ShortComplex.mk k' (d.p ≫ e.p) hzero' ≅ scM :=
        ShortComplex.isoMk isoKP (CategoryTheory.Iso.refl d.middle) (CategoryTheory.Iso.refl B)
          (by simpa [scM] using hq_fac)
          (by simp [scM])
      exact QuillenExactCategory.conflation_iso_transport scIso hconf'
    let extM : ShortExactExtension B P :=
      { middle := d.middle, i := q, p := d.p ≫ e.p, zero := hq_zero, conflation := hconfM }
    let ret : P ⟶ Y := s.r
    have hret : (d.pullback e.i).i ≫ ret = 𝟙 Y := s.f_r
    let dC : ShortExactExtension B Y := extM.pushout ret
    let dpo := extM.pushoutData ret
    let dpbC := dC.pullbackData e.p
    have hcommC : dpo.middleMap ≫ dC.p = d.p ≫ e.p := dpo.map_p
    let φ : d.middle ⟶ (dC.pullback e.p).middle :=
      dpbC.isPullback.lift dpo.middleMap d.p hcommC
    have hφ_i : d.i ≫ φ = (dC.pullback e.p).i := by
      apply dpbC.isPullback.hom_ext
      · dsimp [φ]
        rw [Category.assoc, dpbC.isPullback.lift_fst, dpbC.i_map, ← dpb.i_map, Category.assoc]
        change (d.pullback e.i).i ≫ (extM.i ≫ dpo.middleMap) = dC.i
        rw [← dpo.i_map, ← Category.assoc, hret, Category.id_comp]
      · dsimp [φ]
        rw [Category.assoc, dpbC.isPullback.lift_snd, d.zero, (dC.pullback e.p).zero]
    refine ⟨ofExtension dC.toYonedaExtension, ?_⟩
    change ext1PullbackMap e.p (ofExtension dC.toYonedaExtension) = ofExtension d.toYonedaExtension
    rw [ext1PullbackMap_ofExtension]
    exact (ofExtension_eq_ofExtension_iff_iso _ _).mpr
      ⟨(ShortExactExtension.isoOfHom φ hφ_i (dpbC.isPullback.lift_snd _ _ _)).symm⟩
  · rintro ⟨y, rfl⟩
    change ext1PullbackMap e.i (ext1PullbackMap e.p y) = 0
    rw [← ext1PullbackMap_comp, e.zero, ext1PullbackMap_zero]

/-- Higher contravariant connecting homomorphism `δⁿ : Extⁿ(A, Y) →+ Extⁿ⁺¹(C, Y)` (`n ≥ 1`)
given by left Yoneda splice with `e : 0 ⟶ A ⟶ B ⟶ C ⟶ 0`. -/
noncomputable def contraConnecting {A B : C} (e : ShortExactExtension B A) (Y : C) (n : ℕ) :
    YonedaExt A Y (n + 1) →+ YonedaExt B Y ((n + 1) + 1) :=
  leftProductByExtension e n

end LongExactSequence

section MetrizableHigherProperties

/-- Composing a Yoneda extension tail with the identity morphism is the identity. -/
theorem composeTailHom_id_eq {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [QuillenExactCategory C]
    {X Y : C} : {n : ℕ} → (a : YonedaExtension X Y (n + 1)) →
      YonedaExtension.composeTailHom (𝟙 Y) a = a
  | 0, YonedaExtension.cons e (YonedaExtension.ofHom f) => by
      simp [YonedaExtension.composeTailHom]
  | n + 1, YonedaExtension.cons e tail => by
      simp [YonedaExtension.composeTailHom, composeTailHom_id_eq tail]

/-- Composing a Yoneda extension tail respects morphism composition. -/
theorem composeTailHom_comp_eq {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [QuillenExactCategory C]
    {X Y Y' Y'' : C} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    {n : ℕ} → (a : YonedaExtension X Y (n + 1)) →
      YonedaExtension.composeTailHom (f ≫ g) a =
        YonedaExtension.composeTailHom g (YonedaExtension.composeTailHom f a)
  | 0, YonedaExtension.cons e (YonedaExtension.ofHom h) => by
      simp [YonedaExtension.composeTailHom, Category.assoc]
  | n + 1, YonedaExtension.cons e tail => by
      simp [YonedaExtension.composeTailHom, composeTailHom_comp_eq f g tail]

/-- Contravariant identity law for higher-degree `Extⁿ` on `MetrizableLCA`. -/
theorem pullbackHeadMap_metrizable_id {X Y : MetrizableLCA.{u}} (n : ℕ)
    (x : YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1)) :
    pullbackHeadMap_metrizable (Y := Y) (𝟙 X) n x = x := by
  induction x using QuotientAddGroup.induction_on with | H z =>
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact map_zero _
  | of a =>
      change pullbackHeadMap_metrizable (Y := Y) (𝟙 X) n (ofExtension a) = ofExtension a
      rw [pullbackHeadMap_metrizable_ofExtension]
      exact ofExtension_pullbackHeadId_eq a
  | neg a ih =>
      change pullbackHeadMap_metrizable (Y := Y) (𝟙 X) n (-QuotientAddGroup.mk _) =
        -QuotientAddGroup.mk _
      rw [map_neg, ih]
  | add a b iha ihb =>
      change pullbackHeadMap_metrizable (Y := Y) (𝟙 X) n
        (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) =
        QuotientAddGroup.mk _ + QuotientAddGroup.mk _
      rw [map_add, iha, ihb]

/-- Contravariant composition law for higher-degree `Extⁿ` on `MetrizableLCA`. -/
theorem pullbackHeadMap_metrizable_comp {X X' X'' Y : MetrizableLCA.{u}}
    (f : X' ⟶ X) (g : X'' ⟶ X') (n : ℕ)
    (x : YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1)) :
    pullbackHeadMap_metrizable (Y := Y) (g ≫ f) n x =
      pullbackHeadMap_metrizable (Y := Y) g n
        (pullbackHeadMap_metrizable (Y := Y) f n x) := by
  induction x using QuotientAddGroup.induction_on with | H z =>
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
      change pullbackHeadMap_metrizable (Y := Y) (g ≫ f) n (ofExtension a) =
        pullbackHeadMap_metrizable (Y := Y) g n
          (pullbackHeadMap_metrizable (Y := Y) f n (ofExtension a))
      rw [pullbackHeadMap_metrizable_ofExtension, pullbackHeadMap_metrizable_ofExtension,
        pullbackHeadMap_metrizable_ofExtension]
      cases a with
      | cons e tail =>
          apply ofExtension_eq_ofExtension_of_rel
          refine YonedaExtension.Rel.cons ?_ (YonedaExtension.Rel.refl tail)
          have h1 : ShortExactExtension.Iso (MetrizableLCA.shortExactExtensionPullback e (g ≫ f))
              (e.pullback (g ≫ f)) :=
            ShortExactExtension.PullbackData.iso
              (MetrizableLCA.shortExactExtensionPullbackData e (g ≫ f))
              (e.pullbackData (g ≫ f)) (ShortExactExtension.Iso.refl e)
          have h2 : ShortExactExtension.Iso (MetrizableLCA.shortExactExtensionPullback e f)
              (e.pullback f) :=
            ShortExactExtension.PullbackData.iso
              (MetrizableLCA.shortExactExtensionPullbackData e f)
              (e.pullbackData f) (ShortExactExtension.Iso.refl e)
          have h3 : ShortExactExtension.Iso
              (MetrizableLCA.shortExactExtensionPullback
                (MetrizableLCA.shortExactExtensionPullback e f) g)
              ((e.pullback f).pullback g) :=
            ShortExactExtension.PullbackData.iso
              (MetrizableLCA.shortExactExtensionPullbackData _ g)
              ((e.pullback f).pullbackData g) h2
          exact (h1.trans (e.pullback_comp_iso f g).symm).trans h3.symm
  | neg a ih =>
      change pullbackHeadMap_metrizable (Y := Y) (g ≫ f) n (-QuotientAddGroup.mk _) =
        pullbackHeadMap_metrizable (Y := Y) g n
          (pullbackHeadMap_metrizable (Y := Y) f n (-QuotientAddGroup.mk _))
      rw [map_neg, map_neg, map_neg, ih]
  | add a b iha ihb =>
      change pullbackHeadMap_metrizable (Y := Y) (g ≫ f) n
        (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) =
        pullbackHeadMap_metrizable (Y := Y) g n
          (pullbackHeadMap_metrizable (Y := Y) f n (QuotientAddGroup.mk _ + QuotientAddGroup.mk _))
      rw [map_add, map_add, map_add, iha, ihb]

/-- Additivity of higher-degree pullback action in the morphism variable on `MetrizableLCA`. -/
theorem pullbackHeadMap_metrizable_add {X X' Y : MetrizableLCA.{u}}
    (f g : X' ⟶ X) (n : ℕ)
    (x : YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1)) :
    pullbackHeadMap_metrizable (Y := Y) (f + g) n x =
      pullbackHeadMap_metrizable (Y := Y) f n x +
        pullbackHeadMap_metrizable (Y := Y) g n x := by
  induction x using QuotientAddGroup.induction_on with | H z =>
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
      change pullbackHeadMap_metrizable (Y := Y) (f + g) n (ofExtension a) =
        pullbackHeadMap_metrizable (Y := Y) f n (ofExtension a) +
          pullbackHeadMap_metrizable (Y := Y) g n (ofExtension a)
      rw [pullbackHeadMap_metrizable_ofExtension, pullbackHeadMap_metrizable_ofExtension,
        pullbackHeadMap_metrizable_ofExtension]
      cases n with
      | zero =>
          cases a with
          | cons e tail =>
              cases tail with
              | ofHom h =>
                  apply (ext1AddEquiv X' Y).injective
                  rw [map_add]
                  have heval : ∀ (k : X' ⟶ X),
                      ext1AddEquiv X' Y (ofExtension (YonedaExtension.cons
                        (MetrizableLCA.shortExactExtensionPullback e k)
                        (YonedaExtension.ofHom h))) =
                      Ext1Set.mk ((e.pullback k).pushout h) := fun k => by
                    have h1 : ext1AddEquiv X' Y (ofExtension (YonedaExtension.cons
                        (MetrizableLCA.shortExactExtensionPullback e k)
                        (YonedaExtension.ofHom h))) =
                      Ext1Set.mk ((MetrizableLCA.shortExactExtensionPullback e k).pushout h) :=
                      ext1FreeToSet_of (MetrizableLCA.shortExactExtensionPullback e k) h
                    rw [h1]
                    exact Ext1Set.sound (ShortExactExtension.pushout_iso
                      (ShortExactExtension.PullbackData.iso
                        (MetrizableLCA.shortExactExtensionPullbackData e k)
                        (e.pullbackData k) (ShortExactExtension.Iso.refl e)) h)
                  change ext1AddEquiv X' Y (ofExtension (YonedaExtension.cons
                      (MetrizableLCA.shortExactExtensionPullback e (f + g))
                      (YonedaExtension.ofHom h))) =
                    ext1AddEquiv X' Y (ofExtension (YonedaExtension.cons
                      (MetrizableLCA.shortExactExtensionPullback e f)
                      (YonedaExtension.ofHom h))) +
                    ext1AddEquiv X' Y (ofExtension (YonedaExtension.cons
                      (MetrizableLCA.shortExactExtensionPullback e g)
                      (YonedaExtension.ofHom h)))
                  rw [heval (f + g), heval f, heval g, ← Ext1Set.mk_baerSum]
                  exact Ext1Set.sound
                    ((ShortExactExtension.pushout_iso (e.pullback_add_iso f g) h).trans
                      (ShortExactExtension.pushout_baerSum_iso _ _ h))
      | succ m =>
          cases a with
          | cons e tail =>
              have hpb_f : ShortExactExtension.Iso
                  (MetrizableLCA.shortExactExtensionPullback e f) (e.pullback f) :=
                ShortExactExtension.PullbackData.iso
                  (MetrizableLCA.shortExactExtensionPullbackData e f)
                  (e.pullbackData f) (ShortExactExtension.Iso.refl e)
              have hpb_g : ShortExactExtension.Iso
                  (MetrizableLCA.shortExactExtensionPullback e g) (e.pullback g) :=
                ShortExactExtension.PullbackData.iso
                  (MetrizableLCA.shortExactExtensionPullbackData e g)
                  (e.pullbackData g) (ShortExactExtension.Iso.refl e)
              have hpb_fg : ShortExactExtension.Iso
                  (MetrizableLCA.shortExactExtensionPullback e (f + g))
                  ((e.pullback f).baerSum (e.pullback g)) :=
                (ShortExactExtension.PullbackData.iso
                  (MetrizableLCA.shortExactExtensionPullbackData e (f + g))
                  (e.pullbackData (f + g)) (ShortExactExtension.Iso.refl e)).trans
                  (e.pullback_add_iso f g)
              have hsum_eq : ofExtension (YonedaExtension.cons
                  (MetrizableLCA.shortExactExtensionPullback e (f + g)) tail) =
                ofExtension (YonedaExtension.cons
                  ((e.pullback f).baerSum (e.pullback g)) tail) :=
                ofExtension_eq_ofExtension_of_rel
                  (YonedaExtension.Rel.cons hpb_fg (YonedaExtension.Rel.refl tail))
              have hf_eq : ofExtension (YonedaExtension.cons
                  (MetrizableLCA.shortExactExtensionPullback e f) tail) =
                ofExtension (YonedaExtension.cons (e.pullback f) tail) :=
                ofExtension_eq_ofExtension_of_rel
                  (YonedaExtension.Rel.cons hpb_f (YonedaExtension.Rel.refl tail))
              have hg_eq : ofExtension (YonedaExtension.cons
                  (MetrizableLCA.shortExactExtensionPullback e g) tail) =
                ofExtension (YonedaExtension.cons (e.pullback g) tail) :=
                ofExtension_eq_ofExtension_of_rel
                  (YonedaExtension.Rel.cons hpb_g (YonedaExtension.Rel.refl tail))
              change ofExtension (YonedaExtension.cons
                  (MetrizableLCA.shortExactExtensionPullback e (f + g)) tail) =
                ofExtension (YonedaExtension.cons
                  (MetrizableLCA.shortExactExtensionPullback e f) tail) +
                ofExtension (YonedaExtension.cons
                  (MetrizableLCA.shortExactExtensionPullback e g) tail)
              rw [hsum_eq, hf_eq, hg_eq]
              have hbaer : YonedaRelGenerator X' Y (m + 1)
                  (FreeAbelianGroup.of (YonedaExtension.cons
                      ((e.pullback f).baerSum (e.pullback g)) tail) -
                    FreeAbelianGroup.of (YonedaExtension.cons (e.pullback f) tail) -
                    FreeAbelianGroup.of (YonedaExtension.cons (e.pullback g) tail)) :=
                YonedaRelGenerator.baerChain
                  (YonedaExtension.BaerSumData.head
                    ((e.pullback f).baerSumData (e.pullback g)) tail)
              have h0 : ofExtension (YonedaExtension.cons
                    ((e.pullback f).baerSum (e.pullback g)) tail) -
                  ofExtension (YonedaExtension.cons (e.pullback f) tail) -
                  ofExtension (YonedaExtension.cons (e.pullback g) tail) = 0 := by
                have := (QuotientAddGroup.eq_zero_iff _).mpr hbaer.mem_relationSubgroup
                simpa [ofExtension, map_sub] using this
              exact sub_eq_zero.mp (by rw [sub_sub] at h0; exact h0)
  | neg a ih =>
      change pullbackHeadMap_metrizable (Y := Y) (f + g) n (-QuotientAddGroup.mk _) =
        pullbackHeadMap_metrizable (Y := Y) f n (-QuotientAddGroup.mk _) +
          pullbackHeadMap_metrizable (Y := Y) g n (-QuotientAddGroup.mk _)
      rw [map_neg, map_neg, map_neg, ih, neg_add]
  | add a b iha ihb =>
      change pullbackHeadMap_metrizable (Y := Y) (f + g) n
        (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) =
        pullbackHeadMap_metrizable (Y := Y) f n (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) +
          pullbackHeadMap_metrizable (Y := Y) g n (QuotientAddGroup.mk _ + QuotientAddGroup.mk _)
      rw [map_add, map_add, map_add, iha, ihb]
      abel

/-- Covariant identity law for higher-degree `Extⁿ` on `MetrizableLCA`. -/
theorem composeTailHomMap_metrizable_id {X Y : MetrizableLCA.{u}} (n : ℕ)
    (x : YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1)) :
    composeTailHomMap_metrizable (X := X) (𝟙 Y) n x = x := by
  induction x using QuotientAddGroup.induction_on with | H z =>
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact map_zero _
  | of a =>
      change composeTailHomMap_metrizable (X := X) (𝟙 Y) n (ofExtension a) = ofExtension a
      rw [composeTailHomMap_metrizable_ofExtension, composeTailHom_id_eq]
  | neg a ih =>
      change composeTailHomMap_metrizable (X := X) (𝟙 Y) n (-QuotientAddGroup.mk _) =
        -QuotientAddGroup.mk _
      rw [map_neg, ih]
  | add a b iha ihb =>
      change composeTailHomMap_metrizable (X := X) (𝟙 Y) n
        (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) =
        QuotientAddGroup.mk _ + QuotientAddGroup.mk _
      rw [map_add, iha, ihb]

/-- Covariant composition law for higher-degree `Extⁿ` on `MetrizableLCA`. -/
theorem composeTailHomMap_metrizable_comp {X Y Y' Y'' : MetrizableLCA.{u}}
    (f : Y ⟶ Y') (g : Y' ⟶ Y'') (n : ℕ)
    (x : YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1)) :
    composeTailHomMap_metrizable (X := X) (f ≫ g) n x =
      composeTailHomMap_metrizable (X := X) g n
        (composeTailHomMap_metrizable (X := X) f n x) := by
  induction x using QuotientAddGroup.induction_on with | H z =>
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
      change composeTailHomMap_metrizable (X := X) (f ≫ g) n (ofExtension a) =
        composeTailHomMap_metrizable (X := X) g n
          (composeTailHomMap_metrizable (X := X) f n (ofExtension a))
      rw [composeTailHomMap_metrizable_ofExtension, composeTailHomMap_metrizable_ofExtension,
        composeTailHomMap_metrizable_ofExtension, composeTailHom_comp_eq]
  | neg a ih =>
      change composeTailHomMap_metrizable (X := X) (f ≫ g) n (-QuotientAddGroup.mk _) =
        composeTailHomMap_metrizable (X := X) g n
          (composeTailHomMap_metrizable (X := X) f n (-QuotientAddGroup.mk _))
      rw [map_neg, map_neg, map_neg, ih]
  | add a b iha ihb =>
      change composeTailHomMap_metrizable (X := X) (f ≫ g) n
        (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) =
        composeTailHomMap_metrizable (X := X) g n
          (composeTailHomMap_metrizable (X := X) f n
            (QuotientAddGroup.mk _ + QuotientAddGroup.mk _))
      rw [map_add, map_add, map_add, iha, ihb]

/-- Additivity of higher-degree covariant tail action in the morphism variable on `MetrizableLCA`. -/
theorem composeTailHomMap_metrizable_add :
    (n : ℕ) → {X Y Y' : MetrizableLCA.{u}} → (f g : Y ⟶ Y') →
    (x : YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1)) →
    composeTailHomMap_metrizable (X := X) (f + g) n x =
      composeTailHomMap_metrizable (X := X) f n x +
        composeTailHomMap_metrizable (X := X) g n x
  | 0, X, Y, Y', f, g, x => by
      induction x using QuotientAddGroup.induction_on with | H z =>
      induction z using FreeAbelianGroup.induction_on with
      | zero => simp
      | of a =>
          cases a with
          | cons e tail =>
              cases tail with
              | ofHom h =>
                  change ofExtension (YonedaExtension.cons e (YonedaExtension.ofHom (h ≫ (f + g)))) =
                    ofExtension (YonedaExtension.cons e (YonedaExtension.ofHom (h ≫ f))) +
                      ofExtension (YonedaExtension.cons e (YonedaExtension.ofHom (h ≫ g)))
                  apply (ext1AddEquiv X Y').injective
                  rw [map_add]
                  have heval : ∀ (k : _ ⟶ Y'),
                      ext1AddEquiv X Y' (ofExtension (YonedaExtension.cons e
                        (YonedaExtension.ofHom k))) = Ext1Set.mk (e.pushout k) := fun k => by
                    exact ext1FreeToSet_of e k
                  rw [heval, heval, heval, Preadditive.comp_add, ← Ext1Set.mk_baerSum]
                  exact Ext1Set.sound (e.pushout_add_iso (h ≫ f) (h ≫ g))
      | neg a ih =>
          change composeTailHomMap_metrizable (X := X) (f + g) 0 (-QuotientAddGroup.mk _) =
            composeTailHomMap_metrizable (X := X) f 0 (-QuotientAddGroup.mk _) +
              composeTailHomMap_metrizable (X := X) g 0 (-QuotientAddGroup.mk _)
          rw [map_neg, map_neg, map_neg, ih, neg_add]
      | add a b iha ihb =>
          change composeTailHomMap_metrizable (X := X) (f + g) 0
            (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) =
            composeTailHomMap_metrizable (X := X) f 0 (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) +
              composeTailHomMap_metrizable (X := X) g 0 (QuotientAddGroup.mk _ + QuotientAddGroup.mk _)
          rw [map_add, map_add, map_add, iha, ihb]
          abel
  | n + 1, X, Y, Y', f, g, x => by
      induction x using QuotientAddGroup.induction_on with | H z =>
      induction z using FreeAbelianGroup.induction_on with
      | zero => simp
      | of a =>
          cases a with
          | cons e tail =>
              have hstep : ∀ (k : Y ⟶ Y'),
                  composeTailHomMap_metrizable (X := X) k (n + 1)
                    (ofExtension (YonedaExtension.cons e tail)) =
                  leftProductByExtension e n
                    (composeTailHomMap_metrizable k n (ofExtension tail)) := fun _ => rfl
              change composeTailHomMap_metrizable (X := X) (f + g) (n + 1)
                (ofExtension (YonedaExtension.cons e tail)) =
                composeTailHomMap_metrizable (X := X) f (n + 1)
                  (ofExtension (YonedaExtension.cons e tail)) +
                composeTailHomMap_metrizable (X := X) g (n + 1)
                  (ofExtension (YonedaExtension.cons e tail))
              rw [hstep (f + g), hstep f, hstep g,
                composeTailHomMap_metrizable_add n f g (ofExtension tail), map_add]
      | neg a ih =>
          change composeTailHomMap_metrizable (X := X) (f + g) (n + 1) (-QuotientAddGroup.mk _) =
            composeTailHomMap_metrizable (X := X) f (n + 1) (-QuotientAddGroup.mk _) +
              composeTailHomMap_metrizable (X := X) g (n + 1) (-QuotientAddGroup.mk _)
          rw [map_neg, map_neg, map_neg, ih, neg_add]
      | add a b iha ihb =>
          change composeTailHomMap_metrizable (X := X) (f + g) (n + 1)
            (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) =
            composeTailHomMap_metrizable (X := X) f (n + 1)
              (QuotientAddGroup.mk _ + QuotientAddGroup.mk _) +
              composeTailHomMap_metrizable (X := X) g (n + 1)
                (QuotientAddGroup.mk _ + QuotientAddGroup.mk _)
          rw [map_add, map_add, map_add, iha, ihb]
          abel

/-- Bifunctoriality in all positive degrees: head pullback and tail composition commute. -/
theorem pullbackHeadMap_composeTailHomMap_comm {X X' Y Y' : MetrizableLCA.{u}}
    (f : X' ⟶ X) (g : Y ⟶ Y') (n : ℕ)
    (x : YonedaExt (C := MetrizableLCA.{u}) X Y (n + 1)) :
    composeTailHomMap_metrizable (X := X') g n (pullbackHeadMap_metrizable (Y := Y) f n x) =
      pullbackHeadMap_metrizable (Y := Y') f n (composeTailHomMap_metrizable (X := X) g n x) := by
  induction x using QuotientAddGroup.induction_on with | H z =>
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
      change composeTailHomMap_metrizable (X := X') g n
          (pullbackHeadMap_metrizable (Y := Y) f n (ofExtension a)) =
        pullbackHeadMap_metrizable (Y := Y') f n
          (composeTailHomMap_metrizable (X := X) g n (ofExtension a))
      rw [pullbackHeadMap_metrizable_ofExtension, composeTailHomMap_metrizable_ofExtension,
        composeTailHomMap_metrizable_ofExtension, pullbackHeadMap_metrizable_ofExtension]
      cases a with
      | cons e tail =>
          cases tail with
          | ofHom h => rfl
          | cons e' tail' => rfl
  | neg a ih =>
      change composeTailHomMap_metrizable (X := X') g n
          (pullbackHeadMap_metrizable (Y := Y) f n (-QuotientAddGroup.mk _)) =
        pullbackHeadMap_metrizable (Y := Y') f n
          (composeTailHomMap_metrizable (X := X) g n (-QuotientAddGroup.mk _))
      rw [map_neg, map_neg, map_neg, map_neg, ih]
  | add a b iha ihb =>
      change composeTailHomMap_metrizable (X := X') g n
          (pullbackHeadMap_metrizable (Y := Y) f n (QuotientAddGroup.mk _ + QuotientAddGroup.mk _)) =
        pullbackHeadMap_metrizable (Y := Y') f n
          (composeTailHomMap_metrizable (X := X) g n (QuotientAddGroup.mk _ + QuotientAddGroup.mk _))
      rw [map_add, map_add, map_add, map_add, iha, ihb]

/-- Additive equivalence transporting `YonedaExt` along an equality of degrees. -/
noncomputable def degCast {X Y : MetrizableLCA.{u}} {a b : ℕ} (h : a = b) :
    YonedaExt (C := MetrizableLCA.{u}) X Y a ≃+
      YonedaExt (C := MetrizableLCA.{u}) X Y b := by
  subst h
  exact AddEquiv.refl _

lemma degCast_symm_cancel {X Y : MetrizableLCA.{u}} {a b : ℕ} (h : a = b)
    (z : YonedaExt (C := MetrizableLCA.{u}) X Y b) :
    degCast h (degCast h.symm z) = z := by
  subst h
  rfl

/-- Unified bilinear Yoneda splice product `Extᵐ(X, Y) × Extⁿ(Y, Z) → Extⁿ⁺ᵐ(X, Z)` across
all degrees `m, n ≥ 0`, extending `yonedaProduct` with degree-zero composition, pullback,
and pushout/tail composition. -/
noncomputable def yonedaProductAll {X Y Z : MetrizableLCA.{u}} :
    (m n : ℕ) →
      YonedaExt (C := MetrizableLCA.{u}) X Y m →+
        (YonedaExt (C := MetrizableLCA.{u}) Y Z n →+
          YonedaExt (C := MetrizableLCA.{u}) X Z (n + m))
  | 0, 0 =>
      { toFun := fun f =>
          { toFun := fun g =>
              zero_addEquiv_hom.symm (zero_addEquiv_hom f ≫ zero_addEquiv_hom g)
            map_zero' := by rw [map_zero, Limits.comp_zero, map_zero]
            map_add' := fun g₁ g₂ => by
              rw [map_add, Preadditive.comp_add, map_add] }
        map_zero' := by
          ext g
          change zero_addEquiv_hom.symm (zero_addEquiv_hom 0 ≫ zero_addEquiv_hom g) = 0
          rw [map_zero, Limits.zero_comp, map_zero]
        map_add' := fun f₁ f₂ => by
          ext g
          change zero_addEquiv_hom.symm (zero_addEquiv_hom (f₁ + f₂) ≫ zero_addEquiv_hom g) =
            zero_addEquiv_hom.symm (zero_addEquiv_hom f₁ ≫ zero_addEquiv_hom g) +
              zero_addEquiv_hom.symm (zero_addEquiv_hom f₂ ≫ zero_addEquiv_hom g)
          rw [map_add, Preadditive.add_comp, map_add] }
  | 0, n + 1 =>
      { toFun := fun f => pullbackHeadMap_metrizable (Y := Z) (zero_addEquiv_hom f) n
        map_zero' := by
          ext y
          have h := pullbackHeadMap_metrizable_add (Y := Z) (0 : X ⟶ Y) (0 : X ⟶ Y) n y
          rw [zero_add] at h
          have h' : pullbackHeadMap_metrizable (Y := Z) (0 : X ⟶ Y) n y +
              pullbackHeadMap_metrizable (Y := Z) (0 : X ⟶ Y) n y =
              pullbackHeadMap_metrizable (Y := Z) (0 : X ⟶ Y) n y + 0 := by
            rw [← h, add_zero]
          exact add_left_cancel h'
        map_add' := fun f₁ f₂ => by
          ext y
          exact pullbackHeadMap_metrizable_add (zero_addEquiv_hom f₁) (zero_addEquiv_hom f₂) n y }
  | m + 1, 0 =>
      { toFun := fun x =>
          { toFun := fun g =>
              degCast (Nat.zero_add (m + 1)).symm
                (composeTailHomMap_metrizable (X := X) (zero_addEquiv_hom g) m x)
            map_zero' := by
              have h := composeTailHomMap_metrizable_add m (0 : Y ⟶ Z) (0 : Y ⟶ Z) x
              rw [zero_add] at h
              have h' : composeTailHomMap_metrizable (X := X) (0 : Y ⟶ Z) m x +
                  composeTailHomMap_metrizable (X := X) (0 : Y ⟶ Z) m x =
                  composeTailHomMap_metrizable (X := X) (0 : Y ⟶ Z) m x + 0 := by
                rw [← h, add_zero]
              rw [map_zero, add_left_cancel h', map_zero]
            map_add' := fun g₁ g₂ => by
              rw [map_add, composeTailHomMap_metrizable_add, map_add] }
        map_zero' := by
          ext g
          change degCast (Nat.zero_add (m + 1)).symm
            (composeTailHomMap_metrizable (X := X) (zero_addEquiv_hom g) m 0) = 0
          rw [map_zero, map_zero]
        map_add' := fun x₁ x₂ => by
          ext g
          change degCast (Nat.zero_add (m + 1)).symm
            (composeTailHomMap_metrizable (X := X) (zero_addEquiv_hom g) m (x₁ + x₂)) =
            degCast (Nat.zero_add (m + 1)).symm
              (composeTailHomMap_metrizable (X := X) (zero_addEquiv_hom g) m x₁) +
            degCast (Nat.zero_add (m + 1)).symm
              (composeTailHomMap_metrizable (X := X) (zero_addEquiv_hom g) m x₂)
          rw [map_add, map_add] }
  | m + 1, n + 1 =>
      { toFun := fun x =>
          (degCast (by omega : n + (m + 1) + 1 = (n + 1) + (m + 1))).toAddMonoidHom.comp
            (yonedaProduct m n x)
        map_zero' := by
          ext y
          change degCast _ (yonedaProduct m n 0 y) = 0
          simp [yonedaProduct_zero_left]
        map_add' := fun x₁ x₂ => by
          ext y
          change degCast _ (yonedaProduct m n (x₁ + x₂) y) =
            degCast _ (yonedaProduct m n x₁ y) + degCast _ (yonedaProduct m n x₂ y)
          simp [yonedaProduct_add_left] }

/-- Left unit law for the unified Yoneda product: splicing on the left with `𝟙 X ∈ Ext⁰(X, X)`
is the identity. -/
theorem yonedaProductAll_id_left {X Y : MetrizableLCA.{u}} :
    (n : ℕ) → (y : YonedaExt (C := MetrizableLCA.{u}) X Y n) →
      yonedaProductAll 0 n (zero_addEquiv_hom.symm (𝟙 X)) y = y
  | 0, y => by
      change zero_addEquiv_hom.symm (zero_addEquiv_hom (zero_addEquiv_hom.symm (𝟙 X)) ≫
        zero_addEquiv_hom y) = y
      rw [AddEquiv.apply_symm_apply, Category.id_comp, AddEquiv.symm_apply_apply]
  | n + 1, y => by
      change pullbackHeadMap_metrizable (Y := Y)
        (zero_addEquiv_hom (zero_addEquiv_hom.symm (𝟙 X))) n y = y
      rw [AddEquiv.apply_symm_apply]
      exact pullbackHeadMap_metrizable_id n y

/-- Right unit law for the unified Yoneda product: splicing on the right with `𝟙 Y ∈ Ext⁰(Y, Y)`
is the identity. -/
theorem yonedaProductAll_id_right {X Y : MetrizableLCA.{u}} :
    (m : ℕ) → (x : YonedaExt (C := MetrizableLCA.{u}) X Y m) →
      degCast (Nat.zero_add m) (yonedaProductAll m 0 x (zero_addEquiv_hom.symm (𝟙 Y))) = x
  | 0, x => by
      change zero_addEquiv_hom.symm (zero_addEquiv_hom x ≫
        zero_addEquiv_hom (zero_addEquiv_hom.symm (𝟙 Y))) = x
      rw [AddEquiv.apply_symm_apply, Category.comp_id, AddEquiv.symm_apply_apply]
  | m + 1, x => by
      change degCast (Nat.zero_add (m + 1)) (degCast (Nat.zero_add (m + 1)).symm
        (composeTailHomMap_metrizable (X := X)
          (zero_addEquiv_hom (zero_addEquiv_hom.symm (𝟙 Y))) m x)) = x
      rw [degCast_symm_cancel, AddEquiv.apply_symm_apply]
      exact composeTailHomMap_metrizable_id m x

/-- Higher covariant connecting homomorphism `δⁿ : Extⁿ(X, C) →+ Extⁿ⁺¹(X, A)` (`n ≥ 1`)
on `MetrizableLCA`, given by right Yoneda splice with `e : 0 ⟶ A ⟶ B ⟶ C ⟶ 0`. -/
noncomputable def covConnecting_metrizable {A B : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) B A) (X : MetrizableLCA.{u}) (n : ℕ) :
    YonedaExt (C := MetrizableLCA.{u}) X B (n + 1) →+
      YonedaExt (C := MetrizableLCA.{u}) X A ((0 + (n + 1)) + 1) :=
  { toFun := fun x => yonedaProduct n 0 x (ofExtension e.toYonedaExtension)
    map_zero' := by simp [yonedaProduct_zero_left]
    map_add' := fun x₁ x₂ => by simp [yonedaProduct_add_left] }

end MetrizableHigherProperties

end YonedaExt

namespace MetrizableLCA

/-- Yoneda Ext groups for the strict exact category of metrizable LCA groups. -/
abbrev yonedaExt (X Y : MetrizableLCA.{u}) (n : ℕ) :=
  YonedaExt (C := MetrizableLCA.{u}) X Y n

/-- The additive group structure on metrizable LCA Yoneda Ext groups. -/
@[reducible]
noncomputable def yonedaExtAddCommGroup (X Y : MetrizableLCA.{u}) (n : ℕ) :
    AddCommGroup (yonedaExt X Y n) := by
  dsimp [yonedaExt]
  infer_instance

/-- Degree-zero metrizable LCA Yoneda Ext is the morphism group. -/
noncomputable def yonedaExtZeroEquivHom (X Y : MetrizableLCA.{u}) :
    yonedaExt X Y 0 ≃ (X ⟶ Y) :=
  YonedaExt.zero_equiv_hom (C := MetrizableLCA.{u}) (X := X) (Y := Y)

/-- Degree-zero metrizable LCA Yoneda Ext is additively isomorphic to the morphism group. -/
noncomputable def yonedaExtZeroAddEquivHom (X Y : MetrizableLCA.{u}) :
    yonedaExt X Y 0 ≃+ (X ⟶ Y) :=
  YonedaExt.zero_addEquiv_hom (C := MetrizableLCA.{u}) (X := X) (Y := Y)

/-- Additive inverse in `Ext¹` for `MetrizableLCA` via pushout along `-𝟙 Y`. -/
theorem yonedaExt1_neg_eq_pushout_neg_id {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    -YonedaExt.ofExtension e.toYonedaExtension =
      YonedaExt.ofExtension (e.pushout (-𝟙 Y)).toYonedaExtension :=
  YonedaExt.neg_ofExtension_eq_pushout_neg_id e

/-- Additive inverse in `Ext¹` for `MetrizableLCA` via pullback along `-𝟙 X`. -/
theorem yonedaExt1_neg_eq_pullback_neg_id {X Y : MetrizableLCA.{u}}
    (e : ShortExactExtension (C := MetrizableLCA.{u}) X Y) :
    -YonedaExt.ofExtension e.toYonedaExtension =
      YonedaExt.ofExtension (e.pullback (-𝟙 X)).toYonedaExtension :=
  YonedaExt.neg_ofExtension_eq_pullback_neg_id e

/-- Covariant 6-term exact `Hom`-`Ext¹` sequence for a strict short exact sequence
`0 ⟶ A ─i→ B ─p→ C ⟶ 0` in `MetrizableLCA`. -/
theorem covLongExact_of_strictShortExact {A B C X : MetrizableLCA.{u}}
    (i : A ⟶ B) (p : B ⟶ C) (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    let e := shortExactExtensionOfStrictShortExact i p zero h
    (∀ f : X ⟶ A, YonedaExt.covHomMap_i e X f = 0 → f = 0) ∧
    (∀ g : X ⟶ B, YonedaExt.covHomMap_p e X g = 0 ↔
      ∃ f : X ⟶ A, YonedaExt.covHomMap_i e X f = g) ∧
    (∀ k : X ⟶ C, YonedaExt.covConnectingZero e X k = 0 ↔
      ∃ g : X ⟶ B, YonedaExt.covHomMap_p e X g = k) ∧
    (∀ x : yonedaExt X A 1, YonedaExt.covExt1Map_i e X x = 0 ↔
      ∃ k : X ⟶ C, YonedaExt.covConnectingZero e X k = x) ∧
    (∀ x : yonedaExt X B 1, YonedaExt.covExt1Map_p e X x = 0 ↔
      ∃ y : yonedaExt X A 1, YonedaExt.covExt1Map_i e X y = x) := by
  intro e
  exact ⟨fun _ hf => YonedaExt.covLongExact_exact_hom_A e X hf,
    YonedaExt.covLongExact_exact_hom_B e X,
    YonedaExt.covLongExact_exact_hom_C e X,
    YonedaExt.covLongExact_exact_ext1_A e X,
    YonedaExt.covLongExact_exact_ext1_B e X⟩

/-- Contravariant 6-term exact `Hom`-`Ext¹` sequence for a strict short exact sequence
`0 ⟶ A ─i→ B ─p→ C ⟶ 0` in `MetrizableLCA`. -/
theorem contraLongExact_of_strictShortExact {A B C Y : MetrizableLCA.{u}}
    (i : A ⟶ B) (p : B ⟶ C) (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    let e := shortExactExtensionOfStrictShortExact i p zero h
    (∀ f : C ⟶ Y, YonedaExt.contraHomMap_p e Y f = 0 → f = 0) ∧
    (∀ g : B ⟶ Y, YonedaExt.contraHomMap_i e Y g = 0 ↔
      ∃ f : C ⟶ Y, YonedaExt.contraHomMap_p e Y f = g) ∧
    (∀ k : A ⟶ Y, YonedaExt.contraConnectingZero e Y k = 0 ↔
      ∃ g : B ⟶ Y, YonedaExt.contraHomMap_i e Y g = k) ∧
    (∀ x : yonedaExt C Y 1, YonedaExt.contraExt1Map_p e Y x = 0 ↔
      ∃ k : A ⟶ Y, YonedaExt.contraConnectingZero e Y k = x) ∧
    (∀ x : yonedaExt B Y 1, YonedaExt.contraExt1Map_i e Y x = 0 ↔
      ∃ y : yonedaExt C Y 1, YonedaExt.contraExt1Map_p e Y y = x) := by
  intro e
  exact ⟨fun _ hf => YonedaExt.contraLongExact_exact_hom_C e Y hf,
    YonedaExt.contraLongExact_exact_hom_B e Y,
    YonedaExt.contraLongExact_exact_hom_A e Y,
    YonedaExt.contraLongExact_exact_ext1_C e Y,
    YonedaExt.contraLongExact_exact_ext1_B e Y⟩

/-- The `Ext¹` class represented by a strict short exact sequence of metrizable LCA groups. -/
noncomputable def yonedaExtOfStrictShortExact {X Y M : MetrizableLCA.{u}}
    (i : Y ⟶ M) (p : M ⟶ X) (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    yonedaExt X Y 1 :=
  YonedaExt.ofStrictShortExact (X := X) (Y := Y) i p zero h

@[simp]
theorem yonedaExtOfStrictShortExact_eq {X Y M : MetrizableLCA.{u}}
    (i : Y ⟶ M) (p : M ⟶ X) (zero : i ≫ p = 0)
    (h : MetrizableLCA.strictShortExact (ShortComplex.mk i p zero)) :
    yonedaExtOfStrictShortExact i p zero h =
      YonedaExt.ofExtension (C := MetrizableLCA.{u})
        ((MetrizableLCA.shortExactExtensionOfStrictShortExact i p zero h).toYonedaExtension) :=
  rfl

/--
The `Ext¹` class represented by a canonical Quillen conflation of metrizable
LCA groups.
-/
noncomputable def yonedaExtOfQuillenConflation {X Y M : MetrizableLCA.{u}}
    (i : Y ⟶ M) (p : M ⟶ X) (zero : i ≫ p = 0)
    (h : QuillenExactCategory.Conflation (ShortComplex.mk i p zero)) :
    yonedaExt X Y 1 :=
  YonedaExt.ofExtension (C := MetrizableLCA.{u})
    ((MetrizableLCA.shortExactExtensionOfQuillenConflation i p zero h).toYonedaExtension)

@[simp]
theorem yonedaExtOfQuillenConflation_eq {X Y M : MetrizableLCA.{u}}
    (i : Y ⟶ M) (p : M ⟶ X) (zero : i ≫ p = 0)
    (h : QuillenExactCategory.Conflation (ShortComplex.mk i p zero)) :
    yonedaExtOfQuillenConflation i p zero h =
      YonedaExt.ofExtension (C := MetrizableLCA.{u})
        ((MetrizableLCA.shortExactExtensionOfQuillenConflation i p zero h).toYonedaExtension) :=
  rfl

/--
The `Ext¹` class represented by the closed-inclusion/open-surjection
algebraically exact data in the LCA challenge statement.
-/
noncomputable def yonedaExtOfClosedInclusionOpenSurjectionAlgebraicExact
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (hclosed : IsClosedEmbedding (i : Y → M))
    (hopen : IsOpenMap (p : M → X))
    (hsurj : Function.Surjective (p : M → X))
    (hexact : ∀ m : M, p m = 0 → ∃ y : Y, i y = m) :
    yonedaExt X Y 1 :=
  yonedaExtOfQuillenConflation i p zero
    (quillenConflation_of_closed_inclusion_open_surjection_algebraic_exact
      (S := ShortComplex.mk i p zero) hclosed hopen hsurj hexact)

@[simp]
theorem yonedaExtOfClosedInclusionOpenSurjectionAlgebraicExact_eq
    {X Y M : MetrizableLCA.{u}} (i : Y ⟶ M) (p : M ⟶ X)
    (zero : i ≫ p = 0)
    (hclosed : IsClosedEmbedding (i : Y → M))
    (hopen : IsOpenMap (p : M → X))
    (hsurj : Function.Surjective (p : M → X))
    (hexact : ∀ m : M, p m = 0 → ∃ y : Y, i y = m) :
    yonedaExtOfClosedInclusionOpenSurjectionAlgebraicExact i p zero hclosed hopen hsurj hexact =
      yonedaExtOfQuillenConflation i p zero
        (quillenConflation_of_closed_inclusion_open_surjection_algebraic_exact
          (S := ShortComplex.mk i p zero) hclosed hopen hsurj hexact) :=
  rfl

/-- The public Baer-sum operation on metrizable LCA Yoneda Ext groups. -/
noncomputable def yonedaExtBaerSum {X Y : MetrizableLCA.{u}} {n : ℕ}
    (a b : yonedaExt X Y n) : yonedaExt X Y n :=
  YonedaExt.baer_sum (C := MetrizableLCA.{u}) a b

/-- Metrizable LCA Baer sum agrees with the additive group operation. -/
theorem yonedaExtBaerSum_eq_add {X Y : MetrizableLCA.{u}} {n : ℕ}
    (a b : yonedaExt X Y n) :
    yonedaExtBaerSum a b = a + b :=
  YonedaExt.baer_sum_eq_add (C := MetrizableLCA.{u}) (X := X) (Y := Y) (n := n) a b

end MetrizableLCA

end LeanLCAExactChallenge
