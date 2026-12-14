/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStabilityBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGCornerFirstStageLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofClosure
import LeanLCAExactChallenge.Infinity.StableEquivalenceTransferFull
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectBridgeRelaxed
import LeanLCAExactChallenge.Infinity.MetrizableDGIteratedArrowReflection

/-!
# Arrow-Level Left Roof Property for Direct-DG Localization

This module proves the 1-step left-roof property for the arrow-category postcomposition functor
`functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap` (discharging `hArrowLeftRoof`
for Gap B2).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalClosed
open Opposite
open Simplicial
open MetrizableBoundedComplexes

universe u

/-! ## Section 1: Generic Quasicategory Left Roof from Saturated Left Ore -/

section GenericLeftRoof

private lemma exists_edge_of_hoHom_alr {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌} (f : homotopyObject x ⟶ homotopyObject y) :
    ∃ e : SSet.Edge x y, edgeHomotopyClass e = f := by
  obtain ⟨e₂, he₂⟩ := homotopyCategory_homMk_surjective_of_quasicategory f
  exact ⟨SSet.Edge.ofTruncated e₂, he₂⟩

private lemma hoFunctor_map_edgeHomotopyClass_alr {A L : SSet.{u}}
    [SSet.Quasicategory A] [SSet.Quasicategory L]
    (F : A ⟶ L) {x y : A _⦋0⦌} (e : SSet.Edge x y) :
    (SSet.hoFunctor.map F).toFunctor.map (edgeHomotopyClass e) =
      edgeHomotopyClass (e.map F) := by
  rfl

/-- **1-step left-roof property in `ho(L)`** from `MappingQuasicategoryLocalizationProperty` and
the left Ore condition in `ho(A)` with respect to the saturated class
`{w | IsIso (ho(ell).map w)}`. -/
theorem ho_leftRoof_of_saturatedLeftOre {A L : SSet.QCat.{u}}
    {W : EdgeMarking A.obj} (ell : A ⟶ L)
    (hLoc : MappingQuasicategoryLocalizationProperty W ell)
    (hOre : ∀ {X Y Z : SSet.hoFunctor.obj A.obj} (f : X ⟶ Y) (w : X ⟶ Z),
      IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w) →
        ∃ (Q : SSet.hoFunctor.obj A.obj) (w' : Y ⟶ Q) (f' : Z ⟶ Q),
          IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w') ∧
          f ≫ w' = w ≫ f')
    {X Y : SSet.hoFunctor.obj A.obj}
    (α : (SSet.hoFunctor.map ell.hom).toFunctor.obj X ⟶
      (SSet.hoFunctor.map ell.hom).toFunctor.obj Y) :
    ∃ (Q : SSet.hoFunctor.obj A.obj) (f : X ⟶ Q) (w : Y ⟶ Q),
      IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w) ∧
      α ≫ (SSet.hoFunctor.map ell.hom).toFunctor.map w =
        (SSet.hoFunctor.map ell.hom).toFunctor.map f := by
  let W_ho := markedHomotopyMorphismProperty W
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  have hLoc_ho : L_ho.IsLocalization W_ho :=
    mappingLocalizationHomotopyFunctor_isLocalization hLoc
  let P_left : MorphismProperty W_ho.Localization := fun X₀ Y₀ β ↦
    ∀ (X' Y' : SSet.hoFunctor.obj A.obj)
      (hX' : W_ho.Q.obj X' = X₀) (hY' : W_ho.Q.obj Y' = Y₀),
      ∃ (Q : SSet.hoFunctor.obj A.obj) (f : X' ⟶ Q) (w : Y' ⟶ Q),
        IsIso (L_ho.map w) ∧
          eqToHom hX' ≫ β ≫ eqToHom hY'.symm ≫ W_ho.Q.map w = W_ho.Q.map f
  have : P_left.IsStableUnderComposition := by
    refine ⟨fun {X₀ Y₀ Z₀} β₁ β₂ h₁ h₂ X' Z' hX' hZ' ↦ ?_⟩
    obtain ⟨Y', hY'⟩ : ∃ Y', W_ho.Q.obj Y' = Y₀ :=
      ⟨(Localization.Construction.objEquiv W_ho).symm Y₀,
        (Localization.Construction.objEquiv W_ho).apply_symm_apply Y₀⟩
    obtain ⟨Q₁, f₁, w₁, hw₁, hroof₁⟩ := h₁ X' Y' hX' hY'
    obtain ⟨Q₂, f₂, w₂, hw₂, hroof₂⟩ := h₂ Y' Z' hY' hZ'
    obtain ⟨Q, w₁', f₂', hw₁', hsq⟩ := hOre f₂ w₁ hw₁
    have hw_comp : IsIso (L_ho.map (w₂ ≫ w₁')) := by
      rw [L_ho.map_comp]
      exact IsIso.comp_isIso
    refine ⟨Q, f₁ ≫ f₂', w₂ ≫ w₁', hw_comp, ?_⟩
    rw [W_ho.Q.map_comp, W_ho.Q.map_comp]
    simp only [Category.assoc]
    calc
      eqToHom hX' ≫ β₁ ≫ β₂ ≫ eqToHom hZ'.symm ≫ W_ho.Q.map w₂ ≫ W_ho.Q.map w₁'
          = eqToHom hX' ≫ β₁ ≫ eqToHom hY'.symm ≫
              (eqToHom hY' ≫ β₂ ≫ eqToHom hZ'.symm ≫ W_ho.Q.map w₂) ≫ W_ho.Q.map w₁' := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = eqToHom hX' ≫ β₁ ≫ eqToHom hY'.symm ≫ W_ho.Q.map f₂ ≫ W_ho.Q.map w₁' := by
            rw [hroof₂]
      _ = eqToHom hX' ≫ β₁ ≫ eqToHom hY'.symm ≫ W_ho.Q.map (f₂ ≫ w₁') := by
            rw [W_ho.Q.map_comp]
      _ = eqToHom hX' ≫ β₁ ≫ eqToHom hY'.symm ≫ W_ho.Q.map (w₁ ≫ f₂') := by
            rw [hsq]
      _ = (eqToHom hX' ≫ β₁ ≫ eqToHom hY'.symm ≫ W_ho.Q.map w₁) ≫ W_ho.Q.map f₂' := by
            rw [W_ho.Q.map_comp]; simp only [Category.assoc]
      _ = W_ho.Q.map f₁ ≫ W_ho.Q.map f₂' := by
            rw [hroof₁]
  have hP_top : P_left = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P_left ?_ ?_
    · intro X₀ Y₀ g X' Y' hX' hY'
      have hX : X' = X₀ := (Localization.Construction.objEquiv W_ho).injective hX'
      have hY : Y' = Y₀ := (Localization.Construction.objEquiv W_ho).injective hY'
      subst hX; subst hY
      refine ⟨Y', g, 𝟙 Y', by rw [L_ho.map_id]; infer_instance, ?_⟩
      simp
    · intro X₀ Y₀ w hw X' Y' hX' hY'
      have hX : Y' = X₀ := (Localization.Construction.objEquiv W_ho).injective hY'
      have hY : X' = Y₀ := (Localization.Construction.objEquiv W_ho).injective hX'
      subst hX; subst hY
      refine ⟨X', 𝟙 X', w, Localization.inverts L_ho W_ho w hw, ?_⟩
      simp only [eqToHom_refl, Category.id_comp, W_ho.Q.map_id]
      exact (Localization.Construction.wIso w hw).inv_hom_id
  let E := Localization.uniq W_ho.Q L_ho W_ho
  let eNat : W_ho.Q ⋙ E.functor ≅ L_ho := Localization.compUniqFunctor W_ho.Q L_ho W_ho
  let β : W_ho.Q.obj X ⟶ W_ho.Q.obj Y :=
    E.functor.preimage (eNat.hom.app X ≫ α ≫ eNat.inv.app Y)
  have hβ : E.functor.map β = eNat.hom.app X ≫ α ≫ eNat.inv.app Y :=
    E.functor.map_preimage _
  have hmem : P_left β := by rw [hP_top]; trivial
  obtain ⟨Q, f, w, hw, hroof⟩ := hmem X Y rfl rfl
  simp only [eqToHom_refl, Category.id_comp] at hroof
  refine ⟨Q, f, w, hw, ?_⟩
  have hmap := congrArg E.functor.map hroof
  rw [E.functor.map_comp, hβ] at hmap
  have hnat_w : E.functor.map (W_ho.Q.map w) = eNat.hom.app Y ≫ L_ho.map w ≫ eNat.inv.app Q := by
    have h : E.functor.map (W_ho.Q.map w) ≫ eNat.hom.app Q = eNat.hom.app Y ≫ L_ho.map w :=
      eNat.hom.naturality w
    calc
      E.functor.map (W_ho.Q.map w)
          = (E.functor.map (W_ho.Q.map w) ≫ eNat.hom.app Q) ≫ eNat.inv.app Q := by
            simp [Category.assoc]
      _ = (eNat.hom.app Y ≫ L_ho.map w) ≫ eNat.inv.app Q := by rw [h]
      _ = eNat.hom.app Y ≫ L_ho.map w ≫ eNat.inv.app Q := by simp [Category.assoc]
  have hnat_f : E.functor.map (W_ho.Q.map f) = eNat.hom.app X ≫ L_ho.map f ≫ eNat.inv.app Q := by
    have h : E.functor.map (W_ho.Q.map f) ≫ eNat.hom.app Q = eNat.hom.app X ≫ L_ho.map f :=
      eNat.hom.naturality f
    calc
      E.functor.map (W_ho.Q.map f)
          = (E.functor.map (W_ho.Q.map f) ≫ eNat.hom.app Q) ≫ eNat.inv.app Q := by
            simp [Category.assoc]
      _ = (eNat.hom.app X ≫ L_ho.map f) ≫ eNat.inv.app Q := by rw [h]
      _ = eNat.hom.app X ≫ L_ho.map f ≫ eNat.inv.app Q := by simp [Category.assoc]
  rw [hnat_w, hnat_f] at hmap
  have h1 : eNat.hom.app X ≫ (α ≫ L_ho.map w) ≫ eNat.inv.app Q =
      eNat.hom.app X ≫ L_ho.map f ≫ eNat.inv.app Q := by
    simpa [Category.assoc] using hmap
  have h2 := (cancel_epi (eNat.hom.app X)).1 h1
  exact (cancel_mono (eNat.inv.app Q)).1 (by simpa [Category.assoc] using h2)

/-- **1-step quasicategory left-roof property** from `MappingQuasicategoryLocalizationProperty`,
essential surjectivity on `ho`, and the saturated left Ore condition in `ho(A)`. -/
theorem qcatLeftRoof_of_saturatedLeftOre {A L : SSet.QCat.{u}}
    {W : EdgeMarking A.obj} (ell : A ⟶ L)
    (hLoc : MappingQuasicategoryLocalizationProperty W ell)
    (hEss : (SSet.hoFunctor.map ell.hom).toFunctor.EssSurj)
    (hOre : ∀ {X Y Z : SSet.hoFunctor.obj A.obj} (f : X ⟶ Y) (w : X ⟶ Z),
      IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w) →
        ∃ (Q : SSet.hoFunctor.obj A.obj) (w' : Y ⟶ Q) (f' : Z ⟶ Q),
          IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w') ∧
          f ≫ w' = w ≫ f') :
    let _ : SSet.Quasicategory L.obj := L.property
    ∀ (x : A.obj _⦋0⦌) (y : L.obj _⦋0⦌) (e : SSet.Edge (ell.hom.app (op ⦋0⦌) x) y),
      ∃ (f_A : A.obj _⦋1⦌) (hf_src : A.obj.δ (1 : Fin 2) f_A = x)
        (w_L : SSet.Edge y (ell.hom.app (op ⦋0⦌) (A.obj.δ (0 : Fin 2) f_A))),
        EdgeIsEquivalence w_L ∧
        Nonempty (SSet.Edge.CompStruct e w_L
          (SSet.Edge.castEndpoints
            (congrArg (ell.hom.app (op ⦋0⦌)) hf_src.symm)
            rfl
            ((SSet.Edge.mk' f_A).map ell.hom))) := by
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  dsimp only
  intro x y e
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  have : L_ho.EssSurj := hEss
  let y₀ : SSet.hoFunctor.obj A.obj := L_ho.objPreimage (homotopyObject y)
  let eIso : L_ho.obj y₀ ≅ homotopyObject y := L_ho.objObjPreimageIso (homotopyObject y)
  let α : L_ho.obj (homotopyObject x) ⟶ L_ho.obj y₀ := edgeHomotopyClass e ≫ eIso.inv
  obtain ⟨Q, f, w, hw, hroof⟩ := ho_leftRoof_of_saturatedLeftOre ell hLoc hOre α
  obtain ⟨e_f, he_f⟩ := exists_edge_of_hoHom_alr (x := x) (y := Q.as.as) f
  let f_A : A.obj _⦋1⦌ := e_f.edge
  have hf_src : A.obj.δ (1 : Fin 2) f_A = x := e_f.src_eq
  have hf_tgt : A.obj.δ (0 : Fin 2) f_A = Q.as.as := e_f.tgt_eq
  let w_hom : homotopyObject y ⟶ homotopyObject (ell.hom.app (op ⦋0⦌) (A.obj.δ (0 : Fin 2) f_A)) :=
    eIso.inv ≫ L_ho.map w ≫
      eqToHom (congrArg (fun z ↦ homotopyObject (ell.hom.app (op ⦋0⦌) z)) hf_tgt.symm)
  obtain ⟨w_L, hw_L⟩ := exists_edge_of_hoHom_alr w_hom
  have hw_L_equiv : EdgeIsEquivalence w_L := by
    change IsIso (edgeHomotopyClass w_L)
    rw [hw_L]
    dsimp only [w_hom]
    have : IsIso (L_ho.map w) := hw
    have hEq : IsIso (eqToHom
        (congrArg (fun z ↦ homotopyObject (ell.hom.app (op ⦋0⦌) z)) hf_tgt.symm)) :=
      (eqToIso (congrArg (fun z ↦ homotopyObject (ell.hom.app (op ⦋0⦌) z)) hf_tgt.symm)).isIso_hom
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ this hEq)
  refine ⟨f_A, hf_src, w_L, hw_L_equiv, ⟨compStructOfHomotopyCompEq e w_L _ ?_⟩⟩
  have hcast :
      edgeHomotopyClass
        (SSet.Edge.castEndpoints
          (congrArg (ell.hom.app (op ⦋0⦌)) hf_src.symm)
          rfl
          ((SSet.Edge.mk' f_A).map ell.hom)) =
      L_ho.map f ≫
        eqToHom (congrArg (fun z ↦ homotopyObject (ell.hom.app (op ⦋0⦌) z)) hf_tgt.symm) := by
    have hf_eq : L_ho.map f = edgeHomotopyClass (e_f.map ell.hom) := by
      rw [← he_f]
      exact hoFunctor_map_edgeHomotopyClass_alr ell.hom e_f
    rw [hf_eq]
    have h1 : ∀ (z : A.obj _⦋0⦌) (hz : A.obj.δ (0 : Fin 2) f_A = z)
        (g : SSet.Edge x z) (hg : g.edge = f_A),
        edgeHomotopyClass
          (SSet.Edge.castEndpoints
            (congrArg (ell.hom.app (op ⦋0⦌)) hf_src.symm)
            rfl
            ((SSet.Edge.mk' f_A).map ell.hom)) =
        edgeHomotopyClass (g.map ell.hom) ≫
          eqToHom (congrArg (fun t ↦ homotopyObject (ell.hom.app (op ⦋0⦌) t)) hz.symm) := by
      intro z hz g hg
      subst hz
      simp only [eqToHom_refl, Category.comp_id]
      congr 1
      ext
      rw [SSet.Edge.castEndpoints_edge]
      change ell.hom.app (op ⦋1⦌) f_A = ell.hom.app (op ⦋1⦌) g.edge
      rw [hg]
    exact h1 Q.as.as hf_tgt e_f rfl
  rw [hcast, hw_L]
  have hroof' := congrArg (· ≫
    eqToHom (congrArg (fun z ↦ homotopyObject (ell.hom.app (op ⦋0⦌) z)) hf_tgt.symm)) hroof
  dsimp only [α, w_hom, L_ho] at hroof' ⊢
  rw [← Category.assoc, ← Category.assoc]
  exact hroof'

end GenericLeftRoof

/-! ## Section 2: Strict Bicategorical Adjunction on `ho` & Pushout of Equivalences -/

section PushoutOfEquivalences

open scoped Bicategory MonoidalCategory

attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

local instance qcatHomCategoryALR (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem quasicategory_of_iso_alr {X Y : SSet.{u}} (e : X ≅ Y) [SSet.Quasicategory Y] :
    SSet.Quasicategory X where
  hornFilling' {n i} σ h0 hn := by
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ e.hom)
    refine ⟨τ ≫ e.inv, ?_⟩
    rw [← Category.assoc, ← hτ, Category.assoc, e.hom_inv_id, Category.comp_id]

private def stdSimplexQCatZero : SSet.QCat.{u} :=
  ⟨(𝟙_ SSet.{u}),
    quasicategory_of_iso_alr
      (CornerFirstStageLocalization.unitIsoDeltaZero ≪≫ SSet.stdSimplex.isoNerve 0)⟩

private def stdSimplexQCatOne : SSet.QCat.{u} :=
  ⟨(Δ[1] : SSet.{u}), quasicategory_of_iso_alr (SSet.stdSimplex.isoNerve 1)⟩

/-- Naturality of `Bicategory.Adjunction.homEquiv₂` on the right. -/
private lemma adjunction_homEquiv₂_comp {B : Type*} [Bicategory B]
    {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : Bicategory.Adjunction l r)
    {g : a ⟶ b} {h₁ h₂ : a ⟶ c} (α : g ≫ l ⟶ h₁) (β : h₁ ⟶ h₂) :
    adj.homEquiv₂ (α ≫ β) = adj.homEquiv₂ α ≫ (β ▷ r) := by
  rw [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.Adjunction.homEquiv₂_apply,
    Bicategory.comp_whiskerRight]
  simp only [Category.assoc]

/-- Pointwise equivalence detection for an arbitrary edge in `(ihom K).obj Q.obj` when `K` is a
quasicategory. -/
private theorem ihom_edgeIsEquivalence_of_pointwise_alr {K : SSet.{u}} [SSet.Quasicategory K]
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
    exact SSet.Edge.castEndpoints_edge _ _ _)
  exact edgeIsEquivalence_of_edge_eq _ e' rfl he'

/-- The vertex `(1, 0)` of `SquareShape.{u}`. -/
private def squareShapeVertex10 : SquareShape.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (C := SquareIndex.{u}) (ULift.up ((1 : Fin 2), (0 : Fin 2)))

/-- The vertex `(0, 1)` of `SquareShape.{u}`. -/
private def squareShapeVertex01 : SquareShape.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (C := SquareIndex.{u}) (ULift.up ((0 : Fin 2), (1 : Fin 2)))

/-- Inclusion of the left-vertical edge `(0, 0) → (0, 1)` into `SquareShape.{u}`. -/
private def squareLeftVertInclusion : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (C := SquareIndex.{u})
      (show (ULift.up ((0 : Fin 2), (0 : Fin 2)) : SquareIndex.{u}) ⟶
          ULift.up ((0 : Fin 2), (1 : Fin 2)) from
        homOfLE (show ((0 : Fin 2), (0 : Fin 2)) ≤ ((0 : Fin 2), (1 : Fin 2)) by decide)))

/-- Inclusion of the right-vertical edge `(1, 0) → (1, 1)` into `SquareShape.{u}`. -/
private def squareRightVertInclusion : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (C := SquareIndex.{u})
      (show (ULift.up ((1 : Fin 2), (0 : Fin 2)) : SquareIndex.{u}) ⟶
          ULift.up ((1 : Fin 2), (1 : Fin 2)) from
        homOfLE (show ((1 : Fin 2), (0 : Fin 2)) ≤ ((1 : Fin 2), (1 : Fin 2)) by decide)))

/-- Inclusion of the right leg `zero → right` into `PushoutCornerShape.{u}`. -/
private def pushoutCornerRightLegInclusion : (Δ[1] : SSet.{u}) ⟶ PushoutCornerShape.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (C := PushoutCornerIndex.{u})
      (show (ULift.up WalkingSpan.zero : PushoutCornerIndex.{u}) ⟶ ULift.up WalkingSpan.right from
        WalkingSpan.Hom.snd))

/-- Collapse of the square onto its top horizontal edge `(i, j) ↦ (i, 0)`. -/
private def baseSquareVertTopFunctor : BaseSquareIndex ⥤ BaseSquareIndex where
  obj p := (p.1, 0)
  map {p q} h := homOfLE ⟨(leOfHom h).1, le_rfl⟩

/-- Universe-lifted top-edge collapse on `SquareIndex.{u}`. -/
private def squareVertTopFunctor : SquareIndex.{u} ⥤ SquareIndex.{u} :=
  ULift.downFunctor ⋙ baseSquareVertTopFunctor ⋙ ULift.upFunctor

/-- Simplicial map collapsing `SquareShape.{u}` onto its top edge. -/
private def squareVertTopMap : SquareShape.{u} ⟶ SquareShape.{u} :=
  CategoryTheory.nerveMap squareVertTopFunctor

/-- Simplicial homotopy `SquareShape ⊗ Δ[1] ⟶ SquareShape` sending `((i, j), 0) ↦ (i, 0)` and
`((i, j), 1) ↦ (i, j)`. -/
private def squareVertCollapseMap :
    SquareShape.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} where
  app m := TypeCat.ofHom fun p ↦
    ComposableArrows.mkOfObjOfMapSucc
      (fun k ↦ ULift.up
        (if p.2.down.toOrderHom k = 0 then ((p.1.obj k).down.1, (0 : Fin 2)) else (p.1.obj k).down))
      (fun k ↦ homOfLE (by
        have h1 : (p.1.obj k.castSucc).down ≤ (p.1.obj k.succ).down :=
          leOfHom (p.1.map (homOfLE k.castSucc_le_succ))
        have hα : p.2.down.toOrderHom k.castSucc ≤ p.2.down.toOrderHom k.succ :=
          p.2.down.toOrderHom.monotone k.castSucc_le_succ
        by_cases h0 : p.2.down.toOrderHom k.castSucc = 0
        · simp only [h0, ↓reduceIte]
          by_cases h0' : p.2.down.toOrderHom k.succ = 0
          · simp only [h0', ↓reduceIte]
            exact ⟨h1.1, le_rfl⟩
          · simp only [h0', ↓reduceIte]
            exact ⟨h1.1, Fin.zero_le _⟩
        · have h0' : p.2.down.toOrderHom k.succ ≠ 0 := by
            intro hc
            exact h0 (le_antisymm (hα.trans hc.le) (Fin.zero_le _))
          simp only [h0, h0', ↓reduceIte]
          exact h1))
  naturality m n f := by
    ext p
    rfl
    rfl

/-- Vertex of a quasicategory viewed as a 1-morphism `𝟙_ SSet ⟶ Y` in `SSet.QCat`. -/
private def vertexMap (Y : SSet.QCat.{u}) (v : Y.obj _⦋0⦌) :
    stdSimplexQCatZero.{u} ⟶ Y :=
  ObjectProperty.homMk ((SSet.unitHomEquiv Y.obj).symm v)

private lemma vertexMap_comp {Y Z : SSet.QCat.{u}} (v : Y.obj _⦋0⦌) (H : Y ⟶ Z) :
    vertexMap Y v ≫ H = vertexMap Z (mapVertex H v) := by
  apply ObjectProperty.hom_ext
  change (SSet.unitHomEquiv Y.obj).symm v ≫ H.hom =
    (SSet.unitHomEquiv Z.obj).symm (H.hom.app (op ⦋0⦌) v)
  apply (SSet.unitHomEquiv Z.obj).injective
  rw [Equiv.apply_symm_apply]
  simp [SSet.unitHomEquiv]

private lemma ihomDeltaZeroUnitIso_hom_vertexMap (Y : SSet.QCat.{u}) (v : Y.obj _⦋0⦌) :
    (functorQCatUnitIso Y).hom.hom.app (op ⦋0⦌)
      (SSet.unitHomEquiv ((ihom (𝟙_ SSet.{u})).obj Y.obj)
        (MonoidalClosed.curry' (vertexMap Y v).hom)) = v := by
  have hnat : (SSet.unitHomEquiv Y.obj).symm
        ((functorQCatUnitIso Y).hom.hom.app (op ⦋0⦌)
          (SSet.unitHomEquiv ((ihom (𝟙_ SSet.{u})).obj Y.obj)
            (MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)))) =
      MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v) ≫
        (functorQCatUnitIso Y).hom.hom := by
    ext m x
    cases x
    dsimp [SSet.unitHomEquiv]
    have hn := ConcreteCategory.congr_hom
      ((functorQCatUnitIso Y).hom.hom.naturality ((unop m).const ⦋0⦌ 0).op)
      ((MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).app (op ⦋0⦌) PUnit.unit)
    have hn2 := ConcreteCategory.congr_hom
      ((MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).naturality
        ((unop m).const ⦋0⦌ 0).op) PUnit.unit
    change (Y.obj.map ((unop m).const ⦋0⦌ 0).op)
        (((functorQCatUnitIso Y).hom.hom.app (op ⦋0⦌))
          ((MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).app (op ⦋0⦌) PUnit.unit)) =
      ((functorQCatUnitIso Y).hom.hom.app m)
        ((MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).app m PUnit.unit)
    have hn' : (Y.obj.map ((unop m).const ⦋0⦌ 0).op)
        (((functorQCatUnitIso Y).hom.hom.app (op ⦋0⦌))
          ((MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).app (op ⦋0⦌) PUnit.unit)) =
      ((functorQCatUnitIso Y).hom.hom.app m)
        ((((ihom (𝟙_ SSet.{u})).obj Y.obj).map ((unop m).const ⦋0⦌ 0).op)
          ((MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).app (op ⦋0⦌) PUnit.unit)) :=
      hn.symm
    have hn2' : (((ihom (𝟙_ SSet.{u})).obj Y.obj).map ((unop m).const ⦋0⦌ 0).op)
        ((MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).app (op ⦋0⦌) PUnit.unit) =
      (MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v)).app m PUnit.unit :=
      hn2.symm
    rw [hn', hn2']
  have h2 : MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v) ≫
      (functorQCatUnitIso Y).hom.hom = (SSet.unitHomEquiv Y.obj).symm v := by
    change MonoidalClosed.curry' ((SSet.unitHomEquiv Y.obj).symm v) ≫
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Y.obj)).hom =
      (SSet.unitHomEquiv Y.obj).symm v
    unfold MonoidalClosed.curry' MonoidalClosed.unitIsoSelf
    apply (cancel_mono (MonoidalClosed.unitNatIso.app Y.obj).hom).1
    change MonoidalClosed.curry ((ρ_ (𝟙_ SSet.{u})).hom ≫ (SSet.unitHomEquiv Y.obj).symm v) ≫
        (MonoidalClosed.unitNatIso.app Y.obj).inv ≫ (MonoidalClosed.unitNatIso.app Y.obj).hom =
      (SSet.unitHomEquiv Y.obj).symm v ≫ (MonoidalClosed.unitNatIso.app Y.obj).hom
    rw [Iso.inv_hom_id, Category.comp_id]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
    have hunit : MonoidalClosed.uncurry ((MonoidalClosed.unitNatIso (C := SSet.{u})).app Y.obj).hom =
        (λ_ Y.obj).hom := by
      change MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Y.obj).hom) = (λ_ Y.obj).hom
      exact MonoidalClosed.uncurry_curry _
    rw [hunit, MonoidalCategory.leftUnitor_naturality, MonoidalCategory.unitors_equal]
  exact (SSet.unitHomEquiv Y.obj).symm.injective (hnat.trans h2)

/-- Upper-right 2-simplex `(0,0) → (1,0) → (1,1)` in `Δ[1] ⊗ Δ[1]`. -/
private def delta1SqTriTop :
    (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) where
  app m := TypeCat.ofHom fun φ ↦
    (ULift.up (SimplexCategory.Hom.mk ⟨fun k ↦ if φ.down.toOrderHom k = 0 then 0 else 1, by
        intro a b hab
        have h := φ.down.toOrderHom.monotone hab
        by_cases ha : φ.down.toOrderHom a = 0
        · simp [ha]
        · have hb : φ.down.toOrderHom b ≠ 0 := fun hc ↦ ha (le_antisymm (h.trans hc.le) (Fin.zero_le _))
          simp [ha, hb]⟩),
     ULift.up (SimplexCategory.Hom.mk ⟨fun k ↦ if φ.down.toOrderHom k = 2 then 1 else 0, by
        intro a b hab
        have h := φ.down.toOrderHom.monotone hab
        by_cases ha : φ.down.toOrderHom a = 2
        · have hb : φ.down.toOrderHom b = 2 := le_antisymm (Fin.le_last _) (ha ▸ h)
          simp [ha, hb]
        · simp [ha]⟩))
  naturality m n f := by
    ext φ
    · rfl

/-- Lower-left 2-simplex `(0,0) → (0,1) → (1,1)` in `Δ[1] ⊗ Δ[1]`. -/
private def delta1SqTriBot :
    (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) where
  app m := TypeCat.ofHom fun φ ↦
    (ULift.up (SimplexCategory.Hom.mk ⟨fun k ↦ if φ.down.toOrderHom k = 2 then 1 else 0, by
        intro a b hab
        have h := φ.down.toOrderHom.monotone hab
        by_cases ha : φ.down.toOrderHom a = 2
        · have hb : φ.down.toOrderHom b = 2 := le_antisymm (Fin.le_last _) (ha ▸ h)
          simp [ha, hb]
        · simp [ha]⟩),
     ULift.up (SimplexCategory.Hom.mk ⟨fun k ↦ if φ.down.toOrderHom k = 0 then 0 else 1, by
        intro a b hab
        have h := φ.down.toOrderHom.monotone hab
        by_cases ha : φ.down.toOrderHom a = 0
        · simp [ha]
        · have hb : φ.down.toOrderHom b ≠ 0 := fun hc ↦ ha (le_antisymm (h.trans hc.le) (Fin.zero_le _))
          simp [ha, hb]⟩))
  naturality m n f := by
    ext φ
    · rfl

private theorem delta_yonedaEquiv_alr {Q : SSet.{u}} {n : ℕ}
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

/-- Homotopy-category composition equality induced by a `2`-simplex `σ` in `Q`. -/
private theorem simplex2_ho_comp_eq {Q : SSet.{u}} (σ : Q _⦋2⦌) :
    have h1 : Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σ) := by
      have := congrArg (fun f ↦ f σ) (Q.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide))
      simpa using this
    have h0 : Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σ) := by
      have := congrArg (fun f ↦ f σ) (Q.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))
      simpa using this
    have h2 : Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σ) := by
      have := congrArg (fun f ↦ f σ) (Q.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))
      simpa using this.symm
    edgeHomotopyClass (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)) ≫
        eqToHom (congrArg homotopyObject h1) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) =
      eqToHom (congrArg homotopyObject h0) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) ≫
        eqToHom (congrArg homotopyObject h2.symm) := by
  intro h1 h0 h2
  let e01 : SSet.Edge (Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ)) (Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ)) :=
    SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)
  let e12 : SSet.Edge (Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ)) (Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ)) :=
    SSet.Edge.mk (Q.δ (0 : Fin 3) σ) h1.symm rfl
  let e02 : SSet.Edge (Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ)) (Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ)) :=
    SSet.Edge.mk (Q.δ (1 : Fin 3) σ) h0.symm h2.symm
  let cs : SSet.Edge.CompStruct e01 e12 e02 := ⟨σ, rfl, rfl, rfl⟩
  have hcomp : edgeHomotopyClass e01 ≫ edgeHomotopyClass e12 = edgeHomotopyClass e02 :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs.toTruncated
  have he12 : edgeHomotopyClass e12 =
      eqToHom (congrArg homotopyObject h1) ≫ edgeHomotopyClass (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) := by
    apply eq_of_heq
    have hcast : e12 = SSet.Edge.castEndpoints h1 rfl (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) := by
      ext; rw [SSet.Edge.castEndpoints_edge]; rfl
    rw [hcast]
    exact (edgeHomotopyClass_castEndpoints_heq h1 rfl _).trans (by simp)
  have he02 : edgeHomotopyClass e02 =
      eqToHom (congrArg homotopyObject h0) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) ≫
        eqToHom (congrArg homotopyObject h2.symm) := by
    apply eq_of_heq
    have hcast : e02 = SSet.Edge.castEndpoints h0 h2 (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) := by
      ext; rw [SSet.Edge.castEndpoints_edge]; rfl
    rw [hcast]
    exact (edgeHomotopyClass_castEndpoints_heq h0 h2 _).trans (by simp)
  rw [← he12, ← he02]
  exact hcomp

/-- The `1`-simplex in `Q` corresponding to a vertex of `(ihom Δ[1]).obj Q.obj`. -/
private def arrowVertexEdge (Q : SSet.QCat.{u})
    (v : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (functorQCatDiagramOfVertex Q v)

/-- Any `1`-simplex `e` in `(ihom Δ[1]).obj Q.obj` induces a commutative square in `ho(Q)`:
`src(e) ≫ ev₁(e) = ev₀(e) ≫ tgt(e)` (with explicit endpoint casts). -/
private theorem arrowEdge_ho_comm (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    let _ : SSet.Quasicategory Q.obj := Q.property
    let F : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)
    let σTop : Q.obj _⦋2⦌ := SSet.yonedaEquiv (delta1SqTriTop ≫ F)
    let σBot : Q.obj _⦋2⦌ := SSet.yonedaEquiv (delta1SqTriBot ≫ F)
    ∃ (h00 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σTop) =
          Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σBot))
      (h11 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σTop) =
          Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σBot))
      (h10 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (2 : Fin 3) σTop) =
          Q.obj.δ (1 : Fin 2) (Q.obj.δ (0 : Fin 3) σTop))
      (h01 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (2 : Fin 3) σBot) =
          Q.obj.δ (1 : Fin 2) (Q.obj.δ (0 : Fin 3) σBot)),
      edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σTop)) ≫
          eqToHom (congrArg homotopyObject h10) ≫
          edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σTop)) =
        eqToHom (congrArg homotopyObject h00) ≫
          edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σBot)) ≫
          eqToHom (congrArg homotopyObject h01) ≫
          edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σBot)) ≫
          eqToHom (congrArg homotopyObject h11.symm) := by
  let _ : SSet.Quasicategory Q.obj := Q.property
  dsimp only
  let F : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)
  let σTop : Q.obj _⦋2⦌ := SSet.yonedaEquiv (delta1SqTriTop ≫ F)
  let σBot : Q.obj _⦋2⦌ := SSet.yonedaEquiv (delta1SqTriBot ≫ F)
  have hDiag : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot := by
    rw [delta_yonedaEquiv_alr, delta_yonedaEquiv_alr]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext m φ
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      dsimp [delta1SqTriTop, delta1SqTriBot]
      change (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 0
          then (0 : Fin 2) else 1).val =
        (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 2
          then (1 : Fin 2) else 0).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      dsimp [delta1SqTriTop, delta1SqTriBot]
      change (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 2
          then (1 : Fin 2) else 0).val =
        (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 0
          then (0 : Fin 2) else 1).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
  have h10 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (2 : Fin 3) σTop) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (0 : Fin 3) σTop) := by
    have := congrArg (fun f ↦ f σTop) (Q.obj.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide))
    simpa using this
  have h01 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (2 : Fin 3) σBot) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (0 : Fin 3) σBot) := by
    have := congrArg (fun f ↦ f σBot) (Q.obj.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide))
    simpa using this
  have h00_top : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σTop) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σTop) := by
    have := congrArg (fun f ↦ f σTop) (Q.obj.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))
    simpa using this
  have h00_bot : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σBot) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σBot) := by
    have := congrArg (fun f ↦ f σBot) (Q.obj.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))
    simpa using this
  have h11_top : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σTop) =
      Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σTop) := by
    have := congrArg (fun f ↦ f σTop) (Q.obj.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))
    simpa using this.symm
  have h11_bot : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σBot) =
      Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σBot) := by
    have := congrArg (fun f ↦ f σBot) (Q.obj.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))
    simpa using this.symm
  have h00 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σTop) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σBot) :=
    h00_top.trans ((congrArg (Q.obj.δ (1 : Fin 2)) hDiag).trans h00_bot.symm)
  have h11 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σTop) =
      Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σBot) :=
    h11_top.trans ((congrArg (Q.obj.δ (0 : Fin 2)) hDiag).trans h11_bot.symm)
  refine ⟨h00, h11, h10, h01, ?_⟩
  have hTop := simplex2_ho_comp_eq σTop
  have hBot := simplex2_ho_comp_eq σBot
  have hL : edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σTop)) ≫
        eqToHom (congrArg homotopyObject h10) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σTop)) =
      eqToHom (congrArg homotopyObject h00_top) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σTop)) ≫
        eqToHom (congrArg homotopyObject h11_top.symm) := hTop
  have hR : edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σBot)) ≫
        eqToHom (congrArg homotopyObject h01) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σBot)) =
      eqToHom (congrArg homotopyObject h00_bot) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σBot)) ≫
        eqToHom (congrArg homotopyObject h11_bot.symm) := hBot
  have hR' : eqToHom (congrArg homotopyObject h00) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σBot)) ≫
        eqToHom (congrArg homotopyObject h01) ≫
        edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σBot)) ≫
        eqToHom (congrArg homotopyObject h11.symm) =
      eqToHom (congrArg homotopyObject h00) ≫
        (edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σBot)) ≫
          eqToHom (congrArg homotopyObject h01) ≫
          edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σBot))) ≫
        eqToHom (congrArg homotopyObject h11.symm) := by
    simp only [Category.assoc]
  rw [hR', hL, hR]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have : ∀ (a b : Q.obj _⦋1⦌), a = b →
      HEq (edgeHomotopyClass (SSet.Edge.mk' a)) (edgeHomotopyClass (SSet.Edge.mk' b)) := by
    rintro a _ rfl; exact HEq.rfl
  have hstrip : ∀ {a b c d : SSet.hoFunctor.obj Q.obj} (h1 : a = b) (h2 : c = d) (f : b ⟶ c),
      HEq f (eqToHom h1 ≫ f ≫ eqToHom h2) := by
    rintro _ _ _ _ rfl rfl f; simp
  exact (this _ _ hDiag).trans
    (hstrip _ _ (edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σBot))))

/-- The `0`-vertex of `Δ[1]`. -/
private def delta1Vert0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2))

/-- The `1`-vertex of `Δ[1]`. -/
private def delta1Vert1 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2))

/-- Face identification for the upper-right and lower-left triangles of an arrow edge `e`. -/
private lemma arrowEdge_faces (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    let F : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)
    let σTop : Q.obj _⦋2⦌ := SSet.yonedaEquiv (delta1SqTriTop ≫ F)
    let σBot : Q.obj _⦋2⦌ := SSet.yonedaEquiv (delta1SqTriBot ≫ F)
    Q.obj.δ (2 : Fin 3) σTop =
        arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e) ∧
    Q.obj.δ (0 : Fin 3) σTop =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e ∧
    Q.obj.δ (2 : Fin 3) σBot =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e ∧
    Q.obj.δ (0 : Fin 3) σBot =
        arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e) := by
  dsimp only
  let F : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)
  have hpre : ∀ (g : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
      (k : (Δ[1] : SSet.{u}) _⦋0⦌),
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj k).app (op ⦋1⦌)
          (SSet.yonedaEquiv g) =
        SSet.yonedaEquiv
          (((λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm k ▷ _) ≫
            MonoidalClosed.uncurry g)) := by
    intro g k
    rw [← SSet.yonedaEquiv_comp]
    congr 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [delta_yonedaEquiv_alr]
    unfold arrowVertexEdge functorQCatDiagramOfVertex
    congr 1
    conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e]
    rw [delta_yonedaEquiv_alr]
    have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e)) =
        CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
          SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
          (CornerFirstStageLocalization.unitIsoDeltaZero.hom.app (op ⦋0⦌) PUnit.unit)
      congr 1
      apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      have hlen : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      omega
    rw [h1]
    unfold MonoidalClosed.uncurry'
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    ext m φ
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 0
          then (0 : Fin 2) else 1).val = (φ.down.toOrderHom k).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 2
          then (1 : Fin 2) else 0).val = (0 : Fin 2).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
  · rw [delta_yonedaEquiv_alr]
    have he : e = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e) :=
      (Equiv.apply_symm_apply SSet.yonedaEquiv e).symm
    conv_rhs => rw [he]
    rw [hpre]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext m φ
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 0
          then (0 : Fin 2) else 1).val = (1 : Fin 2).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 2
          then (1 : Fin 2) else 0).val = (φ.down.toOrderHom k).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
  · rw [delta_yonedaEquiv_alr]
    have he : e = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e) :=
      (Equiv.apply_symm_apply SSet.yonedaEquiv e).symm
    conv_rhs => rw [he]
    rw [hpre]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext m φ
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 2
          then (1 : Fin 2) else 0).val = (0 : Fin 2).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 0
          then (0 : Fin 2) else 1).val = (φ.down.toOrderHom k).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
  · rw [delta_yonedaEquiv_alr]
    unfold arrowVertexEdge functorQCatDiagramOfVertex
    congr 1
    conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e]
    rw [delta_yonedaEquiv_alr]
    have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e)) =
        CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
          SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
          (CornerFirstStageLocalization.unitIsoDeltaZero.hom.app (op ⦋0⦌) PUnit.unit)
      congr 1
      apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      have hlen : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      omega
    rw [h1]
    unfold MonoidalClosed.uncurry'
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    ext m φ
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 2
          then (1 : Fin 2) else 0).val = (φ.down.toOrderHom k).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide
    · apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      change (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom (φ.down.toOrderHom k) = 0
          then (0 : Fin 2) else 1).val = (1 : Fin 2).val
      generalize φ.down.toOrderHom k = x
      fin_cases x <;> decide

/-- An edge `e` in `(ihom Δ[1]).obj Q.obj` yields a commutative square in `ho(Q)` between
its source arrow, `ev₁(e)`, `ev₀(e)`, and its target arrow. -/
private lemma arrowEdge_ho_square (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    let a := arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e)
    let b := arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e)
    let e0 := (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e
    let e1 := (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e
    ∃ (h00 : Q.obj.δ (1 : Fin 2) a = Q.obj.δ (1 : Fin 2) e0)
      (h11 : Q.obj.δ (0 : Fin 2) e1 = Q.obj.δ (0 : Fin 2) b)
      (h10 : Q.obj.δ (0 : Fin 2) a = Q.obj.δ (1 : Fin 2) e1)
      (h01 : Q.obj.δ (0 : Fin 2) e0 = Q.obj.δ (1 : Fin 2) b),
      edgeHomotopyClass (SSet.Edge.mk' a) ≫
          eqToHom (congrArg homotopyObject h10) ≫
          edgeHomotopyClass (SSet.Edge.mk' e1) =
        eqToHom (congrArg homotopyObject h00) ≫
          edgeHomotopyClass (SSet.Edge.mk' e0) ≫
          eqToHom (congrArg homotopyObject h01) ≫
          edgeHomotopyClass (SSet.Edge.mk' b) ≫
          eqToHom (congrArg homotopyObject h11.symm) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4⟩ := arrowEdge_faces Q e
  obtain ⟨h00, h11, h10, h01, hcomm⟩ := arrowEdge_ho_comm Q e
  have hrepl : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Q.obj _⦋1⦌}
      (_ha : a₁ = a₂) (_hb : b₁ = b₂) (_hc : c₁ = c₂) (_hd : d₁ = d₂)
      (h00 : Q.obj.δ (1 : Fin 2) a₁ = Q.obj.δ (1 : Fin 2) c₁)
      (h11 : Q.obj.δ (0 : Fin 2) b₁ = Q.obj.δ (0 : Fin 2) d₁)
      (h10 : Q.obj.δ (0 : Fin 2) a₁ = Q.obj.δ (1 : Fin 2) b₁)
      (h01 : Q.obj.δ (0 : Fin 2) c₁ = Q.obj.δ (1 : Fin 2) d₁),
      edgeHomotopyClass (SSet.Edge.mk' a₁) ≫ eqToHom (congrArg homotopyObject h10) ≫
        edgeHomotopyClass (SSet.Edge.mk' b₁) =
      eqToHom (congrArg homotopyObject h00) ≫ edgeHomotopyClass (SSet.Edge.mk' c₁) ≫
        eqToHom (congrArg homotopyObject h01) ≫ edgeHomotopyClass (SSet.Edge.mk' d₁) ≫
        eqToHom (congrArg homotopyObject h11.symm) →
      ∃ (h00' : Q.obj.δ (1 : Fin 2) a₂ = Q.obj.δ (1 : Fin 2) c₂)
        (h11' : Q.obj.δ (0 : Fin 2) b₂ = Q.obj.δ (0 : Fin 2) d₂)
        (h10' : Q.obj.δ (0 : Fin 2) a₂ = Q.obj.δ (1 : Fin 2) b₂)
        (h01' : Q.obj.δ (0 : Fin 2) c₂ = Q.obj.δ (1 : Fin 2) d₂),
        edgeHomotopyClass (SSet.Edge.mk' a₂) ≫ eqToHom (congrArg homotopyObject h10') ≫
          edgeHomotopyClass (SSet.Edge.mk' b₂) =
        eqToHom (congrArg homotopyObject h00') ≫ edgeHomotopyClass (SSet.Edge.mk' c₂) ≫
          eqToHom (congrArg homotopyObject h01') ≫ edgeHomotopyClass (SSet.Edge.mk' d₂) ≫
          eqToHom (congrArg homotopyObject h11'.symm) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl h00 h11 h10 h01 hcomm
    exact ⟨h00, h11, h10, h01, hcomm⟩
  exact hrepl h1 h2 h3 h4 h00 h11 h10 h01 hcomm

/-- If an edge `e` in `(ihom Δ[1]).obj Q.obj` is an equivalence, then its source arrow is an
equivalence in `Q` iff its target arrow is an equivalence in `Q`. -/
private lemma arrowEdge_equiv_iff (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (he : EdgeIsEquivalence (SSet.Edge.mk' e)) :
    EdgeIsEquivalence
      (SSet.Edge.mk' (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e))) ↔
    EdgeIsEquivalence
      (SSet.Edge.mk' (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e))) := by
  have he0 : EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e)) :=
    edgeIsEquivalence_of_edge_eq
      (SSet.Edge.mk'
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e))
      ((SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0))
      rfl
      (he.map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0))
  have he1 : EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e)) :=
    edgeIsEquivalence_of_edge_eq
      (SSet.Edge.mk'
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e))
      ((SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1))
      rfl
      (he.map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1))
  obtain ⟨h00, h11, h10, h01, hcomm⟩ := arrowEdge_ho_square Q e
  have : IsIso (edgeHomotopyClass (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e))) := he0
  have : IsIso (edgeHomotopyClass (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e))) := he1
  have : IsIso (eqToHom (congrArg homotopyObject h00)) :=
    (eqToIso (congrArg homotopyObject h00)).isIso_hom
  have : IsIso (eqToHom (congrArg homotopyObject h10)) :=
    (eqToIso (congrArg homotopyObject h10)).isIso_hom
  have : IsIso (eqToHom (congrArg homotopyObject h01)) :=
    (eqToIso (congrArg homotopyObject h01)).isIso_hom
  have : IsIso (eqToHom (congrArg homotopyObject h11.symm)) :=
    (eqToIso (congrArg homotopyObject h11.symm)).isIso_hom
  constructor
  · intro ha
    have : IsIso (edgeHomotopyClass (SSet.Edge.mk'
        (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e)))) := ha
    have hL : IsIso (eqToHom (congrArg homotopyObject h00) ≫
        edgeHomotopyClass (SSet.Edge.mk'
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e)) ≫
        eqToHom (congrArg homotopyObject h01) ≫
        edgeHomotopyClass (SSet.Edge.mk'
          (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e))) ≫
        eqToHom (congrArg homotopyObject h11.symm)) := by
      rw [← hcomm]; infer_instance
    have h1 : IsIso (edgeHomotopyClass (SSet.Edge.mk'
        (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e))) ≫
        eqToHom (congrArg homotopyObject h11.symm)) := by
      have h' : IsIso ((eqToHom (congrArg homotopyObject h00) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e)) ≫
          eqToHom (congrArg homotopyObject h01)) ≫
          (edgeHomotopyClass (SSet.Edge.mk'
            (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e))) ≫
          eqToHom (congrArg homotopyObject h11.symm))) := by
        simpa only [Category.assoc] using hL
      exact IsIso.of_isIso_comp_left
        (eqToHom (congrArg homotopyObject h00) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e)) ≫
          eqToHom (congrArg homotopyObject h01)) _
    exact IsIso.of_isIso_comp_right _ (eqToHom (congrArg homotopyObject h11.symm))
  · intro hb
    have : IsIso (edgeHomotopyClass (SSet.Edge.mk'
        (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e)))) := hb
    have hR : IsIso (edgeHomotopyClass (SSet.Edge.mk'
        (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e))) ≫
        eqToHom (congrArg homotopyObject h10) ≫
        edgeHomotopyClass (SSet.Edge.mk'
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e))) := by
      rw [hcomm]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (eqToHom (congrArg homotopyObject h10) ≫
        edgeHomotopyClass (SSet.Edge.mk'
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e)))

private lemma hoFunctor_map_comp_heq {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {a b : SSet.hoFunctor.obj X} (m : a ⟶ b) :
    HEq ((SSet.hoFunctor.map g).toFunctor.map ((SSet.hoFunctor.map f).toFunctor.map m))
      ((SSet.hoFunctor.map (f ≫ g)).toFunctor.map m) := by
  have hfg : SSet.hoFunctor.map f ≫ SSet.hoFunctor.map g = SSet.hoFunctor.map (f ≫ g) :=
    (SSet.hoFunctor.map_comp f g).symm
  have h : ∀ (F G : SSet.hoFunctor.obj X ⟶ SSet.hoFunctor.obj Z), F = G →
      HEq (F.toFunctor.map m) (G.toFunctor.map m) := by
    rintro F _ rfl; exact HEq.rfl
  exact h (SSet.hoFunctor.map f ≫ SSet.hoFunctor.map g) (SSet.hoFunctor.map (f ≫ g)) hfg

private lemma hoFunctor_map_eq_heq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    {a b : SSet.hoFunctor.obj X} (m : a ⟶ b) :
    HEq ((SSet.hoFunctor.map f).toFunctor.map m) ((SSet.hoFunctor.map g).toFunctor.map m) := by
  cases h; exact HEq.rfl

private lemma hoFunctor_map_id_heq {X : SSet.{u}} {a b : SSet.hoFunctor.obj X} (m : a ⟶ b) :
    HEq ((SSet.hoFunctor.map (𝟙 X)).toFunctor.map m) m := by
  have hid : SSet.hoFunctor.map (𝟙 X) = 𝟙 (SSet.hoFunctor.obj X) := SSet.hoFunctor.map_id X
  have h : ∀ (F G : SSet.hoFunctor.obj X ⟶ SSet.hoFunctor.obj X), F = G →
      HEq (F.toFunctor.map m) (G.toFunctor.map m) := by
    rintro F _ rfl; exact HEq.rfl
  exact h (SSet.hoFunctor.map (𝟙 X)) (𝟙 (SSet.hoFunctor.obj X)) hid

private lemma heq_strip_eqToHom {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : c = d) (f : b ⟶ c) :
    HEq (eqToHom h1 ≫ f ≫ eqToHom h2) f := by
  cases h1; cases h2; simp

private lemma heq_map_strip_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b c d : C} (h1 : a = b) (h2 : c = d) (f : b ⟶ c) :
    HEq (F.map (eqToHom h1 ≫ f ≫ eqToHom h2)) (F.map f) := by
  cases h1; cases h2; simp

/-- Convert a morphism in `ho(Y)` between vertices `v₀, v₁` into a `2`-morphism
`vertexMap Y v₀ ⟶ vertexMap Y v₁` in `SSet.QCat.bicategory`. -/
private def twoCellOfHoHom {Y : SSet.QCat.{u}} {v₀ v₁ : Y.obj _⦋0⦌}
    (m : homotopyObject v₀ ⟶ homotopyObject v₁) :
    vertexMap Y v₀ ⟶ vertexMap Y v₁ :=
  have hv₀ : ((SSet.hoFunctor.map (functorQCatUnitIso Y).inv.hom).toFunctor.obj
      (homotopyObject v₀)) = CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Y v₀) := by
    have h1 := congrArg ((functorQCatUnitIso Y).inv.hom.app (op ⦋0⦌))
      (ihomDeltaZeroUnitIso_hom_vertexMap Y v₀)
    have hinv : ((functorQCatUnitIso Y).hom.hom ≫ (functorQCatUnitIso Y).inv.hom).app (op ⦋0⦌) =
        𝟙 _ := by
      have h := congrArg (fun f ↦ f.hom) (functorQCatUnitIso Y).hom_inv_id
      exact congrArg (fun f ↦ f.app (op ⦋0⦌)) h
    have h2 : (functorQCatUnitIso Y).inv.hom.app (op ⦋0⦌) v₀ =
        SSet.unitHomEquiv ((ihom (𝟙_ SSet.{u})).obj Y.obj)
          (MonoidalClosed.curry' (vertexMap Y v₀).hom) := by
      rw [← h1]
      exact ConcreteCategory.congr_hom hinv _
    exact congrArg homotopyObject h2
  have hv₁ : ((SSet.hoFunctor.map (functorQCatUnitIso Y).inv.hom).toFunctor.obj
      (homotopyObject v₁)) = CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Y v₁) := by
    have h1 := congrArg ((functorQCatUnitIso Y).inv.hom.app (op ⦋0⦌))
      (ihomDeltaZeroUnitIso_hom_vertexMap Y v₁)
    have hinv : ((functorQCatUnitIso Y).hom.hom ≫ (functorQCatUnitIso Y).inv.hom).app (op ⦋0⦌) =
        𝟙 _ := by
      have h := congrArg (fun f ↦ f.hom) (functorQCatUnitIso Y).hom_inv_id
      exact congrArg (fun f ↦ f.app (op ⦋0⦌)) h
    have h2 : (functorQCatUnitIso Y).inv.hom.app (op ⦋0⦌) v₁ =
        SSet.unitHomEquiv ((ihom (𝟙_ SSet.{u})).obj Y.obj)
          (MonoidalClosed.curry' (vertexMap Y v₁).hom) := by
      rw [← h1]
      exact ConcreteCategory.congr_hom hinv _
    exact congrArg homotopyObject h2
  CategoryTheory.CatEnrichedOrdinary.Hom.mk
    (eqToHom hv₀.symm ≫
      (SSet.hoFunctor.map (functorQCatUnitIso Y).inv.hom).toFunctor.map m ≫
      eqToHom hv₁)

/-- Convert a `2`-morphism `vertexMap Y v₀ ⟶ vertexMap Y v₁` in `SSet.QCat.bicategory` into a
morphism `homotopyObject v₀ ⟶ homotopyObject v₁` in `ho(Y)`. -/
private def hoHomOfTwoCell {Y : SSet.QCat.{u}} {v₀ v₁ : Y.obj _⦋0⦌}
    (α : vertexMap Y v₀ ⟶ vertexMap Y v₁) :
    homotopyObject v₀ ⟶ homotopyObject v₁ :=
  eqToHom (congrArg homotopyObject (ihomDeltaZeroUnitIso_hom_vertexMap Y v₀)).symm ≫
    (SSet.hoFunctor.map (functorQCatUnitIso Y).hom.hom).toFunctor.map
      (CategoryTheory.CatEnrichedOrdinary.Hom.base α) ≫
    eqToHom (congrArg homotopyObject (ihomDeltaZeroUnitIso_hom_vertexMap Y v₁))

private lemma hoHomOfTwoCell_id {Y : SSet.QCat.{u}} (v : Y.obj _⦋0⦌) :
    hoHomOfTwoCell (𝟙 (vertexMap Y v)) = 𝟙 (homotopyObject v) := by
  unfold hoHomOfTwoCell
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_id, CategoryTheory.Functor.map_id]
  have h : ∀ {a b : SSet.hoFunctor.obj Y.obj} (e : a = b),
      eqToHom e.symm ≫ 𝟙 a ≫ eqToHom e = 𝟙 b := by
    rintro _ _ rfl; simp
  exact h _

private lemma hoHomOfTwoCell_comp {Y : SSet.QCat.{u}} {v₀ v₁ v₂ : Y.obj _⦋0⦌}
    (α : vertexMap Y v₀ ⟶ vertexMap Y v₁) (β : vertexMap Y v₁ ⟶ vertexMap Y v₂) :
    hoHomOfTwoCell (α ≫ β) = hoHomOfTwoCell α ≫ hoHomOfTwoCell β := by
  unfold hoHomOfTwoCell
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma hoHomOfTwoCell_twoCellOfHoHom {Y : SSet.QCat.{u}} {v₀ v₁ : Y.obj _⦋0⦌}
    (m : homotopyObject v₀ ⟶ homotopyObject v₁) :
    hoHomOfTwoCell (twoCellOfHoHom m) = m := by
  unfold hoHomOfTwoCell twoCellOfHoHom
  apply eq_of_heq
  have hid : (functorQCatUnitIso Y).inv.hom ≫ (functorQCatUnitIso Y).hom.hom = 𝟙 Y.obj :=
    congrArg (fun f ↦ f.hom) (functorQCatUnitIso Y).inv_hom_id
  refine (heq_strip_eqToHom _ _ _).trans ?_
  refine (heq_map_strip_eqToHom (SSet.hoFunctor.map (functorQCatUnitIso Y).hom.hom).toFunctor
    _ _ _).trans ?_
  exact (hoFunctor_map_comp_heq (functorQCatUnitIso Y).inv.hom
      (functorQCatUnitIso Y).hom.hom m).trans
    ((hoFunctor_map_eq_heq hid m).trans (hoFunctor_map_id_heq m))

private lemma twoCellOfHoHom_hoHomOfTwoCell {Y : SSet.QCat.{u}} {v₀ v₁ : Y.obj _⦋0⦌}
    (α : vertexMap Y v₀ ⟶ vertexMap Y v₁) :
    twoCellOfHoHom (hoHomOfTwoCell α) = α := by
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  unfold twoCellOfHoHom hoHomOfTwoCell
  apply eq_of_heq
  have hid : (functorQCatUnitIso Y).hom.hom ≫ (functorQCatUnitIso Y).inv.hom =
      𝟙 ((ihom (𝟙_ SSet.{u})).obj Y.obj) :=
    congrArg (fun f ↦ f.hom) (functorQCatUnitIso Y).hom_inv_id
  dsimp only
  refine (heq_strip_eqToHom _ _ _).trans ?_
  refine (heq_map_strip_eqToHom (SSet.hoFunctor.map (functorQCatUnitIso Y).inv.hom).toFunctor
    _ _ _).trans ?_
  exact (hoFunctor_map_comp_heq (functorQCatUnitIso Y).hom.hom
      (functorQCatUnitIso Y).inv.hom (CategoryTheory.CatEnrichedOrdinary.Hom.base α)).trans
    ((hoFunctor_map_eq_heq hid (CategoryTheory.CatEnrichedOrdinary.Hom.base α)).trans
      (hoFunctor_map_id_heq (CategoryTheory.CatEnrichedOrdinary.Hom.base α)))

private lemma hoHomOfTwoCell_whiskerRight {Y Z : SSet.QCat.{u}} {v₀ v₁ : Y.obj _⦋0⦌}
    (α : vertexMap Y v₀ ⟶ vertexMap Y v₁) (H : Y ⟶ Z) :
    hoHomOfTwoCell
        (eqToHom (vertexMap_comp v₀ H).symm ≫ (α ▷ H) ≫ eqToHom (vertexMap_comp v₁ H)) =
      (SSet.hoFunctor.map H.hom).toFunctor.map (hoHomOfTwoCell α) := by
  unfold hoHomOfTwoCell
  apply eq_of_heq
  have hnat : (ihom (𝟙_ SSet.{u})).map H.hom ≫ (functorQCatUnitIso Z).hom.hom =
      (functorQCatUnitIso Y).hom.hom ≫ H.hom := by
    change (ihom (𝟙_ SSet.{u})).map H.hom ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Z.obj)).hom =
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Y.obj)).hom ≫ H.hom
    exact (MonoidalClosed.unitNatIso (C := SSet.{u})).inv.naturality H.hom
  have hW := qcat_base_whiskerRight_heq α H
  have hL : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
        (eqToHom (vertexMap_comp v₀ H).symm ≫ (α ▷ H) ≫ eqToHom (vertexMap_comp v₁ H)))
      (CategoryTheory.CatEnrichedOrdinary.Hom.base (α ▷ H)) := by
    have : ∀ {p₁ p₂ q₁ q₂ : stdSimplexQCatZero.{u} ⟶ Z} (hp : p₁ = p₂) (hq : q₁ = q₂) (θ : p₂ ⟶ q₁),
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom hp ≫ θ ≫ eqToHom hq))
          (CategoryTheory.CatEnrichedOrdinary.Hom.base θ) := by
      rintro _ _ _ _ rfl rfl θ; simp
    exact this _ _ _
  have hmap : HEq
      ((SSet.hoFunctor.map (functorQCatUnitIso Z).hom.hom).toFunctor.map
        (CategoryTheory.CatEnrichedOrdinary.Hom.base
          (eqToHom (vertexMap_comp v₀ H).symm ≫ (α ▷ H) ≫ eqToHom (vertexMap_comp v₁ H))))
      ((SSet.hoFunctor.map (functorQCatUnitIso Z).hom.hom).toFunctor.map
        ((SSet.hoFunctor.map ((ihom (𝟙_ SSet.{u})).map H.hom)).toFunctor.map
          (CategoryTheory.CatEnrichedOrdinary.Hom.base α))) := by
    have h1 : ∀ {a b a' b' : SSet.hoFunctor.obj ((ihom (𝟙_ SSet.{u})).obj Z.obj)}
        (f : a ⟶ b) (g : a' ⟶ b'), a = a' → b = b' → HEq f g →
        HEq ((SSet.hoFunctor.map (functorQCatUnitIso Z).hom.hom).toFunctor.map f)
          ((SSet.hoFunctor.map (functorQCatUnitIso Z).hom.hom).toFunctor.map g) := by
      rintro _ _ _ _ f _ rfl rfl h; cases h; exact HEq.rfl
    have ha : CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Z (mapVertex H v₀)) =
        (SSet.hoFunctor.map ((ihom (𝟙_ SSet.{u})).map H.hom)).toFunctor.obj
          (CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Y v₀)) := by
      have h1 : CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Z (mapVertex H v₀)) =
          CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Y v₀ ≫ H) := by
        rw [← vertexMap_comp v₀ H]
      exact h1
    have hb : CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Z (mapVertex H v₁)) =
        (SSet.hoFunctor.map ((ihom (𝟙_ SSet.{u})).map H.hom)).toFunctor.obj
          (CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Y v₁)) := by
      have h1 : CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Z (mapVertex H v₁)) =
          CategoryTheory.CatEnrichedOrdinary.homEquiv (vertexMap Y v₁ ≫ H) := by
        rw [← vertexMap_comp v₁ H]
      exact h1
    exact h1 _ _ ha hb (hL.trans hW)
  refine (heq_strip_eqToHom _ _ _).trans ?_
  refine hmap.trans ?_
  refine (hoFunctor_map_comp_heq ((ihom (𝟙_ SSet.{u})).map H.hom)
      (functorQCatUnitIso Z).hom.hom (CategoryTheory.CatEnrichedOrdinary.Hom.base α)).trans ?_
  refine (hoFunctor_map_eq_heq hnat (CategoryTheory.CatEnrichedOrdinary.Hom.base α)).trans ?_
  refine (hoFunctor_map_comp_heq (functorQCatUnitIso Y).hom.hom H.hom
      (CategoryTheory.CatEnrichedOrdinary.Hom.base α)).symm.trans ?_
  exact (heq_map_strip_eqToHom (SSet.hoFunctor.map H.hom).toFunctor _ _ _).symm

private lemma isIso_twoCell_of_hoHom_isIso {Y : SSet.QCat.{u}} {v₀ v₁ : Y.obj _⦋0⦌}
    (α : vertexMap Y v₀ ⟶ vertexMap Y v₁) (h : IsIso (hoHomOfTwoCell α)) :
    IsIso α := by
  refine ⟨⟨twoCellOfHoHom (inv (hoHomOfTwoCell α)), ?_, ?_⟩⟩
  · rw [← twoCellOfHoHom_hoHomOfTwoCell (α ≫ twoCellOfHoHom (inv (hoHomOfTwoCell α))),
      hoHomOfTwoCell_comp, hoHomOfTwoCell_twoCellOfHoHom, IsIso.hom_inv_id,
      ← hoHomOfTwoCell_id, twoCellOfHoHom_hoHomOfTwoCell]
  · rw [← twoCellOfHoHom_hoHomOfTwoCell (twoCellOfHoHom (inv (hoHomOfTwoCell α)) ≫ α),
      hoHomOfTwoCell_comp, hoHomOfTwoCell_twoCellOfHoHom, IsIso.inv_hom_id,
      ← hoHomOfTwoCell_id, twoCellOfHoHom_hoHomOfTwoCell]

private lemma isIso_whiskerRight_of_hoMap_isIso {Y Z : SSet.QCat.{u}} {v₀ v₁ : Y.obj _⦋0⦌}
    (α : vertexMap Y v₀ ⟶ vertexMap Y v₁) (H : Y ⟶ Z)
    (h : IsIso ((SSet.hoFunctor.map H.hom).toFunctor.map (hoHomOfTwoCell α))) :
    IsIso (α ▷ H) := by
  have h' : IsIso (eqToHom (vertexMap_comp v₀ H).symm ≫ (α ▷ H) ≫
      eqToHom (vertexMap_comp v₁ H)) := by
    apply isIso_twoCell_of_hoHom_isIso
    rw [hoHomOfTwoCell_whiskerRight]
    exact h
  have : IsIso (eqToHom (vertexMap_comp v₀ H).symm) :=
    (eqToIso (vertexMap_comp v₀ H).symm).isIso_hom
  have : IsIso (eqToHom (vertexMap_comp v₁ H)) :=
    (eqToIso (vertexMap_comp v₁ H)).isIso_hom
  have h1 : IsIso ((α ▷ H) ≫ eqToHom (vertexMap_comp v₁ H)) :=
    IsIso.of_isIso_comp_left (eqToHom (vertexMap_comp v₀ H).symm) _
  exact IsIso.of_isIso_comp_right (α ▷ H) (eqToHom (vertexMap_comp v₁ H))

/-- The left vertical edge `(0, 0) → (0, 1)` of a square vertex in `(ihom SquareShape).obj Q.obj`. -/
private def squareLeftVertEdge (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (squareLeftVertInclusion ≫ functorQCatDiagramOfVertex Q sq)

/-- The right vertical edge `(1, 0) → (1, 1)` of a square vertex in `(ihom SquareShape).obj Q.obj`. -/
private def squareRightVertEdge (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (squareRightVertInclusion ≫ functorQCatDiagramOfVertex Q sq)

/-- The right leg `zero → right` of a span vertex in `(ihom PushoutCornerShape).obj Q.obj`. -/
private def pushoutCornerRightLeg (Q : SSet.QCat.{u})
    (span : ((ihom PushoutCornerShape.{u}).obj Q.obj) _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (pushoutCornerRightLegInclusion ≫ functorQCatDiagramOfVertex Q span)

/-- Uncurrying a map postcomposed with `MonoidalClosed.pre f`. -/
private lemma uncurry_comp_pre {K L A X : SSet.{u}} (f : K ⟶ L) (g : A ⟶ (ihom L).obj X) :
    MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre f).app X) =
      (f ▷ A) ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, ← Category.assoc,
    MonoidalCategory.whisker_exchange, Category.assoc]
  rfl

private lemma uncurry'_comp_pre {K L X : SSet.{u}} (f : K ⟶ L) (g : 𝟙_ SSet.{u} ⟶ (ihom L).obj X) :
    MonoidalClosed.uncurry' (g ≫ (MonoidalClosed.pre f).app X) =
      f ≫ MonoidalClosed.uncurry' g := by
  unfold MonoidalClosed.uncurry'
  rw [uncurry_comp_pre, ← Category.assoc,
    ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]

/-- Naturality of `internalHomEvaluationAtVertex` under precomposition. -/
private lemma pre_comp_internalHomEvaluationAtVertex {K L : SSet.{u}} (f : K ⟶ L)
    (X : SSet.{u}) (k : K _⦋0⦌) :
    (MonoidalClosed.pre f).app X ≫ internalHomEvaluationAtVertex K X k =
      internalHomEvaluationAtVertex L X (f.app (op ⦋0⦌) k) := by
  unfold internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1
  change (𝟙_ SSet.{u} ◁ (MonoidalClosed.pre f).app X) ≫
      ((SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj X)) ≫ (ihom.ev K).app X = _
  rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
  have hev : (K ◁ (MonoidalClosed.pre f).app X) ≫ (ihom.ev K).app X =
      (f ▷ ((ihom L).obj X)) ≫ (ihom.ev L).app X := by
    simp
  rw [hev, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
  have hk : (SSet.unitHomEquiv K).symm k ≫ f =
      (SSet.unitHomEquiv L).symm (f.app (op ⦋0⦌) k) := by
    apply (SSet.unitHomEquiv L).injective
    rw [Equiv.apply_symm_apply]
    simp [SSet.unitHomEquiv]
  rw [hk]
  rfl

/-- Degenerate edge `σ 0 v` in any quasicategory is an equivalence. -/
private lemma edgeIsEquivalence_degenerate_alr {Q : SSet.{u}} [SSet.Quasicategory Q]
    (v : Q _⦋0⦌) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.σ (0 : Fin 1) v)) := by
  have h1 : Q.δ (1 : Fin 2) (Q.σ (0 : Fin 1) v) = v := by
    simpa using congrArg (fun f ↦ f v) (Q.δ_comp_σ_succ (n := 0) (i := 0))
  have h0 : Q.δ (0 : Fin 2) (Q.σ (0 : Fin 1) v) = v := by
    simpa using congrArg (fun f ↦ f v) (Q.δ_comp_σ_self (n := 0) (i := 0))
  have hid : edgeHomotopyClass (SSet.Edge.mk' (Q.σ (0 : Fin 1) v)) =
      eqToHom (congrArg homotopyObject h1) ≫ eqToHom (congrArg homotopyObject h0.symm) := by
    apply eq_of_heq
    have hcast : SSet.Edge.mk' (Q.σ (0 : Fin 1) v) =
        SSet.Edge.castEndpoints h1 h0 (SSet.Edge.id v) := by
      ext; rw [SSet.Edge.castEndpoints_edge]; rfl
    rw [hcast]
    have hhom : edgeHomotopyClass (SSet.Edge.id v) = 𝟙 (homotopyObject v) :=
      SSet.Truncated.HomotopyCategory.homMk_id _
    refine (edgeHomotopyClass_castEndpoints_heq h1 h0 (SSet.Edge.id v)).trans ?_
    rw [hhom]
    have hstrip : ∀ {a b c : SSet.hoFunctor.obj Q} (e1 : a = b) (e2 : b = c),
        HEq (𝟙 b) (eqToHom e1 ≫ eqToHom e2) := by
      rintro _ _ _ rfl rfl; simp
    exact hstrip _ _
  change IsIso (edgeHomotopyClass (SSet.Edge.mk' (Q.σ (0 : Fin 1) v)))
  rw [hid]
  have : IsIso (eqToHom (congrArg homotopyObject h1)) :=
    (eqToIso (congrArg homotopyObject h1)).isIso_hom
  have : IsIso (eqToHom (congrArg homotopyObject h0.symm)) :=
    (eqToIso (congrArg homotopyObject h0.symm)).isIso_hom
  infer_instance

/-- Homotopy-category class of a degenerate edge `σ 0 v` is `eqToHom`. -/
private lemma edgeHomotopyClass_degenerate_alr {Q : SSet.{u}} [SSet.Quasicategory Q]
    (v : Q _⦋0⦌) :
    ∃ h : Q.δ (1 : Fin 2) (Q.σ (0 : Fin 1) v) = Q.δ (0 : Fin 2) (Q.σ (0 : Fin 1) v),
      edgeHomotopyClass (SSet.Edge.mk' (Q.σ (0 : Fin 1) v)) =
        eqToHom (congrArg homotopyObject h) := by
  have h1 : Q.δ (1 : Fin 2) (Q.σ (0 : Fin 1) v) = v := by
    simpa using congrArg (fun f ↦ f v) (Q.δ_comp_σ_succ (n := 0) (i := 0))
  have h0 : Q.δ (0 : Fin 2) (Q.σ (0 : Fin 1) v) = v := by
    simpa using congrArg (fun f ↦ f v) (Q.δ_comp_σ_self (n := 0) (i := 0))
  refine ⟨h1.trans h0.symm, ?_⟩
  apply eq_of_heq
  have hcast : SSet.Edge.mk' (Q.σ (0 : Fin 1) v) =
      SSet.Edge.castEndpoints h1 h0 (SSet.Edge.id v) := by
    ext; rw [SSet.Edge.castEndpoints_edge]; rfl
  rw [hcast]
  refine (edgeHomotopyClass_castEndpoints_heq h1 h0 (SSet.Edge.id v)).trans ?_
  have hhom : edgeHomotopyClass (SSet.Edge.id v) = 𝟙 (homotopyObject v) :=
    SSet.Truncated.HomotopyCategory.homMk_id _
  rw [hhom]
  have hstrip : ∀ {a b c : SSet.hoFunctor.obj Q} (e1 : a = b) (e2 : b = c),
      HEq (𝟙 b) (eqToHom (e1.trans e2)) := by
    rintro _ _ _ rfl rfl; simp
  exact hstrip (congrArg homotopyObject h1) (congrArg homotopyObject h0.symm)

/-- The vertical-collapse edge `sq_top ⟶ sq` in `(ihom SquareShape).obj Q.obj`. -/
private def collapseEdge (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) :
    ((ihom SquareShape.{u}).obj Q.obj) _⦋1⦌ :=
  SSet.yonedaEquiv
    (MonoidalClosed.curry (squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq))

private lemma collapseEdge_tgt (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) :
    ((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) (collapseEdge Q sq) = sq := by
  unfold collapseEdge
  rw [delta_yonedaEquiv_alr]
  apply (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm.injective
  let g : (Δ[1] : SSet.{u}) ⟶ (ihom SquareShape.{u}).obj Q.obj :=
    MonoidalClosed.curry (squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq)
  have h1 : (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm
      (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ g)) =
      CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
        SSet.stdSimplex.δ (0 : Fin 2) ≫ g := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫ g).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      (SSet.stdSimplex.δ (0 : Fin 2) ≫ g).app (op ⦋0⦌)
        (CornerFirstStageLocalization.unitIsoDeltaZero.hom.app (op ⦋0⦌) PUnit.unit)
    congr 1
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
    have hlen : (⦋0⦌ : SimplexCategory).len = 0 := rfl
    omega
  change (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm
      (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ g)) = _
  rw [h1]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  change (SquareShape.{u} ◁ (CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
      SSet.stdSimplex.δ (0 : Fin 2))) ≫
    squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq =
    (ρ_ SquareShape.{u}).hom ≫ functorQCatDiagramOfVertex Q sq
  rw [← Category.assoc]
  congr 1

private lemma collapseEdge_eval_at_vertex (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) (k : SquareShape.{u} _⦋0⦌) :
    (internalHomEvaluationAtVertex SquareShape.{u} Q.obj k).app (op ⦋1⦌) (collapseEdge Q sq) =
      SSet.yonedaEquiv
        (((λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv SquareShape.{u}).symm k ▷ (Δ[1] : SSet.{u})) ≫
          squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq)) := by
  unfold collapseEdge
  rw [← SSet.yonedaEquiv_comp]
  congr 1

private lemma sset_whiskerRight_app {X Y Z : SSet.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ)
    (p : (X ⊗ Z).obj m) :
    (f ▷ Z).app m p = (f.app m p.1, p.2) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (CartesianMonoidalCategory.whiskerRight_fst f Z) m) p
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (CartesianMonoidalCategory.whiskerRight_snd f Z) m) p

private lemma sset_whiskerLeft_app {X Y Z : SSet.{u}} (g : Y ⟶ Z) (m : SimplexCategoryᵒᵖ)
    (p : (X ⊗ Y).obj m) :
    (X ◁ g).app m p = (p.1, g.app m p.2) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (CartesianMonoidalCategory.whiskerLeft_fst X g) m) p
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (CartesianMonoidalCategory.whiskerLeft_snd X g) m) p

private lemma squareShape_map_obj {m n : SimplexCategory}
    (f : m ⟶ n) (x : SquareShape.{u}.obj (op n)) (i : Fin (m.len + 1)) :
    ((SquareShape.{u}.map f.op) x).obj i = x.obj (f.toOrderHom i) := rfl

/-- When `k` lies on the top edge `(i, 0)`, evaluating `collapseEdge Q sq` at `k` is degenerate. -/
private lemma collapseEdge_eval_top_degenerate (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) (k : SquareShape.{u} _⦋0⦌)
    (hk : (k.obj 0).down.2 = 0) :
    (internalHomEvaluationAtVertex SquareShape.{u} Q.obj k).app (op ⦋1⦌) (collapseEdge Q sq) =
      Q.obj.σ (0 : Fin 1) ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) k) := by
  rw [collapseEdge_eval_at_vertex]
  have hσ : Q.obj.σ (0 : Fin 1) ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) k) =
      SSet.yonedaEquiv (SSet.stdSimplex.σ (0 : Fin 1) ≫
        SSet.yonedaEquiv.symm k ≫ functorQCatDiagramOfVertex Q sq) := by
    rw [SSet.yonedaEquiv_comp]
    have hnat := ConcreteCategory.congr_hom
      ((functorQCatDiagramOfVertex Q sq).naturality (SimplexCategory.σ (0 : Fin 1)).op) k
    change ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) ≫
        Q.obj.map (SimplexCategory.σ (0 : Fin 1)).op) k =
      ((functorQCatDiagramOfVertex Q sq).app (op ⦋1⦌))
        ((SSet.yonedaEquiv.symm k).app (op ⦋1⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.σ (0 : Fin 1))))
    rw [← hnat]
    change ((functorQCatDiagramOfVertex Q sq).app (op ⦋1⦌))
        ((SquareShape.{u}.map (SimplexCategory.σ (0 : Fin 1)).op) k) = _
    congr 1
  rw [hσ]; congr 1
  have hL : (λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv SquareShape.{u}).symm k ▷ (Δ[1] : SSet.{u})) ≫
        squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq =
      (((λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv SquareShape.{u}).symm k ▷ (Δ[1] : SSet.{u})) ≫
        squareVertCollapseMap) ≫ functorQCatDiagramOfVertex Q sq) := by
    simp only [Category.assoc]
  have hR : SSet.stdSimplex.σ (0 : Fin 1) ≫
        SSet.yonedaEquiv.symm k ≫ functorQCatDiagramOfVertex Q sq =
      (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm k) ≫
        functorQCatDiagramOfVertex Q sq := by
    simp only [Category.assoc]
  rw [hL, hR]
  congr 1
  ext m φ i
  · change ((squareVertCollapseMap.app m
        ((((SSet.unitHomEquiv SquareShape.{u}).symm k ▷ (Δ[1] : SSet.{u})).app m) (PUnit.unit, φ))).obj i).down.1.val =
      (((SSet.yonedaEquiv.symm k).app m ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).obj i).down.1.val
    rw [sset_whiskerRight_app, SSet.yonedaEquiv_symm_app]
    dsimp [squareVertCollapseMap, SSet.unitHomEquiv]
    rw [squareShape_map_obj, squareShape_map_obj]
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).toOrderHom i = 0 :=
      Fin.eq_zero _
    rw [h0]; split_ifs <;> rfl
  · change ((squareVertCollapseMap.app m
        ((((SSet.unitHomEquiv SquareShape.{u}).symm k ▷ (Δ[1] : SSet.{u})).app m) (PUnit.unit, φ))).obj i).down.2.val =
      (((SSet.yonedaEquiv.symm k).app m ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).obj i).down.2.val
    rw [sset_whiskerRight_app, SSet.yonedaEquiv_symm_app]
    dsimp [squareVertCollapseMap, SSet.unitHomEquiv]
    rw [squareShape_map_obj, squareShape_map_obj]
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).toOrderHom i = 0 :=
      Fin.eq_zero _
    rw [h0]
    split_ifs
    · exact congrArg Fin.val hk.symm
    · rfl

/-- Evaluating `collapseEdge Q sq` at `(0, 1)` recovers `squareLeftVertEdge Q sq`. -/
private lemma collapseEdge_eval_01 (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) :
    (internalHomEvaluationAtVertex SquareShape.{u} Q.obj squareShapeVertex01).app (op ⦋1⦌)
        (collapseEdge Q sq) =
      squareLeftVertEdge Q sq := by
  rw [collapseEdge_eval_at_vertex]
  unfold squareLeftVertEdge
  congr 1
  have hL : (λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex01 ▷ (Δ[1] : SSet.{u})) ≫
        squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq =
      (((λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex01 ▷ (Δ[1] : SSet.{u})) ≫
        squareVertCollapseMap) ≫ functorQCatDiagramOfVertex Q sq) := by
    simp only [Category.assoc]
  rw [hL]
  congr 1
  ext m φ i
  · change ((squareVertCollapseMap.app m
        ((((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex01 ▷ (Δ[1] : SSet.{u})).app m)
          (PUnit.unit, φ))).obj i).down.1.val =
      ((squareLeftVertInclusion.app m φ).obj i).down.1.val
    rw [sset_whiskerRight_app]
    dsimp [squareVertCollapseMap, SSet.unitHomEquiv, squareLeftVertInclusion]
    rw [SSet.yonedaEquiv_symm_app]
    rw [squareShape_map_obj, squareShape_map_obj]
    split_ifs <;> (generalize (SSet.stdSimplex.objEquiv φ).toOrderHom i = x; fin_cases x <;> rfl)
  · change ((squareVertCollapseMap.app m
        ((((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex01 ▷ (Δ[1] : SSet.{u})).app m)
          (PUnit.unit, φ))).obj i).down.2.val =
      ((squareLeftVertInclusion.app m φ).obj i).down.2.val
    rw [sset_whiskerRight_app]
    dsimp [squareVertCollapseMap, SSet.unitHomEquiv, squareLeftVertInclusion]
    rw [SSet.yonedaEquiv_symm_app]
    rw [squareShape_map_obj, squareShape_map_obj]
    dsimp only [SSet.stdSimplex.objEquiv, Equiv.ulift]
    generalize (SimplexCategory.Hom.toOrderHom φ.down) i = x
    fin_cases x <;> rfl

/-- Evaluating `collapseEdge Q sq` at `(1, 1)` recovers `squareRightVertEdge Q sq`. -/
private lemma collapseEdge_eval_11 (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) :
    (internalHomEvaluationAtVertex SquareShape.{u} Q.obj squareShapeVertex11).app (op ⦋1⦌)
        (collapseEdge Q sq) =
      squareRightVertEdge Q sq := by
  rw [collapseEdge_eval_at_vertex]
  unfold squareRightVertEdge
  congr 1
  have hL : (λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex11 ▷ (Δ[1] : SSet.{u})) ≫
        squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq =
      (((λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex11 ▷ (Δ[1] : SSet.{u})) ≫
        squareVertCollapseMap) ≫ functorQCatDiagramOfVertex Q sq) := by
    simp only [Category.assoc]
  rw [hL]
  congr 1
  ext m φ i
  · change ((squareVertCollapseMap.app m
        ((((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex11 ▷ (Δ[1] : SSet.{u})).app m)
          (PUnit.unit, φ))).obj i).down.1.val =
      ((squareRightVertInclusion.app m φ).obj i).down.1.val
    rw [sset_whiskerRight_app]
    dsimp [squareVertCollapseMap, SSet.unitHomEquiv, squareRightVertInclusion]
    rw [SSet.yonedaEquiv_symm_app]
    rw [squareShape_map_obj, squareShape_map_obj]
    split_ifs <;> (generalize (SSet.stdSimplex.objEquiv φ).toOrderHom i = x; fin_cases x <;> rfl)
  · change ((squareVertCollapseMap.app m
        ((((SSet.unitHomEquiv SquareShape.{u}).symm squareShapeVertex11 ▷ (Δ[1] : SSet.{u})).app m)
          (PUnit.unit, φ))).obj i).down.2.val =
      ((squareRightVertInclusion.app m φ).obj i).down.2.val
    rw [sset_whiskerRight_app]
    dsimp [squareVertCollapseMap, SSet.unitHomEquiv, squareRightVertInclusion]
    rw [SSet.yonedaEquiv_symm_app]
    rw [squareShape_map_obj, squareShape_map_obj]
    dsimp only [SSet.stdSimplex.objEquiv, Equiv.ulift]
    generalize (SimplexCategory.Hom.toOrderHom φ.down) i = x
    fin_cases x <;> rfl

/-- Restricting `collapseEdge Q sq` to `PushoutCornerShape` is an equivalence whenever
`squareLeftVertEdge Q sq` is an equivalence. -/
private lemma collapseEdge_pushoutRestriction_isEquivalence (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌)
    (hLeft : EdgeIsEquivalence (SSet.Edge.mk' (squareLeftVertEdge Q sq))) :
    EdgeIsEquivalence
      (SSet.Edge.mk' (((MonoidalClosed.pre pushoutCornerInclusion).app Q.obj).app (op ⦋1⦌)
        (collapseEdge Q sq))) := by
  have : SSet.Quasicategory Q.obj := Q.property
  apply ihom_edgeIsEquivalence_of_pointwise_alr
  intro k
  have hev : (((SSet.Edge.mk'
        (((MonoidalClosed.pre pushoutCornerInclusion).app Q.obj).app (op ⦋1⦌)
          (collapseEdge Q sq))).map
        (internalHomEvaluationAtVertex PushoutCornerShape.{u} Q.obj k)).edge) =
      (internalHomEvaluationAtVertex SquareShape.{u} Q.obj
        (pushoutCornerInclusion.app (op ⦋0⦌) k)).app (op ⦋1⦌) (collapseEdge Q sq) := by
    change ((MonoidalClosed.pre pushoutCornerInclusion).app Q.obj ≫
        internalHomEvaluationAtVertex PushoutCornerShape.{u} Q.obj k).app (op ⦋1⦌)
        (collapseEdge Q sq) = _
    have hcomm : (MonoidalClosed.pre pushoutCornerInclusion).app Q.obj ≫
        internalHomEvaluationAtVertex PushoutCornerShape.{u} Q.obj k =
        internalHomEvaluationAtVertex SquareShape.{u} Q.obj
          (pushoutCornerInclusion.app (op ⦋0⦌) k) := by
      exact pre_comp_internalHomEvaluationAtVertex pushoutCornerInclusion Q.obj k
    exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app (op ⦋1⦌)) hcomm) _
  have hk_cases : (k.obj 0).down = WalkingSpan.zero ∨
      (k.obj 0).down = WalkingSpan.left ∨
      (k.obj 0).down = WalkingSpan.right := by
    cases h : (k.obj 0).down with
    | none => left; rfl
    | some p => cases p <;> simp
  rcases hk_cases with h0 | hL | hR
  · have htop : ((pushoutCornerInclusion.app (op ⦋0⦌) k).obj 0).down.2 = 0 := by
      change (basePushoutCornerFunctor.obj (k.obj 0).down).2 = 0
      rw [h0]; rfl
    have hdeg := collapseEdge_eval_top_degenerate Q sq (pushoutCornerInclusion.app (op ⦋0⦌) k) htop
    exact edgeIsEquivalence_of_edge_eq _
      (SSet.Edge.mk' (Q.obj.σ (0 : Fin 1)
        ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌)
          (pushoutCornerInclusion.app (op ⦋0⦌) k))))
      (hev.trans hdeg)
      (edgeIsEquivalence_degenerate_alr _)
  · have htop : ((pushoutCornerInclusion.app (op ⦋0⦌) k).obj 0).down.2 = 0 := by
      change (basePushoutCornerFunctor.obj (k.obj 0).down).2 = 0
      rw [hL]; rfl
    have hdeg := collapseEdge_eval_top_degenerate Q sq (pushoutCornerInclusion.app (op ⦋0⦌) k) htop
    exact edgeIsEquivalence_of_edge_eq _
      (SSet.Edge.mk' (Q.obj.σ (0 : Fin 1)
        ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌)
          (pushoutCornerInclusion.app (op ⦋0⦌) k))))
      (hev.trans hdeg)
      (edgeIsEquivalence_degenerate_alr _)
  · have h01 : pushoutCornerInclusion.app (op ⦋0⦌) k = squareShapeVertex01 := by
      ext i
      · fin_cases i
        change (basePushoutCornerFunctor.obj (k.obj 0).down).1.val = (0 : Fin 2).val
        rw [hR]; rfl
      · fin_cases i
        change (basePushoutCornerFunctor.obj (k.obj 0).down).2.val = (1 : Fin 2).val
        rw [hR]; rfl
    rw [h01, collapseEdge_eval_01] at hev
    exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' (squareLeftVertEdge Q sq)) hev hLeft

/-- Right-vertical restriction of `sq_top = δ₁ (collapseEdge Q sq)` is degenerate. -/
private lemma collapseEdge_src_rightVert_degenerate (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) :
    arrowVertexEdge Q (((MonoidalClosed.pre squareRightVertInclusion).app Q.obj).app (op ⦋0⦌)
        (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) (collapseEdge Q sq))) =
      Q.obj.σ (0 : Fin 1) ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) squareShapeVertex10) := by
  unfold arrowVertexEdge functorQCatDiagramOfVertex collapseEdge
  rw [delta_yonedaEquiv_alr]
  have hσ : Q.obj.σ (0 : Fin 1)
        ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) squareShapeVertex10) =
      SSet.yonedaEquiv (SSet.stdSimplex.σ (0 : Fin 1) ≫
        SSet.yonedaEquiv.symm squareShapeVertex10 ≫ functorQCatDiagramOfVertex Q sq) := by
    rw [SSet.yonedaEquiv_comp]
    have hnat := ConcreteCategory.congr_hom
      ((functorQCatDiagramOfVertex Q sq).naturality (SimplexCategory.σ (0 : Fin 1)).op)
      squareShapeVertex10
    change ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) ≫
        Q.obj.map (SimplexCategory.σ (0 : Fin 1)).op) squareShapeVertex10 =
      ((functorQCatDiagramOfVertex Q sq).app (op ⦋1⦌))
        ((SSet.yonedaEquiv.symm squareShapeVertex10).app (op ⦋1⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.σ (0 : Fin 1))))
    rw [← hnat]
    change ((functorQCatDiagramOfVertex Q sq).app (op ⦋1⦌))
        ((SquareShape.{u}.map (SimplexCategory.σ (0 : Fin 1)).op) squareShapeVertex10) = _
    congr 1
  change SSet.yonedaEquiv _ = Q.obj.σ (0 : Fin 1)
    ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) squareShapeVertex10)
  rw [hσ]
  congr 1
  let g : (Δ[1] : SSet.{u}) ⟶ (ihom SquareShape.{u}).obj Q.obj :=
    MonoidalClosed.curry (squareVertCollapseMap ≫ functorQCatDiagramOfVertex Q sq)
  have h0 : MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre squareRightVertInclusion).app Q.obj).app (op ⦋0⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ g)))) =
      ((ρ_ (Δ[1] : SSet.{u})).inv ≫
        ((Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom) ≫
        ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫
        (squareRightVertInclusion ▷ (Δ[1] : SSet.{u})) ≫
        squareVertCollapseMap) ≫ functorQCatDiagramOfVertex Q sq := by
    have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre squareRightVertInclusion).app Q.obj).app (op ⦋0⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ g))) =
        CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
          SSet.stdSimplex.δ (1 : Fin 2) ≫
          (g ≫ (MonoidalClosed.pre squareRightVertInclusion).app Q.obj) := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change ((MonoidalClosed.pre squareRightVertInclusion).app Q.obj).app (op ⦋0⦌)
          ((SSet.stdSimplex.δ (1 : Fin 2) ≫ g).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        ((MonoidalClosed.pre squareRightVertInclusion).app Q.obj).app (op ⦋0⦌)
          ((SSet.stdSimplex.δ (1 : Fin 2) ≫ g).app (op ⦋0⦌)
            (CornerFirstStageLocalization.unitIsoDeltaZero.hom.app (op ⦋0⦌) PUnit.unit))
      congr 2
      apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
      have hlen : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      omega
    rw [h1]
    unfold MonoidalClosed.uncurry'
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      uncurry_comp_pre, MonoidalClosed.uncurry_curry]
    simp only [Category.assoc]
  change MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre squareRightVertInclusion).app Q.obj).app (op ⦋0⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ g)))) = _
  rw [h0]
  have hR : SSet.stdSimplex.σ (0 : Fin 1) ≫
        SSet.yonedaEquiv.symm squareShapeVertex10 ≫ functorQCatDiagramOfVertex Q sq =
      (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm squareShapeVertex10) ≫
        functorQCatDiagramOfVertex Q sq := by
    simp only [Category.assoc]
  rw [hR]
  congr 1
  ext m φ i
  · change ((squareVertCollapseMap.app m
        ((squareRightVertInclusion ▷ (Δ[1] : SSet.{u})).app m
          (((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)).app m
            (((Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom).app m
              (φ, PUnit.unit))))).obj i).down.1.val =
      (((SSet.yonedaEquiv.symm squareShapeVertex10).app m
        ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).obj i).down.1.val
    rw [sset_whiskerLeft_app, sset_whiskerLeft_app, sset_whiskerRight_app, SSet.yonedaEquiv_symm_app]
    dsimp [squareVertCollapseMap, squareRightVertInclusion, squareShapeVertex10,
      CornerFirstStageLocalization.unitIsoDeltaZero]
    rw [SSet.yonedaEquiv_symm_app]
    rw [squareShape_map_obj, squareShape_map_obj]
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).toOrderHom i = 0 :=
      Fin.eq_zero _
    rw [h0]
    split_ifs <;> (generalize (SSet.stdSimplex.objEquiv φ).toOrderHom i = x; fin_cases x <;> rfl)
  · change ((squareVertCollapseMap.app m
        ((squareRightVertInclusion ▷ (Δ[1] : SSet.{u})).app m
          (((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)).app m
            (((Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom).app m
              (φ, PUnit.unit))))).obj i).down.2.val =
      (((SSet.yonedaEquiv.symm squareShapeVertex10).app m
        ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).obj i).down.2.val
    rw [sset_whiskerLeft_app, sset_whiskerLeft_app, sset_whiskerRight_app, SSet.yonedaEquiv_symm_app]
    dsimp [squareVertCollapseMap, squareRightVertInclusion, squareShapeVertex10,
      CornerFirstStageLocalization.unitIsoDeltaZero]
    rw [SSet.yonedaEquiv_symm_app]
    rw [squareShape_map_obj, squareShape_map_obj]
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.σ (0 : Fin 1)).app m φ)).toOrderHom i = 0 :=
      Fin.eq_zero _
    have hd1 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app m
        ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app m PUnit.unit))).toOrderHom i = 0 := by
      have hz : (SSet.stdSimplex.objEquiv
          ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app m PUnit.unit)).toOrderHom i = 0 :=
        Fin.eq_zero _
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv
          ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app m PUnit.unit)).toOrderHom i) = 0
      rw [hz]; rfl
    split_ifs with hif
    · simp [h0]
    · exact absurd hd1 hif

/-- Algebraic extraction: if `e_ρ` is a left inverse to `e_col_R` in `ho(Fun(Δ[1], Q))` whose
`ev₀(e_col_R)` and `tgt(e_ρ)` are the degenerate edge `σ 0 v₀`, and `ev₁(e_col_R) = src(e_ρ) = w'`,
then `w'` is an equivalence in `Q`. -/
private lemma edgeIsEquivalence_of_rightRetract_arrowEdge
    (Q : SSet.QCat.{u})
    {a b : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋0⦌}
    (e_ρ : SSet.Edge a b) (e_col_R : SSet.Edge b a)
    (hcomp_R : edgeHomotopyClass e_ρ ≫ edgeHomotopyClass e_col_R = 𝟙 (homotopyObject a))
    (v₀ : Q.obj _⦋0⦌) (w' : Q.obj _⦋1⦌)
    (hev0_col : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌)
      e_col_R.edge = Q.obj.σ (0 : Fin 1) v₀)
    (hev1_col : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌)
      e_col_R.edge = w')
    (htgt_deg : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_ρ.edge) =
      Q.obj.σ (0 : Fin 1) v₀)
    (hsrc_w' : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_ρ.edge) =
      w') :
    EdgeIsEquivalence (SSet.Edge.mk' w') := by
  have : SSet.Quasicategory Q.obj := Q.property
  let ev0 : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) ⟶ Q.obj :=
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0
  let ev1 : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) ⟶ Q.obj :=
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1
  have hcomp_ev1 := congrArg ((SSet.hoFunctor.map ev1).toFunctor.map) hcomp_R
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hcomp_ev1
  have hcomp_ev0 := congrArg ((SSet.hoFunctor.map ev0).toFunctor.map) hcomp_R
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hcomp_ev0
  obtain ⟨hdeg_v0, hdeg_eq0⟩ := edgeHomotopyClass_degenerate_alr v₀
  have hev0_eρ_eqToHom : ∃ h : Q.obj.δ (1 : Fin 2) (ev0.app (op ⦋1⦌) e_ρ.edge) =
      Q.obj.δ (0 : Fin 2) (ev0.app (op ⦋1⦌) e_ρ.edge),
      edgeHomotopyClass (SSet.Edge.mk' (ev0.app (op ⦋1⦌) e_ρ.edge)) =
        eqToHom (congrArg homotopyObject h) := by
    have hev0_col_cls : HEq (edgeHomotopyClass (e_col_R.map ev0))
        (eqToHom (congrArg homotopyObject hdeg_v0)) := by
      rw [← hdeg_eq0]
      have : ∀ {x₀ x₁ y₀ y₁ : Q.obj _⦋0⦌} (p q : Q.obj _⦋1⦌)
          (e1 : SSet.Edge x₀ x₁) (e2 : SSet.Edge y₀ y₁),
          e1.edge = p → e2.edge = q → p = q →
          HEq (edgeHomotopyClass e1) (edgeHomotopyClass e2) := by
        intro x₀ x₁ y₀ y₁ p q e1 e2 h1 h2 hpq
        cases hpq
        have h1' : e1 = SSet.Edge.castEndpoints
            (by rw [← e1.src_eq, h1]) (by rw [← e1.tgt_eq, h1]) (SSet.Edge.mk' p) := by
          ext; rw [SSet.Edge.castEndpoints_edge]; exact h1
        have h2' : e2 = SSet.Edge.castEndpoints
            (by rw [← e2.src_eq, h2]) (by rw [← e2.tgt_eq, h2]) (SSet.Edge.mk' p) := by
          ext; rw [SSet.Edge.castEndpoints_edge]; exact h2
        rw [h1', h2']
        exact (edgeHomotopyClass_castEndpoints_heq _ _ _).trans
          (edgeHomotopyClass_castEndpoints_heq _ _ _).symm
      exact this _ _ _ _ rfl rfl hev0_col
    have hsrc0 : Q.obj.δ (1 : Fin 2) (ev0.app (op ⦋1⦌) e_ρ.edge) = ev0.app (op ⦋0⦌) a := by
      have h2 := ConcreteCategory.congr_hom (ev0.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        e_ρ.edge
      exact h2.symm.trans (congrArg (ev0.app (op ⦋0⦌)) e_ρ.src_eq)
    have htgt0 : Q.obj.δ (0 : Fin 2) (ev0.app (op ⦋1⦌) e_ρ.edge) = ev0.app (op ⦋0⦌) b := by
      have h2 := ConcreteCategory.congr_hom (ev0.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        e_ρ.edge
      exact h2.symm.trans (congrArg (ev0.app (op ⦋0⦌)) e_ρ.tgt_eq)
    have hcol_src : ev0.app (op ⦋0⦌) b = Q.obj.δ (1 : Fin 2) (Q.obj.σ (0 : Fin 1) v₀) := by
      rw [← hev0_col]
      have h2 := ConcreteCategory.congr_hom (ev0.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        e_col_R.edge
      exact (congrArg (ev0.app (op ⦋0⦌)) e_col_R.src_eq.symm).trans h2
    have hcol_tgt : ev0.app (op ⦋0⦌) a = Q.obj.δ (0 : Fin 2) (Q.obj.σ (0 : Fin 1) v₀) := by
      rw [← hev0_col]
      have h2 := ConcreteCategory.congr_hom (ev0.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        e_col_R.edge
      exact (congrArg (ev0.app (op ⦋0⦌)) e_col_R.tgt_eq.symm).trans h2
    have hEqEnd : ev0.app (op ⦋0⦌) a = ev0.app (op ⦋0⦌) b :=
      hcol_tgt.trans (hdeg_v0.symm.trans hcol_src.symm)
    refine ⟨hsrc0.trans (hEqEnd.trans htgt0.symm), ?_⟩
    have hcol_eq : edgeHomotopyClass (e_col_R.map ev0) =
        eqToHom (congrArg homotopyObject hEqEnd.symm) := by
      apply eq_of_heq
      refine hev0_col_cls.trans ?_
      have : ∀ {x y z w : SSet.hoFunctor.obj Q.obj} (e1 : x = y) (e2 : z = w),
          x = z → y = w → HEq (eqToHom e1) (eqToHom e2) := by
        rintro _ _ _ _ rfl rfl rfl _; exact HEq.rfl
      exact this _ _ (congrArg homotopyObject hcol_src.symm) (congrArg homotopyObject hcol_tgt.symm)
    have hcomp0' : edgeHomotopyClass (e_ρ.map ev0) ≫
        eqToHom (congrArg homotopyObject hEqEnd.symm) = 𝟙 _ := by
      rw [← hcol_eq]; exact hcomp_ev0
    have heρ0 : edgeHomotopyClass (e_ρ.map ev0) =
        eqToHom (congrArg homotopyObject hEqEnd) := by
      have h := congrArg (· ≫ eqToHom (congrArg homotopyObject hEqEnd)) hcomp0'
      simpa [Category.assoc] using h
    apply eq_of_heq
    have hcast : SSet.Edge.mk' (ev0.app (op ⦋1⦌) e_ρ.edge) =
        SSet.Edge.castEndpoints hsrc0 htgt0 (e_ρ.map ev0) := by
      ext; rw [SSet.Edge.castEndpoints_edge]; rfl
    rw [hcast]
    refine (edgeHomotopyClass_castEndpoints_heq hsrc0 htgt0 (e_ρ.map ev0)).trans ?_
    rw [heρ0]
    have : ∀ {x y z w : SSet.hoFunctor.obj Q.obj} (e1 : x = y) (e2 : z = w),
        x = z → y = w → HEq (eqToHom e1) (eqToHom e2) := by
      rintro _ _ _ _ rfl rfl rfl _; exact HEq.rfl
    exact this _ _ (congrArg homotopyObject hsrc0.symm) (congrArg homotopyObject htgt0.symm)
  obtain ⟨h0_end, hev0_eq⟩ := hev0_eρ_eqToHom
  obtain ⟨h00, h11, h10, h01, hsq_comm⟩ := arrowEdge_ho_square Q e_ρ.edge
  have hsrc_heq : HEq (edgeHomotopyClass (SSet.Edge.mk'
        (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_ρ.edge))))
      (edgeHomotopyClass (SSet.Edge.mk' w')) := by
    have : ∀ p q : Q.obj _⦋1⦌, p = q →
        HEq (edgeHomotopyClass (SSet.Edge.mk' p)) (edgeHomotopyClass (SSet.Edge.mk' q)) := by
      rintro p _ rfl; exact HEq.rfl
    exact this _ _ hsrc_w'
  have htgt_heq : HEq (edgeHomotopyClass (SSet.Edge.mk'
        (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_ρ.edge))))
      (eqToHom (congrArg homotopyObject hdeg_v0)) := by
    rw [← hdeg_eq0]
    have : ∀ p q : Q.obj _⦋1⦌, p = q →
        HEq (edgeHomotopyClass (SSet.Edge.mk' p)) (edgeHomotopyClass (SSet.Edge.mk' q)) := by
      rintro p _ rfl; exact HEq.rfl
    exact this _ _ htgt_deg
  have hright_inv : edgeHomotopyClass (SSet.Edge.mk'
        (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_ρ.edge))) ≫
      eqToHom (congrArg homotopyObject h10) ≫
      edgeHomotopyClass (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge)) =
      eqToHom (congrArg homotopyObject (h00.trans (h0_end.trans (h01.trans
        ((congrArg (Q.obj.δ (1 : Fin 2)) htgt_deg).trans
          (hdeg_v0.trans ((congrArg (Q.obj.δ (0 : Fin 2)) htgt_deg).symm.trans h11.symm))))))) := by
    rw [hsq_comm, hev0_eq]
    apply eq_of_heq
    have htgt_eq : edgeHomotopyClass (SSet.Edge.mk'
          (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_ρ.edge))) =
        eqToHom (congrArg homotopyObject
          ((congrArg (Q.obj.δ (1 : Fin 2)) htgt_deg).trans
            (hdeg_v0.trans (congrArg (Q.obj.δ (0 : Fin 2)) htgt_deg).symm))) := by
      apply eq_of_heq
      refine htgt_heq.trans ?_
      have : ∀ {x y z w : SSet.hoFunctor.obj Q.obj} (e1 : x = y) (e2 : z = w),
          x = z → y = w → HEq (eqToHom e1) (eqToHom e2) := by
        rintro _ _ _ _ rfl rfl rfl _; exact HEq.rfl
      exact this _ _ (congrArg homotopyObject (congrArg (Q.obj.δ (1 : Fin 2)) htgt_deg).symm)
        (congrArg homotopyObject (congrArg (Q.obj.δ (0 : Fin 2)) htgt_deg).symm)
    rw [htgt_eq]
    simp only [eqToHom_trans]
    exact HEq.rfl
  have h1_ev1_src : Q.obj.δ (1 : Fin 2) (ev1.app (op ⦋1⦌) e_ρ.edge) = ev1.app (op ⦋0⦌) a := by
    have h2 := ConcreteCategory.congr_hom (ev1.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      e_ρ.edge
    exact h2.symm.trans (congrArg (ev1.app (op ⦋0⦌)) e_ρ.src_eq)
  have h1_ev1_tgt : Q.obj.δ (0 : Fin 2) (ev1.app (op ⦋1⦌) e_ρ.edge) = ev1.app (op ⦋0⦌) b := by
    have h2 := ConcreteCategory.congr_hom (ev1.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      e_ρ.edge
    exact h2.symm.trans (congrArg (ev1.app (op ⦋0⦌)) e_ρ.tgt_eq)
  have h1_col_src : ev1.app (op ⦋0⦌) b = Q.obj.δ (1 : Fin 2) w' := by
    rw [← hev1_col]
    have h2 := ConcreteCategory.congr_hom (ev1.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      e_col_R.edge
    exact (congrArg (ev1.app (op ⦋0⦌)) e_col_R.src_eq.symm).trans h2
  have h1_col_tgt : ev1.app (op ⦋0⦌) a = Q.obj.δ (0 : Fin 2) w' := by
    rw [← hev1_col]
    have h2 := ConcreteCategory.congr_hom (ev1.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      e_col_R.edge
    exact (congrArg (ev1.app (op ⦋0⦌)) e_col_R.tgt_eq.symm).trans h2
  let w'_cls := edgeHomotopyClass (SSet.Edge.mk' w')
  let invW' : homotopyObject (Q.obj.δ (0 : Fin 2) w') ⟶
      homotopyObject (Q.obj.δ (1 : Fin 2) w') :=
    eqToHom (congrArg homotopyObject (h1_col_tgt.symm.trans h1_ev1_src.symm)) ≫
      edgeHomotopyClass (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge)) ≫
      eqToHom (congrArg homotopyObject (h1_ev1_tgt.trans h1_col_src))
  change IsIso w'_cls
  refine ⟨⟨invW', ?_, ?_⟩⟩
  · apply eq_of_heq
    have h1 : HEq (w'_cls ≫ invW')
        (edgeHomotopyClass (SSet.Edge.mk'
            (arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_ρ.edge))) ≫
          eqToHom (congrArg homotopyObject h10) ≫
          edgeHomotopyClass (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge))) := by
      have hcomp_heq : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : SSet.hoFunctor.obj Q.obj}
          (f₁ : a₁ ⟶ b₁) (g₁ : b₁ ⟶ c₁) (f₂ : a₂ ⟶ b₂) (g₂ : b₂ ⟶ c₂),
          a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → HEq f₁ f₂ → HEq g₁ g₂ →
          HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by
        rintro _ _ _ _ _ _ f₁ g₁ f₂ g₂ rfl rfl rfl hf hg; cases hf; cases hg; exact HEq.rfl
      have hcast_inv : HEq invW'
          (eqToHom (congrArg homotopyObject h10) ≫
            edgeHomotopyClass (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge))) := by
        refine (heq_strip_eqToHom _ _ _).trans ?_
        have : ∀ {x y z : SSet.hoFunctor.obj Q.obj} (e : x = y) (f : y ⟶ z),
            HEq f (eqToHom e ≫ f) := by rintro _ _ _ rfl f; simp
        exact this (congrArg homotopyObject h10)
          (edgeHomotopyClass (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge)))
      exact hcomp_heq w'_cls invW' _ _
        (congrArg homotopyObject (congrArg (Q.obj.δ (1 : Fin 2)) hsrc_w'.symm))
        (congrArg homotopyObject (congrArg (Q.obj.δ (0 : Fin 2)) hsrc_w'.symm))
        (congrArg homotopyObject (h1_col_src.symm.trans h1_ev1_tgt.symm))
        hsrc_heq.symm hcast_inv
    refine h1.trans ?_
    rw [hright_inv]
    have : ∀ {x y z : SSet.hoFunctor.obj Q.obj} (e : x = y),
        x = z → y = z → HEq (eqToHom e) (𝟙 z) := by
      rintro _ _ _ rfl rfl _; simp
    exact this _ (congrArg homotopyObject (congrArg (Q.obj.δ (1 : Fin 2)) hsrc_w'))
      (congrArg homotopyObject (h1_ev1_tgt.trans h1_col_src))
  · have heρ_cast : e_ρ.map ev1 =
        SSet.Edge.castEndpoints h1_ev1_src.symm h1_ev1_tgt.symm
          (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge)) := by
      ext; rw [SSet.Edge.castEndpoints_edge]; rfl
    have hcol_cast : e_col_R.map ev1 =
        SSet.Edge.castEndpoints h1_col_src h1_col_tgt (SSet.Edge.mk' w') := by
      ext; rw [SSet.Edge.castEndpoints_edge]; exact hev1_col
    have heρ_eq : edgeHomotopyClass (e_ρ.map ev1) =
        eqToHom (congrArg homotopyObject h1_ev1_src.symm) ≫
          edgeHomotopyClass (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge)) ≫
          eqToHom (congrArg homotopyObject h1_ev1_tgt) := by
      apply eq_of_heq
      rw [heρ_cast]
      exact (edgeHomotopyClass_castEndpoints_heq _ _ _).trans (heq_strip_eqToHom _ _ _).symm
    have hcol_eq : edgeHomotopyClass (e_col_R.map ev1) =
        eqToHom (congrArg homotopyObject h1_col_src) ≫ w'_cls ≫
          eqToHom (congrArg homotopyObject h1_col_tgt.symm) := by
      apply eq_of_heq
      rw [hcol_cast]
      exact (edgeHomotopyClass_castEndpoints_heq _ _ _).trans (heq_strip_eqToHom _ _ _).symm
    have h1 : (eqToHom (congrArg homotopyObject h1_ev1_src.symm) ≫
          edgeHomotopyClass (SSet.Edge.mk' (ev1.app (op ⦋1⦌) e_ρ.edge)) ≫
          eqToHom (congrArg homotopyObject h1_ev1_tgt)) ≫
        (eqToHom (congrArg homotopyObject h1_col_src) ≫
          w'_cls ≫
          eqToHom (congrArg homotopyObject h1_col_tgt.symm)) = 𝟙 _ := by
      rw [← heρ_eq, ← hcol_eq]
      exact hcomp_ev1
    have h2 := congrArg (fun m ↦ eqToHom (congrArg homotopyObject h1_col_tgt.symm) ≫ m ≫
        eqToHom (congrArg homotopyObject h1_col_tgt)) h1
    simpa [invW', Category.assoc] using h2

/-- Adjunction retraction extraction: if `L_po ⊣ pushoutRestriction Q` and an edge
`e_col_edge : sq_top ⟶ L_po(span)` becomes an equivalence upon restricting to `PushoutCornerShape`,
then `e_col_edge` admits a left inverse in `ho(Fun(SquareShape, Q))`. -/
private lemma exists_ho_leftInverse_of_pushoutRestriction_isEquivalence
    (Q : SSet.QCat.{u})
    {hSquare : SSet.Quasicategory ((ihom SquareShape.{u}).obj Q.obj)}
    {hCorner : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj Q.obj)}
    (L_po : functorQCat PushoutCornerShape.{u} Q hCorner ⟶
      functorQCat SquareShape.{u} Q hSquare)
    (adj : Bicategory.Adjunction L_po (pushoutRestriction Q hSquare hCorner))
    (span : (functorQCat PushoutCornerShape.{u} Q hCorner).obj _⦋0⦌)
    {sq_top : (functorQCat SquareShape.{u} Q hSquare).obj _⦋0⦌}
    (e_col_edge : SSet.Edge sq_top (mapVertex L_po span))
    (hResIso : EdgeIsEquivalence (e_col_edge.map (pushoutRestriction Q hSquare hCorner).hom)) :
    ∃ ρ : homotopyObject (mapVertex L_po span) ⟶ homotopyObject sq_top,
      ρ ≫ edgeHomotopyClass e_col_edge = 𝟙 (homotopyObject (mapVertex L_po span)) := by
  have : SSet.Quasicategory ((ihom SquareShape.{u}).obj Q.obj) := hSquare
  have : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj Q.obj) := hCorner
  let sq := mapVertex L_po span
  let κ : vertexMap (functorQCat SquareShape.{u} Q hSquare) sq_top ⟶
      vertexMap (functorQCat SquareShape.{u} Q hSquare) sq :=
    twoCellOfHoHom (edgeHomotopyClass e_col_edge)
  have hκ_R_iso : IsIso (κ ▷ pushoutRestriction Q hSquare hCorner) := by
    apply isIso_whiskerRight_of_hoMap_isIso
    rw [hoHomOfTwoCell_twoCellOfHoHom]
    exact hResIso
  have hsq : vertexMap (functorQCat PushoutCornerShape.{u} Q hCorner) span ≫ L_po =
      vertexMap (functorQCat SquareShape.{u} Q hSquare) sq :=
    vertexMap_comp span L_po
  let κ' : vertexMap (functorQCat SquareShape.{u} Q hSquare) sq_top ⟶
      vertexMap (functorQCat PushoutCornerShape.{u} Q hCorner) span ≫ L_po :=
    κ ≫ eqToHom hsq.symm
  have hκ'_R_iso : IsIso (κ' ▷ pushoutRestriction Q hSquare hCorner) := by
    rw [Bicategory.comp_whiskerRight]
    have : IsIso (κ ▷ pushoutRestriction Q hSquare hCorner) := hκ_R_iso
    have : IsIso (eqToHom hsq.symm ▷ pushoutRestriction Q hSquare hCorner) := by
      have : IsIso (eqToHom hsq.symm) := (eqToIso hsq.symm).isIso_hom
      exact Bicategory.whiskerRight_isIso _ _
    infer_instance
  have : IsIso (κ' ▷ pushoutRestriction Q hSquare hCorner) := hκ'_R_iso
  let ρ' : vertexMap (functorQCat PushoutCornerShape.{u} Q hCorner) span ≫ L_po ⟶
      vertexMap (functorQCat SquareShape.{u} Q hSquare) sq_top :=
    adj.homEquiv₂.symm
      (adj.homEquiv₂ (𝟙 _) ≫ inv (κ' ▷ pushoutRestriction Q hSquare hCorner))
  have hρκ' : ρ' ≫ κ' = 𝟙 _ := by
    apply adj.homEquiv₂.injective
    rw [adjunction_homEquiv₂_comp, Equiv.apply_symm_apply,
      Category.assoc (adj.homEquiv₂ _), IsIso.inv_hom_id, Category.comp_id]
  let ρ : vertexMap (functorQCat SquareShape.{u} Q hSquare) sq ⟶
      vertexMap (functorQCat SquareShape.{u} Q hSquare) sq_top :=
    eqToHom hsq.symm ≫ ρ'
  have hρκ : ρ ≫ κ = 𝟙 (vertexMap (functorQCat SquareShape.{u} Q hSquare) sq) := by
    have h1 : ρ ≫ κ = eqToHom hsq.symm ≫ (ρ' ≫ κ') ≫ eqToHom hsq := by
      simp only [ρ, κ', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [h1, hρκ', Category.id_comp, eqToHom_trans, eqToHom_refl]
  refine ⟨hoHomOfTwoCell ρ, ?_⟩
  have h1 := congrArg hoHomOfTwoCell hρκ
  rw [hoHomOfTwoCell_comp, hoHomOfTwoCell_id, hoHomOfTwoCell_twoCellOfHoHom] at h1
  exact h1

/-- **Pushout of equivalences in a quasicategory** (left-vertical form): if `L_po ⊣ pushoutRestriction Q`
is a bicategorical adjunction and `sq = L_po(span)` has an equivalence as its left vertical edge,
then its right vertical edge is also an equivalence in `Q`. -/
theorem pushoutKanExtension_rightVert_isEquivalence_of_leftVert_isEquivalence
    (Q : SSet.QCat.{u})
    {hSquare : SSet.Quasicategory ((ihom SquareShape.{u}).obj Q.obj)}
    {hCorner : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj Q.obj)}
    (L_po : functorQCat PushoutCornerShape.{u} Q hCorner ⟶
      functorQCat SquareShape.{u} Q hSquare)
    (adj : Bicategory.Adjunction L_po (pushoutRestriction Q hSquare hCorner))
    (span : (functorQCat PushoutCornerShape.{u} Q hCorner).obj _⦋0⦌)
    (hLeft : EdgeIsEquivalence (SSet.Edge.mk' (squareLeftVertEdge Q (mapVertex L_po span)))) :
    EdgeIsEquivalence (SSet.Edge.mk' (squareRightVertEdge Q (mapVertex L_po span))) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom SquareShape.{u}).obj Q.obj) := hSquare
  have : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj Q.obj) := hCorner
  let sq := mapVertex L_po span
  let e_col := collapseEdge Q sq
  let sq_top : (functorQCat SquareShape.{u} Q hSquare).obj _⦋0⦌ :=
    ((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_col
  have h_tgt : ((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_col = sq :=
    collapseEdge_tgt Q sq
  let e_col_edge : SSet.Edge sq_top sq := SSet.Edge.mk e_col rfl h_tgt
  have hResIso : EdgeIsEquivalence (e_col_edge.map (pushoutRestriction Q hSquare hCorner).hom) :=
    edgeIsEquivalence_of_edge_eq _
      (SSet.Edge.mk' (((MonoidalClosed.pre pushoutCornerInclusion).app Q.obj).app (op ⦋1⦌)
        (collapseEdge Q sq))) rfl
      (collapseEdge_pushoutRestriction_isEquivalence Q sq hLeft)
  obtain ⟨ρ_ho, hho_ρκ⟩ :=
    exists_ho_leftInverse_of_pushoutRestriction_isEquivalence Q L_po adj span e_col_edge hResIso
  let resR : ((ihom SquareShape.{u}).obj Q.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj Q.obj) :=
    (MonoidalClosed.pre squareRightVertInclusion).app Q.obj
  have hho_R : (SSet.hoFunctor.map resR).toFunctor.map ρ_ho ≫
      edgeHomotopyClass (e_col_edge.map resR) = 𝟙 _ := by
    have h1 := congrArg ((SSet.hoFunctor.map resR).toFunctor.map) hho_ρκ
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1
    exact h1
  obtain ⟨e_ρ, he_ρ⟩ := exists_edge_of_hoHom_alr
    ((SSet.hoFunctor.map resR).toFunctor.map ρ_ho)
  have hcomp_R : edgeHomotopyClass e_ρ ≫ edgeHomotopyClass (e_col_edge.map resR) = 𝟙 _ := by
    rw [he_ρ]; exact hho_R
  -- Extract left inverse of `w' = squareRightVertEdge Q sq` by applying `ev₁` to `hcomp_R`.
  let ev0 := internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0
  let ev1 := internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1
  have hev0_comm : resR ≫ ev0 =
      internalHomEvaluationAtVertex SquareShape.{u} Q.obj squareShapeVertex10 := by
    refine (pre_comp_internalHomEvaluationAtVertex squareRightVertInclusion Q.obj delta1Vert0).trans ?_
    congr 1
    ext i <;> (fin_cases i; rfl)
  have hev1_comm : resR ≫ ev1 =
      internalHomEvaluationAtVertex SquareShape.{u} Q.obj squareShapeVertex11 := by
    refine (pre_comp_internalHomEvaluationAtVertex squareRightVertInclusion Q.obj delta1Vert1).trans ?_
    congr 1
    ext i <;> (fin_cases i; rfl)
  have hev0_col : (ev0.app (op ⦋1⦌)) (resR.app (op ⦋1⦌) e_col) =
      Q.obj.σ (0 : Fin 1) ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) squareShapeVertex10) := by
    have h1 : (ev0.app (op ⦋1⦌)) (resR.app (op ⦋1⦌) e_col) =
        (internalHomEvaluationAtVertex SquareShape.{u} Q.obj squareShapeVertex10).app (op ⦋1⦌)
          e_col :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hev0_comm (op ⦋1⦌)) e_col
    rw [h1]
    exact collapseEdge_eval_top_degenerate Q sq squareShapeVertex10 rfl
  have hev1_col : (ev1.app (op ⦋1⦌)) (resR.app (op ⦋1⦌) e_col) =
      squareRightVertEdge Q sq := by
    have h1 : (ev1.app (op ⦋1⦌)) (resR.app (op ⦋1⦌) e_col) =
        (internalHomEvaluationAtVertex SquareShape.{u} Q.obj squareShapeVertex11).app (op ⦋1⦌)
          e_col :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hev1_comm (op ⦋1⦌)) e_col
    rw [h1]
    exact collapseEdge_eval_11 Q sq
  have htgt_deg : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_ρ.edge) =
      Q.obj.σ (0 : Fin 1) ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) squareShapeVertex10) := by
    rw [e_ρ.tgt_eq]
    exact collapseEdge_src_rightVert_degenerate Q sq
  have hsrc_w' : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_ρ.edge) =
      squareRightVertEdge Q sq := by
    rw [e_ρ.src_eq]
    unfold arrowVertexEdge squareRightVertEdge resR functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre squareRightVertInclusion).app Q.obj).app (op ⦋0⦌) sq) =
        (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm sq ≫
          (MonoidalClosed.pre squareRightVertInclusion).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      simp [SSet.unitHomEquiv]
    exact (congrArg MonoidalClosed.uncurry' h1).trans (uncurry'_comp_pre _ _)
  exact edgeIsEquivalence_of_rightRetract_arrowEdge Q e_ρ (e_col_edge.map resR) hcomp_R
    ((functorQCatDiagramOfVertex Q sq).app (op ⦋0⦌) squareShapeVertex10)
    (squareRightVertEdge Q sq) hev0_col hev1_col htgt_deg hsrc_w'

/-- **Pushout of equivalences in a quasicategory** (span right-leg form, using the unit iso
`𝟙 ≅ L_po ≫ pushoutRestriction Q`). -/
theorem pushoutKanExtension_rightVert_isEquivalence_of_spanRightLeg_isEquivalence
    (Q : SSet.QCat.{u})
    {hSquare : SSet.Quasicategory ((ihom SquareShape.{u}).obj Q.obj)}
    {hCorner : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj Q.obj)}
    (L_po : functorQCat PushoutCornerShape.{u} Q hCorner ⟶
      functorQCat SquareShape.{u} Q hSquare)
    (adj : Bicategory.Adjunction L_po (pushoutRestriction Q hSquare hCorner))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Q hCorner) ≅
      L_po ≫ pushoutRestriction Q hSquare hCorner)
    (span : (functorQCat PushoutCornerShape.{u} Q hCorner).obj _⦋0⦌)
    (hLeg : EdgeIsEquivalence (SSet.Edge.mk' (pushoutCornerRightLeg Q span))) :
    EdgeIsEquivalence (SSet.Edge.mk' (squareRightVertEdge Q (mapVertex L_po span))) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj Q.obj) := hCorner
  apply pushoutKanExtension_rightVert_isEquivalence_of_leftVert_isEquivalence Q L_po adj span
  let e_unit := internalHomEdgeOfTwoIso eUnit
  have he_unit_eq : EdgeIsEquivalence e_unit := internalHomEdgeOfTwoIso_isEquivalence eUnit
  let evSpan := internalHomEvaluationAtVertex (functorQCat PushoutCornerShape.{u} Q hCorner).obj
    (functorQCat PushoutCornerShape.{u} Q hCorner).obj span
  let resLeg : ((ihom PushoutCornerShape.{u}).obj Q.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj Q.obj) :=
    (MonoidalClosed.pre pushoutCornerRightLegInclusion).app Q.obj
  let e_arrow : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌ :=
    resLeg.app (op ⦋1⦌) (evSpan.app (op ⦋1⦌) e_unit.edge)
  have he_arrow : EdgeIsEquivalence (SSet.Edge.mk' e_arrow) :=
    edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' e_arrow) ((e_unit.map evSpan).map resLeg) rfl
      ((he_unit_eq.map evSpan).map resLeg)
  have hiff := arrowEdge_equiv_iff Q e_arrow he_arrow
  have hsrc : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_arrow) =
      pushoutCornerRightLeg Q span := by
    have h1 : ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_arrow =
        resLeg.app (op ⦋0⦌) span := by
      have hnat1 := ConcreteCategory.congr_hom (resLeg.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (evSpan.app (op ⦋1⦌) e_unit.edge)
      have hnat2 := ConcreteCategory.congr_hom (evSpan.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        e_unit.edge
      have hsrc_u : evSpan.app (op ⦋0⦌)
          (((ihom (functorQCat PushoutCornerShape.{u} Q hCorner).obj).obj
            (functorQCat PushoutCornerShape.{u} Q hCorner).obj).δ (1 : Fin 2) e_unit.edge) =
          span := by
        rw [e_unit.src_eq]
        change ((SSet.unitHomEquiv _).symm span ≫ 𝟙 _).app (op ⦋0⦌) PUnit.unit = span
        simp [SSet.unitHomEquiv]
      exact hnat1.symm.trans (congrArg (resLeg.app (op ⦋0⦌)) (hnat2.symm.trans hsrc_u))
    rw [h1]
    unfold arrowVertexEdge pushoutCornerRightLeg resLeg functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre pushoutCornerRightLegInclusion).app Q.obj).app (op ⦋0⦌) span) =
        (SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)).symm span ≫
          (MonoidalClosed.pre pushoutCornerRightLegInclusion).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      simp [SSet.unitHomEquiv]
    exact (congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)
  have htgt : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_arrow) =
      squareLeftVertEdge Q (mapVertex L_po span) := by
    have h1 : ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_arrow =
        resLeg.app (op ⦋0⦌)
          ((pushoutRestriction Q hSquare hCorner).hom.app (op ⦋0⦌) (mapVertex L_po span)) := by
      have hnat1 := ConcreteCategory.congr_hom (resLeg.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (evSpan.app (op ⦋1⦌) e_unit.edge)
      have hnat2 := ConcreteCategory.congr_hom (evSpan.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        e_unit.edge
      have htgt_u : evSpan.app (op ⦋0⦌)
          (((ihom (functorQCat PushoutCornerShape.{u} Q hCorner).obj).obj
            (functorQCat PushoutCornerShape.{u} Q hCorner).obj).δ (0 : Fin 2) e_unit.edge) =
          (pushoutRestriction Q hSquare hCorner).hom.app (op ⦋0⦌) (mapVertex L_po span) := by
        rw [e_unit.tgt_eq]
        change ((SSet.unitHomEquiv _).symm span ≫
          (L_po ≫ pushoutRestriction Q hSquare hCorner).hom).app (op ⦋0⦌) PUnit.unit = _
        simp [SSet.unitHomEquiv, mapVertex]
      exact hnat1.symm.trans (congrArg (resLeg.app (op ⦋0⦌)) (hnat2.symm.trans htgt_u))
    rw [h1]
    unfold arrowVertexEdge squareLeftVertEdge resLeg pushoutRestriction functorQCatDiagramOfVertex
    congr 1
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre pushoutCornerRightLegInclusion).app Q.obj).app (op ⦋0⦌)
          (((MonoidalClosed.pre pushoutCornerInclusion).app Q.obj).app (op ⦋0⦌)
            (mapVertex L_po span))) =
        (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm (mapVertex L_po span) ≫
          (MonoidalClosed.pre pushoutCornerInclusion).app Q.obj ≫
          (MonoidalClosed.pre pushoutCornerRightLegInclusion).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      simp [SSet.unitHomEquiv]
    change MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre pushoutCornerRightLegInclusion).app Q.obj).app (op ⦋0⦌)
          (((MonoidalClosed.pre pushoutCornerInclusion).app Q.obj).app (op ⦋0⦌)
            (mapVertex L_po span)))) = _
    rw [h2]
    unfold MonoidalClosed.uncurry'
    rw [← Category.assoc, uncurry_comp_pre, uncurry_comp_pre,
      ← Category.assoc, ← Category.assoc]
    have hinc : pushoutCornerRightLegInclusion ≫ pushoutCornerInclusion =
        squareLeftVertInclusion := by
      unfold pushoutCornerRightLegInclusion pushoutCornerInclusion squareLeftVertInclusion
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      ext i <;> (fin_cases i <;> rfl)
    let fsq := (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm (mapVertex L_po span)
    change (((MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).inv ≫
        pushoutCornerRightLegInclusion ▷ 𝟙_ SSet.{u}) ≫
        pushoutCornerInclusion ▷ 𝟙_ SSet.{u}) ≫ MonoidalClosed.uncurry fsq =
      squareLeftVertInclusion ≫ (MonoidalCategory.rightUnitor SquareShape.{u}).inv ≫
        MonoidalClosed.uncurry fsq
    rw [Category.assoc (MonoidalCategory.rightUnitor _).inv,
      ← MonoidalCategory.comp_whiskerRight, hinc,
      ← Category.assoc, MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
  rw [hsrc, htgt] at hiff
  exact hiff.1 hLeg

end PushoutOfEquivalences

/-! ## Section 3: Direct-DG Pushout Kan Extension Preserves Saturated Right Legs -/

section DirectDGSaturatedPushout

open scoped Bicategory MonoidalCategory

attribute [local instance] baseSquareIndexCategory squareIndexCategory

local instance pushoutCornerIndexCategoryALR : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- Canonical simplicial map `Δ[1] ⊗ Δ[1] ⟶ SquareShape` sending `(a, b) ↦ (a, b)`. -/
private def squareProdToSquare :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} where
  app m := TypeCat.ofHom fun p ↦
    { obj := fun i ↦ ULift.up ((p.1.down.toOrderHom i, p.2.down.toOrderHom i))
      map := fun {i j} f ↦
        homOfLE ⟨p.1.down.toOrderHom.monotone (leOfHom f),
          p.2.down.toOrderHom.monotone (leOfHom f)⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality m n f := by
    ext p i
    · rfl
    · rfl

/-- Build an edge in `(ihom Δ[1]).obj Q.obj` from two 2-simplices with matching diagonal `δ₁`. -/
private def arrowEdgeOfTriangles (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌ :=
  SSet.yonedaEquiv
    (MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h))

private lemma edgeIsEquivalence_iff_isIso {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e ↔ IsIso (edgeHomotopyClass e) := Iff.rfl

private lemma comp_internalHomEvaluationAtVertex_alr {K Q X : SSet.{u}}
    (g : X ⟶ (ihom K).obj Q) (k : K _⦋0⦌) :
    g ≫ internalHomEvaluationAtVertex K Q k =
      (λ_ X).inv ≫ ((SSet.unitHomEquiv K).symm k ▷ X) ≫ MonoidalClosed.uncurry g := by
  unfold internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
    ← Category.assoc ((𝟙_ SSet.{u}) ◁ g), MonoidalCategory.tensorHom_def',
    ← Category.assoc ((𝟙_ SSet.{u}) ◁ g), MonoidalCategory.whiskerLeft_id, Category.comp_id,
    MonoidalCategory.whisker_exchange, Category.assoc, ← MonoidalClosed.uncurry_eq]

private lemma arrowEdgeOfTriangles_src (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2)
      (arrowEdgeOfTriangles Q σTop σBot h)) = Q.obj.δ (2 : Fin 3) σTop := by
  unfold arrowVertexEdge arrowEdgeOfTriangles functorQCatDiagramOfVertex
  rw [delta_yonedaEquiv_alr]
  have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
      (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h))) =
      CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h) := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h)).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      (SSet.stdSimplex.δ (1 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h)).app
        (op ⦋0⦌) (CornerFirstStageLocalization.unitIsoDeltaZero.hom.app (op ⦋0⦌) PUnit.unit)
    apply congrArg
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  rw [h1]
  unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  have htop : ((ρ_ (Δ[1] : SSet.{u})).inv ≫
        (Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
        (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ squareProdToSquare.{u} =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  have hcomp : ((ρ_ (Δ[1] : SSet.{u})).inv ≫
        (Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
        (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫
      (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h) =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σTop := by
    rw [← Category.assoc, htop, Category.assoc,
      squareUpperTriangleInclusion_comp_squareDiagramOfTriangles]
  have hcomp' : (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
      ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫
      (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h))) =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σTop := by
    simpa only [Category.assoc] using hcomp
  rw [hcomp']
  rw [← delta_yonedaEquiv_alr]
  simp

private lemma arrowEdgeOfTriangles_tgt (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2)
      (arrowEdgeOfTriangles Q σTop σBot h)) = Q.obj.δ (0 : Fin 3) σBot := by
  unfold arrowVertexEdge arrowEdgeOfTriangles functorQCatDiagramOfVertex
  rw [delta_yonedaEquiv_alr]
  have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
      (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h))) =
      CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h) := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h)).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      (SSet.stdSimplex.δ (0 : Fin 2) ≫
        MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h)).app
        (op ⦋0⦌) (CornerFirstStageLocalization.unitIsoDeltaZero.hom.app (op ⦋0⦌) PUnit.unit)
    apply congrArg
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext k
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  rw [h1]
  unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  have hbot : ((ρ_ (Δ[1] : SSet.{u})).inv ≫
        (Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
        (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ squareProdToSquare.{u} =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  have hcomp : ((ρ_ (Δ[1] : SSet.{u})).inv ≫
        (Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
        (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫
      (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h) =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σBot := by
    rw [← Category.assoc, hbot, Category.assoc,
      squareLowerTriangleInclusion_comp_squareDiagramOfTriangles]
  have hcomp' : (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ CornerFirstStageLocalization.unitIsoDeltaZero.hom ≫
      ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫
      (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h))) =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σBot := by
    simpa only [Category.assoc] using hcomp
  rw [hcomp']
  rw [← delta_yonedaEquiv_alr]
  simp

private lemma arrowEdgeOfTriangles_ev0 (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌)
      (arrowEdgeOfTriangles Q σTop σBot h) = Q.obj.δ (2 : Fin 3) σBot := by
  unfold arrowEdgeOfTriangles
  rw [← SSet.yonedaEquiv_comp]
  have hpre : MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h) ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0 =
      ((λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm delta1Vert0 ▷ (Δ[1] : SSet.{u})) ≫
        squareProdToSquare.{u}) ≫ squareDiagramOfTriangles σTop σBot h := by
    rw [comp_internalHomEvaluationAtVertex_alr]
    simp only [MonoidalClosed.uncurry_curry, Category.assoc]
  rw [hpre]
  have hleft : (λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm delta1Vert0 ▷ (Δ[1] : SSet.{u})) ≫
        squareProdToSquare.{u} =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [hleft, Category.assoc, squareLowerTriangleInclusion_comp_squareDiagramOfTriangles,
    ← delta_yonedaEquiv_alr]
  simp

private lemma arrowEdgeOfTriangles_ev1 (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌)
      (arrowEdgeOfTriangles Q σTop σBot h) = Q.obj.δ (0 : Fin 3) σTop := by
  unfold arrowEdgeOfTriangles
  rw [← SSet.yonedaEquiv_comp]
  have hpre : MonoidalClosed.curry (squareProdToSquare.{u} ≫ squareDiagramOfTriangles σTop σBot h) ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1 =
      ((λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm delta1Vert1 ▷ (Δ[1] : SSet.{u})) ≫
        squareProdToSquare.{u}) ≫ squareDiagramOfTriangles σTop σBot h := by
    rw [comp_internalHomEvaluationAtVertex_alr]
    simp only [MonoidalClosed.uncurry_curry, Category.assoc]
  rw [hpre]
  have hright : (λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm delta1Vert1 ▷ (Δ[1] : SSet.{u})) ≫
        squareProdToSquare.{u} =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [hright, Category.assoc, squareUpperTriangleInclusion_comp_squareDiagramOfTriangles,
    ← delta_yonedaEquiv_alr]
  simp

/-- Lift a commuting square in `ho(Q)` to a `1`-simplex of `(ihom Δ[1]).obj Q.obj` with prescribed
source edge, target edge, and vertex evaluations. -/
private lemma exists_arrowEdgeOfHoSquare (Q : SSet.QCat.{u})
    {x y x' y' : Q.obj _⦋0⦌}
    (e_src : SSet.Edge x y) (e_tgt : SSet.Edge x' y')
    (e_0 : SSet.Edge x x') (e_1 : SSet.Edge y y')
    (hcomm : edgeHomotopyClass e_src ≫ edgeHomotopyClass e_1 =
      edgeHomotopyClass e_0 ≫ edgeHomotopyClass e_tgt) :
    ∃ e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌,
      arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e) = e_src.edge ∧
      arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e) = e_tgt.edge ∧
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e = e_0.edge ∧
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) e = e_1.edge := by
  have : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨e_diag, hdiag⟩ := exists_edge_of_hoHom_alr (Q := Q.obj)
    (edgeHomotopyClass e_src ≫ edgeHomotopyClass e_1)
  let cTop := compStructOfHomotopyCompEq e_src e_1 e_diag hdiag.symm
  let cBot := compStructOfHomotopyCompEq e_0 e_tgt e_diag (hcomm.symm.trans hdiag.symm)
  have hmatch : Q.obj.δ (1 : Fin 3) cTop.simplex = Q.obj.δ (1 : Fin 3) cBot.simplex := by
    rw [cTop.d₁, cBot.d₁]
  refine ⟨arrowEdgeOfTriangles Q cTop.simplex cBot.simplex hmatch, ?_, ?_, ?_, ?_⟩
  · rw [arrowEdgeOfTriangles_src, cTop.d₂]
  · rw [arrowEdgeOfTriangles_tgt, cBot.d₀]
  · rw [arrowEdgeOfTriangles_ev0, cBot.d₂]
  · rw [arrowEdgeOfTriangles_ev1, cTop.d₀]

/-- Transpose an arrow edge `e : ((ihom Δ[1]).obj Q.obj) _⦋1⦌` to a morphism
`Δ[1] ⟶ (ihom Δ[1]).obj Q.obj` by swapping the two `Δ[1]` factors. -/
private def transposeArrowEdge (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj :=
  MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e))

private lemma delta1_comp_transposeArrowEdge (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ transposeArrowEdge Q e =
      CornerFirstStageLocalization.unitIsoDeltaZero.inv ≫
        MonoidalClosed.curry' (SSet.yonedaEquiv.symm
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app
            (op ⦋1⦌) e)) := by
  apply MonoidalClosed.uncurry_injective
  unfold transposeArrowEdge MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    ← Category.assoc, ← Category.assoc]
  have hev : SSet.yonedaEquiv.symm
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) e) =
      (λ_ (Δ[1] : SSet.{u})).inv ≫
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm delta1Vert0 ▷ (Δ[1] : SSet.{u})) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    conv_lhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e]
    rw [← SSet.yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    exact comp_internalHomEvaluationAtVertex_alr _ _
  rw [hev]
  simp only [← Category.assoc]
  congr 1
  ext m p
  · apply ULift.ext; apply SimplexCategory.Hom.ext; ext i
    change ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (p.2.down.toOrderHom i)).val = _
    have hz : p.2.down.toOrderHom i = 0 := Fin.eq_zero _
    rw [hz]
    rfl
  · rfl

/-- Glue two arrow edges `eL, eR` with matching `ev₀` into a `1`-simplex of
`(ihom PushoutCornerShape).obj Q.obj`. -/
private def pushoutCornerEdgeOfArrowEdges (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eR) :
    ((ihom PushoutCornerShape.{u}).obj Q.obj) _⦋1⦌ :=
  let d : PushoutCornerShape.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj :=
    pushoutCornerShape_isPushout.{u}.desc
      (transposeArrowEdge Q eL)
      (transposeArrowEdge Q eR)
      (by rw [delta1_comp_transposeArrowEdge, delta1_comp_transposeArrowEdge, h0])
  SSet.yonedaEquiv
    (MonoidalClosed.curry ((β_ PushoutCornerShape.{u} (Δ[1] : SSet.{u})).hom ≫
      MonoidalClosed.uncurry d))

private lemma pushoutCornerEdgeOfArrowEdges_pre_left (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eR) :
    ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).app (op ⦋1⦌)
      (pushoutCornerEdgeOfArrowEdges Q eL eR h0) = eL := by
  unfold pushoutCornerEdgeOfArrowEdges
  rw [← SSet.yonedaEquiv_comp]
  conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv eL]
  apply congrArg SSet.yonedaEquiv
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, pushoutCornerShape_isPushout.{u}.inl_desc]
  unfold transposeArrowEdge
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private lemma pushoutCornerEdgeOfArrowEdges_pre_right (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eR) :
    ((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).app (op ⦋1⦌)
      (pushoutCornerEdgeOfArrowEdges Q eL eR h0) = eR := by
  unfold pushoutCornerEdgeOfArrowEdges
  rw [← SSet.yonedaEquiv_comp]
  conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv eR]
  apply congrArg SSet.yonedaEquiv
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, pushoutCornerShape_isPushout.{u}.inr_desc]
  unfold transposeArrowEdge
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

private lemma pushoutCornerRightLegInclusion_eq_rightInclusion :
    pushoutCornerRightLegInclusion.{u} = pushoutCornerRightInclusion.{u} := by
  unfold pushoutCornerRightLegInclusion pushoutCornerRightInclusion
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i <;> rfl
  · have hi0 : i = 0 := by omega
    subst hi0
    rfl

/-- Left leg of a span vertex in `(ihom PushoutCornerShape).obj Q.obj`. -/
private def pushoutCornerLeftLeg (Q : SSet.QCat.{u})
    (span : ((ihom PushoutCornerShape.{u}).obj Q.obj) _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (pushoutCornerLeftInclusion.{u} ≫ functorQCatDiagramOfVertex Q span)

private lemma pushoutCornerVertex_eq_of_legs (Q : SSet.QCat.{u})
    (v₁ v₂ : ((ihom PushoutCornerShape.{u}).obj Q.obj) _⦋0⦌)
    (hL : pushoutCornerLeftLeg Q v₁ = pushoutCornerLeftLeg Q v₂)
    (hR : pushoutCornerRightLeg Q v₁ = pushoutCornerRightLeg Q v₂) :
    v₁ = v₂ := by
  apply (SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)).symm.injective
  apply MonoidalClosed.uncurry'_injective
  change functorQCatDiagramOfVertex Q v₁ = functorQCatDiagramOfVertex Q v₂
  apply pushoutCornerShape_isPushout.{u}.hom_ext
  · exact SSet.yonedaEquiv.injective hL
  · rw [← pushoutCornerRightLegInclusion_eq_rightInclusion]
    exact SSet.yonedaEquiv.injective hR

private lemma pushoutCornerEdgeOfArrowEdges_eval (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eR)
    (k : PushoutCornerShape.{u} _⦋0⦌) :
    (internalHomEvaluationAtVertex PushoutCornerShape.{u} Q.obj k).app (op ⦋1⦌)
        (pushoutCornerEdgeOfArrowEdges Q eL eR h0) =
      match (k.obj 0).down with
      | WalkingSpan.zero =>
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eL
      | WalkingSpan.left =>
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) eL
      | WalkingSpan.right =>
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌) eR := by
  cases hk : (k.obj 0).down with
  | none =>
      have hkeq : k = pushoutCornerLeftInclusion.{u}.app (op ⦋0⦌) delta1Vert0 := by
        ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
        exact hk
      rw [hkeq, ← pre_comp_internalHomEvaluationAtVertex pushoutCornerLeftInclusion.{u} Q.obj delta1Vert0]
      change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌)
          (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).app (op ⦋1⦌)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) = _
      rw [pushoutCornerEdgeOfArrowEdges_pre_left]
  | some p =>
      cases p with
      | left =>
          have hkeq : k = pushoutCornerLeftInclusion.{u}.app (op ⦋0⦌) delta1Vert1 := by
            ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
            exact hk
          rw [hkeq, ← pre_comp_internalHomEvaluationAtVertex pushoutCornerLeftInclusion.{u} Q.obj delta1Vert1]
          change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌)
              (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).app (op ⦋1⦌)
                (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) = _
          rw [pushoutCornerEdgeOfArrowEdges_pre_left]
      | right =>
          have hkeq : k = pushoutCornerRightInclusion.{u}.app (op ⦋0⦌) delta1Vert1 := by
            ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
            exact hk
          rw [hkeq, ← pre_comp_internalHomEvaluationAtVertex pushoutCornerRightInclusion.{u} Q.obj delta1Vert1]
          change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert1).app (op ⦋1⦌)
              (((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).app (op ⦋1⦌)
                (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) = _
          rw [pushoutCornerEdgeOfArrowEdges_pre_right]

private lemma pushoutCornerEdgeOfArrowEdges_legs_src (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eR) :
    pushoutCornerLeftLeg Q (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
        (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
      arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) eL) ∧
    pushoutCornerRightLeg Q (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
        (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
      arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) eR) := by
  constructor
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (1 : Fin 2)).op)
      (pushoutCornerEdgeOfArrowEdges Q eL eR h0)
    have hpre : ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
          (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
        ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) eL := by
      exact hnat.trans (congrArg (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2))
        (pushoutCornerEdgeOfArrowEdges_pre_left Q eL eR h0))
    rw [← hpre]
    unfold pushoutCornerLeftLeg arrowVertexEdge functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌)
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0))) =
        (SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)).symm
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) ≫
          (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    exact ((congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)).symm
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (1 : Fin 2)).op)
      (pushoutCornerEdgeOfArrowEdges Q eL eR h0)
    have hpre : ((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
          (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
        ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) eR := by
      exact hnat.trans (congrArg (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2))
        (pushoutCornerEdgeOfArrowEdges_pre_right Q eL eR h0))
    rw [← hpre]
    unfold pushoutCornerRightLeg arrowVertexEdge functorQCatDiagramOfVertex
    rw [pushoutCornerRightLegInclusion_eq_rightInclusion]
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌)
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0))) =
        (SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)).symm
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) ≫
          (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    exact ((congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)).symm

private lemma pushoutCornerEdgeOfArrowEdges_legs_tgt (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj delta1Vert0).app (op ⦋1⦌) eR) :
    pushoutCornerLeftLeg Q (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
        (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
      arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) eL) ∧
    pushoutCornerRightLeg Q (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
        (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
      arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) eR) := by
  constructor
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (0 : Fin 2)).op)
      (pushoutCornerEdgeOfArrowEdges Q eL eR h0)
    have hpre : ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
          (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
        ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) eL := by
      exact hnat.trans (congrArg (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2))
        (pushoutCornerEdgeOfArrowEdges_pre_left Q eL eR h0))
    rw [← hpre]
    unfold pushoutCornerLeftLeg arrowVertexEdge functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌)
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0))) =
        (SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)).symm
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) ≫
          (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    exact ((congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)).symm
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (0 : Fin 2)).op)
      (pushoutCornerEdgeOfArrowEdges Q eL eR h0)
    have hpre : ((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
          (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) =
        ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) eR := by
      exact hnat.trans (congrArg (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2))
        (pushoutCornerEdgeOfArrowEdges_pre_right Q eL eR h0))
    rw [← hpre]
    unfold pushoutCornerRightLeg arrowVertexEdge functorQCatDiagramOfVertex
    rw [pushoutCornerRightLegInclusion_eq_rightInclusion]
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌)
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0))) =
        (SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)).symm
          (((ihom PushoutCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
            (pushoutCornerEdgeOfArrowEdges Q eL eR h0)) ≫
          (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    exact ((congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)).symm

private lemma squareRightVertEdge_postcomp (A L : SSet.QCat.{u}) (ell : A ⟶ L)
    (sq : ((ihom SquareShape.{u}).obj A.obj) _⦋0⦌) :
    squareRightVertEdge L ((functorQCatPostcomp SquareShape.{u} ell).hom.app (op ⦋0⦌) sq) =
      ell.hom.app (op ⦋1⦌) (squareRightVertEdge A sq) := by
  unfold squareRightVertEdge functorQCatDiagramOfVertex
  rw [← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [Category.assoc]
  apply congrArg (squareRightVertInclusion.{u} ≫ ·)
  have h1 : (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj L.obj)).symm
      (((ihom SquareShape.{u}).map ell.hom).app (op ⦋0⦌) sq) =
      (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj A.obj)).symm sq ≫
        (ihom SquareShape.{u}).map ell.hom := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
  change MonoidalClosed.uncurry'
      ((SSet.unitHomEquiv ((ihom SquareShape.{u}).obj L.obj)).symm
        (((ihom SquareShape.{u}).map ell.hom).app (op ⦋0⦌) sq)) = _
  rw [h1]
  unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_natural_right, Category.assoc]

private lemma squareRightVertEdge_equiv_iff_of_squareEdge (Q : SSet.QCat.{u})
    (e_sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋1⦌)
    (he_sq : EdgeIsEquivalence (SSet.Edge.mk' e_sq)) :
    EdgeIsEquivalence (SSet.Edge.mk' (squareRightVertEdge Q
      (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq))) ↔
    EdgeIsEquivalence (SSet.Edge.mk' (squareRightVertEdge Q
      (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq))) := by
  let resR : ((ihom SquareShape.{u}).obj Q.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj Q.obj) :=
    (MonoidalClosed.pre squareRightVertInclusion.{u}).app Q.obj
  let e_arr : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌ := resR.app (op ⦋1⦌) e_sq
  have he_arr : EdgeIsEquivalence (SSet.Edge.mk' e_arr) :=
    edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' e_arr) ((SSet.Edge.mk' e_sq).map resR) rfl
      (he_sq.map resR)
  have hiff := arrowEdge_equiv_iff Q e_arr he_arr
  have hsrc : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_arr) =
      squareRightVertEdge Q (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq) := by
    have hnat := ConcreteCategory.congr_hom (resR.naturality (SimplexCategory.δ (1 : Fin 2)).op) e_sq
    have h1 : ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_arr =
        resR.app (op ⦋0⦌) (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq) := hnat.symm
    rw [h1]
    unfold arrowVertexEdge squareRightVertEdge resR functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre squareRightVertInclusion.{u}).app Q.obj).app (op ⦋0⦌)
          (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq)) =
        (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm
          (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq) ≫
          (MonoidalClosed.pre squareRightVertInclusion.{u}).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    exact (congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)
  have htgt : arrowVertexEdge Q (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_arr) =
      squareRightVertEdge Q (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq) := by
    have hnat := ConcreteCategory.congr_hom (resR.naturality (SimplexCategory.δ (0 : Fin 2)).op) e_sq
    have h1 : ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_arr =
        resR.app (op ⦋0⦌) (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq) := hnat.symm
    rw [h1]
    unfold arrowVertexEdge squareRightVertEdge resR functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
        (((MonoidalClosed.pre squareRightVertInclusion.{u}).app Q.obj).app (op ⦋0⦌)
          (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq)) =
        (SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)).symm
          (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq) ≫
          (MonoidalClosed.pre squareRightVertInclusion.{u}).app Q.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    exact (congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)
  rw [hsrc, htgt] at hiff
  exact hiff

/-- **Section 3 main theorem**: if `L_po ≫ postcomp(SquareShape)` inverts
`pointwiseDirectDGEdgeMarking PushoutCornerShape.{1}`, then for any span whose right leg belongs
to `saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap`, the pushout Kan extension's
right vertical edge is inverted by `directDGCoherentNerveToLocalizedQCatMap`. -/
theorem directDG_pushoutKanExtension_rightVert_inverts_of_saturated
    (L_po : functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat))
    (adj : Bicategory.Adjunction L_po
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)))
    (eUnit :
      letI : Category
          (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      𝟙 _ ≅
        L_po ≫
          pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat))
    (hPoInv : InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (L_po ≫ functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (span : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PushoutCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌)
    (hw : (UnderSliceLeftRoofFactorization.saturatedEdgeMarking
        directDGCoherentNerveToLocalizedQCatMap).marked
      (pushoutCornerRightLeg directDGHomotopyCoherentNerveQCat span)) :
    EdgeIsEquivalence
      (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCat.app (op ⦋1⦌)
        (squareRightVertEdge directDGHomotopyCoherentNerveQCat (mapVertex L_po span)))) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let α := pushoutCornerLeftLeg A span
  let w := pushoutCornerRightLeg A span
  have hαw_src : A.obj.δ (1 : Fin 2) α = A.obj.δ (1 : Fin 2) w := by
    unfold α w pushoutCornerLeftLeg pushoutCornerRightLeg
    rw [pushoutCornerRightLegInclusion_eq_rightInclusion,
      delta_yonedaEquiv_alr, delta_yonedaEquiv_alr,
      ← Category.assoc, ← Category.assoc, pushoutCornerShape_isPushout.{1}.w]
  obtain ⟨m, hm, ⟨iso_wm⟩⟩ :=
    UnderSliceLeftRoofClosure.saturatedEdgeMarking_directDG_exists_marked_arrowIso w hw
  let x := A.obj.δ (1 : Fin 2) w
  let y := A.obj.δ (0 : Fin 2) α
  let z := A.obj.δ (0 : Fin 2) w
  let x' := A.obj.δ (1 : Fin 2) m
  let z' := A.obj.δ (0 : Fin 2) m
  let φ₀ : homotopyObject x ≅ homotopyObject x' := Arrow.leftFunc.mapIso iso_wm
  let φ₂ : homotopyObject z ≅ homotopyObject z' := Arrow.rightFunc.mapIso iso_wm
  have hcomm_wm : edgeHomotopyClass (SSet.Edge.mk' w) ≫ φ₂.hom =
      φ₀.hom ≫ edgeHomotopyClass (SSet.Edge.mk' m) := iso_wm.hom.w.symm
  obtain ⟨e_φ₀, he_φ₀⟩ := exists_edge_of_hoHom_alr (Q := A.obj) φ₀.hom
  obtain ⟨e_φ₂, he_φ₂⟩ := exists_edge_of_hoHom_alr (Q := A.obj) φ₂.hom
  let e_α : SSet.Edge x y := SSet.Edge.mk α hαw_src rfl
  obtain ⟨e_α', he_α'⟩ := exists_edge_of_hoHom_alr (Q := A.obj) (φ₀.inv ≫ edgeHomotopyClass e_α)
  let e_idy : SSet.Edge y y := SSet.Edge.id y
  let e_idx' : SSet.Edge x' x' := SSet.Edge.id x'
  have hcomm_L : edgeHomotopyClass e_α ≫ edgeHomotopyClass e_idy =
      edgeHomotopyClass e_φ₀ ≫ edgeHomotopyClass e_α' := by
    rw [he_φ₀, he_α', ← Category.assoc, φ₀.hom_inv_id, Category.id_comp]
    have hid : edgeHomotopyClass e_idy = 𝟙 (homotopyObject y) := by
      change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id y).toTruncated = 𝟙 _
      rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rw [hid, Category.comp_id]
  have hcomm_R : edgeHomotopyClass (SSet.Edge.mk' w) ≫ edgeHomotopyClass e_φ₂ =
      edgeHomotopyClass e_φ₀ ≫ edgeHomotopyClass (SSet.Edge.mk' m) := by
    rw [he_φ₀, he_φ₂]; exact hcomm_wm
  obtain ⟨e_L, hL_src, hL_tgt, hL_ev0, hL_ev1⟩ :=
    exists_arrowEdgeOfHoSquare A e_α e_α' e_φ₀ e_idy hcomm_L
  obtain ⟨e_R, hR_src, hR_tgt, hR_ev0, hR_ev1⟩ :=
    exists_arrowEdgeOfHoSquare A (SSet.Edge.mk' w) (SSet.Edge.mk' m) e_φ₀ e_φ₂ hcomm_R
  let e_span := pushoutCornerEdgeOfArrowEdges A e_L e_R (hL_ev0.trans hR_ev0.symm)
  have he_span_src : ((ihom PushoutCornerShape.{1}).obj A.obj).δ (1 : Fin 2) e_span = span := by
    apply pushoutCornerVertex_eq_of_legs A
    · exact (pushoutCornerEdgeOfArrowEdges_legs_src A e_L e_R _).1.trans hL_src
    · exact (pushoutCornerEdgeOfArrowEdges_legs_src A e_L e_R _).2.trans hR_src
  let span' := ((ihom PushoutCornerShape.{1}).obj A.obj).δ (0 : Fin 2) e_span
  have hspan'_L : pushoutCornerLeftLeg A span' = e_α'.edge :=
    (pushoutCornerEdgeOfArrowEdges_legs_tgt A e_L e_R _).1.trans hL_tgt
  have hspan'_R : pushoutCornerRightLeg A span' = m :=
    (pushoutCornerEdgeOfArrowEdges_legs_tgt A e_L e_R _).2.trans hR_tgt
  have he_span_eq : EdgeIsEquivalence (SSet.Edge.mk' e_span) := by
    apply ihom_edgeIsEquivalence_of_pointwise_alr
    intro k
    have hev := pushoutCornerEdgeOfArrowEdges_eval A e_L e_R (hL_ev0.trans hR_ev0.symm) k
    cases hk : (k.obj 0).down with
    | none =>
        rw [hk] at hev
        refine edgeIsEquivalence_of_edge_eq _ e_φ₀ (hev.trans hL_ev0) ?_
        rw [edgeIsEquivalence_iff_isIso, he_φ₀]; infer_instance
    | some p =>
        cases p with
        | left =>
            rw [hk] at hev
            refine edgeIsEquivalence_of_edge_eq _ e_idy (hev.trans hL_ev1) ?_
            exact edgeIsEquivalence_of_edge_eq e_idy (SSet.Edge.mk' (A.obj.σ (0 : Fin 1) y))
              rfl (edgeIsEquivalence_degenerate_alr y)
        | right =>
            rw [hk] at hev
            refine edgeIsEquivalence_of_edge_eq _ e_φ₂ (hev.trans hR_ev1) ?_
            rw [edgeIsEquivalence_iff_isIso, he_φ₂]; infer_instance
  have hcomm_μL : edgeHomotopyClass e_α' ≫ edgeHomotopyClass e_idy =
      edgeHomotopyClass e_idx' ≫ edgeHomotopyClass e_α' := by
    have h1 : edgeHomotopyClass e_idy = 𝟙 (homotopyObject y) := by
      change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id y).toTruncated = 𝟙 _
      rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    have h2 : edgeHomotopyClass e_idx' = 𝟙 (homotopyObject x') := by
      change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id x').toTruncated = 𝟙 _
      rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rw [h1, h2, Category.comp_id, Category.id_comp]
  have hcomm_μR : edgeHomotopyClass e_idx' ≫ edgeHomotopyClass (SSet.Edge.mk' m) =
      edgeHomotopyClass e_idx' ≫ edgeHomotopyClass (SSet.Edge.mk' m) := rfl
  obtain ⟨μ_L, hμL_src, hμL_tgt, hμL_ev0, hμL_ev1⟩ :=
    exists_arrowEdgeOfHoSquare A e_α' e_α' e_idx' e_idy hcomm_μL
  obtain ⟨μ_R, hμR_src, hμR_tgt, hμR_ev0, hμR_ev1⟩ :=
    exists_arrowEdgeOfHoSquare A e_idx' (SSet.Edge.mk' m) e_idx' (SSet.Edge.mk' m) hcomm_μR
  let μ := pushoutCornerEdgeOfArrowEdges A μ_L μ_R (hμL_ev0.trans hμR_ev0.symm)
  let span₀ := ((ihom PushoutCornerShape.{1}).obj A.obj).δ (1 : Fin 2) μ
  have hμ_tgt : ((ihom PushoutCornerShape.{1}).obj A.obj).δ (0 : Fin 2) μ = span' := by
    apply pushoutCornerVertex_eq_of_legs A
    · exact ((pushoutCornerEdgeOfArrowEdges_legs_tgt A μ_L μ_R _).1.trans hμL_tgt).trans hspan'_L.symm
    · exact ((pushoutCornerEdgeOfArrowEdges_legs_tgt A μ_L μ_R _).2.trans hμR_tgt).trans hspan'_R.symm
  have hspan₀_R : pushoutCornerRightLeg A span₀ = A.obj.σ (0 : Fin 1) x' :=
    (pushoutCornerEdgeOfArrowEdges_legs_src A μ_L μ_R _).2.trans hμR_src
  have hμ_marked : (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1}).marked μ := by
    intro k
    have hev := pushoutCornerEdgeOfArrowEdges_eval A μ_L μ_R (hμL_ev0.trans hμR_ev0.symm) k
    change directDGCoherentNerveEdgeMarking.marked
      ((internalHomEvaluationAtVertex PushoutCornerShape.{1} A.obj k).app (op ⦋1⦌) μ)
    cases hk : (k.obj 0).down with
    | none =>
        rw [hk] at hev; rw [hev, hμL_ev0]
        exact directDGCoherentNerveEdgeMarking.id_marked x'
    | some p =>
        cases p with
        | left =>
            rw [hk] at hev; rw [hev, hμL_ev1]
            exact directDGCoherentNerveEdgeMarking.id_marked y
        | right =>
            rw [hk] at hev; rw [hev, hμR_ev1]
            exact hm
  have hspan₀_rv : EdgeIsEquivalence
      (SSet.Edge.mk' (squareRightVertEdge A (mapVertex L_po span₀))) :=
    pushoutKanExtension_rightVert_isEquivalence_of_spanRightLeg_isEquivalence A
      L_po adj eUnit span₀
      (edgeIsEquivalence_of_edge_eq _ e_idx' hspan₀_R
        (edgeIsEquivalence_of_edge_eq e_idx' (SSet.Edge.mk' (A.obj.σ (0 : Fin 1) x'))
          rfl (edgeIsEquivalence_degenerate_alr x')))
  let F := (L_po ≫ functorQCatPostcomp SquareShape.{1} ell).hom
  have hF_μ : EdgeIsEquivalence (SSet.Edge.mk' (F.app (op ⦋1⦌) μ)) :=
    edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' μ).map F) rfl (hPoInv μ hμ_marked)
  have hF_e : EdgeIsEquivalence (SSet.Edge.mk' (F.app (op ⦋1⦌) e_span)) :=
    edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e_span).map F) rfl (he_span_eq.map F)
  have hF_δ1 : ∀ e, ((ihom SquareShape.{1}).obj L.obj).δ (1 : Fin 2) (F.app (op ⦋1⦌) e) =
      (functorQCatPostcomp SquareShape.{1} ell).hom.app (op ⦋0⦌)
        (mapVertex L_po (((ihom PushoutCornerShape.{1}).obj A.obj).δ (1 : Fin 2) e)) := fun e ↦
    (ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ (1 : Fin 2)).op) e).symm
  have hF_δ0 : ∀ e, ((ihom SquareShape.{1}).obj L.obj).δ (0 : Fin 2) (F.app (op ⦋1⦌) e) =
      (functorQCatPostcomp SquareShape.{1} ell).hom.app (op ⦋0⦌)
        (mapVertex L_po (((ihom PushoutCornerShape.{1}).obj A.obj).δ (0 : Fin 2) e)) := fun e ↦
    (ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ (0 : Fin 2)).op) e).symm
  have hiff_μ := squareRightVertEdge_equiv_iff_of_squareEdge L (F.app (op ⦋1⦌) μ) hF_μ
  rw [hF_δ1 μ, hF_δ0 μ, hμ_tgt, squareRightVertEdge_postcomp, squareRightVertEdge_postcomp] at hiff_μ
  have hiff_e := squareRightVertEdge_equiv_iff_of_squareEdge L (F.app (op ⦋1⦌) e_span) hF_e
  rw [hF_δ1 e_span, hF_δ0 e_span, he_span_src,
    squareRightVertEdge_postcomp, squareRightVertEdge_postcomp] at hiff_e
  have hspan₀_L : EdgeIsEquivalence (SSet.Edge.mk'
      (ell.hom.app (op ⦋1⦌) (squareRightVertEdge A (mapVertex L_po span₀)))) :=
    edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' (squareRightVertEdge A (mapVertex L_po span₀))).map ell.hom)
      rfl (hspan₀_rv.map ell.hom)
  exact hiff_e.2 (hiff_μ.1 hspan₀_L)

end DirectDGSaturatedPushout

/-! ## Section 4: Arrow-Level Saturated Left Ore & `QCatLeftRoofProperty` Exports -/

section ArrowLeftRoofExports

open scoped Bicategory MonoidalCategory

attribute [local instance] baseSquareIndexCategory squareIndexCategory

local instance pushoutCornerIndexCategoryALR4 : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

local instance qcatHomCategoryALR4 (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private def ihomSwapHomALR (K₁ K₂ X : SSet.{u}) :
    ((ihom K₁).obj ((ihom K₂).obj X)) ⟶ ((ihom K₂).obj ((ihom K₁).obj X)) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
      (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
      (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
      K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
      (ihom.ev K₂).app X))

private lemma ihomSwapHomALR_comp_swap (K₁ K₂ X : SSet.{u}) :
    ihomSwapHomALR K₁ K₂ X ≫ ihomSwapHomALR K₂ K₁ X = 𝟙 ((ihom K₁).obj ((ihom K₂).obj X)) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  let f : ((ihom K₁).obj ((ihom K₂).obj X)) ⟶ ((ihom K₂).obj ((ihom K₁).obj X)) :=
    ihomSwapHomALR K₁ K₂ X
  change K₂ ◁ (K₁ ◁ f) ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomSwapHomALR K₂ K₁ X)) = _
  dsimp only [ihomSwapHomALR]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have h1 : K₁ ◁ (K₂ ◁ f) ≫ K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X =
      (α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
        (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
        (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
        K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
        (ihom.ev K₂).app X := by
    rw [← Category.assoc (K₁ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
    have hu : MonoidalClosed.uncurry (MonoidalClosed.uncurry f) =
        (α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
          (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
          (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
          (ihom.ev K₂).app X := by
      dsimp only [f, ihomSwapHomALR]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    simpa [MonoidalClosed.uncurry_eq] using hu
  have hL :
      K₂ ◁ (K₁ ◁ f) ≫
        (α_ K₂ K₁ ((ihom K₂).obj ((ihom K₁).obj X))).inv ≫
          (β_ K₂ K₁).hom ▷ ((ihom K₂).obj ((ihom K₁).obj X)) ≫
          (α_ K₁ K₂ ((ihom K₂).obj ((ihom K₁).obj X))).hom ≫
          K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫
          (ihom.ev K₁).app X =
      K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right K₂ K₁ f,
      Category.assoc, ← Category.assoc ((K₂ ⊗ K₁) ◁ f),
      MonoidalCategory.whisker_exchange (β_ K₂ K₁).hom f, Category.assoc,
      ← Category.assoc ((K₁ ⊗ K₂) ◁ f), MonoidalCategory.associator_naturality_right K₁ K₂ f,
      Category.assoc, ← Category.assoc (K₁ ◁ (K₂ ◁ f)), Category.assoc (K₁ ◁ (K₂ ◁ f)), h1]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  rw [hL]
  simp [MonoidalClosed.uncurry_eq]

private def ihomSwapIsoALR (K₁ K₂ X : SSet.{u}) :
    ((ihom K₁).obj ((ihom K₂).obj X)) ≅ ((ihom K₂).obj ((ihom K₁).obj X)) where
  hom := ihomSwapHomALR K₁ K₂ X
  inv := ihomSwapHomALR K₂ K₁ X
  hom_inv_id := ihomSwapHomALR_comp_swap K₁ K₂ X
  inv_hom_id := ihomSwapHomALR_comp_swap K₂ K₁ X

private lemma sset_iso_inv_hom_app {A B : SSet.{u}} (e : A ≅ B) {n : SimplexCategoryᵒᵖ}
    (x : A.obj n) : e.inv.app n (e.hom.app n x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id n) x

private lemma ihomSwapIso_naturality_fst_alr {K₁ K₁' : SSet.{u}} (v : K₁ ⟶ K₁')
    (K₂ X : SSet.{u}) :
    (ihomSwapIsoALR K₁' K₂ X).hom ≫
        (ihom K₂).map ((MonoidalClosed.pre v).app X) =
      (MonoidalClosed.pre v).app ((ihom K₂).obj X) ≫
        (ihomSwapIsoALR K₁ K₂ X).hom := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry (MonoidalClosed.uncurry
      (ihomSwapHomALR K₁' K₂ X ≫ (ihom K₂).map ((MonoidalClosed.pre v).app X))) =
    MonoidalClosed.uncurry (MonoidalClosed.uncurry
      ((MonoidalClosed.pre v).app ((ihom K₂).obj X) ≫ ihomSwapHomALR K₁ K₂ X))
  have hev1 : K₁ ◁ (MonoidalClosed.pre v).app X ≫ (ihom.ev K₁).app X =
      v ▷ ((ihom K₁').obj X) ≫ (ihom.ev K₁').app X :=
    MonoidalClosed.uncurry_pre v X
  have hnat_ev : K₂ ◁ (ihom K₂).map ((MonoidalClosed.pre v).app X) ≫
      (ihom.ev K₂).app ((ihom K₁).obj X) =
      (ihom.ev K₂).app ((ihom K₁').obj X) ≫ (MonoidalClosed.pre v).app X :=
    (ihom.ev K₂).naturality ((MonoidalClosed.pre v).app X)
  have hLHS_un : MonoidalClosed.uncurry (MonoidalClosed.uncurry
      (ihomSwapHomALR K₁' K₂ X ≫ (ihom K₂).map ((MonoidalClosed.pre v).app X))) =
      K₁ ◁ (K₂ ◁ (ihomSwapHomALR K₁' K₂ X ≫ (ihom K₂).map ((MonoidalClosed.pre v).app X))) ≫
        K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X := by
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hRHS_un : MonoidalClosed.uncurry (MonoidalClosed.uncurry
      ((MonoidalClosed.pre v).app ((ihom K₂).obj X) ≫ ihomSwapHomALR K₁ K₂ X)) =
      K₁ ◁ (K₂ ◁ (MonoidalClosed.pre v).app ((ihom K₂).obj X)) ≫
        (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
        K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    unfold ihomSwapHomALR
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have hL : K₁ ◁ (K₂ ◁ (MonoidalClosed.pre v).app ((ihom K₂).obj X)) ≫
      (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
      K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X =
      (α_ K₁ K₂ _).inv ≫ (v ▷ K₂) ▷ _ ≫ (β_ K₁' K₂).hom ▷ _ ≫ (α_ K₂ K₁' _).hom ≫
      K₂ ◁ (ihom.ev K₁').app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    have hev_p : K₁ ◁ (MonoidalClosed.pre v).app ((ihom K₂).obj X) ≫
        (ihom.ev K₁).app ((ihom K₂).obj X) =
        v ▷ ((ihom K₁').obj ((ihom K₂).obj X)) ≫ (ihom.ev K₁').app ((ihom K₂).obj X) :=
      MonoidalClosed.uncurry_pre v ((ihom K₂).obj X)
    calc
      K₁ ◁ (K₂ ◁ (MonoidalClosed.pre v).app ((ihom K₂).obj X)) ≫
          (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X
          = (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
            K₂ ◁ (K₁ ◁ (MonoidalClosed.pre v).app ((ihom K₂).obj X) ≫
              (ihom.ev K₁).app ((ihom K₂).obj X)) ≫ (ihom.ev K₂).app X := by
            rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right,
              Category.assoc, ← Category.assoc ((K₁ ⊗ K₂) ◁ _),
              MonoidalCategory.whisker_exchange, Category.assoc,
              ← Category.assoc ((K₂ ⊗ K₁) ◁ _), MonoidalCategory.associator_naturality_right,
              Category.assoc, ← Category.assoc (K₂ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
      _ = (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
            K₂ ◁ (v ▷ _ ≫ (ihom.ev K₁').app ((ihom K₂).obj X)) ≫ (ihom.ev K₂).app X := by
            rw [hev_p]
      _ = (α_ K₁ K₂ _).inv ≫ (v ▷ K₂) ▷ _ ≫ (β_ K₁' K₂).hom ▷ _ ≫ (α_ K₂ K₁' _).hom ≫
            K₂ ◁ (ihom.ev K₁').app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              ← Category.assoc (α_ K₂ K₁ _).hom, ← MonoidalCategory.associator_naturality_middle,
              Category.assoc, ← Category.assoc ((β_ K₁ K₂).hom ▷ _) ((K₂ ◁ v) ▷ _),
              ← MonoidalCategory.comp_whiskerRight,
              ← BraidedCategory.braiding_naturality_left, MonoidalCategory.comp_whiskerRight]
            simp only [Category.assoc]
  have hRHS : K₁ ◁ (K₂ ◁ (ihomSwapHomALR K₁' K₂ X ≫
      (ihom K₂).map ((MonoidalClosed.pre v).app X))) ≫
      K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X =
      (α_ K₁ K₂ _).inv ≫ (v ▷ K₂) ▷ _ ≫ (β_ K₁' K₂).hom ▷ _ ≫ (α_ K₂ K₁' _).hom ≫
      K₂ ◁ (ihom.ev K₁').app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    have h2 : K₂ ◁ ihomSwapHomALR K₁' K₂ X ≫
        (ihom.ev K₂).app ((ihom K₁').obj X) =
        MonoidalClosed.uncurry (ihomSwapHomALR K₁' K₂ X) := rfl
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← Category.assoc (K₁ ◁ (K₂ ◁ (ihom K₂).map _)),
      ← MonoidalCategory.whiskerLeft_comp, hnat_ev, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hev1,
      ← Category.assoc (K₁ ◁ (K₂ ◁ _)), ← MonoidalCategory.whiskerLeft_comp, h2]
    unfold ihomSwapHomALR
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
    rw [show K₁ ◁ MonoidalClosed.curry _ ≫ v ▷ ((ihom K₁').obj X) =
        v ▷ (K₂ ⊗ ((ihom K₁').obj ((ihom K₂).obj X))) ≫ K₁' ◁ MonoidalClosed.curry _ from
      MonoidalCategory.whisker_exchange v _]
    rw [Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      ← Category.assoc, MonoidalCategory.associator_inv_naturality_left]
    simp only [Category.assoc]
  rw [hLHS_un, hRHS_un, hL, hRHS]

private lemma ihomSwapIso_inv_naturality_fst_alr {K₁ K₁' : SSet.{u}} (v : K₁ ⟶ K₁')
    (K₂ X : SSet.{u}) :
    (ihomSwapIsoALR K₁' K₂ X).inv ≫
        (MonoidalClosed.pre v).app ((ihom K₂).obj X) =
      (ihom K₂).map ((MonoidalClosed.pre v).app X) ≫
        (ihomSwapIsoALR K₁ K₂ X).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ihomSwapIso_naturality_fst_alr,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma uncurry'_swap_inv_comp_eval_alr {K₁ K₂ X : SSet.{u}}
    (x : ((ihom K₂).obj ((ihom K₁).obj X)) _⦋0⦌) (k : K₂ _⦋0⦌) :
    MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K₁).obj ((ihom K₂).obj X))).symm
          ((ihomSwapIsoALR K₁ K₂ X).inv.app (op ⦋0⦌) x)) ≫
      internalHomEvaluationAtVertex K₂ X k =
    MonoidalClosed.uncurry'
      ((SSet.unitHomEquiv ((ihom K₁).obj X)).symm
        ((internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k).app (op ⦋0⦌) x)) := by
  let f : 𝟙_ SSet.{u} ⟶ (ihom K₂).obj ((ihom K₁).obj X) :=
    (SSet.unitHomEquiv ((ihom K₂).obj ((ihom K₁).obj X))).symm x
  have hf1 : (SSet.unitHomEquiv ((ihom K₁).obj ((ihom K₂).obj X))).symm
      ((ihomSwapIsoALR K₁ K₂ X).inv.app (op ⦋0⦌) x) =
      f ≫ (ihomSwapIsoALR K₁ K₂ X).inv := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv, f]
  have hf2 : (SSet.unitHomEquiv ((ihom K₁).obj X)).symm
      ((internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k).app (op ⦋0⦌) x) =
      f ≫ internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv, f]
  rw [hf1, hf2]
  unfold MonoidalClosed.uncurry'
  rw [Category.assoc, comp_internalHomEvaluationAtVertex_alr,
    comp_internalHomEvaluationAtVertex_alr]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  change (ρ_ K₁).inv ≫ (λ_ (K₁ ⊗ 𝟙_ SSet.{u})).inv ≫
      ((SSet.unitHomEquiv K₂).symm k ▷ (K₁ ⊗ 𝟙_ SSet.{u})) ≫
      MonoidalClosed.uncurry (K₁ ◁ (f ≫ (ihomSwapIsoALR K₁ K₂ X).inv) ≫
        (ihom.ev K₁).app ((ihom K₂).obj X)) =
    (ρ_ K₁).inv ≫ K₁ ◁ (λ_ (𝟙_ SSet.{u})).inv ≫
      K₁ ◁ ((SSet.unitHomEquiv K₂).symm k ▷ 𝟙_ SSet.{u}) ≫
      K₁ ◁ MonoidalClosed.uncurry f ≫ (ihom.ev K₁).app X
  have hsw : MonoidalClosed.uncurry (K₁ ◁ (f ≫ (ihomSwapIsoALR K₁ K₂ X).inv) ≫
        (ihom.ev K₁).app ((ihom K₂).obj X)) =
      K₂ ◁ (K₁ ◁ f) ≫ (α_ K₂ K₁ _).inv ≫ (β_ K₂ K₁).hom ▷ _ ≫ (α_ K₁ K₂ _).hom ≫
        K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_eq]
    dsimp only [ihomSwapIsoALR, ihomSwapHomALR]
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rw [hsw]
  have hcomm : (ρ_ K₁).inv ≫ (λ_ (K₁ ⊗ 𝟙_ SSet.{u})).inv ≫
      ((SSet.unitHomEquiv K₂).symm k ▷ (K₁ ⊗ 𝟙_ SSet.{u})) ≫
      K₂ ◁ (K₁ ◁ f) ≫ (α_ K₂ K₁ _).inv ≫ (β_ K₂ K₁).hom ▷ _ ≫ (α_ K₁ K₂ _).hom =
      (ρ_ K₁).inv ≫ K₁ ◁ (λ_ (𝟙_ SSet.{u})).inv ≫
      K₁ ◁ ((SSet.unitHomEquiv K₂).symm k ▷ 𝟙_ SSet.{u}) ≫
      K₁ ◁ (K₂ ◁ f) := by
    ext m x₁ <;> rfl
  have hRHS_eq : K₁ ◁ MonoidalClosed.uncurry f ≫ (ihom.ev K₁).app X =
      K₁ ◁ (K₂ ◁ f) ≫ K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X := by
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hRHS_eq]
  simp only [← Category.assoc]
  exact congrArg (· ≫ K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X) hcomm

private lemma eval_pre_swap_inv_alr {K₁ K₂ X : SSet.{u}}
    (v : (Δ[1] : SSet.{u}) ⟶ K₁) (x : ((ihom K₂).obj ((ihom K₁).obj X)) _⦋0⦌) (k : K₂ _⦋0⦌) :
    (internalHomEvaluationAtVertex K₂ X k).app (op ⦋1⦌)
      (SSet.yonedaEquiv
        (v ≫ MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv ((ihom K₁).obj ((ihom K₂).obj X))).symm
            ((ihomSwapIsoALR K₁ K₂ X).inv.app (op ⦋0⦌) x)))) =
    SSet.yonedaEquiv
      (v ≫ MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K₁).obj X)).symm
          ((internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k).app (op ⦋0⦌) x))) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, uncurry'_swap_inv_comp_eval_alr]

/-- Top horizontal inclusion `(0, 0) → (1, 0)` into `SquareShape.{u}`. -/
private def squareTopInclusion : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  SSet.stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangleInclusion.{u}

/-- Bottom horizontal inclusion `(0, 1) → (1, 1)` into `SquareShape.{u}`. -/
private def squareBotInclusion : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  SSet.stdSimplex.δ (0 : Fin 3) ≫ squareLowerTriangleInclusion.{u}

private def squareTopEdge (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (squareTopInclusion.{u} ≫ functorQCatDiagramOfVertex Q sq)

private def squareBotEdge (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (squareBotInclusion.{u} ≫ functorQCatDiagramOfVertex Q sq)

private lemma squareLeftVertInclusion_eq_delta2_lower :
    squareLeftVertInclusion.{u} =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

private lemma squareRightVertInclusion_eq_delta0_upper :
    squareRightVertInclusion.{u} =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

/-- The four boundary edges of a square vertex `sq : ((ihom SquareShape).obj Q.obj) _⦋0⦌` form a
commuting square in `ho(Q)`. -/
private lemma square_ho_comm (Q : SSet.QCat.{u})
    (sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋0⦌) :
    let _ : SSet.Quasicategory Q.obj := Q.property
    let f := squareTopEdge Q sq
    let w := squareLeftVertEdge Q sq
    let g := squareBotEdge Q sq
    let s := squareRightVertEdge Q sq
    ∃ (h0 : Q.obj.δ (1 : Fin 2) f = Q.obj.δ (1 : Fin 2) w)
      (h1 : Q.obj.δ (0 : Fin 2) f = Q.obj.δ (1 : Fin 2) s)
      (h2 : Q.obj.δ (0 : Fin 2) w = Q.obj.δ (1 : Fin 2) g)
      (h3 : Q.obj.δ (0 : Fin 2) s = Q.obj.δ (0 : Fin 2) g),
      edgeHomotopyClass (SSet.Edge.mk' f) ≫
          eqToHom (congrArg homotopyObject h1) ≫
          edgeHomotopyClass (SSet.Edge.mk' s) ≫
          eqToHom (congrArg homotopyObject h3) =
        eqToHom (congrArg homotopyObject h0) ≫
          edgeHomotopyClass (SSet.Edge.mk' w) ≫
          eqToHom (congrArg homotopyObject h2) ≫
          edgeHomotopyClass (SSet.Edge.mk' g) := by
  let _ : SSet.Quasicategory Q.obj := Q.property
  let F := functorQCatDiagramOfVertex Q sq
  let σTop : Q.obj _⦋2⦌ := SSet.yonedaEquiv (squareUpperTriangleInclusion.{u} ≫ F)
  let σBot : Q.obj _⦋2⦌ := SSet.yonedaEquiv (squareLowerTriangleInclusion.{u} ≫ F)
  have hTop_d2 : Q.obj.δ (2 : Fin 3) σTop = squareTopEdge Q sq := by
    rw [delta_yonedaEquiv_alr, ← Category.assoc]; rfl
  have hTop_d0 : Q.obj.δ (0 : Fin 3) σTop = squareRightVertEdge Q sq := by
    unfold squareRightVertEdge
    rw [squareRightVertInclusion_eq_delta0_upper, delta_yonedaEquiv_alr, ← Category.assoc]
  have hBot_d2 : Q.obj.δ (2 : Fin 3) σBot = squareLeftVertEdge Q sq := by
    unfold squareLeftVertEdge
    rw [squareLeftVertInclusion_eq_delta2_lower, delta_yonedaEquiv_alr, ← Category.assoc]
  have hBot_d0 : Q.obj.δ (0 : Fin 3) σBot = squareBotEdge Q sq := by
    rw [delta_yonedaEquiv_alr, ← Category.assoc]; rfl
  have hDiag : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot := by
    rw [delta_yonedaEquiv_alr, delta_yonedaEquiv_alr, ← Category.assoc, ← Category.assoc,
      squareUpperTriangleInclusion_comp_delta_one,
      squareLowerTriangleInclusion_comp_delta_one]
  have h0 : Q.obj.δ (1 : Fin 2) (squareTopEdge Q sq) =
      Q.obj.δ (1 : Fin 2) (squareLeftVertEdge Q sq) := by
    rw [← hTop_d2, ← hBot_d2]
    have h1 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σTop) =
        Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σTop) := by
      simpa using congrArg (fun f ↦ f σTop)
        (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
    have h2 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σBot) =
        Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σBot) := by
      simpa using congrArg (fun f ↦ f σBot)
        (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
    exact h1.trans ((congrArg (Q.obj.δ (1 : Fin 2)) hDiag).trans h2.symm)
  have h1 : Q.obj.δ (0 : Fin 2) (squareTopEdge Q sq) =
      Q.obj.δ (1 : Fin 2) (squareRightVertEdge Q sq) := by
    rw [← hTop_d2, ← hTop_d0]
    have h := congrArg (fun f ↦ f σTop)
      (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
    simpa using h
  have h2 : Q.obj.δ (0 : Fin 2) (squareLeftVertEdge Q sq) =
      Q.obj.δ (1 : Fin 2) (squareBotEdge Q sq) := by
    rw [← hBot_d2, ← hBot_d0]
    have h := congrArg (fun f ↦ f σBot)
      (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
    simpa using h
  have h3 : Q.obj.δ (0 : Fin 2) (squareRightVertEdge Q sq) =
      Q.obj.δ (0 : Fin 2) (squareBotEdge Q sq) := by
    rw [← hTop_d0, ← hBot_d0]
    have ha : Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σTop) =
        Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σTop) := by
      simpa using congrArg (fun f ↦ f σTop)
        (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
    have hb : Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σBot) =
        Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σBot) := by
      simpa using congrArg (fun f ↦ f σBot)
        (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
    exact ha.symm.trans ((congrArg (Q.obj.δ (0 : Fin 2)) hDiag).trans hb)
  refine ⟨h0, h1, h2, h3, ?_⟩
  let cTop : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σTop))
      (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σTop) (by
        have h := congrArg (fun f ↦ f σTop)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
        simpa using h.symm) rfl)
      (SSet.Edge.mk (Q.obj.δ (1 : Fin 3) σTop) (by
        have h := congrArg (fun f ↦ f σTop)
          (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
        simpa using h.symm) (by
        have h := congrArg (fun f ↦ f σTop)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
        simpa using h)) :=
    { simplex := σTop, d₂ := rfl, d₀ := rfl, d₁ := rfl }
  let cBot : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σBot))
      (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σBot) (by
        have h := congrArg (fun f ↦ f σBot)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
        simpa using h.symm) rfl)
      (SSet.Edge.mk (Q.obj.δ (1 : Fin 3) σBot) (by
        have h := congrArg (fun f ↦ f σBot)
          (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
        simpa using h.symm) (by
        have h := congrArg (fun f ↦ f σBot)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
        simpa using h)) :=
    { simplex := σBot, d₂ := rfl, d₀ := rfl, d₁ := rfl }
  have hTopEq : edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σTop)) ≫
      edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σTop) (by
        have h := congrArg (fun f ↦ f σTop)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
        simpa using h.symm) rfl) =
      edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (1 : Fin 3) σTop) (by
        have h := congrArg (fun f ↦ f σTop)
          (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
        simpa using h.symm) (by
        have h := congrArg (fun f ↦ f σTop)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
        simpa using h)) :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk cTop.toTruncated
  have hBotEq : edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σBot)) ≫
      edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σBot) (by
        have h := congrArg (fun f ↦ f σBot)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
        simpa using h.symm) rfl) =
      edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (1 : Fin 3) σBot) (by
        have h := congrArg (fun f ↦ f σBot)
          (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
        simpa using h.symm) (by
        have h := congrArg (fun f ↦ f σBot)
          (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)
        simpa using h)) :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk cBot.toTruncated
  apply eq_of_heq
  have hmk_heq : ∀ {a b : Q.obj _⦋0⦌} (e : Q.obj _⦋1⦌) (ha : Q.obj.δ (1 : Fin 2) e = a)
      (hb : Q.obj.δ (0 : Fin 2) e = b),
      HEq (edgeHomotopyClass (SSet.Edge.mk e ha hb)) (edgeHomotopyClass (SSet.Edge.mk' e)) := by
    rintro _ _ e rfl rfl; rfl
  have hmk : ∀ (e₁ e₂ : Q.obj _⦋1⦌), e₁ = e₂ →
      HEq (edgeHomotopyClass (SSet.Edge.mk' e₁)) (edgeHomotopyClass (SSet.Edge.mk' e₂)) := by
    rintro e _ rfl; rfl
  have hTop_heq : HEq (edgeHomotopyClass (SSet.Edge.mk' (squareTopEdge Q sq)) ≫
        eqToHom (congrArg homotopyObject h1) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge Q sq)) ≫
        eqToHom (congrArg homotopyObject h3))
      (edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σTop))) := by
    have hcomp1 : HEq (edgeHomotopyClass (SSet.Edge.mk' (squareTopEdge Q sq)) ≫
          eqToHom (congrArg homotopyObject h1) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge Q sq)))
        (edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σTop)) ≫
          edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σTop) (by
            have h := congrArg (fun f ↦ f σTop)
              (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
            simpa using h.symm) rfl)) := by
      revert h1
      rw [← hTop_d2, ← hTop_d0]
      intro h1
      have hcast_eq : edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σTop) (by
            have h := congrArg (fun f ↦ f σTop)
              (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
            simpa using h.symm) rfl) =
          eqToHom (congrArg homotopyObject h1) ≫
            edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σTop)) := by
        apply eq_of_heq
        simp only [heq_eqToHom_comp_iff]
        exact hmk_heq _ _ _
      rw [hcast_eq]
    have hL1 : HEq (edgeHomotopyClass (SSet.Edge.mk' (squareTopEdge Q sq)) ≫
          eqToHom (congrArg homotopyObject h1) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge Q sq)) ≫
          eqToHom (congrArg homotopyObject h3))
        (edgeHomotopyClass (SSet.Edge.mk' (squareTopEdge Q sq)) ≫
          eqToHom (congrArg homotopyObject h1) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge Q sq))) := by
      simp only [← Category.assoc, comp_eqToHom_heq_iff]; rfl
    exact hL1.trans (hcomp1.trans ((heq_of_eq hTopEq).trans (hmk_heq _ _ _)))
  have hBot_heq : HEq (eqToHom (congrArg homotopyObject h0) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareLeftVertEdge Q sq)) ≫
        eqToHom (congrArg homotopyObject h2) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge Q sq)))
      (edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σBot))) := by
    have hcomp2 : HEq (edgeHomotopyClass (SSet.Edge.mk' (squareLeftVertEdge Q sq)) ≫
          eqToHom (congrArg homotopyObject h2) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge Q sq)))
        (edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σBot)) ≫
          edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σBot) (by
            have h := congrArg (fun f ↦ f σBot)
              (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
            simpa using h.symm) rfl)) := by
      revert h2
      rw [← hBot_d2, ← hBot_d0]
      intro h2
      have hcast_eq : edgeHomotopyClass (SSet.Edge.mk (Q.obj.δ (0 : Fin 3) σBot) (by
            have h := congrArg (fun f ↦ f σBot)
              (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
            simpa using h.symm) rfl) =
          eqToHom (congrArg homotopyObject h2) ≫
            edgeHomotopyClass (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σBot)) := by
        apply eq_of_heq
        simp only [heq_eqToHom_comp_iff]
        exact hmk_heq _ _ _
      rw [hcast_eq]
    have hR1 : HEq (eqToHom (congrArg homotopyObject h0) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareLeftVertEdge Q sq)) ≫
          eqToHom (congrArg homotopyObject h2) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge Q sq)))
        (edgeHomotopyClass (SSet.Edge.mk' (squareLeftVertEdge Q sq)) ≫
          eqToHom (congrArg homotopyObject h2) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge Q sq))) := by
      simp only [eqToHom_comp_heq_iff]; rfl
    exact hR1.trans (hcomp2.trans ((heq_of_eq hBotEq).trans (hmk_heq _ _ _)))
  exact hTop_heq.trans ((hmk _ _ hDiag).trans hBot_heq.symm)

set_option maxHeartbeats 800000 in
/-- **Arrow-level saturated left Ore condition** from a pushout Kan extension whose square-level
postcomposition inverts pointwise direct-DG marked edges on `PushoutCornerShape`. -/
theorem directDG_arrowPostcomp_saturatedLeftOre_of_pushoutKan
    (L_po : functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat))
    (adj : Bicategory.Adjunction L_po
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)))
    (eUnit :
      letI : Category
          (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      𝟙 _ ≅
        L_po ≫
          pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat))
    (hPoInv : InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (L_po ≫ functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    {X Y Z : SSet.hoFunctor.obj ((functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj)}
    (f : X ⟶ Y) (w : X ⟶ Z)
    (hw : IsIso ((SSet.hoFunctor.map
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.map w)) :
    ∃ (P : SSet.hoFunctor.obj ((functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj))
      (w' : Y ⟶ P) (f' : Z ⟶ P),
      IsIso ((SSet.hoFunctor.map
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.map w') ∧
      f ≫ w' = w ≫ f' := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let ArrA := functorQCat (Δ[1] : SSet.{1}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) A)
  let ArrL := functorQCat (Δ[1] : SSet.{1}) L (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) L)
  let ell1 : ArrA ⟶ ArrL := functorQCatPostcomp (Δ[1] : SSet.{1}) ell
  let PoA := functorQCat PushoutCornerShape.{1} A
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)
  let SqA := functorQCat SquareShape.{1} A
    (canonicalFunctorQuasicategory SquareShape.{1} A)
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ArrA.obj := ArrA.property
  have : SSet.Quasicategory ArrL.obj := ArrL.property
  have : SSet.Quasicategory PoA.obj := PoA.property
  have : SSet.Quasicategory (Δ[1] : SSet.{1}) := stdSimplexQCatOne.property
  let u : ArrA.obj _⦋0⦌ := X.as.as
  let v : ArrA.obj _⦋0⦌ := Y.as.as
  let u' : ArrA.obj _⦋0⦌ := Z.as.as
  obtain ⟨ef, hef⟩ := exists_edge_of_hoHom_alr (Q := ArrA.obj) (x := u) (y := v) f
  obtain ⟨ew, hew⟩ := exists_edge_of_hoHom_alr (Q := ArrA.obj) (x := u) (y := u') w
  let span_arr : ((ihom PushoutCornerShape.{1}).obj ArrA.obj) _⦋0⦌ :=
    pushoutCornerVertexOfEdges ArrA ef.edge ew.edge (ef.src_eq.trans ew.src_eq.symm)
  let swapPo := ihomSwapIsoALR PushoutCornerShape.{1} (Δ[1] : SSet.{1}) A.obj
  let swapSq := ihomSwapIsoALR SquareShape.{1} (Δ[1] : SSet.{1}) A.obj
  let span_swap : ((ihom (Δ[1] : SSet.{1})).obj PoA.obj) _⦋0⦌ :=
    swapPo.hom.app (op ⦋0⦌) span_arr
  let sq_swap : ((ihom (Δ[1] : SSet.{1})).obj SqA.obj) _⦋0⦌ :=
    ((ihom (Δ[1] : SSet.{1})).map L_po.hom).app (op ⦋0⦌) span_swap
  let sq_arr : ((ihom SquareShape.{1}).obj ArrA.obj) _⦋0⦌ :=
    swapSq.inv.app (op ⦋0⦌) sq_swap
  -- Build equivalence edge in `Fun(PushoutCornerShape, ArrA)` from `span_arr` to `res(sq_arr)`.
  let e_unit := internalHomEdgeOfTwoIso eUnit
  have he_unit_eq : EdgeIsEquivalence e_unit := internalHomEdgeOfTwoIso_isEquivalence eUnit
  let g_span : stdSimplexQCatOne.{1} ⟶ PoA :=
    ObjectProperty.homMk (functorQCatDiagramOfVertex PoA span_swap)
  let e_unit_iso : g_span ≅ g_span ≫ (L_po ≫ pushoutRestriction A
      (canonicalFunctorQuasicategory SquareShape.{1} A)
      (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)) :=
    (Bicategory.rightUnitor g_span).symm ≪≫ Bicategory.whiskerLeftIso g_span eUnit
  let e_swap : ((ihom (Δ[1] : SSet.{1})).obj PoA.obj) _⦋1⦌ :=
    (internalHomEdgeOfTwoIso e_unit_iso).edge
  have he_swap_eq : EdgeIsEquivalence (SSet.Edge.mk' e_swap) :=
    edgeIsEquivalence_of_edge_eq _ (internalHomEdgeOfTwoIso e_unit_iso) rfl
      (internalHomEdgeOfTwoIso_isEquivalence e_unit_iso)
  have he_swap_src : ((ihom (Δ[1] : SSet.{1})).obj PoA.obj).δ (1 : Fin 2) e_swap = span_swap := by
    have h := (internalHomEdgeOfTwoIso e_unit_iso).src_eq
    change ((ihom stdSimplexQCatOne.{1}.obj).obj PoA.obj).δ (1 : Fin 2) (internalHomEdgeOfTwoIso e_unit_iso).edge = _
    rw [h]
    change SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj PoA.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj PoA.obj)).symm span_swap))) = span_swap
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have he_swap_tgt : ((ihom (Δ[1] : SSet.{1})).obj PoA.obj).δ (0 : Fin 2) e_swap =
      ((ihom (Δ[1] : SSet.{1})).map (pushoutRestriction A
        (canonicalFunctorQuasicategory SquareShape.{1} A)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)).hom).app (op ⦋0⦌) sq_swap := by
    have h := (internalHomEdgeOfTwoIso e_unit_iso).tgt_eq
    change ((ihom stdSimplexQCatOne.{1}.obj).obj PoA.obj).δ (0 : Fin 2) (internalHomEdgeOfTwoIso e_unit_iso).edge = _
    rw [h]
    apply (SSet.unitHomEquiv _).symm.injective
    apply MonoidalClosed.uncurry'_injective
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
    have hmap : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj PoA.obj)).symm
        (((ihom (Δ[1] : SSet.{1})).map (pushoutRestriction A
          (canonicalFunctorQuasicategory SquareShape.{1} A)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)).hom).app (op ⦋0⦌) sq_swap) =
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj PoA.obj)).symm span_swap ≫
          (ihom (Δ[1] : SSet.{1})).map (L_po ≫ pushoutRestriction A
            (canonicalFunctorQuasicategory SquareShape.{1} A)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)).hom := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      simp [SSet.unitHomEquiv, sq_swap]; rfl
    change (g_span ≫ L_po ≫ pushoutRestriction A
        (canonicalFunctorQuasicategory SquareShape.{1} A)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)).hom =
      MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj PoA.obj)).symm
          (((ihom (Δ[1] : SSet.{1})).map (pushoutRestriction A
            (canonicalFunctorQuasicategory SquareShape.{1} A)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)).hom).app (op ⦋0⦌) sq_swap))
    rw [hmap]
    unfold MonoidalClosed.uncurry'
    rw [MonoidalClosed.uncurry_natural_right, ← Category.assoc]
    rfl
  let e_span_arr : ((ihom PushoutCornerShape.{1}).obj ArrA.obj) _⦋1⦌ :=
    swapPo.inv.app (op ⦋1⦌) e_swap
  have he_span_arr_eq : EdgeIsEquivalence (SSet.Edge.mk' e_span_arr) :=
    edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e_swap).map swapPo.inv) rfl
      (he_swap_eq.map swapPo.inv)
  have he_span_arr_src : ((ihom PushoutCornerShape.{1}).obj ArrA.obj).δ (1 : Fin 2) e_span_arr =
      span_arr := by
    have hnat := ConcreteCategory.congr_hom
      (swapPo.inv.naturality (SimplexCategory.δ (1 : Fin 2)).op) e_swap
    have h1 : ((ihom PushoutCornerShape.{1}).obj ArrA.obj).δ (1 : Fin 2) e_span_arr =
        swapPo.inv.app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{1})).obj PoA.obj).δ (1 : Fin 2) e_swap) :=
      hnat.symm
    rw [h1, he_swap_src]
    exact sset_iso_inv_hom_app swapPo span_arr
  have he_span_arr_tgt : ((ihom PushoutCornerShape.{1}).obj ArrA.obj).δ (0 : Fin 2) e_span_arr =
      ((MonoidalClosed.pre pushoutCornerInclusion.{1}).app ArrA.obj).app (op ⦋0⦌) sq_arr := by
    have hnat := ConcreteCategory.congr_hom
      (swapPo.inv.naturality (SimplexCategory.δ (0 : Fin 2)).op) e_swap
    have h1 : ((ihom PushoutCornerShape.{1}).obj ArrA.obj).δ (0 : Fin 2) e_span_arr =
        swapPo.inv.app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{1})).obj PoA.obj).δ (0 : Fin 2) e_swap) :=
      hnat.symm
    rw [h1, he_swap_tgt]
    have hnat_sw := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ihomSwapIso_inv_naturality_fst_alr pushoutCornerInclusion.{1}
        (Δ[1] : SSet.{1}) A.obj) (op ⦋0⦌)) sq_swap
    change swapPo.inv.app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{1})).map ((MonoidalClosed.pre pushoutCornerInclusion.{1}).app A.obj)).app
          (op ⦋0⦌) sq_swap) = _
    exact hnat_sw.symm
  -- Restrict `e_span_arr` to the left and right legs of `PushoutCornerShape`.
  let resL := (MonoidalClosed.pre pushoutCornerLeftInclusion.{1}).app ArrA.obj
  let resR := (MonoidalClosed.pre pushoutCornerRightInclusion.{1}).app ArrA.obj
  let e_arr_L : ((ihom (Δ[1] : SSet.{1})).obj ArrA.obj) _⦋1⦌ := resL.app (op ⦋1⦌) e_span_arr
  let e_arr_R : ((ihom (Δ[1] : SSet.{1})).obj ArrA.obj) _⦋1⦌ := resR.app (op ⦋1⦌) e_span_arr
  have he_arr_L_eq : EdgeIsEquivalence (SSet.Edge.mk' e_arr_L) :=
    edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e_span_arr).map resL) rfl
      (he_span_arr_eq.map resL)
  have he_arr_R_eq : EdgeIsEquivalence (SSet.Edge.mk' e_arr_R) :=
    edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e_span_arr).map resR) rfl
      (he_span_arr_eq.map resR)
  -- Identify the source/target arrow edges of `e_arr_L` and `e_arr_R`.
  have hpre_arrow : ∀ (inc : (Δ[1] : SSet.{1}) ⟶ PushoutCornerShape.{1})
      (v_po : ((ihom PushoutCornerShape.{1}).obj ArrA.obj) _⦋0⦌),
      arrowVertexEdge ArrA (((MonoidalClosed.pre inc).app ArrA.obj).app (op ⦋0⦌) v_po) =
        SSet.yonedaEquiv (inc ≫ functorQCatDiagramOfVertex ArrA v_po) := by
    intro inc v_po
    unfold arrowVertexEdge functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{1})).obj ArrA.obj)).symm
        (((MonoidalClosed.pre inc).app ArrA.obj).app (op ⦋0⦌) v_po) =
        (SSet.unitHomEquiv ((ihom PushoutCornerShape.{1}).obj ArrA.obj)).symm v_po ≫
          (MonoidalClosed.pre inc).app ArrA.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    exact (congrArg MonoidalClosed.uncurry' h2).trans (uncurry'_comp_pre _ _)
  have heL_src : arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_L) =
      ef.edge := by
    have hnat := ConcreteCategory.congr_hom (resL.naturality (SimplexCategory.δ (1 : Fin 2)).op) e_span_arr
    have h1 : ((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_L =
        resL.app (op ⦋0⦌) span_arr := hnat.symm.trans (congrArg (resL.app (op ⦋0⦌)) he_span_arr_src)
    rw [h1, hpre_arrow, functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges]
    unfold pushoutCornerDiagramOfEdges
    rw [pushoutCornerShape_isPushout.{1}.inl_desc, Equiv.apply_symm_apply]
  have heR_src : arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_R) =
      ew.edge := by
    have hnat := ConcreteCategory.congr_hom (resR.naturality (SimplexCategory.δ (1 : Fin 2)).op) e_span_arr
    have h1 : ((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_R =
        resR.app (op ⦋0⦌) span_arr := hnat.symm.trans (congrArg (resR.app (op ⦋0⦌)) he_span_arr_src)
    rw [h1, hpre_arrow, functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges]
    unfold pushoutCornerDiagramOfEdges
    rw [pushoutCornerShape_isPushout.{1}.inr_desc, Equiv.apply_symm_apply]
  have heL_tgt : arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_L) =
      squareTopEdge ArrA sq_arr := by
    have hnat := ConcreteCategory.congr_hom (resL.naturality (SimplexCategory.δ (0 : Fin 2)).op) e_span_arr
    have h1 : ((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_L =
        resL.app (op ⦋0⦌) (((MonoidalClosed.pre pushoutCornerInclusion.{1}).app ArrA.obj).app (op ⦋0⦌) sq_arr) :=
      hnat.symm.trans (congrArg (resL.app (op ⦋0⦌)) he_span_arr_tgt)
    rw [h1, hpre_arrow]
    unfold squareTopEdge functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom PushoutCornerShape.{1}).obj ArrA.obj)).symm
        (((MonoidalClosed.pre pushoutCornerInclusion.{1}).app ArrA.obj).app (op ⦋0⦌) sq_arr) =
        (SSet.unitHomEquiv ((ihom SquareShape.{1}).obj ArrA.obj)).symm sq_arr ≫
          (MonoidalClosed.pre pushoutCornerInclusion.{1}).app ArrA.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    rw [h2, uncurry'_comp_pre, ← Category.assoc,
      pushoutCornerLeftInclusion_comp_pushoutCornerInclusion]
    rfl
  have heR_tgt : arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_R) =
      squareLeftVertEdge ArrA sq_arr := by
    have hnat := ConcreteCategory.congr_hom (resR.naturality (SimplexCategory.δ (0 : Fin 2)).op) e_span_arr
    have h1 : ((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_R =
        resR.app (op ⦋0⦌) (((MonoidalClosed.pre pushoutCornerInclusion.{1}).app ArrA.obj).app (op ⦋0⦌) sq_arr) :=
      hnat.symm.trans (congrArg (resR.app (op ⦋0⦌)) he_span_arr_tgt)
    rw [h1, hpre_arrow]
    unfold squareLeftVertEdge functorQCatDiagramOfVertex
    apply congrArg SSet.yonedaEquiv
    have h2 : (SSet.unitHomEquiv ((ihom PushoutCornerShape.{1}).obj ArrA.obj)).symm
        (((MonoidalClosed.pre pushoutCornerInclusion.{1}).app ArrA.obj).app (op ⦋0⦌) sq_arr) =
        (SSet.unitHomEquiv ((ihom SquareShape.{1}).obj ArrA.obj)).symm sq_arr ≫
          (MonoidalClosed.pre pushoutCornerInclusion.{1}).app ArrA.obj := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]; simp [SSet.unitHomEquiv]
    rw [h2, uncurry'_comp_pre, ← Category.assoc,
      pushoutCornerRightInclusion_comp_pushoutCornerInclusion,
      squareLeftVertInclusion_eq_delta2_lower]
  -- Notice `ev₀ e_arr_L = ev₀ e_arr_R` (both evaluate `e_span_arr` at `WalkingSpan.zero`)!
  have hev0_eq : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert0).app (op ⦋1⦌) e_arr_L =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert0).app (op ⦋1⦌) e_arr_R := by
    have hL := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pre_comp_internalHomEvaluationAtVertex pushoutCornerLeftInclusion.{1}
        ArrA.obj delta1Vert0) (op ⦋1⦌)) e_span_arr
    have hR := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pre_comp_internalHomEvaluationAtVertex pushoutCornerRightInclusion.{1}
        ArrA.obj delta1Vert0) (op ⦋1⦌)) e_span_arr
    have hv : pushoutCornerLeftInclusion.{1}.app (op ⦋0⦌) delta1Vert0 =
        pushoutCornerRightInclusion.{1}.app (op ⦋0⦌) delta1Vert0 := by
      ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
    exact hL.trans (by rw [hv]; exact hR.symm)
  -- Extract the commuting squares in `ho(ArrA)` from `e_arr_L`, `e_arr_R`, and `sq_arr`.
  obtain ⟨hL0, hL3, hL1, hL2, hcomm_L⟩ := arrowEdge_ho_square ArrA e_arr_L
  obtain ⟨hR0, hR3, hR1, hR2, hcomm_R⟩ := arrowEdge_ho_square ArrA e_arr_R
  obtain ⟨hS0, hS1, hS2, hS3, hcomm_S⟩ := square_ho_comm ArrA sq_arr
  have hφ0_iso : IsIso (edgeHomotopyClass (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert0).app (op ⦋1⦌) e_arr_L))) := by
    rw [← edgeIsEquivalence_iff_isIso]
    exact edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e_arr_L).map
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert0)) rfl
      (he_arr_L_eq.map _)
  have hφv_iso : IsIso (edgeHomotopyClass (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) := by
    rw [← edgeIsEquivalence_iff_isIso]
    exact edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e_arr_L).map
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1)) rfl
      (he_arr_L_eq.map _)
  have hφu'_iso : IsIso (edgeHomotopyClass (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) := by
    rw [← edgeIsEquivalence_iff_isIso]
    exact edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e_arr_R).map
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1)) rfl
      (he_arr_R_eq.map _)
  -- Assemble `P`, `w' : Y ⟶ P`, `f' : Z ⟶ P`.
  let p_vert : ArrA.obj _⦋0⦌ := ArrA.obj.δ (0 : Fin 2) (squareBotEdge ArrA sq_arr)
  let P : SSet.hoFunctor.obj ArrA.obj := homotopyObject p_vert
  have hv_eq : v = ArrA.obj.δ (1 : Fin 2)
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L) := by
    rw [← hL1, heL_src, ef.tgt_eq]
  have hv_tilde_eq : ArrA.obj.δ (0 : Fin 2)
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L) =
      ArrA.obj.δ (1 : Fin 2) (squareRightVertEdge ArrA sq_arr) := by
    rw [hL3, heL_tgt, hS1]
  have hu'_eq : u' = ArrA.obj.δ (1 : Fin 2)
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R) := by
    rw [← hR1, heR_src, ew.tgt_eq]
  have hu'_tilde_eq : ArrA.obj.δ (0 : Fin 2)
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R) =
      ArrA.obj.δ (1 : Fin 2) (squareBotEdge ArrA sq_arr) := by
    rw [hR3, heR_tgt, hS2]
  let w' : Y ⟶ P :=
    eqToHom (congrArg homotopyObject hv_eq) ≫
    edgeHomotopyClass (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)) ≫
    eqToHom (congrArg homotopyObject hv_tilde_eq) ≫
    edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
    eqToHom (congrArg homotopyObject hS3)
  let f' : Z ⟶ P :=
    eqToHom (congrArg homotopyObject hu'_eq) ≫
    edgeHomotopyClass (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)) ≫
    eqToHom (congrArg homotopyObject hu'_tilde_eq) ≫
    edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr))
  refine ⟨P, w', f', ?_, ?_⟩
  · -- Show `IsIso (ho(ell1).map w')` by showing `ell1 (squareRightVertEdge ArrA sq_arr)` is an equivalence.
    have hs_equiv : EdgeIsEquivalence
        ((SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)).map ell1.hom) := by
      apply ihom_edgeIsEquivalence_of_pointwise_alr
      intro k
      have hnat_ev := ConcreteCategory.congr_hom
        (NatTrans.congr_app (internalHomEvaluationAtVertex_comp_map (K := (Δ[1] : SSet.{1}))
          ell.hom k) (op ⦋1⦌)) (squareRightVertEdge ArrA sq_arr)
      let span_k : ((ihom PushoutCornerShape.{1}).obj A.obj) _⦋0⦌ :=
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) PoA.obj k).app (op ⦋0⦌) span_swap
      have hsq_k : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj k).app (op ⦋1⦌)
            (squareRightVertEdge ArrA sq_arr) =
          squareRightVertEdge A (mapVertex L_po span_k) := by
        have h1 := eval_pre_swap_inv_alr (X := A.obj) squareRightVertInclusion.{1} sq_swap k
        have h2 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (internalHomEvaluationAtVertex_comp_map (K := (Δ[1] : SSet.{1}))
            L_po.hom k) (op ⦋0⦌)) span_swap
        exact h1.trans (congrArg (squareRightVertEdge A) h2)
      have hleg_k : pushoutCornerRightLeg A span_k =
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj k).app (op ⦋1⦌) ew.edge := by
        have h1 := eval_pre_swap_inv_alr (X := A.obj) pushoutCornerRightLegInclusion.{1} span_swap k
        have hsw_id : swapPo.inv.app (op ⦋0⦌) span_swap = span_arr :=
          sset_iso_inv_hom_app swapPo span_arr
        rw [hsw_id] at h1
        have hleg_arr : pushoutCornerRightLeg ArrA span_arr = ew.edge := by
          unfold pushoutCornerRightLeg
          rw [pushoutCornerRightLegInclusion_eq_rightInclusion,
            functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges]
          unfold pushoutCornerDiagramOfEdges
          rw [pushoutCornerShape_isPushout.{1}.inr_desc, Equiv.apply_symm_apply]
        exact h1.symm.trans (congrArg _ hleg_arr)
      have hsat_k : (UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell).marked
          (pushoutCornerRightLeg A span_k) := by
        rw [hleg_k]
        change EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌)
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj k).app (op ⦋1⦌) ew.edge)))
        have hew_L : EdgeIsEquivalence (ew.map ell1.hom) := by
          rw [edgeIsEquivalence_iff_isIso, ← hoFunctor_map_edgeHomotopyClass_alr, hew]
          exact hw
        have hnat_ew := ConcreteCategory.congr_hom
          (NatTrans.congr_app (internalHomEvaluationAtVertex_comp_map (K := (Δ[1] : SSet.{1}))
            ell.hom k) (op ⦋1⦌)) ew.edge
        exact edgeIsEquivalence_of_edge_eq _ ((ew.map ell1.hom).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj k)) hnat_ew.symm
          (hew_L.map _)
      have hsec3 := directDG_pushoutKanExtension_rightVert_inverts_of_saturated
        L_po adj eUnit hPoInv span_k hsat_k
      exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk'
        (ell.hom.app (op ⦋1⦌) (squareRightVertEdge A (mapVertex L_po span_k))))
        (hnat_ev.trans (congrArg (ell.hom.app (op ⦋1⦌)) hsq_k)) hsec3
    have hs_iso : IsIso ((SSet.hoFunctor.map ell1.hom).toFunctor.map
        (edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)))) := by
      rw [hoFunctor_map_edgeHomotopyClass_alr, ← edgeIsEquivalence_iff_isIso]
      exact hs_equiv
    dsimp only [w']
    simp only [Functor.map_comp]
    infer_instance
  · -- Prove `f ≫ w' = w ≫ f'` from `hcomm_L`, `hcomm_R`, `hcomm_S`, and `hev0_eq`.
    have hedge_mk : ∀ {a b : ArrA.obj _⦋0⦌} (e : SSet.Edge a b),
        edgeHomotopyClass e = eqToHom (congrArg homotopyObject e.src_eq.symm) ≫
          edgeHomotopyClass (SSet.Edge.mk' e.edge) ≫
          eqToHom (congrArg homotopyObject e.tgt_eq) := by
      rintro _ _ ⟨e, rfl, rfl⟩; simp; rfl
    have hheq_comp_right : ∀ {a₁ a₂ b c : SSet.hoFunctor.obj ArrA.obj}
        (ha : a₁ = a₂) (p : a₁ ⟶ b) (q : a₂ ⟶ b) (hpq : HEq p q) (k : b ⟶ c),
        HEq (p ≫ k) (q ≫ k) := by
      rintro _ _ _ _ rfl p _ rfl k; rfl
    have hL_heq : HEq (f ≫ w')
        (edgeHomotopyClass (SSet.Edge.mk'
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert0).app (op ⦋1⦌) e_arr_L)) ≫
        eqToHom (congrArg homotopyObject hL2) ≫
        edgeHomotopyClass (SSet.Edge.mk'
          (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_L))) ≫
        eqToHom (congrArg homotopyObject ((congrArg (ArrA.obj.δ (0 : Fin 2)) heL_tgt).trans hS1)) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS3)) := by
      have hf_eq : HEq (f ≫ eqToHom (congrArg homotopyObject hv_eq) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)))
          (edgeHomotopyClass (SSet.Edge.mk'
            (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_L))) ≫
          eqToHom (congrArg homotopyObject hL1) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) := by
        rw [← hef]
        have h1 : ∀ (a b : ArrA.obj _⦋1⦌) (hab : a = b)
            (ha : ArrA.obj.δ (0 : Fin 2) a = ArrA.obj.δ (1 : Fin 2)
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))
            (hb : ArrA.obj.δ (0 : Fin 2) b = ArrA.obj.δ (1 : Fin 2)
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)),
            HEq (edgeHomotopyClass (SSet.Edge.mk' a) ≫ eqToHom (congrArg homotopyObject ha) ≫
                edgeHomotopyClass (SSet.Edge.mk'
                  ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)))
              (edgeHomotopyClass (SSet.Edge.mk' b) ≫ eqToHom (congrArg homotopyObject hb) ≫
                edgeHomotopyClass (SSet.Edge.mk'
                  ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) := by
          rintro a _ rfl ha hb; rfl
        have hef_eq : edgeHomotopyClass ef ≫ eqToHom (congrArg homotopyObject hv_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)) =
            eqToHom (congrArg homotopyObject ef.src_eq.symm) ≫
            edgeHomotopyClass (SSet.Edge.mk' ef.edge) ≫
            eqToHom (congrArg homotopyObject (ef.tgt_eq.trans hv_eq)) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)) := by
          rw [hedge_mk ef]; simp only [Category.assoc, eqToHom_trans_assoc]
        rw [hef_eq]
        have hstrip : HEq (eqToHom (congrArg homotopyObject ef.src_eq.symm) ≫
            edgeHomotopyClass (SSet.Edge.mk' ef.edge) ≫
            eqToHom (congrArg homotopyObject (ef.tgt_eq.trans hv_eq)) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)))
            (edgeHomotopyClass (SSet.Edge.mk' ef.edge) ≫
            eqToHom (congrArg homotopyObject (ef.tgt_eq.trans hv_eq)) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) := by
          simp only [eqToHom_comp_heq_iff]; rfl
        exact hstrip.trans (h1 _ _ heL_src.symm (ef.tgt_eq.trans hv_eq) hL1)
      have hstep : HEq (f ≫ w')
          (((edgeHomotopyClass (SSet.Edge.mk'
            (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_L))) ≫
          eqToHom (congrArg homotopyObject hL1) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) ≫
          eqToHom (congrArg homotopyObject hL3)) ≫
          eqToHom (congrArg homotopyObject (congrArg (ArrA.obj.δ (0 : Fin 2)) heL_tgt ▸ hS1 :
            ArrA.obj.δ (0 : Fin 2) (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_L)) =
            ArrA.obj.δ (1 : Fin 2) (squareRightVertEdge ArrA sq_arr))) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
          eqToHom (congrArg homotopyObject hS3)) := by
        dsimp only [w']
        have hassoc : f ≫ eqToHom (congrArg homotopyObject hv_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L)) ≫
            eqToHom (congrArg homotopyObject hv_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
            eqToHom (congrArg homotopyObject hS3) =
            (f ≫ eqToHom (congrArg homotopyObject hv_eq) ≫
              edgeHomotopyClass (SSet.Edge.mk'
                ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) ≫
            eqToHom (congrArg homotopyObject hv_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
            eqToHom (congrArg homotopyObject hS3) := by simp only [Category.assoc]
        rw [hassoc]
        have hcombine : ∀ {a b c d : SSet.hoFunctor.obj ArrA.obj} (p q : a ⟶ c) (hpq : HEq p q)
            (hcb : c = b) (hcb' : c = b) (k : b ⟶ d),
            HEq (p ≫ eqToHom hcb ≫ k) (q ≫ eqToHom hcb' ≫ k) := by
          rintro _ _ _ _ p q hpq rfl _ k; cases hpq; rfl
        have hstep1 : HEq ((f ≫ eqToHom (congrArg homotopyObject hv_eq) ≫
              edgeHomotopyClass (SSet.Edge.mk'
                ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) ≫
            eqToHom (congrArg homotopyObject hv_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
            eqToHom (congrArg homotopyObject hS3))
            ((edgeHomotopyClass (SSet.Edge.mk'
              (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_L))) ≫
            eqToHom (congrArg homotopyObject hL1) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_L))) ≫
            eqToHom (congrArg homotopyObject hv_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
            eqToHom (congrArg homotopyObject hS3)) := by
          have hsrc_u : u = ArrA.obj.δ (1 : Fin 2)
              (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_L)) := by
            rw [heL_src, ef.src_eq]
          have heq_src : X = homotopyObject (ArrA.obj.δ (1 : Fin 2)
              (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_L))) :=
            congrArg homotopyObject hsrc_u
          exact hheq_comp_right heq_src _ _ hf_eq _
        refine hstep1.trans ?_
        simp only [Category.assoc, eqToHom_trans_assoc]
        rfl
      refine hstep.trans ?_
      rw [hcomm_L]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_comp_heq_iff]
      rfl
    have hR_heq : HEq (w ≫ f')
        (edgeHomotopyClass (SSet.Edge.mk'
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert0).app (op ⦋1⦌) e_arr_R)) ≫
        eqToHom (congrArg homotopyObject hR2) ≫
        edgeHomotopyClass (SSet.Edge.mk'
          (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_R))) ≫
        eqToHom (congrArg homotopyObject (congrArg (ArrA.obj.δ (0 : Fin 2)) heR_tgt ▸ hS2 :
          ArrA.obj.δ (0 : Fin 2) (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_R)) =
          ArrA.obj.δ (1 : Fin 2) (squareBotEdge ArrA sq_arr))) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr))) := by
      have hw_eq : HEq (w ≫ eqToHom (congrArg homotopyObject hu'_eq) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)))
          (edgeHomotopyClass (SSet.Edge.mk'
            (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_R))) ≫
          eqToHom (congrArg homotopyObject hR1) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) := by
        rw [← hew]
        have h1 : ∀ (a b : ArrA.obj _⦋1⦌) (hab : a = b)
            (ha : ArrA.obj.δ (0 : Fin 2) a = ArrA.obj.δ (1 : Fin 2)
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))
            (hb : ArrA.obj.δ (0 : Fin 2) b = ArrA.obj.δ (1 : Fin 2)
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)),
            HEq (edgeHomotopyClass (SSet.Edge.mk' a) ≫ eqToHom (congrArg homotopyObject ha) ≫
                edgeHomotopyClass (SSet.Edge.mk'
                  ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)))
              (edgeHomotopyClass (SSet.Edge.mk' b) ≫ eqToHom (congrArg homotopyObject hb) ≫
                edgeHomotopyClass (SSet.Edge.mk'
                  ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) := by
          rintro a _ rfl ha hb; rfl
        have hew_eq : edgeHomotopyClass ew ≫ eqToHom (congrArg homotopyObject hu'_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)) =
            eqToHom (congrArg homotopyObject ew.src_eq.symm) ≫
            edgeHomotopyClass (SSet.Edge.mk' ew.edge) ≫
            eqToHom (congrArg homotopyObject (ew.tgt_eq.trans hu'_eq)) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)) := by
          rw [hedge_mk ew]; simp only [Category.assoc, eqToHom_trans_assoc]
        rw [hew_eq]
        have hstrip : HEq (eqToHom (congrArg homotopyObject ew.src_eq.symm) ≫
            edgeHomotopyClass (SSet.Edge.mk' ew.edge) ≫
            eqToHom (congrArg homotopyObject (ew.tgt_eq.trans hu'_eq)) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)))
            (edgeHomotopyClass (SSet.Edge.mk' ew.edge) ≫
            eqToHom (congrArg homotopyObject (ew.tgt_eq.trans hu'_eq)) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) := by
          simp only [eqToHom_comp_heq_iff]; rfl
        exact hstrip.trans (h1 _ _ heR_src.symm (ew.tgt_eq.trans hu'_eq) hR1)
      have hstep : HEq (w ≫ f')
          (((edgeHomotopyClass (SSet.Edge.mk'
            (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_R))) ≫
          eqToHom (congrArg homotopyObject hR1) ≫
          edgeHomotopyClass (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) ≫
          eqToHom (congrArg homotopyObject hR3)) ≫
          eqToHom (congrArg homotopyObject (congrArg (ArrA.obj.δ (0 : Fin 2)) heR_tgt ▸ hS2 :
            ArrA.obj.δ (0 : Fin 2) (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_R)) =
            ArrA.obj.δ (1 : Fin 2) (squareBotEdge ArrA sq_arr))) ≫
          edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr))) := by
        dsimp only [f']
        have hassoc : w ≫ eqToHom (congrArg homotopyObject hu'_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R)) ≫
            eqToHom (congrArg homotopyObject hu'_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr)) =
            (w ≫ eqToHom (congrArg homotopyObject hu'_eq) ≫
              edgeHomotopyClass (SSet.Edge.mk'
                ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) ≫
            eqToHom (congrArg homotopyObject hu'_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr)) := by simp only [Category.assoc]
        rw [hassoc]
        have hsrc_u : u = ArrA.obj.δ (1 : Fin 2)
            (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_R)) := by
          rw [heR_src, ew.src_eq]
        have heq_src : X = homotopyObject (ArrA.obj.δ (1 : Fin 2)
            (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_R))) :=
          congrArg homotopyObject hsrc_u
        have hstep1 : HEq ((w ≫ eqToHom (congrArg homotopyObject hu'_eq) ≫
              edgeHomotopyClass (SSet.Edge.mk'
                ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) ≫
            eqToHom (congrArg homotopyObject hu'_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr)))
            ((edgeHomotopyClass (SSet.Edge.mk'
              (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (1 : Fin 2) e_arr_R))) ≫
            eqToHom (congrArg homotopyObject hR1) ≫
            edgeHomotopyClass (SSet.Edge.mk'
              ((internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) ArrA.obj delta1Vert1).app (op ⦋1⦌) e_arr_R))) ≫
            eqToHom (congrArg homotopyObject hu'_tilde_eq) ≫
            edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr))) := by
          exact hheq_comp_right heq_src _ _ hw_eq _
        refine hstep1.trans ?_
        simp only [Category.assoc, eqToHom_trans_assoc]
        rfl
      refine hstep.trans ?_
      rw [hcomm_R]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_comp_heq_iff]
      rfl
    apply eq_of_heq
    refine hL_heq.trans ?_
    refine (?_ : HEq _ _).trans hR_heq.symm
    -- Both sides equal `φ₀ ≫ (top ≫ right)` vs `φ₀ ≫ (left ≫ bot)`, which match by `hcomm_S` and `hev0_eq`!
    have hmid : HEq
        (edgeHomotopyClass (SSet.Edge.mk'
          (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_L))) ≫
        eqToHom (congrArg homotopyObject (congrArg (ArrA.obj.δ (0 : Fin 2)) heL_tgt ▸ hS1 :
          ArrA.obj.δ (0 : Fin 2) (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_L)) =
          ArrA.obj.δ (1 : Fin 2) (squareRightVertEdge ArrA sq_arr))) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS3))
        (edgeHomotopyClass (SSet.Edge.mk' (squareTopEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS1) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS3)) := by
      have hgen : ∀ (a b : ArrA.obj _⦋1⦌) (hab : a = b)
          (ha : ArrA.obj.δ (0 : Fin 2) a = ArrA.obj.δ (1 : Fin 2) (squareRightVertEdge ArrA sq_arr))
          (hb : ArrA.obj.δ (0 : Fin 2) b = ArrA.obj.δ (1 : Fin 2) (squareRightVertEdge ArrA sq_arr)),
          HEq (edgeHomotopyClass (SSet.Edge.mk' a) ≫ eqToHom (congrArg homotopyObject ha) ≫
              edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
              eqToHom (congrArg homotopyObject hS3))
            (edgeHomotopyClass (SSet.Edge.mk' b) ≫ eqToHom (congrArg homotopyObject hb) ≫
              edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
              eqToHom (congrArg homotopyObject hS3)) := by
        rintro a _ rfl ha hb; rfl
      exact hgen _ _ heL_tgt (congrArg (ArrA.obj.δ (0 : Fin 2)) heL_tgt ▸ hS1) hS1
    have hmid2 : HEq
        (edgeHomotopyClass (SSet.Edge.mk'
          (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_R))) ≫
        eqToHom (congrArg homotopyObject (congrArg (ArrA.obj.δ (0 : Fin 2)) heR_tgt ▸ hS2 :
          ArrA.obj.δ (0 : Fin 2) (arrowVertexEdge ArrA (((ihom (Δ[1] : SSet.{1})).obj ArrA.obj).δ (0 : Fin 2) e_arr_R)) =
          ArrA.obj.δ (1 : Fin 2) (squareBotEdge ArrA sq_arr))) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr)))
        (edgeHomotopyClass (SSet.Edge.mk' (squareLeftVertEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS2) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr))) := by
      have hgen : ∀ (a b : ArrA.obj _⦋1⦌) (hab : a = b)
          (ha : ArrA.obj.δ (0 : Fin 2) a = ArrA.obj.δ (1 : Fin 2) (squareBotEdge ArrA sq_arr))
          (hb : ArrA.obj.δ (0 : Fin 2) b = ArrA.obj.δ (1 : Fin 2) (squareBotEdge ArrA sq_arr)),
          HEq (edgeHomotopyClass (SSet.Edge.mk' a) ≫ eqToHom (congrArg homotopyObject ha) ≫
              edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr)))
            (edgeHomotopyClass (SSet.Edge.mk' b) ≫ eqToHom (congrArg homotopyObject hb) ≫
              edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr))) := by
        rintro a _ rfl ha hb; rfl
      exact hgen _ _ heR_tgt (congrArg (ArrA.obj.δ (0 : Fin 2)) heR_tgt ▸ hS2) hS2
    have htop_bot : HEq
        (edgeHomotopyClass (SSet.Edge.mk' (squareTopEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS1) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareRightVertEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS3))
        (edgeHomotopyClass (SSet.Edge.mk' (squareLeftVertEdge ArrA sq_arr)) ≫
        eqToHom (congrArg homotopyObject hS2) ≫
        edgeHomotopyClass (SSet.Edge.mk' (squareBotEdge ArrA sq_arr))) := by
      rw [hcomm_S]
      simp only [eqToHom_comp_heq_iff]; rfl
    have hsq_eq := hmid.trans (htop_bot.trans hmid2.symm)
    have hglue : ∀ {a b c d : SSet.hoFunctor.obj ArrA.obj}
        (p : a ⟶ b) (q : a ⟶ b) (hpq : p = q)
        (hbc : b = c) (hbd : b = d)
        (r : c ⟶ P) (s : d ⟶ P) (hrs : HEq r s),
        HEq (p ≫ eqToHom hbc ≫ r) (q ≫ eqToHom hbd ≫ s) := by
      rintro _ _ _ _ p _ rfl rfl rfl r s hrs; cases hrs; rfl
    have hgen_ev0 : ∀ (e₁ e₂ : ArrA.obj _⦋1⦌) (he12 : e₁ = e₂)
        {c d : SSet.hoFunctor.obj ArrA.obj}
        (h1 : homotopyObject (ArrA.obj.δ (0 : Fin 2) e₁) = c)
        (h2 : homotopyObject (ArrA.obj.δ (0 : Fin 2) e₂) = d)
        (r : c ⟶ P) (s : d ⟶ P) (hrs : HEq r s),
        HEq (edgeHomotopyClass (SSet.Edge.mk' e₁) ≫ eqToHom h1 ≫ r)
          (edgeHomotopyClass (SSet.Edge.mk' e₂) ≫ eqToHom h2 ≫ s) := by
      rintro e₁ _ rfl c d h1 h2 r s hrs
      exact hglue _ _ rfl h1 h2 r s hrs
    exact hgen_ev0 _ _ hev0_eq _ _ _ _ hsq_eq

/-- **Arrow-level `QCatLeftRoofProperty`** from pushout Kan extension marked-edge invariance and
arrow mapping-quasicategory localization. -/
theorem directDG_arrowPostcomp_leftRoofProperty_of_pushoutKan_and_arrowLocalization
    (L_po : functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat))
    (adj : Bicategory.Adjunction L_po
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)))
    (eUnit :
      letI : Category
          (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      𝟙 _ ≅
        L_po ≫
          pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat))
    (hPoInv : InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (L_po ≫ functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hArrowLoc : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    QCatLeftRoofProperty
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  qcatLeftRoof_of_saturatedLeftOre
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
    hArrowLoc
    functorQCatPostcomp_arrow_essSurj
    (fun f w hw ↦ directDG_arrowPostcomp_saturatedLeftOre_of_pushoutKan L_po adj eUnit hPoInv f w hw)

/-- **Arrow-level `QCatLeftRoofProperty`** from `DirectDGStrictCornerInputRelaxed` and arrow
mapping-quasicategory localization. -/
theorem directDG_arrowPostcomp_leftRoofProperty_of_strictCornerRelaxed_and_arrowLocalization
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hArrowLoc : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    QCatLeftRoofProperty
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) := by
  let _ := strict.hDirect.pushoutKanExtension
  exact directDG_arrowPostcomp_leftRoofProperty_of_pushoutKan_and_arrowLocalization
    (Bicategory.leftAdjoint
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)))
    (Bicategory.Adjunction.ofIsRightAdjoint
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)))
    strict.eUnit
    (DirectBridgeRelaxed.directDG_pushoutKanExtension_invertsMarkedEdges_relaxed strict)
    hArrowLoc

/-- **Arrow-level `QCatLeftRoofProperty`** from `DirectDGStrictCornerInputRelaxed` and
vertical-source localization on `Fun(Δ[1], N_dg)`. -/
theorem directDG_arrowPostcomp_leftRoofProperty_of_strictCornerRelaxed_and_vertSource
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    QCatLeftRoofProperty
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_arrowPostcomp_leftRoofProperty_of_strictCornerRelaxed_and_arrowLocalization strict
    (DirectStabilityBridge.directDG_mappingLocalization_arrow_of_sourceVerticalLocalization hVert)

end ArrowLeftRoofExports

end Infinity
end LeanLCAExactChallenge
