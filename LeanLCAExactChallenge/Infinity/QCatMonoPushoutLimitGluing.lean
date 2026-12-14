/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingCubeEquivalence
import LeanLCAExactChallenge.Infinity.EndpointFiberHigherRelativeLift
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeRecognitionWire
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCornerExtensions
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientFiniteBicomplete
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientStableCalculus
import LeanLCAExactChallenge.Infinity.JoyalParameterizedExtension
import LeanLCAExactChallenge.Infinity.InnerAnodyneMapping

/-! # Mono pushout gluing for limits and colimits in quasicategories

This file proves `HasMonoPushoutLimitGluing Q` and `HasMonoPushoutColimitGluing Q` for any
quasicategory `Q : SSet.QCat.{u}` admitting finite pullbacks / pushouts (in particular, equipped
with `StableCornerExtensionData Q`), closing `HasFiniteInfinityBicompleteness` from
`StableCornerExtensionData` and removing the pushout-gluing hypotheses from
`StableSquareCalculus correctedQuotientDGQCat`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed HomotopicalAlgebra
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Pullback cogluing for left fibrations between Kan complexes -/

section LeftFibrationPullbackCogluing

private lemma natTrans_app_eq' {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) : f.app U x = g.app U x := by
  rw [h]

private lemma natTrans_nat_eq' {X Y : SSet.{u}} (f : X ⟶ Y) {U V : SimplexCategoryᵒᵖ}
    (α : U ⟶ V) (x : X.obj U) : f.app V (X.map α x) = Y.map α (f.app U x) :=
  ConcreteCategory.congr_hom (f.naturality α) x

private lemma uncurry_comp_eval₀' {X Y : SSet.{u}} (K : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    (MonoidalClosed.uncurry K).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x) =
      (K ≫ internalHomEdgeEval₀ Y).app U x := by
  have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 =
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit := by
    apply SSet.stdSimplex.ext; intro i; rfl
  rw [hv]
  rfl

private lemma uncurry_comp_eval₁' {X Y : SSet.{u}} (K : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    (MonoidalClosed.uncurry K).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, x) =
      (K ≫ internalHomEdgeEval₁ Y).app U x := by
  have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 =
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit := by
    apply SSet.stdSimplex.ext; intro i; rfl
  rw [hv]
  rfl

private lemma ihom_map_comp_eval₀'' {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₀ B =
      internalHomEdgeEval₀ A ≫ f := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  rw [← uncurry_comp_eval₀']
  have huncurry : MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{u})).map f) =
      MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A)) ≫ f := by
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f), MonoidalClosed.uncurry_natural_right]
  rw [huncurry, NatTrans.comp_app, ConcreteCategory.comp_apply, uncurry_comp_eval₀',
    Category.id_comp]
  rfl

private lemma ihom_map_comp_eval₁'' {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₁ B =
      internalHomEdgeEval₁ A ≫ f := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  rw [← uncurry_comp_eval₁']
  have huncurry : MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{u})).map f) =
      MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A)) ≫ f := by
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f), MonoidalClosed.uncurry_natural_right]
  rw [huncurry, NatTrans.comp_app, ConcreteCategory.comp_apply, uncurry_comp_eval₁',
    Category.id_comp]
  rfl

private lemma horn10_app_eq' {U : SimplexCategoryᵒᵖ}
    (t : (SSet.horn.{u} 1 (0 : Fin 2) : SSet.{u}).obj U) :
    (SSet.horn.{u} 1 (0 : Fin 2)).ι.app U t =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
  rcases t with ⟨t, ht⟩
  apply SSet.stdSimplex.ext
  intro a
  have hne : (SSet.stdSimplex.objEquiv t).toOrderHom a ≠ 1 := by
    intro h1
    have hmem : (1 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv t).toOrderHom := ⟨a, h1⟩
    rw [SSet.mem_horn_iff] at ht
    have hsub : Set.range (SSet.stdSimplex.objEquiv t).toOrderHom ∪ {(0 : Fin 2)} = Set.univ := by
      ext j; fin_cases j <;> simp [hmem]
    exact ht hsub
  change (SSet.stdSimplex.objEquiv t).toOrderHom a = (0 : Fin 2)
  generalize hval : (SSet.stdSimplex.objEquiv t).toOrderHom a = j at hne ⊢
  fin_cases j
  · rfl
  · exact absurd rfl hne

/-- The pullback of a left fibration along any morphism is a left fibration. -/
lemma leftFibration_of_isPullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) [LeftFibration p] :
    LeftFibration fst := by
  refine ⟨fun K L j hj ↦ ?_⟩
  have : HasLiftingProperty j p := LeftFibration.mem j hj
  constructor
  intro u v sq
  have sq' : CommSq (u ≫ snd) j p (v ≫ g) :=
    ⟨by rw [Category.assoc, ← hpb.w, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨{
    l := hpb.lift v sq'.lift sq'.fac_right.symm
    fac_left := by
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, sq.w]
      · rw [Category.assoc, hpb.lift_snd, sq'.fac_left]
    fac_right := hpb.lift_fst _ _ _
  }⟩⟩

/-- The domain of a left fibration over a Kan complex is a Kan complex. -/
theorem kanComplex_of_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] [SSet.KanComplex B] :
    SSet.KanComplex E := by
  have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
  apply quasicategory_all_edges_equivalences_kan E
  intro s
  apply LeftFibration.edgeIsEquivalence_of_map p (SSet.Edge.mk' s)
  exact edgeIsEquivalence_of_kan B ((SSet.Edge.mk' s).map p)

/-- Lift a relative homotopy `H_C : Δ[m] ⟶ (ihom Δ[1]).obj C` forward from endpoint `0`
along a left fibration `p : E ⟶ C`. -/
private lemma lift_homotopy_from_zero_of_leftFibration
    {E C : SSet.{u}} {p : E ⟶ C} [LeftFibration p]
    {m : ℕ} (uE : (SSet.boundary.{u} m : SSet.{u}) ⟶ E)
    (vE : (Δ[m] : SSet.{u}) ⟶ E)
    (H_C : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (huv : (SSet.boundary.{u} m).ι ≫ vE = uE)
    (hH0 : H_C ≫ internalHomEdgeEval₀ C = vE ≫ p)
    (hHbd : (SSet.boundary.{u} m).ι ≫ H_C =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (uE ≫ p)) :
    ∃ H_E : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E,
      H_E ≫ (ihom (Δ[1] : SSet.{u})).map p = H_C ∧
      H_E ≫ internalHomEdgeEval₀ E = vE ∧
      (SSet.boundary.{u} m).ι ≫ H_E =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) uE := by
  let T := SSet.horn.{u} 1 (0 : Fin 2)
  let S := SSet.boundary.{u} m
  have han : leftAnodyneExtensions (T.unionProd S).ι :=
    leftAnodyneExtensions_unionProd_ι (0 : Fin 1) m
  have : HasLiftingProperty (T.unionProd S).ι p :=
    leftAnodyneExtensions_hasLiftingProperty han
  let f₁ : (Δ[1] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ E :=
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (S : SSet.{u}) ≫ uE
  let f₂ : (T : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E :=
    CartesianMonoidalCategory.snd (T : SSet.{u}) (Δ[m] : SSet.{u}) ≫ vE
  have hcompat : (T.ι ▷ (S : SSet.{u})) ≫ f₁ = ((T : SSet.{u}) ◁ S.ι) ≫ f₂ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change uE.app U x.2 = (S.ι ≫ vE).app U x.2
    rw [huv]
  let top : (T.unionProd S : SSet.{u}) ⟶ E :=
    (SSet.Subcomplex.unionProd.isPushout T S).desc f₁ f₂ hcompat
  have hsq : CommSq top (T.unionProd S).ι p (MonoidalClosed.uncurry H_C) := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout T S).hom_ext
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inl_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      have hbd := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg MonoidalClosed.uncurry hHbd) U) x
      simpa [f₁, MonoidalClosed.uncurry_natural_left, constantInternalHomFamily] using hbd.symm
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inr_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      change (vE ≫ p).app U x.2 = (MonoidalClosed.uncurry H_C).app U (T.ι.app U x.1, x.2)
      rw [horn10_app_eq' x.1, uncurry_comp_eval₀', hH0]
  let liftMap : (Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E := hsq.lift
  refine ⟨MonoidalClosed.curry liftMap, ?_, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact hsq.fac_right
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₀', MonoidalClosed.uncurry_curry]
    let t₀ : (T : SSet.{u}).obj U :=
      ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, by
        rw [SSet.mem_horn_iff]
        intro h
        have h1 : (1 : Fin 2) ∈ Set.range
            (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)).toOrderHom ∪
              {(0 : Fin 2)} := h.symm ▸ Set.mem_univ (1 : Fin 2)
        rcases h1 with ⟨a, ha⟩ | h10
        · change (0 : Fin 2) = 1 at ha; exact absurd ha (by decide)
        · exact absurd h10 (by decide)⟩
    have hl_nat : (T.ι ▷ (Δ[m] : SSet.{u})) ≫ liftMap = f₂ := by
      have h := congrArg (SSet.Subcomplex.unionProd.ι₂ T S ≫ ·) hsq.fac_left
      rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι] at h
      exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inr_desc f₁ f₂ hcompat)
    exact natTrans_app_eq' hl_nat U ((t₀, x) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have hl_nat : ((Δ[1] : SSet.{u}) ◁ S.ι) ≫ liftMap = f₁ := by
      have h := congrArg (SSet.Subcomplex.unionProd.ι₁ T S ≫ ·) hsq.fac_left
      rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι] at h
      exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inl_desc f₁ f₂ hcompat)
    simpa [f₁, constantInternalHomFamily] using hl_nat

/-- Given two relative homotopies `H₁, H₀ : Δ[m] ⟶ (ihom Δ[1]).obj E₂` starting at the same
`0`-endpoint, constant on `∂Δ[m]`, and having the same projection along a left fibration
`p₂ : E₂ ⟶ C`, construct a strictly fiberwise relative homotopy from `H₁|_1` to `H₀|_1`
via a `Λ[2, 0] ↪ Δ[2]` pushout-product fill. -/
private lemma lift_homotopy_horn20_of_leftFibration
    {E₂ C : SSet.{u}} {p₂ : E₂ ⟶ C} [LeftFibration p₂]
    {m : ℕ} (u : (SSet.boundary.{u} m : SSet.{u}) ⟶ E₂)
    (H₁ H₀ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂)
    (h0 : H₁ ≫ internalHomEdgeEval₀ E₂ = H₀ ≫ internalHomEdgeEval₀ E₂)
    (hbd1 : (SSet.boundary.{u} m).ι ≫ H₁ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u)
    (hbd0 : (SSet.boundary.{u} m).ι ≫ H₀ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u)
    (hproj : H₁ ≫ (ihom (Δ[1] : SSet.{u})).map p₂ =
      H₀ ≫ (ihom (Δ[1] : SSet.{u})).map p₂) :
    ∃ H : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂,
      H ≫ internalHomEdgeEval₀ E₂ = H₁ ≫ internalHomEdgeEval₁ E₂ ∧
      H ≫ internalHomEdgeEval₁ E₂ = H₀ ≫ internalHomEdgeEval₁ E₂ ∧
      (SSet.boundary.{u} m).ι ≫ H =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u ∧
      H ≫ (ihom (Δ[1] : SSet.{u})).map p₂ =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u}))
          (H₀ ≫ internalHomEdgeEval₁ E₂ ≫ p₂) := by
  classical
  let T := SSet.horn.{u} 2 (0 : Fin 3)
  let S := SSet.boundary.{u} m
  have han : leftAnodyneExtensions (T.unionProd S).ι :=
    leftAnodyneExtensions_unionProd_ι (0 : Fin 2) m
  have : HasLiftingProperty (T.unionProd S).ι p₂ :=
    leftAnodyneExtensions_hasLiftingProperty han
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.σ (1 : Fin 2)
  have hconst0 : ∀ {U : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj U),
      (1 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv t).toOrderHom →
      (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv t).toOrderHom →
      σ₁.app U t =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
    intro U t h1 h2
    apply SSet.stdSimplex.ext; intro a
    have ha : (SSet.stdSimplex.objEquiv t).toOrderHom a = 0 := by
      generalize hval : (SSet.stdSimplex.objEquiv t).toOrderHom a = j
      fin_cases j
      · rfl
      · exact absurd ⟨a, hval⟩ h1
      · exact absurd ⟨a, hval⟩ h2
    change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv t).toOrderHom a) = (0 : Fin 2)
    rw [ha]; rfl
  let f₁ : (Δ[2] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ E₂ :=
    CartesianMonoidalCategory.snd (Δ[2] : SSet.{u}) (S : SSet.{u}) ≫ u
  let f₂ : (T : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E₂ :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
          (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, p.2)
        else
          (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2)
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro p
        dsimp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
        have hsub : Set.range (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom ⊆
            Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom := by
          rintro y ⟨a, rfl⟩
          exact ⟨α.unop.toOrderHom a, rfl⟩
        have hσ : σ₁.app V ((Δ[2] : SSet.{u}).map α p.1.1) =
            (Δ[1] : SSet.{u}).map α (σ₁.app U p.1.1) :=
          ConcreteCategory.congr_hom (σ₁.naturality α) p.1.1
        have hn1 := natTrans_nat_eq' (MonoidalClosed.uncurry H₁) α
          ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
        have hn0 := natTrans_nat_eq' (MonoidalClosed.uncurry H₀) α
          ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
        change (if (2 : Fin 3) ∉ Set.range
              (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom then
            (MonoidalClosed.uncurry H₁).app V
              (σ₁.app V ((Δ[2] : SSet.{u}).map α p.1.1), (Δ[m] : SSet.{u}).map α p.2)
          else
            (MonoidalClosed.uncurry H₀).app V
              (σ₁.app V ((Δ[2] : SSet.{u}).map α p.1.1), (Δ[m] : SSet.{u}).map α p.2)) =
          E₂.map α (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
            (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, p.2)
          else
            (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2))
        by_cases h2V : (2 : Fin 3) ∉
            Set.range (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom
        · by_cases h2U : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom
          · simp only [h2V, h2U, not_false_eq_true, ite_true]; rw [hσ]; exact hn1
          · simp only [h2V, h2U, not_false_eq_true, ite_true, ite_false]
            have h1U : (1 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom := by
              intro h1U
              have h2U_in : (2 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom :=
                not_not.mp h2U
              have ht := p.1.2
              rw [SSet.mem_horn_iff] at ht
              apply ht
              ext j; fin_cases j
              · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr rfl⟩
              · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl h1U⟩
              · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl h2U_in⟩
            have h1V : (1 : Fin 3) ∉
                Set.range (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map α p.1.1)).toOrderHom :=
              fun h ↦ h1U (hsub h)
            rw [hconst0 _ h1V h2V, uncurry_comp_eval₀', h0, ← uncurry_comp_eval₀',
              ← hconst0 _ h1V h2V, hσ]
            exact hn0
        · have h2U : ¬ ((2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom) :=
            fun h ↦ h2V (fun h' ↦ h (hsub h'))
          simp only [h2V, h2U, ite_false]; rw [hσ]; exact hn0 }
  have hcompat : (T.ι ▷ (S : SSet.{u})) ≫ f₁ = ((T : SSet.{u}) ◁ S.ι) ≫ f₂ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change u.app U p.2 =
      if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
        (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, S.ι.app U p.2)
      else
        (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, S.ι.app U p.2)
    have hb1 := natTrans_app_eq' (congrArg MonoidalClosed.uncurry hbd1) U
      ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (S : SSet.{u})).obj U)
    have hb0 := natTrans_app_eq' (congrArg MonoidalClosed.uncurry hbd0) U
      ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (S : SSet.{u})).obj U)
    simp only [MonoidalClosed.uncurry_natural_left, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry] at hb1 hb0
    by_cases h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom
    · simp only [h2, not_false_eq_true, ite_true]; exact hb1.symm
    · simp only [h2, ite_false]; exact hb0.symm
  let top : (T.unionProd S : SSet.{u}) ⟶ E₂ :=
    (SSet.Subcomplex.unionProd.isPushout T S).desc f₁ f₂ hcompat
  let base : (Δ[2] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ C :=
    (σ₁ ▷ (Δ[m] : SSet.{u})) ≫ MonoidalClosed.uncurry H₀ ≫ p₂
  have hsq : CommSq top (T.unionProd S).ι p₂ base := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout T S).hom_ext
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inl_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hb0 := natTrans_app_eq' (congrArg MonoidalClosed.uncurry hbd0) U
        ((σ₁.app U p.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (S : SSet.{u})).obj U)
      simp only [MonoidalClosed.uncurry_natural_left, constantInternalHomFamily,
        MonoidalClosed.uncurry_curry] at hb0
      exact congrArg (p₂.app U) hb0.symm
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inr_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      dsimp only [f₂, base, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
      change p₂.app U
          (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom then
            (MonoidalClosed.uncurry H₁).app U (σ₁.app U p.1.1, p.2)
          else
            (MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2)) =
        p₂.app U ((MonoidalClosed.uncurry H₀).app U (σ₁.app U p.1.1, p.2))
      by_cases h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv p.1.1).toOrderHom
      · simp only [h2, not_false_eq_true, ite_true]
        have hp := natTrans_app_eq' (congrArg MonoidalClosed.uncurry hproj) U
          ((σ₁.app U p.1.1, p.2) : ((Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
        simpa [MonoidalClosed.uncurry_natural_right] using hp
      · simp only [h2, ite_false]
  let Φ : (Δ[2] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E₂ := hsq.lift
  let δ₀ : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) := SSet.stdSimplex.δ (0 : Fin 3)
  let H : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂ :=
    MonoidalClosed.curry ((δ₀ ▷ (Δ[m] : SSet.{u})) ≫ Φ)
  have hΦ_f₂ : (T.ι ▷ (Δ[m] : SSet.{u})) ≫ Φ = f₂ := by
    have h := congrArg (SSet.Subcomplex.unionProd.ι₂ T S ≫ ·) hsq.fac_left
    rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι] at h
    exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inr_desc f₁ f₂ hcompat)
  have hΦ_f₁ : ((Δ[2] : SSet.{u}) ◁ S.ι) ≫ Φ = f₁ := by
    have h := congrArg (SSet.Subcomplex.unionProd.ι₁ T S ≫ ·) hsq.fac_left
    rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι] at h
    exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inl_desc f₁ f₂ hcompat)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₀', MonoidalClosed.uncurry_curry]
    let v₁ : (Δ[2] : SSet.{u}).obj U :=
      δ₀.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)
    have hv₁_not2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv v₁).toOrderHom := by
      rintro ⟨a, ha⟩
      change (1 : Fin 3) = 2 at ha
      exact absurd ha (by decide)
    let t₁ : (T : SSet.{u}).obj U := ⟨v₁, by
      rw [SSet.mem_horn_iff]; intro h
      have h2 : (2 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv v₁).toOrderHom ∪ {(0 : Fin 3)} :=
        h.symm ▸ Set.mem_univ (2 : Fin 3)
      rcases h2 with h2 | h20
      · exact hv₁_not2 h2
      · exact absurd h20 (by decide)⟩
    have hl := natTrans_app_eq' hΦ_f₂ U ((t₁, x) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
    change Φ.app U (v₁, x) = (H₁ ≫ internalHomEdgeEval₁ E₂).app U x
    refine hl.trans ?_
    change (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv v₁).toOrderHom then
        (MonoidalClosed.uncurry H₁).app U (σ₁.app U v₁, x)
      else
        (MonoidalClosed.uncurry H₀).app U (σ₁.app U v₁, x)) =
      (H₁ ≫ internalHomEdgeEval₁ E₂).app U x
    simp only [hv₁_not2, not_false_eq_true, ite_true]
    have hσv₁ : σ₁.app U v₁ =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro a; rfl
    rw [hσv₁, uncurry_comp_eval₁']
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₁', MonoidalClosed.uncurry_curry]
    let v₂ : (Δ[2] : SSet.{u}).obj U :=
      δ₀.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)
    have hv₂_in2 : (2 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv v₂).toOrderHom :=
      ⟨0, rfl⟩
    let t₂ : (T : SSet.{u}).obj U := ⟨v₂, by
      rw [SSet.mem_horn_iff]; intro h
      have h1 : (1 : Fin 3) ∈ Set.range (SSet.stdSimplex.objEquiv v₂).toOrderHom ∪ {(0 : Fin 3)} :=
        h.symm ▸ Set.mem_univ (1 : Fin 3)
      rcases h1 with ⟨a, ha⟩ | h10
      · change (2 : Fin 3) = 1 at ha; exact absurd ha (by decide)
      · exact absurd h10 (by decide)⟩
    have hl := natTrans_app_eq' hΦ_f₂ U ((t₂, x) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
    change Φ.app U (v₂, x) = (H₀ ≫ internalHomEdgeEval₁ E₂).app U x
    refine hl.trans ?_
    change (if (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.objEquiv v₂).toOrderHom then
        (MonoidalClosed.uncurry H₁).app U (σ₁.app U v₂, x)
      else
        (MonoidalClosed.uncurry H₀).app U (σ₁.app U v₂, x)) =
      (H₀ ≫ internalHomEdgeEval₁ E₂).app U x
    simp only [hv₂_in2, not_true_eq_false, ite_false]
    have hσv₂ : σ₁.app U v₂ =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro a; rfl
    rw [hσv₂, uncurry_comp_eval₁']
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hΦ_f₁]
    rfl
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      Category.assoc, hsq.fac_right, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hδσ : σ₁.app U (δ₀.app U p.1) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro a
      change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
          ((SSet.stdSimplex.objEquiv p.1).toOrderHom a)) = (1 : Fin 2)
      generalize (SSet.stdSimplex.objEquiv p.1).toOrderHom a = j
      fin_cases j <;> rfl
    change p₂.app U ((MonoidalClosed.uncurry H₀).app U (σ₁.app U (δ₀.app U p.1), p.2)) =
      p₂.app U ((H₀ ≫ internalHomEdgeEval₁ E₂).app U p.2)
    rw [hδσ, uncurry_comp_eval₁']

/-- Reverse a relative homotopy in a Kan complex using `Λ[2, 0]`. -/
private lemma reverse_homotopy_of_kan
    {K : SSet.{u}} [SSet.KanComplex K]
    {m : ℕ} (u : (SSet.boundary.{u} m : SSet.{u}) ⟶ K)
    (H : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj K)
    (hbd : (SSet.boundary.{u} m).ι ≫ H =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u) :
    ∃ Hrev : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj K,
      Hrev ≫ internalHomEdgeEval₀ K = H ≫ internalHomEdgeEval₁ K ∧
      Hrev ≫ internalHomEdgeEval₁ K = H ≫ internalHomEdgeEval₀ K ∧
      (SSet.boundary.{u} m).ι ≫ Hrev =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u := by
  let p : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K
  have : LeftFibration p := kanComplex_toDeltaZero_leftFibration K
  let H₀ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj K :=
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (H ≫ internalHomEdgeEval₀ K)
  have hH₀0 : H₀ ≫ internalHomEdgeEval₀ K = H ≫ internalHomEdgeEval₀ K := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    dsimp only [H₀]
    rw [← uncurry_comp_eval₀', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rfl
  have hH₀1 : H₀ ≫ internalHomEdgeEval₁ K = H ≫ internalHomEdgeEval₀ K := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    dsimp only [H₀]
    rw [← uncurry_comp_eval₁', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rfl
  have hbd0 : (SSet.boundary.{u} m).ι ≫ H₀ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) u := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [H₀]
    rw [MonoidalClosed.uncurry_natural_left, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change ((SSet.boundary.{u} m).ι ≫ H ≫ internalHomEdgeEval₀ K).app U x.2 = u.app U x.2
    rw [← Category.assoc, hbd]
    rw [← uncurry_comp_eval₀', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rfl
  have hproj : H ≫ (ihom (Δ[1] : SSet.{u})).map p = H₀ ≫ (ihom (Δ[1] : SSet.{u})).map p := by
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.ext; intro i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  obtain ⟨Hrev, hrev0, hrev1, hrevbd, _⟩ :=
    lift_homotopy_horn20_of_leftFibration (p₂ := p) u H H₀ hH₀0.symm hbd hbd0 hproj
  exact ⟨Hrev, hrev0, hrev1.trans hH₀1, hrevbd⟩

/-- Right properness for bicategorical equivalences pulled back along a left fibration between
Kan complexes. -/
theorem isBicategoricalEquivalence_pullback_left_of_leftFibration
    {P P' A A' B' C' : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex C']
    {fst : P ⟶ A} {snd : P ⟶ B'} {g : A ⟶ C'} {q : B' ⟶ C'}
    {fst' : P' ⟶ A'} {snd' : P' ⟶ B'} {g' : A' ⟶ C'}
    (hpb : IsPullback fst snd g q) (hpb' : IsPullback fst' snd' g' q)
    [LeftFibration q]
    (fA : A ⟶ A') (hfAg : fA ≫ g' = g)
    (hfA : IsBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩)) :
    haveI : LeftFibration fst := leftFibration_of_isPullback hpb
    haveI : LeftFibration fst' := leftFibration_of_isPullback hpb'
    haveI : SSet.KanComplex P := kanComplex_of_leftFibration fst
    haveI : SSet.KanComplex P' := kanComplex_of_leftFibration fst'
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) snd (by rw [Category.assoc, hfAg, hpb.w])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) := by
  have : LeftFibration fst := leftFibration_of_isPullback hpb
  have : LeftFibration fst' := leftFibration_of_isPullback hpb'
  have : SSet.KanComplex P := kanComplex_of_leftFibration fst
  have : SSet.KanComplex P' := kanComplex_of_leftFibration fst'
  let fP : P ⟶ P' := hpb'.lift (fst ≫ fA) snd (by rw [Category.assoc, hfAg, hpb.w])
  have hfP_fst : fP ≫ fst' = fst ≫ fA := hpb'.lift_fst _ _ _
  have hfP_snd : fP ≫ snd' = snd := hpb'.lift_snd _ _ _
  let FP : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩ := ObjectProperty.homMk fP
  apply CoherentNerveMappingComparison.isBicategoricalEquivalence_of_relativeHomotopyLift_of_kan FP
  intro m u v hcompat
  have hcompat' : u ≫ fP = (SSet.boundary.{u} m).ι ≫ v := hcompat
  have hcompatA : (u ≫ fst) ≫ fA = (SSet.boundary.{u} m).ι ≫ (v ≫ fst') := by
    rw [Category.assoc, ← hfP_fst, ← Category.assoc, hcompat', Category.assoc]
  have hcompatB : (SSet.boundary.{u} m).ι ≫ (v ≫ snd') = u ≫ snd := by
    rw [← Category.assoc, ← hcompat', Category.assoc, hfP_snd]
  obtain ⟨lA, HA, hlA, hHA0, hHA1, hHAbd⟩ :=
    relativeHomotopyLift_of_isBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩)
      hfA m (u ≫ fst) (v ≫ fst') hcompatA
  change HA ≫ internalHomEdgeEval₀ A' = lA ≫ fA at hHA0
  change (SSet.boundary.{u} m).ι ≫ HA =
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ fst) ≫ fA) at hHAbd
  obtain ⟨HArev, hHArev0, hHArev1, hHArevbd⟩ :=
    reverse_homotopy_of_kan ((u ≫ fst) ≫ fA) HA hHAbd
  rw [hHA1] at hHArev0
  rw [hHA0] at hHArev1
  let HCrev : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C' :=
    HArev ≫ (ihom (Δ[1] : SSet.{u})).map g'
  have hHCrev0 : HCrev ≫ internalHomEdgeEval₀ C' = (v ≫ snd') ≫ q := by
    dsimp only [HCrev]
    rw [Category.assoc, ihom_map_comp_eval₀'', ← Category.assoc, hHArev0, Category.assoc, hpb'.w,
      Category.assoc]
  have hHCrevbd : (SSet.boundary.{u} m).ι ≫ HCrev =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd) ≫ q) := by
    dsimp only [HCrev]
    rw [← Category.assoc, hHArevbd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    simp only [Category.assoc, hfAg, hpb.w]
  obtain ⟨HBrev, hHBrevq, hHBrev0, hHBrevbd⟩ :=
    lift_homotopy_from_zero_of_leftFibration (p := q) (u ≫ snd) (v ≫ snd') HCrev
      hcompatB hHCrev0 hHCrevbd
  let lB : (Δ[m] : SSet.{u}) ⟶ B' := HBrev ≫ internalHomEdgeEval₁ B'
  have hlB_q : lA ≫ g = lB ≫ q := by
    dsimp only [lB]
    rw [Category.assoc, ← ihom_map_comp_eval₁'', ← Category.assoc, hHBrevq]
    dsimp only [HCrev]
    rw [Category.assoc, ihom_map_comp_eval₁'', ← Category.assoc, hHArev1, Category.assoc, hfAg]
  let lP : (Δ[m] : SSet.{u}) ⟶ P := hpb.lift lA lB hlB_q
  let HPrev : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj P' :=
    MonoidalClosed.curry (hpb'.lift (MonoidalClosed.uncurry HArev) (MonoidalClosed.uncurry HBrev)
      (by rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
        hHBrevq]))
  have hHPrev_bd : (SSet.boundary.{u} m).ι ≫ HPrev =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (u ≫ fP) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    apply hpb'.hom_ext
    · rw [Category.assoc, hpb'.lift_fst, ← MonoidalClosed.uncurry_natural_left, hHArevbd,
        constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fst) ≫ fA =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ fst'
      simp only [Category.assoc, hfP_fst]
    · rw [Category.assoc, hpb'.lift_snd, ← MonoidalClosed.uncurry_natural_left, hHBrevbd,
        constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ u ≫ snd =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ snd'
      simp only [Category.assoc, hfP_snd]
  have hHPrev0 : HPrev ≫ internalHomEdgeEval₀ P' = v := by
    apply hpb'.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₀'', ← Category.assoc]
      have h1 : HPrev ≫ (ihom (Δ[1] : SSet.{u})).map fst' = HArev := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_fst]
      rw [h1, hHArev0]
    · rw [Category.assoc, ← ihom_map_comp_eval₀'', ← Category.assoc]
      have h2 : HPrev ≫ (ihom (Δ[1] : SSet.{u})).map snd' = HBrev := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_snd]
      rw [h2, hHBrev0]
  have hHPrev1 : HPrev ≫ internalHomEdgeEval₁ P' = lP ≫ fP := by
    apply hpb'.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₁'', ← Category.assoc]
      have h1 : HPrev ≫ (ihom (Δ[1] : SSet.{u})).map fst' = HArev := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_fst]
      rw [h1, hHArev1]
      change lA ≫ fA = lP ≫ fP ≫ fst'
      rw [hfP_fst, ← Category.assoc, hpb.lift_fst]
    · rw [Category.assoc, ← ihom_map_comp_eval₁'', ← Category.assoc]
      have h2 : HPrev ≫ (ihom (Δ[1] : SSet.{u})).map snd' = HBrev := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb'.lift_snd]
      rw [h2]
      change HBrev ≫ internalHomEdgeEval₁ B' = lP ≫ fP ≫ snd'
      rw [hfP_snd, hpb.lift_snd]
  obtain ⟨HP, hHP0, hHP1, hHPbd⟩ := reverse_homotopy_of_kan (u ≫ fP) HPrev hHPrev_bd
  refine ⟨lP, HP, ?_, hHP0.trans hHPrev1, hHP1.trans hHPrev0, hHPbd⟩
  apply hpb.hom_ext
  · rw [Category.assoc, hpb.lift_fst, hlA]
  · rw [Category.assoc, hpb.lift_snd]
    dsimp only [lB]
    rw [← Category.assoc, hHBrevbd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rw [← uncurry_comp_eval₁', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rfl

/-- Pulling back a bicategorical equivalence `h : E₁ ⟶ E₂` over `C` between left fibrations
of Kan complexes along any morphism `g : A ⟶ C` yields a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_pullback_right_of_leftFibration
    {P₁ P₂ A E₁ E₂ C : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex E₁] [SSet.KanComplex E₂] [SSet.KanComplex C]
    {fst₁ : P₁ ⟶ A} {snd₁ : P₁ ⟶ E₁} {g : A ⟶ C} {p₁ : E₁ ⟶ C}
    {fst₂ : P₂ ⟶ A} {snd₂ : P₂ ⟶ E₂} {p₂ : E₂ ⟶ C}
    (hpb₁ : IsPullback fst₁ snd₁ g p₁) (hpb₂ : IsPullback fst₂ snd₂ g p₂)
    [LeftFibration p₁] [LeftFibration p₂]
    (h : E₁ ⟶ E₂) (hhp : h ≫ p₂ = p₁)
    (hh : IsBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    haveI : LeftFibration fst₁ := leftFibration_of_isPullback hpb₁
    haveI : LeftFibration fst₂ := leftFibration_of_isPullback hpb₂
    haveI : SSet.KanComplex P₁ := kanComplex_of_leftFibration fst₁
    haveI : SSet.KanComplex P₂ := kanComplex_of_leftFibration fst₂
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb₂.lift fst₁ (snd₁ ≫ h) (by rw [Category.assoc, hhp, hpb₁.w])) :
        (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₂, inferInstance⟩) := by
  have : LeftFibration fst₁ := leftFibration_of_isPullback hpb₁
  have : LeftFibration fst₂ := leftFibration_of_isPullback hpb₂
  have : SSet.KanComplex P₁ := kanComplex_of_leftFibration fst₁
  have : SSet.KanComplex P₂ := kanComplex_of_leftFibration fst₂
  let fP : P₁ ⟶ P₂ := hpb₂.lift fst₁ (snd₁ ≫ h) (by rw [Category.assoc, hhp, hpb₁.w])
  have hfP_fst : fP ≫ fst₂ = fst₁ := hpb₂.lift_fst _ _ _
  have hfP_snd : fP ≫ snd₂ = snd₁ ≫ h := hpb₂.lift_snd _ _ _
  let FP : (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₂, inferInstance⟩ := ObjectProperty.homMk fP
  apply CoherentNerveMappingComparison.isBicategoricalEquivalence_of_relativeHomotopyLift_of_kan FP
  intro m u v hcompat
  have hcompat' : u ≫ fP = (SSet.boundary.{u} m).ι ≫ v := hcompat
  have hcompatE : (u ≫ snd₁) ≫ h = (SSet.boundary.{u} m).ι ≫ (v ≫ snd₂) := by
    rw [Category.assoc, ← hfP_snd, ← Category.assoc, hcompat', Category.assoc]
  have hcompatA : (SSet.boundary.{u} m).ι ≫ (v ≫ fst₂) = u ≫ fst₁ := by
    rw [← Category.assoc, ← hcompat', Category.assoc, hfP_fst]
  obtain ⟨l₀, H₀, hl₀, hH₀0, hH₀1, hH₀bd⟩ :=
    relativeHomotopyLift_of_isBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)
      hh m (u ≫ snd₁) (v ≫ snd₂) hcompatE
  change H₀ ≫ internalHomEdgeEval₀ E₂ = l₀ ≫ h at hH₀0
  change (SSet.boundary.{u} m).ι ≫ H₀ =
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd₁) ≫ h) at hH₀bd
  let K₀ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    H₀ ≫ (ihom (Δ[1] : SSet.{u})).map p₂
  have hK₀0 : K₀ ≫ internalHomEdgeEval₀ C = l₀ ≫ p₁ := by
    dsimp only [K₀]
    rw [Category.assoc, ihom_map_comp_eval₀'', ← Category.assoc, hH₀0, Category.assoc, hhp]
  have hK₀bd : (SSet.boundary.{u} m).ι ≫ K₀ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd₁) ≫ p₁) := by
    dsimp only [K₀]
    rw [← Category.assoc, hH₀bd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc,
      hhp]
  obtain ⟨L, hLp₁, hL0, hLbd⟩ :=
    lift_homotopy_from_zero_of_leftFibration (p := p₁) (u ≫ snd₁) l₀ K₀ hl₀ hK₀0 hK₀bd
  let lE : (Δ[m] : SSet.{u}) ⟶ E₁ := L ≫ internalHomEdgeEval₁ E₁
  have hlE_p₁ : (v ≫ fst₂) ≫ g = lE ≫ p₁ := by
    calc (v ≫ fst₂) ≫ g = (v ≫ snd₂) ≫ p₂ := by simp only [Category.assoc, hpb₂.w]
      _ = (H₀ ≫ internalHomEdgeEval₁ E₂) ≫ p₂ := by rw [hH₀1]
      _ = K₀ ≫ internalHomEdgeEval₁ C := by
        simp only [K₀, Category.assoc, ihom_map_comp_eval₁'']
      _ = (L ≫ (ihom (Δ[1] : SSet.{u})).map p₁) ≫ internalHomEdgeEval₁ C := by rw [hLp₁]
      _ = lE ≫ p₁ := by dsimp only [lE]; rw [Category.assoc, ihom_map_comp_eval₁'', Category.assoc]
  let H₁ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E₂ :=
    L ≫ (ihom (Δ[1] : SSet.{u})).map h
  have hH₁0 : H₁ ≫ internalHomEdgeEval₀ E₂ = H₀ ≫ internalHomEdgeEval₀ E₂ := by
    dsimp only [H₁]
    rw [Category.assoc, ihom_map_comp_eval₀'', ← Category.assoc, hL0, hH₀0]
  have hH₁bd : (SSet.boundary.{u} m).ι ≫ H₁ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) ((u ≫ snd₁) ≫ h) := by
    dsimp only [H₁]
    rw [← Category.assoc, hLbd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc]
  have hH₁proj : H₁ ≫ (ihom (Δ[1] : SSet.{u})).map p₂ =
      H₀ ≫ (ihom (Δ[1] : SSet.{u})).map p₂ := by
    dsimp only [H₁]
    rw [Category.assoc, ← Functor.map_comp, hhp, hLp₁]
  obtain ⟨HE, hHE0, hHE1, hHEbd, hHEproj⟩ :=
    lift_homotopy_horn20_of_leftFibration (p₂ := p₂) ((u ≫ snd₁) ≫ h) H₁ H₀ hH₁0 hH₁bd hH₀bd
      hH₁proj
  let lP : (Δ[m] : SSet.{u}) ⟶ P₁ := hpb₁.lift (v ≫ fst₂) lE hlE_p₁
  let HA : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A :=
    constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (v ≫ fst₂)
  have hHP_w : MonoidalClosed.uncurry HA ≫ g = MonoidalClosed.uncurry HE ≫ p₂ := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hHEproj]
    dsimp only [HA]
    rw [MonoidalClosed.uncurry_natural_right, constantInternalHomFamily, constantInternalHomFamily,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rw [Category.assoc, Category.assoc, hpb₂.w, ← Category.assoc v snd₂ p₂, ← hH₀1, Category.assoc]
  let HP : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj P₂ :=
    MonoidalClosed.curry (hpb₂.lift (MonoidalClosed.uncurry HA) (MonoidalClosed.uncurry HE) hHP_w)
  refine ⟨lP, HP, ?_, ?_, ?_, ?_⟩
  · apply hpb₁.hom_ext
    · rw [Category.assoc, hpb₁.lift_fst, hcompatA]
    · rw [Category.assoc, hpb₁.lift_snd]
      dsimp only [lE]
      rw [← Category.assoc, hLbd]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      rw [← uncurry_comp_eval₁', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      rfl
  · apply hpb₂.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₀'', ← Category.assoc]
      have h1 : HP ≫ (ihom (Δ[1] : SSet.{u})).map fst₂ = HA := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_fst]
      rw [h1]
      change HA ≫ internalHomEdgeEval₀ A = lP ≫ fP ≫ fst₂
      rw [hfP_fst, hpb₁.lift_fst]
      dsimp only [HA]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      rw [← uncurry_comp_eval₀', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      rfl
    · rw [Category.assoc, ← ihom_map_comp_eval₀'', ← Category.assoc]
      have h2 : HP ≫ (ihom (Δ[1] : SSet.{u})).map snd₂ = HE := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_snd]
      rw [h2, hHE0]
      change H₁ ≫ internalHomEdgeEval₁ E₂ = lP ≫ fP ≫ snd₂
      rw [hfP_snd, ← Category.assoc, hpb₁.lift_snd]
      dsimp only [H₁, lE]; rw [Category.assoc, ihom_map_comp_eval₁'', Category.assoc]
  · apply hpb₂.hom_ext
    · rw [Category.assoc, ← ihom_map_comp_eval₁'', ← Category.assoc]
      have h1 : HP ≫ (ihom (Δ[1] : SSet.{u})).map fst₂ = HA := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_fst]
      rw [h1]
      dsimp only [HA]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      rw [← uncurry_comp_eval₁', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      rfl
    · rw [Category.assoc, ← ihom_map_comp_eval₁'', ← Category.assoc]
      have h2 : HP ≫ (ihom (Δ[1] : SSet.{u})).map snd₂ = HE := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hpb₂.lift_snd]
      rw [h2, hHE1, hH₀1]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    apply hpb₂.hom_ext
    · rw [Category.assoc, hpb₂.lift_fst]
      change ((Δ[1] : SSet.{u}) ◁ (SSet.boundary.{u} m).ι) ≫ MonoidalClosed.uncurry HA =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ fst₂
      dsimp only [HA]
      rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry, Category.assoc, hfP_fst,
        ← hcompatA]
      rfl
    · rw [Category.assoc, hpb₂.lift_snd, ← MonoidalClosed.uncurry_natural_left, hHEbd,
        constantInternalHomFamily, MonoidalClosed.uncurry_curry]
      change CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ snd₁) ≫ h =
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫ (u ≫ fP) ≫ snd₂
      simp only [Category.assoc, hfP_snd]

/-- General cogluing lemma for pullbacks of left fibrations between Kan complexes. -/
theorem isBicategoricalEquivalence_pullback_of_leftFibrations
    {P P' A B C A' B' C' : SSet.{u}}
    [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex C']
    {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    {fst' : P' ⟶ A'} {snd' : P' ⟶ B'} {g' : A' ⟶ C'} {q : B' ⟶ C'}
    (hpb : IsPullback fst snd g p) (hpb' : IsPullback fst' snd' g' q)
    [LeftFibration p] [LeftFibration q]
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (hfg : g ≫ fC = fA ≫ g') (hfp : p ≫ fC = fB ≫ q)
    (hfA : IsBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩))
    (hfB : IsBicategoricalEquivalence
      (ObjectProperty.homMk fB : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩))
    (hfC : IsBicategoricalEquivalence
      (ObjectProperty.homMk fC : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨C', inferInstance⟩)) :
    haveI : LeftFibration fst := leftFibration_of_isPullback hpb
    haveI : LeftFibration fst' := leftFibration_of_isPullback hpb'
    haveI : SSet.KanComplex P := kanComplex_of_leftFibration fst
    haveI : SSet.KanComplex P' := kanComplex_of_leftFibration fst'
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) (snd ≫ fB)
          (by rw [Category.assoc, ← hfg, ← Category.assoc, hpb.w, Category.assoc, hfp,
            ← Category.assoc])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) := by
  have : LeftFibration fst := leftFibration_of_isPullback hpb
  have : LeftFibration fst' := leftFibration_of_isPullback hpb'
  have : SSet.KanComplex P := kanComplex_of_leftFibration fst
  have : SSet.KanComplex P' := kanComplex_of_leftFibration fst'
  let E : SSet.{u} := pullback fC q
  let hpbE : IsPullback (pullback.fst fC q) (pullback.snd fC q) fC q :=
    IsPullback.of_hasPullback fC q
  have : LeftFibration (pullback.fst fC q) := leftFibration_of_isPullback hpbE
  have : SSet.KanComplex E := kanComplex_of_leftFibration (pullback.fst fC q)
  have hpbB' : IsPullback q (𝟙 B') (𝟙 C') q := IsPullback.of_id_snd
  have hE_to_B' : IsBicategoricalEquivalence
      (ObjectProperty.homMk (pullback.snd fC q) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩) := by
    have h1 := isBicategoricalEquivalence_pullback_left_of_leftFibration
      hpbE hpbB' fC (Category.comp_id fC) hfC
    have heq : hpbB'.lift (pullback.fst fC q ≫ fC) (pullback.snd fC q)
        (by rw [Category.comp_id, hpbE.w]) = pullback.snd fC q := by
      apply hpbB'.hom_ext
      · rw [hpbB'.lift_fst, hpbE.w]
      · rw [hpbB'.lift_snd, Category.comp_id]
    simpa [heq] using h1
  let h : B ⟶ E := hpbE.lift p fB hfp
  have hhp : h ≫ pullback.fst fC q = p := hpbE.lift_fst p fB hfp
  have hh_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
    apply IsBicategoricalEquivalence.of_comp_right hE_to_B'
    have hcomp :
        (ObjectProperty.homMk h : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) ≫
          (ObjectProperty.homMk (pullback.snd fC q) :
            (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩) =
        ObjectProperty.homMk fB := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hpbE.lift_snd p fB hfp
    rw [hcomp]
    exact hfB
  let P₁ : SSet.{u} := pullback g (pullback.fst fC q)
  let hpb₁ : IsPullback (pullback.fst g (pullback.fst fC q))
      (pullback.snd g (pullback.fst fC q)) g (pullback.fst fC q) :=
    IsPullback.of_hasPullback g (pullback.fst fC q)
  have : LeftFibration (pullback.fst g (pullback.fst fC q)) := leftFibration_of_isPullback hpb₁
  have : SSet.KanComplex P₁ := kanComplex_of_leftFibration (pullback.fst g (pullback.fst fC q))
  let hpb₁_outer : IsPullback (pullback.fst g (pullback.fst fC q))
      (pullback.snd g (pullback.fst fC q) ≫ pullback.snd fC q) (g ≫ fC) q :=
    hpb₁.paste_vert hpbE
  have hf₁ := isBicategoricalEquivalence_pullback_right_of_leftFibration
    hpb hpb₁ h hhp hh_eq
  have hf₂ := isBicategoricalEquivalence_pullback_left_of_leftFibration
    hpb₁_outer hpb' fA hfg.symm hfA
  have hcomp :
      (ObjectProperty.homMk (hpb₁.lift fst (snd ≫ h) (by rw [Category.assoc, hhp, hpb.w])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₁, inferInstance⟩) ≫
      (ObjectProperty.homMk (hpb'.lift (pullback.fst g (pullback.fst fC q) ≫ fA)
        (pullback.snd g (pullback.fst fC q) ≫ pullback.snd fC q)
        (by rw [Category.assoc, ← hfg, hpb₁_outer.w])) :
        (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) =
      ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) (snd ≫ fB)
          (by rw [Category.assoc, ← hfg, ← Category.assoc, hpb.w, Category.assoc, hfp,
            ← Category.assoc])) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    let g₁ : P ⟶ P₁ := hpb₁.lift fst (snd ≫ h) (by rw [Category.assoc, hhp, hpb.w])
    let g₂ : P₁ ⟶ P' := hpb'.lift (pullback.fst g (pullback.fst fC q) ≫ fA)
      (pullback.snd g (pullback.fst fC q) ≫ pullback.snd fC q)
      (by rw [Category.assoc, ← hfg, hpb₁_outer.w])
    change g₁ ≫ g₂ = hpb'.lift (fst ≫ fA) (snd ≫ fB) _
    apply hpb'.hom_ext
    · rw [Category.assoc, hpb'.lift_fst, ← Category.assoc, hpb₁.lift_fst, hpb'.lift_fst]
    · rw [Category.assoc, hpb'.lift_snd, ← Category.assoc, hpb₁.lift_snd, Category.assoc,
        hpbE.lift_snd, hpb'.lift_snd]
  rw [← hcomp]
  exact IsBicategoricalEquivalence.comp hf₁ hf₂

end LeftFibrationPullbackCogluing

/-! ## Section 2: Quasicategory isofibrations and pullback cogluing -/

section QCatPullbackCogluing

/-- A trivial fibration (`monomorphisms.rlp`) induces a trivial fibration on `endpointFiber`. -/
theorem endpointFiberMap_mem_monomorphisms_rlp
    {E B : SSet.{u}} (p : E ⟶ B) (hp : (monomorphisms SSet.{u}).rlp p)
    (x y : E _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (endpointFiberMap p x y) := by
  classical
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  constructor
  intro u v sq
  let T := SSet.boundary.{u} 1
  let S := SSet.boundary.{u} m
  have hmono : Mono (T.unionProd S).ι := inferInstance
  have : HasLiftingProperty (T.unionProd S).ι p := hp _ (monomorphisms.infer_property _)
  let uE : (Δ[1] : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ E :=
    MonoidalClosed.uncurry (u ≫ pullback.snd (endpointPoint E x y) (endpointEvaluation E))
  let vB : (Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ B :=
    MonoidalClosed.uncurry (v ≫ pullback.snd
      (endpointPoint B (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) (endpointEvaluation B))
  have hT_const : ∀ {U : SimplexCategoryᵒᵖ} (t : (T : SSet.{u}).obj U),
      (t.1 = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) ∨
      (t.1 = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1) := by
    intro U t
    have ht := t.2
    rw [SSet.mem_boundary_iff_notMem_range] at ht
    rcases ht with ⟨j, hj⟩
    fin_cases j
    · right
      apply SSet.stdSimplex.ext; intro a
      generalize hval : (SSet.stdSimplex.objEquiv t.1).toOrderHom a = k
      fin_cases k
      · exact absurd ⟨a, hval⟩ hj
      · rfl
    · left
      apply SSet.stdSimplex.ext; intro a
      generalize hval : (SSet.stdSimplex.objEquiv t.1).toOrderHom a = k
      fin_cases k
      · rfl
      · exact absurd ⟨a, hval⟩ hj
  let f₂ : (T : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun z ↦
        if (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom then
          E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
        else
          E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro z
        dsimp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
        rcases hT_const z.1 with h0 | h1
        · have h0U : (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom := by
            refine ⟨0, ?_⟩
            rw [h0]; rfl
          have h0V : (0 : Fin 2) ∈ Set.range
              (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map α z.1.1)).toOrderHom := by
            refine ⟨0, ?_⟩
            rw [h0]; rfl
          change (if (0 : Fin 2) ∈ Set.range
              (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map α z.1.1)).toOrderHom then
              E.map (SimplexCategory.const V.unop ⦋0⦌ 0).op x
            else
              E.map (SimplexCategory.const V.unop ⦋0⦌ 0).op y) =
            E.map α (if (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom then
              E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
            else
              E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y)
          simp only [h0U, h0V, ite_true]
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          congr 1
        · have h0U : (0 : Fin 2) ∉ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom := by
            rintro ⟨a, ha⟩
            rw [h1] at ha
            change (1 : Fin 2) = 0 at ha; exact absurd ha (by decide)
          have h0V : (0 : Fin 2) ∉ Set.range
              (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map α z.1.1)).toOrderHom := by
            rintro ⟨a, ha⟩
            rw [h1] at ha
            change (1 : Fin 2) = 0 at ha; exact absurd ha (by decide)
          change (if (0 : Fin 2) ∈ Set.range
              (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map α z.1.1)).toOrderHom then
              E.map (SimplexCategory.const V.unop ⦋0⦌ 0).op x
            else
              E.map (SimplexCategory.const V.unop ⦋0⦌ 0).op y) =
            E.map α (if (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom then
              E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
            else
              E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y)
          simp only [h0U, h0V, ite_false]
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          congr 1 }
  have heval_u0 : ∀ (U : SimplexCategoryᵒᵖ) (s : (S : SSet.{u}).obj U),
      uE.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
        s) = E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x := by
    intro U s
    dsimp only [uE]
    rw [uncurry_comp_eval₀']
    have hcond := congrArg (fun k ↦ u ≫ k ≫ CartesianMonoidalCategory.fst _ _)
      (pullback.condition (f := endpointPoint E x y) (g := endpointEvaluation E))
    simp only [Category.assoc, endpointPoint, endpointEvaluation,
      CartesianMonoidalCategory.lift_fst] at hcond
    rw [← Category.assoc, ← Category.assoc] at hcond
    have hu := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
    unfold MonoidalClosed.curry' at hu
    rw [MonoidalClosed.uncurry_curry] at hu
    have hpt := natTrans_app_eq' hu U (SSet.stdSimplex.const 0 0 U, s)
    have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [← uncurry_comp_eval₀', ← h1]
    refine hpt.symm.trans ?_
    rfl
  have heval_u1 : ∀ (U : SimplexCategoryᵒᵖ) (s : (S : SSet.{u}).obj U),
      uE.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        s) = E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y := by
    intro U s
    dsimp only [uE]
    rw [uncurry_comp_eval₁']
    have hcond := congrArg (fun k ↦ u ≫ k ≫ CartesianMonoidalCategory.snd _ _)
      (pullback.condition (f := endpointPoint E x y) (g := endpointEvaluation E))
    simp only [Category.assoc, endpointPoint, endpointEvaluation,
      CartesianMonoidalCategory.lift_snd] at hcond
    rw [← Category.assoc, ← Category.assoc] at hcond
    have hu := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
    unfold MonoidalClosed.curry' at hu
    rw [MonoidalClosed.uncurry_curry] at hu
    have hpt := natTrans_app_eq' hu U (SSet.stdSimplex.const 0 0 U, s)
    have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [← uncurry_comp_eval₁', ← h1]
    refine hpt.symm.trans ?_
    rfl
  have heval_v0 : ∀ (U : SimplexCategoryᵒᵖ) (d : (Δ[m] : SSet.{u}).obj U),
      vB.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
        d) = B.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (p.app (op ⦋0⦌) x) := by
    intro U d
    dsimp only [vB]
    rw [uncurry_comp_eval₀']
    have hcond := congrArg (fun k ↦ v ≫ k ≫ CartesianMonoidalCategory.fst _ _)
      (pullback.condition (f := endpointPoint B (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y))
        (g := endpointEvaluation B))
    simp only [Category.assoc, endpointPoint, endpointEvaluation,
      CartesianMonoidalCategory.lift_fst] at hcond
    rw [← Category.assoc, ← Category.assoc] at hcond
    have hu := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
    unfold MonoidalClosed.curry' at hu
    rw [MonoidalClosed.uncurry_curry] at hu
    have hpt := natTrans_app_eq' hu U (SSet.stdSimplex.const 0 0 U, d)
    have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [← uncurry_comp_eval₀', ← h1]
    refine hpt.symm.trans ?_
    rfl
  have heval_v1 : ∀ (U : SimplexCategoryᵒᵖ) (d : (Δ[m] : SSet.{u}).obj U),
      vB.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        d) = B.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (p.app (op ⦋0⦌) y) := by
    intro U d
    dsimp only [vB]
    rw [uncurry_comp_eval₁']
    have hcond := congrArg (fun k ↦ v ≫ k ≫ CartesianMonoidalCategory.snd _ _)
      (pullback.condition (f := endpointPoint B (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y))
        (g := endpointEvaluation B))
    simp only [Category.assoc, endpointPoint, endpointEvaluation,
      CartesianMonoidalCategory.lift_snd] at hcond
    rw [← Category.assoc, ← Category.assoc] at hcond
    have hu := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
    unfold MonoidalClosed.curry' at hu
    rw [MonoidalClosed.uncurry_curry] at hu
    have hpt := natTrans_app_eq' hu U (SSet.stdSimplex.const 0 0 U, d)
    have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [← uncurry_comp_eval₁', ← h1]
    refine hpt.symm.trans ?_
    rfl
  have hcompat : (T.ι ▷ (S : SSet.{u})) ≫ uE = ((T : SSet.{u}) ◁ S.ι) ≫ f₂ := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change uE.app U (z.1.1, z.2) =
      if (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom then
        E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
      else
        E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y
    rcases hT_const z.1 with h0 | h1
    · have h0in : (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom := by
        refine ⟨0, ?_⟩; rw [h0]; rfl
      simp only [h0in, ite_true]
      rw [h0]
      exact heval_u0 U z.2
    · have h0out : (0 : Fin 2) ∉ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom := by
        rintro ⟨a, ha⟩; rw [h1] at ha; change (1 : Fin 2) = 0 at ha; exact absurd ha (by decide)
      simp only [h0out, ite_false]
      rw [h1]
      exact heval_u1 U z.2
  let top : (T.unionProd S : SSet.{u}) ⟶ E :=
    (SSet.Subcomplex.unionProd.isPushout T S).desc uE f₂ hcompat
  have hsq : CommSq top (T.unionProd S).ι p vB := by
    constructor
    apply (SSet.Subcomplex.unionProd.isPushout T S).hom_ext
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inl_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
      dsimp only [uE, vB]
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left]
      congr 1
      have hsq' := congrArg (· ≫ pullback.snd _ _) sq.w
      simpa only [Category.assoc, endpointFiberMap, pullback.lift_snd] using hsq'
    · rw [← Category.assoc, (SSet.Subcomplex.unionProd.isPushout T S).inr_desc,
        ← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change p.app U
          (if (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom then
            E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
          else
            E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y) =
        vB.app U (z.1.1, z.2)
      rcases hT_const z.1 with h0 | h1
      · have h0in : (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom := by
          refine ⟨0, ?_⟩; rw [h0]; rfl
        simp only [h0in, ite_true]
        rw [h0]
        rw [heval_v0 U z.2]
        exact natTrans_nat_eq' p (SimplexCategory.const U.unop ⦋0⦌ 0).op x
      · have h0out : (0 : Fin 2) ∉ Set.range (SSet.stdSimplex.objEquiv z.1.1).toOrderHom := by
          rintro ⟨a, ha⟩; rw [h1] at ha; change (1 : Fin 2) = 0 at ha; exact absurd ha (by decide)
        simp only [h0out, ite_false]
        rw [h1]
        rw [heval_v1 U z.2]
        exact natTrans_nat_eq' p (SimplexCategory.const U.unop ⦋0⦌ 0).op y
  let L : (Δ[1] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ E := hsq.lift
  have hL_uE : ((Δ[1] : SSet.{u}) ◁ S.ι) ≫ L = uE := by
    have h := congrArg (SSet.Subcomplex.unionProd.ι₁ T S ≫ ·) hsq.fac_left
    rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι] at h
    exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inl_desc uE f₂ hcompat)
  have hL_f₂ : (T.ι ▷ (Δ[m] : SSet.{u})) ≫ L = f₂ := by
    have h := congrArg (SSet.Subcomplex.unionProd.ι₂ T S ≫ ·) hsq.fac_left
    rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι] at h
    exact h.trans ((SSet.Subcomplex.unionProd.isPushout T S).inr_desc uE f₂ hcompat)
  let lHom : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E := MonoidalClosed.curry L
  have hlHom_ev : lHom ≫ endpointEvaluation E =
      (v ≫ pullback.fst _ _) ≫ endpointPoint E x y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [endpointEvaluation, endpointPoint, Category.assoc,
        CartesianMonoidalCategory.lift_fst]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
      unfold MonoidalClosed.curry'
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      let t₀ : (T : SSet.{u}).obj U :=
        ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, by
          rw [SSet.mem_boundary_iff_notMem_range]
          refine ⟨(1 : Fin 2), ?_⟩
          rintro ⟨a, ha⟩
          change (0 : Fin 2) = 1 at ha; exact absurd ha (by decide)⟩
      have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U z.1 = t₀.1 := by
        have hz : z.1 = SSet.stdSimplex.const 0 0 U := by
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [hz]; apply SSet.stdSimplex.ext; intro i; rfl
      have hl := natTrans_app_eq' hL_f₂ U ((t₀, z.2) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
      have h0in : (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv t₀.1).toOrderHom := ⟨0, rfl⟩
      change L.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1, z.2) =
        E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
      rw [h1]
      refine hl.trans ?_
      change (if (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv t₀.1).toOrderHom then
          E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
        else
          E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y) = _
      simp only [h0in, ite_true]
    · simp only [endpointEvaluation, endpointPoint, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
      unfold MonoidalClosed.curry'
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      let t₁ : (T : SSet.{u}).obj U :=
        ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, by
          rw [SSet.mem_boundary_iff_notMem_range]
          refine ⟨(0 : Fin 2), ?_⟩
          rintro ⟨a, ha⟩
          change (1 : Fin 2) = 0 at ha; exact absurd ha (by decide)⟩
      have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U z.1 = t₁.1 := by
        have hz : z.1 = SSet.stdSimplex.const 0 0 U := by
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [hz]; apply SSet.stdSimplex.ext; intro i; rfl
      have hl := natTrans_app_eq' hL_f₂ U ((t₁, z.2) : ((T : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U)
      have h0out : (0 : Fin 2) ∉ Set.range (SSet.stdSimplex.objEquiv t₁.1).toOrderHom := by
        rintro ⟨a, ha⟩; change (1 : Fin 2) = 0 at ha; exact absurd ha (by decide)
      change L.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1, z.2) =
        E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y
      rw [h1]
      refine hl.trans ?_
      change (if (0 : Fin 2) ∈ Set.range (SSet.stdSimplex.objEquiv t₁.1).toOrderHom then
          E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
        else
          E.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y) = _
      simp only [h0out, ite_false]
  let l : (Δ[m] : SSet.{u}) ⟶ endpointFiber E x y :=
    pullback.lift (v ≫ pullback.fst _ _) lHom hlHom_ev.symm
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [lHom]
      rw [MonoidalClosed.uncurry_curry]
      exact hL_uE
  · apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · rw [Category.assoc, endpointFiberMap, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right]
      dsimp only [lHom]
      rw [MonoidalClosed.uncurry_curry]
      exact hsq.fac_right

/-- Any bicategorical equivalence `F : X ⟶ Y` induces bicategorical equivalences on all
left mapping spaces `leftMappingSpaceQCatMap F x y`. -/
private lemma endpointFiberMap_comp'
    {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x y : X _⦋0⦌) :
    endpointFiberMap f x y ≫
        endpointFiberMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
      endpointFiberMap (f ≫ g) x y := by
  apply pullback.hom_ext
  · exact Subsingleton.elim _ _
  · dsimp only [endpointFiberMap, pullback.map]
    simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Functor.map_comp]
    exact (pullback.lift_snd _ _ _).symm

private lemma isBicategoricalEquivalence_of_iso' {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom :=
  ⟨{ hom := e.hom
     inv := e.inv
     unit := eqToIso e.hom_inv_id.symm
     counit := eqToIso e.inv_hom_id }, rfl⟩

private def endpointFiberObjectChoice_of_isBicategoricalEquivalence
    {X Y : SSet.QCat.{u}} {F : X ⟶ Y} (hf : IsBicategoricalEquivalence F) :
    EndpointFiberObjectChoice F := by
  let e := hf.choose
  have he : e.hom = F := hf.choose_spec
  let ε := internalHomEdgeOfTwoIso e.counit
  have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e.counit
  refine
    { preimage := fun y ↦ e.inv.hom.app (op ⦋0⦌) y
      counitEdge := fun y ↦
        SSet.Edge.castEndpoints
          (by
            change F.hom.app (op ⦋0⦌) (e.inv.hom.app (op ⦋0⦌) y) = (e.inv ≫ e.hom).hom.app (op ⦋0⦌) y
            rw [he]; rfl)
          (by rfl)
          (internalHomEdgeApp ε y)
      counitEdge_isEquivalence := fun y ↦
        (internalHomEdgeApp_isEquivalence ε hε y).castEndpoints _ _ }

private def counitMappingCylinderSection
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    X ⟶ counitMappingCylinderQCat F := by
  let constF : X.obj ⟶ (equivalenceEdgeInternalHom Y.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom) (by
      rintro U _ ⟨a, rfl⟩ i
      change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Y.obj
          (((ihom (Δ[1] : SSet.{u})).obj Y.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app U a)))))
      let x₀ : X.obj _⦋0⦌ := X.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op a
      let v₀ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₀
      have hs : SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) Y.obj
            (((ihom (Δ[1] : SSet.{u})).obj Y.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
              ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app U a))) =
          (SSet.Edge.id v₀).edge := by
        have hnat := natTrans_nat_eq' (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom)
          (SimplexCategory.const ⦋0⦌ U.unop i).op a
        rw [← hnat]
        have hunit : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y.obj)).symm
            ((constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom).app (op ⦋0⦌) x₀) =
            (SSet.unitHomEquiv X.obj).symm x₀ ≫
              constantInternalHomFamily (A := (Δ[1] : SSet.{u})) F.hom :=
          unitHomEquiv_symm_natural _ _
        unfold internalHomVertexMap
        rw [hunit]
        unfold constantInternalHomFamily MonoidalClosed.uncurry'
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        have hbase : SSet.yonedaEquiv
            ((ρ_ (Δ[1] : SSet.{u})).inv ≫
              (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
              SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj) =
            X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀ := by
          let c : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
            SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          let tUnit : IsTerminal (𝟙_ SSet.{u}) :=
            SemiCartesianMonoidalCategory.isTerminalTensorUnit
          have hfac : (ρ_ (Δ[1] : SSet.{u})).inv ≫
              (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
              SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj =
              c ≫ tUnit.from (Δ[0] : SSet.{u}) ≫ (SSet.unitHomEquiv X.obj).symm x₀ := by
            have hsnd : (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
                SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj =
                SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (𝟙_ SSet.{u}) ≫
                  (SSet.unitHomEquiv X.obj).symm x₀ := by
              apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro p; rfl
            rw [hsnd, ← Category.assoc, ← Category.assoc (f := c)]
            congr 1
          rw [hfac]
          have h0 : tUnit.from (Δ[0] : SSet.{u}) ≫ (SSet.unitHomEquiv X.obj).symm x₀ =
              SSet.yonedaEquiv.symm x₀ := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            exact Equiv.apply_symm_apply (SSet.unitHomEquiv X.obj) x₀
          rw [h0]
          rw [SSet.yonedaEquiv_comp]
          have hnat1 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm x₀)
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
          have hid0 : (SSet.yonedaEquiv.symm x₀).app (op ⦋0⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x₀ :=
            Equiv.apply_symm_apply SSet.yonedaEquiv x₀
          rw [hid0] at hnat1
          exact hnat1.symm
        change F.hom.app (op ⦋1⦌) (SSet.yonedaEquiv
            ((ρ_ (Δ[1] : SSet.{u})).inv ≫
              (Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv X.obj).symm x₀ ≫
              SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj)) = _
        rw [hbase]
        have hσ : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 :=
          Subsingleton.elim _ _
        exact (natTrans_nat_eq' F.hom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀).trans (by
          rw [hσ]; rfl)
      rw [hs]
      have hid : SSet.Edge.mk' (SSet.Edge.id v₀).edge =
          SSet.Edge.castEndpoints (SSet.Edge.id v₀).src_eq (SSet.Edge.id v₀).tgt_eq
            (SSet.Edge.id v₀) := by
        apply SSet.Edge.ext
        simp only [SSet.Edge.mk'_edge, SSet.Edge.castEndpoints_edge]
      rw [hid]
      exact (edgeIsEquivalence_id v₀).castEndpoints _ _)
  have hconstF0 : constF ≫ equivEdgeEval₀ Y.obj = F.hom := by
    dsimp only [equivEdgeEval₀, constF]
    rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
    rw [← uncurry_comp_eval₀', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rfl
  exact ObjectProperty.homMk (pullback.lift (𝟙 X.obj) constF (by rw [Category.id_comp, hconstF0]))

private lemma counitMappingCylinderSection_fst {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinderSection F ≫ counitMappingCylinderFstQCat F = 𝟙 X := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact pullback.lift_fst _ _ _

private lemma counitMappingCylinderSection_proj {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinderSection F ≫ counitMappingCylinderProjQCat F = F := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change pullback.lift _ _ _ ≫ pullback.snd F.hom (equivEdgeEval₀ Y.obj) ≫ equivEdgeEval₁ Y.obj =
    F.hom
  rw [← Category.assoc, pullback.lift_snd]
  dsimp only [equivEdgeEval₁]
  rw [← Category.assoc, SSet.Subcomplex.lift_ι]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  rw [← uncurry_comp_eval₁', constantInternalHomFamily, MonoidalClosed.uncurry_curry]
  rfl

private lemma endpointFiberQCatMap_isBicategoricalEquivalence_of_section
    {X Y Z : SSet.QCat.{u}} (s : X ⟶ Z) (p : Z ⟶ X) (q : Z ⟶ Y) (F : X ⟶ Y)
    (hsp : s ≫ p = 𝟙 X) (hsq : s ≫ q = F)
    (hp : (monomorphisms SSet.{u}).rlp p.hom)
    (hq : (monomorphisms SSet.{u}).rlp q.hom)
    (x y : X.obj _⦋0⦌) :
    IsBicategoricalEquivalence
      (endpointFiberQCatMap F x y
        (endpointFiber_quasicategory X x y) (endpointFiber_quasicategory Y _ _)) := by
  subst hsq
  let sx := s.hom.app (op ⦋0⦌) x
  let sy := s.hom.app (op ⦋0⦌) y
  have hsx_fst : p.hom.app (op ⦋0⦌) sx = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hsp) (op ⦋0⦌)) x
  have hsy_fst : p.hom.app (op ⦋0⦌) sy = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hsp) (op ⦋0⦌)) y
  have hfst_eq : IsBicategoricalEquivalence
      (endpointFiberQCatMap p sx sy
        (endpointFiber_quasicategory Z sx sy) (endpointFiber_quasicategory X _ _)) :=
    monoRLP_isBicategoricalEquivalence _ (endpointFiberMap_mem_monomorphisms_rlp p.hom hp sx sy)
  have hproj_eq : IsBicategoricalEquivalence
      (endpointFiberQCatMap q sx sy
        (endpointFiber_quasicategory Z sx sy) (endpointFiber_quasicategory Y _ _)) :=
    monoRLP_isBicategoricalEquivalence _ (endpointFiberMap_mem_monomorphisms_rlp q.hom hq sx sy)
  have hsec_eq : IsBicategoricalEquivalence
      (endpointFiberQCatMap s x y
        (endpointFiber_quasicategory X x y) (endpointFiber_quasicategory Z sx sy)) := by
    apply IsBicategoricalEquivalence.of_comp_right hfst_eq
    have hid_map : endpointFiberMap (s.hom ≫ p.hom) x y =
        eqToHom (by rw [show (s.hom ≫ p.hom).app (op ⦋0⦌) x = x from hsx_fst,
          show (s.hom ≫ p.hom).app (op ⦋0⦌) y = y from hsy_fst]) := by
      have h2 : s.hom ≫ p.hom = 𝟙 X.obj := congrArg (·.hom) hsp
      generalize_proofs hp
      revert hp
      rw [h2]
      intro hp
      apply pullback.hom_ext
      · exact Subsingleton.elim _ _
      · dsimp only [endpointFiberMap, pullback.map]
        simp only [pullback.lift_snd, eqToHom_refl, Category.id_comp]
        rw [(ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id]; rfl
    have hcomp_hom :
        (endpointFiberQCatMap s x y
          (endpointFiber_quasicategory X x y) (endpointFiber_quasicategory Z sx sy) ≫
        endpointFiberQCatMap p sx sy
          (endpointFiber_quasicategory Z sx sy) (endpointFiber_quasicategory X _ _)).hom =
        eqToHom (by rw [hsx_fst, hsy_fst]) :=
      (endpointFiberMap_comp' s.hom p.hom x y).trans hid_map
    let eX : endpointFiberQCat X.obj x y (endpointFiber_quasicategory X x y) ≅
        endpointFiberQCat X.obj (p.hom.app (op ⦋0⦌) sx)
          (p.hom.app (op ⦋0⦌) sy)
          (endpointFiber_quasicategory X _ _) :=
      ObjectProperty.isoMk SSet.Quasicategory (eqToIso (by rw [hsx_fst, hsy_fst]))
    have hcomp_eq :
        endpointFiberQCatMap s x y
          (endpointFiber_quasicategory X x y) (endpointFiber_quasicategory Z sx sy) ≫
        endpointFiberQCatMap p sx sy
          (endpointFiber_quasicategory Z sx sy) (endpointFiber_quasicategory X _ _) = eX.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hcomp_hom
    exact Eq.mp (congrArg IsBicategoricalEquivalence hcomp_eq.symm)
      (isBicategoricalEquivalence_of_iso' eX)
  have hcomp_proj : IsBicategoricalEquivalence
      (endpointFiberQCatMap s x y
        (endpointFiber_quasicategory X x y) (endpointFiber_quasicategory Z sx sy) ≫
      endpointFiberQCatMap q sx sy
        (endpointFiber_quasicategory Z sx sy) (endpointFiber_quasicategory Y _ _)) :=
    IsBicategoricalEquivalence.comp hsec_eq hproj_eq
  have hcomp_eq :
      endpointFiberQCatMap s x y
        (endpointFiber_quasicategory X x y) (endpointFiber_quasicategory Z sx sy) ≫
      endpointFiberQCatMap q sx sy
        (endpointFiber_quasicategory Z sx sy) (endpointFiber_quasicategory Y _ _) =
      endpointFiberQCatMap (s ≫ q) x y
        (endpointFiber_quasicategory X x y) (endpointFiber_quasicategory Y _ _) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact endpointFiberMap_comp' s.hom q.hom x y
  exact Eq.mp (congrArg IsBicategoricalEquivalence hcomp_eq) hcomp_proj

theorem leftMappingSpaceQCatMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (hf : IsBicategoricalEquivalence F)
    (x y : X.obj _⦋0⦌) :
    IsBicategoricalEquivalence (leftMappingSpaceQCatMap F x y) := by
  rw [← endpointFiberQCatMap_isBicategoricalEquivalence_iff_leftMappingSpace F x y]
  let choices := endpointFiberObjectChoice_of_isBicategoricalEquivalence hf
  exact endpointFiberQCatMap_isBicategoricalEquivalence_of_section
    (counitMappingCylinderSection F)
    (counitMappingCylinderFstQCat F)
    (counitMappingCylinderProjQCat F)
    F
    (counitMappingCylinderSection_fst F)
    (counitMappingCylinderSection_proj F)
    (counitMappingCylinderFst_mem_monomorphisms_rlp F)
    (counitMappingCylinderProj_monoRLP_of_posBoundaryLifts F choices
      (counitMappingCylinderProj_hasLiftingProperty_of_isBicategoricalEquivalence F hf))
    x y

@[reassoc]
private lemma leftMappingSpaceMap_comp_toUnderSlice
    {X Y : SSet.{u}} (F : X ⟶ Y) (x y : X _⦋0⦌) :
    leftMappingSpaceMap F x y ≫
        leftMappingSpaceToUnderSlice Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) =
      leftMappingSpaceToUnderSlice X x y ≫ underSliceMap F x :=
  pullback.lift_fst _ _ _

private lemma endpointVertex_comp_hom'
    {X Y : SSet.{u}} (F : X ⟶ Y) (y : X _⦋0⦌) :
    endpointVertex X y ≫ F = endpointVertex Y (F.app (op ⦋0⦌) y) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
  change F.app U (X.map (SimplexCategory.const U.unop ⦋0⦌ 0).op y) =
    Y.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (F.app (op ⦋0⦌) y)
  exact natTrans_nat_eq' F (SimplexCategory.const U.unop ⦋0⦌ 0).op y

private lemma simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase'
    {X K Q : SSet.{u}} {a : X ⟶ Q}
    (ψ : FixedBaseDayConvolutionMapOver
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q) K
      (emptyAugmentation.{u}.map a)) :
    simplicialJoinLeftInclusion X K ≫ forgetAugmentation.{u}.map ψ.1 = a := by
  let F := emptyAugmentation.{u}.obj X
  let E := emptyAugmentation.{u}.obj K
  let G := emptyAugmentation.{u}.obj Q
  let _ := augmentedDayConvolution F E
  let ℓFE := augmentedDayInternalHomStructure F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F E)
  let ℓG := augmentedDayInternalHomStructure F G
  ext j x
  rcases j with ⟨j⟩
  have hstar := ConcreteCategory.congr_hom
    (congrFun (congrArg Subtype.val ψ.2) (Opposite.op (WithInitial.of j))) x
  have hlhs :
      ConcreteCategory.hom
          (((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom ((forgetAugmentation.{u}.map ψ.1).app (Opposite.op j))
          (ConcreteCategory.hom ((simplicialJoinLeftInclusion X K).app (Opposite.op j)) x) := by
    have h1 :
        ((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j)) =
          ConcreteCategory.hom
            ((ℓFE.coev_app.app (Opposite.op WithInitial.star) ≫
              (ℓFE.map ψ.1 ℓG).app (Opposite.op WithInitial.star)) ≫
                ℓG.π (Opposite.op WithInitial.star) (Opposite.op (WithInitial.of j)))
            (emptyAugmentationStarPoint K) := rfl
    rw [h1, Category.assoc, ℓFE.map_app_comp_π, ← Category.assoc, ℓFE.coev_app_π]
    let unitMap :=
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F E).app
        (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star)
    let targetMap := ψ.1.app
      (Opposite.op (WithInitial.of j) ⊗ Opposite.op WithInitial.star)
    have hcurry := ConcreteCategory.congr_hom
      (MonoidalClosed.curry_natural_right unitMap targetMap)
      (emptyAugmentationStarPoint K)
    change ConcreteCategory.hom
      (ConcreteCategory.hom
        (MonoidalClosed.curry unitMap ≫
          (ihom ((F, E).1.obj
            (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star).1)).map
              targetMap)
        (emptyAugmentationStarPoint K)) x = _
    rw [← hcurry]
    let _ : Unique (E.obj (Opposite.op WithInitial.star)) :=
      (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K)
    have hp : emptyAugmentationStarPoint K =
        (default : E.obj (Opposite.op WithInitial.star)) := Subsingleton.elim _ _
    exact congrArg
      (fun p ↦ ConcreteCategory.hom
        (ConcreteCategory.hom (MonoidalClosed.curry (unitMap ≫ targetMap)) p) x) hp
  have hrhs :
      ConcreteCategory.hom
          ((dayInternalHomStarOfMap (emptyAugmentation.{u}.map a)).1
            (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom (a.app (Opposite.op j)) x :=
    dayInternalHomStarOfMap_emptyAugmentation_apply a j x
  exact (hlhs.symm.trans hstar).trans hrhs

private lemma forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val'
    {X K Q : SSet.{u}} (ψ : simplicialJoin X K ⟶ Q) (a : X ⟶ Q)
    (h : simplicialJoinLeftInclusion X K ≫ ψ = a) :
    forgetAugmentation.{u}.map (fixedBaseDayConvolutionMapOfJoin ψ a h).1 = ψ := by
  change forgetAugmentation.{u}.map (augmentedJoinMapOfUnderlying X K Q ψ) = ψ
  exact forgetAugmentation_augmentedJoinMapOfUnderlying X K Q ψ

private lemma underSliceMap_fixedBaseCone
    {E B : SSet.{u}} (p : E ⟶ B) (x : E _⦋0⦌) {K : SSet.{u}}
    (f : K ⟶ underSlice E x) :
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj B) K
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))))
        (f ≫ underSliceMap p x)).1 =
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv
          (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
          (emptyAugmentation.{u}.obj E) K
          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))) f).1 ≫ p := by
  rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map f)) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) f := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]
    rfl
  have hM : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj B) (underSlice E x)
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))))
        (underSliceMap p x)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone E x).1 ≫ p := by
    unfold underSliceMap
    rw [Equiv.apply_symm_apply]
    exact forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val' _ _ _
  rw [hT, hM, ← Category.assoc]
  congr 1
  have ht := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj E)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)) f (𝟙 (underSlice E x))
  simp only [Category.comp_id] at ht
  rw [ht, Functor.map_comp, hT]
  rfl

private lemma underSliceLiftOfCornerExtension_over
    {E B : SSet.{u}} (p : E ⟶ B) (x : E _⦋0⦌)
    {n : ℕ} {i : Fin (n + 1)}
    {f : (Λ[n, i] : SSet.{u}) ⟶ underSlice E x}
    {g : (Δ[n] : SSet.{u}) ⟶ underSlice B (p.app (op ⦋0⦌) x)}
    {b : (Δ[n] : SSet.{u}) ⟶ E}
    (sq_proj : CommSq f (SSet.horn n i).ι (underSliceProjection E x) b)
    (hfg : f ≫ underSliceMap p x = (SSet.horn n i).ι ≫ g)
    (hbp : b ≫ p = g ≫ underSliceProjection B (p.app (op ⦋0⦌) x))
    (hlift : HasLiftingProperty (underSliceHornCornerMap n i) p) :
    ∃ l : (Δ[n] : SSet.{u}) ⟶ underSlice E x,
      (SSet.horn n i).ι ≫ l = f ∧
      l ≫ underSliceMap p x = g ∧
      l ≫ underSliceProjection E x = b := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let GE := emptyAugmentation.{u}.obj E
  let GB := emptyAugmentation.{u}.obj B
  let aE := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
  let aB := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))
  let φE := (relativeDaySliceOverMapFixedBaseEquiv F0 GE (Λ[n, i] : SSet.{u}) aE) f
  let ψB := (relativeDaySliceOverMapFixedBaseEquiv F0 GB (Δ[n] : SSet.{u}) aB) g
  have hsq_corner : CommSq (underSliceLiftingCornerTop E x sq_proj)
      (underSliceHornCornerMap n i) p (forgetAugmentation.{u}.map ψB.1) := by
    refine ⟨?_⟩
    apply pushout.hom_ext
    · rw [underSliceLiftingCornerTop_inl_assoc, underSliceHornCornerMap_inl_assoc]
      rw [← underSliceMap_fixedBaseCone p x f, hfg]
      rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
      have hT : forgetAugmentation.{u}.map
          ((augmentedDayTensorLeft F0).map (emptyAugmentation.{u}.map (SSet.horn n i).ι)) =
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.horn n i).ι := by
        unfold F0 simplicialJoinMap augmentedDayTensorLeft
        rw [emptyAugmentation.map_id]
        rfl
      rw [hT]
    · rw [underSliceLiftingCornerTop_inr_assoc, underSliceHornCornerMap_inr_assoc, hbp]
      exact underSliceProjection_comp_eq_fixedBaseCone B (p.app (op ⦋0⦌) x) Δ[n] g
  let hE : simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ⟶ E := hsq_corner.lift
  have hhE_left : underSliceHornCornerMap n i ≫ hE = underSliceLiftingCornerTop E x sq_proj :=
    hsq_corner.fac_left
  have hhE_right : hE ≫ p = forgetAugmentation.{u}.map ψB.1 := hsq_corner.fac_right
  let τ := augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) Δ[n] E hE
  have hleft : simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.horn n i).ι ≫ hE =
      forgetAugmentation.{u}.map φE.1 := by
    calc
      _ = pushout.inl (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Λ[n, i])
          (SSet.horn n i).ι ≫ underSliceHornCornerMap n i ≫ hE :=
        (underSliceHornCornerMap_inl_assoc n i hE).symm
      _ = pushout.inl (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Λ[n, i])
          (SSet.horn n i).ι ≫ underSliceLiftingCornerTop E x sq_proj := by rw [hhE_left]
      _ = _ := underSliceLiftingCornerTop_inl E x sq_proj
  let _ := augmentedDayConvolution F0 (emptyAugmentation.obj Δ[n])
  let _ := augmentedDayConvolution F0 (emptyAugmentation.obj (Λ[n, i] : SSet.{u}))
  have hτ : (augmentedDayTensorLeft F0).map (emptyAugmentation.map (SSet.horn n i).ι) ≫ τ =
      φE.1 := by
    apply augmentedMapToEmptyAugmentation_ext
    rw [Functor.map_comp]
    have hforgetτ := forgetAugmentation_augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) Δ[n] E hE
    have hT : forgetAugmentation.map ((augmentedDayTensorLeft F0).map
        (emptyAugmentation.map (SSet.horn n i).ι)) =
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.horn n i).ι := by
      unfold F0 simplicialJoinMap augmentedDayTensorLeft
      rw [emptyAugmentation.map_id]
      rfl
    exact (congrArg (fun k ↦ forgetAugmentation.map
      ((augmentedDayTensorLeft F0).map (emptyAugmentation.map (SSet.horn n i).ι)) ≫ k) hforgetτ).trans
      ((congrArg (fun k ↦ k ≫ hE) hT).trans hleft)
  let Φ := fixedBaseDayConvolutionMapOfRestriction F0 GE aE (SSet.horn n i).ι φE τ hτ
  let l := (relativeDaySliceOverMapFixedBaseEquiv F0 GE Δ[n] aE).symm Φ
  refine ⟨l, ?_, ?_, ?_⟩
  · apply (relativeDaySliceOverMapFixedBaseEquiv F0 GE (Λ[n, i] : SSet.{u}) aE).injective
    apply Subtype.ext
    have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0 GE aE (SSet.horn n i).ι l
    have hl : (relativeDaySliceOverMapFixedBaseEquiv F0 GE Δ[n] aE) l = Φ :=
      Equiv.apply_symm_apply _ Φ
    exact hpre.trans ((congrArg (fun k ↦ (augmentedDayTensorLeft F0).map
      (emptyAugmentation.map (SSet.horn n i).ι) ≫ k.1) hl).trans hτ)
  · apply (relativeDaySliceOverMapFixedBaseEquiv F0 GB Δ[n] aB).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    rw [underSliceMap_fixedBaseCone p x l]
    have hl : (relativeDaySliceOverMapFixedBaseEquiv F0 GE Δ[n] aE) l = Φ :=
      Equiv.apply_symm_apply _ Φ
    rw [hl]
    change forgetAugmentation.{u}.map τ ≫ p = forgetAugmentation.{u}.map ψB.1
    rw [forgetAugmentation_augmentedJoinMapOfUnderlying]
    exact hhE_right
  · rw [underSliceProjection_comp_eq_fixedBaseCone]
    have hl : (relativeDaySliceOverMapFixedBaseEquiv F0 GE Δ[n] aE) l = Φ :=
      Equiv.apply_symm_apply _ Φ
    rw [hl]
    change simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Δ[n] ≫
      forgetAugmentation.{u}.map τ = b
    rw [forgetAugmentation_augmentedJoinMapOfUnderlying]
    calc
      _ = pushout.inr (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Λ[n, i])
          (SSet.horn n i).ι ≫ underSliceHornCornerMap n i ≫ hE :=
        (underSliceHornCornerMap_inr_assoc n i hE).symm
      _ = pushout.inr (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Λ[n, i])
          (SSet.horn n i).ι ≫ underSliceLiftingCornerTop E x sq_proj := by rw [hhE_left]
      _ = b := underSliceLiftingCornerTop_inr E x sq_proj

theorem leftMappingSpaceMap_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [hp : SSet.InnerFibration p] (x y : E _⦋0⦌) :
    LeftFibration (leftMappingSpaceMap p x y) := by
  refine ⟨?_⟩
  intro A C j hj
  cases hj with
  | @intro n i hn =>
      refine ⟨fun {f g} sq ↦ ?_⟩
      have ha : SSet.innerAnodyneExtensions (underSliceHornCornerMap (n + 1) i) := by
        cases n with
        | zero =>
            have hi : i = (0 : Fin 2) := by
              fin_cases i
              · rfl
              · simp at hn
            subst i
            rw [underSliceHornCornerMap_eq_of_fac 1 (0 : Fin 2) _
              smallConeHornStandardCornerMap_inl smallConeHornStandardCornerMap_inr]
            exact smallConeHornStandardCornerMap_innerAnodyne
        | succ s =>
            rw [underSliceHornCornerMap_eq_of_fac (s + 2) i _
              (positiveConeHornStandardCornerMap_inl s i)
              (positiveConeHornStandardCornerMap_inr s i)]
            exact positiveConeHornStandardCornerMap_innerAnodyne s i hn
      have hlift : HasLiftingProperty (underSliceHornCornerMap (n + 1) i) p := ha _ hp.mem
      let bE : (Δ[n + 1] : SSet.{u}) ⟶ E :=
        g ≫ leftMappingSpaceToPoint B (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y) ≫ endpointVertex E y
      have hsq_proj : CommSq (f ≫ leftMappingSpaceToUnderSlice E x y)
          (SSet.horn (n + 1) i).ι (underSliceProjection E x) bE := by
        refine ⟨?_⟩
        rw [Category.assoc, leftMappingSpace_condition]
        dsimp only [bE]
        simp only [← Category.assoc]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have hfg : (f ≫ leftMappingSpaceToUnderSlice E x y) ≫ underSliceMap p x =
          (SSet.horn (n + 1) i).ι ≫ (g ≫ leftMappingSpaceToUnderSlice B _ _) := by
        have hw := congrArg (· ≫ leftMappingSpaceToUnderSlice B _ _) sq.w
        rw [Category.assoc, leftMappingSpaceMap_comp_toUnderSlice] at hw
        simpa only [Category.assoc] using hw
      have hbp : bE ≫ p = (g ≫ leftMappingSpaceToUnderSlice B _ _) ≫
          underSliceProjection B (p.app (op ⦋0⦌) x) := by
        dsimp only [bE]
        rw [Category.assoc, Category.assoc, endpointVertex_comp_hom', ← leftMappingSpace_condition,
          ← Category.assoc]
      obtain ⟨l', hl'1, hl'2, hl'3⟩ := underSliceLiftOfCornerExtension_over p x
        hsq_proj hfg hbp hlift
      let l : (Δ[n + 1] : SSet.{u}) ⟶ leftMappingSpace E x y :=
        pullback.lift l' (g ≫ leftMappingSpaceToPoint B _ _) hl'3
      refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
      · apply pullback.hom_ext
        · change (SSet.horn (n + 1) i).ι ≫ l ≫ leftMappingSpaceToUnderSlice E x y =
            f ≫ leftMappingSpaceToUnderSlice E x y
          dsimp only [l, leftMappingSpaceToUnderSlice]
          rw [pullback.lift_fst]
          exact hl'1
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply pullback.hom_ext
        · change l ≫ leftMappingSpaceMap p x y ≫ leftMappingSpaceToUnderSlice B _ _ =
            g ≫ leftMappingSpaceToUnderSlice B _ _
          rw [leftMappingSpaceMap_comp_toUnderSlice]
          dsimp only [l, leftMappingSpaceToUnderSlice]
          rw [pullback.lift_fst_assoc]
          exact hl'2
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem underSlice_isPullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) (x : P _⦋0⦌) :
    IsPullback (underSliceMap fst x) (underSliceMap snd x)
      (underSliceMap g (fst.app (op ⦋0⦌) x))
      (underSliceMap p (snd.app (op ⦋0⦌) x) ≫
        eqToHom (by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) x
          exact congrArg (underSlice C) h.symm)) := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  have hxC : p.app (op ⦋0⦌) (snd.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) x).symm
  have hcomm : underSliceMap fst x ≫ underSliceMap g (fst.app (op ⦋0⦌) x) =
      underSliceMap snd x ≫ underSliceMap p (snd.app (op ⦋0⦌) x) ≫
        eqToHom (congrArg (underSlice C) hxC) := by
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C)
      (underSlice P x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm _))).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    rw [underSliceMap_fixedBaseCone g _ (underSliceMap fst x),
      ← Category.id_comp (underSliceMap fst x), underSliceMap_fixedBaseCone fst x (𝟙 _)]
    have hright : forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C)
          (underSlice P x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm _)))
          (underSliceMap snd x ≫ underSliceMap p (snd.app (op ⦋0⦌) x) ≫
            eqToHom (congrArg (underSlice C) hxC))).1 =
        forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj P)
            (underSlice P x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))) (𝟙 _)).1 ≫
          snd ≫ p := by
      generalize_proofs hp1
      revert hp1
      have hcast : ∀ {z₁ z₂ : C _⦋0⦌} (hz : z₁ = z₂) (u : underSlice P x ⟶ underSlice C z₁),
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C)
              (underSlice P x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm z₂)))
              (u ≫ eqToHom (congrArg (underSlice C) hz))).1 =
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C)
              (underSlice P x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm z₁))) u).1 := by
        rintro z₁ _ rfl u; simp only [eqToHom_refl, Category.comp_id]
      intro _
      rw [← Category.assoc, hcast hxC, underSliceMap_fixedBaseCone p _ (underSliceMap snd x),
        ← Category.id_comp (underSliceMap snd x), underSliceMap_fixedBaseCone snd x (𝟙 _),
        Category.assoc]
    rw [hright, Category.assoc, hpb.w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm) ?_
  let liftFn : ∀ (s : PullbackCone (underSliceMap g (fst.app (op ⦋0⦌) x))
      (underSliceMap p (snd.app (op ⦋0⦌) x) ≫ eqToHom (congrArg (underSlice C) hxC))),
      s.pt ⟶ underSlice P x := fun s ↦ by
    let ψA := forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj A) s.pt
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (fst.app (op ⦋0⦌) x)))) s.fst).1
    let ψB := forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B) s.pt
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (snd.app (op ⦋0⦌) x)))) s.snd).1
    have hψ : ψA ≫ g = ψB ≫ p := by
      have hcast : ∀ {z₁ z₂ : C _⦋0⦌} (hz : z₁ = z₂) (u : s.pt ⟶ underSlice C z₁),
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C) s.pt
              (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm z₂)))
              (u ≫ eqToHom (congrArg (underSlice C) hz))).1 =
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C) s.pt
              (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm z₁))) u).1 := by
        rintro z₁ _ rfl u; simp only [eqToHom_refl, Category.comp_id]
      rw [← underSliceMap_fixedBaseCone g _ s.fst, ← underSliceMap_fixedBaseCone p _ s.snd,
        ← hcast hxC, Category.assoc]
      exact congrArg (fun u ↦ forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj C) s.pt
          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm _))) u).1) s.condition
    let ψP : simplicialJoin (Δ[0] : SSet.{u}) s.pt ⟶ P := hpb.lift ψA ψB hψ
    have hleftP : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) s.pt ≫ ψP =
        SSet.yonedaEquiv.symm x := by
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst]
        have h1 := simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase'
          ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj A) s.pt
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (fst.app (op ⦋0⦌) x)))) s.fst)
        refine h1.trans ?_
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (fst.app (op ⦋0⦌) x)) =
          fst.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · rw [Category.assoc, hpb.lift_snd]
        have h2 := simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase'
          ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B) s.pt
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (snd.app (op ⦋0⦌) x)))) s.snd)
        refine h2.trans ?_
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (snd.app (op ⦋0⦌) x)) =
          snd.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj P) s.pt
      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))).symm
      (fixedBaseDayConvolutionMapOfJoin ψP (SSet.yonedaEquiv.symm x) hleftP)
  refine PullbackCone.IsLimit.mk hcomm liftFn ?_ ?_ ?_
  · intro s
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj A) s.pt
      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (fst.app (op ⦋0⦌) x)))).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    rw [underSliceMap_fixedBaseCone fst x]
    dsimp only [liftFn]
    rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
      hpb.lift_fst]
  · intro s
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B) s.pt
      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (snd.app (op ⦋0⦌) x)))).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    rw [underSliceMap_fixedBaseCone snd x]
    dsimp only [liftFn]
    rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val',
      hpb.lift_snd]
  · intro s m hm1 hm2
    apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj P) s.pt
      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))).injective
    apply Subtype.ext
    apply augmentedMapToEmptyAugmentation_ext
    dsimp only [liftFn]
    rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val']
    apply hpb.hom_ext
    · rw [hpb.lift_fst, ← underSliceMap_fixedBaseCone fst x m, hm1]
    · rw [hpb.lift_snd, ← underSliceMap_fixedBaseCone snd x m, hm2]

private lemma leftMappingSpace_eqToHom_toUnderSlice
    {C : SSet.{u}} {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    eqToHom (by rw [hx, hy] : leftMappingSpace C x₁ y₁ = leftMappingSpace C x₂ y₂) ≫
      leftMappingSpaceToUnderSlice C x₂ y₂ =
    leftMappingSpaceToUnderSlice C x₁ y₁ ≫ eqToHom (congrArg (underSlice C) hx) := by
  subst hx; subst hy; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma pullback_of_pullbacks_over_terminal {𝒞 : Type*} [Category 𝒞]
    {P A B C UP UA UB UC LP LA LB LC T : 𝒞}
    (hT : IsTerminal T)
    {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p)
    {uFst : UP ⟶ UA} {uSnd : UP ⟶ UB} {uG : UA ⟶ UC} {uP : UB ⟶ UC}
    (hpbU : IsPullback uFst uSnd uG uP)
    {projP : UP ⟶ P} {projA : UA ⟶ A} {projB : UB ⟶ B}
    {vP : T ⟶ P} {vA : T ⟶ A} {vB : T ⟶ B}
    {lPu : LP ⟶ UP} {lPt : LP ⟶ T} (hLP : IsPullback lPu lPt projP vP)
    {lAu : LA ⟶ UA} {lAt : LA ⟶ T} (hLA : IsPullback lAu lAt projA vA)
    {lBu : LB ⟶ UB} {lBt : LB ⟶ T} (hLB : IsPullback lBu lBt projB vB)
    {lCu : LC ⟶ UC}
    {fLP : LP ⟶ LA} {sLP : LP ⟶ LB} {gLA : LA ⟶ LC} {pLB : LB ⟶ LC}
    (hcomm : fLP ≫ gLA = sLP ≫ pLB)
    (hfLP_u : fLP ≫ lAu = lPu ≫ uFst)
    (hsLP_u : sLP ≫ lBu = lPu ≫ uSnd)
    (hgLA_u : gLA ≫ lCu = lAu ≫ uG)
    (hpLB_u : pLB ≫ lCu = lBu ≫ uP)
    (hprojFst : uFst ≫ projA = projP ≫ fst)
    (hprojSnd : uSnd ≫ projB = projP ≫ snd)
    (hvFst : vP ≫ fst = vA)
    (hvSnd : vP ≫ snd = vB) :
    IsPullback fLP sLP gLA pLB := by
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  have hUcond : (s.fst ≫ lAu) ≫ uG = (s.snd ≫ lBu) ≫ uP := by
    rw [Category.assoc, ← hgLA_u, ← Category.assoc, s.condition, Category.assoc, hpLB_u,
      ← Category.assoc]
  let uLift : s.pt ⟶ UP := hpbU.lift (s.fst ≫ lAu) (s.snd ≫ lBu) hUcond
  let tLift : s.pt ⟶ T := hT.from s.pt
  have huLift_proj : uLift ≫ projP = tLift ≫ vP := by
    apply hpb.hom_ext
    · rw [Category.assoc, ← hprojFst, ← Category.assoc, hpbU.lift_fst, Category.assoc,
        hLA.w, ← Category.assoc, ← hvFst, ← Category.assoc, hT.hom_ext (s.fst ≫ lAt) tLift]
    · rw [Category.assoc, ← hprojSnd, ← Category.assoc, hpbU.lift_snd, Category.assoc,
        hLB.w, ← Category.assoc, ← hvSnd, ← Category.assoc, hT.hom_ext (s.snd ≫ lBt) tLift]
  let m₀ : s.pt ⟶ LP := hLP.lift uLift tLift huLift_proj
  refine ⟨m₀, ?_, ?_, ?_⟩
  · apply hLA.hom_ext
    · dsimp only [PullbackCone.mk_fst]
      rw [Category.assoc, hfLP_u, ← Category.assoc, hLP.lift_fst, hpbU.lift_fst]
    · exact hT.hom_ext _ _
  · apply hLB.hom_ext
    · dsimp only [PullbackCone.mk_snd]
      rw [Category.assoc, hsLP_u, ← Category.assoc, hLP.lift_fst, hpbU.lift_snd]
    · exact hT.hom_ext _ _
  · intro m hm1 hm2
    have hm1' : m ≫ fLP = s.fst := hm1
    have hm2' : m ≫ sLP = s.snd := hm2
    apply hLP.hom_ext
    · rw [hLP.lift_fst]
      apply hpbU.hom_ext
      · rw [hpbU.lift_fst, Category.assoc, ← hfLP_u, ← Category.assoc, hm1']
      · rw [hpbU.lift_snd, Category.assoc, ← hsLP_u, ← Category.assoc, hm2']
    · exact hT.hom_ext _ _

private lemma leftMappingSpaceToUnderSlice_eq_pullback_fst
    (C : SSet.{u}) (x y : C _⦋0⦌) :
    leftMappingSpaceToUnderSlice C x y =
      pullback.fst (underSliceProjection C x) (endpointVertex C y) :=
  rfl

theorem leftMappingSpace_isPullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) (x y : P _⦋0⦌) :
    IsPullback (leftMappingSpaceMap fst x y) (leftMappingSpaceMap snd x y)
      (leftMappingSpaceMap g (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y))
      (leftMappingSpaceMap p (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y) ≫
        eqToHom (by
          have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) x
          have hy := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) y
          exact congrArg₂ (leftMappingSpace C) hx.symm hy.symm)) := by
  have hpbU := underSlice_isPullback hpb x
  have hxC : p.app (op ⦋0⦌) (snd.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) x).symm
  have hyC : p.app (op ⦋0⦌) (snd.app (op ⦋0⦌) y) = g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) y).symm
  have hcomm :
      leftMappingSpaceMap fst x y ≫
        leftMappingSpaceMap g (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y) =
      leftMappingSpaceMap snd x y ≫
        leftMappingSpaceMap p (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y) ≫
        eqToHom (congrArg₂ (leftMappingSpace C) hxC hyC) := by
    apply pullback.hom_ext
    · rw [← leftMappingSpaceToUnderSlice_eq_pullback_fst, Category.assoc, Category.assoc,
        Category.assoc, leftMappingSpace_eqToHom_toUnderSlice hxC hyC,
        leftMappingSpaceMap_comp_toUnderSlice,
        leftMappingSpaceMap_comp_toUnderSlice_assoc, leftMappingSpaceMap_comp_toUnderSlice_assoc,
        leftMappingSpaceMap_comp_toUnderSlice_assoc]
      congr 1
      simpa only [Category.assoc] using hpbU.w
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact pullback_of_pullbacks_over_terminal SSet.stdSimplex.isTerminalObj₀ hpb hpbU
    (by simpa only [← leftMappingSpaceToUnderSlice_eq_pullback_fst] using
        IsPullback.of_hasPullback (underSliceProjection P x) (endpointVertex P y))
    (by simpa only [← leftMappingSpaceToUnderSlice_eq_pullback_fst] using
        IsPullback.of_hasPullback (underSliceProjection A (fst.app (op ⦋0⦌) x))
          (endpointVertex A (fst.app (op ⦋0⦌) y)))
    (by simpa only [← leftMappingSpaceToUnderSlice_eq_pullback_fst] using
        IsPullback.of_hasPullback (underSliceProjection B (snd.app (op ⦋0⦌) x))
          (endpointVertex B (snd.app (op ⦋0⦌) y)))
    (lCu := leftMappingSpaceToUnderSlice C (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
      (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)))
    hcomm
    (leftMappingSpaceMap_comp_toUnderSlice fst x y)
    (leftMappingSpaceMap_comp_toUnderSlice snd x y)
    (leftMappingSpaceMap_comp_toUnderSlice g _ _)
    (by
      rw [Category.assoc, leftMappingSpace_eqToHom_toUnderSlice hxC hyC,
        leftMappingSpaceMap_comp_toUnderSlice_assoc])
    (underSliceMap_comp_projection fst x)
    (underSliceMap_comp_projection snd x)
    (endpointVertex_comp_hom' fst y)
    (endpointVertex_comp_hom' snd y)

end QCatPullbackCogluing

end LeanLCAExactChallenge.Infinity
