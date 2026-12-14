/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGArrowRoofLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectDiagramLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationBisimplicialBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRelativePrecomp
import LeanLCAExactChallenge.Infinity.QCatArrowBaseChangeLocalization

/-!
# Direct-DG Right-Roof & Left-Roof Base-Change Localization Reduction

This module establishes the direct-DG calculus-of-fractions reflection and vertical-marking
localization reduction for both arrow vertex base-change maps:

- Target (`δ 0` / right-roof) base-change:
  `arrowVertexBaseChangeFirstMap (δ 0) ell : Fun(Δ[1], N_dg) ⟶ B_tgt`
  and `directDGRightRoofToTargetBaseChange : directDGRightRoofQCat ⟶ B_tgt`.
- Source (`δ 1` / left-roof) base-change:
  `arrowVertexBaseChangeFirstMap (δ 1) ell : Fun(Δ[1], N_dg) ⟶ B_src`
  and `directDGLeftRoofToSourceBaseChange : directDGLeftRoofQCat ⟶ B_src`.

Main results:
1. **Section 1 (`MarkedSubLocalizationAndVerticalMarking`)**:
   - `isWLocalizationEquivalence_of_mappingLocalization_and_reflect`: upgrades a submarking
     `MappingQuasicategoryLocalizationProperty W₀ ell` to `IsWLocalizationEquivalence WA WB ell`
     whenever `W₀ ≤ WA`, `ell` maps `WA` into `WB`, and `ell` reflects `InvertsMarkedEdges`.
   - `verticalTargetEdgeMarking A W` and `verticalSourceEdgeMarking A W` on `Fun(Δ[1], A)`,
     together with their inclusions into `pointwiseEdgeMarking Δ[1] W`.
2. **Section 2 (`SimplicialSquareAndPrismBuilders`)**:
   - Explicit 2-shuffle `arrowSquareMap` (`Δ[1] ⟶ Fun(Δ[1], Q)`) and 3-shuffle `arrowPrismMap`
     (`Δ[2] ⟶ Fun(Δ[1], Q)`) with exact face (`d₂`, `d₁`, `d₀`) and vertex-evaluation (`ev₀`, `ev₁`)
     identities.
3. **Section 3 (`DirectDGCalculusOfFractionsReflection`)**:
   - Unconditional calculus-of-fractions marking reflection for BOTH base-change maps
     (`directDG_targetBaseChangeFirstMap_reflectsMarking`,
     `directDG_sourceBaseChangeFirstMap_reflectsMarking`) via a single `Λ[3, 1]` (resp. `Λ[3, 2]`)
     horn filler and two degeneracies.
   - Unconditional vertical essential surjectivity on homotopy categories.
4. **Section 4 (`DirectDGRoofBaseChangeLocalization`)**:
   - Unconditional reduction of `arrowVertexBaseChangeFirstMap` and
     `directDGRightRoofToTargetBaseChange` / `directDGLeftRoofToSourceBaseChange` being
     `IsWLocalizationEquivalence`s to vertical-marking localization, plus end-to-end arrow
     localization corollaries.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial
open scoped MonoidalCategory MonoidalClosed

/-! ## Section 1: Marked Sub-Localization and Vertical Arrow Markings -/

section MarkedSubLocalizationAndVerticalMarking

/-- Upgrade a submarking `MappingQuasicategoryLocalizationProperty W₀ ell` to
`IsWLocalizationEquivalence WA WB ell.hom hPres` whenever `W₀ ≤ WA`, `ell` maps `WA` into `WB`,
and `ell` reflects `InvertsMarkedEdges` from `WA` to `WB`. -/
theorem isWLocalizationEquivalence_of_mappingLocalization_and_reflect
    {A B : SSet.QCat.{u}}
    {W₀ WA : EdgeMarking A.obj} {WB : EdgeMarking B.obj}
    {ell : A ⟶ B}
    (hW₀ : ∀ e, W₀.marked e → WA.marked e)
    (hPres : ∀ e : A.obj _⦋1⦌, WA.marked e → WB.marked (ell.hom.app (op ⦋1⦌) e))
    (hLoc : MappingQuasicategoryLocalizationProperty W₀ ell)
    (hRefl : ∀ (Q : SSet.QCat.{u}) (G : B.obj ⟶ Q.obj),
      InvertsMarkedEdges WA (ell.hom ≫ G) → InvertsMarkedEdges WB G) :
    IsWLocalizationEquivalence WA WB ell.hom hPres := by
  intro Q
  let _ : SSet.Quasicategory Q.obj := Q.property
  have hWB_iff : ∀ (G : B.obj ⟶ Q.obj),
      InvertsMarkedEdges WB G ↔ InvertsMarkedEdges WA (ell.hom ≫ G) := by
    intro G
    constructor
    · intro hG e he
      have hEq :
          ((SSet.Edge.mk' e).map (ell.hom ≫ G)).edge =
          ((SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) e)).map G).edge := rfl
      have hTarget := hG _ (hPres e he)
      exact (edgeIsEquivalence_of_edge_eq_local hEq hTarget)
    · exact hRefl Q G
  exact relativeInternalHomPrecomp_isBicategoricalEquivalence_of_submarking
    W₀ WA WB ell hW₀ hLoc Q hWB_iff
where
  edgeIsEquivalence_of_edge_eq_local
      {Q : SSet.{u}} [SSet.Quasicategory Q]
      {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
      (h : e.edge = e'.edge) (he' : EdgeIsEquivalence e') :
      EdgeIsEquivalence e := by
    have hx : x' = x := by rw [← e'.src_eq, ← e.src_eq, h]
    have hy : y' = y := by rw [← e'.tgt_eq, ← e.tgt_eq, h]
    subst hx hy
    have heq : e = e' := SSet.Edge.ext h
    rw [heq]
    exact he'

/-- The target-vertical edge marking on `Fun(Δ[1], A)`: an edge `e` in `Fun(Δ[1], A)` is marked
iff its source-vertex component lies in `W` and its target-vertex component is degenerate
(i.e., `e` lies strictly in a fiber of `ev₁ : Fun(Δ[1], A) ⟶ Fun(Δ[0], A)`). -/
def verticalTargetEdgeMarking (A : SSet.{u}) (W : EdgeMarking A) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A) where
  marked e :=
    W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) e) ∧
    ∃ z : A _⦋0⦌,
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) e = A.σ (0 : Fin 1) z
  id_marked v := by
    constructor
    · have h0 :
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌))
            (((ihom (Δ[1] : SSet.{u})).obj A).σ (0 : Fin 1) v) =
          A.σ (0 : Fin 1) ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) v) :=
        NatTrans.naturality_apply
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (SimplexCategory.σ (0 : Fin 1)).op v
      change W.marked (((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌))
        (((ihom (Δ[1] : SSet.{u})).obj A).σ (0 : Fin 1) v))
      rw [h0]
      exact W.id_marked _
    · refine ⟨(internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) v, ?_⟩
      exact NatTrans.naturality_apply
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (SimplexCategory.σ (0 : Fin 1)).op v

/-- The source-vertical edge marking on `Fun(Δ[1], A)`: an edge `e` in `Fun(Δ[1], A)` is marked
iff its source-vertex component is degenerate (i.e., `e` lies strictly in a fiber of
`ev₀ : Fun(Δ[1], A) ⟶ Fun(Δ[0], A)`) and its target-vertex component lies in `W`. -/
def verticalSourceEdgeMarking (A : SSet.{u}) (W : EdgeMarking A) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A) where
  marked e :=
    (∃ x : A _⦋0⦌,
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) e = A.σ (0 : Fin 1) x) ∧
    W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) e)
  id_marked v := by
    constructor
    · refine ⟨(internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) v, ?_⟩
      exact NatTrans.naturality_apply
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (SimplexCategory.σ (0 : Fin 1)).op v
    · have h1 :
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌))
            (((ihom (Δ[1] : SSet.{u})).obj A).σ (0 : Fin 1) v) =
          A.σ (0 : Fin 1) ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) v) :=
        NatTrans.naturality_apply
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (SimplexCategory.σ (0 : Fin 1)).op v
      change W.marked (((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌))
        (((ihom (Δ[1] : SSet.{u})).obj A).σ (0 : Fin 1) v))
      rw [h1]
      exact W.id_marked _

/-- `verticalTargetEdgeMarking A W` is a submarking of `pointwiseEdgeMarking Δ[1] W`. -/
theorem verticalTargetEdgeMarking_le_pointwise {A : SSet.{u}} (W : EdgeMarking A)
    (e : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌)
    (he : (verticalTargetEdgeMarking A W).marked e) :
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e := by
  intro k
  have hk : k = SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.obj₀Equiv k) :=
    (SSet.stdSimplex.obj₀Equiv.symm_apply_apply k).symm
  rw [hk]
  generalize hi : SSet.stdSimplex.obj₀Equiv k = i
  fin_cases i
  · exact he.1
  · rcases he.2 with ⟨z, hz⟩
    change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) e)
    rw [hz]
    exact W.id_marked z

/-- `verticalSourceEdgeMarking A W` is a submarking of `pointwiseEdgeMarking Δ[1] W`. -/
theorem verticalSourceEdgeMarking_le_pointwise {A : SSet.{u}} (W : EdgeMarking A)
    (e : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌)
    (he : (verticalSourceEdgeMarking A W).marked e) :
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e := by
  intro k
  have hk : k = SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.obj₀Equiv k) :=
    (SSet.stdSimplex.obj₀Equiv.symm_apply_apply k).symm
  rw [hk]
  generalize hi : SSet.stdSimplex.obj₀Equiv k = i
  fin_cases i
  · rcases he.1 with ⟨x, hx⟩
    change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) e)
    rw [hx]
    exact W.id_marked x
  · exact he.2

end MarkedSubLocalizationAndVerticalMarking

/-! ## Section 2: Explicit Simplicial Square and Prism Builders -/

section SimplicialSquareAndPrismBuilders

private lemma ite_true_local {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private lemma ite_false_local {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private def shuffle2Map {m : ℕ}
    (a : (Δ[1] : SSet.{u}) _⦋m⦌) (b : (Δ[1] : SSet.{u}) _⦋m⦌) :
    ⦋m⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦
    ⟨(SSet.stdSimplex.objEquiv a).toOrderHom k + (SSet.stdSimplex.objEquiv b).toOrderHom k,
      by
        have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
        have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
        change _ < 3; omega⟩,
    fun _ _ h ↦ by
      exact Nat.add_le_add ((SSet.stdSimplex.objEquiv a).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv b).toOrderHom.monotone h)⟩

private lemma shuffle2_dichotomy {m : ℕ}
    (a b : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤ (SSet.stdSimplex.objEquiv a).toOrderHom k) ∨
    (∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k ≤ (SSet.stdSimplex.objEquiv b).toOrderHom k) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have ha1lt : ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val < 2 :=
    ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).isLt
  have hb1lt : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val < 2 :=
    ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).isLt
  have ha2lt : ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val < 2 :=
    ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).isLt
  have hb2lt : ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).val < 2 :=
    ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).isLt
  have hlt1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val <
      ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val := hk₁
  have hlt2 : ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).val <
      ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val := hk₂
  rcases le_total k₁ k₂ with hle | hle
  · have := (SSet.stdSimplex.objEquiv b).toOrderHom.monotone hle
    change ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val ≤
      ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).val at this
    omega
  · have := (SSet.stdSimplex.objEquiv a).toOrderHom.monotone hle
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val ≤
      ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val at this
    omega

/-- Explicit 2-shuffle morphism `Δ[1] ⊗ Δ[1] ⟶ Q` assembled from two 2-simplices
`σ₀` (on `b ≤ a`, vertices `(0,0) → (1,0) → (1,1)`) and `σ₁` (on `a ≤ b`, vertices
`(0,0) → (0,1) → (1,1)`) sharing the diagonal `Q.δ 1 σ₀ = Q.δ 1 σ₁`. -/
def arrowSquareUncurry {Q : SSet.{u}}
    (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ Q where
  app U := ↾fun p ↦ by
    classical
    let a : (Δ[1] : SSet.{u}) _⦋U.unop.len⦌ := p.1
    let b : (Δ[1] : SSet.{u}) _⦋U.unop.len⦌ := p.2
    exact if ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
        (SSet.stdSimplex.objEquiv a).toOrderHom k
      then Q.map (shuffle2Map a b).op σ₀
      else Q.map (shuffle2Map a b).op σ₁
  naturality U V f := by
    ext ⟨a, b⟩
    classical
    let a' : (Δ[1] : SSet.{u}) _⦋V.unop.len⦌ := (Δ[1] : SSet.{u}).map f a
    let b' : (Δ[1] : SSet.{u}) _⦋V.unop.len⦌ := (Δ[1] : SSet.{u}).map f b
    have hcomp : f.unop ≫ shuffle2Map a b = shuffle2Map a' b' := by
      ext k; rfl
    have hmap0 : Q.map f (Q.map (shuffle2Map a b).op σ₀) = Q.map (shuffle2Map a' b').op σ₀ := by
      rw [← Functor.map_comp_apply]
      rw [show (shuffle2Map a b).op ≫ f = (f.unop ≫ shuffle2Map a b).op from rfl, hcomp]
    have hmap1 : Q.map f (Q.map (shuffle2Map a b).op σ₁) = Q.map (shuffle2Map a' b').op σ₁ := by
      rw [← Functor.map_comp_apply]
      rw [show (shuffle2Map a b).op ≫ f = (f.unop ≫ shuffle2Map a b).op from rfl, hcomp]
    change (if ∀ k, (SSet.stdSimplex.objEquiv b').toOrderHom k ≤
          (SSet.stdSimplex.objEquiv a').toOrderHom k
        then Q.map (shuffle2Map a' b').op σ₀
        else Q.map (shuffle2Map a' b').op σ₁) =
      Q.map f (if ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
          (SSet.stdSimplex.objEquiv a).toOrderHom k
        then Q.map (shuffle2Map a b).op σ₀
        else Q.map (shuffle2Map a b).op σ₁)
    by_cases h : ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
        (SSet.stdSimplex.objEquiv a).toOrderHom k
    · have h' : ∀ k, (SSet.stdSimplex.objEquiv b').toOrderHom k ≤
          (SSet.stdSimplex.objEquiv a').toOrderHom k := fun k ↦ h (f.unop.toOrderHom k)
      rw [ite_true_local h', ite_true_local h, hmap0]
    · rw [ite_false_local h, hmap1]
      by_cases h' : ∀ k, (SSet.stdSimplex.objEquiv b').toOrderHom k ≤
          (SSet.stdSimplex.objEquiv a').toOrderHom k
      · rw [ite_true_local h']
        have hab : ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k =
            (SSet.stdSimplex.objEquiv b').toOrderHom k := by
          have hle := (shuffle2_dichotomy a b).resolve_left h
          intro k
          exact le_antisymm (hle (f.unop.toOrderHom k)) (h' k)
        have hfac : shuffle2Map a' b' =
            (SSet.stdSimplex.objEquiv a') ≫ SimplexCategory.δ (1 : Fin 3) := by
          ext k
          have hval : ((SSet.stdSimplex.objEquiv b').toOrderHom k).val =
              ((SSet.stdSimplex.objEquiv a').toOrderHom k).val :=
            congrArg Fin.val (hab k).symm
          change ((SSet.stdSimplex.objEquiv a').toOrderHom k).val +
              ((SSet.stdSimplex.objEquiv b').toOrderHom k).val =
            (Fin.succAbove (1 : Fin 3) ((SSet.stdSimplex.objEquiv a').toOrderHom k)).val
          rw [hval]
          generalize hx : (SSet.stdSimplex.objEquiv a').toOrderHom k = x
          fin_cases x <;> rfl
        rw [hfac, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact congrArg (Q.map (SSet.stdSimplex.objEquiv a').op) hdiag
      · rw [ite_false_local h']

/-- Curried 2-shuffle square `Δ[1] ⟶ Fun(Δ[1], Q)`. -/
def arrowSquareMap {Q : SSet.{u}}
    (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  MonoidalClosed.curry (arrowSquareUncurry σ₀ σ₁ hdiag)

private lemma arrowSquareUncurry_eval {Q : SSet.{u}}
    (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁)
    {m : ℕ} (a b : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (arrowSquareUncurry σ₀ σ₁ hdiag).app (op ⦋m⦌) (a, b) =
      if ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
          (SSet.stdSimplex.objEquiv a).toOrderHom k
      then Q.map (shuffle2Map a b).op σ₀
      else Q.map (shuffle2Map a b).op σ₁ := by
  classical
  rfl

/-- Canonical 0-simplex of `Fun(Δ[1], Q)` corresponding to a 1-simplex `f : Q _⦋1⦌`. -/
def arrowVertexOfEdge {Q : SSet.{u}} (f : Q _⦋1⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q)
    (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f))

/-- Evaluating `arrowSquareMap σ₀ σ₁ hdiag` at the source vertex `0` (`δ 1`) yields `Q.δ 2 σ₁`. -/
theorem arrowSquareMap_eval0 {Q : SSet.{u}}
    (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
        (SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag)) =
      Q.δ (2 : Fin 3) σ₁ := by
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag ≫
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = Q.δ (2 : Fin 3) σ₁
  have hev : arrowSquareMap σ₀ σ₁ hdiag ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      SSet.yonedaEquiv.symm (Q.δ (2 : Fin 3) σ₁) := by
    rw [← SSet.yonedaEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply]
    change (arrowSquareUncurry σ₀ σ₁ hdiag).app (op ⦋1⦌)
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = Q.δ (2 : Fin 3) σ₁
    rw [arrowSquareUncurry_eval]
    have hneg : ¬ ∀ k : Fin 2,
        (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom k ≤
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).toOrderHom k := by
      intro h
      have h1 := h 1
      change (1 : Fin 2) ≤ (0 : Fin 2) at h1
      exact absurd h1 (by decide)
    rw [ite_false_local hneg]
    have hmap : shuffle2Map
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        SimplexCategory.δ (2 : Fin 3) := by
      ext k; fin_cases k <;> rfl
    rw [hmap]
    rfl
  rw [hev, Equiv.apply_symm_apply]

/-- Evaluating `arrowSquareMap σ₀ σ₁ hdiag` at the target vertex `1` (`δ 0`) yields `Q.δ 0 σ₀`. -/
theorem arrowSquareMap_eval1 {Q : SSet.{u}}
    (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
        (SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag)) =
      Q.δ (0 : Fin 3) σ₀ := by
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag ≫
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = Q.δ (0 : Fin 3) σ₀
  have hev : arrowSquareMap σ₀ σ₁ hdiag ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      SSet.yonedaEquiv.symm (Q.δ (0 : Fin 3) σ₀) := by
    rw [← SSet.yonedaEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply]
    change (arrowSquareUncurry σ₀ σ₁ hdiag).app (op ⦋1⦌)
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = Q.δ (0 : Fin 3) σ₀
    rw [arrowSquareUncurry_eval]
    have hpos : ∀ k : Fin 2,
        (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom k ≤
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).toOrderHom k := by
      intro k
      change ((SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom k).val ≤ 1
      have hk := ((SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom k).isLt
      change _ < 2 at hk
      omega
    rw [ite_true_local hpos]
    have hmap : shuffle2Map
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        SimplexCategory.δ (0 : Fin 3) := by
      ext k; fin_cases k <;> rfl
    rw [hmap]
    rfl
  rw [hev, Equiv.apply_symm_apply]

private def shuffle3Map {m : ℕ}
    (a : (Δ[1] : SSet.{u}) _⦋m⦌) (b : (Δ[2] : SSet.{u}) _⦋m⦌) :
    ⦋m⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦
    ⟨(SSet.stdSimplex.objEquiv a).toOrderHom k + (SSet.stdSimplex.objEquiv b).toOrderHom k,
      by
        have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
        have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 3 :=
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
        change _ < 4; omega⟩,
    fun _ _ h ↦ by
      exact Nat.add_le_add ((SSet.stdSimplex.objEquiv a).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv b).toOrderHom.monotone h)⟩

private lemma shuffle3_trichotomy {m : ℕ}
    (a : (Δ[1] : SSet.{u}) _⦋m⦌) (b : (Δ[2] : SSet.{u}) _⦋m⦌) :
    (∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
        (SSet.stdSimplex.objEquiv b).toOrderHom k = 0) ∨
    (∀ k, ((SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ 1) ∧
        ((SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          1 ≤ ((SSet.stdSimplex.objEquiv b).toOrderHom k).val)) ∨
    (∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
        (SSet.stdSimplex.objEquiv b).toOrderHom k = 2) := by
  by_cases h0 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
      (SSet.stdSimplex.objEquiv b).toOrderHom k = 0
  · exact Or.inl h0
  · by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
        (SSet.stdSimplex.objEquiv b).toOrderHom k = 2
    · exact Or.inr (Or.inr h2)
    · right; left
      push Not at h0 h2
      rcases h0 with ⟨k₀, ha₀, hb₀⟩
      rcases h2 with ⟨k₁, ha₁, hb₁⟩
      have hlt : k₀ < k₁ := by
        by_contra hle
        have hle' : k₁ ≤ k₀ := not_lt.mp hle
        have := (SSet.stdSimplex.objEquiv a).toOrderHom.monotone hle'
        rw [ha₁, ha₀] at this
        exact absurd this (by decide)
      intro k
      constructor
      · intro hak
        have hkk1 : k ≤ k₁ := by
          by_contra hgt
          have hle' : k₁ ≤ k := le_of_not_ge hgt
          have := (SSet.stdSimplex.objEquiv a).toOrderHom.monotone hle'
          rw [ha₁, hak] at this
          exact absurd this (by decide)
        have hble := (SSet.stdSimplex.objEquiv b).toOrderHom.monotone hkk1
        change ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val at hble
        have hb1lt : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val < 3 :=
          ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).isLt
        have hb1ne : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val ≠ 2 :=
          fun hv ↦ hb₁ (Fin.ext hv)
        omega
      · intro hak
        have hk0k : k₀ ≤ k := by
          by_contra hgt
          have hle' : k ≤ k₀ := le_of_not_ge hgt
          have := (SSet.stdSimplex.objEquiv a).toOrderHom.monotone hle'
          rw [hak, ha₀] at this
          exact absurd this (by decide)
        have hble := (SSet.stdSimplex.objEquiv b).toOrderHom.monotone hk0k
        change ((SSet.stdSimplex.objEquiv b).toOrderHom k₀).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val at hble
        have hb0ne : ((SSet.stdSimplex.objEquiv b).toOrderHom k₀).val ≠ 0 :=
          fun hv ↦ hb₀ (Fin.ext hv)
        omega

private lemma arrowPrism_overlap01 {Q : SSet.{u}}
    {T₀ T₁ : Q _⦋3⦌} (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    {m : ℕ} (a : (Δ[1] : SSet.{u}) _⦋m⦌) (b : (Δ[2] : SSet.{u}) _⦋m⦌)
    (hc0 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
        (SSet.stdSimplex.objEquiv b).toOrderHom k = 0)
    (hc1 : ∀ k, ((SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ 1) ∧
        ((SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          1 ≤ ((SSet.stdSimplex.objEquiv b).toOrderHom k).val)) :
    Q.map (shuffle3Map a b).op T₀ = Q.map (shuffle3Map a b).op T₁ := by
  let g : ⦋m⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨fun k ↦
    if ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 then (0 : Fin 3)
    else if ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1 then (1 : Fin 3)
    else (2 : Fin 3),
    fun k₁ k₂ hle ↦ by
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val :=
        (SSet.stdSimplex.objEquiv a).toOrderHom.monotone hle
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).val :=
        (SSet.stdSimplex.objEquiv b).toOrderHom.monotone hle
      have ha1lt : ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).isLt
      have hb1lt : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val < 3 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).isLt
      dsimp only
      by_cases ha1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val = 0
      · rw [ite_true_local ha1]; exact Fin.zero_le _
      · rw [ite_false_local ha1]
        have ha2 : ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val ≠ 0 := by omega
        rw [ite_false_local ha2]
        by_cases hb1 : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val = 1
        · rw [ite_true_local hb1]
          split_ifs <;> decide
        · rw [ite_false_local hb1]
          have ha1eq : (SSet.stdSimplex.objEquiv a).toOrderHom k₁ = 1 :=
            Fin.ext (by change ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val = 1; omega)
          have hge := (hc1 k₁).2 ha1eq
          have hb2ne : ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).val ≠ 1 := by omega
          rw [ite_false_local hb2ne]⟩
  have hfac : shuffle3Map a b = g ≫ SimplexCategory.δ (1 : Fin 4) := by
    ext k
    have halt : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
    have hblt : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 3 :=
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val =
      (Fin.succAbove (1 : Fin 4)
        (if ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 then (0 : Fin 3)
        else if ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1 then (1 : Fin 3)
        else (2 : Fin 3))).val
    split_ifs with ha0 hb1
    · have hb0 : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 :=
        congrArg Fin.val (hc0 k (Fin.ext ha0))
      rw [ha0, hb0]; rfl
    · have ha1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 := by omega
      rw [ha1, hb1]; rfl
    · have ha1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 := by omega
      have hge := (hc1 k).2 (Fin.ext ha1)
      have hb2 : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 2 := by omega
      rw [ha1, hb2]; rfl
  rw [hfac, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg (Q.map g.op) h01

private lemma arrowPrism_overlap12 {Q : SSet.{u}}
    {T₁ T₂ : Q _⦋3⦌} (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂)
    {m : ℕ} (a : (Δ[1] : SSet.{u}) _⦋m⦌) (b : (Δ[2] : SSet.{u}) _⦋m⦌)
    (hc2 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
        (SSet.stdSimplex.objEquiv b).toOrderHom k = 2)
    (hc1 : ∀ k, ((SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ 1) ∧
        ((SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          1 ≤ ((SSet.stdSimplex.objEquiv b).toOrderHom k).val)) :
    Q.map (shuffle3Map a b).op T₁ = Q.map (shuffle3Map a b).op T₂ := by
  let g : ⦋m⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨fun k ↦
    if ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 then (2 : Fin 3)
    else if ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 then (0 : Fin 3)
    else (1 : Fin 3),
    fun k₁ k₂ hle ↦ by
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val :=
        (SSet.stdSimplex.objEquiv a).toOrderHom.monotone hle
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).val :=
        (SSet.stdSimplex.objEquiv b).toOrderHom.monotone hle
      have ha2lt : ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).isLt
      dsimp only
      by_cases ha2 : ((SSet.stdSimplex.objEquiv a).toOrderHom k₂).val = 1
      · rw [ite_true_local ha2]; exact Fin.le_last _
      · rw [ite_false_local ha2]
        have ha1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k₁).val ≠ 1 := by omega
        rw [ite_false_local ha1]
        by_cases hb1 : ((SSet.stdSimplex.objEquiv b).toOrderHom k₁).val = 0
        · rw [ite_true_local hb1]; exact Fin.zero_le _
        · rw [ite_false_local hb1]
          have hb2ne : ((SSet.stdSimplex.objEquiv b).toOrderHom k₂).val ≠ 0 := by omega
          rw [ite_false_local hb2ne]⟩
  have hfac : shuffle3Map a b = g ≫ SimplexCategory.δ (2 : Fin 4) := by
    ext k
    have halt : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val =
      (Fin.succAbove (2 : Fin 4)
        (if ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 then (2 : Fin 3)
        else if ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 then (0 : Fin 3)
        else (1 : Fin 3))).val
    split_ifs with ha1 hb0
    · have hb2 : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 2 :=
        congrArg Fin.val (hc2 k (Fin.ext ha1))
      rw [ha1, hb2]; rfl
    · have ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := by omega
      rw [ha0, hb0]; rfl
    · have ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := by omega
      have hle := (hc1 k).1 (Fin.ext ha0)
      have hb1 : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1 := by omega
      rw [ha0, hb1]; rfl
  rw [hfac, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg (Q.map g.op) h12

/-- Explicit 3-shuffle prism morphism `Δ[1] ⊗ Δ[2] ⟶ Q` assembled from three 3-simplices
`T₀, T₁, T₂ : Q _⦋3⦌` glued along `Q.δ 1 T₀ = Q.δ 1 T₁` and `Q.δ 2 T₁ = Q.δ 2 T₂`. -/
def arrowPrismUncurry {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u})) ⟶ Q where
  app U := ↾fun p ↦ by
    classical
    let a : (Δ[1] : SSet.{u}) _⦋U.unop.len⦌ := p.1
    let b : (Δ[2] : SSet.{u}) _⦋U.unop.len⦌ := p.2
    exact
      if ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          (SSet.stdSimplex.objEquiv b).toOrderHom k = 0
      then Q.map (shuffle3Map a b).op T₀
      else if ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          (SSet.stdSimplex.objEquiv b).toOrderHom k = 2
      then Q.map (shuffle3Map a b).op T₂
      else Q.map (shuffle3Map a b).op T₁
  naturality U V f := by
    ext ⟨a, b⟩
    classical
    let a' : (Δ[1] : SSet.{u}) _⦋V.unop.len⦌ := (Δ[1] : SSet.{u}).map f a
    let b' : (Δ[2] : SSet.{u}) _⦋V.unop.len⦌ := (Δ[2] : SSet.{u}).map f b
    have hcomp : f.unop ≫ shuffle3Map a b = shuffle3Map a' b' := by
      ext k; rfl
    have hmap : ∀ T : Q _⦋3⦌,
        Q.map f (Q.map (shuffle3Map a b).op T) = Q.map (shuffle3Map a' b').op T := fun T ↦ by
      rw [← Functor.map_comp_apply]
      rw [show (shuffle3Map a b).op ≫ f = (f.unop ≫ shuffle3Map a b).op from rfl, hcomp]
    change
      (if ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k = 0 →
            (SSet.stdSimplex.objEquiv b').toOrderHom k = 0
        then Q.map (shuffle3Map a' b').op T₀
        else if ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k = 1 →
            (SSet.stdSimplex.objEquiv b').toOrderHom k = 2
        then Q.map (shuffle3Map a' b').op T₂
        else Q.map (shuffle3Map a' b').op T₁) =
      Q.map f
        (if ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
            (SSet.stdSimplex.objEquiv b).toOrderHom k = 0
          then Q.map (shuffle3Map a b).op T₀
          else if ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
            (SSet.stdSimplex.objEquiv b).toOrderHom k = 2
          then Q.map (shuffle3Map a b).op T₂
          else Q.map (shuffle3Map a b).op T₁)
    by_cases h0 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
        (SSet.stdSimplex.objEquiv b).toOrderHom k = 0
    · have h0' : ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k = 0 →
          (SSet.stdSimplex.objEquiv b').toOrderHom k = 0 :=
        fun k hk ↦ h0 (f.unop.toOrderHom k) hk
      rw [ite_true_local h0', ite_true_local h0, hmap]
    · rw [ite_false_local h0]
      by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          (SSet.stdSimplex.objEquiv b).toOrderHom k = 2
      · have h2' : ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k = 1 →
            (SSet.stdSimplex.objEquiv b').toOrderHom k = 2 :=
          fun k hk ↦ h2 (f.unop.toOrderHom k) hk
        rw [ite_true_local h2, hmap]
        by_cases h0' : ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k = 0 →
            (SSet.stdSimplex.objEquiv b').toOrderHom k = 0
        · rw [ite_true_local h0']
          have hc1' : ∀ k, ((SSet.stdSimplex.objEquiv a').toOrderHom k = 0 →
                ((SSet.stdSimplex.objEquiv b').toOrderHom k).val ≤ 1) ∧
              ((SSet.stdSimplex.objEquiv a').toOrderHom k = 1 →
                1 ≤ ((SSet.stdSimplex.objEquiv b').toOrderHom k).val) := fun k ↦
            ⟨fun hk ↦ by rw [h0' k hk]; decide, fun hk ↦ by rw [h2' k hk]; decide⟩
          exact (arrowPrism_overlap01 h01 a' b' h0' hc1').trans
            (arrowPrism_overlap12 h12 a' b' h2' hc1')
        · rw [ite_false_local h0', ite_true_local h2']
      · rw [ite_false_local h2, hmap]
        have hc1 : ∀ k, ((SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
              ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ 1) ∧
            ((SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
              1 ≤ ((SSet.stdSimplex.objEquiv b).toOrderHom k).val) :=
          ((shuffle3_trichotomy a b).resolve_left h0).resolve_right h2
        have hc1' : ∀ k, ((SSet.stdSimplex.objEquiv a').toOrderHom k = 0 →
              ((SSet.stdSimplex.objEquiv b').toOrderHom k).val ≤ 1) ∧
            ((SSet.stdSimplex.objEquiv a').toOrderHom k = 1 →
              1 ≤ ((SSet.stdSimplex.objEquiv b').toOrderHom k).val) :=
          fun k ↦ hc1 (f.unop.toOrderHom k)
        by_cases h0' : ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k = 0 →
            (SSet.stdSimplex.objEquiv b').toOrderHom k = 0
        · rw [ite_true_local h0']
          exact arrowPrism_overlap01 h01 a' b' h0' hc1'
        · rw [ite_false_local h0']
          by_cases h2' : ∀ k, (SSet.stdSimplex.objEquiv a').toOrderHom k = 1 →
              (SSet.stdSimplex.objEquiv b').toOrderHom k = 2
          · rw [ite_true_local h2']
            exact (arrowPrism_overlap12 h12 a' b' h2' hc1').symm
          · rw [ite_false_local h2']

/-- Curried 3-shuffle prism `Δ[2] ⟶ Fun(Δ[1], Q)`. -/
def arrowPrismMap {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂) :
    (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  MonoidalClosed.curry (arrowPrismUncurry T₀ T₁ T₂ h01 h12)

private lemma arrowPrismUncurry_eval {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂)
    {m : ℕ} (a : (Δ[1] : SSet.{u}) _⦋m⦌) (b : (Δ[2] : SSet.{u}) _⦋m⦌) :
    (arrowPrismUncurry T₀ T₁ T₂ h01 h12).app (op ⦋m⦌) (a, b) =
      if ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          (SSet.stdSimplex.objEquiv b).toOrderHom k = 0
      then Q.map (shuffle3Map a b).op T₀
      else if ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          (SSet.stdSimplex.objEquiv b).toOrderHom k = 2
      then Q.map (shuffle3Map a b).op T₂
      else Q.map (shuffle3Map a b).op T₁ := by
  classical
  rfl

/-- The `d₂` face of `arrowPrismMap T₀ T₁ T₂` is `arrowSquareMap (Q.δ 3 T₀) (Q.δ 3 T₁)`. -/
theorem arrowPrismMap_d2 {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).δ (2 : Fin 3)
      (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
    SSet.yonedaEquiv (arrowSquareMap (Q.δ (3 : Fin 4) T₀) (Q.δ (3 : Fin 4) T₁) (by
      change Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (3 : Fin 4)).op T₀) =
        Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (3 : Fin 4)).op T₁)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
      have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) =
          SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) := by
        ext k; fin_cases k <;> rfl
      rw [h, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg (Q.map (SimplexCategory.δ (2 : Fin 3)).op) h01)) := by
  have hδ : ((ihom (Δ[1] : SSet.{u})).obj Q).δ (2 : Fin 3)
      (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ arrowPrismMap T₀ T₁ T₂ h01 h12) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [hδ]
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold arrowPrismMap arrowSquareMap
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (arrowPrismUncurry T₀ T₁ T₂ h01 h12).app (op ⦋U.unop.len⦌)
      (a, (SSet.stdSimplex.δ (2 : Fin 3)).app (op ⦋U.unop.len⦌) b) =
    (arrowSquareUncurry (Q.δ (3 : Fin 4) T₀) (Q.δ (3 : Fin 4) T₁) _).app (op ⦋U.unop.len⦌) (a, b)
  rw [arrowPrismUncurry_eval, arrowSquareUncurry_eval]
  let b2 : (Δ[2] : SSet.{u}) _⦋U.unop.len⦌ :=
    (SSet.stdSimplex.δ (2 : Fin 3)).app (op ⦋U.unop.len⦌) b
  have hb2val : ∀ k, ((SSet.stdSimplex.objEquiv b2).toOrderHom k).val =
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := fun k ↦ by
    have hk : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
    change (Fin.succAbove (2 : Fin 3) ((SSet.stdSimplex.objEquiv b).toOrderHom k)).val = _
    have hlt : ((SSet.stdSimplex.objEquiv b).toOrderHom k).castSucc < (2 : Fin 3) := hk
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  have hfac : shuffle3Map a b2 = shuffle2Map a b ≫ SimplexCategory.δ (3 : Fin 4) := by
    ext k
    have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
    have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b2).toOrderHom k).val =
      (Fin.succAbove (3 : Fin 4) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val
    rw [hb2val k]
    have hlt : (⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩ : Fin 3).castSucc < (3 : Fin 4) := by
      change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 3
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  have hcond :
      (∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          (SSet.stdSimplex.objEquiv b2).toOrderHom k = 0) ↔
      (∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
          (SSet.stdSimplex.objEquiv a).toOrderHom k) := by
    constructor
    · intro h k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      by_cases ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0
      · have : ((SSet.stdSimplex.objEquiv b2).toOrderHom k).val = 0 :=
          congrArg Fin.val (h k (Fin.ext ha0))
        rw [hb2val k] at this
        change ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ _
        omega
      · change ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ _
        omega
    · intro h k ha0
      have hle : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val := h k
      have ha0v : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := congrArg Fin.val ha0
      apply Fin.ext
      rw [hb2val k]
      change _ = 0; omega
  by_cases h : ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
      (SSet.stdSimplex.objEquiv a).toOrderHom k
  · rw [ite_true_local (hcond.mpr h), ite_true_local h, hfac, op_comp, Functor.map_comp_apply]
    rfl
  · rw [ite_false_local (fun h' ↦ h (hcond.mp h')), ite_false_local h]
    have hle : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k ≤
        (SSet.stdSimplex.objEquiv b).toOrderHom k :=
      (shuffle2_dichotomy a b).resolve_left h
    have hc1 : ∀ k, ((SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          ((SSet.stdSimplex.objEquiv b2).toOrderHom k).val ≤ 1) ∧
        ((SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          1 ≤ ((SSet.stdSimplex.objEquiv b2).toOrderHom k).val) := fun k ↦ by
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      have hlek : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := hle k
      constructor
      · intro _; rw [hb2val k]; omega
      · intro ha1; rw [hb2val k]
        have : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 := congrArg Fin.val ha1
        omega
    by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
        (SSet.stdSimplex.objEquiv b2).toOrderHom k = 2
    · rw [ite_true_local h2,
        ← arrowPrism_overlap12 h12 a b2 h2 hc1, hfac, op_comp, Functor.map_comp_apply]
      rfl
    · rw [ite_false_local h2, hfac, op_comp, Functor.map_comp_apply]
      rfl

/-- The `d₁` face of `arrowPrismMap T₀ T₁ T₂` is `arrowSquareMap (Q.δ 2 T₀) (Q.δ 1 T₂)`. -/
theorem arrowPrismMap_d1 {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 3)
      (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
    SSet.yonedaEquiv (arrowSquareMap (Q.δ (2 : Fin 4) T₀) (Q.δ (1 : Fin 4) T₂) (by
      have hA : Q.δ (1 : Fin 3) (Q.δ (2 : Fin 4) T₀) = Q.δ (1 : Fin 3) (Q.δ (1 : Fin 4) T₀) := by
        change Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (2 : Fin 4)).op T₀) =
          Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (1 : Fin 4)).op T₀)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) =
            SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) := by
          ext k; fin_cases k <;> rfl
        rw [h]
      have hB : Q.δ (1 : Fin 3) (Q.δ (1 : Fin 4) T₁) = Q.δ (1 : Fin 3) (Q.δ (2 : Fin 4) T₁) := by
        change Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (1 : Fin 4)).op T₁) =
          Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (2 : Fin 4)).op T₁)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
            SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) := by
          ext k; fin_cases k <;> rfl
        rw [h]
      have hC : Q.δ (1 : Fin 3) (Q.δ (2 : Fin 4) T₂) = Q.δ (1 : Fin 3) (Q.δ (1 : Fin 4) T₂) := by
        change Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (2 : Fin 4)).op T₂) =
          Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (1 : Fin 4)).op T₂)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) =
            SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) := by
          ext k; fin_cases k <;> rfl
        rw [h]
      rw [hA, h01, hB, h12, hC])) := by
  have hδ : ((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 3)
      (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ arrowPrismMap T₀ T₁ T₂ h01 h12) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [hδ]
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold arrowPrismMap arrowSquareMap
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (arrowPrismUncurry T₀ T₁ T₂ h01 h12).app (op ⦋U.unop.len⦌)
      (a, (SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋U.unop.len⦌) b) =
    (arrowSquareUncurry (Q.δ (2 : Fin 4) T₀) (Q.δ (1 : Fin 4) T₂) _).app (op ⦋U.unop.len⦌) (a, b)
  rw [arrowPrismUncurry_eval, arrowSquareUncurry_eval]
  let b1 : (Δ[2] : SSet.{u}) _⦋U.unop.len⦌ :=
    (SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋U.unop.len⦌) b
  have hb1val : ∀ k, ((SSet.stdSimplex.objEquiv b1).toOrderHom k).val =
      2 * ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := fun k ↦ by
    change (Fin.succAbove (1 : Fin 3) ((SSet.stdSimplex.objEquiv b).toOrderHom k)).val = _
    generalize hx : (SSet.stdSimplex.objEquiv b).toOrderHom k = x
    fin_cases x <;> rfl
  have hcond0 :
      (∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          (SSet.stdSimplex.objEquiv b1).toOrderHom k = 0) ↔
      (∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
          (SSet.stdSimplex.objEquiv a).toOrderHom k) := by
    constructor
    · intro h k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      by_cases ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0
      · have : ((SSet.stdSimplex.objEquiv b1).toOrderHom k).val = 0 :=
          congrArg Fin.val (h k (Fin.ext ha0))
        rw [hb1val k] at this
        change ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ _; omega
      · change ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ _; omega
    · intro h k ha0
      have hle : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val := h k
      have ha0v : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 :=
        congrArg Fin.val ha0
      have hzero : ((SSet.stdSimplex.objEquiv b1).toOrderHom k).val = 0 := by
        rw [hb1val k]; omega
      exact Fin.ext hzero
  by_cases h : ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
      (SSet.stdSimplex.objEquiv a).toOrderHom k
  · rw [ite_true_local (hcond0.mpr h), ite_true_local h]
    have hfac : shuffle3Map a b1 = shuffle2Map a b ≫ SimplexCategory.δ (2 : Fin 4) := by
      ext k
      have hlek : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val := h k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
          ((SSet.stdSimplex.objEquiv b1).toOrderHom k).val =
        (Fin.succAbove (2 : Fin 4) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val
      rw [hb1val k]
      rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha' | ha' <;>
      rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb' | hb' <;>
      simp only [ha', hb'] <;> first | omega | rfl
    rw [hfac, op_comp, Functor.map_comp_apply]; rfl
  · rw [ite_false_local (fun h' ↦ h (hcond0.mp h')), ite_false_local h]
    have hle : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k ≤
        (SSet.stdSimplex.objEquiv b).toOrderHom k :=
      (shuffle2_dichotomy a b).resolve_left h
    have h2 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
        (SSet.stdSimplex.objEquiv b1).toOrderHom k = 2 := fun k ha1 ↦ by
      have hlek : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := hle k
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      have ha1v : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 := congrArg Fin.val ha1
      have htwo : ((SSet.stdSimplex.objEquiv b1).toOrderHom k).val = 2 := by
        rw [hb1val k]; omega
      exact Fin.ext htwo
    rw [ite_true_local h2]
    have hfac : shuffle3Map a b1 = shuffle2Map a b ≫ SimplexCategory.δ (1 : Fin 4) := by
      ext k
      have hlek : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := hle k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
          ((SSet.stdSimplex.objEquiv b1).toOrderHom k).val =
        (Fin.succAbove (1 : Fin 4) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val
      rw [hb1val k]
      rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha' | ha' <;>
      rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb' | hb' <;>
      simp only [ha', hb'] <;> first | omega | rfl
    rw [hfac, op_comp, Functor.map_comp_apply]; rfl

/-- The `d₀` face of `arrowPrismMap T₀ T₁ T₂` is `arrowSquareMap (Q.δ 0 T₁) (Q.δ 0 T₂)`. -/
theorem arrowPrismMap_d0 {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 3)
      (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
    SSet.yonedaEquiv (arrowSquareMap (Q.δ (0 : Fin 4) T₁) (Q.δ (0 : Fin 4) T₂) (by
      change Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (0 : Fin 4)).op T₁) =
        Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.δ (0 : Fin 4)).op T₂)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
      have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
          SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4) := by
        ext k; fin_cases k <;> rfl
      rw [h, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg (Q.map (SimplexCategory.δ (0 : Fin 3)).op) h12)) := by
  have hδ : ((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 3)
      (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ arrowPrismMap T₀ T₁ T₂ h01 h12) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [hδ]
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold arrowPrismMap arrowSquareMap
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (arrowPrismUncurry T₀ T₁ T₂ h01 h12).app (op ⦋U.unop.len⦌)
      (a, (SSet.stdSimplex.δ (0 : Fin 3)).app (op ⦋U.unop.len⦌) b) =
    (arrowSquareUncurry (Q.δ (0 : Fin 4) T₁) (Q.δ (0 : Fin 4) T₂) _).app (op ⦋U.unop.len⦌) (a, b)
  rw [arrowPrismUncurry_eval, arrowSquareUncurry_eval]
  let b0 : (Δ[2] : SSet.{u}) _⦋U.unop.len⦌ :=
    (SSet.stdSimplex.δ (0 : Fin 3)).app (op ⦋U.unop.len⦌) b
  have hb0val : ∀ k, ((SSet.stdSimplex.objEquiv b0).toOrderHom k).val =
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).val + 1 := fun k ↦ by
    change (Fin.succAbove (0 : Fin 3) ((SSet.stdSimplex.objEquiv b).toOrderHom k)).val = _
    generalize hx : (SSet.stdSimplex.objEquiv b).toOrderHom k = x
    fin_cases x <;> rfl
  have hfac : shuffle3Map a b0 = shuffle2Map a b ≫ SimplexCategory.δ (0 : Fin 4) := by
    ext k
    have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
    have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b0).toOrderHom k).val =
      (Fin.succAbove (0 : Fin 4) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val
    rw [hb0val k]
    change _ = (((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).val) + 1
    omega
  have hcond2 :
      (∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          (SSet.stdSimplex.objEquiv b0).toOrderHom k = 2) ↔
      (∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k ≤
          (SSet.stdSimplex.objEquiv b).toOrderHom k) := by
    constructor
    · intro h k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      by_cases ha1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1
      · have : ((SSet.stdSimplex.objEquiv b0).toOrderHom k).val = 2 :=
          congrArg Fin.val (h k (Fin.ext ha1))
        rw [hb0val k] at this
        change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤ _; omega
      · change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤ _; omega
    · intro h k ha1
      have hle : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := h k
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      have ha1v : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 := by
        have := congrArg Fin.val ha1; exact this
      have htwo : ((SSet.stdSimplex.objEquiv b0).toOrderHom k).val = 2 := by
        rw [hb0val k]; omega
      exact Fin.ext htwo
  by_cases h : ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
      (SSet.stdSimplex.objEquiv a).toOrderHom k
  · rw [ite_true_local h]
    have hc1 : ∀ k, ((SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
          ((SSet.stdSimplex.objEquiv b0).toOrderHom k).val ≤ 1) ∧
        ((SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          1 ≤ ((SSet.stdSimplex.objEquiv b0).toOrderHom k).val) := fun k ↦ by
      have hlek : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val := h k
      constructor
      · intro ha0; rw [hb0val k]
        have : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := congrArg Fin.val ha0
        omega
      · intro _; rw [hb0val k]; omega
    by_cases h0 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
        (SSet.stdSimplex.objEquiv b0).toOrderHom k = 0
    · rw [ite_true_local h0,
        arrowPrism_overlap01 h01 a b0 h0 hc1, hfac, op_comp, Functor.map_comp_apply]
      rfl
    · rw [ite_false_local h0]
      by_cases h2 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
          (SSet.stdSimplex.objEquiv b0).toOrderHom k = 2
      · rw [ite_true_local h2,
          ← arrowPrism_overlap12 h12 a b0 h2 hc1, hfac, op_comp, Functor.map_comp_apply]
        rfl
      · rw [ite_false_local h2, hfac, op_comp, Functor.map_comp_apply]
        rfl
  · rw [ite_false_local h]
    have hle : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k ≤
        (SSet.stdSimplex.objEquiv b).toOrderHom k :=
      (shuffle2_dichotomy a b).resolve_left h
    have h2 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 →
        (SSet.stdSimplex.objEquiv b0).toOrderHom k = 2 := hcond2.mpr hle
    have hnot0 : ¬ ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 0 →
        (SSet.stdSimplex.objEquiv b0).toOrderHom k = 0 := by
      intro h0
      apply h; intro k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      by_cases ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0
      · have : ((SSet.stdSimplex.objEquiv b0).toOrderHom k).val = 0 :=
          congrArg Fin.val (h0 k (Fin.ext ha0))
        rw [hb0val k] at this; omega
      · change ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤ _; omega
    rw [ite_false_local hnot0, ite_true_local h2, hfac, op_comp, Functor.map_comp_apply]
    rfl

/-- Evaluating `arrowPrismMap T₀ T₁ T₂` at target vertex `1` (`δ 0`) yields `Q.δ 0 T₀`. -/
theorem arrowPrismMap_eval1 {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋2⦌)
        (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
      Q.δ (0 : Fin 4) T₀ := by
  rw [← SSet.yonedaEquiv_comp]
  have hev : arrowPrismMap T₀ T₁ T₂ h01 h12 ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      SSet.yonedaEquiv.symm (Q.δ (0 : Fin 4) T₀) := by
    rw [← SSet.yonedaEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply]
    change (arrowPrismUncurry T₀ T₁ T₂ h01 h12).app (op ⦋2⦌)
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = Q.δ (0 : Fin 4) T₀
    rw [arrowPrismUncurry_eval]
    have h0 : ∀ k : Fin 3,
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).toOrderHom k = 0 →
        (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋2⦌))).toOrderHom k = 0 := by
      intro k hk
      change (1 : Fin 2) = (0 : Fin 2) at hk
      exact absurd hk (by decide)
    rw [ite_true_local h0]
    have hmap : shuffle3Map
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋2⦌)) =
        SimplexCategory.δ (0 : Fin 4) := by
      ext k; fin_cases k <;> rfl
    rw [hmap]; rfl
  rw [hev, Equiv.apply_symm_apply]

/-- Evaluating `arrowPrismMap T₀ T₁ T₂` at source vertex `0` (`δ 1`) yields `Q.δ 3 T₂`. -/
theorem arrowPrismMap_eval0 {Q : SSet.{u}}
    (T₀ T₁ T₂ : Q _⦋3⦌)
    (h01 : Q.δ (1 : Fin 4) T₀ = Q.δ (1 : Fin 4) T₁)
    (h12 : Q.δ (2 : Fin 4) T₁ = Q.δ (2 : Fin 4) T₂) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋2⦌)
        (SSet.yonedaEquiv (arrowPrismMap T₀ T₁ T₂ h01 h12)) =
      Q.δ (3 : Fin 4) T₂ := by
  rw [← SSet.yonedaEquiv_comp]
  have hev : arrowPrismMap T₀ T₁ T₂ h01 h12 ≫
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      SSet.yonedaEquiv.symm (Q.δ (3 : Fin 4) T₂) := by
    rw [← SSet.yonedaEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply]
    change (arrowPrismUncurry T₀ T₁ T₂ h01 h12).app (op ⦋2⦌)
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = Q.δ (3 : Fin 4) T₂
    rw [arrowPrismUncurry_eval]
    have hnot0 : ¬ ∀ k : Fin 3,
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).toOrderHom k = 0 →
        (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋2⦌))).toOrderHom k = 0 := by
      intro h
      have h1 := h 1 rfl
      change (1 : Fin 3) = (0 : Fin 3) at h1
      exact absurd h1 (by decide)
    have h2 : ∀ k : Fin 3,
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).toOrderHom k = 1 →
        (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋2⦌))).toOrderHom k = 2 := by
      intro k hk
      change (0 : Fin 2) = (1 : Fin 2) at hk
      exact absurd hk (by decide)
    rw [ite_false_local hnot0, ite_true_local h2]
    have hmap : shuffle3Map
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋2⦌)) =
        SimplexCategory.δ (3 : Fin 4) := by
      ext k; fin_cases k <;> rfl
    rw [hmap]; rfl
  rw [hev, Equiv.apply_symm_apply]

/-- Every 0-simplex of `Fun(Δ[1], Q)` is of the form `arrowVertexOfEdge f`. -/
theorem arrowVertexOfEdge_surj {Q : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌) :
    ∃ f : Q _⦋1⦌, arrowVertexOfEdge f = v := by
  refine ⟨SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm v)), ?_⟩
  unfold arrowVertexOfEdge
  rw [Equiv.symm_apply_apply, MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]

/-- The `d₁` (source) face of `arrowSquareMap σ₀ σ₁ hdiag` is `arrowVertexOfEdge (Q.δ 2 σ₀)`. -/
theorem arrowSquareMap_src {Q : SSet.{u}}
    (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 2)
      (SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag)) =
    arrowVertexOfEdge (Q.δ (2 : Fin 3) σ₀) := by
  have hδ : ((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 2)
      (SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ arrowSquareMap σ₀ σ₁ hdiag) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [hδ]
  let δ1 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)))
  have hδ1 : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ arrowSquareMap σ₀ σ₁ hdiag) =
      SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q) (δ1 ≫ arrowSquareMap σ₀ σ₁ hdiag) := by
    rw [SSet.yonedaEquiv_comp]
    change (arrowSquareMap σ₀ σ₁ hdiag).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) =
      (arrowSquareMap σ₀ σ₁ hdiag).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).unitHomEquiv δ1)
    rw [Equiv.apply_symm_apply]
  rw [hδ1]
  unfold arrowVertexOfEdge
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold arrowSquareMap MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (arrowSquareUncurry σ₀ σ₁ hdiag).app (op ⦋U.unop.len⦌)
      (a, δ1.app (op ⦋U.unop.len⦌) b) =
    (SSet.yonedaEquiv.symm (Q.δ (2 : Fin 3) σ₀)).app (op ⦋U.unop.len⦌) a
  rw [arrowSquareUncurry_eval]
  have hb0 : ∀ k, (SSet.stdSimplex.objEquiv
      (δ1.app (op ⦋U.unop.len⦌) b)).toOrderHom k = 0 := fun k ↦ by
    have hb_eq : δ1.app (op ⦋U.unop.len⦌) b =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) := by
      have hnat := NatTrans.naturality_apply δ1 (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
        (PUnit.unit : (𝟙_ SSet.{u}) _⦋0⦌)
      have hconst : (𝟙_ SSet.{u}).map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op PUnit.unit = b :=
        by cases b; rfl
      rw [hconst] at hnat
      rw [hnat]
      congr 1
      exact Equiv.apply_symm_apply ((Δ[1] : SSet.{u}).unitHomEquiv) _
    rw [hb_eq]; rfl
  have hle : ∀ k, (SSet.stdSimplex.objEquiv
      (δ1.app (op ⦋U.unop.len⦌) b)).toOrderHom k ≤
      (SSet.stdSimplex.objEquiv a).toOrderHom k := fun k ↦ by
    rw [hb0 k]; exact Fin.zero_le _
  rw [ite_true_local hle]
  have hfac : shuffle2Map a (δ1.app (op ⦋U.unop.len⦌) b) =
      SSet.stdSimplex.objEquiv a ≫ SimplexCategory.δ (2 : Fin 3) := by
    ext k
    have hbk : ((SSet.stdSimplex.objEquiv
        (δ1.app (op ⦋U.unop.len⦌) b)).toOrderHom k).val = 0 :=
      congrArg Fin.val (hb0 k)
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv
          (δ1.app (op ⦋U.unop.len⦌) b)).toOrderHom k).val =
      (Fin.succAbove (2 : Fin 3) ((SSet.stdSimplex.objEquiv a).toOrderHom k)).val
    rw [hbk]
    generalize hx : (SSet.stdSimplex.objEquiv a).toOrderHom k = x
    fin_cases x <;> rfl
  rw [hfac, op_comp, Functor.map_comp_apply]
  rfl

/-- The `d₀` (target) face of `arrowSquareMap σ₀ σ₁ hdiag` is `arrowVertexOfEdge (Q.δ 0 σ₁)`. -/
theorem arrowSquareMap_tgt {Q : SSet.{u}}
    (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 2)
      (SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag)) =
    arrowVertexOfEdge (Q.δ (0 : Fin 3) σ₁) := by
  have hδ : ((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 2)
      (SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag)) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ arrowSquareMap σ₀ σ₁ hdiag) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [hδ]
  let δ0 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)))
  have hδ0 : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ arrowSquareMap σ₀ σ₁ hdiag) =
      SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q) (δ0 ≫ arrowSquareMap σ₀ σ₁ hdiag) := by
    rw [SSet.yonedaEquiv_comp]
    change (arrowSquareMap σ₀ σ₁ hdiag).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) =
      (arrowSquareMap σ₀ σ₁ hdiag).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).unitHomEquiv δ0)
    rw [Equiv.apply_symm_apply]
  rw [hδ0]
  unfold arrowVertexOfEdge
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold arrowSquareMap MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (arrowSquareUncurry σ₀ σ₁ hdiag).app (op ⦋U.unop.len⦌)
      (a, δ0.app (op ⦋U.unop.len⦌) b) =
    (SSet.yonedaEquiv.symm (Q.δ (0 : Fin 3) σ₁)).app (op ⦋U.unop.len⦌) a
  rw [arrowSquareUncurry_eval]
  have hb1 : ∀ k, (SSet.stdSimplex.objEquiv
      (δ0.app (op ⦋U.unop.len⦌) b)).toOrderHom k = 1 := fun k ↦ by
    have hb_eq : δ0.app (op ⦋U.unop.len⦌) b =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) := by
      have hnat := NatTrans.naturality_apply δ0 (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
        (PUnit.unit : (𝟙_ SSet.{u}) _⦋0⦌)
      have hconst : (𝟙_ SSet.{u}).map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op PUnit.unit = b :=
        by cases b; rfl
      rw [hconst] at hnat
      rw [hnat]
      congr 1
      exact Equiv.apply_symm_apply ((Δ[1] : SSet.{u}).unitHomEquiv) _
    rw [hb_eq]; rfl
  have hfac : shuffle2Map a (δ0.app (op ⦋U.unop.len⦌) b) =
      SSet.stdSimplex.objEquiv a ≫ SimplexCategory.δ (0 : Fin 3) := by
    ext k
    have hbk : ((SSet.stdSimplex.objEquiv
        (δ0.app (op ⦋U.unop.len⦌) b)).toOrderHom k).val = 1 :=
      congrArg Fin.val (hb1 k)
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv
          (δ0.app (op ⦋U.unop.len⦌) b)).toOrderHom k).val =
      (Fin.succAbove (0 : Fin 3) ((SSet.stdSimplex.objEquiv a).toOrderHom k)).val
    rw [hbk]
    generalize hx : (SSet.stdSimplex.objEquiv a).toOrderHom k = x
    fin_cases x <;> rfl
  by_cases h : ∀ k, (SSet.stdSimplex.objEquiv
      (δ0.app (op ⦋U.unop.len⦌) b)).toOrderHom k ≤
      (SSet.stdSimplex.objEquiv a).toOrderHom k
  · rw [ite_true_local h]
    have ha1 : ∀ k, (SSet.stdSimplex.objEquiv a).toOrderHom k = 1 := fun k ↦
      le_antisymm (Fin.le_last _) (by rw [← hb1 k]; exact h k)
    have hfac' : shuffle2Map a (δ0.app (op ⦋U.unop.len⦌) b) =
        (SimplexCategory.const ⦋U.unop.len⦌ ⦋1⦌ 1) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext k
      have h1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1 := congrArg Fin.val (ha1 k)
      have h2 : ((SSet.stdSimplex.objEquiv
          (δ0.app (op ⦋U.unop.len⦌) b)).toOrderHom k).val = 1 :=
        congrArg Fin.val (hb1 k)
      change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
          ((SSet.stdSimplex.objEquiv
            (δ0.app (op ⦋U.unop.len⦌) b)).toOrderHom k).val = 2
      omega
    rw [hfac', op_comp, Functor.map_comp_apply]
    change Q.map _ (Q.δ (1 : Fin 3) σ₀) = _
    rw [hdiag]
    change Q.map (SimplexCategory.const ⦋U.unop.len⦌ ⦋1⦌ 1).op
        (Q.map (SimplexCategory.δ (1 : Fin 3)).op σ₁) = _
    rw [← Functor.map_comp_apply, ← op_comp, ← hfac', hfac, op_comp, Functor.map_comp_apply]
    rfl
  · rw [ite_false_local h, hfac, op_comp, Functor.map_comp_apply]
    rfl

/-- Naturality of `arrowSquareMap` under simplicial maps `f : P ⟶ Q`. -/
theorem arrowSquareMap_map {P Q : SSet.{u}} (f : P ⟶ Q)
    (σ₀ σ₁ : P _⦋2⦌) (hdiag : P.δ (1 : Fin 3) σ₀ = P.δ (1 : Fin 3) σ₁) :
    ((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋1⦌)
      (SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag)) =
    SSet.yonedaEquiv (arrowSquareMap (f.app (op ⦋2⦌) σ₀) (f.app (op ⦋2⦌) σ₁) (by
      change Q.map (SimplexCategory.δ (1 : Fin 3)).op (f.app (op ⦋2⦌) σ₀) =
        Q.map (SimplexCategory.δ (1 : Fin 3)).op (f.app (op ⦋2⦌) σ₁)
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      exact congrArg (f.app (op ⦋1⦌)) hdiag)) := by
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold arrowSquareMap
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change f.app (op ⦋U.unop.len⦌) ((arrowSquareUncurry σ₀ σ₁ hdiag).app (op ⦋U.unop.len⦌) (a, b)) =
    (arrowSquareUncurry (f.app (op ⦋2⦌) σ₀) (f.app (op ⦋2⦌) σ₁) _).app (op ⦋U.unop.len⦌) (a, b)
  rw [arrowSquareUncurry_eval, arrowSquareUncurry_eval]
  split_ifs <;> exact NatTrans.naturality_apply f (shuffle2Map a b).op _

/-- The degenerate edge `σ 0 (arrowVertexOfEdge f)` in `Fun(Δ[1], Q)` is represented by
`arrowSquareMap (Q.σ 1 f) (Q.σ 0 f)`. -/
theorem arrowSquareMap_id {Q : SSet.{u}} (f : Q _⦋1⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).σ (0 : Fin 1) (arrowVertexOfEdge f) =
    SSet.yonedaEquiv (arrowSquareMap (Q.σ (1 : Fin 2) f) (Q.σ (0 : Fin 2) f) (by
      change Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.σ (1 : Fin 2)).op f) =
        Q.map (SimplexCategory.δ (1 : Fin 3)).op (Q.map (SimplexCategory.σ (0 : Fin 2)).op f)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have h1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext k; fin_cases k <;> rfl
      have h0 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext k; fin_cases k <;> rfl
      rw [h1, h0])) := by
  have hσ : ((ihom (Δ[1] : SSet.{u})).obj Q).σ (0 : Fin 1) (arrowVertexOfEdge f) =
      SSet.yonedaEquiv (SSet.stdSimplex.σ (0 : Fin 1) ≫
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
          MonoidalClosed.curry' (SSet.yonedaEquiv.symm f)) := by
    rw [SSet.yonedaEquiv_comp]
    change ((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.σ (0 : Fin 1)).op
      ((MonoidalClosed.curry' (SSet.yonedaEquiv.symm f)).app (op ⦋0⦌) PUnit.unit) = _
    rw [← NatTrans.naturality_apply]
    rfl
  rw [hσ]
  congr 1
  apply MonoidalClosed.uncurry_injective
  unfold arrowSquareMap MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (SSet.yonedaEquiv.symm f).app (op ⦋U.unop.len⦌) a =
    (arrowSquareUncurry (Q.σ (1 : Fin 2) f) (Q.σ (0 : Fin 2) f) _).app (op ⦋U.unop.len⦌) (a, b)
  rw [arrowSquareUncurry_eval]
  by_cases h : ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
      (SSet.stdSimplex.objEquiv a).toOrderHom k
  · rw [ite_true_local h]
    change Q.map (SSet.stdSimplex.objEquiv a).op f =
      Q.map (shuffle2Map a b).op (Q.map (SimplexCategory.σ (1 : Fin 2)).op f)
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun (g : ⦋U.unop.len⦌ ⟶ ⦋1⦌) ↦ Q.map g.op f) ?_
    ext k
    have hle : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).val := h k
    have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val =
      (Fin.predAbove (1 : Fin 2) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val
    rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha0 | ha1
    · have hb0 : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 := by omega
      simp only [ha0, hb0]; rfl
    · rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb0 | hb1
      · simp only [ha1, hb0]; rfl
      · simp only [ha1, hb1]; rfl
  · rw [ite_false_local h]
    have hle := (shuffle2_dichotomy a b).resolve_left h
    change Q.map (SSet.stdSimplex.objEquiv a).op f =
      Q.map (shuffle2Map a b).op (Q.map (SimplexCategory.σ (0 : Fin 2)).op f)
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun (g : ⦋U.unop.len⦌ ⟶ ⦋1⦌) ↦ Q.map g.op f) ?_
    ext k
    have hlek : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := hle k
    have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
      ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
    change ((SSet.stdSimplex.objEquiv a).toOrderHom k).val =
      (Fin.predAbove (0 : Fin 2) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val
    rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb0 | hb1
    · have ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := by omega
      simp only [ha0, hb0]; rfl
    · rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha0 | ha1
      · simp only [ha0, hb1]; rfl
      · simp only [ha1, hb1]; rfl

/-- Every 1-simplex `e` of `Fun(Δ[1], Q)` decomposes as `arrowSquareMap σ₀ σ₁ hdiag`. -/
theorem arrowSquareMap_of_edge {Q : SSet.{u}}
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋1⦌) :
    ∃ (σ₀ σ₁ : Q _⦋2⦌) (hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁),
      SSet.yonedaEquiv (arrowSquareMap σ₀ σ₁ hdiag) = e := by
  let u : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)
  let a₀ : (Δ[1] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))
  let b₀ : (Δ[1] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))
  let a₁ : (Δ[1] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))
  let b₁ : (Δ[1] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))
  let σ₀ : Q _⦋2⦌ := u.app (op ⦋2⦌) (a₀, b₀)
  let σ₁ : Q _⦋2⦌ := u.app (op ⦋2⦌) (a₁, b₁)
  have hdiag : Q.δ (1 : Fin 3) σ₀ = Q.δ (1 : Fin 3) σ₁ := by
    change Q.map (SimplexCategory.δ (1 : Fin 3)).op (u.app (op ⦋2⦌) (a₀, b₀)) =
      Q.map (SimplexCategory.δ (1 : Fin 3)).op (u.app (op ⦋2⦌) (a₁, b₁))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    congr 1
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.objEquiv.injective <;> ext k <;> fin_cases k <;> rfl
  refine ⟨σ₀, σ₁, hdiag, ?_⟩
  rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  unfold arrowSquareMap
  rw [MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (arrowSquareUncurry σ₀ σ₁ hdiag).app (op ⦋U.unop.len⦌) (a, b) =
    u.app (op ⦋U.unop.len⦌) (a, b)
  rw [arrowSquareUncurry_eval]
  by_cases h : ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤
      (SSet.stdSimplex.objEquiv a).toOrderHom k
  · rw [ite_true_local h]
    change Q.map (shuffle2Map a b).op (u.app (op ⦋2⦌) (a₀, b₀)) = u.app (op ⦋U.unop.len⦌) (a, b)
    rw [← NatTrans.naturality_apply]
    congr 1
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.objEquiv.injective <;> ext k
    · have hle : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val := h k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      change (Fin.predAbove (1 : Fin 2) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val =
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).val
      rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha0 | ha1
      · have hb0 : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 := by omega
        simp only [ha0, hb0]; rfl
      · rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
            ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb0 | hb1
        · simp only [ha1, hb0]; rfl
        · simp only [ha1, hb1]; rfl
    · have hle : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val := h k
      have ha : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      change (Fin.predAbove (0 : Fin 2) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val =
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val
      rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha0 | ha1
      · have hb0 : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 := by omega
        simp only [ha0, hb0]; rfl
      · rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
            ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb0 | hb1
        · simp only [ha1, hb0]; rfl
        · simp only [ha1, hb1]; rfl
  · rw [ite_false_local h]
    have hle := (shuffle2_dichotomy a b).resolve_left h
    change Q.map (shuffle2Map a b).op (u.app (op ⦋2⦌) (a₁, b₁)) = u.app (op ⦋U.unop.len⦌) (a, b)
    rw [← NatTrans.naturality_apply]
    congr 1
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.objEquiv.injective <;> ext k
    · have hlek : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := hle k
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      change (Fin.predAbove (0 : Fin 2) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val =
        ((SSet.stdSimplex.objEquiv a).toOrderHom k).val
      rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb0 | hb1
      · have ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := by omega
        simp only [ha0, hb0]; rfl
      · rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
            ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha0 | ha1
        · simp only [ha0, hb1]; rfl
        · simp only [ha1, hb1]; rfl
    · have hlek : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val ≤
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val := hle k
      have hb : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val < 2 :=
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).isLt
      change (Fin.predAbove (1 : Fin 2) ⟨((SSet.stdSimplex.objEquiv a).toOrderHom k).val +
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val, by omega⟩).val =
        ((SSet.stdSimplex.objEquiv b).toOrderHom k).val
      rcases (by omega : ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 0 ∨
          ((SSet.stdSimplex.objEquiv b).toOrderHom k).val = 1) with hb0 | hb1
      · have ha0 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := by omega
        simp only [ha0, hb0]; rfl
      · rcases (by omega : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 ∨
            ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 1) with ha0 | ha1
        · simp only [ha0, hb1]; rfl
        · simp only [ha1, hb1]; rfl

end SimplicialSquareAndPrismBuilders

/-! ## Section 3: Direct-DG Calculus-of-Fractions Reflection and Vertical Equivalences -/

section DirectDGCalculusOfFractionsReflection

private lemma yonedaEquiv_delta_comp_local {Q : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) = Q.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  change f.app (op ⦋n⦌) (Δ[n + 1].δ i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))) =
    Q.δ i (f.app (op ⦋n + 1⦌) (SSet.yonedaEquiv (𝟙 Δ[n + 1])))
  exact SSet.δ_naturality_apply f i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))

private lemma edge_id_yonedaEquiv_local {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hfrom : SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = SSet.stdSimplex.σ (0 : Fin 1) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfrom]
  change X.σ (0 : Fin 1) x =
    (SSet.yonedaEquiv.symm x).app (op ⦋1⦌) (Δ[0].σ (0 : Fin 1) (SSet.yonedaEquiv (𝟙 Δ[0])))
  rw [SSet.σ_naturality_apply]
  congr 1
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm

private lemma constSimplex_comp_delta_local {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (x : X _⦋0⦌) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[n + 1] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm x =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ SSet.yonedaEquiv.symm x := by
  rw [← Category.assoc]
  exact congrArg (· ≫ SSet.yonedaEquiv.symm x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private lemma edgeIsEquivalence_of_edge_eq_sec3 {X : SSet.{u}} [SSet.Quasicategory X]
    {a b c d : X _⦋0⦌} {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h : e₁.edge = e₂.edge) (he₂ : EdgeIsEquivalence e₂) :
    EdgeIsEquivalence e₁ := by
  have ha : c = a := by rw [← e₂.src_eq, ← e₁.src_eq, h]
  have hb : d = b := by rw [← e₂.tgt_eq, ← e₁.tgt_eq, h]
  subst ha hb
  have heq : e₁ = e₂ := SSet.Edge.ext h
  rw [heq]
  exact he₂

private lemma edgeIsEquivalence_of_simplex_d1 {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (hd₂ : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)))
    (hd₀ : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) := by
  let e₂ : SSet.Edge (Q.δ 1 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 2 σ)) := SSet.Edge.mk' (Q.δ 2 σ)
  let e₀ : SSet.Edge (Q.δ 0 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 0 σ)) := SSet.Edge.mk (Q.δ 0 σ)
    ((Q.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm) rfl
  let e₁ : SSet.Edge (Q.δ 1 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 0 σ)) := SSet.Edge.mk (Q.δ 1 σ)
    ((Q.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).symm)
    (Q.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ)
  let cs : SSet.Edge.CompStruct e₂ e₀ e₁ := SSet.Edge.CompStruct.mk σ rfl rfl rfl
  have he₀ : EdgeIsEquivalence e₀ :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e₀) (e₂ := SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) rfl hd₀
  have hcomp : edgeHomotopyClass e₁ = edgeHomotopyClass e₂ ≫ edgeHomotopyClass e₀ :=
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs.toTruncated).symm
  have hiso : IsIso (edgeHomotopyClass e₁) := by
    rw [hcomp]
    have : IsIso (edgeHomotopyClass e₂) := hd₂
    have : IsIso (edgeHomotopyClass e₀) := he₀
    infer_instance
  exact edgeIsEquivalence_of_edge_eq_sec3 (e₂ := e₁) rfl hiso

private lemma edgeIsEquivalence_of_simplex_d0 {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (hd₂ : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)))
    (hd₁ : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) := by
  let e₂ : SSet.Edge (Q.δ 1 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 2 σ)) := SSet.Edge.mk' (Q.δ 2 σ)
  let e₀ : SSet.Edge (Q.δ 0 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 0 σ)) := SSet.Edge.mk (Q.δ 0 σ)
    ((Q.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm) rfl
  let e₁ : SSet.Edge (Q.δ 1 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 0 σ)) := SSet.Edge.mk (Q.δ 1 σ)
    ((Q.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).symm)
    (Q.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ)
  let cs : SSet.Edge.CompStruct e₂ e₀ e₁ := SSet.Edge.CompStruct.mk σ rfl rfl rfl
  have he₁ : EdgeIsEquivalence e₁ :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e₁) (e₂ := SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) rfl hd₁
  have hcomp : edgeHomotopyClass e₂ ≫ edgeHomotopyClass e₀ = edgeHomotopyClass e₁ :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs.toTruncated
  have : IsIso (edgeHomotopyClass e₂) := hd₂
  have : IsIso (edgeHomotopyClass e₁) := he₁
  have he₀_eq : edgeHomotopyClass e₀ = inv (edgeHomotopyClass e₂) ≫ edgeHomotopyClass e₁ := by
    rw [← hcomp, IsIso.inv_hom_id_assoc]
  have hiso : IsIso (edgeHomotopyClass e₀) := by rw [he₀_eq]; infer_instance
  exact edgeIsEquivalence_of_edge_eq_sec3 (e₂ := e₀) rfl hiso

private lemma edgeIsEquivalence_of_simplex_d2 {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (hd₀ : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)))
    (hd₁ : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)) := by
  let e₂ : SSet.Edge (Q.δ 1 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 2 σ)) := SSet.Edge.mk' (Q.δ 2 σ)
  let e₀ : SSet.Edge (Q.δ 0 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 0 σ)) := SSet.Edge.mk (Q.δ 0 σ)
    ((Q.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm) rfl
  let e₁ : SSet.Edge (Q.δ 1 (Q.δ 2 σ)) (Q.δ 0 (Q.δ 0 σ)) := SSet.Edge.mk (Q.δ 1 σ)
    ((Q.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).symm)
    (Q.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ)
  let cs : SSet.Edge.CompStruct e₂ e₀ e₁ := SSet.Edge.CompStruct.mk σ rfl rfl rfl
  have he₀ : EdgeIsEquivalence e₀ :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e₀) (e₂ := SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) rfl hd₀
  have he₁ : EdgeIsEquivalence e₁ :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e₁) (e₂ := SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) rfl hd₁
  have hcomp : edgeHomotopyClass e₂ ≫ edgeHomotopyClass e₀ = edgeHomotopyClass e₁ :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs.toTruncated
  have : IsIso (edgeHomotopyClass e₀) := he₀
  have : IsIso (edgeHomotopyClass e₁) := he₁
  have he₂_eq : edgeHomotopyClass e₂ = edgeHomotopyClass e₁ ≫ inv (edgeHomotopyClass e₀) := by
    rw [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hiso : IsIso (edgeHomotopyClass e₂) := by rw [he₂_eq]; infer_instance
  exact edgeIsEquivalence_of_edge_eq_sec3 (e₂ := e₂) rfl hiso

/-- Any equivalence edge `γ : x ⟶ y` in `E` lying over the degenerate edge at `c` along an inner
fibration `p : E ⟶ C` admits a right inverse `δ : y ⟶ x` over `id_c` with `EdgeIsEquivalence δ`
and a 2-simplex witnessing `γ ≫ δ = id_x` strictly over the constant 2-simplex at `c`. -/
private lemma hasRightInverse_over_id_local
    {E C : SSet.{u}} [SSet.Quasicategory E] [SSet.Quasicategory C]
    {p : E ⟶ C} [SSet.InnerFibration p]
    {x y : E _⦋0⦌} (γ : SSet.Edge x y) (hγ : EdgeIsEquivalence γ)
    {c : C _⦋0⦌} (hx : p.app (op ⦋0⦌) x = c)
    (hγp : SSet.yonedaEquiv.symm γ.edge ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c) :
    ∃ (δ : SSet.Edge y x) (σ : SSet.Edge.CompStruct γ δ (SSet.Edge.id x)),
      EdgeIsEquivalence δ ∧
      SSet.yonedaEquiv.symm δ.edge ≫ p =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c ∧
      SSet.yonedaEquiv.symm σ.simplex ≫ p =
        SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm c := by
  obtain ⟨J, hJ_incl, hJ_0, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence γ hγ
  let F_comp : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋2⦌ :=
    ComposableArrows.mk₂ equivalenceIntervalForward.{u} (inv equivalenceIntervalForward.{u})
  let σ₀_map : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm F_comp ≫ J
  let σ₀_s : E _⦋2⦌ := SSet.yonedaEquiv σ₀_map
  have hσ₀_d₂ : E.δ 2 σ₀_s = γ.edge := by
    rw [← yonedaEquiv_delta_comp_local 2 σ₀_map]
    have hface : SSet.stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm F_comp =
        equivalenceIntervalInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
      apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
      intro i hi; exact PUnit.ext _ _
    rw [← Category.assoc, hface, hJ_incl, Equiv.apply_symm_apply]
  have hσ₀_d₁ : E.δ 1 σ₀_s = (SSet.Edge.id x).edge := by
    rw [← yonedaEquiv_delta_comp_local 1 σ₀_map]
    have hface : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm F_comp =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ equivalenceIntervalZeroInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
      have hfrom : SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
          SSet.stdSimplex.σ (0 : Fin 1) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hfrom, SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
      intro i hi; exact PUnit.ext _ _
    rw [← Category.assoc, hface, Category.assoc, hJ_0, ← edge_id_yonedaEquiv_local,
      Equiv.apply_symm_apply]
  let δ₀_map : (Δ[1] : SSet.{u}) ⟶ E := SSet.stdSimplex.δ 0 ≫ σ₀_map
  let δ₀ : SSet.Edge y x := SSet.Edge.mk (E.δ 0 σ₀_s) (by
    rw [← γ.tgt_eq, ← hσ₀_d₂]
    exact (E.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ₀_s).symm) (by
    rw [← (SSet.Edge.id x).tgt_eq, ← hσ₀_d₁]
    exact (E.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ₀_s).symm)
  have hδ₀_map : SSet.yonedaEquiv.symm δ₀.edge = δ₀_map := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp_local]; rfl
  have hσ₀_map : SSet.yonedaEquiv.symm σ₀_s = σ₀_map := Equiv.symm_apply_apply _ _
  let const2C : (Δ[2] : SSet.{u}) ⟶ C :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm c
  let const1C : (Δ[1] : SSet.{u}) ⟶ C :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c
  have hσ₀p_d₂ : SSet.stdSimplex.δ 2 ≫ (σ₀_map ≫ p) = const1C := by
    rw [← Category.assoc, ← hσ₀_map]
    have : SSet.stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm σ₀_s = SSet.yonedaEquiv.symm γ.edge := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hσ₀_d₂]
    rw [this]; exact hγp
  have hσ₀p_d₁ : SSet.stdSimplex.δ 1 ≫ (σ₀_map ≫ p) = const1C := by
    rw [← Category.assoc, ← hσ₀_map]
    have : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ₀_s =
        SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hσ₀_d₁]
    rw [this, edge_id_yonedaEquiv_local, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hx
  let fC : ∀ (j : Fin 4), j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ C) := fun j _ ↦
    match j with
    | 3 => σ₀_map ≫ p
    | _ => const2C
  have hfC_compat : SSet.horn.IsCompatible fC := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hi) <;>
      (try exact absurd rfl hj) <;>
      (try exact absurd hij (by decide))
    · rfl
    · change SSet.stdSimplex.δ 2 ≫ const2C = SSet.stdSimplex.δ 1 ≫ (σ₀_map ≫ p)
      rw [constSimplex_comp_delta_local]; exact hσ₀p_d₁.symm
    · change SSet.stdSimplex.δ 2 ≫ const2C = SSet.stdSimplex.δ 2 ≫ (σ₀_map ≫ p)
      rw [constSimplex_comp_delta_local]; exact hσ₀p_d₂.symm
  let hornC : (Λ[3, 0] : SSet.{u}) ⟶ C := hfC_compat.desc
  have hhornC_lead :
      EdgeIsEquivalence (SSet.Edge.mk (SSet.yonedaEquiv (specialLeftHornLeadingEdge.{u} 1 ≫ hornC))
        rfl rfl) := by
    have hlead_eq : specialLeftHornLeadingEdge.{u} 1 ≫ hornC = const1C := by
      have hfactor : specialLeftHornLeadingEdge.{u} 1 =
          SSet.stdSimplex.δ 2 ≫ SSet.horn.ι (n := 2) 0 3 (by decide) := by
        apply (cancel_mono (SSet.horn 3 (0 : Fin 4)).ι).1
        rw [Category.assoc, SSet.horn.ι_ι]
        apply SSet.yonedaEquiv.injective
        ext k; fin_cases k <;> rfl
      rw [hfactor, Category.assoc, hfC_compat.ι_desc]
      exact hσ₀p_d₂
    have hcc : SSet.yonedaEquiv (specialLeftHornLeadingEdge.{u} 1 ≫ hornC) =
        (SSet.Edge.id c).edge := by
      rw [hlead_eq]; dsimp only [const1C]
      rw [← edge_id_yonedaEquiv_local, Equiv.apply_symm_apply]
    exact edgeIsEquivalence_of_edge_eq_sec3 hcc (edgeIsEquivalence_id c)
  obtain ⟨Ω_C, hΩ_C⟩ := hasAllSpecialLeftHornFillers_direct C 1 hornC hhornC_lead
  have hΩ_C_d₁ : SSet.stdSimplex.δ 1 ≫ Ω_C = const2C := by
    have h := congrArg (SSet.horn.ι (n := 2) 0 1 (by decide) ≫ ·) hΩ_C
    rw [← Category.assoc, SSet.horn.ι_ι, hfC_compat.ι_desc] at h; exact h
  have hΩ_C_d₂ : SSet.stdSimplex.δ 2 ≫ Ω_C = const2C := by
    have h := congrArg (SSet.horn.ι (n := 2) 0 2 (by decide) ≫ ·) hΩ_C
    rw [← Category.assoc, SSet.horn.ι_ι, hfC_compat.ι_desc] at h; exact h
  have hΩ_C_d₃ : SSet.stdSimplex.δ 3 ≫ Ω_C = σ₀_map ≫ p := by
    have h := congrArg (SSet.horn.ι (n := 2) 0 3 (by decide) ≫ ·) hΩ_C
    rw [← Category.assoc, SSet.horn.ι_ι, hfC_compat.ι_desc] at h; exact h
  have hρ_compat : SSet.stdSimplex.δ 0 ≫ δ₀_map =
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
    apply SSet.yonedaEquiv.injective
    rw [← hδ₀_map, yonedaEquiv_delta_comp_local, yonedaEquiv_delta_comp_local,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact δ₀.tgt_eq.trans (SSet.Edge.id x).src_eq.symm
  let hornρ : (Λ[2, 1] : SSet.{u}) ⟶ E :=
    SSet.horn₂₁.isPushout.desc δ₀_map (SSet.yonedaEquiv.symm (SSet.Edge.id x).edge) hρ_compat
  have hsqρ : CommSq hornρ (SSet.horn 2 (1 : Fin 3)).ι p (SSet.stdSimplex.δ 0 ≫ Ω_C) := by
    constructor
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, ← Category.assoc]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 2 := by
        simp [SSet.horn₂₁.ι₀₁]
      rw [hι, ← Category.assoc]
      have hδ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) =
          SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4) := by
        simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 0) (j := 2) (by decide)).symm
      calc
        δ₀_map ≫ p = SSet.stdSimplex.δ 0 ≫ (σ₀_map ≫ p) := Category.assoc _ _ _
        _ = SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 3 ≫ Ω_C := by rw [hΩ_C_d₃]
        _ = (SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 3) ≫ Ω_C := (Category.assoc _ _ _).symm
        _ = (SSet.stdSimplex.δ 2 ≫ SSet.stdSimplex.δ 0) ≫ Ω_C := by rw [← hδ]
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, ← Category.assoc]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 0 := by
        simp [SSet.horn₂₁.ι₁₂]
      rw [hι, ← Category.assoc]
      have hδ : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) =
          SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4) := by
        simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 0) (j := 0) le_rfl).symm
      rw [hδ, Category.assoc, hΩ_C_d₁, constSimplex_comp_delta_local, edge_id_yonedaEquiv_local,
        Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hx
  have : HasLiftingProperty (SSet.horn 2 (1 : Fin 3)).ι p :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let ρ_map : (Δ[2] : SSet.{u}) ⟶ E := hsqρ.lift
  have hρ_p : ρ_map ≫ p = SSet.stdSimplex.δ 0 ≫ Ω_C := hsqρ.fac_right
  have hρ_d₂ : SSet.stdSimplex.δ 2 ≫ ρ_map = δ₀_map := by
    have h := congrArg (SSet.horn₂₁.ι₀₁ ≫ ·) hsqρ.fac_left
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 2 := by
      simp [SSet.horn₂₁.ι₀₁]
    rw [← Category.assoc, hι, SSet.horn₂₁.isPushout.inl_desc] at h; exact h
  have hρ_d₀ : SSet.stdSimplex.δ 0 ≫ ρ_map = SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
    have h := congrArg (SSet.horn₂₁.ι₁₂ ≫ ·) hsqρ.fac_left
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 0 := by
      simp [SSet.horn₂₁.ι₁₂]
    rw [← Category.assoc, hι, SSet.horn₂₁.isPushout.inr_desc] at h; exact h
  let ρ_s : E _⦋2⦌ := SSet.yonedaEquiv ρ_map
  let δ : SSet.Edge y x := SSet.Edge.mk (E.δ 1 ρ_s) (by
    rw [← δ₀.src_eq]
    have hd₂ : E.δ 2 ρ_s = δ₀.edge := by
      rw [← yonedaEquiv_delta_comp_local 2 ρ_map, hρ_d₂, ← hδ₀_map, Equiv.apply_symm_apply]
    rw [← hd₂]; exact (E.δ_comp_δ_apply (i := 1) (j := 1) le_rfl ρ_s).symm) (by
    rw [← (SSet.Edge.id x).tgt_eq]
    have hd₀ : E.δ 0 ρ_s = (SSet.Edge.id x).edge := by
      rw [← yonedaEquiv_delta_comp_local 0 ρ_map, hρ_d₀, Equiv.apply_symm_apply]
    rw [← hd₀]; exact E.δ_comp_δ_apply (i := 0) (j := 0) le_rfl ρ_s)
  have hδ_map : SSet.yonedaEquiv.symm δ.edge = SSet.stdSimplex.δ 1 ≫ ρ_map := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp_local]; rfl
  have hδp : SSet.yonedaEquiv.symm δ.edge ≫ p = const1C := by
    rw [hδ_map, Category.assoc, hρ_p, ← Category.assoc]
    have hδ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) =
        SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4) := by
      simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 0) (j := 1) (by decide)).symm
    rw [hδ, Category.assoc, hΩ_C_d₂, constSimplex_comp_delta_local]
  let const2x : (Δ[2] : SSet.{u}) ⟶ E :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm x
  have h02 : SSet.stdSimplex.δ 2 ≫ const2x = SSet.stdSimplex.δ 1 ≫ σ₀_map := by
    rw [constSimplex_comp_delta_local, ← edge_id_yonedaEquiv_local]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp_local, hσ₀_d₁]
  have h12 : SSet.stdSimplex.δ 2 ≫ ρ_map = SSet.stdSimplex.δ 0 ≫ σ₀_map := hρ_d₂
  have h23 : SSet.stdSimplex.δ 0 ≫ ρ_map = SSet.stdSimplex.δ 0 ≫ const2x := by
    rw [hρ_d₀, constSimplex_comp_delta_local, edge_id_yonedaEquiv_local]
  let hornΩ : (Λ[3, 2] : SSet.{u}) ⟶ E := SSet.horn₃₂.desc ρ_map const2x σ₀_map h02 h12 h23
  have hsqΩ : CommSq hornΩ (SSet.horn 3 (2 : Fin 4)).ι p Ω_C := by
    constructor
    apply SSet.horn.hom_ext
    intro j hj
    fin_cases j
    · have h1 : SSet.horn₃₂.ι₀ ≫ hornΩ ≫ p =
          SSet.horn₃₂.ι₀ ≫ (SSet.horn 3 (2 : Fin 4)).ι ≫ Ω_C := by
        rw [← Category.assoc, SSet.horn₃₂.ι₀_desc, hρ_p, ← Category.assoc,
          SSet.horn.ι_ι (n := 2) 2 0 (by decide)]
      have h2 := congrArg SSet.yonedaEquiv h1
      simp only [SSet.horn₃₂.ι₀, SSet.horn.ι, SSet.yonedaEquiv_comp] at h2
      rw [Equiv.apply_symm_apply] at h2; exact h2
    · have h1 : SSet.horn₃₂.ι₁ ≫ hornΩ ≫ p =
          SSet.horn₃₂.ι₁ ≫ (SSet.horn 3 (2 : Fin 4)).ι ≫ Ω_C := by
        rw [← Category.assoc, SSet.horn₃₂.ι₁_desc, ← Category.assoc,
          SSet.horn.ι_ι (n := 2) 2 1 (by decide), hΩ_C_d₁]
        dsimp only [const2x, const2C]
        rw [Category.assoc]; congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hx
      have h2 := congrArg SSet.yonedaEquiv h1
      simp only [SSet.horn₃₂.ι₁, SSet.horn.ι, SSet.yonedaEquiv_comp] at h2
      rw [Equiv.apply_symm_apply] at h2; exact h2
    · exact (hj rfl).elim
    · have h1 : SSet.horn₃₂.ι₃ ≫ hornΩ ≫ p =
          SSet.horn₃₂.ι₃ ≫ (SSet.horn 3 (2 : Fin 4)).ι ≫ Ω_C := by
        rw [← Category.assoc, SSet.horn₃₂.ι₃_desc, ← Category.assoc,
          SSet.horn.ι_ι (n := 2) 2 3 (by decide), hΩ_C_d₃]
      have h2 := congrArg SSet.yonedaEquiv h1
      simp only [SSet.horn₃₂.ι₃, SSet.horn.ι, SSet.yonedaEquiv_comp] at h2
      rw [Equiv.apply_symm_apply] at h2; exact h2
  have : HasLiftingProperty (SSet.horn 3 (2 : Fin 4)).ι p :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let Ω_E : (Δ[3] : SSet.{u}) ⟶ E := hsqΩ.lift
  let σ_map : (Δ[2] : SSet.{u}) ⟶ E := SSet.stdSimplex.δ 2 ≫ Ω_E
  let σ_s : E _⦋2⦌ := SSet.yonedaEquiv σ_map
  have hΩ_d₀ : SSet.stdSimplex.δ 0 ≫ Ω_E = ρ_map := by
    have h := congrArg (SSet.horn₃₂.ι₀ ≫ ·) hsqΩ.fac_left
    rw [← Category.assoc, SSet.horn₃₂.ι₀_desc] at h
    have hι : SSet.horn₃₂.ι₀ ≫ (SSet.horn 3 (2 : Fin 4)).ι = SSet.stdSimplex.δ 0 :=
      SSet.horn.ι_ι (n := 2) 2 0 (by decide)
    rw [hι] at h; exact h
  have hΩ_d₁ : SSet.stdSimplex.δ 1 ≫ Ω_E = const2x := by
    have h := congrArg (SSet.horn₃₂.ι₁ ≫ ·) hsqΩ.fac_left
    rw [← Category.assoc, SSet.horn₃₂.ι₁_desc] at h
    have hι : SSet.horn₃₂.ι₁ ≫ (SSet.horn 3 (2 : Fin 4)).ι = SSet.stdSimplex.δ 1 :=
      SSet.horn.ι_ι (n := 2) 2 1 (by decide)
    rw [hι] at h; exact h
  have hΩ_d₃ : SSet.stdSimplex.δ 3 ≫ Ω_E = σ₀_map := by
    have h := congrArg (SSet.horn₃₂.ι₃ ≫ ·) hsqΩ.fac_left
    rw [← Category.assoc, SSet.horn₃₂.ι₃_desc] at h
    have hι : SSet.horn₃₂.ι₃ ≫ (SSet.horn 3 (2 : Fin 4)).ι = SSet.stdSimplex.δ 3 :=
      SSet.horn.ι_ι (n := 2) 2 3 (by decide)
    rw [hι] at h; exact h
  have hσ_d₂ : E.δ 2 σ_s = γ.edge := by
    rw [← yonedaEquiv_delta_comp_local 2 σ_map]
    have hδ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4) =
        SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4) := by
      simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 2) (j := 2) le_rfl).symm
    rw [← Category.assoc, hδ, Category.assoc, hΩ_d₃, yonedaEquiv_delta_comp_local, hσ₀_d₂]
  have hσ_d₀ : E.δ 0 σ_s = δ.edge := by
    rw [← yonedaEquiv_delta_comp_local 0 σ_map]
    have hδ : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4) =
        SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) := by
      simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 0) (j := 1) (by decide))
    rw [← Category.assoc, hδ, Category.assoc, hΩ_d₀, ← hδ_map, Equiv.apply_symm_apply]
  have hσ_d₁ : E.δ 1 σ_s = (SSet.Edge.id x).edge := by
    rw [← yonedaEquiv_delta_comp_local 1 σ_map]
    have hδ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4) =
        SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4) := by
      simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 1) (j := 1) le_rfl)
    rw [← Category.assoc, hδ, Category.assoc, hΩ_d₁, constSimplex_comp_delta_local,
      ← edge_id_yonedaEquiv_local, Equiv.apply_symm_apply]
  let σ : SSet.Edge.CompStruct γ δ (SSet.Edge.id x) :=
    SSet.Edge.CompStruct.mk σ_s hσ_d₂ hσ_d₀ hσ_d₁
  have hδ_equiv : EdgeIsEquivalence δ :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := δ) (e₂ := SSet.Edge.mk' (E.δ (0 : Fin 3) σ_s)) hσ_d₀.symm
      (edgeIsEquivalence_of_simplex_d0 σ_s
        (edgeIsEquivalence_of_edge_eq_sec3 hσ_d₂ hγ)
        (edgeIsEquivalence_of_edge_eq_sec3 hσ_d₁ (edgeIsEquivalence_id x)))
  have hσ_p : SSet.yonedaEquiv.symm σ.simplex ≫ p = const2C := by
    have hmap : SSet.yonedaEquiv.symm σ.simplex = σ_map := Equiv.symm_apply_apply _ _
    rw [hmap, Category.assoc, hsqΩ.fac_right, hΩ_C_d₂]
  exact ⟨δ, σ, hδ_equiv, hδp, hσ_p⟩

/-- Any vertical edge in a pullback `pullback r₁ p` (where `p : E ⟶ C` is an inner fibration of
quasicategories) whose first projection is degenerate and whose second projection is an equivalence
in `E` is itself an `EdgeIsEquivalence` in `pullback r₁ p`. -/
theorem pullback_vertical_edge_isEquivalence
    {A E C : SSet.{u}} [SSet.Quasicategory A] [SSet.Quasicategory E] [SSet.Quasicategory C]
    (r₁ : A ⟶ C) (p : E ⟶ C) [SSet.InnerFibration p]
    [SSet.Quasicategory (pullback r₁ p)]
    (e : (pullback r₁ p) _⦋1⦌)
    (a : A _⦋0⦌)
    (hfst : (pullback.fst r₁ p).app (op ⦋1⦌) e = A.σ (0 : Fin 1) a)
    (hsnd : EdgeIsEquivalence ((SSet.Edge.mk' e).map (pullback.snd r₁ p))) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  let P := pullback r₁ p
  let x : P _⦋0⦌ := P.δ (1 : Fin 2) e
  let y : P _⦋0⦌ := P.δ (0 : Fin 2) e
  let γP : SSet.Edge x y := SSet.Edge.mk' e
  let xE : E _⦋0⦌ := (pullback.snd r₁ p).app (op ⦋0⦌) x
  let yE : E _⦋0⦌ := (pullback.snd r₁ p).app (op ⦋0⦌) y
  let γE : SSet.Edge xE yE := γP.map (pullback.snd r₁ p)
  let c : C _⦋0⦌ := r₁.app (op ⦋0⦌) a
  have hxfst : (pullback.fst r₁ p).app (op ⦋0⦌) x = a := by
    change (pullback.fst r₁ p).app (op ⦋0⦌) (P.δ (1 : Fin 2) e) = a
    rw [SSet.δ_naturality_apply, hfst]
    change A.map (SimplexCategory.δ (1 : Fin 2)).op (A.map (SimplexCategory.σ (0 : Fin 1)).op a) = a
    rw [← Functor.map_comp_apply, ← op_comp]
    have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
      ext k; fin_cases k; rfl
    rw [h, op_id]; simp
  have hyfst : (pullback.fst r₁ p).app (op ⦋0⦌) y = a := by
    change (pullback.fst r₁ p).app (op ⦋0⦌) (P.δ (0 : Fin 2) e) = a
    rw [SSet.δ_naturality_apply, hfst]
    change A.map (SimplexCategory.δ (0 : Fin 2)).op (A.map (SimplexCategory.σ (0 : Fin 1)).op a) = a
    rw [← Functor.map_comp_apply, ← op_comp]
    have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
      ext k; fin_cases k; rfl
    rw [h, op_id]; simp
  have hxE : p.app (op ⦋0⦌) xE = c := by
    change (pullback.snd r₁ p ≫ p).app (op ⦋0⦌) x = r₁.app (op ⦋0⦌) a
    rw [← pullback.condition]
    exact congrArg (r₁.app (op ⦋0⦌)) hxfst
  have hyE : p.app (op ⦋0⦌) yE = c := by
    change (pullback.snd r₁ p ≫ p).app (op ⦋0⦌) y = r₁.app (op ⦋0⦌) a
    rw [← pullback.condition]
    exact congrArg (r₁.app (op ⦋0⦌)) hyfst
  have hγEp : SSet.yonedaEquiv.symm γE.edge ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c := by
    have hγE_eq : SSet.yonedaEquiv.symm γE.edge = SSet.yonedaEquiv.symm e ≫ pullback.snd r₁ p := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hγE_eq, Category.assoc, ← pullback.condition, ← Category.assoc]
    have hfst_map : SSet.yonedaEquiv.symm e ≫ pullback.fst r₁ p =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a := by
      rw [← edge_id_yonedaEquiv_local]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hfst
    rw [hfst_map, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- First right inverse `δE : yE ⟶ xE` of `γE` over `id_c`
  obtain ⟨δE, σE, hδE_equiv, hδEp, hσEp⟩ :=
    hasRightInverse_over_id_local γE hsnd hxE hγEp
  -- Second right inverse `γ'E : xE ⟶ yE` of `δE` over `id_c`
  obtain ⟨γ'E, τE, _, hγ'Ep, hτEp⟩ :=
    hasRightInverse_over_id_local δE hδE_equiv hyE hδEp
  -- Lift `δE`, `γ'E`, `σE`, `τE` to `P = pullback r₁ p` over constant simplices at `a`
  let liftConst : ∀ {n : ℕ} (sE : (Δ[n] : SSet.{u}) ⟶ E),
      sE ≫ p = SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.yonedaEquiv.symm c →
      ((Δ[n] : SSet.{u}) ⟶ P) := fun {n} sE hsE ↦
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.yonedaEquiv.symm a) sE (by
      rw [hsE, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  let δP_map := liftConst (SSet.yonedaEquiv.symm δE.edge) hδEp
  let γ'P_map := liftConst (SSet.yonedaEquiv.symm γ'E.edge) hγ'Ep
  let σP_map := liftConst (SSet.yonedaEquiv.symm σE.simplex) hσEp
  let τP_map := liftConst (SSet.yonedaEquiv.symm τE.simplex) hτEp
  have hlift_ext : ∀ {n : ℕ} (f g : (Δ[n] : SSet.{u}) ⟶ P),
      f ≫ pullback.fst r₁ p = g ≫ pullback.fst r₁ p →
      f ≫ pullback.snd r₁ p = g ≫ pullback.snd r₁ p → f = g :=
    fun f g h1 h2 ↦ pullback.hom_ext h1 h2
  have hσP_d₂ : P.δ 2 (SSet.yonedaEquiv σP_map) = γP.edge := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply hlift_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_local]
      rw [← edge_id_yonedaEquiv_local]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hfst.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, σE.d₂,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  have hσP_d₀ : P.δ 0 (SSet.yonedaEquiv σP_map) = SSet.yonedaEquiv δP_map := by
    rw [← yonedaEquiv_delta_comp_local]; congr 1
    apply hlift_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, constSimplex_comp_delta_local]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σE.d₀]
  have hσP_d₁ : P.δ 1 (SSet.yonedaEquiv σP_map) = (SSet.Edge.id x).edge := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply hlift_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_local,
        edge_id_yonedaEquiv_local, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxfst]
    · rw [Category.assoc, pullback.lift_snd, edge_id_yonedaEquiv_local, Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, σE.d₁]
      have hxs : SSet.yonedaEquiv.symm x ≫ pullback.snd r₁ p = SSet.yonedaEquiv.symm xE := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hxs, ← edge_id_yonedaEquiv_local, Equiv.apply_symm_apply]
  have hτP_d₂ : P.δ 2 (SSet.yonedaEquiv τP_map) = SSet.yonedaEquiv δP_map := by
    rw [← yonedaEquiv_delta_comp_local]; congr 1
    apply hlift_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, constSimplex_comp_delta_local]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply, τE.d₂]
  have hτP_d₀ : P.δ 0 (SSet.yonedaEquiv τP_map) = SSet.yonedaEquiv γ'P_map := by
    rw [← yonedaEquiv_delta_comp_local]; congr 1
    apply hlift_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, constSimplex_comp_delta_local]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply, τE.d₀]
  have hτP_d₁ : P.δ 1 (SSet.yonedaEquiv τP_map) = (SSet.Edge.id y).edge := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply hlift_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_local,
        edge_id_yonedaEquiv_local, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hyfst]
    · rw [Category.assoc, pullback.lift_snd, edge_id_yonedaEquiv_local, Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, τE.d₁]
      have hys : SSet.yonedaEquiv.symm y ≫ pullback.snd r₁ p = SSet.yonedaEquiv.symm yE := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hys, ← edge_id_yonedaEquiv_local, Equiv.apply_symm_apply]
  let δP : SSet.Edge y x := SSet.Edge.mk (SSet.yonedaEquiv δP_map) (by
    rw [← γP.tgt_eq, ← hσP_d₂, ← hσP_d₀]
    exact (P.δ_comp_δ_apply (i := 0) (j := 1) (by decide) (SSet.yonedaEquiv σP_map)).symm) (by
    rw [← (SSet.Edge.id x).tgt_eq, ← hσP_d₁, ← hσP_d₀]
    exact (P.δ_comp_δ_apply (i := 0) (j := 0) le_rfl (SSet.yonedaEquiv σP_map)).symm)
  let γ'P : SSet.Edge x y := SSet.Edge.mk (SSet.yonedaEquiv γ'P_map) (by
    rw [← δP.tgt_eq]
    change P.δ 1 (SSet.yonedaEquiv γ'P_map) = P.δ 0 (SSet.yonedaEquiv δP_map)
    rw [← hτP_d₂, ← hτP_d₀]
    exact (P.δ_comp_δ_apply (i := 0) (j := 1) (by decide) (SSet.yonedaEquiv τP_map)).symm) (by
    rw [← (SSet.Edge.id y).tgt_eq, ← hτP_d₁, ← hτP_d₀]
    exact (P.δ_comp_δ_apply (i := 0) (j := 0) le_rfl (SSet.yonedaEquiv τP_map)).symm)
  have hright : edgeHomotopyClass γP ≫ edgeHomotopyClass δP = 𝟙 _ := by
    exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk (e₀₁ := γP) (e₁₂ := δP) (e₀₂ := SSet.Edge.id x)
        (SSet.yonedaEquiv σP_map) hσP_d₂ hσP_d₀ hσP_d₁).toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have hleft_δ : edgeHomotopyClass δP ≫ edgeHomotopyClass γ'P = 𝟙 _ := by
    exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk (e₀₁ := δP) (e₁₂ := γ'P) (e₀₂ := SSet.Edge.id y)
        (SSet.yonedaEquiv τP_map) hτP_d₂ hτP_d₀ hτP_d₁).toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have hγ_eq : edgeHomotopyClass γP = edgeHomotopyClass γ'P := by
    calc
      edgeHomotopyClass γP = edgeHomotopyClass γP ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = edgeHomotopyClass γP ≫ (edgeHomotopyClass δP ≫ edgeHomotopyClass γ'P) := by rw [hleft_δ]
      _ = (edgeHomotopyClass γP ≫ edgeHomotopyClass δP) ≫ edgeHomotopyClass γ'P :=
        (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ edgeHomotopyClass γ'P := by rw [hright]
      _ = edgeHomotopyClass γ'P := Category.id_comp _
  exact ⟨⟨edgeHomotopyClass δP, hright, by rw [← hγ_eq] at hleft_δ; exact hleft_δ⟩⟩

private lemma ihom_stdSimplexZero_hom_ext {K X : SSet.{u}}
    {f g : K ⟶ (ihom (Δ[0] : SSet.{u})).obj X}
    (h : f ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        g ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) : f = g := by
  apply MonoidalClosed.uncurry_injective
  ext U ⟨a, b⟩
  have ha : a = (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    have h1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := by
      have hlt := ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      change _ < 1 at hlt; omega
    have h2 : ((SSet.stdSimplex.objEquiv ((Δ[0] : SSet.{u}).map
        (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).toOrderHom k).val = 0 := by
      have hlt := ((SSet.stdSimplex.objEquiv ((Δ[0] : SSet.{u}).map
        (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).toOrderHom k).isLt
      change _ < 1 at hlt; omega
    exact h1.trans h2.symm
  rw [ha]
  exact congrArg (fun φ ↦ φ.app U b) h

private lemma internalHomPrecomp_delta0_comp_eval0 (X : SSet.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  have h := internalHomPrecomp_comp_evaluationAtVertex (Q := X)
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  exact h

private lemma internalHomPrecomp_delta1_comp_eval0 (X : SSet.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  have h := internalHomPrecomp_comp_evaluationAtVertex (Q := X)
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  exact h

private lemma internalHomPrecomp_id_comp_eval0 (X : SSet.{u}) :
    internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
  internalHomPrecomp_comp_evaluationAtVertex (Q := X) (𝟙 (Δ[0] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma ihom_map_comp_eval {K X Y : SSet.{u}} (f : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map f ≫ internalHomEvaluationAtVertex K Y k =
      internalHomEvaluationAtVertex K X k ≫ f := by
  symm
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

private lemma ihom_map_comp_eval0 {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[0] : SSet.{u})).map f ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Y
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ f :=
  ihom_map_comp_eval f (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma arrowVertexOfEdge_eval1 {X : SSet.{u}} (f : X _⦋1⦌) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      X.δ (0 : Fin 2) f := by
  have h : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f) := by
    have h1 : SSet.unitHomEquiv X
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) := rfl
    rw [← h1]
    have h2 : MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
        internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
          SSet.yonedaEquiv.symm f := by
      unfold internalHomEvaluationAtVertex MonoidalClosed.curry'
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (_ ◁ _),
        MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
        ← Category.assoc, ← Category.assoc]
      have hlr : (λ_ (𝟙_ SSet.{u})).inv = (ρ_ (𝟙_ SSet.{u})).inv :=
        MonoidalCategory.unitors_inv_equal
      rw [hlr, ← MonoidalCategory.rightUnitor_inv_naturality]; simp
    rw [h2]
    change ((SSet.yonedaEquiv.symm f).app (op ⦋0⦌))
      (((Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app
        (op ⦋0⦌) PUnit.unit) = _
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    have hk : k.val = 0 := by have := k.isLt; change _ < 1 at this; omega
    have hk0 : k = 0 := Fin.ext hk
    subst hk0
    rfl
  rw [h, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]

private lemma arrowVertexOfEdge_eval0 {X : SSet.{u}} (f : X _⦋1⦌) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      X.δ (1 : Fin 2) f := by
  have h : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f) := by
    have h1 : SSet.unitHomEquiv X
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) := rfl
    rw [← h1]
    have h2 : MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
        internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          SSet.yonedaEquiv.symm f := by
      unfold internalHomEvaluationAtVertex MonoidalClosed.curry'
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (_ ◁ _),
        MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
        ← Category.assoc, ← Category.assoc]
      have hlr : (λ_ (𝟙_ SSet.{u})).inv = (ρ_ (𝟙_ SSet.{u})).inv :=
        MonoidalCategory.unitors_inv_equal
      rw [hlr, ← MonoidalCategory.rightUnitor_inv_naturality]; simp
    rw [h2]
    change ((SSet.yonedaEquiv.symm f).app (op ⦋0⦌))
      (((Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app
        (op ⦋0⦌) PUnit.unit) = _
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    have hk : k.val = 0 := by have := k.isLt; change _ < 1 at this; omega
    have hk0 : k = 0 := Fin.ext hk
    subst hk0
    rfl
  rw [h, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]

private lemma quasicategory_of_iso_local {X Y : SSet.{u}} (e : X ≅ Y) [SSet.Quasicategory Y] :
    SSet.Quasicategory X :=
  { hornFilling' := fun _ _ f h0 hn ↦ by
      obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hn (f ≫ e.hom)
      exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg, Category.assoc, e.hom_inv_id, Category.comp_id]⟩ }

private lemma castEndpoints_edge_local {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (h₀ : y₀ = x₀) (h₁ : y₁ = x₁) (e : SSet.Edge x₀ x₁) :
    (SSet.Edge.castEndpoints h₀ h₁ e).edge = e.edge := by
  subst h₀; subst h₁; rfl

private lemma ihom_arrow_edgeIsEquivalence_of_eval0_eval1
    {Q : SSet.QCat.{u}} (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : EdgeIsEquivalence ((SSet.Edge.mk' e).map
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))))
    (h1 : EdgeIsEquivalence ((SSet.Edge.mk' e).map
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))))) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  let _ : SSet.Quasicategory Q.obj := Q.property
  let _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj Q.obj) := quasicategory_ihom
  let KQ : SSet.QCat.{u} := ⟨(Δ[1] : SSet.{u}), quasicategory_of_iso_local (SSet.stdSimplex.isoNerve 1)⟩
  let v₀ := ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e
  let v₁ := ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e
  let f : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₀))
  let g : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₁))
  have hf : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom) = v₀ := by
    change SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₀))) = v₀
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hg : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom) = v₁ := by
    change SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₁))) = v₁
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.castEndpoints hf hg (SSet.Edge.mk' e)
  have he' : EdgeIsEquivalence e' := by
    apply internalHomPointwiseEquivalence
    intro k
    have hk : k = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
        k = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
      have hlt : (SSet.stdSimplex.obj₀Equiv k).val < 2 := (SSet.stdSimplex.obj₀Equiv k).isLt
      by_cases hzero : (SSet.stdSimplex.obj₀Equiv k).val = 0
      · left
        exact SSet.stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hzero)
      · right
        have hone : (SSet.stdSimplex.obj₀Equiv k).val = 1 := by omega
        exact SSet.stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hone)
    rcases hk with rfl | rfl
    · have hedge : (internalHomEdgeApp e' (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).edge =
          ((SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge := by
        unfold internalHomEdgeApp
        rw [castEndpoints_edge_local]
        exact congrArg
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌))
          (castEndpoints_edge_local hf hg (SSet.Edge.mk' e))
      exact edgeIsEquivalence_of_edge_eq_sec3
        (e₁ := internalHomEdgeApp e' (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (e₂ := (SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) hedge h0
    · have hedge : (internalHomEdgeApp e' (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).edge =
          ((SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge := by
        unfold internalHomEdgeApp
        rw [castEndpoints_edge_local]
        exact congrArg
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌))
          (castEndpoints_edge_local hf hg (SSet.Edge.mk' e))
      exact edgeIsEquivalence_of_edge_eq_sec3
        (e₁ := internalHomEdgeApp e' (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (e₂ := (SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) hedge h1
  have he_eq : (SSet.Edge.mk' e).edge = e'.edge := by
    exact (castEndpoints_edge_local hf hg (SSet.Edge.mk' e)).symm
  exact edgeIsEquivalence_of_edge_eq_sec3 (e₁ := SSet.Edge.mk' e) (e₂ := e') he_eq he'

namespace MetrizableBoundedComplexes

private lemma exists_directDG_vertex_lift_local (x : directDGEquivalenceForcingQCat.obj _⦋0⦌) :
    ∃ X : DirectDGSimplicialCategory,
      directDGCoherentNerveToLocalizedQCat.app (op ⦋0⦌)
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm X)) = x := by
  obtain ⟨x₀, hx₀⟩ := directDGCoherentNerveToLocalizedQCat_vertex_bijective.2 x
  obtain ⟨X, hX⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject x₀)
  refine ⟨X, ?_⟩
  have hx₀' : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X) = x₀ := congrArg (fun a ↦ a.as.as) hX
  rw [hx₀', hx₀]

/-- Right-roof vertical equivalence in the target (`δ 0`) base-change quasicategory `B_tgt`:
for every vertex `b` of `B_tgt`, there exists a 1-simplex `f_A` of `directDGHomotopyCoherentNerve`
and a vertical equivalence edge `σ : φ_tgt(arrowVertexOfEdge f_A) ⟶ b` in `B_tgt` lying strictly
over the degenerate edge at `fst(b)` in `Fun(Δ[0], N_dg)`. -/
private lemma exists_targetBaseChange_vertical_equiv
    (b : (arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj _⦋0⦌) :
    let v := (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    let ell := directDGCoherentNerveToLocalizedQCatMap
    let A := directDGHomotopyCoherentNerveQCat
    let L := directDGEquivalenceForcingQCat
    let B := arrowVertexBaseChangeQCat v ell
    let r₁ := (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
    let pL := internalHomPrecomp v L.obj
    ∃ (f_A : A.obj _⦋1⦌) (σ : B.obj _⦋1⦌),
      B.obj.δ (1 : Fin 2) σ =
        (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) ∧
      B.obj.δ (0 : Fin 2) σ = b ∧
      (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) ((pullback.fst r₁ pL).app (op ⦋0⦌) b) ∧
      EdgeIsEquivalence (SSet.Edge.mk' σ) := by
  intro v ell A L B r₁ pL
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj A.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let a0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋0⦌ := (pullback.fst r₁ pL).app (op ⦋0⦌) b
  let zA : A.obj _⦋0⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) a0
  obtain ⟨Y, hY_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject zA)
  have hY : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm Y) = zA := congrArg (fun u ↦ u.as.as) hY_ho
  obtain ⟨e_L, he_L⟩ := arrowVertexOfEdge_surj ((pullback.snd r₁ pL).app (op ⦋0⦌) b)
  have he_L_tgt : L.obj.δ (0 : Fin 2) e_L = ell.hom.app (op ⦋0⦌) zA := by
    rw [← arrowVertexOfEdge_eval1, he_L]
    have hpb := congrArg (fun φ ↦ φ.app (op ⦋0⦌) b) (pullback.condition (f := r₁) (g := pL))
    have h1 := congrArg
      ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)) hpb.symm
    have hlhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL ≫ pL).app (op ⦋0⦌) b) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL).app (op ⦋0⦌) b) := by
      change ((pullback.snd r₁ pL ≫ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc, internalHomPrecomp_delta0_comp_eval0]; rfl
    have hrhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.fst r₁ pL ≫ r₁).app (op ⦋0⦌) b) =
        ell.hom.app (op ⦋0⦌) zA := by
      change ((pullback.fst r₁ pL ≫ r₁) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc]; dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0, ihom_map_comp_eval0]; rfl
    rw [← hlhs, ← hrhs]; exact h1
  let xL : L.obj _⦋0⦌ := L.obj.δ (1 : Fin 2) e_L
  obtain ⟨X, hX⟩ := exists_directDG_vertex_lift_local xL
  have hY_L : ell.hom.app (op ⦋0⦌)
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y)) = L.obj.δ (0 : Fin 2) e_L := by
    rw [hY, he_L_tgt]
  let eEdge : SSet.Edge
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)))
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y))) :=
    SSet.Edge.mk e_L hX.symm hY_L.symm
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  obtain ⟨P, w, f, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_rightRoof_ordinary (X := X) (Y := Y) (edgeHomotopyClass eEdge)
  let f_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let ew := ((CategoryTheory.nerve.edgeMk w).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  let ef := ((CategoryTheory.nerve.edgeMk f).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csBot : SSet.Edge.CompStruct ew eEdge ef := compStructOfHomotopyCompEq ew eEdge ef hroof
  let csTop : SSet.Edge.CompStruct ef (SSet.Edge.id _) ef := SSet.Edge.CompStruct.compId ef
  have hdiag : L.obj.δ (1 : Fin 3) csTop.simplex = L.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sqL := arrowSquareMap csTop.simplex csBot.simplex hdiag
  have hcompat : (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) ≫ r₁ =
      sqL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext
    rw [Category.assoc, Category.assoc, Category.assoc sqL, internalHomPrecomp_delta0_comp_eval0]
    have hr₁_ev : r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0, ihom_map_comp_eval0]
    rw [hr₁_ev]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp sqL, arrowSquareMap_eval1, csTop.d₀]
    rw [← Category.assoc, ← edge_id_yonedaEquiv_local, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    have hid_map : ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom).app (op ⦋1⦌))
        (SSet.Edge.id a0).edge = (SSet.Edge.id (ell.hom.app (op ⦋0⦌) zA)).edge := by
      exact congrArg SSet.Edge.edge (SSet.Edge.map_id a0
        (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom))
    rw [hid_map, hY]; rfl
  let σ_map : (Δ[1] : SSet.{1}) ⟶ B.obj :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) sqL hcompat
  let σ : B.obj _⦋1⦌ := SSet.yonedaEquiv σ_map
  have hσ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) a0 := by
    change ((pullback.fst r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, ← edge_id_yonedaEquiv_local,
      Equiv.apply_symm_apply]; rfl
  have hσ_snd : (pullback.snd r₁ pL).app (op ⦋1⦌) σ = SSet.yonedaEquiv sqL := by
    change ((pullback.snd r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hsqL_equiv : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv sqL)) := by
    apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1
    · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge = ew.edge := by
        exact (arrowSquareMap_eval0 csTop.simplex csBot.simplex hdiag).trans csBot.d₂
      exact edgeIsEquivalence_of_edge_eq_sec3 hev0
        (directDGOrdinaryNerveToLocalizedQCat_inverts_generated w hw)
    · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge =
          (SSet.Edge.id (ell.hom.app (op ⦋0⦌)
            (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
              (CategoryTheory.nerveEquiv.symm Y)))).edge := by
        exact (arrowSquareMap_eval1 csTop.simplex csBot.simplex hdiag).trans csTop.d₀
      exact edgeIsEquivalence_of_edge_eq_sec3 hev1 (edgeIsEquivalence_id _)
  have hσ_equiv : EdgeIsEquivalence (SSet.Edge.mk' σ) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
    exact pullback_vertical_edge_isEquivalence r₁ pL σ a0 hσ_fst
      (edgeIsEquivalence_of_edge_eq_sec3 (by exact hσ_snd) hsqL_equiv)
  have hσ_d1 : B.obj.δ (1 : Fin 2) σ =
      (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_local]
      apply ihom_stdSimplexZero_hom_ext
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hfst_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL =
          internalHomPrecomp v A.obj := pullback.lift_fst _ _ _
      have h2 : (SSet.yonedaEquiv.symm ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌)
            (arrowVertexOfEdge f_A)) ≫ pullback.fst r₁ pL) ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
          SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) f_A) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply]
        change ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
        rw [← Category.assoc, hfst_phi, internalHomPrecomp_delta0_comp_eval0]
        exact arrowVertexOfEdge_eval1 f_A
      rw [h2, Equiv.apply_symm_apply]
      have hf_tgt : A.obj.δ (0 : Fin 2) f_A = zA := by
        rw [← hY]
        exact ((CategoryTheory.nerve.edgeMk f).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
      exact hf_tgt.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowSquareMap_src, csTop.d₂, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      have hsnd_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      change arrowVertexOfEdge ef.edge =
        ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌)
          (arrowVertexOfEdge f_A)
      rw [hsnd_phi]
      unfold arrowVertexOfEdge
      change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm ef.edge)) =
        SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom)
      congr 1
      apply MonoidalClosed.uncurry_injective
      unfold MonoidalClosed.curry'
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U ⟨u, _⟩
      change (SSet.yonedaEquiv.symm ef.edge).app U u =
        ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u)
      have hef_eq : SSet.yonedaEquiv.symm ef.edge = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hef_eq]; rfl
  have hσ_d0 : B.obj.δ (0 : Fin 2) σ = b := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_local]
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowSquareMap_tgt, csBot.d₀, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      exact he_L
  exact ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩

/-- Left-roof vertical equivalence in the source (`δ 1`) base-change quasicategory `B_src`:
for every vertex `b` of `B_src`, there exists a 1-simplex `f_A` of `directDGHomotopyCoherentNerve`
and a vertical equivalence edge `σ : b ⟶ φ_src(arrowVertexOfEdge f_A)` in `B_src` lying strictly
over the degenerate edge at `fst(b)` in `Fun(Δ[0], N_dg)`. -/
private lemma exists_sourceBaseChange_vertical_equiv
    (b : (arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj _⦋0⦌) :
    let v := (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    let ell := directDGCoherentNerveToLocalizedQCatMap
    let A := directDGHomotopyCoherentNerveQCat
    let L := directDGEquivalenceForcingQCat
    let B := arrowVertexBaseChangeQCat v ell
    let r₁ := (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
    let pL := internalHomPrecomp v L.obj
    ∃ (f_A : A.obj _⦋1⦌) (σ : B.obj _⦋1⦌),
      B.obj.δ (1 : Fin 2) σ = b ∧
      B.obj.δ (0 : Fin 2) σ =
        (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) ∧
      (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) ((pullback.fst r₁ pL).app (op ⦋0⦌) b) ∧
      EdgeIsEquivalence (SSet.Edge.mk' σ) := by
  intro v ell A L B r₁ pL
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj A.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let a0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋0⦌ := (pullback.fst r₁ pL).app (op ⦋0⦌) b
  let zA : A.obj _⦋0⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) a0
  obtain ⟨X, hX_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject zA)
  have hX : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X) = zA := congrArg (fun u ↦ u.as.as) hX_ho
  obtain ⟨e_L, he_L⟩ := arrowVertexOfEdge_surj ((pullback.snd r₁ pL).app (op ⦋0⦌) b)
  have he_L_src : L.obj.δ (1 : Fin 2) e_L = ell.hom.app (op ⦋0⦌) zA := by
    rw [← arrowVertexOfEdge_eval0, he_L]
    have hpb := congrArg (fun φ ↦ φ.app (op ⦋0⦌) b) (pullback.condition (f := r₁) (g := pL))
    have h1 := congrArg
      ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)) hpb.symm
    have hlhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL ≫ pL).app (op ⦋0⦌) b) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL).app (op ⦋0⦌) b) := by
      change ((pullback.snd r₁ pL ≫ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc, internalHomPrecomp_delta1_comp_eval0]; rfl
    have hrhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.fst r₁ pL ≫ r₁).app (op ⦋0⦌) b) =
        ell.hom.app (op ⦋0⦌) zA := by
      change ((pullback.fst r₁ pL ≫ r₁) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc]; dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0, ihom_map_comp_eval0]; rfl
    rw [← hlhs, ← hrhs]; exact h1
  let yL : L.obj _⦋0⦌ := L.obj.δ (0 : Fin 2) e_L
  obtain ⟨Y, hY⟩ := exists_directDG_vertex_lift_local yL
  have hX_L : ell.hom.app (op ⦋0⦌)
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)) = L.obj.δ (1 : Fin 2) e_L := by
    rw [hX, he_L_src]
  let eEdge : SSet.Edge
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)))
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y))) :=
    SSet.Edge.mk e_L hX_L.symm hY.symm
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  obtain ⟨Q, f, w, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_leftRoof_ordinary (X := X) (Y := Y) (edgeHomotopyClass eEdge)
  let f_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let ew := ((CategoryTheory.nerve.edgeMk w).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  let ef := ((CategoryTheory.nerve.edgeMk f).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csTop : SSet.Edge.CompStruct eEdge ew ef := compStructOfHomotopyCompEq eEdge ew ef hroof
  let csBot : SSet.Edge.CompStruct (SSet.Edge.id _) ef ef := SSet.Edge.CompStruct.idComp ef
  have hdiag : L.obj.δ (1 : Fin 3) csTop.simplex = L.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sqL := arrowSquareMap csTop.simplex csBot.simplex hdiag
  have hcompat : (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) ≫ r₁ =
      sqL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext
    rw [Category.assoc, Category.assoc, Category.assoc sqL, internalHomPrecomp_delta1_comp_eval0]
    have hr₁_ev : r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0, ihom_map_comp_eval0]
    rw [hr₁_ev]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp sqL, arrowSquareMap_eval0, csBot.d₂]
    rw [← Category.assoc, ← edge_id_yonedaEquiv_local, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    have hid_map : ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom).app (op ⦋1⦌))
        (SSet.Edge.id a0).edge = (SSet.Edge.id (ell.hom.app (op ⦋0⦌) zA)).edge := by
      exact congrArg SSet.Edge.edge (SSet.Edge.map_id a0
        (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom))
    rw [hid_map, hX]; rfl
  let σ_map : (Δ[1] : SSet.{1}) ⟶ B.obj :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) sqL hcompat
  let σ : B.obj _⦋1⦌ := SSet.yonedaEquiv σ_map
  have hσ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) a0 := by
    change ((pullback.fst r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, ← edge_id_yonedaEquiv_local,
      Equiv.apply_symm_apply]; rfl
  have hσ_snd : (pullback.snd r₁ pL).app (op ⦋1⦌) σ = SSet.yonedaEquiv sqL := by
    change ((pullback.snd r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hsqL_equiv : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv sqL)) := by
    apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1
    · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
          (SSet.Edge.id (ell.hom.app (op ⦋0⦌)
            (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
              (CategoryTheory.nerveEquiv.symm X)))).edge := by
        exact (arrowSquareMap_eval0 csTop.simplex csBot.simplex hdiag).trans csBot.d₂
      exact edgeIsEquivalence_of_edge_eq_sec3 hev0 (edgeIsEquivalence_id _)
    · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge = ew.edge := by
        exact (arrowSquareMap_eval1 csTop.simplex csBot.simplex hdiag).trans csTop.d₀
      exact edgeIsEquivalence_of_edge_eq_sec3 hev1
        (directDGOrdinaryNerveToLocalizedQCat_inverts_generated w hw)
  have hσ_equiv : EdgeIsEquivalence (SSet.Edge.mk' σ) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
    exact pullback_vertical_edge_isEquivalence r₁ pL σ a0 hσ_fst
      (edgeIsEquivalence_of_edge_eq_sec3 (by exact hσ_snd) hsqL_equiv)
  have hσ_d1 : B.obj.δ (1 : Fin 2) σ = b := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_local]
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowSquareMap_src, csTop.d₂, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      exact he_L
  have hσ_d0 : B.obj.δ (0 : Fin 2) σ =
      (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_local]
      apply ihom_stdSimplexZero_hom_ext
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hfst_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL =
          internalHomPrecomp v A.obj := pullback.lift_fst _ _ _
      have h2 : (SSet.yonedaEquiv.symm ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌)
            (arrowVertexOfEdge f_A)) ≫ pullback.fst r₁ pL) ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
          SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) f_A) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply]
        change ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
        rw [← Category.assoc, hfst_phi, internalHomPrecomp_delta1_comp_eval0]
        exact arrowVertexOfEdge_eval0 f_A
      rw [h2, Equiv.apply_symm_apply]
      have hf_src : A.obj.δ (1 : Fin 2) f_A = zA := by
        rw [← hX]
        exact ((CategoryTheory.nerve.edgeMk f).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
      exact hf_src.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowSquareMap_tgt, csBot.d₀, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      have hsnd_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      change arrowVertexOfEdge ef.edge =
        ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌)
          (arrowVertexOfEdge f_A)
      rw [hsnd_phi]
      unfold arrowVertexOfEdge
      change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm ef.edge)) =
        SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom)
      congr 1
      apply MonoidalClosed.uncurry_injective
      unfold MonoidalClosed.curry'
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U ⟨u, _⟩
      change (SSet.yonedaEquiv.symm ef.edge).app U u =
        ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u)
      have hef_eq : SSet.yonedaEquiv.symm ef.edge = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hef_eq]; rfl
  exact ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩

/-- Unconditional essential surjectivity of the target (`δ 0`) base-change first map
`arrowVertexBaseChangeFirstMap (δ 0) ell` on homotopy categories. -/
theorem directDG_targetBaseChangeFirstMap_essSurj :
    (SSet.hoFunctor.map (arrowVertexBaseChangeFirstMap
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj where
  mem_essImage b := by
    let _ : SSet.Quasicategory (arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj := (arrowVertexBaseChangeQCat _ _).property
    obtain ⟨f_A, σ, hd1, hd0, _, hσ_equiv⟩ := exists_targetBaseChange_vertical_equiv b.as.as
    let e : SSet.Edge _ b.as.as := SSet.Edge.mk σ hd1 hd0
    have he : EdgeIsEquivalence e := edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e) (e₂ := SSet.Edge.mk' σ) rfl hσ_equiv
    have : IsIso (edgeHomotopyClass e) := he
    exact ⟨homotopyObject (arrowVertexOfEdge f_A), ⟨asIso (edgeHomotopyClass e)⟩⟩

/-- Unconditional essential surjectivity of the source (`δ 1`) base-change first map
`arrowVertexBaseChangeFirstMap (δ 1) ell` on homotopy categories. -/
theorem directDG_sourceBaseChangeFirstMap_essSurj :
    (SSet.hoFunctor.map (arrowVertexBaseChangeFirstMap
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj where
  mem_essImage b := by
    let _ : SSet.Quasicategory (arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj := (arrowVertexBaseChangeQCat _ _).property
    obtain ⟨f_A, σ, hd1, hd0, _, hσ_equiv⟩ := exists_sourceBaseChange_vertical_equiv b.as.as
    let e : SSet.Edge b.as.as _ := SSet.Edge.mk σ hd1 hd0
    have he : EdgeIsEquivalence e := edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e) (e₂ := SSet.Edge.mk' σ) rfl hσ_equiv
    have : IsIso (edgeHomotopyClass e) := he
    exact ⟨homotopyObject (arrowVertexOfEdge f_A), ⟨(asIso (edgeHomotopyClass e)).symm⟩⟩

/-! ### Section 3.3: Calculus-of-Fractions Marking Reflection -/

private lemma hom_apply_eq_sec3 {α β : Type u} {f g : α ⟶ β} (h : f = g) (x : α) :
    f x = g x := congrArg (fun k ↦ k x) h

private lemma natTrans_delta_apply_sec3 {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    Y.δ i (f.app (op ⦋n + 1⦌) x) = f.app (op ⦋n⦌) (X.δ i x) :=
  (hom_apply_eq_sec3 (f.naturality (SimplexCategory.δ i).op) x).symm

private lemma edgeIsEquivalence_mk'_of_eq {Q : SSet.{u}} [SSet.Quasicategory Q]
    {a b : Q _⦋1⦌} (h : a = b) (hb : EdgeIsEquivalence (SSet.Edge.mk' b)) :
    EdgeIsEquivalence (SSet.Edge.mk' a) :=
  edgeIsEquivalence_of_edge_eq_sec3 (e₁ := SSet.Edge.mk' a) (e₂ := SSet.Edge.mk' b) h hb

private lemma edgeIsEquivalence_mk'_map {P Q : SSet.{u}} [SSet.Quasicategory P] [SSet.Quasicategory Q]
    (F : P ⟶ Q) {a : P _⦋1⦌} (ha : EdgeIsEquivalence (SSet.Edge.mk' a)) :
    EdgeIsEquivalence (SSet.Edge.mk' (F.app (op ⦋1⦌) a)) :=
  edgeIsEquivalence_of_edge_eq_sec3
    (e₁ := SSet.Edge.mk' (F.app (op ⦋1⦌) a))
    (e₂ := (SSet.Edge.mk' a).map F) rfl (EdgeIsEquivalence.map ha F)

private lemma arrowSquareMap_comp_ihom_map {P Q : SSet.{u}} (F : P ⟶ Q)
    (σ₀ σ₁ : P _⦋2⦌) (hdiag : P.δ (1 : Fin 3) σ₀ = P.δ (1 : Fin 3) σ₁)
    (hdiag' : Q.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ₀) = Q.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ₁)) :
    arrowSquareMap (F.app (op ⦋2⦌) σ₀) (F.app (op ⦋2⦌) σ₁) hdiag' =
      arrowSquareMap σ₀ σ₁ hdiag ≫ (ihom (Δ[1] : SSet.{u})).map F := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right]
  unfold arrowSquareMap
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  ext U ⟨a, b⟩
  change (arrowSquareUncurry _ _ _).app U (a, b) = F.app U ((arrowSquareUncurry _ _ _).app U (a, b))
  unfold arrowSquareUncurry
  change (if ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤ (SSet.stdSimplex.objEquiv a).toOrderHom k
      then Q.map (shuffle2Map a b).op (F.app (op ⦋2⦌) σ₀)
      else Q.map (shuffle2Map a b).op (F.app (op ⦋2⦌) σ₁)) =
    F.app U (if ∀ k, (SSet.stdSimplex.objEquiv b).toOrderHom k ≤ (SSet.stdSimplex.objEquiv a).toOrderHom k
      then P.map (shuffle2Map a b).op σ₀
      else P.map (shuffle2Map a b).op σ₁)
  split_ifs
  · exact (hom_apply_eq_sec3 (F.naturality (shuffle2Map a b).op) σ₀).symm
  · exact (hom_apply_eq_sec3 (F.naturality (shuffle2Map a b).op) σ₁).symm

private lemma arrowVertexOfEdge_injective {Q : SSet.{u}} {e₁ e₂ : Q _⦋1⦌}
    (h : arrowVertexOfEdge e₁ = arrowVertexOfEdge e₂) : e₁ = e₂ := by
  unfold arrowVertexOfEdge at h
  have h1 := (SSet.unitHomEquiv _).injective h
  have h2 := congrArg MonoidalClosed.uncurry h1
  unfold MonoidalClosed.curry' at h2
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at h2
  exact SSet.yonedaEquiv.symm.injective ((cancel_epi (ρ_ (Δ[1] : SSet.{u})).hom).mp h2)

private lemma edgeIsEquivalence_d1_of_d2_d0 {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)))
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) := by
  have hd01 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd00 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ) :=
    congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))
  let e2 := SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)
  let e0 := SSet.Edge.mk (Q.δ (0 : Fin 3) σ) hd01 rfl
  let e1 := SSet.Edge.mk (Q.δ (1 : Fin 3) σ) hd11 hd00
  have hcomp : SSet.Edge.CompStruct e2 e0 e1 := ⟨σ, rfl, rfl, rfl⟩
  have h0' : EdgeIsEquivalence e0 :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e0) (e₂ := SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) rfl h0
  have h1' : EdgeIsEquivalence e1 := by
    unfold EdgeIsEquivalence at h2 h0' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    rw [← hcomp_eq]
    exact inferInstance
  exact edgeIsEquivalence_of_edge_eq_sec3 (e₁ := SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) (e₂ := e1) rfl h1'

private lemma edgeIsEquivalence_d0_of_d2_d1 {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)))
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) := by
  have hd01 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd00 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ) :=
    congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))
  let e2 := SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)
  let e0 := SSet.Edge.mk (Q.δ (0 : Fin 3) σ) hd01 rfl
  let e1 := SSet.Edge.mk (Q.δ (1 : Fin 3) σ) hd11 hd00
  have hcomp : SSet.Edge.CompStruct e2 e0 e1 := ⟨σ, rfl, rfl, rfl⟩
  have h1' : EdgeIsEquivalence e1 :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e1) (e₂ := SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) rfl h1
  have h0' : EdgeIsEquivalence e0 := by
    unfold EdgeIsEquivalence at h2 h1' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    exact IsIso.of_isIso_fac_left hcomp_eq
  exact edgeIsEquivalence_of_edge_eq_sec3 (e₁ := SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) (e₂ := e0) rfl h0'

private lemma edgeIsEquivalence_d2_of_d1_d0 {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)))
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)) := by
  have hd01 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd00 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ) :=
    congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))
  let e2 := SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)
  let e0 := SSet.Edge.mk (Q.δ (0 : Fin 3) σ) hd01 rfl
  let e1 := SSet.Edge.mk (Q.δ (1 : Fin 3) σ) hd11 hd00
  have hcomp : SSet.Edge.CompStruct e2 e0 e1 := ⟨σ, rfl, rfl, rfl⟩
  have h1' : EdgeIsEquivalence e1 :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e1) (e₂ := SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) rfl h1
  have h0' : EdgeIsEquivalence e0 :=
    edgeIsEquivalence_of_edge_eq_sec3 (e₁ := e0) (e₂ := SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) rfl h0
  have h2' : EdgeIsEquivalence e2 := by
    unfold EdgeIsEquivalence at h1' h0' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    exact IsIso.of_isIso_fac_right hcomp_eq
  exact edgeIsEquivalence_of_edge_eq_sec3 (e₁ := SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)) (e₂ := e2) rfl h2'

/-- Lift a composable pair `(u, v)` in `pullback r₁ pL` over a prescribed 2-simplex `t` in `X`
whenever `pL` is an inner fibration. -/
private lemma pullback_horn21_lift_over {X Y Z : SSet.{u}}
    (r₁ : X ⟶ Z) (pL : Y ⟶ Z) [SSet.InnerFibration pL]
    (u v : (pullback r₁ pL) _⦋1⦌) (t : X _⦋2⦌)
    (huv : (pullback r₁ pL).δ (0 : Fin 2) u = (pullback r₁ pL).δ (1 : Fin 2) v)
    (hu : (pullback.fst r₁ pL).app (op ⦋1⦌) u = X.δ (2 : Fin 3) t)
    (hv : (pullback.fst r₁ pL).app (op ⦋1⦌) v = X.δ (0 : Fin 3) t) :
    ∃ α : (pullback r₁ pL) _⦋2⦌,
      (pullback r₁ pL).δ (2 : Fin 3) α = u ∧
      (pullback r₁ pL).δ (0 : Fin 3) α = v ∧
      (pullback.fst r₁ pL).app (op ⦋2⦌) α = t := by
  have huvY : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u ≫ pullback.snd r₁ pL =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm v ≫ pullback.snd r₁ pL := by
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    exact congrArg ((pullback.snd r₁ pL).app (op ⦋0⦌)) huv
  let hornY : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ Y :=
    SSet.horn₂₁.isPushout.desc
      (SSet.yonedaEquiv.symm u ≫ pullback.snd r₁ pL)
      (SSet.yonedaEquiv.symm v ≫ pullback.snd r₁ pL) huvY
  have hsq : CommSq hornY (SSet.horn.{u} 2 (1 : Fin 3)).ι pL (SSet.yonedaEquiv.symm t ≫ r₁) := by
    constructor
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, Category.assoc, pullback.condition.symm,
        ← Category.assoc]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
      rw [← Category.assoc, ← Category.assoc, hι]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_delta_comp_local,
        Equiv.apply_symm_apply]
      exact hu
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, Category.assoc, pullback.condition.symm,
        ← Category.assoc]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
      rw [← Category.assoc, ← Category.assoc, hι]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_delta_comp_local,
        Equiv.apply_symm_apply]
      exact hv
  have : HasLiftingProperty (SSet.horn.{u} 2 (1 : Fin 3)).ι pL :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let αY : (Δ[2] : SSet.{u}) ⟶ Y := hsq.lift
  let α_map : (Δ[2] : SSet.{u}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.yonedaEquiv.symm t) αY hsq.fac_right.symm
  refine ⟨SSet.yonedaEquiv α_map, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hu.symm
    · rw [Category.assoc, pullback.lift_snd]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
      rw [← hι, Category.assoc, hsq.fac_left, SSet.horn₂₁.isPushout.inl_desc]
  · rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hv.symm
    · rw [Category.assoc, pullback.lift_snd]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
      rw [← hι, Category.assoc, hsq.fac_left, SSet.horn₂₁.isPushout.inr_desc]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- **Unconditional marking reflection for the target (`δ 0`) base-change first map**:
if a functor `G : B_tgt ⟶ Q` inverts the image of `pointwiseEdgeMarking Δ[1] directDGQCatEdgeMarking`
under `arrowVertexBaseChangeFirstMap (δ 0) ell`, then `G` inverts the full base-change marking
`arrowVertexBaseChangeEdgeMarking (δ 0) directDGQCatEdgeMarking ell`. -/
theorem directDG_targetBaseChangeFirstMap_reflectsMarking
    (Q : SSet.QCat.{1})
    (G : arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap ⟶ Q)
    (hG : InvertsMarkedEdges
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      ((arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom ≫ G.hom)) :
    InvertsMarkedEdges
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) G.hom := by
  let v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) := SSet.stdSimplex.δ (0 : Fin 2)
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let B := arrowVertexBaseChangeQCat v ell
  let r₁ : (ihom (Δ[0] : SSet.{1})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
  have hr₁_eq : r₁ = (ihom (Δ[0] : SSet.{1})).map ell.hom := by
    dsimp [r₁]; rw [show internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj = 𝟙 _ by unfold internalHomPrecomp; simp]; exact Category.comp_id _
  let pL : (ihom (Δ[1] : SSet.{1})).obj L.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    internalHomPrecomp v L.obj
  let φ := arrowVertexBaseChangeFirstMap v ell
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
  intro e_B he_B
  let e0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌ := (pullback.fst r₁ pL).app (op ⦋1⦌) e_B
  let e_A : A.obj _⦋1⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) e0
  have he_A_marked : directDGQCatEdgeMarking.marked e_A :=
    he_B.1 (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have heB_snd_equiv : EdgeIsEquivalence ((SSet.Edge.mk' e_B).map (pullback.snd r₁ pL)) :=
    he_B.2
  -- Step 1: Vertical equivalence σ : φ(arrowVertexOfEdge f_A) ⟶ d₁(e_B) over σ₀(d₁ e0).
  obtain ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩ :=
    exists_targetBaseChange_vertical_equiv (B.obj.δ (1 : Fin 2) e_B)
  -- Step 2: Lift (σ, e_B) over t0 = σ₀(e0) in Fun(Δ[0], A).
  let t0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 2) e0
  have ht0_d2 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t0 =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
        (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e0) := by
    simpa [t0] using (hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_gt
      (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0)
  have ht0_d0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t0 = e0 := by
    simpa [t0] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e0
  have hσ_fst' : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t0 := by
    rw [hσ_fst, ht0_d2]
    congr 1
    exact (natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (1 : Fin 2) e_B).symm
  obtain ⟨α_B, hα_d2, hα_d0, hα_fst⟩ :=
    pullback_horn21_lift_over r₁ pL σ e_B t0 hσ_d0 hσ_fst' ht0_d0.symm
  let τ : B.obj _⦋1⦌ := B.obj.δ (1 : Fin 3) α_B
  have hτ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) τ = e0 := by
    change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = e0
    rw [← natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (1 : Fin 3) α_B]
    rw [hα_fst]
    simpa [t0] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e0
  have hτ_d1 : B.obj.δ (1 : Fin 2) τ = φ.hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    have h1 : (pullback r₁ pL).δ (1 : Fin 2) ((pullback r₁ pL).δ (2 : Fin 3) α_B) =
        (pullback r₁ pL).δ (1 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) :=
      hom_apply_eq_sec3 ((pullback r₁ pL).δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)) α_B
    change (pullback r₁ pL).δ (1 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = _
    rw [← h1, hα_d2]
    exact hσ_d1
  have hτ_snd_equiv : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) σ := by
        rw [← hα_d2]
        exact natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (2 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq (edgeIsEquivalence_mk'_map (pullback.snd r₁ pL) hσ_equiv)
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) e_B := by
        rw [← hα_d0]
        exact natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (0 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq
        (edgeIsEquivalence_of_edge_eq_sec3
          (e₁ := SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) e_B))
          (e₂ := (SSet.Edge.mk' e_B).map (pullback.snd r₁ pL)) rfl heB_snd_equiv)
    have h1 := edgeIsEquivalence_d1_of_d2_d0 ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) h2 h0
    have heq1 : (pullback.snd r₁ pL).app (op ⦋1⦌) τ =
        ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 3) ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) :=
      (natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (1 : Fin 3) α_B).symm
    exact edgeIsEquivalence_mk'_of_eq heq1 h1
  -- Step 3: Decompose snd(τ) as arrowSquareMap τ₀ τ₁ hτ_diag.
  obtain ⟨τ₀, τ₁, hτ_diag, hτ_eq⟩ := arrowSquareMap_of_edge ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)
  have hτ0_d2 : L.obj.δ (2 : Fin 3) τ₀ = ell.hom.app (op ⦋1⦌) f_A := by
    apply arrowVertexOfEdge_injective
    have hsrc : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = arrowVertexOfEdge (L.obj.δ (2 : Fin 3) τ₀) := by
      rw [← hτ_eq]; exact arrowSquareMap_src τ₀ τ₁ hτ_diag
    rw [← hsrc]
    have hnat := natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (1 : Fin 2) τ
    rw [hnat]
    erw [hτ_d1]
    have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
        internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
      pullback.lift_snd _ _ _
    change (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
    rw [hsnd_phi]
    unfold arrowVertexOfEdge
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
      internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom) = _
    congr 1
    apply MonoidalClosed.uncurry_injective
    unfold MonoidalClosed.curry'
    have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
      unfold internalHomPrecomp; simp
    rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    ext U ⟨u, _⟩
    change ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u) =
      (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A)).app U u
    have hsym : SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A) = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hsym]; rfl
  have hτ0_d0 : L.obj.δ (0 : Fin 3) τ₀ = ell.hom.app (op ⦋1⦌) e_A := by
    have hev1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = L.obj.δ (0 : Fin 3) τ₀ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval1 τ₀ τ₁ hτ_diag
    rw [← hev1]
    have hcond : (pullback.snd r₁ pL ≫ pL).app (op ⦋1⦌) τ = (pullback.fst r₁ pL ≫ r₁).app (op ⦋1⦌) τ :=
      hom_apply_eq_sec3 (congrArg (fun f : B.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj ↦ f.app (op ⦋1⦌))
        pullback.condition.symm) τ
    have hcond' := congrArg ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌)) hcond
    have hlhs : (pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
      internalHomPrecomp_delta0_comp_eval0 L.obj
    have hrhs : (r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      rw [hr₁_eq]
      exact ihom_map_comp_eval ell.hom (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    change (pullback.snd r₁ pL ≫ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ =
      (pullback.fst r₁ pL ≫ r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ at hcond'
    rw [hlhs, hrhs] at hcond'
    simpa [e_A, hτ_fst] using hcond'
  have hτ1_d2_equiv : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) τ₁)) := by
    have hev0 : ((SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge = L.obj.δ (2 : Fin 3) τ₁ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval0 τ₀ τ₁ hτ_diag
    exact edgeIsEquivalence_of_edge_eq_sec3
      (e₁ := SSet.Edge.mk' (L.obj.δ (2 : Fin 3) τ₁))
      (e₂ := (SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
      hev0.symm (EdgeIsEquivalence.map hτ_snd_equiv _)
  -- Step 4: Compose f_A and e_A in A via Λ[2, 1], and build sqA in Fun(Δ[1], A).
  have hfe_match : A.obj.δ (0 : Fin 2) f_A = A.obj.δ (1 : Fin 2) e_A := by
    have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
      pullback.lift_fst _ _ _
    have h1 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (1 : Fin 2) τ)) =
        A.obj.δ (0 : Fin 2) f_A := by
      rw [hτ_d1]
      change (φ.hom ≫ pullback.fst r₁ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [← Category.assoc, hfst_phi, internalHomPrecomp_delta0_comp_eval0]
      exact arrowVertexOfEdge_eval1 f_A
    have h2 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (1 : Fin 2) τ)) =
        A.obj.δ (1 : Fin 2) e_A := by
      have hnat1 := natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (1 : Fin 2) τ
      have hnat2 := natTrans_delta_apply_sec3 (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (1 : Fin 2) e0
      erw [← hnat1, hτ_fst]
      exact hnat2.symm
    exact h1.symm.trans h2
  have hhornA_compat : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f_A =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_A := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    exact hfe_match
  obtain ⟨σA_map, hσA_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm f_A) (SSet.yonedaEquiv.symm e_A) hhornA_compat)
  let σA : A.obj _⦋2⦌ := SSet.yonedaEquiv σA_map
  have hσA_d2 : A.obj.δ (2 : Fin 3) σA = f_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inl_desc] at hface
    rw [← yonedaEquiv_delta_comp_local, ← hface, Equiv.apply_symm_apply]
  have hσA_d0 : A.obj.δ (0 : Fin 3) σA = e_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inr_desc] at hface
    rw [← yonedaEquiv_delta_comp_local, ← hface, Equiv.apply_symm_apply]
  let g_A : A.obj _⦋1⦌ := A.obj.δ (1 : Fin 3) σA
  have hdiagA : A.obj.δ (1 : Fin 3) σA = A.obj.δ (1 : Fin 3) (A.obj.σ (0 : Fin 2) g_A) := by
    symm
    simpa [g_A] using hom_apply_eq_sec3 (A.obj.δ_comp_σ_succ (i := (0 : Fin 2))) g_A
  let sqA : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap σA (A.obj.σ (0 : Fin 2) g_A) hdiagA
  have hsqA_marked : (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking).marked
      (SSet.yonedaEquiv sqA) := by
    intro x
    rcases (show SSet.stdSimplex.obj₀Equiv x = (0 : Fin 2) ∨ SSet.stdSimplex.obj₀Equiv x = (1 : Fin 2) by
      generalize SSet.stdSimplex.obj₀Equiv x = k; fin_cases k <;> simp) with hx | hx
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) =
          A.obj.σ (0 : Fin 1) (A.obj.δ (1 : Fin 2) g_A) := by
        rw [arrowSquareMap_eval0]
        simpa [g_A] using hom_apply_eq_sec3 (A.obj.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) g_A
      rw [hev0]
      exact directDGQCatEdgeMarking.id_marked _
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A := by
        rw [arrowSquareMap_eval1, hσA_d0]
      rw [hev1]
      exact he_A_marked
  have hG_sqA : EdgeIsEquivalence (SSet.Edge.mk' (G.hom.app (op ⦋1⦌)
      (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA)))) :=
    edgeIsEquivalence_of_edge_eq_sec3
      (e₁ := SSet.Edge.mk' (G.hom.app (op ⦋1⦌) (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA))))
      (e₂ := (SSet.Edge.mk' (SSet.yonedaEquiv sqA)).map (φ.hom ≫ G.hom))
      rfl (hG (SSet.yonedaEquiv sqA) hsqA_marked)
  -- Step 5: Fill Λ[3, 1] horn in L on (F0 = σ₁(ell e_A), F2 = τ₀, F3 = ell σA).
  let F0 : L.obj _⦋2⦌ := L.obj.σ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A)
  let F2 : L.obj _⦋2⦌ := τ₀
  let F3 : L.obj _⦋2⦌ := ell.hom.app (op ⦋2⦌) σA
  have hF12 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    have hl : L.obj.δ (2 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F0] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_succ (i := (1 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    have hr : L.obj.δ (0 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A := by
      exact (natTrans_delta_apply_sec3 ell.hom (0 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d0)
    exact hl.trans hr.symm
  have hF13 : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F2 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    have hl : L.obj.δ (1 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F0] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_self (i := (1 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hl.trans hτ0_d0.symm
  have hF23 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F2 =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    have hr : L.obj.δ (2 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) f_A := by
      exact (natTrans_delta_apply_sec3 ell.hom (2 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d2)
    exact hτ0_d2.trans hr.symm
  obtain ⟨T0_map, hT0_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₃₁.desc (SSet.yonedaEquiv.symm F0) (SSet.yonedaEquiv.symm F2) (SSet.yonedaEquiv.symm F3)
      hF12 hF13 hF23)
  let T0 : L.obj _⦋3⦌ := SSet.yonedaEquiv T0_map
  have hT0_d0 : L.obj.δ (0 : Fin 4) T0 = F0 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₁.ι₀ ≫ k) hT0_ext
    have hmap : SSet.yonedaEquiv.symm F0 = SSet.stdSimplex.δ (0 : Fin 4) ≫ T0_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_local, ← hmap, Equiv.apply_symm_apply]
  have hT0_d2 : L.obj.δ (2 : Fin 4) T0 = F2 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₁.ι₂ ≫ k) hT0_ext
    have hmap : SSet.yonedaEquiv.symm F2 = SSet.stdSimplex.δ (2 : Fin 4) ≫ T0_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_local, ← hmap, Equiv.apply_symm_apply]
  have hT0_d3 : L.obj.δ (3 : Fin 4) T0 = F3 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₁.ι₃ ≫ k) hT0_ext
    have hmap : SSet.yonedaEquiv.symm F3 = SSet.stdSimplex.δ (3 : Fin 4) ≫ T0_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_local, ← hmap, Equiv.apply_symm_apply]
  -- Step 6: Build the 3-shuffle prism arrowPrismMap T0 T1 T2 in Fun(Δ[1], L) and lift to B.
  let T1 : L.obj _⦋3⦌ := L.obj.σ (0 : Fin 3) (L.obj.δ (1 : Fin 4) T0)
  let T2 : L.obj _⦋3⦌ := L.obj.σ (0 : Fin 3) τ₁
  have hT01 : L.obj.δ (1 : Fin 4) T0 = L.obj.δ (1 : Fin 4) T1 := by
    symm
    simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_succ (i := (0 : Fin 3))) (L.obj.δ (1 : Fin 4) T0)
  have hT12 : L.obj.δ (2 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
    have hl : L.obj.δ (2 : Fin 4) T1 = L.obj.σ (0 : Fin 2) (L.obj.δ (1 : Fin 3) (L.obj.δ (1 : Fin 4) T0)) := by
      simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_gt (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide))
        (L.obj.δ (1 : Fin 4) T0)
    have hr : L.obj.δ (2 : Fin 4) T2 = L.obj.σ (0 : Fin 2) (L.obj.δ (1 : Fin 3) τ₁) := by
      simpa [T2] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_gt (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide)) τ₁
    rw [hl, hr]
    congr 1
    have hdd := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T0
    change L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T0) = L.obj.δ (1 : Fin 3) (L.obj.δ (1 : Fin 4) T0) at hdd
    rw [← hdd, hT0_d2]
    exact hτ_diag
  let prismL : (Δ[2] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowPrismMap T0 T1 T2 hT01 hT12
  let t1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (1 : Fin 2) e0
  have hprism_compat : SSet.yonedaEquiv.symm t1 ≫ r₁ = prismL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext
    apply SSet.yonedaEquiv.injective
    have hl : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm t1 ≫ r₁) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F0 := by
      rw [hr₁_eq, Category.assoc, ihom_map_comp_eval, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := hom_apply_eq_sec3 ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).naturality (SimplexCategory.σ (1 : Fin 2)).op) e0
      have hnat2 := hom_apply_eq_sec3 (ell.hom.naturality (SimplexCategory.σ (1 : Fin 2)).op) e_A
      change ell.hom.app (op ⦋2⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t1) = F0
      rw [show (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t1 = A.obj.σ (1 : Fin 2) e_A from hnat]
      exact hnat2
    have hr : SSet.yonedaEquiv ((prismL ≫ pL) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F0 := by
      rw [Category.assoc, internalHomPrecomp_delta0_comp_eval0, SSet.yonedaEquiv_comp]
      exact (arrowPrismMap_eval1 T0 T1 T2 hT01 hT12).trans hT0_d0
    exact hl.trans hr.symm
  let P_map : (Δ[2] : SSet.{1}) ⟶ B.obj :=
    pullback.lift (SSet.yonedaEquiv.symm t1) prismL hprism_compat
  let P_B : B.obj _⦋2⦌ := SSet.yonedaEquiv P_map
  -- Check the three faces of P_B: d₂ P_B = φ(sqA), d₁ P_B = τ, d₀ P_B is a vertical equivalence.
  have hPB_d2 : B.obj.δ (2 : Fin 3) P_B = φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA) := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply ihom_stdSimplexZero_hom_ext
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
      have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
        pullback.lift_fst _ _ _
      have h1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t1 = e0 := by
        simpa [t1] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e0
      rw [h1]
      have hr : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA)) ≫
          pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = e_A := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply]
        change (φ.hom ≫ pullback.fst r₁ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        rw [← Category.assoc, hfst_phi, internalHomPrecomp_delta0_comp_eval0]
        exact (arrowSquareMap_eval1 σA (A.obj.σ (0 : Fin 2) g_A) hdiagA).trans hσA_d0
      exact hr.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowPrismMap_d2]
      have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) _) =
        (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋1⦌) (SSet.yonedaEquiv sqA)
      rw [hsnd_phi]
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      have hT1_d3 : L.obj.δ (3 : Fin 4) T1 = ell.hom.app (op ⦋2⦌) (A.obj.σ (0 : Fin 2) g_A) := by
        have hl : L.obj.δ (3 : Fin 4) T1 = L.obj.σ (0 : Fin 2) (L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T0)) := by
          simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_gt (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide))
            (L.obj.δ (1 : Fin 4) T0)
        have hdd := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T0
        change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T0) at hdd
        rw [hl, ← hdd, hT0_d3]
        have hnat1 := natTrans_delta_apply_sec3 ell.hom (1 : Fin 3) σA
        have hnat2 := hom_apply_eq_sec3 (ell.hom.naturality (SimplexCategory.σ (0 : Fin 2)).op) g_A
        change L.obj.σ (0 : Fin 2) (L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA)) = _
        rw [show L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) = ell.hom.app (op ⦋1⦌) g_A from hnat1]
        exact hnat2.symm
      have hdiagL : L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) =
          L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) (A.obj.σ (0 : Fin 2) g_A)) := by
        rw [natTrans_delta_apply_sec3, natTrans_delta_apply_sec3, hdiagA]
      trans arrowSquareMap (ell.hom.app (op ⦋2⦌) σA) (ell.hom.app (op ⦋2⦌) (A.obj.σ (0 : Fin 2) g_A)) hdiagL
      · congr 1
      · exact arrowSquareMap_comp_ihom_map ell.hom σA (A.obj.σ (0 : Fin 2) g_A) hdiagA hdiagL
  have hPB_d1 : B.obj.δ (1 : Fin 3) P_B = τ := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [hτ_fst]
      simpa [t1] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e0
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowPrismMap_d1, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [← hτ_eq]
      have hT2_d1 : L.obj.δ (1 : Fin 4) T2 = τ₁ := by
        simpa [T2] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_succ (i := (0 : Fin 3))) τ₁
      congr 1
      congr 1
  have hPB_d0_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (0 : Fin 3) P_B)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have hfst : (pullback.fst r₁ pL).app (op ⦋1⦌) (B.obj.δ (0 : Fin 3) P_B) =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
          (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e0) := by
      change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (0 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (0 : Fin 3) P_B]
      have hP_fst : (pullback.fst r₁ pL).app (op ⦋2⦌) P_B = t1 := by
        change ((pullback.fst r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = t1
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      rw [hP_fst]
      simpa [t1] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_le
        (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
    have hdiag0 : L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T1) =
        L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T2) := by
      have h1 := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T1
      have h2 := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
      change L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T1) = L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T1) at h1
      change L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T2) at h2
      rw [← h1, ← h2, hT12]
    have hsnd : (pullback.snd r₁ pL).app (op ⦋1⦌) (B.obj.δ (0 : Fin 3) P_B) =
        SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0) := by
      change (pullback.snd r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (0 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (0 : Fin 3) P_B]
      have hP_snd : (pullback.snd r₁ pL).app (op ⦋2⦌) P_B = SSet.yonedaEquiv prismL := by
        change ((pullback.snd r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      rw [hP_snd]
      exact arrowPrismMap_d0 T0 T1 T2 hT01 hT12
    have hsnd_equiv : EdgeIsEquivalence
        ((SSet.Edge.mk' (B.obj.δ (0 : Fin 3) P_B)).map (pullback.snd r₁ pL)) := by
      apply edgeIsEquivalence_of_edge_eq_sec3
        (e₁ := (SSet.Edge.mk' (B.obj.δ (0 : Fin 3) P_B)).map (pullback.snd r₁ pL))
        (e₂ := SSet.Edge.mk' (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0)))
        hsnd
      apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1
      · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
            (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) τ₁)).edge := by
          change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
            (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0)) =
            L.obj.δ (2 : Fin 3) τ₁
          rw [arrowSquareMap_eval0]
          have hT2_d0 : L.obj.δ (0 : Fin 4) T2 = τ₁ := by
            simpa [T2] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_self (i := (0 : Fin 3))) τ₁
          rw [hT2_d0]
        exact edgeIsEquivalence_of_edge_eq_sec3 hev0 hτ1_d2_equiv
      · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge =
            (SSet.Edge.id (L.obj.δ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A))).edge := by
          change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
            (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0)) = _
          rw [arrowSquareMap_eval1]
          have hT1_d0 : L.obj.δ (0 : Fin 4) T1 = L.obj.δ (1 : Fin 4) T0 := by
            simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_self (i := (0 : Fin 3))) (L.obj.δ (1 : Fin 4) T0)
          rw [hT1_d0]
          have hdd := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (0 : Fin 3)) (by decide)) T0
          change L.obj.δ (0 : Fin 3) (L.obj.δ (1 : Fin 4) T0) = L.obj.δ (0 : Fin 3) (L.obj.δ (0 : Fin 4) T0) at hdd
          rw [hdd, hT0_d0]
          simpa [F0] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide))
            (ell.hom.app (op ⦋1⦌) e_A)
        exact edgeIsEquivalence_of_edge_eq_sec3 hev1 (edgeIsEquivalence_id _)
    exact pullback_vertical_edge_isEquivalence r₁ pL (B.obj.δ (0 : Fin 3) P_B)
      (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e0) hfst hsnd_equiv
  -- Step 7: 2-out-of-3 on G(P_B) gives G(τ) equiv, then 2-out-of-3 on G(α_B) gives G(e_B) equiv.
  have hG_τ : EdgeIsEquivalence (SSet.Edge.mk' (G.hom.app (op ⦋1⦌) τ)) := by
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (G.hom.app (op ⦋2⦌) P_B))) := by
      have heq : Q.obj.δ (2 : Fin 3) (G.hom.app (op ⦋2⦌) P_B) =
          G.hom.app (op ⦋1⦌) (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA)) := by
        rw [← hPB_d2]
        exact natTrans_delta_apply_sec3 G.hom (2 : Fin 3) P_B
      exact edgeIsEquivalence_mk'_of_eq heq hG_sqA
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (G.hom.app (op ⦋2⦌) P_B))) := by
      have heq : Q.obj.δ (0 : Fin 3) (G.hom.app (op ⦋2⦌) P_B) =
          G.hom.app (op ⦋1⦌) (B.obj.δ (0 : Fin 3) P_B) :=
        natTrans_delta_apply_sec3 G.hom (0 : Fin 3) P_B
      exact edgeIsEquivalence_mk'_of_eq heq (edgeIsEquivalence_mk'_map G.hom hPB_d0_equiv)
    have h1 := edgeIsEquivalence_d1_of_d2_d0 (G.hom.app (op ⦋2⦌) P_B) h2 h0
    have heq1 : G.hom.app (op ⦋1⦌) τ = Q.obj.δ (1 : Fin 3) (G.hom.app (op ⦋2⦌) P_B) := by
      rw [← hPB_d1]
      exact (natTrans_delta_apply_sec3 G.hom (1 : Fin 3) P_B).symm
    exact edgeIsEquivalence_mk'_of_eq heq1 h1
  have hG_eB : EdgeIsEquivalence (SSet.Edge.mk' (G.hom.app (op ⦋1⦌) e_B)) := by
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (G.hom.app (op ⦋2⦌) α_B))) := by
      have heq : Q.obj.δ (2 : Fin 3) (G.hom.app (op ⦋2⦌) α_B) = G.hom.app (op ⦋1⦌) σ := by
        rw [← hα_d2]
        exact natTrans_delta_apply_sec3 G.hom (2 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq (edgeIsEquivalence_mk'_map G.hom hσ_equiv)
    have h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (G.hom.app (op ⦋2⦌) α_B))) := by
      have heq : Q.obj.δ (1 : Fin 3) (G.hom.app (op ⦋2⦌) α_B) = G.hom.app (op ⦋1⦌) τ :=
        natTrans_delta_apply_sec3 G.hom (1 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq hG_τ
    have h0 := edgeIsEquivalence_d0_of_d2_d1 (G.hom.app (op ⦋2⦌) α_B) h2 h1
    have heq0 : G.hom.app (op ⦋1⦌) e_B = Q.obj.δ (0 : Fin 3) (G.hom.app (op ⦋2⦌) α_B) := by
      rw [← hα_d0]
      exact (natTrans_delta_apply_sec3 G.hom (0 : Fin 3) α_B).symm
    exact edgeIsEquivalence_mk'_of_eq heq0 h0
  exact edgeIsEquivalence_of_edge_eq_sec3
    (e₁ := (SSet.Edge.mk' e_B).map G.hom)
    (e₂ := SSet.Edge.mk' (G.hom.app (op ⦋1⦌) e_B)) rfl hG_eB

/-- **Unconditional marking reflection for the source (`δ 1`) base-change first map**:
if a functor `G : B_src ⟶ Q` inverts the image of `pointwiseEdgeMarking Δ[1] directDGQCatEdgeMarking`
under `arrowVertexBaseChangeFirstMap (δ 1) ell`, then `G` inverts the full base-change marking
`arrowVertexBaseChangeEdgeMarking (δ 1) directDGQCatEdgeMarking ell`. -/
theorem directDG_sourceBaseChangeFirstMap_reflectsMarking
    (Q : SSet.QCat.{1})
    (G : arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap ⟶ Q)
    (hG : InvertsMarkedEdges
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      ((arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom ≫ G.hom)) :
    InvertsMarkedEdges
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) G.hom := by
  let v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) := SSet.stdSimplex.δ (1 : Fin 2)
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let B := arrowVertexBaseChangeQCat v ell
  let r₁ : (ihom (Δ[0] : SSet.{1})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
  have hr₁_eq : r₁ = (ihom (Δ[0] : SSet.{1})).map ell.hom := by
    dsimp [r₁]; rw [show internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj = 𝟙 _ by unfold internalHomPrecomp; simp]; exact Category.comp_id _
  let pL : (ihom (Δ[1] : SSet.{1})).obj L.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    internalHomPrecomp v L.obj
  let φ := arrowVertexBaseChangeFirstMap v ell
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
  intro e_B he_B
  let e0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌ := (pullback.fst r₁ pL).app (op ⦋1⦌) e_B
  let e_A : A.obj _⦋1⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) e0
  have he_A_marked : directDGQCatEdgeMarking.marked e_A :=
    he_B.1 (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have heB_snd_equiv : EdgeIsEquivalence ((SSet.Edge.mk' e_B).map (pullback.snd r₁ pL)) :=
    he_B.2
  -- Step 1: Vertical equivalence σ : d₀(e_B) ⟶ φ(arrowVertexOfEdge f_A) over σ₀(d₀ e0).
  obtain ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩ :=
    exists_sourceBaseChange_vertical_equiv (B.obj.δ (0 : Fin 2) e_B)
  -- Step 2: Lift (e_B, σ) over t1 = σ₁(e0) in Fun(Δ[0], A).
  let t1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (1 : Fin 2) e0
  have ht1_d2 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t1 = e0 := by
    simpa [t1] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e0
  have ht1_d0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t1 =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
        (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e0) := by
    simpa [t1] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_le
      (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
  have hσ_fst' : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t1 := by
    rw [hσ_fst, ht1_d0]
    congr 1
    exact (natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (0 : Fin 2) e_B).symm
  obtain ⟨α_B, hα_d2, hα_d0, hα_fst⟩ :=
    pullback_horn21_lift_over r₁ pL e_B σ t1 hσ_d1.symm ht1_d2.symm hσ_fst'
  let τ : B.obj _⦋1⦌ := B.obj.δ (1 : Fin 3) α_B
  have hτ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) τ = e0 := by
    change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = e0
    rw [← natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (1 : Fin 3) α_B]
    rw [hα_fst]
    simpa [t1] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e0
  have hτ_d0 : B.obj.δ (0 : Fin 2) τ = φ.hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    have h0 : (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) =
        (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (0 : Fin 3) α_B) :=
      hom_apply_eq_sec3 ((pullback r₁ pL).δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) α_B
    change (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = _
    rw [h0, hα_d0]
    exact hσ_d0
  have hτ_snd_equiv : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) e_B := by
        rw [← hα_d2]
        exact natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (2 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq
        (edgeIsEquivalence_of_edge_eq_sec3
          (e₁ := SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) e_B))
          (e₂ := (SSet.Edge.mk' e_B).map (pullback.snd r₁ pL)) rfl heB_snd_equiv)
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) σ := by
        rw [← hα_d0]
        exact natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (0 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq (edgeIsEquivalence_mk'_map (pullback.snd r₁ pL) hσ_equiv)
    have h1 := edgeIsEquivalence_d1_of_d2_d0 ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) h2 h0
    have heq1 : (pullback.snd r₁ pL).app (op ⦋1⦌) τ =
        ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 3) ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) :=
      (natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (1 : Fin 3) α_B).symm
    exact edgeIsEquivalence_mk'_of_eq heq1 h1
  -- Step 3: Decompose snd(τ) as arrowSquareMap τ₀ τ₁ hτ_diag.
  obtain ⟨τ₀, τ₁, hτ_diag, hτ_eq⟩ := arrowSquareMap_of_edge ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)
  have hτ1_d0 : L.obj.δ (0 : Fin 3) τ₁ = ell.hom.app (op ⦋1⦌) f_A := by
    apply arrowVertexOfEdge_injective
    have htgt : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = arrowVertexOfEdge (L.obj.δ (0 : Fin 3) τ₁) := by
      rw [← hτ_eq]; exact arrowSquareMap_tgt τ₀ τ₁ hτ_diag
    rw [← htgt]
    have hnat := natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (0 : Fin 2) τ
    rw [hnat]
    erw [hτ_d0]
    have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
        internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
      pullback.lift_snd _ _ _
    change (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
    rw [hsnd_phi]
    unfold arrowVertexOfEdge
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
      internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom) = _
    congr 1
    apply MonoidalClosed.uncurry_injective
    unfold MonoidalClosed.curry'
    have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
      unfold internalHomPrecomp; simp
    rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    ext U ⟨u, _⟩
    change ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u) =
      (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A)).app U u
    have hsym : SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A) = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hsym]; rfl
  have hτ1_d2 : L.obj.δ (2 : Fin 3) τ₁ = ell.hom.app (op ⦋1⦌) e_A := by
    have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = L.obj.δ (2 : Fin 3) τ₁ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval0 τ₀ τ₁ hτ_diag
    rw [← hev0]
    have hcond : (pullback.snd r₁ pL ≫ pL).app (op ⦋1⦌) τ = (pullback.fst r₁ pL ≫ r₁).app (op ⦋1⦌) τ :=
      hom_apply_eq_sec3 (congrArg (fun f : B.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj ↦ f.app (op ⦋1⦌))
        pullback.condition.symm) τ
    have hcond' := congrArg ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌)) hcond
    have hlhs : (pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
      internalHomPrecomp_delta1_comp_eval0 L.obj
    have hrhs : (r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      rw [hr₁_eq]
      exact ihom_map_comp_eval ell.hom (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    change (pullback.snd r₁ pL ≫ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ =
      (pullback.fst r₁ pL ≫ r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ at hcond'
    rw [hlhs, hrhs] at hcond'
    simpa [e_A, hτ_fst] using hcond'
  have hτ0_d0_equiv : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) τ₀)) := by
    have hev1 : ((SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge = L.obj.δ (0 : Fin 3) τ₀ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval1 τ₀ τ₁ hτ_diag
    exact edgeIsEquivalence_of_edge_eq_sec3
      (e₁ := SSet.Edge.mk' (L.obj.δ (0 : Fin 3) τ₀))
      (e₂ := (SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))))
      hev1.symm (EdgeIsEquivalence.map hτ_snd_equiv _)
  -- Step 4: Compose e_A and f_A in A via Λ[2, 1], and build sqA in Fun(Δ[1], A).
  have hef_match : A.obj.δ (0 : Fin 2) e_A = A.obj.δ (1 : Fin 2) f_A := by
    have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
      pullback.lift_fst _ _ _
    have h1 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (0 : Fin 2) τ)) =
        A.obj.δ (1 : Fin 2) f_A := by
      rw [hτ_d0]
      change (φ.hom ≫ pullback.fst r₁ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [← Category.assoc, hfst_phi, internalHomPrecomp_delta1_comp_eval0]
      exact arrowVertexOfEdge_eval0 f_A
    have h2 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (0 : Fin 2) τ)) =
        A.obj.δ (0 : Fin 2) e_A := by
      have hnat1 := natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (0 : Fin 2) τ
      have hnat2 := natTrans_delta_apply_sec3 (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (0 : Fin 2) e0
      erw [← hnat1, hτ_fst]
      exact hnat2.symm
    exact h2.symm.trans h1
  have hhornA_compat : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_A =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f_A := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    exact hef_match
  obtain ⟨σA_map, hσA_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm e_A) (SSet.yonedaEquiv.symm f_A) hhornA_compat)
  let σA : A.obj _⦋2⦌ := SSet.yonedaEquiv σA_map
  have hσA_d2 : A.obj.δ (2 : Fin 3) σA = e_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inl_desc] at hface
    rw [← yonedaEquiv_delta_comp_local, ← hface, Equiv.apply_symm_apply]
  have hσA_d0 : A.obj.δ (0 : Fin 3) σA = f_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inr_desc] at hface
    rw [← yonedaEquiv_delta_comp_local, ← hface, Equiv.apply_symm_apply]
  let g_A : A.obj _⦋1⦌ := A.obj.δ (1 : Fin 3) σA
  have hdiagA : A.obj.δ (1 : Fin 3) (A.obj.σ (1 : Fin 2) g_A) = A.obj.δ (1 : Fin 3) σA := by
    simpa [g_A] using hom_apply_eq_sec3 (A.obj.δ_comp_σ_self (i := (1 : Fin 2))) g_A
  let sqA : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap (A.obj.σ (1 : Fin 2) g_A) σA hdiagA
  have hsqA_marked : (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking).marked
      (SSet.yonedaEquiv sqA) := by
    intro x
    rcases (show SSet.stdSimplex.obj₀Equiv x = (0 : Fin 2) ∨ SSet.stdSimplex.obj₀Equiv x = (1 : Fin 2) by
      generalize SSet.stdSimplex.obj₀Equiv x = k; fin_cases k <;> simp) with hx | hx
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A := by
        rw [arrowSquareMap_eval0, hσA_d2]
      rw [hev0]
      exact he_A_marked
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) =
          A.obj.σ (0 : Fin 1) (A.obj.δ (0 : Fin 2) g_A) := by
        rw [arrowSquareMap_eval1]
        simpa [g_A] using hom_apply_eq_sec3 (A.obj.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) g_A
      rw [hev1]
      exact directDGQCatEdgeMarking.id_marked _
  have hG_sqA : EdgeIsEquivalence (SSet.Edge.mk' (G.hom.app (op ⦋1⦌)
      (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA)))) :=
    edgeIsEquivalence_of_edge_eq_sec3
      (e₁ := SSet.Edge.mk' (G.hom.app (op ⦋1⦌) (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA))))
      (e₂ := (SSet.Edge.mk' (SSet.yonedaEquiv sqA)).map (φ.hom ≫ G.hom))
      rfl (hG (SSet.yonedaEquiv sqA) hsqA_marked)
  -- Step 5: Fill Λ[3, 2] horn in L on (F0 = ell σA, F1 = τ₁, F3 = σ₀(ell e_A)).
  let F0 : L.obj _⦋2⦌ := ell.hom.app (op ⦋2⦌) σA
  let F1 : L.obj _⦋2⦌ := τ₁
  let F3 : L.obj _⦋2⦌ := L.obj.σ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A)
  have hF02 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F1 =
      SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    have hr : L.obj.δ (1 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F3] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_succ (i := (0 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hτ1_d2.trans hr.symm
  have hF12 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    have hl : L.obj.δ (2 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) e_A := by
      exact (natTrans_delta_apply_sec3 ell.hom (2 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d2)
    have hr : L.obj.δ (0 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F3] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_self (i := (0 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hl.trans hr.symm
  have hF23 : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F1 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
    have hl : L.obj.δ (0 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) f_A := by
      exact (natTrans_delta_apply_sec3 ell.hom (0 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d0)
    exact hl.trans hτ1_d0.symm
  obtain ⟨T2_map, hT2_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₃₂.desc (SSet.yonedaEquiv.symm F0) (SSet.yonedaEquiv.symm F1) (SSet.yonedaEquiv.symm F3)
      hF02 hF12 hF23)
  let T2 : L.obj _⦋3⦌ := SSet.yonedaEquiv T2_map
  have hT2_d0 : L.obj.δ (0 : Fin 4) T2 = F0 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₀ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F0 = SSet.stdSimplex.δ (0 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_local, ← hmap, Equiv.apply_symm_apply]
  have hT2_d1 : L.obj.δ (1 : Fin 4) T2 = F1 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₁ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F1 = SSet.stdSimplex.δ (1 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_local, ← hmap, Equiv.apply_symm_apply]
  have hT2_d3 : L.obj.δ (3 : Fin 4) T2 = F3 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₃ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F3 = SSet.stdSimplex.δ (3 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_local, ← hmap, Equiv.apply_symm_apply]
  -- Step 6: Build the 3-shuffle prism arrowPrismMap T0 T1 T2 in Fun(Δ[1], L) and lift to B.
  let T1 : L.obj _⦋3⦌ := L.obj.σ (2 : Fin 3) (L.obj.δ (2 : Fin 4) T2)
  let T0 : L.obj _⦋3⦌ := L.obj.σ (2 : Fin 3) τ₀
  have hT01 : L.obj.δ (1 : Fin 4) T0 = L.obj.δ (1 : Fin 4) T1 := by
    have hl : L.obj.δ (1 : Fin 4) T0 = L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) τ₀) := by
      simpa [T0] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_le (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide)) τ₀
    have hr : L.obj.δ (1 : Fin 4) T1 = L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T2)) := by
      simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_le (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide))
        (L.obj.δ (2 : Fin 4) T2)
    rw [hl, hr]
    congr 1
    have hdd := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
    change L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (1 : Fin 4) T2) at hdd
    rw [hdd, hT2_d1]
    exact hτ_diag
  have hT12 : L.obj.δ (2 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
    simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_self (i := (2 : Fin 3))) (L.obj.δ (2 : Fin 4) T2)
  let prismL : (Δ[2] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowPrismMap T0 T1 T2 hT01 hT12
  let t0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 2) e0
  have hprism_compat : SSet.yonedaEquiv.symm t0 ≫ r₁ = prismL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext
    apply SSet.yonedaEquiv.injective
    have hl : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm t0 ≫ r₁) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F3 := by
      rw [hr₁_eq, Category.assoc, ihom_map_comp_eval, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := hom_apply_eq_sec3 ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).naturality (SimplexCategory.σ (0 : Fin 2)).op) e0
      have hnat2 := hom_apply_eq_sec3 (ell.hom.naturality (SimplexCategory.σ (0 : Fin 2)).op) e_A
      change ell.hom.app (op ⦋2⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t0) = F3
      rw [show (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t0 = A.obj.σ (0 : Fin 2) e_A from hnat]
      exact hnat2
    have hr : SSet.yonedaEquiv ((prismL ≫ pL) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F3 := by
      rw [Category.assoc, internalHomPrecomp_delta1_comp_eval0, SSet.yonedaEquiv_comp]
      exact (arrowPrismMap_eval0 T0 T1 T2 hT01 hT12).trans hT2_d3
    exact hl.trans hr.symm
  let P_map : (Δ[2] : SSet.{1}) ⟶ B.obj :=
    pullback.lift (SSet.yonedaEquiv.symm t0) prismL hprism_compat
  let P_B : B.obj _⦋2⦌ := SSet.yonedaEquiv P_map
  -- Check the three faces of P_B: d₀ P_B = φ(sqA), d₁ P_B = τ, d₂ P_B is a vertical equivalence.
  have hPB_d0 : B.obj.δ (0 : Fin 3) P_B = φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA) := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply ihom_stdSimplexZero_hom_ext
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply]
      have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
        pullback.lift_fst _ _ _
      have h1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t0 = e0 := by
        simpa [t0] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e0
      rw [h1]
      have hr : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA)) ≫
          pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = e_A := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply]
        change (φ.hom ≫ pullback.fst r₁ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        rw [← Category.assoc, hfst_phi, internalHomPrecomp_delta1_comp_eval0]
        exact (arrowSquareMap_eval0 (A.obj.σ (1 : Fin 2) g_A) σA hdiagA).trans hσA_d2
      exact hr.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowPrismMap_d0]
      have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) _) =
        (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋1⦌) (SSet.yonedaEquiv sqA)
      rw [hsnd_phi]
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      have hT1_d0 : L.obj.δ (0 : Fin 4) T1 = ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A) := by
        have hl : L.obj.δ (0 : Fin 4) T1 = L.obj.σ (1 : Fin 2) (L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2)) := by
          simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_le (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide))
            (L.obj.δ (2 : Fin 4) T2)
        have hdd := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
        change L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T2) at hdd
        rw [hl, hdd, hT2_d0]
        have hnat1 := natTrans_delta_apply_sec3 ell.hom (1 : Fin 3) σA
        have hnat2 := hom_apply_eq_sec3 (ell.hom.naturality (SimplexCategory.σ (1 : Fin 2)).op) g_A
        change L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA)) = _
        rw [show L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) = ell.hom.app (op ⦋1⦌) g_A from hnat1]
        exact hnat2.symm
      have hdiagL : L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A)) =
          L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) := by
        rw [natTrans_delta_apply_sec3, natTrans_delta_apply_sec3, hdiagA]
      trans arrowSquareMap (ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A)) (ell.hom.app (op ⦋2⦌) σA) hdiagL
      · congr 1
      · exact arrowSquareMap_comp_ihom_map ell.hom (A.obj.σ (1 : Fin 2) g_A) σA hdiagA hdiagL
  have hPB_d1 : B.obj.δ (1 : Fin 3) P_B = τ := by
    rw [← yonedaEquiv_delta_comp_local]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [hτ_fst]
      simpa [t0] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e0
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_local, arrowPrismMap_d1, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [← hτ_eq]
      have hT0_d2 : L.obj.δ (2 : Fin 4) T0 = τ₀ := by
        simpa [T0] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_self (i := (2 : Fin 3))) τ₀
      congr 1
      congr 1
  have hPB_d2_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (2 : Fin 3) P_B)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have hfst : (pullback.fst r₁ pL).app (op ⦋1⦌) (B.obj.δ (2 : Fin 3) P_B) =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
          (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e0) := by
      change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (2 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec3 (pullback.fst r₁ pL) (2 : Fin 3) P_B]
      have hP_fst : (pullback.fst r₁ pL).app (op ⦋2⦌) P_B = t0 := by
        change ((pullback.fst r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = t0
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      rw [hP_fst]
      simpa [t0] using hom_apply_eq_sec3 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_gt
        (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
    have hdiag2 : L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) =
        L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T1) := by
      have h1 := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T0
      have h2 := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T1
      change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T0) at h1
      change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T1) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T1) at h2
      rw [h1, h2, hT01]
    have hsnd : (pullback.snd r₁ pL).app (op ⦋1⦌) (B.obj.δ (2 : Fin 3) P_B) =
        SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2) := by
      change (pullback.snd r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (2 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec3 (pullback.snd r₁ pL) (2 : Fin 3) P_B]
      have hP_snd : (pullback.snd r₁ pL).app (op ⦋2⦌) P_B = SSet.yonedaEquiv prismL := by
        change ((pullback.snd r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      rw [hP_snd]
      exact arrowPrismMap_d2 T0 T1 T2 hT01 hT12
    have hsnd_equiv : EdgeIsEquivalence
        ((SSet.Edge.mk' (B.obj.δ (2 : Fin 3) P_B)).map (pullback.snd r₁ pL)) := by
      apply edgeIsEquivalence_of_edge_eq_sec3
        (e₁ := (SSet.Edge.mk' (B.obj.δ (2 : Fin 3) P_B)).map (pullback.snd r₁ pL))
        (e₂ := SSet.Edge.mk' (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2)))
        hsnd
      apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1
      · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
            (SSet.Edge.id (L.obj.δ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A))).edge := by
          change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
            (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2)) = _
          rw [arrowSquareMap_eval0]
          have hT1_d3 : L.obj.δ (3 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
            simpa [T1] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_succ (i := (2 : Fin 3))) (L.obj.δ (2 : Fin 4) T2)
          rw [hT1_d3]
          have hdd := hom_apply_eq_sec3 (L.obj.δ_comp_δ (i := (2 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T2
          change L.obj.δ (2 : Fin 3) (L.obj.δ (3 : Fin 4) T2) = L.obj.δ (2 : Fin 3) (L.obj.δ (2 : Fin 4) T2) at hdd
          rw [← hdd, hT2_d3]
          simpa [F3] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))
            (ell.hom.app (op ⦋1⦌) e_A)
        exact edgeIsEquivalence_of_edge_eq_sec3 hev0 (edgeIsEquivalence_id _)
      · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge =
            (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) τ₀)).edge := by
          change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
            (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2)) =
            L.obj.δ (0 : Fin 3) τ₀
          rw [arrowSquareMap_eval1]
          have hT0_d3 : L.obj.δ (3 : Fin 4) T0 = τ₀ := by
            simpa [T0] using hom_apply_eq_sec3 (L.obj.δ_comp_σ_succ (i := (2 : Fin 3))) τ₀
          rw [hT0_d3]
        exact edgeIsEquivalence_of_edge_eq_sec3 hev1 hτ0_d0_equiv
    exact pullback_vertical_edge_isEquivalence r₁ pL (B.obj.δ (2 : Fin 3) P_B)
      (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e0) hfst hsnd_equiv
  -- Step 7: 2-out-of-3 on G(P_B) gives G(τ) equiv, then 2-out-of-3 on G(α_B) gives G(e_B) equiv.
  have hG_τ : EdgeIsEquivalence (SSet.Edge.mk' (G.hom.app (op ⦋1⦌) τ)) := by
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (G.hom.app (op ⦋2⦌) P_B))) := by
      have heq : Q.obj.δ (2 : Fin 3) (G.hom.app (op ⦋2⦌) P_B) =
          G.hom.app (op ⦋1⦌) (B.obj.δ (2 : Fin 3) P_B) :=
        natTrans_delta_apply_sec3 G.hom (2 : Fin 3) P_B
      exact edgeIsEquivalence_mk'_of_eq heq (edgeIsEquivalence_mk'_map G.hom hPB_d2_equiv)
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (G.hom.app (op ⦋2⦌) P_B))) := by
      have heq : Q.obj.δ (0 : Fin 3) (G.hom.app (op ⦋2⦌) P_B) =
          G.hom.app (op ⦋1⦌) (φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA)) := by
        rw [← hPB_d0]
        exact natTrans_delta_apply_sec3 G.hom (0 : Fin 3) P_B
      exact edgeIsEquivalence_mk'_of_eq heq hG_sqA
    have h1 := edgeIsEquivalence_d1_of_d2_d0 (G.hom.app (op ⦋2⦌) P_B) h2 h0
    have heq1 : G.hom.app (op ⦋1⦌) τ = Q.obj.δ (1 : Fin 3) (G.hom.app (op ⦋2⦌) P_B) := by
      rw [← hPB_d1]
      exact (natTrans_delta_apply_sec3 G.hom (1 : Fin 3) P_B).symm
    exact edgeIsEquivalence_mk'_of_eq heq1 h1
  have hG_eB : EdgeIsEquivalence (SSet.Edge.mk' (G.hom.app (op ⦋1⦌) e_B)) := by
    have h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (G.hom.app (op ⦋2⦌) α_B))) := by
      have heq : Q.obj.δ (1 : Fin 3) (G.hom.app (op ⦋2⦌) α_B) = G.hom.app (op ⦋1⦌) τ :=
        natTrans_delta_apply_sec3 G.hom (1 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq hG_τ
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (G.hom.app (op ⦋2⦌) α_B))) := by
      have heq : Q.obj.δ (0 : Fin 3) (G.hom.app (op ⦋2⦌) α_B) = G.hom.app (op ⦋1⦌) σ := by
        rw [← hα_d0]
        exact natTrans_delta_apply_sec3 G.hom (0 : Fin 3) α_B
      exact edgeIsEquivalence_mk'_of_eq heq (edgeIsEquivalence_mk'_map G.hom hσ_equiv)
    have h2 := edgeIsEquivalence_d2_of_d1_d0 (G.hom.app (op ⦋2⦌) α_B) h1 h0
    have heq2 : G.hom.app (op ⦋1⦌) e_B = Q.obj.δ (2 : Fin 3) (G.hom.app (op ⦋2⦌) α_B) := by
      rw [← hα_d2]
      exact (natTrans_delta_apply_sec3 G.hom (2 : Fin 3) α_B).symm
    exact edgeIsEquivalence_mk'_of_eq heq2 h2
  exact edgeIsEquivalence_of_edge_eq_sec3
    (e₁ := (SSet.Edge.mk' e_B).map G.hom)
    (e₂ := SSet.Edge.mk' (G.hom.app (op ⦋1⦌) e_B)) rfl hG_eB

end MetrizableBoundedComplexes

end DirectDGCalculusOfFractionsReflection

/-! ## Section 4: Direct-DG Right-Roof & Left-Roof Base-Change Localization Reduction -/

section DirectDGRoofBaseChangeLocalization

namespace MetrizableBoundedComplexes

/-- **Target (`δ 0`) base-change first-map localization from vertical-marking localization**:
combines the unconditional calculus-of-fractions reflection
`directDG_targetBaseChangeFirstMap_reflectsMarking` with
`isWLocalizationEquivalence_of_mappingLocalization_and_reflect`. -/
theorem directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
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
  isWLocalizationEquivalence_of_mappingLocalization_and_reflect
    (verticalTargetEdgeMarking_le_pointwise directDGQCatEdgeMarking)
    (pushoutBaseChangeFirstMap_preservesMarking
      (IsPushout.id_horiz
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
      directDGQCat_invertsMarkedEdges)
    hVert
    (fun Q G hG ↦ directDG_targetBaseChangeFirstMap_reflectsMarking Q (ObjectProperty.homMk G) hG)

/-- **Source (`δ 1`) base-change first-map localization from vertical-marking localization**:
combines the unconditional calculus-of-fractions reflection
`directDG_sourceBaseChangeFirstMap_reflectsMarking` with
`isWLocalizationEquivalence_of_mappingLocalization_and_reflect`. -/
theorem directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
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
  isWLocalizationEquivalence_of_mappingLocalization_and_reflect
    (verticalSourceEdgeMarking_le_pointwise directDGQCatEdgeMarking)
    (pushoutBaseChangeFirstMap_preservesMarking
      (IsPushout.id_horiz
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
      directDGQCat_invertsMarkedEdges)
    hVert
    (fun Q G hG ↦ directDG_sourceBaseChangeFirstMap_reflectsMarking Q (ObjectProperty.homMk G) hG)

/-- **Right-roof-to-target-base-change localization from vertical-marking localization**. -/
theorem directDGRightRoofToTargetBaseChange_isWLocalizationEquivalence_of_verticalLocalization
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWLocalizationEquivalence
      directDGRightRoofMarking
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      directDGRightRoofToTargetBaseChange.hom
      directDGRightRoofToTargetBaseChange_preservesMarking :=
  directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_iff_rightRoof.1
    (directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization hVert)

/-- **Left-roof-to-source-base-change localization from vertical-marking localization**. -/
theorem directDGLeftRoofToSourceBaseChange_isWLocalizationEquivalence_of_verticalLocalization
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWLocalizationEquivalence
      directDGLeftRoofMarking
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      directDGLeftRoofToSourceBaseChange.hom
      directDGLeftRoofToSourceBaseChange_preservesMarking :=
  directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_iff_leftRoof.1
    (directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization hVert)

/-- **End-to-end direct-DG arrow localization from target vertical-marking localization and
target base-change second-map localization**. -/
theorem directDG_mappingLocalization_arrow_of_targetVerticalLocalization_and_secondMap
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_targetBaseChange
    (directDG_targetBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization hVert)
    hSecond

/-- **End-to-end direct-DG arrow localization from source vertical-marking localization and
source base-change second-map localization**. -/
theorem directDG_mappingLocalization_arrow_of_sourceVerticalLocalization_and_secondMap
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_sourceBaseChange
    (directDG_sourceBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization hVert)
    hSecond

/-- **End-to-end direct-DG arrow localization from target vertical-marking localization and
simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_targetVerticalLocalization_and_simplex_horn
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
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
  directDG_mappingLocalization_arrow_of_rightRoofBaseChange_and_simplex_horn
    (directDGRightRoofToTargetBaseChange_isWLocalizationEquivalence_of_verticalLocalization hVert)
    hhorn

/-- `IsWhiskerLeftFullyFaithful` corollary for direct-DG arrows from target vertical-marking
localization and simplex inner-horn pullback equivalence. -/
theorem directDG_isWhiskerLeftFullyFaithful_arrow_of_targetVerticalLocalization_and_simplex_horn
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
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
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_arrow_of_rightRoofBaseChange_and_simplex_horn
    (directDGRightRoofToTargetBaseChange_isWLocalizationEquivalence_of_verticalLocalization hVert)
    hhorn

/-- **End-to-end direct-DG arrow localization from source vertical-marking localization and
simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_sourceVerticalLocalization_and_simplex_horn
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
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
  directDG_mappingLocalization_arrow_of_leftRoofBaseChange_and_simplex_horn
    (directDGLeftRoofToSourceBaseChange_isWLocalizationEquivalence_of_verticalLocalization hVert)
    hhorn

/-- `IsWhiskerLeftFullyFaithful` corollary for direct-DG arrows from source vertical-marking
localization and simplex inner-horn pullback equivalence. -/
theorem directDG_isWhiskerLeftFullyFaithful_arrow_of_sourceVerticalLocalization_and_simplex_horn
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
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
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_arrow_of_leftRoofBaseChange_and_simplex_horn
    (directDGLeftRoofToSourceBaseChange_isWLocalizationEquivalence_of_verticalLocalization hVert)
    hhorn

end MetrizableBoundedComplexes

end DirectDGRoofBaseChangeLocalization

end Infinity
end LeanLCAExactChallenge
