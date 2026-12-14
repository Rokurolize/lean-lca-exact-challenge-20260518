/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofFibration
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStabilityBridge

/-!
# Under-Slice Left-Roof & Over-Slice Right-Roof Calculus-of-Fractions Factorization

This module advances **Gap 1** of under-slice and over-slice localization in four sections:

1. **Section 1 (`RepleteMarkingRoofIsofibrations`)**:
   - Generalizes `rightRoof_leftRightEval_qcatIsofibration`, `rightRoofEvalLeft_qcatIsofibration`,
     `underSliceLeftRoofRightEval_qcatIsofibration`, and their dual `leftRoof` / `overSliceRightRoof`
     counterparts from `equivEdgeMarking` to **any** arrow-replete edge marking `W` on a
     quasicategory `A` (in particular, `saturatedEdgeMarking ell := pullbackEdgeMarkingAlong ell.hom
     (equivEdgeMarking L.obj)`). Consequently, for any saturated marking `W_sat`, both
     `underSliceLeftRoof A W_sat x` and `overSliceRightRoof A W_sat x` are unconditionally
     `Quasicategory`s whose endpoint projections to `A` are `QCatIsofibration`s.

2. **Section 2 (`SaturatedRoofMarkingEquality`)**:
   - Proves `arrowEdge_eval_marked_iff_of_twoOfThree`: in `Fun(Δ[1], A)`, for any edge `α : a₁ ⟶ a₂`
     between `W`-marked arrows (when `W` satisfies 2-of-3 on 2-simplices), `eval₀(α)` is `W`-marked
     iff `eval₁(α)` is `W`-marked.
   - Deduces `underSliceLeftRoofMarking_eq_pullback_rightEval_of_twoOfThree` and
     `overSliceRightRoofMarking_eq_pullback_leftEval_of_twoOfThree`: on `underSliceLeftRoof A W x`
     (resp. `overSliceRightRoof A W x`), the pointwise roof marking equals the pullback of `W`
     along the right-endpoint (resp. left-endpoint) projection to `A`. Hence
     `underSliceLeftRoofToRightPullback` and `overSliceRightRoofToLeftPullback` strictly reflect
     markings whenever `W` satisfies 2-of-3.

3. **Section 3 (`OverSliceRightRoofGap1Reduction`)**:
   - Completes the exact dual of `UnderSliceLeftRoofFibration` Sections 2–3 for `edgeTargetFiber`
     and `overSliceRightRoof`: defines `edgeTargetFiberMap`, `edgeTargetFiberToSourcePullback`,
     `leftRoofMapOfInverts`, `overSliceRightRoofMap`, `overSliceRightRoofToLeftPullback`, proves
     `overSlice_gap1_square_comm`, `overSliceSourcePullbackToRightRoofPullback_isWLocalizationEquivalence`,
     and the exact bidirectional equivalence `overSlice_gap1_iff_rightRoofToLeftPullback`.

4. **Section 4 (`DirectDGLeftRoofFactorizationAndReduction`)**:
   - Factors `underSliceLeftRoofToRightPullback` for `directDGQCatEdgeMarking` through the
     saturated quasicategory `underSliceLeftRoof directDGHomotopyCoherentNerveQCat
     (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x`.
   - Proves `directDG_underSliceLeftRoofPullback_exists_markedEdge_to_image` (unconditional
     calculus-of-fractions essential surjectivity up to equivalence + `W`-marked edge for
     `underSliceLeftRoofToRightPullback`).
   - Proves `directDG_underSliceLeftRoofPullback_submarking_isWLocalizationEquivalence` and
     `directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization`,
     reducing direct-DG under-slice localization to the saturated left-roof `QCatIsofibration`
     comparison over `directDGHomotopyCoherentNerveQCat`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace UnderSliceLeftRoofFactorization

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open scoped MonoidalCategory MonoidalClosed Classical

local instance ulrfacQCatQuasicategory (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance ulrfacPullbackCornerIndexCategory : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance ulrfacPushoutCornerIndexCategory : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-! ### Private Simplicial Helpers -/

private lemma yonedaEquiv_delta_comp {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  change X.map (SimplexCategory.δ i).op
    (f.app (op ⦋n + 1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) = _
  rw [← NatTrans.naturality_apply f (SimplexCategory.δ i).op]
  rfl

private lemma quasicategory_of_pullback_right_qcatIsofibration
    {A E C : SSet.{u}} [SSet.Quasicategory A] (g : A ⟶ C) (p : E ⟶ C)
    (hp : QCatIsofibration p) :
    SSet.Quasicategory (pullback g p) := by
  have := (qcatIsofibration_pullback_fst g p hp).innerFibration
  exact SSet.quasicategory_of_innerFibration (pullback.fst g p)

private lemma ihom_map_comp_eval {K X Y : SSet.{u}} (p : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map p ≫ internalHomEvaluationAtVertex K Y k =
      internalHomEvaluationAtVertex K X k ≫ p := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  change (MonoidalClosed.uncurry ((ihom K).map p)).app U
      (((SSet.unitHomEquiv K).symm k).app U PUnit.unit, f) =
    p.app U ((MonoidalClosed.uncurry (𝟙 ((ihom K).obj X))).app U
      (((SSet.unitHomEquiv K).symm k).app U PUnit.unit, f))
  rw [← Category.id_comp ((ihom K).map p), MonoidalClosed.uncurry_natural_right]
  rfl

private lemma ihom_map_comp_precomp {K₁ K₂ X Y : SSet.{u}} (i : K₁ ⟶ K₂) (p : X ⟶ Y) :
    (ihom K₂).map p ≫ internalHomPrecomp i Y =
      internalHomPrecomp i X ≫ (ihom K₁).map p :=
  ((MonoidalClosed.pre i).naturality p).symm

private lemma internalHomPrecomp_id' (X Q : SSet.{u}) :
    internalHomPrecomp (𝟙 X) Q = 𝟙 ((ihom X).obj Q) := by
  apply MonoidalClosed.uncurry_injective
  unfold internalHomPrecomp MonoidalClosed.pre
  rw [MonoidalClosed.uncurry_id_eq_ev]
  change MonoidalClosed.uncurry (MonoidalClosed.curry ((𝟙 X ▷ ((ihom X).obj Q)) ≫ (ihom.ev X).app Q)) = _
  rw [MonoidalClosed.uncurry_curry, MonoidalCategory.id_whiskerRight, Category.id_comp]

private lemma internalHomVertexMap_postcomp' {K A L : SSet.{u}} (f : A ⟶ L)
    (v : ((ihom K).obj A) _⦋0⦌) :
    internalHomVertexMap K L (((ihom K).map f).app (op ⦋0⦌) v) =
      internalHomVertexMap K A v ≫ f := by
  unfold internalHomVertexMap
  have h1 : (((ihom K).obj L).unitHomEquiv.symm (((ihom K).map f).app (op ⦋0⦌) v)) =
      ((ihom K).obj A).unitHomEquiv.symm v ≫ (ihom K).map f := by
    apply ((ihom K).obj L).unitHomEquiv.injective
    simp [SSet.unitHomEquiv]
  rw [h1]
  simp only [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- Functorial map on `edgeTargetFiber` induced by `p : X ⟶ Y`. -/
noncomputable def edgeTargetFiberMap {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    edgeTargetFiber X x ⟶ edgeTargetFiber Y (p.app (op ⦋0⦌) x) :=
  pullback.lift
    (pullback.fst (endpointVertex X x) (internalHomEdgeEval₁ X))
    (pullback.snd (endpointVertex X x) (internalHomEdgeEval₁ X) ≫
      (ihom (Δ[1] : SSet.{u})).map p)
    (by
      have hEval : (ihom (Δ[1] : SSet.{u})).map p ≫ internalHomEdgeEval₁ Y =
          internalHomEdgeEval₁ X ≫ p := by
        unfold internalHomEdgeEval₁; exact ihom_map_comp_eval p stdSimplex1Vertex1
      rw [Category.assoc, hEval, ← Category.assoc, ← pullback.condition, Category.assoc]
      congr 1
      exact (SSet.const_comp x p).symm)

private lemma edgeIsEquivalence_of_edge_eq' {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he' : EdgeIsEquivalence e') (h : e.edge = e'.edge) :
    EdgeIsEquivalence e := by
  have hx : x' = x := by rw [← e'.src_eq, ← e.src_eq, h]
  have hy : y' = y := by rw [← e'.tgt_eq, ← e.tgt_eq, h]
  subst hx hy
  have heq : e = e' := SSet.Edge.ext h
  rw [heq]
  exact he'

private lemma quasicategory_of_pullback_right_qcatIsofibration'
    {A E C : SSet.{u}} [SSet.Quasicategory A] (g : A ⟶ C) (p : E ⟶ C)
    (hp : QCatIsofibration p) :
    SSet.Quasicategory (pullback g p) := by
  have := (qcatIsofibration_pullback_fst g p hp).innerFibration
  exact SSet.quasicategory_of_innerFibration (pullback.fst g p)

private lemma internalHomPrecomp_comp_eval' {K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂) (k : K₁ _⦋0⦌) :
    internalHomPrecomp i Q ≫ internalHomEvaluationAtVertex K₁ Q k =
      internalHomEvaluationAtVertex K₂ Q (i.app (op ⦋0⦌) k) := by
  unfold internalHomPrecomp internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  have hunit : K₁.unitHomEquiv.symm k ≫ i = K₂.unitHomEquiv.symm (i.app (op ⦋0⦌) k) := by
    apply K₂.unitHomEquiv.injective
    simp [SSet.unitHomEquiv]
  have hpre : (K₁ ◁ (MonoidalClosed.pre i).app Q) ≫ (ihom.ev K₁).app Q =
      (i ▷ ((ihom K₂).obj Q)) ≫ (ihom.ev K₂).app Q := by
    simp
  calc (λ_ ((ihom K₂).obj Q)).inv ≫
        ((𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre i).app Q) ≫
        (K₁.unitHomEquiv.symm k ⊗ₘ 𝟙 ((ihom K₁).obj Q)) ≫ (ihom.ev K₁).app Q
      = (λ_ ((ihom K₂).obj Q)).inv ≫
        (K₁.unitHomEquiv.symm k ▷ ((ihom K₂).obj Q)) ≫
        (K₁ ◁ (MonoidalClosed.pre i).app Q) ≫ (ihom.ev K₁).app Q := by
          rw [MonoidalCategory.tensorHom_id]
          simp only [← Category.assoc, MonoidalCategory.whisker_exchange]
    _ = (λ_ ((ihom K₂).obj Q)).inv ≫
        ((K₁.unitHomEquiv.symm k ≫ i) ⊗ₘ 𝟙 ((ihom K₂).obj Q)) ≫ (ihom.ev K₂).app Q := by
          rw [hpre, MonoidalCategory.tensorHom_id]
          simp only [← Category.assoc, MonoidalCategory.comp_whiskerRight]
    _ = _ := by rw [hunit]

private lemma mono_of_domain_unit'' {X : SSet.{u}} (f : 𝟙_ SSet.{u} ⟶ X) : Mono f :=
  ⟨fun {_} a b _ ↦ (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext a b⟩

private lemma internalHomEvaluationAtVertex_eq_precomp_unitIso' {K : SSet.{u}} (L : SSet.QCat.{u})
    (k : K _⦋0⦌) :
    internalHomEvaluationAtVertex K L.obj k =
      (functorQCatRestriction (K.unitHomEquiv.symm k) L).hom ≫ (functorQCatUnitIso L).hom.hom := by
  have h1 : (functorQCatUnitIso L).hom.hom =
      internalHomEvaluationAtVertex (𝟙_ SSet.{u}) L.obj PUnit.unit := by
    unfold internalHomEvaluationAtVertex functorQCatUnitIso
    have hunit : (𝟙_ SSet.{u}).unitHomEquiv.symm PUnit.unit = 𝟙 (𝟙_ SSet.{u}) :=
      (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext _ _
    rw [MonoidalCategory.tensorHom_id, hunit, MonoidalCategory.id_whiskerRight, Category.id_comp]
    rfl
  rw [h1]
  change _ = internalHomPrecomp (K.unitHomEquiv.symm k) L.obj ≫
    internalHomEvaluationAtVertex (𝟙_ SSet.{u}) L.obj PUnit.unit
  rw [internalHomPrecomp_comp_eval']
  congr 1
  simp [SSet.unitHomEquiv]

private lemma internalHomVertexMap_internalHomPrecomp' {K₁ K₂ Q : SSet.{u}}
    (i : K₁ ⟶ K₂) (v : ((ihom K₂).obj Q) _⦋0⦌) :
    internalHomVertexMap K₁ Q ((internalHomPrecomp i Q).app (op ⦋0⦌) v) =
      i ≫ internalHomVertexMap K₂ Q v := by
  unfold internalHomVertexMap internalHomPrecomp
  have h1 : ((ihom K₁).obj Q).unitHomEquiv.symm (((MonoidalClosed.pre i).app Q).app (op ⦋0⦌) v) =
      ((ihom K₂).obj Q).unitHomEquiv.symm v ≫ (MonoidalClosed.pre i).app Q := by
    apply ((ihom K₁).obj Q).unitHomEquiv.injective
    simp [SSet.unitHomEquiv]
  rw [h1]
  unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]
  rw [← Category.assoc (K₁ ◁ _), MonoidalCategory.whisker_exchange, Category.assoc]
  rw [← Category.assoc (ρ_ K₁).inv, ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
  rfl

/-- Given an edge `α : SSet.Edge a₁ a₂` in `Fun(Δ[1], Q)`, constructs the two 2-simplices
`σ_lo, σ_hi : Q _⦋2⦌` decomposing the associated square `Δ[1] ⊗ Δ[1] ⟶ Q` with shared diagonal
`Q.δ 1 σ_lo = Q.δ 1 σ_hi`, source arrow `Q.δ 2 σ_hi = a₁`, target arrow `Q.δ 0 σ_lo = a₂`,
left edge `Q.δ 2 σ_lo = eval₀(α)`, and right edge `Q.δ 0 σ_hi = eval₁(α)`. -/
private lemma arrowEdge_square_simplices {Q : SSet.{u}}
    {a₁ a₂ : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌}
    (α : SSet.Edge a₁ a₂) :
    ∃ σ_lo σ_hi : Q _⦋2⦌,
      Q.δ 1 σ_lo = Q.δ 1 σ_hi ∧
      Q.δ 2 σ_hi = (internalHomVertexMap (Δ[1] : SSet.{u}) Q a₁).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ∧
      Q.δ 0 σ_lo = (internalHomVertexMap (Δ[1] : SSet.{u}) Q a₂).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ∧
      Q.δ 2 σ_lo = (internalHomEdgeEval₀ Q).app (op ⦋1⦌) α.edge ∧
      Q.δ 0 σ_hi = (internalHomEdgeEval₁ Q).app (op ⦋1⦌) α.edge := by
  let Sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q :=
    (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.edge)
  let τ_lo : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift
      (SSet.stdSimplex.σ (1 : Fin 2))
      (SSet.stdSimplex.σ (0 : Fin 2))
  let τ_hi : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift
      (SSet.stdSimplex.σ (0 : Fin 2))
      (SSet.stdSimplex.σ (1 : Fin 2))
  refine ⟨SSet.yonedaEquiv (τ_lo ≫ Sq), SSet.yonedaEquiv (τ_hi ≫ Sq), ?_, ?_, ?_, ?_, ?_⟩
  · rw [yonedaEquiv_delta_comp 1 (τ_lo ≫ Sq), yonedaEquiv_delta_comp 1 (τ_hi ≫ Sq)]
    have hτ : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ_lo = SSet.stdSimplex.δ (1 : Fin 3) ≫ τ_hi := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ_lo, τ_hi, Category.assoc, CartesianMonoidalCategory.lift_fst]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
      · simp only [τ_lo, τ_hi, Category.assoc, CartesianMonoidalCategory.lift_snd]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, ← Category.assoc, hτ, Category.assoc]; rfl
  · rw [yonedaEquiv_delta_comp 2 (τ_hi ≫ Sq)]
    have h1 : SSet.stdSimplex.δ 2 ≫ τ_hi ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
        (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
      · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
    simp only [Sq, ← Category.assoc]
    rw [Category.assoc (SSet.stdSimplex.δ 2), h1, Category.assoc,
      ← MonoidalClosed.uncurry_natural_left]
    have hd1 : (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0 ≫ SSet.yonedaEquiv.symm α.edge =
        ((ihom (Δ[1] : SSet.{u})).obj Q).unitHomEquiv.symm a₁ := by
      apply ((ihom (Δ[1] : SSet.{u})).obj Q).unitHomEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine Eq.trans ?_ α.src_eq
      change ((SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌)) stdSimplex1Vertex0 = _
      have h1' : (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
          (SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌) stdSimplex1Vertex0 := by
        simp only [NatTrans.comp_app, types_comp_apply]
        congr 1; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← h1']
      change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge) = _
      rw [← yonedaEquiv_delta_comp 1, Equiv.apply_symm_apply]
    rw [hd1]; rfl
  · rw [yonedaEquiv_delta_comp 0 (τ_lo ≫ Sq)]
    have h1 : SSet.stdSimplex.δ 0 ≫ τ_lo ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
        (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
      · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
    simp only [Sq, ← Category.assoc]
    rw [Category.assoc (SSet.stdSimplex.δ 0), h1, Category.assoc,
      ← MonoidalClosed.uncurry_natural_left]
    have hd0 : (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1 ≫ SSet.yonedaEquiv.symm α.edge =
        ((ihom (Δ[1] : SSet.{u})).obj Q).unitHomEquiv.symm a₂ := by
      apply ((ihom (Δ[1] : SSet.{u})).obj Q).unitHomEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine Eq.trans ?_ α.tgt_eq
      change ((SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌)) stdSimplex1Vertex1 = _
      have h0' : (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
          (SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌) stdSimplex1Vertex1 := by
        simp only [NatTrans.comp_app, types_comp_apply]
        congr 1; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← h0']
      change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge) = _
      rw [← yonedaEquiv_delta_comp 0, Equiv.apply_symm_apply]
    rw [hd0]; rfl
  · have hmap : SSet.stdSimplex.δ 2 ≫ τ_lo ≫ Sq =
        SSet.yonedaEquiv.symm α.edge ≫ internalHomEdgeEval₀ Q := by
      unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex
      have h1 : SSet.stdSimplex.δ 2 ≫ τ_lo ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
          (λ_ (Δ[1] : SSet.{u})).inv ≫
            (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
        · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
      calc SSet.stdSimplex.δ 2 ≫ τ_lo ≫ Sq
          = (SSet.stdSimplex.δ 2 ≫ τ_lo ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.edge) := by simp only [Sq, Category.assoc]
        _ = (λ_ (Δ[1] : SSet.{u})).inv ≫
              (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) ▷ (Δ[1] : SSet.{u})) ≫
              ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm α.edge) ≫
              (ihom.ev (Δ[1] : SSet.{u})).app Q := by rw [h1, Category.assoc]; rfl
        _ = (λ_ (Δ[1] : SSet.{u})).inv ≫
              ((𝟙_ SSet.{u}) ◁ SSet.yonedaEquiv.symm α.edge) ≫
              (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) ▷ ((ihom (Δ[1] : SSet.{u})).obj Q)) ≫
              (ihom.ev (Δ[1] : SSet.{u})).app Q := by
                simp only [← Category.assoc, MonoidalCategory.whisker_exchange]
        _ = _ := by
                rw [← Category.assoc (λ_ _).inv, ← MonoidalCategory.leftUnitor_inv_naturality,
                  MonoidalCategory.tensorHom_id]
                simp only [Category.assoc]
    rw [yonedaEquiv_delta_comp 2 (τ_lo ≫ Sq), hmap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · have hmap : SSet.stdSimplex.δ 0 ≫ τ_hi ≫ Sq =
        SSet.yonedaEquiv.symm α.edge ≫ internalHomEdgeEval₁ Q := by
      unfold internalHomEdgeEval₁ internalHomEvaluationAtVertex
      have h1 : SSet.stdSimplex.δ 0 ≫ τ_hi ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
          (λ_ (Δ[1] : SSet.{u})).inv ≫
            (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
        · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
      calc SSet.stdSimplex.δ 0 ≫ τ_hi ≫ Sq
          = (SSet.stdSimplex.δ 0 ≫ τ_hi ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom) ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.edge) := by simp only [Sq, Category.assoc]
        _ = (λ_ (Δ[1] : SSet.{u})).inv ≫
              (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) ▷ (Δ[1] : SSet.{u})) ≫
              ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm α.edge) ≫
              (ihom.ev (Δ[1] : SSet.{u})).app Q := by rw [h1, Category.assoc]; rfl
        _ = (λ_ (Δ[1] : SSet.{u})).inv ≫
              ((𝟙_ SSet.{u}) ◁ SSet.yonedaEquiv.symm α.edge) ≫
              (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) ▷ ((ihom (Δ[1] : SSet.{u})).obj Q)) ≫
              (ihom.ev (Δ[1] : SSet.{u})).app Q := by
                simp only [← Category.assoc, MonoidalCategory.whisker_exchange]
        _ = _ := by
                rw [← Category.assoc (λ_ _).inv, ← MonoidalCategory.leftUnitor_inv_naturality,
                  MonoidalCategory.tensorHom_id]
                simp only [Category.assoc]
    rw [yonedaEquiv_delta_comp 0 (τ_hi ≫ Sq), hmap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-! ## Section 1: Replete-Marking `QCatIsofibration`s for Right-Roof & Left-Roof Slices -/

section RepleteMarkingRoofIsofibrations

/-- A `2`-of-`3` property for an edge marking `W` on a simplicial set `Q`. -/
def EdgeMarkingHasTwoOfThree {Q : SSet.{u}} (W : EdgeMarking Q) : Prop :=
  ∀ σ : Q _⦋2⦌,
    (W.marked (Q.δ 2 σ) → W.marked (Q.δ 0 σ) → W.marked (Q.δ 1 σ)) ∧
    (W.marked (Q.δ 2 σ) → W.marked (Q.δ 1 σ) → W.marked (Q.δ 0 σ)) ∧
    (W.marked (Q.δ 0 σ) → W.marked (Q.δ 1 σ) → W.marked (Q.δ 2 σ))

/-- Arrow-repleteness of an edge marking `W` on a quasicategory `Q`: whenever `α : a₁ ⟶ a₂`
is an `EdgeIsEquivalence` in `Fun(Δ[1], Q)` and `a₁` is `W`-marked, `a₂` is also `W`-marked. -/
def EdgeMarkingArrowReplete {Q : SSet.{u}} [SSet.Quasicategory Q] (W : EdgeMarking Q) : Prop :=
  ∀ {a₁ a₂ : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌} (α : SSet.Edge a₁ a₂),
    EdgeIsEquivalence α →
    W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₁).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) →
    W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₂).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

/-- Any edge marking `W` on a quasicategory `Q` that contains all `EdgeIsEquivalence`s and
satisfies 2-of-3 on 2-simplices is arrow-replete (`EdgeMarkingArrowReplete W`). -/
theorem marked_of_arrowEquivalence_of_twoOfThree {Q : SSet.{u}} [SSet.Quasicategory Q]
    (W : EdgeMarking Q)
    (hEq : ∀ e : Q _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → W.marked e)
    (h23 : EdgeMarkingHasTwoOfThree W) :
    EdgeMarkingArrowReplete W := by
  intro a₁ a₂ α hα ha₁
  obtain ⟨σ_lo, σ_hi, hdiag, hd2_hi, hd0_lo, hd2_lo, hd0_hi⟩ := arrowEdge_square_simplices α
  have hlo : W.marked (Q.δ 2 σ_lo) := by
    rw [hd2_lo]
    exact hEq _ (edgeIsEquivalence_of_edge_eq' (hα.map (internalHomEdgeEval₀ Q)) rfl)
  have hhi : W.marked (Q.δ 0 σ_hi) := by
    rw [hd0_hi]
    exact hEq _ (edgeIsEquivalence_of_edge_eq' (hα.map (internalHomEdgeEval₁ Q)) rfl)
  have ha1' : W.marked (Q.δ 2 σ_hi) := by rw [hd2_hi]; exact ha₁
  have hdiagM : W.marked (Q.δ 1 σ_lo) := by
    rw [hdiag]; exact (h23 σ_hi).1 ha1' hhi
  rw [← hd0_lo]
  exact (h23 σ_lo).2.1 hlo hdiagM

/-- The canonical saturated edge marking on `A` induced by a quasicategory functor `ell : A ⟶ L`:
all edges of `A` sent to `EdgeIsEquivalence`s in `L`. -/
abbrev saturatedEdgeMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L) : EdgeMarking A.obj :=
  pullbackEdgeMarkingAlong ell.hom (equivEdgeMarking L.obj)

lemma saturatedEdgeMarking_contains_equiv {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    ∀ e : A.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) →
      (saturatedEdgeMarking ell).marked e := fun _ he ↦
  edgeIsEquivalence_of_edge_eq' (he.map ell.hom) rfl

lemma saturatedEdgeMarking_twoOfThree {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    EdgeMarkingHasTwoOfThree (saturatedEdgeMarking ell) := by
  intro σ
  have h23 := edgeIsEquivalence_twoOfThree (ell.hom.app (op ⦋2⦌) σ)
  have hd2 : L.obj.δ 2 (ell.hom.app (op ⦋2⦌) σ) = ell.hom.app (op ⦋1⦌) (A.obj.δ 2 σ) :=
    (NatTrans.naturality_apply ell.hom (SimplexCategory.δ (2 : Fin 3)).op σ).symm
  have hd1 : L.obj.δ 1 (ell.hom.app (op ⦋2⦌) σ) = ell.hom.app (op ⦋1⦌) (A.obj.δ 1 σ) :=
    (NatTrans.naturality_apply ell.hom (SimplexCategory.δ (1 : Fin 3)).op σ).symm
  have hd0 : L.obj.δ 0 (ell.hom.app (op ⦋2⦌) σ) = ell.hom.app (op ⦋1⦌) (A.obj.δ 0 σ) :=
    (NatTrans.naturality_apply ell.hom (SimplexCategory.δ (0 : Fin 3)).op σ).symm
  rw [hd2, hd1, hd0] at h23
  exact h23

lemma saturatedEdgeMarking_arrowReplete {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    EdgeMarkingArrowReplete (saturatedEdgeMarking ell) :=
  marked_of_arrowEquivalence_of_twoOfThree (saturatedEdgeMarking ell)
    (saturatedEdgeMarking_contains_equiv ell) (saturatedEdgeMarking_twoOfThree ell)

/-- Discrete two-vertex subcomplex `{left, right} ⊆ PullbackCornerShape`. -/
private def pullbackCornerLRSub : SSet.Subcomplex PullbackCornerShape.{u} where
  obj U := { s : PullbackCornerShape.{u}.obj U |
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingCospan.left) ∨
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingCospan.right) }
  map f s hs := by
    rcases hs with hL | hR
    · exact Or.inl (fun j ↦ hL _)
    · exact Or.inr (fun j ↦ hR _)

private noncomputable def pullbackCornerLR_iso (L : SSet.{u}) :
    ((ihom (pullbackCornerLRSub.{u} : SSet.{u})).obj L) ≅ L ⊗ L := by
  let vL : (pullbackCornerLRSub.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left),
      Or.inl (fun j ↦ by fin_cases j; rfl)⟩
  let vR : (pullbackCornerLRSub.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right),
      Or.inr (fun j ↦ by fin_cases j; rfl)⟩
  let toProd : ((ihom (pullbackCornerLRSub.{u} : SSet.{u})).obj L) ⟶ L ⊗ L :=
    CartesianMonoidalCategory.lift
      (internalHomEvaluationAtVertex (pullbackCornerLRSub.{u} : SSet.{u}) L vL)
      (internalHomEvaluationAtVertex (pullbackCornerLRSub.{u} : SSet.{u}) L vR)
  let fromProdRaw : (pullbackCornerLRSub.{u} : SSet.{u}) ⊗ (L ⊗ L) ⟶ L :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        if p.1.1.obj 0 = ULift.up WalkingCospan.left then p.2.1 else p.2.2
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, ⟨a, b⟩⟩
        rcases hs with hL | hR
        · have h1 : s.obj 0 = ULift.up WalkingCospan.left := hL 0
          have h2 : (PullbackCornerShape.{u}.map f s).obj 0 = ULift.up WalkingCospan.left :=
            hL (f.unop.toOrderHom 0)
          change (if (PullbackCornerShape.{u}.map f s).obj 0 = ULift.up WalkingCospan.left
            then L.map f a else L.map f b) =
            L.map f (if s.obj 0 = ULift.up WalkingCospan.left then a else b)
          simp only [h2, h1, ↓reduceIte]
        · have h1 : s.obj 0 ≠ ULift.up WalkingCospan.left := by rw [hR 0]; intro h; cases h
          have h2 : (PullbackCornerShape.{u}.map f s).obj 0 ≠ ULift.up WalkingCospan.left := by
            change s.obj (f.unop.toOrderHom 0) ≠ ULift.up WalkingCospan.left
            rw [hR (f.unop.toOrderHom 0)]; intro h; cases h
          change (if (PullbackCornerShape.{u}.map f s).obj 0 = ULift.up WalkingCospan.left
            then L.map f a else L.map f b) =
            L.map f (if s.obj 0 = ULift.up WalkingCospan.left then a else b)
          simp only [h2, h1, ↓reduceIte] }
  let fromProd : L ⊗ L ⟶ ((ihom (pullbackCornerLRSub.{u} : SSet.{u})).obj L) :=
    MonoidalClosed.curry fromProdRaw
  refine {
    hom := toProd
    inv := fromProd
    hom_inv_id := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_id_eq_ev]
      change ((pullbackCornerLRSub.{u} : SSet.{u}) ◁ toProd) ≫ fromProdRaw =
        (ihom.ev (pullbackCornerLRSub.{u} : SSet.{u})).app L
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, f⟩
      rcases hs with hL | hR
      · have h0 : s.obj 0 = ULift.up WalkingCospan.left := hL 0
        have hs_eq : (⟨s, Or.inl hL⟩ : (pullbackCornerLRSub.{u} : SSet.{u}).obj U) =
            (pullbackCornerLRSub.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vL := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hL i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingCospan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]; rfl
      · have h0 : s.obj 0 ≠ ULift.up WalkingCospan.left := by rw [hR 0]; intro h; cases h
        have hs_eq : (⟨s, Or.inr hR⟩ : (pullbackCornerLRSub.{u} : SSet.{u}).obj U) =
            (pullbackCornerLRSub.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vR := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hR i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingCospan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]; rfl
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vL =
            CartesianMonoidalCategory.fst L L := by
          unfold internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
          have hcomp :
              ((pullbackCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vL ⊗ₘ 𝟙 _) ≫
                ((ihom.ev _).app L) =
              ((pullbackCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ _) ≫
                (ihom.ev _).app L := by rw [MonoidalCategory.tensorHom_id]
          rw [hcomp, ← Category.assoc ((𝟙_ SSet.{u}) ◁ fromProd),
            MonoidalCategory.whisker_exchange, Category.assoc]
          have huc : ((pullbackCornerLRSub.{u} : SSet.{u}) ◁ fromProd) ≫ (ihom.ev _).app L =
              fromProdRaw := MonoidalClosed.uncurry_curry fromProdRaw
          rw [huc]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
          change (if (ULift.up WalkingCospan.left : ULift.{u} WalkingCospan) =
              ULift.up WalkingCospan.left then a else b) = a
          simp
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hev, Category.id_comp]
      · have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vR =
            CartesianMonoidalCategory.snd L L := by
          unfold internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
          have hcomp :
              ((pullbackCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vR ⊗ₘ 𝟙 _) ≫
                ((ihom.ev _).app L) =
              ((pullbackCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ _) ≫
                (ihom.ev _).app L := by rw [MonoidalCategory.tensorHom_id]
          rw [hcomp, ← Category.assoc ((𝟙_ SSet.{u}) ◁ fromProd),
            MonoidalCategory.whisker_exchange, Category.assoc]
          have huc : ((pullbackCornerLRSub.{u} : SSet.{u}) ◁ fromProd) ≫ (ihom.ev _).app L =
              fromProdRaw := MonoidalClosed.uncurry_curry fromProdRaw
          rw [huc]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
          change (if (ULift.up WalkingCospan.right : ULift.{u} WalkingCospan) =
              ULift.up WalkingCospan.left then a else b) = b
          simp [WalkingCospan.right, WalkingCospan.left]
          intro h; cases h
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hev, Category.id_comp] }

/-- Discrete two-vertex subcomplex `{left, right} ⊆ PushoutCornerShape`. -/
private def pushoutCornerLRSub : SSet.Subcomplex PushoutCornerShape.{u} where
  obj U := { s : PushoutCornerShape.{u}.obj U |
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingSpan.left) ∨
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingSpan.right) }
  map f s hs := by
    rcases hs with hL | hR
    · exact Or.inl (fun j ↦ hL _)
    · exact Or.inr (fun j ↦ hR _)

private noncomputable def pushoutCornerLR_iso (L : SSet.{u}) :
    ((ihom (pushoutCornerLRSub.{u} : SSet.{u})).obj L) ≅ L ⊗ L := by
  let vL : (pushoutCornerLRSub.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left),
      Or.inl (fun j ↦ by fin_cases j; rfl)⟩
  let vR : (pushoutCornerLRSub.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right),
      Or.inr (fun j ↦ by fin_cases j; rfl)⟩
  let toProd : ((ihom (pushoutCornerLRSub.{u} : SSet.{u})).obj L) ⟶ L ⊗ L :=
    CartesianMonoidalCategory.lift
      (internalHomEvaluationAtVertex (pushoutCornerLRSub.{u} : SSet.{u}) L vL)
      (internalHomEvaluationAtVertex (pushoutCornerLRSub.{u} : SSet.{u}) L vR)
  let fromProdRaw : (pushoutCornerLRSub.{u} : SSet.{u}) ⊗ (L ⊗ L) ⟶ L :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        if p.1.1.obj 0 = ULift.up WalkingSpan.left then p.2.1 else p.2.2
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, ⟨a, b⟩⟩
        rcases hs with hL | hR
        · have h1 : s.obj 0 = ULift.up WalkingSpan.left := hL 0
          have h2 : (PushoutCornerShape.{u}.map f s).obj 0 = ULift.up WalkingSpan.left :=
            hL (f.unop.toOrderHom 0)
          change (if (PushoutCornerShape.{u}.map f s).obj 0 = ULift.up WalkingSpan.left
            then L.map f a else L.map f b) =
            L.map f (if s.obj 0 = ULift.up WalkingSpan.left then a else b)
          simp only [h2, h1, ↓reduceIte]
        · have h1 : s.obj 0 ≠ ULift.up WalkingSpan.left := by rw [hR 0]; intro h; cases h
          have h2 : (PushoutCornerShape.{u}.map f s).obj 0 ≠ ULift.up WalkingSpan.left := by
            change s.obj (f.unop.toOrderHom 0) ≠ ULift.up WalkingSpan.left
            rw [hR (f.unop.toOrderHom 0)]; intro h; cases h
          change (if (PushoutCornerShape.{u}.map f s).obj 0 = ULift.up WalkingSpan.left
            then L.map f a else L.map f b) =
            L.map f (if s.obj 0 = ULift.up WalkingSpan.left then a else b)
          simp only [h2, h1, ↓reduceIte] }
  let fromProd : L ⊗ L ⟶ ((ihom (pushoutCornerLRSub.{u} : SSet.{u})).obj L) :=
    MonoidalClosed.curry fromProdRaw
  refine {
    hom := toProd
    inv := fromProd
    hom_inv_id := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_id_eq_ev]
      change ((pushoutCornerLRSub.{u} : SSet.{u}) ◁ toProd) ≫ fromProdRaw =
        (ihom.ev (pushoutCornerLRSub.{u} : SSet.{u})).app L
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, f⟩
      rcases hs with hL | hR
      · have h0 : s.obj 0 = ULift.up WalkingSpan.left := hL 0
        have hs_eq : (⟨s, Or.inl hL⟩ : (pushoutCornerLRSub.{u} : SSet.{u}).obj U) =
            (pushoutCornerLRSub.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vL := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hL i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingSpan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]; rfl
      · have h0 : s.obj 0 ≠ ULift.up WalkingSpan.left := by rw [hR 0]; intro h; cases h
        have hs_eq : (⟨s, Or.inr hR⟩ : (pushoutCornerLRSub.{u} : SSet.{u}).obj U) =
            (pushoutCornerLRSub.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vR := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hR i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingSpan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]; rfl
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vL =
            CartesianMonoidalCategory.fst L L := by
          unfold internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
          have hcomp :
              ((pushoutCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vL ⊗ₘ 𝟙 _) ≫
                ((ihom.ev _).app L) =
              ((pushoutCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ _) ≫
                (ihom.ev _).app L := by rw [MonoidalCategory.tensorHom_id]
          rw [hcomp, ← Category.assoc ((𝟙_ SSet.{u}) ◁ fromProd),
            MonoidalCategory.whisker_exchange, Category.assoc]
          have huc : ((pushoutCornerLRSub.{u} : SSet.{u}) ◁ fromProd) ≫ (ihom.ev _).app L =
              fromProdRaw := MonoidalClosed.uncurry_curry fromProdRaw
          rw [huc]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
          change (if (ULift.up WalkingSpan.left : ULift.{u} WalkingSpan) =
              ULift.up WalkingSpan.left then a else b) = a
          simp
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hev, Category.id_comp]
      · have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vR =
            CartesianMonoidalCategory.snd L L := by
          unfold internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
          have hcomp :
              ((pushoutCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vR ⊗ₘ 𝟙 _) ≫
                ((ihom.ev _).app L) =
              ((pushoutCornerLRSub.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ _) ≫
                (ihom.ev _).app L := by rw [MonoidalCategory.tensorHom_id]
          rw [hcomp, ← Category.assoc ((𝟙_ SSet.{u}) ◁ fromProd),
            MonoidalCategory.whisker_exchange, Category.assoc]
          have huc : ((pushoutCornerLRSub.{u} : SSet.{u}) ◁ fromProd) ≫ (ihom.ev _).app L =
              fromProdRaw := MonoidalClosed.uncurry_curry fromProdRaw
          rw [huc]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
          change (if (ULift.up WalkingSpan.right : ULift.{u} WalkingSpan) =
              ULift.up WalkingSpan.left then a else b) = b
          simp [WalkingSpan.right, WalkingSpan.left]
          intro h; cases h
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hev, Category.id_comp] }

/-- For any quasicategory `A` and arrow-replete marking `W`, the joint endpoint evaluation
`(ev_left, ev_right) : rightRoofQCat A W ⟶ A.obj ⊗ A.obj` is a `QCatIsofibration`. -/
theorem rightRoof_leftRightEval_qcatIsofibration_of_replete
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (hRep : EdgeMarkingArrowReplete W) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift (rightRoofEvalLeft A W) (rightRoofEvalRight A W)) := by
  have : SSet.Quasicategory ((ihom PullbackCornerShape.{u}).obj A.obj) := quasicategory_ihom
  let pAmb : ((ihom PullbackCornerShape.{u}).obj A.obj) ⟶ A.obj ⊗ A.obj :=
    CartesianMonoidalCategory.lift
      (internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj)
      (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj)
  have hpAmb : QCatIsofibration pAmb := by
    let eLR := pullbackCornerLR_iso A.obj
    have hfac : pAmb = internalHomPrecomp pullbackCornerLRSub.{u}.ι A.obj ≫ eLR.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pAmb, eLR, pullbackCornerLR_iso, CartesianMonoidalCategory.lift_fst,
          Category.assoc, internalHomEdgeEval₀, internalHomPrecomp_comp_eval']
        congr 1
      · simp only [pAmb, eLR, pullbackCornerLR_iso, CartesianMonoidalCategory.lift_snd,
          Category.assoc, internalHomEdgeEval₀, internalHomPrecomp_comp_eval']
        congr 1
    rw [hfac]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction pullbackCornerLRSub.{u}.ι A)
      (qcatIsofibration_of_isIso eLR.hom)
  have hcompEq :
      CartesianMonoidalCategory.lift (rightRoofEvalLeft A W) (rightRoofEvalRight A W) =
      (rightRoofQCatIncl A W).hom ≫ pAmb := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [hcompEq]
  refine qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun {x y} e he hx ↦ ?_)
  let eArr := e.map (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj)
  have hsrc : (internalHomVertexMap PullbackCornerShape.{u} A.obj x).app (op ⦋1⦌)
      (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) x)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pullbackCornerRightInclusion.{u} ≫
      internalHomVertexMap PullbackCornerShape.{u} A.obj x).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  have htgt : (internalHomVertexMap PullbackCornerShape.{u} A.obj y).app (op ⦋1⦌)
      (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) y)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pullbackCornerRightInclusion.{u} ≫
      internalHomVertexMap PullbackCornerShape.{u} A.obj y).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  change W.marked _
  rw [htgt]
  exact hRep eArr (he.map _) (hsrc ▸ hx)

/-- For any quasicategory `A` and arrow-replete marking `W`,
`rightRoofEvalLeft A W : rightRoofQCat A W ⟶ A.obj` is a `QCatIsofibration`. -/
theorem rightRoofEvalLeft_qcatIsofibration_of_replete
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (hRep : EdgeMarkingArrowReplete W) :
    QCatIsofibration (rightRoofEvalLeft A W) := by
  have : SSet.Quasicategory ((ihom PullbackCornerShape.{u}).obj A.obj) := quasicategory_ihom
  let vLeft : (𝟙_ SSet.{u}) ⟶ PullbackCornerShape.{u} :=
    PullbackCornerShape.{u}.unitHomEquiv.symm
      (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left))
  have : Mono vLeft := mono_of_domain_unit'' vLeft
  have hpAmb : QCatIsofibration
      (internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj) := by
    have hfac : internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj =
        (functorQCatRestriction vLeft A).hom ≫ (functorQCatUnitIso A).hom.hom := by
      rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval',
        ← internalHomEvaluationAtVertex_eq_precomp_unitIso' A]
      congr 1
    rw [hfac]
    exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction vLeft A)
      (qcatIsofibration_of_isIso (functorQCatUnitIso A).hom.hom)
  refine qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun {x y} e he hx ↦ ?_)
  let eArr := e.map (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj)
  have hsrc : (internalHomVertexMap PullbackCornerShape.{u} A.obj x).app (op ⦋1⦌)
      (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) x)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pullbackCornerRightInclusion.{u} ≫
      internalHomVertexMap PullbackCornerShape.{u} A.obj x).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  have htgt : (internalHomVertexMap PullbackCornerShape.{u} A.obj y).app (op ⦋1⦌)
      (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) y)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pullbackCornerRightInclusion.{u} ≫
      internalHomVertexMap PullbackCornerShape.{u} A.obj y).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  change W.marked _
  rw [htgt]
  exact hRep eArr (he.map _) (hsrc ▸ hx)

/-- For any quasicategory `A`, arrow-replete marking `W`, and vertex `x : A.obj _⦋0⦌`,
`underSliceLeftRoofRightEval A W x : underSliceLeftRoof A W x ⟶ A.obj` is a `QCatIsofibration`
(and hence `underSliceLeftRoof A W x` is a `Quasicategory`). -/
theorem underSliceLeftRoofRightEval_qcatIsofibration_of_replete
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (hRep : EdgeMarkingArrowReplete W)
    (x : A.obj _⦋0⦌) :
    QCatIsofibration (underSliceLeftRoofRightEval A W x) := by
  let evLR := CartesianMonoidalCategory.lift (rightRoofEvalLeft A W) (rightRoofEvalRight A W)
  let inclX : A.obj ⟶ A.obj ⊗ A.obj := CartesianMonoidalCategory.lift (SSet.const x) (𝟙 A.obj)
  let pSnd := pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W)
  have hpb : IsPullback (underSliceLeftRoofRightEval A W x) pSnd inclX evLR := by
    let c : PullbackCone inclX evLR :=
      PullbackCone.mk (underSliceLeftRoofRightEval A W x) pSnd (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_fst]
          change _ = pSnd ≫ rightRoofEvalLeft A W
          rw [← pullback.condition]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
        · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_snd,
            Category.comp_id]
          rfl)
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' c fun s ↦ ?_)
    have hs1 : s.fst ≫ SSet.const x = s.snd ≫ rightRoofEvalLeft A W := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hs2 : s.fst = s.snd ≫ rightRoofEvalRight A W := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hcond_pb : toDeltaZero s.pt ≫ endpointVertex A.obj x =
        s.snd ≫ rightRoofEvalLeft A W := by
      rw [← hs1]; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
    refine ⟨pullback.lift (toDeltaZero s.pt) s.snd hcond_pb,
      ?_, ?_, ?_⟩
    · change pullback.lift _ _ _ ≫ pSnd ≫ rightRoofEvalRight A W = s.fst
      rw [← Category.assoc, pullback.lift_snd, hs2]
    · exact pullback.lift_snd _ _ _
    · intro m hm1 hm2
      exact pullback.hom_ext (k := m)
        (l := pullback.lift (toDeltaZero s.pt) s.snd hcond_pb)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [pullback.lift_snd]; exact hm2)
  exact qcatIsofibration_of_isPullback hpb
    (rightRoof_leftRightEval_qcatIsofibration_of_replete A W hRep)

/-- Dual: for any quasicategory `A` and arrow-replete marking `W`,
`(leftRoofEvalLeft A W, leftRoofEvalRight A W) : leftRoofQCat A W ⟶ A.obj ⊗ A.obj`
is a `QCatIsofibration`. -/
theorem leftRoof_leftRightEval_qcatIsofibration_of_replete
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (hRep : EdgeMarkingArrowReplete W) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift (leftRoofEvalLeft A W) (leftRoofEvalRight A W)) := by
  have : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj A.obj) := quasicategory_ihom
  let pAmb : ((ihom PushoutCornerShape.{u}).obj A.obj) ⟶ A.obj ⊗ A.obj :=
    CartesianMonoidalCategory.lift
      (internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj)
      (internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj)
  have hpAmb : QCatIsofibration pAmb := by
    let eLR := pushoutCornerLR_iso A.obj
    have hfac : pAmb = internalHomPrecomp pushoutCornerLRSub.{u}.ι A.obj ≫ eLR.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pAmb, eLR, pushoutCornerLR_iso, CartesianMonoidalCategory.lift_fst,
          Category.assoc, internalHomEdgeEval₁, internalHomPrecomp_comp_eval']
        congr 1
      · simp only [pAmb, eLR, pushoutCornerLR_iso, CartesianMonoidalCategory.lift_snd,
          Category.assoc, internalHomEdgeEval₁, internalHomPrecomp_comp_eval']
        congr 1
    rw [hfac]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction pushoutCornerLRSub.{u}.ι A)
      (qcatIsofibration_of_isIso eLR.hom)
  have hcompEq :
      CartesianMonoidalCategory.lift (leftRoofEvalLeft A W) (leftRoofEvalRight A W) =
      (leftRoofQCatIncl A W).hom ≫ pAmb := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [hcompEq]
  refine qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun {x y} e he hx ↦ ?_)
  let eArr := e.map (internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj)
  have hsrc : (internalHomVertexMap PushoutCornerShape.{u} A.obj x).app (op ⦋1⦌)
      (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌) x)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pushoutCornerLeftInclusion.{u} ≫
      internalHomVertexMap PushoutCornerShape.{u} A.obj x).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  have htgt : (internalHomVertexMap PushoutCornerShape.{u} A.obj y).app (op ⦋1⦌)
      (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌) y)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pushoutCornerLeftInclusion.{u} ≫
      internalHomVertexMap PushoutCornerShape.{u} A.obj y).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  change W.marked _
  rw [htgt]
  exact hRep eArr (he.map _) (hsrc ▸ hx)

/-- Dual: for any quasicategory `A` and arrow-replete marking `W`,
`leftRoofEvalRight A W : leftRoofQCat A W ⟶ A.obj` is a `QCatIsofibration`. -/
theorem leftRoofEvalRight_qcatIsofibration_of_replete
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (hRep : EdgeMarkingArrowReplete W) :
    QCatIsofibration (leftRoofEvalRight A W) := by
  have : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj A.obj) := quasicategory_ihom
  let vRight : (𝟙_ SSet.{u}) ⟶ PushoutCornerShape.{u} :=
    PushoutCornerShape.{u}.unitHomEquiv.symm
      (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right))
  have : Mono vRight := mono_of_domain_unit'' vRight
  have hpAmb : QCatIsofibration
      (internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj) := by
    have hfac : internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj =
        (functorQCatRestriction vRight A).hom ≫ (functorQCatUnitIso A).hom.hom := by
      rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval',
        ← internalHomEvaluationAtVertex_eq_precomp_unitIso' A]
      congr 1
    rw [hfac]
    exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction vRight A)
      (qcatIsofibration_of_isIso (functorQCatUnitIso A).hom.hom)
  refine qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun {x y} e he hx ↦ ?_)
  let eArr := e.map (internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj)
  have hsrc : (internalHomVertexMap PushoutCornerShape.{u} A.obj x).app (op ⦋1⦌)
      (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌) x)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pushoutCornerLeftInclusion.{u} ≫
      internalHomVertexMap PushoutCornerShape.{u} A.obj x).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  have htgt : (internalHomVertexMap PushoutCornerShape.{u} A.obj y).app (op ⦋1⦌)
      (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
        ((internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌) y)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change (pushoutCornerLeftInclusion.{u} ≫
      internalHomVertexMap PushoutCornerShape.{u} A.obj y).app (op ⦋1⦌) _ = _
    rw [internalHomVertexMap_internalHomPrecomp']
  change W.marked _
  rw [htgt]
  exact hRep eArr (he.map _) (hsrc ▸ hx)

/-- Dual: for any quasicategory `A`, arrow-replete marking `W`, and vertex `x : A.obj _⦋0⦌`,
`overSliceRightRoofLeftEval A W x : overSliceRightRoof A W x ⟶ A.obj` is a `QCatIsofibration`
(and hence `overSliceRightRoof A W x` is a `Quasicategory`). -/
theorem overSliceRightRoofLeftEval_qcatIsofibration_of_replete
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (hRep : EdgeMarkingArrowReplete W)
    (x : A.obj _⦋0⦌) :
    QCatIsofibration (overSliceRightRoofLeftEval A W x) := by
  let evLR := CartesianMonoidalCategory.lift (leftRoofEvalLeft A W) (leftRoofEvalRight A W)
  let inclX : A.obj ⟶ A.obj ⊗ A.obj := CartesianMonoidalCategory.lift (𝟙 A.obj) (SSet.const x)
  let pSnd := pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W)
  have hpb : IsPullback (overSliceRightRoofLeftEval A W x) pSnd inclX evLR := by
    let c : PullbackCone inclX evLR :=
      PullbackCone.mk (overSliceRightRoofLeftEval A W x) pSnd (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_fst,
            Category.comp_id]
          rfl
        · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_snd]
          change _ = pSnd ≫ leftRoofEvalRight A W
          rw [← pullback.condition]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl)
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' c fun s ↦ ?_)
    have hs1 : s.fst = s.snd ≫ leftRoofEvalLeft A W := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hs2 : s.fst ≫ SSet.const x = s.snd ≫ leftRoofEvalRight A W := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hcond_pb : toDeltaZero s.pt ≫ endpointVertex A.obj x =
        s.snd ≫ leftRoofEvalRight A W := by
      rw [← hs2]; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
    refine ⟨pullback.lift (toDeltaZero s.pt) s.snd hcond_pb,
      ?_, ?_, ?_⟩
    · change pullback.lift _ _ _ ≫ pSnd ≫ leftRoofEvalLeft A W = s.fst
      rw [← Category.assoc, pullback.lift_snd, hs1]
    · exact pullback.lift_snd _ _ _
    · intro m hm1 hm2
      exact pullback.hom_ext (k := m)
        (l := pullback.lift (toDeltaZero s.pt) s.snd hcond_pb)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [pullback.lift_snd]; exact hm2)
  exact qcatIsofibration_of_isPullback hpb
    (leftRoof_leftRightEval_qcatIsofibration_of_replete A W hRep)

end RepleteMarkingRoofIsofibrations

/-! ## Section 2: 2-of-3 Marking Collapse & Strict Marking Reflection on Roof Slices -/

section SaturatedRoofMarkingEquality

/-- In `Fun(Δ[1], Q)`, if `W` satisfies 2-of-3 on 2-simplices and `α : a₁ ⟶ a₂` is an edge
whose endpoints `a₁, a₂` are both `W`-marked, then `eval₀(α)` is `W`-marked iff `eval₁(α)` is
`W`-marked. -/
theorem arrowEdge_eval_marked_iff_of_twoOfThree {Q : SSet.{u}}
    (W : EdgeMarking Q) (h23 : EdgeMarkingHasTwoOfThree W)
    {a₁ a₂ : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌}
    (α : SSet.Edge a₁ a₂)
    (ha₁ : W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₁).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
    (ha₂ : W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₂).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) :
    W.marked ((internalHomEdgeEval₀ Q).app (op ⦋1⦌) α.edge) ↔
      W.marked ((internalHomEdgeEval₁ Q).app (op ⦋1⦌) α.edge) := by
  obtain ⟨σ_lo, σ_hi, hdiag, hd2_hi, hd0_lo, hd2_lo, hd0_hi⟩ := arrowEdge_square_simplices α
  have ha1' : W.marked (Q.δ 2 σ_hi) := by rw [hd2_hi]; exact ha₁
  have ha2' : W.marked (Q.δ 0 σ_lo) := by rw [hd0_lo]; exact ha₂
  constructor
  · intro h0
    have hlo : W.marked (Q.δ 2 σ_lo) := by rw [hd2_lo]; exact h0
    have hdiagM : W.marked (Q.δ 1 σ_hi) := by rw [← hdiag]; exact (h23 σ_lo).1 hlo ha2'
    rw [← hd0_hi]
    exact (h23 σ_hi).2.1 ha1' hdiagM
  · intro h1
    have hhi : W.marked (Q.δ 0 σ_hi) := by rw [hd0_hi]; exact h1
    have hdiagM : W.marked (Q.δ 1 σ_lo) := by rw [hdiag]; exact (h23 σ_hi).1 ha1' hhi
    rw [← hd2_lo]
    exact (h23 σ_lo).2.2 ha2' hdiagM

/-- For any edge marking `W` satisfying 2-of-3 on 2-simplices, `underSliceLeftRoofMarking A W x`
equals the pullback of `W` along `underSliceLeftRoofRightEval A W x`. -/
theorem underSliceLeftRoofMarking_eq_pullback_rightEval_of_twoOfThree
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (h23 : EdgeMarkingHasTwoOfThree W)
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoofMarking A W x =
      pullbackEdgeMarkingAlong (underSliceLeftRoofRightEval A W x) W := by
  apply edgeMarking_ext
  intro e
  have hright : rightRoofEvalRight A W =
      (rightRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right)) := by
    unfold rightRoofEvalRight internalHomEdgeEval₀
    rw [internalHomPrecomp_comp_eval']
    rfl
  constructor
  · intro he
    change W.marked (((pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫
      rightRoofEvalRight A W).app (op ⦋1⦌)) e)
    rw [hright]
    exact he (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))
  · intro heR v
    have hR : W.marked
        (((pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫
            (rightRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))).app (op ⦋1⦌)) e) := by
      change W.marked (((pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫
        rightRoofEvalRight A W).app (op ⦋1⦌)) e) at heR
      rw [hright] at heR; exact heR
    have hv : v = CategoryTheory.ComposableArrows.mk₀ (v.obj 0) := by
      refine CategoryTheory.ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun i hi ↦ ?_)
      simp at hi
    rcases hobj : (v.obj 0).down with _ | _ | _
    · have hvO : v = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.one) := by
        rw [hv, show v.obj 0 = ULift.up WalkingCospan.one from ULift.ext hobj]
      rw [hvO]
      let fRR : underSliceLeftRoof A W x ⟶ (rightRoofQCat A W).obj :=
        pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W)
      let eRR : (rightRoofQCat A W).obj _⦋1⦌ := fRR.app (op ⦋1⦌) e
      let α : SSet.Edge
          (((rightRoofQCatIncl A W).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌)
            ((rightRoofQCat A W).obj.δ 1 eRR))
          (((rightRoofQCatIncl A W).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌)
            ((rightRoofQCat A W).obj.δ 0 eRR)) :=
        (SSet.Edge.mk' eRR).map
          ((rightRoofQCatIncl A W).hom ≫ internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj)
      have ha_marked : ∀ u : (rightRoofQCat A W).obj _⦋0⦌,
          W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
            (((rightRoofQCatIncl A W).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) u)).app
              (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun u ↦ by
        have hmem := (mem_fullSubcomplexOnVertices_zero_iff _ _ u.val).1 u.property
        have hsrc : (internalHomVertexMap PullbackCornerShape.{u} A.obj u.val).app (op ⦋1⦌)
            (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
            (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
              ((internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) u.val)).app
                (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
          change (pullbackCornerRightInclusion.{u} ≫
            internalHomVertexMap PullbackCornerShape.{u} A.obj u.val).app (op ⦋1⦌) _ = _
          rw [internalHomVertexMap_internalHomPrecomp']
        exact hsrc ▸ hmem
      have hiff := arrowEdge_eval_marked_iff_of_twoOfThree W h23 α
        (ha_marked ((rightRoofQCat A W).obj.δ 1 eRR))
        (ha_marked ((rightRoofQCat A W).obj.δ 0 eRR))
      have heval0 : (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) α.edge =
          ((fRR ≫ (rightRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))).app (op ⦋1⦌)) e := by
        change ((fRR ≫ (rightRoofQCatIncl A W).hom ≫
          internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
          internalHomEdgeEval₀ A.obj).app (op ⦋1⦌)) e = _
        rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval']
        rfl
      have heval1 : (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) α.edge =
          ((fRR ≫ (rightRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.one))).app (op ⦋1⦌)) e := by
        change ((fRR ≫ (rightRoofQCatIncl A W).hom ≫
          internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
          internalHomEdgeEval₁ A.obj).app (op ⦋1⦌)) e = _
        rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval']
        rfl
      change W.marked (((fRR ≫ (rightRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.one))).app (op ⦋1⦌)) e)
      rw [← heval1]
      exact hiff.1 (heval0.symm ▸ hR)
    · have hvL : v = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left) := by
        rw [hv, show v.obj 0 = ULift.up WalkingCospan.left from ULift.ext hobj]
      rw [hvL]
      have hleft : rightRoofEvalLeft A W =
          (rightRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left)) := by
        unfold rightRoofEvalLeft rightRoofToArrow internalHomEdgeEval₀
        change (rightRoofQCatIncl A W).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫
            internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj stdSimplex1Vertex0 = _
        rw [internalHomPrecomp_comp_eval']
        rfl
      have hcond : (pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫
          rightRoofEvalLeft A W).app (op ⦋1⦌) e = (SSet.Edge.id x).edge := by
        rw [← pullback.condition]
        change A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
          A.obj.map (SimplexCategory.σ (0 : Fin 1)).op x
        have hmap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext i; fin_cases i <;> rfl
        rw [hmap]
      change W.marked (((pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫
        (rightRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left))).app (op ⦋1⦌)) e)
      rw [← hleft, hcond]
      exact W.id_marked x
    · have hvR : v = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right) := by
        rw [hv, show v.obj 0 = ULift.up WalkingCospan.right from ULift.ext hobj]
      rw [hvR]
      exact hR

/-- Whenever `W` satisfies 2-of-3 on 2-simplices, `underSliceLeftRoofToRightPullback ell W hInv x`
strictly reflects markings. -/
theorem underSliceLeftRoofToRightPullback_reflectsMarking_of_twoOfThree
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (h23 : EdgeMarkingHasTwoOfThree W)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) (e : (underSliceLeftRoof A W x) _⦋1⦌) :
    (underSliceLeftRoofPullbackMarking ell W x).marked
        ((underSliceLeftRoofToRightPullback ell W hInv x).app (op ⦋1⦌) e) ↔
      (underSliceLeftRoofMarking A W x).marked e := by
  rw [underSliceLeftRoofMarking_eq_pullback_rightEval_of_twoOfThree A W h23 x]
  change W.marked (((underSliceLeftRoofToRightPullback ell W hInv x ≫
    pullback.fst ell.hom _).app (op ⦋1⦌)) e) ↔ _
  simp [underSliceLeftRoofToRightPullback, pullbackEdgeMarkingAlong]

/-- Dual: for any edge marking `W` satisfying 2-of-3 on 2-simplices,
`overSliceRightRoofMarking A W x` equals the pullback of `W` along
`overSliceRightRoofLeftEval A W x`. -/
theorem overSliceRightRoofMarking_eq_pullback_leftEval_of_twoOfThree
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (h23 : EdgeMarkingHasTwoOfThree W)
    (x : A.obj _⦋0⦌) :
    overSliceRightRoofMarking A W x =
      pullbackEdgeMarkingAlong (overSliceRightRoofLeftEval A W x) W := by
  apply edgeMarking_ext
  intro e
  have hleft : leftRoofEvalLeft A W =
      (leftRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left)) := by
    unfold leftRoofEvalLeft internalHomEdgeEval₁
    rw [internalHomPrecomp_comp_eval']
    rfl
  constructor
  · intro he
    change W.marked (((pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
      leftRoofEvalLeft A W).app (op ⦋1⦌)) e)
    rw [hleft]
    exact he (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))
  · intro heL v
    have hL : W.marked
        (((pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
            (leftRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))).app (op ⦋1⦌)) e) := by
      change W.marked (((pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
        leftRoofEvalLeft A W).app (op ⦋1⦌)) e) at heL
      rw [hleft] at heL; exact heL
    have hv : v = CategoryTheory.ComposableArrows.mk₀ (v.obj 0) := by
      refine CategoryTheory.ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun i hi ↦ ?_)
      simp at hi
    rcases hobj : (v.obj 0).down with _ | _ | _
    · have hvZ : v = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.zero) := by
        rw [hv, show v.obj 0 = ULift.up WalkingSpan.zero from ULift.ext hobj]
      rw [hvZ]
      let fLR : overSliceRightRoof A W x ⟶ (leftRoofQCat A W).obj :=
        pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W)
      let eLR : (leftRoofQCat A W).obj _⦋1⦌ := fLR.app (op ⦋1⦌) e
      let α : SSet.Edge
          (((leftRoofQCatIncl A W).hom ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌)
            ((leftRoofQCat A W).obj.δ 1 eLR))
          (((leftRoofQCatIncl A W).hom ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌)
            ((leftRoofQCat A W).obj.δ 0 eLR)) :=
        (SSet.Edge.mk' eLR).map
          ((leftRoofQCatIncl A W).hom ≫ internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj)
      have ha_marked : ∀ u : (leftRoofQCat A W).obj _⦋0⦌,
          W.marked ((internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
            (((leftRoofQCatIncl A W).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌) u)).app
              (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun u ↦ by
        have hmem := (mem_fullSubcomplexOnVertices_zero_iff _ _ u.val).1 u.property
        have hsrc : (internalHomVertexMap PushoutCornerShape.{u} A.obj u.val).app (op ⦋1⦌)
            (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
            (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
              ((internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌) u.val)).app
                (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
          change (pushoutCornerLeftInclusion.{u} ≫
            internalHomVertexMap PushoutCornerShape.{u} A.obj u.val).app (op ⦋1⦌) _ = _
          rw [internalHomVertexMap_internalHomPrecomp']
        exact hsrc ▸ hmem
      have hiff := arrowEdge_eval_marked_iff_of_twoOfThree W h23 α
        (ha_marked ((leftRoofQCat A W).obj.δ 1 eLR))
        (ha_marked ((leftRoofQCat A W).obj.δ 0 eLR))
      have heval0 : (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) α.edge =
          ((fLR ≫ (leftRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.zero))).app (op ⦋1⦌)) e := by
        change ((fLR ≫ (leftRoofQCatIncl A W).hom ≫
          internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
          internalHomEdgeEval₀ A.obj).app (op ⦋1⦌)) e = _
        rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval']
        rfl
      have heval1 : (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) α.edge =
          ((fLR ≫ (leftRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))).app (op ⦋1⦌)) e := by
        change ((fLR ≫ (leftRoofQCatIncl A W).hom ≫
          internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
          internalHomEdgeEval₁ A.obj).app (op ⦋1⦌)) e = _
        rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval']
        rfl
      change W.marked (((fLR ≫ (leftRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.zero))).app (op ⦋1⦌)) e)
      rw [← heval0]
      exact hiff.2 (heval1.symm ▸ hL)
    · have hvL : v = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left) := by
        rw [hv, show v.obj 0 = ULift.up WalkingSpan.left from ULift.ext hobj]
      rw [hvL]
      exact hL
    · have hvR : v = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right) := by
        rw [hv, show v.obj 0 = ULift.up WalkingSpan.right from ULift.ext hobj]
      rw [hvR]
      have hright : leftRoofEvalRight A W =
          (leftRoofQCatIncl A W).hom ≫
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right)) := by
        unfold leftRoofEvalRight leftRoofToArrow internalHomEdgeEval₁
        change (leftRoofQCatIncl A W).hom ≫
            internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫
            internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj stdSimplex1Vertex1 = _
        rw [internalHomPrecomp_comp_eval']
        rfl
      have hcond : (pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
          leftRoofEvalRight A W).app (op ⦋1⦌) e = (SSet.Edge.id x).edge := by
        rw [← pullback.condition]
        change A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
          A.obj.map (SimplexCategory.σ (0 : Fin 1)).op x
        have hmap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext i; fin_cases i <;> rfl
        rw [hmap]
      change W.marked (((pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
        (leftRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right))).app (op ⦋1⦌)) e)
      rw [← hright, hcond]
      exact W.id_marked x

end SaturatedRoofMarkingEquality

/-! ## Section 3: Dual Over-Slice Right-Roof Gap 1 Reduction -/

section OverSliceRightRoofGap1Reduction

local instance ulrfPushoutCornerIndexCategory' : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- The pulled-back marking on `A ×_L L_{/ell x}` along `fst : A ×_L L_{/ell x} ⟶ A`. -/
abbrev edgeTargetFiberPullbackMarking {A L : SSet.{u}} (ell : A ⟶ L) (W : EdgeMarking A)
    (x : A _⦋0⦌) :
    EdgeMarking (pullback ell (edgeTargetFiberSource L (ell.app (op ⦋0⦌) x))) :=
  pullbackEdgeMarkingAlong
    (pullback.fst ell (edgeTargetFiberSource L (ell.app (op ⦋0⦌) x))) W

/-- The canonical map `A_{/x} ⟶ A ×_L L_{/ell x}` for the arrow-fiber over-slice
`edgeTargetFiber`. -/
noncomputable def edgeTargetFiberToSourcePullback {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    edgeTargetFiber A x ⟶ pullback ell (edgeTargetFiberSource L (ell.app (op ⦋0⦌) x)) :=
  pullback.lift (edgeTargetFiberSource A x)
    (edgeTargetFiberMap ell x) (by
    unfold edgeTargetFiberSource edgeTargetFiberMap edgeTargetFiberToHom
    rw [Category.assoc, ← Category.assoc (pullback.lift _ _ _)]
    erw [pullback.lift_snd]
    rw [Category.assoc]
    unfold internalHomEdgeEval₀
    rw [ihom_map_comp_eval])

lemma edgeTargetFiberToSourcePullback_preservesMarking {A L : SSet.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A) (x : A _⦋0⦌) (e : (edgeTargetFiber A x) _⦋1⦌)
    (he : (edgeTargetFiberMarking A W x).marked e) :
    (edgeTargetFiberPullbackMarking ell W x).marked
      ((edgeTargetFiberToSourcePullback ell x).app (op ⦋1⦌) e) := by
  change W.marked (((edgeTargetFiberToSourcePullback ell x ≫
    pullback.fst ell (edgeTargetFiberSource L (ell.app (op ⦋0⦌) x))).app (op ⦋1⦌)) e)
  simpa [edgeTargetFiberToSourcePullback, edgeTargetFiberMarking, pullbackEdgeMarkingAlong] using he

/-- Functorial map `leftRoofQCat A W ⟶ leftRoofQCat L (equivEdgeMarking L.obj)` induced by
`ell : A ⟶ L` inverting `W`. -/
noncomputable def leftRoofMapOfInverts {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom)) :
    (leftRoofQCat A W).obj ⟶ (leftRoofQCat L (equivEdgeMarking L.obj)).obj :=
  letI : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj L.obj) := quasicategory_ihom
  SSet.Subcomplex.lift
    ((leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom)
    (by
      intro U s ⟨t, ht⟩
      rw [← ht]
      intro j
      have hj := t.2 j
      have hnat : ((ihom PushoutCornerShape.{u}).obj L.obj).map
          (SimplexCategory.const ⦋0⦌ U.unop j).op
          (((ihom PushoutCornerShape.{u}).map ell.hom).app U t.1) =
          (((ihom PushoutCornerShape.{u}).map ell.hom).app (op ⦋0⦌)
            (((ihom PushoutCornerShape.{u}).obj A.obj).map
              (SimplexCategory.const ⦋0⦌ U.unop j).op t.1)) :=
        (NatTrans.naturality_apply ((ihom PushoutCornerShape.{u}).map ell.hom)
          (SimplexCategory.const ⦋0⦌ U.unop j).op t.1).symm
      change EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PushoutCornerShape.{u} L.obj
          (((ihom PushoutCornerShape.{u}).obj L.obj).map
            (SimplexCategory.const ⦋0⦌ U.unop j).op
            (((ihom PushoutCornerShape.{u}).map ell.hom).app U t.1))).app (op ⦋1⦌) _))
      rw [hnat, internalHomVertexMap_postcomp']
      exact edgeIsEquivalence_of_edge_eq' (hInv _ hj) rfl)

lemma leftRoofMapOfInverts_comp_evalRight {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom)) :
    leftRoofMapOfInverts ell W hInv ≫ leftRoofEvalRight L (equivEdgeMarking L.obj) =
      leftRoofEvalRight A W ≫ ell.hom := by
  unfold leftRoofEvalRight leftRoofToArrow
  change (leftRoofMapOfInverts ell W hInv ≫ (leftRoofQCatIncl L _).hom) ≫
      internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj =
    (leftRoofQCatIncl A W).hom ≫
      internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj ≫
      ell.hom
  have hlif : leftRoofMapOfInverts ell W hInv ≫ (leftRoofQCatIncl L _).hom =
      (leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom :=
    SSet.Subcomplex.lift_ι _ _
  rw [hlif, Category.assoc, ← Category.assoc ((ihom PushoutCornerShape.{u}).map ell.hom),
    ihom_map_comp_precomp, Category.assoc, internalHomEdgeEval₁, ihom_map_comp_eval]
  rfl

lemma leftRoofMapOfInverts_comp_evalLeft {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom)) :
    leftRoofMapOfInverts ell W hInv ≫ leftRoofEvalLeft L (equivEdgeMarking L.obj) =
      leftRoofEvalLeft A W ≫ ell.hom := by
  unfold leftRoofEvalLeft
  rw [← Category.assoc]
  have hlif : leftRoofMapOfInverts ell W hInv ≫ (leftRoofQCatIncl L _).hom =
      (leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom :=
    SSet.Subcomplex.lift_ι _ _
  rw [hlif, Category.assoc, ← Category.assoc ((ihom PushoutCornerShape.{u}).map ell.hom),
    ihom_map_comp_precomp, Category.assoc, internalHomEdgeEval₁, ihom_map_comp_eval]
  rfl

lemma arrowToLeftRoof_comp_leftRoofMapOfInverts {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom)) :
    (arrowToLeftRoof A W).hom ≫ leftRoofMapOfInverts ell W hInv =
      (ihom (Δ[1] : SSet.{u})).map ell.hom ≫
        (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom := by
  have : Mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
    change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
  apply (cancel_mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom).1
  rw [Category.assoc, Category.assoc]
  have h1 : leftRoofMapOfInverts ell W hInv ≫
      (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
      (leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom :=
    SSet.Subcomplex.lift_ι _ _
  have h2 : (arrowToLeftRoof A W).hom ≫ (leftRoofQCatIncl A W).hom =
      internalHomPrecomp pushoutCornerRightRetract.{u} A.obj := by
    simp [arrowToLeftRoof, leftRoofQCatIncl, fullSubQCatIncl]
  have h3 : (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom ≫
      (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
      internalHomPrecomp pushoutCornerRightRetract.{u} L.obj := by
    simp [arrowToLeftRoof, leftRoofQCatIncl, fullSubQCatIncl]
  rw [h1, ← Category.assoc, h2, h3, ihom_map_comp_precomp]

/-- Induced map on right-roof over-slices
`overSliceRightRoof A W x ⟶ overSliceRightRoof L Equiv (ell x)`. -/
noncomputable def overSliceRightRoofMap {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W x ⟶
      overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x) :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) (leftRoofEvalRight A W))
    (pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
      leftRoofMapOfInverts ell W hInv)
    (by
      change pullback.fst _ _ ≫ endpointVertex L.obj _ =
        pullback.snd _ _ ≫ leftRoofMapOfInverts ell W hInv ≫
          leftRoofEvalRight L (equivEdgeMarking L.obj)
      rw [leftRoofMapOfInverts_comp_evalRight, ← Category.assoc,
        ← pullback.condition, Category.assoc]
      congr 1
      exact (SSet.const_comp x ell.hom).symm)

/-- Pulled-back marking on `overSliceRightRoofPullback ell x` along
`fst : A ×_L overSliceRightRoof L Equiv (ell x) ⟶ A`. -/
abbrev overSliceRightRoofPullbackMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    EdgeMarking (overSliceRightRoofPullback ell x) :=
  pullbackEdgeMarkingAlong
    (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) W

/-- The canonical map from `overSliceRightRoof A W x` to `overSliceRightRoofPullback ell x`. -/
noncomputable def overSliceRightRoofToLeftPullback {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W x ⟶ overSliceRightRoofPullback ell x :=
  pullback.lift
    (overSliceRightRoofLeftEval A W x)
    (overSliceRightRoofMap ell W hInv x)
    (by
      unfold overSliceRightRoofLeftEval overSliceRightRoofMap
      rw [Category.assoc, ← Category.assoc (pullback.lift _ _ _)]
      erw [pullback.lift_snd]
      rw [Category.assoc, leftRoofMapOfInverts_comp_evalLeft])

lemma overSliceRightRoofToLeftPullback_preservesMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) (e : (overSliceRightRoof A W x) _⦋1⦌)
    (he : (overSliceRightRoofMarking A W x).marked e) :
    (overSliceRightRoofPullbackMarking ell W x).marked
      ((overSliceRightRoofToLeftPullback ell W hInv x).app (op ⦋1⦌) e) := by
  change W.marked (((overSliceRightRoofToLeftPullback ell W hInv x ≫
    pullback.fst ell.hom _).app (op ⦋1⦌)) e)
  rw [overSliceRightRoofToLeftPullback, pullback.lift_fst]
  have hleft : leftRoofEvalLeft A W =
      (leftRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left)) := by
    unfold leftRoofEvalLeft internalHomEdgeEval₁
    rw [internalHomPrecomp_comp_eval']
    rfl
  change W.marked (((pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
    leftRoofEvalLeft A W).app (op ⦋1⦌)) e)
  rw [hleft]
  exact he (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))

/-- Whenever `W` satisfies 2-of-3 on 2-simplices, `overSliceRightRoofToLeftPullback ell W hInv x`
strictly reflects markings. -/
theorem overSliceRightRoofToLeftPullback_reflectsMarking_of_twoOfThree
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (h23 : EdgeMarkingHasTwoOfThree W)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) (e : (overSliceRightRoof A W x) _⦋1⦌) :
    (overSliceRightRoofPullbackMarking ell W x).marked
        ((overSliceRightRoofToLeftPullback ell W hInv x).app (op ⦋1⦌) e) ↔
      (overSliceRightRoofMarking A W x).marked e := by
  rw [overSliceRightRoofMarking_eq_pullback_leftEval_of_twoOfThree A W h23 x]
  change W.marked (((overSliceRightRoofToLeftPullback ell W hInv x ≫
    pullback.fst ell.hom _).app (op ⦋1⦌)) e) ↔ _
  simp [overSliceRightRoofToLeftPullback, pullbackEdgeMarkingAlong]

/-- Commutativity of the dual Gap 1 comparison square:
`edgeTargetFiberToSourcePullback ≫ overSliceSourcePullbackToRightRoofPullback =
 edgeTargetFiberToOverSliceRightRoof ≫ overSliceRightRoofToLeftPullback`. -/
theorem overSlice_gap1_square_comm {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    edgeTargetFiberToSourcePullback ell.hom x ≫
        overSliceSourcePullbackToRightRoofPullback ell x =
      edgeTargetFiberToOverSliceRightRoof A W x ≫
        overSliceRightRoofToLeftPullback ell W hInv x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, overSliceSourcePullbackToRightRoofPullback,
      overSliceRightRoofToLeftPullback, pullback.lift_fst]
    rw [edgeTargetFiberToSourcePullback, pullback.lift_fst,
      edgeTargetFiberToOverSliceRightRoof_comp_leftEval]
  · simp only [Category.assoc, overSliceSourcePullbackToRightRoofPullback,
      overSliceRightRoofToLeftPullback, pullback.lift_snd]
    apply pullback.hom_ext
    · unfold edgeTargetFiberToSourcePullback edgeTargetFiberMap
        edgeTargetFiberToOverSliceRightRoof overSliceRightRoofMap
      rw [← Category.assoc, pullback.lift_snd, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst]
      rw [Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst]
    · have h1 :
          edgeTargetFiberToSourcePullback ell.hom x ≫
            pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) =
          edgeTargetFiberMap ell.hom x :=
        by unfold edgeTargetFiberToSourcePullback; exact pullback.lift_snd _ _ _
      have h2 :
          edgeTargetFiberMap ell.hom x ≫
            pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x))
              (internalHomEdgeEval₁ L.obj) =
          pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) ≫
            (ihom Δ[1]).map ell.hom :=
        by unfold edgeTargetFiberMap; exact pullback.lift_snd _ _ _
      have h3 :
          overSliceRightRoofMap ell W hInv x ≫
            pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x))
              (leftRoofEvalRight L (equivEdgeMarking L.obj)) =
          pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
            leftRoofMapOfInverts ell W hInv :=
        by unfold overSliceRightRoofMap; exact pullback.lift_snd _ _ _
      have h4 :
          edgeTargetFiberToOverSliceRightRoof A W x ≫
            pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) =
          pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) ≫
            (arrowToLeftRoof A W).hom :=
        by unfold edgeTargetFiberToOverSliceRightRoof; exact pullback.lift_snd _ _ _
      have h5 :
          edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x) ≫
            pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x))
              (leftRoofEvalRight L (equivEdgeMarking L.obj)) =
          pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x))
            (internalHomEdgeEval₁ L.obj) ≫
            (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom :=
        by unfold edgeTargetFiberToOverSliceRightRoof; exact pullback.lift_snd _ _ _
      rw [← Category.assoc, h1, Category.assoc]
      erw [h5]
      rw [← Category.assoc, h2, Category.assoc]
      rw [Category.assoc (edgeTargetFiberToOverSliceRightRoof A W x)]
      erw [h3]
      rw [← Category.assoc (edgeTargetFiberToOverSliceRightRoof A W x), h4, Category.assoc]
      exact congrArg (pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) ≫ ·)
        (arrowToLeftRoof_comp_leftRoofMapOfInverts ell W hInv).symm

/-- Dual `W`-localization equivalence for `overSliceSourcePullbackToRightRoofPullback`. -/
theorem overSliceSourcePullbackToRightRoofPullback_isWLocalizationEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (hCons :
      letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_pullback_right_qcatIsofibration
          (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
          (qcatIsofibration_qcatArrowCod L)
      ∀ e : (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) _⦋1⦌,
        EdgeIsEquivalence ((SSet.Edge.mk' e).map
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) →
        EdgeIsEquivalence (SSet.Edge.mk' e))
    (hSndLoc :
      letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_pullback_right_qcatIsofibration
          (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
          (qcatIsofibration_qcatArrowCod L)
      letI : SSet.Quasicategory (pullback ell.hom
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
        quasicategory_of_pullback_right_qcatIsofibration
          ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
          (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
      MappingQuasicategoryLocalizationProperty
        (edgeTargetFiberPullbackMarking ell.hom W x)
        (ObjectProperty.homMk
          (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :
          (⟨pullback ell.hom
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (edgeTargetFiberPullbackMarking ell.hom W x)
      (overSliceRightRoofPullbackMarking ell W x)
      (overSliceSourcePullbackToRightRoofPullback ell x)
      (fun e he ↦ by
        change W.marked ((overSliceSourcePullbackToRightRoofPullback ell x ≫
          pullback.fst ell.hom _).app (op ⦋1⦌) e)
        simpa [edgeTargetFiberPullbackMarking, pullbackEdgeMarkingAlong,
          overSliceSourcePullbackToRightRoofPullback] using he) := by
  let : SSet.Quasicategory A.obj := A.property
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
      (qcatIsofibration_qcatArrowCod L)
  let : SSet.Quasicategory (pullback ell.hom
      (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_pullback_right_qcatIsofibration
      ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
      (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  let : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
    quasicategory_of_pullback_right_qcatIsofibration
      ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  let W_sat : EdgeMarking A.obj := saturatedEdgeMarking ell
  let pX := pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
  let pY := pullback.fst ell.hom
    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  let sndX : (⟨pullback ell.hom
      (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
  refine isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_submarking
    (X := ⟨pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
      inferInstance⟩)
    (Y := ⟨overSliceRightRoofPullback ell x, inferInstance⟩)
    (ObjectProperty.homMk (overSliceSourcePullbackToRightRoofPullback ell x))
    (overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence ell x)
    pX pY
    (pullback.lift_fst _ _ _)
    W W_sat
    (fun e he ↦ edgeIsEquivalence_of_edge_eq' (hInv e he) rfl)
    (saturatedEdgeMarking_contains_equiv ell)
    (saturatedEdgeMarking_twoOfThree ell)
    (fun Q v hv e heSat ↦ by
      have hSndEq : EdgeIsEquivalence ((SSet.Edge.mk' e).map sndX.hom) := by
        refine edgeIsEquivalence_of_edge_eq' (hCons (sndX.hom.app (op ⦋1⦌) e) ?_) rfl
        have hcomp : ((SSet.Edge.mk' (sndX.hom.app (op ⦋1⦌) e)).map
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))).edge =
            ((pX ≫ ell.hom).app (op ⦋1⦌) e) := by
          have hcond : sndX.hom ≫ edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x) =
              pX ≫ ell.hom := pullback.condition.symm
          change (sndX.hom ≫ edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)).app
            (op ⦋1⦌) e = _
          rw [hcond]
        exact edgeIsEquivalence_of_edge_eq' heSat hcomp
      exact mappingLocalization_inverts_reflected_equivalences hSndLoc Q v hv e hSndEq)

/-- **Exact dual equivalence reducing Gap 1 of over-slice localization to the right-roof
comparison**: `edgeTargetFiberToSourcePullback ell.hom x` is an `IsWLocalizationEquivalence`
if and only if `overSliceRightRoofToLeftPullback ell W hInv x` is an
`IsWLocalizationEquivalence`. -/
theorem overSlice_gap1_iff_rightRoofToLeftPullback
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (hCons :
      letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_pullback_right_qcatIsofibration
          (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
          (qcatIsofibration_qcatArrowCod L)
      ∀ e : (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) _⦋1⦌,
        EdgeIsEquivalence ((SSet.Edge.mk' e).map
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) →
        EdgeIsEquivalence (SSet.Edge.mk' e))
    (hSndLoc :
      letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_pullback_right_qcatIsofibration
          (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
          (qcatIsofibration_qcatArrowCod L)
      letI : SSet.Quasicategory (pullback ell.hom
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
        quasicategory_of_pullback_right_qcatIsofibration
          ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
          (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
      MappingQuasicategoryLocalizationProperty
        (edgeTargetFiberPullbackMarking ell.hom W x)
        (ObjectProperty.homMk
          (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :
          (⟨pullback ell.hom
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (edgeTargetFiberMarking A.obj W x)
      (edgeTargetFiberPullbackMarking ell.hom W x)
      (edgeTargetFiberToSourcePullback ell.hom x)
      (edgeTargetFiberToSourcePullback_preservesMarking ell.hom W x) ↔
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking A W x)
      (overSliceRightRoofPullbackMarking ell W x)
      (overSliceRightRoofToLeftPullback ell W hInv x)
      (overSliceRightRoofToLeftPullback_preservesMarking ell W hInv x) := by
  have hL := (edgeTargetFiberToOverSliceRightRoof_isWLocalizationEquivalence A W x).1
  have hR := overSliceSourcePullbackToRightRoofPullback_isWLocalizationEquivalence
    ell W hInv x hCons hSndLoc
  have hSq := overSlice_gap1_square_comm ell W hInv x
  have hCompMark : ∀ e : (edgeTargetFiber A.obj x) _⦋1⦌,
      (edgeTargetFiberMarking A.obj W x).marked e →
      (overSliceRightRoofPullbackMarking ell W x).marked
        ((edgeTargetFiberToSourcePullback ell.hom x ≫
          overSliceSourcePullbackToRightRoofPullback ell x).app (op ⦋1⦌) e) := fun e he ↦ by
    change W.marked (((edgeTargetFiberToSourcePullback ell.hom x ≫
      overSliceSourcePullbackToRightRoofPullback ell x) ≫
      pullback.fst ell.hom _).app (op ⦋1⦌) e)
    simpa [edgeTargetFiberMarking, pullbackEdgeMarkingAlong,
      overSliceSourcePullbackToRightRoofPullback, edgeTargetFiberToSourcePullback] using he
  constructor
  · intro hTop Q
    have hComp : IsWLocalizationEquivalence
        (edgeTargetFiberMarking A.obj W x)
        (overSliceRightRoofPullbackMarking ell W x)
        (edgeTargetFiberToSourcePullback ell.hom x ≫
          overSliceSourcePullbackToRightRoofPullback ell x)
        hCompMark :=
      isWLocalizationEquivalence_comp _ _ hTop hR
    have hBot : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (edgeTargetFiberToOverSliceRightRoof A W x ≫
            overSliceRightRoofToLeftPullback ell W hInv x)
          (fun e he ↦ overSliceRightRoofToLeftPullback_preservesMarking ell W hInv x _
            (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W x e he)) Q) := by
      have := hComp Q
      simpa [hSq] using this
    have hFac : relativeInternalHomPrecompQCatOfMarking
        (overSliceRightRoofToLeftPullback ell W hInv x)
        (overSliceRightRoofToLeftPullback_preservesMarking ell W hInv x) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (edgeTargetFiberToOverSliceRightRoof A W x)
          (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (edgeTargetFiberToOverSliceRightRoof A W x ≫
          overSliceRightRoofToLeftPullback ell W hInv x)
        (fun e he ↦ overSliceRightRoofToLeftPullback_preservesMarking ell W hInv x _
          (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W x e he)) Q := by
      apply CategoryTheory.InducedCategory.hom_ext
      apply (cancel_mono (relativeInternalHom (edgeTargetFiberMarking A.obj W x) Q.obj).ι).1
      simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
        internalHomPrecomp_comp, Category.assoc]
    exact IsBicategoricalEquivalence.of_comp_right (hL Q) (hFac ▸ hBot)
  · intro hBot Q
    have hComp : IsWLocalizationEquivalence
        (edgeTargetFiberMarking A.obj W x)
        (overSliceRightRoofPullbackMarking ell W x)
        (edgeTargetFiberToOverSliceRightRoof A W x ≫
          overSliceRightRoofToLeftPullback ell W hInv x)
        (fun e he ↦ overSliceRightRoofToLeftPullback_preservesMarking ell W hInv x _
          (edgeTargetFiberToOverSliceRightRoof_preservesMarking A W x e he)) :=
      isWLocalizationEquivalence_comp _ _ hL hBot
    have hTopComp : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (edgeTargetFiberToSourcePullback ell.hom x ≫
            overSliceSourcePullbackToRightRoofPullback ell x)
          hCompMark Q) := by
      have := hComp Q
      simpa [← hSq] using this
    have hFac : relativeInternalHomPrecompQCatOfMarking
        (overSliceSourcePullbackToRightRoofPullback ell x)
        (fun e he ↦ by
          change W.marked ((overSliceSourcePullbackToRightRoofPullback ell x ≫
            pullback.fst ell.hom _).app (op ⦋1⦌) e)
          simpa [edgeTargetFiberPullbackMarking, pullbackEdgeMarkingAlong,
            overSliceSourcePullbackToRightRoofPullback] using he) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (edgeTargetFiberToSourcePullback ell.hom x)
          (edgeTargetFiberToSourcePullback_preservesMarking ell.hom W x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (edgeTargetFiberToSourcePullback ell.hom x ≫
          overSliceSourcePullbackToRightRoofPullback ell x)
        hCompMark Q := by
      apply CategoryTheory.InducedCategory.hom_ext
      apply (cancel_mono (relativeInternalHom (edgeTargetFiberMarking A.obj W x) Q.obj).ι).1
      simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
        internalHomPrecomp_comp, Category.assoc]
    exact IsBicategoricalEquivalence.of_comp_left (hR Q) (hFac ▸ hTopComp)

end OverSliceRightRoofGap1Reduction

/-! ## Section 4: Saturated Left-Roof Factorization, Calculus-of-Fractions Surjectivity, and Direct-DG Reduction -/

section DirectDGLeftRoofFactorizationAndReduction

local instance ulrfPullbackCornerIndexCategory'' : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

/-- Monotonicity inclusion `rightRoofQCat A W₁ ⟶ rightRoofQCat A W₂` whenever `W₁ ≤ W₂`. -/
noncomputable def rightRoofInclOfLe (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) :
    (rightRoofQCat A W₁).obj ⟶ (rightRoofQCat A W₂).obj :=
  SSet.Subcomplex.lift (rightRoofQCatIncl A W₁).hom (by
    intro U s ⟨t, ht⟩
    rw [← ht]
    intro j
    exact hLe _ (t.2 j))

lemma rightRoofInclOfLe_comp_evalLeft (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) :
    rightRoofInclOfLe A W₁ W₂ hLe ≫ rightRoofEvalLeft A W₂ = rightRoofEvalLeft A W₁ := by
  unfold rightRoofEvalLeft rightRoofToArrow
  change (rightRoofInclOfLe A W₁ W₂ hLe ≫ (rightRoofQCatIncl A W₂).hom) ≫
      internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj =
    (rightRoofQCatIncl A W₁).hom ≫
      internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj
  have hfac : rightRoofInclOfLe A W₁ W₂ hLe ≫ (rightRoofQCatIncl A W₂).hom =
      (rightRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
  rw [hfac]

lemma rightRoofInclOfLe_comp_evalRight (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) :
    rightRoofInclOfLe A W₁ W₂ hLe ≫ rightRoofEvalRight A W₂ = rightRoofEvalRight A W₁ := by
  unfold rightRoofEvalRight
  rw [← Category.assoc]
  have hfac : rightRoofInclOfLe A W₁ W₂ hLe ≫ (rightRoofQCatIncl A W₂).hom =
      (rightRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
  rw [hfac]

/-- Monotonicity inclusion `underSliceLeftRoof A W₁ x ⟶ underSliceLeftRoof A W₂ x`
whenever `W₁ ≤ W₂`. -/
noncomputable def underSliceLeftRoofInclOfLe (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A W₁ x ⟶ underSliceLeftRoof A W₂ x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) (rightRoofEvalLeft A W₁))
    (pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W₁) ≫
      rightRoofInclOfLe A W₁ W₂ hLe)
    (by
      change pullback.fst _ _ ≫ endpointVertex A.obj x =
        pullback.snd _ _ ≫ rightRoofInclOfLe A W₁ W₂ hLe ≫ rightRoofEvalLeft A W₂
      rw [rightRoofInclOfLe_comp_evalLeft]
      exact pullback.condition)

lemma underSliceLeftRoofInclOfLe_comp_rightEval (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofInclOfLe A W₁ W₂ hLe x ≫ underSliceLeftRoofRightEval A W₂ x =
      underSliceLeftRoofRightEval A W₁ x := by
  unfold underSliceLeftRoofRightEval underSliceLeftRoofInclOfLe
  rw [← Category.assoc]
  erw [pullback.lift_snd]
  rw [Category.assoc, rightRoofInclOfLe_comp_evalRight]

lemma underSliceLeftRoofInclOfLe_preservesMarking (A : SSet.QCat.{u}) (W₁ W₂ : EdgeMarking A.obj)
    (hLe : ∀ e : A.obj _⦋1⦌, W₁.marked e → W₂.marked e) (x : A.obj _⦋0⦌)
    (e : (underSliceLeftRoof A W₁ x) _⦋1⦌)
    (he : (underSliceLeftRoofMarking A W₁ x).marked e) :
    (underSliceLeftRoofMarking A W₂ x).marked
      ((underSliceLeftRoofInclOfLe A W₁ W₂ hLe x).app (op ⦋1⦌) e) := fun v ↦ by
  have hfac : underSliceLeftRoofInclOfLe A W₁ W₂ hLe x ≫
      pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W₂) ≫
      (rightRoofQCatIncl A W₂).hom =
      pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W₁) ≫
      (rightRoofQCatIncl A W₁).hom := by
    unfold underSliceLeftRoofInclOfLe
    rw [← Category.assoc]
    erw [pullback.lift_snd]
    rw [Category.assoc]
    have hlif : rightRoofInclOfLe A W₁ W₂ hLe ≫ (rightRoofQCatIncl A W₂).hom =
        (rightRoofQCatIncl A W₁).hom := SSet.Subcomplex.lift_ι _ _
    rw [hlif]
  change W₂.marked (((underSliceLeftRoofInclOfLe A W₁ W₂ hLe x ≫
    (pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W₂) ≫
      (rightRoofQCatIncl A W₂).hom)) ≫
    internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj v).app (op ⦋1⦌) e)
  rw [hfac, Category.assoc]
  exact hLe _ (he v)

/-- **Exact factorization through the saturated left-roof slice**:
`underSliceLeftRoofToRightPullback ell W hInv x` factors as the inclusion
`underSliceLeftRoof A W x ⟶ underSliceLeftRoof A (saturatedEdgeMarking ell) x` followed by
`underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell) _ x`. -/
theorem underSliceLeftRoofToRightPullback_factor_saturated
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoofToRightPullback ell W hInv x =
      underSliceLeftRoofInclOfLe A W (saturatedEdgeMarking ell)
        (fun e he ↦ edgeIsEquivalence_of_edge_eq' (hInv e he) rfl) x ≫
      underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
        (fun _ h ↦ edgeIsEquivalence_of_edge_eq' h rfl) x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, underSliceLeftRoofToRightPullback, pullback.lift_fst]
    exact (underSliceLeftRoofInclOfLe_comp_rightEval A W (saturatedEdgeMarking ell) _ x).symm
  · simp only [Category.assoc, underSliceLeftRoofToRightPullback, pullback.lift_snd]
    apply pullback.hom_ext
    · unfold underSliceLeftRoofMap underSliceLeftRoofInclOfLe
      rw [pullback.lift_fst, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst]
    · unfold underSliceLeftRoofMap underSliceLeftRoofInclOfLe
      rw [pullback.lift_snd, Category.assoc]
      erw [pullback.lift_snd]
      rw [← Category.assoc]
      erw [pullback.lift_snd]
      rw [Category.assoc]
      congr 1

/-- General submarking-saturation criterion: if `W₁ ≤ W₂` on `X` and every functor `X ⟶ Q`
inverting `W₁` already inverts `W₂`, then `𝟙 X : (X, W₁) ⟶ (X, W₂)` is an
`IsWLocalizationEquivalence`. -/
theorem isWLocalizationEquivalence_id_of_submarking_inverts
    {X : SSet.{u}} (W₁ W₂ : EdgeMarking X)
    (hLe : ∀ e : X _⦋1⦌, W₁.marked e → W₂.marked e)
    (hInverts : ∀ (Q : SSet.QCat.{u}) (v : ((ihom X).obj Q.obj) _⦋0⦌),
      (∀ e : X _⦋1⦌, W₁.marked e →
        EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap X Q.obj v))) →
      ∀ e : X _⦋1⦌, W₂.marked e →
        EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap X Q.obj v))) :
    IsWLocalizationEquivalence W₁ W₂ (𝟙 X) (fun e he ↦ hLe e he) := by
  intro Q
  let : SSet.Quasicategory Q.obj := Q.property
  let : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
  let f := relativeInternalHomPrecompQCatOfMarking (𝟙 X) (fun e he ↦ hLe e he) Q
  let gHom : (relativeInternalHom W₁ Q.obj : SSet.{u}) ⟶
      (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (relativeInternalHom W₁ Q.obj).ι (by
      intro U s ⟨t, ht⟩
      rw [← ht]
      intro j
      exact hInverts Q _ (t.2 j))
  let g : relativeInternalHomQCat W₁ Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property W₁) ⟶
      relativeInternalHomQCat W₂ Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property W₂) :=
    ObjectProperty.homMk gHom
  have hfg : f ≫ g = 𝟙 _ := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom W₂ Q.obj).ι).1
    have hf : f.hom ≫ (relativeInternalHom W₁ Q.obj).ι =
        (relativeInternalHom W₂ Q.obj).ι ≫ internalHomPrecomp (𝟙 X) Q.obj := by
      simp [f, relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking]
    have hg : g.hom ≫ (relativeInternalHom W₂ Q.obj).ι = (relativeInternalHom W₁ Q.obj).ι :=
      by simp [g, gHom]
    change (f.hom ≫ g.hom) ≫ (relativeInternalHom W₂ Q.obj).ι =
      𝟙 _ ≫ (relativeInternalHom W₂ Q.obj).ι
    rw [Category.assoc, hg, hf, internalHomPrecomp_id', Category.comp_id, Category.id_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    have hf : f.hom ≫ (relativeInternalHom W₁ Q.obj).ι =
        (relativeInternalHom W₂ Q.obj).ι ≫ internalHomPrecomp (𝟙 X) Q.obj := by
      simp [f, relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking]
    have hg : g.hom ≫ (relativeInternalHom W₂ Q.obj).ι = (relativeInternalHom W₁ Q.obj).ι :=
      by simp [g, gHom]
    change (g.hom ≫ f.hom) ≫ (relativeInternalHom W₁ Q.obj).ι =
      𝟙 _ ≫ (relativeInternalHom W₁ Q.obj).ι
    rw [Category.assoc, hf, ← Category.assoc, hg, internalHomPrecomp_id', Category.comp_id,
      Category.id_comp]
  exact isBicategoricalEquivalence_of_qcatIso ⟨f, g, hfg, hgf⟩

/-- **Unconditional submarking saturation on `underSliceLeftRoofPullback ell x`**:
whenever `snd : A ×_L L_{ell x/} ⟶ L_{ell x/}` is a mapping localization at `W`,
`𝟙 (underSliceLeftRoofPullback ell x)` is an `IsWLocalizationEquivalence` from
`underSliceLeftRoofPullbackMarking ell W x` to
`underSliceLeftRoofPullbackMarking ell (saturatedEdgeMarking ell) x`. -/
theorem underSliceLeftRoofPullback_submarking_isWLocalizationEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (hSndLoc :
      letI : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_pullback_right_qcatIsofibration
          (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₀ L.obj)
          (qcatIsofibration_qcatArrowDom L)
      letI : SSet.Quasicategory (pullback ell.hom
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
        quasicategory_of_pullback_right_qcatIsofibration
          ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
          (qcatIsofibration_of_leftFibration _)
      MappingQuasicategoryLocalizationProperty
        (underSlicePullbackMarking ell.hom W x)
        (ObjectProperty.homMk
          (pullback.snd ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :
          (⟨pullback ell.hom
            (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofPullbackMarking ell W x)
      (underSliceLeftRoofPullbackMarking ell (saturatedEdgeMarking ell) x)
      (𝟙 (underSliceLeftRoofPullback ell x))
      (fun e he ↦ by
        change EdgeIsEquivalence (SSet.Edge.mk'
          (ell.hom.app (op ⦋1⦌) ((pullback.fst ell.hom _).app (op ⦋1⦌) e)))
        exact edgeIsEquivalence_of_edge_eq' (hInv _ he) rfl) := by
  let : SSet.Quasicategory A.obj := A.property
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₀ L.obj)
      (qcatIsofibration_qcatArrowDom L)
  let : SSet.Quasicategory (pullback ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_pullback_right_qcatIsofibration
      ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
      (qcatIsofibration_of_leftFibration _)
  let : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
    quasicategory_of_pullback_right_qcatIsofibration
      ell.hom (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  let W_sat := saturatedEdgeMarking ell
  let f := underSliceTargetPullbackToLeftRoofPullback ell x
  have hLeft := underSliceTargetPullbackToLeftRoofPullback_isWLocalizationEquivalence
    ell W hInv x hSndLoc
  have hTopMark : ∀ e : (pullback ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) _⦋1⦌,
      (underSlicePullbackMarking ell.hom W x).marked e →
      (underSlicePullbackMarking ell.hom W_sat x).marked e := fun e he ↦
    edgeIsEquivalence_of_edge_eq' (hInv _ he) rfl
  have hTop : IsWLocalizationEquivalence
      (underSlicePullbackMarking ell.hom W x)
      (underSlicePullbackMarking ell.hom W_sat x)
      (𝟙 (pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))))
      hTopMark := by
    refine isWLocalizationEquivalence_id_of_submarking_inverts _ _
      hTopMark (fun Q v hv e heSat ↦ ?_)
    let sndX : (⟨pullback ell.hom
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩ :=
      ObjectProperty.homMk
        (pullback.snd ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
    have hSndEq : EdgeIsEquivalence ((SSet.Edge.mk' e).map sndX.hom) := by
      refine LeftFibration.edgeIsEquivalence_of_map
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
        ((SSet.Edge.mk' e).map sndX.hom) ?_
      have hcomp : (((SSet.Edge.mk' e).map sndX.hom).map
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))).edge =
          ((pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
            ell.hom).app (op ⦋1⦌) e) := by
        have hcond : sndX.hom ≫ edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x) =
            pullback.fst ell.hom _ ≫ ell.hom := pullback.condition.symm
        change (sndX.hom ≫ edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)).app
          (op ⦋1⦌) e = _
        rw [hcond]
      exact edgeIsEquivalence_of_edge_eq' heSat hcomp
    exact mappingLocalization_inverts_reflected_equivalences hSndLoc Q v hv e hSndEq
  have hRight : IsWLocalizationEquivalence
      (underSlicePullbackMarking ell.hom W_sat x)
      (underSliceLeftRoofPullbackMarking ell W_sat x)
      f
      (fun e he ↦ by
        change W_sat.marked ((f ≫ pullback.fst ell.hom _).app (op ⦋1⦌) e)
        simpa [f, underSlicePullbackMarking, pullbackEdgeMarkingAlong,
          underSliceTargetPullbackToLeftRoofPullback] using he) := by
    refine isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_submarking
      (X := ⟨pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
        inferInstance⟩)
      (Y := ⟨underSliceLeftRoofPullback ell x, inferInstance⟩)
      (ObjectProperty.homMk f)
      (underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x)
      (pullback.fst ell.hom _) (pullback.fst ell.hom _)
      (pullback.lift_fst _ _ _)
      W_sat W_sat
      (fun _ h ↦ h)
      (saturatedEdgeMarking_contains_equiv ell)
      (saturatedEdgeMarking_twoOfThree ell)
      (fun _ _ hv _ heSat ↦ hv _ heSat)
  intro Q
  have hCompTopRight := isWLocalizationEquivalence_comp _ _ hTop hRight Q
  have hBotMark : ∀ e : (underSliceLeftRoofPullback ell x) _⦋1⦌,
      (underSliceLeftRoofPullbackMarking ell W x).marked e →
      (underSliceLeftRoofPullbackMarking ell W_sat x).marked
        ((𝟙 (underSliceLeftRoofPullback ell x) :
          underSliceLeftRoofPullback ell x ⟶ underSliceLeftRoofPullback ell x).app (op ⦋1⦌) e) :=
    fun e he ↦
    edgeIsEquivalence_of_edge_eq' (hInv _ he) rfl
  have hLeftMark : ∀ e : (pullback ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) _⦋1⦌,
      (underSlicePullbackMarking ell.hom W x).marked e →
      (underSliceLeftRoofPullbackMarking ell W x).marked (f.app (op ⦋1⦌) e) := fun e he ↦ by
    change W.marked ((f ≫ pullback.fst ell.hom _).app (op ⦋1⦌) e)
    simpa [f, underSlicePullbackMarking, pullbackEdgeMarkingAlong,
      underSliceTargetPullbackToLeftRoofPullback] using he
  have hCompMark : ∀ e : (pullback ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) _⦋1⦌,
      (underSlicePullbackMarking ell.hom W x).marked e →
      (underSliceLeftRoofPullbackMarking ell W_sat x).marked
        ((𝟙 _ ≫ f).app (op ⦋1⦌) e) := fun e he ↦
    hBotMark _ (hLeftMark e he)
  have hFac1 : relativeInternalHomPrecompQCatOfMarking
      (𝟙 (underSliceLeftRoofPullback ell x)) hBotMark Q ≫
      relativeInternalHomPrecompQCatOfMarking f hLeftMark Q =
      relativeInternalHomPrecompQCatOfMarking
        (𝟙 _ ≫ f) hCompMark Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom (underSlicePullbackMarking ell.hom W x) Q.obj).ι).1
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
      internalHomPrecomp_id', Category.assoc]
  exact IsBicategoricalEquivalence.of_comp_right (hLeft Q) (hFac1 ▸ hCompTopRight)

/-- **Direct-DG calculus-of-fractions essential surjectivity on `underSliceLeftRoofPullback`**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat` and every vertex `z` of
`underSliceLeftRoofPullback directDGCoherentNerveToLocalizedQCatMap x`, there exists a vertex
`u` of `underSliceLeftRoof A W_sat x` and a `W_sat`-marked edge `τ` in
`underSliceLeftRoofPullback` from `z` to `(underSliceLeftRoofToRightPullback ell W_sat _ x) u`. -/
theorem directDG_underSliceLeftRoofPullback_exists_markedEdge_to_image
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (z : (underSliceLeftRoofPullback directDGCoherentNerveToLocalizedQCatMap x) _⦋0⦌) :
    let A := directDGHomotopyCoherentNerveQCat
    let ell := directDGCoherentNerveToLocalizedQCatMap
    let W_sat := saturatedEdgeMarking ell
    ∃ (u : (underSliceLeftRoof A W_sat x) _⦋0⦌)
      (τ : (underSliceLeftRoofPullback ell x) _⦋1⦌),
      (underSliceLeftRoofPullback ell x).δ (1 : Fin 2) τ = z ∧
      (underSliceLeftRoofPullback ell x).δ (0 : Fin 2) τ =
        (underSliceLeftRoofToRightPullback ell W_sat
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq' h rfl) x).app (op ⦋0⦌) u ∧
      (underSliceLeftRoofPullbackMarking ell W_sat x).marked τ := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W := directDGQCatEdgeMarking
  let W_sat := saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
  have : SSet.Quasicategory (pullback ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_pullback_right_qcatIsofibration
      ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
      (qcatIsofibration_of_leftFibration _)
  have : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
    quasicategory_of_pullback_right_qcatIsofibration
      ell.hom (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  let f : pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ⟶
      underSliceLeftRoofPullback ell x :=
    underSliceTargetPullbackToLeftRoofPullback ell x
  have hfEq := underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x
  have : (SSet.hoFunctor.map f).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hfEq
  let zObj : SSet.hoFunctor.obj (underSliceLeftRoofPullback ell x) :=
    SSet.Truncated.HomotopyCategory.mk z
  let z₀Obj := (SSet.hoFunctor.map f).toFunctor.objPreimage zObj
  let z₀ : (pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) _⦋0⦌ :=
    z₀Obj.as.as
  have hIso : (SSet.hoFunctor.map f).toFunctor.obj z₀Obj ≅ zObj :=
    (SSet.hoFunctor.map f).toFunctor.objObjPreimageIso zObj
  have hFz₀ : (SSet.hoFunctor.map f).toFunctor.obj z₀Obj =
      SSet.Truncated.HomotopyCategory.mk (f.app (op ⦋0⦌) z₀) := rfl
  let isoHom :
      zObj ⟶ (SSet.Truncated.HomotopyCategory.mk (f.app (op ⦋0⦌) z₀) :
        SSet.hoFunctor.obj (underSliceLeftRoofPullback ell x)) :=
    (hIso.symm ≪≫ eqToIso hFz₀).hom
  have : IsIso isoHom := inferInstance
  obtain ⟨αTrunc, hαTrunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory isoHom
  let α := SSet.Edge.ofTruncated αTrunc
  have hαEq : EdgeIsEquivalence α := by
    change IsIso (SSet.Truncated.HomotopyCategory.homMk αTrunc)
    rw [hαTrunc]
    exact inferInstance
  obtain ⟨u₀, _, _, _, σ, _, hσ1, hσ0, _, hσSndEq⟩ :=
    directDG_underSliceTargetPullback_exists_roofEdge_to_image x z₀
  let fσ : SSet.Edge (f.app (op ⦋0⦌) z₀)
      (f.app (op ⦋0⦌) ((edgeSourceFiberToTargetPullback ell.hom x).app (op ⦋0⦌) u₀)) :=
    ⟨f.app (op ⦋1⦌) σ,
      (by
        change (underSliceLeftRoofPullback ell x).map (SimplexCategory.δ (1 : Fin 2)).op
          (f.app (op ⦋1⦌) σ) = _
        rw [← NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op σ]
        exact congrArg (f.app (op ⦋0⦌)) hσ1),
      (by
        change (underSliceLeftRoofPullback ell x).map (SimplexCategory.δ (0 : Fin 2)).op
          (f.app (op ⦋1⦌) σ) = _
        rw [← NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op σ]
        exact congrArg (f.app (op ⦋0⦌)) hσ0)⟩
  obtain ⟨τTrunc, hτTrunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass α ≫ edgeHomotopyClass fσ)
  let cs : SSet.Edge.CompStruct α fσ (SSet.Edge.ofTruncated τTrunc) :=
    compStructOfHomotopyCompEq α fσ (SSet.Edge.ofTruncated τTrunc) hτTrunc.symm
  let ρ : (underSliceLeftRoofPullback ell x) _⦋2⦌ := cs.simplex
  have hρ2 : (underSliceLeftRoofPullback ell x).δ (2 : Fin 3) ρ = α.edge := cs.d₂
  have hρ0 : (underSliceLeftRoofPullback ell x).δ (0 : Fin 3) ρ = fσ.edge := cs.d₀
  let τEdge : SSet.Edge z
      (f.app (op ⦋0⦌) ((edgeSourceFiberToTargetPullback ell.hom x).app (op ⦋0⦌) u₀)) :=
    SSet.Edge.ofTruncated τTrunc
  let τ : (underSliceLeftRoofPullback ell x) _⦋1⦌ := τEdge.edge
  have hρ1 : (underSliceLeftRoofPullback ell x).δ (1 : Fin 3) ρ = τ := cs.d₁
  let u : (underSliceLeftRoof A W_sat x) _⦋0⦌ :=
    (edgeSourceFiberToUnderSliceLeftRoof A W_sat x).app (op ⦋0⦌) u₀
  refine ⟨u, τ, ?_, ?_, ?_⟩
  · exact τEdge.src_eq
  · rw [τEdge.tgt_eq]
    have hSq := underSlice_gap1_square_comm ell W_sat
      (fun _ h ↦ edgeIsEquivalence_of_edge_eq' h rfl) x
    change ((edgeSourceFiberToTargetPullback ell.hom x ≫ f).app (op ⦋0⦌)) u₀ = _
    rw [hSq]
    rfl
  · let pFst := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have hρ2M : W_sat.marked (A.obj.δ 2 (pFst.app (op ⦋2⦌) ρ)) := by
      change W_sat.marked (A.obj.map (SimplexCategory.δ (2 : Fin 3)).op (pFst.app (op ⦋2⦌) ρ))
      rw [← NatTrans.naturality_apply pFst (SimplexCategory.δ (2 : Fin 3)).op ρ]
      change W_sat.marked (pFst.app (op ⦋1⦌)
        ((underSliceLeftRoofPullback ell x).δ (2 : Fin 3) ρ))
      rw [hρ2]
      exact saturatedEdgeMarking_contains_equiv ell _
        (edgeIsEquivalence_of_edge_eq' (hαEq.map pFst) rfl)
    have hρ0M : W_sat.marked (A.obj.δ 0 (pFst.app (op ⦋2⦌) ρ)) := by
      change W_sat.marked (A.obj.map (SimplexCategory.δ (0 : Fin 3)).op (pFst.app (op ⦋2⦌) ρ))
      rw [← NatTrans.naturality_apply pFst (SimplexCategory.δ (0 : Fin 3)).op ρ]
      change W_sat.marked (pFst.app (op ⦋1⦌)
        ((underSliceLeftRoofPullback ell x).δ (0 : Fin 3) ρ))
      rw [hρ0]
      have hEqL : ell.hom.app (op ⦋1⦌) (pFst.app (op ⦋1⦌) fσ.edge) =
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)).app (op ⦋1⦌)
            ((pullback.snd ell.hom
              (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))).app (op ⦋1⦌) σ) := by
        change ((f ≫ pFst ≫ ell.hom).app (op ⦋1⦌)) σ =
          ((pullback.snd ell.hom _ ≫ edgeSourceFiberTarget L.obj _).app (op ⦋1⦌)) σ
        rw [← Category.assoc f,
          show f ≫ pFst = pullback.fst ell.hom _ from pullback.lift_fst _ _ _,
          pullback.condition]
      exact edgeIsEquivalence_of_edge_eq'
        (hσSndEq.map (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) hEqL
    have hρ1M : W_sat.marked (A.obj.δ 1 (pFst.app (op ⦋2⦌) ρ)) :=
      (saturatedEdgeMarking_twoOfThree ell (pFst.app (op ⦋2⦌) ρ)).1 hρ2M hρ0M
    change W_sat.marked (pFst.app (op ⦋1⦌) τ)
    rw [← hρ1]
    change W_sat.marked (pFst.app (op ⦋1⦌)
      ((underSliceLeftRoofPullback ell x).map (SimplexCategory.δ (1 : Fin 3)).op ρ))
    rw [NatTrans.naturality_apply pFst (SimplexCategory.δ (1 : Fin 3)).op ρ]
    exact hρ1M

/-- **Direct-DG Gap 1 reduction to the saturated left-roof factorization**:
for any vertex `x` of `directDGHomotopyCoherentNerveQCat`,
`edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x` satisfies
`MappingQuasicategoryLocalizationProperty` at `underSliceMarking` whenever:
1. the inclusion `underSliceLeftRoof A W x ⟶ underSliceLeftRoof A W_sat x` is an
   `IsWLocalizationEquivalence`, and
2. the saturated comparison `underSliceLeftRoofToRightPullback ell W_sat _ x` (which is a map
   between quasicategories strictly reflecting `W_sat`-markings and essentially surjective up to
   `W_sat`-marked edges) is an `IsWLocalizationEquivalence`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hIncl :
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking x)
        (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
        (underSliceLeftRoofInclOfLe directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (fun e he ↦ edgeIsEquivalence_of_edge_eq'
            (directDGQCat_invertsMarkedEdges e he) rfl) x)
        (underSliceLeftRoofInclOfLe_preservesMarking directDGHomotopyCoherentNerveQCat
          directDGQCatEdgeMarking
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (fun e he ↦ edgeIsEquivalence_of_edge_eq'
            (directDGQCat_invertsMarkedEdges e he) rfl) x))
    (hSat :
      IsWLocalizationEquivalence
        (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
        (underSliceLeftRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
        (underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq' h rfl) x)
        (underSliceLeftRoofToRightPullback_preservesMarking directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq' h rfl) x)) :
    have : SSet.Quasicategory
        (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (underSliceMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) := by
  refine (directDG_edgeSourceFiberMap_mappingLocalization_iff_leftRoofToRightPullback x).2 ?_
  let A := directDGHomotopyCoherentNerveQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W := directDGQCatEdgeMarking
  let W_sat := saturatedEdgeMarking ell
  have hId := underSliceLeftRoofPullback_submarking_isWLocalizationEquivalence
    ell W directDGQCat_invertsMarkedEdges x
    (directDG_edgeSourceFiberTarget_pullback_mappingLocalization (ell.hom.app (op ⦋0⦌) x))
  have hComp := isWLocalizationEquivalence_comp _ _ hIncl hSat
  have hFac := underSliceLeftRoofToRightPullback_factor_saturated
    ell W directDGQCat_invertsMarkedEdges x
  intro Q
  have hCompMark : ∀ e : (underSliceLeftRoof A W x) _⦋1⦌,
      (underSliceLeftRoofMarking A W x).marked e →
      (underSliceLeftRoofPullbackMarking ell W_sat x).marked
        ((underSliceLeftRoofToRightPullback ell W directDGQCat_invertsMarkedEdges x ≫
          𝟙 (underSliceLeftRoofPullback ell x)).app (op ⦋1⦌) e) := fun e he ↦ by
    change EdgeIsEquivalence (SSet.Edge.mk'
      (ell.hom.app (op ⦋1⦌) ((pullback.fst ell.hom _).app (op ⦋1⦌)
        ((underSliceLeftRoofToRightPullback ell W directDGQCat_invertsMarkedEdges x).app
          (op ⦋1⦌) e))))
    exact edgeIsEquivalence_of_edge_eq'
      (directDGQCat_invertsMarkedEdges _
        (underSliceLeftRoofToRightPullback_preservesMarking
          ell W directDGQCat_invertsMarkedEdges x e he)) rfl
  have hCompQ : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (underSliceLeftRoofToRightPullback ell W directDGQCat_invertsMarkedEdges x ≫
          𝟙 (underSliceLeftRoofPullback ell x))
        hCompMark Q) := by
    have hEq : underSliceLeftRoofToRightPullback ell W directDGQCat_invertsMarkedEdges x ≫
        𝟙 (underSliceLeftRoofPullback ell x) =
        underSliceLeftRoofInclOfLe A W W_sat
          (fun e he ↦ edgeIsEquivalence_of_edge_eq' (directDGQCat_invertsMarkedEdges e he) rfl) x ≫
        underSliceLeftRoofToRightPullback ell W_sat
          (fun _ h ↦ edgeIsEquivalence_of_edge_eq' h rfl) x := by
      rw [Category.comp_id, hFac]
    have := hComp Q
    simpa [hEq] using this
  have hSplit :
      relativeInternalHomPrecompQCatOfMarking
        (𝟙 (underSliceLeftRoofPullback ell x))
        (fun e he ↦ by
          change EdgeIsEquivalence (SSet.Edge.mk'
            (ell.hom.app (op ⦋1⦌) ((pullback.fst ell.hom _).app (op ⦋1⦌) e)))
          exact edgeIsEquivalence_of_edge_eq' (directDGQCat_invertsMarkedEdges _ he) rfl) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (underSliceLeftRoofToRightPullback ell W directDGQCat_invertsMarkedEdges x)
        (underSliceLeftRoofToRightPullback_preservesMarking
          ell W directDGQCat_invertsMarkedEdges x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (underSliceLeftRoofToRightPullback ell W directDGQCat_invertsMarkedEdges x ≫
          𝟙 (underSliceLeftRoofPullback ell x))
        hCompMark Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom (underSliceLeftRoofMarking A W x) Q.obj).ι).1
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
      Category.assoc]
    rw [SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
      internalHomPrecomp_id', Category.comp_id]
  exact IsBicategoricalEquivalence.of_comp_left (hId Q) (hSplit ▸ hCompQ)

end DirectDGLeftRoofFactorizationAndReduction

end UnderSliceLeftRoofFactorization
end Infinity
end LeanLCAExactChallenge
