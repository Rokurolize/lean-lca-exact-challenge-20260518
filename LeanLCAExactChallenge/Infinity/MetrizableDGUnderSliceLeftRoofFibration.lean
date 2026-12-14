/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGRightRoofBaseChange
import LeanLCAExactChallenge.Infinity.MetrizableDGCalculusOfFractions
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberClosure
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationBisimplicialBridge
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing

/-!
# Under-Slice Left-Roof & Over-Slice Right-Roof Isofibration Base-Change Reduction

This module establishes the unconditional isofibration base-change reduction for **Gap 1** of
under-slice and over-slice localization (both abstractly for any quasicategory localization and
concretely for `directDGHomotopyCoherentNerveQCat`):

1. **Section 1 (`RepleteSubcomplexAndSaturatedMarking`)**:
   - `equivEdgeMarking Q`: the edge marking of `EdgeIsEquivalence`s in a quasicategory `Q`.
   - `qcatIsofibration_replete_fullSubcomplex`: any `QCatIsofibration` restricts to a
     `QCatIsofibration` on any full subcomplex whose vertex predicate is closed under
     `EdgeIsEquivalence`s.
   - `twoIsoOfPointwiseEquivHomotopy` and `isBicategoricalEquivalence_of_equivHomotopyRetract`:
     a strict section-retraction whose composite is connected to the identity by a homotopy with
     `EdgeIsEquivalence` vertex components is a `IsBicategoricalEquivalence` in both directions.
   - `edgeIsEquivalence_of_leftFibration_map`: conservativity of `LeftFibration`s.
   - `isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_replete` and
     `isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_submarking`: upgrading a
     `IsBicategoricalEquivalence` over a base `A` to an `IsWLocalizationEquivalence` with respect
     to pulled-back markings.

2. **Section 2 (`UnderSliceLeftRoofFibration`)**:
   - `underSliceLeftRoofRightProj`: the right-endpoint projection `underSliceLeftRoof A W x ⟶ A`.
   - `underSliceLeftRoofRightProj_qcatIsofibration_of_equivMarking`,
     `arrowToRightRoof_equivMarking_isBicategoricalEquivalence`, and
     `edgeSourceFiberToUnderSliceLeftRoof_equivMarking_isBicategoricalEquivalence`.
   - `underSliceLeftRoofMap` and `underSliceLeftRoofToRightPullback`.

3. **Section 3 (`UnderSliceGap1ExactReduction`)**:
   - `underSliceTargetPullbackToRightRoofPullback_isBicategoricalEquivalence` and
     `underSliceTargetPullbackToRightRoofPullback_isWLocalizationEquivalence`.
   - `edgeSourceFiberToTargetPullback_isWLocalizationEquivalence_iff_underSliceLeftRoofToRightPullback`
     and `directDG_edgeSourceFiberMap_mappingLocalization_iff_underSliceLeftRoofToRightPullback`.

4. **Section 4 (`OverSliceRightRoofFibration`)**:
   - Dual constructions and theorems for `edgeTargetFiber`, `overSliceRightRoof`,
     `overSliceRightRoofLeftProj`, `overSliceRightRoofToLeftPullback`,
     `edgeTargetFiberToOverSliceRightRoof_equivMarking_isBicategoricalEquivalence`, and
     `overSliceSourcePullbackToLeftRoofPullback_isBicategoricalEquivalence`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace UnderSliceLeftRoofFibration

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open scoped MonoidalCategory MonoidalClosed Classical

local instance ulrfQCatQuasicategory (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

private lemma yonedaEquiv_delta_comp {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  change X.map (SimplexCategory.δ i).op (f.app (op ⦋n + 1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) = _
  rw [← NatTrans.naturality_apply f (SimplexCategory.δ i).op]
  rfl

private lemma quasicategory_of_pullback_right_qcatIsofibration
    {A E C : SSet.{u}} [SSet.Quasicategory A] (g : A ⟶ C) (p : E ⟶ C)
    (hp : QCatIsofibration p) :
    SSet.Quasicategory (pullback g p) := by
  have := (qcatIsofibration_pullback_fst g p hp).innerFibration
  exact SSet.quasicategory_of_innerFibration (pullback.fst g p)

private lemma internalHomPrecomp_comp_eval {K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂) (k : K₁ _⦋0⦌) :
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

private lemma mono_of_domain_unit' {X : SSet.{u}} (f : 𝟙_ SSet.{u} ⟶ X) : Mono f :=
  ⟨fun {_} a b _ ↦ (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext a b⟩

private lemma internalHomEvaluationAtVertex_eq_precomp_unitIso {K : SSet.{u}} (L : SSet.QCat.{u})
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
  rw [internalHomPrecomp_comp_eval]
  congr 1
  simp [SSet.unitHomEquiv]

private lemma internalHomVertexMap_internalHomPrecomp {K₁ K₂ Q : SSet.{u}}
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

/-! ## Section 1: Replete Full Subcomplexes, Homotopy Retracts & Saturated Marking Transfer -/

section RepleteSubcomplexAndSaturatedMarking

/-- Transport `EdgeIsEquivalence` across equal underlying 1-simplices. -/
private lemma edgeIsEquivalence_of_edge_eq {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he' : EdgeIsEquivalence e') (h : e.edge = e'.edge) :
    EdgeIsEquivalence e := by
  have hx : x' = x := by rw [← e'.src_eq, ← e.src_eq, h]
  have hy : y' = y := by rw [← e'.tgt_eq, ← e.tgt_eq, h]
  subst hx hy
  have heq : e = e' := SSet.Edge.ext h
  rw [heq]
  exact he'

/-- The equivalence edge marking on a quasicategory `Q`: an edge is marked iff it is an
`EdgeIsEquivalence` in `Q`. -/
def equivEdgeMarking (Q : SSet.{u}) [SSet.Quasicategory Q] : EdgeMarking Q where
  marked e := EdgeIsEquivalence (SSet.Edge.mk' e)
  id_marked x :=
    edgeIsEquivalence_of_edge_eq (edgeIsEquivalence_id x) rfl

/-- In any quasicategory `Q`, `EdgeIsEquivalence` satisfies `2`-of-`3` on every `2`-simplex. -/
lemma edgeIsEquivalence_twoOfThree {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌) :
    (EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 σ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 σ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 σ))) ∧
    (EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 σ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 σ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 σ))) ∧
    (EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 σ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 σ)) →
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 σ))) := by
  let x₀ : Q _⦋0⦌ := Q.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ
  let x₁ : Q _⦋0⦌ := Q.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ
  let x₂ : Q _⦋0⦌ := Q.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ
  let f : SSet.Edge x₀ x₁ := SSet.Edge.mk (Q.δ 2 σ)
    (by change Q.map (SimplexCategory.δ 1).op (Q.map (SimplexCategory.δ 2).op σ) = _
        rw [← Functor.map_comp_apply]
        have h : (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by ext j; fin_cases j; rfl
        rw [← op_comp, h])
    (by change Q.map (SimplexCategory.δ 0).op (Q.map (SimplexCategory.δ 2).op σ) = _
        rw [← Functor.map_comp_apply]
        have h : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by ext j; fin_cases j; rfl
        rw [← op_comp, h])
  let g : SSet.Edge x₁ x₂ := SSet.Edge.mk (Q.δ 0 σ)
    (by change Q.map (SimplexCategory.δ 1).op (Q.map (SimplexCategory.δ 0).op σ) = _
        rw [← Functor.map_comp_apply]
        have h : (SimplexCategory.δ 1 ≫ SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by ext j; fin_cases j; rfl
        rw [← op_comp, h])
    (by change Q.map (SimplexCategory.δ 0).op (Q.map (SimplexCategory.δ 0).op σ) = _
        rw [← Functor.map_comp_apply]
        have h : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 := by ext j; fin_cases j; rfl
        rw [← op_comp, h])
  let h : SSet.Edge x₀ x₂ := SSet.Edge.mk (Q.δ 1 σ)
    (by change Q.map (SimplexCategory.δ 1).op (Q.map (SimplexCategory.δ 1).op σ) = _
        rw [← Functor.map_comp_apply]
        have h : (SimplexCategory.δ 1 ≫ SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by ext j; fin_cases j; rfl
        rw [← op_comp, h])
    (by change Q.map (SimplexCategory.δ 0).op (Q.map (SimplexCategory.δ 1).op σ) = _
        rw [← Functor.map_comp_apply]
        have h : (SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋2⦌) =
            SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 := by ext j; fin_cases j; rfl
        rw [← op_comp, h])
  let comp : SSet.Edge.CompStruct f g h := SSet.Edge.CompStruct.mk σ rfl rfl rfl
  have hcomp : edgeHomotopyClass f ≫ edgeHomotopyClass g = edgeHomotopyClass h :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk comp.toTruncated
  refine ⟨fun hf hg ↦ ?_, fun hf hh ↦ ?_, fun hg hh ↦ ?_⟩
  · have : IsIso (edgeHomotopyClass f) := edgeIsEquivalence_of_edge_eq hf rfl
    have : IsIso (edgeHomotopyClass g) := edgeIsEquivalence_of_edge_eq hg rfl
    have hh' : EdgeIsEquivalence h := by
      change IsIso (edgeHomotopyClass h); rw [← hcomp]; infer_instance
    exact edgeIsEquivalence_of_edge_eq hh' rfl
  · have : IsIso (edgeHomotopyClass f) := edgeIsEquivalence_of_edge_eq hf rfl
    have : IsIso (edgeHomotopyClass h) := edgeIsEquivalence_of_edge_eq hh rfl
    have hg' : EdgeIsEquivalence g := by
      change IsIso (edgeHomotopyClass g)
      have heq : edgeHomotopyClass g = inv (edgeHomotopyClass f) ≫ edgeHomotopyClass h := by
        rw [← hcomp, IsIso.inv_hom_id_assoc]
      rw [heq]; infer_instance
    exact edgeIsEquivalence_of_edge_eq hg' rfl
  · have : IsIso (edgeHomotopyClass g) := edgeIsEquivalence_of_edge_eq hg rfl
    have : IsIso (edgeHomotopyClass h) := edgeIsEquivalence_of_edge_eq hh rfl
    have hf' : EdgeIsEquivalence f := by
      change IsIso (edgeHomotopyClass f)
      have heq : edgeHomotopyClass f = edgeHomotopyClass h ≫ inv (edgeHomotopyClass g) := by
        rw [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [heq]; infer_instance
    exact edgeIsEquivalence_of_edge_eq hf' rfl

/-- If `α` is an `EdgeIsEquivalence` in `Fun(Δ[1], Q)` between two arrows `a₁, a₂ : Δ[1] ⟶ Q`,
and the underlying 1-simplex of `a₁` is an `EdgeIsEquivalence` in `Q`, then so is `a₂`. -/
lemma edgeIsEquivalence_of_arrowEquivalence {Q : SSet.{u}} [SSet.Quasicategory Q]
    {a₁ a₂ : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌}
    (α : SSet.Edge a₁ a₂) (hα : EdgeIsEquivalence α)
    (ha₁ : EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₁).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) :
    EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₂).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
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
  let σ_lo : Q _⦋2⦌ := SSet.yonedaEquiv (τ_lo ≫ Sq)
  let σ_hi : Q _⦋2⦌ := SSet.yonedaEquiv (τ_hi ≫ Sq)
  have hdiag : Q.δ 1 σ_lo = Q.δ 1 σ_hi := by
    rw [yonedaEquiv_delta_comp 1 (τ_lo ≫ Sq), yonedaEquiv_delta_comp 1 (τ_hi ≫ Sq)]
    have hτ : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ_lo = SSet.stdSimplex.δ (1 : Fin 3) ≫ τ_hi := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ_lo, τ_hi, Category.assoc, CartesianMonoidalCategory.lift_fst]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
      · simp only [τ_lo, τ_hi, Category.assoc, CartesianMonoidalCategory.lift_snd]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, ← Category.assoc, hτ, Category.assoc]; rfl
  have hSq_d2_hi : Q.δ 2 σ_hi =
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q a₁).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [yonedaEquiv_delta_comp 2 (τ_hi ≫ Sq)]
    have h1 : SSet.stdSimplex.δ 2 ≫ τ_hi ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
        (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j
        fin_cases j <;> rfl
      · apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j
        fin_cases j <;> rfl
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
  have hSq_d0_lo : Q.δ 0 σ_lo =
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q a₂).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [yonedaEquiv_delta_comp 0 (τ_lo ≫ Sq)]
    have h1 : SSet.stdSimplex.δ 0 ≫ τ_lo ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
        (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j
        fin_cases j <;> rfl
      · apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext; intro j
        fin_cases j <;> rfl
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
  have hSq_d2_lo : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 σ_lo)) := by
    have hmap : SSet.stdSimplex.δ 2 ≫ τ_lo ≫ Sq =
        SSet.yonedaEquiv.symm α.edge ≫ internalHomEdgeEval₀ Q := by
      unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex
      have h1 : SSet.stdSimplex.δ 2 ≫ τ_lo ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
          (λ_ (Δ[1] : SSet.{u})).inv ≫
            (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.ext; intro j
          fin_cases j <;> rfl
        · apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.ext; intro j
          fin_cases j <;> rfl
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
    exact edgeIsEquivalence_of_edge_eq (hα.map (internalHomEdgeEval₀ Q)) rfl
  have hSq_d0_hi : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 σ_hi)) := by
    have hmap : SSet.stdSimplex.δ 0 ≫ τ_hi ≫ Sq =
        SSet.yonedaEquiv.symm α.edge ≫ internalHomEdgeEval₁ Q := by
      unfold internalHomEdgeEval₁ internalHomEvaluationAtVertex
      have h1 : SSet.stdSimplex.δ 0 ≫ τ_hi ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
          (λ_ (Δ[1] : SSet.{u})).inv ≫
            (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.ext; intro j
          fin_cases j <;> rfl
        · apply SSet.yonedaEquiv.injective
          apply SSet.stdSimplex.ext; intro j
          fin_cases j <;> rfl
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
    exact edgeIsEquivalence_of_edge_eq (hα.map (internalHomEdgeEval₁ Q)) rfl
  have ha1' : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 σ_hi)) :=
    edgeIsEquivalence_of_edge_eq ha₁ hSq_d2_hi
  have hdiag_eq : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 σ_lo)) := by
    rw [hdiag]; exact (edgeIsEquivalence_twoOfThree σ_hi).1 ha1' hSq_d0_hi
  exact edgeIsEquivalence_of_edge_eq
    ((edgeIsEquivalence_twoOfThree σ_lo).2.1 hSq_d2_lo hdiag_eq) hSq_d0_lo.symm

/-- A `QCatIsofibration` `p : E ⟶ B` restricts to a `QCatIsofibration` on any full subcomplex
`fullSubcomplexOnVertices E P` whose vertex predicate `P` is replete (closed under
`EdgeIsEquivalence`s in `E`). -/
theorem qcatIsofibration_replete_fullSubcomplex
    {E B : SSet.{u}} [SSet.Quasicategory E]
    {p : E ⟶ B} (hp : QCatIsofibration p)
    (P : E _⦋0⦌ → Prop)
    (hrep : ∀ {x y : E _⦋0⦌} (e : SSet.Edge x y), EdgeIsEquivalence e → P x → P y) :
    QCatIsofibration ((fullSubcomplexOnVertices E P).ι ≫ p) := by
  let S := fullSubcomplexOnVertices E P
  refine
    { innerFibration := ⟨fun {X Y} m hm ↦ ?_⟩
      liftEquivInterval := ?_ }
  · have : HasLiftingProperty m p := hp.innerFibration.1 m hm
    cases hm with
    | @intro n k hk0 hkn =>
    constructor
    intro f g sq
    have sqAmb : CommSq (f ≫ S.ι) (SSet.horn (n + 2) k).ι p g := ⟨by rw [Category.assoc]; exact sq.w⟩
    let lAmb : (Δ[n + 2] : SSet.{u}) ⟶ E := sqAmb.lift
    have hRange : SSet.Subcomplex.range lAmb ≤ S := by
      rintro U _ ⟨s, rfl⟩ j
      let vertex : (Λ[n + 2, k] : SSet.{u}).obj (op ⦋0⦌) :=
        ⟨(Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop j).op s,
          by rw [SSet.horn_obj_zero n k]; trivial⟩
      have hvertex := congrArg (fun h ↦ h.app (op ⦋0⦌) vertex) sqAmb.fac_left
      rw [← NatTrans.naturality_apply lAmb (SimplexCategory.const ⦋0⦌ U.unop j).op s]
      change P (lAmb.app (op ⦋0⦌) vertex.val)
      have hval : lAmb.app (op ⦋0⦌) vertex.val = (f.app (op ⦋0⦌) vertex).val := hvertex
      rw [hval]
      exact (mem_fullSubcomplexOnVertices_zero_iff E P _).1 (f.app (op ⦋0⦌) vertex).property
    refine ⟨⟨{
      l := SSet.Subcomplex.lift lAmb hRange
      fac_left := by
        apply (cancel_mono S.ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact sqAmb.fac_left
      fac_right := by
        rw [← Category.assoc, SSet.Subcomplex.lift_ι]; exact sqAmb.fac_right
    }⟩⟩
  · constructor
    intro f g sq
    have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p := hp.liftEquivInterval
    have sqAmb : CommSq (f ≫ S.ι) equivalenceIntervalZeroInclusion.{u} p g :=
      ⟨by rw [Category.assoc]; exact sq.w⟩
    let lAmb : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E := sqAmb.lift
    have h0mem : P (lAmb.app (op ⦋0⦌)
        (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) := by
      have hfac := congrArg
        (fun h ↦ h.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) sqAmb.fac_left
      change lAmb.app (op ⦋0⦌) (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        (f.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).val at hfac
      rw [hfac]
      exact (mem_fullSubcomplexOnVertices_zero_iff E P _).1
        (f.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).property
    have hAll : ∀ z : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌,
        P (lAmb.app (op ⦋0⦌) z) := by
      intro z
      have hz : z = ComposableArrows.mk₀ (z.obj 0) := by
        refine ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun i hi ↦ ?_)
        simp at hi
      cases hk : z.obj 0 with
      | zero =>
        have hz0 : z = equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
          rw [hz, hk]
          refine ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun i hi ↦ ?_)
          simp at hi
        rw [hz0]; exact h0mem
      | one =>
        have hz1 : z = ComposableArrows.mk₀ EquivalenceInterval.one.{u} := by rw [hz, hk]
        rw [hz1]
        let eJ : SSet.Edge
            (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
            (ComposableArrows.mk₀ EquivalenceInterval.one.{u}) :=
          SSet.Edge.mk
            (equivalenceIntervalInclusion.{u}.app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
            (by apply ComposableArrows.ext (by intro i; fin_cases i; rfl)
                intro i hi; exact PUnit.ext _ _)
            (by apply ComposableArrows.ext (by intro i; fin_cases i; rfl)
                intro i hi; exact PUnit.ext _ _)
        have heJ : EdgeIsEquivalence eJ := by
          let iso01 : (EquivalenceInterval.zero : EquivalenceInterval.{u}) ≅ EquivalenceInterval.one :=
            asIso equivalenceIntervalForward.{u}
          refine edgeIsEquivalence_of_edge_eq (edgeIsEquivalence_nerve_of_isIso iso01.hom) ?_
          apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
          intro i hi; exact PUnit.ext _ _
        exact hrep (eJ.map lAmb) (heJ.map lAmb) h0mem
    have hRange : SSet.Subcomplex.range lAmb ≤ S := by
      rintro U _ ⟨s, rfl⟩ j
      rw [← NatTrans.naturality_apply lAmb (SimplexCategory.const ⦋0⦌ U.unop j).op s]
      exact hAll _
    refine ⟨⟨{
      l := SSet.Subcomplex.lift lAmb hRange
      fac_left := by
        apply (cancel_mono S.ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact sqAmb.fac_left
      fac_right := by
        rw [← Category.assoc, SSet.Subcomplex.lift_ι]; exact sqAmb.fac_right
    }⟩⟩

/-- Convert a simplicial homotopy `H : Δ[1] ⊗ K.obj ⟶ Q.obj` between `f, g : K ⟶ Q` whose vertex
components are `EdgeIsEquivalence`s in `Q.obj` into an invertible `2`-cell `f ≅ g` in
`SSet.QCat.bicategory`. -/
def twoIsoOfPointwiseEquivHomotopy
    {K Q : SSet.QCat.{u}} {f g : K ⟶ Q}
    (H : (Δ[1] : SSet.{u}) ⊗ K.obj ⟶ Q.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K.obj) ≫ H = f.hom)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K.obj) ≫ H = g.hom)
    (he : ∀ x : K.obj _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        (H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          K.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)))) :
    letI : Category (K ⟶ Q) := SSet.QCat.bicategory.homCategory K Q
    f ≅ g := by
  let _ : SSet.Quasicategory K.obj := K.property
  let _ : SSet.Quasicategory Q.obj := Q.property
  let eMap : (Δ[1] : SSet.{u}) ⟶ (ihom K.obj).obj Q.obj :=
    MonoidalClosed.curry ((β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H)
  let eSimp : ((ihom K.obj).obj Q.obj) _⦋1⦌ := SSet.yonedaEquiv eMap
  have hsrc : ((ihom K.obj).obj Q.obj).δ 1 eSimp =
      SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' f.hom) := by
    apply (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    have hL : ((ihom K.obj).obj Q.obj).unitHomEquiv.symm (((ihom K.obj).obj Q.obj).δ 1 eSimp) =
        (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0 ≫ eMap := by
      apply ((ihom K.obj).obj Q.obj).unitHomEquiv.injective
      rw [Equiv.apply_symm_apply]
      change ((ihom K.obj).obj Q.obj).δ 1 (SSet.yonedaEquiv eMap) = eMap.app (op ⦋0⦌) stdSimplex1Vertex0
      rw [yonedaEquiv_delta_comp 1 eMap, SSet.yonedaEquiv_comp]
      congr 1; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    rw [hL]
    apply MonoidalClosed.uncurry_injective
    have hcur : MonoidalClosed.uncurry ((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0 ≫ eMap) =
      (K.obj ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) ≫
        (β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H := by
      rw [MonoidalClosed.uncurry_natural_left]
      exact congrArg ((K.obj ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) ≫ ·)
        (MonoidalClosed.uncurry_curry ((β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H))
    rw [hcur]
    have hcurF : MonoidalClosed.uncurry (MonoidalClosed.curry' f.hom) = (ρ_ K.obj).hom ≫ f.hom := by
      simp [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
    rw [hcurF, ← h0, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩
      apply SSet.stdSimplex.ext; intro j; rfl
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩; rfl
  have htgt : ((ihom K.obj).obj Q.obj).δ 0 eSimp =
      SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' g.hom) := by
    apply (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    have hL : ((ihom K.obj).obj Q.obj).unitHomEquiv.symm (((ihom K.obj).obj Q.obj).δ 0 eSimp) =
        (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1 ≫ eMap := by
      apply ((ihom K.obj).obj Q.obj).unitHomEquiv.injective
      rw [Equiv.apply_symm_apply]
      change ((ihom K.obj).obj Q.obj).δ 0 (SSet.yonedaEquiv eMap) = eMap.app (op ⦋0⦌) stdSimplex1Vertex1
      rw [yonedaEquiv_delta_comp 0 eMap, SSet.yonedaEquiv_comp]
      congr 1; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    rw [hL]
    apply MonoidalClosed.uncurry_injective
    have hcur : MonoidalClosed.uncurry ((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1 ≫ eMap) =
      (K.obj ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) ≫
        (β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H := by
      rw [MonoidalClosed.uncurry_natural_left]
      exact congrArg ((K.obj ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) ≫ ·)
        (MonoidalClosed.uncurry_curry ((β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H))
    rw [hcur]
    have hcurG : MonoidalClosed.uncurry (MonoidalClosed.curry' g.hom) = (ρ_ K.obj).hom ≫ g.hom := by
      simp [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
    rw [hcurG, ← h1, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩
      apply SSet.stdSimplex.ext; intro j; rfl
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩; rfl
  let e : SSet.Edge
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.mk eSimp hsrc htgt
  refine twoIsoOfInternalHomPointwiseEquivalence e fun x ↦ ?_
  have heq : (internalHomEdgeApp e x).edge =
      H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        K.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) := by
    have hApp : (internalHomEdgeApp e x).edge =
        (internalHomEvaluationAtVertex K.obj Q.obj x).app (op ⦋1⦌) eSimp := by
      simp [internalHomEdgeApp, e]
    rw [hApp]
    have hcomp : SSet.yonedaEquiv (eMap ≫ internalHomEvaluationAtVertex K.obj Q.obj x) =
        (internalHomEvaluationAtVertex K.obj Q.obj x).app (op ⦋1⦌) eSimp :=
      SSet.yonedaEquiv_comp eMap (internalHomEvaluationAtVertex K.obj Q.obj x)
    rw [← hcomp]
    have hev : eMap ≫ internalHomEvaluationAtVertex K.obj Q.obj x =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H := by
      unfold internalHomEvaluationAtVertex eMap
      rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
      have h1' : ((K.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫
          (K.obj ◁ MonoidalClosed.curry ((β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H))) ≫
          (ihom.ev K.obj).app Q.obj =
        (K.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫
          (β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H := by
        rw [Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      calc (λ_ (Δ[1] : SSet.{u})).inv ≫
              ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry ((β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H)) ≫
              (K.obj.unitHomEquiv.symm x ⊗ₘ 𝟙 ((ihom K.obj).obj Q.obj)) ≫ (ihom.ev K.obj).app Q.obj
          = (λ_ (Δ[1] : SSet.{u})).inv ≫
              ((K.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫
                (K.obj ◁ MonoidalClosed.curry ((β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H))) ≫
              (ihom.ev K.obj).app Q.obj := by
                rw [MonoidalCategory.tensorHom_id]
                simp only [← Category.assoc, MonoidalCategory.whisker_exchange]
        _ = (λ_ (Δ[1] : SSet.{u})).inv ≫
              (K.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫
              (β_ K.obj (Δ[1] : SSet.{u})).hom ≫ H := by
                rw [h1']
        _ = CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H := by
                rw [← Category.assoc, ← Category.assoc]
                refine congrArg (· ≫ H) ?_
                apply CartesianMonoidalCategory.hom_ext
                · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro t; rfl
                · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro t
                  change (K.obj.unitHomEquiv.symm x).app m PUnit.unit =
                    K.obj.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x
                  rfl
    rw [hev]; rfl
  exact edgeIsEquivalence_of_edge_eq (he x) heq

/-- If `i : X ⟶ Y` and `r : Y ⟶ X` satisfy `i ≫ r = 𝟙 X`, and there is a simplicial homotopy
between `𝟙 Y` and `r ≫ i` (in either direction) whose vertex components are `EdgeIsEquivalence`s
in `Y`, then BOTH `i` and `r` are `IsBicategoricalEquivalence`s. -/
theorem isBicategoricalEquivalence_of_equivHomotopyRetract
    {X Y : SSet.QCat.{u}} (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X)
    (hHom :
      (∃ (H : (Δ[1] : SSet.{u}) ⊗ Y.obj ⟶ Y.obj),
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Y.obj) ≫ H = 𝟙 Y.obj ∧
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Y.obj) ≫ H =
          r.hom ≫ i.hom ∧
        ∀ y : Y.obj _⦋0⦌, EdgeIsEquivalence (SSet.Edge.mk'
          (H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            Y.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))) ∨
      (∃ (H : (Δ[1] : SSet.{u}) ⊗ Y.obj ⟶ Y.obj),
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Y.obj) ≫ H =
          r.hom ≫ i.hom ∧
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Y.obj) ≫ H = 𝟙 Y.obj ∧
        ∀ y : Y.obj _⦋0⦌, EdgeIsEquivalence (SSet.Edge.mk'
          (H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            Y.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y))))) :
    IsBicategoricalEquivalence i ∧ IsBicategoricalEquivalence r := by
  let _ : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory X X
  let _ : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory Y Y
  have hri : Nonempty ((r ≫ i : Y ⟶ Y) ≅ 𝟙 Y) := by
    rcases hHom with ⟨H, h0, h1, he⟩ | ⟨H, h0, h1, he⟩
    · exact ⟨(twoIsoOfPointwiseEquivHomotopy (f := 𝟙 Y) (g := r ≫ i) H h0 h1 he).symm⟩
    · exact ⟨twoIsoOfPointwiseEquivHomotopy (f := r ≫ i) (g := 𝟙 Y) H h0 h1 he⟩
  obtain ⟨counit⟩ := hri
  exact
    ⟨isBicategoricalEquivalence_of_twoIsos i r (eqToIso hir.symm) counit,
     isBicategoricalEquivalence_of_twoIsos r i counit.symm (eqToIso hir)⟩

/-- Uncurry a `2`-isomorphism `a : f ≅ g` in `SSet.QCat.bicategory` to a simplicial homotopy
`H : Δ[1] ⊗ X.obj ⟶ Y.obj` from `f.hom` to `g.hom` with pointwise `EdgeIsEquivalence` tracks. -/
noncomputable def homotopyOfTwoIso
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (a : letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y; f ≅ g) :
    (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ Y.obj :=
  letI : SSet.Quasicategory X.obj := X.property
  letI : SSet.Quasicategory Y.obj := Y.property
  (β_ (Δ[1] : SSet.{u}) X.obj).hom ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (internalHomEdgeOfTwoIso a).edge)

lemma homotopyOfTwoIso_at_zero
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (a : letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y; f ≅ g) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫
      homotopyOfTwoIso a = f.hom := by
  let e := internalHomEdgeOfTwoIso a
  let eMap : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj := SSet.yonedaEquiv.symm e.edge
  let d1 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0
  have hd1 : d1 ≫ eMap = MonoidalClosed.curry' f.hom := by
    apply (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj)).injective
    have h1 : SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (d1 ≫ eMap) =
        ((ihom X.obj).obj Y.obj).δ 1 (SSet.yonedaEquiv eMap) := by
      rw [yonedaEquiv_delta_comp 1 eMap, SSet.yonedaEquiv_comp]
      change eMap.app (op ⦋0⦌) stdSimplex1Vertex0 = _
      congr 1; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    rw [h1, Equiv.apply_symm_apply]
    exact e.src_eq
  have hfac : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫
      (β_ (Δ[1] : SSet.{u}) X.obj).hom =
      (ρ_ X.obj).inv ≫ (X.obj ◁ d1) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.ext; intro j; rfl
  change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫
      (β_ (Δ[1] : SSet.{u}) X.obj).hom ≫ MonoidalClosed.uncurry eMap = f.hom
  rw [← Category.assoc, hfac, Category.assoc, ← MonoidalClosed.uncurry_natural_left, hd1]
  simp [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]

lemma homotopyOfTwoIso_at_one
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (a : letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y; f ≅ g) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫
      homotopyOfTwoIso a = g.hom := by
  let e := internalHomEdgeOfTwoIso a
  let eMap : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj := SSet.yonedaEquiv.symm e.edge
  let d0 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1
  have hd0 : d0 ≫ eMap = MonoidalClosed.curry' g.hom := by
    apply (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj)).injective
    have h0 : SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (d0 ≫ eMap) =
        ((ihom X.obj).obj Y.obj).δ 0 (SSet.yonedaEquiv eMap) := by
      rw [yonedaEquiv_delta_comp 0 eMap, SSet.yonedaEquiv_comp]
      change eMap.app (op ⦋0⦌) stdSimplex1Vertex1 = _
      congr 1; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    rw [h0, Equiv.apply_symm_apply]
    exact e.tgt_eq
  have hfac : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫
      (β_ (Δ[1] : SSet.{u}) X.obj).hom =
      (ρ_ X.obj).inv ≫ (X.obj ◁ d0) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.ext; intro j; rfl
  change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫
      (β_ (Δ[1] : SSet.{u}) X.obj).hom ≫ MonoidalClosed.uncurry eMap = g.hom
  rw [← Category.assoc, hfac, Category.assoc, ← MonoidalClosed.uncurry_natural_left, hd0]
  simp [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]

lemma homotopyOfTwoIso_pointwise_equiv
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (a : letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y; f ≅ g)
    (x : X.obj _⦋0⦌) :
    EdgeIsEquivalence (SSet.Edge.mk'
      ((homotopyOfTwoIso a).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x))) := by
  let e := internalHomEdgeOfTwoIso a
  let eMap : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj := SSet.yonedaEquiv.symm e.edge
  have he : EdgeIsEquivalence (internalHomEdgeApp e x) :=
    internalHomEdgeApp_isEquivalence e (internalHomEdgeOfTwoIso_isEquivalence a) x
  have heq : (homotopyOfTwoIso a).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
      (internalHomEdgeApp e x).edge := by
    have hL : (homotopyOfTwoIso a).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫
          homotopyOfTwoIso a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := rfl
    have hR : (internalHomEdgeApp e x).edge =
        (internalHomEvaluationAtVertex X.obj Y.obj x).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) := by
      simp [eMap, internalHomEdgeApp]
    rw [hL, hR]
    rw [← SSet.yonedaEquiv_comp eMap (internalHomEvaluationAtVertex X.obj Y.obj x)]
    have hev : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫
        homotopyOfTwoIso a =
        eMap ≫ internalHomEvaluationAtVertex X.obj Y.obj x := by
      unfold homotopyOfTwoIso internalHomEvaluationAtVertex
      rw [← Category.assoc (eMap)]
      rw [MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, MonoidalCategory.tensorHom_id]
      have hswap : ((𝟙_ SSet.{u}) ◁ eMap) ≫
          (X.obj.unitHomEquiv.symm x ▷ ((ihom X.obj).obj Y.obj)) =
        (X.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫ (X.obj ◁ eMap) := by
        simp only [MonoidalCategory.whisker_exchange]
      rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ eMap), hswap, Category.assoc]
      change _ = (λ_ (Δ[1] : SSet.{u})).inv ≫
        (X.obj.unitHomEquiv.symm x ▷ (Δ[1] : SSet.{u})) ≫ MonoidalClosed.uncurry eMap
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [hev]; rfl
  exact edgeIsEquivalence_of_edge_eq he heq

/-- Two-of-three along a homotopy square: if `H : Δ[1] ⊗ X ⟶ A` is a homotopy from `f` to `g`
and `WA` is an `EdgeMarking` on `A` containing the vertex tracks of `H` and satisfying 2-of-3
on `2`-simplices of `A`, then `f(e)` is marked in `WA` iff `g(e)` is marked in `WA`. -/
lemma marked_iff_of_homotopy_twoOfThree
    {X A : SSet.{u}} (WA : EdgeMarking A)
    (h23 : ∀ σ : A _⦋2⦌,
      (WA.marked (A.δ 2 σ) → WA.marked (A.δ 0 σ) → WA.marked (A.δ 1 σ)) ∧
      (WA.marked (A.δ 2 σ) → WA.marked (A.δ 1 σ) → WA.marked (A.δ 0 σ)) ∧
      (WA.marked (A.δ 0 σ) → WA.marked (A.δ 1 σ) → WA.marked (A.δ 2 σ)))
    {f g : X ⟶ A} (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ A)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ H = f)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = g)
    (hmark : ∀ x : X _⦋0⦌,
      WA.marked (H.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)))
    (e : X _⦋1⦌) :
    WA.marked (f.app (op ⦋1⦌) e) ↔ WA.marked (g.app (op ⦋1⦌) e) := by
  let eMap : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e
  let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A := ((Δ[1] : SSet.{u}) ◁ eMap) ≫ H
  let φ_lo : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.mkHom
    ⟨![0, 0, 1], by decide⟩
  let ψ_lo : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.mkHom
    ⟨![0, 1, 1], by decide⟩
  let φ_hi : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.mkHom
    ⟨![0, 1, 1], by decide⟩
  let ψ_hi : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.mkHom
    ⟨![0, 0, 1], by decide⟩
  let σ_lo : A _⦋2⦌ := sq.app (op ⦋2⦌)
    (SSet.stdSimplex.objEquiv.symm φ_lo, SSet.stdSimplex.objEquiv.symm ψ_lo)
  let σ_hi : A _⦋2⦌ := sq.app (op ⦋2⦌)
    (SSet.stdSimplex.objEquiv.symm φ_hi, SSet.stdSimplex.objEquiv.symm ψ_hi)
  have hd1_eq : A.δ 1 σ_lo = A.δ 1 σ_hi := by
    change A.map (SimplexCategory.δ 1).op (sq.app (op ⦋2⦌) _) =
      A.map (SimplexCategory.δ 1).op (sq.app (op ⦋2⦌) _)
    rw [← NatTrans.naturality_apply sq (SimplexCategory.δ (1 : Fin 3)).op,
      ← NatTrans.naturality_apply sq (SimplexCategory.δ (1 : Fin 3)).op]
    congr 1; apply Prod.ext <;>
      (apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
  have hd2_lo : A.δ 2 σ_lo = f.app (op ⦋1⦌) e := by
    rw [← h0]
    have hfac : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 2
        (SSet.stdSimplex.objEquiv.symm φ_lo, SSet.stdSimplex.objEquiv.symm ψ_lo) =
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1),
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply Prod.ext <;> (apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
    have hnat : A.δ 2 σ_lo = sq.app (op ⦋1⦌)
        (((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 2
          (SSet.stdSimplex.objEquiv.symm φ_lo, SSet.stdSimplex.objEquiv.symm ψ_lo)) :=
      (NatTrans.naturality_apply sq (SimplexCategory.δ (2 : Fin 3)).op _).symm
    rw [hnat, hfac]
    have he : eMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e :=
      Equiv.apply_symm_apply SSet.yonedaEquiv e
    change H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1),
        eMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
    rw [he]; rfl
  have hd0_hi : A.δ 0 σ_hi = g.app (op ⦋1⦌) e := by
    rw [← h1]
    have hfac : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 0
        (SSet.stdSimplex.objEquiv.symm φ_hi, SSet.stdSimplex.objEquiv.symm ψ_hi) =
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 0),
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply Prod.ext <;> (apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
    have hnat : A.δ 0 σ_hi = sq.app (op ⦋1⦌)
        (((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 0
          (SSet.stdSimplex.objEquiv.symm φ_hi, SSet.stdSimplex.objEquiv.symm ψ_hi)) :=
      (NatTrans.naturality_apply sq (SimplexCategory.δ (0 : Fin 3)).op _).symm
    rw [hnat, hfac]
    have he : eMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e :=
      Equiv.apply_symm_apply SSet.yonedaEquiv e
    change H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 0),
        eMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = _
    rw [he]; rfl
  have hd0_lo : WA.marked (A.δ 0 σ_lo) := by
    have hnat : A.δ 0 σ_lo = sq.app (op ⦋1⦌)
        (((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 0
          (SSet.stdSimplex.objEquiv.symm φ_lo, SSet.stdSimplex.objEquiv.symm ψ_lo)) :=
      (NatTrans.naturality_apply sq (SimplexCategory.δ (0 : Fin 3)).op _).symm
    have hfac : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 0
        (SSet.stdSimplex.objEquiv.symm φ_lo, SSet.stdSimplex.objEquiv.symm ψ_lo) =
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0))) := by
      apply Prod.ext <;> (apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
    rw [hnat, hfac]
    change WA.marked (H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        eMap.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)))))
    rw [NatTrans.naturality_apply eMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op]
    exact hmark _
  have hd2_hi : WA.marked (A.δ 2 σ_hi) := by
    have hnat : A.δ 2 σ_hi = sq.app (op ⦋1⦌)
        (((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 2
          (SSet.stdSimplex.objEquiv.symm φ_hi, SSet.stdSimplex.objEquiv.symm ψ_hi)) :=
      (NatTrans.naturality_apply sq (SimplexCategory.δ (2 : Fin 3)).op _).symm
    have hfac : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).δ 2
        (SSet.stdSimplex.objEquiv.symm φ_hi, SSet.stdSimplex.objEquiv.symm ψ_hi) =
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 1))) := by
      apply Prod.ext <;> (apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
    rw [hnat, hfac]
    change WA.marked (H.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        eMap.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 1)))))
    rw [NatTrans.naturality_apply eMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op]
    exact hmark _
  constructor
  · intro hf
    have hd1 : WA.marked (A.δ 1 σ_lo) := (h23 σ_lo).1 (by rwa [hd2_lo]) hd0_lo
    rw [hd1_eq] at hd1
    rw [← hd0_hi]
    exact (h23 σ_hi).2.1 hd2_hi hd1
  · intro hg
    have hd1 : WA.marked (A.δ 1 σ_hi) := (h23 σ_hi).1 hd2_hi (by rwa [hd0_hi])
    rw [← hd1_eq] at hd1
    rw [← hd2_lo]
    exact (h23 σ_lo).2.2 hd0_lo hd1

/-- Any `IsBicategoricalEquivalence` `f : X ⟶ Y` commuting over a base quasicategory `A`
equipped with a replete 2-of-3 edge marking `WA` (such as `pullbackEdgeMarkingAlong ell.hom
(equivEdgeMarking L.obj)`) is automatically an `IsWLocalizationEquivalence` for the pulled-back
markings `pX⁻¹ WA ⟶ pY⁻¹ WA`. -/
theorem isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_replete
    {X Y A : SSet.QCat.{u}} (f : X ⟶ Y) (hfEqv : IsBicategoricalEquivalence f)
    (pX : X.obj ⟶ A.obj) (pY : Y.obj ⟶ A.obj) (hcomm : f.hom ≫ pY = pX)
    (WA : EdgeMarking A.obj)
    (hWA_eqv : ∀ e : A.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → WA.marked e)
    (hWA_23 : ∀ σ : A.obj _⦋2⦌,
      (WA.marked (A.obj.δ 2 σ) → WA.marked (A.obj.δ 0 σ) → WA.marked (A.obj.δ 1 σ)) ∧
      (WA.marked (A.obj.δ 2 σ) → WA.marked (A.obj.δ 1 σ) → WA.marked (A.obj.δ 0 σ)) ∧
      (WA.marked (A.obj.δ 0 σ) → WA.marked (A.obj.δ 1 σ) → WA.marked (A.obj.δ 2 σ))) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong pX WA)
      (pullbackEdgeMarkingAlong pY WA)
      f.hom
      (fun e he ↦ by
        change WA.marked ((f.hom ≫ pY).app (op ⦋1⦌) e)
        rwa [hcomm]) := by
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  let _ : SSet.Quasicategory A.obj := A.property
  let WX := pullbackEdgeMarkingAlong pX WA
  let WY := pullbackEdgeMarkingAlong pY WA
  have hfMark : ∀ e : X.obj _⦋1⦌, WX.marked e → WY.marked (f.hom.app (op ⦋1⦌) e) := fun e he ↦ by
    change WA.marked ((f.hom ≫ pY).app (op ⦋1⦌) e)
    rwa [hcomm]
  obtain ⟨eqv, hEqvHom⟩ := hfEqv
  let g : Y ⟶ X := eqv.inv
  let Hunit : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ X.obj := homotopyOfTwoIso eqv.unit
  let Hcounit : (Δ[1] : SSet.{u}) ⊗ Y.obj ⟶ Y.obj := homotopyOfTwoIso eqv.counit
  have hIdY_hom : (𝟙 Y : Y ⟶ Y).hom = 𝟙 Y.obj := rfl
  have hgMark : ∀ e : Y.obj _⦋1⦌, WY.marked e → WX.marked (g.hom.app (op ⦋1⦌) e) := by
    intro e he
    have hgf : WA.marked ((g.hom ≫ f.hom ≫ pY).app (op ⦋1⦌) e) := by
      refine (marked_iff_of_homotopy_twoOfThree WA hWA_23
        (f := (g ≫ f).hom ≫ pY) (g := pY) (Hcounit ≫ pY)
        (by rw [← Category.assoc, homotopyOfTwoIso_at_zero, hEqvHom])
        (by rw [← Category.assoc, homotopyOfTwoIso_at_one, hIdY_hom, Category.id_comp])
        (fun y ↦ hWA_eqv _
          (edgeIsEquivalence_of_edge_eq ((homotopyOfTwoIso_pointwise_equiv eqv.counit y).map pY) rfl))
        e).2 he
    change WA.marked ((g.hom ≫ pX).app (op ⦋1⦌) e)
    rwa [← hcomm]
  intro Q
  let _ : Category (relativeInternalHomQCat WY Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory Y.obj Q.obj Q.property WY) ⟶
      relativeInternalHomQCat WY Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory Y.obj Q.obj Q.property WY)) :=
    SSet.QCat.bicategory.homCategory _ _
  let _ : Category (relativeInternalHomQCat WX Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory X.obj Q.obj Q.property WX) ⟶
      relativeInternalHomQCat WX Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory X.obj Q.obj Q.property WX)) :=
    SSet.QCat.bicategory.homCategory _ _
  let fStar := relativeInternalHomPrecompQCatOfMarking f.hom hfMark Q
  let gStar := relativeInternalHomPrecompQCatOfMarking g.hom hgMark Q
  have hFG : fStar ≫ gStar =
      relativeInternalHomPrecompQCatOfMarking (g.hom ≫ f.hom)
        (fun e he ↦ hfMark _ (hgMark e he)) Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom WY Q.obj).ι).1
    simp [fStar, gStar, relativeInternalHomPrecompQCatOfMarking,
      relativeInternalHomPrecompOfMarking, internalHomPrecomp_comp, Category.assoc]
  have hGF : gStar ≫ fStar =
      relativeInternalHomPrecompQCatOfMarking (f.hom ≫ g.hom)
        (fun e he ↦ hgMark _ (hfMark e he)) Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
    simp [fStar, gStar, relativeInternalHomPrecompQCatOfMarking,
      relativeInternalHomPrecompOfMarking, internalHomPrecomp_comp, Category.assoc]
  have hIdY : relativeInternalHomPrecompQCatOfMarking (WX := WY) (WY := WY)
      (𝟙 Y.obj) (fun _ h ↦ h) Q = 𝟙 _ := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom WY Q.obj).ι).1
    have hid : internalHomPrecomp (𝟙 Y.obj) Q.obj = 𝟙 _ := by
      apply MonoidalClosed.uncurry_injective
      simp [internalHomPrecomp, MonoidalClosed.uncurry_id_eq_ev]
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking, hid]
  have hIdX : relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WX)
      (𝟙 X.obj) (fun _ h ↦ h) Q = 𝟙 _ := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
    have hid : internalHomPrecomp (𝟙 X.obj) Q.obj = 𝟙 _ := by
      apply MonoidalClosed.uncurry_injective
      simp [internalHomPrecomp, MonoidalClosed.uncurry_id_eq_ev]
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking, hid]
  have hUnitIso : (𝟙 _ : relativeInternalHomQCat WY Q.obj _ ⟶ _) ≅ fStar ≫ gStar :=
    (eqToIso hIdY.symm) ≪≫
      (relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
        (f := g.hom ≫ f.hom) (g := 𝟙 Y.obj)
        (fun e he ↦ hfMark _ (hgMark e he)) (fun _ h ↦ h)
        Hcounit (by simpa [hEqvHom] using homotopyOfTwoIso_at_zero eqv.counit)
        (by simpa [hIdY_hom] using homotopyOfTwoIso_at_one eqv.counit)
        (fun y ↦ hWA_eqv _
          (edgeIsEquivalence_of_edge_eq ((homotopyOfTwoIso_pointwise_equiv eqv.counit y).map pY) rfl))
        Q).symm ≪≫
      (eqToIso hFG.symm)
  have hCounitIso : gStar ≫ fStar ≅ (𝟙 _ : relativeInternalHomQCat WX Q.obj _ ⟶ _) :=
    (eqToIso hGF) ≪≫
      (relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
        (f := 𝟙 X.obj) (g := f.hom ≫ g.hom)
        (fun _ h ↦ h) (fun e he ↦ hgMark _ (hfMark e he))
        Hunit (homotopyOfTwoIso_at_zero eqv.unit)
        (by simpa [hEqvHom] using homotopyOfTwoIso_at_one eqv.unit)
        (fun x ↦ hWA_eqv _
          (edgeIsEquivalence_of_edge_eq ((homotopyOfTwoIso_pointwise_equiv eqv.unit x).map pX) rfl))
        Q).symm ≪≫
      (eqToIso hIdX)
  exact isBicategoricalEquivalence_of_twoIsos fStar gStar hUnitIso hCounitIso

/-- **Submarking descent for bicategorical equivalences over a base**:
if `f : X ⟶ Y` is an `IsBicategoricalEquivalence` over `A` (`f.hom ≫ pY = pX`), `W ≤ W_sat`
are edge markings on `A` where `W_sat` is replete and 2-of-3, and every functor `X ⟶ Q`
inverting `pX⁻¹ W` automatically inverts `pX⁻¹ W_sat`, then `f` is an `IsWLocalizationEquivalence`
for the original submarkings `pX⁻¹ W ⟶ pY⁻¹ W`! -/
theorem isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_submarking
    {X Y A : SSet.QCat.{u}} (f : X ⟶ Y) (hfEqv : IsBicategoricalEquivalence f)
    (pX : X.obj ⟶ A.obj) (pY : Y.obj ⟶ A.obj) (hcomm : f.hom ≫ pY = pX)
    (W W_sat : EdgeMarking A.obj)
    (hSub : ∀ e : A.obj _⦋1⦌, W.marked e → W_sat.marked e)
    (hSat_eqv : ∀ e : A.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → W_sat.marked e)
    (hSat_23 : ∀ σ : A.obj _⦋2⦌,
      (W_sat.marked (A.obj.δ 2 σ) → W_sat.marked (A.obj.δ 0 σ) → W_sat.marked (A.obj.δ 1 σ)) ∧
      (W_sat.marked (A.obj.δ 2 σ) → W_sat.marked (A.obj.δ 1 σ) → W_sat.marked (A.obj.δ 0 σ)) ∧
      (W_sat.marked (A.obj.δ 0 σ) → W_sat.marked (A.obj.δ 1 σ) → W_sat.marked (A.obj.δ 2 σ)))
    (hXSat : ∀ (Q : SSet.QCat.{u}) (v : ((ihom X.obj).obj Q.obj) _⦋0⦌),
      (∀ e : X.obj _⦋1⦌, (pullbackEdgeMarkingAlong pX W).marked e →
        EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap X.obj Q.obj v))) →
      (∀ e : X.obj _⦋1⦌, (pullbackEdgeMarkingAlong pX W_sat).marked e →
        EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap X.obj Q.obj v)))) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong pX W)
      (pullbackEdgeMarkingAlong pY W)
      f.hom
      (fun e he ↦ by
        change W.marked ((f.hom ≫ pY).app (op ⦋1⦌) e)
        rwa [hcomm]) := by
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  let _ : SSet.Quasicategory A.obj := A.property
  have hSatLoc := isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_replete
    f hfEqv pX pY hcomm W_sat hSat_eqv hSat_23
  obtain ⟨eqv, hEqvHom⟩ := hfEqv
  let g : Y ⟶ X := eqv.inv
  let Hcounit : (Δ[1] : SSet.{u}) ⊗ Y.obj ⟶ Y.obj := homotopyOfTwoIso eqv.counit
  have hIdY_hom : (𝟙 Y : Y ⟶ Y).hom = 𝟙 Y.obj := rfl
  have hgSatMark : ∀ e : Y.obj _⦋1⦌,
      (pullbackEdgeMarkingAlong pY W_sat).marked e →
      (pullbackEdgeMarkingAlong pX W_sat).marked (g.hom.app (op ⦋1⦌) e) := by
    intro e he
    have hgf : W_sat.marked ((g.hom ≫ f.hom ≫ pY).app (op ⦋1⦌) e) := by
      refine (marked_iff_of_homotopy_twoOfThree W_sat hSat_23
        (f := (g ≫ f).hom ≫ pY) (g := pY) (Hcounit ≫ pY)
        (by rw [← Category.assoc, homotopyOfTwoIso_at_zero, hEqvHom])
        (by rw [← Category.assoc, homotopyOfTwoIso_at_one, hIdY_hom, Category.id_comp])
        (fun y ↦ hSat_eqv _
          (edgeIsEquivalence_of_edge_eq ((homotopyOfTwoIso_pointwise_equiv eqv.counit y).map pY) rfl))
        e).2 he
    change W_sat.marked ((g.hom ≫ pX).app (op ⦋1⦌) e)
    rwa [← hcomm]
  intro Q
  let _ : SSet.Quasicategory Q.obj := Q.property
  have hXeq : relativeInternalHom (pullbackEdgeMarkingAlong pX W) Q.obj =
      relativeInternalHom (pullbackEdgeMarkingAlong pX W_sat) Q.obj := by
    apply le_antisymm
    · intro n s hs j
      exact hXSat Q _ (hs j)
    · intro n s hs j e he
      exact hs j e (hSub _ he)
  have hYeq : relativeInternalHom (pullbackEdgeMarkingAlong pY W) Q.obj =
      relativeInternalHom (pullbackEdgeMarkingAlong pY W_sat) Q.obj := by
    apply le_antisymm
    · intro n s hs j e he
      let H : Y.obj ⟶ Q.obj := internalHomVertexMap Y.obj Q.obj
        (((ihom Y.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ n.unop j).op s)
      have hFH_W : ∀ eX : X.obj _⦋1⦌, (pullbackEdgeMarkingAlong pX W).marked eX →
          EdgeIsEquivalence ((SSet.Edge.mk' eX).map (f.hom ≫ H)) := by
        intro eX heX
        have hY : (pullbackEdgeMarkingAlong pY W).marked (f.hom.app (op ⦋1⦌) eX) := by
          change W.marked ((f.hom ≫ pY).app (op ⦋1⦌) eX); rwa [hcomm]
        have h1 := hs j (f.hom.app (op ⦋1⦌) eX) hY
        exact edgeIsEquivalence_of_edge_eq h1 rfl
      let vX : ((ihom X.obj).obj Q.obj) _⦋0⦌ :=
        SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' (f.hom ≫ H))
      have hvX : internalHomVertexMap X.obj Q.obj vX = f.hom ≫ H := by
        unfold internalHomVertexMap vX
        rw [Equiv.symm_apply_apply]
        simp [MonoidalClosed.curry', MonoidalClosed.uncurry', MonoidalClosed.uncurry_curry]
      have hFH_Sat : ∀ eX : X.obj _⦋1⦌, (pullbackEdgeMarkingAlong pX W_sat).marked eX →
          EdgeIsEquivalence ((SSet.Edge.mk' eX).map (f.hom ≫ H)) := by
        intro eX heX
        have := hXSat Q vX (fun e' he' ↦ by rw [hvX]; exact hFH_W e' he') eX heX
        rwa [hvX] at this
      have hGFH : EdgeIsEquivalence ((SSet.Edge.mk' e).map ((g ≫ f).hom ≫ H)) := by
        have h1 := hFH_Sat (g.hom.app (op ⦋1⦌) e) (hgSatMark e he)
        exact edgeIsEquivalence_of_edge_eq h1 rfl
      exact edgeIsEquivalence_of_edge_eq
        ((marked_iff_of_homotopy_twoOfThree (equivEdgeMarking Q.obj)
          (fun σ ↦ edgeIsEquivalence_twoOfThree σ)
          (f := (g ≫ f).hom ≫ H) (g := H) (Hcounit ≫ H)
          (by rw [← Category.assoc, homotopyOfTwoIso_at_zero, hEqvHom])
          (by rw [← Category.assoc, homotopyOfTwoIso_at_one, hIdY_hom, Category.id_comp])
          (fun y ↦ edgeIsEquivalence_of_edge_eq
            ((homotopyOfTwoIso_pointwise_equiv eqv.counit y).map H) rfl) e).1
          (edgeIsEquivalence_of_edge_eq hGFH rfl)) rfl
    · intro n s hs j e he
      exact hs j e (hSub _ he)
  let isoX : relativeInternalHomQCat (pullbackEdgeMarkingAlong pX W) Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory X.obj Q.obj Q.property _) ≅
      relativeInternalHomQCat (pullbackEdgeMarkingAlong pX W_sat) Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory X.obj Q.obj Q.property _) :=
    { hom := ⟨SSet.Subcomplex.lift (relativeInternalHom (pullbackEdgeMarkingAlong pX W) Q.obj).ι
        (by rw [hXeq]; rintro U _ ⟨x, rfl⟩; exact x.2)⟩
      inv := ⟨SSet.Subcomplex.lift (relativeInternalHom (pullbackEdgeMarkingAlong pX W_sat) Q.obj).ι
        (by rw [← hXeq]; rintro U _ ⟨x, rfl⟩; exact x.2)⟩
      hom_inv_id := by
        apply CategoryTheory.InducedCategory.hom_ext
        apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong pX W) Q.obj).ι).1
        simp
      inv_hom_id := by
        apply CategoryTheory.InducedCategory.hom_ext
        apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong pX W_sat) Q.obj).ι).1
        simp }
  let isoY : relativeInternalHomQCat (pullbackEdgeMarkingAlong pY W) Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory Y.obj Q.obj Q.property _) ≅
      relativeInternalHomQCat (pullbackEdgeMarkingAlong pY W_sat) Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory Y.obj Q.obj Q.property _) :=
    { hom := ⟨SSet.Subcomplex.lift (relativeInternalHom (pullbackEdgeMarkingAlong pY W) Q.obj).ι
        (by rw [hYeq]; rintro U _ ⟨x, rfl⟩; exact x.2)⟩
      inv := ⟨SSet.Subcomplex.lift (relativeInternalHom (pullbackEdgeMarkingAlong pY W_sat) Q.obj).ι
        (by rw [← hYeq]; rintro U _ ⟨x, rfl⟩; exact x.2)⟩
      hom_inv_id := by
        apply CategoryTheory.InducedCategory.hom_ext
        apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong pY W) Q.obj).ι).1
        simp
      inv_hom_id := by
        apply CategoryTheory.InducedCategory.hom_ext
        apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong pY W_sat) Q.obj).ι).1
        simp }
  have hcommQ :
      relativeInternalHomPrecompQCatOfMarking f.hom
        (fun e he ↦ by change W.marked ((f.hom ≫ pY).app (op ⦋1⦌) e); rwa [hcomm]) Q ≫
        isoX.hom =
      isoY.hom ≫
        relativeInternalHomPrecompQCatOfMarking f.hom
          (fun e he ↦ by change W_sat.marked ((f.hom ≫ pY).app (op ⦋1⦌) e); rwa [hcomm]) Q := by
    apply CategoryTheory.InducedCategory.hom_ext
    apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong pX W_sat) Q.obj).ι).1
    simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking, isoX, isoY,
      Category.assoc]
  have hEq :
      relativeInternalHomPrecompQCatOfMarking f.hom
        (fun e he ↦ by change W.marked ((f.hom ≫ pY).app (op ⦋1⦌) e); rwa [hcomm]) Q =
      isoY.hom ≫
        relativeInternalHomPrecompQCatOfMarking f.hom
          (fun e he ↦ by change W_sat.marked ((f.hom ≫ pY).app (op ⦋1⦌) e); rwa [hcomm]) Q ≫
        isoX.inv := by
    rw [← Category.assoc, ← hcommQ, Category.assoc, isoX.hom_inv_id, Category.comp_id]
  rw [hEq]
  have hIsoY : IsBicategoricalEquivalence isoY.hom :=
    ⟨{ hom := isoY.hom, inv := isoY.inv, unit := eqToIso isoY.hom_inv_id.symm,
       counit := eqToIso isoY.inv_hom_id }, rfl⟩
  have hIsoX : IsBicategoricalEquivalence isoX.inv :=
    ⟨{ hom := isoX.inv, inv := isoX.hom, unit := eqToIso isoX.inv_hom_id.symm,
       counit := eqToIso isoX.hom_inv_id }, rfl⟩
  exact hIsoY.comp ((hSatLoc Q).comp hIsoX)

end RepleteSubcomplexAndSaturatedMarking

/-! ## Section 2: Under-Slice Left-Roof Isofibration & Base-Change Equivalence -/

section UnderSliceLeftRoofFibration

local instance ulrfPullbackCornerIndexCategory : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

/-- Left-vertex evaluation `ev_left : rightRoofQCat A W ⟶ A.obj` on a right roof
`(x → y' ←w y) ↦ x`. -/
noncomputable def rightRoofEvalLeft (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (rightRoofQCat A W).obj ⟶ A.obj :=
  (rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj

/-- Right-vertex evaluation `ev_right : rightRoofQCat A W ⟶ A.obj` on a right roof
`(x → y' ←w y) ↦ y`. -/
noncomputable def rightRoofEvalRight (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (rightRoofQCat A W).obj ⟶ A.obj :=
  (rightRoofQCatIncl A W).hom ≫
    internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
    internalHomEdgeEval₀ A.obj

lemma arrowToRightRoof_comp_evalRight (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (arrowToRightRoof A W).hom ≫ rightRoofEvalRight A W = internalHomEdgeEval₁ A.obj := by
  unfold rightRoofEvalRight
  rw [← Category.assoc, ← Category.assoc]
  have hcomp : (arrowToRightRoof A W).hom ≫ (rightRoofQCatIncl A W).hom =
      internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj := by
    simp [arrowToRightRoof, rightRoofQCatIncl, fullSubQCatIncl]
  rw [hcomp]
  change (internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj ≫
    internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj) ≫ internalHomEdgeEval₀ A.obj = _
  rw [internalHomPrecomp_comp]
  have hret : pullbackCornerRightInclusion.{u} ≫ pullbackCornerLeftRetract.{u} =
      SSet.const stdSimplex1Vertex1 := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
  rw [hret]
  rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval]
  rfl

/-- The right-endpoint evaluation `underSliceLeftRoof A W x ⟶ A.obj` sending `(x → y' ←w y)`
to `y`. -/
noncomputable def underSliceLeftRoofRightEval (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A W x ⟶ A.obj :=
  pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫ rightRoofEvalRight A W

lemma edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    edgeSourceFiberToUnderSliceLeftRoof A W x ≫ underSliceLeftRoofRightEval A W x =
      edgeSourceFiberTarget A.obj x := by
  unfold underSliceLeftRoofRightEval edgeSourceFiberToUnderSliceLeftRoof edgeSourceFiberTarget
  rw [← Category.assoc]
  erw [pullback.lift_snd]
  rw [Category.assoc, arrowToRightRoof_comp_evalRight]

/-- The discrete two-vertex subcomplex `{left, right} ⊆ PullbackCornerShape`. -/
private def pullbackCornerLRSubcomplex : SSet.Subcomplex PullbackCornerShape.{u} where
  obj U := { s : PullbackCornerShape.{u}.obj U |
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingCospan.left) ∨
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingCospan.right) }
  map f s hs := by
    rcases hs with hL | hR
    · exact Or.inl (fun j ↦ hL _)
    · exact Or.inr (fun j ↦ hR _)

/-- Every simplex in `PullbackCornerShape` whose vertices all lie in `{left, right}` is either
constantly `left` or constantly `right`. -/
private noncomputable def pullbackCornerLR_hom_iso (L : SSet.{u}) :
    ((ihom (pullbackCornerLRSubcomplex.{u} : SSet.{u})).obj L) ≅ L ⊗ L := by
  let vL : (pullbackCornerLRSubcomplex.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left),
      Or.inl (fun j ↦ by fin_cases j; rfl)⟩
  let vR : (pullbackCornerLRSubcomplex.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right),
      Or.inr (fun j ↦ by fin_cases j; rfl)⟩
  let toProd : ((ihom (pullbackCornerLRSubcomplex.{u} : SSet.{u})).obj L) ⟶ L ⊗ L :=
    CartesianMonoidalCategory.lift
      (internalHomEvaluationAtVertex (pullbackCornerLRSubcomplex.{u} : SSet.{u}) L vL)
      (internalHomEvaluationAtVertex (pullbackCornerLRSubcomplex.{u} : SSet.{u}) L vR)
  let fromProdRaw : (pullbackCornerLRSubcomplex.{u} : SSet.{u}) ⊗ (L ⊗ L) ⟶ L :=
    { app := fun U ↦ TypeCat.ofHom fun (p : ((pullbackCornerLRSubcomplex.{u} : SSet.{u}) ⊗ (L ⊗ L)).obj U) ↦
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
  let fromProd : L ⊗ L ⟶ ((ihom (pullbackCornerLRSubcomplex.{u} : SSet.{u})).obj L) :=
    MonoidalClosed.curry fromProdRaw
  refine {
    hom := toProd
    inv := fromProd
    hom_inv_id := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_id_eq_ev]
      change ((pullbackCornerLRSubcomplex.{u} : SSet.{u}) ◁ toProd) ≫ fromProdRaw =
        (ihom.ev (pullbackCornerLRSubcomplex.{u} : SSet.{u})).app L
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, f⟩
      rcases hs with hL | hR
      · have h0 : s.obj 0 = ULift.up WalkingCospan.left := hL 0
        have hs_eq : (⟨s, Or.inl hL⟩ : (pullbackCornerLRSubcomplex.{u} : SSet.{u}).obj U) =
            (pullbackCornerLRSubcomplex.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vL := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hL i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingCospan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]
        rfl
      · have h0 : s.obj 0 ≠ ULift.up WalkingCospan.left := by rw [hR 0]; intro h; cases h
        have hs_eq : (⟨s, Or.inr hR⟩ : (pullbackCornerLRSubcomplex.{u} : SSet.{u}).obj U) =
            (pullbackCornerLRSubcomplex.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vR := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hR i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingCospan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]
        rfl
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
        change ((fromProd ≫ internalHomEvaluationAtVertex _ L vL).app U (a, b)) = a
        have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vL =
            (λ_ (L ⊗ L)).inv ≫
              ((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ (L ⊗ L)) ≫
              fromProdRaw := by
          unfold fromProd internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
            MonoidalCategory.tensorHom_id]
          have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
              ((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ _) =
            ((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ (L ⊗ L)) ≫
              ((pullbackCornerLRSubcomplex.{u} : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
            simp only [MonoidalCategory.whisker_exchange]
          rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        rw [hev]
        have h0 : (((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL).app U
            (PUnit.unit)).1.obj 0 = ULift.up WalkingCospan.left := rfl
        change (if (((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL).app U
            (PUnit.unit)).1.obj 0 = ULift.up WalkingCospan.left then a else b) = a
        simp only [h0, ↓reduceIte]
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
        change ((fromProd ≫ internalHomEvaluationAtVertex _ L vR).app U (a, b)) = b
        have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vR =
            (λ_ (L ⊗ L)).inv ≫
              ((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ (L ⊗ L)) ≫
              fromProdRaw := by
          unfold fromProd internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
            MonoidalCategory.tensorHom_id]
          have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
              ((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ _) =
            ((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ (L ⊗ L)) ≫
              ((pullbackCornerLRSubcomplex.{u} : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
            simp only [MonoidalCategory.whisker_exchange]
          rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        rw [hev]
        have h0 : (((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR).app U
            (PUnit.unit)).1.obj 0 ≠ ULift.up WalkingCospan.left := by intro h; cases h
        change (if (((pullbackCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR).app U
            (PUnit.unit)).1.obj 0 = ULift.up WalkingCospan.left then a else b) = b
        simp only [h0, ↓reduceIte] }

/-- For any quasicategory `L`, the joint endpoint evaluation
`(ev_left, ev_right) : rightRoofQCat L (equivEdgeMarking L.obj) ⟶ L.obj ⊗ L.obj`
is a `QCatIsofibration`. -/
theorem rightRoof_leftRightEval_qcatIsofibration (L : SSet.QCat.{u}) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift
        (rightRoofEvalLeft L (equivEdgeMarking L.obj))
        (rightRoofEvalRight L (equivEdgeMarking L.obj))) := by
  have : SSet.Quasicategory ((ihom PullbackCornerShape.{u}).obj L.obj) := quasicategory_ihom
  let pAmb : ((ihom PullbackCornerShape.{u}).obj L.obj) ⟶ L.obj ⊗ L.obj :=
    CartesianMonoidalCategory.lift
      (internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj ≫ internalHomEdgeEval₀ L.obj)
      (internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₀ L.obj)
  have hpAmb : QCatIsofibration pAmb := by
    let eLR := pullbackCornerLR_hom_iso L.obj
    have hfac : pAmb = internalHomPrecomp pullbackCornerLRSubcomplex.{u}.ι L.obj ≫ eLR.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pAmb, eLR, pullbackCornerLR_hom_iso, CartesianMonoidalCategory.lift_fst,
          Category.assoc, internalHomEdgeEval₀, internalHomPrecomp_comp_eval]
        congr 1
      · simp only [pAmb, eLR, pullbackCornerLR_hom_iso, CartesianMonoidalCategory.lift_snd,
          Category.assoc, internalHomEdgeEval₀, internalHomPrecomp_comp_eval]
        congr 1
    rw [hfac]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction pullbackCornerLRSubcomplex.{u}.ι L)
      (qcatIsofibration_of_isIso eLR.hom)
  have hRep : ∀ {x y : ((ihom PullbackCornerShape.{u}).obj L.obj) _⦋0⦌}
      (e : SSet.Edge x y), EdgeIsEquivalence e →
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PullbackCornerShape.{u} L.obj x).app (op ⦋1⦌)
          (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) →
       EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PullbackCornerShape.{u} L.obj y).app (op ⦋1⦌)
          (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) := by
    intro x y e he
    let eArr := e.map (internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj)
    have heArr : EdgeIsEquivalence eArr := he.map _
    have hiff := edgeIsEquivalence_of_arrowEquivalence eArr heArr
    have hsrc : (internalHomVertexMap PullbackCornerShape.{u} L.obj x).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) x)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} L.obj x).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    have htgt : (internalHomVertexMap PullbackCornerShape.{u} L.obj y).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) y)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} L.obj y).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    rw [hsrc, htgt]
    exact hiff
  have hcompEq :
      CartesianMonoidalCategory.lift
        (rightRoofEvalLeft L (equivEdgeMarking L.obj))
        (rightRoofEvalRight L (equivEdgeMarking L.obj)) =
      (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫ pAmb := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [hcompEq]
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun e he hx ↦ hRep e he hx)

/-- For any quasicategory `L`, left-endpoint evaluation
`rightRoofEvalLeft L (equivEdgeMarking L.obj) : rightRoofQCat L (equivEdgeMarking L.obj) ⟶ L.obj`
is a `QCatIsofibration`. -/
theorem rightRoofEvalLeft_qcatIsofibration (L : SSet.QCat.{u}) :
    QCatIsofibration (rightRoofEvalLeft L (equivEdgeMarking L.obj)) := by
  have : SSet.Quasicategory ((ihom PullbackCornerShape.{u}).obj L.obj) := quasicategory_ihom
  let vLeft : (𝟙_ SSet.{u}) ⟶ PullbackCornerShape.{u} :=
    PullbackCornerShape.{u}.unitHomEquiv.symm
      (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left))
  have : Mono vLeft := mono_of_domain_unit' vLeft
  have hpAmb : QCatIsofibration
      (internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj ≫ internalHomEdgeEval₀ L.obj) := by
    have hfac : internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj ≫ internalHomEdgeEval₀ L.obj =
        (functorQCatRestriction vLeft L).hom ≫ (functorQCatUnitIso L).hom.hom := by
      rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval,
        ← internalHomEvaluationAtVertex_eq_precomp_unitIso L]
      congr 1
    rw [hfac]
    exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction vLeft L)
      (qcatIsofibration_of_isIso (functorQCatUnitIso L).hom.hom)
  have hRep : ∀ {x y : ((ihom PullbackCornerShape.{u}).obj L.obj) _⦋0⦌}
      (e : SSet.Edge x y), EdgeIsEquivalence e →
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PullbackCornerShape.{u} L.obj x).app (op ⦋1⦌)
          (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) →
       EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PullbackCornerShape.{u} L.obj y).app (op ⦋1⦌)
          (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) := by
    intro x y e he
    let eArr := e.map (internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj)
    have heArr : EdgeIsEquivalence eArr := he.map _
    have hiff := edgeIsEquivalence_of_arrowEquivalence eArr heArr
    have hsrc : (internalHomVertexMap PullbackCornerShape.{u} L.obj x).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) x)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} L.obj x).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    have htgt : (internalHomVertexMap PullbackCornerShape.{u} L.obj y).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) y)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} L.obj y).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    rw [hsrc, htgt]
    exact hiff
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun e he hx ↦ hRep e he hx)

/-- **Unconditional `QCatIsofibration` for `underSliceLeftRoofRightEval` at `equivEdgeMarking`**:
for any quasicategory `L` and vertex `x : L.obj _⦋0⦌`, the right-endpoint evaluation
`underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x :
  underSliceLeftRoof L (equivEdgeMarking L.obj) x ⟶ L.obj`
is a `QCatIsofibration`. -/
theorem underSliceLeftRoofRightEval_qcatIsofibration (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    QCatIsofibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) := by
  let evLR := CartesianMonoidalCategory.lift
    (rightRoofEvalLeft L (equivEdgeMarking L.obj))
    (rightRoofEvalRight L (equivEdgeMarking L.obj))
  let inclX : L.obj ⟶ L.obj ⊗ L.obj :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 L.obj)
  let pSnd := pullback.snd (endpointVertex L.obj x) (rightRoofEvalLeft L (equivEdgeMarking L.obj))
  have hpb : IsPullback
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x)
      pSnd inclX evLR := by
    let c : PullbackCone inclX evLR :=
      PullbackCone.mk (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) pSnd (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_fst]
          change _ = pSnd ≫ rightRoofEvalLeft L (equivEdgeMarking L.obj)
          rw [← pullback.condition]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
        · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_snd,
            Category.comp_id]; rfl)
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' c fun s ↦ ?_)
    have hsL : s.snd ≫ rightRoofEvalLeft L (equivEdgeMarking L.obj) =
        SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex L.obj x := by
      have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst L.obj L.obj) s.condition
      simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_fst] at h1
      rw [← h1]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
    refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd hsL.symm, ?_, ?_, ?_⟩
    · have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd L.obj L.obj) s.condition
      simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_snd,
        Category.comp_id] at h2
      change pullback.lift _ _ _ ≫ (pSnd ≫ rightRoofEvalRight L (equivEdgeMarking L.obj)) = s.fst
      rw [← Category.assoc, pullback.lift_snd, ← h2]
    · change pullback.lift _ _ _ ≫ pSnd = s.snd
      exact pullback.lift_snd _ _ _
    · intro m hm₁ hm₂
      exact pullback.hom_ext (k := m)
        (l := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd hsL.symm)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [pullback.lift_snd]; exact hm₂)
  exact qcatIsofibration_of_isPullback hpb (rightRoof_leftRightEval_qcatIsofibration L)

/-- For any quasicategory `L`, `arrowToRightRoof L (equivEdgeMarking L.obj)` is an
`IsBicategoricalEquivalence`. -/
theorem arrowToRightRoof_equivMarking_isBicategoricalEquivalence (L : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (arrowToRightRoof L (equivEdgeMarking L.obj)) := by
  refine (isBicategoricalEquivalence_of_equivHomotopyRetract
    (arrowToRightRoof L (equivEdgeMarking L.obj))
    (rightRoofToArrow L (equivEdgeMarking L.obj))
    (arrowToRightRoof_comp_rightRoofToArrow L (equivEdgeMarking L.obj))
    (Or.inl ⟨rightRoofHomotopy L (equivEdgeMarking L.obj),
      rightRoofHomotopy_at_zero L (equivEdgeMarking L.obj),
      rightRoofHomotopy_at_one L (equivEdgeMarking L.obj),
      fun y ↦ ?_⟩)).1
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory ((ihom PullbackCornerShape.{u}).obj L.obj) := quasicategory_ihom
  have hmark := rightRoofHomotopy_marked L (equivEdgeMarking L.obj) y
  let e : SSet.Edge _ _ :=
    SSet.Edge.mk' ((rightRoofHomotopy L (equivEdgeMarking L.obj)).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        (rightRoofQCat L (equivEdgeMarking L.obj)).obj.map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y))
  let eAmb : SSet.Edge _ _ := e.map (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom
  have heAmb : EdgeIsEquivalence eAmb :=
    internalHomPointwiseEquivalence_general
      (K := PullbackCornerShape.{u}) (Q := L) eAmb (fun k ↦ hmark k)
  have _ : (SSet.hoFunctor.map (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor.Full :=
    fullSubcomplexOnVertices_hoFunctor_full ((ihom PullbackCornerShape.{u}).obj L.obj) _
  have _ : (SSet.hoFunctor.map (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor.Faithful :=
    fullSubcomplexOnVertices_hoFunctor_faithful ((ihom PullbackCornerShape.{u}).obj L.obj) _
  have : IsIso ((SSet.hoFunctor.map (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor.map
      (edgeHomotopyClass e)) := heAmb
  exact isIso_of_reflects_iso (edgeHomotopyClass e)
    (SSet.hoFunctor.map (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor

/-- **Unconditional bicategorical equivalence `L_{x/} ⟶ underSliceLeftRoof L Equiv x`**:
pulling back `arrowToRightRoof L (equivEdgeMarking L.obj)` along `endpointVertex L.obj x`
gives an `IsBicategoricalEquivalence` between `edgeSourceFiber L.obj x` and
`underSliceLeftRoof L (equivEdgeMarking L.obj) x`. -/
theorem edgeSourceFiberToUnderSliceLeftRoof_equivMarking_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    letI : SSet.Quasicategory (edgeSourceFiber L.obj x) :=
      quasicategory_of_pullback_right_qcatIsofibration
        (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj)
        (qcatIsofibration_qcatArrowDom L)
    letI : SSet.Quasicategory (underSliceLeftRoof L (equivEdgeMarking L.obj) x) :=
      quasicategory_of_pullback_right_qcatIsofibration
        (endpointVertex L.obj x) (rightRoofEvalLeft L (equivEdgeMarking L.obj))
        (rightRoofEvalLeft_qcatIsofibration L)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) x) :
        (⟨edgeSourceFiber L.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨underSliceLeftRoof L (equivEdgeMarking L.obj) x, inferInstance⟩) := by
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj L.obj) := quasicategory_ihom
  let : SSet.Quasicategory (rightRoofQCat L (equivEdgeMarking L.obj)).obj :=
    (rightRoofQCat L (equivEdgeMarking L.obj)).property
  have hpb₁ : IsPullback
      (pullback.fst (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj))
      (pullback.snd (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj))
      (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj) :=
    IsPullback.of_hasPullback _ _
  have hpb₂ : IsPullback
      (pullback.fst (endpointVertex L.obj x) (rightRoofEvalLeft L (equivEdgeMarking L.obj)))
      (pullback.snd (endpointVertex L.obj x) (rightRoofEvalLeft L (equivEdgeMarking L.obj)))
      (endpointVertex L.obj x) (rightRoofEvalLeft L (equivEdgeMarking L.obj)) :=
    IsPullback.of_hasPullback _ _
  have hcomm : (arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
      rightRoofEvalLeft L (equivEdgeMarking L.obj) = internalHomEdgeEval₀ L.obj := by
    unfold rightRoofEvalLeft
    rw [← Category.assoc,
      show (arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
          (rightRoofToArrow L (equivEdgeMarking L.obj)).hom = 𝟙 _ from
        congrArg (·.hom) (arrowToRightRoof_comp_rightRoofToArrow L (equivEdgeMarking L.obj)),
      Category.id_comp]
  have hPull := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpb₁ hpb₂
    (qcatIsofibration_qcatArrowDom L)
    (rightRoofEvalLeft_qcatIsofibration L)
    (arrowToRightRoof L (equivEdgeMarking L.obj)).hom
    hcomm
    (arrowToRightRoof_equivMarking_isBicategoricalEquivalence L)
  have hMapEq : hpb₂.lift
      (pullback.fst (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj))
      (pullback.snd (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj) ≫
        (arrowToRightRoof L (equivEdgeMarking L.obj)).hom)
      (by rw [Category.assoc, hcomm]; exact pullback.condition) =
      edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) x := by
    apply pullback.hom_ext
    · erw [hpb₂.lift_fst]; erw [pullback.lift_fst]
    · erw [hpb₂.lift_snd]; erw [pullback.lift_snd]; rfl
  simpa [hMapEq] using hPull

end UnderSliceLeftRoofFibration

/-! ## Section 3: Exact Base-Change Reduction of Under-Slice Gap 1 -/

section UnderSliceGap1ExactReduction

local instance ulrfGap1PullbackCornerIndexCategory : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

/-- The pulled-back left-roof under-slice over `A` along `ell : A ⟶ L`:
`A ×_L underSliceLeftRoof L (equivEdgeMarking L.obj) (ell x)`. -/
abbrev underSliceLeftRoofPullback {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  pullback ell.hom
    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))

/-- The pulled-back marking `p₁⁻¹ W` on `underSliceLeftRoofPullback ell x`. -/
abbrev underSliceLeftRoofPullbackMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    EdgeMarking (underSliceLeftRoofPullback ell x) :=
  pullbackEdgeMarkingAlong
    (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) W

/-- The comparison map
`A ×_L L_{ell x/} ⟶ A ×_L underSliceLeftRoof L Equiv (ell x)` over `A`,
induced by `edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) (ell x)`. -/
noncomputable def underSliceTargetPullbackToLeftRoofPullback {A L : SSet.QCat.{u}}
    (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ⟶
      underSliceLeftRoofPullback ell x :=
  pullback.lift
    (pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
    (pullback.snd ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
      edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    (by
      rw [Category.assoc, edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval]
      exact pullback.condition)

private lemma internalHomVertexMap_postcomp {K A L : SSet.{u}} (f : A ⟶ L)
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

private lemma ihom_map_comp_eval {K A L : SSet.{u}} (f : A ⟶ L) (k : K _⦋0⦌) :
    (ihom K).map f ≫ internalHomEvaluationAtVertex K L k =
      internalHomEvaluationAtVertex K A k ≫ f := by
  unfold internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality]
  simp only [Category.assoc, MonoidalCategory.tensorHom_id]
  rw [MonoidalCategory.whisker_exchange_assoc,
    show K ◁ (ihom K).map f ≫ (ihom.ev K).app L = (ihom.ev K).app A ≫ f from
      (ihom.ev K).naturality f]

private lemma ihom_map_comp_precomp {K₁ K₂ A L : SSet.{u}} (i : K₁ ⟶ K₂) (f : A ⟶ L) :
    (ihom K₂).map f ≫ internalHomPrecomp i L = internalHomPrecomp i A ≫ (ihom K₁).map f :=
  ((MonoidalClosed.pre i).naturality f).symm

/-- If `sndX : X ⟶ E` is a `WX`-localization (`MappingQuasicategoryLocalizationProperty WX sndX`),
then any functor `G : X ⟶ Q` inverting `WX` automatically inverts every edge `e` of `X` whose
image `sndX(e)` is an `EdgeIsEquivalence` in `E`. -/
lemma mappingLocalization_inverts_reflected_equivalences
    {X E : SSet.QCat.{u}} {WX : EdgeMarking X.obj} {sndX : X ⟶ E}
    (hLoc : MappingQuasicategoryLocalizationProperty WX sndX)
    (Q : SSet.QCat.{u}) (v : ((ihom X.obj).obj Q.obj) _⦋0⦌)
    (hv : ∀ e : X.obj _⦋1⦌, WX.marked e →
      EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap X.obj Q.obj v)))
    (e : X.obj _⦋1⦌) (he : EdgeIsEquivalence ((SSet.Edge.mk' e).map sndX.hom)) :
    EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap X.obj Q.obj v)) := by
  let : SSet.Quasicategory X.obj := X.property
  let : SSet.Quasicategory E.obj := E.property
  let : SSet.Quasicategory Q.obj := Q.property
  let : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
  let : SSet.Quasicategory ((ihom E.obj).obj Q.obj) := quasicategory_ihom
  let : SSet.Quasicategory (relativeInternalHom WX Q.obj) :=
    @relativeInternalHom_quasicategory_of_quasicategory X.obj Q.obj Q.property WX
  have hCan := mappingLocalization_canonical_isBicategoricalEquivalence hLoc Q
  have _ : (SSet.hoFunctor.map
      (internalHomPrecompToRelative WX sndX.hom Q.obj hLoc.inverts)).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hCan
  let vRel : (relativeInternalHom WX Q.obj) _⦋0⦌ :=
    ⟨v, fun j ↦ by
      have hj : ((ihom X.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ j).op v = v := by
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ j = 𝟙 ⦋0⦌ := by
          ext k; fin_cases k; fin_cases j; rfl
        simp [hconst]
      rw [hj]; exact hv⟩
  let vObj := SSet.HomotopyCategory.objEquiv.symm vRel
  let F := (SSet.hoFunctor.map
    (internalHomPrecompToRelative WX sndX.hom Q.obj hLoc.inverts)).toFunctor
  let wObj := F.objPreimage vObj
  let wIso : F.obj wObj ≅ vObj := F.objObjPreimageIso vObj
  let w : ((ihom E.obj).obj Q.obj) _⦋0⦌ := SSet.HomotopyCategory.objEquiv wObj
  let G' : E ⟶ Q := ObjectProperty.homMk (internalHomVertexMap E.obj Q.obj w)
  let G : X ⟶ Q := ObjectProperty.homMk (internalHomVertexMap X.obj Q.obj v)
  let : Category (X ⟶ Q) := SSet.QCat.bicategory.homCategory X Q
  let ιF := (SSet.hoFunctor.map (relativeInternalHom WX Q.obj).ι).toFunctor
  let ambIso : ιF.obj (F.obj wObj) ≅ ιF.obj vObj := ιF.mapIso wIso
  have hSrc : ιF.obj (F.obj wObj) =
      SSet.HomotopyCategory.objEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' (sndX ≫ G').hom)) := by
    change SSet.HomotopyCategory.objEquiv.symm
      ((internalHomPrecompToRelative WX sndX.hom Q.obj hLoc.inverts ≫
        (relativeInternalHom WX Q.obj).ι).app (op ⦋0⦌) w) = _
    rw [internalHomPrecompToRelative_comp_inclusion]
    congr 1
    apply internalHomVertexMap_injective
    rw [internalHomVertexMap_internalHomPrecomp]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply]
    simp [MonoidalClosed.curry', MonoidalClosed.uncurry', MonoidalClosed.uncurry_curry, G']
    rfl
  have hTgt : ιF.obj vObj =
      SSet.HomotopyCategory.objEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' G.hom)) := by
    change SSet.HomotopyCategory.objEquiv.symm v = _
    congr 1
    apply internalHomVertexMap_injective
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply]
    simp [MonoidalClosed.curry', MonoidalClosed.uncurry', MonoidalClosed.uncurry_curry, G]
    rfl
  let isoHom :
      SSet.HomotopyCategory.objEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' (sndX ≫ G').hom)) ≅
      SSet.HomotopyCategory.objEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Q.obj) (MonoidalClosed.curry' G.hom)) :=
    (eqToIso hSrc.symm) ≪≫ ambIso ≪≫ (eqToIso hTgt)
  let twoIso : (sndX ≫ G' : X ⟶ Q) ≅ G :=
    { hom := CategoryTheory.CatEnrichedOrdinary.Hom.mk isoHom.hom
      inv := CategoryTheory.CatEnrichedOrdinary.Hom.mk isoHom.inv
      hom_inv_id := by
        apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
        exact isoHom.hom_inv_id
      inv_hom_id := by
        apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
        exact isoHom.inv_hom_id }
  have hSndG' : EdgeIsEquivalence ((SSet.Edge.mk' e).map (sndX ≫ G').hom) :=
    edgeIsEquivalence_of_edge_eq (he.map G'.hom) rfl
  exact edgeIsEquivalence_of_edge_eq
    ((marked_iff_of_homotopy_twoOfThree (equivEdgeMarking Q.obj)
      (fun σ ↦ edgeIsEquivalence_twoOfThree σ)
      (f := (sndX ≫ G').hom) (g := G.hom) (homotopyOfTwoIso twoIso)
      (homotopyOfTwoIso_at_zero twoIso) (homotopyOfTwoIso_at_one twoIso)
      (fun x₀ ↦ homotopyOfTwoIso_pointwise_equiv twoIso x₀) e).1
      (edgeIsEquivalence_of_edge_eq hSndG' rfl)) rfl

/-- Induced map on right-roof quasicategories `rightRoofQCat A W ⟶ rightRoofQCat L Equiv`
when `ell : A ⟶ L` sends `W`-marked edges to equivalences in `L`. -/
noncomputable def rightRoofMapOfInverts {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom)) :
    (rightRoofQCat A W).obj ⟶ (rightRoofQCat L (equivEdgeMarking L.obj)).obj :=
  SSet.Subcomplex.lift
    ((rightRoofQCatIncl A W).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom)
    (by
      intro U s ⟨t, ht⟩
      rw [← ht]
      intro j
      have hj := t.2 j
      have hnat : ((ihom PullbackCornerShape.{u}).obj L.obj).map
          (SimplexCategory.const ⦋0⦌ U.unop j).op
          (((ihom PullbackCornerShape.{u}).map ell.hom).app U t.1) =
          (((ihom PullbackCornerShape.{u}).map ell.hom).app (op ⦋0⦌)
            (((ihom PullbackCornerShape.{u}).obj A.obj).map
              (SimplexCategory.const ⦋0⦌ U.unop j).op t.1)) :=
        (NatTrans.naturality_apply ((ihom PullbackCornerShape.{u}).map ell.hom)
          (SimplexCategory.const ⦋0⦌ U.unop j).op t.1).symm
      change EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PullbackCornerShape.{u} L.obj
          (((ihom PullbackCornerShape.{u}).obj L.obj).map
            (SimplexCategory.const ⦋0⦌ U.unop j).op
            (((ihom PullbackCornerShape.{u}).map ell.hom).app U t.1))).app (op ⦋1⦌) _))
      rw [hnat, internalHomVertexMap_postcomp]
      exact edgeIsEquivalence_of_edge_eq (hInv _ hj) rfl)

/-- Induced map on left-roof under-slices `underSliceLeftRoof A W x ⟶ underSliceLeftRoof L Equiv (ell x)`
when `ell` sends `W`-marked edges to equivalences in `L`. -/
noncomputable def underSliceLeftRoofMap {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A W x ⟶
      underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x) :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) (rightRoofEvalLeft A W))
    (pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫
      rightRoofMapOfInverts ell W hInv)
    (by
      have hcommL : rightRoofMapOfInverts ell W hInv ≫
          rightRoofEvalLeft L (equivEdgeMarking L.obj) =
          rightRoofEvalLeft A W ≫ ell.hom := by
        unfold rightRoofEvalLeft rightRoofToArrow
        change (rightRoofMapOfInverts ell W hInv ≫ (rightRoofQCatIncl L _).hom) ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj ≫ internalHomEdgeEval₀ L.obj =
          (rightRoofQCatIncl A W).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj ≫
            ell.hom
        have hlif : rightRoofMapOfInverts ell W hInv ≫ (rightRoofQCatIncl L _).hom =
            (rightRoofQCatIncl A W).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom := by
          simp [rightRoofMapOfInverts, rightRoofQCatIncl, fullSubQCatIncl]
        rw [hlif]
        change ((rightRoofQCatIncl A W).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom) ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj ≫ internalHomEdgeEval₀ L.obj = _
        rw [Category.assoc]
        exact congrArg ((rightRoofQCatIncl A W).hom ≫ ·) (by
          unfold internalHomEdgeEval₀
          rw [← Category.assoc, ihom_map_comp_precomp, Category.assoc, ihom_map_comp_eval])
      change pullback.fst _ _ ≫ _ =
        pullback.snd _ _ ≫ rightRoofMapOfInverts ell W hInv ≫
          rightRoofEvalLeft L (equivEdgeMarking L.obj)
      rw [hcommL, ← Category.assoc, ← pullback.condition, Category.assoc]
      congr 1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
      exact (NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x).symm)

/-- The canonical comparison map
`underSliceLeftRoof A W x ⟶ A ×_L underSliceLeftRoof L Equiv (ell x)` over `A`. -/
noncomputable def underSliceLeftRoofToRightPullback {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A W x ⟶ underSliceLeftRoofPullback ell x :=
  pullback.lift
    (underSliceLeftRoofRightEval A W x)
    (underSliceLeftRoofMap ell W hInv x)
    (by
      unfold underSliceLeftRoofMap underSliceLeftRoofRightEval
      rw [Category.assoc]
      erw [pullback.lift_snd_assoc]
      have hcommR : rightRoofMapOfInverts ell W hInv ≫
          rightRoofEvalRight L (equivEdgeMarking L.obj) =
          rightRoofEvalRight A W ≫ ell.hom := by
        unfold rightRoofEvalRight
        have hlif : rightRoofMapOfInverts ell W hInv ≫ (rightRoofQCatIncl L _).hom =
            (rightRoofQCatIncl A W).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom := by
          simp [rightRoofMapOfInverts, rightRoofQCatIncl, fullSubQCatIncl]
        rw [← Category.assoc, hlif]
        change ((rightRoofQCatIncl A W).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom) ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₀ L.obj = _
        rw [Category.assoc, Category.assoc, Category.assoc]
        exact congrArg ((rightRoofQCatIncl A W).hom ≫ ·) (by
          unfold internalHomEdgeEval₀
          rw [← Category.assoc, ihom_map_comp_precomp, Category.assoc, ihom_map_comp_eval])
      rw [Category.assoc, hcommR])

lemma underSliceLeftRoofToRightPullback_preservesMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (e : (underSliceLeftRoof A W x) _⦋1⦌)
    (he : (underSliceLeftRoofMarking A W x).marked e) :
    (underSliceLeftRoofPullbackMarking ell W x).marked
      ((underSliceLeftRoofToRightPullback ell W hInv x).app (op ⦋1⦌) e) := by
  change W.marked ((underSliceLeftRoofToRightPullback ell W hInv x ≫
    pullback.fst ell.hom _).app (op ⦋1⦌) e)
  simp only [underSliceLeftRoofToRightPullback, pullback.lift_fst]
  have hright : rightRoofEvalRight A W =
      (rightRoofQCatIncl A W).hom ≫
        internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right)) := by
    unfold rightRoofEvalRight internalHomEdgeEval₀
    rw [internalHomPrecomp_comp_eval]
    rfl
  change W.marked (((pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W) ≫
      rightRoofEvalRight A W).app (op ⦋1⦌)) e)
  rw [hright]
  exact he (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))

lemma underSlice_gap1_square_comm {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    edgeSourceFiberToTargetPullback ell.hom x ≫
      underSliceTargetPullbackToLeftRoofPullback ell x =
    edgeSourceFiberToUnderSliceLeftRoof A W x ≫
      underSliceLeftRoofToRightPullback ell W hInv x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, underSliceTargetPullbackToLeftRoofPullback,
      underSliceLeftRoofToRightPullback, pullback.lift_fst, edgeSourceFiberToTargetPullback]
    exact (edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval A W x).symm
  · simp only [Category.assoc, underSliceTargetPullbackToLeftRoofPullback,
      underSliceLeftRoofToRightPullback, pullback.lift_snd, edgeSourceFiberToTargetPullback]
    apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · simp only [Category.assoc, edgeSourceFiberToUnderSliceLeftRoof, underSliceLeftRoofMap,
        pullback.lift_snd, edgeSourceFiberMap, edgeSourceFiberToHom]
      have : Mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom).1
      have h1 : rightRoofMapOfInverts ell W hInv ≫ (rightRoofQCatIncl L _).hom =
          (rightRoofQCatIncl A W).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom := by
        simp [rightRoofMapOfInverts, rightRoofQCatIncl, fullSubQCatIncl]
      have h2 : (arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
          (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
          internalHomPrecomp pullbackCornerLeftRetract.{u} L.obj := by
        simp [arrowToRightRoof, rightRoofQCatIncl, fullSubQCatIncl]
      have h3 : (arrowToRightRoof A W).hom ≫ (rightRoofQCatIncl A W).hom =
          internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj := by
        simp [arrowToRightRoof, rightRoofQCatIncl, fullSubQCatIncl]
      simp only [Category.assoc, pullback.lift_snd_assoc, h1, h2]
      rw [show (ihom (Δ[1] : SSet.{u})).map ell.hom ≫
          internalHomPrecomp pullbackCornerLeftRetract.{u} L.obj =
          internalHomPrecomp pullbackCornerLeftRetract.{u} A.obj ≫
          (ihom PullbackCornerShape.{u}).map ell.hom from
        ihom_map_comp_precomp pullbackCornerLeftRetract.{u} ell.hom]
      erw [pullback.lift_snd_assoc]
      rw [Category.assoc (pullback.snd _ _), ← Category.assoc (arrowToRightRoof A W).hom, h3]

/-- **Unconditional base-change bicategorical equivalence**:
`underSliceTargetPullbackToLeftRoofPullback ell x :
  A ×_L L_{ell x/} ⟶ A ×_L underSliceLeftRoof L Equiv (ell x)`
is an `IsBicategoricalEquivalence` over `A`. -/
theorem underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    letI : SSet.Quasicategory (pullback ell.hom
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
      quasicategory_of_pullback_right_qcatIsofibration
        ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
        (qcatIsofibration_of_leftFibration _)
    letI : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
      quasicategory_of_pullback_right_qcatIsofibration
        ell.hom (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
        (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (underSliceTargetPullbackToLeftRoofPullback ell x) :
        (⟨pullback ell.hom
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨underSliceLeftRoofPullback ell x, inferInstance⟩) := by
  let : SSet.Quasicategory A.obj := A.property
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₀ L.obj)
      (qcatIsofibration_qcatArrowDom L)
  let : SSet.Quasicategory
      (underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x))
      (rightRoofEvalLeft L (equivEdgeMarking L.obj))
      (rightRoofEvalLeft_qcatIsofibration L)
  have hPull := isBicategoricalEquivalence_pullback_right_of_isofibration
    (IsPullback.of_hasPullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
    (IsPullback.of_hasPullback ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (qcatIsofibration_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
    (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
    (edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    (edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj)
      (ell.hom.app (op ⦋0⦌) x))
    (edgeSourceFiberToUnderSliceLeftRoof_equivMarking_isBicategoricalEquivalence L
      (ell.hom.app (op ⦋0⦌) x))
  have hMapEq : (IsPullback.of_hasPullback ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).lift
      (pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
      (pullback.snd ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
        edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      (by rw [Category.assoc, edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval];
          exact pullback.condition) =
      underSliceTargetPullbackToLeftRoofPullback ell x := by
    apply pullback.hom_ext <;> simp [underSliceTargetPullbackToLeftRoofPullback]
  simpa [hMapEq] using hPull

/-- **Unconditional `W`-localization equivalence for `underSliceTargetPullbackToLeftRoofPullback`**:
whenever `snd : A ×_L L_{ell x/} ⟶ L_{ell x/}` satisfies `MappingQuasicategoryLocalizationProperty`
at `underSlicePullbackMarking ell W x` and `ell` sends `W` to equivalences in `L`, the comparison
map `underSliceTargetPullbackToLeftRoofPullback ell x` is an `IsWLocalizationEquivalence` for
`underSlicePullbackMarking ell W x ⟶ underSliceLeftRoofPullbackMarking ell W x`! -/
theorem underSliceTargetPullbackToLeftRoofPullback_isWLocalizationEquivalence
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
      (underSlicePullbackMarking ell.hom W x)
      (underSliceLeftRoofPullbackMarking ell W x)
      (underSliceTargetPullbackToLeftRoofPullback ell x)
      (fun e he ↦ by
        change W.marked ((underSliceTargetPullbackToLeftRoofPullback ell x ≫
          pullback.fst ell.hom _).app (op ⦋1⦌) e)
        simpa [underSlicePullbackMarking, pullbackEdgeMarkingAlong,
          underSliceTargetPullbackToLeftRoofPullback] using he) := by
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
  let W_sat : EdgeMarking A.obj := pullbackEdgeMarkingAlong ell.hom (equivEdgeMarking L.obj)
  let pX := pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
  let pY := pullback.fst ell.hom
    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  let sndX : (⟨pullback ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.snd ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
  refine isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_submarking
    (X := ⟨pullback ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
      inferInstance⟩)
    (Y := ⟨underSliceLeftRoofPullback ell x, inferInstance⟩)
    (ObjectProperty.homMk (underSliceTargetPullbackToLeftRoofPullback ell x))
    (underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x)
    pX pY
    (pullback.lift_fst _ _ _)
    W W_sat
    (fun e he ↦ edgeIsEquivalence_of_edge_eq (hInv e he) rfl)
    (fun e he ↦ edgeIsEquivalence_of_edge_eq (he.map ell.hom) rfl)
    (fun σ ↦ by
      have h23 := edgeIsEquivalence_twoOfThree (ell.hom.app (op ⦋2⦌) σ)
      have hd2 : L.obj.δ 2 (ell.hom.app (op ⦋2⦌) σ) = ell.hom.app (op ⦋1⦌) (A.obj.δ 2 σ) :=
        (NatTrans.naturality_apply ell.hom (SimplexCategory.δ (2 : Fin 3)).op σ).symm
      have hd1 : L.obj.δ 1 (ell.hom.app (op ⦋2⦌) σ) = ell.hom.app (op ⦋1⦌) (A.obj.δ 1 σ) :=
        (NatTrans.naturality_apply ell.hom (SimplexCategory.δ (1 : Fin 3)).op σ).symm
      have hd0 : L.obj.δ 0 (ell.hom.app (op ⦋2⦌) σ) = ell.hom.app (op ⦋1⦌) (A.obj.δ 0 σ) :=
        (NatTrans.naturality_apply ell.hom (SimplexCategory.δ (0 : Fin 3)).op σ).symm
      rw [hd2, hd1, hd0] at h23
      exact h23)
    (fun Q v hv e heSat ↦ by
      have hSndEq : EdgeIsEquivalence ((SSet.Edge.mk' e).map sndX.hom) := by
        refine LeftFibration.edgeIsEquivalence_of_map
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
          ((SSet.Edge.mk' e).map sndX.hom) ?_
        have hcomp : (((SSet.Edge.mk' e).map sndX.hom).map
            (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))).edge =
            ((pX ≫ ell.hom).app (op ⦋1⦌) e) := by
          have hcond : sndX.hom ≫ edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x) =
              pX ≫ ell.hom := pullback.condition.symm
          change (sndX.hom ≫ edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)).app
            (op ⦋1⦌) e = _
          rw [hcond]
        exact edgeIsEquivalence_of_edge_eq heSat hcomp
      exact mappingLocalization_inverts_reflected_equivalences hSndLoc Q v hv e hSndEq)

/-- **Exact equivalence reducing Gap 1 of under-slice localization to the left-roof comparison**:
`edgeSourceFiberToTargetPullback ell.hom x` is an `IsWLocalizationEquivalence` if and only if
`underSliceLeftRoofToRightPullback ell W hInv x` is an `IsWLocalizationEquivalence`. -/
theorem underSlice_gap1_iff_leftRoofToRightPullback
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
      (underSliceMarking A.obj W x)
      (underSlicePullbackMarking ell.hom W x)
      (edgeSourceFiberToTargetPullback ell.hom x)
      (edgeSourceFiberToTargetPullback_preservesMarking ell.hom W x) ↔
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking A W x)
      (underSliceLeftRoofPullbackMarking ell W x)
      (underSliceLeftRoofToRightPullback ell W hInv x)
      (underSliceLeftRoofToRightPullback_preservesMarking ell W hInv x) := by
  have hL := (edgeSourceFiberToUnderSliceLeftRoof_isWLocalizationEquivalence A W x).1
  have hR := underSliceTargetPullbackToLeftRoofPullback_isWLocalizationEquivalence
    ell W hInv x hSndLoc
  have hSq := underSlice_gap1_square_comm ell W hInv x
  have hCompMark : ∀ e : (edgeSourceFiber A.obj x) _⦋1⦌,
      (underSliceMarking A.obj W x).marked e →
      (underSliceLeftRoofPullbackMarking ell W x).marked
        ((edgeSourceFiberToTargetPullback ell.hom x ≫
          underSliceTargetPullbackToLeftRoofPullback ell x).app (op ⦋1⦌) e) := fun e he ↦ by
    change W.marked (((edgeSourceFiberToTargetPullback ell.hom x ≫
      underSliceTargetPullbackToLeftRoofPullback ell x) ≫
      pullback.fst ell.hom _).app (op ⦋1⦌) e)
    simpa [underSliceMarking, pullbackEdgeMarkingAlong, underSliceTargetPullbackToLeftRoofPullback,
      edgeSourceFiberToTargetPullback] using he
  constructor
  · intro hTop Q
    have hComp : IsWLocalizationEquivalence
        (underSliceMarking A.obj W x)
        (underSliceLeftRoofPullbackMarking ell W x)
        (edgeSourceFiberToTargetPullback ell.hom x ≫
          underSliceTargetPullbackToLeftRoofPullback ell x)
        hCompMark :=
      isWLocalizationEquivalence_comp _ _ hTop hR
    have hBot : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (edgeSourceFiberToUnderSliceLeftRoof A W x ≫
            underSliceLeftRoofToRightPullback ell W hInv x)
          (fun e he ↦ underSliceLeftRoofToRightPullback_preservesMarking ell W hInv x _
            (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W x e he)) Q) := by
      have := hComp Q
      simpa [hSq] using this
    have hFac : relativeInternalHomPrecompQCatOfMarking
        (underSliceLeftRoofToRightPullback ell W hInv x)
        (underSliceLeftRoofToRightPullback_preservesMarking ell W hInv x) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (edgeSourceFiberToUnderSliceLeftRoof A W x)
          (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (edgeSourceFiberToUnderSliceLeftRoof A W x ≫
          underSliceLeftRoofToRightPullback ell W hInv x)
        (fun e he ↦ underSliceLeftRoofToRightPullback_preservesMarking ell W hInv x _
          (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W x e he)) Q := by
      apply CategoryTheory.InducedCategory.hom_ext
      apply (cancel_mono (relativeInternalHom (underSliceMarking A.obj W x) Q.obj).ι).1
      simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
        internalHomPrecomp_comp, Category.assoc]
    exact IsBicategoricalEquivalence.of_comp_right (hL Q) (hFac ▸ hBot)
  · intro hBot Q
    have hComp : IsWLocalizationEquivalence
        (underSliceMarking A.obj W x)
        (underSliceLeftRoofPullbackMarking ell W x)
        (edgeSourceFiberToUnderSliceLeftRoof A W x ≫
          underSliceLeftRoofToRightPullback ell W hInv x)
        (fun e he ↦ underSliceLeftRoofToRightPullback_preservesMarking ell W hInv x _
          (edgeSourceFiberToUnderSliceLeftRoof_preservesMarking A W x e he)) :=
      isWLocalizationEquivalence_comp _ _ hL hBot
    have hTopComp : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (edgeSourceFiberToTargetPullback ell.hom x ≫
            underSliceTargetPullbackToLeftRoofPullback ell x)
          hCompMark Q) := by
      have := hComp Q
      simpa [← hSq] using this
    have hFac : relativeInternalHomPrecompQCatOfMarking
        (underSliceTargetPullbackToLeftRoofPullback ell x)
        (fun e he ↦ by
          change W.marked ((underSliceTargetPullbackToLeftRoofPullback ell x ≫
            pullback.fst ell.hom _).app (op ⦋1⦌) e)
          simpa [underSlicePullbackMarking, pullbackEdgeMarkingAlong,
            underSliceTargetPullbackToLeftRoofPullback] using he) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (edgeSourceFiberToTargetPullback ell.hom x)
          (edgeSourceFiberToTargetPullback_preservesMarking ell.hom W x) Q =
      relativeInternalHomPrecompQCatOfMarking
        (edgeSourceFiberToTargetPullback ell.hom x ≫
          underSliceTargetPullbackToLeftRoofPullback ell x)
        hCompMark Q := by
      apply CategoryTheory.InducedCategory.hom_ext
      apply (cancel_mono (relativeInternalHom (underSliceMarking A.obj W x) Q.obj).ι).1
      simp [relativeInternalHomPrecompQCatOfMarking, relativeInternalHomPrecompOfMarking,
        internalHomPrecomp_comp, Category.assoc]
    exact IsBicategoricalEquivalence.of_comp_left (hR Q) (hFac ▸ hTopComp)

/-- **Direct-DG specialization of Gap 1 reduction**:
for any vertex `x` of `directDGHomotopyCoherentNerveQCat`,
`edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x` satisfies
`MappingQuasicategoryLocalizationProperty` at `underSliceMarking` if and only if
`underSliceLeftRoofToRightPullback` is an `IsWLocalizationEquivalence`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_iff_leftRoofToRightPullback
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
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
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) ↔
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking x)
      (underSliceLeftRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
        directDGQCatEdgeMarking x)
      (underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
        directDGQCatEdgeMarking directDGQCat_invertsMarkedEdges x)
      (underSliceLeftRoofToRightPullback_preservesMarking directDGCoherentNerveToLocalizedQCatMap
        directDGQCatEdgeMarking directDGQCat_invertsMarkedEdges x) := by
  exact (directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback x).trans
    (underSlice_gap1_iff_leftRoofToRightPullback
      directDGCoherentNerveToLocalizedQCatMap directDGQCatEdgeMarking
      directDGQCat_invertsMarkedEdges x
      (directDG_edgeSourceFiberTarget_pullback_mappingLocalization
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))

end UnderSliceGap1ExactReduction

/-! ## Section 4: Dual Over-Slice Right-Roof Isofibration & Base-Change Equivalence -/

section OverSliceRightRoofFibration

local instance ulrfPushoutCornerIndexCategory : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- Right-vertex evaluation `ev_right : leftRoofQCat A W ⟶ A.obj` on a left roof
`(y ←w y' → x) ↦ x`. -/
noncomputable def leftRoofEvalRight (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (leftRoofQCat A W).obj ⟶ A.obj :=
  (leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj

/-- Left-vertex evaluation `ev_left : leftRoofQCat A W ⟶ A.obj` on a left roof
`(y ←w y' → x) ↦ y`. -/
noncomputable def leftRoofEvalLeft (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (leftRoofQCat A W).obj ⟶ A.obj :=
  (leftRoofQCatIncl A W).hom ≫
    internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
    internalHomEdgeEval₁ A.obj

lemma arrowToLeftRoof_comp_evalLeft (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    (arrowToLeftRoof A W).hom ≫ leftRoofEvalLeft A W = internalHomEdgeEval₀ A.obj := by
  unfold leftRoofEvalLeft
  rw [← Category.assoc, ← Category.assoc]
  have hcomp : (arrowToLeftRoof A W).hom ≫ (leftRoofQCatIncl A W).hom =
      internalHomPrecomp pushoutCornerRightRetract.{u} A.obj := by
    simp [arrowToLeftRoof, leftRoofQCatIncl, fullSubQCatIncl]
  rw [hcomp]
  change (internalHomPrecomp pushoutCornerRightRetract.{u} A.obj ≫
    internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj) ≫ internalHomEdgeEval₁ A.obj = _
  rw [internalHomPrecomp_comp]
  have hret : pushoutCornerLeftInclusion.{u} ≫ pushoutCornerRightRetract.{u} =
      SSet.const stdSimplex1Vertex0 := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
  rw [hret]
  rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval]
  rfl

/-- The left-endpoint evaluation `overSliceRightRoof A W x ⟶ A.obj` sending `(y ←w y' → x)`
to `y`. -/
noncomputable def overSliceRightRoofLeftEval (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W x ⟶ A.obj :=
  pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫ leftRoofEvalLeft A W

lemma edgeTargetFiberToOverSliceRightRoof_comp_leftEval (A : SSet.QCat.{u})
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    edgeTargetFiberToOverSliceRightRoof A W x ≫ overSliceRightRoofLeftEval A W x =
      edgeTargetFiberSource A.obj x := by
  unfold overSliceRightRoofLeftEval edgeTargetFiberToOverSliceRightRoof edgeTargetFiberSource
  rw [← Category.assoc]
  erw [pullback.lift_snd]
  rw [Category.assoc, arrowToLeftRoof_comp_evalLeft]

/-- The discrete two-vertex subcomplex `{left, right} ⊆ PushoutCornerShape`. -/
private def pushoutCornerLRSubcomplex : SSet.Subcomplex PushoutCornerShape.{u} where
  obj U := { s : PushoutCornerShape.{u}.obj U |
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingSpan.left) ∨
    (∀ j : Fin (U.unop.len + 1), s.obj j = ULift.up WalkingSpan.right) }
  map f s hs := by
    rcases hs with hL | hR
    · exact Or.inl (fun j ↦ hL _)
    · exact Or.inr (fun j ↦ hR _)

private noncomputable def pushoutCornerLR_hom_iso (L : SSet.{u}) :
    ((ihom (pushoutCornerLRSubcomplex.{u} : SSet.{u})).obj L) ≅ L ⊗ L := by
  let vL : (pushoutCornerLRSubcomplex.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left),
      Or.inl (fun j ↦ by fin_cases j; rfl)⟩
  let vR : (pushoutCornerLRSubcomplex.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right),
      Or.inr (fun j ↦ by fin_cases j; rfl)⟩
  let toProd : ((ihom (pushoutCornerLRSubcomplex.{u} : SSet.{u})).obj L) ⟶ L ⊗ L :=
    CartesianMonoidalCategory.lift
      (internalHomEvaluationAtVertex (pushoutCornerLRSubcomplex.{u} : SSet.{u}) L vL)
      (internalHomEvaluationAtVertex (pushoutCornerLRSubcomplex.{u} : SSet.{u}) L vR)
  let fromProdRaw : (pushoutCornerLRSubcomplex.{u} : SSet.{u}) ⊗ (L ⊗ L) ⟶ L :=
    { app := fun U ↦ TypeCat.ofHom fun (p : ((pushoutCornerLRSubcomplex.{u} : SSet.{u}) ⊗ (L ⊗ L)).obj U) ↦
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
  let fromProd : L ⊗ L ⟶ ((ihom (pushoutCornerLRSubcomplex.{u} : SSet.{u})).obj L) :=
    MonoidalClosed.curry fromProdRaw
  refine {
    hom := toProd
    inv := fromProd
    hom_inv_id := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_id_eq_ev]
      change ((pushoutCornerLRSubcomplex.{u} : SSet.{u}) ◁ toProd) ≫ fromProdRaw =
        (ihom.ev (pushoutCornerLRSubcomplex.{u} : SSet.{u})).app L
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, f⟩
      rcases hs with hL | hR
      · have h0 : s.obj 0 = ULift.up WalkingSpan.left := hL 0
        have hs_eq : (⟨s, Or.inl hL⟩ : (pushoutCornerLRSubcomplex.{u} : SSet.{u}).obj U) =
            (pushoutCornerLRSubcomplex.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vL := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hL i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingSpan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]; rfl
      · have h0 : s.obj 0 ≠ ULift.up WalkingSpan.left := by rw [hR 0]; intro h; cases h
        have hs_eq : (⟨s, Or.inr hR⟩ : (pushoutCornerLRSubcomplex.{u} : SSet.{u}).obj U) =
            (pushoutCornerLRSubcomplex.{u} : SSet.{u}).map
              (SimplexCategory.const U.unop ⦋0⦌ 0).op vR := by
          apply Subtype.ext
          refine CategoryTheory.Functor.ext (fun i ↦ hR i) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change (if s.obj 0 = ULift.up WalkingSpan.left then
            (internalHomEvaluationAtVertex _ L vL).app U f
          else (internalHomEvaluationAtVertex _ L vR).app U f) = _
        simp only [h0, ↓reduceIte]; rw [hs_eq]; rfl
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
        change ((fromProd ≫ internalHomEvaluationAtVertex _ L vL).app U (a, b)) = a
        have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vL =
            (λ_ (L ⊗ L)).inv ≫
              ((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ (L ⊗ L)) ≫
              fromProdRaw := by
          unfold fromProd internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
            MonoidalCategory.tensorHom_id]
          have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
              ((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ _) =
            ((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL ▷ (L ⊗ L)) ≫
              ((pushoutCornerLRSubcomplex.{u} : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
            simp only [MonoidalCategory.whisker_exchange]
          rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        rw [hev]
        have h0 : (((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL).app U
            (PUnit.unit)).1.obj 0 = ULift.up WalkingSpan.left := rfl
        change (if (((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vL).app U
            (PUnit.unit)).1.obj 0 = ULift.up WalkingSpan.left then a else b) = a
        simp only [h0, ↓reduceIte]
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
        change ((fromProd ≫ internalHomEvaluationAtVertex _ L vR).app U (a, b)) = b
        have hev : fromProd ≫ internalHomEvaluationAtVertex _ L vR =
            (λ_ (L ⊗ L)).inv ≫
              ((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ (L ⊗ L)) ≫
              fromProdRaw := by
          unfold fromProd internalHomEvaluationAtVertex
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
            MonoidalCategory.tensorHom_id]
          have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
              ((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ _) =
            ((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR ▷ (L ⊗ L)) ≫
              ((pushoutCornerLRSubcomplex.{u} : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
            simp only [MonoidalCategory.whisker_exchange]
          rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
            ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        rw [hev]
        have h0 : (((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR).app U
            (PUnit.unit)).1.obj 0 ≠ ULift.up WalkingSpan.left := by intro h; cases h
        change (if (((pushoutCornerLRSubcomplex.{u} : SSet.{u}).unitHomEquiv.symm vR).app U
            (PUnit.unit)).1.obj 0 = ULift.up WalkingSpan.left then a else b) = b
        simp only [h0, ↓reduceIte] }

/-- For any quasicategory `L`, the joint endpoint evaluation
`(ev_left, ev_right) : leftRoofQCat L (equivEdgeMarking L.obj) ⟶ L.obj ⊗ L.obj`
is a `QCatIsofibration`. -/
theorem leftRoof_leftRightEval_qcatIsofibration (L : SSet.QCat.{u}) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift
        (leftRoofEvalLeft L (equivEdgeMarking L.obj))
        (leftRoofEvalRight L (equivEdgeMarking L.obj))) := by
  have : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj L.obj) := quasicategory_ihom
  let pAmb : ((ihom PushoutCornerShape.{u}).obj L.obj) ⟶ L.obj ⊗ L.obj :=
    CartesianMonoidalCategory.lift
      (internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj)
      (internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj)
  have hpAmb : QCatIsofibration pAmb := by
    let eLR := pushoutCornerLR_hom_iso L.obj
    have hfac : pAmb = internalHomPrecomp pushoutCornerLRSubcomplex.{u}.ι L.obj ≫ eLR.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pAmb, eLR, pushoutCornerLR_hom_iso, CartesianMonoidalCategory.lift_fst,
          Category.assoc, internalHomEdgeEval₁, internalHomPrecomp_comp_eval]
        congr 1
      · simp only [pAmb, eLR, pushoutCornerLR_hom_iso, CartesianMonoidalCategory.lift_snd,
          Category.assoc, internalHomEdgeEval₁, internalHomPrecomp_comp_eval]
        congr 1
    rw [hfac]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction pushoutCornerLRSubcomplex.{u}.ι L)
      (qcatIsofibration_of_isIso eLR.hom)
  have hRep : ∀ {x y : ((ihom PushoutCornerShape.{u}).obj L.obj) _⦋0⦌}
      (e : SSet.Edge x y), EdgeIsEquivalence e →
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PushoutCornerShape.{u} L.obj x).app (op ⦋1⦌)
          (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) →
       EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PushoutCornerShape.{u} L.obj y).app (op ⦋1⦌)
          (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) := by
    intro x y e he
    let eArr := e.map (internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj)
    have heArr : EdgeIsEquivalence eArr := he.map _
    have hiff := edgeIsEquivalence_of_arrowEquivalence eArr heArr
    have hsrc : (internalHomVertexMap PushoutCornerShape.{u} L.obj x).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) x)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} L.obj x).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    have htgt : (internalHomVertexMap PushoutCornerShape.{u} L.obj y).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) y)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} L.obj y).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    rw [hsrc, htgt]
    exact hiff
  have hcompEq :
      CartesianMonoidalCategory.lift
        (leftRoofEvalLeft L (equivEdgeMarking L.obj))
        (leftRoofEvalRight L (equivEdgeMarking L.obj)) =
      (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫ pAmb := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [hcompEq]
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun e he hx ↦ hRep e he hx)

/-- For any quasicategory `L`, right-endpoint evaluation
`leftRoofEvalRight L (equivEdgeMarking L.obj) : leftRoofQCat L (equivEdgeMarking L.obj) ⟶ L.obj`
is a `QCatIsofibration`. -/
theorem leftRoofEvalRight_qcatIsofibration (L : SSet.QCat.{u}) :
    QCatIsofibration (leftRoofEvalRight L (equivEdgeMarking L.obj)) := by
  have : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj L.obj) := quasicategory_ihom
  let vRight : (𝟙_ SSet.{u}) ⟶ PushoutCornerShape.{u} :=
    PushoutCornerShape.{u}.unitHomEquiv.symm
      (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right))
  have : Mono vRight := mono_of_domain_unit' vRight
  have hpAmb : QCatIsofibration
      (internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj) := by
    have hfac : internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj =
        (functorQCatRestriction vRight L).hom ≫ (functorQCatUnitIso L).hom.hom := by
      rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval,
        ← internalHomEvaluationAtVertex_eq_precomp_unitIso L]
      congr 1
    rw [hfac]
    exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction vRight L)
      (qcatIsofibration_of_isIso (functorQCatUnitIso L).hom.hom)
  have hRep : ∀ {x y : ((ihom PushoutCornerShape.{u}).obj L.obj) _⦋0⦌}
      (e : SSet.Edge x y), EdgeIsEquivalence e →
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PushoutCornerShape.{u} L.obj x).app (op ⦋1⦌)
          (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) →
       EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomVertexMap PushoutCornerShape.{u} L.obj y).app (op ⦋1⦌)
          (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) := by
    intro x y e he
    let eArr := e.map (internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj)
    have heArr : EdgeIsEquivalence eArr := he.map _
    have hiff := edgeIsEquivalence_of_arrowEquivalence eArr heArr
    have hsrc : (internalHomVertexMap PushoutCornerShape.{u} L.obj x).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) x)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} L.obj x).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    have htgt : (internalHomVertexMap PushoutCornerShape.{u} L.obj y).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          ((internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) y)).app
            (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      change (pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} L.obj y).app (op ⦋1⦌) _ = _
      rw [internalHomVertexMap_internalHomPrecomp]
    rw [hsrc, htgt]
    exact hiff
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _ (fun e he hx ↦ hRep e he hx)

/-- **Unconditional `QCatIsofibration` for `overSliceRightRoofLeftEval` at `equivEdgeMarking`**:
for any quasicategory `L` and vertex `x : L.obj _⦋0⦌`, the left-endpoint evaluation
`overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x :
  overSliceRightRoof L (equivEdgeMarking L.obj) x ⟶ L.obj`
is a `QCatIsofibration`. -/
theorem overSliceRightRoofLeftEval_qcatIsofibration (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    QCatIsofibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) := by
  let evLR := CartesianMonoidalCategory.lift
    (leftRoofEvalLeft L (equivEdgeMarking L.obj))
    (leftRoofEvalRight L (equivEdgeMarking L.obj))
  let inclX : L.obj ⟶ L.obj ⊗ L.obj :=
    CartesianMonoidalCategory.lift (𝟙 L.obj) (SSet.const x)
  let pSnd := pullback.snd (endpointVertex L.obj x) (leftRoofEvalRight L (equivEdgeMarking L.obj))
  have hpb : IsPullback
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x)
      pSnd inclX evLR := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux'
        (PullbackCone.mk (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) pSnd (by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_fst,
              Category.comp_id]; rfl
          · simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_snd]
            change _ = pSnd ≫ leftRoofEvalRight L (equivEdgeMarking L.obj)
            rw [← pullback.condition]
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl))
        fun s ↦ ?_)
    have hsR : s.snd ≫ leftRoofEvalRight L (equivEdgeMarking L.obj) =
        SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex L.obj x := by
      have h1 := congrArg (· ≫ CartesianMonoidalCategory.snd L.obj L.obj) s.condition
      simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_snd] at h1
      rw [← h1]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
    refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd hsR.symm, ?_, ?_, ?_⟩
    · have h2 := congrArg (· ≫ CartesianMonoidalCategory.fst L.obj L.obj) s.condition
      simp only [Category.assoc, inclX, evLR, CartesianMonoidalCategory.lift_fst,
        Category.comp_id] at h2
      change pullback.lift _ _ _ ≫ (pSnd ≫ leftRoofEvalLeft L (equivEdgeMarking L.obj)) = s.fst
      rw [← Category.assoc, pullback.lift_snd, ← h2]
    · change pullback.lift _ _ _ ≫ pSnd = s.snd
      exact pullback.lift_snd _ _ _
    · intro m hm₁ hm₂
      exact pullback.hom_ext (k := m)
        (l := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd hsR.symm)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [pullback.lift_snd]; exact hm₂)
  exact qcatIsofibration_of_isPullback hpb (leftRoof_leftRightEval_qcatIsofibration L)

/-- For any quasicategory `L`, `arrowToLeftRoof L (equivEdgeMarking L.obj)` is an
`IsBicategoricalEquivalence`. -/
theorem arrowToLeftRoof_equivMarking_isBicategoricalEquivalence (L : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (arrowToLeftRoof L (equivEdgeMarking L.obj)) := by
  refine (isBicategoricalEquivalence_of_equivHomotopyRetract
    (arrowToLeftRoof L (equivEdgeMarking L.obj))
    (leftRoofToArrow L (equivEdgeMarking L.obj))
    (arrowToLeftRoof_comp_leftRoofToArrow L (equivEdgeMarking L.obj))
    (Or.inr ⟨leftRoofHomotopy L (equivEdgeMarking L.obj),
      leftRoofHomotopy_at_zero L (equivEdgeMarking L.obj),
      leftRoofHomotopy_at_one L (equivEdgeMarking L.obj),
      fun y ↦ ?_⟩)).1
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory ((ihom PushoutCornerShape.{u}).obj L.obj) := quasicategory_ihom
  have hmark := leftRoofHomotopy_marked L (equivEdgeMarking L.obj) y
  let e : SSet.Edge _ _ :=
    SSet.Edge.mk' ((leftRoofHomotopy L (equivEdgeMarking L.obj)).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        (leftRoofQCat L (equivEdgeMarking L.obj)).obj.map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y))
  let eAmb : SSet.Edge _ _ := e.map (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom
  have heAmb : EdgeIsEquivalence eAmb :=
    internalHomPointwiseEquivalence_general
      (K := PushoutCornerShape.{u}) (Q := L) eAmb (fun k ↦ hmark k)
  have _ : (SSet.hoFunctor.map (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor.Full :=
    fullSubcomplexOnVertices_hoFunctor_full ((ihom PushoutCornerShape.{u}).obj L.obj) _
  have _ : (SSet.hoFunctor.map (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor.Faithful :=
    fullSubcomplexOnVertices_hoFunctor_faithful ((ihom PushoutCornerShape.{u}).obj L.obj) _
  have : IsIso ((SSet.hoFunctor.map (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor.map
      (edgeHomotopyClass e)) := heAmb
  exact isIso_of_reflects_iso (edgeHomotopyClass e)
    (SSet.hoFunctor.map (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom).toFunctor

/-- **Unconditional bicategorical equivalence `L_{/x} ⟶ overSliceRightRoof L Equiv x`**:
pulling back `arrowToLeftRoof L (equivEdgeMarking L.obj)` along `endpointVertex L.obj x`
gives an `IsBicategoricalEquivalence` between `edgeTargetFiber L.obj x` and
`overSliceRightRoof L (equivEdgeMarking L.obj) x`. -/
theorem edgeTargetFiberToOverSliceRightRoof_equivMarking_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    letI : SSet.Quasicategory (edgeTargetFiber L.obj x) :=
      quasicategory_of_pullback_right_qcatIsofibration
        (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj)
        (qcatIsofibration_qcatArrowCod L)
    letI : SSet.Quasicategory (overSliceRightRoof L (equivEdgeMarking L.obj) x) :=
      quasicategory_of_pullback_right_qcatIsofibration
        (endpointVertex L.obj x) (leftRoofEvalRight L (equivEdgeMarking L.obj))
        (leftRoofEvalRight_qcatIsofibration L)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) x) :
        (⟨edgeTargetFiber L.obj x, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨overSliceRightRoof L (equivEdgeMarking L.obj) x, inferInstance⟩) := by
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj L.obj) := quasicategory_ihom
  let : SSet.Quasicategory (leftRoofQCat L (equivEdgeMarking L.obj)).obj :=
    (leftRoofQCat L (equivEdgeMarking L.obj)).property
  have hpb₁ : IsPullback
      (pullback.fst (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj))
      (pullback.snd (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj))
      (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj) :=
    IsPullback.of_hasPullback _ _
  have hpb₂ : IsPullback
      (pullback.fst (endpointVertex L.obj x) (leftRoofEvalRight L (equivEdgeMarking L.obj)))
      (pullback.snd (endpointVertex L.obj x) (leftRoofEvalRight L (equivEdgeMarking L.obj)))
      (endpointVertex L.obj x) (leftRoofEvalRight L (equivEdgeMarking L.obj)) :=
    IsPullback.of_hasPullback _ _
  have hcomm : (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom ≫
      leftRoofEvalRight L (equivEdgeMarking L.obj) = internalHomEdgeEval₁ L.obj := by
    unfold leftRoofEvalRight
    rw [← Category.assoc,
      show (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom ≫
          (leftRoofToArrow L (equivEdgeMarking L.obj)).hom = 𝟙 _ from
        congrArg (·.hom) (arrowToLeftRoof_comp_leftRoofToArrow L (equivEdgeMarking L.obj)),
      Category.id_comp]
  have hPull := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpb₁ hpb₂
    (qcatIsofibration_qcatArrowCod L)
    (leftRoofEvalRight_qcatIsofibration L)
    (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom
    hcomm
    (arrowToLeftRoof_equivMarking_isBicategoricalEquivalence L)
  have hMapEq : hpb₂.lift
      (pullback.fst (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj))
      (pullback.snd (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj) ≫
        (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom)
      (by rw [Category.assoc, hcomm]; exact pullback.condition) =
      edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) x := by
    apply pullback.hom_ext
    · simp only [IsPullback.lift_fst, edgeTargetFiberToOverSliceRightRoof]; erw [pullback.lift_fst]
    · simp only [IsPullback.lift_snd, edgeTargetFiberToOverSliceRightRoof, edgeTargetFiberToHom]
      erw [pullback.lift_snd]
  simpa [hMapEq] using hPull

/-- `edgeTargetFiberSource L.obj x : edgeTargetFiber L.obj x ⟶ L.obj` is a `QCatIsofibration`
(as a pullback of `(ev₀, ev₁) : L^{Δ[1]} ⟶ L ⊗ L`, or via `overSliceRightRoofLeftEval`
along `arrowToLeftRoof`). -/
theorem edgeTargetFiberSource_qcatIsofibration (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    QCatIsofibration (edgeTargetFiberSource L.obj x) := by
  let : SSet.Quasicategory L.obj := L.property
  let ev01 : ((ihom (Δ[1] : SSet.{u})).obj L.obj) ⟶ L.obj ⊗ L.obj :=
    CartesianMonoidalCategory.lift (internalHomEdgeEval₀ L.obj) (internalHomEdgeEval₁ L.obj)
  have hev01 : QCatIsofibration ev01 := by
    let bd1 : SSet.Subcomplex (Δ[1] : SSet.{u}) :=
      { obj := fun U ↦ { s : (Δ[1] : SSet.{u}).obj U |
          (∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv s).toOrderHom j = 0) ∨
          (∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv s).toOrderHom j = 1) }
        map := fun f s hs ↦ by
          rcases hs with h0 | h1
          · exact Or.inl (fun j ↦ h0 _)
          · exact Or.inr (fun j ↦ h1 _) }
    let v0 : (bd1 : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex1Vertex0, Or.inl (fun j ↦ by fin_cases j; rfl)⟩
    let v1 : (bd1 : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex1Vertex1, Or.inr (fun j ↦ by fin_cases j; rfl)⟩
    let toProd : ((ihom (bd1 : SSet.{u})).obj L.obj) ⟶ L.obj ⊗ L.obj :=
      CartesianMonoidalCategory.lift
        (internalHomEvaluationAtVertex (bd1 : SSet.{u}) L.obj v0)
        (internalHomEvaluationAtVertex (bd1 : SSet.{u}) L.obj v1)
    let fromProdRaw : (bd1 : SSet.{u}) ⊗ (L.obj ⊗ L.obj) ⟶ L.obj :=
      { app := fun U ↦ TypeCat.ofHom fun (p : ((bd1 : SSet.{u}) ⊗ (L.obj ⊗ L.obj)).obj U) ↦
          if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
        naturality := fun U V f ↦ by
          apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, ⟨a, b⟩⟩
          rcases hs with h0 | h1
          · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 := h0 0
            have hb : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 = 0 :=
              h0 (f.unop.toOrderHom 0)
            change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 = 0
              then L.obj.map f a else L.obj.map f b) = _
            simp [ha, hb]
          · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 ≠ 0 := by rw [h1 0]; intro h; cases h
            have hb : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 ≠ 0 := by
              change (SSet.stdSimplex.objEquiv s).toOrderHom (f.unop.toOrderHom 0) ≠ 0
              rw [h1 (f.unop.toOrderHom 0)]; intro h; cases h
            change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s)).toOrderHom 0 = 0
              then L.obj.map f a else L.obj.map f b) = _
            simp [ha, hb] }
    let eBd : ((ihom (bd1 : SSet.{u})).obj L.obj) ≅ L.obj ⊗ L.obj :=
      { hom := toProd
        inv := MonoidalClosed.curry fromProdRaw
        hom_inv_id := by
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_id_eq_ev]
          change ((bd1 : SSet.{u}) ◁ toProd) ≫ fromProdRaw =
            (ihom.ev (bd1 : SSet.{u})).app L.obj
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨⟨s, hs⟩, f⟩
          rcases hs with h0 | h1
          · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 := h0 0
            have hs_eq : (⟨s, Or.inl h0⟩ : (bd1 : SSet.{u}).obj U) =
                (bd1 : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v0 := by
              apply Subtype.ext; apply SSet.stdSimplex.ext; intro j; exact h0 j
            change (if (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 then
                (internalHomEvaluationAtVertex _ L.obj v0).app U f
              else (internalHomEvaluationAtVertex _ L.obj v1).app U f) = _
            simp only [ha, ↓reduceIte]; rw [hs_eq]; rfl
          · have ha : (SSet.stdSimplex.objEquiv s).toOrderHom 0 ≠ 0 := by rw [h1 0]; intro h; cases h
            have hs_eq : (⟨s, Or.inr h1⟩ : (bd1 : SSet.{u}).obj U) =
                (bd1 : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v1 := by
              apply Subtype.ext; apply SSet.stdSimplex.ext; intro j; exact h1 j
            change (if (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 then
                (internalHomEvaluationAtVertex _ L.obj v0).app U f
              else (internalHomEvaluationAtVertex _ L.obj v1).app U f) = _
            simp only [ha, ↓reduceIte]; rw [hs_eq]; rfl
        inv_hom_id := by
          apply CartesianMonoidalCategory.hom_ext
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
            have hev : MonoidalClosed.curry fromProdRaw ≫
                internalHomEvaluationAtVertex _ L.obj v0 =
                (λ_ (L.obj ⊗ L.obj)).inv ≫
                  ((bd1 : SSet.{u}).unitHomEquiv.symm v0 ▷ (L.obj ⊗ L.obj)) ≫ fromProdRaw := by
              unfold internalHomEvaluationAtVertex
              rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
                MonoidalCategory.tensorHom_id]
              have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
                  ((bd1 : SSet.{u}).unitHomEquiv.symm v0 ▷ _) =
                ((bd1 : SSet.{u}).unitHomEquiv.symm v0 ▷ (L.obj ⊗ L.obj)) ≫
                  ((bd1 : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
                simp only [MonoidalCategory.whisker_exchange]
              rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
                ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
            change ((MonoidalClosed.curry fromProdRaw ≫
              internalHomEvaluationAtVertex _ L.obj v0).app U (a, b)) = a
            rw [hev]
            have h0 : (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v0).app U
                PUnit.unit).1).toOrderHom 0 = 0 := rfl
            change (if (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v0).app U
                PUnit.unit).1).toOrderHom 0 = 0 then a else b) = a
            simp only [h0, ↓reduceIte]
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨a, b⟩
            have hev : MonoidalClosed.curry fromProdRaw ≫
                internalHomEvaluationAtVertex _ L.obj v1 =
                (λ_ (L.obj ⊗ L.obj)).inv ≫
                  ((bd1 : SSet.{u}).unitHomEquiv.symm v1 ▷ (L.obj ⊗ L.obj)) ≫ fromProdRaw := by
              unfold internalHomEvaluationAtVertex
              rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
                MonoidalCategory.tensorHom_id]
              have hswap : ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) ≫
                  ((bd1 : SSet.{u}).unitHomEquiv.symm v1 ▷ _) =
                ((bd1 : SSet.{u}).unitHomEquiv.symm v1 ▷ (L.obj ⊗ L.obj)) ≫
                  ((bd1 : SSet.{u}) ◁ MonoidalClosed.curry fromProdRaw) := by
                simp only [MonoidalCategory.whisker_exchange]
              rw [← Category.assoc ((𝟙_ SSet.{u}) ◁ _), hswap, Category.assoc,
                ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
            change ((MonoidalClosed.curry fromProdRaw ≫
              internalHomEvaluationAtVertex _ L.obj v1).app U (a, b)) = b
            rw [hev]
            have h0 : (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v1).app U
                PUnit.unit).1).toOrderHom 0 ≠ 0 := by intro h; cases h
            change (if (SSet.stdSimplex.objEquiv (((bd1 : SSet.{u}).unitHomEquiv.symm v1).app U
                PUnit.unit).1).toOrderHom 0 = 0 then a else b) = b
            simp only [h0, ↓reduceIte] }
    have hfac : ev01 = internalHomPrecomp bd1.ι L.obj ≫ eBd.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [ev01, eBd, toProd, CartesianMonoidalCategory.lift_fst, Category.assoc,
          internalHomEdgeEval₀, internalHomPrecomp_comp_eval]
        rfl
      · simp only [ev01, eBd, toProd, CartesianMonoidalCategory.lift_snd, Category.assoc,
          internalHomEdgeEval₁, internalHomPrecomp_comp_eval]
        rfl
    rw [hfac]
    have : IsIso eBd.hom := Iso.isIso_hom eBd
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction bd1.ι L)
      (qcatIsofibration_of_isIso eBd.hom)
  let inclX : L.obj ⟶ L.obj ⊗ L.obj :=
    CartesianMonoidalCategory.lift (𝟙 L.obj) (SSet.const x)
  have hpb : IsPullback
      (edgeTargetFiberSource L.obj x) (edgeTargetFiberToHom L.obj x) inclX ev01 := by
    let c : PullbackCone inclX ev01 :=
      PullbackCone.mk (edgeTargetFiberSource L.obj x) (edgeTargetFiberToHom L.obj x) (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, inclX, ev01, CartesianMonoidalCategory.lift_fst,
            Category.comp_id]; rfl
        · simp only [Category.assoc, inclX, ev01, CartesianMonoidalCategory.lift_snd]
          unfold edgeTargetFiberSource edgeTargetFiberToHom
          rw [← pullback.condition]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl)
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' c fun s ↦ ?_)
    have hsR : s.snd ≫ internalHomEdgeEval₁ L.obj =
        SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex L.obj x := by
      have h1 := congrArg (· ≫ CartesianMonoidalCategory.snd L.obj L.obj) s.condition
      simp only [Category.assoc, inclX, ev01, CartesianMonoidalCategory.lift_snd] at h1
      rw [← h1]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
    refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd hsR.symm, ?_, ?_, ?_⟩
    · have h2 := congrArg (· ≫ CartesianMonoidalCategory.fst L.obj L.obj) s.condition
      simp only [Category.assoc, inclX, ev01, CartesianMonoidalCategory.lift_fst,
        Category.comp_id] at h2
      change (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ internalHomEdgeEval₀ L.obj = s.fst
      rw [pullback.lift_snd, ← h2]
    · change pullback.lift _ _ _ ≫ edgeTargetFiberToHom L.obj x = s.snd
      exact pullback.lift_snd _ _ _
    · intro m hm₁ hm₂
      exact pullback.hom_ext (k := m)
        (l := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd hsR.symm)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [pullback.lift_snd]; exact hm₂)
  exact qcatIsofibration_of_isPullback hpb hev01

/-- The pulled-back right-roof over-slice over `A` along `ell : A ⟶ L`:
`A ×_L overSliceRightRoof L (equivEdgeMarking L.obj) (ell x)`. -/
abbrev overSliceRightRoofPullback {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    SSet.{u} :=
  pullback ell.hom
    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))

/-- The comparison map
`A ×_L L_{/ell x} ⟶ A ×_L overSliceRightRoof L Equiv (ell x)` over `A`,
induced by `edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) (ell x)`. -/
noncomputable def overSliceSourcePullbackToRightRoofPullback {A L : SSet.QCat.{u}}
    (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ⟶
      overSliceRightRoofPullback ell x :=
  pullback.lift
    (pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
    (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
      edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    (by
      rw [Category.assoc, edgeTargetFiberToOverSliceRightRoof_comp_leftEval]
      exact pullback.condition)

/-- **Unconditional dual base-change bicategorical equivalence**:
`overSliceSourcePullbackToRightRoofPullback ell x :
  A ×_L L_{/ell x} ⟶ A ×_L overSliceRightRoof L Equiv (ell x)`
is an `IsBicategoricalEquivalence` over `A`. -/
theorem overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    letI : SSet.Quasicategory (pullback ell.hom
        (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
      quasicategory_of_pullback_right_qcatIsofibration
        ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
        (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
    letI : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
      quasicategory_of_pullback_right_qcatIsofibration
        ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
        (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (overSliceSourcePullbackToRightRoofPullback ell x) :
        (⟨pullback ell.hom
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨overSliceRightRoofPullback ell x, inferInstance⟩) := by
  let : SSet.Quasicategory A.obj := A.property
  let : SSet.Quasicategory L.obj := L.property
  let : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
      (qcatIsofibration_qcatArrowCod L)
  let : SSet.Quasicategory
      (overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x))
      (leftRoofEvalRight L (equivEdgeMarking L.obj))
      (leftRoofEvalRight_qcatIsofibration L)
  have hPull := isBicategoricalEquivalence_pullback_right_of_isofibration
    (IsPullback.of_hasPullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
    (IsPullback.of_hasPullback ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
    (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
    (edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    (edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj)
      (ell.hom.app (op ⦋0⦌) x))
    (edgeTargetFiberToOverSliceRightRoof_equivMarking_isBicategoricalEquivalence L
      (ell.hom.app (op ⦋0⦌) x))
  have hMapEq : (IsPullback.of_hasPullback ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).lift
      (pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
      (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
        edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
      (by rw [Category.assoc, edgeTargetFiberToOverSliceRightRoof_comp_leftEval];
          exact pullback.condition) =
      overSliceSourcePullbackToRightRoofPullback ell x := by
    apply pullback.hom_ext <;> simp [overSliceSourcePullbackToRightRoofPullback]
  simpa [hMapEq] using hPull

end OverSliceRightRoofFibration

end UnderSliceLeftRoofFibration
end Infinity
end LeanLCAExactChallenge
