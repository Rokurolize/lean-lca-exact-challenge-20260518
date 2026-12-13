/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.JoyalParameterizedExtension
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.QCatIsofibrationTowerLimit
import LeanLCAExactChallenge.Infinity.QCatMarkedCartesianLifts
import LeanLCAExactChallenge.Infinity.QCatArrowLocalizationBridge
import LeanLCAExactChallenge.Infinity.QCatLeftRoofFiberLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceBasepointAnodyne
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceFibrantReplacement

/-!
# Fiberwise Groupoidification (`hfib`) for `underSliceLeftRoof` & `overSliceRightRoof`

This module develops general quasicategory groupoidification (`allEdges`-localization)
infrastructure and applies it to the fiberwise groupoidification obligation `hfib` in
`QCatLeftRoofRightPullbackEquiv.lean` (via `MarkedCartesianLifts.underSliceLeftRoof_hfib_of_allEdges_localization`
and `MarkedCartesianLifts.overSliceRightRoof_hfib_of_allEdges_localization`):

1. **Section 1 (`PointwiseCoreAndLeftAnodyneAllEdges`)**:
   - Defines `qcatPointwiseCore K Q`, the subcomplex of `(ihom K).obj Q` of simplices whose
     `1`-dimensional edges evaluate to equivalences in `Q` at every vertex of `K`.
   - Proves unconditionally that for every quasicategory `Q` and `m : ℕ`, the boundary restriction
     `qcatPointwiseCore (Δ[m]) Q.obj ⟶ qcatPointwiseCore (∂Δ[m]) Q.obj` is a `LeftFibration`.
   - Deduces via adjunction that every `leftAnodyneExtensions` map `j : X ⟶ Y` induces a trivial
     Kan fibration (`(monomorphisms SSet).rlp`), hence a bicategorical equivalence, on
     `relativeInternalHom (allEdges _) Q.obj`.
   - Concludes **unconditionally**:
     - `allEdges_localization_of_leftAnodyne_to_allEdgesEquiv`
     - `allEdges_localization_of_rightAnodyne_to_allEdgesEquiv` (dual via `SSet.opFunctor`).
2. **Section 2 (`AllEdgesLocalization2of3AndKanReplacement`)**:
   - `mappingLocalization_comp_of_isBicategoricalEquivalence`
   - `allEdges_localization_of_leftAnodyne_factorization`
   - `allEdges_localization_of_rightAnodyne_factorization`
3. **Section 3 (`RoofHfibBridge`)**:
   - `underSliceLeftRoof_hfib_of_leftAnodyne_factorization`
   - `overSliceRightRoof_hfib_of_rightAnodyne_factorization`
   - `underSliceLeftRoof_hfib_of_leftAnodyne_to_mappingSpace`
   - `overSliceRightRoof_hfib_of_rightAnodyne_to_mappingSpace`
-/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace RoofFiberGroupoidification

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement

/-! ## Section 1: Pointwise Core `LeftFibration` & Unconditional Left/Right-Anodyne Groupoidification -/

section PointwiseCoreAndLeftAnodyneAllEdges

private lemma edgeIsEquivalence_of_edge_eq_rfg {X : SSet.{u}}
    {a b c d : X _⦋0⦌} (e₁ : SSet.Edge a b) (e₂ : SSet.Edge c d)
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₂) :
    EdgeIsEquivalence e₁ := by
  have hsrc : a = c := by rw [← e₁.src_eq, h, e₂.src_eq]
  have htgt : b = d := by rw [← e₁.tgt_eq, h, e₂.tgt_eq]
  subst hsrc; subst htgt
  have heq : e₁ = e₂ := by cases e₁; cases e₂; cases h; rfl
  rwa [heq]

/-- The pointwise Kan-core subcomplex of `(ihom K).obj Q`: an `n`-simplex `σ` belongs to
`qcatPointwiseCore K Q` iff for every `1`-simplex `θ : ⦋1⦌ ⟶ ⦋n⦌` and every vertex `t : K _⦋0⦌`,
the edge obtained by evaluating `σ` along `θ` at `t` is an equivalence in `Q`. -/
def qcatPointwiseCore (K Q : SSet.{u}) : SSet.Subcomplex ((ihom K).obj Q) where
  obj U := { σ | ∀ (θ : ⦋1⦌ ⟶ U.unop) (t : K _⦋0⦌),
    EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌) (((ihom K).obj Q).map θ.op σ))) }
  map φ σ hσ θ t := by
    have h := hσ (θ ≫ φ.unop) t
    have heq : ((ihom K).obj Q).map θ.op (((ihom K).obj Q).map φ σ) =
        ((ihom K).obj Q).map (θ ≫ φ.unop).op σ := by
      rw [op_comp, Functor.map_comp_apply]; rfl
    exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' _)
      (congrArg ((internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌)) heq) h

@[simp]
lemma mem_qcatPointwiseCore_iff {K Q : SSet.{u}} {U : SimplexCategoryᵒᵖ}
    {σ : ((ihom K).obj Q).obj U} :
    σ ∈ (qcatPointwiseCore K Q).obj U ↔
      ∀ (θ : ⦋1⦌ ⟶ U.unop) (t : K _⦋0⦌),
        EdgeIsEquivalence (SSet.Edge.mk'
          ((internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌) (((ihom K).obj Q).map θ.op σ))) :=
  Iff.rfl

/-- Evaluation at a vertex `t : K₁ _⦋0⦌` commutes with `internalHomPrecomp i Q`. -/
lemma internalHomPrecomp_comp_evaluationAtVertex {K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂)
    (t : K₁ _⦋0⦌) :
    internalHomPrecomp i Q ≫ internalHomEvaluationAtVertex K₁ Q t =
      internalHomEvaluationAtVertex K₂ Q (i.app (op ⦋0⦌) t) := by
  unfold internalHomPrecomp internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1
  have h1 : (𝟙_ SSet.{u} ◁ (MonoidalClosed.pre i).app Q) ≫
      (K₁.unitHomEquiv.symm t ⊗ₘ 𝟙 ((ihom K₁).obj Q)) =
      (K₁.unitHomEquiv.symm t ▷ ((ihom K₂).obj Q)) ≫ (K₁ ◁ (MonoidalClosed.pre i).app Q) := by
    rw [MonoidalCategory.tensorHom_id]
    exact (MonoidalCategory.whisker_exchange (K₁.unitHomEquiv.symm t) ((MonoidalClosed.pre i).app Q)).symm
  rw [← Category.assoc, h1, Category.assoc]
  have hpre_ev : (K₁ ◁ (MonoidalClosed.pre i).app Q) ≫ (ihom.ev K₁).app Q =
      (i ▷ ((ihom K₂).obj Q)) ≫ (ihom.ev K₂).app Q := by
    rw [← MonoidalClosed.uncurry_eq, ← Category.id_comp ((MonoidalClosed.pre i).app Q),
      MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_id_eq_ev]
  rw [hpre_ev, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
  have ht : K₁.unitHomEquiv.symm t ≫ i = K₂.unitHomEquiv.symm (i.app (op ⦋0⦌) t) := by
    apply (SSet.unitHomEquiv K₂).injective
    rw [Equiv.apply_symm_apply]
    change (K₁.unitHomEquiv.symm t ≫ i).app (op ⦋0⦌) PUnit.unit = i.app (op ⦋0⦌) t
    change i.app (op ⦋0⦌) ((K₁.unitHomEquiv.symm t).app (op ⦋0⦌) PUnit.unit) = i.app (op ⦋0⦌) t
    congr 1
    exact (SSet.unitHomEquiv K₁).apply_symm_apply t
  rw [ht, MonoidalCategory.tensorHom_id]

/-- Any morphism `i : K₁ ⟶ K₂` induces a restriction map
`qcatPointwiseCore K₂ Q ⟶ qcatPointwiseCore K₁ Q`. -/
private lemma qcatPointwiseCore_precomp_mem {K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂)
    (U : SimplexCategoryᵒᵖ) (σ : ((ihom K₂).obj Q).obj U)
    (hσ : σ ∈ (qcatPointwiseCore K₂ Q).obj U) :
    (internalHomPrecomp i Q).app U σ ∈ (qcatPointwiseCore K₁ Q).obj U := by
  rw [mem_qcatPointwiseCore_iff]
  intro θ t
  have hnat0 := ConcreteCategory.congr_hom ((internalHomPrecomp i Q).naturality θ.op) σ
  rw [types_comp_apply, types_comp_apply] at hnat0
  have hnat : ((ihom K₁).obj Q).map θ.op ((internalHomPrecomp i Q).app U σ) =
      (internalHomPrecomp i Q).app (op ⦋1⦌) (((ihom K₂).obj Q).map θ.op σ) := hnat0.symm
  have hcomm : (internalHomEvaluationAtVertex K₁ Q t).app (op ⦋1⦌)
      ((internalHomPrecomp i Q).app (op ⦋1⦌) (((ihom K₂).obj Q).map θ.op σ)) =
      (internalHomEvaluationAtVertex K₂ Q (i.app (op ⦋0⦌) t)).app (op ⦋1⦌)
        (((ihom K₂).obj Q).map θ.op σ) :=
    by
      have hc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (internalHomPrecomp_comp_evaluationAtVertex (Q := Q) i t) (op ⦋1⦌))
        (((ihom K₂).obj Q).map θ.op σ)
      rw [NatTrans.comp_app, types_comp_apply] at hc
      exact hc
  have hev : (internalHomEvaluationAtVertex K₁ Q t).app (op ⦋1⦌)
      (((ihom K₁).obj Q).map θ.op ((internalHomPrecomp i Q).app U σ)) =
      (internalHomEvaluationAtVertex K₂ Q (i.app (op ⦋0⦌) t)).app (op ⦋1⦌)
        (((ihom K₂).obj Q).map θ.op σ) :=
    (congrArg ((internalHomEvaluationAtVertex K₁ Q t).app (op ⦋1⦌)) hnat).trans hcomm
  exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' _) hev (hσ θ (i.app (op ⦋0⦌) t))

def qcatPointwiseCoreRestriction {K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂) :
    (qcatPointwiseCore K₂ Q : SSet.{u}) ⟶ (qcatPointwiseCore K₁ Q : SSet.{u}) :=
  SSet.Subcomplex.lift ((qcatPointwiseCore K₂ Q).ι ≫ internalHomPrecomp i Q) (by
    rintro U _ ⟨σ, rfl⟩
    exact qcatPointwiseCore_precomp_mem i U σ.1 σ.2)

lemma qcatPointwiseCoreRestriction_comp_ι {K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂) :
    qcatPointwiseCoreRestriction i ≫ (qcatPointwiseCore K₁ Q).ι =
      (qcatPointwiseCore K₂ Q).ι ≫ internalHomPrecomp i Q :=
  SSet.Subcomplex.lift_ι _ _

private lemma mem_qcatPointwiseCore_of_faces_two {K Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : ((ihom K).obj Q) _⦋2⦌)
    (hfaces : ∀ t : K _⦋0⦌,
      let τ : Q _⦋2⦌ := (internalHomEvaluationAtVertex K Q t).app (op ⦋2⦌) σ
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 τ)) ∧
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 τ)) ∧
      EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 τ))) :
    σ ∈ (qcatPointwiseCore K Q).obj (op ⦋2⦌) := by
  rw [mem_qcatPointwiseCore_iff]
  intro θ t
  let τ : Q _⦋2⦌ := (internalHomEvaluationAtVertex K Q t).app (op ⦋2⦌) σ
  have hnat : (internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌) (((ihom K).obj Q).map θ.op σ) =
      Q.map θ.op τ :=
    NatTrans.naturality_apply (internalHomEvaluationAtVertex K Q t) θ.op σ
  refine edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' (Q.map θ.op τ)) hnat ?_
  have h0le1 : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (by decide)
  have hθ0 : (θ.toOrderHom 0).val < 3 := (θ.toOrderHom 0).isLt
  have hθ1 : (θ.toOrderHom 1).val < 3 := (θ.toOrderHom 1).isLt
  by_cases hdeg : θ.toOrderHom 0 = θ.toOrderHom 1
  · have hθ : θ = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ (θ.toOrderHom 0) := by
      ext j; fin_cases j <;> simp [hdeg]
    have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext j; fin_cases j <;> rfl
    let v0 : Q _⦋0⦌ := Q.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (θ.toOrderHom 0)).op τ
    have hmap : Q.map θ.op τ =
        (SSet.Edge.id v0).edge := by
      rw [hθ, hconst_eq, op_comp, Functor.map_comp_apply]; rfl
    exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.id v0) hmap (edgeIsEquivalence_id v0)
  · obtain ⟨hd2, hd0, hd1⟩ := hfaces t
    have hlt : (θ.toOrderHom 0).val < (θ.toOrderHom 1).val :=
      lt_of_le_of_ne h0le1 (fun h ↦ hdeg (Fin.ext h))
    have hcases :
        ((θ.toOrderHom 0).val = 0 ∧ (θ.toOrderHom 1).val = 1) ∨
        ((θ.toOrderHom 0).val = 1 ∧ (θ.toOrderHom 1).val = 2) ∨
        ((θ.toOrderHom 0).val = 0 ∧ (θ.toOrderHom 1).val = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hθ : θ = SimplexCategory.δ (2 : Fin 3) := by
        ext j; fin_cases j
        · exact h0
        · exact h1
      rw [hθ]; exact hd2
    · have hθ : θ = SimplexCategory.δ (0 : Fin 3) := by
        ext j; fin_cases j
        · exact h0
        · exact h1
      rw [hθ]; exact hd0
    · have hθ : θ = SimplexCategory.δ (1 : Fin 3) := by
        ext j; fin_cases j
        · exact h0
        · exact h1
      rw [hθ]; exact hd1

private lemma mem_qcatPointwiseCore_of_horn_ge_three {K Q : SSet.{u}}
    (d : ℕ) (k : Fin (d + 4))
    (g : (Δ[d + 3] : SSet.{u}) ⟶ (ihom K).obj Q)
    (hg : SSet.Subcomplex.range ((SSet.horn (d + 3) k).ι ≫ g) ≤ qcatPointwiseCore K Q) :
    SSet.Subcomplex.range g ≤ qcatPointwiseCore K Q := by
  rintro ⟨⟨r⟩⟩ _ ⟨α, rfl⟩
  rw [mem_qcatPointwiseCore_iff]
  intro θ t
  let β : ⦋1⦌ ⟶ ⦋d + 3⦌ := θ ≫ SSet.stdSimplex.objEquiv α
  have hex : ∃ j : Fin (d + 4), j ≠ k ∧ j ≠ β.toOrderHom 0 ∧ j ≠ β.toOrderHom 1 := by
    have hcard : ({k, β.toOrderHom 0, β.toOrderHom 1} : Finset (Fin (d + 4))).card ≤ 3 := by
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hlt : ({k, β.toOrderHom 0, β.toOrderHom 1} : Finset (Fin (d + 4))).card <
        (Finset.univ : Finset (Fin (d + 4))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ⟨j, hj.1, hj.2.1, hj.2.2⟩
  obtain ⟨j, hjk, hj0, hj1⟩ := hex
  have hmem : SSet.stdSimplex.objEquiv.symm β ∈ (SSet.horn (d + 3) k).obj (op ⦋1⦌) := by
    rw [SSet.horn_obj]
    change Set.range (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm β)).toOrderHom ∪ {k} ≠
      Set.univ
    rw [Equiv.apply_symm_apply]
    intro huniv
    have hj_in : j ∈ Set.range β.toOrderHom ∪ {k} := by rw [huniv]; trivial
    rcases hj_in with ⟨a, ha⟩ | hjk'
    · fin_cases a
      · exact hj0 ha.symm
      · exact hj1 ha.symm
    · exact hjk hjk'
  have hmem_core := hg (op ⦋1⦌) ⟨⟨SSet.stdSimplex.objEquiv.symm β, hmem⟩, rfl⟩
  have hspec := hmem_core (𝟙 ⦋1⦌) t
  have hmap_eq : ((ihom K).obj Q).map θ.op (g.app (op ⦋r⦌) α) =
      ((ihom K).obj Q).map (𝟙 ⦋1⦌).op
        (((SSet.horn (d + 3) k).ι ≫ g).app (op ⦋1⦌) ⟨SSet.stdSimplex.objEquiv.symm β, hmem⟩) := by
    rw [op_id, Functor.map_id_apply]
    change ((ihom K).obj Q).map θ.op (g.app (op ⦋r⦌) α) = g.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm β)
    rw [← NatTrans.naturality_apply g θ.op α]
    congr 1
  exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' _)
    (congrArg ((internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌)) hmap_eq) hspec

private lemma mem_qcatPointwiseCore_of_horn_two {K Q : SSet.{u}} [SSet.Quasicategory Q]
    (k : Fin 3)
    (g : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj Q)
    (hg : SSet.Subcomplex.range ((SSet.horn 2 k).ι ≫ g) ≤ qcatPointwiseCore K Q) :
    SSet.Subcomplex.range g ≤ qcatPointwiseCore K Q := by
  have htop : SSet.yonedaEquiv g ∈ (qcatPointwiseCore K Q).obj (op ⦋2⦌) := by
    apply mem_qcatPointwiseCore_of_faces_two
    intro t
    have hface : ∀ j : Fin 3, j ≠ k →
        EdgeIsEquivalence (SSet.Edge.mk'
          (Q.δ j ((internalHomEvaluationAtVertex K Q t).app (op ⦋2⦌) (SSet.yonedaEquiv g)))) := by
      intro j hjk
      have hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈
          (SSet.horn 2 k).obj (op ⦋1⦌) := by
        rw [SSet.horn_obj]
        change Set.range (SSet.stdSimplex.objEquiv.{u}
            (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ j))).toOrderHom ∪ {k} ≠ Set.univ
        rw [Equiv.apply_symm_apply]
        intro huniv
        have hj_in : j ∈ Set.range (SimplexCategory.δ j).toOrderHom ∪ {k} := by
          rw [huniv]; trivial
        rcases hj_in with ⟨a, ha⟩ | hjk'
        · exact Fin.succAbove_ne j a ha
        · exact hjk hjk'
      have hspec := hg (op ⦋1⦌) ⟨⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩, rfl⟩
        (𝟙 ⦋1⦌) t
      have heq : Q.δ j ((internalHomEvaluationAtVertex K Q t).app (op ⦋2⦌) (SSet.yonedaEquiv g)) =
          (internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌)
            (((ihom K).obj Q).map (𝟙 ⦋1⦌).op
              (((SSet.horn 2 k).ι ≫ g).app (op ⦋1⦌)
                ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩)) := by
        rw [op_id, Functor.map_id_apply]
        have h1 : Q.δ j ((internalHomEvaluationAtVertex K Q t).app (op ⦋2⦌) (SSet.yonedaEquiv g)) =
            (internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌)
              (((ihom K).obj Q).map (SimplexCategory.δ j).op (SSet.yonedaEquiv g)) :=
          (ConcreteCategory.congr_hom
            ((internalHomEvaluationAtVertex K Q t).naturality (SimplexCategory.δ j).op)
            (SSet.yonedaEquiv g)).symm
        have h2 : ((ihom K).obj Q).map (SimplexCategory.δ j).op (SSet.yonedaEquiv g) =
            g.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j)) := by
          have hg := (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ j).op)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm
          refine hg.trans (congrArg (g.app (op ⦋1⦌)) ?_)
          apply SSet.stdSimplex.objEquiv.injective
          change SimplexCategory.δ j ≫ 𝟙 ⦋2⦌ = _
          rw [Equiv.apply_symm_apply, Category.comp_id]
        rw [h1, h2]; rfl
      exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' _) heq hspec
    have h23 := edgeIsEquivalence_twoOfThree
      ((internalHomEvaluationAtVertex K Q t).app (op ⦋2⦌) (SSet.yonedaEquiv g))
    fin_cases k
    · have h2 := hface 2 (by decide)
      have h1 := hface 1 (by decide)
      exact ⟨h2, h23.2.1 h2 h1, h1⟩
    · have h2 := hface 2 (by decide)
      have h0 := hface 0 (by decide)
      exact ⟨h2, h0, h23.1 h2 h0⟩
    · have h0 := hface 0 (by decide)
      have h1 := hface 1 (by decide)
      exact ⟨h23.2.2 h0 h1, h0, h1⟩
  rintro ⟨⟨r⟩⟩ _ ⟨α, rfl⟩
  have hmap : g.app (op ⦋r⦌) α =
      ((ihom K).obj Q).map (SSet.stdSimplex.objEquiv α).op (SSet.yonedaEquiv g) := by
    change g.app (op ⦋r⦌) α =
      ((ihom K).obj Q).map (SSet.stdSimplex.objEquiv α).op
        (g.app (op ⦋2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
    rw [← NatTrans.naturality_apply g (SSet.stdSimplex.objEquiv α).op]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv α = SSet.stdSimplex.objEquiv α ≫ 𝟙 ⦋2⦌
    rw [Category.comp_id]
  rw [hmap]
  exact (qcatPointwiseCore K Q).map (SSet.stdSimplex.objEquiv α).op htop

/-- Transpose of a map `f : X ⟶ (ihom K).obj Q` to `K ⟶ (ihom X).obj Q`. -/
def transposeIHom {X K Q : SSet.{u}} (f : X ⟶ (ihom K).obj Q) :
    K ⟶ (ihom X).obj Q :=
  MonoidalClosed.curry ((β_ X K).hom ≫ MonoidalClosed.uncurry f)

lemma transposeIHom_involutive {X K Q : SSet.{u}} (f : X ⟶ (ihom K).obj Q) :
    transposeIHom (transposeIHom f) = f := by
  unfold transposeIHom
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp]

lemma transposeIHom_natural_left {X₁ X₂ K Q : SSet.{u}} (j : X₁ ⟶ X₂)
    (f : X₂ ⟶ (ihom K).obj Q) :
    transposeIHom (j ≫ f) = transposeIHom f ≫ internalHomPrecomp j Q := by
  unfold transposeIHom internalHomPrecomp
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]

lemma transposeIHom_natural_right {X K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂)
    (f : X ⟶ (ihom K₂).obj Q) :
    transposeIHom (f ≫ internalHomPrecomp i Q) = i ≫ transposeIHom f := by
  unfold transposeIHom internalHomPrecomp
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rw [← Category.id_comp ((MonoidalClosed.pre i).app Q), MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_id_eq_ev]
  have hbr : (β_ X K₁).hom ≫ (i ▷ X) = (X ◁ i) ≫ (β_ X K₂).hom :=
    (BraidedCategory.braiding_naturality_right X i).symm
  have hexch : (i ▷ X) ≫ (K₂ ◁ f) = (K₁ ◁ f) ≫ (i ▷ ((ihom K₂).obj Q)) :=
    (MonoidalCategory.whisker_exchange i f).symm
  rw [← Category.assoc (K₁ ◁ f), ← hexch, ← Category.assoc (β_ X K₁).hom,
    ← Category.assoc (β_ X K₁).hom, hbr, Category.assoc, Category.assoc,
    ← MonoidalClosed.uncurry_eq]

lemma internalHomVertexMap_transposeIHom {X K Q : SSet.{u}} (f : X ⟶ (ihom K).obj Q)
    (t : K _⦋0⦌) :
    internalHomVertexMap X Q ((transposeIHom f).app (op ⦋0⦌) t) =
      f ≫ internalHomEvaluationAtVertex K Q t := by
  unfold internalHomVertexMap MonoidalClosed.uncurry' transposeIHom internalHomEvaluationAtVertex
  have ht : ((ihom X).obj Q).unitHomEquiv.symm
      ((MonoidalClosed.curry ((β_ X K).hom ≫ MonoidalClosed.uncurry f)).app (op ⦋0⦌) t) =
      K.unitHomEquiv.symm t ≫ MonoidalClosed.curry ((β_ X K).hom ≫ MonoidalClosed.uncurry f) := by
    apply (SSet.unitHomEquiv ((ihom X).obj Q)).injective
    rw [Equiv.apply_symm_apply]
    symm
    change (MonoidalClosed.curry ((β_ X K).hom ≫ MonoidalClosed.uncurry f)).app (op ⦋0⦌)
      ((K.unitHomEquiv.symm t).app (op ⦋0⦌) PUnit.unit) = _
    congr 1
    exact (SSet.unitHomEquiv K).apply_symm_apply t
  rw [ht, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hrhs : f ≫ (λ_ ((ihom K).obj Q)).inv ≫ (K.unitHomEquiv.symm t ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫
      (ihom.ev K).app Q =
      ((λ_ X).inv ≫ (K.unitHomEquiv.symm t ▷ X)) ≫ MonoidalClosed.uncurry f := by
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      MonoidalCategory.tensorHom_id]
    have hexch : (𝟙_ SSet.{u} ◁ f) ≫ (K.unitHomEquiv.symm t ▷ ((ihom K).obj Q)) =
        (K.unitHomEquiv.symm t ▷ X) ≫ (K ◁ f) :=
      (MonoidalCategory.whisker_exchange (K.unitHomEquiv.symm t) f).symm
    rw [← Category.assoc (𝟙_ SSet.{u} ◁ f), hexch, Category.assoc, ← MonoidalClosed.uncurry_eq,
      ← Category.assoc]
  rw [hrhs, ← Category.assoc (X ◁ K.unitHomEquiv.symm t), ← Category.assoc (ρ_ X).inv]
  congr 1

/-- Fundamental strict correspondence: `f : X ⟶ (ihom K).obj Q` lands in `qcatPointwiseCore K Q`
if and only if `transposeIHom f : K ⟶ (ihom X).obj Q` lands in `relativeInternalHom (allEdges X) Q`. -/
lemma range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom
    {X K Q : SSet.{u}} (f : X ⟶ (ihom K).obj Q) :
    SSet.Subcomplex.range f ≤ qcatPointwiseCore K Q ↔
      SSet.Subcomplex.range (transposeIHom f) ≤ relativeInternalHom (allEdges X) Q := by
  constructor
  · intro hf
    rintro ⟨⟨n⟩⟩ _ ⟨α, rfl⟩
    refine (mem_fullSubcomplexOnVertices_iff _ _ _).2 fun i ↦ ?_
    intro e _
    let t : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op α
    have hnat0 := ConcreteCategory.congr_hom
      ((transposeIHom f).naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) α
    rw [types_comp_apply, types_comp_apply] at hnat0
    have hnat : ((ihom X).obj Q).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        ((transposeIHom f).app (op ⦋n⦌) α) = (transposeIHom f).app (op ⦋0⦌) t := hnat0.symm
    have hv : internalHomVertexMap X Q (((ihom X).obj Q).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        ((transposeIHom f).app (op ⦋n⦌) α)) = f ≫ internalHomEvaluationAtVertex K Q t :=
      (congrArg (internalHomVertexMap X Q) hnat).trans (internalHomVertexMap_transposeIHom f t)
    rw [hv]
    have hmem := hf (op ⦋1⦌) ⟨e, rfl⟩ (𝟙 ⦋1⦌) t
    rw [op_id, Functor.map_id_apply] at hmem
    have heq : ((SSet.Edge.mk' e).map (f ≫ internalHomEvaluationAtVertex K Q t)).edge =
        (SSet.Edge.mk' ((internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌) (f.app (op ⦋1⦌) e))).edge := by
      change (f ≫ internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌) e = _
      rw [NatTrans.comp_app, types_comp_apply]; rfl
    exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' _) heq hmem
  · intro ht
    rintro ⟨⟨n⟩⟩ _ ⟨σ, rfl⟩
    rw [mem_qcatPointwiseCore_iff]
    intro θ t
    have hmem_t : (transposeIHom f).app (op ⦋0⦌) t ∈
        (relativeInternalHom (allEdges X) Q).obj (op ⦋0⦌) :=
      ht (op ⦋0⦌) ⟨t, rfl⟩
    have hinv : InvertsMarkedEdges (allEdges X)
        (internalHomVertexMap X Q ((transposeIHom f).app (op ⦋0⦌) t)) :=
      (mem_relativeInternalHom_zero_iff (allEdges X) Q _).1 hmem_t
    rw [internalHomVertexMap_transposeIHom] at hinv
    have hmap0 := ConcreteCategory.congr_hom (f.naturality θ.op) σ
    rw [types_comp_apply, types_comp_apply] at hmap0
    have hmap : ((ihom K).obj Q).map θ.op (f.app (op ⦋n⦌) σ) =
        f.app (op ⦋1⦌) (X.map θ.op σ) := hmap0.symm
    have heq : (internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌)
        (((ihom K).obj Q).map θ.op (f.app (op ⦋n⦌) σ)) =
        (f ≫ internalHomEvaluationAtVertex K Q t).app (op ⦋1⦌) (X.map θ.op σ) := by
      rw [hmap]; rfl
    exact edgeIsEquivalence_of_edge_eq_rfg _
      ((SSet.Edge.mk' (X.map θ.op σ)).map (f ≫ internalHomEvaluationAtVertex K Q t))
      heq (hinv (X.map θ.op σ) trivial)

/-- On `Δ[1]`, `equivalenceEdgeInternalHom Q` is contained in `relativeInternalHom (allEdges Δ[1]) Q`. -/
private lemma equivalenceEdgeInternalHom_le_relativeInternalHom_allEdges (Q : SSet.{u}) :
    equivalenceEdgeInternalHom Q ≤ relativeInternalHom (allEdges (Δ[1] : SSet.{u})) Q := by
  intro U σ hσ
  refine (mem_fullSubcomplexOnVertices_iff _ _ _).2 fun i ↦ ?_
  intro e _
  have hmem0 : ((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ ∈
      (equivalenceEdgeInternalHom Q).obj (op ⦋0⦌) :=
    (equivalenceEdgeInternalHom Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op hσ
  have heq_id : EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomVertexMap (Δ[1] : SSet.{u}) Q
        (((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ)).app
          (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
    have hv := (mem_fullSubcomplexOnVertices_iff _ _ _).1 hmem0 0
    exact edgeIsEquivalence_of_edge_eq_rfg _ _ rfl hv
  let β : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv e
  have h0le1 : β.toOrderHom 0 ≤ β.toOrderHom 1 := β.toOrderHom.monotone (by decide)
  have h0lt := (β.toOrderHom 0).isLt
  have h1lt := (β.toOrderHom 1).isLt
  by_cases hdeg : β.toOrderHom 0 = β.toOrderHom 1
  · have hβ : β = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ (β.toOrderHom 0) := by
      ext j; fin_cases j <;> simp [hdeg]
    have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext j; fin_cases j <;> rfl
    have he_eq : e = (Δ[1] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (β.toOrderHom 0))) := by
      apply SSet.stdSimplex.objEquiv.injective
      rw [← hconst_eq]
      exact hβ
    rw [he_eq]
    let g0 := internalHomVertexMap (Δ[1] : SSet.{u}) Q
      (((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ)
    let x0 := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (β.toOrderHom 0))
    have hnat : g0.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op x0) =
        (SSet.Edge.id (g0.app (op ⦋0⦌) x0)).edge :=
      NatTrans.naturality_apply g0 (SimplexCategory.σ (0 : Fin 1)).op x0
    exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.id (g0.app (op ⦋0⦌) x0))
      hnat (edgeIsEquivalence_id (g0.app (op ⦋0⦌) x0))
  · have hβ_id : β = 𝟙 ⦋1⦌ := by
      ext j
      have hlt : (β.toOrderHom 0).val < (β.toOrderHom 1).val :=
        lt_of_le_of_ne h0le1 (fun h ↦ hdeg (Fin.ext h))
      have h0lt' : (β.toOrderHom 0).val < 2 := h0lt
      have h1lt' : (β.toOrderHom 1).val < 2 := h1lt
      fin_cases j <;> simp <;> omega
    have he_eq : e = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply SSet.stdSimplex.objEquiv.injective
      simpa [β] using hβ_id
    rw [he_eq]
    exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' _) rfl heq_id

/-- Evaluating `Z ⟶ (ihom Δ[0]).obj Q` at the unique vertex `pt0 : Δ[0] _⦋0⦌` is monic on
morphisms into `(ihom Δ[0]).obj Q`. -/
private lemma internalHomEvaluationAtVertex_pt0_cancel {Z Q : SSet.{u}}
    {k₁ k₂ : Z ⟶ (ihom (Δ[0] : SSet.{u})).obj Q}
    (h : k₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        k₂ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) :
    k₁ = k₂ := by
  let pt0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have : IsIso ((Δ[0] : SSet.{u}).unitHomEquiv.symm pt0) := by
    refine ⟨⟨CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}), ?_, ?_⟩⟩
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.objEquiv.injective; ext j
      have h1 : ((SSet.stdSimplex.objEquiv
          ((CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
            (Δ[0] : SSet.{u}).unitHomEquiv.symm pt0).app U x)).toOrderHom j).val < 1 :=
        ((SSet.stdSimplex.objEquiv _).toOrderHom j).isLt
      have h2 : ((SSet.stdSimplex.objEquiv x).toOrderHom j).val < 1 :=
        ((SSet.stdSimplex.objEquiv _).toOrderHom j).isLt
      change ((SSet.stdSimplex.objEquiv _).toOrderHom j).val = ((SSet.stdSimplex.objEquiv x).toOrderHom j).val
      omega
  have hun : ∀ (k : Z ⟶ (ihom (Δ[0] : SSet.{u})).obj Q),
      k ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q pt0 =
        (λ_ Z).inv ≫ (((Δ[0] : SSet.{u}).unitHomEquiv.symm pt0) ▷ Z) ≫
          MonoidalClosed.uncurry k := by
    intro k
    unfold internalHomEvaluationAtVertex
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      MonoidalCategory.tensorHom_id]
    have hexch : (𝟙_ SSet.{u} ◁ k) ≫
        ((Δ[0] : SSet.{u}).unitHomEquiv.symm pt0 ▷ ((ihom (Δ[0] : SSet.{u})).obj Q)) =
        ((Δ[0] : SSet.{u}).unitHomEquiv.symm pt0 ▷ Z) ≫ ((Δ[0] : SSet.{u}) ◁ k) :=
      MonoidalCategory.whisker_exchange _ k
    have hunc : ((Δ[0] : SSet.{u}) ◁ k) ≫ (ihom.ev (Δ[0] : SSet.{u})).app Q =
        MonoidalClosed.uncurry k := (MonoidalClosed.uncurry_eq k).symm
    rw [← Category.assoc (𝟙_ SSet.{u} ◁ k), hexch, Category.assoc, hunc]
  apply MonoidalClosed.uncurry_injective
  rw [hun k₁, hun k₂] at h
  have h1 := (cancel_epi (λ_ Z).inv).1 h
  exact (cancel_epi (((Δ[0] : SSet.{u}).unitHomEquiv.symm pt0) ▷ Z)).1 h1

/-- **Core Left-Fibration Theorem**: for every quasicategory `Q` and `m : ℕ`, the boundary
restriction `qcatPointwiseCore (Δ[m]) Q.obj ⟶ qcatPointwiseCore (∂Δ[m]) Q.obj` is a
`LeftFibration`. -/
theorem qcatPointwiseCore_boundaryRestriction_leftFibration
    (Q : SSet.QCat.{u}) (m : ℕ) :
    LeftFibration (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι) := by
  have : SSet.Quasicategory Q.obj := Q.property
  refine ⟨fun A B i hi ↦ ?_⟩
  cases hi with
  | @intro n k hk =>
    constructor
    intro u v sq
    by_cases hk0 : 0 < k
    · -- Case 1: inner horn `0 < k < n + 1`.
      have hn1 : 1 ≤ n := by
        have h1 : (0 : ℕ) < k.val := hk0
        have h2 : k.val < n + 1 := hk
        omega
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      have hInner : SSet.InnerFibration
          (internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj) :=
        (qcatIsofibration_functorQCatRestriction (SSet.boundary.{u} m).ι Q).innerFibration
      have hsq_amb : CommSq
          (u ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι)
          (SSet.horn (d + 2) k).ι
          (internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj)
          (v ≫ (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι) := by
        refine ⟨?_⟩
        rw [Category.assoc, ← qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc,
          sq.w, Category.assoc]
      have : HasLiftingProperty (SSet.horn (d + 2) k).ι
          (internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj) :=
        hInner.mem _ (SSet.horn_ι_mem_innerHornInclusions hk0 hk)
      obtain ⟨⟨hl⟩⟩ := this.sq_hasLift hsq_amb
      have hrange : SSet.Subcomplex.range hl.l ≤ qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
        have hhorn_range : SSet.Subcomplex.range ((SSet.horn (d + 2) k).ι ≫ hl.l) ≤
            qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
          rw [hl.fac_left]
          rintro U _ ⟨x, rfl⟩
          exact (u.app U x).2
        cases d with
        | zero => exact mem_qcatPointwiseCore_of_horn_two k hl.l hhorn_range
        | succ d' => exact mem_qcatPointwiseCore_of_horn_ge_three d' k hl.l hhorn_range
      let l : (Δ[d + 2] : SSet.{u}) ⟶ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
        SSet.Subcomplex.lift hl.l hrange
      refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
      · apply (cancel_mono (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact hl.fac_left
      · apply (cancel_mono (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι).1
        rw [Category.assoc, qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc,
          SSet.Subcomplex.lift_ι]; exact hl.fac_right
    · have hk_zero : k = 0 := Fin.ext (by
        exact Nat.eq_zero_of_not_pos (fun h ↦ hk0 h))
      subst hk_zero
      cases n with
      | zero =>
        -- Case 2: `Λ[1, 0] ↪ Δ[1]`. Transpose to `(∂Δ[m] ↪ Δ[m])` against `equivEdgeEval₀ Q.obj`.
        let v_amb : (Δ[1] : SSet.{u}) ⟶ (ihom (∂Δ[m] : SSet.{u})).obj Q.obj :=
          v ≫ (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι
        let u_amb : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ (ihom (Δ[m] : SSet.{u})).obj Q.obj :=
          u ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι
        have hv_rel : SSet.Subcomplex.range (transposeIHom v_amb) ≤
            equivalenceEdgeInternalHom Q.obj := by
          have hv_core : SSet.Subcomplex.range v_amb ≤
              qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj := by
            rintro U _ ⟨x, rfl⟩; exact (v.app U x).2
          have hv_all := (range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom v_amb).1
            hv_core
          rintro ⟨⟨r⟩⟩ _ ⟨α, rfl⟩
          have hmem := hv_all (op ⦋r⦌) ⟨α, rfl⟩
          dsimp only [equivalenceEdgeInternalHom]
          rw [mem_fullSubcomplexOnVertices_iff]
          intro j
          have hj := (mem_fullSubcomplexOnVertices_iff _ _ _).1 hmem j
          exact edgeIsEquivalence_of_edge_eq_rfg (SSet.Edge.mk' _)
            ((SSet.Edge.mk' (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).map _) rfl
            (hj (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) trivial)
        let f' : (∂Δ[m] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Q.obj : SSet.{u}) :=
          SSet.Subcomplex.lift (transposeIHom v_amb) hv_rel
        let v0_horn : (Δ[0] : SSet.{u}) ⟶ (Λ[1, (0 : Fin 2)] : SSet.{u}) :=
          SSet.Subcomplex.lift (SSet.stdSimplex.δ (1 : Fin 2)) (by
            rintro ⟨⟨r⟩⟩ _ ⟨α, rfl⟩
            rw [SSet.horn_obj]
            intro huniv
            have h1_in : (1 : Fin 2) ∈ Set.range
                (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋r⦌) α)) ∪
                {(0 : Fin 2)} := by rw [huniv]; trivial
            rcases h1_in with ⟨a, ha⟩ | h01
            · exact Fin.succAbove_ne (1 : Fin 2) _ ha
            · exact absurd h01 (by decide))
        have hv0_ι : v0_horn ≫ (SSet.horn 1 (0 : Fin 2)).ι = SSet.stdSimplex.δ (1 : Fin 2) :=
          SSet.Subcomplex.lift_ι _ _
        have hv0_epi : ∀ {Z : SSet.{u}} (a b : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ Z),
            v0_horn ≫ a = v0_horn ≫ b → a = b := by
          intro Z a b hab
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          have hx0 : x = v0_horn.app U (SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
            apply Subtype.ext
            apply SSet.stdSimplex.objEquiv.injective
            ext j
            have hne1 : (SSet.stdSimplex.objEquiv x.1).toOrderHom j ≠ 1 := by
              intro h1
              let y0 : (Δ[1] : SSet.{u}).obj U := x.1
              have hmem : y0 ∈ (SSet.horn 1 (0 : Fin 2)).obj U := x.2
              rw [SSet.horn_obj] at hmem
              apply hmem
              ext y
              simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
              fin_cases y
              · exact Or.inr rfl
              · exact Or.inl ⟨j, h1⟩
            have hlt : ((SSet.stdSimplex.objEquiv x.1).toOrderHom j).val < 2 :=
              ((SSet.stdSimplex.objEquiv x.1).toOrderHom j).isLt
            have hne1' : ((SSet.stdSimplex.objEquiv x.1).toOrderHom j).val ≠ 1 :=
              fun h ↦ hne1 (Fin.ext h)
            change ((SSet.stdSimplex.objEquiv x.1).toOrderHom j).val = 0
            omega
          rw [hx0]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hab U) _
        let pt0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
        let g' : (Δ[m] : SSet.{u}) ⟶ Q.obj :=
          transposeIHom (v0_horn ≫ u_amb) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q.obj pt0
        have hev0_eq : internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) Q.obj ≫
            internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q.obj pt0 =
            internalHomEdgeEval₀ Q.obj := by
          rw [internalHomPrecomp_comp_evaluationAtVertex]
          rfl
        have hsq' : CommSq f' (SSet.boundary.{u} m).ι (equivEdgeEval₀ Q.obj) g' := by
          refine ⟨?_⟩
          dsimp only [f', g', equivEdgeEval₀]
          rw [← Category.assoc, SSet.Subcomplex.lift_ι, ← hev0_eq, ← Category.assoc,
            ← transposeIHom_natural_left, ← hv0_ι, Category.assoc]
          have hsq_amb : (SSet.horn 1 (0 : Fin 2)).ι ≫ v_amb =
              u_amb ≫ internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj := by
            dsimp only [u_amb, v_amb]
            rw [← Category.assoc, ← sq.w, Category.assoc, qcatPointwiseCoreRestriction_comp_ι,
              ← Category.assoc]
          rw [hsq_amb, ← Category.assoc, transposeIHom_natural_right, Category.assoc]
        have : HasLiftingProperty (SSet.boundary.{u} m).ι (equivEdgeEval₀ Q.obj) :=
          equivEdgeEval₀_mem_monomorphisms_rlp Q.obj (SSet.boundary.{u} m).ι inferInstance
        obtain ⟨⟨hl'⟩⟩ := this.sq_hasLift hsq'
        let l_amb : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[m] : SSet.{u})).obj Q.obj :=
          transposeIHom (hl'.l ≫ (equivalenceEdgeInternalHom Q.obj).ι)
        have hl_core : SSet.Subcomplex.range l_amb ≤ qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
          rw [range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom]
          dsimp only [l_amb]
          rw [transposeIHom_involutive]
          rintro U _ ⟨x, rfl⟩
          exact equivalenceEdgeInternalHom_le_relativeInternalHom_allEdges Q.obj U (hl'.l.app U x).2
        let l : (Δ[1] : SSet.{u}) ⟶ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
          SSet.Subcomplex.lift l_amb hl_core
        refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
        · apply (cancel_mono (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι).1
          rw [Category.assoc, SSet.Subcomplex.lift_ι]
          apply hv0_epi
          rw [← Category.assoc, hv0_ι]
          have htr : transposeIHom (SSet.stdSimplex.δ (1 : Fin 2) ≫ l_amb) =
              transposeIHom (v0_horn ≫ u_amb) := by
            rw [transposeIHom_natural_left]
            dsimp only [l_amb]
            rw [transposeIHom_involutive]
            -- Both sides are maps `Δ[m] ⟶ (ihom Δ[0]).obj Q.obj`; postcomposing with
            -- `internalHomEvaluationAtVertex Δ[0] Q.obj pt0` (which is injective on morphisms!)
            -- agrees by `hl'.fac_right`.
            have hfac : (hl'.l ≫ (equivalenceEdgeInternalHom Q.obj).ι ≫
                internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) Q.obj) ≫
                internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q.obj pt0 =
                transposeIHom (v0_horn ≫ u_amb) ≫
                internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q.obj pt0 := by
              rw [Category.assoc, Category.assoc, hev0_eq]
              exact hl'.fac_right
            exact internalHomEvaluationAtVertex_pt0_cancel hfac
          have hinv := congrArg transposeIHom htr
          rwa [transposeIHom_involutive, transposeIHom_involutive] at hinv
        · apply (cancel_mono (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι).1
          rw [Category.assoc, qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc,
            SSet.Subcomplex.lift_ι]
          have htr : transposeIHom (l_amb ≫ internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj) =
              transposeIHom v_amb := by
            rw [transposeIHom_natural_right]
            dsimp only [l_amb]
            rw [transposeIHom_involutive, ← Category.assoc, hl'.fac_left]
            exact SSet.Subcomplex.lift_ι _ _
          have hinv := congrArg transposeIHom htr
          rwa [transposeIHom_involutive, transposeIHom_involutive] at hinv
      | succ d =>
        -- Case 3: `Λ[d + 2, 0] ↪ Δ[d + 2]`. Use `hasParameterizedSpecialLeftHornFillers_of_specialLeftHornFillers`.
        let u_amb : (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ⟶ (ihom (Δ[m] : SSet.{u})).obj Q.obj :=
          u ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι
        let v_amb : (Δ[d + 2] : SSet.{u}) ⟶ (ihom (∂Δ[m] : SSet.{u})).obj Q.obj :=
          v ≫ (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι
        let u_unc : (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ Q.obj :=
          (β_ _ _).hom ≫ MonoidalClosed.uncurry u_amb
        let v_unc : (Δ[d + 2] : SSet.{u}) ⊗ (∂Δ[m] : SSet.{u}) ⟶ Q.obj :=
          (β_ _ _).hom ≫ MonoidalClosed.uncurry v_amb
        have hcompat : ((Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) ◁ (SSet.boundary.{u} m).ι) ≫ u_unc =
            ((SSet.horn (d + 2) (0 : Fin (d + 3))).ι ▷ (∂Δ[m] : SSet.{u})) ≫ v_unc := by
          dsimp only [u_unc, v_unc]
          rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
            ← MonoidalClosed.uncurry_pre_app]
          rw [← Category.assoc, BraidedCategory.braiding_naturality_left,
            Category.assoc (β_ (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u}) (∂Δ[m] : SSet.{u})).hom,
            ← MonoidalClosed.uncurry_natural_left]
          congr 2
          dsimp only [u_amb, v_amb]
          change u ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι ≫
              internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj = _
          rw [← qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc, sq.w, Category.assoc]
        let P := SSet.Subcomplex.unionProd.isPushout
          (SSet.horn.{u} (d + 2) (0 : Fin (d + 3))) (SSet.boundary.{u} m)
        let a : (SSet.Subcomplex.unionProd.{u} Λ[d + 2, (0 : Fin (d + 3))] ∂Δ[m] : SSet.{u}) ⟶ Q.obj :=
          P.desc v_unc u_unc hcompat.symm
        have ha_ι1 : SSet.Subcomplex.unionProd.ι₁ _ _ ≫ a = v_unc := P.inl_desc v_unc u_unc hcompat.symm
        have ha_ι2 : SSet.Subcomplex.unionProd.ι₂ _ _ ≫ a = u_unc := P.inr_desc v_unc u_unc hcompat.symm
        have ha_eq : SpecialOuterLeadingEdgesAreEquivalences d m a := by
          intro t
          rw [← specialOuterHornProductLeadingEdge_unionProd_ι₂ d m t, Category.assoc, ha_ι2]
          let tV : (Δ[m] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ t)
          have hmap_eq : specialOuterHornProductLeadingEdge d m t ≫ u_unc =
              specialLeftHornLeadingEdge d ≫ u_amb ≫ internalHomEvaluationAtVertex (Δ[m] : SSet.{u}) Q.obj tV := by
            dsimp only [specialOuterHornProductLeadingEdge, u_unc, internalHomEvaluationAtVertex]
            have hrhs : (specialLeftHornLeadingEdge d ≫ u_amb) ≫
                (λ_ ((ihom (Δ[m] : SSet.{u})).obj Q.obj)).inv ≫
                ((Δ[m] : SSet.{u}).unitHomEquiv.symm tV ⊗ₘ 𝟙 ((ihom (Δ[m] : SSet.{u})).obj Q.obj)) ≫
                (ihom.ev (Δ[m] : SSet.{u})).app Q.obj =
                ((λ_ (Δ[1] : SSet.{u})).inv ≫
                  ((Δ[m] : SSet.{u}).unitHomEquiv.symm tV ▷ (Δ[1] : SSet.{u})) ≫
                  ((Δ[m] : SSet.{u}) ◁ specialLeftHornLeadingEdge d)) ≫ MonoidalClosed.uncurry u_amb := by
              rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
                MonoidalCategory.tensorHom_id]
              have hexch : (𝟙_ SSet.{u} ◁ (specialLeftHornLeadingEdge d ≫ u_amb)) ≫
                  ((Δ[m] : SSet.{u}).unitHomEquiv.symm tV ▷ ((ihom (Δ[m] : SSet.{u})).obj Q.obj)) =
                  ((Δ[m] : SSet.{u}).unitHomEquiv.symm tV ▷ (Δ[1] : SSet.{u})) ≫
                  ((Δ[m] : SSet.{u}) ◁ (specialLeftHornLeadingEdge d ≫ u_amb)) :=
                MonoidalCategory.whisker_exchange _ _
              rw [← Category.assoc (𝟙_ SSet.{u} ◁ _), hexch, Category.assoc,
                MonoidalCategory.whiskerLeft_comp, Category.assoc, ← MonoidalClosed.uncurry_eq,
                ← Category.assoc]
              simp only [Category.assoc]
            rw [← Category.assoc, ← Category.assoc (specialLeftHornLeadingEdge d), hrhs]
            congr 1
          rw [hmap_eq]
          have hmem := (u.app (op ⦋1⦌) (SSet.yonedaEquiv (specialLeftHornLeadingEdge d))).2 (𝟙 ⦋1⦌) tV
          rw [op_id, Functor.map_id_apply] at hmem
          have hyon : SSet.yonedaEquiv (specialLeftHornLeadingEdge d ≫ u_amb ≫
              internalHomEvaluationAtVertex (Δ[m] : SSet.{u}) Q.obj tV) =
              (internalHomEvaluationAtVertex (Δ[m] : SSet.{u}) Q.obj tV).app (op ⦋1⦌)
                (u_amb.app (op ⦋1⦌) (SSet.yonedaEquiv (specialLeftHornLeadingEdge d))) := by
            rw [SSet.yonedaEquiv_comp]; rfl
          exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' _) hyon hmem
        obtain ⟨b, hb⟩ := hasParameterizedSpecialLeftHornFillers_of_specialLeftHornFillers Q.obj
          (hasAllSpecialLeftHornFillers_direct Q.obj) d m a ha_eq
        let l_amb : (Δ[d + 2] : SSet.{u}) ⟶ (ihom (Δ[m] : SSet.{u})).obj Q.obj :=
          MonoidalClosed.curry ((β_ _ _).hom ≫ b)
        have hl_left : (SSet.horn (d + 2) (0 : Fin (d + 3))).ι ≫ l_amb = u_amb := by
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left]
          dsimp only [l_amb]
          rw [MonoidalClosed.uncurry_curry]
          have h2 : SSet.Subcomplex.unionProd.ι₂ (SSet.horn.{u} (d + 2) (0 : Fin (d + 3)))
              (SSet.boundary.{u} m) ≫
              (SSet.Subcomplex.unionProd.{u} Λ[d + 2, (0 : Fin (d + 3))] ∂Δ[m]).ι ≫ b = u_unc := by
            rw [hb, ha_ι2]
          rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc] at h2
          have hbr : ((Δ[m] : SSet.{u}) ◁ (SSet.horn (d + 2) (0 : Fin (d + 3))).ι) ≫
              (β_ (Δ[m] : SSet.{u}) (Δ[d + 2] : SSet.{u})).hom =
              (β_ (Δ[m] : SSet.{u}) (Λ[d + 2, (0 : Fin (d + 3))] : SSet.{u})).hom ≫
                ((SSet.horn (d + 2) (0 : Fin (d + 3))).ι ▷ (Δ[m] : SSet.{u})) :=
            BraidedCategory.braiding_naturality_right _ _
          rw [← Category.assoc, hbr, Category.assoc, h2]
          dsimp only [u_unc]
          rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
        have hl_right : l_amb ≫ internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj = v_amb := by
          apply MonoidalClosed.uncurry_injective
          dsimp only [l_amb, internalHomPrecomp]
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
          have h1 : SSet.Subcomplex.unionProd.ι₁ (SSet.horn.{u} (d + 2) (0 : Fin (d + 3)))
              (SSet.boundary.{u} m) ≫
              (SSet.Subcomplex.unionProd.{u} Λ[d + 2, (0 : Fin (d + 3))] ∂Δ[m]).ι ≫ b = v_unc := by
            rw [hb, ha_ι1]
          rw [SSet.Subcomplex.unionProd.ι₁_ι_assoc] at h1
          have hbr : ((SSet.boundary.{u} m).ι ▷ (Δ[d + 2] : SSet.{u})) ≫
              (β_ (Δ[m] : SSet.{u}) (Δ[d + 2] : SSet.{u})).hom =
              (β_ (∂Δ[m] : SSet.{u}) (Δ[d + 2] : SSet.{u})).hom ≫
                ((Δ[d + 2] : SSet.{u}) ◁ (SSet.boundary.{u} m).ι) :=
            BraidedCategory.braiding_naturality_left _ _
          rw [← Category.assoc, hbr, Category.assoc, h1]
          dsimp only [v_unc]
          rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
        have hl_core : SSet.Subcomplex.range l_amb ≤ qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
          have hhorn_range : SSet.Subcomplex.range ((SSet.horn (d + 2) (0 : Fin (d + 3))).ι ≫ l_amb) ≤
              qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
            rw [hl_left]
            rintro U _ ⟨x, rfl⟩; exact (u.app U x).2
          cases d with
          | zero => exact mem_qcatPointwiseCore_of_horn_two 0 l_amb hhorn_range
          | succ d' => exact mem_qcatPointwiseCore_of_horn_ge_three d' 0 l_amb hhorn_range
        let l : (Δ[d + 2] : SSet.{u}) ⟶ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
          SSet.Subcomplex.lift l_amb hl_core
        refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
        · apply (cancel_mono (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι).1
          rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact hl_left
        · apply (cancel_mono (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι).1
          rw [Category.assoc, qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc,
            SSet.Subcomplex.lift_ι]; exact hl_right

/-- Precomposition along `j : X ⟶ Y` on `relativeInternalHom (allEdges _) Q`. -/
def allEdgesRelativePrecomp {X Y : SSet.{u}} (j : X ⟶ Y) (Q : SSet.{u}) :
    (relativeInternalHom (allEdges Y) Q : SSet.{u}) ⟶
      (relativeInternalHom (allEdges X) Q : SSet.{u}) :=
  SSet.Subcomplex.lift ((relativeInternalHom (allEdges Y) Q).ι ≫ internalHomPrecomp j Q) (by
    rintro U _ ⟨⟨σ, hσ⟩, rfl⟩
    refine (mem_fullSubcomplexOnVertices_iff _ _ _).2 fun i e _ ↦ ?_
    have hnat0 := ConcreteCategory.congr_hom
      ((internalHomPrecomp j Q).naturality (SimplexCategory.const ⦋0⦌ U.unop i).op) σ
    rw [types_comp_apply, types_comp_apply] at hnat0
    have hv : internalHomVertexMap X Q (((ihom X).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((internalHomPrecomp j Q).app U σ)) =
        j ≫ internalHomVertexMap Y Q (((ihom Y).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ) := by
      rw [hnat0.symm]
      unfold internalHomVertexMap internalHomPrecomp MonoidalClosed.uncurry'
      have ht : ((ihom X).obj Q).unitHomEquiv.symm
          (((MonoidalClosed.pre j).app Q).app (op ⦋0⦌)
            (((ihom Y).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ)) =
          ((ihom Y).obj Q).unitHomEquiv.symm
            (((ihom Y).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ) ≫
            (MonoidalClosed.pre j).app Q := by
        apply (SSet.unitHomEquiv ((ihom X).obj Q)).injective
        rw [Equiv.apply_symm_apply]
        symm
        change ((MonoidalClosed.pre j).app Q).app (op ⦋0⦌)
          ((((ihom Y).obj Q).unitHomEquiv.symm _).app (op ⦋0⦌) PUnit.unit) = _
        congr 1
      rw [ht, MonoidalClosed.uncurry_pre_app, ← Category.assoc,
        ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
    change EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap X Q
      (((ihom X).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((internalHomPrecomp j Q).app U σ))))
    rw [hv]
    have hY := (mem_fullSubcomplexOnVertices_iff _ _ _).1 hσ i (j.app (op ⦋1⦌) e) trivial
    have heq : ((SSet.Edge.mk' e).map
        (j ≫ internalHomVertexMap Y Q
          (((ihom Y).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ))).edge =
        ((SSet.Edge.mk' (j.app (op ⦋1⦌) e)).map
          (internalHomVertexMap Y Q
            (((ihom Y).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ))).edge := by
      change (j ≫ internalHomVertexMap Y Q _).app (op ⦋1⦌) e = _
      rw [NatTrans.comp_app, types_comp_apply]; rfl
    exact edgeIsEquivalence_of_edge_eq_rfg _ _ heq hY)

lemma allEdgesRelativePrecomp_comp_ι {X Y : SSet.{u}} (j : X ⟶ Y) (Q : SSet.{u}) :
    allEdgesRelativePrecomp j Q ≫ (relativeInternalHom (allEdges X) Q).ι =
      (relativeInternalHom (allEdges Y) Q).ι ≫ internalHomPrecomp j Q :=
  SSet.Subcomplex.lift_ι _ _

/-- **Unconditional Left-Anodyne Trivial Fibration Theorem**: for every left anodyne extension
`j : X ⟶ Y` and every quasicategory `Q`, precomposition
`relativeInternalHom (allEdges Y) Q.obj ⟶ relativeInternalHom (allEdges X) Q.obj`
has the right lifting property against all monomorphisms. -/
theorem allEdges_precomp_mem_monomorphisms_rlp_of_leftAnodyne
    {X Y : SSet.{u}} (j : X ⟶ Y) (hj : leftAnodyneExtensions j) (Q : SSet.QCat.{u}) :
    (monomorphisms SSet.{u}).rlp (allEdgesRelativePrecomp j Q.obj) := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro m
  constructor
  intro u v sq
  let u_amb : (∂Δ[m] : SSet.{u}) ⟶ (ihom Y).obj Q.obj :=
    u ≫ (relativeInternalHom (allEdges Y) Q.obj).ι
  let v_amb : (Δ[m] : SSet.{u}) ⟶ (ihom X).obj Q.obj :=
    v ≫ (relativeInternalHom (allEdges X) Q.obj).ι
  have hu_core : SSet.Subcomplex.range (transposeIHom u_amb) ≤
      qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj := by
    rw [range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom,
      transposeIHom_involutive]
    rintro U _ ⟨x, rfl⟩; exact (u.app U x).2
  have hv_core : SSet.Subcomplex.range (transposeIHom v_amb) ≤
      qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj := by
    rw [range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom,
      transposeIHom_involutive]
    rintro U _ ⟨x, rfl⟩; exact (v.app U x).2
  let u' : X ⟶ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (transposeIHom v_amb) hv_core
  let v' : Y ⟶ (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (transposeIHom u_amb) hu_core
  have hsq' : CommSq u' j (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι) v' := by
    refine ⟨?_⟩
    apply (cancel_mono (qcatPointwiseCore (∂Δ[m] : SSet.{u}) Q.obj).ι).1
    rw [Category.assoc, qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc,
      SSet.Subcomplex.lift_ι, Category.assoc, SSet.Subcomplex.lift_ι]
    rw [← transposeIHom_natural_left, ← transposeIHom_natural_right]
    congr 1
    dsimp only [u_amb, v_amb]
    rw [← Category.assoc, ← sq.w, Category.assoc, allEdgesRelativePrecomp_comp_ι, ← Category.assoc]
  have : LeftFibration (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι) :=
    qcatPointwiseCore_boundaryRestriction_leftFibration Q m
  have : HasLiftingProperty j
      (qcatPointwiseCoreRestriction (Q := Q.obj) (SSet.boundary.{u} m).ι) :=
    leftAnodyneExtensions_hasLiftingProperty hj
  obtain ⟨⟨hl'⟩⟩ := HasLiftingProperty.sq_hasLift hsq'
  let l_amb : (Δ[m] : SSet.{u}) ⟶ (ihom Y).obj Q.obj :=
    transposeIHom (hl'.l ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι)
  have hl_rel : SSet.Subcomplex.range l_amb ≤ relativeInternalHom (allEdges Y) Q.obj := by
    dsimp only [l_amb]
    rw [← range_le_qcatPointwiseCore_iff_transpose_range_le_relativeInternalHom]
    rintro U _ ⟨x, rfl⟩; exact (hl'.l.app U x).2
  let l : (Δ[m] : SSet.{u}) ⟶ (relativeInternalHom (allEdges Y) Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift l_amb hl_rel
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (cancel_mono (relativeInternalHom (allEdges Y) Q.obj).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    dsimp only [l_amb]
    rw [← transposeIHom_natural_right]
    have htr : hl'.l ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι ≫
        internalHomPrecomp (SSet.boundary.{u} m).ι Q.obj = transposeIHom u_amb := by
      rw [← qcatPointwiseCoreRestriction_comp_ι, ← Category.assoc, hl'.fac_right]
      exact SSet.Subcomplex.lift_ι _ _
    rw [Category.assoc, htr, transposeIHom_involutive]
  · apply (cancel_mono (relativeInternalHom (allEdges X) Q.obj).ι).1
    rw [Category.assoc, allEdgesRelativePrecomp_comp_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
    dsimp only [l_amb]
    rw [← transposeIHom_natural_left, ← Category.assoc, hl'.fac_left]
    have htr : u' ≫ (qcatPointwiseCore (Δ[m] : SSet.{u}) Q.obj).ι = transposeIHom v_amb :=
      SSet.Subcomplex.lift_ι _ _
    rw [htr, transposeIHom_involutive]

/-- Every left anodyne extension `j : X ⟶ Y` induces a bicategorical equivalence on
`allEdges`-relative internal Homs into any quasicategory `Q`. -/
theorem allEdges_precomp_isBicategoricalEquivalence_of_leftAnodyne
    {X Y : SSet.{u}} (j : X ⟶ Y) (hj : leftAnodyneExtensions j) (Q : SSet.QCat.{u}) :
    let _ : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (allEdgesRelativePrecomp j Q.obj) :
        relativeInternalHomQCat (allEdges Y) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges Y)) ⟶
          relativeInternalHomQCat (allEdges X) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges X))) := by
  have : SSet.Quasicategory Q.obj := Q.property
  exact isBicategoricalEquivalence_of_monomorphisms_rlp _
    (allEdges_precomp_mem_monomorphisms_rlp_of_leftAnodyne j hj Q)

private lemma isBicategoricalEquivalence_of_iso_rfg {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  apply isBicategoricalEquivalence_of_monomorphisms_rlp
  intro A B i _
  constructor
  intro u v sq
  refine ⟨⟨{ l := v ≫ e.inv.hom, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, ← sq.w, Category.assoc]
    have h : e.hom.hom ≫ e.inv.hom = 𝟙 X.obj := congrArg (fun f ↦ f.hom) e.hom_inv_id
    rw [h, Category.comp_id]
  · rw [Category.assoc]
    have h : e.inv.hom ≫ e.hom.hom = 𝟙 Y.obj := congrArg (fun f ↦ f.hom) e.inv_hom_id
    rw [h, Category.comp_id]

/-- **Unconditional Left-Anodyne Groupoidification Theorem**: if `j : A ⟶ B` is a left anodyne
extension between quasicategories and every `1`-simplex of `B` is an equivalence (i.e. `B` is a
Kan complex / `∞`-groupoid), then `j` is an `allEdges`-localization (`MappingQuasicategoryLocalizationProperty`). -/
theorem allEdges_localization_of_leftAnodyne_to_allEdgesEquiv
    {A B : SSet.QCat.{u}} (j : A ⟶ B) (hj : leftAnodyneExtensions j.hom)
    (hB : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e)) :
    MappingQuasicategoryLocalizationProperty (allEdgesMarking A.obj) j := by
  rw [LeftRoofFiberLocalization.allEdgesMarking_eq_allEdges]
  have hEll : InvertsMarkedEdges (allEdges A.obj) j.hom := by
    intro e _
    exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' (j.hom.app (op ⦋1⦌) e)) rfl
      (hB (j.hom.app (op ⦋1⦌) e))
  refine ⟨hEll, fun Q ↦ ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional
    (allEdges A.obj) j Q hEll ?_⟩⟩
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom B.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom (allEdges B.obj) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory (allEdges B.obj)
  have : SSet.Quasicategory (relativeInternalHom (allEdges A.obj) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory (allEdges A.obj)
  have htop : SSet.Subcomplex.range (𝟙 ((ihom B.obj).obj Q.obj)) ≤
      relativeInternalHom (allEdges B.obj) Q.obj := by
    rintro U _ ⟨σ, rfl⟩
    refine (mem_fullSubcomplexOnVertices_iff _ _ _).2 fun i e _ ↦ ?_
    exact (hB e).map (internalHomVertexMap B.obj Q.obj _)
  let isoTop : ((ihom B.obj).obj Q.obj) ≅ (relativeInternalHom (allEdges B.obj) Q.obj : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift (𝟙 ((ihom B.obj).obj Q.obj)) htop
      inv := (relativeInternalHom (allEdges B.obj) Q.obj).ι
      hom_inv_id := SSet.Subcomplex.lift_ι _ _
      inv_hom_id := by
        apply (cancel_mono (relativeInternalHom (allEdges B.obj) Q.obj).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, Category.id_comp] }
  let eQCat : internalHomQCat B.obj Q.obj inferInstance ≅
      relativeInternalHomQCat (allEdges B.obj) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk isoTop.hom
      inv := ObjectProperty.homMk isoTop.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoTop.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoTop.inv_hom_id }
  have hcomp :
      (ObjectProperty.homMk (internalHomPrecompToRelative (allEdges A.obj) j.hom Q.obj hEll) :
        internalHomQCat B.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat (allEdges A.obj) Q.obj inferInstance) =
      eQCat.hom ≫
        (ObjectProperty.homMk (allEdgesRelativePrecomp j.hom Q.obj) :
          relativeInternalHomQCat (allEdges B.obj) Q.obj inferInstance ⟶
            relativeInternalHomQCat (allEdges A.obj) Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges A.obj) Q.obj).ι).1
    change internalHomPrecompToRelative (allEdges A.obj) j.hom Q.obj hEll ≫
        (relativeInternalHom (allEdges A.obj) Q.obj).ι =
      (isoTop.hom ≫ allEdgesRelativePrecomp j.hom Q.obj) ≫
        (relativeInternalHom (allEdges A.obj) Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion, Category.assoc,
      allEdgesRelativePrecomp_comp_ι, ← Category.assoc]
    change internalHomPrecomp j.hom Q.obj = (isoTop.hom ≫ isoTop.inv) ≫ internalHomPrecomp j.hom Q.obj
    rw [isoTop.hom_inv_id, Category.id_comp]
  rw [hcomp]
  exact IsBicategoricalEquivalence.comp
    (isBicategoricalEquivalence_of_iso_rfg eQCat)
    (allEdges_precomp_isBicategoricalEquivalence_of_leftAnodyne j.hom hj Q)

/-- **Dual Unconditional Right-Anodyne Groupoidification Theorem**: if `j : A ⟶ B` is a right
anodyne extension between quasicategories and every `1`-simplex of `B` is an equivalence, then `j`
is an `allEdges`-localization (`MappingQuasicategoryLocalizationProperty`). -/
theorem allEdges_localization_of_rightAnodyne_to_allEdgesEquiv
    {A B : SSet.QCat.{u}} (j : A ⟶ B)
    (hj : UnderSliceBasepointAnodyne.rightAnodyneExtensions j.hom)
    (hB : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e)) :
    MappingQuasicategoryLocalizationProperty (allEdgesMarking A.obj) j := by
  rw [LeftRoofFiberLocalization.allEdgesMarking_eq_allEdges]
  have hj_op : leftAnodyneExtensions (opQCatMap j).hom :=
    (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op j.hom).1 hj
  have : SSet.Quasicategory (opQCat B).obj := (opQCat B).property
  have hB_op : ∀ e : (opQCat B).obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) := by
    intro e
    have : SSet.Quasicategory B.obj := B.property
    let eB : B.obj _⦋1⦌ := e
    have heB : EdgeIsEquivalence (SSet.Edge.mk' eB) := hB eB
    exact edgeIsEquivalence_of_edge_eq_rfg (SSet.Edge.mk' e) (edgeOp (SSet.Edge.mk' eB)) rfl heB.op
  have hLoc_op : MappingQuasicategoryLocalizationProperty (allEdges (opQCat A).obj)
      (opQCatMap j) := by
    rw [← LeftRoofFiberLocalization.allEdgesMarking_eq_allEdges]
    exact allEdges_localization_of_leftAnodyne_to_allEdgesEquiv (opQCatMap j) hj_op hB_op
  have hLoc_op_op : MappingQuasicategoryLocalizationProperty
      (opEdgeMarking (allEdges (opQCat A).obj)) (opQCatMap (opQCatMap j)) :=
    mappingLocalization_op hLoc_op
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory B.obj := B.property
  have hEll : InvertsMarkedEdges (allEdges A.obj) j.hom := by
    intro e _
    exact edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' (j.hom.app (op ⦋1⦌) e)) rfl
      (hB (j.hom.app (op ⦋1⦌) e))
  refine ⟨hEll, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨data⟩ := hLoc_op_op.universal Q
  let eA : (opQCat (opQCat A)).obj ≅ A.obj := SSet.opFunctorCompOpFunctorIso.app A.obj
  let eB : (opQCat (opQCat B)).obj ≅ B.obj := SSet.opFunctorCompOpFunctorIso.app B.obj
  have hnat : (opQCatMap (opQCatMap j)).hom ≫ eB.hom = eA.hom ≫ j.hom :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality j.hom
  let Wop : EdgeMarking (opQCat (opQCat A)).obj := opEdgeMarking (allEdges (opQCat A).obj)
  have hW_eq : Wop = allEdges (opQCat (opQCat A)).obj := by
    cases h : Wop with
    | mk m _ =>
      have hm : m = fun _ ↦ True := by
        funext e
        have hmem : m e ↔ Wop.marked e := by rw [h]
        exact propext (hmem.trans (iff_true_intro trivial))
      subst hm; rfl
  have heq_ι : ∀ {W₁ W₂ : EdgeMarking (opQCat (opQCat A)).obj} (h : W₁ = W₂),
      eqToHom (congrArg (fun W ↦ (relativeInternalHom W Q.obj : SSet.{u})) h) ≫
        (relativeInternalHom W₂ Q.obj).ι = (relativeInternalHom W₁ Q.obj).ι := by
    rintro W₁ W₂ rfl; exact Category.id_comp _
  have heq_ι_assoc : ∀ {W₁ W₂ : EdgeMarking (opQCat (opQCat A)).obj} (h : W₁ = W₂)
      {Z : SSet.{u}} (k : ((ihom (opQCat (opQCat A)).obj).obj Q.obj) ⟶ Z),
      eqToHom (congrArg (fun W ↦ (relativeInternalHom W Q.obj : SSet.{u})) h) ≫
        (relativeInternalHom W₂ Q.obj).ι ≫ k = (relativeInternalHom W₁ Q.obj).ι ≫ k := by
    rintro W₁ W₂ rfl Z k; exact Category.id_comp _
  have hpre_comp : ∀ {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
      internalHomPrecomp g Q.obj ≫ internalHomPrecomp f Q.obj =
        internalHomPrecomp (f ≫ g) Q.obj :=
    fun f g ↦ (internalHomPrecomp_comp f g Q.obj).symm
  have hpre_id : ∀ {X : SSet.{u}}, internalHomPrecomp (𝟙 X) Q.obj = 𝟙 ((ihom X).obj Q.obj) := by
    intro X
    apply MonoidalClosed.uncurry_injective
    rw [← Category.id_comp (internalHomPrecomp (𝟙 X) Q.obj)]
    dsimp only [internalHomPrecomp]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalCategory.id_whiskerRight, Category.id_comp]
  let srcIso : internalHomQCat B.obj Q.obj quasicategory_ihom ≅
      internalHomQCat (opQCat (opQCat B)).obj Q.obj data.sourceQuasicategory :=
    { hom := ObjectProperty.homMk (internalHomPrecomp eB.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp eB.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eB.hom Q.obj ≫ internalHomPrecomp eB.inv Q.obj = 𝟙 _
        rw [hpre_comp, eB.inv_hom_id, hpre_id]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eB.inv Q.obj ≫ internalHomPrecomp eB.hom Q.obj = 𝟙 _
        rw [hpre_comp, eB.hom_inv_id, hpre_id] }
  have : SSet.Quasicategory (relativeInternalHom (allEdges A.obj) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory (allEdges A.obj)
  let tgtIso : relativeInternalHomQCat Wop Q.obj
      data.targetQuasicategory ≅ relativeInternalHomQCat (allEdges A.obj) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk
        (eqToHom (congrArg (fun W ↦ (relativeInternalHom W Q.obj : SSet.{u})) hW_eq) ≫
          allEdgesRelativePrecomp eA.inv Q.obj)
      inv := ObjectProperty.homMk
        (allEdgesRelativePrecomp eA.hom Q.obj ≫
          eqToHom (congrArg (fun W ↦ (relativeInternalHom W Q.obj : SSet.{u})) hW_eq.symm))
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom Wop Q.obj).ι).1
        change ((eqToHom _ ≫ allEdgesRelativePrecomp eA.inv Q.obj) ≫
            (allEdgesRelativePrecomp eA.hom Q.obj ≫ eqToHom _)) ≫
            (relativeInternalHom Wop Q.obj).ι =
          𝟙 (relativeInternalHom Wop Q.obj : SSet.{u}) ≫
            (relativeInternalHom Wop Q.obj).ι
        rw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
          heq_ι hW_eq.symm, allEdgesRelativePrecomp_comp_ι,
          ← Category.assoc (allEdgesRelativePrecomp eA.inv Q.obj), allEdgesRelativePrecomp_comp_ι,
          Category.assoc (relativeInternalHom _ Q.obj).ι, hpre_comp, eA.hom_inv_id, hpre_id,
          Category.comp_id, heq_ι hW_eq]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom (allEdges A.obj) Q.obj).ι).1
        change ((allEdgesRelativePrecomp eA.hom Q.obj ≫
              eqToHom (congrArg (fun W ↦ (relativeInternalHom W Q.obj : SSet.{u})) hW_eq.symm)) ≫
            (eqToHom (congrArg (fun W ↦ (relativeInternalHom W Q.obj : SSet.{u})) hW_eq) ≫
              allEdgesRelativePrecomp eA.inv Q.obj)) ≫
            (relativeInternalHom (allEdges A.obj) Q.obj).ι =
          𝟙 (relativeInternalHom (allEdges A.obj) Q.obj : SSet.{u}) ≫
            (relativeInternalHom (allEdges A.obj) Q.obj).ι
        rw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
          allEdgesRelativePrecomp_comp_ι, heq_ι_assoc hW_eq, heq_ι_assoc hW_eq.symm,
          ← Category.assoc, allEdgesRelativePrecomp_comp_ι, Category.assoc, hpre_comp,
          eA.inv_hom_id, hpre_id, Category.comp_id] }
  have hfactor :
      (ObjectProperty.homMk (internalHomPrecompToRelative (allEdges A.obj) j.hom Q.obj hEll) :
        internalHomQCat B.obj Q.obj quasicategory_ihom ⟶
          relativeInternalHomQCat (allEdges A.obj) Q.obj inferInstance) =
      srcIso.hom ≫
        (ObjectProperty.homMk data.comparison :
          internalHomQCat (opQCat (opQCat B)).obj Q.obj data.sourceQuasicategory ⟶
            relativeInternalHomQCat Wop Q.obj
              data.targetQuasicategory) ≫
        tgtIso.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges A.obj) Q.obj).ι).1
    change internalHomPrecompToRelative (allEdges A.obj) j.hom Q.obj hEll ≫ _ =
      (internalHomPrecomp eB.hom Q.obj ≫ data.comparison ≫
        (eqToHom _ ≫ allEdgesRelativePrecomp eA.inv Q.obj)) ≫ _
    rw [internalHomPrecompToRelative_comp_inclusion, Category.assoc, Category.assoc, Category.assoc,
      allEdgesRelativePrecomp_comp_ι,
      ← Category.assoc (eqToHom _) (relativeInternalHom _ Q.obj).ι,
      heq_ι hW_eq, ← Category.assoc data.comparison, data.comparison_comp_inclusion,
      hpre_comp, hpre_comp]
    congr 1
  refine ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional
    (allEdges A.obj) j Q hEll ?_⟩
  rw [hfactor]
  exact IsBicategoricalEquivalence.comp
    (isBicategoricalEquivalence_of_iso_rfg srcIso)
    (IsBicategoricalEquivalence.comp data.isEquivalence
      (isBicategoricalEquivalence_of_iso_rfg tgtIso))

end PointwiseCoreAndLeftAnodyneAllEdges

/-! ## Section 2: 2-out-of-3 & Left/Right Anodyne Factorization for `allEdges`-Localization -/

section AllEdgesLocalization2of3AndKanReplacement

/-- Post-composing a `MappingQuasicategoryLocalizationProperty` map with a bicategorical
equivalence preserves `MappingQuasicategoryLocalizationProperty`. -/
theorem mappingLocalization_comp_of_isBicategoricalEquivalence
    {X Y Z : SSet.QCat.{u}} (W : EdgeMarking X.obj) (g : X ⟶ Y) (h : Y ⟶ Z)
    (hg : MappingQuasicategoryLocalizationProperty W g)
    (hh : IsBicategoricalEquivalence h) :
    MappingQuasicategoryLocalizationProperty W (g ≫ h) :=
  (LeftRoofFiberLocalization.mappingLocalization_iff_of_bicategoricalEquivalence_right
    W g h hh).1 hg

/-- **Left-Anodyne Factorization Groupoidification Theorem**: if `f : A ⟶ B` factors as
`f = j ≫ p` where `j : A ⟶ K` is a left anodyne extension, `p : K ⟶ B` is a bicategorical
equivalence, and every `1`-simplex of `B` is an equivalence, then `f` is an
`allEdges`-localization (`MappingQuasicategoryLocalizationProperty`). -/
theorem allEdges_localization_of_leftAnodyne_factorization
    {A K B : SSet.QCat.{u}} (f : A ⟶ B) (j : A ⟶ K) (p : K ⟶ B)
    (hfac : j ≫ p = f)
    (hj : leftAnodyneExtensions j.hom)
    (hp : IsBicategoricalEquivalence p)
    (hB : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e)) :
    MappingQuasicategoryLocalizationProperty (allEdgesMarking A.obj) f := by
  have : SSet.Quasicategory K.obj := K.property
  have : SSet.Quasicategory B.obj := B.property
  have hK : ∀ e : K.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) := by
    intro e
    have : (SSet.hoFunctor.map p.hom).toFunctor.IsEquivalence :=
      IsBicategoricalEquivalence.hoFunctor_isEquivalence hp
    have hmap : EdgeIsEquivalence ((SSet.Edge.mk' e).map p.hom) :=
      edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' (p.hom.app (op ⦋1⦌) e)) rfl
        (hB (p.hom.app (op ⦋1⦌) e))
    have : IsIso ((SSet.hoFunctor.map p.hom).toFunctor.map
        (edgeHomotopyClass (SSet.Edge.mk' e))) := hmap
    exact isIso_of_reflects_iso _ (SSet.hoFunctor.map p.hom).toFunctor
  rw [← hfac]
  exact mappingLocalization_comp_of_isBicategoricalEquivalence (allEdgesMarking A.obj) j p
    (allEdges_localization_of_leftAnodyne_to_allEdgesEquiv j hj hK) hp

/-- **Dual Right-Anodyne Factorization Groupoidification Theorem**: if `f : A ⟶ B` factors as
`f = j ≫ p` where `j : A ⟶ K` is a right anodyne extension, `p : K ⟶ B` is a bicategorical
equivalence, and every `1`-simplex of `B` is an equivalence, then `f` is an
`allEdges`-localization (`MappingQuasicategoryLocalizationProperty`). -/
theorem allEdges_localization_of_rightAnodyne_factorization
    {A K B : SSet.QCat.{u}} (f : A ⟶ B) (j : A ⟶ K) (p : K ⟶ B)
    (hfac : j ≫ p = f)
    (hj : UnderSliceBasepointAnodyne.rightAnodyneExtensions j.hom)
    (hp : IsBicategoricalEquivalence p)
    (hB : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e)) :
    MappingQuasicategoryLocalizationProperty (allEdgesMarking A.obj) f := by
  have : SSet.Quasicategory K.obj := K.property
  have : SSet.Quasicategory B.obj := B.property
  have hK : ∀ e : K.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) := by
    intro e
    have : (SSet.hoFunctor.map p.hom).toFunctor.IsEquivalence :=
      IsBicategoricalEquivalence.hoFunctor_isEquivalence hp
    have hmap : EdgeIsEquivalence ((SSet.Edge.mk' e).map p.hom) :=
      edgeIsEquivalence_of_edge_eq_rfg _ (SSet.Edge.mk' (p.hom.app (op ⦋1⦌) e)) rfl
        (hB (p.hom.app (op ⦋1⦌) e))
    have : IsIso ((SSet.hoFunctor.map p.hom).toFunctor.map
        (edgeHomotopyClass (SSet.Edge.mk' e))) := hmap
    exact isIso_of_reflects_iso _ (SSet.hoFunctor.map p.hom).toFunctor
  rw [← hfac]
  exact mappingLocalization_comp_of_isBicategoricalEquivalence (allEdgesMarking A.obj) j p
    (allEdges_localization_of_rightAnodyne_to_allEdgesEquiv j hj hK) hp

end AllEdgesLocalization2of3AndKanReplacement

/-! ## Section 3: Wiring into `QCatMarkedCartesianLifts` and `QCatLeftRoofFiberLocalization` (`hfib`) -/

section RoofHfibBridge

open LeftRoofRightPullbackEquiv UnderSliceLeftRoofFibration UnderSliceLocalization

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-- Every `1`-simplex of the pullback target fiber `pullback (endpointVertex A.obj b) p₂` in
`underSliceLeftRoof_hfib_of_allEdges_localization` is an equivalence. -/
theorem underSliceLeftRoof_targetFiber_allEdgesEquiv
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    ∀ e : (pullback (endpointVertex A.obj b) p₂) _⦋1⦌,
      EdgeIsEquivalence (SSet.Edge.mk' e) := by
  intro p₂ _ _ e
  let pL := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    (qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  let iso := MarkedCartesianLifts.underSliceLeftRoofPullbackFiber_iso ell x b
  let eQ : (⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL, inferInstance⟩ :=
    { hom := ObjectProperty.homMk iso.hom
      inv := ObjectProperty.homMk iso.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso.inv_hom_id }
  exact LeftRoofFiberLocalization.allEdgesEquiv_of_isBicategoricalEquivalence
    eQ.inv (isBicategoricalEquivalence_of_iso_rfg eQ.symm)
    (LeftRoofFiberLocalization.underSliceLeftRoofFiberL_allEdgesEquiv L
      (ell.hom.app (op ⦋0⦌) x) (ell.hom.app (op ⦋0⦌) b)) e

/-- Dual: every `1`-simplex of the pullback target fiber `pullback (endpointVertex A.obj b) p₂` in
`overSliceRightRoof_hfib_of_allEdges_localization` is an equivalence. -/
theorem overSliceRightRoof_targetFiber_allEdgesEquiv
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    ∀ e : (pullback (endpointVertex A.obj b) p₂) _⦋1⦌,
      EdgeIsEquivalence (SSet.Edge.mk' e) := by
  intro p₂ _ _ e
  let pL := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)
  have : SSet.InnerFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    (qcatIsofibration_pullback_fst _ _
      (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL) :=
    SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  let iso := MarkedCartesianLifts.overSliceRightRoofPullbackFiber_iso ell x b
  let eQ : (⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b)) pL, inferInstance⟩ :=
    { hom := ObjectProperty.homMk iso.hom
      inv := ObjectProperty.homMk iso.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso.inv_hom_id }
  exact LeftRoofFiberLocalization.allEdgesEquiv_of_isBicategoricalEquivalence
    eQ.inv (isBicategoricalEquivalence_of_iso_rfg eQ.symm)
    (LeftRoofFiberLocalization.overSliceRightRoofFiberL_allEdgesEquiv L
      (ell.hom.app (op ⦋0⦌) x) (ell.hom.app (op ⦋0⦌) b)) e

/-- **Left-Anodyne Factorization Discharge of `hfib` for `underSliceLeftRoof`**:
wired directly into `MarkedCartesianLifts.underSliceLeftRoof_hfib_of_allEdges_localization`. -/
theorem underSliceLeftRoof_hfib_of_leftAnodyne_factorization
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (K : SSet.QCat.{u})
    (j : (⟨pullback (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b)
                  (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ : SSet.QCat.{u}) ⟶ K)
    (p : K ⟶ ⟨pullback (endpointVertex A.obj b)
            (pullback.fst ell.hom
              (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))),
            by
              have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b)
                  (pullback.fst ell.hom
                    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
                      (ell.hom.app (op ⦋0⦌) x)))) :=
                (qcatIsofibration_pullback_fst _ _
                  (qcatIsofibration_pullback_fst _ _
                    (underSliceLeftRoofRightEval_qcatIsofibration L _))).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hfac : j ≫ p =
      ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.fst ell.hom
                  (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
                    (ell.hom.app (op ⦋0⦌) x)) =
                underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
              pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (hj : leftAnodyneExtensions j.hom)
    (hp : IsBicategoricalEquivalence p) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine MarkedCartesianLifts.underSliceLeftRoof_hfib_of_allEdges_localization ell x b ?_
  exact allEdges_localization_of_leftAnodyne_factorization _ j p hfac hj hp
    (underSliceLeftRoof_targetFiber_allEdgesEquiv ell x b)

/-- **Dual Right-Anodyne Factorization Discharge of `hfib` for `overSliceRightRoof`**:
wired directly into `MarkedCartesianLifts.overSliceRightRoof_hfib_of_allEdges_localization`. -/
theorem overSliceRightRoof_hfib_of_rightAnodyne_factorization
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (K : SSet.QCat.{u})
    (j : (⟨pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b)
                  (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ : SSet.QCat.{u}) ⟶ K)
    (p : K ⟶ ⟨pullback (endpointVertex A.obj b)
            (pullback.fst ell.hom
              (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))),
            by
              have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b)
                  (pullback.fst ell.hom
                    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
                      (ell.hom.app (op ⦋0⦌) x)))) :=
                (qcatIsofibration_pullback_fst _ _
                  (qcatIsofibration_pullback_fst _ _
                    (overSliceRightRoofLeftEval_qcatIsofibration L _))).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hfac : j ≫ p =
      ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.fst ell.hom
                  (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
                    (ell.hom.app (op ⦋0⦌) x)) =
                overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
              pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (hj : UnderSliceBasepointAnodyne.rightAnodyneExtensions j.hom)
    (hp : IsBicategoricalEquivalence p) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine MarkedCartesianLifts.overSliceRightRoof_hfib_of_allEdges_localization ell x b ?_
  exact allEdges_localization_of_rightAnodyne_factorization _ j p hfac hj hp
    (overSliceRightRoof_targetFiber_allEdgesEquiv ell x b)

/-- **Left-Anodyne Discharge of `hfib` via the Left Mapping Space `Map_L(ell x, ell b)`**:
wired directly into `LeftRoofFiberLocalization.underSliceLeftRoof_hfib_of_leftMappingSpace_groupoidification`. -/
theorem underSliceLeftRoof_hfib_of_leftAnodyne_to_mappingSpace
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (K : SSet.QCat.{u})
    (g : (⟨pullback (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex A.obj b)
                    (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (qcatIsofibration_of_leftFibration _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (j : (⟨pullback (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex A.obj b)
                    (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ : SSet.QCat.{u}) ⟶ K)
    (p : K ⟶ ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (qcatIsofibration_of_leftFibration _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hfac : j ≫ p = g)
    (hj : leftAnodyneExtensions j.hom)
    (hp : IsBicategoricalEquivalence p)
    (hcomm : g.hom ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine LeftRoofFiberLocalization.underSliceLeftRoof_hfib_of_leftMappingSpace_groupoidification
    ell x b g ?_ hcomm
  have : SSet.Quasicategory L.obj := L.property
  have : LeftFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact allEdges_localization_of_leftAnodyne_factorization g j p hfac hj hp fun e ↦
    LeftFibration.edgeIsEquivalence_of_map
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
      (SSet.Edge.mk' e)
      (edgeIsEquivalence_of_edge_eq_rfg _
        (SSet.Edge.id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
        (by
          apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext k; exact Fin.eq_zero _)
        (edgeIsEquivalence_id _))

/-- **Dual Right-Anodyne Discharge of `hfib` via the Right Mapping Space `Map_L(ell b, ell x)`**:
wired directly into `LeftRoofFiberLocalization.overSliceRightRoof_hfib_of_rightMappingSpace_groupoidification`. -/
theorem overSliceRightRoof_hfib_of_rightAnodyne_to_mappingSpace
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (K : SSet.QCat.{u})
    (g : (⟨pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex A.obj b)
                    (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (edgeTargetFiberSource_qcatIsofibration L _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (j : (⟨pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex A.obj b)
                    (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
                (qcatIsofibration_pullback_fst _ _
                  (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩ : SSet.QCat.{u}) ⟶ K)
    (p : K ⟶ ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
            by
              have : SSet.InnerFibration
                  (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                    (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
                (qcatIsofibration_pullback_fst _ _
                  (edgeTargetFiberSource_qcatIsofibration L _)).innerFibration
              exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hfac : j ≫ p = g)
    (hj : UnderSliceBasepointAnodyne.rightAnodyneExtensions j.hom)
    (hp : IsBicategoricalEquivalence p)
    (hcomm : g.hom ≫
      pullback.lift
        (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
        (pullback.snd (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) ≫
          edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj)
            (ell.hom.app (op ⦋0⦌) x))
        (by
          rw [Category.assoc,
            edgeTargetFiberToOverSliceRightRoof_comp_leftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x),
            pullback.condition]) =
      pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
          pullback.snd ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
              (ell.hom.app (op ⦋0⦌) x)))
        (by
          have hcomp : endpointVertex A.obj b ≫ ell.hom =
              endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b) := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
            exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op b
          rw [← hcomp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Category.assoc]
          congr 1
          rw [← pullback.condition]
          have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.fst ell.hom
                (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj)
                  (ell.hom.app (op ⦋0⦌) x)) =
              overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc, hφ])) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine LeftRoofFiberLocalization.overSliceRightRoof_hfib_of_rightMappingSpace_groupoidification
    ell x b g ?_ hcomm
  have : SSet.Quasicategory L.obj := L.property
  have : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
  have : RightFibration (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
      (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact allEdges_localization_of_rightAnodyne_factorization g j p hfac hj hp fun e ↦
    RightFibration.edgeIsEquivalence_of_map
      (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
      (SSet.Edge.mk' e)
      (edgeIsEquivalence_of_edge_eq_rfg _
        (SSet.Edge.id (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
        (by
          apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext k; exact Fin.eq_zero _)
        (edgeIsEquivalence_id _))

end RoofHfibBridge

end RoofFiberGroupoidification
end Infinity
end LeanLCAExactChallenge
