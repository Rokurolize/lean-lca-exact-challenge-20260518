/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceCalculusOfFractions
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofFibration
import LeanLCAExactChallenge.Infinity.QCatFiberwiseLocalizationTransfer
import LeanLCAExactChallenge.Infinity.MetrizableDGRightRoofBaseChange
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.QCatFunctorLocalization
import LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparisonBridge

/-!
# Saturated-Marking Left-Roof & Right-Roof Pullback Localization Equivalence (`hSat`)

This module establishes the Cisinski 7.2.8 / calculus-of-fractions localization infrastructure
for the saturated-marking comparison maps:

- Under-slice:
  `underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell) _ x :
     underSliceLeftRoof A (saturatedEdgeMarking ell) x ⟶ underSliceLeftRoofPullback ell x`
- Over-slice (dual):
  `overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell) _ x :
     overSliceRightRoof A (saturatedEdgeMarking ell) x ⟶ overSliceRightRoofPullback ell x`

Main contents:
1. **Section 1 (`SaturatedMarkingAndRepleteRoofIsofibrations`)**:
   - `saturatedEdgeMarking ell`: the saturated edge marking `e ↦ EdgeIsEquivalence (ell e)`.
   - `saturatedEdgeMarking_twoOfThree`, `saturatedEdgeMarking_inverts`, and
     `arrow_ev0_equiv_iff_ev1_equiv_of_endpoints_equiv`.
   - Replete `QCatIsofibration` theorems for `rightRoofQCat A (saturatedEdgeMarking ell)` and
     `leftRoofQCat A (saturatedEdgeMarking ell)`, proving that
     `underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x` and
     `overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x` are `QCatIsofibration`s (and
     hence their domains are quasicategories).
   - Exact marking identification at `saturatedEdgeMarking ell`:
     `underSliceLeftRoofMarking_iff_rightEval_saturated` and
     `overSliceRightRoofMarking_iff_leftEval_saturated`.
2. **Section 2 (`OverSliceRightRoofComparison`)**:
   - Dual over-slice constructions `leftRoofMapOfInverts`, `overSliceRightRoofMap`,
     `overSliceRightRoofToLeftPullback`, `overSliceRightRoofPullbackMarking`, and
     `overSlice_gap1_iff_rightRoofToLeftPullback`.
3. **Section 3 (`UnconditionalMarkingReflection`)**:
   - General `LeftFibration` and `RightFibration` 2-horn square lemmas for inverting marked edges.
   - Unconditional marking reflection for `underSliceLeftRoofToRightPullback` and
     `overSliceRightRoofToLeftPullback` from fiberwise essential surjectivity and marked-edge
     Ore lifting.
4. **Section 4 (`FiberwiseMarkedPStarProdTransferAndHSat`)**:
   - Upgraded fiberwise-to-total localization transfer requiring Cartesian / coCartesian lifts
     only in the **marked** dependent product `vfMarkedPStarProdProj` (rather than the unmarked
     `pStarProdProj`).
   - End-to-end `hSat` localization equivalence theorems for both
     `underSliceLeftRoofToRightPullback` and `overSliceRightRoofToLeftPullback`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace LeftRoofRightPullbackEquiv

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer
open scoped MonoidalCategory MonoidalClosed Classical

local instance lrrpeQCatQuasicategory (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance lrrpePullbackCornerIndexCategory : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance lrrpePushoutCornerIndexCategory : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-! ## Section 1: Saturated Edge Marking & Replete Roof Isofibrations -/

section SaturatedMarkingAndRepleteRoofIsofibrations

private lemma yonedaEquiv_delta_comp_lrrpe {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  change X.map (SimplexCategory.δ i).op
    (f.app (op ⦋n + 1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) = _
  rw [← NatTrans.naturality_apply f (SimplexCategory.δ i).op]
  rfl

private lemma edgeIsEquivalence_of_edge_eq_lrrpe
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he : EdgeIsEquivalence e) (h : e.edge = e'.edge) :
    EdgeIsEquivalence e' := by
  have hx : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  have hy : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  subst hx hy
  have hE : e = e' := SSet.Edge.ext h
  exact hE ▸ he

private lemma internalHomPrecomp_comp_eval_lrrpe {K₁ K₂ Q : SSet.{u}} (i : K₁ ⟶ K₂) (k : K₁ _⦋0⦌) :
    internalHomPrecomp i Q ≫ internalHomEvaluationAtVertex K₁ Q k =
      internalHomEvaluationAtVertex K₂ Q (i.app (op ⦋0⦌) k) := by
  unfold internalHomPrecomp internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  have hunit : K₁.unitHomEquiv.symm k ≫ i = K₂.unitHomEquiv.symm (i.app (op ⦋0⦌) k) := by
    apply K₂.unitHomEquiv.injective
    simp [SSet.unitHomEquiv]
  have hpre : (K₁ ◁ (MonoidalClosed.pre i).app Q) ≫ (ihom.ev K₁).app Q =
      (i ▷ ((ihom K₂).obj Q)) ≫ (ihom.ev K₂).app Q := by simp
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

private lemma ihom_map_comp_precomp_lrrpe {K₁ K₂ X Y : SSet.{u}} (i : K₁ ⟶ K₂) (f : X ⟶ Y) :
    (ihom K₂).map f ≫ internalHomPrecomp i Y = internalHomPrecomp i X ≫ (ihom K₁).map f := by
  unfold internalHomPrecomp
  exact (MonoidalClosed.pre i).naturality f

private lemma ihom_map_comp_eval_lrrpe {K X Y : SSet.{u}} (f : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map f ≫ internalHomEvaluationAtVertex K Y k =
      internalHomEvaluationAtVertex K X k ≫ f := by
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
    ← Category.assoc ((λ_ ((ihom K).obj X)).inv) ((𝟙_ SSet.{u}) ◁ (ihom K).map f),
    ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]

private lemma mono_of_domain_unit_lrrpe {X : SSet.{u}} (f : 𝟙_ SSet.{u} ⟶ X) : Mono f :=
  ⟨fun {_} a b _ ↦ (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext a b⟩

private lemma internalHomEvaluationAtVertex_eq_precomp_unitIso_lrrpe {K : SSet.{u}} (L : SSet.QCat.{u})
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
  have h2 := internalHomPrecomp_comp_eval_lrrpe (Q := L.obj) (K.unitHomEquiv.symm k) PUnit.unit
  have hk : (K.unitHomEquiv.symm k).app (op ⦋0⦌) PUnit.unit = k := by
    change SSet.unitHomEquiv K (K.unitHomEquiv.symm k) = k
    exact Equiv.apply_symm_apply _ _
  rw [hk] at h2
  exact h2.symm

/-- **Saturated edge marking** induced by a functor `ell : A ⟶ L` between quasicategories:
an edge `e` of `A` is marked iff its image `ell(e)` is an equivalence in `L`. -/
def saturatedEdgeMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L) : EdgeMarking A.obj where
  marked e := EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom)
  id_marked x := by
    have heq : ((SSet.Edge.mk' (SSet.Edge.id x).edge).map ell.hom).edge =
        (SSet.Edge.id (ell.hom.app (op ⦋0⦌) x)).edge := by
      change ell.hom.app (op ⦋1⦌) (A.obj.σ (0 : Fin 1) x) = L.obj.σ (0 : Fin 1) (ell.hom.app (op ⦋0⦌) x)
      exact NatTrans.naturality_apply ell.hom (SimplexCategory.σ (0 : Fin 1)).op x
    exact edgeIsEquivalence_of_edge_eq_lrrpe ((equivEdgeMarking L.obj).id_marked _) heq.symm

lemma saturatedEdgeMarking_inverts {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    ∀ e : A.obj _⦋1⦌, (saturatedEdgeMarking ell).marked e →
      EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom) :=
  fun _ h ↦ h

lemma saturatedEdgeMarking_twoOfThree {A L : SSet.QCat.{u}} (ell : A ⟶ L) (σ : A.obj _⦋2⦌) :
    let d₂ := (saturatedEdgeMarking ell).marked (A.obj.δ (2 : Fin 3) σ)
    let d₀ := (saturatedEdgeMarking ell).marked (A.obj.δ (0 : Fin 3) σ)
    let d₁ := (saturatedEdgeMarking ell).marked (A.obj.δ (1 : Fin 3) σ)
    (d₂ → d₀ → d₁) ∧ (d₂ → d₁ → d₀) ∧ (d₀ → d₁ → d₂) := by
  have h23 := edgeIsEquivalence_twoOfThree (ell.hom.app (op ⦋2⦌) σ)
  have hd : ∀ i : Fin 3,
      ((SSet.Edge.mk' (A.obj.δ i σ)).map ell.hom).edge =
        (SSet.Edge.mk' (L.obj.δ i (ell.hom.app (op ⦋2⦌) σ))).edge := fun i ↦ by
    change ell.hom.app (op ⦋1⦌) (A.obj.δ i σ) = L.obj.δ i (ell.hom.app (op ⦋2⦌) σ)
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.δ i).op σ
  refine ⟨fun h2 h0 ↦ ?_, fun h2 h1 ↦ ?_, fun h0 h1 ↦ ?_⟩
  · exact edgeIsEquivalence_of_edge_eq_lrrpe
      (h23.1 (edgeIsEquivalence_of_edge_eq_lrrpe h2 (hd 2))
        (edgeIsEquivalence_of_edge_eq_lrrpe h0 (hd 0))) (hd 1).symm
  · exact edgeIsEquivalence_of_edge_eq_lrrpe
      (h23.2.1 (edgeIsEquivalence_of_edge_eq_lrrpe h2 (hd 2))
        (edgeIsEquivalence_of_edge_eq_lrrpe h1 (hd 1))) (hd 0).symm
  · exact edgeIsEquivalence_of_edge_eq_lrrpe
      (h23.2.2 (edgeIsEquivalence_of_edge_eq_lrrpe h0 (hd 0))
        (edgeIsEquivalence_of_edge_eq_lrrpe h1 (hd 1))) (hd 2).symm

/-- For any edge `α` in `Fun(Δ[1], Q)` whose source and target arrows are equivalences in `Q`,
the source-vertex evaluation `ev₀(α)` is an equivalence iff the target-vertex evaluation
`ev₁(α)` is an equivalence. -/
theorem arrow_ev0_equiv_iff_ev1_equiv_of_endpoints_equiv {Q : SSet.{u}} [SSet.Quasicategory Q]
    {a₁ a₂ : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌} (α : SSet.Edge a₁ a₂)
    (ha₁ : EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₁).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
    (ha₂ : EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomVertexMap (Δ[1] : SSet.{u}) Q a₂).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) :
    EdgeIsEquivalence (SSet.Edge.mk' ((internalHomEdgeEval₀ Q).app (op ⦋1⦌) α.edge)) ↔
    EdgeIsEquivalence (SSet.Edge.mk' ((internalHomEdgeEval₁ Q).app (op ⦋1⦌) α.edge)) := by
  let Sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q :=
    (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm α.edge)
  let τ_lo : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (SSet.stdSimplex.σ (1 : Fin 2)) (SSet.stdSimplex.σ (0 : Fin 2))
  let τ_hi : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (SSet.stdSimplex.σ (0 : Fin 2)) (SSet.stdSimplex.σ (1 : Fin 2))
  let σ_lo : Q _⦋2⦌ := SSet.yonedaEquiv (τ_lo ≫ Sq)
  let σ_hi : Q _⦋2⦌ := SSet.yonedaEquiv (τ_hi ≫ Sq)
  have hdiag : Q.δ (1 : Fin 3) σ_lo = Q.δ (1 : Fin 3) σ_hi := by
    rw [yonedaEquiv_delta_comp_lrrpe 1 (τ_lo ≫ Sq), yonedaEquiv_delta_comp_lrrpe 1 (τ_hi ≫ Sq)]
    have hτ : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ_lo = SSet.stdSimplex.δ (1 : Fin 3) ≫ τ_hi := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [τ_lo, τ_hi, Category.assoc, CartesianMonoidalCategory.lift_fst]
        change SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) =
          SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.map (SimplexCategory.σ 0)
        rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
        congr 1; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
      · simp only [τ_lo, τ_hi, Category.assoc, CartesianMonoidalCategory.lift_snd]
        change SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) =
          SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.map (SimplexCategory.σ 1)
        rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
        congr 1; apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    rw [← Category.assoc, ← Category.assoc, hτ]
    simp only [Sq, Category.assoc]
  have hSq_d2_hi : Q.δ (2 : Fin 3) σ_hi =
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q a₁).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [yonedaEquiv_delta_comp_lrrpe 2 (τ_hi ≫ Sq)]
    have h1 : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ_hi ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
        (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
    simp only [Sq, ← Category.assoc]
    rw [Category.assoc (SSet.stdSimplex.δ (2 : Fin 3)), h1, Category.assoc,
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
      rw [← yonedaEquiv_delta_comp_lrrpe 1, Equiv.apply_symm_apply]
    rw [hd1]; rfl
  have hSq_d0_lo : Q.δ (0 : Fin 3) σ_lo =
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q a₂).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [yonedaEquiv_delta_comp_lrrpe 0 (τ_lo ≫ Sq)]
    have h1 : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ_lo ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
        (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
    simp only [Sq, ← Category.assoc]
    rw [Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), h1, Category.assoc,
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
      rw [← yonedaEquiv_delta_comp_lrrpe 0, Equiv.apply_symm_apply]
    rw [hd0]; rfl
  have hSq_d2_lo : Q.δ (2 : Fin 3) σ_lo = (internalHomEdgeEval₀ Q).app (op ⦋1⦌) α.edge := by
    rw [yonedaEquiv_delta_comp_lrrpe 2 (τ_lo ≫ Sq)]
    have hmap : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ_lo ≫ Sq =
        SSet.yonedaEquiv.symm α.edge ≫ internalHomEdgeEval₀ Q := by
      unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex
      have h1 : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ_lo ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
          (λ_ (Δ[1] : SSet.{u})).inv ≫
            (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex0) ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
      simp only [Sq, ← Category.assoc]
      rw [Category.assoc (SSet.stdSimplex.δ (2 : Fin 3)), h1, Category.assoc,
        MonoidalClosed.uncurry_eq, ← Category.assoc _ ((Δ[1] : SSet.{u}) ◁ _),
        ← MonoidalCategory.whisker_exchange]
      simp only [← Category.assoc]
      rw [← MonoidalCategory.leftUnitor_inv_naturality, MonoidalCategory.tensorHom_id]
    rw [← Category.assoc, Category.assoc (SSet.stdSimplex.δ (2 : Fin 3)), hmap,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hSq_d0_hi : Q.δ (0 : Fin 3) σ_hi = (internalHomEdgeEval₁ Q).app (op ⦋1⦌) α.edge := by
    rw [yonedaEquiv_delta_comp_lrrpe 0 (τ_hi ≫ Sq)]
    have hmap : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ_hi ≫ Sq =
        SSet.yonedaEquiv.symm α.edge ≫ internalHomEdgeEval₁ Q := by
      unfold internalHomEdgeEval₁ internalHomEvaluationAtVertex
      have h1 : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ_hi ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
          (λ_ (Δ[1] : SSet.{u})).inv ≫
            (((Δ[1] : SSet.{u}).unitHomEquiv.symm stdSimplex1Vertex1) ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          (apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl)
      simp only [Sq, ← Category.assoc]
      rw [Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), h1, Category.assoc,
        MonoidalClosed.uncurry_eq, ← Category.assoc _ ((Δ[1] : SSet.{u}) ◁ _),
        ← MonoidalCategory.whisker_exchange]
      simp only [← Category.assoc]
      rw [← MonoidalCategory.leftUnitor_inv_naturality, MonoidalCategory.tensorHom_id]
    rw [← Category.assoc, Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), hmap,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hd2_hi : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ_hi)) :=
    edgeIsEquivalence_of_edge_eq_lrrpe ha₁ hSq_d2_hi.symm
  have hd0_lo : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ_lo)) :=
    edgeIsEquivalence_of_edge_eq_lrrpe ha₂ hSq_d0_lo.symm
  constructor
  · intro hev0
    have hd2_lo : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ_lo)) :=
      edgeIsEquivalence_of_edge_eq_lrrpe hev0 hSq_d2_lo.symm
    have hd1_lo : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ_lo)) :=
      (edgeIsEquivalence_twoOfThree σ_lo).1 hd2_lo hd0_lo
    have hd1_hi : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ_hi)) :=
      edgeIsEquivalence_of_edge_eq_lrrpe hd1_lo hdiag
    have hd0_hi : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ_hi)) :=
      (edgeIsEquivalence_twoOfThree σ_hi).2.1 hd2_hi hd1_hi
    exact edgeIsEquivalence_of_edge_eq_lrrpe hd0_hi hSq_d0_hi
  · intro hev1
    have hd0_hi : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ_hi)) :=
      edgeIsEquivalence_of_edge_eq_lrrpe hev1 hSq_d0_hi.symm
    have hd1_hi : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ_hi)) :=
      (edgeIsEquivalence_twoOfThree σ_hi).1 hd2_hi hd0_hi
    have hd1_lo : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ_lo)) :=
      edgeIsEquivalence_of_edge_eq_lrrpe hd1_hi hdiag.symm
    have hd2_lo : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ_lo)) :=
      (edgeIsEquivalence_twoOfThree σ_lo).2.2 hd0_lo hd1_lo
    exact edgeIsEquivalence_of_edge_eq_lrrpe hd2_lo hSq_d2_lo

private lemma quasicategory_of_pullback_right_qcatIsofibration_lrrpe
    {A B C : SSet.{u}} [SSet.Quasicategory A] [SSet.Quasicategory B] [SSet.Quasicategory C]
    (f : A ⟶ C) (g : B ⟶ C) (hg : QCatIsofibration g) :
    SSet.Quasicategory (pullback f g) := by
  have : SSet.InnerFibration (pullback.fst f g) :=
    (qcatIsofibration_pullback_fst f g hg).innerFibration
  exact SSet.quasicategory_of_innerFibration (pullback.fst f g)

private lemma internalHomVertexMap_internalHomPrecomp_lrrpe {K₁ K₂ Q : SSet.{u}}
    (i : K₁ ⟶ K₂) (x : ((ihom K₂).obj Q) _⦋0⦌) :
    internalHomVertexMap K₁ Q ((internalHomPrecomp i Q).app (op ⦋0⦌) x) =
      i ≫ internalHomVertexMap K₂ Q x := by
  unfold internalHomVertexMap
  have hunit : ((ihom K₁).obj Q).unitHomEquiv.symm ((internalHomPrecomp i Q).app (op ⦋0⦌) x) =
      ((ihom K₂).obj Q).unitHomEquiv.symm x ≫ internalHomPrecomp i Q := by
    apply ((ihom K₁).obj Q).unitHomEquiv.injective
    simp [SSet.unitHomEquiv]
  rw [hunit]
  change (ρ_ K₁).inv ≫ (K₁ ◁ (((ihom K₂).obj Q).unitHomEquiv.symm x ≫
      (MonoidalClosed.pre i).app Q)) ≫ (ihom.ev K₁).app Q =
    i ≫ (ρ_ K₂).inv ≫ (K₂ ◁ ((ihom K₂).obj Q).unitHomEquiv.symm x) ≫ (ihom.ev K₂).app Q
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hpre : (K₁ ◁ (MonoidalClosed.pre i).app Q) ≫ (ihom.ev K₁).app Q =
      (i ▷ ((ihom K₂).obj Q)) ≫ (ihom.ev K₂).app Q := by simp
  rw [hpre, ← Category.assoc (K₁ ◁ _), MonoidalCategory.whisker_exchange, Category.assoc,
    ← Category.assoc (ρ_ K₁).inv, ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]

private lemma internalHomVertexMap_postcomp_lrrpe {K A L : SSet.{u}} (f : A ⟶ L)
    (u : ((ihom K).obj A) _⦋0⦌) :
    internalHomVertexMap K L (((ihom K).map f).app (op ⦋0⦌) u) =
      internalHomVertexMap K A u ≫ f := by
  unfold internalHomVertexMap
  have hunit : ((ihom K).obj L).unitHomEquiv.symm (((ihom K).map f).app (op ⦋0⦌) u) =
      ((ihom K).obj A).unitHomEquiv.symm u ≫ (ihom K).map f := by
    apply ((ihom K).obj L).unitHomEquiv.injective
    simp [SSet.unitHomEquiv]
  rw [hunit]
  change (ρ_ K).inv ≫ (K ◁ (((ihom K).obj A).unitHomEquiv.symm u ≫ (ihom K).map f)) ≫
      (ihom.ev K).app L =
    ((ρ_ K).inv ≫ (K ◁ ((ihom K).obj A).unitHomEquiv.symm u) ≫ (ihom.ev K).app A) ≫ f
  simp [MonoidalCategory.whiskerLeft_comp, Category.assoc]

private def pullbackCornerLRSubcomplex_lrrpe : SSet.Subcomplex PullbackCornerShape.{u} where
  obj U := { σ | (∀ i, σ.obj i = ULift.up WalkingCospan.left) ∨
                 (∀ i, σ.obj i = ULift.up WalkingCospan.right) }
  map _ _ h := by
    rcases h with hL | hR
    · exact Or.inl (fun i ↦ hL _)
    · exact Or.inr (fun i ↦ hR _)

private noncomputable def pullbackCornerLR_hom_iso_lrrpe (Q : SSet.{u}) :
    (ihom (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).obj Q ≅ Q ⊗ Q := by
  let vL : (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left),
      Or.inl (fun i ↦ by fin_cases i; rfl)⟩
  let vR : (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right),
      Or.inr (fun i ↦ by fin_cases i; rfl)⟩
  refine {
  hom := CartesianMonoidalCategory.lift
    (internalHomEvaluationAtVertex _ Q vL)
    (internalHomEvaluationAtVertex _ Q vR)
  inv := MonoidalClosed.curry
    { app := fun U ↦ TypeCat.ofHom (fun ⟨⟨σ, _⟩, ⟨qL, qR⟩⟩ ↦
        if σ.obj 0 = ULift.up WalkingCospan.left then qL else qR)
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨σ, hσ⟩, ⟨qL, qR⟩⟩
        rcases hσ with hL | hR
        · have h1 : σ.obj 0 = ULift.up WalkingCospan.left := hL 0
          have h2 : (PullbackCornerShape.{u}.map f σ).obj 0 = ULift.up WalkingCospan.left :=
            hL (f.unop.toOrderHom 0)
          change (if (PullbackCornerShape.{u}.map f σ).obj 0 = ULift.up WalkingCospan.left
            then Q.map f qL else Q.map f qR) =
            Q.map f (if σ.obj 0 = ULift.up WalkingCospan.left then qL else qR)
          simp only [h1, h2, ↓reduceIte]
        · have h1 : σ.obj 0 ≠ ULift.up WalkingCospan.left := by rw [hR 0]; intro h; cases h
          have h2 : (PullbackCornerShape.{u}.map f σ).obj 0 ≠ ULift.up WalkingCospan.left := by
            change σ.obj (f.unop.toOrderHom 0) ≠ ULift.up WalkingCospan.left
            rw [hR (f.unop.toOrderHom 0)]; intro h; cases h
          change (if (PullbackCornerShape.{u}.map f σ).obj 0 = ULift.up WalkingCospan.left
            then Q.map f qL else Q.map f qR) =
            Q.map f (if σ.obj 0 = ULift.up WalkingCospan.left then qL else qR)
          simp only [h1, h2, ↓reduceIte] }
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext
    rintro ⟨⟨σ, hσ⟩, g⟩
    rcases hσ with hL | hR
    · have hσeq : (⟨σ, Or.inl hL⟩ : (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).obj U) =
          ((pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vL).app U PUnit.unit := by
        apply Subtype.ext
        apply CategoryTheory.ComposableArrows.ext (fun i ↦ by exact hL i)
        intro i hi; apply Subsingleton.elim
      have h1 : σ.obj 0 = ULift.up WalkingCospan.left := hL 0
      change (if σ.obj 0 = ULift.up WalkingCospan.left then _ else _) = _
      simp only [h1, ↓reduceIte]
      change ((ihom.ev (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U
        (((pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vL).app U PUnit.unit, g) =
        ((ihom.ev (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U (⟨σ, Or.inl hL⟩, g)
      rw [← hσeq]
    · have h1 : σ.obj 0 ≠ ULift.up WalkingCospan.left := by rw [hR 0]; intro h; cases h
      have hσeq : (⟨σ, Or.inr hR⟩ : (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).obj U) =
          ((pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vR).app U PUnit.unit := by
        apply Subtype.ext
        apply CategoryTheory.ComposableArrows.ext (fun i ↦ by exact hR i)
        intro i hi; apply Subsingleton.elim
      change (if σ.obj 0 = ULift.up WalkingCospan.left then _ else _) = _
      simp only [h1, ↓reduceIte]
      change ((ihom.ev (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U
        (((pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vR).app U PUnit.unit, g) =
        ((ihom.ev (pullbackCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U (⟨σ, Or.inr hR⟩, g)
      rw [← hσeq]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
        internalHomEvaluationAtVertex]
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
        MonoidalCategory.tensorHom_id, MonoidalCategory.whisker_exchange_assoc]
      change (λ_ (Q ⊗ Q)).inv ≫ _ ≫ MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨qL, qR⟩
      change (if ULift.up WalkingCospan.left = ULift.up WalkingCospan.left then qL else qR) = qL
      simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
        internalHomEvaluationAtVertex]
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
        MonoidalCategory.tensorHom_id, MonoidalCategory.whisker_exchange_assoc]
      change (λ_ (Q ⊗ Q)).inv ≫ _ ≫ MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨qL, qR⟩
      change (if ULift.up WalkingCospan.right = ULift.up WalkingCospan.left then qL else qR) = qR
      exact ite_eq_right (by intro h; cases h) }

private def pushoutCornerLRSubcomplex_lrrpe : SSet.Subcomplex PushoutCornerShape.{u} where
  obj U := { σ | (∀ i, σ.obj i = ULift.up WalkingSpan.left) ∨
                 (∀ i, σ.obj i = ULift.up WalkingSpan.right) }
  map _ _ h := by
    rcases h with hL | hR
    · exact Or.inl (fun i ↦ hL _)
    · exact Or.inr (fun i ↦ hR _)

private noncomputable def pushoutCornerLR_hom_iso_lrrpe (Q : SSet.{u}) :
    (ihom (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).obj Q ≅ Q ⊗ Q := by
  let vL : (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left),
      Or.inl (fun i ↦ by fin_cases i; rfl)⟩
  let vR : (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right),
      Or.inr (fun i ↦ by fin_cases i; rfl)⟩
  refine {
  hom := CartesianMonoidalCategory.lift
    (internalHomEvaluationAtVertex _ Q vL)
    (internalHomEvaluationAtVertex _ Q vR)
  inv := MonoidalClosed.curry
    { app := fun U ↦ TypeCat.ofHom (fun ⟨⟨σ, _⟩, ⟨qL, qR⟩⟩ ↦
        if σ.obj 0 = ULift.up WalkingSpan.left then qL else qR)
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨σ, hσ⟩, ⟨qL, qR⟩⟩
        rcases hσ with hL | hR
        · have h1 : σ.obj 0 = ULift.up WalkingSpan.left := hL 0
          have h2 : (PushoutCornerShape.{u}.map f σ).obj 0 = ULift.up WalkingSpan.left :=
            hL (f.unop.toOrderHom 0)
          change (if (PushoutCornerShape.{u}.map f σ).obj 0 = ULift.up WalkingSpan.left
            then Q.map f qL else Q.map f qR) =
            Q.map f (if σ.obj 0 = ULift.up WalkingSpan.left then qL else qR)
          simp only [h1, h2, ↓reduceIte]
        · have h1 : σ.obj 0 ≠ ULift.up WalkingSpan.left := by rw [hR 0]; intro h; cases h
          have h2 : (PushoutCornerShape.{u}.map f σ).obj 0 ≠ ULift.up WalkingSpan.left := by
            change σ.obj (f.unop.toOrderHom 0) ≠ ULift.up WalkingSpan.left
            rw [hR (f.unop.toOrderHom 0)]; intro h; cases h
          change (if (PushoutCornerShape.{u}.map f σ).obj 0 = ULift.up WalkingSpan.left
            then Q.map f qL else Q.map f qR) =
            Q.map f (if σ.obj 0 = ULift.up WalkingSpan.left then qL else qR)
          simp only [h1, h2, ↓reduceIte] }
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext
    rintro ⟨⟨σ, hσ⟩, g⟩
    rcases hσ with hL | hR
    · have hσeq : (⟨σ, Or.inl hL⟩ : (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).obj U) =
          ((pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vL).app U PUnit.unit := by
        apply Subtype.ext
        apply CategoryTheory.ComposableArrows.ext (fun i ↦ by exact hL i)
        intro i hi; apply Subsingleton.elim
      have h1 : σ.obj 0 = ULift.up WalkingSpan.left := hL 0
      change (if σ.obj 0 = ULift.up WalkingSpan.left then _ else _) = _
      simp only [h1, ↓reduceIte]
      change ((ihom.ev (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U
        (((pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vL).app U PUnit.unit, g) =
        ((ihom.ev (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U (⟨σ, Or.inl hL⟩, g)
      rw [← hσeq]
    · have h1 : σ.obj 0 ≠ ULift.up WalkingSpan.left := by rw [hR 0]; intro h; cases h
      have hσeq : (⟨σ, Or.inr hR⟩ : (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).obj U) =
          ((pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vR).app U PUnit.unit := by
        apply Subtype.ext
        apply CategoryTheory.ComposableArrows.ext (fun i ↦ by exact hR i)
        intro i hi; apply Subsingleton.elim
      change (if σ.obj 0 = ULift.up WalkingSpan.left then _ else _) = _
      simp only [h1, ↓reduceIte]
      change ((ihom.ev (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U
        (((pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u}).unitHomEquiv.symm vR).app U PUnit.unit, g) =
        ((ihom.ev (pushoutCornerLRSubcomplex_lrrpe.{u} : SSet.{u})).app Q).app U (⟨σ, Or.inr hR⟩, g)
      rw [← hσeq]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp,
        internalHomEvaluationAtVertex]
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
        MonoidalCategory.tensorHom_id, MonoidalCategory.whisker_exchange_assoc]
      change (λ_ (Q ⊗ Q)).inv ≫ _ ≫ MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨qL, qR⟩
      change (if ULift.up WalkingSpan.left = ULift.up WalkingSpan.left then qL else qR) = qL
      simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
        internalHomEvaluationAtVertex]
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
        MonoidalCategory.tensorHom_id, MonoidalCategory.whisker_exchange_assoc]
      change (λ_ (Q ⊗ Q)).inv ≫ _ ≫ MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨qL, qR⟩
      change (if ULift.up WalkingSpan.right = ULift.up WalkingSpan.left then qL else qR) = qR
      exact ite_eq_right (by intro h; cases h) }

/-- Repleteness of `isRightRoofVertex A (saturatedEdgeMarking ell)` along equivalences in
`Fun(PullbackCornerShape, A)`. -/
lemma isRightRoofVertex_saturated_replete {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    {u v : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋0⦌}
    (e : SSet.Edge u v) (he : EdgeIsEquivalence e)
    (hu : isRightRoofVertex A (saturatedEdgeMarking ell) u) :
    isRightRoofVertex A (saturatedEdgeMarking ell) v := by
  let F : ((ihom PullbackCornerShape.{u}).obj A.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj L.obj) :=
    (ihom PullbackCornerShape.{u}).map ell.hom ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj
  have hiff := edgeIsEquivalence_of_arrowEquivalence (e.map F) (he.map F)
  have heval : ∀ w : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋0⦌,
      ((SSet.Edge.mk'
        ((internalHomVertexMap PullbackCornerShape.{u} A.obj w).app (op ⦋1⦌)
          (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))).map ell.hom).edge =
      (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj (F.app (op ⦋0⦌) w)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := fun w ↦ by
    change ((pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} A.obj w) ≫ ell.hom).app (op ⦋1⦌) _ = _
    rw [Category.assoc, ← internalHomVertexMap_postcomp_lrrpe,
      ← internalHomVertexMap_internalHomPrecomp_lrrpe]
    rfl
  exact edgeIsEquivalence_of_edge_eq_lrrpe
    (hiff (edgeIsEquivalence_of_edge_eq_lrrpe hu (heval u))) (heval v).symm

/-- Repleteness of `isLeftRoofVertex A (saturatedEdgeMarking ell)` along equivalences in
`Fun(PushoutCornerShape, A)`. -/
lemma isLeftRoofVertex_saturated_replete {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    {u v : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋0⦌}
    (e : SSet.Edge u v) (he : EdgeIsEquivalence e)
    (hu : isLeftRoofVertex A (saturatedEdgeMarking ell) u) :
    isLeftRoofVertex A (saturatedEdgeMarking ell) v := by
  let F : ((ihom PushoutCornerShape.{u}).obj A.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj L.obj) :=
    (ihom PushoutCornerShape.{u}).map ell.hom ≫
      internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj
  have hiff := edgeIsEquivalence_of_arrowEquivalence (e.map F) (he.map F)
  have heval : ∀ w : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋0⦌,
      ((SSet.Edge.mk'
        ((internalHomVertexMap PushoutCornerShape.{u} A.obj w).app (op ⦋1⦌)
          (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))).map ell.hom).edge =
      (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj (F.app (op ⦋0⦌) w)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := fun w ↦ by
    change ((pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} A.obj w) ≫ ell.hom).app (op ⦋1⦌) _ = _
    rw [Category.assoc, ← internalHomVertexMap_postcomp_lrrpe,
      ← internalHomVertexMap_internalHomPrecomp_lrrpe]
    rfl
  exact edgeIsEquivalence_of_edge_eq_lrrpe
    (hiff (edgeIsEquivalence_of_edge_eq_lrrpe hu (heval u))) (heval v).symm

/-- Joint endpoint evaluation on `rightRoofQCat A (saturatedEdgeMarking ell)` is a
`QCatIsofibration`. -/
theorem rightRoof_leftRightEval_qcatIsofibration_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift
        (rightRoofEvalLeft A (saturatedEdgeMarking ell))
        (rightRoofEvalRight A (saturatedEdgeMarking ell))) := by
  let pAmb : ((ihom PullbackCornerShape.{u}).obj A.obj) ⟶ A.obj ⊗ A.obj :=
    CartesianMonoidalCategory.lift
      (internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj)
      (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj)
  have hpAmb : QCatIsofibration pAmb := by
    let eLR := pullbackCornerLR_hom_iso_lrrpe A.obj
    have hfac : pAmb = internalHomPrecomp pullbackCornerLRSubcomplex_lrrpe.{u}.ι A.obj ≫ eLR.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pAmb, eLR, pullbackCornerLR_hom_iso_lrrpe, CartesianMonoidalCategory.lift_fst,
          Category.assoc, internalHomEdgeEval₀, internalHomPrecomp_comp_eval_lrrpe]
        congr 1
      · simp only [pAmb, eLR, pullbackCornerLR_hom_iso_lrrpe, CartesianMonoidalCategory.lift_snd,
          Category.assoc, internalHomEdgeEval₀, internalHomPrecomp_comp_eval_lrrpe]
        congr 1
    rw [hfac]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction pullbackCornerLRSubcomplex_lrrpe.{u}.ι A)
      (qcatIsofibration_of_isIso eLR.hom)
  have hcompEq :
      CartesianMonoidalCategory.lift
        (rightRoofEvalLeft A (saturatedEdgeMarking ell))
        (rightRoofEvalRight A (saturatedEdgeMarking ell)) =
      (rightRoofQCatIncl A (saturatedEdgeMarking ell)).hom ≫ pAmb := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [hcompEq]
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _
    (fun e he hu ↦ isRightRoofVertex_saturated_replete ell e he hu)

/-- Left-endpoint evaluation on `rightRoofQCat A (saturatedEdgeMarking ell)` is a
`QCatIsofibration`. -/
theorem rightRoofEvalLeft_qcatIsofibration_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    QCatIsofibration (rightRoofEvalLeft A (saturatedEdgeMarking ell)) := by
  let vLeft : (𝟙_ SSet.{u}) ⟶ PullbackCornerShape.{u} :=
    PullbackCornerShape.{u}.unitHomEquiv.symm
      (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left))
  have : Mono vLeft := mono_of_domain_unit_lrrpe vLeft
  have hpAmb : QCatIsofibration
      (internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj) := by
    have hfac : internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj =
        (functorQCatRestriction vLeft A).hom ≫ (functorQCatUnitIso A).hom.hom := by
      rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval_lrrpe,
        ← internalHomEvaluationAtVertex_eq_precomp_unitIso_lrrpe A]
      congr 1
    rw [hfac]
    exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction vLeft A)
      (qcatIsofibration_of_isIso (functorQCatUnitIso A).hom.hom)
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _
    (fun e he hu ↦ isRightRoofVertex_saturated_replete ell e he hu)

/-- Right-endpoint evaluation
`underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :
  underSliceLeftRoof A (saturatedEdgeMarking ell) x ⟶ A.obj`
is a `QCatIsofibration`. -/
theorem underSliceLeftRoofRightEval_qcatIsofibration_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (x : A.obj _⦋0⦌) :
    QCatIsofibration (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) := by
  let evLR := CartesianMonoidalCategory.lift
    (rightRoofEvalLeft A (saturatedEdgeMarking ell))
    (rightRoofEvalRight A (saturatedEdgeMarking ell))
  let inclX : A.obj ⟶ A.obj ⊗ A.obj :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 A.obj)
  let pSnd := pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A (saturatedEdgeMarking ell))
  have hpb : IsPullback
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) pSnd inclX evLR := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) pSnd (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [inclX, evLR, Category.assoc, CartesianMonoidalCategory.lift_fst]
          have hconst : underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x ≫ SSet.const x =
              pullback.fst (endpointVertex A.obj x) (rightRoofEvalLeft A (saturatedEdgeMarking ell)) ≫
                endpointVertex A.obj x := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
          rw [hconst, pullback.condition]
        · simp only [inclX, evLR, Category.assoc, CartesianMonoidalCategory.lift_snd,
            Category.comp_id]
          rfl)) (fun s ↦ ?_))
    have hsL : s.fst ≫ SSet.const x = s.snd ≫ rightRoofEvalLeft A (saturatedEdgeMarking ell) := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hsR : s.fst = s.snd ≫ rightRoofEvalRight A (saturatedEdgeMarking ell) := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hconst : SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex A.obj x =
        s.fst ≫ SSet.const x := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
      rfl
    refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd
        (hconst.trans hsL), ?_, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left, underSliceLeftRoofRightEval]
      erw [pullback.lift_snd_assoc]
      exact hsR.symm
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_right, pSnd]
      erw [pullback.lift_snd]
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_right] at hm₂ ⊢
      exact pullback.hom_ext
        (f := endpointVertex A.obj x) (g := rightRoofEvalLeft A (saturatedEdgeMarking ell))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by erw [pullback.lift_snd]; exact hm₂)
  exact qcatIsofibration_of_isPullback hpb (rightRoof_leftRightEval_qcatIsofibration_saturated ell)

/-- Joint endpoint evaluation on `leftRoofQCat A (saturatedEdgeMarking ell)` is a
`QCatIsofibration`. -/
theorem leftRoof_leftRightEval_qcatIsofibration_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift
        (leftRoofEvalLeft A (saturatedEdgeMarking ell))
        (leftRoofEvalRight A (saturatedEdgeMarking ell))) := by
  let pAmb : ((ihom PushoutCornerShape.{u}).obj A.obj) ⟶ A.obj ⊗ A.obj :=
    CartesianMonoidalCategory.lift
      (internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj)
      (internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj)
  have hpAmb : QCatIsofibration pAmb := by
    let eLR := pushoutCornerLR_hom_iso_lrrpe A.obj
    have hfac : pAmb = internalHomPrecomp pushoutCornerLRSubcomplex_lrrpe.{u}.ι A.obj ≫ eLR.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [pAmb, eLR, pushoutCornerLR_hom_iso_lrrpe, CartesianMonoidalCategory.lift_fst,
          Category.assoc, internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe]
        congr 1
      · simp only [pAmb, eLR, pushoutCornerLR_hom_iso_lrrpe, CartesianMonoidalCategory.lift_snd,
          Category.assoc, internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe]
        congr 1
    rw [hfac]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction pushoutCornerLRSubcomplex_lrrpe.{u}.ι A)
      (qcatIsofibration_of_isIso eLR.hom)
  have hcompEq :
      CartesianMonoidalCategory.lift
        (leftRoofEvalLeft A (saturatedEdgeMarking ell))
        (leftRoofEvalRight A (saturatedEdgeMarking ell)) =
      (leftRoofQCatIncl A (saturatedEdgeMarking ell)).hom ≫ pAmb := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [hcompEq]
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _
    (fun e he hu ↦ isLeftRoofVertex_saturated_replete ell e he hu)

/-- Right-endpoint evaluation on `leftRoofQCat A (saturatedEdgeMarking ell)` is a
`QCatIsofibration`. -/
theorem leftRoofEvalRight_qcatIsofibration_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    QCatIsofibration (leftRoofEvalRight A (saturatedEdgeMarking ell)) := by
  let vRight : (𝟙_ SSet.{u}) ⟶ PushoutCornerShape.{u} :=
    PushoutCornerShape.{u}.unitHomEquiv.symm
      (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right))
  have : Mono vRight := mono_of_domain_unit_lrrpe vRight
  have hpAmb : QCatIsofibration
      (internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj) := by
    have hfac : internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj =
        (functorQCatRestriction vRight A).hom ≫ (functorQCatUnitIso A).hom.hom := by
      rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe,
        ← internalHomEvaluationAtVertex_eq_precomp_unitIso_lrrpe A]
      congr 1
    rw [hfac]
    exact qcatIsofibration_comp (qcatIsofibration_functorQCatRestriction vRight A)
      (qcatIsofibration_of_isIso (functorQCatUnitIso A).hom.hom)
  exact qcatIsofibration_replete_fullSubcomplex hpAmb _
    (fun e he hu ↦ isLeftRoofVertex_saturated_replete ell e he hu)

/-- Left-endpoint evaluation
`overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :
  overSliceRightRoof A (saturatedEdgeMarking ell) x ⟶ A.obj`
is a `QCatIsofibration`. -/
theorem overSliceRightRoofLeftEval_qcatIsofibration_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (x : A.obj _⦋0⦌) :
    QCatIsofibration (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) := by
  let evLR := CartesianMonoidalCategory.lift
    (leftRoofEvalLeft A (saturatedEdgeMarking ell))
    (leftRoofEvalRight A (saturatedEdgeMarking ell))
  let inclX : A.obj ⟶ A.obj ⊗ A.obj :=
    CartesianMonoidalCategory.lift (𝟙 A.obj) (SSet.const x)
  let pSnd := pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A (saturatedEdgeMarking ell))
  have hpb : IsPullback
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) pSnd inclX evLR := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) pSnd (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [inclX, evLR, Category.assoc, CartesianMonoidalCategory.lift_fst,
            Category.comp_id]
          rfl
        · simp only [inclX, evLR, Category.assoc, CartesianMonoidalCategory.lift_snd]
          have hconst : overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x ≫ SSet.const x =
              pullback.fst (endpointVertex A.obj x) (leftRoofEvalRight A (saturatedEdgeMarking ell)) ≫
                endpointVertex A.obj x := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
          rw [hconst, pullback.condition])) (fun s ↦ ?_))
    have hsL : s.fst = s.snd ≫ leftRoofEvalLeft A (saturatedEdgeMarking ell) := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hsR : s.fst ≫ SSet.const x = s.snd ≫ leftRoofEvalRight A (saturatedEdgeMarking ell) := by
      have h := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj A.obj) s.condition
      simpa [inclX, evLR, Category.assoc] using h
    have hconst : SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex A.obj x =
        s.fst ≫ SSet.const x := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
      rfl
    refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) s.snd
        (hconst.trans hsR), ?_, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left, overSliceRightRoofLeftEval]
      erw [pullback.lift_snd_assoc]
      exact hsL.symm
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_right, pSnd]
      erw [pullback.lift_snd]
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_right] at hm₂ ⊢
      exact pullback.hom_ext
        (f := endpointVertex A.obj x) (g := leftRoofEvalRight A (saturatedEdgeMarking ell))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by erw [pullback.lift_snd]; exact hm₂)
  exact qcatIsofibration_of_isPullback hpb (leftRoof_leftRightEval_qcatIsofibration_saturated ell)

/-- Exact characterization of `underSliceLeftRoofMarking` at `saturatedEdgeMarking ell`:
an edge `e` in `underSliceLeftRoof A (saturatedEdgeMarking ell) x` is marked iff its right
endpoint evaluation in `A` is in `saturatedEdgeMarking ell`. -/
private lemma rightRoof_vertex_image_equiv_lrrpe {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (u : (rightRoofQCat A (saturatedEdgeMarking ell)).obj _⦋0⦌)
    {v : ((ihom (Δ[1] : SSet.{u})).obj L.obj) _⦋0⦌}
    (hv : v = ((ihom PullbackCornerShape.{u}).map ell.hom ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) u.1) :
    EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomVertexMap (Δ[1] : SSet.{u}) L.obj v).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  subst hv
  have hu : isRightRoofVertex A (saturatedEdgeMarking ell) u.1 :=
    (mem_fullSubcomplexOnVertices_zero_iff _ _ _).mp u.2
  have heval : ((SSet.Edge.mk'
      ((internalHomVertexMap PullbackCornerShape.{u} A.obj u.1).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))).map ell.hom).edge =
    (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
      (((ihom PullbackCornerShape.{u}).map ell.hom ≫
        internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) u.1)).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change ((pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} A.obj u.1) ≫ ell.hom).app (op ⦋1⦌) _ = _
    rw [Category.assoc, ← internalHomVertexMap_postcomp_lrrpe,
      ← internalHomVertexMap_internalHomPrecomp_lrrpe]
    rfl
  exact edgeIsEquivalence_of_edge_eq_lrrpe hu heval

theorem underSliceLeftRoofMarking_iff_rightEval_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (x : A.obj _⦋0⦌) (e : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋1⦌) :
    (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x).marked e ↔
      (saturatedEdgeMarking ell).marked
        ((underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) e) := by
  have : SSet.Quasicategory L.obj := L.property
  let W := saturatedEdgeMarking ell
  let pSnd := pullback.snd (endpointVertex A.obj x) (rightRoofEvalLeft A W)
  let g : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋1⦌ :=
    (pSnd ≫ (rightRoofQCatIncl A W).hom).app (op ⦋1⦌) e
  constructor
  · intro he
    have hright := he (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))
    have heq : (internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))).app (op ⦋1⦌) g =
        (underSliceLeftRoofRightEval A W x).app (op ⦋1⦌) e := by
      have h1 : internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
          internalHomEdgeEval₀ A.obj =
          internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right)) := by
        rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval_lrrpe]; congr 1
      rw [← h1]; rfl
    rw [← heq]
    exact hright
  · intro hR k
    have hk : k = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left) ∨
        k = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right) ∨
        k = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.one) := by
      rcases hv : k.obj 0 with ⟨v⟩
      rcases v with _ | ⟨_ | _⟩
      · exact Or.inr (Or.inr (CategoryTheory.ComposableArrows.ext
          (fun i ↦ by fin_cases i; exact hv) (fun i hi ↦ by simp at hi)))
      · exact Or.inl (CategoryTheory.ComposableArrows.ext
          (fun i ↦ by fin_cases i; exact hv) (fun i hi ↦ by simp at hi))
      · exact Or.inr (Or.inl (CategoryTheory.ComposableArrows.ext
          (fun i ↦ by fin_cases i; exact hv) (fun i hi ↦ by simp at hi)))
    rcases hk with rfl | rfl | rfl
    · have hleft : (internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left))).app (op ⦋1⦌) g =
          (SSet.Edge.id x).edge := by
        have h1 : internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫
            internalHomEdgeEval₀ A.obj =
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left)) := by
          rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval_lrrpe]; congr 1
        change ((pSnd ≫ (rightRoofQCatIncl A W).hom) ≫
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj _).app (op ⦋1⦌) e = _
        rw [← h1, ← Category.assoc]
        change (pSnd ≫ rightRoofEvalLeft A W).app (op ⦋1⦌) e = _
        have hpb := congrFun (congrArg (fun φ ↦ φ.app (op ⦋1⦌)) (pullback.condition (f := endpointVertex A.obj x) (g := rightRoofEvalLeft A W))) e
        rw [← hpb]
        have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
        change A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
          A.obj.map (SimplexCategory.σ (0 : Fin 1)).op x
        rw [hconst]
      change W.marked ((internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
        (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.left))).app (op ⦋1⦌) g)
      rw [hleft]
      exact W.id_marked x
    · have hright : (internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))).app (op ⦋1⦌) g =
          (underSliceLeftRoofRightEval A W x).app (op ⦋1⦌) e := by
        have h1 : internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
            internalHomEdgeEval₀ A.obj =
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right)) := by
          rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval_lrrpe]; congr 1
        change ((pSnd ≫ (rightRoofQCatIncl A W).hom) ≫
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj _).app (op ⦋1⦌) e = _
        rw [← h1, ← Category.assoc]
        rfl
      change W.marked ((internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
        (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.right))).app (op ⦋1⦌) g)
      rw [hright]
      exact hR
    · let F : ((ihom PullbackCornerShape.{u}).obj A.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj L.obj) :=
        (ihom PullbackCornerShape.{u}).map ell.hom ≫
          internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj
      let α : SSet.Edge (X := (ihom (Δ[1] : SSet.{u})).obj L.obj)
          (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (1 : Fin 2) (F.app (op ⦋1⦌) g))
          (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (0 : Fin 2) (F.app (op ⦋1⦌) g)) :=
        SSet.Edge.mk' (F.app (op ⦋1⦌) g)
      have hEnd : ∀ i : Fin 2,
          EdgeIsEquivalence (SSet.Edge.mk'
            ((internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
              (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ i (F.app (op ⦋1⦌) g))).app (op ⦋1⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := fun i ↦
        rightRoof_vertex_image_equiv_lrrpe ell
          ((rightRoofQCat A W).obj.δ i (pSnd.app (op ⦋1⦌) e))
          (by
            have hnat := NatTrans.naturality_apply ((rightRoofQCatIncl A W).hom ≫ F)
              (SimplexCategory.δ i).op (pSnd.app (op ⦋1⦌) e)
            exact hnat.symm)
      have hiff := arrow_ev0_equiv_iff_ev1_equiv_of_endpoints_equiv α (hEnd 1) (hEnd 0)
      have hev0 : (internalHomEdgeEval₀ L.obj).app (op ⦋1⦌) α.edge =
          ((SSet.Edge.mk' ((underSliceLeftRoofRightEval A W x).app (op ⦋1⦌) e)).map ell.hom).edge := by
        change (pSnd ≫ (rightRoofQCatIncl A W).hom ≫
            ((ihom PullbackCornerShape.{u}).map ell.hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj ≫
              internalHomEdgeEval₀ L.obj)).app (op ⦋1⦌) e = _
        rw [← Category.assoc ((ihom PullbackCornerShape.{u}).map ell.hom),
          ihom_map_comp_precomp_lrrpe, Category.assoc]
        erw [ihom_map_comp_eval_lrrpe]
        rfl
      have hev1 : (internalHomEdgeEval₁ L.obj).app (op ⦋1⦌) α.edge =
          ((SSet.Edge.mk' ((internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.one))).app (op ⦋1⦌) g)).map
              ell.hom).edge := by
        change (pSnd ≫ (rightRoofQCatIncl A W).hom ≫
            ((ihom PullbackCornerShape.{u}).map ell.hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj ≫
              internalHomEdgeEval₁ L.obj)).app (op ⦋1⦌) e = _
        have h1 : internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
            internalHomEdgeEval₁ A.obj =
            internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingCospan.one)) := by
          rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe]; congr 1
        rw [← Category.assoc ((ihom PullbackCornerShape.{u}).map ell.hom),
          ihom_map_comp_precomp_lrrpe, Category.assoc]
        erw [ihom_map_comp_eval_lrrpe]
        rw [← Category.assoc (internalHomPrecomp _ _)]
        erw [h1]
        rfl
      exact edgeIsEquivalence_of_edge_eq_lrrpe
        (hiff.mp (edgeIsEquivalence_of_edge_eq_lrrpe hR hev0.symm)) hev1

/-- Exact dual characterization of `overSliceRightRoofMarking` at `saturatedEdgeMarking ell`:
an edge `e` in `overSliceRightRoof A (saturatedEdgeMarking ell) x` is marked iff its left
endpoint evaluation in `A` is in `saturatedEdgeMarking ell`. -/
private lemma leftRoof_vertex_image_equiv_lrrpe {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (u : (leftRoofQCat A (saturatedEdgeMarking ell)).obj _⦋0⦌)
    {v : ((ihom (Δ[1] : SSet.{u})).obj L.obj) _⦋0⦌}
    (hv : v = ((ihom PushoutCornerShape.{u}).map ell.hom ≫
      internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) u.1) :
    EdgeIsEquivalence (SSet.Edge.mk'
      ((internalHomVertexMap (Δ[1] : SSet.{u}) L.obj v).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  subst hv
  have hu : isLeftRoofVertex A (saturatedEdgeMarking ell) u.1 :=
    (mem_fullSubcomplexOnVertices_zero_iff _ _ _).mp u.2
  have heval : ((SSet.Edge.mk'
      ((internalHomVertexMap PushoutCornerShape.{u} A.obj u.1).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))).map ell.hom).edge =
    (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
      (((ihom PushoutCornerShape.{u}).map ell.hom ≫
        internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) u.1)).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change ((pushoutCornerLeftInclusion.{u} ≫
        internalHomVertexMap PushoutCornerShape.{u} A.obj u.1) ≫ ell.hom).app (op ⦋1⦌) _ = _
    rw [Category.assoc, ← internalHomVertexMap_postcomp_lrrpe,
      ← internalHomVertexMap_internalHomPrecomp_lrrpe]
    rfl
  exact edgeIsEquivalence_of_edge_eq_lrrpe hu heval

theorem overSliceRightRoofMarking_iff_leftEval_saturated {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (x : A.obj _⦋0⦌) (e : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋1⦌) :
    (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x).marked e ↔
      (saturatedEdgeMarking ell).marked
        ((overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) e) := by
  have : SSet.Quasicategory L.obj := L.property
  let W := saturatedEdgeMarking ell
  let pSnd := pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W)
  let g : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋1⦌ :=
    (pSnd ≫ (leftRoofQCatIncl A W).hom).app (op ⦋1⦌) e
  constructor
  · intro he
    have hleft := he (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))
    have heq : (internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))).app (op ⦋1⦌) g =
        (overSliceRightRoofLeftEval A W x).app (op ⦋1⦌) e := by
      have h1 : internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
          internalHomEdgeEval₁ A.obj =
          internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left)) := by
        rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe]; congr 1
      rw [← h1]; rfl
    rw [← heq]
    exact hleft
  · intro hL k
    have hk : k = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left) ∨
        k = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right) ∨
        k = CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.zero) := by
      rcases hv : k.obj 0 with ⟨v⟩
      rcases v with _ | ⟨_ | _⟩
      · exact Or.inr (Or.inr (CategoryTheory.ComposableArrows.ext
          (fun i ↦ by fin_cases i; exact hv) (fun i hi ↦ by simp at hi)))
      · exact Or.inl (CategoryTheory.ComposableArrows.ext
          (fun i ↦ by fin_cases i; exact hv) (fun i hi ↦ by simp at hi))
      · exact Or.inr (Or.inl (CategoryTheory.ComposableArrows.ext
          (fun i ↦ by fin_cases i; exact hv) (fun i hi ↦ by simp at hi)))
    rcases hk with rfl | rfl | rfl
    · have hleft : (internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))).app (op ⦋1⦌) g =
          (overSliceRightRoofLeftEval A W x).app (op ⦋1⦌) e := by
        have h1 : internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
            internalHomEdgeEval₁ A.obj =
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left)) := by
          rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe]; congr 1
        change ((pSnd ≫ (leftRoofQCatIncl A W).hom) ≫
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj _).app (op ⦋1⦌) e = _
        rw [← h1, ← Category.assoc]
        rfl
      change W.marked ((internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
        (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))).app (op ⦋1⦌) g)
      rw [hleft]
      exact hL
    · have hright : (internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right))).app (op ⦋1⦌) g =
          (SSet.Edge.id x).edge := by
        have h1 : internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫
            internalHomEdgeEval₁ A.obj =
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right)) := by
          rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe]; congr 1
        change ((pSnd ≫ (leftRoofQCatIncl A W).hom) ≫
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj _).app (op ⦋1⦌) e = _
        rw [← h1, ← Category.assoc]
        change (pSnd ≫ leftRoofEvalRight A W).app (op ⦋1⦌) e = _
        have hpb := congrFun (congrArg (fun φ ↦ φ.app (op ⦋1⦌)) (pullback.condition (f := endpointVertex A.obj x) (g := leftRoofEvalRight A W))) e
        rw [← hpb]
        have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
        change A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x =
          A.obj.map (SimplexCategory.σ (0 : Fin 1)).op x
        rw [hconst]
      change W.marked ((internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
        (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.right))).app (op ⦋1⦌) g)
      rw [hright]
      exact W.id_marked x
    · let F : ((ihom PushoutCornerShape.{u}).obj A.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj L.obj) :=
        (ihom PushoutCornerShape.{u}).map ell.hom ≫
          internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj
      let α : SSet.Edge (X := (ihom (Δ[1] : SSet.{u})).obj L.obj)
          (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (1 : Fin 2) (F.app (op ⦋1⦌) g))
          (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (0 : Fin 2) (F.app (op ⦋1⦌) g)) :=
        SSet.Edge.mk' (F.app (op ⦋1⦌) g)
      have hEnd : ∀ i : Fin 2,
          EdgeIsEquivalence (SSet.Edge.mk'
            ((internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
              (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ i (F.app (op ⦋1⦌) g))).app (op ⦋1⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := fun i ↦
        leftRoof_vertex_image_equiv_lrrpe ell
          ((leftRoofQCat A W).obj.δ i (pSnd.app (op ⦋1⦌) e))
          (by
            have hnat := NatTrans.naturality_apply ((leftRoofQCatIncl A W).hom ≫ F)
              (SimplexCategory.δ i).op (pSnd.app (op ⦋1⦌) e)
            exact hnat.symm)
      have hiff := arrow_ev0_equiv_iff_ev1_equiv_of_endpoints_equiv α (hEnd 1) (hEnd 0)
      have hev1 : (internalHomEdgeEval₁ L.obj).app (op ⦋1⦌) α.edge =
          ((SSet.Edge.mk' ((overSliceRightRoofLeftEval A W x).app (op ⦋1⦌) e)).map ell.hom).edge := by
        change (pSnd ≫ (leftRoofQCatIncl A W).hom ≫
            ((ihom PushoutCornerShape.{u}).map ell.hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj ≫
              internalHomEdgeEval₁ L.obj)).app (op ⦋1⦌) e = _
        rw [← Category.assoc ((ihom PushoutCornerShape.{u}).map ell.hom),
          ihom_map_comp_precomp_lrrpe, Category.assoc]
        erw [ihom_map_comp_eval_lrrpe]
        rfl
      have hev0 : (internalHomEdgeEval₀ L.obj).app (op ⦋1⦌) α.edge =
          ((SSet.Edge.mk' ((internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
            (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.zero))).app (op ⦋1⦌) g)).map
              ell.hom).edge := by
        change (pSnd ≫ (leftRoofQCatIncl A W).hom ≫
            ((ihom PushoutCornerShape.{u}).map ell.hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj ≫
              internalHomEdgeEval₀ L.obj)).app (op ⦋1⦌) e = _
        have h1 : internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
            internalHomEdgeEval₀ A.obj =
            internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
              (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.zero)) := by
          rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval_lrrpe]; congr 1
        rw [← Category.assoc ((ihom PushoutCornerShape.{u}).map ell.hom),
          ihom_map_comp_precomp_lrrpe, Category.assoc]
        erw [ihom_map_comp_eval_lrrpe]
        rw [← Category.assoc (internalHomPrecomp _ _)]
        erw [h1]
        rfl
      exact edgeIsEquivalence_of_edge_eq_lrrpe
        (hiff.mpr (edgeIsEquivalence_of_edge_eq_lrrpe hL hev1.symm)) hev0

end SaturatedMarkingAndRepleteRoofIsofibrations

/-! ## Section 2: Over-Slice Right-Roof Comparison & Dual Gap-1 Equivalence -/

section OverSliceRightRoofComparison

/-- Induced map on left-roof quasicategories `leftRoofQCat A W ⟶ leftRoofQCat L Equiv`
when `ell : A ⟶ L` sends `W`-marked edges to equivalences in `L`. -/
noncomputable def leftRoofMapOfInverts {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom)) :
    (leftRoofQCat A W).obj ⟶ (leftRoofQCat L (equivEdgeMarking L.obj)).obj :=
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
      rw [hnat, internalHomVertexMap_postcomp_lrrpe]
      exact edgeIsEquivalence_of_edge_eq_lrrpe (hInv _ hj) rfl)

/-- Induced map on right-roof over-slices
`overSliceRightRoof A W x ⟶ overSliceRightRoof L Equiv (ell x)`
when `ell` sends `W`-marked edges to equivalences in `L`. -/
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
      have hcommR : leftRoofMapOfInverts ell W hInv ≫
          leftRoofEvalRight L (equivEdgeMarking L.obj) =
          leftRoofEvalRight A W ≫ ell.hom := by
        unfold leftRoofEvalRight leftRoofToArrow
        change (leftRoofMapOfInverts ell W hInv ≫ (leftRoofQCatIncl L _).hom) ≫
            internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj =
          (leftRoofQCatIncl A W).hom ≫
            internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj ≫
            ell.hom
        have hlif : leftRoofMapOfInverts ell W hInv ≫ (leftRoofQCatIncl L _).hom =
            (leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom := by
          simp [leftRoofMapOfInverts, leftRoofQCatIncl, fullSubQCatIncl]
        rw [hlif]
        change ((leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom) ≫
            internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj = _
        rw [Category.assoc]
        exact congrArg ((leftRoofQCatIncl A W).hom ≫ ·) (by
          unfold internalHomEdgeEval₁
          rw [← Category.assoc, ihom_map_comp_precomp_lrrpe, Category.assoc,
            ihom_map_comp_eval_lrrpe])
      change pullback.fst _ _ ≫ _ =
        pullback.snd _ _ ≫ leftRoofMapOfInverts ell W hInv ≫
          leftRoofEvalRight L (equivEdgeMarking L.obj)
      rw [hcommR, ← Category.assoc, ← pullback.condition, Category.assoc]
      congr 1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
      exact (NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x).symm)

/-- The canonical over-slice comparison map
`overSliceRightRoof A W x ⟶ A ×_L overSliceRightRoof L Equiv (ell x)` over `A`. -/
noncomputable def overSliceRightRoofToLeftPullback {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W x ⟶ overSliceRightRoofPullback ell x :=
  pullback.lift
    (overSliceRightRoofLeftEval A W x)
    (overSliceRightRoofMap ell W hInv x)
    (by
      unfold overSliceRightRoofMap overSliceRightRoofLeftEval
      rw [Category.assoc]
      erw [pullback.lift_snd_assoc]
      have hcommL : leftRoofMapOfInverts ell W hInv ≫
          leftRoofEvalLeft L (equivEdgeMarking L.obj) =
          leftRoofEvalLeft A W ≫ ell.hom := by
        unfold leftRoofEvalLeft
        have hlif : leftRoofMapOfInverts ell W hInv ≫ (leftRoofQCatIncl L _).hom =
            (leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom := by
          simp [leftRoofMapOfInverts, leftRoofQCatIncl, fullSubQCatIncl]
        change (leftRoofMapOfInverts ell W hInv ≫ (leftRoofQCatIncl L _).hom) ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj ≫ internalHomEdgeEval₁ L.obj =
          (leftRoofQCatIncl A W).hom ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj ≫
            ell.hom
        rw [hlif, Category.assoc]
        exact congrArg ((leftRoofQCatIncl A W).hom ≫ ·) (by
          rw [← Category.assoc, ihom_map_comp_precomp_lrrpe, Category.assoc]
          exact congrArg (internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫ ·)
            (ihom_map_comp_eval_lrrpe ell.hom stdSimplex1Vertex1))
      rw [Category.assoc, hcommL, ← Category.assoc])

/-- Edge marking on `overSliceRightRoofPullback ell x` pulled back from `W` along the projection
to `A`. -/
abbrev overSliceRightRoofPullbackMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    EdgeMarking (overSliceRightRoofPullback ell x) :=
  pullbackEdgeMarkingAlong
    (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) W

/-- Edge marking on `A ×_L L_{/ell x}` pulled back from `W` along the projection to `A`. -/
abbrev edgeTargetFiberPullbackMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    EdgeMarking (pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
  pullbackEdgeMarkingAlong
    (pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) W

/-- The canonical map `A_{/x} ⟶ A ×_L L_{/ell x}` over `A`. -/
noncomputable def edgeTargetFiberToSourcePullback {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    edgeTargetFiber A x ⟶ pullback ell (edgeTargetFiberSource L (ell.app (op ⦋0⦌) x)) :=
  pullback.lift
    (edgeTargetFiberSource A x)
    (edgeTargetFiberMap ell x)
    (by
      have hmap : edgeTargetFiberMap ell x ≫ edgeTargetFiberToHom L (ell.app (op ⦋0⦌) x) =
          edgeTargetFiberToHom A x ≫ (ihom (Δ[1] : SSet.{u})).map ell := by
        simp [edgeTargetFiberMap, edgeTargetFiberToHom]
      unfold edgeTargetFiberSource
      rw [← Category.assoc, hmap, Category.assoc]
      exact congrArg (edgeTargetFiberToHom A x ≫ ·)
        (ihom_map_comp_eval_lrrpe ell stdSimplex1Vertex0).symm)

lemma edgeTargetFiberToSourcePullback_preservesMarking {A L : SSet.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A) (x : A _⦋0⦌)
    (e : (edgeTargetFiber A x) _⦋1⦌) (he : (edgeTargetFiberMarking A W x).marked e) :
    (pullbackEdgeMarkingAlong
      (pullback.fst ell (edgeTargetFiberSource L (ell.app (op ⦋0⦌) x))) W).marked
      ((edgeTargetFiberToSourcePullback ell x).app (op ⦋1⦌) e) := by
  change W.marked ((edgeTargetFiberToSourcePullback ell x ≫ pullback.fst _ _).app (op ⦋1⦌) e)
  rw [edgeTargetFiberToSourcePullback, pullback.lift_fst]
  exact he

lemma overSliceRightRoofToLeftPullback_preservesMarking {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) (e : (overSliceRightRoof A W x) _⦋1⦌)
    (he : (overSliceRightRoofMarking A W x).marked e) :
    (overSliceRightRoofPullbackMarking ell W x).marked
      ((overSliceRightRoofToLeftPullback ell W hInv x).app (op ⦋1⦌) e) := by
  change W.marked
    ((overSliceRightRoofToLeftPullback ell W hInv x ≫ pullback.fst ell.hom _).app (op ⦋1⦌) e)
  rw [overSliceRightRoofToLeftPullback, pullback.lift_fst]
  have hleft := he (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))
  have heq : (internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
        (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left))).app (op ⦋1⦌)
      ((pullback.snd (endpointVertex A.obj x) (leftRoofEvalRight A W) ≫
        (leftRoofQCatIncl A W).hom).app (op ⦋1⦌) e) =
      (overSliceRightRoofLeftEval A W x).app (op ⦋1⦌) e := by
    have h1 : internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫
        internalHomEdgeEval₁ A.obj =
        internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
          (CategoryTheory.ComposableArrows.mk₀ (ULift.up WalkingSpan.left)) := by
      rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval_lrrpe]; congr 1
    rw [← h1]; rfl
  rw [← heq]
  exact hleft

/-- Commutativity of the over-slice Gap-1 square relating `edgeTargetFiberToSourcePullback` and
`overSliceRightRoofToLeftPullback`. -/
lemma overSlice_gap1_square_comm {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌) :
    edgeTargetFiberToSourcePullback ell.hom x ≫ overSliceSourcePullbackToRightRoofPullback ell x =
      edgeTargetFiberToOverSliceRightRoof A W x ≫ overSliceRightRoofToLeftPullback ell W hInv x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, overSliceSourcePullbackToRightRoofPullback,
      overSliceRightRoofToLeftPullback, pullback.lift_fst]
    rw [edgeTargetFiberToSourcePullback, pullback.lift_fst,
      edgeTargetFiberToOverSliceRightRoof_comp_leftEval]
  · simp only [Category.assoc, overSliceSourcePullbackToRightRoofPullback,
      overSliceRightRoofToLeftPullback, pullback.lift_snd]
    rw [edgeTargetFiberToSourcePullback, pullback.lift_snd_assoc]
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, edgeTargetFiberToOverSliceRightRoof, overSliceRightRoofMap,
        edgeTargetFiberMap, pullback.lift_snd]
      have : Mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom :=
        show Mono (SSet.Subcomplex.ι _) from inferInstance
      apply (cancel_mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom).1
      simp only [Category.assoc]
      have hlif : leftRoofMapOfInverts ell W hInv ≫
          (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
          (leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom := by
        simp [leftRoofMapOfInverts, leftRoofQCatIncl, fullSubQCatIncl]
      rw [hlif]
      have hAL : (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom ≫
          (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
          internalHomPrecomp pushoutCornerRightRetract.{u} L.obj := by
        exact congrArg (fun φ ↦ φ.hom) (arrowToLeftRoof_comp_incl L (equivEdgeMarking L.obj))
      have hAA : (arrowToLeftRoof A W).hom ≫ (leftRoofQCatIncl A W).hom =
          internalHomPrecomp pushoutCornerRightRetract.{u} A.obj := by
        exact congrArg (fun φ ↦ φ.hom) (arrowToLeftRoof_comp_incl A W)
      dsimp only [edgeTargetFiberMap, edgeTargetFiberToHom]
      erw [pullback.lift_snd_assoc, pullback.lift_snd_assoc]
      change (pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) ≫
          (ihom (Δ[1] : SSet.{u})).map ell.hom) ≫
          (arrowToLeftRoof L (equivEdgeMarking L.obj)).hom ≫
          (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
        (pullback.snd (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) ≫
          (arrowToLeftRoof A W).hom) ≫
          (leftRoofQCatIncl A W).hom ≫ (ihom PushoutCornerShape.{u}).map ell.hom
      rw [hAL, Category.assoc, ihom_map_comp_precomp_lrrpe,
        Category.assoc, ← Category.assoc (arrowToLeftRoof A W).hom, hAA]

private lemma ihomDelta1OpHom_comp_eval0_lrrpe (Q : SSet.{u}) :
    ihomDelta1OpHom Q ≫ internalHomEdgeEval₀ Q.op =
      SSet.opFunctor.map (internalHomEdgeEval₁ Q) := by
  ext U x
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
        (ihomDelta1OpHom Q).app U x) = _
  have h1 := congrFun (congrArg (fun φ ↦ φ.app U)
    (MonoidalClosed.uncurry_curry
      (((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ▷
          ((ihom (Δ[1] : SSet.{u})).obj Q).op) ≫
        (tensorOpIso (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj Q)).inv ≫
        SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app Q))))
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x)
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
        (ihomDelta1OpHom Q).app U x) = _ at h1
  rw [h1]
  change SSet.opObjEquiv.symm
      (((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)),
         SSet.opObjEquiv x)) =
    SSet.opObjEquiv.symm
      (((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
         SSet.opObjEquiv x))
  congr 2

private lemma ihomDelta1OpHom_comp_eval1_lrrpe (Q : SSet.{u}) :
    ihomDelta1OpHom Q ≫ internalHomEdgeEval₁ Q.op =
      SSet.opFunctor.map (internalHomEdgeEval₀ Q) := by
  ext U x
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        (ihomDelta1OpHom Q).app U x) = _
  have h1 := congrFun (congrArg (fun φ ↦ φ.app U)
    (MonoidalClosed.uncurry_curry
      (((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ▷
          ((ihom (Δ[1] : SSet.{u})).obj Q).op) ≫
        (tensorOpIso (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj Q)).inv ≫
        SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app Q))))
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, x)
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        (ihomDelta1OpHom Q).app U x) = _ at h1
  rw [h1]
  change SSet.opObjEquiv.symm
      (((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)),
         SSet.opObjEquiv x)) =
    SSet.opObjEquiv.symm
      (((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
         SSet.opObjEquiv x))
  congr 2

/-- `edgeTargetFiberSource Q x : edgeTargetFiber Q x ⟶ Q` is a `RightFibration` whenever `Q`
is a quasicategory (dual of `edgeSourceFiberTarget` being a `LeftFibration`). -/
theorem edgeTargetFiberSource_rightFibration (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    RightFibration (edgeTargetFiberSource Q x) := by
  rw [rightFibration_iff_leftFibration_op]
  have : SSet.Quasicategory Q.op := (opQCat ⟨Q, inferInstance⟩).property
  have hEval1 : (ihomDelta1OpIso Q).hom ≫ internalHomEdgeEval₀ Q.op =
      SSet.opFunctor.map (internalHomEdgeEval₁ Q) := ihomDelta1OpHom_comp_eval0_lrrpe Q
  have hEval0 : (ihomDelta1OpIso Q).hom ≫ internalHomEdgeEval₁ Q.op =
      SSet.opFunctor.map (internalHomEdgeEval₀ Q) := ihomDelta1OpHom_comp_eval1_lrrpe Q
  have hpbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)))
      (SSet.opFunctor.map (edgeTargetFiberToHom Q x))
      (SSet.opFunctor.map (endpointVertex Q x))
      (SSet.opFunctor.map (internalHomEdgeEval₁ Q)) :=
    (IsPullback.of_hasPullback (endpointVertex Q x) (internalHomEdgeEval₁ Q)).map SSet.opFunctor
  let isoΔ0 : (Δ[0] : SSet.{u}).op ≅ (Δ[0] : SSet.{u}) := SSet.stdSimplex.opIso ⦋0⦌
  have hPt : isoΔ0.hom ≫ endpointVertex Q.op (SSet.opObjEquiv.symm x) =
      SSet.opFunctor.map (endpointVertex Q x) := by
    ext U s; rfl
  have hpbIso : IsPullback
      (SSet.opFunctor.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)) ≫ isoΔ0.hom)
      (SSet.opFunctor.map (edgeTargetFiberToHom Q x) ≫ (ihomDelta1OpIso Q).hom)
      (endpointVertex Q.op (SSet.opObjEquiv.symm x))
      (internalHomEdgeEval₀ Q.op) :=
    IsPullback.of_iso hpbOp (Iso.refl _) isoΔ0 (ihomDelta1OpIso Q) (Iso.refl _)
      (by simp) (by simp) (by simp [hPt]) (by simp [hEval1])
  let eObj : SSet.opFunctor.obj (edgeTargetFiber Q x) ≅
      edgeSourceFiber Q.op (SSet.opObjEquiv.symm x) :=
    hpbIso.isoPullback
  have hComm : eObj.hom ≫ edgeSourceFiberTarget Q.op (SSet.opObjEquiv.symm x) =
      SSet.opFunctor.map (edgeTargetFiberSource Q x) := by
    dsimp only [eObj, edgeSourceFiberTarget, edgeSourceFiberToHom]
    rw [IsPullback.isoPullback_hom_snd_assoc, Category.assoc, hEval0, ← SSet.opFunctor.map_comp]
    rfl
  have : LeftFibration (edgeSourceFiberTarget Q.op (SSet.opObjEquiv.symm x)) := inferInstance
  let eArr : Arrow.mk (SSet.opFunctor.map (edgeTargetFiberSource Q x)) ≅
      Arrow.mk (edgeSourceFiberTarget Q.op (SSet.opObjEquiv.symm x)) :=
    Arrow.isoMk eObj (Iso.refl Q.op) (by simp [hComm])
  exact ⟨(leftFibrations.{u}.arrow_mk_iso_iff eArr).mpr LeftFibration.mem⟩

/-- `overSliceSourcePullbackToRightRoofPullback ell x` is an `IsWLocalizationEquivalence`
between `edgeTargetFiberPullbackMarking` and `overSliceRightRoofPullbackMarking` whenever
`pullback.snd : A ×_L L_{/ell x} ⟶ L_{/ell x}` satisfies
`MappingQuasicategoryLocalizationProperty`. -/
theorem overSliceSourcePullbackToRightRoofPullback_isWLocalizationEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (hSndLoc :
      letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_pullback_right_qcatIsofibration_lrrpe
          (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
          (qcatIsofibration_qcatArrowCod L)
      letI : SSet.Quasicategory (pullback ell.hom
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
        quasicategory_of_pullback_right_qcatIsofibration_lrrpe
          ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
          (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
      MappingQuasicategoryLocalizationProperty
        (edgeTargetFiberPullbackMarking ell W x)
        (ObjectProperty.homMk
          (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :
          (⟨pullback ell.hom
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (edgeTargetFiberPullbackMarking ell W x)
      (overSliceRightRoofPullbackMarking ell W x)
      (overSliceSourcePullbackToRightRoofPullback ell x)
    (fun e he ↦ by
      change W.marked
        ((overSliceSourcePullbackToRightRoofPullback ell x ≫ pullback.fst ell.hom _).app (op ⦋1⦌) e)
      rw [overSliceSourcePullbackToRightRoofPullback, pullback.lift_fst]
      exact he) := by
  have : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration_lrrpe
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
      (qcatIsofibration_qcatArrowCod L)
  have : SSet.Quasicategory (pullback ell.hom
      (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_pullback_right_qcatIsofibration_lrrpe
      ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
      (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have : SSet.Quasicategory (overSliceRightRoof L (equivEdgeMarking L.obj)
      (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_pullback_right_qcatIsofibration_lrrpe
      (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x))
      (leftRoofEvalRight L (equivEdgeMarking L.obj))
      (leftRoofEvalRight_qcatIsofibration L)
  have : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
    quasicategory_of_pullback_right_qcatIsofibration_lrrpe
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
  have : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
  refine isWLocalizationEquivalence_of_isBicategoricalEquivalence_over_submarking
    (X := ⟨pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
      inferInstance⟩)
    (Y := ⟨overSliceRightRoofPullback ell x, inferInstance⟩)
    (ObjectProperty.homMk (overSliceSourcePullbackToRightRoofPullback ell x))
    (overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence ell x)
    pX pY
    (pullback.lift_fst _ _ _)
    W W_sat
    (fun e he ↦ hInv e he)
    (fun e he ↦ edgeIsEquivalence_of_edge_eq_lrrpe (he.map ell.hom) rfl)
    (fun σ ↦ saturatedEdgeMarking_twoOfThree ell σ)
    (fun Q v hv e heSat ↦ by
      have hSndEq : EdgeIsEquivalence ((SSet.Edge.mk' e).map sndX.hom) := by
        refine RightFibration.edgeIsEquivalence_of_map
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
          ((SSet.Edge.mk' e).map sndX.hom) ?_
        have hcomp : (((SSet.Edge.mk' e).map sndX.hom).map
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))).edge =
            ((pX ≫ ell.hom).app (op ⦋1⦌) e) := by
          have hcond : sndX.hom ≫ edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x) =
              pX ≫ ell.hom := pullback.condition.symm
          change (sndX.hom ≫ edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)).app
            (op ⦋1⦌) e = _
          rw [hcond]
        exact edgeIsEquivalence_of_edge_eq_lrrpe heSat hcomp.symm
      exact mappingLocalization_inverts_reflected_equivalences hSndLoc Q v hv e hSndEq)

/-- **Exact dual equivalence reducing Gap 1 of over-slice localization to the right-roof comparison**:
`edgeTargetFiberToSourcePullback ell.hom x` is an `IsWLocalizationEquivalence` if and only if
`overSliceRightRoofToLeftPullback ell W hInv x` is an `IsWLocalizationEquivalence`. -/
theorem overSlice_gap1_iff_rightRoofToLeftPullback
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W : EdgeMarking A.obj)
    (hInv : ∀ e : A.obj _⦋1⦌, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (hSndLoc :
      letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_pullback_right_qcatIsofibration_lrrpe
          (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) x)) (internalHomEdgeEval₁ L.obj)
          (qcatIsofibration_qcatArrowCod L)
      letI : SSet.Quasicategory (pullback ell.hom
          (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
        quasicategory_of_pullback_right_qcatIsofibration_lrrpe
          ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
          (edgeTargetFiberSource_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
      MappingQuasicategoryLocalizationProperty
        (edgeTargetFiberPullbackMarking ell W x)
        (ObjectProperty.homMk
          (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :
          (⟨pullback ell.hom
            (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (edgeTargetFiberMarking A.obj W x)
      (edgeTargetFiberPullbackMarking ell W x)
      (edgeTargetFiberToSourcePullback ell.hom x)
      (edgeTargetFiberToSourcePullback_preservesMarking ell.hom W x) ↔
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking A W x)
      (overSliceRightRoofPullbackMarking ell W x)
      (overSliceRightRoofToLeftPullback ell W hInv x)
      (overSliceRightRoofToLeftPullback_preservesMarking ell W hInv x) := by
  have hL := (edgeTargetFiberToOverSliceRightRoof_isWLocalizationEquivalence A W x).1
  have hR := overSliceSourcePullbackToRightRoofPullback_isWLocalizationEquivalence
    ell W hInv x hSndLoc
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
    have hTop : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (edgeTargetFiberToSourcePullback ell.hom x ≫
            overSliceSourcePullbackToRightRoofPullback ell x)
          hCompMark Q) := by
      have := hComp Q
      simpa [← hSq] using this
    have hFac : relativeInternalHomPrecompQCatOfMarking
        (overSliceSourcePullbackToRightRoofPullback ell x)
        (fun e he ↦ by
          change W.marked
            ((overSliceSourcePullbackToRightRoofPullback ell x ≫ pullback.fst ell.hom _).app
              (op ⦋1⦌) e)
          rw [overSliceSourcePullbackToRightRoofPullback, pullback.lift_fst]
          exact he) Q ≫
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
    exact IsBicategoricalEquivalence.of_comp_left (hR Q) (hFac ▸ hTop)

end OverSliceRightRoofComparison

/-! ## Section 3: Unconditional Marking Reflection -/

section UnconditionalMarkingReflection

private lemma hoFunctor_map_edgeHomotopyClass_lrrpe
    {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (f : X ⟶ Y) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (SSet.hoFunctor.map f).toFunctor.map (edgeHomotopyClass e) =
      edgeHomotopyClass (e.map f) := rfl

private lemma edgeHomotopyClass_comp_of_simplex_lrrpe
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌) {x y z : Q _⦋0⦌}
    (u : SSet.Edge x y) (v : SSet.Edge y z) (w : SSet.Edge x z)
    (hd2 : Q.δ 2 σ = u.edge) (hd0 : Q.δ 0 σ = v.edge) (hd1 : Q.δ 1 σ = w.edge) :
    edgeHomotopyClass u ≫ edgeHomotopyClass v = edgeHomotopyClass w := by
  let cs : SSet.Edge.CompStruct u v w := ⟨σ, hd2, hd0, hd1⟩
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs.toTruncated

private lemma edge_of_homotopy_hom_lrrpe
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌}
    (f : (SSet.Truncated.HomotopyCategory.mk x : SSet.hoFunctor.obj Q) ⟶
      SSet.Truncated.HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y, edgeHomotopyClass e = f := by
  obtain ⟨eT, heT⟩ := homotopyCategory_homMk_surjective_of_quasicategory f
  refine ⟨SSet.Edge.ofTruncated eT, ?_⟩
  have hto : (SSet.Edge.ofTruncated eT).toTruncated = eT := by
    cases eT; rfl
  change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.ofTruncated eT).toTruncated = f
  rw [hto]
  exact heT

private lemma edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌} (e : SSet.Edge x y)
    (h : IsIso (edgeHomotopyClass e)) :
    EdgeIsEquivalence e := h

private lemma edgeHomotopyClass_eq_of_edge_eq_lrrpe
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge x' y')
    (hx : x = x') (hy : y = y') (he : e.edge = e'.edge) :
    edgeHomotopyClass e =
      eqToHom (congrArg SSet.Truncated.HomotopyCategory.mk hx) ≫
        edgeHomotopyClass e' ≫
        eqToHom (congrArg SSet.Truncated.HomotopyCategory.mk hy.symm) := by
  subst hx hy
  have hE : e = e' := SSet.Edge.ext he
  subst hE
  simp

private def compStructOfHomotopyCompEq_lrrpe {Q : SSet.{u}} [SSet.Quasicategory Q]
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

/-- **Left-fibration 2-horn uniqueness up to isomorphism**:
for a left fibration `q : P ⟶ B.obj` over a quasicategory `B`, if two homotopy-category
morphisms `f₁ : x ⟶ y₁` and `f₂ : x ⟶ y₂` in `ho(P)` have `ho(q)(f₁) ≫ ι.hom = ho(q)(f₂)`
for an isomorphism `ι : q(y₁) ≅ q(y₂)` in `ho(B)`, then there is an isomorphism
`γ : y₁ ≅ y₂` in `ho(P)` such that `f₁ ≫ γ.hom = f₂`. -/
theorem leftFibration_homotopy_unique_up_to_iso_right
    {P : SSet.{u}} {B : SSet.QCat.{u}} (q : P ⟶ B.obj) [LeftFibration q]
    {x y₁ y₂ : P _⦋0⦌}
    (f₁ : (SSet.Truncated.HomotopyCategory.mk x : SSet.hoFunctor.obj P) ⟶
      SSet.Truncated.HomotopyCategory.mk y₁)
    (f₂ : (SSet.Truncated.HomotopyCategory.mk x : SSet.hoFunctor.obj P) ⟶
      SSet.Truncated.HomotopyCategory.mk y₂)
    (ι : (SSet.hoFunctor.map q).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk y₁) ≅
      (SSet.hoFunctor.map q).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk y₂))
    (hcomm : (SSet.hoFunctor.map q).toFunctor.map f₁ ≫ ι.hom =
      (SSet.hoFunctor.map q).toFunctor.map f₂) :
    ∃ γ : (SSet.Truncated.HomotopyCategory.mk y₁ : SSet.hoFunctor.obj P) ≅
      SSet.Truncated.HomotopyCategory.mk y₂,
      f₁ ≫ γ.hom = f₂ := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory P := quasicategory_of_leftFibration q
  obtain ⟨eι, heι⟩ := edge_of_homotopy_hom_lrrpe ι.hom
  have heιEq : EdgeIsEquivalence eι := by
    apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
    rw [heι]
    exact inferInstance
  obtain ⟨s, hs_src, hs_map⟩ := LeftFibration.exists_edge_lift_source q y₁ eι
  let y₁' : P _⦋0⦌ := P.δ 0 s
  let eS : SSet.Edge y₁ y₁' := ⟨s, hs_src, rfl⟩
  have heSEq : EdgeIsEquivalence eS := by
    apply LeftFibration.edgeIsEquivalence_of_map q eS
    exact edgeIsEquivalence_of_edge_eq_lrrpe heιEq hs_map.symm
  have : IsIso (edgeHomotopyClass eS) := heSEq
  have hq_y₁' : q.app (op ⦋0⦌) y₁' = q.app (op ⦋0⦌) y₂ := by
    have hnat := NatTrans.naturality_apply q (SimplexCategory.δ (0 : Fin 2)).op s
    change q.app (op ⦋0⦌) (P.map (SimplexCategory.δ (0 : Fin 2)).op s) = _
    rw [hnat]
    change B.obj.δ 0 (q.app (op ⦋1⦌) s) = q.app (op ⦋0⦌) y₂
    rw [hs_map]
    exact eι.tgt_eq
  obtain ⟨u, hu⟩ := edge_of_homotopy_hom_lrrpe (f₁ ≫ edgeHomotopyClass eS)
  obtain ⟨v, hv⟩ := edge_of_homotopy_hom_lrrpe f₂
  let uq : SSet.Edge (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y₂) :=
    ⟨(u.map q).edge, (u.map q).src_eq, (u.map q).tgt_eq.trans hq_y₁'⟩
  have huq_eq : edgeHomotopyClass uq = edgeHomotopyClass (v.map q) := by
    have h1 : edgeHomotopyClass (eS.map q) =
        ι.hom ≫ eqToHom (congrArg SSet.Truncated.HomotopyCategory.mk hq_y₁'.symm) := by
      have hE := edgeHomotopyClass_eq_of_edge_eq_lrrpe (eS.map q) eι rfl hq_y₁' hs_map
      simpa [heι] using hE
    have h2 : edgeHomotopyClass (u.map q) =
        (SSet.hoFunctor.map q).toFunctor.map f₁ ≫ edgeHomotopyClass (eS.map q) := by
      rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, hu, Functor.map_comp,
        hoFunctor_map_edgeHomotopyClass_lrrpe]
    have h3 : edgeHomotopyClass (v.map q) = (SSet.hoFunctor.map q).toFunctor.map f₂ := by
      rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, hv]
    have huq' := edgeHomotopyClass_eq_of_edge_eq_lrrpe uq (u.map q) rfl hq_y₁'.symm rfl
    rw [huq', h2, h1, h3]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]
    exact hcomm
  have hcompB : edgeHomotopyClass uq ≫ edgeHomotopyClass (SSet.Edge.id (q.app (op ⦋0⦌) y₂)) =
      edgeHomotopyClass (v.map q) := by
    have hid : edgeHomotopyClass (SSet.Edge.id (q.app (op ⦋0⦌) y₂)) =
        𝟙 (homotopyObject (q.app (op ⦋0⦌) y₂)) :=
      SSet.Truncated.HomotopyCategory.homMk_id _
    rw [hid, Category.comp_id, huq_eq]
  let csB := compStructOfHomotopyCompEq_lrrpe uq (SSet.Edge.id (q.app (op ⦋0⦌) y₂)) (v.map q) hcompB
  let f₀₁ : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm u.edge
  let f₀₂ : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v.edge
  let b : (Δ[2] : SSet.{u}) ⟶ B.obj := SSet.yonedaEquiv.symm csB.simplex
  have hcompat : SSet.stdSimplex.δ 1 ≫ f₀₁ = SSet.stdSimplex.δ 1 ≫ f₀₂ := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_lrrpe, ← yonedaEquiv_delta_comp_lrrpe]
    dsimp only [f₀₁, f₀₂]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact u.src_eq.trans v.src_eq.symm
  have hb₀₁ : f₀₁ ≫ q = SSet.stdSimplex.δ 2 ≫ b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← yonedaEquiv_delta_comp_lrrpe]
    dsimp only [f₀₁, b]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, csB.d₂]
    rfl
  have hb₀₂ : f₀₂ ≫ q = SSet.stdSimplex.δ 1 ≫ b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← yonedaEquiv_delta_comp_lrrpe]
    dsimp only [f₀₂, b]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, csB.d₁]
    rfl
  obtain ⟨σMap, hσ2, hσ1, hσq⟩ := LeftFibration.liftHorn₂₀ q f₀₁ f₀₂ hcompat b hb₀₁ hb₀₂
  let σ : P _⦋2⦌ := SSet.yonedaEquiv σMap
  have hd2 : P.δ 2 σ = u.edge := by
    rw [yonedaEquiv_delta_comp_lrrpe, hσ2]; exact Equiv.apply_symm_apply _ _
  have hd1 : P.δ 1 σ = v.edge := by
    rw [yonedaEquiv_delta_comp_lrrpe, hσ1]; exact Equiv.apply_symm_apply _ _
  have hsrc_d0 : P.δ 1 (P.δ 0 σ) = y₁' := by
    have hsim := P.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hsim' : P.δ 1 (P.δ 0 σ) = P.δ 0 (P.δ 2 σ) :=
      (ConcreteCategory.congr_hom hsim σ).symm
    rw [hsim', hd2]
    exact u.tgt_eq
  have htgt_d0 : P.δ 0 (P.δ 0 σ) = y₂ := by
    have hsim := P.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)
    have hsim' : P.δ 0 (P.δ 0 σ) = P.δ 0 (P.δ 1 σ) :=
      (ConcreteCategory.congr_hom hsim σ).symm
    rw [hsim', hd1]
    exact v.tgt_eq
  let d₀ : SSet.Edge y₁' y₂ := ⟨P.δ 0 σ, hsrc_d0, htgt_d0⟩
  have hd0Eq : EdgeIsEquivalence d₀ := by
    apply LeftFibration.edgeIsEquivalence_of_map q d₀
    have hq_d0 : (d₀.map q).edge = (SSet.Edge.id (q.app (op ⦋0⦌) y₂)).edge := by
      change q.app (op ⦋1⦌) (P.δ 0 σ) = _
      rw [yonedaEquiv_delta_comp_lrrpe]
      change SSet.yonedaEquiv ((SSet.stdSimplex.δ (0 : Fin 3) ≫ σMap) ≫ q) = _
      rw [Category.assoc, hσq, ← yonedaEquiv_delta_comp_lrrpe]
      dsimp only [b]
      rw [Equiv.apply_symm_apply]
      exact csB.d₀
    exact edgeIsEquivalence_of_edge_eq_lrrpe ((equivEdgeMarking B.obj).id_marked _) hq_d0.symm
  have : IsIso (edgeHomotopyClass d₀) := hd0Eq
  have htri : edgeHomotopyClass u ≫ edgeHomotopyClass d₀ = edgeHomotopyClass v :=
    edgeHomotopyClass_comp_of_simplex_lrrpe σ u d₀ v hd2 rfl hd1
  refine ⟨asIso (edgeHomotopyClass eS ≫ edgeHomotopyClass d₀), ?_⟩
  change f₁ ≫ edgeHomotopyClass eS ≫ edgeHomotopyClass d₀ = f₂
  rw [← Category.assoc, ← hu, htri, hv]

/-- **Right-fibration 2-horn uniqueness up to isomorphism** (dual of
`leftFibration_homotopy_unique_up_to_iso_right`). -/
theorem rightFibration_homotopy_unique_up_to_iso_left
    {P : SSet.{u}} {B : SSet.QCat.{u}} (q : P ⟶ B.obj) [RightFibration q]
    {x y₁ y₂ : P _⦋0⦌}
    (f₁ : (SSet.Truncated.HomotopyCategory.mk y₁ : SSet.hoFunctor.obj P) ⟶
      SSet.Truncated.HomotopyCategory.mk x)
    (f₂ : (SSet.Truncated.HomotopyCategory.mk y₂ : SSet.hoFunctor.obj P) ⟶
      SSet.Truncated.HomotopyCategory.mk x)
    (ι : (SSet.hoFunctor.map q).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk y₂) ≅
      (SSet.hoFunctor.map q).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk y₁))
    (hcomm : ι.hom ≫ (SSet.hoFunctor.map q).toFunctor.map f₁ =
      (SSet.hoFunctor.map q).toFunctor.map f₂) :
    ∃ γ : (SSet.Truncated.HomotopyCategory.mk y₂ : SSet.hoFunctor.obj P) ≅
      SSet.Truncated.HomotopyCategory.mk y₁,
      γ.hom ≫ f₁ = f₂ := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory P := quasicategory_of_rightFibration q
  obtain ⟨eι, heι⟩ := edge_of_homotopy_hom_lrrpe ι.hom
  have heιEq : EdgeIsEquivalence eι := by
    apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
    rw [heι]
    exact inferInstance
  obtain ⟨s, hs_tgt, hs_map⟩ := RightFibration.exists_edge_lift_target q y₁ eι
  let y₁' : P _⦋0⦌ := P.δ 1 s
  let eS : SSet.Edge y₁' y₁ := ⟨s, rfl, hs_tgt⟩
  have heSEq : EdgeIsEquivalence eS := by
    apply RightFibration.edgeIsEquivalence_of_map q eS
    exact edgeIsEquivalence_of_edge_eq_lrrpe heιEq hs_map.symm
  have : IsIso (edgeHomotopyClass eS) := heSEq
  have hq_y₁' : q.app (op ⦋0⦌) y₁' = q.app (op ⦋0⦌) y₂ := by
    have hnat := NatTrans.naturality_apply q (SimplexCategory.δ (1 : Fin 2)).op s
    change q.app (op ⦋0⦌) (P.map (SimplexCategory.δ (1 : Fin 2)).op s) = _
    rw [hnat]
    change B.obj.δ 1 (q.app (op ⦋1⦌) s) = q.app (op ⦋0⦌) y₂
    rw [hs_map]
    exact eι.src_eq
  obtain ⟨u, hu⟩ := edge_of_homotopy_hom_lrrpe (edgeHomotopyClass eS ≫ f₁)
  obtain ⟨v, hv⟩ := edge_of_homotopy_hom_lrrpe f₂
  let uq : SSet.Edge (q.app (op ⦋0⦌) y₂) (q.app (op ⦋0⦌) x) :=
    ⟨(u.map q).edge, (u.map q).src_eq.trans hq_y₁', (u.map q).tgt_eq⟩
  have huq_eq : edgeHomotopyClass uq = edgeHomotopyClass (v.map q) := by
    have h1 : edgeHomotopyClass (eS.map q) =
        eqToHom (congrArg SSet.Truncated.HomotopyCategory.mk hq_y₁') ≫ ι.hom := by
      have hE := edgeHomotopyClass_eq_of_edge_eq_lrrpe (eS.map q) eι hq_y₁' rfl hs_map
      simpa [heι] using hE
    have h2 : edgeHomotopyClass (u.map q) =
        edgeHomotopyClass (eS.map q) ≫ (SSet.hoFunctor.map q).toFunctor.map f₁ := by
      rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, hu, Functor.map_comp,
        hoFunctor_map_edgeHomotopyClass_lrrpe]
    have h3 : edgeHomotopyClass (v.map q) = (SSet.hoFunctor.map q).toFunctor.map f₂ := by
      rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, hv]
    have huq' := edgeHomotopyClass_eq_of_edge_eq_lrrpe uq (u.map q) hq_y₁'.symm rfl rfl
    rw [huq', h2, h1, h3]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, eqToHom_trans_assoc, Category.comp_id]
    exact hcomm
  have hcompB : edgeHomotopyClass (SSet.Edge.id (q.app (op ⦋0⦌) y₂)) ≫ edgeHomotopyClass uq =
      edgeHomotopyClass (v.map q) := by
    have hid : edgeHomotopyClass (SSet.Edge.id (q.app (op ⦋0⦌) y₂)) =
        𝟙 (homotopyObject (q.app (op ⦋0⦌) y₂)) :=
      SSet.Truncated.HomotopyCategory.homMk_id _
    rw [hid, Category.id_comp, huq_eq]
  let csB := compStructOfHomotopyCompEq_lrrpe (SSet.Edge.id (q.app (op ⦋0⦌) y₂)) uq (v.map q) hcompB
  let f₀₂ : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v.edge
  let f₁₂ : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm u.edge
  let b : (Δ[2] : SSet.{u}) ⟶ B.obj := SSet.yonedaEquiv.symm csB.simplex
  have hcompat : SSet.stdSimplex.δ 0 ≫ f₀₂ = SSet.stdSimplex.δ 0 ≫ f₁₂ := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_lrrpe, ← yonedaEquiv_delta_comp_lrrpe]
    dsimp only [f₀₂, f₁₂]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact v.tgt_eq.trans u.tgt_eq.symm
  have hb₀₂ : f₀₂ ≫ q = SSet.stdSimplex.δ 1 ≫ b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← yonedaEquiv_delta_comp_lrrpe]
    dsimp only [f₀₂, b]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, csB.d₁]
    rfl
  have hb₁₂ : f₁₂ ≫ q = SSet.stdSimplex.δ 0 ≫ b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← yonedaEquiv_delta_comp_lrrpe]
    dsimp only [f₁₂, b]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, csB.d₀]
    rfl
  obtain ⟨σMap, hσ1, hσ0, hσq⟩ := RightFibration.liftHorn₂₂ q f₀₂ f₁₂ hcompat b hb₀₂ hb₁₂
  let σ : P _⦋2⦌ := SSet.yonedaEquiv σMap
  have hd1 : P.δ 1 σ = v.edge := by
    rw [yonedaEquiv_delta_comp_lrrpe, hσ1]; exact Equiv.apply_symm_apply _ _
  have hd0 : P.δ 0 σ = u.edge := by
    rw [yonedaEquiv_delta_comp_lrrpe, hσ0]; exact Equiv.apply_symm_apply _ _
  have hsrc_d2 : P.δ 1 (P.δ 2 σ) = y₂ := by
    have hsim := P.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hsim' : P.δ 1 (P.δ 2 σ) = P.δ 1 (P.δ 1 σ) :=
      ConcreteCategory.congr_hom hsim σ
    rw [hsim', hd1]
    exact v.src_eq
  have htgt_d2 : P.δ 0 (P.δ 2 σ) = y₁' := by
    have hsim := P.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hsim' : P.δ 0 (P.δ 2 σ) = P.δ 1 (P.δ 0 σ) :=
      ConcreteCategory.congr_hom hsim σ
    rw [hsim', hd0]
    exact u.src_eq
  let d₂ : SSet.Edge y₂ y₁' := ⟨P.δ 2 σ, hsrc_d2, htgt_d2⟩
  have hd2Eq : EdgeIsEquivalence d₂ := by
    apply RightFibration.edgeIsEquivalence_of_map q d₂
    have hq_d2 : (d₂.map q).edge = (SSet.Edge.id (q.app (op ⦋0⦌) y₂)).edge := by
      change q.app (op ⦋1⦌) (P.δ 2 σ) = _
      rw [yonedaEquiv_delta_comp_lrrpe]
      change SSet.yonedaEquiv ((SSet.stdSimplex.δ (2 : Fin 3) ≫ σMap) ≫ q) = _
      rw [Category.assoc, hσq, ← yonedaEquiv_delta_comp_lrrpe]
      dsimp only [b]
      rw [Equiv.apply_symm_apply]
      exact csB.d₂
    exact edgeIsEquivalence_of_edge_eq_lrrpe ((equivEdgeMarking B.obj).id_marked _) hq_d2.symm
  have : IsIso (edgeHomotopyClass d₂) := hd2Eq
  have htri : edgeHomotopyClass d₂ ≫ edgeHomotopyClass u = edgeHomotopyClass v :=
    edgeHomotopyClass_comp_of_simplex_lrrpe σ d₂ u v rfl hd0 hd1
  refine ⟨asIso (edgeHomotopyClass d₂ ≫ edgeHomotopyClass eS), ?_⟩
  change (edgeHomotopyClass d₂ ≫ edgeHomotopyClass eS) ≫ f₁ = f₂
  rw [Category.assoc, ← hu, htri, hv]

/-- Transporting `leftFibration_homotopy_unique_up_to_iso_right` across a bicategorical
equivalence `r : P ⟶ E₂` over `B`. -/
theorem bicatEquiv_of_leftFibration_homotopy_unique_up_to_iso_right
    {P : SSet.{u}} {E₂ B : SSet.QCat.{u}}
    (q : P ⟶ B.obj) [LeftFibration q] (p₂ : E₂.obj ⟶ B.obj)
    (r : P ⟶ E₂.obj) (hr : r ≫ p₂ = q)
    (hrEq :
      have : SSet.Quasicategory P := quasicategory_of_leftFibration q
      IsBicategoricalEquivalence
        (ObjectProperty.homMk r : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E₂))
    {z z₁ z₂ : E₂.obj _⦋0⦌}
    (f₁ : (SSet.Truncated.HomotopyCategory.mk z : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk z₁)
    (f₂ : (SSet.Truncated.HomotopyCategory.mk z : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk z₂)
    (ιB : (SSet.hoFunctor.map p₂).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk z₁) ≅
      (SSet.hoFunctor.map p₂).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk z₂))
    (hp : (SSet.hoFunctor.map p₂).toFunctor.map f₁ ≫ ιB.hom =
      (SSet.hoFunctor.map p₂).toFunctor.map f₂) :
    ∃ γ : (SSet.Truncated.HomotopyCategory.mk z₁ : SSet.hoFunctor.obj E₂.obj) ≅
      SSet.Truncated.HomotopyCategory.mk z₂,
      f₁ ≫ γ.hom = f₂ := by
  have : SSet.Quasicategory P := quasicategory_of_leftFibration q
  have : (SSet.hoFunctor.map r).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hrEq
  let R := (SSet.hoFunctor.map r).toFunctor
  let P₂ := (SSet.hoFunctor.map p₂).toFunctor
  let Q := (SSet.hoFunctor.map q).toFunctor
  have hRP : R ⋙ P₂ = Q := by
    change (SSet.hoFunctor.map r ≫ SSet.hoFunctor.map p₂).toFunctor = (SSet.hoFunctor.map q).toFunctor
    rw [← SSet.hoFunctor.map_comp, hr]
  let xObj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk z)
  let y₁Obj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk z₁)
  let y₂Obj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk z₂)
  let ε : R.obj xObj ≅ SSet.Truncated.HomotopyCategory.mk z := R.objObjPreimageIso _
  let ε₁ : R.obj y₁Obj ≅ SSet.Truncated.HomotopyCategory.mk z₁ := R.objObjPreimageIso _
  let ε₂ : R.obj y₂Obj ≅ SSet.Truncated.HomotopyCategory.mk z₂ := R.objObjPreimageIso _
  let g₁ : xObj ⟶ y₁Obj := R.preimage (ε.hom ≫ f₁ ≫ ε₁.inv)
  let g₂ : xObj ⟶ y₂Obj := R.preimage (ε.hom ≫ f₂ ≫ ε₂.inv)
  have hg₁ : R.map g₁ = ε.hom ≫ f₁ ≫ ε₁.inv := R.map_preimage _
  have hg₂ : R.map g₂ = ε.hom ≫ f₂ ≫ ε₂.inv := R.map_preimage _
  have hq_map : ∀ {a b : SSet.hoFunctor.obj P} (h : a ⟶ b),
      Q.map h = eqToHom (by rw [← hRP]; rfl) ≫ P₂.map (R.map h) ≫
        eqToHom (by rw [← hRP]; rfl) := by
    intro a b h
    simpa [Category.assoc] using Functor.congr_hom hRP.symm h
  let ιP₂ : P₂.obj (R.obj y₁Obj) ≅ P₂.obj (R.obj y₂Obj) :=
    P₂.mapIso ε₁ ≪≫ ιB ≪≫ (P₂.mapIso ε₂).symm
  let ι : Q.obj y₁Obj ≅ Q.obj y₂Obj :=
    (eqToIso (by rw [← hRP]; rfl)) ≪≫ ιP₂ ≪≫ (eqToIso (by rw [← hRP]; rfl))
  have hcomm : Q.map g₁ ≫ ι.hom = Q.map g₂ := by
    rw [hq_map g₁, hq_map g₂]
    dsimp only [ι, ιP₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv]
    simp only [Category.assoc, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hg₁, hg₂]
    have hmid : P₂.map (ε.hom ≫ f₁ ≫ ε₁.inv) ≫ P₂.map ε₁.hom ≫ ιB.hom ≫ P₂.map ε₂.inv =
        P₂.map (ε.hom ≫ f₂ ≫ ε₂.inv) := by
      rw [P₂.map_comp, P₂.map_comp, P₂.map_comp, P₂.map_comp]
      calc (P₂.map ε.hom ≫ P₂.map f₁ ≫ P₂.map ε₁.inv) ≫ P₂.map ε₁.hom ≫ ιB.hom ≫ P₂.map ε₂.inv
          = P₂.map ε.hom ≫ P₂.map f₁ ≫ (P₂.map ε₁.inv ≫ P₂.map ε₁.hom) ≫ ιB.hom ≫ P₂.map ε₂.inv := by
              simp only [Category.assoc]
        _ = P₂.map ε.hom ≫ (P₂.map f₁ ≫ ιB.hom) ≫ P₂.map ε₂.inv := by
              rw [← P₂.map_comp, Iso.inv_hom_id, P₂.map_id, Category.id_comp, Category.assoc]
        _ = P₂.map ε.hom ≫ P₂.map f₂ ≫ P₂.map ε₂.inv := by rw [hp]
    calc eqToHom (by rw [← hRP]; rfl) ≫ P₂.map (ε.hom ≫ f₁ ≫ ε₁.inv) ≫
            P₂.map ε₁.hom ≫ ιB.hom ≫ P₂.map ε₂.inv ≫ eqToHom (by rw [← hRP]; rfl)
        = eqToHom (by rw [← hRP]; rfl) ≫
            (P₂.map (ε.hom ≫ f₁ ≫ ε₁.inv) ≫ P₂.map ε₁.hom ≫ ιB.hom ≫ P₂.map ε₂.inv) ≫
            eqToHom (by rw [← hRP]; rfl) := by simp only [Category.assoc]
      _ = eqToHom (by rw [← hRP]; rfl) ≫ P₂.map (ε.hom ≫ f₂ ≫ ε₂.inv) ≫
            eqToHom (by rw [← hRP]; rfl) := by rw [hmid]
  obtain ⟨δ, hδ⟩ := leftFibration_homotopy_unique_up_to_iso_right q g₁ g₂ ι hcomm
  refine ⟨ε₁.symm ≪≫ R.mapIso δ ≪≫ ε₂, ?_⟩
  have hRδ : R.map g₁ ≫ R.map δ.hom = R.map g₂ := by rw [← R.map_comp, hδ]
  rw [hg₁, hg₂] at hRδ
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hcancel := (cancel_epi ε.hom).1 (by
    calc ε.hom ≫ f₁ ≫ ε₁.inv ≫ R.map δ.hom ≫ ε₂.hom
        = ((ε.hom ≫ f₁ ≫ ε₁.inv) ≫ R.map δ.hom) ≫ ε₂.hom := by simp only [Category.assoc]
      _ = (ε.hom ≫ f₂ ≫ ε₂.inv) ≫ ε₂.hom := by rw [hRδ]
      _ = ε.hom ≫ f₂ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  simpa only [Category.assoc] using hcancel

/-- Transporting `rightFibration_homotopy_unique_up_to_iso_left` across a bicategorical
equivalence `r : P ⟶ E₂` over `B`. -/
theorem bicatEquiv_of_rightFibration_homotopy_unique_up_to_iso_left
    {P : SSet.{u}} {E₂ B : SSet.QCat.{u}}
    (q : P ⟶ B.obj) [RightFibration q] (p₂ : E₂.obj ⟶ B.obj)
    (r : P ⟶ E₂.obj) (hr : r ≫ p₂ = q)
    (hrEq :
      have : SSet.Quasicategory P := quasicategory_of_rightFibration q
      IsBicategoricalEquivalence
        (ObjectProperty.homMk r : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E₂))
    {z z₁ z₂ : E₂.obj _⦋0⦌}
    (f₁ : (SSet.Truncated.HomotopyCategory.mk z₁ : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk z)
    (f₂ : (SSet.Truncated.HomotopyCategory.mk z₂ : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk z)
    (ιB : (SSet.hoFunctor.map p₂).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk z₂) ≅
      (SSet.hoFunctor.map p₂).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk z₁))
    (hp : ιB.hom ≫ (SSet.hoFunctor.map p₂).toFunctor.map f₁ =
      (SSet.hoFunctor.map p₂).toFunctor.map f₂) :
    ∃ γ : (SSet.Truncated.HomotopyCategory.mk z₂ : SSet.hoFunctor.obj E₂.obj) ≅
      SSet.Truncated.HomotopyCategory.mk z₁,
      γ.hom ≫ f₁ = f₂ := by
  have : SSet.Quasicategory P := quasicategory_of_rightFibration q
  have : (SSet.hoFunctor.map r).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hrEq
  let R := (SSet.hoFunctor.map r).toFunctor
  let P₂ := (SSet.hoFunctor.map p₂).toFunctor
  let Q := (SSet.hoFunctor.map q).toFunctor
  have hRP : R ⋙ P₂ = Q := by
    change (SSet.hoFunctor.map r ≫ SSet.hoFunctor.map p₂).toFunctor = (SSet.hoFunctor.map q).toFunctor
    rw [← SSet.hoFunctor.map_comp, hr]
  let xObj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk z)
  let y₁Obj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk z₁)
  let y₂Obj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk z₂)
  let ε : R.obj xObj ≅ SSet.Truncated.HomotopyCategory.mk z := R.objObjPreimageIso _
  let ε₁ : R.obj y₁Obj ≅ SSet.Truncated.HomotopyCategory.mk z₁ := R.objObjPreimageIso _
  let ε₂ : R.obj y₂Obj ≅ SSet.Truncated.HomotopyCategory.mk z₂ := R.objObjPreimageIso _
  let g₁ : y₁Obj ⟶ xObj := R.preimage (ε₁.hom ≫ f₁ ≫ ε.inv)
  let g₂ : y₂Obj ⟶ xObj := R.preimage (ε₂.hom ≫ f₂ ≫ ε.inv)
  have hg₁ : R.map g₁ = ε₁.hom ≫ f₁ ≫ ε.inv := R.map_preimage _
  have hg₂ : R.map g₂ = ε₂.hom ≫ f₂ ≫ ε.inv := R.map_preimage _
  have hq_map : ∀ {a b : SSet.hoFunctor.obj P} (h : a ⟶ b),
      Q.map h = eqToHom (by rw [← hRP]; rfl) ≫ P₂.map (R.map h) ≫
        eqToHom (by rw [← hRP]; rfl) := by
    intro a b h
    simpa [Category.assoc] using Functor.congr_hom hRP.symm h
  let ιP₂ : P₂.obj (R.obj y₂Obj) ≅ P₂.obj (R.obj y₁Obj) :=
    P₂.mapIso ε₂ ≪≫ ιB ≪≫ (P₂.mapIso ε₁).symm
  let ι : Q.obj y₂Obj ≅ Q.obj y₁Obj :=
    (eqToIso (by rw [← hRP]; rfl)) ≪≫ ιP₂ ≪≫ (eqToIso (by rw [← hRP]; rfl))
  have hcomm : ι.hom ≫ Q.map g₁ = Q.map g₂ := by
    rw [hq_map g₁, hq_map g₂]
    dsimp only [ι, ιP₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv]
    simp only [Category.assoc, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hg₁, hg₂]
    have hmid : P₂.map ε₂.hom ≫ ιB.hom ≫ P₂.map ε₁.inv ≫ P₂.map (ε₁.hom ≫ f₁ ≫ ε.inv) =
        P₂.map (ε₂.hom ≫ f₂ ≫ ε.inv) := by
      rw [P₂.map_comp, P₂.map_comp, P₂.map_comp, P₂.map_comp]
      calc P₂.map ε₂.hom ≫ ιB.hom ≫ P₂.map ε₁.inv ≫ P₂.map ε₁.hom ≫ P₂.map f₁ ≫ P₂.map ε.inv
          = P₂.map ε₂.hom ≫ ιB.hom ≫ (P₂.map ε₁.inv ≫ P₂.map ε₁.hom) ≫ P₂.map f₁ ≫ P₂.map ε.inv := by
              simp only [Category.assoc]
        _ = P₂.map ε₂.hom ≫ (ιB.hom ≫ P₂.map f₁) ≫ P₂.map ε.inv := by
              rw [← P₂.map_comp, Iso.inv_hom_id, P₂.map_id, Category.id_comp, Category.assoc]
        _ = P₂.map ε₂.hom ≫ P₂.map f₂ ≫ P₂.map ε.inv := by rw [hp]
    calc eqToHom (by rw [← hRP]; rfl) ≫ P₂.map ε₂.hom ≫ ιB.hom ≫ P₂.map ε₁.inv ≫
            P₂.map (ε₁.hom ≫ f₁ ≫ ε.inv) ≫ eqToHom (by rw [← hRP]; rfl)
        = eqToHom (by rw [← hRP]; rfl) ≫
            (P₂.map ε₂.hom ≫ ιB.hom ≫ P₂.map ε₁.inv ≫ P₂.map (ε₁.hom ≫ f₁ ≫ ε.inv)) ≫
            eqToHom (by rw [← hRP]; rfl) := by simp only [Category.assoc]
      _ = eqToHom (by rw [← hRP]; rfl) ≫ P₂.map (ε₂.hom ≫ f₂ ≫ ε.inv) ≫
            eqToHom (by rw [← hRP]; rfl) := by rw [hmid]
  obtain ⟨δ, hδ⟩ := rightFibration_homotopy_unique_up_to_iso_left q g₁ g₂ ι hcomm
  refine ⟨ε₂.symm ≪≫ R.mapIso δ ≪≫ ε₁, ?_⟩
  have hRδ : R.map δ.hom ≫ R.map g₁ = R.map g₂ := by rw [← R.map_comp, hδ]
  rw [hg₁, hg₂] at hRδ
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hcancel := (cancel_mono ε.inv).1 (by
    calc ((ε₂.inv ≫ R.map δ.hom ≫ ε₁.hom) ≫ f₁) ≫ ε.inv
        = ε₂.inv ≫ (R.map δ.hom ≫ ε₁.hom ≫ f₁ ≫ ε.inv) := by simp only [Category.assoc]
      _ = ε₂.inv ≫ (ε₂.hom ≫ f₂ ≫ ε.inv) := by rw [hRδ]
      _ = f₂ ≫ ε.inv := by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  simpa only [Category.assoc] using hcancel

/-- A map `p₂ : E₂ ⟶ B` receiving a bicategorical equivalence from a `LeftFibration` reflects
equivalences. -/
theorem bicatEquiv_of_leftFibration_reflects_equiv
    {P : SSet.{u}} {E₂ B : SSet.QCat.{u}}
    (q : P ⟶ B.obj) [LeftFibration q] (p₂ : E₂.obj ⟶ B.obj)
    (r : P ⟶ E₂.obj) (hr : r ≫ p₂ = q)
    (hrEq :
      have : SSet.Quasicategory P := quasicategory_of_leftFibration q
      IsBicategoricalEquivalence
        (ObjectProperty.homMk r : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E₂))
    {x y : E₂.obj _⦋0⦌} (e : SSet.Edge x y)
    (he : EdgeIsEquivalence (e.map p₂)) :
    EdgeIsEquivalence e := by
  have : SSet.Quasicategory P := quasicategory_of_leftFibration q
  have : (SSet.hoFunctor.map r).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hrEq
  let R := (SSet.hoFunctor.map r).toFunctor
  let P₂ := (SSet.hoFunctor.map p₂).toFunctor
  let Q := (SSet.hoFunctor.map q).toFunctor
  let aObj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk x)
  let bObj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk y)
  let εa : R.obj aObj ≅ SSet.Truncated.HomotopyCategory.mk x := R.objObjPreimageIso _
  let εb : R.obj bObj ≅ SSet.Truncated.HomotopyCategory.mk y := R.objObjPreimageIso _
  let g : aObj ⟶ bObj := R.preimage (εa.hom ≫ edgeHomotopyClass e ≫ εb.inv)
  have hg : R.map g = εa.hom ≫ edgeHomotopyClass e ≫ εb.inv := R.map_preimage _
  obtain ⟨eP, heP⟩ := edge_of_homotopy_hom_lrrpe g
  have hqIso : IsIso (Q.map g) := by
    have hRP : R ⋙ P₂ = Q := by
      change (SSet.hoFunctor.map r ≫ SSet.hoFunctor.map p₂).toFunctor =
        (SSet.hoFunctor.map q).toFunctor
      rw [← SSet.hoFunctor.map_comp, hr]
    have hEq : Q.map g = eqToHom (by rw [← hRP]; rfl) ≫ P₂.map (R.map g) ≫
        eqToHom (by rw [← hRP]; rfl) := by
      simpa [Category.assoc] using Functor.congr_hom hRP.symm g
    rw [hEq, hg, P₂.map_comp, P₂.map_comp]
    have : IsIso (P₂.map (edgeHomotopyClass e)) := he
    infer_instance
  have hePEq : EdgeIsEquivalence eP := by
    apply LeftFibration.edgeIsEquivalence_of_map q eP
    apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
    rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, heP]
    exact hqIso
  have : IsIso g := heP ▸ hePEq
  have : IsIso (R.map g) := inferInstance
  have he_eq : edgeHomotopyClass e = εa.inv ≫ R.map g ≫ εb.hom := by
    rw [hg]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
  rw [he_eq]
  infer_instance

/-- Dual of `bicatEquiv_of_leftFibration_reflects_equiv` for a `RightFibration`. -/
theorem bicatEquiv_of_rightFibration_reflects_equiv
    {P : SSet.{u}} {E₂ B : SSet.QCat.{u}}
    (q : P ⟶ B.obj) [RightFibration q] (p₂ : E₂.obj ⟶ B.obj)
    (r : P ⟶ E₂.obj) (hr : r ≫ p₂ = q)
    (hrEq :
      have : SSet.Quasicategory P := quasicategory_of_rightFibration q
      IsBicategoricalEquivalence
        (ObjectProperty.homMk r : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E₂))
    {x y : E₂.obj _⦋0⦌} (e : SSet.Edge x y)
    (he : EdgeIsEquivalence (e.map p₂)) :
    EdgeIsEquivalence e := by
  have : SSet.Quasicategory P := quasicategory_of_rightFibration q
  have : (SSet.hoFunctor.map r).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hrEq
  let R := (SSet.hoFunctor.map r).toFunctor
  let P₂ := (SSet.hoFunctor.map p₂).toFunctor
  let Q := (SSet.hoFunctor.map q).toFunctor
  let aObj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk x)
  let bObj := R.objPreimage (SSet.Truncated.HomotopyCategory.mk y)
  let εa : R.obj aObj ≅ SSet.Truncated.HomotopyCategory.mk x := R.objObjPreimageIso _
  let εb : R.obj bObj ≅ SSet.Truncated.HomotopyCategory.mk y := R.objObjPreimageIso _
  let g : aObj ⟶ bObj := R.preimage (εa.hom ≫ edgeHomotopyClass e ≫ εb.inv)
  have hg : R.map g = εa.hom ≫ edgeHomotopyClass e ≫ εb.inv := R.map_preimage _
  obtain ⟨eP, heP⟩ := edge_of_homotopy_hom_lrrpe g
  have hqIso : IsIso (Q.map g) := by
    have hRP : R ⋙ P₂ = Q := by
      change (SSet.hoFunctor.map r ≫ SSet.hoFunctor.map p₂).toFunctor =
        (SSet.hoFunctor.map q).toFunctor
      rw [← SSet.hoFunctor.map_comp, hr]
    have hEq : Q.map g = eqToHom (by rw [← hRP]; rfl) ≫ P₂.map (R.map g) ≫
        eqToHom (by rw [← hRP]; rfl) := by
      simpa [Category.assoc] using Functor.congr_hom hRP.symm g
    rw [hEq, hg, P₂.map_comp, P₂.map_comp]
    have : IsIso (P₂.map (edgeHomotopyClass e)) := he
    infer_instance
  have hePEq : EdgeIsEquivalence eP := by
    apply RightFibration.edgeIsEquivalence_of_map q eP
    apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
    rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, heP]
    exact hqIso
  have : IsIso g := heP ▸ hePEq
  have : IsIso (R.map g) := inferInstance
  have he_eq : edgeHomotopyClass e = εa.inv ≫ R.map g ≫ εb.hom := by
    rw [hg]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
  rw [he_eq]
  infer_instance

/-- **General marking reflection (left-fibration codomain)**:
if `φ : E₁ ⟶ E₂` over `B` (`φ ≫ p₂ = p₁`) is essentially surjective on homotopy categories,
`p₂` receives a bicategorical equivalence from a `LeftFibration`, and `p₁` admits source lifts
of `W`-marked edges, then any functor `G : E₂ ⟶ Q` inverting `WA` along `φ` inverts `WB`. -/
theorem reflectsMarking_of_leftFibration_equiv_and_essSurj_and_oreLift
    {E₁ E₂ B : SSet.QCat.{u}} {P : SSet.{u}}
    (p₁ : E₁.obj ⟶ B.obj) (p₂ : E₂.obj ⟶ B.obj)
    (φ : E₁.obj ⟶ E₂.obj) (hφ : φ ≫ p₂ = p₁)
    (q : P ⟶ B.obj) [LeftFibration q]
    (r : P ⟶ E₂.obj) (hr : r ≫ p₂ = q)
    (hrEq :
      have : SSet.Quasicategory P := quasicategory_of_leftFibration q
      IsBicategoricalEquivalence
        (ObjectProperty.homMk r : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E₂))
    (W : EdgeMarking B.obj)
    (h23 : ∀ σ : B.obj _⦋2⦌, W.marked (B.obj.δ 2 σ) → W.marked (B.obj.δ 0 σ) → W.marked (B.obj.δ 1 σ))
    (hEqW : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → W.marked e)
    (WA : EdgeMarking E₁.obj) (WB : EdgeMarking E₂.obj)
    (hWA : ∀ e : E₁.obj _⦋1⦌, W.marked (p₁.app (op ⦋1⦌) e) → WA.marked e)
    (hWB : ∀ e : E₂.obj _⦋1⦌, WB.marked e → W.marked (p₂.app (op ⦋1⦌) e))
    (hEssSurj : ∀ z : E₂.obj _⦋0⦌,
      ∃ u : E₁.obj _⦋0⦌,
        Nonempty ((SSet.hoFunctor.map φ).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk u) ≅
          SSet.Truncated.HomotopyCategory.mk z))
    (hOreLift : ∀ (u : E₁.obj _⦋0⦌) (s : B.obj _⦋1⦌),
      B.obj.δ 1 s = p₁.app (op ⦋0⦌) u → W.marked s →
      ∃ eLift : E₁.obj _⦋1⦌, E₁.obj.δ 1 eLift = u ∧ p₁.app (op ⦋1⦌) eLift = s) :
    ∀ (Q : SSet.QCat.{u}) (G : E₂.obj ⟶ Q.obj),
      InvertsMarkedEdges WA (φ ≫ G) → InvertsMarkedEdges WB G := by
  intro Q G hG e he
  let z₁ : E₂.obj _⦋0⦌ := E₂.obj.δ 1 e
  let z₀ : E₂.obj _⦋0⦌ := E₂.obj.δ 0 e
  let eEdge : SSet.Edge z₁ z₀ := SSet.Edge.mk' e
  obtain ⟨u₁, ⟨α⟩⟩ := hEssSurj z₁
  have hp₁u₁ : p₂.app (op ⦋0⦌) (φ.app (op ⦋0⦌) u₁) = p₁.app (op ⦋0⦌) u₁ :=
    congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hφ) u₁
  let f₂ : (SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₁) : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk z₀ :=
    α.hom ≫ edgeHomotopyClass eEdge
  obtain ⟨eα, heα⟩ := edge_of_homotopy_hom_lrrpe ((SSet.hoFunctor.map p₂).toFunctor.map α.hom)
  have heαEq : EdgeIsEquivalence eα := by
    apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
    rw [heα]
    infer_instance
  obtain ⟨sEdge, hsEdge⟩ := edge_of_homotopy_hom_lrrpe ((SSet.hoFunctor.map p₂).toFunctor.map f₂)
  have hsComp : edgeHomotopyClass eα ≫ edgeHomotopyClass (eEdge.map p₂) =
      edgeHomotopyClass sEdge := by
    rw [heα, hsEdge, ← hoFunctor_map_edgeHomotopyClass_lrrpe, ← Functor.map_comp]
  let csS := compStructOfHomotopyCompEq_lrrpe eα (eEdge.map p₂) sEdge hsComp
  have hsMarked : W.marked sEdge.edge := by
    rw [← csS.d₁]
    apply h23 csS.simplex
    · rw [csS.d₂]
      exact hEqW _ (edgeIsEquivalence_of_edge_eq_lrrpe heαEq rfl)
    · rw [csS.d₀]
      exact hWB e he
  obtain ⟨eLift, heLift_src, heLift_map⟩ := hOreLift u₁ sEdge.edge (sEdge.src_eq.trans hp₁u₁) hsMarked
  have heLiftWA : WA.marked eLift := hWA eLift (heLift_map ▸ hsMarked)
  let u₀ : E₁.obj _⦋0⦌ := E₁.obj.δ 0 eLift
  let eLiftEdge : SSet.Edge u₁ u₀ := ⟨eLift, heLift_src, rfl⟩
  let f₁ : (SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₁) : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₀) :=
    edgeHomotopyClass (eLiftEdge.map φ)
  have hp₂u₀ : p₂.app (op ⦋0⦌) (φ.app (op ⦋0⦌) u₀) = p₂.app (op ⦋0⦌) z₀ := by
    have h1 : p₂.app (op ⦋0⦌) (φ.app (op ⦋0⦌) u₀) = p₁.app (op ⦋0⦌) u₀ :=
      congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hφ) u₀
    rw [h1]
    have hnat := NatTrans.naturality_apply p₁ (SimplexCategory.δ (0 : Fin 2)).op eLift
    change p₁.app (op ⦋0⦌) (E₁.obj.map (SimplexCategory.δ (0 : Fin 2)).op eLift) = _
    rw [hnat]
    change B.obj.δ 0 (p₁.app (op ⦋1⦌) eLift) = _
    rw [heLift_map]
    exact sEdge.tgt_eq
  let ιB : (SSet.hoFunctor.map p₂).toFunctor.obj
        (SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₀)) ≅
      (SSet.hoFunctor.map p₂).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk z₀) :=
    eqToIso (congrArg SSet.Truncated.HomotopyCategory.mk hp₂u₀)
  have hpf : (SSet.hoFunctor.map p₂).toFunctor.map f₁ ≫ ιB.hom =
      (SSet.hoFunctor.map p₂).toFunctor.map f₂ := by
    have hmap : ((eLiftEdge.map φ).map p₂).edge = sEdge.edge := by
      change (φ ≫ p₂).app (op ⦋1⦌) eLift = sEdge.edge
      rw [hφ, heLift_map]
    rw [hoFunctor_map_edgeHomotopyClass_lrrpe, ← hsEdge]
    have hE := edgeHomotopyClass_eq_of_edge_eq_lrrpe ((eLiftEdge.map φ).map p₂) sEdge rfl hp₂u₀ hmap
    simpa [ιB, Category.assoc] using congrArg (· ≫ ιB.hom) hE
  obtain ⟨γ, hγ⟩ := bicatEquiv_of_leftFibration_homotopy_unique_up_to_iso_right
    q p₂ r hr hrEq f₁ f₂ ιB hpf
  have hG_eq : (SSet.hoFunctor.map G).toFunctor.map f₁ ≫
      (SSet.hoFunctor.map G).toFunctor.map γ.hom =
      (SSet.hoFunctor.map G).toFunctor.map α.hom ≫
      (SSet.hoFunctor.map G).toFunctor.map (edgeHomotopyClass eEdge) := by
    rw [← Functor.map_comp, hγ, Functor.map_comp]
  have hf₁G_iso : IsIso ((SSet.hoFunctor.map G).toFunctor.map f₁) := by
    rw [hoFunctor_map_edgeHomotopyClass_lrrpe]
    exact edgeIsEquivalence_of_edge_eq_lrrpe (hG eLift heLiftWA) rfl
  have heG_eq : (SSet.hoFunctor.map G).toFunctor.map (edgeHomotopyClass eEdge) =
      (SSet.hoFunctor.map G).toFunctor.map α.inv ≫
      (SSet.hoFunctor.map G).toFunctor.map f₁ ≫
      (SSet.hoFunctor.map G).toFunctor.map γ.hom := by
    rw [hG_eq, ← Category.assoc, ← (SSet.hoFunctor.map G).toFunctor.map_comp, Iso.inv_hom_id,
      (SSet.hoFunctor.map G).toFunctor.map_id, Category.id_comp]
  apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
  rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, heG_eq]
  infer_instance

/-- **General marking reflection (right-fibration codomain)** (dual of
`reflectsMarking_of_leftFibration_equiv_and_essSurj_and_oreLift`). -/
theorem reflectsMarking_of_rightFibration_equiv_and_essSurj_and_oreLift
    {E₁ E₂ B : SSet.QCat.{u}} {P : SSet.{u}}
    (p₁ : E₁.obj ⟶ B.obj) (p₂ : E₂.obj ⟶ B.obj)
    (φ : E₁.obj ⟶ E₂.obj) (hφ : φ ≫ p₂ = p₁)
    (q : P ⟶ B.obj) [RightFibration q]
    (r : P ⟶ E₂.obj) (hr : r ≫ p₂ = q)
    (hrEq :
      have : SSet.Quasicategory P := quasicategory_of_rightFibration q
      IsBicategoricalEquivalence
        (ObjectProperty.homMk r : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ E₂))
    (W : EdgeMarking B.obj)
    (h23 : ∀ σ : B.obj _⦋2⦌, W.marked (B.obj.δ 2 σ) → W.marked (B.obj.δ 0 σ) → W.marked (B.obj.δ 1 σ))
    (hEqW : ∀ e : B.obj _⦋1⦌, EdgeIsEquivalence (SSet.Edge.mk' e) → W.marked e)
    (WA : EdgeMarking E₁.obj) (WB : EdgeMarking E₂.obj)
    (hWA : ∀ e : E₁.obj _⦋1⦌, W.marked (p₁.app (op ⦋1⦌) e) → WA.marked e)
    (hWB : ∀ e : E₂.obj _⦋1⦌, WB.marked e → W.marked (p₂.app (op ⦋1⦌) e))
    (hEssSurj : ∀ z : E₂.obj _⦋0⦌,
      ∃ u : E₁.obj _⦋0⦌,
        Nonempty ((SSet.hoFunctor.map φ).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk u) ≅
          SSet.Truncated.HomotopyCategory.mk z))
    (hOreLift : ∀ (u : E₁.obj _⦋0⦌) (s : B.obj _⦋1⦌),
      B.obj.δ 0 s = p₁.app (op ⦋0⦌) u → W.marked s →
      ∃ eLift : E₁.obj _⦋1⦌, E₁.obj.δ 0 eLift = u ∧ p₁.app (op ⦋1⦌) eLift = s) :
    ∀ (Q : SSet.QCat.{u}) (G : E₂.obj ⟶ Q.obj),
      InvertsMarkedEdges WA (φ ≫ G) → InvertsMarkedEdges WB G := by
  intro Q G hG e he
  let z₁ : E₂.obj _⦋0⦌ := E₂.obj.δ 1 e
  let z₀ : E₂.obj _⦋0⦌ := E₂.obj.δ 0 e
  let eEdge : SSet.Edge z₁ z₀ := SSet.Edge.mk' e
  obtain ⟨u₀, ⟨α⟩⟩ := hEssSurj z₀
  have hp₁u₀ : p₂.app (op ⦋0⦌) (φ.app (op ⦋0⦌) u₀) = p₁.app (op ⦋0⦌) u₀ :=
    congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hφ) u₀
  let f₂ : (SSet.Truncated.HomotopyCategory.mk z₁ : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₀) :=
    edgeHomotopyClass eEdge ≫ α.inv
  obtain ⟨eα, heα⟩ := edge_of_homotopy_hom_lrrpe ((SSet.hoFunctor.map p₂).toFunctor.map α.inv)
  have heαEq : EdgeIsEquivalence eα := by
    apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
    rw [heα]
    infer_instance
  obtain ⟨sEdge, hsEdge⟩ := edge_of_homotopy_hom_lrrpe ((SSet.hoFunctor.map p₂).toFunctor.map f₂)
  have hsComp : edgeHomotopyClass (eEdge.map p₂) ≫ edgeHomotopyClass eα =
      edgeHomotopyClass sEdge := by
    rw [heα, hsEdge, ← hoFunctor_map_edgeHomotopyClass_lrrpe, ← Functor.map_comp]
  let csS := compStructOfHomotopyCompEq_lrrpe (eEdge.map p₂) eα sEdge hsComp
  have hsMarked : W.marked sEdge.edge := by
    rw [← csS.d₁]
    apply h23 csS.simplex
    · rw [csS.d₂]
      exact hWB e he
    · rw [csS.d₀]
      exact hEqW _ (edgeIsEquivalence_of_edge_eq_lrrpe heαEq rfl)
  obtain ⟨eLift, heLift_tgt, heLift_map⟩ := hOreLift u₀ sEdge.edge (sEdge.tgt_eq.trans hp₁u₀) hsMarked
  have heLiftWA : WA.marked eLift := hWA eLift (heLift_map ▸ hsMarked)
  let u₁ : E₁.obj _⦋0⦌ := E₁.obj.δ 1 eLift
  let eLiftEdge : SSet.Edge u₁ u₀ := ⟨eLift, rfl, heLift_tgt⟩
  let f₁ : (SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₁) : SSet.hoFunctor.obj E₂.obj) ⟶
      SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₀) :=
    edgeHomotopyClass (eLiftEdge.map φ)
  have hp₂u₁ : p₂.app (op ⦋0⦌) (φ.app (op ⦋0⦌) u₁) = p₂.app (op ⦋0⦌) z₁ := by
    have h1 : p₂.app (op ⦋0⦌) (φ.app (op ⦋0⦌) u₁) = p₁.app (op ⦋0⦌) u₁ :=
      congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hφ) u₁
    rw [h1]
    have hnat := NatTrans.naturality_apply p₁ (SimplexCategory.δ (1 : Fin 2)).op eLift
    change p₁.app (op ⦋0⦌) (E₁.obj.map (SimplexCategory.δ (1 : Fin 2)).op eLift) = _
    rw [hnat]
    change B.obj.δ 1 (p₁.app (op ⦋1⦌) eLift) = _
    rw [heLift_map]
    exact sEdge.src_eq
  let ιB : (SSet.hoFunctor.map p₂).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk z₁) ≅
      (SSet.hoFunctor.map p₂).toFunctor.obj
        (SSet.Truncated.HomotopyCategory.mk (φ.app (op ⦋0⦌) u₁)) :=
    eqToIso (congrArg SSet.Truncated.HomotopyCategory.mk hp₂u₁.symm)
  have hpf' : ιB.hom ≫ (SSet.hoFunctor.map p₂).toFunctor.map f₁ =
      (SSet.hoFunctor.map p₂).toFunctor.map f₂ := by
    have hmap : ((eLiftEdge.map φ).map p₂).edge = sEdge.edge := by
      change (φ ≫ p₂).app (op ⦋1⦌) eLift = sEdge.edge
      rw [hφ, heLift_map]
    rw [hoFunctor_map_edgeHomotopyClass_lrrpe, ← hsEdge]
    have hE := edgeHomotopyClass_eq_of_edge_eq_lrrpe ((eLiftEdge.map φ).map p₂) sEdge hp₂u₁ rfl hmap
    simpa [ιB, Category.assoc] using congrArg (ιB.hom ≫ ·) hE
  obtain ⟨γ, hγ⟩ := bicatEquiv_of_rightFibration_homotopy_unique_up_to_iso_left
    q p₂ r hr hrEq f₁ f₂ ιB hpf'
  have hG_eq : (SSet.hoFunctor.map G).toFunctor.map γ.hom ≫
      (SSet.hoFunctor.map G).toFunctor.map f₁ =
      (SSet.hoFunctor.map G).toFunctor.map (edgeHomotopyClass eEdge) ≫
      (SSet.hoFunctor.map G).toFunctor.map α.inv := by
    rw [← Functor.map_comp, hγ, Functor.map_comp]
  have hf₁G_iso : IsIso ((SSet.hoFunctor.map G).toFunctor.map f₁) := by
    rw [hoFunctor_map_edgeHomotopyClass_lrrpe]
    exact edgeIsEquivalence_of_edge_eq_lrrpe (hG eLift heLiftWA) rfl
  have heG_eq : (SSet.hoFunctor.map G).toFunctor.map (edgeHomotopyClass eEdge) =
      (SSet.hoFunctor.map G).toFunctor.map γ.hom ≫
      (SSet.hoFunctor.map G).toFunctor.map f₁ ≫
      (SSet.hoFunctor.map G).toFunctor.map α.hom := by
    rw [← Category.assoc, hG_eq, Category.assoc, ← (SSet.hoFunctor.map G).toFunctor.map_comp,
      Iso.inv_hom_id, (SSet.hoFunctor.map G).toFunctor.map_id, Category.comp_id]
  apply edgeIsEquivalence_of_isIso_edgeHomotopyClass_lrrpe
  rw [← hoFunctor_map_edgeHomotopyClass_lrrpe, heG_eq]
  infer_instance

/-- Unconditional marking reflection for `underSliceLeftRoofToRightPullback` at
`saturatedEdgeMarking ell` from essential surjectivity on `ho` and marked-edge source Ore
lifting. -/
theorem underSliceLeftRoofToRightPullback_saturated_reflectsMarking
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hEssSurj : ∀ z : (underSliceLeftRoofPullback ell x) _⦋0⦌,
      ∃ u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌,
        Nonempty ((SSet.hoFunctor.map
          (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)).toFunctor.obj
          (SSet.Truncated.HomotopyCategory.mk u) ≅
          SSet.Truncated.HomotopyCategory.mk z))
    (hOreLift : ∀ (u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌)
      (s : A.obj _⦋1⦌),
      A.obj.δ 1 s = (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) u →
      (saturatedEdgeMarking ell).marked s →
      ∃ eLift : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (underSliceLeftRoof A (saturatedEdgeMarking ell) x).δ 1 eLift = u ∧
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) eLift = s) :
    ∀ (Q : SSet.QCat.{u}) (G : underSliceLeftRoofPullback ell x ⟶ Q.obj),
      InvertsMarkedEdges
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫ G) →
      InvertsMarkedEdges
        (underSliceLeftRoofPullbackMarking ell (saturatedEdgeMarking ell) x) G := by
  let W := saturatedEdgeMarking ell
  have hp₁Iso : QCatIsofibration (underSliceLeftRoofRightEval A W x) :=
    underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x
  have hp₂Iso : QCatIsofibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
    qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have : SSet.InnerFibration (underSliceLeftRoofRightEval A W x) := hp₁Iso.innerFibration
  have : SSet.InnerFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
    hp₂Iso.innerFibration
  have : SSet.Quasicategory (underSliceLeftRoof A W x) :=
    SSet.quasicategory_of_innerFibration (underSliceLeftRoofRightEval A W x)
  have : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
  have : LeftFibration (pullback.fst ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    ⟨leftFibrations.pullback_fst _ _ LeftFibration.mem⟩
  exact reflectsMarking_of_leftFibration_equiv_and_essSurj_and_oreLift
    (E₁ := ⟨underSliceLeftRoof A W x, inferInstance⟩)
    (E₂ := ⟨underSliceLeftRoofPullback ell x, inferInstance⟩)
    (B := A)
    (underSliceLeftRoofRightEval A W x)
    (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (underSliceLeftRoofToRightPullback ell W (saturatedEdgeMarking_inverts ell) x)
    (pullback.lift_fst _ _ _)
    (pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
    (underSliceTargetPullbackToLeftRoofPullback ell x)
    (pullback.lift_fst _ _ _)
    (underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x)
    W
    (fun σ h2 h0 ↦ (saturatedEdgeMarking_twoOfThree ell σ).1 h2 h0)
    (fun e he ↦ he.map ell.hom)
    (underSliceLeftRoofMarking A W x)
    (underSliceLeftRoofPullbackMarking ell W x)
    (fun e he ↦ (underSliceLeftRoofMarking_iff_rightEval_saturated ell x e).2 he)
    (fun _ he ↦ he)
    hEssSurj hOreLift

/-- Dual unconditional marking reflection for `overSliceRightRoofToLeftPullback` at
`saturatedEdgeMarking ell` from essential surjectivity on `ho` and marked-edge target Ore
lifting. -/
theorem overSliceRightRoofToLeftPullback_saturated_reflectsMarking
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hEssSurj : ∀ z : (overSliceRightRoofPullback ell x) _⦋0⦌,
      ∃ u : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋0⦌,
        Nonempty ((SSet.hoFunctor.map
          (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)).toFunctor.obj
          (SSet.Truncated.HomotopyCategory.mk u) ≅
          SSet.Truncated.HomotopyCategory.mk z))
    (hOreLift : ∀ (u : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋0⦌)
      (s : A.obj _⦋1⦌),
      A.obj.δ 0 s = (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) u →
      (saturatedEdgeMarking ell).marked s →
      ∃ eLift : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (overSliceRightRoof A (saturatedEdgeMarking ell) x).δ 0 eLift = u ∧
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) eLift = s) :
    ∀ (Q : SSet.QCat.{u}) (G : overSliceRightRoofPullback ell x ⟶ Q.obj),
      InvertsMarkedEdges
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
        (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫ G) →
      InvertsMarkedEdges
        (overSliceRightRoofPullbackMarking ell (saturatedEdgeMarking ell) x) G := by
  let W := saturatedEdgeMarking ell
  have hp₁Iso : QCatIsofibration (overSliceRightRoofLeftEval A W x) :=
    overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x
  have hp₂Iso : QCatIsofibration (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
    qcatIsofibration_pullback_fst _ _
      (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have : SSet.InnerFibration (overSliceRightRoofLeftEval A W x) := hp₁Iso.innerFibration
  have : SSet.InnerFibration (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
    hp₂Iso.innerFibration
  have : SSet.Quasicategory (overSliceRightRoof A W x) :=
    SSet.quasicategory_of_innerFibration (overSliceRightRoofLeftEval A W x)
  have : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
  have : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
  have : RightFibration (pullback.fst ell.hom
      (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    ⟨rightFibrations.pullback_fst _ _ RightFibration.mem⟩
  exact reflectsMarking_of_rightFibration_equiv_and_essSurj_and_oreLift
    (E₁ := ⟨overSliceRightRoof A W x, inferInstance⟩)
    (E₂ := ⟨overSliceRightRoofPullback ell x, inferInstance⟩)
    (B := A)
    (overSliceRightRoofLeftEval A W x)
    (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (overSliceRightRoofToLeftPullback ell W (saturatedEdgeMarking_inverts ell) x)
    (pullback.lift_fst _ _ _)
    (pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
    (overSliceSourcePullbackToRightRoofPullback ell x)
    (pullback.lift_fst _ _ _)
    (overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence ell x)
    W
    (fun σ h2 h0 ↦ (saturatedEdgeMarking_twoOfThree ell σ).1 h2 h0)
    (fun e he ↦ he.map ell.hom)
    (overSliceRightRoofMarking A W x)
    (overSliceRightRoofPullbackMarking ell W x)
    (fun e he ↦ (overSliceRightRoofMarking_iff_leftEval_saturated ell x e).2 he)
    (fun _ he ↦ he)
    hEssSurj hOreLift

end UnconditionalMarkingReflection

/-! ## Section 4: Marked-`pStarProd` Fiberwise Localization Transfer & End-to-End `hSat` -/

section FiberwiseMarkedPStarProdTransferAndHSat

private def qcatIsoOfSSetIso_lrrpe {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (e : X ≅ Y) :
    (⟨X, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨Y, inferInstance⟩ where
  hom := ObjectProperty.homMk e.hom
  inv := ObjectProperty.homMk e.inv
  hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory e.hom_inv_id
  inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory e.inv_hom_id

private lemma isBicategoricalEquivalence_of_iso_lrrpe {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let (A B : SSet.QCat.{u}) : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

/-- Upgraded Cartesian fiberwise-to-total bicategorical equivalence for `pStarProdPrecompToMarked`:
requires Cartesian edges only in the **marked** dependent product `pStarProdMarkedProj W p₁ Q.obj`
(rather than in the unmarked ambient `pStarProdProj p₁ Q.obj`). -/
theorem pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_marked_cartesian
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking E₁)
    {p₁ : E₁ ⟶ B.obj} {p₂ : E₂ ⟶ B.obj}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.QCat.{u})
    [SSet.InnerFibration (pStarProdProj p₁ Q.obj)]
    [SSet.InnerFibration (pStarProdProj p₂ Q.obj)]
    (hW : ∀ (b : B.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
          (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])))
    (hcart : ∀ (e : B.obj _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.obj.δ 0 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCartesianEdge (pStarProdMarkedProj W p₁ Q.obj)
          ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecompToRelative
            (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
            (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
              (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
              (by rw [Category.assoc, hφ, pullback.condition]))
            Q.obj (hW b)) :
          internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
            relativeInternalHomQCat
              (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W) Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory _))) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.InnerFibration (pStarProdMarkedProj W p₁ Q.obj) :=
      pStarProdMarkedProj_innerFibration W p₁ Q.obj
    have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
    have : SSet.Quasicategory (pStarProdMarked W p₁ Q.obj : SSet.{u}) :=
      SSet.quasicategory_of_innerFibration (pStarProdMarkedProj W p₁ Q.obj)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (pStarProdPrecompToMarked W φ hφ Q.obj hW) :
        (⟨pStarProd p₂ Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(pStarProdMarked W p₁ Q.obj : SSet.{u}), inferInstance⟩) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdMarkedProj W p₁ Q.obj) :=
    pStarProdMarkedProj_innerFibration W p₁ Q.obj
  apply isBicategoricalEquivalence_of_fiberwise_cartesian
    (pStarProdProj p₂ Q.obj) (pStarProdMarkedProj W p₁ Q.obj)
    (pStarProdPrecompToMarked W φ hφ Q.obj hW)
    (pStarProdPrecompToMarked_proj W φ hφ Q.obj hW)
  · exact hcart
  · intro b
    have : SSet.InnerFibration (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)).flip
    have : SSet.InnerFibration
        (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)).flip
    have : SSet.Quasicategory (pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
    have : SSet.Quasicategory
        (pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b))
    let Wb := pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W
    have : SSet.Quasicategory (relativeInternalHom Wb Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory Wb
    let iso2 : (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
          SSet.QCat.{u}) ≅
        internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance :=
      qcatIsoOfSSetIso_lrrpe (pStarProdFiberIso p₂ Q.obj b)
    let iso1 : relativeInternalHomQCat Wb Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory Wb) ≅
        ⟨pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :=
      qcatIsoOfSSetIso_lrrpe (pStarProdMarkedFiberIso W p₁ Q.obj b).symm
    have hsq :
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecompToMarked W φ hφ Q.obj hW)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecompToMarked_proj, pullback.condition])) :
          (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
              SSet.QCat.{u}) ⟶
            ⟨pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩) =
        iso2.hom ≫
          (ObjectProperty.homMk
            (internalHomPrecompToRelative Wb
              (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
                (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
                (by rw [Category.assoc, hφ, pullback.condition]))
              Q.obj (hW b)) :
            internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
              relativeInternalHomQCat Wb Q.obj
                (relativeInternalHom_quasicategory_of_quasicategory Wb)) ≫
          iso1.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      dsimp only [iso1, iso2, qcatIsoOfSSetIso_lrrpe]
      change pullback.lift _ _ _ =
        (pStarProdFiberIso p₂ Q.obj b).hom ≫
          internalHomPrecompToRelative Wb _ Q.obj (hW b) ≫
            (pStarProdMarkedFiberIso W p₁ Q.obj b).inv
      rw [← Category.assoc (pStarProdFiberIso p₂ Q.obj b).hom, Iso.eq_comp_inv]
      apply (cancel_mono (relativeInternalHom Wb Q.obj).ι).1
      rw [Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι,
        Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι]
      dsimp only [pStarProdMarkedFiberIso, internalHomPrecompToRelative]
      rw [SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc]
      have hcomm_pb :
          pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecompToMarked W φ hφ Q.obj hW)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecompToMarked_proj, pullback.condition]) ≫
          pullback.lift
            (pullback.fst (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b) ≫
              (pStarProdMarked W p₁ Q.obj).ι)
            (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc]; exact pullback.condition) =
          pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecomp φ hφ Q.obj)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition]) := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            pStarProdPrecompToMarked, SSet.Subcomplex.lift_ι]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hcomm_pb]
      exact pStarProdFiberIso_natural φ hφ Q.obj b
    dsimp only
    rw [hsq]
    exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_lrrpe iso2)
      (IsBicategoricalEquivalence.comp (hfib b) (isBicategoricalEquivalence_of_iso_lrrpe iso1))

/-- Upgraded coCartesian fiberwise-to-total bicategorical equivalence for
`pStarProdPrecompToMarked`: requires coCartesian edges only in the **marked** dependent product
`pStarProdMarkedProj W p₁ Q.obj`. -/
theorem pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_marked_coCartesian
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking E₁)
    {p₁ : E₁ ⟶ B.obj} {p₂ : E₂ ⟶ B.obj}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.QCat.{u})
    [SSet.InnerFibration (pStarProdProj p₁ Q.obj)]
    [SSet.InnerFibration (pStarProdProj p₂ Q.obj)]
    (hW : ∀ (b : B.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
          (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])))
    (hcoCart : ∀ (e : B.obj _⦋1⦌) (x : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) x = B.obj.δ 1 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCoCartesianEdge (pStarProdMarkedProj W p₁ Q.obj)
          ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecompToRelative
            (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
            (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
              (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
              (by rw [Category.assoc, hφ, pullback.condition]))
            Q.obj (hW b)) :
          internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
            relativeInternalHomQCat
              (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W) Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory _))) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.InnerFibration (pStarProdMarkedProj W p₁ Q.obj) :=
      pStarProdMarkedProj_innerFibration W p₁ Q.obj
    have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
    have : SSet.Quasicategory (pStarProdMarked W p₁ Q.obj : SSet.{u}) :=
      SSet.quasicategory_of_innerFibration (pStarProdMarkedProj W p₁ Q.obj)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (pStarProdPrecompToMarked W φ hφ Q.obj hW) :
        (⟨pStarProd p₂ Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(pStarProdMarked W p₁ Q.obj : SSet.{u}), inferInstance⟩) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdMarkedProj W p₁ Q.obj) :=
    pStarProdMarkedProj_innerFibration W p₁ Q.obj
  apply isBicategoricalEquivalence_of_fiberwise_coCartesian
    (pStarProdProj p₂ Q.obj) (pStarProdMarkedProj W p₁ Q.obj)
    (pStarProdPrecompToMarked W φ hφ Q.obj hW)
    (pStarProdPrecompToMarked_proj W φ hφ Q.obj hW)
  · exact hcoCart
  · intro b
    have : SSet.InnerFibration (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)).flip
    have : SSet.InnerFibration
        (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)).flip
    have : SSet.Quasicategory (pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
    have : SSet.Quasicategory
        (pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b))
    let Wb := pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W
    have : SSet.Quasicategory (relativeInternalHom Wb Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory Wb
    let iso2 : (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
          SSet.QCat.{u}) ≅
        internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance :=
      qcatIsoOfSSetIso_lrrpe (pStarProdFiberIso p₂ Q.obj b)
    let iso1 : relativeInternalHomQCat Wb Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory Wb) ≅
        ⟨pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :=
      qcatIsoOfSSetIso_lrrpe (pStarProdMarkedFiberIso W p₁ Q.obj b).symm
    have hsq :
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecompToMarked W φ hφ Q.obj hW)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecompToMarked_proj, pullback.condition])) :
          (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
              SSet.QCat.{u}) ⟶
            ⟨pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩) =
        iso2.hom ≫
          (ObjectProperty.homMk
            (internalHomPrecompToRelative Wb
              (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
                (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
                (by rw [Category.assoc, hφ, pullback.condition]))
              Q.obj (hW b)) :
            internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
              relativeInternalHomQCat Wb Q.obj
                (relativeInternalHom_quasicategory_of_quasicategory Wb)) ≫
          iso1.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      dsimp only [iso1, iso2, qcatIsoOfSSetIso_lrrpe]
      change pullback.lift _ _ _ =
        (pStarProdFiberIso p₂ Q.obj b).hom ≫
          internalHomPrecompToRelative Wb _ Q.obj (hW b) ≫
            (pStarProdMarkedFiberIso W p₁ Q.obj b).inv
      rw [← Category.assoc (pStarProdFiberIso p₂ Q.obj b).hom, Iso.eq_comp_inv]
      apply (cancel_mono (relativeInternalHom Wb Q.obj).ι).1
      rw [Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι,
        Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι]
      dsimp only [pStarProdMarkedFiberIso, internalHomPrecompToRelative]
      rw [SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc]
      have hcomm_pb :
          pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecompToMarked W φ hφ Q.obj hW)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecompToMarked_proj, pullback.condition]) ≫
          pullback.lift
            (pullback.fst (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b) ≫
              (pStarProdMarked W p₁ Q.obj).ι)
            (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc]; exact pullback.condition) =
          pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecomp φ hφ Q.obj)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition]) := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            pStarProdPrecompToMarked, SSet.Subcomplex.lift_ι]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hcomm_pb]
      exact pStarProdFiberIso_natural φ hφ Q.obj b
    dsimp only
    rw [hsq]
    exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_lrrpe iso2)
      (IsBicategoricalEquivalence.comp (hfib b) (isBicategoricalEquivalence_of_iso_lrrpe iso1))

/-- **Upgraded fiberwise-to-total localization transfer (marked-Cartesian case)**:
same as `mappingLocalization_of_fiberwise_pStarProdMarked_cartesian`, except Cartesian edges are
required only in `vfMarkedPStarProdProj W p₁ Q.obj` rather than in `pStarProdProj p₁ Q.obj`. -/
theorem mappingLocalization_of_fiberwise_vfMarkedPStarProd_cartesian
    {E₁ E₂ B : SSet.QCat.{u}} {p₁ : E₁.obj ⟶ B.obj} {p₂ : E₂.obj ⟶ B.obj}
    (hp₁ : QCatIsofibration p₁) (hp₂ : QCatIsofibration p₂)
    (φ : E₁ ⟶ E₂) (hφ : φ.hom ≫ p₂ = p₁) (W : EdgeMarking E₁.obj)
    (hInv : InvertsMarkedEdges (vfStrictVerticalEdgeMarking p₁ W) φ.hom)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration (pStarProdProj p₁ Q.obj) ∧
      SSet.InnerFibration (pStarProdProj p₂ Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u}, IsJRepleteFiberwiseMarking W p₁ Q.obj)
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₁ hp₁).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₂ hp₂).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
            (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ.hom)
            (by rw [Category.assoc, hφ, pullback.condition])) :
          (⟨pullback (endpointVertex B.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex B.obj b) p₂, inferInstance⟩))
    (hcart : ∀ (Q : SSet.QCat.{u}) (e : B.obj _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.obj.δ 0 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCartesianEdge (vfMarkedPStarProdProj W p₁ Q.obj)
          ((pStarProdPrecompToMarked W φ.hom hφ Q.obj (fun b ↦ (hfib b).1)).app (op ⦋1⦌) u)) :
    MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ := by
  have : SSet.Quasicategory E₁.obj := E₁.property
  have : SSet.Quasicategory E₂.obj := E₂.property
  have : SSet.Quasicategory B.obj := B.property
  apply vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence
    φ hφ W hInv
    (fun Q ↦ ⟨(hInner Q).2, vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1⟩)
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdProj p₁ Q.obj) := (hInner Q).1
  have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := (hInner Q).2
  have : SSet.InnerFibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1
  have : SSet.Quasicategory (pStarProd p₁ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₁ Q.obj)
  have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
  have : SSet.Quasicategory (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (vfMarkedPStarProdProj W p₁ Q.obj)
  have hIso1 : QCatIsofibration (pStarProdProj p₁ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₁ hp₁ Q (hInner Q).1
  have hIso2 : QCatIsofibration (pStarProdProj p₂ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₂ hp₂ Q (hInner Q).2
  have hIsoM : QCatIsofibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_qcatIsofibration W p₁ Q.obj hIso1 (hRep Q)
  let hW := fun b ↦ (hfib b).1
  refine ⟨pStarProdPrecompToMarked W φ.hom hφ Q.obj hW, ?_, ?_, ?_, ?_⟩
  · exact SSet.Subcomplex.lift_ι _ _
  · exact qcatIsofibration_ihom_map
      (X := ⟨pStarProd p₂ Q.obj, inferInstance⟩) (Y := B)
      (pStarProdProj p₂ Q.obj) hIso2 B.obj
  · exact qcatIsofibration_ihom_map
      (X := ⟨vfMarkedPStarProd W p₁ Q.obj, inferInstance⟩) (Y := B)
      (vfMarkedPStarProdProj W p₁ Q.obj) hIsoM B.obj
  · exact pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_marked_cartesian
      W φ.hom hφ Q hW (hcart Q)
      (fun b ↦ mappingLocalization_canonical_isBicategoricalEquivalence (hfib b) Q)

/-- **Upgraded fiberwise-to-total localization transfer (marked-coCartesian case)**:
same as `mappingLocalization_of_fiberwise_pStarProdMarked_coCartesian`, except coCartesian edges
are required only in `vfMarkedPStarProdProj W p₁ Q.obj` rather than in `pStarProdProj p₁ Q.obj`. -/
theorem mappingLocalization_of_fiberwise_vfMarkedPStarProd_coCartesian
    {E₁ E₂ B : SSet.QCat.{u}} {p₁ : E₁.obj ⟶ B.obj} {p₂ : E₂.obj ⟶ B.obj}
    (hp₁ : QCatIsofibration p₁) (hp₂ : QCatIsofibration p₂)
    (φ : E₁ ⟶ E₂) (hφ : φ.hom ≫ p₂ = p₁) (W : EdgeMarking E₁.obj)
    (hInv : InvertsMarkedEdges (vfStrictVerticalEdgeMarking p₁ W) φ.hom)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration (pStarProdProj p₁ Q.obj) ∧
      SSet.InnerFibration (pStarProdProj p₂ Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u}, IsJRepleteFiberwiseMarking W p₁ Q.obj)
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₁ hp₁).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₂ hp₂).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
            (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ.hom)
            (by rw [Category.assoc, hφ, pullback.condition])) :
          (⟨pullback (endpointVertex B.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex B.obj b) p₂, inferInstance⟩))
    (hcoCart : ∀ (Q : SSet.QCat.{u}) (e : B.obj _⦋1⦌) (x : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) x = B.obj.δ 1 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCoCartesianEdge (vfMarkedPStarProdProj W p₁ Q.obj)
          ((pStarProdPrecompToMarked W φ.hom hφ Q.obj (fun b ↦ (hfib b).1)).app (op ⦋1⦌) u)) :
    MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ := by
  have : SSet.Quasicategory E₁.obj := E₁.property
  have : SSet.Quasicategory E₂.obj := E₂.property
  have : SSet.Quasicategory B.obj := B.property
  apply vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence
    φ hφ W hInv
    (fun Q ↦ ⟨(hInner Q).2, vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1⟩)
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdProj p₁ Q.obj) := (hInner Q).1
  have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := (hInner Q).2
  have : SSet.InnerFibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1
  have : SSet.Quasicategory (pStarProd p₁ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₁ Q.obj)
  have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
  have : SSet.Quasicategory (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (vfMarkedPStarProdProj W p₁ Q.obj)
  have hIso1 : QCatIsofibration (pStarProdProj p₁ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₁ hp₁ Q (hInner Q).1
  have hIso2 : QCatIsofibration (pStarProdProj p₂ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₂ hp₂ Q (hInner Q).2
  have hIsoM : QCatIsofibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_qcatIsofibration W p₁ Q.obj hIso1 (hRep Q)
  let hW := fun b ↦ (hfib b).1
  refine ⟨pStarProdPrecompToMarked W φ.hom hφ Q.obj hW, ?_, ?_, ?_, ?_⟩
  · exact SSet.Subcomplex.lift_ι _ _
  · exact qcatIsofibration_ihom_map
      (X := ⟨pStarProd p₂ Q.obj, inferInstance⟩) (Y := B)
      (pStarProdProj p₂ Q.obj) hIso2 B.obj
  · exact qcatIsofibration_ihom_map
      (X := ⟨vfMarkedPStarProd W p₁ Q.obj, inferInstance⟩) (Y := B)
      (vfMarkedPStarProdProj W p₁ Q.obj) hIsoM B.obj
  · exact pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_marked_coCartesian
      W φ.hom hφ Q hW (hcoCart Q)
      (fun b ↦ mappingLocalization_canonical_isBicategoricalEquivalence (hfib b) Q)

/-- **End-to-end `hSat` localization equivalence (under-slice)**:
`underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell) _ x` is an
`IsWLocalizationEquivalence` from `(underSliceLeftRoof A (saturatedEdgeMarking ell) x,
underSliceLeftRoofMarking)` to `(underSliceLeftRoofPullback ell x,
underSliceLeftRoofPullbackMarking)` whenever the fiberwise localization transfer hypotheses
and marking-reflection Ore hypotheses hold over `A`. -/
theorem underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration
        (pStarProdProj (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u},
      IsJRepleteFiberwiseMarking
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj)
    (hfib : ∀ (b : A.obj _⦋0⦌),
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
            ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩))
    (hcart : ∀ (Q : SSet.QCat.{u}) (e : A.obj _⦋1⦌)
      (y : (pStarProd
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
        Q.obj) _⦋0⦌),
      (pStarProdProj
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
        Q.obj).app (op ⦋0⦌) y = A.obj.δ 0 e →
      ∃ u : (pStarProd
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
        Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCartesianEdge
          (vfMarkedPStarProdProj
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj)
          ((pStarProdPrecompToMarked
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj (fun b ↦ (hfib b).1)).app (op ⦋1⦌) u))
    (hEssSurj : ∀ z : (underSliceLeftRoofPullback ell x) _⦋0⦌,
      ∃ u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌,
        Nonempty ((SSet.hoFunctor.map
          (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)).toFunctor.obj
          (SSet.Truncated.HomotopyCategory.mk u) ≅
          SSet.Truncated.HomotopyCategory.mk z))
    (hOreLift : ∀ (u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌)
      (s : A.obj _⦋1⦌),
      A.obj.δ 1 s = (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) u →
      (saturatedEdgeMarking ell).marked s →
      ∃ eLift : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (underSliceLeftRoof A (saturatedEdgeMarking ell) x).δ 1 eLift = u ∧
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) eLift = s) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
      (underSliceLeftRoofPullbackMarking ell (saturatedEdgeMarking ell) x)
      (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x)
      (underSliceLeftRoofToRightPullback_preservesMarking ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x) := by
  let W := saturatedEdgeMarking ell
  let p₁ := underSliceLeftRoofRightEval A W x
  let p₂ := pullback.fst ell.hom
    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  have hp₁Iso : QCatIsofibration p₁ :=
    underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x
  have hp₂Iso : QCatIsofibration p₂ :=
    qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have : SSet.InnerFibration p₁ := hp₁Iso.innerFibration
  have : SSet.InnerFibration p₂ := hp₂Iso.innerFibration
  have : SSet.Quasicategory (underSliceLeftRoof A W x) :=
    SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration p₂
  have : LeftFibration (pullback.fst ell.hom
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    ⟨leftFibrations.pullback_fst _ _ LeftFibration.mem⟩
  let E₁ : SSet.QCat.{u} := ⟨underSliceLeftRoof A W x, inferInstance⟩
  let E₂ : SSet.QCat.{u} := ⟨underSliceLeftRoofPullback ell x, inferInstance⟩
  let φ : E₁ ⟶ E₂ := ObjectProperty.homMk
    (underSliceLeftRoofToRightPullback ell W (saturatedEdgeMarking_inverts ell) x)
  have hφ : φ.hom ≫ p₂ = p₁ := pullback.lift_fst _ _ _
  have hInv : InvertsMarkedEdges
      (vfStrictVerticalEdgeMarking p₁ (underSliceLeftRoofMarking A W x)) φ.hom := by
    intro e he
    rcases he with ⟨⟨b, hb⟩, _⟩
    apply bicatEquiv_of_leftFibration_reflects_equiv
      (pullback.fst ell.hom (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)))
      p₂ (underSliceTargetPullbackToLeftRoofPullback ell x) (pullback.lift_fst _ _ _)
      (underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x)
    have hEq : (((SSet.Edge.mk' e).map φ.hom).map p₂).edge = (SSet.Edge.id b).edge := by
      change (φ.hom ≫ p₂).app (op ⦋1⦌) e = A.obj.σ (0 : Fin 1) b
      rw [hφ]
      exact hb
    exact edgeIsEquivalence_of_edge_eq_lrrpe ((equivEdgeMarking A.obj).id_marked b) hEq.symm
  have hLoc : MappingQuasicategoryLocalizationProperty
      (vfStrictVerticalEdgeMarking p₁ (underSliceLeftRoofMarking A W x)) φ :=
    mappingLocalization_of_fiberwise_vfMarkedPStarProd_cartesian
      hp₁Iso hp₂Iso φ hφ (underSliceLeftRoofMarking A W x) hInv hInner hRep hfib hcart
  exact isWLocalizationEquivalence_of_mappingLocalization_and_reflect
    (W₀ := vfStrictVerticalEdgeMarking p₁ (underSliceLeftRoofMarking A W x))
    (WA := underSliceLeftRoofMarking A W x)
    (WB := underSliceLeftRoofPullbackMarking ell W x)
    (ell := φ)
    (fun _ he ↦ he.2)
    (underSliceLeftRoofToRightPullback_preservesMarking ell W (saturatedEdgeMarking_inverts ell) x)
    hLoc
    (underSliceLeftRoofToRightPullback_saturated_reflectsMarking ell x hEssSurj hOreLift)

/-- **End-to-end `hSat` localization equivalence (dual over-slice)**:
`overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell) _ x` is an
`IsWLocalizationEquivalence` from `(overSliceRightRoof A (saturatedEdgeMarking ell) x,
overSliceRightRoofMarking)` to `(overSliceRightRoofPullback ell x,
overSliceRightRoofPullbackMarking)` whenever the dual fiberwise localization transfer hypotheses
and marking-reflection Ore hypotheses hold over `A`. -/
theorem overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration
        (pStarProdProj (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u},
      IsJRepleteFiberwiseMarking
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj)
    (hfib : ∀ (b : A.obj _⦋0⦌),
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
            ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩))
    (hcoCart : ∀ (Q : SSet.QCat.{u}) (e : A.obj _⦋1⦌)
      (y : (pStarProd
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
        Q.obj) _⦋0⦌),
      (pStarProdProj
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
        Q.obj).app (op ⦋0⦌) y = A.obj.δ 1 e →
      ∃ u : (pStarProd
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
        Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = y ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (vfMarkedPStarProdProj
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj)
          ((pStarProdPrecompToMarked
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj (fun b ↦ (hfib b).1)).app (op ⦋1⦌) u))
    (hEssSurj : ∀ z : (overSliceRightRoofPullback ell x) _⦋0⦌,
      ∃ u : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋0⦌,
        Nonempty ((SSet.hoFunctor.map
          (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)).toFunctor.obj
          (SSet.Truncated.HomotopyCategory.mk u) ≅
          SSet.Truncated.HomotopyCategory.mk z))
    (hOreLift : ∀ (u : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋0⦌)
      (s : A.obj _⦋1⦌),
      A.obj.δ 0 s = (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) u →
      (saturatedEdgeMarking ell).marked s →
      ∃ eLift : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (overSliceRightRoof A (saturatedEdgeMarking ell) x).δ 0 eLift = u ∧
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) eLift = s) :
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
      (overSliceRightRoofPullbackMarking ell (saturatedEdgeMarking ell) x)
      (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x)
      (overSliceRightRoofToLeftPullback_preservesMarking ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x) := by
  let W := saturatedEdgeMarking ell
  let p₁ := overSliceRightRoofLeftEval A W x
  let p₂ := pullback.fst ell.hom
    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  have hp₁Iso : QCatIsofibration p₁ :=
    overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x
  have hp₂Iso : QCatIsofibration p₂ :=
    qcatIsofibration_pullback_fst _ _
      (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x))
  have : SSet.InnerFibration p₁ := hp₁Iso.innerFibration
  have : SSet.InnerFibration p₂ := hp₂Iso.innerFibration
  have : SSet.Quasicategory (overSliceRightRoof A W x) :=
    SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration p₂
  have : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
  have : RightFibration (pullback.fst ell.hom
      (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    ⟨rightFibrations.pullback_fst _ _ RightFibration.mem⟩
  let E₁ : SSet.QCat.{u} := ⟨overSliceRightRoof A W x, inferInstance⟩
  let E₂ : SSet.QCat.{u} := ⟨overSliceRightRoofPullback ell x, inferInstance⟩
  let φ : E₁ ⟶ E₂ := ObjectProperty.homMk
    (overSliceRightRoofToLeftPullback ell W (saturatedEdgeMarking_inverts ell) x)
  have hφ : φ.hom ≫ p₂ = p₁ := pullback.lift_fst _ _ _
  have hInv : InvertsMarkedEdges
      (vfStrictVerticalEdgeMarking p₁ (overSliceRightRoofMarking A W x)) φ.hom := by
    intro e he
    rcases he with ⟨⟨b, hb⟩, _⟩
    apply bicatEquiv_of_rightFibration_reflects_equiv
      (pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
      p₂ (overSliceSourcePullbackToRightRoofPullback ell x) (pullback.lift_fst _ _ _)
      (overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence ell x)
    have hEq : (((SSet.Edge.mk' e).map φ.hom).map p₂).edge = (SSet.Edge.id b).edge := by
      change (φ.hom ≫ p₂).app (op ⦋1⦌) e = A.obj.σ (0 : Fin 1) b
      rw [hφ]
      exact hb
    exact edgeIsEquivalence_of_edge_eq_lrrpe ((equivEdgeMarking A.obj).id_marked b) hEq.symm
  have hLoc : MappingQuasicategoryLocalizationProperty
      (vfStrictVerticalEdgeMarking p₁ (overSliceRightRoofMarking A W x)) φ :=
    mappingLocalization_of_fiberwise_vfMarkedPStarProd_coCartesian
      hp₁Iso hp₂Iso φ hφ (overSliceRightRoofMarking A W x) hInv hInner hRep hfib hcoCart
  exact isWLocalizationEquivalence_of_mappingLocalization_and_reflect
    (W₀ := vfStrictVerticalEdgeMarking p₁ (overSliceRightRoofMarking A W x))
    (WA := overSliceRightRoofMarking A W x)
    (WB := overSliceRightRoofPullbackMarking ell W x)
    (ell := φ)
    (fun _ he ↦ he.2)
    (overSliceRightRoofToLeftPullback_preservesMarking ell W (saturatedEdgeMarking_inverts ell) x)
    hLoc
    (overSliceRightRoofToLeftPullback_saturated_reflectsMarking ell x hEssSurj hOreLift)

end FiberwiseMarkedPStarProdTransferAndHSat

end LeftRoofRightPullbackEquiv
end Infinity
end LeanLCAExactChallenge
