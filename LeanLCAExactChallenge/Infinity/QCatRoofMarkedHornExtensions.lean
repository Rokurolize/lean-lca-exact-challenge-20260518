/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanLCAExactChallenge.Infinity.QCatMarkedHornExtensions

/-!
# Marked Outer-Horn Extensions for Left/Right Fibrations and Roof Projections

This module unconditionally proves the marked outer-horn extension hypotheses (`hext₂`) for
dependent-product projections `pStarProdProj p Q.obj` whenever `p : E ⟶ B` is a `LeftFibration`
(right outer horn `Λ[n + 2, n + 2]`) or a `RightFibration` (left outer horn `Λ[n + 2, 0]`), and
instantiates them for `underSliceLeftRoofRightEval`, `overSliceRightRoofLeftEval`, and their
pullbacks along any functor `ell : A ⟶ L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity
namespace RoofMarkedHornExtensions

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed HomotopicalAlgebra
open Opposite Simplicial MarkedCartesianLifts MarkedHornExtensions
open UnderSliceLocalization UnderSliceLeftRoofFibration FiberwisePStarProd
open VerticalFiberClosure FiberwiseLocalizationTransfer LeftRoofRightPullbackEquiv
open scoped MonoidalCategory MonoidalClosed

local instance rmheQCatQuasicategory (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: Isofibration vertex lifting, fiber equivalences, and right-fibration lifting -/

section Helpers

/-- Base change of a `LeftFibration` along any morphism (`pullback.fst`). -/
instance leftFibration_pullback_fst {A B E : SSet.{u}} (f : A ⟶ B) (p : E ⟶ B)
    [LeftFibration p] : LeftFibration (pullback.fst f p) :=
  ⟨leftFibrations.pullback_fst f p LeftFibration.mem⟩

/-- Base change of a `RightFibration` along any morphism (`pullback.fst`). -/
instance rightFibration_pullback_fst {A B E : SSet.{u}} (f : A ⟶ B) (p : E ⟶ B)
    [RightFibration p] : RightFibration (pullback.fst f p) :=
  ⟨rightFibrations.pullback_fst f p RightFibration.mem⟩

/-- Forward vertex lifting along a `QCatIsofibration`: if `p x` is connected to `y` by an
equivalence edge `e : p x ⟶ y`, then `y` lifts to a vertex of `E`. -/
theorem exists_vertex_lift_of_qcatIsofibration_of_edgeIsEquivalence_source
    {E B : SSet.{u}} {p : E ⟶ B} (hp : QCatIsofibration p) [SSet.Quasicategory B]
    (x : E _⦋0⦌) (y : B _⦋0⦌) (e : SSet.Edge (p.app (op ⦋0⦌) x) y)
    (he : EdgeIsEquivalence e) :
    ∃ x' : E _⦋0⦌, p.app (op ⦋0⦌) x' = y := by
  obtain ⟨J, _, hJ0, hJ1⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence e he
  have hsq : CommSq (SSet.yonedaEquiv.symm x) equivalenceIntervalZeroInclusion.{u} p J := by
    refine ⟨?_⟩
    rw [hJ0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p := hp.liftEquivInterval
  let L : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E := hsq.lift
  refine ⟨SSet.yonedaEquiv (equivalenceIntervalOneInclusion.{u} ≫ L), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hsq.fac_right, hJ1, Equiv.apply_symm_apply]

/-- The swap automorphism on `nerve EquivalenceInterval` exchanging vertices `0` and `1`. -/
private def equivalenceIntervalSwap :
    CategoryTheory.nerve EquivalenceInterval.{u} ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
  CategoryTheory.nerveMap (equivalenceIntervalFunctorOfIso (inv equivalenceIntervalForward.{u}))

private lemma equivalenceIntervalZero_comp_swap :
    equivalenceIntervalZeroInclusion.{u} ≫ equivalenceIntervalSwap.{u} =
      equivalenceIntervalOneInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  dsimp only [equivalenceIntervalZeroInclusion, equivalenceIntervalOneInclusion,
    equivalenceIntervalSwap]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ComposableArrows.ext
  · intro i _; rfl
  · intro i; fin_cases i; rfl

private lemma equivalenceIntervalOne_comp_swap :
    equivalenceIntervalOneInclusion.{u} ≫ equivalenceIntervalSwap.{u} =
      equivalenceIntervalZeroInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  dsimp only [equivalenceIntervalZeroInclusion, equivalenceIntervalOneInclusion,
    equivalenceIntervalSwap]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ComposableArrows.ext
  · intro i _; rfl
  · intro i; fin_cases i; rfl

/-- Backward vertex lifting along a `QCatIsofibration`: if `y` is connected to `p x` by an
equivalence edge `e : y ⟶ p x`, then `y` lifts to a vertex of `E`. -/
theorem exists_vertex_lift_of_qcatIsofibration_of_edgeIsEquivalence_target
    {E B : SSet.{u}} {p : E ⟶ B} (hp : QCatIsofibration p) [SSet.Quasicategory B]
    (x : E _⦋0⦌) (y : B _⦋0⦌) (e : SSet.Edge y (p.app (op ⦋0⦌) x))
    (he : EdgeIsEquivalence e) :
    ∃ x' : E _⦋0⦌, p.app (op ⦋0⦌) x' = y := by
  obtain ⟨J, _, hJ0, hJ1⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence e he
  let J' : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ B :=
    equivalenceIntervalSwap.{u} ≫ J
  have hJ'0 : equivalenceIntervalZeroInclusion.{u} ≫ J' =
      SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x) := by
    dsimp only [J']
    rw [← Category.assoc, equivalenceIntervalZero_comp_swap, hJ1]
  have hJ'1 : equivalenceIntervalOneInclusion.{u} ≫ J' = SSet.yonedaEquiv.symm y := by
    dsimp only [J']
    rw [← Category.assoc, equivalenceIntervalOne_comp_swap, hJ0]
  have hsq : CommSq (SSet.yonedaEquiv.symm x) equivalenceIntervalZeroInclusion.{u} p J' := by
    refine ⟨?_⟩
    rw [hJ'0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p := hp.liftEquivInterval
  let L : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E := hsq.lift
  refine ⟨SSet.yonedaEquiv (equivalenceIntervalOneInclusion.{u} ≫ L), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hsq.fac_right, hJ'1, Equiv.apply_symm_apply]

/-- Every edge in `Δ[0]` is an equivalence edge. -/
private lemma edgeIsEquivalence_deltaZero
    {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e := by
  have hxy : x = y := by
    apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  subst hxy
  have hid : e = SSet.Edge.id x := by
    apply SSet.Edge.ext
    apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  rw [hid]
  change IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id x).toTruncated)
  have htr : (SSet.Edge.id x).toTruncated =
      SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj (Δ[0] : SSet.{u})) x := rfl
  rw [htr, SSet.Truncated.HomotopyCategory.homMk_id]
  infer_instance

/-- Every edge in the total space of a `LeftFibration` over `Δ[0]` is an equivalence edge. -/
private lemma edgeIsEquivalence_of_leftFibration_to_deltaZero
    {F : SSet.{u}} (q : F ⟶ (Δ[0] : SSet.{u})) [LeftFibration q]
    {x y : F _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e :=
  LeftFibration.edgeIsEquivalence_of_map q e (edgeIsEquivalence_deltaZero (e.map q))

/-- Every edge in the total space of a `RightFibration` over `Δ[0]` is an equivalence edge. -/
private lemma edgeIsEquivalence_of_rightFibration_to_deltaZero
    {F : SSet.{u}} (q : F ⟶ (Δ[0] : SSet.{u})) [RightFibration q]
    {x y : F _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e :=
  RightFibration.edgeIsEquivalence_of_map q e (edgeIsEquivalence_deltaZero (e.map q))

/-- Simplicial reversal distributes over the cartesian tensor product in `SSet`. -/
private def tensorOpIsoLocal (X Y : SSet.{u}) :
    SSet.opFunctor.obj (X ⊗ Y) ≅ SSet.opFunctor.obj X ⊗ SSet.opFunctor.obj Y where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        (SSet.opObjEquiv.symm (SSet.opObjEquiv p).1, SSet.opObjEquiv.symm (SSet.opObjEquiv p).2)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro p; rfl }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.opObjEquiv.symm (SSet.opObjEquiv p.1, SSet.opObjEquiv p.2)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro p; rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl

/-- Any `RightFibration` has the right lifting property against `A ◁ δ 0 : A ⊗ Δ[0] ⟶ A ⊗ Δ[1]`. -/
private lemma whiskerLeft_deltaZero_hasLiftingProperty_of_rightFibration
    (A : SSet.{u}) {E B : SSet.{u}} (q : E ⟶ B) [RightFibration q] :
    HasLiftingProperty (A ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) q := by
  have hδop : SSet.opFunctor.map (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      (SSet.stdSimplex.opIso.{u} ⦋1⦌).hom =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom ≫
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    apply (cancel_epi (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv).1
    rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl
  let eArrow : Arrow.mk (SSet.opFunctor.map
      (A ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) ≅
      Arrow.mk (SSet.opFunctor.obj A ◁
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    Arrow.isoMk
      (tensorOpIsoLocal A (Δ[0] : SSet.{u}) ≪≫
        MonoidalCategory.whiskerLeftIso (SSet.opFunctor.obj A) (SSet.stdSimplex.opIso.{u} ⦋0⦌))
      (tensorOpIsoLocal A (Δ[1] : SSet.{u}) ≪≫
        MonoidalCategory.whiskerLeftIso (SSet.opFunctor.obj A) (SSet.stdSimplex.opIso.{u} ⦋1⦌))
      (by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
        apply Prod.ext
        · rfl
        · have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hδop U)
            (SSet.opObjEquiv.symm (SSet.opObjEquiv p).2)
          exact hpt.symm)
  have hanod : leftAnodyneExtensions
      (SSet.opFunctor.obj A ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    leftAnodyneExtensions_whiskerLeft (SSet.opFunctor.obj A) deltaOne_mem_leftAnodyneExtensions
  have hliftOp0 : HasLiftingProperty
      (SSet.opFunctor.obj A ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      (SSet.opFunctor.map q) :=
    leftAnodyneExtensions_hasLiftingProperty hanod
  have hliftOp : HasLiftingProperty
      (SSet.opFunctor.map (A ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])))
      (SSet.opFunctor.map q) :=
    (HasLiftingProperty.iff_of_arrow_iso_left eArrow (SSet.opFunctor.map q)).2 hliftOp0
  constructor
  intro f g sq
  have sqOp : CommSq (SSet.opFunctor.map f)
      (SSet.opFunctor.map (A ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])))
      (SSet.opFunctor.map q) (SSet.opFunctor.map g) :=
    ⟨by rw [← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp, sq.w]⟩
  have : HasLiftingProperty
      (SSet.opFunctor.map (A ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])))
      (SSet.opFunctor.map q) := hliftOp
  refine ⟨⟨{
    l := SSet.opFunctor.preimage sqOp.lift
    fac_left := by
      apply SSet.opFunctor.map_injective
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_preimage]
      exact sqOp.fac_left
    fac_right := by
      apply SSet.opFunctor.map_injective
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_preimage]
      exact sqOp.fac_right
  }⟩⟩

/-- Currying a homotopy `η : K ⊗ Δ[1] ⟶ Q` yields a `1`-simplex in `(ihom K).obj Q` whose
endpoints are the curried `t = 0` and `t = 1` slices and whose evaluation at any vertex `v` is
the `1`-simplex `η(σ₀ v, id)`. -/
private lemma curried_homotopy_endpoints_and_eval
    {K Q : SSet.{u}} (η : K ⊗ (Δ[1] : SSet.{u}) ⟶ Q) :
    let eMap : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q :=
      MonoidalClosed.curry η
    let e : ((ihom K).obj Q) _⦋1⦌ := SSet.yonedaEquiv eMap
    let slice0 : K ⟶ K ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 K)
        (SSet.stdSimplex.isTerminalObj₀.from K ≫
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
    let slice1 : K ⟶ K ⊗ (Δ[1] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 K)
        (SSet.stdSimplex.isTerminalObj₀.from K ≫
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
    internalHomVertexMap K Q (((ihom K).obj Q).δ (1 : Fin 2) e) = slice0 ≫ η ∧
    internalHomVertexMap K Q (((ihom K).obj Q).δ (0 : Fin 2) e) = slice1 ≫ η ∧
    ∀ v : K _⦋0⦌,
      (internalHomEvaluationAtVertex K Q v).app (op ⦋1⦌) e =
        η.app (op ⦋1⦌) (K.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  intro eMap e slice0 slice1
  refine ⟨?_, ?_, ?_⟩
  · have hδ1 : SSet.yonedaEquiv.symm (((ihom K).obj Q).δ (1 : Fin 2) e) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ eMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      have hnat := NatTrans.naturality_apply eMap (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      change ((ihom K).obj Q).map (SimplexCategory.δ (1 : Fin 2)).op
          (eMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        eMap.app (op ⦋0⦌) ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      rw [← hstd, hnat]
    have hunit : (SSet.unitHomEquiv ((ihom K).obj Q)).symm (((ihom K).obj Q).δ (1 : Fin 2) e) =
        SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
          SSet.stdSimplex.δ (1 : Fin 2) ≫ eMap := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      have h := congrArg SSet.yonedaEquiv hδ1
      rw [Equiv.apply_symm_apply] at h
      refine h.trans ?_
      change (SSet.stdSimplex.δ (1 : Fin 2) ≫ eMap).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        (SSet.stdSimplex.δ (1 : Fin 2) ≫ eMap).app (op ⦋0⦌)
          ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit)
      congr 1
      apply SSet.stdSimplex.ext; intro j; exact Fin.eq_zero _
    unfold internalHomVertexMap
    rw [hunit]
    unfold MonoidalClosed.uncurry'
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k
    have hconst : (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.stdSimplex.δ (1 : Fin 2)).app U ((ρ_ K).inv.app U k).2 =
        (SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (1 : Fin 2)).app U k := by
      apply SSet.stdSimplex.ext; intro j; rfl
    change η.app U (k, (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.stdSimplex.δ (1 : Fin 2)).app U ((ρ_ K).inv.app U k).2) =
      η.app U (k, (SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (1 : Fin 2)).app U k)
    rw [hconst]
  · have hδ0 : SSet.yonedaEquiv.symm (((ihom K).obj Q).δ (0 : Fin 2) e) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ eMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      have hnat := NatTrans.naturality_apply eMap (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      change ((ihom K).obj Q).map (SimplexCategory.δ (0 : Fin 2)).op
          (eMap.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        eMap.app (op ⦋0⦌) ((SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      rw [← hstd, hnat]
    have hunit : (SSet.unitHomEquiv ((ihom K).obj Q)).symm (((ihom K).obj Q).δ (0 : Fin 2) e) =
        SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
          SSet.stdSimplex.δ (0 : Fin 2) ≫ eMap := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      have h := congrArg SSet.yonedaEquiv hδ0
      rw [Equiv.apply_symm_apply] at h
      refine h.trans ?_
      change (SSet.stdSimplex.δ (0 : Fin 2) ≫ eMap).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ eMap).app (op ⦋0⦌)
          ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋0⦌) PUnit.unit)
      congr 1
      apply SSet.stdSimplex.ext; intro j; exact Fin.eq_zero _
    unfold internalHomVertexMap
    rw [hunit]
    unfold MonoidalClosed.uncurry'
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k
    have hconst : (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.stdSimplex.δ (0 : Fin 2)).app U ((ρ_ K).inv.app U k).2 =
        (SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (0 : Fin 2)).app U k := by
      apply SSet.stdSimplex.ext; intro j; rfl
    change η.app U (k, (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.stdSimplex.δ (0 : Fin 2)).app U ((ρ_ K).inv.app U k).2) =
      η.app U (k, (SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (0 : Fin 2)).app U k)
    rw [hconst]
  · intro v
    have hev : eMap ≫ internalHomEvaluationAtVertex K Q v =
        CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm v)
          (𝟙 (Δ[1] : SSet.{u})) ≫ η := by
      unfold internalHomEvaluationAtVertex
      have h1 : eMap ≫ (λ_ ((ihom K).obj Q)).inv ≫
          ((SSet.unitHomEquiv K).symm v ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫ (ihom.ev K).app Q =
          (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv K).symm v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
            (K ◁ eMap) ≫ (ihom.ev K).app Q := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
          Category.comp_id, MonoidalCategory.whisker_exchange_assoc]
      rw [h1]
      change (λ_ (Δ[1] : SSet.{u})).inv ≫ ((SSet.unitHomEquiv K).symm v ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          MonoidalClosed.uncurry eMap = _
      dsimp only [eMap]
      rw [MonoidalClosed.uncurry_curry]
      rw [← Category.assoc]; apply congrArg (· ≫ η)
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
      apply Prod.ext
      · change ((SSet.unitHomEquiv K).symm v).app U PUnit.unit =
          (SSet.yonedaEquiv.symm v).app U ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app U t)
        have hnat1 := NatTrans.naturality_apply ((SSet.unitHomEquiv K).symm v)
          (SimplexCategory.const U.unop ⦋0⦌ 0).op PUnit.unit
        have hnat2 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm v)
          (SimplexCategory.const U.unop ⦋0⦌ 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        have hv1 : ((SSet.unitHomEquiv K).symm v).app (op ⦋0⦌) PUnit.unit = v :=
          Equiv.apply_symm_apply (SSet.unitHomEquiv K) v
        have hv2 : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = v :=
          Equiv.apply_symm_apply SSet.yonedaEquiv v
        have ht0 : (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
            (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app U t := by
          apply SSet.stdSimplex.ext; intro j; exact Fin.eq_zero _
        rw [← ht0, hnat2, hv2]
        exact (hnat1.trans (congrArg _ hv1)).symm
      · rfl
    have hpt := congrArg SSet.yonedaEquiv hev
    rw [SSet.yonedaEquiv_comp] at hpt
    refine hpt.trans ?_
    change η.app (op ⦋1⦌)
      ((SSet.yonedaEquiv.symm v).app (op ⦋1⦌)
        ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      η.app (op ⦋1⦌) (K.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    congr 2
    have hσ : (Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      apply SSet.stdSimplex.ext; intro j; exact Fin.eq_zero _
    rw [← hσ]
    have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm v)
      (SimplexCategory.σ (0 : Fin 1)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    rw [hnat]
    exact congrArg (K.σ (0 : Fin 1)) (Equiv.apply_symm_apply SSet.yonedaEquiv v)

/-- `internalHomVertexMap` is compatible with `functorQCatRestriction`. -/
private lemma internalHomVertexMap_functorQCatRestriction
    {K L : SSet.{u}} (j : K ⟶ L) (Q : SSet.QCat.{u}) (v : ((ihom L).obj Q.obj) _⦋0⦌) :
    internalHomVertexMap K Q.obj ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) v) =
      j ≫ internalHomVertexMap L Q.obj v := by
  have hunit : (SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm
      ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv ((ihom L).obj Q.obj)).symm v ≫ (MonoidalClosed.pre j).app Q.obj := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change ((MonoidalClosed.pre j).app Q.obj).app (op ⦋0⦌) v =
      ((MonoidalClosed.pre j).app Q.obj).app (op ⦋0⦌)
        ((SSet.unitHomEquiv ((ihom L).obj Q.obj)) ((SSet.unitHomEquiv ((ihom L).obj Q.obj)).symm v))
    rw [Equiv.apply_symm_apply]
  unfold internalHomVertexMap
  rw [hunit]
  unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_pre_app]
  rw [← Category.assoc, ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]

/-- Injectivity of `internalHomVertexMap`: two vertices representing the same map are equal. -/
private lemma internalHomVertexMap_injective (K Q : SSet.{u}) :
    Function.Injective (internalHomVertexMap K Q) := by
  intro v₁ v₂ h
  apply (SSet.unitHomEquiv ((ihom K).obj Q)).symm.injective
  have h' := congrArg MonoidalClosed.curry' h
  dsimp only [internalHomVertexMap] at h'
  simpa only [MonoidalClosed.curry'_uncurry'] using h'

end Helpers

/-! ## Section 2: General `LeftFibration` marked `rightHorn_ext` -/

section GeneralLeftFibrationRightHornExt

/-- Strong deformation retraction homotopy `h₁ : Δ[n + 2] ⊗ Δ[1] ⟶ Δ[n + 2]` sending `(i, 0) ↦ i`
and `(i, 1) ↦ if i = n + 1 then n + 2 else i`. -/
private def rightHornDefRetractHomotopy (n : ℕ) :
    (Δ[n + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun := fun k ↦
          let a := (SSet.stdSimplex.objEquiv p.1).toOrderHom k
          let b := (SSet.stdSimplex.objEquiv p.2).toOrderHom k
          if b = 1 ∧ a = ⟨n + 1, by dsimp; omega⟩ then Fin.last (n + 2) else a
        monotone' := by
          intro k₁ k₂ hk
          have ha : (SSet.stdSimplex.objEquiv p.1).toOrderHom k₁ ≤
              (SSet.stdSimplex.objEquiv p.1).toOrderHom k₂ :=
            (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hk
          have hb : (SSet.stdSimplex.objEquiv p.2).toOrderHom k₁ ≤
              (SSet.stdSimplex.objEquiv p.2).toOrderHom k₂ :=
            (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hk
          dsimp only
          split_ifs with h₁ h₂
          · exact le_rfl
          · have hb₂ : (SSet.stdSimplex.objEquiv p.2).toOrderHom k₂ = 1 := by
              have h1 : (1 : Fin 2) ≤ (SSet.stdSimplex.objEquiv p.2).toOrderHom k₂ := by
                rw [← h₁.1]; exact hb
              exact le_antisymm (Fin.le_last _) h1
            have ha_le : n + 1 ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom k₂).val := by
              have := h₁.2
              simp only [Fin.le_def] at ha
              have hv : ((SSet.stdSimplex.objEquiv p.1).toOrderHom k₁).val = n + 1 :=
                congrArg Fin.val this
              omega
            by_cases ha₂ : (SSet.stdSimplex.objEquiv p.1).toOrderHom k₂ = ⟨n + 1, by dsimp; omega⟩
            · exact absurd ⟨hb₂, ha₂⟩ h₂
            · have hlast : (SSet.stdSimplex.objEquiv p.1).toOrderHom k₂ = Fin.last (n + 2) := by
                ext
                have hlt := ((SSet.stdSimplex.objEquiv p.1).toOrderHom k₂).isLt
                dsimp only [SimplexCategory.len_mk] at hlt
                have hne : ((SSet.stdSimplex.objEquiv p.1).toOrderHom k₂).val ≠ n + 1 := by
                  intro h; exact ha₂ (Fin.ext h)
                simp only [Fin.val_last]; omega
              rw [hlast]
          · exact ha.trans (Fin.le_last _)
          · exact ha })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    rfl

/-- **General `LeftFibration` marked `rightHorn_ext`**: for ANY `LeftFibration p : E ⟶ B` and
quasicategory `Q`, every right outer horn `f : Λ[n + 2, n + 2] ⟶ pStarProd p Q.obj` over
`g : Δ[n + 2] ⟶ B` whose trailing edge is `pStarProdLiftOfRetraction p Q.obj e y hy r` admits an
extension `lHat : pullback g p ⟶ Q.obj`. -/
theorem leftFibration_rightHorn_ext
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (Q : SSet.QCat.{u})
    (e : B _⦋1⦌) (y : (pStarProd p Q.obj) _⦋0⦌)
    (hy : (pStarProdProj p Q.obj).app (op ⦋0⦌) y = B.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p)
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ pStarProdProj p Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspecial : specialRightHornEdge f = pStarProdLiftOfRetraction p Q.obj e y hy r) :
    ∃ lHat : pullback g p ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p) ≫ lHat =
        (pullbackCompIso p (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv p Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩ := by
  let ιH : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) :=
    (SSet.horn (n + 2) (Fin.last (n + 2))).ι
  let E' : SSet.{u} := pullback g p
  let q : E' ⟶ (Δ[n + 2] : SSet.{u}) := pullback.fst g p
  let E'_Λ : SSet.{u} := pullback ιH q
  let j : E'_Λ ⟶ E' := pullback.snd ιH q
  let φ : E'_Λ ⟶ Q.obj :=
    (pullbackCompIso p ιH g).inv ≫ pStarProdEquiv p Q.obj (ιH ≫ g) ⟨f, hcomm⟩
  -- Step 1: Lift `rightHornDefRetractHomotopy n` along `LeftFibration q`.
  have : LeftFibration q := inferInstance
  have hanod : leftAnodyneExtensions
      (E' ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    leftAnodyneExtensions_whiskerLeft E' deltaOne_mem_leftAnodyneExtensions
  have : HasLiftingProperty
      (E' ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) q :=
    leftAnodyneExtensions_hasLiftingProperty hanod
  let topMap : E' ⊗ (Δ[0] : SSet.{u}) ⟶ E' := SemiCartesianMonoidalCategory.fst E' (Δ[0] : SSet.{u})
  let botMap : E' ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) :=
    (q ▷ (Δ[1] : SSet.{u})) ≫ rightHornDefRetractHomotopy n
  have hsq : CommSq topMap
      (E' ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) q botMap := by
    refine ⟨?_⟩
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨x, t⟩
    apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext k
    have ht0 : (SSet.stdSimplex.objEquiv
        ((SSet.stdSimplex.δ (1 : Fin 2)).app U t)).toOrderHom k = 0 := by
      have h0 : (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 := Fin.eq_zero _
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom k) = 0
      rw [h0]; rfl
    change (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k =
      if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U t)).toOrderHom k = 1 ∧
          (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k = ⟨n + 1, by dsimp; omega⟩
      then Fin.last (n + 2) else (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k
    rw [ht0]
    simp
  let H : E' ⊗ (Δ[1] : SSet.{u}) ⟶ E' := hsq.lift
  have hH_proj : H ≫ q = botMap := hsq.fac_right
  have hH_zero : CartesianMonoidalCategory.lift (𝟙 E')
      (SSet.stdSimplex.isTerminalObj₀.from E' ≫
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫ H = 𝟙 E' := by
    have hfac : CartesianMonoidalCategory.lift (𝟙 E')
        (SSet.stdSimplex.isTerminalObj₀.from E' ≫
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) =
        CartesianMonoidalCategory.lift (𝟙 E') (SSet.stdSimplex.isTerminalObj₀.from E') ≫
          (E' ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hfac, Category.assoc, hsq.fac_left]
    dsimp only [topMap]
    exact CartesianMonoidalCategory.lift_fst _ _
  -- Step 2: Retraction `R : E' ⟶ E'_Λ` at `t = 1` and restricted homotopy `H_Λ : E'_Λ ⊗ Δ[1] ⟶ E'_Λ`.
  let slice1E' : E' ⟶ E' ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E')
      (SSet.stdSimplex.isTerminalObj₀.from E' ≫
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  let Rbase : E' ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) :=
    SSet.Subcomplex.lift (slice1E' ≫ H ≫ q) (by
      rintro U _ ⟨x, rfl⟩
      rw [hH_proj]
      apply (SSet.mem_horn_iff_notMem_range _ (Fin.last (n + 2))).2
      refine ⟨⟨n + 1, by omega⟩, by
        intro h; have hv := congrArg Fin.val h; simp at hv, ?_⟩
      rintro ⟨k, hk⟩
      have ht1 : (SSet.stdSimplex.objEquiv
          ((SSet.stdSimplex.isTerminalObj₀.from E' ≫
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app U x)).toOrderHom k = 1 := by
        have h0 : (SSet.stdSimplex.objEquiv
            ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k = 0 := Fin.eq_zero _
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv
              ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k) = 1
        rw [h0]; rfl
      change (if (SSet.stdSimplex.objEquiv
            ((SSet.stdSimplex.isTerminalObj₀.from E' ≫
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app U x)).toOrderHom k = 1 ∧
          (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k = ⟨n + 1, by dsimp; omega⟩
        then Fin.last (n + 2) else (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k) =
        ⟨n + 1, by omega⟩ at hk
      rw [ht1] at hk
      split_ifs at hk with h
      · have hv := congrArg Fin.val hk; simp at hv
      · exact h ⟨rfl, hk⟩)
  let R : E' ⟶ E'_Λ :=
    pullback.lift Rbase (slice1E' ≫ H) (by
      rw [SSet.Subcomplex.lift_ι, Category.assoc])
  let H_Λ_base : E'_Λ ⊗ (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) :=
    SSet.Subcomplex.lift ((j ▷ (Δ[1] : SSet.{u})) ≫ H ≫ q) (by
      rintro U _ ⟨⟨x, t⟩, rfl⟩
      rw [hH_proj]
      have hmem : q.app U (j.app U x) ∈ (SSet.horn (n + 2) (Fin.last (n + 2))).obj U := by
        have hc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := ιH) (g := q)) U) x
        change ιH.app U ((pullback.fst ιH q).app U x) = q.app U (j.app U x) at hc
        rw [← hc]
        exact ((pullback.fst ιH q).app U x).property
      obtain ⟨m, hm_ne, hm_not⟩ :=
        (SSet.mem_horn_iff_notMem_range _ (Fin.last (n + 2))).1 hmem
      apply (SSet.mem_horn_iff_notMem_range _ (Fin.last (n + 2))).2
      refine ⟨m, hm_ne, ?_⟩
      rintro ⟨k, hk⟩
      change (if (SSet.stdSimplex.objEquiv t).toOrderHom k = 1 ∧
          (SSet.stdSimplex.objEquiv (q.app U (j.app U x))).toOrderHom k = ⟨n + 1, by dsimp; omega⟩
        then Fin.last (n + 2)
        else (SSet.stdSimplex.objEquiv (q.app U (j.app U x))).toOrderHom k) = m at hk
      split_ifs at hk with h
      · exact hm_ne hk.symm
      · exact hm_not ⟨k, hk⟩)
  let H_Λ : E'_Λ ⊗ (Δ[1] : SSet.{u}) ⟶ E'_Λ :=
    pullback.lift H_Λ_base ((j ▷ (Δ[1] : SSet.{u})) ≫ H) (by
      rw [SSet.Subcomplex.lift_ι, Category.assoc])
  let slice0Λ : E'_Λ ⟶ E'_Λ ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E'_Λ)
      (SSet.stdSimplex.isTerminalObj₀.from E'_Λ ≫
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  let slice1Λ : E'_Λ ⟶ E'_Λ ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E'_Λ)
      (SSet.stdSimplex.isTerminalObj₀.from E'_Λ ≫
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  have hH_Λ_zero : slice0Λ ≫ H_Λ = 𝟙 E'_Λ := by
    apply (cancel_mono j).1
    rw [Category.assoc, Category.id_comp]
    change slice0Λ ≫ H_Λ ≫ pullback.snd ιH q = j
    rw [pullback.lift_snd, ← Category.assoc]
    have hcomp : slice0Λ ≫ (j ▷ (Δ[1] : SSet.{u})) =
        j ≫ CartesianMonoidalCategory.lift (𝟙 E')
          (SSet.stdSimplex.isTerminalObj₀.from E' ≫
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [slice0Λ]
      · simp only [slice0Λ, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.stdSimplex.ext; intro k; rfl
    rw [hcomp, Category.assoc, hH_zero, Category.comp_id]
  have hH_Λ_one : slice1Λ ≫ H_Λ = j ≫ R := by
    apply (cancel_mono j).1
    rw [Category.assoc, Category.assoc]
    change slice1Λ ≫ H_Λ ≫ pullback.snd ιH q = j ≫ R ≫ pullback.snd ιH q
    rw [pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ← Category.assoc]
    have hcomp : slice1Λ ≫ (j ▷ (Δ[1] : SSet.{u})) = j ≫ slice1E' := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [slice1Λ, slice1E']
      · simp only [slice1Λ, slice1E', Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.stdSimplex.ext; intro k; rfl
    rw [hcomp]
  -- Step 3: Form the homotopy `η := H_Λ ≫ φ` from `φ` to `j ≫ (R ≫ φ)`.
  let l₀ : E' ⟶ Q.obj := R ≫ φ
  let η : E'_Λ ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj := H_Λ ≫ φ
  let e_η_map : (Δ[1] : SSet.{u}) ⟶ (ihom E'_Λ).obj Q.obj := MonoidalClosed.curry η
  let e_η : ((ihom E'_Λ).obj Q.obj) _⦋1⦌ := SSet.yonedaEquiv e_η_map
  -- Step 4: Show `η` is a pointwise equivalence on every vertex `v : E'_Λ _⦋0⦌`.
  have hpt_equiv : ∀ v : E'_Λ _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomEvaluationAtVertex E'_Λ Q.obj v).app (op ⦋1⦌) e_η)) := by
    intro v
    have heval := (curried_homotopy_endpoints_and_eval η).2.2 v
    change EdgeIsEquivalence (SSet.Edge.mk' ((internalHomEvaluationAtVertex E'_Λ Q.obj v).app (op ⦋1⦌) e_η))
    rw [heval]
    let w : E'_Λ _⦋1⦌ := H_Λ.app (op ⦋1⦌) (E'_Λ.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    suffices hφw : EdgeIsEquivalence ((SSet.Edge.mk' w).map φ) by
      have hsrc : Q.obj.δ 1 (φ.app (op ⦋1⦌) w) = φ.app (op ⦋0⦌) (E'_Λ.δ 1 w) :=
        (SSet.δ_naturality_apply φ 1 w).symm
      have htgt : Q.obj.δ 0 (φ.app (op ⦋1⦌) w) = φ.app (op ⦋0⦌) (E'_Λ.δ 0 w) :=
        (SSet.δ_naturality_apply φ 0 w).symm
      have hcast := EdgeIsEquivalence.castEndpoints hφw hsrc htgt
      have heq_edge : SSet.Edge.castEndpoints hsrc htgt ((SSet.Edge.mk' w).map φ) =
          SSet.Edge.mk' (φ.app (op ⦋1⦌) w) := by
        apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
      rwa [heq_edge] at hcast
    let iv : Fin (n + 3) := (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v))).toOrderHom 0
    have hqw : ∀ k : Fin 2,
        (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (j.app (op ⦋1⦌) w))).toOrderHom k =
          if k = 1 ∧ iv = ⟨n + 1, by omega⟩ then Fin.last (n + 2) else iv := by
      intro k
      have hjw : j.app (op ⦋1⦌) w =
          H.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.lift_snd (f := ιH) (g := q) H_Λ_base ((j ▷ (Δ[1] : SSet.{u})) ≫ H) (by
            rw [SSet.Subcomplex.lift_ι, Category.assoc])) (op ⦋1⦌))
          ((E'_Λ.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (E'_Λ ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌))
        have hσ : j.app (op ⦋1⦌) (E'_Λ.σ (0 : Fin 1) v) = E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v) :=
          NatTrans.naturality_apply j (SimplexCategory.σ (0 : Fin 1)).op v
        change j.app (op ⦋1⦌) w =
          H.app (op ⦋1⦌) (j.app (op ⦋1⦌) (E'_Λ.σ (0 : Fin 1) v), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) at h1
        rw [h1, hσ]
      have hqjw := ConcreteCategory.congr_hom (NatTrans.congr_app hH_proj (op ⦋1⦌))
        ((E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (E' ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌))
      change q.app (op ⦋1⦌) (H.app (op ⦋1⦌) _) = _ at hqjw
      rw [hjw, hqjw]
      have hqσ : q.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v)) =
          (Δ[n + 2] : SSet.{u}).σ (0 : Fin 1) (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)) :=
        NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op (j.app (op ⦋0⦌) v)
      change (if (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom k = 1 ∧
          (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v)))).toOrderHom k =
            ⟨n + 1, by dsimp; omega⟩
        then Fin.last (n + 2)
        else (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v)))).toOrderHom k) = _
      rw [Equiv.apply_symm_apply, hqσ]
      have hσ_iv : (SSet.stdSimplex.objEquiv
          ((Δ[n + 2] : SSet.{u}).σ (0 : Fin 1) (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)))).toOrderHom k = iv := by
        change (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v))).toOrderHom
          ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k) = iv
        dsimp only [iv]; congr 1; exact Fin.eq_zero _
      rw [hσ_iv]; rfl
    by_cases hiv : iv = ⟨n + 1, by omega⟩
    · -- Case A: `iv = n + 1`, so `q(j(w)) = stdSimplexEdgeLastTwo n`, and `φ` factors through `r`!
      have hqw_edge : SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) (j.app (op ⦋1⦌) w)) =
          stdSimplexEdgeLastTwo n := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext k
        fin_cases k
        · dsimp only; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hqw 0]
          simp [stdSimplexEdgeLastTwo, hiv]
        · dsimp only; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hqw 1]
          simp [stdSimplexEdgeLastTwo, hiv]; ext; simp
      -- Since `specialRightHornEdge f = pStarProdLiftOfRetraction p Q.obj e y hy r`,
      -- projecting along `pStarProdProj` gives `stdSimplexEdgeLastTwo n ≫ g = yonedaEquiv.symm e`.
      have hge : stdSimplexEdgeLastTwo n ≫ g = SSet.yonedaEquiv.symm e := by
        have h1 : specialRightHornTrailingEdge n ≫ f ≫ pStarProdProj p Q.obj =
            SSet.yonedaEquiv.symm e := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
          change (pStarProdProj p Q.obj).app (op ⦋1⦌) (specialRightHornEdge f) = e
          rw [hspecial]
          exact pStarProdLiftOfRetraction_proj p Q.obj e y hy r
        rw [hcomm, ← Category.assoc] at h1
        have htr : specialRightHornTrailingEdge n ≫ ιH = stdSimplexEdgeLastTwo n :=
          SSet.Subcomplex.lift_ι _ _
        rw [htr] at h1
        exact h1
      -- Lift `w` to `pullback (SSet.yonedaEquiv.symm e) p`.
      let pbE : SSet.{u} := pullback (SSet.yonedaEquiv.symm e) p
      let ι_e : pbE ⟶ E'_Λ :=
        pullback.lift
          (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialRightHornTrailingEdge n)
          (pullback.lift
            (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ stdSimplexEdgeLastTwo n)
            (pullback.snd (SSet.yonedaEquiv.symm e) p)
            (by rw [Category.assoc, hge, pullback.condition]))
          (by
            rw [pullback.lift_fst, Category.assoc]
            have htr : specialRightHornTrailingEdge n ≫ ιH = stdSimplexEdgeLastTwo n :=
              SSet.Subcomplex.lift_ι _ _
            rw [htr])
      -- Show `ι_e ≫ φ = r ≫ eqToHom _ ≫ y.2`.
      have hφ_factor : ι_e ≫ φ =
          r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2 := by
        have hcomp_eq : ι_e ≫ (pullbackCompIso p ιH g).inv =
            pullback.lift
              (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialRightHornTrailingEdge n)
              (pullback.snd (SSet.yonedaEquiv.symm e) p)
              (by
                rw [Category.assoc, ← Category.assoc (specialRightHornTrailingEdge n)]
                have htr : specialRightHornTrailingEdge n ≫ ιH = stdSimplexEdgeLastTwo n :=
                  SSet.Subcomplex.lift_ι _ _
                rw [htr, hge, pullback.condition]) := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst]
            dsimp only [pullbackCompIso]
            rw [pullback.lift_fst]
            exact pullback.lift_fst _ _ _
          · simp only [Category.assoc, pullback.lift_snd]
            dsimp only [pullbackCompIso]
            rw [pullback.lift_snd, ← Category.assoc]
            change (ι_e ≫ pullback.snd ιH q) ≫ pullback.snd g p = _
            rw [pullback.lift_snd, pullback.lift_snd]
        dsimp only [φ]
        rw [← Category.assoc, hcomp_eq]
        have hcomp_base : specialRightHornTrailingEdge n ≫ (ιH ≫ g) = SSet.yonedaEquiv.symm e := by
          rw [← Category.assoc]
          have htr : specialRightHornTrailingEdge n ≫ ιH = stdSimplexEdgeLastTwo n :=
            SSet.Subcomplex.lift_ι _ _
          rw [htr, hge]
        have hnat := pStarProdEquiv_natural p Q.obj (specialRightHornTrailingEdge n)
          hcomp_base ⟨f, hcomm⟩
        rw [← hnat]
        have hsub : (⟨specialRightHornTrailingEdge n ≫ f, by
            rw [Category.assoc, hcomm, ← Category.assoc]
            have htr : specialRightHornTrailingEdge n ≫ ιH = stdSimplexEdgeLastTwo n :=
              SSet.Subcomplex.lift_ι _ _
            rw [htr, hge]⟩ :
            { h : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q.obj //
              h ≫ pStarProdProj p Q.obj = SSet.yonedaEquiv.symm e }) =
            (pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)).symm
              (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2) := by
          apply Subtype.ext
          apply SSet.yonedaEquiv.injective
          exact hspecial
        rw [hsub, Equiv.apply_symm_apply]
      -- Now lift `w : Δ[1] ⟶ E'_Λ` through `ι_e`!
      let wE_map : (Δ[1] : SSet.{u}) ⟶ pbE :=
        pullback.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.yonedaEquiv.symm w ≫ j ≫ pullback.snd g p)
          (by
            rw [Category.id_comp, Category.assoc, Category.assoc, ← pullback.condition]
            have h1 : SSet.yonedaEquiv.symm w ≫ j ≫ q = stdSimplexEdgeLastTwo n := by
              rw [← hqw_edge]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              rfl
            rw [← Category.assoc (SSet.yonedaEquiv.symm w), ← Category.assoc (SSet.yonedaEquiv.symm w ≫ j)]
            change SSet.yonedaEquiv.symm e = (SSet.yonedaEquiv.symm w ≫ j ≫ q) ≫ g
            rw [h1, hge])
      have hw_eq : wE_map ≫ ι_e = SSet.yonedaEquiv.symm w := by
        apply (cancel_mono j).1
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc]
          change wE_map ≫ ι_e ≫ j ≫ q = SSet.yonedaEquiv.symm w ≫ j ≫ q
          have hjq : ι_e ≫ j ≫ q = pullback.fst (SSet.yonedaEquiv.symm e) p ≫ stdSimplexEdgeLastTwo n := by
            simp [ι_e, j, q]
          rw [hjq, ← Category.assoc, pullback.lift_fst, Category.id_comp]
          rw [← hqw_edge]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        · rw [Category.assoc, Category.assoc]
          change wE_map ≫ ι_e ≫ j ≫ pullback.snd g p = SSet.yonedaEquiv.symm w ≫ j ≫ pullback.snd g p
          have hjs : ι_e ≫ j ≫ pullback.snd g p = pullback.snd (SSet.yonedaEquiv.symm e) p := by
            simp [ι_e, j]
          rw [hjs, pullback.lift_snd]
      let wE : pbE _⦋1⦌ := SSet.yonedaEquiv wE_map
      have hw_app : ι_e.app (op ⦋1⦌) wE = w := by
        dsimp only [wE]
        rw [← SSet.yonedaEquiv_comp, hw_eq, Equiv.apply_symm_apply]
      -- `r(wE)` is an edge in `pullback (yonedaEquiv.symm (B.δ 0 e)) p`, which is a `LeftFibration` over `Δ[0]`!
      have : LeftFibration (pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p) :=
        inferInstance
      have hrw_eq : EdgeIsEquivalence ((SSet.Edge.mk' wE).map r) :=
        edgeIsEquivalence_of_leftFibration_to_deltaZero
          (pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p) ((SSet.Edge.mk' wE).map r)
      have hmap_eq : EdgeIsEquivalence (((SSet.Edge.mk' wE).map r).map
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)) :=
        hrw_eq.map _
      have hed : (((SSet.Edge.mk' wE).map r).map
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)).edge =
          ((SSet.Edge.mk' w).map φ).edge := by
        change (r ≫ eqToHom _ ≫ y.2).app (op ⦋1⦌) wE = φ.app (op ⦋1⦌) w
        rw [← hφ_factor]
        change φ.app (op ⦋1⦌) (ι_e.app (op ⦋1⦌) wE) = φ.app (op ⦋1⦌) w
        rw [hw_app]
      have hsrc : Q.obj.δ 1 (((SSet.Edge.mk' wE).map r).map
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)).edge =
          Q.obj.δ 1 ((SSet.Edge.mk' w).map φ).edge := congrArg (Q.obj.δ 1) hed
      have htgt : Q.obj.δ 0 (((SSet.Edge.mk' wE).map r).map
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)).edge =
          Q.obj.δ 0 ((SSet.Edge.mk' w).map φ).edge := congrArg (Q.obj.δ 0) hed
      have hsrc' : φ.app (op ⦋0⦌) (E'_Λ.δ 1 w) =
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2).app (op ⦋0⦌)
            (r.app (op ⦋0⦌) (pbE.δ 1 wE)) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_e 1 wE]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ_factor (op ⦋0⦌)) (pbE.δ 1 wE)).trans rfl
      have htgt' : φ.app (op ⦋0⦌) (E'_Λ.δ 0 w) =
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2).app (op ⦋0⦌)
            (r.app (op ⦋0⦌) (pbE.δ 0 wE)) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_e 0 wE]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ_factor (op ⦋0⦌)) (pbE.δ 0 wE)).trans rfl
      have hcast := EdgeIsEquivalence.castEndpoints hmap_eq hsrc' htgt'
      have heq_edge : SSet.Edge.castEndpoints hsrc' htgt'
          (((SSet.Edge.mk' wE).map r).map
            (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)) =
          (SSet.Edge.mk' w).map φ := by
        apply SSet.Edge.ext
        rw [SSet.Edge.castEndpoints_edge]
        exact hed
      rwa [heq_edge] at hcast
    · -- Case B: `iv ≠ n + 1`, so `q(j(w))` is degenerate at vertex `iv`, hence `w` lies in the
      -- fiber `F_iv := pullback (yonedaEquiv.symm (const iv)) q` over `Δ[0]`!
      let vBase : (Δ[n + 2] : SSet.{u}) _⦋0⦌ := q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)
      let vMap : (Δ[0] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) := SSet.yonedaEquiv.symm vBase
      -- Since `n + 2 ≥ 2`, `vBase` is a single vertex, so it misses at least one `m < n + 2`.
      let vHornMap : (Δ[0] : SSet.{u}) ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) :=
        SSet.Subcomplex.lift vMap (by
          rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
          apply (SSet.mem_horn_iff_notMem_range _ (Fin.last (n + 2))).2
          by_cases h0 : iv = 0
          · refine ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
            rintro ⟨k, hk⟩
            fin_cases k
            change iv = ⟨1, by omega⟩ at hk
            rw [h0] at hk
            have := congrArg Fin.val hk; simp at this
          · refine ⟨0, by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
            rintro ⟨k, hk⟩
            fin_cases k
            exact h0 hk)
      let F_v : SSet.{u} := pullback vMap q
      have : LeftFibration (pullback.fst vMap q) := inferInstance
      let ι_v : F_v ⟶ E'_Λ :=
        pullback.lift
          (pullback.fst vMap q ≫ vHornMap)
          (pullback.snd vMap q)
          (by rw [Category.assoc, SSet.Subcomplex.lift_ι, pullback.condition])
      -- Lift `w : Δ[1] ⟶ E'_Λ` into `F_v`.
      have hqw_deg : SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) (j.app (op ⦋1⦌) w)) =
          SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ vMap := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext k
        rw [hqw k, ite_eq_right (by intro h; exact absurd h.2 hiv)]
        have ht0 : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            (Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change iv = (SSet.stdSimplex.objEquiv
          (vMap.app (op ⦋1⦌) ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))).toOrderHom k
        rw [ht0]
        have hnat := NatTrans.naturality_apply vMap (SimplexCategory.σ (0 : Fin 1)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        rw [hnat]
        have hv0 : vMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = vBase :=
          Equiv.apply_symm_apply SSet.yonedaEquiv vBase
        rw [hv0]
        change (SSet.stdSimplex.objEquiv vBase).toOrderHom 0 =
          (SSet.stdSimplex.objEquiv vBase).toOrderHom ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k)
        congr 1
        exact (Fin.eq_zero _).symm
      let wF_map : (Δ[1] : SSet.{u}) ⟶ F_v :=
        pullback.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
          (SSet.yonedaEquiv.symm w ≫ j)
          (by
            rw [← hqw_deg, Category.assoc]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rfl)
      have hw_eq : wF_map ≫ ι_v = SSet.yonedaEquiv.symm w := by
        apply (cancel_mono j).1
        rw [Category.assoc]
        change wF_map ≫ ι_v ≫ pullback.snd ιH q = SSet.yonedaEquiv.symm w ≫ j
        rw [pullback.lift_snd, pullback.lift_snd]
      let wF : F_v _⦋1⦌ := SSet.yonedaEquiv wF_map
      have hw_app : ι_v.app (op ⦋1⦌) wF = w := by
        dsimp only [wF]
        rw [← SSet.yonedaEquiv_comp, hw_eq, Equiv.apply_symm_apply]
      have hwF_eq : EdgeIsEquivalence (SSet.Edge.mk' wF) :=
        edgeIsEquivalence_of_leftFibration_to_deltaZero (pullback.fst vMap q) (SSet.Edge.mk' wF)
      have hmap_eq : EdgeIsEquivalence ((SSet.Edge.mk' wF).map (ι_v ≫ φ)) := hwF_eq.map (ι_v ≫ φ)
      have hed : ((SSet.Edge.mk' wF).map (ι_v ≫ φ)).edge = ((SSet.Edge.mk' w).map φ).edge := by
        change φ.app (op ⦋1⦌) (ι_v.app (op ⦋1⦌) wF) = φ.app (op ⦋1⦌) w
        rw [hw_app]
      have hsrc' : φ.app (op ⦋0⦌) (E'_Λ.δ 1 w) = (ι_v ≫ φ).app (op ⦋0⦌) (F_v.δ 1 wF) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_v 1 wF]; rfl
      have htgt' : φ.app (op ⦋0⦌) (E'_Λ.δ 0 w) = (ι_v ≫ φ).app (op ⦋0⦌) (F_v.δ 0 wF) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_v 0 wF]; rfl
      have hcast := EdgeIsEquivalence.castEndpoints hmap_eq hsrc' htgt'
      have heq_edge : SSet.Edge.castEndpoints hsrc' htgt'
          ((SSet.Edge.mk' wF).map (ι_v ≫ φ)) = (SSet.Edge.mk' w).map φ := by
        apply SSet.Edge.ext
        rw [SSet.Edge.castEndpoints_edge]
        exact hed
      rwa [heq_edge] at hcast
  -- Step 5: Upgrade pointwise equivalence to an equivalence in `(ihom E'_Λ).obj Q.obj`.
  have : SSet.Quasicategory Q.obj := Q.property
  have he_η_equiv : EdgeIsEquivalence (SSet.Edge.mk' e_η) :=
    pointwiseEquivalence_isEquivalence E'_Λ e_η hpt_equiv
  -- Step 6: Lift `φ` across `e_η` along the `QCatIsofibration` `functorQCatRestriction j Q`.
  have : Mono j := inferInstance
  have hisofib : QCatIsofibration (functorQCatRestriction j Q).hom :=
    qcatIsofibration_functorQCatRestriction j Q
  let l₀_vtx : ((ihom E').obj Q.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom E').obj Q.obj) (MonoidalClosed.curry' l₀)
  let φ_vtx : ((ihom E'_Λ).obj Q.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom E'_Λ).obj Q.obj) (MonoidalClosed.curry' φ)
  have hsrc_vtx : ((ihom E'_Λ).obj Q.obj).δ (1 : Fin 2) e_η = φ_vtx := by
    apply internalHomVertexMap_injective
    rw [(curried_homotopy_endpoints_and_eval η).1]
    dsimp only [η, φ_vtx, internalHomVertexMap]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', ← Category.assoc, hH_Λ_zero,
      Category.id_comp]
  have htgt_vtx : ((ihom E'_Λ).obj Q.obj).δ (0 : Fin 2) e_η =
      (functorQCatRestriction j Q).hom.app (op ⦋0⦌) l₀_vtx := by
    apply internalHomVertexMap_injective
    rw [(curried_homotopy_endpoints_and_eval η).2.1,
      internalHomVertexMap_functorQCatRestriction]
    dsimp only [η, l₀_vtx, l₀, internalHomVertexMap]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', ← Category.assoc, hH_Λ_one,
      Category.assoc]
  let e_η_cast : SSet.Edge φ_vtx ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) l₀_vtx) :=
    SSet.Edge.castEndpoints hsrc_vtx.symm htgt_vtx.symm (SSet.Edge.mk' e_η)
  have he_η_cast : EdgeIsEquivalence e_η_cast :=
    EdgeIsEquivalence.castEndpoints he_η_equiv hsrc_vtx.symm htgt_vtx.symm
  have : SSet.Quasicategory ((ihom E'_Λ).obj Q.obj) := @quasicategory_ihom E'_Λ Q.obj Q.property
  obtain ⟨vHat, hvHat⟩ :=
    @exists_vertex_lift_of_qcatIsofibration_of_edgeIsEquivalence_target
      _ _ _ hisofib (@quasicategory_ihom E'_Λ Q.obj Q.property) l₀_vtx φ_vtx e_η_cast he_η_cast
  refine ⟨internalHomVertexMap E' Q.obj vHat, ?_⟩
  rw [← internalHomVertexMap_functorQCatRestriction j Q vHat, hvHat]
  dsimp only [φ_vtx, internalHomVertexMap]
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

end GeneralLeftFibrationRightHornExt

/-! ## Section 3: General `RightFibration` marked `leftHorn_ext` -/

section GeneralRightFibrationLeftHornExt

/-- Strong deformation retraction homotopy `h₀ : Δ[n + 2] ⊗ Δ[1] ⟶ Δ[n + 2]` sending `(i, 1) ↦ i`
and `(i, 0) ↦ if i = 1 then 0 else i`. -/
private def leftHornDefRetractHomotopy (n : ℕ) :
    (Δ[n + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun := fun k ↦
          let a := (SSet.stdSimplex.objEquiv p.1).toOrderHom k
          let b := (SSet.stdSimplex.objEquiv p.2).toOrderHom k
          if b = 0 ∧ a = ⟨1, by dsimp; omega⟩ then (0 : Fin (⦋n + 2⦌.len + 1)) else a
        monotone' := by
          intro k₁ k₂ hk
          have ha : (SSet.stdSimplex.objEquiv p.1).toOrderHom k₁ ≤
              (SSet.stdSimplex.objEquiv p.1).toOrderHom k₂ :=
            (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hk
          have hb : (SSet.stdSimplex.objEquiv p.2).toOrderHom k₁ ≤
              (SSet.stdSimplex.objEquiv p.2).toOrderHom k₂ :=
            (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hk
          dsimp only
          split_ifs with h₁ h₂ h₃
          · exact le_rfl
          · exact Fin.zero_le _
          · have hb₁ : (SSet.stdSimplex.objEquiv p.2).toOrderHom k₁ = 0 := by
              have h0 : (SSet.stdSimplex.objEquiv p.2).toOrderHom k₁ ≤ 0 := by
                rw [← h₃.1]; exact hb
              exact le_antisymm h0 (Fin.zero_le _)
            have ha_le : ((SSet.stdSimplex.objEquiv p.1).toOrderHom k₁).val ≤ 1 := by
              have hv : ((SSet.stdSimplex.objEquiv p.1).toOrderHom k₂).val = 1 :=
                congrArg Fin.val h₃.2
              simp only [Fin.le_def] at ha
              omega
            by_cases ha₁ : (SSet.stdSimplex.objEquiv p.1).toOrderHom k₁ = ⟨1, by dsimp; omega⟩
            · exact absurd ⟨hb₁, ha₁⟩ h₁
            · have hzero : (SSet.stdSimplex.objEquiv p.1).toOrderHom k₁ = 0 := by
                ext
                have hne : ((SSet.stdSimplex.objEquiv p.1).toOrderHom k₁).val ≠ 1 := by
                  intro h; exact ha₁ (Fin.ext h)
                simp only [Fin.val_zero]; omega
              rw [hzero]
          · exact ha })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    rfl

/-- **General `RightFibration` marked `leftHorn_ext`**: for ANY `RightFibration p : E ⟶ B` and
quasicategory `Q`, every left outer horn `f : Λ[n + 2, 0] ⟶ pStarProd p Q.obj` over
`g : Δ[n + 2] ⟶ B` whose leading edge is `pStarProdColiftOfRetraction p Q.obj e y hy r` admits an
extension `lHat : pullback g p ⟶ Q.obj`. -/
theorem rightFibration_leftHorn_ext
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] (Q : SSet.QCat.{u})
    (e : B _⦋1⦌) (y : (pStarProd p Q.obj) _⦋0⦌)
    (hy : (pStarProdProj p Q.obj).app (op ⦋0⦌) y = B.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p)
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ pStarProdProj p Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspecial : specialLeftHornEdge f = pStarProdColiftOfRetraction p Q.obj e y hy r) :
    ∃ lHat : pullback g p ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p) ≫ lHat =
        (pullbackCompIso p (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv p Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩ := by
  let ιH : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) :=
    (SSet.horn (n + 2) (0 : Fin (n + 3))).ι
  let E' : SSet.{u} := pullback g p
  let q : E' ⟶ (Δ[n + 2] : SSet.{u}) := pullback.fst g p
  let E'_Λ : SSet.{u} := pullback ιH q
  let j : E'_Λ ⟶ E' := pullback.snd ιH q
  let φ : E'_Λ ⟶ Q.obj :=
    (pullbackCompIso p ιH g).inv ≫ pStarProdEquiv p Q.obj (ιH ≫ g) ⟨f, hcomm⟩
  -- Step 1: Lift `leftHornDefRetractHomotopy n` along `RightFibration q`.
  have : RightFibration q := inferInstance
  have : HasLiftingProperty
      (E' ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) q :=
    whiskerLeft_deltaZero_hasLiftingProperty_of_rightFibration E' q
  let topMap : E' ⊗ (Δ[0] : SSet.{u}) ⟶ E' := SemiCartesianMonoidalCategory.fst E' (Δ[0] : SSet.{u})
  let botMap : E' ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) :=
    (q ▷ (Δ[1] : SSet.{u})) ≫ leftHornDefRetractHomotopy n
  have hsq : CommSq topMap
      (E' ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) q botMap := by
    refine ⟨?_⟩
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨x, t⟩
    apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext k
    have ht1 : (SSet.stdSimplex.objEquiv
        ((SSet.stdSimplex.δ (0 : Fin 2)).app U t)).toOrderHom k = 1 := by
      have h0 : (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 := Fin.eq_zero _
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom k) = 1
      rw [h0]; rfl
    change (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k =
      if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U t)).toOrderHom k = 0 ∧
          (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k = ⟨1, by dsimp; omega⟩
      then (0 : Fin (⦋n + 2⦌.len + 1)) else (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k
    rw [ht1]
    simp
  let H : E' ⊗ (Δ[1] : SSet.{u}) ⟶ E' := hsq.lift
  have hH_proj : H ≫ q = botMap := hsq.fac_right
  have hH_one : CartesianMonoidalCategory.lift (𝟙 E')
      (SSet.stdSimplex.isTerminalObj₀.from E' ≫
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫ H = 𝟙 E' := by
    have hfac : CartesianMonoidalCategory.lift (𝟙 E')
        (SSet.stdSimplex.isTerminalObj₀.from E' ≫
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) =
        CartesianMonoidalCategory.lift (𝟙 E') (SSet.stdSimplex.isTerminalObj₀.from E') ≫
          (E' ◁ (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hfac, Category.assoc, hsq.fac_left]
    dsimp only [topMap]
    exact CartesianMonoidalCategory.lift_fst _ _
  -- Step 2: Retraction `R : E' ⟶ E'_Λ` at `t = 0` and restricted homotopy `H_Λ : E'_Λ ⊗ Δ[1] ⟶ E'_Λ`.
  let slice0E' : E' ⟶ E' ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E')
      (SSet.stdSimplex.isTerminalObj₀.from E' ≫
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  let Rbase : E' ⟶ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) :=
    SSet.Subcomplex.lift (slice0E' ≫ H ≫ q) (by
      rintro U _ ⟨x, rfl⟩
      rw [hH_proj]
      apply (SSet.mem_horn_iff_notMem_range _ (0 : Fin (n + 3))).2
      refine ⟨⟨1, by omega⟩, by
        intro h; have hv := congrArg Fin.val h; simp at hv, ?_⟩
      rintro ⟨k, hk⟩
      have ht0 : (SSet.stdSimplex.objEquiv
          ((SSet.stdSimplex.isTerminalObj₀.from E' ≫
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app U x)).toOrderHom k = 0 := by
        have h0 : (SSet.stdSimplex.objEquiv
            ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k = 0 := Fin.eq_zero _
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv
              ((SSet.stdSimplex.isTerminalObj₀.from E').app U x)).toOrderHom k) = 0
        rw [h0]; rfl
      change (if (SSet.stdSimplex.objEquiv
            ((SSet.stdSimplex.isTerminalObj₀.from E' ≫
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app U x)).toOrderHom k = 0 ∧
          (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k = ⟨1, by dsimp; omega⟩
        then (0 : Fin (⦋n + 2⦌.len + 1)) else (SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom k) =
        ⟨1, by dsimp; omega⟩ at hk
      rw [ht0] at hk
      split_ifs at hk with h
      · have hv := congrArg Fin.val hk; simp at hv
      · exact h ⟨rfl, hk⟩)
  let R : E' ⟶ E'_Λ :=
    pullback.lift Rbase (slice0E' ≫ H) (by
      rw [SSet.Subcomplex.lift_ι, Category.assoc])
  let H_Λ_base : E'_Λ ⊗ (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) :=
    SSet.Subcomplex.lift ((j ▷ (Δ[1] : SSet.{u})) ≫ H ≫ q) (by
      rintro U _ ⟨⟨x, t⟩, rfl⟩
      rw [hH_proj]
      have hmem : q.app U (j.app U x) ∈ (SSet.horn (n + 2) (0 : Fin (n + 3))).obj U := by
        have hc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := ιH) (g := q)) U) x
        change ιH.app U ((pullback.fst ιH q).app U x) = q.app U (j.app U x) at hc
        rw [← hc]
        exact ((pullback.fst ιH q).app U x).property
      obtain ⟨m, hm_ne, hm_not⟩ :=
        (SSet.mem_horn_iff_notMem_range _ (0 : Fin (n + 3))).1 hmem
      apply (SSet.mem_horn_iff_notMem_range _ (0 : Fin (n + 3))).2
      refine ⟨m, hm_ne, ?_⟩
      rintro ⟨k, hk⟩
      change (if (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 ∧
          (SSet.stdSimplex.objEquiv (q.app U (j.app U x))).toOrderHom k = ⟨1, by dsimp; omega⟩
        then (0 : Fin (⦋n + 2⦌.len + 1))
        else (SSet.stdSimplex.objEquiv (q.app U (j.app U x))).toOrderHom k) = m at hk
      split_ifs at hk with h
      · exact hm_ne hk.symm
      · exact hm_not ⟨k, hk⟩)
  let H_Λ : E'_Λ ⊗ (Δ[1] : SSet.{u}) ⟶ E'_Λ :=
    pullback.lift H_Λ_base ((j ▷ (Δ[1] : SSet.{u})) ≫ H) (by
      rw [SSet.Subcomplex.lift_ι, Category.assoc])
  let slice0Λ : E'_Λ ⟶ E'_Λ ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E'_Λ)
      (SSet.stdSimplex.isTerminalObj₀.from E'_Λ ≫
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  let slice1Λ : E'_Λ ⟶ E'_Λ ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E'_Λ)
      (SSet.stdSimplex.isTerminalObj₀.from E'_Λ ≫
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
  have hH_Λ_zero : slice0Λ ≫ H_Λ = j ≫ R := by
    apply (cancel_mono j).1
    rw [Category.assoc, Category.assoc]
    change slice0Λ ≫ H_Λ ≫ pullback.snd ιH q = j ≫ R ≫ pullback.snd ιH q
    rw [pullback.lift_snd, pullback.lift_snd, ← Category.assoc, ← Category.assoc]
    have hcomp : slice0Λ ≫ (j ▷ (Δ[1] : SSet.{u})) = j ≫ slice0E' := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [slice0Λ, slice0E']
      · simp only [slice0Λ, slice0E', Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.stdSimplex.ext; intro k; rfl
    rw [hcomp]
  have hH_Λ_one : slice1Λ ≫ H_Λ = 𝟙 E'_Λ := by
    apply (cancel_mono j).1
    rw [Category.assoc, Category.id_comp]
    change slice1Λ ≫ H_Λ ≫ pullback.snd ιH q = j
    rw [pullback.lift_snd, ← Category.assoc]
    have hcomp : slice1Λ ≫ (j ▷ (Δ[1] : SSet.{u})) =
        j ≫ CartesianMonoidalCategory.lift (𝟙 E')
          (SSet.stdSimplex.isTerminalObj₀.from E' ≫
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [slice1Λ]
      · simp only [slice1Λ, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.stdSimplex.ext; intro k; rfl
    rw [hcomp, Category.assoc, hH_one, Category.comp_id]
  -- Step 3: Form the homotopy `η := H_Λ ≫ φ` from `j ≫ (R ≫ φ)` to `φ`.
  let l₀ : E' ⟶ Q.obj := R ≫ φ
  let η : E'_Λ ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj := H_Λ ≫ φ
  let e_η_map : (Δ[1] : SSet.{u}) ⟶ (ihom E'_Λ).obj Q.obj := MonoidalClosed.curry η
  let e_η : ((ihom E'_Λ).obj Q.obj) _⦋1⦌ := SSet.yonedaEquiv e_η_map
  -- Step 4: Show `η` is a pointwise equivalence on every vertex `v : E'_Λ _⦋0⦌`.
  have hpt_equiv : ∀ v : E'_Λ _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomEvaluationAtVertex E'_Λ Q.obj v).app (op ⦋1⦌) e_η)) := by
    intro v
    have heval := (curried_homotopy_endpoints_and_eval η).2.2 v
    change EdgeIsEquivalence (SSet.Edge.mk' ((internalHomEvaluationAtVertex E'_Λ Q.obj v).app (op ⦋1⦌) e_η))
    rw [heval]
    let w : E'_Λ _⦋1⦌ := H_Λ.app (op ⦋1⦌) (E'_Λ.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    suffices hφw : EdgeIsEquivalence ((SSet.Edge.mk' w).map φ) by
      have hsrc : Q.obj.δ 1 (φ.app (op ⦋1⦌) w) = φ.app (op ⦋0⦌) (E'_Λ.δ 1 w) :=
        (SSet.δ_naturality_apply φ 1 w).symm
      have htgt : Q.obj.δ 0 (φ.app (op ⦋1⦌) w) = φ.app (op ⦋0⦌) (E'_Λ.δ 0 w) :=
        (SSet.δ_naturality_apply φ 0 w).symm
      have hcast := EdgeIsEquivalence.castEndpoints hφw hsrc htgt
      have heq_edge : SSet.Edge.castEndpoints hsrc htgt ((SSet.Edge.mk' w).map φ) =
          SSet.Edge.mk' (φ.app (op ⦋1⦌) w) := by
        apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
      rwa [heq_edge] at hcast
    let iv : Fin (n + 3) := (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v))).toOrderHom 0
    have hqw : ∀ k : Fin 2,
        (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (j.app (op ⦋1⦌) w))).toOrderHom k =
          if k = 0 ∧ iv = ⟨1, by omega⟩ then (0 : Fin (n + 3)) else iv := by
      intro k
      have hjw : j.app (op ⦋1⦌) w =
          H.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.lift_snd (f := ιH) (g := q) H_Λ_base ((j ▷ (Δ[1] : SSet.{u})) ≫ H) (by
            rw [SSet.Subcomplex.lift_ι, Category.assoc])) (op ⦋1⦌))
          ((E'_Λ.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (E'_Λ ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌))
        have hσ : j.app (op ⦋1⦌) (E'_Λ.σ (0 : Fin 1) v) = E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v) :=
          NatTrans.naturality_apply j (SimplexCategory.σ (0 : Fin 1)).op v
        change j.app (op ⦋1⦌) w =
          H.app (op ⦋1⦌) (j.app (op ⦋1⦌) (E'_Λ.σ (0 : Fin 1) v), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) at h1
        rw [h1, hσ]
      have hqjw := ConcreteCategory.congr_hom (NatTrans.congr_app hH_proj (op ⦋1⦌))
        ((E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (E' ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌))
      change q.app (op ⦋1⦌) (H.app (op ⦋1⦌) _) = _ at hqjw
      rw [hjw, hqjw]
      have hqσ : q.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v)) =
          (Δ[n + 2] : SSet.{u}).σ (0 : Fin 1) (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)) :=
        NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op (j.app (op ⦋0⦌) v)
      change (if (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom k = 0 ∧
          (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v)))).toOrderHom k =
            ⟨1, by dsimp; omega⟩
        then (0 : Fin (⦋n + 2⦌.len + 1))
        else (SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E'.σ (0 : Fin 1) (j.app (op ⦋0⦌) v)))).toOrderHom k) = _
      rw [Equiv.apply_symm_apply, hqσ]
      have hσ_iv : (SSet.stdSimplex.objEquiv
          ((Δ[n + 2] : SSet.{u}).σ (0 : Fin 1) (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)))).toOrderHom k = iv := by
        change (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v))).toOrderHom
          ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k) = iv
        dsimp only [iv]; congr 1; exact Fin.eq_zero _
      rw [hσ_iv]; rfl
    by_cases hiv : iv = ⟨1, by omega⟩
    · -- Case A: `iv = 1`, so `q(j(w)) = stdSimplexEdgeZeroOne n`, and `φ` factors through `r`!
      have hqw_edge : SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) (j.app (op ⦋1⦌) w)) =
          stdSimplexEdgeZeroOne n := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext k
        fin_cases k
        · dsimp only; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hqw 0]
          simp [stdSimplexEdgeZeroOne, hiv]
        · dsimp only; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hqw 1]
          simp [stdSimplexEdgeZeroOne, hiv]
      have hge : stdSimplexEdgeZeroOne n ≫ g = SSet.yonedaEquiv.symm e := by
        have h1 : specialLeftHornLeadingEdge n ≫ f ≫ pStarProdProj p Q.obj =
            SSet.yonedaEquiv.symm e := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
          change (pStarProdProj p Q.obj).app (op ⦋1⦌) (specialLeftHornEdge f) = e
          rw [hspecial]
          exact pStarProdColiftOfRetraction_proj p Q.obj e y hy r
        rw [hcomm, ← Category.assoc] at h1
        have htr : specialLeftHornLeadingEdge n ≫ ιH = stdSimplexEdgeZeroOne n :=
          SSet.Subcomplex.lift_ι _ _
        rw [htr] at h1
        exact h1
      let pbE : SSet.{u} := pullback (SSet.yonedaEquiv.symm e) p
      let ι_e : pbE ⟶ E'_Λ :=
        pullback.lift
          (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialLeftHornLeadingEdge n)
          (pullback.lift
            (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ stdSimplexEdgeZeroOne n)
            (pullback.snd (SSet.yonedaEquiv.symm e) p)
            (by rw [Category.assoc, hge, pullback.condition]))
          (by
            rw [pullback.lift_fst, Category.assoc]
            have htr : specialLeftHornLeadingEdge n ≫ ιH = stdSimplexEdgeZeroOne n :=
              SSet.Subcomplex.lift_ι _ _
            rw [htr])
      have hφ_factor : ι_e ≫ φ =
          r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2 := by
        have hcomp_eq : ι_e ≫ (pullbackCompIso p ιH g).inv =
            pullback.lift
              (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialLeftHornLeadingEdge n)
              (pullback.snd (SSet.yonedaEquiv.symm e) p)
              (by
                rw [Category.assoc, ← Category.assoc (specialLeftHornLeadingEdge n)]
                have htr : specialLeftHornLeadingEdge n ≫ ιH = stdSimplexEdgeZeroOne n :=
                  SSet.Subcomplex.lift_ι _ _
                rw [htr, hge, pullback.condition]) := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst]
            dsimp only [pullbackCompIso]
            rw [pullback.lift_fst]
            exact pullback.lift_fst _ _ _
          · simp only [Category.assoc, pullback.lift_snd]
            dsimp only [pullbackCompIso]
            rw [pullback.lift_snd, ← Category.assoc]
            change (ι_e ≫ pullback.snd ιH q) ≫ pullback.snd g p = _
            rw [pullback.lift_snd, pullback.lift_snd]
        dsimp only [φ]
        rw [← Category.assoc, hcomp_eq]
        have hcomp_base : specialLeftHornLeadingEdge n ≫ (ιH ≫ g) = SSet.yonedaEquiv.symm e := by
          rw [← Category.assoc]
          have htr : specialLeftHornLeadingEdge n ≫ ιH = stdSimplexEdgeZeroOne n :=
            SSet.Subcomplex.lift_ι _ _
          rw [htr, hge]
        have hnat := pStarProdEquiv_natural p Q.obj (specialLeftHornLeadingEdge n)
          hcomp_base ⟨f, hcomm⟩
        rw [← hnat]
        have hsub : (⟨specialLeftHornLeadingEdge n ≫ f, by
            rw [Category.assoc, hcomm, ← Category.assoc]
            have htr : specialLeftHornLeadingEdge n ≫ ιH = stdSimplexEdgeZeroOne n :=
              SSet.Subcomplex.lift_ι _ _
            rw [htr, hge]⟩ :
            { h : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q.obj //
              h ≫ pStarProdProj p Q.obj = SSet.yonedaEquiv.symm e }) =
            (pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)).symm
              (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2) := by
          apply Subtype.ext
          apply SSet.yonedaEquiv.injective
          exact hspecial
        rw [hsub, Equiv.apply_symm_apply]
      let wE_map : (Δ[1] : SSet.{u}) ⟶ pbE :=
        pullback.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.yonedaEquiv.symm w ≫ j ≫ pullback.snd g p)
          (by
            rw [Category.id_comp, Category.assoc, Category.assoc, ← pullback.condition]
            have h1 : SSet.yonedaEquiv.symm w ≫ j ≫ q = stdSimplexEdgeZeroOne n := by
              rw [← hqw_edge]
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              rfl
            rw [← Category.assoc (SSet.yonedaEquiv.symm w), ← Category.assoc (SSet.yonedaEquiv.symm w ≫ j)]
            change SSet.yonedaEquiv.symm e = (SSet.yonedaEquiv.symm w ≫ j ≫ q) ≫ g
            rw [h1, hge])
      have hw_eq : wE_map ≫ ι_e = SSet.yonedaEquiv.symm w := by
        apply (cancel_mono j).1
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc]
          change wE_map ≫ ι_e ≫ j ≫ q = SSet.yonedaEquiv.symm w ≫ j ≫ q
          have hjq : ι_e ≫ j ≫ q = pullback.fst (SSet.yonedaEquiv.symm e) p ≫ stdSimplexEdgeZeroOne n := by
            simp [ι_e, j, q]
          rw [hjq, ← Category.assoc, pullback.lift_fst, Category.id_comp]
          rw [← hqw_edge]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        · rw [Category.assoc, Category.assoc]
          change wE_map ≫ ι_e ≫ j ≫ pullback.snd g p = SSet.yonedaEquiv.symm w ≫ j ≫ pullback.snd g p
          have hjs : ι_e ≫ j ≫ pullback.snd g p = pullback.snd (SSet.yonedaEquiv.symm e) p := by
            simp [ι_e, j]
          rw [hjs, pullback.lift_snd]
      let wE : pbE _⦋1⦌ := SSet.yonedaEquiv wE_map
      have hw_app : ι_e.app (op ⦋1⦌) wE = w := by
        dsimp only [wE]
        rw [← SSet.yonedaEquiv_comp, hw_eq, Equiv.apply_symm_apply]
      have : RightFibration (pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p) :=
        inferInstance
      have hrw_eq : EdgeIsEquivalence ((SSet.Edge.mk' wE).map r) :=
        edgeIsEquivalence_of_rightFibration_to_deltaZero
          (pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p) ((SSet.Edge.mk' wE).map r)
      have hmap_eq : EdgeIsEquivalence (((SSet.Edge.mk' wE).map r).map
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)) :=
        hrw_eq.map _
      have hed : (((SSet.Edge.mk' wE).map r).map
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)).edge =
          ((SSet.Edge.mk' w).map φ).edge := by
        change (r ≫ eqToHom _ ≫ y.2).app (op ⦋1⦌) wE = φ.app (op ⦋1⦌) w
        rw [← hφ_factor]
        change φ.app (op ⦋1⦌) (ι_e.app (op ⦋1⦌) wE) = φ.app (op ⦋1⦌) w
        rw [hw_app]
      have hsrc' : φ.app (op ⦋0⦌) (E'_Λ.δ 1 w) =
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2).app (op ⦋0⦌)
            (r.app (op ⦋0⦌) (pbE.δ 1 wE)) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_e 1 wE]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ_factor (op ⦋0⦌)) (pbE.δ 1 wE)).trans rfl
      have htgt' : φ.app (op ⦋0⦌) (E'_Λ.δ 0 w) =
          (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2).app (op ⦋0⦌)
            (r.app (op ⦋0⦌) (pbE.δ 0 wE)) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_e 0 wE]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ_factor (op ⦋0⦌)) (pbE.δ 0 wE)).trans rfl
      have hcast := EdgeIsEquivalence.castEndpoints hmap_eq hsrc' htgt'
      have heq_edge : SSet.Edge.castEndpoints hsrc' htgt'
          (((SSet.Edge.mk' wE).map r).map
            (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)) =
          (SSet.Edge.mk' w).map φ := by
        apply SSet.Edge.ext
        rw [SSet.Edge.castEndpoints_edge]
        exact hed
      rwa [heq_edge] at hcast
    · -- Case B: `iv ≠ 1`, so `q(j(w))` is degenerate at vertex `iv`, hence `w` lies in the
      -- fiber `F_v := pullback vMap q` over `Δ[0]`!
      let vBase : (Δ[n + 2] : SSet.{u}) _⦋0⦌ := q.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)
      let vMap : (Δ[0] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) := SSet.yonedaEquiv.symm vBase
      let vHornMap : (Δ[0] : SSet.{u}) ⟶ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) :=
        SSet.Subcomplex.lift vMap (by
          rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
          apply (SSet.mem_horn_iff_notMem_range _ (0 : Fin (n + 3))).2
          refine ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
          rintro ⟨k, hk⟩
          fin_cases k
          exact hiv hk)
      let F_v : SSet.{u} := pullback vMap q
      have : RightFibration (pullback.fst vMap q) := inferInstance
      let ι_v : F_v ⟶ E'_Λ :=
        pullback.lift
          (pullback.fst vMap q ≫ vHornMap)
          (pullback.snd vMap q)
          (by rw [Category.assoc, SSet.Subcomplex.lift_ι, pullback.condition])
      have hqw_deg : SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) (j.app (op ⦋1⦌) w)) =
          SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ vMap := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext k
        rw [hqw k, ite_eq_right (by intro h; exact absurd h.2 hiv)]
        have ht0 : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            (Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
          apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change iv = (SSet.stdSimplex.objEquiv
          (vMap.app (op ⦋1⦌) ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))).toOrderHom k
        rw [ht0]
        have hnat := NatTrans.naturality_apply vMap (SimplexCategory.σ (0 : Fin 1)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        rw [hnat]
        have hv0 : vMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = vBase :=
          Equiv.apply_symm_apply SSet.yonedaEquiv vBase
        rw [hv0]
        change (SSet.stdSimplex.objEquiv vBase).toOrderHom 0 =
          (SSet.stdSimplex.objEquiv vBase).toOrderHom ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k)
        congr 1
        exact (Fin.eq_zero _).symm
      let wF_map : (Δ[1] : SSet.{u}) ⟶ F_v :=
        pullback.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
          (SSet.yonedaEquiv.symm w ≫ j)
          (by
            rw [← hqw_deg, Category.assoc]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rfl)
      have hw_eq : wF_map ≫ ι_v = SSet.yonedaEquiv.symm w := by
        apply (cancel_mono j).1
        rw [Category.assoc]
        change wF_map ≫ ι_v ≫ pullback.snd ιH q = SSet.yonedaEquiv.symm w ≫ j
        rw [pullback.lift_snd, pullback.lift_snd]
      let wF : F_v _⦋1⦌ := SSet.yonedaEquiv wF_map
      have hw_app : ι_v.app (op ⦋1⦌) wF = w := by
        dsimp only [wF]
        rw [← SSet.yonedaEquiv_comp, hw_eq, Equiv.apply_symm_apply]
      have hwF_eq : EdgeIsEquivalence (SSet.Edge.mk' wF) :=
        edgeIsEquivalence_of_rightFibration_to_deltaZero (pullback.fst vMap q) (SSet.Edge.mk' wF)
      have hmap_eq : EdgeIsEquivalence ((SSet.Edge.mk' wF).map (ι_v ≫ φ)) := hwF_eq.map (ι_v ≫ φ)
      have hed : ((SSet.Edge.mk' wF).map (ι_v ≫ φ)).edge = ((SSet.Edge.mk' w).map φ).edge := by
        change φ.app (op ⦋1⦌) (ι_v.app (op ⦋1⦌) wF) = φ.app (op ⦋1⦌) w
        rw [hw_app]
      have hsrc' : φ.app (op ⦋0⦌) (E'_Λ.δ 1 w) = (ι_v ≫ φ).app (op ⦋0⦌) (F_v.δ 1 wF) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_v 1 wF]; rfl
      have htgt' : φ.app (op ⦋0⦌) (E'_Λ.δ 0 w) = (ι_v ≫ φ).app (op ⦋0⦌) (F_v.δ 0 wF) := by
        rw [← hw_app, ← SSet.δ_naturality_apply ι_v 0 wF]; rfl
      have hcast := EdgeIsEquivalence.castEndpoints hmap_eq hsrc' htgt'
      have heq_edge : SSet.Edge.castEndpoints hsrc' htgt'
          ((SSet.Edge.mk' wF).map (ι_v ≫ φ)) = (SSet.Edge.mk' w).map φ := by
        apply SSet.Edge.ext
        rw [SSet.Edge.castEndpoints_edge]
        exact hed
      rwa [heq_edge] at hcast
  -- Step 5: Upgrade pointwise equivalence to an equivalence in `(ihom E'_Λ).obj Q.obj`.
  have : SSet.Quasicategory Q.obj := Q.property
  have he_η_equiv : EdgeIsEquivalence (SSet.Edge.mk' e_η) :=
    pointwiseEquivalence_isEquivalence E'_Λ e_η hpt_equiv
  -- Step 6: Lift `φ` across `e_η` along the `QCatIsofibration` `functorQCatRestriction j Q`.
  have : Mono j := inferInstance
  have hisofib : QCatIsofibration (functorQCatRestriction j Q).hom :=
    qcatIsofibration_functorQCatRestriction j Q
  let l₀_vtx : ((ihom E').obj Q.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom E').obj Q.obj) (MonoidalClosed.curry' l₀)
  let φ_vtx : ((ihom E'_Λ).obj Q.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom E'_Λ).obj Q.obj) (MonoidalClosed.curry' φ)
  have hsrc_vtx : ((ihom E'_Λ).obj Q.obj).δ (1 : Fin 2) e_η =
      (functorQCatRestriction j Q).hom.app (op ⦋0⦌) l₀_vtx := by
    apply internalHomVertexMap_injective
    rw [(curried_homotopy_endpoints_and_eval η).1,
      internalHomVertexMap_functorQCatRestriction]
    dsimp only [η, l₀_vtx, l₀, internalHomVertexMap]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', ← Category.assoc, hH_Λ_zero,
      Category.assoc]
  have htgt_vtx : ((ihom E'_Λ).obj Q.obj).δ (0 : Fin 2) e_η = φ_vtx := by
    apply internalHomVertexMap_injective
    rw [(curried_homotopy_endpoints_and_eval η).2.1]
    dsimp only [η, φ_vtx, internalHomVertexMap]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', ← Category.assoc, hH_Λ_one,
      Category.id_comp]
  let e_η_cast : SSet.Edge ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) l₀_vtx) φ_vtx :=
    SSet.Edge.castEndpoints hsrc_vtx.symm htgt_vtx.symm (SSet.Edge.mk' e_η)
  have he_η_cast : EdgeIsEquivalence e_η_cast :=
    EdgeIsEquivalence.castEndpoints he_η_equiv hsrc_vtx.symm htgt_vtx.symm
  obtain ⟨vHat, hvHat⟩ :=
    @exists_vertex_lift_of_qcatIsofibration_of_edgeIsEquivalence_source
      _ _ _ hisofib (@quasicategory_ihom E'_Λ Q.obj Q.property) l₀_vtx φ_vtx e_η_cast he_η_cast
  refine ⟨internalHomVertexMap E' Q.obj vHat, ?_⟩
  rw [← internalHomVertexMap_functorQCatRestriction j Q vHat, hvHat]
  dsimp only [φ_vtx, internalHomVertexMap]
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

end GeneralRightFibrationLeftHornExt

/-! ## Section 4: Concrete instantiations for `underSliceLeftRoofRightEval` &
`overSliceRightRoofLeftEval` -/

section ConcreteRoofInstantiations

/-- Marked `rightHorn_ext` directly for `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x`
whenever it is a `LeftFibration`. -/
theorem underSliceLeftRoofRightEval_marked_rightHorn_ext
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌)
    [LeftFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x)]
    (Q : SSet.QCat.{u})
    (e : L.obj _⦋1⦌)
    (y : (pStarProd (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) Q.obj) _⦋0⦌)
    (hy : (pStarProdProj (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) Q.obj).app
      (op ⦋0⦌) y = L.obj.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) ⟶
      pullback (SSet.yonedaEquiv.symm (L.obj.δ (0 : Fin 2) e))
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x))
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
      pStarProd (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ L.obj)
    (hcomm : f ≫ pStarProdProj (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) Q.obj =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspecial : specialRightHornEdge f =
      pStarProdLiftOfRetraction (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x)
        Q.obj e y hy r) :
    ∃ lHat : pullback g (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι
        (pullback.fst g (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x)) ≫ lHat =
        (pullbackCompIso (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x)
          (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) Q.obj
            ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩ :=
  leftFibration_rightHorn_ext (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x)
    Q e y hy r n f g hcomm hspecial

/-- Marked `rightHorn_ext` for the pullback of
`underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell x)` along `ell : A ⟶ L`.
Matches the exact `hext₂` hypothesis of
`underSliceLeftRoofPullback_hcart_of_leftFibration_and_rightHorn_ext`. -/
theorem underSliceLeftRoofPullback_marked_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    [LeftFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))]
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
      pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))))
    (_hr : targetFiberIncl _ e ≫ r = 𝟙 _)
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd _ Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspecial : specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r) :
    ∃ lHat : pullback g _ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩ :=
  leftFibration_rightHorn_ext
    (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    Q e y hy r n f g hcomm hspecial

/-- Marked `leftHorn_ext` directly for `overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x`
whenever it is a `RightFibration`. -/
theorem overSliceRightRoofLeftEval_marked_leftHorn_ext
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌)
    [RightFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x)]
    (Q : SSet.QCat.{u})
    (e : L.obj _⦋1⦌)
    (y : (pStarProd (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) Q.obj) _⦋0⦌)
    (hy : (pStarProdProj (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) Q.obj).app
      (op ⦋0⦌) y = L.obj.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) ⟶
      pullback (SSet.yonedaEquiv.symm (L.obj.δ (1 : Fin 2) e))
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x))
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
      pStarProd (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ L.obj)
    (hcomm : f ≫ pStarProdProj (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) Q.obj =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspecial : specialLeftHornEdge f =
      pStarProdColiftOfRetraction (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x)
        Q.obj e y hy r) :
    ∃ lHat : pullback g (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι
        (pullback.fst g (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x)) ≫ lHat =
        (pullbackCompIso (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x)
          (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) Q.obj
            ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩ :=
  rightFibration_leftHorn_ext (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x)
    Q e y hy r n f g hcomm hspecial

/-- Marked `leftHorn_ext` for the pullback of
`overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell x)` along `ell : A ⟶ L`.
Matches the exact `hext₂` hypothesis of
`overSliceRightRoofPullback_hcoCart_of_rightFibration_and_leftHorn_ext`. -/
theorem overSliceRightRoofPullback_marked_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    [RightFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))]
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
      pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))))
    (_hr : sourceFiberIncl _ e ≫ r = 𝟙 _)
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd _ Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspecial : specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e y hy r) :
    ∃ lHat : pullback g _ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩ :=
  rightFibration_leftHorn_ext
    (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    Q e y hy r n f g hcomm hspecial

/-- Convenience wrapper discharging `hext₂` in
`underSliceLeftRoofPullback_hcart_of_leftFibration_and_rightHorn_ext`, leaving only `hext₁`. -/
theorem underSliceLeftRoofPullback_hcart_of_leftFibration_and_marked_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    [LeftFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))]
    (Q : SSet.QCat.{u})
    (hW : ∀ (b : A.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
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
                  (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
                underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 0 e)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
          (vfMarkedPStarProd
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
          (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f =
          ((pStarProdPrecompToMarked
            (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
            (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌)
            (pStarProdLiftOfRetraction _ Q.obj e y hy r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
                ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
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
          (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌) u) :=
  underSliceLeftRoofPullback_hcart_of_leftFibration_and_rightHorn_ext ell x Q hW e y hy
    (underSliceLeftRoofPullback_marked_rightHorn_ext ell x Q e y hy) hext₁

/-- Convenience wrapper discharging `hext₂` in
`overSliceRightRoofPullback_hcoCart_of_rightFibration_and_leftHorn_ext`, leaving only `hext₁`. -/
theorem overSliceRightRoofPullback_hcoCart_of_rightFibration_and_marked_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    [RightFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))]
    (Q : SSet.QCat.{u})
    (hW : ∀ (b : A.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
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
                  (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
                overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])))
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 1 e)
    (hext₁ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ)
        (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
          (vfMarkedPStarProd
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
          (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f =
          ((pStarProdPrecompToMarked
            (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
            (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
            (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌)
            (pStarProdColiftOfRetraction _ Q.obj e y hy r)) →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
                ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩) :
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
          (pullback.lift_fst _ _ _) Q.obj hW).app (op ⦋1⦌) u) :=
  overSliceRightRoofPullback_hcoCart_of_rightFibration_and_leftHorn_ext ell x Q hW e y hy
    (overSliceRightRoofPullback_marked_leftHorn_ext ell x Q e y hy) hext₁

end ConcreteRoofInstantiations

end RoofMarkedHornExtensions
end Infinity
end LeanLCAExactChallenge
