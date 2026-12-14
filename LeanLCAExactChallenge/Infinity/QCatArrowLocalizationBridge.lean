/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparisonBridge
import LeanLCAExactChallenge.Infinity.EndpointFiberHigherRelativeLift
import LeanLCAExactChallenge.Infinity.JoyalDiagramProjection
import LeanLCAExactChallenge.Infinity.JoyalLeftFibration
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationStability
import LeanLCAExactChallenge.Infinity.QCatAcyclicIsofibrationFactorization
import LeanLCAExactChallenge.Infinity.QCatFunctorLocalization
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.SSetDiagonalLocalization

/-!
# Arrow Localization & Right-Fibration / Base-Change Localization Bridge

This module bridges `QCatLeftFibrationLocalization` to right-fibration base-change, over/under
slice base-change, and arrow-quasicategory localization (`K = Δ[1]`):

1. **Section 1 (`SimplicialOpDualityForLocalization`)**:
   - Defines `opEdgeMarking` and constructs the canonical isomorphism
     `ihomOpIso : ((ihom A).obj B).op ≅ (ihom A.op).obj B.op` and its restriction
     `relativeInternalHomOpIso : (relativeInternalHom W Q).op ≅ relativeInternalHom (opEdgeMarking W) Q.op`.
   - Proves `mappingLocalization_op` and `mappingLocalization_op_iff`:
     `MappingQuasicategoryLocalizationProperty W ell ↔
       MappingQuasicategoryLocalizationProperty (opEdgeMarking W) (opQCatMap ell)`.

2. **Section 2 (`RightFibrationAndBaseChangeLocalization`)**:
   - Proves invariance of `MappingQuasicategoryLocalizationProperty` under domain/codomain
     isomorphisms and arbitrary `IsPullback` squares.
   - Proves general opposite duality (`rightFibration_pullback_mappingLocalization_of_op`),
     `2`-homotopy invariance of pullback localization along a `LeftFibration`, and uniqueness of
     `HasLeftFibrationPullbackLocalization` across equivalent mapping localizations.
   - Constructs `relativeCategoryData_op` and `nerveOpIso` and deduces unconditional
     `rightFibration_pullback_mappingLocalization` for every relative category `(C, R)` and
     `chainHomotopyLocalization_rightFibration_pullback_mappingLocalization`.

3. **Section 3 (`OverUnderSliceAndPushoutBaseChange`)**:
   - Specializes left- and right-fibration pullback localization to under-slices
     `edgeSourceFiberTarget`, `diagramUnderProjection`, and over-slices.
   - Proves two-step pullback base-change localization lemmas matching `PushoutCornerShape`
     and `PullbackCornerShape`.

4. **Section 4 (`ArrowLocalizationAndCalculusOfFractions`)**:
   - Defines `pointwiseArrowEdgeMarking` on `(ihom Δ[1]).obj A` and `ArrowRoofLocalizationData`
     packaging a roof / calculus-of-fractions marked deformation retraction onto `Fun(Δ[1], A)`.
   - Proves `ArrowRoofLocalizationData.mappingLocalization_arrow` and
     `ArrowRoofLocalizationData.isWhiskerLeftFullyFaithful_arrow`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Simplicial opposite duality for `MappingQuasicategoryLocalizationProperty` -/

section SimplicialOpDualityForLocalization

/-- Helper: any isomorphism in `SSet.QCat` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_qcatIso {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let _ : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory X X
  let _ : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory Y Y
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

private lemma rev_δ_zero_one :
    SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ (1 : Fin 2) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i; rfl

private lemma rev_δ_one_zero :
    SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i; rfl

/-- The opposite edge marking on `X.op`: an edge of `X.op` is marked iff its underlying edge
in `X` is marked in `W`. -/
def opEdgeMarking {X : SSet.{u}} (W : EdgeMarking X) : EdgeMarking X.op where
  marked e := W.marked (SSet.opObjEquiv e)
  id_marked x := by
    change W.marked (SSet.opObjEquiv (X.op.map (SimplexCategory.σ (0 : Fin 1)).op x))
    have hrev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) =
        SimplexCategory.σ (0 : Fin 1) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    change W.marked (X.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op
      (SSet.opObjEquiv x))
    rw [hrev]
    exact W.id_marked (SSet.opObjEquiv x)

/-- Reversing a `W`-inverting map yields an `(opEdgeMarking W)`-inverting map. -/
theorem invertsMarkedEdges_op {X Y : SSet.{u}} {W : EdgeMarking X} {F : X ⟶ Y}
    [SSet.Quasicategory Y]
    (hF : InvertsMarkedEdges W F) :
    InvertsMarkedEdges (opEdgeMarking W) (SSet.opFunctor.map F) := by
  intro e he
  have hFe : EdgeIsEquivalence ((SSet.Edge.mk' (SSet.opObjEquiv e)).map F) := hF _ he
  have hOp : EdgeIsEquivalence (edgeOp ((SSet.Edge.mk' (SSet.opObjEquiv e)).map F)) := hFe.op
  have h0 : SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (X.δ (0 : Fin 2) (SSet.opObjEquiv e))) =
      (SSet.opFunctor.map F).app (op ⦋0⦌) (X.op.δ (1 : Fin 2) e) := by
    change SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (X.map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.opObjEquiv e))) =
      SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (X.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op
        (SSet.opObjEquiv e)))
    rw [rev_δ_one_zero]
    rfl
  have h1 : SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (X.δ (1 : Fin 2) (SSet.opObjEquiv e))) =
      (SSet.opFunctor.map F).app (op ⦋0⦌) (X.op.δ (0 : Fin 2) e) := by
    change SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (X.map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.opObjEquiv e))) =
      SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (X.map (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op
        (SSet.opObjEquiv e)))
    rw [rev_δ_zero_one]
    rfl
  have h0' : (SSet.opFunctor.map F).app (op ⦋0⦌) (X.op.δ (1 : Fin 2) e) =
      F.app (op ⦋0⦌) (X.δ (0 : Fin 2) (SSet.opObjEquiv e)) := h0.symm
  have h1' : (SSet.opFunctor.map F).app (op ⦋0⦌) (X.op.δ (0 : Fin 2) e) =
      F.app (op ⦋0⦌) (X.δ (1 : Fin 2) (SSet.opObjEquiv e)) := h1.symm
  have hCast := hOp.castEndpoints h0' h1'
  have heq : SSet.Edge.castEndpoints h0' h1' (edgeOp ((SSet.Edge.mk' (SSet.opObjEquiv e)).map F)) =
      (SSet.Edge.mk' e).map (SSet.opFunctor.map F) := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge]
    rfl
  rw [← heq]
  exact hCast

/-- Conversely, if `SSet.opFunctor.map F` inverts `opEdgeMarking W`, then `F` inverts `W`. -/
theorem invertsMarkedEdges_of_op {X Y : SSet.{u}} {W : EdgeMarking X} {F : X ⟶ Y}
    [SSet.Quasicategory Y]
    (hF : InvertsMarkedEdges (opEdgeMarking W) (SSet.opFunctor.map F)) :
    InvertsMarkedEdges W F := by
  intro e he
  have hmark : (opEdgeMarking W).marked (SSet.opObjEquiv.symm e) := by
    simpa [opEdgeMarking] using he
  have hFe : EdgeIsEquivalence
      ((SSet.Edge.mk' (SSet.opObjEquiv.symm e)).map (SSet.opFunctor.map F)) := hF _ hmark
  have hOp : EdgeIsEquivalence
      (edgeOp ((SSet.Edge.mk' (SSet.opObjEquiv.symm e)).map (SSet.opFunctor.map F))) := hFe.op
  have hMapped : EdgeIsEquivalence
      ((edgeOp ((SSet.Edge.mk' (SSet.opObjEquiv.symm e)).map (SSet.opFunctor.map F))).map
        (SSet.opFunctorCompOpFunctorIso.app Y).hom) := hOp.map _
  have h0 : (SSet.opFunctorCompOpFunctorIso.app Y).hom.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm ((SSet.opFunctor.map F).app (op ⦋0⦌)
        (X.op.δ (0 : Fin 2) (SSet.opObjEquiv.symm e)))) =
      F.app (op ⦋0⦌) (X.δ (1 : Fin 2) e) := by
    change F.app (op ⦋0⦌) (X.map (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op e) =
      F.app (op ⦋0⦌) (X.map (SimplexCategory.δ (1 : Fin 2)).op e)
    rw [rev_δ_zero_one]
    rfl
  have h1 : (SSet.opFunctorCompOpFunctorIso.app Y).hom.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm ((SSet.opFunctor.map F).app (op ⦋0⦌)
        (X.op.δ (1 : Fin 2) (SSet.opObjEquiv.symm e)))) =
      F.app (op ⦋0⦌) (X.δ (0 : Fin 2) e) := by
    change F.app (op ⦋0⦌) (X.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op e) =
      F.app (op ⦋0⦌) (X.map (SimplexCategory.δ (0 : Fin 2)).op e)
    rw [rev_δ_one_zero]
    rfl
  have h0' : F.app (op ⦋0⦌) (X.δ (1 : Fin 2) e) =
      (SSet.opFunctorCompOpFunctorIso.app Y).hom.app (op ⦋0⦌)
        ((SSet.opFunctor.map F).app (op ⦋0⦌) (X.op.δ (0 : Fin 2) (SSet.opObjEquiv.symm e))) :=
    h0.symm
  have h1' : F.app (op ⦋0⦌) (X.δ (0 : Fin 2) e) =
      (SSet.opFunctorCompOpFunctorIso.app Y).hom.app (op ⦋0⦌)
        ((SSet.opFunctor.map F).app (op ⦋0⦌) (X.op.δ (1 : Fin 2) (SSet.opObjEquiv.symm e))) :=
    h1.symm
  have hCast := hMapped.castEndpoints h0' h1'
  have heq : SSet.Edge.castEndpoints h0' h1'
      ((edgeOp ((SSet.Edge.mk' (SSet.opObjEquiv.symm e)).map (SSet.opFunctor.map F))).map
        (SSet.opFunctorCompOpFunctorIso.app Y).hom) = (SSet.Edge.mk' e).map F := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge]
    rfl
  rw [← heq]
  exact hCast

/-- Inverse to `ihomOpHom A B : ((ihom A).obj B).op ⟶ (ihom A.op).obj B.op`. -/
def ihomOpInv (A B : SSet.{u}) :
    (ihom A.op).obj B.op ⟶ ((ihom A).obj B).op :=
  (SSet.opFunctorCompOpFunctorIso.app ((ihom A.op).obj B.op)).inv ≫
    SSet.opFunctor.map
      (MonoidalClosed.curry
        ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ ((ihom A.op).obj B.op).op ≫
          (tensorOpIso A.op ((ihom A.op).obj B.op)).inv ≫
          SSet.opFunctor.map ((ihom.ev A.op).app B.op) ≫
          (SSet.opFunctorCompOpFunctorIso.app B).hom))

/-- Helper: naturality of `(tensorOpIso X _).inv` in the second factor. -/
private lemma tensorOpIso_inv_natural_right {X Y Z : SSet.{u}} (g : Y ⟶ Z) :
    (X.op ◁ SSet.opFunctor.map g) ≫ (tensorOpIso X Z).inv =
      (tensorOpIso X Y).inv ≫ SSet.opFunctor.map (X ◁ g) := by
  ext U p; rfl

/-- Canonical isomorphism `((ihom A).obj B).op ≅ (ihom A.op).obj B.op`. -/
def ihomOpIso (A B : SSet.{u}) :
    ((ihom A).obj B).op ≅ (ihom A.op).obj B.op where
  hom := ihomOpHom A B
  inv := ihomOpInv A B
  hom_inv_id := by
    have hInner : SSet.opFunctor.map (ihomOpHom A B ≫ ihomOpInv A B) ≫
        (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom =
        (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom := by
      let g : ((ihom A.op).obj B.op).op ⟶ (ihom A).obj B :=
        MonoidalClosed.curry
          ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ ((ihom A.op).obj B.op).op ≫
            (tensorOpIso A.op ((ihom A.op).obj B.op)).inv ≫
            SSet.opFunctor.map ((ihom.ev A.op).app B.op) ≫
            (SSet.opFunctorCompOpFunctorIso.app B).hom)
      have hNatG : SSet.opFunctor.map (SSet.opFunctor.map g) ≫
          (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom =
          (SSet.opFunctorCompOpFunctorIso.app ((ihom A.op).obj B.op).op).hom ≫ g :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality g
      have hStep : SSet.opFunctor.map (ihomOpInv A B) ≫
          (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom = g := by
        change SSet.opFunctor.map
            ((SSet.opFunctorCompOpFunctorIso.app ((ihom A.op).obj B.op)).inv ≫
              SSet.opFunctor.map g) ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom = g
        rw [Functor.map_comp, Category.assoc, hNatG, ← Category.assoc]
        have hcancel : SSet.opFunctor.map
            (SSet.opFunctorCompOpFunctorIso.app ((ihom A.op).obj B.op)).inv ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom A.op).obj B.op).op).hom = 𝟙 _ := by
          ext U x; rfl
        rw [hcancel, Category.id_comp]
      rw [Functor.map_comp, Category.assoc, hStep]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [g]
      rw [MonoidalClosed.uncurry_curry]
      have h1 : (A ◁ SSet.opFunctor.map (ihomOpHom A B)) ≫
          ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ ((ihom A.op).obj B.op).op) =
          ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ ((ihom A).obj B).op.op) ≫
            (A.op.op ◁ SSet.opFunctor.map (ihomOpHom A B)) := by
        exact (MonoidalCategory.whisker_exchange
          (SSet.opFunctorCompOpFunctorIso.app A).inv
          (SSet.opFunctor.map (ihomOpHom A B))).symm
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (A.op.op ◁ _),
        tensorOpIso_inv_natural_right (ihomOpHom A B), Category.assoc,
        ← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp]
      have hEv : (A.op ◁ ihomOpHom A B) ≫ (ihom.ev A.op).app B.op =
          (tensorOpIso A ((ihom A).obj B)).inv ≫ SSet.opFunctor.map ((ihom.ev A).app B) := by
        dsimp only [ihomOpHom]
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      rw [hEv]
      ext U p
      rfl
    have hNat := SSet.opFunctorCompOpFunctorIso.inv.naturality (ihomOpHom A B ≫ ihomOpInv A B)
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hNat
    have hEq : (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (ihomOpHom A B ≫ ihomOpInv A B)) ≫
        (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).hom =
        𝟙 (((ihom A).obj B).op) := by
      have hcancel : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).inv ≫
          (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).hom = 𝟙 _ := by
        ext U x; rfl
      have hcancel2 : (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).inv ≫
          SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom = 𝟙 _ := by
        ext U x; rfl
      calc
        (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).inv ≫
            SSet.opFunctor.map (SSet.opFunctor.map (ihomOpHom A B ≫ ihomOpInv A B)) ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).hom
            = (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).inv ≫
              SSet.opFunctor.map (SSet.opFunctor.map (ihomOpHom A B ≫ ihomOpInv A B) ≫
                (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom) ≫
              SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).inv ≫
              (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).hom := by
              rfl
        _ = (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).inv ≫
              SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B)).hom ≫
              𝟙 _ := by
              rw [hInner, hcancel]
        _ = 𝟙 _ := by
              rw [Category.comp_id, hcancel2]
    calc
      ihomOpHom A B ≫ ihomOpInv A B
          = (ihomOpHom A B ≫ ihomOpInv A B) ≫
            ((SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).inv ≫
              (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).hom) := by
            rw [Iso.inv_hom_id, Category.comp_id]
      _ = (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).inv ≫
            SSet.opFunctor.map (SSet.opFunctor.map (ihomOpHom A B ≫ ihomOpInv A B)) ≫
            (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj B).op).hom := by
            rw [← Category.assoc]
            change ((ihomOpHom A B ≫ ihomOpInv A B) ≫
                SSet.opFunctorCompOpFunctorIso.inv.app ((ihom A).obj B).op) ≫ _ = _
            rw [hNat, Category.assoc]
            rfl
      _ = 𝟙 _ := hEq
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [ihomOpHom, ihomOpInv]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev]
    let g : ((ihom A.op).obj B.op).op ⟶ (ihom A).obj B :=
      MonoidalClosed.curry
        ((SSet.opFunctorCompOpFunctorIso.app A).inv ▷ ((ihom A.op).obj B.op).op ≫
          (tensorOpIso A.op ((ihom A.op).obj B.op)).inv ≫
          SSet.opFunctor.map ((ihom.ev A.op).app B.op) ≫
          (SSet.opFunctorCompOpFunctorIso.app B).hom)
    change (A.op ◁ ((SSet.opFunctorCompOpFunctorIso.app ((ihom A.op).obj B.op)).inv ≫
        SSet.opFunctor.map g)) ≫
      (tensorOpIso A ((ihom A).obj B)).inv ≫ SSet.opFunctor.map ((ihom.ev A).app B) =
      (ihom.ev A.op).app B.op
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← Category.assoc (A.op ◁ SSet.opFunctor.map g),
      tensorOpIso_inv_natural_right g, Category.assoc,
      ← Functor.map_comp]
    have hEv : (A ◁ g) ≫ (ihom.ev A).app B =
        (SSet.opFunctorCompOpFunctorIso.app A).inv ▷ ((ihom A.op).obj B.op).op ≫
          (tensorOpIso A.op ((ihom A.op).obj B.op)).inv ≫
          SSet.opFunctor.map ((ihom.ev A.op).app B.op) ≫
          (SSet.opFunctorCompOpFunctorIso.app B).hom := by
      dsimp only [g]
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    rw [hEv]
    ext U p
    rfl

@[simp]
lemma ihomOpIso_hom (A B : SSet.{u}) : (ihomOpIso A B).hom = ihomOpHom A B := rfl

lemma ihomOpHom_inv_apply (A B : SSet.{u}) (U : SimplexCategoryᵒᵖ)
    (x : ((ihom A.op).obj B.op).obj U) :
    (ihomOpHom A B).app U ((ihomOpInv A B).app U x) = x :=
  congrArg (fun φ : (ihom A.op).obj B.op ⟶ (ihom A.op).obj B.op ↦ φ.app U x)
    (ihomOpIso A B).inv_hom_id

/-- Naturality of `ihomOpHom` in the first (contravariant) variable. -/
lemma ihomOpHom_natural_left {A A' B : SSet.{u}} (f : A ⟶ A') :
    SSet.opFunctor.map (internalHomPrecomp f B) ≫ ihomOpHom A B =
      ihomOpHom A' B ≫ internalHomPrecomp (SSet.opFunctor.map f) B.op := by
  apply MonoidalClosed.uncurry_injective
  ext U p
  rfl

/-- Naturality of `ihomOpHom` in the second (covariant) variable. -/
lemma ihomOpHom_natural_right {A B B' : SSet.{u}} (g : B ⟶ B') :
    SSet.opFunctor.map ((ihom A).map g) ≫ ihomOpHom A B' =
      ihomOpHom A B ≫ (ihom A.op).map (SSet.opFunctor.map g) := by
  apply MonoidalClosed.uncurry_injective
  ext U p
  rfl

/-- Vertex map compatibility of `ihomOpHom`: for every vertex `v` of `((ihom A).obj B).op`,
the map represented by `(ihomOpHom A B).app (op ⦋0⦌) v` is `SSet.opFunctor.map` of the map
represented by `SSet.opObjEquiv v`. -/
lemma internalHomVertexMap_ihomOpHom {A B : SSet.{u}}
    (v : ((ihom A).obj B).op _⦋0⦌) :
    internalHomVertexMap A.op B.op ((ihomOpHom A B).app (op ⦋0⦌) v) =
      SSet.opFunctor.map (internalHomVertexMap A B (SSet.opObjEquiv v)) := by
  let f : A ⟶ B := internalHomVertexMap A B (SSet.opObjEquiv v)
  have hv : v = SSet.opObjEquiv.symm
      (SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' f)) := by
    apply SSet.opObjEquiv.injective
    simp only [Equiv.apply_symm_apply, f, internalHomVertexMap, MonoidalClosed.curry'_uncurry',
      Equiv.apply_symm_apply]
  conv_lhs => rw [hv]
  rw [ihomOpHom_vertex f]
  simp only [internalHomVertexMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  rfl

/-- A vertex `v` of `((ihom X).obj Q).op` lies in `(relativeInternalHom W Q).op` iff its image
under `ihomOpHom X Q` lies in `relativeInternalHom (opEdgeMarking W) Q.op`. -/
lemma ihomOpHom_mem_relativeInternalHom_zero_iff {X Q : SSet.{u}} (W : EdgeMarking X)
    [SSet.Quasicategory Q]
    (v : ((ihom X).obj Q).op _⦋0⦌) :
    (ihomOpHom X Q).app (op ⦋0⦌) v ∈ (relativeInternalHom (opEdgeMarking W) Q.op).obj (op ⦋0⦌) ↔
      SSet.opObjEquiv v ∈ (relativeInternalHom W Q).obj (op ⦋0⦌) := by
  rw [mem_relativeInternalHom_zero_iff, mem_relativeInternalHom_zero_iff,
    internalHomVertexMap_ihomOpHom]
  exact ⟨invertsMarkedEdges_of_op, invertsMarkedEdges_op⟩

/-- Restriction of `ihomOpIso X Q` to the full relative mapping subcomplexes:
`(relativeInternalHom W Q : SSet.{u}).op ≅ (relativeInternalHom (opEdgeMarking W) Q.op : SSet.{u})`. -/
def relativeInternalHomOpIso {X : SSet.{u}} (W : EdgeMarking X) (Q : SSet.{u})
    [SSet.Quasicategory Q] :
    (relativeInternalHom W Q : SSet.{u}).op ≅
      (relativeInternalHom (opEdgeMarking W) Q.op : SSet.{u}) := by
  have hhom : SSet.Subcomplex.range
      (SSet.opFunctor.map (relativeInternalHom W Q).ι ≫ ihomOpHom X Q) ≤
      relativeInternalHom (opEdgeMarking W) Q.op := by
    rintro U _ ⟨s, rfl⟩ i
    let v : ((ihom X).obj Q).op _⦋0⦌ :=
      ((ihom X).obj Q).op.map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((SSet.opFunctor.map (relativeInternalHom W Q).ι).app U s)
    have hv_nat : ((ihom X.op).obj Q.op).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((SSet.opFunctor.map (relativeInternalHom W Q).ι ≫ ihomOpHom X Q).app U s) =
        (ihomOpHom X Q).app (op ⦋0⦌) v := by
      exact (NatTrans.naturality_apply (ihomOpHom X Q) (SimplexCategory.const ⦋0⦌ U.unop i).op _).symm
    rw [hv_nat, ← mem_relativeInternalHom_zero_iff, ihomOpHom_mem_relativeInternalHom_zero_iff]
    have hs : SSet.opObjEquiv ((SSet.opFunctor.map (relativeInternalHom W Q).ι).app U s) ∈
        (relativeInternalHom W Q).obj (op (SimplexCategory.rev.obj U.unop)) := s.property
    have hconst : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop i) =
        SimplexCategory.const ⦋0⦌ (SimplexCategory.rev.obj U.unop) i.rev := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
      change Fin 1 at j
      obtain rfl := Subsingleton.elim j 0
      rfl
    have hmem := (mem_fullSubcomplexOnVertices_iff ((ihom X).obj Q) _ _).1 hs i.rev
    rw [mem_relativeInternalHom_zero_iff]
    change InvertsMarkedEdges W
      (internalHomVertexMap X Q
        (((ihom X).obj Q).map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop i)).op
          (SSet.opObjEquiv ((SSet.opFunctor.map (relativeInternalHom W Q).ι).app U s))))
    rw [hconst]
    exact hmem
  have hinv : SSet.Subcomplex.range
      ((relativeInternalHom (opEdgeMarking W) Q.op).ι ≫ (ihomOpIso X Q).inv) ≤
      (relativeInternalHom W Q).op := by
    rintro ⟨m⟩ _ ⟨s, rfl⟩
    change SSet.opObjEquiv (((ihomOpIso X Q).inv).app (op m) s.val) ∈
      (relativeInternalHom W Q).obj (op (SimplexCategory.rev.obj m))
    intro i
    let j : Fin (m.len + 1) := i.rev
    have hconst : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ m j) =
        SimplexCategory.const ⦋0⦌ (SimplexCategory.rev.obj m) i := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      change Fin 1 at k
      obtain rfl := Subsingleton.elim k 0
      simp [j]
    have hsj : ((ihom X.op).obj Q.op).map (SimplexCategory.const ⦋0⦌ m j).op s.val ∈
        (relativeInternalHom (opEdgeMarking W) Q.op).obj (op ⦋0⦌) := by
      rw [mem_relativeInternalHom_zero_iff]
      exact (mem_fullSubcomplexOnVertices_iff ((ihom X.op).obj Q.op) _ _).1 s.property j
    let v : ((ihom X).obj Q).op _⦋0⦌ :=
      ((ihom X).obj Q).op.map (SimplexCategory.const ⦋0⦌ m j).op
        (((ihomOpIso X Q).inv).app (op m) s.val)
    have hv_img : (ihomOpHom X Q).app (op ⦋0⦌) v =
        ((ihom X.op).obj Q.op).map (SimplexCategory.const ⦋0⦌ m j).op s.val := by
      dsimp only [v]
      rw [NatTrans.naturality_apply (ihomOpHom X Q) (SimplexCategory.const ⦋0⦌ m j).op]
      exact congrArg (((ihom X.op).obj Q.op).map (SimplexCategory.const ⦋0⦌ m j).op)
        (ihomOpHom_inv_apply X Q (op m) s.val)
    have hv_mem : SSet.opObjEquiv v ∈ (relativeInternalHom W Q).obj (op ⦋0⦌) := by
      rw [← ihomOpHom_mem_relativeInternalHom_zero_iff W v, hv_img]
      exact hsj
    rw [mem_relativeInternalHom_zero_iff] at hv_mem
    change InvertsMarkedEdges W
      (internalHomVertexMap X Q
        (((ihom X).obj Q).map (SimplexCategory.const ⦋0⦌ (SimplexCategory.rev.obj m) i).op
          (SSet.opObjEquiv (((ihomOpIso X Q).inv).app (op m) s.val))))
    rw [← hconst]
    exact hv_mem
  refine
    { hom := SSet.Subcomplex.lift
        (SSet.opFunctor.map (relativeInternalHom W Q).ι ≫ ihomOpHom X Q) hhom
      inv := SSet.Subcomplex.lift
        ((relativeInternalHom (opEdgeMarking W) Q.op).ι ≫ (ihomOpIso X Q).inv) hinv
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono ((relativeInternalHom W Q).op).ι).1
    rw [Category.id_comp, Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc]
    change (SSet.Subcomplex.lift _ hhom ≫ (relativeInternalHom (opEdgeMarking W) Q.op).ι) ≫
        (ihomOpIso X Q).inv =
      ((relativeInternalHom W Q).op).ι
    rw [SSet.Subcomplex.lift_ι, Category.assoc]
    change SSet.opFunctor.map (relativeInternalHom W Q).ι ≫
        ((ihomOpIso X Q).hom ≫ (ihomOpIso X Q).inv) =
      ((relativeInternalHom W Q).op).ι
    rw [(ihomOpIso X Q).hom_inv_id, Category.comp_id]
    rfl
  · apply (cancel_mono (relativeInternalHom (opEdgeMarking W) Q.op).ι).1
    rw [Category.id_comp, Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc]
    change (SSet.Subcomplex.lift _ hinv ≫ ((relativeInternalHom W Q).op).ι) ≫ ihomOpHom X Q =
      (relativeInternalHom (opEdgeMarking W) Q.op).ι
    rw [SSet.Subcomplex.lift_ι, Category.assoc]
    change (relativeInternalHom (opEdgeMarking W) Q.op).ι ≫
        ((ihomOpIso X Q).inv ≫ (ihomOpIso X Q).hom) =
      (relativeInternalHom (opEdgeMarking W) Q.op).ι
    rw [(ihomOpIso X Q).inv_hom_id, Category.comp_id]

@[reassoc]
lemma relativeInternalHomOpIso_hom_ι {X : SSet.{u}} (W : EdgeMarking X) (Q : SSet.{u})
    [SSet.Quasicategory Q] :
    (relativeInternalHomOpIso W Q).hom ≫ (relativeInternalHom (opEdgeMarking W) Q.op).ι =
      SSet.opFunctor.map (relativeInternalHom W Q).ι ≫ ihomOpHom X Q :=
  by simp [relativeInternalHomOpIso]

/-- **Simplicial opposite duality for mapping-quasicategory localizations**:
if `ell : A ⟶ L` is a `MappingQuasicategoryLocalizationProperty` map at `W`, then
`opQCatMap ell : opQCat A ⟶ opQCat L` is a `MappingQuasicategoryLocalizationProperty` map at
`opEdgeMarking W`. -/
theorem mappingLocalization_op
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) :
    MappingQuasicategoryLocalizationProperty (opEdgeMarking W) (opQCatMap ell) := by
  have : SSet.Quasicategory L.obj := L.property
  have hInv : InvertsMarkedEdges (opEdgeMarking W) (opQCatMap ell).hom :=
    invertsMarkedEdges_op hLoc.inverts
  refine ⟨hInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory Q.obj.op := inferInstance
  have : SSet.Quasicategory ((ihom L.obj).obj Q.obj.op) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom A.obj).obj Q.obj.op) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom L.obj.op).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom A.obj.op).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom L.obj.op).obj Q.obj.op.op) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom A.obj.op).obj Q.obj.op.op) := quasicategory_ihom
  obtain ⟨data⟩ := hLoc.universal (opQCat Q)
  have hOpEquiv : IsBicategoricalEquivalence
      (opQCatMap (ObjectProperty.homMk data.comparison :
        internalHomQCat L.obj Q.obj.op data.sourceQuasicategory ⟶
          relativeInternalHomQCat W Q.obj.op data.targetQuasicategory)) :=
    isBicategoricalEquivalence_opQCatMap data.isEquivalence
  let eQ : Q.obj.op.op ≅ Q.obj := SSet.opFunctorCompOpFunctorIso.app Q.obj
  let srcIso : ((ihom L.obj.op).obj Q.obj) ≅ ((ihom L.obj).obj Q.obj.op).op :=
    (ihom L.obj.op).mapIso eQ.symm ≪≫ (ihomOpIso L.obj Q.obj.op).symm
  have htgt_hom : SSet.Subcomplex.range
      ((relativeInternalHom (opEdgeMarking W) Q.obj.op.op).ι ≫ (ihom A.obj.op).map eQ.hom) ≤
      relativeInternalHom (opEdgeMarking W) Q.obj := by
    rintro U _ ⟨s, rfl⟩ i
    have hs := (mem_fullSubcomplexOnVertices_iff _ _ _).1 s.property i
    have hnat : ((ihom A.obj.op).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((ihom A.obj.op).map eQ.hom).app U s.val) =
        ((ihom A.obj.op).map eQ.hom).app (op ⦋0⦌)
          (((ihom A.obj.op).obj Q.obj.op.op).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val) :=
      (NatTrans.naturality_apply ((ihom A.obj.op).map eQ.hom) _ s.val).symm
    change InvertsMarkedEdges (opEdgeMarking W) (internalHomVertexMap A.obj.op Q.obj
      (((ihom A.obj.op).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((ihom A.obj.op).map eQ.hom).app U s.val)))
    rw [hnat]
    intro e he
    have hmap : internalHomVertexMap A.obj.op Q.obj
        (((ihom A.obj.op).map eQ.hom).app (op ⦋0⦌)
          (((ihom A.obj.op).obj Q.obj.op.op).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val)) =
        internalHomVertexMap A.obj.op Q.obj.op.op
          (((ihom A.obj.op).obj Q.obj.op.op).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val) ≫
          eQ.hom := by
      dsimp only [internalHomVertexMap]
      rw [unitHomEquiv_symm_natural]
      dsimp only [MonoidalClosed.uncurry']
      rw [Category.assoc, MonoidalClosed.uncurry_natural_right]
    rw [hmap]
    exact (hs e he).map eQ.hom
  have htgt_inv : SSet.Subcomplex.range
      ((relativeInternalHom (opEdgeMarking W) Q.obj).ι ≫ (ihom A.obj.op).map eQ.inv) ≤
      relativeInternalHom (opEdgeMarking W) Q.obj.op.op := by
    rintro U _ ⟨s, rfl⟩ i
    have hs := (mem_fullSubcomplexOnVertices_iff _ _ _).1 s.property i
    have hnat : ((ihom A.obj.op).obj Q.obj.op.op).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((ihom A.obj.op).map eQ.inv).app U s.val) =
        ((ihom A.obj.op).map eQ.inv).app (op ⦋0⦌)
          (((ihom A.obj.op).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val) :=
      (NatTrans.naturality_apply ((ihom A.obj.op).map eQ.inv) _ s.val).symm
    change InvertsMarkedEdges (opEdgeMarking W) (internalHomVertexMap A.obj.op Q.obj.op.op
      (((ihom A.obj.op).obj Q.obj.op.op).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (((ihom A.obj.op).map eQ.inv).app U s.val)))
    rw [hnat]
    intro e he
    have hmap : internalHomVertexMap A.obj.op Q.obj.op.op
        (((ihom A.obj.op).map eQ.inv).app (op ⦋0⦌)
          (((ihom A.obj.op).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val)) =
        internalHomVertexMap A.obj.op Q.obj
          (((ihom A.obj.op).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val) ≫
          eQ.inv := by
      dsimp only [internalHomVertexMap]
      rw [unitHomEquiv_symm_natural]
      dsimp only [MonoidalClosed.uncurry']
      rw [Category.assoc, MonoidalClosed.uncurry_natural_right]
    rw [hmap]
    exact (hs e he).map eQ.inv
  let relEQIso : (relativeInternalHom (opEdgeMarking W) Q.obj.op.op : SSet.{u}) ≅
      (relativeInternalHom (opEdgeMarking W) Q.obj : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift _ htgt_hom
      inv := SSet.Subcomplex.lift _ htgt_inv
      hom_inv_id := by
        apply (cancel_mono (relativeInternalHom (opEdgeMarking W) Q.obj.op.op).ι).1
        rw [Category.id_comp, Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
          SSet.Subcomplex.lift_ι, Category.assoc, ← Functor.map_comp, eQ.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      inv_hom_id := by
        apply (cancel_mono (relativeInternalHom (opEdgeMarking W) Q.obj).ι).1
        rw [Category.id_comp, Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
          SSet.Subcomplex.lift_ι, Category.assoc, ← Functor.map_comp, eQ.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.comp_id] }
  let tgtIso : (relativeInternalHom W Q.obj.op : SSet.{u}).op ≅
      (relativeInternalHom (opEdgeMarking W) Q.obj : SSet.{u}) :=
    relativeInternalHomOpIso W Q.obj.op ≪≫ relEQIso
  let srcIsoQCat :
      internalHomQCat L.obj.op Q.obj (@quasicategory_ihom L.obj.op Q.obj Q.property) ≅
        opQCat (internalHomQCat L.obj Q.obj.op data.sourceQuasicategory) :=
    ObjectProperty.isoMk _ srcIso
  let tgtIsoQCat :
      opQCat (relativeInternalHomQCat W Q.obj.op data.targetQuasicategory) ≅
        relativeInternalHomQCat (opEdgeMarking W) Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory A.obj.op Q.obj Q.property _) :=
    ObjectProperty.isoMk _ tgtIso
  have hcomm :
      srcIsoQCat.hom ≫
        opQCatMap (ObjectProperty.homMk data.comparison :
          internalHomQCat L.obj Q.obj.op data.sourceQuasicategory ⟶
            relativeInternalHomQCat W Q.obj.op data.targetQuasicategory) ≫
        tgtIsoQCat.hom =
      (ObjectProperty.homMk
        (internalHomPrecompToRelative (opEdgeMarking W) (opQCatMap ell).hom Q.obj hInv) :
        internalHomQCat L.obj.op Q.obj (@quasicategory_ihom L.obj.op Q.obj Q.property) ⟶
          relativeInternalHomQCat (opEdgeMarking W) Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A.obj.op Q.obj Q.property _)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (opEdgeMarking W) Q.obj).ι).1
    change srcIso.hom ≫ SSet.opFunctor.map data.comparison ≫ tgtIso.hom ≫
        (relativeInternalHom (opEdgeMarking W) Q.obj).ι =
      internalHomPrecompToRelative (opEdgeMarking W) (opQCatMap ell).hom Q.obj hInv ≫
        (relativeInternalHom (opEdgeMarking W) Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion]
    change srcIso.hom ≫ SSet.opFunctor.map data.comparison ≫ tgtIso.hom ≫
        (relativeInternalHom (opEdgeMarking W) Q.obj).ι =
      internalHomPrecomp (SSet.opFunctor.map ell.hom) Q.obj
    dsimp only [tgtIso, Iso.trans_hom, relEQIso]
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
      relativeInternalHomOpIso_hom_ι_assoc]
    have hdata : SSet.opFunctor.map data.comparison ≫
        SSet.opFunctor.map (relativeInternalHom W Q.obj.op).ι =
        SSet.opFunctor.map (internalHomPrecomp ell.hom Q.obj.op) := by
      rw [← Functor.map_comp]
      exact congrArg SSet.opFunctor.map data.comparison_comp_inclusion
    rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map data.comparison), hdata]
    rw [← Category.assoc (SSet.opFunctor.map (internalHomPrecomp ell.hom Q.obj.op)),
      ihomOpHom_natural_left ell.hom]
    dsimp only [srcIso, Iso.trans_hom]
    rw [Category.assoc, Category.assoc, Iso.symm_hom, ← ihomOpIso_hom,
      ← Category.assoc (ihomOpIso L.obj Q.obj.op).inv,
      (ihomOpIso L.obj Q.obj.op).inv_hom_id, Category.id_comp]
    apply MonoidalClosed.uncurry_injective
    ext U p
    change eQ.hom.app U (eQ.inv.app U (((ihom.ev L.obj.op).app Q.obj).app U
      ((SSet.opFunctor.map ell.hom).app U p.1, p.2))) = _
    have hcancel := ConcreteCategory.congr_hom (NatTrans.congr_app eQ.inv_hom_id U)
      (((ihom.ev L.obj.op).app Q.obj).app U ((SSet.opFunctor.map ell.hom).app U p.1, p.2))
    exact hcancel
  have hEquiv : IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecompToRelative (opEdgeMarking W) (opQCatMap ell).hom Q.obj hInv) :
        internalHomQCat L.obj.op Q.obj (@quasicategory_ihom L.obj.op Q.obj Q.property) ⟶
          relativeInternalHomQCat (opEdgeMarking W) Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A.obj.op Q.obj Q.property _)) := by
    rw [← hcomm]
    exact (isBicategoricalEquivalence_of_qcatIso srcIsoQCat).comp
      (hOpEquiv.comp (isBicategoricalEquivalence_of_qcatIso tgtIsoQCat))
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional _ _ Q hInv hEquiv⟩

/-- Transfer `MappingQuasicategoryLocalizationProperty` across isomorphisms on the domain and
codomain that respect the edge markings. -/
theorem mappingLocalization_of_iso
    {A₁ L₁ A₂ L₂ : SSet.QCat.{u}}
    {W₁ : EdgeMarking A₁.obj} {W₂ : EdgeMarking A₂.obj}
    {ell₁ : A₁ ⟶ L₁} {ell₂ : A₂ ⟶ L₂}
    (eA : A₁ ≅ A₂) (eL : L₁ ≅ L₂)
    (hcomm : eA.hom ≫ ell₂ = ell₁ ≫ eL.hom)
    (hW : ∀ e : A₁.obj _⦋1⦌, W₁.marked e ↔ W₂.marked (eA.hom.hom.app (op ⦋1⦌) e))
    (hLoc : MappingQuasicategoryLocalizationProperty W₁ ell₁) :
    MappingQuasicategoryLocalizationProperty W₂ ell₂ := by
  have hInv : InvertsMarkedEdges W₂ ell₂.hom := by
    intro e he
    let e₁ : A₁.obj _⦋1⦌ := eA.inv.hom.app (op ⦋1⦌) e
    have he₁_img : eA.hom.hom.app (op ⦋1⦌) e₁ = e := by
      have h := congrArg (fun f : A₂ ⟶ A₂ ↦ f.hom.app (op ⦋1⦌) e) eA.inv_hom_id
      exact h
    have he₁ : W₁.marked e₁ := (hW e₁).2 (he₁_img.symm ▸ he)
    have hEq1 : EdgeIsEquivalence ((SSet.Edge.mk' e₁).map ell₁.hom) := hLoc.inverts e₁ he₁
    have hEq2 : EdgeIsEquivalence (((SSet.Edge.mk' e₁).map ell₁.hom).map eL.hom.hom) :=
      hEq1.map eL.hom.hom
    have h0 : ell₂.hom.app (op ⦋0⦌) (A₂.obj.δ (1 : Fin 2) e) =
        eL.hom.hom.app (op ⦋0⦌) (ell₁.hom.app (op ⦋0⦌) (A₁.obj.δ (1 : Fin 2) e₁)) := by
      have hc := congrArg (fun f : A₁ ⟶ L₂ ↦ f.hom.app (op ⦋0⦌) (A₁.obj.δ (1 : Fin 2) e₁)) hcomm
      change ell₂.hom.app (op ⦋0⦌) (A₂.obj.δ (1 : Fin 2) e) =
        (ell₁ ≫ eL.hom).hom.app (op ⦋0⦌) (A₁.obj.δ (1 : Fin 2) e₁)
      rw [← hc]
      change ell₂.hom.app (op ⦋0⦌) (A₂.obj.δ (1 : Fin 2) e) =
        ell₂.hom.app (op ⦋0⦌) (eA.hom.hom.app (op ⦋0⦌) (A₁.obj.δ (1 : Fin 2) e₁))
      have hnat := NatTrans.naturality_apply eA.hom.hom (SimplexCategory.δ (1 : Fin 2)).op e₁
      change ell₂.hom.app (op ⦋0⦌) (A₂.obj.map (SimplexCategory.δ (1 : Fin 2)).op e) =
        ell₂.hom.app (op ⦋0⦌) (eA.hom.hom.app (op ⦋0⦌) (A₁.obj.map (SimplexCategory.δ (1 : Fin 2)).op e₁))
      rw [hnat, he₁_img]
    have h1 : ell₂.hom.app (op ⦋0⦌) (A₂.obj.δ (0 : Fin 2) e) =
        eL.hom.hom.app (op ⦋0⦌) (ell₁.hom.app (op ⦋0⦌) (A₁.obj.δ (0 : Fin 2) e₁)) := by
      have hc := congrArg (fun f : A₁ ⟶ L₂ ↦ f.hom.app (op ⦋0⦌) (A₁.obj.δ (0 : Fin 2) e₁)) hcomm
      change ell₂.hom.app (op ⦋0⦌) (A₂.obj.δ (0 : Fin 2) e) =
        (ell₁ ≫ eL.hom).hom.app (op ⦋0⦌) (A₁.obj.δ (0 : Fin 2) e₁)
      rw [← hc]
      change ell₂.hom.app (op ⦋0⦌) (A₂.obj.δ (0 : Fin 2) e) =
        ell₂.hom.app (op ⦋0⦌) (eA.hom.hom.app (op ⦋0⦌) (A₁.obj.δ (0 : Fin 2) e₁))
      have hnat := NatTrans.naturality_apply eA.hom.hom (SimplexCategory.δ (0 : Fin 2)).op e₁
      change ell₂.hom.app (op ⦋0⦌) (A₂.obj.map (SimplexCategory.δ (0 : Fin 2)).op e) =
        ell₂.hom.app (op ⦋0⦌) (eA.hom.hom.app (op ⦋0⦌) (A₁.obj.map (SimplexCategory.δ (0 : Fin 2)).op e₁))
      rw [hnat, he₁_img]
    have hCast := hEq2.castEndpoints h0 h1
    have hEdge : SSet.Edge.castEndpoints h0 h1 (((SSet.Edge.mk' e₁).map ell₁.hom).map eL.hom.hom) =
        (SSet.Edge.mk' e).map ell₂.hom := by
      apply SSet.Edge.ext
      simp only [SSet.Edge.castEndpoints_edge]
      have hc := congrArg (fun f : A₁ ⟶ L₂ ↦ f.hom.app (op ⦋1⦌) e₁) hcomm
      change (ell₁ ≫ eL.hom).hom.app (op ⦋1⦌) e₁ = ell₂.hom.app (op ⦋1⦌) e
      rw [← hc]
      change ell₂.hom.app (op ⦋1⦌) (eA.hom.hom.app (op ⦋1⦌) e₁) = ell₂.hom.app (op ⦋1⦌) e
      rw [he₁_img]
    rw [← hEdge]
    exact hCast
  refine ⟨hInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom L₁.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom L₂.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom A₁.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom A₂.obj).obj Q.obj) := quasicategory_ihom
  obtain ⟨data⟩ := hLoc.universal Q
  -- Source iso: `Fun(L₂, Q) ≅ Fun(L₁, Q)` via precomposition with `eL.hom`.
  let srcIso : (ihom L₂.obj).obj Q.obj ≅ (ihom L₁.obj).obj Q.obj :=
    { hom := internalHomPrecomp eL.hom.hom Q.obj
      inv := internalHomPrecomp eL.inv.hom Q.obj
      hom_inv_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
        ext U p
        change ((ihom.ev L₂.obj).app Q.obj).app U
          (eL.hom.hom.app U (eL.inv.hom.app U p.1), p.2) = _
        have hc := congrArg (fun f : L₂ ⟶ L₂ ↦ f.hom.app U p.1) eL.inv_hom_id
        change eL.hom.hom.app U (eL.inv.hom.app U p.1) = p.1 at hc
        rw [hc]
        rfl
      inv_hom_id := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
        ext U p
        change ((ihom.ev L₁.obj).app Q.obj).app U
          (eL.inv.hom.app U (eL.hom.hom.app U p.1), p.2) = _
        have hc := congrArg (fun f : L₁ ⟶ L₁ ↦ f.hom.app U p.1) eL.hom_inv_id
        change eL.inv.hom.app U (eL.hom.hom.app U p.1) = p.1 at hc
        rw [hc]
        rfl }
  -- Target iso: `Fun_{W₁}(A₁, Q) ≅ Fun_{W₂}(A₂, Q)` via precomposition with `eA.inv`.
  have htgt_hom : ∀ e : A₂.obj _⦋1⦌, W₂.marked e → W₁.marked (eA.inv.hom.app (op ⦋1⦌) e) := by
    intro e he
    have hc : eA.hom.hom.app (op ⦋1⦌) (eA.inv.hom.app (op ⦋1⦌) e) = e :=
      congrArg (fun f : A₂ ⟶ A₂ ↦ f.hom.app (op ⦋1⦌) e) eA.inv_hom_id
    exact (hW _).2 (hc.symm ▸ he)
  have htgt_inv : ∀ e : A₁.obj _⦋1⦌, W₁.marked e → W₂.marked (eA.hom.hom.app (op ⦋1⦌) e) :=
    fun e he ↦ (hW e).1 he
  let tgtIso : (relativeInternalHom W₁ Q.obj : SSet.{u}) ≅
      (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
    { hom := relativeInternalHomPrecompOfMarking eA.inv.hom htgt_hom Q
      inv := relativeInternalHomPrecompOfMarking eA.hom.hom htgt_inv Q
      hom_inv_id := by
        apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
        rw [Category.id_comp, Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
        have hcomp : internalHomPrecomp eA.inv.hom Q.obj ≫ internalHomPrecomp eA.hom.hom Q.obj =
            𝟙 ((ihom A₁.obj).obj Q.obj) := by
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
          ext U p
          change ((ihom.ev A₁.obj).app Q.obj).app U
            (eA.inv.hom.app U (eA.hom.hom.app U p.1), p.2) = _
          have hc := congrArg (fun f : A₁ ⟶ A₁ ↦ f.hom.app U p.1) eA.hom_inv_id
          change eA.inv.hom.app U (eA.hom.hom.app U p.1) = p.1 at hc
          rw [hc]
          rfl
        rw [hcomp, Category.comp_id]
      inv_hom_id := by
        apply (cancel_mono (relativeInternalHom W₂ Q.obj).ι).1
        rw [Category.id_comp, Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
        have hcomp : internalHomPrecomp eA.hom.hom Q.obj ≫ internalHomPrecomp eA.inv.hom Q.obj =
            𝟙 ((ihom A₂.obj).obj Q.obj) := by
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
          ext U p
          change ((ihom.ev A₂.obj).app Q.obj).app U
            (eA.hom.hom.app U (eA.inv.hom.app U p.1), p.2) = _
          have hc := congrArg (fun f : A₂ ⟶ A₂ ↦ f.hom.app U p.1) eA.inv_hom_id
          change eA.hom.hom.app U (eA.inv.hom.app U p.1) = p.1 at hc
          rw [hc]
          rfl
        rw [hcomp, Category.comp_id] }
  let srcIsoQCat :
      internalHomQCat L₂.obj Q.obj (@quasicategory_ihom L₂.obj Q.obj Q.property) ≅
        internalHomQCat L₁.obj Q.obj data.sourceQuasicategory :=
    ObjectProperty.isoMk _ srcIso
  let tgtIsoQCat :
      relativeInternalHomQCat W₁ Q.obj data.targetQuasicategory ≅
        relativeInternalHomQCat W₂ Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory A₂.obj Q.obj Q.property W₂) :=
    ObjectProperty.isoMk _ tgtIso
  have hsq :
      srcIsoQCat.hom ≫
        (ObjectProperty.homMk data.comparison :
          internalHomQCat L₁.obj Q.obj data.sourceQuasicategory ⟶
            relativeInternalHomQCat W₁ Q.obj data.targetQuasicategory) ≫
        tgtIsoQCat.hom =
      (ObjectProperty.homMk (internalHomPrecompToRelative W₂ ell₂.hom Q.obj hInv) :
        internalHomQCat L₂.obj Q.obj (@quasicategory_ihom L₂.obj Q.obj Q.property) ⟶
          relativeInternalHomQCat W₂ Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A₂.obj Q.obj Q.property W₂)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₂ Q.obj).ι).1
    change srcIso.hom ≫ data.comparison ≫ tgtIso.hom ≫ (relativeInternalHom W₂ Q.obj).ι =
      internalHomPrecompToRelative W₂ ell₂.hom Q.obj hInv ≫ (relativeInternalHom W₂ Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion]
    dsimp only [srcIso, tgtIso]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc data.comparison,
      data.comparison_comp_inclusion]
    apply MonoidalClosed.uncurry_injective
    ext U p
    have hc : ell₁.hom.app U (eA.inv.hom.app U p.1) =
        eL.inv.hom.app U (ell₂.hom.app U p.1) := by
      have h1 : eA.inv ≫ ell₁ ≫ eL.hom = ell₂ := by
        rw [← hcomm, ← Category.assoc, eA.inv_hom_id, Category.id_comp]
      have h2 : eA.inv ≫ ell₁ = ell₂ ≫ eL.inv := by
        rw [← h1, Category.assoc, Category.assoc, eL.hom_inv_id, Category.comp_id]
      exact congrArg (fun f : A₂ ⟶ L₁ ↦ f.hom.app U p.1) h2
    change ((ihom.ev L₂.obj).app Q.obj).app U
      (eL.hom.hom.app U (ell₁.hom.app U (eA.inv.hom.app U p.1)), p.2) =
      ((ihom.ev L₂.obj).app Q.obj).app U (ell₂.hom.app U p.1, p.2)
    rw [hc]
    have hL : eL.hom.hom.app U (eL.inv.hom.app U (ell₂.hom.app U p.1)) = ell₂.hom.app U p.1 :=
      congrArg (fun f : L₂ ⟶ L₂ ↦ f.hom.app U (ell₂.hom.app U p.1)) eL.inv_hom_id
    rw [hL]
  have hEquiv : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecompToRelative W₂ ell₂.hom Q.obj hInv) :
        internalHomQCat L₂.obj Q.obj (@quasicategory_ihom L₂.obj Q.obj Q.property) ⟶
          relativeInternalHomQCat W₂ Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A₂.obj Q.obj Q.property W₂)) := by
    rw [← hsq]
    exact (isBicategoricalEquivalence_of_qcatIso srcIsoQCat).comp
      (data.isEquivalence.comp (isBicategoricalEquivalence_of_qcatIso tgtIsoQCat))
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional _ _ Q hInv hEquiv⟩

/-- **Simplicial opposite equivalence for mapping-quasicategory localizations**:
`ell` is a mapping localization at `W` iff `opQCatMap ell` is a mapping localization at
`opEdgeMarking W`. -/
theorem mappingLocalization_op_iff
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L} :
    MappingQuasicategoryLocalizationProperty W ell ↔
      MappingQuasicategoryLocalizationProperty (opEdgeMarking W) (opQCatMap ell) := by
  refine ⟨mappingLocalization_op, fun hOp ↦ ?_⟩
  have hOpOp := mappingLocalization_op hOp
  let eA : opQCat (opQCat A) ≅ A :=
    ObjectProperty.isoMk _ (SSet.opFunctorCompOpFunctorIso.app A.obj)
  let eL : opQCat (opQCat L) ≅ L :=
    ObjectProperty.isoMk _ (SSet.opFunctorCompOpFunctorIso.app L.obj)
  refine mappingLocalization_of_iso eA eL ?_ ?_ hOpOp
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (SSet.opFunctorCompOpFunctorIso.hom.naturality ell.hom).symm
  · intro e
    rfl

end SimplicialOpDualityForLocalization

/-! ## Section 2: Right-fibration pullback localization and general base-change stability -/

section RightFibrationAndBaseChangeLocalization

/-- `SSet.opFunctor` is a self-equivalence of `SSet.{u}`, hence preserves all limits (in particular
pullbacks). -/
def opFunctorSelfEquivalence : SSet.{u} ≌ SSet.{u} where
  functor := SSet.opFunctor
  inverse := SSet.opFunctor
  unitIso := SSet.opFunctorCompOpFunctorIso.symm
  counitIso := SSet.opFunctorCompOpFunctorIso
  functor_unitIso_comp X := by ext U x; rfl

instance : SSet.opFunctor.{u}.IsEquivalence :=
  opFunctorSelfEquivalence.{u}.isEquivalence_functor

/-- Any right fibration into a quasicategory has a quasicategory domain. -/
theorem quasicategory_of_rightFibration
    {X Y : SSet.{u}} (p : X ⟶ Y) [RightFibration p] [SSet.Quasicategory Y] :
    SSet.Quasicategory X :=
  SSet.quasicategory_of_innerFibration p

/-- Pullback of a right fibration along any morphism is a right fibration. -/
theorem rightFibration_of_isPullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) [RightFibration p] :
    RightFibration fst := by
  rw [rightFibration_iff_leftFibration_op]
  have : LeftFibration (SSet.opFunctor.map p) := leftFibration_op_of_rightFibration p
  exact leftFibration_of_isPullback (hpb.map SSet.opFunctor)

/-- A map `ell : A ⟶ L` with marking `W` satisfies left-fibration pullback localization when
pulling back along every `LeftFibration p : E ⟶ L.obj` yields a mapping-quasicategory localization
at `pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W`. -/
def HasLeftFibrationPullbackLocalization
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) : Prop :=
  ∀ {E : SSet.{u}} (p : E ⟶ L.obj) [LeftFibration p],
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : LeftFibration (pullback.fst ell.hom p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p)
    have : SSet.Quasicategory (pullback ell.hom p) :=
      quasicategory_of_leftFibration (pullback.fst ell.hom p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W)
      (ObjectProperty.homMk (pullback.snd ell.hom p) :
        (⟨pullback ell.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩)

/-- A map `ell : A ⟶ L` with marking `W` satisfies right-fibration pullback localization when
pulling back along every `RightFibration p : E ⟶ L.obj` yields a mapping-quasicategory localization
at `pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W`. -/
def HasRightFibrationPullbackLocalization
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) : Prop :=
  ∀ {E : SSet.{u}} (p : E ⟶ L.obj) [RightFibration p],
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory E := quasicategory_of_rightFibration p
    have : RightFibration (pullback.fst ell.hom p) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p)
    have : SSet.Quasicategory (pullback ell.hom p) :=
      quasicategory_of_rightFibration (pullback.fst ell.hom p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W)
      (ObjectProperty.homMk (pullback.snd ell.hom p) :
        (⟨pullback ell.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩)

/-- Transfer `HasLeftFibrationPullbackLocalization` from canonical `Limits.pullback` to any
`IsPullback` square. -/
theorem leftFibration_isPullback_mappingLocalization
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLF : HasLeftFibrationPullbackLocalization W ell)
    {P E : SSet.{u}} {fst : P ⟶ A.obj} {snd : P ⟶ E} {p : E ⟶ L.obj}
    [LeftFibration p] (hpb : IsPullback fst snd ell.hom p) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : LeftFibration fst := leftFibration_of_isPullback hpb
    have : SSet.Quasicategory P := quasicategory_of_leftFibration fst
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong fst W)
      (ObjectProperty.homMk snd : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  have : LeftFibration fst := leftFibration_of_isPullback hpb
  have : SSet.Quasicategory P := quasicategory_of_leftFibration fst
  have : LeftFibration (pullback.fst ell.hom p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p)
  have : SSet.Quasicategory (pullback ell.hom p) :=
    quasicategory_of_leftFibration (pullback.fst ell.hom p)
  have hCan := hLF p
  let eP : (⟨pullback ell.hom p, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨P, inferInstance⟩ :=
    ObjectProperty.isoMk _ hpb.isoPullback.symm
  refine mappingLocalization_of_iso eP (Iso.refl _) ?_ ?_ hCan
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    change hpb.isoPullback.inv ≫ snd = pullback.snd ell.hom p ≫ 𝟙 E
    rw [Category.comp_id, hpb.isoPullback_inv_snd]
  · intro e
    change W.marked ((pullback.fst ell.hom p).app (op ⦋1⦌) e) ↔
      W.marked (fst.app (op ⦋1⦌) (hpb.isoPullback.inv.app (op ⦋1⦌) e))
    have hf : hpb.isoPullback.inv ≫ fst = pullback.fst ell.hom p := hpb.isoPullback_inv_fst
    have hfe := congrArg (fun φ : pullback ell.hom p ⟶ A.obj ↦ φ.app (op ⦋1⦌) e) hf
    change fst.app (op ⦋1⦌) (hpb.isoPullback.inv.app (op ⦋1⦌) e) =
      (pullback.fst ell.hom p).app (op ⦋1⦌) e at hfe
    rw [hfe]

/-- Transfer `HasRightFibrationPullbackLocalization` from canonical `Limits.pullback` to any
`IsPullback` square. -/
theorem rightFibration_isPullback_mappingLocalization
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hRF : HasRightFibrationPullbackLocalization W ell)
    {P E : SSet.{u}} {fst : P ⟶ A.obj} {snd : P ⟶ E} {p : E ⟶ L.obj}
    [RightFibration p] (hpb : IsPullback fst snd ell.hom p) :
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory E := quasicategory_of_rightFibration p
    have : RightFibration fst := rightFibration_of_isPullback hpb
    have : SSet.Quasicategory P := quasicategory_of_rightFibration fst
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong fst W)
      (ObjectProperty.homMk snd : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory E := quasicategory_of_rightFibration p
  have : RightFibration fst := rightFibration_of_isPullback hpb
  have : SSet.Quasicategory P := quasicategory_of_rightFibration fst
  have : RightFibration (pullback.fst ell.hom p) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p)
  have : SSet.Quasicategory (pullback ell.hom p) :=
    quasicategory_of_rightFibration (pullback.fst ell.hom p)
  have hCan := hRF p
  let eP : (⟨pullback ell.hom p, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨P, inferInstance⟩ :=
    ObjectProperty.isoMk _ hpb.isoPullback.symm
  refine mappingLocalization_of_iso eP (Iso.refl _) ?_ ?_ hCan
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    change hpb.isoPullback.inv ≫ snd = pullback.snd ell.hom p ≫ 𝟙 E
    rw [Category.comp_id, hpb.isoPullback_inv_snd]
  · intro e
    change W.marked ((pullback.fst ell.hom p).app (op ⦋1⦌) e) ↔
      W.marked (fst.app (op ⦋1⦌) (hpb.isoPullback.inv.app (op ⦋1⦌) e))
    have hf : hpb.isoPullback.inv ≫ fst = pullback.fst ell.hom p := hpb.isoPullback_inv_fst
    have hfe := congrArg (fun φ : pullback ell.hom p ⟶ A.obj ↦ φ.app (op ⦋1⦌) e) hf
    change fst.app (op ⦋1⦌) (hpb.isoPullback.inv.app (op ⦋1⦌) e) =
      (pullback.fst ell.hom p).app (op ⦋1⦌) e at hfe
    rw [hfe]

/-- **General opposite duality for pullback localization**: if `opQCatMap ell` satisfies
left-fibration pullback localization at `opEdgeMarking W`, then `ell` satisfies
right-fibration pullback localization at `W`. -/
theorem rightFibration_pullback_mappingLocalization_of_op
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hOpLF : HasLeftFibrationPullbackLocalization (opEdgeMarking W) (opQCatMap ell)) :
    HasRightFibrationPullbackLocalization W ell := by
  intro E p _
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory E := quasicategory_of_rightFibration p
  have : RightFibration (pullback.fst ell.hom p) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom p)
  have : SSet.Quasicategory (pullback ell.hom p) :=
    quasicategory_of_rightFibration (pullback.fst ell.hom p)
  have : LeftFibration (SSet.opFunctor.map p) := leftFibration_op_of_rightFibration p
  have hpbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst ell.hom p))
      (SSet.opFunctor.map (pullback.snd ell.hom p))
      (opQCatMap ell).hom
      (SSet.opFunctor.map p) :=
    (IsPullback.of_hasPullback ell.hom p).map SSet.opFunctor
  have hLocOp := leftFibration_isPullback_mappingLocalization hOpLF hpbOp
  rw [mappingLocalization_op_iff]
  exact hLocOp

/-- **Marked homotopy equivalence criterion for `MappingQuasicategoryLocalizationProperty`**:
if `f : A ⟶ B` and `r : B ⟶ A` preserve edge markings and possess marked simplicial homotopies
`𝟙 A ≃ f ≫ r` and `𝟙 B ≃ r ≫ f` whose vertex tracks are marked, then precomposition along `f`
induces a bicategorical equivalence `Fun_{WB}(B, Q) ≃ Fun_{WA}(A, Q)` for every `Q`, and
`g : B ⟶ L` is a mapping localization at `WB` iff `f ≫ g` is a mapping localization at `WA`. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_markedHomotopyEquiv
    {A B : SSet.{u}} {WA : EdgeMarking A} {WB : EdgeMarking B}
    (f : A ⟶ B) (r : B ⟶ A)
    (hf : ∀ e : A _⦋1⦌, WA.marked e → WB.marked (f.app (op ⦋1⦌) e))
    (hr : ∀ e : B _⦋1⦌, WB.marked e → WA.marked (r.app (op ⦋1⦌) e))
    (HA : (Δ[1] : SSet.{u}) ⊗ A ⟶ A)
    (hA0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 A) ≫ HA = 𝟙 A)
    (hA1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A) ≫ HA = f ≫ r)
    (hAmark : ∀ x : A _⦋0⦌,
      WA.marked (HA.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ A).obj (op ⦋1⦌))))
    (HB : (Δ[1] : SSet.{u}) ⊗ B ⟶ B)
    (hB0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 B) ≫ HB = 𝟙 B)
    (hB1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 B) ≫ HB = r ≫ f)
    (hBmark : ∀ y : B _⦋0⦌,
      WB.marked (HB.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
          ((Δ[1] : SSet.{u}) ⊗ B).obj (op ⦋1⦌))))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking f hf Q) := by
  let FB := relativeInternalHomQCat WB Q.obj
    (@relativeInternalHom_quasicategory_of_quasicategory B Q.obj Q.property WB)
  let FA := relativeInternalHomQCat WA Q.obj
    (@relativeInternalHom_quasicategory_of_quasicategory A Q.obj Q.property WA)
  let _ : Category (FB ⟶ FB) := SSet.QCat.bicategory.homCategory FB FB
  let _ : Category (FA ⟶ FA) := SSet.QCat.bicategory.homCategory FA FA
  let Fmap : FB ⟶ FA := relativeInternalHomPrecompQCatOfMarking f hf Q
  let Rmap : FA ⟶ FB := relativeInternalHomPrecompQCatOfMarking r hr Q
  have hfr_mark : ∀ e : A _⦋1⦌, WA.marked e → WA.marked ((f ≫ r).app (op ⦋1⦌) e) :=
    fun e he ↦ hr _ (hf e he)
  have hrf_mark : ∀ e : B _⦋1⦌, WB.marked e → WB.marked ((r ≫ f).app (op ⦋1⦌) e) :=
    fun e he ↦ hf _ (hr e he)
  have hIdA : relativeInternalHomPrecompQCatOfMarking (𝟙 A) (fun _ h ↦ h) Q = 𝟙 FA := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking (𝟙 A) (fun _ h ↦ h) Q ≫
        (relativeInternalHom WA Q.obj).ι =
      𝟙 _ ≫ (relativeInternalHom WA Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.id_comp]
    apply MonoidalClosed.uncurry_injective
    ext U p; rfl
  have hIdB : relativeInternalHomPrecompQCatOfMarking (𝟙 B) (fun _ h ↦ h) Q = 𝟙 FB := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking (𝟙 B) (fun _ h ↦ h) Q ≫
        (relativeInternalHom WB Q.obj).ι =
      𝟙 _ ≫ (relativeInternalHom WB Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.id_comp]
    apply MonoidalClosed.uncurry_injective
    ext U p; rfl
  have hCompRF : Fmap ≫ Rmap = relativeInternalHomPrecompQCatOfMarking (r ≫ f) hrf_mark Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking f hf Q ≫
        relativeInternalHomPrecompOfMarking r hr Q ≫ (relativeInternalHom WB Q.obj).ι =
      relativeInternalHomPrecompOfMarking (r ≫ f) hrf_mark Q ≫ (relativeInternalHom WB Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    ext U p; rfl
  have hCompFR : Rmap ≫ Fmap = relativeInternalHomPrecompQCatOfMarking (f ≫ r) hfr_mark Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking r hr Q ≫
        relativeInternalHomPrecompOfMarking f hf Q ≫ (relativeInternalHom WA Q.obj).ι =
      relativeInternalHomPrecompOfMarking (f ≫ r) hfr_mark Q ≫ (relativeInternalHom WA Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    ext U p; rfl
  let unit : 𝟙 FB ≅ Fmap ≫ Rmap :=
    (eqToIso hIdB).symm ≪≫
      relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
        (fun _ h ↦ h) hrf_mark HB hB0 hB1 hBmark Q ≪≫
      (eqToIso hCompRF).symm
  let counit : Rmap ≫ Fmap ≅ 𝟙 FA :=
    (eqToIso hCompFR) ≪≫
      (relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
        (fun _ h ↦ h) hfr_mark HA hA0 hA1 hAmark Q).symm ≪≫
      eqToIso hIdA
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-- Transfer `MappingQuasicategoryLocalizationProperty` across a marked map `f : A ⟶ B`
that induces a bicategorical equivalence on `relativeInternalHomQCat` for every target `Q`. -/
theorem mappingLocalization_comp_iff_of_relativeInternalHomPrecomp_equiv
    {A B L : SSet.QCat.{u}} {WA : EdgeMarking A.obj} {WB : EdgeMarking B.obj}
    (f : A ⟶ B) (g : B ⟶ L)
    (hf : ∀ e : A.obj _⦋1⦌, WA.marked e → WB.marked (f.hom.app (op ⦋1⦌) e))
    (hEquivF : ∀ Q : SSet.QCat.{u},
      IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking f.hom hf Q))
    (hInvG : InvertsMarkedEdges WB g.hom) :
    MappingQuasicategoryLocalizationProperty WB g ↔
      MappingQuasicategoryLocalizationProperty WA (f ≫ g) := by
  have hInvFG : InvertsMarkedEdges WA (f ≫ g).hom := by
    intro e he
    have hg := hInvG (f.hom.app (op ⦋1⦌) e) (hf e he)
    have h0 : (f ≫ g).hom.app (op ⦋0⦌) (A.obj.δ (1 : Fin 2) e) =
        g.hom.app (op ⦋0⦌) (B.obj.δ (1 : Fin 2) (f.hom.app (op ⦋1⦌) e)) := by
      change g.hom.app (op ⦋0⦌) (f.hom.app (op ⦋0⦌) (A.obj.map (SimplexCategory.δ (1 : Fin 2)).op e)) =
        g.hom.app (op ⦋0⦌) (B.obj.map (SimplexCategory.δ (1 : Fin 2)).op (f.hom.app (op ⦋1⦌) e))
      rw [NatTrans.naturality_apply f.hom (SimplexCategory.δ (1 : Fin 2)).op e]
    have h1 : (f ≫ g).hom.app (op ⦋0⦌) (A.obj.δ (0 : Fin 2) e) =
        g.hom.app (op ⦋0⦌) (B.obj.δ (0 : Fin 2) (f.hom.app (op ⦋1⦌) e)) := by
      change g.hom.app (op ⦋0⦌) (f.hom.app (op ⦋0⦌) (A.obj.map (SimplexCategory.δ (0 : Fin 2)).op e)) =
        g.hom.app (op ⦋0⦌) (B.obj.map (SimplexCategory.δ (0 : Fin 2)).op (f.hom.app (op ⦋1⦌) e))
      rw [NatTrans.naturality_apply f.hom (SimplexCategory.δ (0 : Fin 2)).op e]
    have hCast := hg.castEndpoints h0 h1
    have hEdge : SSet.Edge.castEndpoints h0 h1 ((SSet.Edge.mk' (f.hom.app (op ⦋1⦌) e)).map g.hom) =
        (SSet.Edge.mk' e).map (f ≫ g).hom := by
      apply SSet.Edge.ext; simp only [SSet.Edge.castEndpoints_edge]; rfl
    rw [← hEdge]
    exact hCast
  have hFac : ∀ Q : SSet.QCat.{u},
      (ObjectProperty.homMk (internalHomPrecompToRelative WB g.hom Q.obj hInvG) :
        internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
          relativeInternalHomQCat WB Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB)) ≫
        relativeInternalHomPrecompQCatOfMarking f.hom hf Q =
      (ObjectProperty.homMk (internalHomPrecompToRelative WA (f ≫ g).hom Q.obj hInvFG) :
        internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
          relativeInternalHomQCat WA Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property WA)) := by
    intro Q
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
    change internalHomPrecompToRelative WB g.hom Q.obj hInvG ≫
        relativeInternalHomPrecompOfMarking f.hom hf Q ≫ (relativeInternalHom WA Q.obj).ι =
      internalHomPrecompToRelative WA (f ≫ g).hom Q.obj hInvFG ≫ (relativeInternalHom WA Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, internalHomPrecompToRelative_comp_inclusion]
    apply MonoidalClosed.uncurry_injective
    ext U p; rfl
  constructor
  · intro hG
    refine ⟨hInvFG, fun Q ↦ ?_⟩
    obtain ⟨data⟩ := hG.universal Q
    have hCanG : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative WB g.hom Q.obj hInvG) :
          internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
            relativeInternalHomQCat WB Q.obj
              (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB)) := by
      have heq : (ObjectProperty.homMk data.comparison :
          internalHomQCat L.obj Q.obj data.sourceQuasicategory ⟶
            relativeInternalHomQCat WB Q.obj data.targetQuasicategory) =
          (ObjectProperty.homMk (internalHomPrecompToRelative WB g.hom Q.obj hInvG) :
            internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
              relativeInternalHomQCat WB Q.obj
                (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB)) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
        exact data.comparison_comp_inclusion.trans
          (internalHomPrecompToRelative_comp_inclusion WB g.hom Q.obj hInvG).symm
      exact heq ▸ data.isEquivalence
    have hEquivFG := hFac Q ▸ hCanG.comp (hEquivF Q)
    exact ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional _ _ Q hInvFG hEquivFG⟩
  · intro hFG
    refine ⟨hInvG, fun Q ↦ ?_⟩
    obtain ⟨data⟩ := hFG.universal Q
    have hCanFG : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative WA (f ≫ g).hom Q.obj hInvFG) :
          internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
            relativeInternalHomQCat WA Q.obj
              (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property WA)) := by
      have heq : (ObjectProperty.homMk data.comparison :
          internalHomQCat L.obj Q.obj data.sourceQuasicategory ⟶
            relativeInternalHomQCat WA Q.obj data.targetQuasicategory) =
          (ObjectProperty.homMk (internalHomPrecompToRelative WA (f ≫ g).hom Q.obj hInvFG) :
            internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
              relativeInternalHomQCat WA Q.obj
                (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property WA)) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
        exact data.comparison_comp_inclusion.trans
          (internalHomPrecompToRelative_comp_inclusion WA (f ≫ g).hom Q.obj hInvFG).symm
      exact heq ▸ data.isEquivalence
    have hCanG : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative WB g.hom Q.obj hInvG) :
          internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
            relativeInternalHomQCat WB Q.obj
              (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB)) :=
      IsBicategoricalEquivalence.of_comp_right (hEquivF Q) (by rw [hFac Q]; exact hCanFG)
    exact ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional _ _ Q hInvG hCanG⟩

/-- For `b : EquivalenceInterval`, the canonical simplicial deformation retraction
`Δ[1] ⊗ nerve EquivalenceInterval ⟶ nerve EquivalenceInterval` from `𝟙` to `const b`,
which is constant on `b`. -/
def equivIntervalRetract (b : EquivalenceInterval.{u}) :
    (Δ[1] : SSet.{u}) ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶
      CategoryTheory.nerve EquivalenceInterval.{u} where
  app U := TypeCat.ofHom fun p ↦
    { obj := fun i ↦ if SSet.stdSimplex.asOrderHom p.1 i = 0 then p.2.obj i else b
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality U V f := by
    apply ConcreteCategory.hom_ext; intro p
    apply CategoryTheory.Functor.ext
    · intro i j _
      exact PUnit.ext _ _
    · intro i
      rfl

lemma equivIntervalRetract_zero (b : EquivalenceInterval.{u}) :
    CartesianMonoidalCategory.lift
        (SSet.const stdSimplex1Vertex0) (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) ≫
      equivIntervalRetract b =
      𝟙 (CategoryTheory.nerve EquivalenceInterval.{u}) := by
  ext U x
  apply CategoryTheory.Functor.ext
  · intro i j _
    exact PUnit.ext _ _
  · intro i
    change (if (0 : Fin 2) = 0 then x.obj i else b) = x.obj i
    rfl

lemma equivIntervalRetract_one (b : EquivalenceInterval.{u}) :
    CartesianMonoidalCategory.lift
        (SSet.const stdSimplex1Vertex1) (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) ≫
      equivIntervalRetract b =
      SSet.const (CategoryTheory.nerveEquiv.symm b) := by
  ext U x
  apply CategoryTheory.Functor.ext
  · intro i j _
    exact PUnit.ext _ _
  · intro i
    change (if (1 : Fin 2) = 0 then x.obj i else b) = b
    rfl

lemma equivIntervalRetract_const (b : EquivalenceInterval.{u}) :
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (CategoryTheory.nerveEquiv.symm b)) ≫
      equivIntervalRetract b =
      SSet.const (CategoryTheory.nerveEquiv.symm b) := by
  ext U t
  apply CategoryTheory.Functor.ext
  · intro i j _
    exact PUnit.ext _ _
  · intro i
    change (if SSet.stdSimplex.asOrderHom t i = 0 then b else b) = b
    split_ifs <;> rfl

/-- For any simplicial set `X`, the `0`-endpoint inclusion `X ⟶ Δ[1] ⊗ X` lies in
`leftAnodyneExtensions`, so every `LeftFibration` has the right lifting property against it. -/
theorem leftAnodyneExtensions_zeroSection (X : SSet.{u}) :
    leftAnodyneExtensions
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X)) := by
  have hδ1 : leftAnodyneExtensions (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    have hhorn : leftAnodyneExtensions (SSet.horn.{u} 1 (0 : Fin 2)).ι :=
      horn_ι_mem_leftAnodyneExtensions (by decide : (0 : Fin 2) < Fin.last 1)
    let iso0 : (Δ[0] : SSet.{u}) ≅ (SSet.horn.{u} 1 (0 : Fin 2) : SSet.{u}) :=
      { hom :=
          { app := fun U ↦ TypeCat.ofHom fun _ ↦
              ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0),
                (SSet.mem_horn_iff_notMem_range _ 0).2 ⟨1, by decide, fun ⟨t, ht⟩ ↦ by
                  change (0 : Fin 2) = 1 at ht; exact absurd ht (by decide)⟩⟩
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
              apply SSet.stdSimplex.ext; intro _; rfl }
        inv := SSet.const (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
          apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
          obtain ⟨j, hj0, hnot⟩ := (SSet.mem_horn_iff_notMem_range σ.1 0).1 σ.2
          have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hj1
          have hne : (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 1 := fun h ↦ hnot ⟨t, h⟩
          have hlt : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 < 2 :=
            ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2
          have hne1 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 1 :=
            fun h ↦ hne (Fin.ext h)
          dsimp only [SimplexCategory.len_mk] at hlt
          apply Fin.ext
          change (0 : ℕ) = ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1
          omega }
    have hfac : iso0.hom ≫ (SSet.horn.{u} 1 (0 : Fin 2)).ι = SSet.stdSimplex.δ (1 : Fin 2) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.ext; intro t
      have hxt : (SSet.stdSimplex.objEquiv x).toOrderHom t = 0 := Fin.eq_zero _
      apply Fin.ext
      change (0 : Fin 2).1 =
        (Fin.succAbove (1 : Fin 2) ((SSet.stdSimplex.objEquiv x).toOrderHom t)).1
      rw [hxt]; rfl
    rw [← hfac]
    have : IsIso iso0.hom := Iso.isIso_hom iso0
    exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _) hhorn
  have hwhisk : leftAnodyneExtensions (X ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    leftAnodyneExtensions_whiskerLeft X hδ1
  let isoArrow : Arrow.mk (X ◁ (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≅
      Arrow.mk (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X)) :=
    Arrow.isoMk
      { hom := CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u})
        inv := CartesianMonoidalCategory.lift (𝟙 X)
          (SSet.const (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        hom_inv_id := by
          ext U p
          apply Prod.ext
          · rfl
          · apply SSet.stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
            exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        inv_hom_id := by ext U x; rfl }
      (β_ X (Δ[1] : SSet.{u}))
      (by
        ext U p
        apply Prod.ext
        · apply SSet.stdSimplex.ext; intro k
          have hp2 : (SSet.stdSimplex.objEquiv p.2).toOrderHom k = 0 := Fin.eq_zero _
          apply Fin.ext
          change (0 : Fin 2).1 =
            (Fin.succAbove (1 : Fin 2) ((SSet.stdSimplex.objEquiv p.2).toOrderHom k)).1
          rw [hp2]; rfl
        · rfl)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff isoArrow).1 hwhisk

instance hasLiftingProperty_zeroSection_of_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (X : SSet.{u}) :
    HasLiftingProperty
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X)) p :=
  leftAnodyneExtensions_hasLiftingProperty (leftAnodyneExtensions_zeroSection X)

/-- For any `Φ : A ⊗ nerve EquivalenceInterval ⟶ L`, any `LeftFibration p : E ⟶ L`, and any
endpoint `b : EquivalenceInterval`, pulling back `p` along `Φ` vs along its slice at `b` yields
equivalent mapping-quasicategory localization properties. -/
private theorem equivIntervalPullback_mappingLocalization_iff
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj)
    (Φ : A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶ L.obj)
    (hInvΦ : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (CartesianMonoidalCategory.fst A.obj _) W) Φ)
    {E : SSet.{u}} (p : E ⟶ L.obj) [LeftFibration p]
    (b : EquivalenceInterval.{u}) :
    let jb : A.obj ⟶ A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} :=
      CartesianMonoidalCategory.lift (𝟙 A.obj)
        (SSet.const (CategoryTheory.nerveEquiv.symm b))
    let fb : A.obj ⟶ L.obj := jb ≫ Φ
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory (A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) :=
      (qcatTensor A ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩).property
    have : LeftFibration (pullback.fst Φ p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback Φ p)
    have : LeftFibration (pullback.fst fb p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback fb p)
    have : SSet.Quasicategory (pullback Φ p) :=
      quasicategory_of_leftFibration (pullback.fst Φ p)
    have : SSet.Quasicategory (pullback fb p) :=
      quasicategory_of_leftFibration (pullback.fst fb p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst fb p) W)
      (ObjectProperty.homMk (pullback.snd fb p) :
        (⟨pullback fb p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) ↔
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (pullback.fst Φ p ≫ CartesianMonoidalCategory.fst A.obj _) W)
      (ObjectProperty.homMk (pullback.snd Φ p) :
        (⟨pullback Φ p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
  intro jb fb
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory (A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) :=
    (qcatTensor A ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩).property
  have : LeftFibration (pullback.fst Φ p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback Φ p)
  have : LeftFibration (pullback.fst fb p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback fb p)
  have : SSet.Quasicategory (pullback Φ p) :=
    quasicategory_of_leftFibration (pullback.fst Φ p)
  have : SSet.Quasicategory (pullback fb p) :=
    quasicategory_of_leftFibration (pullback.fst fb p)
  let P := pullback Φ p
  let Pb := pullback fb p
  let q : P ⟶ A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} := pullback.fst Φ p
  let π : P ⟶ E := pullback.snd Φ p
  let qb : Pb ⟶ A.obj := pullback.fst fb p
  let πb : Pb ⟶ E := pullback.snd fb p
  let WP : EdgeMarking P :=
    pullbackEdgeMarkingAlong (q ≫ CartesianMonoidalCategory.fst A.obj _) W
  let Wb : EdgeMarking Pb := pullbackEdgeMarkingAlong qb W
  let ιb : Pb ⟶ P := pullback.lift (qb ≫ jb) πb (by
    rw [Category.assoc]
    exact pullback.condition)
  have hιb_q : ιb ≫ q = qb ≫ jb := pullback.lift_fst _ _ _
  have hιb_π : ιb ≫ π = πb := pullback.lift_snd _ _ _
  have hιb_fst : ιb ≫ q ≫ CartesianMonoidalCategory.fst A.obj _ = qb := by
    rw [← Category.assoc, hιb_q, Category.assoc]
    simp only [jb, CartesianMonoidalCategory.lift_fst, Category.comp_id]
  -- Build the base deformation retraction `Δ[1] ⊗ P ⟶ A ⊗ J` constant in `A`.
  let Hbase : (Δ[1] : SSet.{u}) ⊗ P ⟶ A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd Δ[1] P ≫ q ≫ CartesianMonoidalCategory.fst A.obj _)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst Δ[1] P)
        (CartesianMonoidalCategory.snd Δ[1] P ≫ q ≫ CartesianMonoidalCategory.snd A.obj _) ≫
          equivIntervalRetract b)
  have hsq : CommSq (𝟙 P)
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 P)) q Hbase := by
    refine ⟨?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.id_comp, Category.assoc, Hbase, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd_assoc]
    · simp only [Category.id_comp, Category.assoc, Hbase, CartesianMonoidalCategory.lift_snd]
      have h1 :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 P) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst Δ[1] P)
              (CartesianMonoidalCategory.snd Δ[1] P ≫ q ≫ CartesianMonoidalCategory.snd A.obj _) =
          (q ≫ CartesianMonoidalCategory.snd A.obj _) ≫
            CartesianMonoidalCategory.lift
              (SSet.const stdSimplex1Vertex0)
              (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
          ext U x; rfl
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, equivIntervalRetract_zero, Category.comp_id]
  have : hsq.HasLift :=
    (hasLiftingProperty_zeroSection_of_leftFibration q P).sq_hasLift hsq
  let HP : (Δ[1] : SSet.{u}) ⊗ P ⟶ P := hsq.lift
  have hHP0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 P) ≫ HP = 𝟙 P :=
    hsq.fac_left
  have hHPq : HP ≫ q = Hbase := hsq.fac_right
  have hHP_fst : HP ≫ q ≫ CartesianMonoidalCategory.fst A.obj _ =
      CartesianMonoidalCategory.snd Δ[1] P ≫ q ≫ CartesianMonoidalCategory.fst A.obj _ := by
    rw [← Category.assoc, hHPq]
    exact CartesianMonoidalCategory.lift_fst _ _
  -- Slice at `1` to get `rP : P ⟶ P` factoring through `ιb` as `rb : P ⟶ Pb`.
  let rP : P ⟶ P := CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 P) ≫ HP
  have hrP_q : rP ≫ q = (q ≫ CartesianMonoidalCategory.fst A.obj _) ≫ jb := by
    dsimp only [rP]
    rw [Category.assoc, hHPq]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Hbase, jb, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd_assoc, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, Hbase, jb, CartesianMonoidalCategory.lift_snd]
      have h1 :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 P) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst Δ[1] P)
              (CartesianMonoidalCategory.snd Δ[1] P ≫ q ≫ CartesianMonoidalCategory.snd A.obj _) =
          (q ≫ CartesianMonoidalCategory.snd A.obj _) ≫
            CartesianMonoidalCategory.lift
              (SSet.const stdSimplex1Vertex1)
              (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
          ext U x; rfl
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
          rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, equivIntervalRetract_one]
      ext U x; rfl
  let rb : P ⟶ Pb := pullback.lift (q ≫ CartesianMonoidalCategory.fst A.obj _) (rP ≫ π) (by
    change (q ≫ CartesianMonoidalCategory.fst A.obj _) ≫ (jb ≫ Φ) = (rP ≫ π) ≫ p
    rw [← Category.assoc, ← hrP_q, Category.assoc, Category.assoc]
    exact congrArg (rP ≫ ·) pullback.condition)
  have hrb_qb : rb ≫ qb = q ≫ CartesianMonoidalCategory.fst A.obj _ := pullback.lift_fst _ _ _
  have hrb_πb : rb ≫ πb = rP ≫ π := pullback.lift_snd _ _ _
  have hrb_ιb : rb ≫ ιb = rP := by
    apply pullback.hom_ext
    · change (rb ≫ ιb) ≫ q = rP ≫ q
      rw [Category.assoc, hιb_q, ← Category.assoc, hrb_qb, hrP_q]
    · change (rb ≫ ιb) ≫ π = rP ≫ π
      rw [Category.assoc, hιb_π, hrb_πb]
  -- Restrict `HP` along `𝟙 Δ[1] ⊗ₘ ιb` to get `Hb : Δ[1] ⊗ Pb ⟶ Pb`.
  have hHP_res_q : ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP) ≫ q =
      (CartesianMonoidalCategory.snd Δ[1] Pb ≫ qb) ≫ jb := by
    rw [Category.assoc, hHPq]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Hbase, jb, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      have hsnd : (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ CartesianMonoidalCategory.snd Δ[1] P =
          CartesianMonoidalCategory.snd Δ[1] Pb ≫ ιb := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [← Category.assoc (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb), hsnd, Category.assoc, hιb_fst]
    · simp only [Category.assoc, Hbase, jb, CartesianMonoidalCategory.lift_snd]
      have h1 :
          (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst Δ[1] P)
              (CartesianMonoidalCategory.snd Δ[1] P ≫ q ≫ CartesianMonoidalCategory.snd A.obj _) =
          CartesianMonoidalCategory.fst Δ[1] Pb ≫
            CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
              (SSet.const (CategoryTheory.nerveEquiv.symm b)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
          ext U x; rfl
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
          have hsnd : (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ CartesianMonoidalCategory.snd Δ[1] P =
              CartesianMonoidalCategory.snd Δ[1] Pb ≫ ιb := by
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
          rw [← Category.assoc (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb), hsnd, Category.assoc,
            ← Category.assoc ιb, hιb_q, Category.assoc]
          change CartesianMonoidalCategory.snd Δ[1] Pb ≫ qb ≫
              (jb ≫ CartesianMonoidalCategory.snd A.obj _) = _
          simp only [jb, CartesianMonoidalCategory.lift_snd]
          ext U x; rfl
      rw [← Category.assoc, h1, Category.assoc, equivIntervalRetract_const]
      ext U x; rfl
  let Hb : (Δ[1] : SSet.{u}) ⊗ Pb ⟶ Pb :=
    pullback.lift
      (CartesianMonoidalCategory.snd Δ[1] Pb ≫ qb)
      (((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP) ≫ π)
      (by
        change (CartesianMonoidalCategory.snd Δ[1] Pb ≫ qb) ≫ (jb ≫ Φ) =
          (((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP) ≫ π) ≫ p
        rw [← Category.assoc, ← hHP_res_q, Category.assoc, Category.assoc]
        exact congrArg (((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP) ≫ ·) pullback.condition)
  have hHb_qb : Hb ≫ qb = CartesianMonoidalCategory.snd Δ[1] Pb ≫ qb := pullback.lift_fst _ _ _
  have hHb_πb : Hb ≫ πb = ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP) ≫ π := pullback.lift_snd _ _ _
  have hHb_ιb : Hb ≫ ιb = (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP := by
    apply pullback.hom_ext
    · change (Hb ≫ ιb) ≫ q = ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP) ≫ q
      rw [Category.assoc, hιb_q, ← Category.assoc, hHb_qb, hHP_res_q]
    · change (Hb ≫ ιb) ≫ π = ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) ≫ HP) ≫ π
      rw [Category.assoc, hιb_π, hHb_πb]
  have hHb0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫ Hb = 𝟙 Pb := by
    apply pullback.hom_ext
    · change (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫ Hb) ≫ qb =
        𝟙 Pb ≫ qb
      rw [Category.assoc, hHb_qb, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]
    · change (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫ Hb) ≫ πb =
        𝟙 Pb ≫ πb
      rw [Category.assoc, hHb_πb, ← Category.assoc, ← Category.assoc]
      have hcomm :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 Pb) ≫
            (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) =
          ιb ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 P) := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hcomm, Category.assoc ιb _ HP, hHP0, Category.comp_id, hιb_π,
        Category.id_comp]
  have hHb1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫ Hb =
      ιb ≫ rb := by
    apply pullback.hom_ext
    · change (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫ Hb) ≫ qb =
        (ιb ≫ rb) ≫ qb
      rw [Category.assoc, hHb_qb, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp, Category.assoc, hrb_qb, hιb_fst]
    · change (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫ Hb) ≫ πb =
        (ιb ≫ rb) ≫ πb
      rw [Category.assoc, hHb_πb, Category.assoc ιb rb πb, hrb_πb, ← Category.assoc,
        ← Category.assoc]
      have hcomm :
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 Pb) ≫
            (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ ιb) =
          ιb ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 P) := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hcomm, Category.assoc, Category.assoc]
      rfl
  -- Markedness of `ιb`, `rb`, `Hb`, `HP`.
  have hιb_mark : ∀ e : Pb _⦋1⦌, Wb.marked e → WP.marked (ιb.app (op ⦋1⦌) e) := by
    intro e he
    change W.marked (((ιb ≫ q ≫ CartesianMonoidalCategory.fst A.obj _).app (op ⦋1⦌)) e)
    rw [hιb_fst]; exact he
  have hrb_mark : ∀ e : P _⦋1⦌, WP.marked e → Wb.marked (rb.app (op ⦋1⦌) e) := by
    intro e he
    change W.marked (((rb ≫ qb).app (op ⦋1⦌)) e)
    rw [hrb_qb]; exact he
  have hHb_mark : ∀ x : Pb _⦋0⦌,
      Wb.marked (Hb.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         Pb.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)) := by
    intro x
    change W.marked (((Hb ≫ qb).app (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       Pb.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x))
    rw [hHb_qb]
    have hdeg :
        ((CartesianMonoidalCategory.snd Δ[1] Pb ≫ qb).app (op ⦋1⦌))
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
           Pb.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
        (SSet.Edge.id (qb.app (op ⦋0⦌) x)).edge := by
      have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        ext i; fin_cases i <;> rfl
      change qb.app (op ⦋1⦌) (Pb.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
        A.obj.map (SimplexCategory.σ (0 : Fin 1)).op (qb.app (op ⦋0⦌) x)
      rw [← hconst_eq]
      exact NatTrans.naturality_apply qb (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
    rw [hdeg]
    exact W.id_marked _
  have hHP_mark : ∀ x : P _⦋0⦌,
      WP.marked (HP.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)) := by
    intro x
    change W.marked (((HP ≫ q ≫ CartesianMonoidalCategory.fst A.obj _).app (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
       P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x))
    rw [hHP_fst]
    have hdeg :
        ((CartesianMonoidalCategory.snd Δ[1] P ≫ q ≫ CartesianMonoidalCategory.fst A.obj _).app
          (op ⦋1⦌))
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
           P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
        (SSet.Edge.id ((q ≫ CartesianMonoidalCategory.fst A.obj _).app (op ⦋0⦌) x)).edge := by
      have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        ext i; fin_cases i <;> rfl
      let pA := q ≫ CartesianMonoidalCategory.fst A.obj _
      change pA.app (op ⦋1⦌) (P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
        A.obj.map (SimplexCategory.σ (0 : Fin 1)).op (pA.app (op ⦋0⦌) x)
      rw [← hconst_eq]
      exact NatTrans.naturality_apply pA (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
    rw [hdeg]
    exact W.id_marked _
  have hEquiv : ∀ Q : SSet.QCat.{u},
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking ιb hιb_mark Q) :=
    fun Q ↦ isBicategoricalEquivalence_relativeInternalHomPrecomp_of_markedHomotopyEquiv
      ιb rb hιb_mark hrb_mark Hb hHb0 hHb1 hHb_mark HP hHP0 hrb_ιb.symm hHP_mark Q
  have hInvπ : InvertsMarkedEdges WP π :=
    invertsMarkedEdges_pullback_of_leftFibration
      (IsPullback.of_hasPullback Φ p)
      (pullbackEdgeMarkingAlong (CartesianMonoidalCategory.fst A.obj _) W) hInvΦ
  let ιbQ : (⟨Pb, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P, inferInstance⟩ := ObjectProperty.homMk ιb
  let πQ : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩ := ObjectProperty.homMk π
  have hcomp : ιbQ ≫ πQ =
      (ObjectProperty.homMk πb : (⟨Pb, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hιb_π
  change MappingQuasicategoryLocalizationProperty Wb
      (ObjectProperty.homMk πb : (⟨Pb, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) ↔
    MappingQuasicategoryLocalizationProperty WP πQ
  rw [← hcomp]
  exact (mappingLocalization_comp_iff_of_relativeInternalHomPrecomp_equiv
    ιbQ πQ hιb_mark hEquiv hInvπ).symm

/-- **2-isomorphism invariance of left-fibration pullback localization**: if `f₀ ≅ f₁` in
`SSet.QCat` and `p : E ⟶ L` is a `LeftFibration`, then `pullback f₀ p ⟶ E` is a mapping
localization at the pulled-back marking iff `pullback f₁ p ⟶ E` is. -/
theorem leftFibration_pullback_mappingLocalization_of_twoIso
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj)
    {f₀ f₁ : A ⟶ L} (α : f₀ ≅ f₁)
    (hInv₀ : InvertsMarkedEdges W f₀.hom)
    {E : SSet.{u}} (p : E ⟶ L.obj) [LeftFibration p] :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : LeftFibration (pullback.fst f₀.hom p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback f₀.hom p)
    have : LeftFibration (pullback.fst f₁.hom p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback f₁.hom p)
    have : SSet.Quasicategory (pullback f₀.hom p) :=
      quasicategory_of_leftFibration (pullback.fst f₀.hom p)
    have : SSet.Quasicategory (pullback f₁.hom p) :=
      quasicategory_of_leftFibration (pullback.fst f₁.hom p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst f₀.hom p) W)
      (ObjectProperty.homMk (pullback.snd f₀.hom p) :
        (⟨pullback f₀.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) ↔
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst f₁.hom p) W)
      (ObjectProperty.homMk (pullback.snd f₁.hom p) :
        (⟨pullback f₁.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  have : SSet.Quasicategory ((ihom A.obj).obj L.obj) := @quasicategory_ihom A.obj L.obj L.property
  let e := internalHomEdgeOfTwoIso α
  have he : EdgeIsEquivalence e := internalHomEdgeOfTwoIso_isEquivalence α
  let ext := equivalenceIntervalExtensionOfEdgeIsEquivalence e he
  let Φ : A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶ L.obj :=
    MonoidalClosed.uncurry ext.map
  let j0 : A.obj ⟶ A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} :=
    CartesianMonoidalCategory.lift (𝟙 A.obj)
      (SSet.const (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero))
  let j1 : A.obj ⟶ A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} :=
    CartesianMonoidalCategory.lift (𝟙 A.obj)
      (SSet.const (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne))
  have huncurry_const : ∀ (b : EquivalenceInterval.{u}),
      CartesianMonoidalCategory.lift (𝟙 A.obj)
          (SSet.const (CategoryTheory.nerveEquiv.symm b)) ≫ Φ =
        internalHomVertexMap A.obj L.obj
          (ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm b)) := by
    intro b
    dsimp only [Φ, internalHomVertexMap]
    let vb : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌ :=
      CategoryTheory.nerveEquiv.symm b
    have h1 :
        CartesianMonoidalCategory.lift (𝟙 A.obj)
          (SSet.const vb) =
        (ρ_ A.obj).inv ≫
          MonoidalCategory.whiskerLeft A.obj (SSet.const vb) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1, Category.assoc]
    rw [← MonoidalClosed.uncurry_natural_left]
    have hconst : SSet.const vb ≫ ext.map =
        (SSet.unitHomEquiv ((ihom A.obj).obj L.obj)).symm
          (ext.map.app (op ⦋0⦌) vb) := by
      ext U x
      change ext.map.app U ((CategoryTheory.nerve EquivalenceInterval.{u}).map
        (SimplexCategory.const U.unop ⦋0⦌ 0).op vb) =
        ((ihom A.obj).obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (ext.map.app (op ⦋0⦌) vb)
      exact NatTrans.naturality_apply ext.map (SimplexCategory.const U.unop ⦋0⦌ 0).op _
    rw [hconst]
    rfl
  have h0 : j0 ≫ Φ = f₀.hom := by
    rw [huncurry_const equivalenceIntervalZero]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero) =
        SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₀.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj L.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex0) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex0 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalZero := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 =
          SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₀.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex0.{u} = SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom A.obj).obj L.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex0).op e.edge = _
        rw [hδ]
        exact e.src_eq
      calc
        ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)
            = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex0 := by
              change _ = ext.map.app (op ⦋0⦌) (equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex0)
              rw [hinc]
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 := hres
        _ = SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₀.hom) := hsrc
    rw [hv]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₀.hom
  have h1 : j1 ≫ Φ = f₁.hom := by
    rw [huncurry_const equivalenceIntervalOne]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne) =
        SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₁.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj L.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex1) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex1 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalOne := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 =
          SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₁.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex1.{u} = SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom A.obj).obj L.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex1).op e.edge = _
        rw [hδ]
        exact e.tgt_eq
      calc
        ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)
            = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex1 := by
              change _ = ext.map.app (op ⦋0⦌) (equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex1)
              rw [hinc]
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 := hres
        _ = SSet.unitHomEquiv ((ihom A.obj).obj L.obj) (MonoidalClosed.curry' f₁.hom) := htgt
    rw [hv]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₁.hom
  -- Every edge `(eA, eJ)` with `W.marked eA` is sent by `Φ` to an equivalence in `L`.
  have hInvΦ : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (CartesianMonoidalCategory.fst A.obj _) W) Φ := by
    intro eAJ heAJ
    let eA : A.obj _⦋1⦌ := eAJ.1
    let eJ : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋1⦌ := eAJ.2
    have heA : W.marked eA := heAJ
    have hcomp_simplex : ∀ (σ : L.obj _⦋2⦌),
        EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) σ)) →
        EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) σ)) →
        EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) σ)) := by
      intro σ h2 h0
      let e0 := SSet.Edge.castEndpoints
            (by
              change L.obj.map (SimplexCategory.δ (0 : Fin 2)).op (L.obj.map (SimplexCategory.δ (2 : Fin 3)).op σ) =
                L.obj.map (SimplexCategory.δ (1 : Fin 2)).op (L.obj.map (SimplexCategory.δ (0 : Fin 3)).op σ)
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
                  SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
                ext i; fin_cases i; rfl
              rw [← op_comp, ← op_comp, h])
            rfl (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) σ))
      let e1 := SSet.Edge.castEndpoints
            (by
              change L.obj.map (SimplexCategory.δ (1 : Fin 2)).op (L.obj.map (SimplexCategory.δ (2 : Fin 3)).op σ) =
                L.obj.map (SimplexCategory.δ (1 : Fin 2)).op (L.obj.map (SimplexCategory.δ (1 : Fin 3)).op σ)
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
                  SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
                ext i; fin_cases i; rfl
              rw [← op_comp, ← op_comp, h])
            (by
              change L.obj.map (SimplexCategory.δ (0 : Fin 2)).op (L.obj.map (SimplexCategory.δ (0 : Fin 3)).op σ) =
                L.obj.map (SimplexCategory.δ (0 : Fin 2)).op (L.obj.map (SimplexCategory.δ (1 : Fin 3)).op σ)
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
                  SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
                ext i; fin_cases i; rfl
              rw [← op_comp, ← op_comp, h])
            (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) σ))
      have hcs : SSet.Edge.CompStruct (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) σ)) e0 e1 :=
        { simplex := σ
          d₀ := by simp only [SSet.Edge.toTruncated_edge, e0, SSet.Edge.castEndpoints_edge]; rfl
          d₁ := by simp only [SSet.Edge.toTruncated_edge, e1, SSet.Edge.castEndpoints_edge]; rfl
          d₂ := rfl }
      have h2' : IsIso (SSet.Truncated.HomotopyCategory.homMk
          (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) σ)).toTruncated) := h2
      have h0' : IsIso (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated) := h0.castEndpoints _ _
      have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcs.toTruncated
      have h1' : IsIso (SSet.Truncated.HomotopyCategory.homMk e1.toTruncated) := by
        rw [← hcomp]; exact IsIso.comp_isIso
      exact edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) σ)) e1
        (by simp [e1]) h1'
    have hcancel_left_simplex : ∀ (σ : L.obj _⦋2⦌),
        EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) σ)) →
        EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) σ)) →
        EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) σ)) := by
      intro σ h2 h1
      let e0 := SSet.Edge.castEndpoints
            (by
              change L.obj.map (SimplexCategory.δ (0 : Fin 2)).op (L.obj.map (SimplexCategory.δ (2 : Fin 3)).op σ) =
                L.obj.map (SimplexCategory.δ (1 : Fin 2)).op (L.obj.map (SimplexCategory.δ (0 : Fin 3)).op σ)
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
                  SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
                ext i; fin_cases i; rfl
              rw [← op_comp, ← op_comp, h])
            rfl (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) σ))
      let e1 := SSet.Edge.castEndpoints
            (by
              change L.obj.map (SimplexCategory.δ (1 : Fin 2)).op (L.obj.map (SimplexCategory.δ (2 : Fin 3)).op σ) =
                L.obj.map (SimplexCategory.δ (1 : Fin 2)).op (L.obj.map (SimplexCategory.δ (1 : Fin 3)).op σ)
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
                  SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
                ext i; fin_cases i; rfl
              rw [← op_comp, ← op_comp, h])
            (by
              change L.obj.map (SimplexCategory.δ (0 : Fin 2)).op (L.obj.map (SimplexCategory.δ (0 : Fin 3)).op σ) =
                L.obj.map (SimplexCategory.δ (0 : Fin 2)).op (L.obj.map (SimplexCategory.δ (1 : Fin 3)).op σ)
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
                  SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
                ext i; fin_cases i; rfl
              rw [← op_comp, ← op_comp, h])
            (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) σ))
      have hcs : SSet.Edge.CompStruct (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) σ)) e0 e1 :=
        { simplex := σ
          d₀ := by simp only [SSet.Edge.toTruncated_edge, e0, SSet.Edge.castEndpoints_edge]; rfl
          d₁ := by simp only [SSet.Edge.toTruncated_edge, e1, SSet.Edge.castEndpoints_edge]; rfl
          d₂ := rfl }
      have h2' : IsIso (SSet.Truncated.HomotopyCategory.homMk
          (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) σ)).toTruncated) := h2
      have h1' : IsIso (SSet.Truncated.HomotopyCategory.homMk e1.toTruncated) := h1.castEndpoints _ _
      have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcs.toTruncated
      rw [← hcomp] at h1'
      have h0' : IsIso (SSet.Truncated.HomotopyCategory.homMk e0.toTruncated) :=
        IsIso.of_isIso_comp_left
          (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) σ)).toTruncated)
          _
      exact edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) σ)) e0
        (by simp [e0]) h0'
    -- First show `f₁` also inverts `W` via a square in `A ⊗ J`.
    have hJ_equiv : ∀ (a : A.obj _⦋0⦌) (u : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋1⦌),
        EdgeIsEquivalence ((SSet.Edge.mk' (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, u)).map Φ) := by
      intro a u
      let incl_a : CategoryTheory.nerve EquivalenceInterval.{u} ⟶
          A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u} :=
        CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _)
      have hu : EdgeIsEquivalence (SSet.Edge.mk' u) := by
        have : IsIso (u.map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
          ⟨⟨PUnit.unit, rfl, rfl⟩⟩
        have hne := edgeIsEquivalence_nerve_of_isIso (u.map (homOfLE (Fin.zero_le (1 : Fin 2))))
        have heq : (SSet.Edge.mk' u).edge =
            (CategoryTheory.nerve.edgeMk (u.map (homOfLE (Fin.zero_le (1 : Fin 2))))).edge := by
          apply CategoryTheory.Functor.ext
          · intro i j _; exact PUnit.ext _ _
          · intro i
            fin_cases i
            · rfl
            · rfl
        exact edgeIsEquivalence_of_edge_eq _ _ heq hne
      have hmap := hu.map (incl_a ≫ Φ)
      have heq : ((SSet.Edge.mk' (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, u)).map Φ).edge =
          ((SSet.Edge.mk' u).map (incl_a ≫ Φ)).edge := rfl
      exact edgeIsEquivalence_of_edge_eq _ _ heq hmap
    have hInv_const : ∀ (b : EquivalenceInterval.{u}),
        EdgeIsEquivalence ((SSet.Edge.mk' (eA,
          (CategoryTheory.nerve EquivalenceInterval.{u}).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (CategoryTheory.nerveEquiv.symm b))).map Φ) := by
      intro b
      cases b with
      | zero =>
        have h0' := hInv₀ eA heA
        rw [← h0] at h0'
        exact edgeIsEquivalence_of_edge_eq _ _ rfl h0'
      | one =>
        -- Build the two 2-simplices in `A ⊗ J` over `(eA, 0 → 1)` to transfer equivalence from `0` to `1`.
        let u01 : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋1⦌ :=
          (CategoryTheory.nerve.edgeMk
            (show equivalenceIntervalZero ⟶ equivalenceIntervalOne from PUnit.unit)).edge
        let σ1 : (A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) _⦋2⦌ :=
          (A.obj.σ (1 : Fin 2) eA,
           (CategoryTheory.nerve EquivalenceInterval.{u}).σ (0 : Fin 2) u01)
        let σ2 : (A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) _⦋2⦌ :=
          (A.obj.σ (0 : Fin 2) eA,
           (CategoryTheory.nerve EquivalenceInterval.{u}).σ (1 : Fin 2) u01)
        have hd2_1 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) (Φ.app (op ⦋2⦌) σ1))) := by
          have h0' := hInv₀ eA heA
          rw [← h0] at h0'
          refine edgeIsEquivalence_of_edge_eq _ _ ?_ h0'
          change L.obj.map (SimplexCategory.δ (2 : Fin 3)).op (Φ.app (op ⦋2⦌) σ1) =
            Φ.app (op ⦋1⦌) (j0.app (op ⦋1⦌) eA)
          rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (2 : Fin 3)).op σ1]
          congr 1; apply Prod.ext
          · change A.obj.map (SimplexCategory.δ (2 : Fin 3)).op
              (A.obj.map (SimplexCategory.σ (1 : Fin 2)).op eA) = eA
            rw [← Functor.map_comp_apply]
            have hcomp : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
              ext i; fin_cases i <;> rfl
            rw [← op_comp, hcomp, op_id, CategoryTheory.Functor.map_id]; rfl
          · apply CategoryTheory.Functor.ext
            · intro i j _; exact PUnit.ext _ _
            · intro i; fin_cases i <;> rfl
        have hd0_1 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) (Φ.app (op ⦋2⦌) σ1))) := by
          have hj := hJ_equiv (A.obj.δ (0 : Fin 2) eA) u01
          refine edgeIsEquivalence_of_edge_eq _ _ ?_ hj
          change L.obj.map (SimplexCategory.δ (0 : Fin 3)).op (Φ.app (op ⦋2⦌) σ1) = Φ.app (op ⦋1⦌) _
          rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (0 : Fin 3)).op σ1]
          congr 1; apply Prod.ext
          · change A.obj.map (SimplexCategory.δ (0 : Fin 3)).op
              (A.obj.map (SimplexCategory.σ (1 : Fin 2)).op eA) =
              A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
                (A.obj.map (SimplexCategory.δ (0 : Fin 2)).op eA)
            rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
            have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
                SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
              ext i; fin_cases i <;> rfl
            rw [← op_comp, ← op_comp, hcomp]
          · apply CategoryTheory.Functor.ext
            · intro i j _; exact PUnit.ext _ _
            · intro i; fin_cases i <;> rfl
        have hdiag1 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) (Φ.app (op ⦋2⦌) σ1))) :=
          hcomp_simplex (Φ.app (op ⦋2⦌) σ1) hd2_1 hd0_1
        have hdiag_eq : L.obj.δ (1 : Fin 3) (Φ.app (op ⦋2⦌) σ2) =
            L.obj.δ (1 : Fin 3) (Φ.app (op ⦋2⦌) σ1) := by
          change L.obj.map (SimplexCategory.δ (1 : Fin 3)).op (Φ.app (op ⦋2⦌) σ2) =
            L.obj.map (SimplexCategory.δ (1 : Fin 3)).op (Φ.app (op ⦋2⦌) σ1)
          rw [← NatTrans.naturality_apply Φ, ← NatTrans.naturality_apply Φ]
          congr 1; apply Prod.ext
          · change A.obj.map (SimplexCategory.δ (1 : Fin 3)).op
              (A.obj.map (SimplexCategory.σ (0 : Fin 2)).op eA) =
              A.obj.map (SimplexCategory.δ (1 : Fin 3)).op
                (A.obj.map (SimplexCategory.σ (1 : Fin 2)).op eA)
            rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
            have hcomp : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
                SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) := by
              ext i; fin_cases i <;> rfl
            rw [← op_comp, ← op_comp, hcomp]
          · apply CategoryTheory.Functor.ext
            · intro i j _; exact PUnit.ext _ _
            · intro i; fin_cases i <;> rfl
        have hdiag2 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) (Φ.app (op ⦋2⦌) σ2))) :=
          edgeIsEquivalence_of_edge_eq _
            (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) (Φ.app (op ⦋2⦌) σ1))) hdiag_eq hdiag1
        have hd2_2 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) (Φ.app (op ⦋2⦌) σ2))) := by
          have hj := hJ_equiv (A.obj.δ (1 : Fin 2) eA) u01
          refine edgeIsEquivalence_of_edge_eq _ _ ?_ hj
          change L.obj.map (SimplexCategory.δ (2 : Fin 3)).op (Φ.app (op ⦋2⦌) σ2) = Φ.app (op ⦋1⦌) _
          rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (2 : Fin 3)).op σ2]
          congr 1; apply Prod.ext
          · change A.obj.map (SimplexCategory.δ (2 : Fin 3)).op
              (A.obj.map (SimplexCategory.σ (0 : Fin 2)).op eA) =
              A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
                (A.obj.map (SimplexCategory.δ (1 : Fin 2)).op eA)
            rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
            have hcomp : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
                SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
              ext i; fin_cases i <;> rfl
            rw [← op_comp, ← op_comp, hcomp]
          · apply CategoryTheory.Functor.ext
            · intro i j _; exact PUnit.ext _ _
            · intro i; fin_cases i <;> rfl
        have hd0_2 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) (Φ.app (op ⦋2⦌) σ2))) :=
          hcancel_left_simplex (Φ.app (op ⦋2⦌) σ2) hd2_2 hdiag2
        refine edgeIsEquivalence_of_edge_eq _ _ ?_ hd0_2
        change Φ.app (op ⦋1⦌) _ = L.obj.map (SimplexCategory.δ (0 : Fin 3)).op (Φ.app (op ⦋2⦌) σ2)
        rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (0 : Fin 3)).op σ2]
        congr 1; apply Prod.ext
        · change eA = A.obj.map (SimplexCategory.δ (0 : Fin 3)).op
            (A.obj.map (SimplexCategory.σ (0 : Fin 2)).op eA)
          rw [← Functor.map_comp_apply]
          have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
            ext i; fin_cases i <;> rfl
          rw [← op_comp, hcomp, op_id, CategoryTheory.Functor.map_id]; rfl
        · apply CategoryTheory.Functor.ext
          · intro i j _; exact PUnit.ext _ _
          · intro i; fin_cases i <;> rfl
    -- Now factor `(eA, eJ)` as `(eA, id_{b0})` followed by `(id_{a1}, eJ)` via `σ = (σ 1 eA, σ 0 eJ)`.
    let σ : (A.obj ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) _⦋2⦌ :=
      (A.obj.σ (1 : Fin 2) eA,
       (CategoryTheory.nerve EquivalenceInterval.{u}).σ (0 : Fin 2) eJ)
    have hs01 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) (Φ.app (op ⦋2⦌) σ))) := by
      have hc := hInv_const (eJ.obj 0)
      refine edgeIsEquivalence_of_edge_eq _ _ ?_ hc
      change L.obj.map (SimplexCategory.δ (2 : Fin 3)).op (Φ.app (op ⦋2⦌) σ) = Φ.app (op ⦋1⦌) _
      rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (2 : Fin 3)).op σ]
      congr 1; apply Prod.ext
      · change A.obj.map (SimplexCategory.δ (2 : Fin 3)).op
          (A.obj.map (SimplexCategory.σ (1 : Fin 2)).op eA) = eA
        rw [← Functor.map_comp_apply]
        have hcomp : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
          ext i; fin_cases i <;> rfl
        rw [← op_comp, hcomp, op_id, CategoryTheory.Functor.map_id]; rfl
      · apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; fin_cases i <;> rfl
    have hs12 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) (Φ.app (op ⦋2⦌) σ))) := by
      have hj := hJ_equiv (A.obj.δ (0 : Fin 2) eA) eJ
      refine edgeIsEquivalence_of_edge_eq _ _ ?_ hj
      change L.obj.map (SimplexCategory.δ (0 : Fin 3)).op (Φ.app (op ⦋2⦌) σ) = Φ.app (op ⦋1⦌) _
      rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (0 : Fin 3)).op σ]
      congr 1; apply Prod.ext
      · change A.obj.map (SimplexCategory.δ (0 : Fin 3)).op
          (A.obj.map (SimplexCategory.σ (1 : Fin 2)).op eA) =
          A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (A.obj.map (SimplexCategory.δ (0 : Fin 2)).op eA)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
            SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i <;> rfl
        rw [← op_comp, ← op_comp, hcomp]
      · apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; fin_cases i <;> rfl
    have hs02 : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (1 : Fin 3) (Φ.app (op ⦋2⦌) σ))) :=
      hcomp_simplex (Φ.app (op ⦋2⦌) σ) hs01 hs12
    refine edgeIsEquivalence_of_edge_eq _ _ ?_ hs02
    change Φ.app (op ⦋1⦌) _ = L.obj.map (SimplexCategory.δ (1 : Fin 3)).op (Φ.app (op ⦋2⦌) σ)
    rw [← NatTrans.naturality_apply Φ (SimplexCategory.δ (1 : Fin 3)).op σ]
    congr 1; apply Prod.ext
    · change eA = A.obj.map (SimplexCategory.δ (1 : Fin 3)).op
        (A.obj.map (SimplexCategory.σ (1 : Fin 2)).op eA)
      rw [← Functor.map_comp_apply]
      have hcomp : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext i; fin_cases i <;> rfl
      rw [← op_comp, hcomp, op_id, CategoryTheory.Functor.map_id]; rfl
    · apply CategoryTheory.Functor.ext
      · intro i j _; exact PUnit.ext _ _
      · intro i; fin_cases i <;> rfl
  have hiff0 := equivIntervalPullback_mappingLocalization_iff W Φ hInvΦ p equivalenceIntervalZero
  have hiff1 := equivIntervalPullback_mappingLocalization_iff W Φ hInvΦ p equivalenceIntervalOne
  have htransport : ∀ {g₁ g₂ : A.obj ⟶ L.obj} (hg : g₁ = g₂),
      have : LeftFibration (pullback.fst g₁ p) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback g₁ p)
      have : LeftFibration (pullback.fst g₂ p) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback g₂ p)
      have : SSet.Quasicategory (pullback g₁ p) :=
        quasicategory_of_leftFibration (pullback.fst g₁ p)
      have : SSet.Quasicategory (pullback g₂ p) :=
        quasicategory_of_leftFibration (pullback.fst g₂ p)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.fst g₁ p) W)
        (ObjectProperty.homMk (pullback.snd g₁ p) :
          (⟨pullback g₁ p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) ↔
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.fst g₂ p) W)
        (ObjectProperty.homMk (pullback.snd g₂ p) :
          (⟨pullback g₂ p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
    intro g₁ g₂ hg
    subst hg
    exact Iff.rfl
  exact (htransport h0.symm).trans (hiff0.trans (hiff1.symm.trans (htransport h1)))

/-- **Uniqueness of mapping-quasicategory localizations up to bicategorical equivalence**:
any two mapping localizations `ell₁ : A ⟶ L₁` and `ell₂ : A ⟶ L₂` at the same edge marking `W`
are connected by a bicategorical equivalence `h : L₁ ⟶ L₂` with `ell₁ ≫ h ≅ ell₂`. -/
theorem exists_bicategoricalEquivalence_of_mappingLocalization
    {A L₁ L₂ : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell₁ : A ⟶ L₁} {ell₂ : A ⟶ L₂}
    (hloc₁ : MappingQuasicategoryLocalizationProperty W ell₁)
    (hloc₂ : MappingQuasicategoryLocalizationProperty W ell₂) :
    ∃ h : L₁ ⟶ L₂, IsBicategoricalEquivalence h ∧ Nonempty (ell₁ ≫ h ≅ ell₂) := by
  obtain ⟨h, eh⟩ := mappingLocalization_descend_mor hloc₁ ell₂ hloc₂.inverts
  obtain ⟨g, eg⟩ := mappingLocalization_descend_mor hloc₂ ell₁ hloc₁.inverts
  have hFF₁ := mappingLocalization_isWhiskerLeftFullyFaithful hloc₁
  have hFF₂ := mappingLocalization_isWhiskerLeftFullyFaithful hloc₂
  -- Build `unit : 𝟙 L₁ ≅ h ≫ g` by lifting `ell₁ ≫ 𝟙 L₁ ≅ ell₁ ≫ (h ≫ g)`.
  have hunitBase : ell₁ ≫ 𝟙 L₁ ≅ ell₁ ≫ (h ≫ g) :=
    (Bicategory.rightUnitor ell₁) ≪≫ eg.symm ≪≫
      (Bicategory.whiskerRightIso eh.symm g) ≪≫ (α_ ell₁ h g)
  obtain ⟨uHom, huHom⟩ := (hFF₁ L₁ (𝟙 L₁) (h ≫ g)).2 hunitBase.hom
  obtain ⟨uInv, huInv⟩ := (hFF₁ L₁ (h ≫ g) (𝟙 L₁)).2 hunitBase.inv
  dsimp only at huHom huInv
  have huHomInv : uHom ≫ uInv = 𝟙 (𝟙 L₁) := by
    apply (hFF₁ L₁ (𝟙 L₁) (𝟙 L₁)).1
    dsimp only
    rw [Bicategory.whiskerLeft_comp, huHom, huInv, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  have huInvHom : uInv ≫ uHom = 𝟙 (h ≫ g) := by
    apply (hFF₁ L₁ (h ≫ g) (h ≫ g)).1
    dsimp only
    rw [Bicategory.whiskerLeft_comp, huInv, huHom, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  let unit : 𝟙 L₁ ≅ h ≫ g := ⟨uHom, uInv, huHomInv, huInvHom⟩
  -- Symmetrically build `counit : g ≫ h ≅ 𝟙 L₂`.
  have hcounitBase : ell₂ ≫ (g ≫ h) ≅ ell₂ ≫ 𝟙 L₂ :=
    (α_ ell₂ g h).symm ≪≫ (Bicategory.whiskerRightIso eg h) ≪≫ eh ≪≫
      (Bicategory.rightUnitor ell₂).symm
  obtain ⟨cHom, hcHom⟩ := (hFF₂ L₂ (g ≫ h) (𝟙 L₂)).2 hcounitBase.hom
  obtain ⟨cInv, hcInv⟩ := (hFF₂ L₂ (𝟙 L₂) (g ≫ h)).2 hcounitBase.inv
  dsimp only at hcHom hcInv
  have hcHomInv : cHom ≫ cInv = 𝟙 (g ≫ h) := by
    apply (hFF₂ L₂ (g ≫ h) (g ≫ h)).1
    dsimp only
    rw [Bicategory.whiskerLeft_comp, hcHom, hcInv, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  have hcInvHom : cInv ≫ cHom = 𝟙 (𝟙 L₂) := by
    apply (hFF₂ L₂ (𝟙 L₂) (𝟙 L₂)).1
    dsimp only
    rw [Bicategory.whiskerLeft_comp, hcInv, hcHom, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  let counit : g ≫ h ≅ 𝟙 L₂ := ⟨cHom, cInv, hcHomInv, hcInvHom⟩
  exact ⟨h, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩, ⟨eh⟩⟩

/-- **Transfer of `HasLeftFibrationPullbackLocalization` across equivalent localizations**:
if `ell₁ : A ⟶ L₁` and `ell₂ : A ⟶ L₂` are both mapping localizations at `W` and `ell₁` satisfies
left-fibration pullback invariance, then so does `ell₂`. -/
theorem hasLeftFibrationPullbackLocalization_of_mappingLocalization_equiv
    {A L₁ L₂ : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {ell₁ : A ⟶ L₁} {ell₂ : A ⟶ L₂}
    (hloc₁ : MappingQuasicategoryLocalizationProperty W ell₁)
    (hloc₂ : MappingQuasicategoryLocalizationProperty W ell₂)
    (hpb₁ : HasLeftFibrationPullbackLocalization W ell₁) :
    HasLeftFibrationPullbackLocalization W ell₂ := by
  obtain ⟨h, hh, ⟨α⟩⟩ := exists_bicategoricalEquivalence_of_mappingLocalization hloc₁ hloc₂
  intro E p hp
  have : SSet.Quasicategory L₁.obj := L₁.property
  have : SSet.Quasicategory L₂.obj := L₂.property
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  let p₁ : pullback h.hom p ⟶ L₁.obj := pullback.fst h.hom p
  let hE : pullback h.hom p ⟶ E := pullback.snd h.hom p
  have : LeftFibration p₁ := leftFibration_of_isPullback (IsPullback.of_hasPullback h.hom p)
  have : SSet.Quasicategory (pullback h.hom p) := quasicategory_of_leftFibration p₁
  -- `hE : pullback h p ⟶ E` is a bicategorical equivalence by right properness along isofibrations.
  have hhE : IsBicategoricalEquivalence
      (ObjectProperty.homMk hE :
        (⟨pullback h.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
    have hpb_id : IsPullback p (𝟙 E) (𝟙 L₂.obj) p := IsPullback.of_id_snd
    have hq_iso : QCatIsofibration p := qcatIsofibration_of_leftFibration p
    have hraw := isBicategoricalEquivalence_pullback_left_of_isofibration
      (IsPullback.of_hasPullback h.hom p) hpb_id hq_iso h.hom (Category.comp_id h.hom) hh
    have heq : hpb_id.lift (p₁ ≫ h.hom) hE (by rw [Category.assoc, Category.comp_id]; exact pullback.condition) =
        hE := by
      have := hpb_id.lift_snd (p₁ ≫ h.hom) hE (by rw [Category.assoc, Category.comp_id]; exact pullback.condition)
      simpa only [Category.comp_id] using this
    have hmor : (ObjectProperty.homMk
        (hpb_id.lift (p₁ ≫ h.hom) hE (by rw [Category.assoc, Category.comp_id]; exact pullback.condition)) :
          (⟨pullback h.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) =
        ObjectProperty.homMk hE := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact heq
    exact hmor ▸ hraw
  -- Pull back `p₁` along `ell₁`, then postcompose with `hE`.
  have hloc_p₁ := hpb₁ p₁
  dsimp only at hloc_p₁
  have : LeftFibration (pullback.fst ell₁.hom p₁) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback ell₁.hom p₁)
  have : SSet.Quasicategory (pullback ell₁.hom p₁) :=
    quasicategory_of_leftFibration (pullback.fst ell₁.hom p₁)
  let g₁ : (⟨pullback ell₁.hom p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback h.hom p, inferInstance⟩ :=
    ObjectProperty.homMk (pullback.snd ell₁.hom p₁)
  let g₂ : (⟨pullback h.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩ :=
    ObjectProperty.homMk hE
  have hloc_paste :
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.fst ell₁.hom p₁) W) (g₁ ≫ g₂) :=
    MappingQuasicategoryLocalizationProperty.postcomp_of_bicategoricalEquivalence
      (W := pullbackEdgeMarkingAlong (pullback.fst ell₁.hom p₁) W)
      (ell := g₁) (b := g₂) hloc_p₁ hhE
  -- Paste pullbacks to identify `pullback ell₁ p₁` with `pullback (ell₁ ≫ h) p`.
  have hpaste : IsPullback (pullback.fst ell₁.hom p₁) (pullback.snd ell₁.hom p₁ ≫ hE)
      (ell₁ ≫ h).hom p :=
    (IsPullback.of_hasPullback ell₁.hom p₁).paste_vert (IsPullback.of_hasPullback h.hom p)
  have : LeftFibration (pullback.fst (ell₁ ≫ h).hom p) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (ell₁ ≫ h).hom p)
  have : SSet.Quasicategory (pullback (ell₁ ≫ h).hom p) :=
    quasicategory_of_leftFibration (pullback.fst (ell₁ ≫ h).hom p)
  let isoPaste : pullback (ell₁ ≫ h).hom p ≅ pullback ell₁.hom p₁ :=
    (IsPullback.of_hasPullback (ell₁ ≫ h).hom p).isoIsPullback _ _ hpaste
  have hiso_fst : isoPaste.hom ≫ pullback.fst ell₁.hom p₁ = pullback.fst (ell₁ ≫ h).hom p :=
    IsPullback.isoIsPullback_hom_fst _ _ _ hpaste
  have hiso_snd : isoPaste.hom ≫ (pullback.snd ell₁.hom p₁ ≫ hE) = pullback.snd (ell₁ ≫ h).hom p :=
    IsPullback.isoIsPullback_hom_snd _ _ _ hpaste
  let isoPasteQ :
      (⟨pullback (ell₁ ≫ h).hom p, inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨pullback ell₁.hom p₁, inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoPaste.hom
      inv := ObjectProperty.homMk isoPaste.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoPaste.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoPaste.inv_hom_id }
  have hloc_comp :
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.fst (ell₁ ≫ h).hom p) W)
        (ObjectProperty.homMk (pullback.snd (ell₁ ≫ h).hom p) :
          (⟨pullback (ell₁ ≫ h).hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
    have hforw : ∀ e : (pullback (ell₁ ≫ h).hom p) _⦋1⦌,
        (pullbackEdgeMarkingAlong (pullback.fst (ell₁ ≫ h).hom p) W).marked e →
          (pullbackEdgeMarkingAlong (pullback.fst ell₁.hom p₁) W).marked
            (isoPasteQ.hom.hom.app (op ⦋1⦌) e) := by
      intro e he
      change W.marked ((isoPaste.hom ≫ pullback.fst ell₁.hom p₁).app (op ⦋1⦌) e)
      rw [hiso_fst]; exact he
    have hback : ∀ e : (pullback ell₁.hom p₁) _⦋1⦌,
        (pullbackEdgeMarkingAlong (pullback.fst ell₁.hom p₁) W).marked e →
          (pullbackEdgeMarkingAlong (pullback.fst (ell₁ ≫ h).hom p) W).marked
            (isoPasteQ.inv.hom.app (op ⦋1⦌) e) := by
      intro e he
      change W.marked ((isoPaste.inv ≫ pullback.fst (ell₁ ≫ h).hom p).app (op ⦋1⦌) e)
      rw [← hiso_fst, ← Category.assoc, isoPaste.inv_hom_id, Category.id_comp]; exact he
    have htr := mappingLocalization_of_strictIso_left isoPasteQ _ hforw hback hloc_paste
    have heq : isoPasteQ.hom ≫
        ((ObjectProperty.homMk (pullback.snd ell₁.hom p₁) :
          (⟨pullback ell₁.hom p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback h.hom p, inferInstance⟩) ≫
          (ObjectProperty.homMk hE :
            (⟨pullback h.hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩)) =
        (ObjectProperty.homMk (pullback.snd (ell₁ ≫ h).hom p) :
          (⟨pullback (ell₁ ≫ h).hom p, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hiso_snd
    exact heq ▸ htr
  have hInvComp : InvertsMarkedEdges W (ell₁ ≫ h).hom :=
    (MappingQuasicategoryLocalizationProperty.postcomp_of_bicategoricalEquivalence
      W ell₁ h hloc₁ hh).inverts
  exact (leftFibration_pullback_mappingLocalization_of_twoIso W α hInvComp p).1 hloc_comp

/-- Opposite relative category structure on `Cᵒᵖ`. -/
def relativeCategoryData_op {C : Type u} [Category.{v} C]
    (R : RelativeCategoryData C) : RelativeCategoryData Cᵒᵖ where
  weakEquivalences := fun _ _ f ↦ R.weakEquivalences f.unop
  isMultiplicative :=
    { id_mem := fun X ↦ R.isMultiplicative.id_mem X.unop
      comp_mem := fun _ _ hf hg ↦ R.isMultiplicative.comp_mem _ _ hg hf }

/-- Canonical isomorphism `(nerve C)ᵒᵖ ≅ nerve (Cᵒᵖ)` sending a chain `x₀ → … → xₙ` in `C` to
the reversed opposite chain `op xₙ → … → op x₀` in `Cᵒᵖ`. -/
def nerveOpIso (C : Type u) [Category.{v} C] :
    SSet.opFunctor.{max u v}.obj (CategoryTheory.nerve C) ≅ CategoryTheory.nerve Cᵒᵖ where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun F ↦
        { obj := fun i ↦ Opposite.op ((SSet.opObjEquiv F).obj i.rev)
          map := fun {i j} h ↦
            Opposite.op ((SSet.opObjEquiv F).map (homOfLE (Fin.rev_le_rev.mpr (leOfHom h))))
          map_id := fun i ↦ by
            have hid : homOfLE (Fin.rev_le_rev.mpr (leOfHom (𝟙 i))) = 𝟙 i.rev := rfl
            rw [hid, CategoryTheory.Functor.map_id]; rfl
          map_comp := fun {i j k} f g ↦ by
            change Opposite.op ((SSet.opObjEquiv F).map _) =
              Opposite.op ((SSet.opObjEquiv F).map (homOfLE (Fin.rev_le_rev.mpr (leOfHom g))) ≫
                (SSet.opObjEquiv F).map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))))
            rw [← CategoryTheory.Functor.map_comp]; rfl }
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro F
        apply CategoryTheory.Functor.ext
        · intro i j h
          dsimp
          have hp : ∀ k : Fin (V.unop.len + 1),
              (SimplexCategory.toCat.map (SimplexCategory.rev.op.map φ).unop).toFunctor.obj k.rev =
                ((SimplexCategory.toCat.map φ.unop).toFunctor.obj k).rev :=
            fun k ↦ congrArg Fin.rev (congrArg φ.unop.toOrderHom (Fin.rev_rev k))
          have haux : ∀ {a b c d : Fin (U.unop.len + 1)} (hab : a ≤ b) (hcd : c ≤ d)
              (ha : a = c) (hb : b = d),
              ((SSet.opObjEquiv F).map (homOfLE hab)).op =
                eqToHom (congrArg (fun x ↦ Opposite.op ((SSet.opObjEquiv F).obj x)) hb) ≫
                  ((SSet.opObjEquiv F).map (homOfLE hcd)).op ≫
                  eqToHom (congrArg (fun x ↦ Opposite.op ((SSet.opObjEquiv F).obj x)) ha.symm) := by
            intro a b c d hab hcd ha hb
            subst ha; subst hb
            simp
          exact haux _ _ (hp j) (hp i)
        · intro i
          dsimp
          change Opposite.op ((SSet.opObjEquiv F).obj (((SimplexCategory.rev.map φ.unop).toOrderHom i.rev))) =
            Opposite.op ((SSet.opObjEquiv F).obj (φ.unop.toOrderHom i).rev)
          congr 2
          exact congrArg Fin.rev (congrArg φ.unop.toOrderHom (Fin.rev_rev i)) }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun G ↦
        SSet.opObjEquiv.symm
          { obj := fun i ↦ (G.obj i.rev).unop
            map := fun {i j} h ↦ (G.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom h)))).unop
            map_id := fun i ↦ by
              have hid : homOfLE (Fin.rev_le_rev.mpr (leOfHom (𝟙 i))) = 𝟙 i.rev := rfl
              rw [hid, CategoryTheory.Functor.map_id]; rfl
            map_comp := fun {i j k} f g ↦ by
              rw [← CategoryTheory.unop_comp, ← CategoryTheory.Functor.map_comp]; rfl }
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro G
        apply SSet.opObjEquiv.injective
        apply CategoryTheory.Functor.ext
        · intro i j h
          dsimp
          have hp : ∀ k : Fin (V.unop.len + 1),
              (SimplexCategory.toCat.map φ.unop).toFunctor.obj k.rev =
                ((SimplexCategory.toCat.map (SimplexCategory.rev.op.map φ).unop).toFunctor.obj k).rev :=
            fun k ↦ (Fin.rev_rev _).symm
          have haux : ∀ {a b c d : Fin (U.unop.len + 1)} (hab : a ≤ b) (hcd : c ≤ d)
              (ha : a = c) (hb : b = d),
              (G.map (homOfLE hab)).unop =
                eqToHom (congrArg (fun x ↦ (G.obj x).unop) hb) ≫
                  (G.map (homOfLE hcd)).unop ≫
                  eqToHom (congrArg (fun x ↦ (G.obj x).unop) ha.symm) := by
            intro a b c d hab hcd ha hb
            subst ha; subst hb
            simp
          exact haux _ _ (hp j) (hp i)
        · intro i
          dsimp
          change (G.obj (φ.unop.toOrderHom i.rev)).unop =
            (G.obj ((SimplexCategory.rev.map φ.unop).toOrderHom i).rev).unop
          congr 2
          exact (Fin.rev_rev _).symm }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro F
    apply SSet.opObjEquiv.injective
    apply CategoryTheory.Functor.ext
    · intro i j h
      dsimp
      have haux : ∀ {a b c d : Fin (U.unop.len + 1)} (hab : a ≤ b) (hcd : c ≤ d)
          (ha : a = c) (hb : b = d),
          (SSet.opObjEquiv F).map (homOfLE hab) =
            eqToHom (congrArg (SSet.opObjEquiv F).obj ha) ≫
              (SSet.opObjEquiv F).map (homOfLE hcd) ≫
              eqToHom (congrArg (SSet.opObjEquiv F).obj hb.symm) := by
        intro a b c d hab hcd ha hb
        subst ha; subst hb
        simp
      exact haux _ _ (Fin.rev_rev i) (Fin.rev_rev j)
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro G
    apply CategoryTheory.Functor.ext
    · intro i j h
      dsimp
      have haux : ∀ {a b c d : Fin (U.unop.len + 1)} (hab : a ≤ b) (hcd : c ≤ d)
          (ha : a = c) (hb : b = d),
          G.map (homOfLE hab) =
            eqToHom (congrArg G.obj ha) ≫
              G.map (homOfLE hcd) ≫
              eqToHom (congrArg G.obj hb.symm) := by
        intro a b c d hab hcd ha hb
        subst ha; subst hb
        simp
      exact haux _ _ (Fin.rev_rev i) (Fin.rev_rev j)

lemma nerveOpIso_marked_iff {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    (e : (SSet.opFunctor.{max u v}.obj (CategoryTheory.nerve C)) _⦋1⦌) :
    (opEdgeMarking (relativeNerveEdgeMarking R)).marked e ↔
      (relativeNerveEdgeMarking (relativeCategoryData_op R)).marked
        ((nerveOpIso C).hom.app (op ⦋1⦌) e) := by
  constructor
  · rintro ⟨X, Y, f, hf, he⟩
    refine ⟨Opposite.op Y, Opposite.op X, f.op, hf, ?_⟩
    have he' : e = SSet.opObjEquiv.symm (CategoryTheory.nerve.edgeMk f).edge :=
      SSet.opObjEquiv.injective (he.trans (Equiv.apply_symm_apply _ _).symm)
    subst he'
    apply CategoryTheory.Functor.ext
    · intro i j h
      fin_cases i <;> fin_cases j
      · have : h = 𝟙 _ := Subsingleton.elim _ _
        subst this
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        simp
      · change Opposite.op ((CategoryTheory.nerve.edgeMk f).edge.map
            (homOfLE (Fin.zero_le (1 : Fin 2)))) =
          eqToHom _ ≫ (CategoryTheory.nerve.edgeMk f.op).edge.map h ≫ eqToHom _
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        rfl
      · exact absurd (leOfHom h) (by decide)
      · have : h = 𝟙 _ := Subsingleton.elim _ _
        subst this
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        simp
    · intro i
      fin_cases i <;> rfl
  · rintro ⟨X, Y, f, hf, he⟩
    refine ⟨Y.unop, X.unop, f.unop, hf, ?_⟩
    have he' := congrArg (fun z ↦ (nerveOpIso C).inv.app (op ⦋1⦌) z) he
    have hcancel : (nerveOpIso C).inv.app (op ⦋1⦌) ((nerveOpIso C).hom.app (op ⦋1⦌) e) = e := by
      have h := congrArg (fun φ : SSet.opFunctor.{max u v}.obj (CategoryTheory.nerve C) ⟶
        SSet.opFunctor.{max u v}.obj (CategoryTheory.nerve C) ↦ φ.app (op ⦋1⦌) e)
        (nerveOpIso C).hom_inv_id
      exact h
    rw [hcancel] at he'
    have hobj : SSet.opObjEquiv e = SSet.opObjEquiv ((nerveOpIso C).inv.app (op ⦋1⦌) (CategoryTheory.nerve.edgeMk f).edge) :=
      congrArg SSet.opObjEquiv he'
    rw [hobj]
    apply CategoryTheory.Functor.ext
    · intro i j h
      fin_cases i <;> fin_cases j
      · have : h = 𝟙 _ := Subsingleton.elim _ _
        subst this
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        simp
      · change ((CategoryTheory.nerve.edgeMk f).edge.map (homOfLE (Fin.zero_le (1 : Fin 2)))).unop = _
        simp [CategoryTheory.nerve.edgeMk]
      · exact absurd (leOfHom h) (by decide)
      · have : h = 𝟙 _ := Subsingleton.elim _ _
        subst this
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        simp
    · intro i
      fin_cases i
      · change ((CategoryTheory.nerve.edgeMk f).edge.obj 1).unop = Y.unop; rfl
      · change ((CategoryTheory.nerve.edgeMk f).edge.obj 0).unop = X.unop; rfl

/-- Every `R.equivalenceForcingMap` is a `MappingQuasicategoryLocalizationProperty` at
`relativeNerveEdgeMarking R`, obtained by specializing `leftFibration_pullback_mappingLocalization`
to `𝟙 R.equivalenceForcingQCat.obj`. -/
private theorem equivalenceForcing_mappingLocalization
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C) :
    MappingQuasicategoryLocalizationProperty
      (relativeNerveEdgeMarking R)
      (ObjectProperty.homMk R.equivalenceForcingMap :
        (⟨CategoryTheory.nerve C, inferInstance⟩ : SSet.QCat.{max u v}) ⟶
          R.equivalenceForcingQCat) := by
  have : LeftFibration (𝟙 R.equivalenceForcingQCat.obj) := ⟨fun _ _ _ _ ↦ inferInstance⟩
  have h1 := leftFibration_pullback_mappingLocalization R (𝟙 R.equivalenceForcingQCat.obj)
  have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
  have : LeftFibration (pullback.fst R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj)) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj))
  have : SSet.Quasicategory (pullback R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj)) :=
    quasicategory_of_leftFibration
      (pullback.fst R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj))
  let isoId : CategoryTheory.nerve C ≅
      pullback R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj) :=
    { hom := pullback.lift (𝟙 (CategoryTheory.nerve C)) R.equivalenceForcingMap (by simp)
      inv := pullback.fst R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj)
      hom_inv_id := pullback.lift_fst _ _ _
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          exact pullback.condition.trans (Category.comp_id _) }
  let isoIdQ : (⟨CategoryTheory.nerve C, inferInstance⟩ : SSet.QCat.{max u v}) ≅
      ⟨pullback R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj), inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoId.hom
      inv := ObjectProperty.homMk isoId.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoId.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoId.inv_hom_id }
  have hforw : ∀ s : (CategoryTheory.nerve C) _⦋1⦌,
      (relativeNerveEdgeMarking R).marked s →
        (pullbackEdgeMarkingAlong
          (pullback.fst R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj))
          (relativeNerveEdgeMarking R)).marked (isoIdQ.hom.hom.app (op ⦋1⦌) s) := by
    intro s hs
    change (relativeNerveEdgeMarking R).marked
      (((isoId.hom ≫ pullback.fst R.equivalenceForcingMap (𝟙 _)).app (op ⦋1⦌)) s)
    rw [pullback.lift_fst]; exact hs
  have hback : ∀ s : (pullback R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj)) _⦋1⦌,
      (pullbackEdgeMarkingAlong
        (pullback.fst R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj))
        (relativeNerveEdgeMarking R)).marked s →
        (relativeNerveEdgeMarking R).marked (isoIdQ.inv.hom.app (op ⦋1⦌) s) :=
    fun _ hs ↦ hs
  have htr := mappingLocalization_of_strictIso_left isoIdQ _ hforw hback h1
  have heq : isoIdQ.hom ≫
      (ObjectProperty.homMk (pullback.snd R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj)) :
        (⟨pullback R.equivalenceForcingMap (𝟙 R.equivalenceForcingQCat.obj), inferInstance⟩ :
          SSet.QCat.{max u v}) ⟶ R.equivalenceForcingQCat) =
      ObjectProperty.homMk R.equivalenceForcingMap := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact pullback.lift_snd _ _ _
  exact heq ▸ htr

/-- **Right-fibration pullback invariance of quasicategory localizations (unconditional)**:
for any relative category `(C, R)` and any `RightFibration p : E ⟶ R.equivalenceForcingQCat.obj`,
the pulled-back map `pullback R.equivalenceForcingMap p ⟶ E` is a mapping-quasicategory
localization at `pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R)`. -/
theorem rightFibration_pullback_mappingLocalization
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E : SSet.{max u v}} (p : E ⟶ R.equivalenceForcingQCat.obj) [RightFibration p] :
    have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
    have : SSet.Quasicategory E := quasicategory_of_rightFibration p
    have : RightFibration (pullback.fst R.equivalenceForcingMap p) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback R.equivalenceForcingMap p)
    have : SSet.Quasicategory (pullback R.equivalenceForcingMap p) :=
      quasicategory_of_rightFibration (pullback.fst R.equivalenceForcingMap p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R))
      (ObjectProperty.homMk (pullback.snd R.equivalenceForcingMap p) :
        (⟨pullback R.equivalenceForcingMap p, inferInstance⟩ : SSet.QCat.{max u v}) ⟶
          ⟨E, inferInstance⟩) := by
  let ellQ : (⟨CategoryTheory.nerve C, inferInstance⟩ : SSet.QCat.{max u v}) ⟶
      R.equivalenceForcingQCat := ObjectProperty.homMk R.equivalenceForcingMap
  have hlocR : MappingQuasicategoryLocalizationProperty (relativeNerveEdgeMarking R) ellQ :=
    equivalenceForcing_mappingLocalization R
  let Rop := relativeCategoryData_op R
  let ellRopQ : (⟨CategoryTheory.nerve Cᵒᵖ, inferInstance⟩ : SSet.QCat.{max u v}) ⟶
      Rop.equivalenceForcingQCat := ObjectProperty.homMk Rop.equivalenceForcingMap
  have hlocRop : MappingQuasicategoryLocalizationProperty (relativeNerveEdgeMarking Rop) ellRopQ :=
    equivalenceForcing_mappingLocalization Rop
  have hpbRop : HasLeftFibrationPullbackLocalization (relativeNerveEdgeMarking Rop) ellRopQ :=
    fun q _ ↦ leftFibration_pullback_mappingLocalization Rop q
  have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
  let ellOpQ : opQCat (⟨CategoryTheory.nerve C, inferInstance⟩ : SSet.QCat.{max u v}) ⟶
      opQCat R.equivalenceForcingQCat :=
    opQCatMap ellQ
  have hlocOp : MappingQuasicategoryLocalizationProperty
      (opEdgeMarking (relativeNerveEdgeMarking R)) ellOpQ :=
    mappingLocalization_op hlocR
  let isoNerveQ :
      (⟨CategoryTheory.nerve Cᵒᵖ, inferInstance⟩ : SSet.QCat.{max u v}) ≅
        ⟨SSet.opFunctor.{max u v}.obj (CategoryTheory.nerve C), inferInstance⟩ :=
    { hom := ObjectProperty.homMk (nerveOpIso C).inv
      inv := ObjectProperty.homMk (nerveOpIso C).hom
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (nerveOpIso C).inv_hom_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact (nerveOpIso C).hom_inv_id }
  have hmarkInv : ∀ e : (CategoryTheory.nerve Cᵒᵖ) _⦋1⦌,
      (relativeNerveEdgeMarking Rop).marked e ↔
        (opEdgeMarking (relativeNerveEdgeMarking R)).marked
          ((nerveOpIso C).inv.app (op ⦋1⦌) e) := by
    intro e
    have h1 := nerveOpIso_marked_iff R ((nerveOpIso C).inv.app (op ⦋1⦌) e)
    have h2 : (nerveOpIso C).hom.app (op ⦋1⦌) ((nerveOpIso C).inv.app (op ⦋1⦌) e) = e := by
      have h := congrArg (fun φ : CategoryTheory.nerve Cᵒᵖ ⟶ CategoryTheory.nerve Cᵒᵖ ↦
        φ.app (op ⦋1⦌) e) (nerveOpIso C).inv_hom_id
      exact h
    rw [h2] at h1
    exact h1.symm
  have hlocViaNerve : MappingQuasicategoryLocalizationProperty
      (relativeNerveEdgeMarking Rop) (isoNerveQ.hom ≫ ellOpQ) :=
    mappingLocalization_of_strictIso_left isoNerveQ ellOpQ
      (fun e he ↦ (hmarkInv e).1 he)
      (fun e he ↦ (nerveOpIso_marked_iff R e).1 he) hlocOp
  have hpbViaNerve : HasLeftFibrationPullbackLocalization
      (relativeNerveEdgeMarking Rop) (isoNerveQ.hom ≫ ellOpQ) :=
    hasLeftFibrationPullbackLocalization_of_mappingLocalization_equiv hlocRop hlocViaNerve hpbRop
  -- Transfer `HasLeftFibrationPullbackLocalization` back across `isoNerveQ.inv : (nerve C)ᵒᵖ ≅ nerve Cᵒᵖ`.
  have hpbOp : HasLeftFibrationPullbackLocalization
      (opEdgeMarking (relativeNerveEdgeMarking R)) ellOpQ := by
    intro E' q' hq'
    have : SSet.Quasicategory (opQCat R.equivalenceForcingQCat).obj :=
      (opQCat R.equivalenceForcingQCat).property
    have : SSet.Quasicategory (opQCat (⟨CategoryTheory.nerve C, inferInstance⟩ :
        SSet.QCat.{max u v})).obj :=
      (opQCat (⟨CategoryTheory.nerve C, inferInstance⟩ : SSet.QCat.{max u v})).property
    have : SSet.Quasicategory E' := quasicategory_of_leftFibration q'
    have h1 := hpbViaNerve q'
    have : LeftFibration (pullback.fst (isoNerveQ.hom ≫ ellOpQ).hom q') :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback (isoNerveQ.hom ≫ ellOpQ).hom q')
    have : LeftFibration (pullback.fst ellOpQ.hom q') :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback ellOpQ.hom q')
    have : SSet.Quasicategory (pullback (isoNerveQ.hom ≫ ellOpQ).hom q') :=
      quasicategory_of_leftFibration (pullback.fst (isoNerveQ.hom ≫ ellOpQ).hom q')
    have : SSet.Quasicategory (pullback ellOpQ.hom q') :=
      quasicategory_of_leftFibration (pullback.fst ellOpQ.hom q')
    -- Build isomorphism `pullback ellOpQ q' ≅ pullback (isoNerveQ.hom ≫ ellOpQ) q'`.
    let isoPB : pullback ellOpQ.hom q' ≅ pullback (isoNerveQ.hom ≫ ellOpQ).hom q' :=
      { hom := pullback.lift (pullback.fst ellOpQ.hom q' ≫ (nerveOpIso C).hom)
          (pullback.snd ellOpQ.hom q') (by
            change (pullback.fst ellOpQ.hom q' ≫ (nerveOpIso C).hom) ≫
                ((nerveOpIso C).inv ≫ ellOpQ.hom) = pullback.snd ellOpQ.hom q' ≫ q'
            rw [Category.assoc, ← Category.assoc (nerveOpIso C).hom, (nerveOpIso C).hom_inv_id,
              Category.id_comp]
            exact pullback.condition)
        inv := pullback.lift (pullback.fst (isoNerveQ.hom ≫ ellOpQ).hom q' ≫ (nerveOpIso C).inv)
          (pullback.snd (isoNerveQ.hom ≫ ellOpQ).hom q') (by
            rw [Category.assoc]
            exact pullback.condition)
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, (nerveOpIso C).hom_inv_id]
            rw [Category.id_comp]
            exact Category.comp_id (pullback.fst ellOpQ.hom q')
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, (nerveOpIso C).inv_hom_id, Category.comp_id, Category.id_comp]
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp] }
    let isoPBQ :
        (⟨pullback ellOpQ.hom q', inferInstance⟩ : SSet.QCat.{max u v}) ≅
          ⟨pullback (isoNerveQ.hom ≫ ellOpQ).hom q', inferInstance⟩ :=
      { hom := ObjectProperty.homMk isoPB.hom
        inv := ObjectProperty.homMk isoPB.inv
        hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoPB.hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoPB.inv_hom_id }
    have hforwPB : ∀ e : (pullback ellOpQ.hom q') _⦋1⦌,
        (pullbackEdgeMarkingAlong (pullback.fst ellOpQ.hom q')
          (opEdgeMarking (relativeNerveEdgeMarking R))).marked e →
        (pullbackEdgeMarkingAlong (pullback.fst (isoNerveQ.hom ≫ ellOpQ).hom q')
          (relativeNerveEdgeMarking Rop)).marked (isoPBQ.hom.hom.app (op ⦋1⦌) e) := by
      intro e he
      change (relativeNerveEdgeMarking Rop).marked
          (((isoPB.hom ≫ pullback.fst (isoNerveQ.hom ≫ ellOpQ).hom q').app (op ⦋1⦌)) e)
      rw [pullback.lift_fst]
      exact (nerveOpIso_marked_iff R ((pullback.fst ellOpQ.hom q').app (op ⦋1⦌) e)).1 he
    have hbackPB : ∀ e : (pullback (isoNerveQ.hom ≫ ellOpQ).hom q') _⦋1⦌,
        (pullbackEdgeMarkingAlong (pullback.fst (isoNerveQ.hom ≫ ellOpQ).hom q')
          (relativeNerveEdgeMarking Rop)).marked e →
        (pullbackEdgeMarkingAlong (pullback.fst ellOpQ.hom q')
          (opEdgeMarking (relativeNerveEdgeMarking R))).marked (isoPBQ.inv.hom.app (op ⦋1⦌) e) := by
      intro e he
      change (opEdgeMarking (relativeNerveEdgeMarking R)).marked
          (((isoPB.inv ≫ pullback.fst ellOpQ.hom q').app (op ⦋1⦌)) e)
      rw [pullback.lift_fst]
      exact (hmarkInv ((pullback.fst (isoNerveQ.hom ≫ ellOpQ).hom q').app (op ⦋1⦌) e)).1 he
    have htr := mappingLocalization_of_strictIso_left isoPBQ _ hforwPB hbackPB h1
    have heq : isoPBQ.hom ≫
        (ObjectProperty.homMk (pullback.snd (isoNerveQ.hom ≫ ellOpQ).hom q') :
          (⟨pullback (isoNerveQ.hom ≫ ellOpQ).hom q', inferInstance⟩ : SSet.QCat.{max u v}) ⟶
            ⟨E', inferInstance⟩) =
        (ObjectProperty.homMk (pullback.snd ellOpQ.hom q') :
          (⟨pullback ellOpQ.hom q', inferInstance⟩ : SSet.QCat.{max u v}) ⟶ ⟨E', inferInstance⟩) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact pullback.lift_snd _ _ _
    dsimp only
    exact heq ▸ htr
  exact rightFibration_pullback_mappingLocalization_of_op hpbOp p

open MetrizableBoundedComplexes in
/-- **Specialization to chain-homotopy localization of metrizable DG complexes**:
pulling back `chainHomotopyLocalizationMap` along any `RightFibration p : E ⟶ chainHomotopyLocalizationQCat.obj`
yields a mapping-quasicategory localization at the pulled-back chain-homotopy equivalence marking. -/
theorem chainHomotopyLocalization_rightFibration_pullback_mappingLocalization
    {E : SSet.{1}} (p : E ⟶ chainHomotopyLocalizationQCat.obj) [RightFibration p] :
    have : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
      chainHomotopyLocalizationQCat.property
    have : SSet.Quasicategory E := quasicategory_of_rightFibration p
    have : RightFibration (pullback.fst chainHomotopyLocalizationMap p) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback chainHomotopyLocalizationMap p)
    have : SSet.Quasicategory (pullback chainHomotopyLocalizationMap p) :=
      quasicategory_of_rightFibration (pullback.fst chainHomotopyLocalizationMap p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst chainHomotopyLocalizationMap p)
        chainHomotopyEquivalenceEdgeMarking)
      (ObjectProperty.homMk (pullback.snd chainHomotopyLocalizationMap p) :
        (⟨pullback chainHomotopyLocalizationMap p, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨E, inferInstance⟩) :=
  rightFibration_pullback_mappingLocalization chainHomotopyRelativeCategory p

end RightFibrationAndBaseChangeLocalization

/-! ## Section 3: Under-Slice, Over-Slice & Pushout Base-Change Localization -/

section OverUnderSliceAndPushoutBaseChange

open MetrizableBoundedComplexes (functorQCatPostcomp)

/-- Postcomposing a right fibration with an isomorphism yields a right fibration. -/
lemma rightFibration_comp_iso {X Y Z : SSet.{u}} (p : X ⟶ Y) [RightFibration p] (e : Y ≅ Z) :
    RightFibration (p ≫ e.hom) := by
  refine ⟨fun A B i hi ↦ ⟨fun {f g} sq ↦ ?_⟩⟩
  have sq' : CommSq f i p (g ≫ e.inv) :=
    ⟨by
      calc
        f ≫ p = (f ≫ (p ≫ e.hom)) ≫ e.inv := by
          rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
        _ = (i ≫ g) ≫ e.inv := by rw [sq.w]
        _ = i ≫ (g ≫ e.inv) := Category.assoc _ _ _⟩
  obtain ⟨hrlp⟩ := ‹RightFibration p›
  have : HasLiftingProperty i p := hrlp i hi
  exact ⟨⟨sq'.lift, sq'.fac_left, by
    rw [← Category.assoc, sq'.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]⟩⟩

/-- **Under-slice `edgeSourceFiberTarget` pullback localization**:
for any relative category `R` and vertex `x` in `R.equivalenceForcingQCat`, pulling back
`R.equivalenceForcingMap` along the under-slice target projection
`ev₁ : edgeSourceFiber (R.equivalenceForcingQCat.obj) x ⟶ R.equivalenceForcingQCat.obj`
yields a mapping-quasicategory localization at the pulled-back marking. -/
theorem edgeSourceFiberTarget_pullback_mappingLocalization
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    (x : R.equivalenceForcingQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
    have : SSet.Quasicategory (edgeSourceFiber R.equivalenceForcingQCat.obj x) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x)
    have : LeftFibration (pullback.fst R.equivalenceForcingMap
        (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x)) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback R.equivalenceForcingMap
          (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x))
    have : SSet.Quasicategory (pullback R.equivalenceForcingMap
        (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x)) :=
      quasicategory_of_leftFibration
        (pullback.fst R.equivalenceForcingMap
          (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (pullback.fst R.equivalenceForcingMap
          (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x))
        (relativeNerveEdgeMarking R))
      (ObjectProperty.homMk
        (pullback.snd R.equivalenceForcingMap
          (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x)) :
        (⟨pullback R.equivalenceForcingMap
            (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x), inferInstance⟩ :
            SSet.QCat.{max u v}) ⟶
          ⟨edgeSourceFiber R.equivalenceForcingQCat.obj x, inferInstance⟩) := by
  have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
  exact leftFibration_pullback_mappingLocalization R
    (edgeSourceFiberTarget R.equivalenceForcingQCat.obj x)

/-- **Diagram under-slice `diagramUnderProjection` pullback localization**:
for any relative category `R` and diagram `a : K ⟶ R.equivalenceForcingQCat.obj` whose
under-projection `diagramUnderProjection R.equivalenceForcingQCat.obj K a` is a left fibration,
pulling back `R.equivalenceForcingMap` along `diagramUnderProjection` yields a
mapping-quasicategory localization at the pulled-back marking. -/
theorem diagramUnderProjection_pullback_mappingLocalization
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    (K : SSet.{max u v}) (a : K ⟶ R.equivalenceForcingQCat.obj)
    [LeftFibration (diagramUnderProjection R.equivalenceForcingQCat.obj K a)] :
    have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
    have : SSet.Quasicategory (diagramUnderSlice R.equivalenceForcingQCat.obj K a) :=
      quasicategory_of_leftFibration (diagramUnderProjection R.equivalenceForcingQCat.obj K a)
    have : LeftFibration (pullback.fst R.equivalenceForcingMap
        (diagramUnderProjection R.equivalenceForcingQCat.obj K a)) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a))
    have : SSet.Quasicategory (pullback R.equivalenceForcingMap
        (diagramUnderProjection R.equivalenceForcingQCat.obj K a)) :=
      quasicategory_of_leftFibration
        (pullback.fst R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (pullback.fst R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a))
        (relativeNerveEdgeMarking R))
      (ObjectProperty.homMk
        (pullback.snd R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a)) :
        (⟨pullback R.equivalenceForcingMap
            (diagramUnderProjection R.equivalenceForcingQCat.obj K a), inferInstance⟩ :
            SSet.QCat.{max u v}) ⟶
          ⟨diagramUnderSlice R.equivalenceForcingQCat.obj K a, inferInstance⟩) := by
  have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
  exact leftFibration_pullback_mappingLocalization R
    (diagramUnderProjection R.equivalenceForcingQCat.obj K a)

/-- Specialization of `diagramUnderProjection_pullback_mappingLocalization` when the join horn
corners are inner anodyne (via `diagramUnderProjection_leftFibration_of_innerAnodyne_corners`). -/
theorem diagramUnderProjection_pullback_mappingLocalization_of_innerAnodyne_corners
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    (K : SSet.{max u v}) (a : K ⟶ R.equivalenceForcingQCat.obj)
    (hcorners : ∀ (s : ℕ) (i : Fin (s + 2)),
      i < Fin.last (s + 1) →
        SSet.innerAnodyneExtensions
          (diagramUnderProjectionHornCornerMap K (s + 1) i)) :
    have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
    have : LeftFibration (diagramUnderProjection R.equivalenceForcingQCat.obj K a) :=
      diagramUnderProjection_leftFibration_of_innerAnodyne_corners
        R.equivalenceForcingQCat.obj K a hcorners
    have : SSet.Quasicategory (diagramUnderSlice R.equivalenceForcingQCat.obj K a) :=
      quasicategory_of_leftFibration (diagramUnderProjection R.equivalenceForcingQCat.obj K a)
    have : LeftFibration (pullback.fst R.equivalenceForcingMap
        (diagramUnderProjection R.equivalenceForcingQCat.obj K a)) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a))
    have : SSet.Quasicategory (pullback R.equivalenceForcingMap
        (diagramUnderProjection R.equivalenceForcingQCat.obj K a)) :=
      quasicategory_of_leftFibration
        (pullback.fst R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (pullback.fst R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a))
        (relativeNerveEdgeMarking R))
      (ObjectProperty.homMk
        (pullback.snd R.equivalenceForcingMap
          (diagramUnderProjection R.equivalenceForcingQCat.obj K a)) :
        (⟨pullback R.equivalenceForcingMap
            (diagramUnderProjection R.equivalenceForcingQCat.obj K a), inferInstance⟩ :
            SSet.QCat.{max u v}) ⟶
          ⟨diagramUnderSlice R.equivalenceForcingQCat.obj K a, inferInstance⟩) := by
  have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
  have : LeftFibration (diagramUnderProjection R.equivalenceForcingQCat.obj K a) :=
    diagramUnderProjection_leftFibration_of_innerAnodyne_corners
      R.equivalenceForcingQCat.obj K a hcorners
  exact diagramUnderProjection_pullback_mappingLocalization R K a

/-- Over-slice source projection `Q_{/x} ⟶ Q` defined as the simplicial opposite of the
under-slice target projection `(Qᵒᵖ)_{x/} ⟶ Qᵒᵖ` composed with `(Qᵒᵖ)ᵒᵖ ≅ Q`. -/
def overSliceEdgeSourceProjection (Q : SSet.{u}) (x : Q _⦋0⦌) :
    SSet.opFunctor.{u}.obj
        (edgeSourceFiber (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x)) ⟶ Q :=
  SSet.opFunctor.{u}.map
      (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x)) ≫
    opFunctorSelfEquivalence.{u}.unitIso.inv.app Q

/-- `overSliceEdgeSourceProjection Q x` is a right fibration whenever `Q` is a quasicategory. -/
instance overSliceEdgeSourceProjection_rightFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    RightFibration (overSliceEdgeSourceProjection Q x) := by
  have : SSet.Quasicategory (SSet.opFunctor.{u}.obj Q) :=
    (opQCat ⟨Q, inferInstance⟩).property
  have : RightFibration (SSet.opFunctor.{u}.map
      (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x))) :=
    rightFibration_op_of_leftFibration
      (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x))
  exact rightFibration_comp_iso _ (opFunctorSelfEquivalence.{u}.unitIso.symm.app Q)

/-- **Over-slice `overSliceEdgeSourceProjection` pullback localization**:
for any relative category `R` and vertex `x` in `R.equivalenceForcingQCat`, pulling back
`R.equivalenceForcingMap` along the over-slice projection `Q_{/x} ⟶ Q` yields a
mapping-quasicategory localization at the pulled-back marking. -/
theorem overSlice_pullback_mappingLocalization
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    (x : R.equivalenceForcingQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
    have : SSet.Quasicategory
        (SSet.opFunctor.{max u v}.obj
          (edgeSourceFiber (SSet.opFunctor.{max u v}.obj R.equivalenceForcingQCat.obj)
            (SSet.opObjEquiv.symm x))) :=
      quasicategory_of_rightFibration
        (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x)
    have : RightFibration (pullback.fst R.equivalenceForcingMap
        (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x)) :=
      rightFibration_of_isPullback
        (IsPullback.of_hasPullback R.equivalenceForcingMap
          (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x))
    have : SSet.Quasicategory (pullback R.equivalenceForcingMap
        (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x)) :=
      quasicategory_of_rightFibration
        (pullback.fst R.equivalenceForcingMap
          (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (pullback.fst R.equivalenceForcingMap
          (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x))
        (relativeNerveEdgeMarking R))
      (ObjectProperty.homMk
        (pullback.snd R.equivalenceForcingMap
          (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x)) :
        (⟨pullback R.equivalenceForcingMap
            (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x), inferInstance⟩ :
            SSet.QCat.{max u v}) ⟶
          ⟨SSet.opFunctor.{max u v}.obj
              (edgeSourceFiber (SSet.opFunctor.{max u v}.obj R.equivalenceForcingQCat.obj)
                (SSet.opObjEquiv.symm x)), inferInstance⟩) := by
  have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
  exact rightFibration_pullback_mappingLocalization R
    (overSliceEdgeSourceProjection R.equivalenceForcingQCat.obj x)

/-- **Two-step base-change localization theorem (left fibration version)**:
if `ell : A ⟶ L` satisfies `HasLeftFibrationPullbackLocalization W ell`, `p : E ⟶ L.obj` is a
left fibration, and `f : M ⟶ ⟨pullback ell.hom p, _⟩` is a
`(WM, pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W)`-localization equivalence, then the
composite `f ≫ pullback.snd ell.hom p : M ⟶ ⟨E, _⟩` is a `WM`-localization. -/
theorem pullback_mappingLocalization_of_twoStepBaseChange_left
    {A L M : SSet.QCat.{u}} {W : EdgeMarking A.obj} {WM : EdgeMarking M.obj}
    {ell : A ⟶ L} (hpb : HasLeftFibrationPullbackLocalization W ell)
    {E : SSet.{u}} (p : E ⟶ L.obj) [LeftFibration p]
    (hQPb : SSet.Quasicategory (pullback ell.hom p))
    (hQE : SSet.Quasicategory E)
    (f : M ⟶ ⟨pullback ell.hom p, hQPb⟩)
    (hfPres : ∀ e : M.obj _⦋1⦌, WM.marked e →
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W).marked (f.hom.app (op ⦋1⦌) e))
    (hfEquiv : IsWLocalizationEquivalence WM
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W) f.hom hfPres) :
    MappingQuasicategoryLocalizationProperty WM
      (f ≫ (ObjectProperty.homMk (pullback.snd ell.hom p) :
        (⟨pullback ell.hom p, hQPb⟩ : SSet.QCat.{u}) ⟶ ⟨E, hQE⟩)) := by
  have hlocPb := hpb p
  exact mappingLocalization_of_isWLocalizationEquivalence_comp hfPres hfEquiv hlocPb

/-- **Two-step base-change localization theorem (right fibration version)**:
if `ell : A ⟶ L` satisfies `HasRightFibrationPullbackLocalization W ell`, `p : E ⟶ L.obj` is a
right fibration, and `f : M ⟶ ⟨pullback ell.hom p, _⟩` is a
`(WM, pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W)`-localization equivalence, then the
composite `f ≫ pullback.snd ell.hom p : M ⟶ ⟨E, _⟩` is a `WM`-localization. -/
theorem pullback_mappingLocalization_of_twoStepBaseChange_right
    {A L M : SSet.QCat.{u}} {W : EdgeMarking A.obj} {WM : EdgeMarking M.obj}
    {ell : A ⟶ L} (hpb : HasRightFibrationPullbackLocalization W ell)
    {E : SSet.{u}} (p : E ⟶ L.obj) [RightFibration p]
    (hQPb : SSet.Quasicategory (pullback ell.hom p))
    (hQE : SSet.Quasicategory E)
    (f : M ⟶ ⟨pullback ell.hom p, hQPb⟩)
    (hfPres : ∀ e : M.obj _⦋1⦌, WM.marked e →
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W).marked (f.hom.app (op ⦋1⦌) e))
    (hfEquiv : IsWLocalizationEquivalence WM
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W) f.hom hfPres) :
    MappingQuasicategoryLocalizationProperty WM
      (f ≫ (ObjectProperty.homMk (pullback.snd ell.hom p) :
        (⟨pullback ell.hom p, hQPb⟩ : SSet.QCat.{u}) ⟶ ⟨E, hQE⟩)) := by
  have hlocPb := hpb p
  exact mappingLocalization_of_isWLocalizationEquivalence_comp hfPres hfEquiv hlocPb

/-- **Two-step base-change localization up to `2`-isomorphism (left fibration version)**:
transfers `pullback_mappingLocalization_of_twoStepBaseChange_left` across any `2`-isomorphism
`e : f ≫ pullback.snd ell.hom p ≅ g`. -/
theorem pullback_mappingLocalization_of_twoStepBaseChange_left_of_twoIso
    {A L M : SSet.QCat.{u}} {W : EdgeMarking A.obj} {WM : EdgeMarking M.obj}
    {ell : A ⟶ L} (hpb : HasLeftFibrationPullbackLocalization W ell)
    {E : SSet.{u}} (p : E ⟶ L.obj) [LeftFibration p]
    (hQPb : SSet.Quasicategory (pullback ell.hom p))
    (hQE : SSet.Quasicategory E)
    (f : M ⟶ ⟨pullback ell.hom p, hQPb⟩)
    (g : M ⟶ ⟨E, hQE⟩)
    (e : f ≫ (ObjectProperty.homMk (pullback.snd ell.hom p) :
        (⟨pullback ell.hom p, hQPb⟩ : SSet.QCat.{u}) ⟶ ⟨E, hQE⟩) ≅ g)
    (hfPres : ∀ x : M.obj _⦋1⦌, WM.marked x →
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W).marked (f.hom.app (op ⦋1⦌) x))
    (hfEquiv : IsWLocalizationEquivalence WM
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W) f.hom hfPres) :
    MappingQuasicategoryLocalizationProperty WM g :=
  mappingLocalization_of_twoIso e
    (pullback_mappingLocalization_of_twoStepBaseChange_left hpb p hQPb hQE f hfPres hfEquiv)

/-- **Two-step base-change localization up to `2`-isomorphism (right fibration version)**:
transfers `pullback_mappingLocalization_of_twoStepBaseChange_right` across any `2`-isomorphism
`e : f ≫ pullback.snd ell.hom p ≅ g`. -/
theorem pullback_mappingLocalization_of_twoStepBaseChange_right_of_twoIso
    {A L M : SSet.QCat.{u}} {W : EdgeMarking A.obj} {WM : EdgeMarking M.obj}
    {ell : A ⟶ L} (hpb : HasRightFibrationPullbackLocalization W ell)
    {E : SSet.{u}} (p : E ⟶ L.obj) [RightFibration p]
    (hQPb : SSet.Quasicategory (pullback ell.hom p))
    (hQE : SSet.Quasicategory E)
    (f : M ⟶ ⟨pullback ell.hom p, hQPb⟩)
    (g : M ⟶ ⟨E, hQE⟩)
    (e : f ≫ (ObjectProperty.homMk (pullback.snd ell.hom p) :
        (⟨pullback ell.hom p, hQPb⟩ : SSet.QCat.{u}) ⟶ ⟨E, hQE⟩) ≅ g)
    (hfPres : ∀ x : M.obj _⦋1⦌, WM.marked x →
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W).marked (f.hom.app (op ⦋1⦌) x))
    (hfEquiv : IsWLocalizationEquivalence WM
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom p) W) f.hom hfPres) :
    MappingQuasicategoryLocalizationProperty WM g :=
  mappingLocalization_of_twoIso e
    (pullback_mappingLocalization_of_twoStepBaseChange_right hpb p hQPb hQE f hfPres hfEquiv)

end OverUnderSliceAndPushoutBaseChange

/-! ## Section 4: Arrow Localization `Fun(Δ[1], A) ⟶ Fun(Δ[1], L)` & Calculus of Fractions -/

section ArrowLocalizationAndCalculusOfFractions

open MetrizableBoundedComplexes (functorQCatPostcomp)

/-- Pointwise edge marking on the arrow simplicial set `Fun(Δ[1], A)`: an edge of `Fun(Δ[1], A)`
(a natural transformation between two arrows) is marked iff both its source and target components
(in fact every `k : Δ[1] _⦋0⦌`) are marked in `W`. -/
abbrev pointwiseArrowEdgeMarking {A : SSet.{u}} (W : EdgeMarking A) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A) :=
  pointwiseEdgeMarking (Δ[1] : SSet.{u}) W

/-- If `ell : A ⟶ L` inverts `W`, then postcomposition
`functorQCatPostcomp Δ[1] ell : Fun(Δ[1], A) ⟶ Fun(Δ[1], L)` inverts `pointwiseArrowEdgeMarking W`. -/
theorem invertsMarkedEdges_functorQCatPostcomp_arrow
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hInv : InvertsMarkedEdges W ell.hom) :
    InvertsMarkedEdges (pointwiseArrowEdgeMarking W)
      (functorQCatPostcomp (Δ[1] : SSet.{u}) ell).hom :=
  functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{u}) hInv

/-- **Calculus-of-fractions / roof localization data for arrows `Fun(Δ[1], A) ⟶ Fun(Δ[1], L)`**:
packages an intermediate roof quasicategory `(R, WR)` through which `functorQCatPostcomp Δ[1] ell`
factors up to `2`-isomorphism `toRoof ≫ fromRoof ≅ functorQCatPostcomp Δ[1] ell`, where
`toRoof` is a `(pointwiseArrowEdgeMarking W, WR)`-localization equivalence and `fromRoof` is a
`WR`-localization. -/
structure ArrowRoofLocalizationData
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) where
  /-- Intermediate roof quasicategory (e.g. a hammock / span / cospan model of arrows). -/
  R : SSet.QCat.{u}
  /-- Edge marking on `R`. -/
  WR : EdgeMarking R.obj
  /-- Comparison functor from `Fun(Δ[1], A)` into the roof quasicategory `R`. -/
  toRoof : functorQCat (Δ[1] : SSet.{u}) A
    (@quasicategory_ihom (Δ[1] : SSet.{u}) A.obj A.property) ⟶ R
  /-- Localization functor from the roof quasicategory `R` to `Fun(Δ[1], L)`. -/
  fromRoof : R ⟶ functorQCat (Δ[1] : SSet.{u}) L
    (@quasicategory_ihom (Δ[1] : SSet.{u}) L.obj L.property)
  /-- `2`-isomorphism witnessing the factorization `toRoof ≫ fromRoof ≅ Fun(Δ[1], ell)`. -/
  factorIso : toRoof ≫ fromRoof ≅ functorQCatPostcomp (Δ[1] : SSet.{u}) ell
  /-- `toRoof` preserves marked edges. -/
  toRoof_preserves : ∀ x : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
    (pointwiseArrowEdgeMarking W).marked x → WR.marked (toRoof.hom.app (op ⦋1⦌) x)
  /-- `toRoof` is a `(pointwiseArrowEdgeMarking W, WR)`-localization equivalence. -/
  toRoof_equiv : IsWLocalizationEquivalence (pointwiseArrowEdgeMarking W) WR
    toRoof.hom toRoof_preserves
  /-- `fromRoof` is a `WR`-localization. -/
  fromRoof_loc : MappingQuasicategoryLocalizationProperty WR fromRoof

/-- Construct `ArrowRoofLocalizationData` from a marked homotopy equivalence
`toRoof : Fun(Δ[1], A) ⇄ R : retract` (using
`isBicategoricalEquivalence_relativeInternalHomPrecomp_of_markedHomotopyEquiv`) together with a
`WR`-localization `fromRoof : R ⟶ Fun(Δ[1], L)` and a `2`-isomorphism
`toRoof ≫ fromRoof ≅ functorQCatPostcomp Δ[1] ell`. -/
def ArrowRoofLocalizationData.ofMarkedHomotopyEquiv
    {A L R : SSet.QCat.{u}} {W : EdgeMarking A.obj} {WR : EdgeMarking R.obj} {ell : A ⟶ L}
    (toRoof : functorQCat (Δ[1] : SSet.{u}) A
      (@quasicategory_ihom (Δ[1] : SSet.{u}) A.obj A.property) ⟶ R)
    (retract : R ⟶ functorQCat (Δ[1] : SSet.{u}) A
      (@quasicategory_ihom (Δ[1] : SSet.{u}) A.obj A.property))
    (fromRoof : R ⟶ functorQCat (Δ[1] : SSet.{u}) L
      (@quasicategory_ihom (Δ[1] : SSet.{u}) L.obj L.property))
    (factorIso : toRoof ≫ fromRoof ≅ functorQCatPostcomp (Δ[1] : SSet.{u}) ell)
    (hf : ∀ x : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
      (pointwiseArrowEdgeMarking W).marked x → WR.marked (toRoof.hom.app (op ⦋1⦌) x))
    (hr : ∀ y : R.obj _⦋1⦌,
      WR.marked y → (pointwiseArrowEdgeMarking W).marked (retract.hom.app (op ⦋1⦌) y))
    (HA : (Δ[1] : SSet.{u}) ⊗ ((ihom (Δ[1] : SSet.{u})).obj A.obj) ⟶
      (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (hA0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
        (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj)) ≫ HA = 𝟙 _)
    (hA1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj)) ≫ HA = toRoof.hom ≫ retract.hom)
    (hAmark : ∀ x : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌,
      (pointwiseArrowEdgeMarking W).marked (HA.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ ((ihom (Δ[1] : SSet.{u})).obj A.obj)).obj (op ⦋1⦌))))
    (HR : (Δ[1] : SSet.{u}) ⊗ R.obj ⟶ R.obj)
    (hR0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 R.obj) ≫ HR = 𝟙 _)
    (hR1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 R.obj) ≫ HR =
      retract.hom ≫ toRoof.hom)
    (hRmark : ∀ y : R.obj _⦋0⦌,
      WR.marked (HR.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          R.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
          ((Δ[1] : SSet.{u}) ⊗ R.obj).obj (op ⦋1⦌))))
    (fromRoof_loc : MappingQuasicategoryLocalizationProperty WR fromRoof) :
    ArrowRoofLocalizationData W ell where
  R := R
  WR := WR
  toRoof := toRoof
  fromRoof := fromRoof
  factorIso := factorIso
  toRoof_preserves := hf
  toRoof_equiv := fun Q ↦
    isBicategoricalEquivalence_relativeInternalHomPrecomp_of_markedHomotopyEquiv
      toRoof.hom retract.hom hf hr HA hA0 hA1 hAmark HR hR0 hR1 hRmark Q
  fromRoof_loc := fromRoof_loc

/-- **Arrow localization theorem from roof data**:
`functorQCatPostcomp Δ[1] ell : Fun(Δ[1], A) ⟶ Fun(Δ[1], L)` is a
`pointwiseArrowEdgeMarking W`-localization. -/
theorem ArrowRoofLocalizationData.mappingLocalization_arrow
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (data : ArrowRoofLocalizationData W ell) :
    MappingQuasicategoryLocalizationProperty (pointwiseArrowEdgeMarking W)
      (functorQCatPostcomp (Δ[1] : SSet.{u}) ell) :=
  mappingLocalization_functorQCatPostcomp_arrow_of_factorization
    data.toRoof data.fromRoof data.factorIso data.toRoof_preserves
    data.toRoof_equiv data.fromRoof_loc

/-- **`IsWhiskerLeftFullyFaithful` for arrows from roof data**:
`functorQCatPostcomp Δ[1] ell : Fun(Δ[1], A) ⟶ Fun(Δ[1], L)` is whisker-left fully faithful. -/
theorem ArrowRoofLocalizationData.isWhiskerLeftFullyFaithful_arrow
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (data : ArrowRoofLocalizationData W ell) :
    IsWhiskerLeftFullyFaithful (functorQCatPostcomp (Δ[1] : SSet.{u}) ell) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_arrow_of_factorization
    data.toRoof data.fromRoof data.factorIso data.toRoof_preserves
    data.toRoof_equiv data.fromRoof_loc

end ArrowLocalizationAndCalculusOfFractions

end LeanLCAExactChallenge.Infinity
