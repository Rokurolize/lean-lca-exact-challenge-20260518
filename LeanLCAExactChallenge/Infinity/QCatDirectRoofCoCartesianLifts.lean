/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatMarkedCartesianLifts
import LeanLCAExactChallenge.Infinity.QCatLeftRoofRightPullbackEquiv
import LeanLCAExactChallenge.Infinity.QCatAcyclicIsofibrationFactorization
import LeanLCAExactChallenge.Infinity.JoyalDiagramSlices
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCornerExtensions
import LeanLCAExactChallenge.Infinity.MetrizableDGFiberwiseClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLeftRoof
import LeanLCAExactChallenge.Infinity.QCatCoCartesianFlatness
import LeanLCAExactChallenge.Infinity.QCatRoofSourceMarkedHornExtensions

/-! # CoCartesian and Cartesian Lifts for Direct Roof Fibrations

This file proves the coCartesian and Cartesian edge-lifting theorems for the roof evaluation
projections `underSliceLeftRoofRightEval A W x` and `overSliceRightRoofLeftEval A W x`
required to discharge `hInner.1` in `QCatCoCartesianFlatness`:

1. **Section 1 (`RoofLiftsFromArrowLifts`)**:
   - `underSliceLeftRoofRightEval_isCoCartesian_of_arrowDom_isCoCartesian`: a `1`-simplex of
     `underSliceLeftRoof A W x` is `underSliceLeftRoofRightEval`-coCartesian whenever its right
     leg is `internalHomEdgeEval₀`-coCartesian in `(ihom Δ[1]).obj A.obj`.
   - `underSliceLeftRoofRightEval_exists_coCartesian_lift_of_leftOre`: every edge in `A`
     admits an `underSliceLeftRoofRightEval A W x`-coCartesian lift whenever `W` admits
     `internalHomEdgeEval₀`-coCartesian left-Ore completions.
   - Dual `overSliceRightRoofLeftEval_isCartesian_of_arrowCod_isCartesian` and
     `overSliceRightRoofLeftEval_exists_cartesian_lift_of_rightOre`.

2. **Section 2 (`ArrowCoCartesianFromColimitSquare`)**:
   - Lurie HTT Lemma 6.1.1.1: a square `sq : ((ihom Δ[1]).obj A.obj) _⦋1⦌` whose diagram
     restriction `diagramUnderRestriction pushoutCornerInclusion sqMap` is a trivial fibration
     (has the right lifting property against all `∂Δ[n] ↪ Δ[n]`) is
     `internalHomEdgeEval₀`-coCartesian (`arrowDom_isCoCartesian_of_colimitSquare`).
   - Corollary via `QCatAcyclicIsofibrationFactorization` for acyclic isofibrations.
   - Exact dual `arrowCod_isCartesian_of_limitSquare` for limit squares via `SSet.opFunctor`.

3. **Section 3 (`ColimitSquareRoofLiftsAndDirectDG`)**:
   - End-to-end roof coCartesian/Cartesian lifting theorems from colimit/limit squares,
     together with specializations for `directDGHomotopyCoherentNerveQCat` and
     `directDGCoherentNerveToLocalizedQCatMap` (levels `0` and `1`).
-/

universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Opposite
open SSet
open Simplicial
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts

namespace LeanLCAExactChallenge.Infinity.DirectRoofCoCartesianLifts

/-! ## Section 1: Reduction from `arrowDom`-coCartesian / `arrowCod`-Cartesian to Roof Lifts -/

section RoofLiftsFromArrowLifts

local instance drPullbackCornerIndexCategory : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance drPushoutCornerIndexCategory : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- The right-leg projection `underSliceLeftRoof A W x ⟶ (ihom Δ[1]).obj A.obj` sending
`(x → y ←w b)` to `(b —w→ y)`. -/
noncomputable def underSliceLeftRoofRightLeg (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A W x ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
  pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
    (rightRoofQCatIncl A W).hom ≫
    internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj

/-- The left-leg projection `underSliceLeftRoof A W x ⟶ edgeSourceFiber A.obj x` sending
`(x → y ←w b)` to `(x → y)`. -/
noncomputable def underSliceLeftRoofLeftLeg (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoof A W x ⟶ edgeSourceFiber A.obj x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj))
    (pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
      (rightRoofToArrow A W).hom)
    (by
      exact pullback.condition.trans (Category.assoc _ _ _).symm)

lemma underSliceLeftRoofRightLeg_comp_eval₀ (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoofRightLeg A W x ≫ internalHomEdgeEval₀ A.obj =
      underSliceLeftRoofRightEval A W x := by
  rfl

private lemma internalHomPrecomp_comp_eval_dr {K K' A : SSet.{u}} (j : K' ⟶ K) (v : K' _⦋0⦌) :
    internalHomPrecomp j A ≫ internalHomEvaluationAtVertex K' A v =
      internalHomEvaluationAtVertex K A (j.app (op ⦋0⦌) v) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  dsimp only [internalHomPrecomp, internalHomEvaluationAtVertex]
  change (MonoidalClosed.uncurry ((MonoidalClosed.pre j).app A)).app U
      (K'.map (SimplexCategory.const U.unop ⦋0⦌ 0).op v, f) =
    (MonoidalClosed.uncurry (𝟙 ((ihom K).obj A))).app U
      (K.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (j.app (op ⦋0⦌) v), f)
  rw [← NatTrans.naturality_apply j (SimplexCategory.const U.unop ⦋0⦌ 0).op v]
  rfl

lemma underSliceLeftRoofLeftLeg_comp_target (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    underSliceLeftRoofLeftLeg A W x ≫ edgeSourceFiberTarget A.obj x =
      underSliceLeftRoofRightLeg A W x ≫ internalHomEdgeEval₁ A.obj := by
  have hLR : internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj =
      internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj := by
    rw [internalHomEdgeEval₁, internalHomPrecomp_comp_eval_dr, internalHomPrecomp_comp_eval_dr]
    have hv : pullbackCornerLeftInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1.{u} =
        pullbackCornerRightInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1.{u} :=
      CategoryTheory.ComposableArrows.ext₀ rfl
    rw [hv]
  have h2_eq : underSliceLeftRoofLeftLeg A W x ≫ edgeSourceFiberToHom A.obj x =
      pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
        (rightRoofQCatIncl A W).hom ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj :=
    pullback.lift_snd (f := endpointVertex A.obj x) (g := internalHomEdgeEval₀ A.obj) _ _ _
  calc
    underSliceLeftRoofLeftLeg A W x ≫ edgeSourceFiberTarget A.obj x
        = (underSliceLeftRoofLeftLeg A W x ≫ edgeSourceFiberToHom A.obj x) ≫
            internalHomEdgeEval₁ A.obj := (Category.assoc _ _ _).symm
    _ = (pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            (rightRoofQCatIncl A W).hom ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj) ≫
            internalHomEdgeEval₁ A.obj :=
          congrArg (· ≫ internalHomEdgeEval₁ A.obj) h2_eq
    _ = (pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            (rightRoofQCatIncl A W).hom) ≫
          (internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj) := by
          rfl
    _ = (pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            (rightRoofQCatIncl A W).hom) ≫
          (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₁ A.obj) :=
          congrArg ((pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom) ≫ ·) hLR
    _ = underSliceLeftRoofRightLeg A W x ≫ internalHomEdgeEval₁ A.obj := by
          rfl

private lemma internalHomPrecomp_delta_zero_eq_eval₁ (A : SSet.{u}) :
    ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A) ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      internalHomEdgeEval₁ A := by
  change internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A ≫
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = internalHomEdgeEval₁ A
  rw [internalHomPrecomp_comp_eval_dr, internalHomEdgeEval₁]
  congr 1
  apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private lemma internalHomPrecomp_delta_one_eq_eval₀ (A : SSet.{u}) :
    ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A) ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      internalHomEdgeEval₀ A := by
  change internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A ≫
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = internalHomEdgeEval₀ A
  rw [internalHomPrecomp_comp_eval_dr, internalHomEdgeEval₀]
  congr 1
  apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private lemma internalHomEvaluationAtVertex_deltaZero_isIso (A : SSet.{u}) :
    IsIso (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
  let inv : A ⟶ (ihom (Δ[0] : SSet.{u})).obj A :=
    MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) A)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨s, f⟩
    have hs : s = (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
      apply SSet.stdSimplex.ext; intro j; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hs]; rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
    change (MonoidalClosed.uncurry inv).app U
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), a) = a
    rw [MonoidalClosed.uncurry_curry]; rfl

private lemma internalHomEdgeEval₀_arrowVertexOfEdge_dr {Q : SSet.{u}} (e : Q _⦋1⦌) :
    (internalHomEdgeEval₀ Q).app (op ⦋0⦌) (arrowVertexOfEdge e) = Q.δ (1 : Fin 2) e := by
  unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex arrowVertexOfEdge
  have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q)).symm
      (SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e))) =
      MonoidalClosed.curry' (SSet.yonedaEquiv.symm e) :=
    Equiv.symm_apply_apply _ _
  have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm e)
    (SimplexCategory.δ (1 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      stdSimplex1Vertex0.{u} := by
    apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
  change (SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op stdSimplex1Vertex0.{u}) = _
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext t; fin_cases t; rfl
  rw [hid, op_id, (Δ[1] : SSet.{u}).map_id, types_id_apply, ← hstd, hnat]
  change Q.δ (1 : Fin 2) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e)) = _
  rw [Equiv.apply_symm_apply]

/-- **Reduction of `underSliceLeftRoofRightEval`-coCartesian edges to `arrowDom`-coCartesian edges**:
a `1`-simplex `u` of `underSliceLeftRoof A W x` is `underSliceLeftRoofRightEval A W x`-coCartesian
whenever its right leg `underSliceLeftRoofRightLeg A W x u` is `internalHomEdgeEval₀ A.obj`-coCartesian. -/
theorem underSliceLeftRoofRightEval_isCoCartesian_of_arrowDom_isCoCartesian
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (u : (underSliceLeftRoof A W x) _⦋1⦌)
    (hu : IsCoCartesianEdge (internalHomEdgeEval₀ A.obj)
      ((underSliceLeftRoofRightLeg A W x).app (op ⦋1⦌) u)) :
    IsCoCartesianEdge (underSliceLeftRoofRightEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f g hcomm hedge
  -- Step 1: Lift the right leg `f ≫ underSliceLeftRoofRightLeg` along `internalHomEdgeEval₀ A.obj`.
  let fR : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    f ≫ underSliceLeftRoofRightLeg A W x
  have hcommR : fR ≫ internalHomEdgeEval₀ A.obj =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g := by
    dsimp only [fR]
    rw [Category.assoc, underSliceLeftRoofRightLeg_comp_eval₀, hcomm]
  have hedgeR : specialLeftHornEdge fR = (underSliceLeftRoofRightLeg A W x).app (op ⦋1⦌) u := by
    dsimp only [fR, specialLeftHornEdge]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((underSliceLeftRoofRightLeg A W x).app (op ⦋1⦌)) hedge
  obtain ⟨lR, hlR_horn, hlR_eval⟩ :=
    (isCoCartesianEdge_iff_leftHorn (internalHomEdgeEval₀ A.obj) _).1 hu n fR g hcommR hedgeR
  -- Step 2: Lift the left leg `f ≫ underSliceLeftRoofLeftLeg` along the left fibration `edgeSourceFiberTarget`.
  let fL : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ edgeSourceFiber A.obj x :=
    f ≫ underSliceLeftRoofLeftLeg A W x
  have hcommL : fL ≫ edgeSourceFiberTarget A.obj x =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ (lR ≫ internalHomEdgeEval₁ A.obj) := by
    dsimp only [fL]
    rw [Category.assoc, underSliceLeftRoofLeftLeg_comp_target, ← Category.assoc,
      ← Category.assoc, hlR_horn]
  have hLF : LeftFibration (edgeSourceFiberTarget A.obj x) := inferInstance
  have hLift : HasLiftingProperty (SSet.horn (n + 2) (0 : Fin (n + 3))).ι
      (edgeSourceFiberTarget A.obj x) :=
    LeftFibration.hasLiftingProperty (edgeSourceFiberTarget A.obj x) (by simp [Fin.lt_def])
  have hsqL : CommSq fL (SSet.horn (n + 2) (0 : Fin (n + 3))).ι
      (edgeSourceFiberTarget A.obj x) (lR ≫ internalHomEdgeEval₁ A.obj) := ⟨hcommL⟩
  let lL : (Δ[n + 2] : SSet.{u}) ⟶ edgeSourceFiber A.obj x := hsqL.lift
  have hlL_horn : (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lL = fL := hsqL.fac_left
  have hlL_tgt : lL ≫ edgeSourceFiberTarget A.obj x = lR ≫ internalHomEdgeEval₁ A.obj :=
    hsqL.fac_right
  -- Step 3: Glue `lL ≫ edgeSourceFiberToHom` and `lR` into `(ihom PullbackCornerShape).obj A.obj`.
  have hpb : IsPullback
      ((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) :=
    ((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
      pullbackCornerShape_isPushout.{u}.op).flip
  have hcompat : (lL ≫ edgeSourceFiberToHom A.obj x) ≫
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      lR ≫ ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    have := internalHomEvaluationAtVertex_deltaZero_isIso A.obj
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, internalHomPrecomp_delta_zero_eq_eval₁]
    exact hlL_tgt
  let lCorner : (Δ[n + 2] : SSet.{u}) ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    hpb.lift (lL ≫ edgeSourceFiberToHom A.obj x) lR hcompat
  have hlCorner_horn : (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lCorner =
      f ≫ pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
        (rightRoofQCatIncl A W).hom := by
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, ← Category.assoc, hlL_horn]
      dsimp only [fL, underSliceLeftRoofLeftLeg, edgeSourceFiberToHom]
      rw [Category.assoc, pullback.lift_snd]; rfl
    · rw [Category.assoc, hpb.lift_snd, hlR_horn]; rfl
  -- Step 4: Every vertex of `Δ[n + 2]` lies in `Λ[n + 2, 0]`, so `lCorner` lands in `rightRoofQCat A W`.
  have hlCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[n + 2] : SSet.{u}).obj U),
      lCorner.app U s ∈ (fullSubcomplexOnVertices ((ihom PullbackCornerShape.{u}).obj A.obj)
        (isRightRoofVertex A W)).obj U := by
    intro U s i
    let v : Fin (n + 3) := SSet.stdSimplex.objEquiv s i
    let j : Fin (n + 3) := if v.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hj0 : j ≠ 0 := by
      dsimp only [j]; split_ifs <;> intro h <;> have h' := congrArg Fin.val h <;> simp at h'
    have hv_mem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v) ∈
        (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj]
      intro hsub
      have hj_in : j ∈ Set.range (SSet.stdSimplex.asOrderHom
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ v))) ∪ {0} := by
        rw [hsub]; trivial
      rcases hj_in with ⟨t, ht⟩ | h0
      · have htv : v.val = j.val := congrArg Fin.val ht
        dsimp only [j] at htv
        split_ifs at htv with hv1
        · dsimp at htv; omega
        · exact hv1 htv
      · exact hj0 h0
    let vH : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) _⦋0⦌ := ⟨_, hv_mem⟩
    have hv_eq : ((ihom PullbackCornerShape.{u}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (lCorner.app U s) =
        ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ lCorner).app (op ⦋0⦌) vH := by
      rw [← NatTrans.naturality_apply lCorner (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      congr 1
    rw [hv_eq, hlCorner_horn]
    exact ((f ≫ pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)).app (op ⦋0⦌) vH).2 0
  let lRR : (Δ[n + 2] : SSet.{u}) ⟶ (rightRoofQCat A W).obj :=
    SSet.Subcomplex.lift lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  have hlRR_incl : lRR ≫ (rightRoofQCatIncl A W).hom = lCorner := by
    exact SSet.Subcomplex.lift_ι lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  -- Step 5: Lift into `underSliceLeftRoof A W x`.
  have hcond_pb : (lL ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj)) ≫
      endpointVertex A.obj x = lRR ≫ ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hL : (lRR ≫ (rightRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj =
        lL ≫ edgeSourceFiberToHom A.obj x := by
      exact (congrArg (· ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj) hlRR_incl).trans
        (hpb.lift_fst _ _ _)
    exact (congrArg (· ≫ internalHomEdgeEval₀ A.obj) hL).symm
  let l : (Δ[n + 2] : SSet.{u}) ⟶ underSliceLeftRoof A W x :=
    pullback.lift
      (lL ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj))
      lRR
      hcond_pb
  refine ⟨l, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hlL_horn]
      dsimp only [fL, underSliceLeftRoofLeftLeg]
      rw [Category.assoc, pullback.lift_fst]
    · have : Mono (rightRoofQCatIncl A W).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (rightRoofQCatIncl A W).hom).1
      have hsnd : l ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = lRR :=
        pullback.lift_snd _ _ _
      have h1 : (l ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) ≫
          (rightRoofQCatIncl A W).hom = lCorner :=
        (congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans hlRR_incl
      exact ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ ·)
            ((Category.assoc _ _ _).symm.trans h1)))).trans hlCorner_horn
  · change l ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W).hom ≫
        internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
        internalHomEdgeEval₀ A.obj = g
    have hR : ((l ≫ pullback.snd _ _) ≫ (rightRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj = lR := by
      have hsnd : l ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = lRR :=
        pullback.lift_snd _ _ _
      exact (congrArg (· ≫ (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj)
        ((congrArg (· ≫ (rightRoofQCatIncl A W).hom) hsnd).trans hlRR_incl)).trans
        (hpb.lift_snd _ _ _)
    exact (congrArg (· ≫ internalHomEdgeEval₀ A.obj) hR).trans hlR_eval

/-- **Existence of `underSliceLeftRoofRightEval`-coCartesian lifts from `arrowDom`-coCartesian
left-Ore squares**: if every span `(w : b → y, e : b → b')` with `W.marked w` admits an
`internalHomEdgeEval₀`-coCartesian square `sq` whose source arrow is `w`, whose domain edge is `e`,
and whose target arrow lies in `W`, then every edge `e` in `A` starting at `rightEval v` admits an
`underSliceLeftRoofRightEval A W x`-coCartesian lift starting at `v`. -/
theorem underSliceLeftRoofRightEval_exists_coCartesian_lift_of_leftOre
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (hOre : ∀ (w e : A.obj _⦋1⦌),
      W.marked w → A.obj.δ (1 : Fin 2) w = A.obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) sq = e ∧
        W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq)))) ∧
        IsCoCartesianEdge (internalHomEdgeEval₀ A.obj) sq)
    (e : A.obj _⦋1⦌) (v : (underSliceLeftRoof A W x) _⦋0⦌)
    (hv : (underSliceLeftRoofRightEval A W x).app (op ⦋0⦌) v = A.obj.δ (1 : Fin 2) e) :
    ∃ u : (underSliceLeftRoof A W x) _⦋1⦌,
      (underSliceLeftRoofRightEval A W x).app (op ⦋1⦌) u = e ∧
      (underSliceLeftRoof A W x).δ (1 : Fin 2) u = v ∧
      IsCoCartesianEdge (underSliceLeftRoofRightEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  let vR : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ :=
    (underSliceLeftRoofRightLeg A W x).app (op ⦋0⦌) v
  let vL : (edgeSourceFiber A.obj x) _⦋0⦌ :=
    (underSliceLeftRoofLeftLeg A W x).app (op ⦋0⦌) v
  let w : A.obj _⦋1⦌ := SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm vR))
  have hvR : arrowVertexOfEdge w = vR := by
    simp [arrowVertexOfEdge, w]
  have hw_marked : W.marked w := by
    let vRR := (pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)).app (op ⦋0⦌) v
    have hmem : isRightRoofVertex A W vRR.1 := vRR.2 0
    unfold isRightRoofVertex at hmem
    have hEq : (internalHomVertexMap PullbackCornerShape.{u} A.obj vRR.1).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = w := by
      have h1 : pullbackCornerRightInclusion.{u} ≫
          internalHomVertexMap PullbackCornerShape.{u} A.obj vRR.1 =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj vR := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      change (pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} A.obj vRR.1).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w
      rw [h2, ← hvR]
      unfold internalHomVertexMap arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
      exact Equiv.apply_symm_apply SSet.yonedaEquiv w
    rwa [hEq] at hmem
  have hw_src : A.obj.δ (1 : Fin 2) w = A.obj.δ (1 : Fin 2) e := by
    rw [← hv]
    change A.obj.δ (1 : Fin 2) w = (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) vR
    rw [← hvR]
    exact (internalHomEdgeEval₀_arrowVertexOfEdge_dr w).symm
  -- Obtain the `arrowDom`-coCartesian left-Ore square `sq`.
  obtain ⟨sq, hsq_src, hsq_eval₀, hsq_tgt_marked, hsq_coCart⟩ := hOre w e hw_marked hw_src
  -- Lift the target edge `g := eval₁ sq` along the left fibration `edgeSourceFiberTarget A.obj x`.
  let g : A.obj _⦋1⦌ := (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) sq
  have hg_src : A.obj.δ (1 : Fin 2) g = (edgeSourceFiberTarget A.obj x).app (op ⦋0⦌) vL := by
    have hnat := NatTrans.naturality_apply (internalHomEdgeEval₁ A.obj)
      (SimplexCategory.δ (1 : Fin 2)).op sq
    have hg1 : A.obj.δ (1 : Fin 2) g =
        (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq) :=
      hnat.symm
    rw [hg1]
    change (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq) = _
    rw [hsq_src, hvR]
    have h := congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) v) (underSliceLeftRoofLeftLeg_comp_target A W x)
    exact h.symm
  let gEdge : SSet.Edge ((edgeSourceFiberTarget A.obj x).app (op ⦋0⦌) vL) (A.obj.δ (0 : Fin 2) g) :=
    { edge := g, src_eq := hg_src, tgt_eq := rfl }
  obtain ⟨fEdge, hfEdge_src, hfEdge_tgt⟩ :=
    LeftFibration.exists_edge_lift_source (edgeSourceFiberTarget A.obj x) vL gEdge
  -- Glue `fEdge` and `sq` into a `1`-simplex `u` of `underSliceLeftRoof A W x`.
  have hpb : IsPullback
      ((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) :=
    ((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
      pullbackCornerShape_isPushout.{u}.op).flip
  have hcompat : (SSet.yonedaEquiv.symm fEdge ≫ edgeSourceFiberToHom A.obj x) ≫
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      SSet.yonedaEquiv.symm sq ≫
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    have := internalHomEvaluationAtVertex_deltaZero_isIso A.obj
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, internalHomPrecomp_delta_zero_eq_eval₁,
      Category.assoc, internalHomPrecomp_delta_zero_eq_eval₁]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hfEdge_tgt
  let uCornerMap : (Δ[1] : SSet.{u}) ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    hpb.lift (SSet.yonedaEquiv.symm fEdge ≫ edgeSourceFiberToHom A.obj x)
      (SSet.yonedaEquiv.symm sq) hcompat
  have huCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj U),
      uCornerMap.app U s ∈ (fullSubcomplexOnVertices ((ihom PullbackCornerShape.{u}).obj A.obj)
        (isRightRoofVertex A W)).obj U := by
    intro U s i
    let k : Fin 2 := SSet.stdSimplex.objEquiv s i
    have hk_eq : ((ihom PullbackCornerShape.{u}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (uCornerMap.app U s) =
        uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)) := by
      rw [← NatTrans.naturality_apply uCornerMap (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      congr 1
    rw [hk_eq]
    have hright : ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj).app (op ⦋0⦌)
        (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))) =
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op sq := by
      have hsnd := ConcreteCategory.congr_hom
        (NatTrans.congr_app (hpb.lift_snd _ _ hcompat) (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm sq)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact hsnd.trans (hnat.trans (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv sq)))
    unfold isRightRoofVertex
    have hEq : (internalHomVertexMap PullbackCornerShape.{u} A.obj
          (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)))).app
        (op ⦋1⦌) (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op sq))) := by
      rw [← hright]
      have h1 : pullbackCornerRightInclusion.{u} ≫
          internalHomVertexMap PullbackCornerShape.{u} A.obj
            (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))) =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
            (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj).app (op ⦋0⦌)
              (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)))) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact h2
    rw [hEq]
    have hk : ∀ j : Fin 2, W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op sq)))) := by
      intro j
      fin_cases j
      · have hδ1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨0, by decide⟩ = SimplexCategory.δ (1 : Fin 2) := by
          ext t; fin_cases t; rfl
        dsimp only; rw [hδ1]
        change W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq))))
        rw [hsq_src, hvR]
        exact hw_marked
      · have hδ0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨1, by decide⟩ = SimplexCategory.δ (0 : Fin 2) := by
          ext t; fin_cases t; rfl
        dsimp only; rw [hδ0]
        exact hsq_tgt_marked
    exact hk k
  let uRRMap : (Δ[1] : SSet.{u}) ⟶ (rightRoofQCat A W).obj :=
    SSet.Subcomplex.lift uCornerMap (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have huRR_incl : uRRMap ≫ (rightRoofQCatIncl A W).hom = uCornerMap :=
    SSet.Subcomplex.lift_ι uCornerMap (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have hu_cond : (SSet.yonedaEquiv.symm fEdge ≫
      pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj)) ≫
      endpointVertex A.obj x = uRRMap ≫ ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hL : (uRRMap ≫ (rightRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj =
        SSet.yonedaEquiv.symm fEdge ≫ edgeSourceFiberToHom A.obj x := by
      exact (congrArg (· ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj)
        huRR_incl).trans (hpb.lift_fst _ _ hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₀ A.obj) hL).symm
  let uMap : (Δ[1] : SSet.{u}) ⟶ underSliceLeftRoof A W x :=
    pullback.lift
      (SSet.yonedaEquiv.symm fEdge ≫
        pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj))
      uRRMap
      hu_cond
  let u : (underSliceLeftRoof A W x) _⦋1⦌ := SSet.yonedaEquiv uMap
  have hu_rightLeg : (underSliceLeftRoofRightLeg A W x).app (op ⦋1⦌) u = sq := by
    have h1 : uMap ≫ underSliceLeftRoofRightLeg A W x = SSet.yonedaEquiv.symm sq := by
      change ((uMap ≫ pullback.snd _ _) ≫ (rightRoofQCatIncl A W).hom) ≫
          (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj = _
      have hs1 : uMap ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = uRRMap :=
        pullback.lift_snd _ _ _
      exact (congrArg (· ≫ (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj)
        ((congrArg (· ≫ (rightRoofQCatIncl A W).hom) hs1).trans huRR_incl)).trans
        (hpb.lift_snd _ _ hcompat)
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2
  refine ⟨u, ?_, ?_, ?_⟩
  · change (underSliceLeftRoofRightLeg A W x ≫ internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) u = e
    change (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌)
      ((underSliceLeftRoofRightLeg A W x).app (op ⦋1⦌) u) = e
    rw [hu_rightLeg]
    exact hsq_eval₀
  · apply SSet.yonedaEquiv.symm.injective
    have hδ1_symm : ∀ {X : SSet.{u}} (γ : X _⦋1⦌),
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm γ =
          SSet.yonedaEquiv.symm (X.δ (1 : Fin 2) γ) := by
      intro X γ
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm γ)
        (SimplexCategory.δ (1 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        rfl
      exact (congrArg ((SSet.yonedaEquiv.symm γ).app (op ⦋0⦌)) hstd.symm).trans
        (hnat.trans (congrArg (X.δ (1 : Fin 2)) (Equiv.apply_symm_apply SSet.yonedaEquiv γ)))
    have hδ1_u : SSet.yonedaEquiv.symm ((underSliceLeftRoof A W x).δ (1 : Fin 2) u) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ uMap := by
      have h := (hδ1_symm u).symm
      simpa only [u, Equiv.symm_apply_apply] using h
    have hf1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm fEdge =
        SSet.yonedaEquiv.symm vL := by
      rw [hδ1_symm fEdge, hfEdge_src]
    rw [hδ1_u]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      rw [hf1]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hfst := pullback.lift_fst
        (pullback.fst (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj))
        (pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
          (rightRoofToArrow A W).hom)
        (pullback.condition.trans (Category.assoc _ _ _).symm)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op ⦋0⦌)) v
    · have : Mono (rightRoofQCatIncl A W).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (rightRoofQCatIncl A W).hom).1
      have hs1 : uMap ≫ pullback.snd (endpointVertex A.obj x)
          ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) = uRRMap :=
        pullback.lift_snd _ _ _
      have hLHS : (SSet.stdSimplex.δ (1 : Fin 2) ≫ uMap) ≫
          pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
          (rightRoofQCatIncl A W).hom = SSet.stdSimplex.δ (1 : Fin 2) ≫ uCornerMap := by
        rw [Category.assoc, ← Category.assoc uMap, hs1, huRR_incl]; rfl
      rw [Category.assoc, hLHS]
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, ← Category.assoc]
        rw [hf1]
        have hR : ((SSet.yonedaEquiv.symm v ≫
            pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) ≫
            (rightRoofQCatIncl A W).hom) ≫ (MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app A.obj =
            SSet.yonedaEquiv.symm v ≫
              (pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
                (rightRoofToArrow A W).hom) := by
          simp only [Category.assoc]; rfl
        refine Eq.trans ?_ hR.symm
        apply SSet.yonedaEquiv.injective
        erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hsnd := pullback.lift_snd
          (pullback.fst (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj))
          (pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            (rightRoofToArrow A W).hom)
          (pullback.condition.trans (Category.assoc _ _ _).symm)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hsnd (op ⦋0⦌)) v
      · rw [Category.assoc, hpb.lift_snd]
        rw [hδ1_symm sq, hsq_src, hvR]
        have hR : ((SSet.yonedaEquiv.symm v ≫
            pullback.snd (endpointVertex A.obj x) ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) ≫
            (rightRoofQCatIncl A W).hom) ≫ (MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app A.obj =
            SSet.yonedaEquiv.symm v ≫ underSliceLeftRoofRightLeg A W x := by
          simp only [Category.assoc]; rfl
        refine Eq.trans ?_ hR.symm
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · exact underSliceLeftRoofRightEval_isCoCartesian_of_arrowDom_isCoCartesian A W x u
      (by rw [hu_rightLeg]; exact hsq_coCart)

/-! ### Part 1B: Dual Cartesian lifts for `overSliceRightRoofLeftEval A W x` -/

/-- The left-leg projection `overSliceRightRoof A W x ⟶ (ihom Δ[1]).obj A.obj` sending
`(y ←w y' → x)` to `(y' —w→ y)`. -/
noncomputable def overSliceRightRoofLeftLeg (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W x ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
  pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
    (leftRoofQCatIncl A W).hom ≫
    internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj

/-- The right-leg projection `overSliceRightRoof A W x ⟶ edgeTargetFiber A.obj x` sending
`(y ←w y' → x)` to `(y' → x)`. -/
noncomputable def overSliceRightRoofRightLeg (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    overSliceRightRoof A W x ⟶ edgeTargetFiber A.obj x :=
  pullback.lift
    (pullback.fst (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj))
    (pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
      (leftRoofToArrow A W).hom)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

lemma overSliceRightRoofLeftLeg_comp_eval₁ (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    overSliceRightRoofLeftLeg A W x ≫ internalHomEdgeEval₁ A.obj =
      overSliceRightRoofLeftEval A W x := by
  rfl

lemma overSliceRightRoofRightLeg_comp_source (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (x : A.obj _⦋0⦌) :
    overSliceRightRoofRightLeg A W x ≫ edgeTargetFiberSource A.obj x =
      overSliceRightRoofLeftLeg A W x ≫ internalHomEdgeEval₀ A.obj := by
  have hLR : internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj =
      internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj := by
    rw [internalHomEdgeEval₀, internalHomPrecomp_comp_eval_dr, internalHomPrecomp_comp_eval_dr]
    have hv : pushoutCornerRightInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex0.{u} =
        pushoutCornerLeftInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex0.{u} :=
      CategoryTheory.ComposableArrows.ext₀ rfl
    rw [hv]
  have h2_eq : overSliceRightRoofRightLeg A W x ≫ edgeTargetFiberToHom A.obj x =
      pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
        (leftRoofQCatIncl A W).hom ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj :=
    pullback.lift_snd (f := endpointVertex A.obj x) (g := internalHomEdgeEval₁ A.obj) _ _ _
  calc
    overSliceRightRoofRightLeg A W x ≫ edgeTargetFiberSource A.obj x
        = (overSliceRightRoofRightLeg A W x ≫ edgeTargetFiberToHom A.obj x) ≫
            internalHomEdgeEval₀ A.obj := (Category.assoc _ _ _).symm
    _ = (pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            (leftRoofQCatIncl A W).hom ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj) ≫
            internalHomEdgeEval₀ A.obj :=
          congrArg (· ≫ internalHomEdgeEval₀ A.obj) h2_eq
    _ = (pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            (leftRoofQCatIncl A W).hom) ≫
          (internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj) := by
          rfl
    _ = (pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            (leftRoofQCatIncl A W).hom) ≫
          (internalHomPrecomp pushoutCornerLeftInclusion.{u} A.obj ≫ internalHomEdgeEval₀ A.obj) :=
          congrArg ((pullback.snd _ _ ≫ (leftRoofQCatIncl A W).hom) ≫ ·) hLR
    _ = overSliceRightRoofLeftLeg A W x ≫ internalHomEdgeEval₀ A.obj := by
          rfl

private lemma internalHomEdgeEval₁_arrowVertexOfEdge_dr {A : SSet.{u}} (w : A _⦋1⦌) :
    (internalHomEdgeEval₁ A).app (op ⦋0⦌) (arrowVertexOfEdge w) = A.δ (0 : Fin 2) w := by
  dsimp only [internalHomEdgeEval₁, internalHomEvaluationAtVertex, arrowVertexOfEdge]
  have h1 : (SSet.yonedaEquiv.symm w).app (op ⦋0⦌) stdSimplex1Vertex1.{u} = A.δ (0 : Fin 2) w := by
    have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm w)
      (SimplexCategory.δ (0 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex1Vertex1.{u} := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hstd] at hnat
    exact hnat.trans (congrArg (A.δ (0 : Fin 2)) (Equiv.apply_symm_apply SSet.yonedaEquiv w))
  exact h1

/-- If a `1`-simplex `u` of `overSliceRightRoof A W x` has an `internalHomEdgeEval₁`-Cartesian
left leg `(overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) u` in `Fun(Δ[1], A)`, then `u` is
`overSliceRightRoofLeftEval A W x`-Cartesian. -/
theorem overSliceRightRoofLeftEval_isCartesian_of_arrowCod_isCartesian
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (u : (overSliceRightRoof A W x) _⦋1⦌)
    (hLeftCart : IsCartesianEdge (internalHomEdgeEval₁ A.obj)
      ((overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) u)) :
    IsCartesianEdge (overSliceRightRoofLeftEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  intro n f g hcomm hedge
  let fL : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    f ≫ overSliceRightRoofLeftLeg A W x
  have hcommL : fL ≫ internalHomEdgeEval₁ A.obj =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g := by
    dsimp only [fL]
    rw [Category.assoc, overSliceRightRoofLeftLeg_comp_eval₁]
    exact hcomm
  have hedgeL : specialRightHornEdge fL = (overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) u := by
    dsimp only [fL]
    change (overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) (specialRightHornEdge f) = _
    rw [hedge]
  obtain ⟨lL, hlL_horn, hlL_base⟩ := hLeftCart n fL g hcommL hedgeL
  let fR : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ edgeTargetFiber A.obj x :=
    f ≫ overSliceRightRoofRightLeg A W x
  let gR : (Δ[n + 2] : SSet.{u}) ⟶ A.obj := lL ≫ internalHomEdgeEval₀ A.obj
  have hcommR : fR ≫ edgeTargetFiberSource A.obj x =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ gR := by
    dsimp only [fR, gR]
    rw [Category.assoc, overSliceRightRoofRightLeg_comp_source, ← Category.assoc,
      ← Category.assoc, hlL_horn]
  have : RightFibration (edgeTargetFiberSource A.obj x) :=
    edgeTargetFiberSource_rightFibration A.obj x
  have : HasLiftingProperty (SSet.horn (n + 2) (Fin.last (n + 2))).ι
      (edgeTargetFiberSource A.obj x) :=
    RightFibration.hasLiftingProperty (edgeTargetFiberSource A.obj x)
      (by change (0 : ℕ) < n + 2; omega)
  have hsqR : CommSq fR (SSet.horn (n + 2) (Fin.last (n + 2))).ι
      (edgeTargetFiberSource A.obj x) gR := ⟨hcommR⟩
  let lR : (Δ[n + 2] : SSet.{u}) ⟶ edgeTargetFiber A.obj x := hsqR.lift
  have hlR_horn : (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lR = fR := hsqR.fac_left
  have hlR_base : lR ≫ edgeTargetFiberSource A.obj x = gR := hsqR.fac_right
  have hpb : IsPullback
      ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    exact ((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
      pushoutCornerShape_isPushout.{u}.op).flip
  have hcompat : lL ≫ ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      (lR ≫ edgeTargetFiberToHom A.obj x) ≫ ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    have := internalHomEvaluationAtVertex_deltaZero_isIso A.obj
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, internalHomPrecomp_delta_one_eq_eval₀,
      Category.assoc]
    exact hlR_base.symm
  let lCorner : (Δ[n + 2] : SSet.{u}) ⟶ (ihom PushoutCornerShape.{u}).obj A.obj :=
    hpb.lift lL (lR ≫ edgeTargetFiberToHom A.obj x) hcompat
  have hlCorner_left : lCorner ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj =
      lL := hpb.lift_fst _ _ _
  have hlCorner_right : lCorner ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj =
      lR ≫ edgeTargetFiberToHom A.obj x := hpb.lift_snd _ _ _
  have hlCorner_horn : (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lCorner =
      f ≫ pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
        (leftRoofQCatIncl A W).hom := by
    apply hpb.hom_ext
    · rw [Category.assoc, hlCorner_left, hlL_horn]; rfl
    · rw [Category.assoc, hlCorner_right, ← Category.assoc, hlR_horn]
      have h2_eq : overSliceRightRoofRightLeg A W x ≫ edgeTargetFiberToHom A.obj x =
          pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            (leftRoofQCatIncl A W).hom ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} A.obj :=
        pullback.lift_snd (f := endpointVertex A.obj x) (g := internalHomEdgeEval₁ A.obj) _ _ _
      exact (Category.assoc f _ _).trans
        ((congrArg (f ≫ ·) h2_eq).trans (by rfl))
  have hlCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[n + 2] : SSet.{u}).obj U),
      lCorner.app U s ∈ (fullSubcomplexOnVertices ((ihom PushoutCornerShape.{u}).obj A.obj)
        (isLeftRoofVertex A W)).obj U := by
    intro U s i
    let k : Fin (n + 3) := SSet.stdSimplex.objEquiv s i
    have hk_mem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k) ∈
        (SSet.horn (n + 2) (Fin.last (n + 2))).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj]
      intro hsub
      by_cases hk0 : k.val = 0
      · have h1 : (⟨1, by omega⟩ : Fin (n + 3)) ∈
            Set.range (SSet.stdSimplex.asOrderHom
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k))) ∪
            {Fin.last (n + 2)} := by rw [hsub]; trivial
        rcases h1 with ⟨t, ht⟩ | hlast
        · have htk : k.val = 1 := congrArg Fin.val ht
          omega
        · have h1l : (1 : ℕ) = n + 2 := congrArg Fin.val hlast
          omega
      · have h0 : (⟨0, by omega⟩ : Fin (n + 3)) ∈
            Set.range (SSet.stdSimplex.asOrderHom
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k))) ∪
            {Fin.last (n + 2)} := by rw [hsub]; trivial
        rcases h0 with ⟨t, ht⟩ | hlast
        · have htk : k.val = 0 := congrArg Fin.val ht
          exact hk0 htk
        · have h0l : (0 : ℕ) = n + 2 := congrArg Fin.val hlast
          omega
    let vH : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌ := ⟨_, hk_mem⟩
    have hv_eq : ((ihom PushoutCornerShape.{u}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (lCorner.app U s) =
        ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lCorner).app (op ⦋0⦌) vH := by
      rw [← NatTrans.naturality_apply lCorner (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      congr 1
    rw [hv_eq, hlCorner_horn]
    exact ((f ≫ pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)).app (op ⦋0⦌) vH).2 0
  let lLR : (Δ[n + 2] : SSet.{u}) ⟶ (leftRoofQCat A W).obj :=
    SSet.Subcomplex.lift lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  have hlLR_incl : lLR ≫ (leftRoofQCatIncl A W).hom = lCorner :=
    SSet.Subcomplex.lift_ι lCorner (by rintro U y ⟨s, rfl⟩; exact hlCorner_mem U s)
  have hcond : (lR ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj)) ≫
      endpointVertex A.obj x = lLR ≫ ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hR : lLR ≫ (leftRoofToArrow A W).hom = lR ≫ edgeTargetFiberToHom A.obj x := by
      change (lLR ≫ (leftRoofQCatIncl A W).hom) ≫
          (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj = _
      exact (congrArg (· ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj)
        hlLR_incl).trans hlCorner_right
    exact (congrArg (· ≫ internalHomEdgeEval₁ A.obj) hR).symm
  let l : (Δ[n + 2] : SSet.{u}) ⟶ overSliceRightRoof A W x :=
    pullback.lift
      (lR ≫ pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj))
      lLR
      hcond
  refine ⟨l, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hlR_horn]
      have hfst : overSliceRightRoofRightLeg A W x ≫
          pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj) =
          pullback.fst (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) :=
        pullback.lift_fst _ _ _
      exact (Category.assoc f _ _).trans (congrArg (f ≫ ·) hfst)
    · have : Mono (leftRoofQCatIncl A W).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (leftRoofQCatIncl A W).hom).1
      rw [Category.assoc, Category.assoc]
      have hs1 : l ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = lLR :=
        pullback.lift_snd _ _ _
      have hs2 : (l ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) ≫
          (leftRoofQCatIncl A W).hom = lCorner :=
        (congrArg (· ≫ (leftRoofQCatIncl A W).hom) hs1).trans hlLR_incl
      rw [← Category.assoc l, hs2]
      exact hlCorner_horn.trans (Category.assoc _ _ _).symm
  · change (l ≫ overSliceRightRoofLeftLeg A W x) ≫ internalHomEdgeEval₁ A.obj = g
    have hL : l ≫ overSliceRightRoofLeftLeg A W x = lL := by
      change ((l ≫ pullback.snd _ _) ≫ (leftRoofQCatIncl A W).hom) ≫
          (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj = lL
      have hs1 : l ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = lLR :=
        pullback.lift_snd _ _ _
      exact (congrArg (· ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj)
        ((congrArg (· ≫ (leftRoofQCatIncl A W).hom) hs1).trans hlLR_incl)).trans hlCorner_left
    rw [hL, hlL_base]

/-- Existence of `overSliceRightRoofLeftEval A W x`-Cartesian lifts for every edge of `A`,
whenever every cospan `(w ∈ W, e)` in `A` with common target admits an
`internalHomEdgeEval₁`-Cartesian right-Ore completion square whose source edge lies in `W`. -/
theorem overSliceRightRoofLeftEval_exists_cartesian_lift_of_rightOre
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (hOre : ∀ (w e : A.obj _⦋1⦌), W.marked w →
      A.obj.δ (0 : Fin 2) w = A.obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) sq = e ∧
        W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))) ∧
        IsCartesianEdge (internalHomEdgeEval₁ A.obj) sq)
    (e : A.obj _⦋1⦌) (v : (overSliceRightRoof A W x) _⦋0⦌)
    (hv : (overSliceRightRoofLeftEval A W x).app (op ⦋0⦌) v = A.obj.δ (0 : Fin 2) e) :
    ∃ u : (overSliceRightRoof A W x) _⦋1⦌,
      (overSliceRightRoofLeftEval A W x).app (op ⦋1⦌) u = e ∧
      (overSliceRightRoof A W x).δ (0 : Fin 2) u = v ∧
      IsCartesianEdge (overSliceRightRoofLeftEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  let vL : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ :=
    (overSliceRightRoofLeftLeg A W x).app (op ⦋0⦌) v
  let vR : (edgeTargetFiber A.obj x) _⦋0⦌ :=
    (overSliceRightRoofRightLeg A W x).app (op ⦋0⦌) v
  let w : A.obj _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm vL))
  have hvL : arrowVertexOfEdge w = vL := by
    unfold arrowVertexOfEdge w
    rw [Equiv.symm_apply_apply]
    exact ((SSet.unitHomEquiv _).apply_symm_apply vL)
  have hw_marked : W.marked w := by
    let z := (pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)).app (op ⦋0⦌) v
    have hz : isLeftRoofVertex A W z.1 := by
      have hz0 := z.2 (0 : Fin 1)
      have hcid : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext t; fin_cases t; rfl
      rw [hcid, op_id] at hz0
      have hid : ((ihom PushoutCornerShape.{u}).obj A.obj).map (𝟙 (op ⦋0⦌)) z.1 = z.1 := by
        exact ConcreteCategory.congr_hom
          (((ihom PushoutCornerShape.{u}).obj A.obj).map_id (op ⦋0⦌)) z.1
      exact (congrArg (isLeftRoofVertex A W) hid).mp hz0
    unfold isLeftRoofVertex at hz
    have hEq : (internalHomVertexMap PushoutCornerShape.{u} A.obj z.1).app (op ⦋1⦌)
        (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = w := by
      have h1 : pushoutCornerLeftInclusion.{u} ≫ internalHomVertexMap PushoutCornerShape.{u} A.obj z.1 =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj vL := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact h2
    rw [← hEq]
    exact hz
  have hw_tgt : A.obj.δ (0 : Fin 2) w = A.obj.δ (0 : Fin 2) e := by
    rw [← hv]
    change A.obj.δ (0 : Fin 2) w = (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) vL
    rw [← hvL]
    exact (internalHomEdgeEval₁_arrowVertexOfEdge_dr w).symm
  obtain ⟨sq, hsq_tgt, hsq_eval₁, hsq_src_marked, hsq_cart⟩ := hOre w e hw_marked hw_tgt
  let g : A.obj _⦋1⦌ := (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) sq
  have hg_tgt : A.obj.δ (0 : Fin 2) g = (edgeTargetFiberSource A.obj x).app (op ⦋0⦌) vR := by
    have hnat := NatTrans.naturality_apply (internalHomEdgeEval₀ A.obj)
      (SimplexCategory.δ (0 : Fin 2)).op sq
    have hg0 : A.obj.δ (0 : Fin 2) g =
        (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq) :=
      hnat.symm
    rw [hg0]
    change (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq) = _
    rw [hsq_tgt, hvL]
    have h := congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) v) (overSliceRightRoofRightLeg_comp_source A W x)
    exact h.symm
  let gEdge : SSet.Edge (A.obj.δ (1 : Fin 2) g) ((edgeTargetFiberSource A.obj x).app (op ⦋0⦌) vR) :=
    { edge := g, src_eq := rfl, tgt_eq := hg_tgt }
  have : RightFibration (edgeTargetFiberSource A.obj x) :=
    edgeTargetFiberSource_rightFibration A.obj x
  obtain ⟨fEdge, hfEdge_tgt, hfEdge_src⟩ :=
    RightFibration.exists_edge_lift_target (edgeTargetFiberSource A.obj x) vR gEdge
  have hpb : IsPullback
      ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj)
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    exact ((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
      pushoutCornerShape_isPushout.{u}.op).flip
  have hcompat : SSet.yonedaEquiv.symm sq ≫
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) =
      (SSet.yonedaEquiv.symm fEdge ≫ edgeTargetFiberToHom A.obj x) ≫
      ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app A.obj) := by
    have := internalHomEvaluationAtVertex_deltaZero_isIso A.obj
    apply (cancel_mono (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).1
    rw [Category.assoc, Category.assoc, internalHomPrecomp_delta_one_eq_eval₀,
      Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hfEdge_src.symm
  let uCornerMap : (Δ[1] : SSet.{u}) ⟶ (ihom PushoutCornerShape.{u}).obj A.obj :=
    hpb.lift (SSet.yonedaEquiv.symm sq)
      (SSet.yonedaEquiv.symm fEdge ≫ edgeTargetFiberToHom A.obj x) hcompat
  have huCorner_mem : ∀ (U : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj U),
      uCornerMap.app U s ∈ (fullSubcomplexOnVertices ((ihom PushoutCornerShape.{u}).obj A.obj)
        (isLeftRoofVertex A W)).obj U := by
    intro U s i
    let k : Fin 2 := SSet.stdSimplex.objEquiv s i
    have hk_eq : ((ihom PushoutCornerShape.{u}).obj A.obj).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (uCornerMap.app U s) =
        uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)) := by
      rw [← NatTrans.naturality_apply uCornerMap (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      congr 1
    rw [hk_eq]
    have hleft : ((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj).app (op ⦋0⦌)
        (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))) =
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op sq := by
      have hfst := ConcreteCategory.congr_hom
        (NatTrans.congr_app (hpb.lift_fst _ _ hcompat) (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm sq)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact hfst.trans (hnat.trans (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv sq)))
    unfold isLeftRoofVertex
    have hEq : (internalHomVertexMap PushoutCornerShape.{u} A.obj
          (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)))).app
        (op ⦋1⦌) (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op sq))) := by
      rw [← hleft]
      have h1 : pushoutCornerLeftInclusion.{u} ≫
          internalHomVertexMap PushoutCornerShape.{u} A.obj
            (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))) =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj
            (((MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj).app (op ⦋0⦌)
              (uCornerMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)))) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      exact h2
    rw [hEq]
    have hk : ∀ j : Fin 2, W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op sq)))) := by
      intro j
      fin_cases j
      · have hδ1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨0, by decide⟩ = SimplexCategory.δ (1 : Fin 2) := by
          ext t; fin_cases t; rfl
        dsimp only; rw [hδ1]
        exact hsq_src_marked
      · have hδ0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨1, by decide⟩ = SimplexCategory.δ (0 : Fin 2) := by
          ext t; fin_cases t; rfl
        dsimp only; rw [hδ0]
        change W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq))))
        rw [hsq_tgt, hvL]
        exact hw_marked
    exact hk k
  let uLRMap : (Δ[1] : SSet.{u}) ⟶ (leftRoofQCat A W).obj :=
    SSet.Subcomplex.lift uCornerMap (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have huLR_incl : uLRMap ≫ (leftRoofQCatIncl A W).hom = uCornerMap :=
    SSet.Subcomplex.lift_ι uCornerMap (by rintro U y ⟨s, rfl⟩; exact huCorner_mem U s)
  have hu_cond : (SSet.yonedaEquiv.symm fEdge ≫
      pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj)) ≫
      endpointVertex A.obj x = uLRMap ≫ ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) := by
    rw [Category.assoc, pullback.condition]
    have hR : (uLRMap ≫ (leftRoofQCatIncl A W).hom) ≫
        (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj =
        SSet.yonedaEquiv.symm fEdge ≫ edgeTargetFiberToHom A.obj x := by
      exact (congrArg (· ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj)
        huLR_incl).trans (hpb.lift_snd _ _ hcompat)
    exact (congrArg (· ≫ internalHomEdgeEval₁ A.obj) hR).symm
  let uMap : (Δ[1] : SSet.{u}) ⟶ overSliceRightRoof A W x :=
    pullback.lift
      (SSet.yonedaEquiv.symm fEdge ≫
        pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj))
      uLRMap
      hu_cond
  let u : (overSliceRightRoof A W x) _⦋1⦌ := SSet.yonedaEquiv uMap
  have hu_leftLeg : (overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) u = sq := by
    have h1 : uMap ≫ overSliceRightRoofLeftLeg A W x = SSet.yonedaEquiv.symm sq := by
      change ((uMap ≫ pullback.snd _ _) ≫ (leftRoofQCatIncl A W).hom) ≫
          (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj = _
      have hs1 : uMap ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = uLRMap :=
        pullback.lift_snd _ _ _
      exact (congrArg (· ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj)
        ((congrArg (· ≫ (leftRoofQCatIncl A W).hom) hs1).trans huLR_incl)).trans
        (hpb.lift_fst _ _ hcompat)
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2
  refine ⟨u, ?_, ?_, ?_⟩
  · change (overSliceRightRoofLeftLeg A W x ≫ internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) u = e
    change (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌)
      ((overSliceRightRoofLeftLeg A W x).app (op ⦋1⦌) u) = e
    rw [hu_leftLeg]
    exact hsq_eval₁
  · apply SSet.yonedaEquiv.symm.injective
    have hδ0_symm : ∀ {X : SSet.{u}} (γ : X _⦋1⦌),
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm γ =
          SSet.yonedaEquiv.symm (X.δ (0 : Fin 2) γ) := by
      intro X γ
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm γ)
        (SimplexCategory.δ (0 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        rfl
      exact (congrArg ((SSet.yonedaEquiv.symm γ).app (op ⦋0⦌)) hstd.symm).trans
        (hnat.trans (congrArg (X.δ (0 : Fin 2)) (Equiv.apply_symm_apply SSet.yonedaEquiv γ)))
    have hδ0_u : SSet.yonedaEquiv.symm ((overSliceRightRoof A W x).δ (0 : Fin 2) u) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ uMap := by
      have h := (hδ0_symm u).symm
      simpa only [u, Equiv.symm_apply_apply] using h
    have hf0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm fEdge =
        SSet.yonedaEquiv.symm vR := by
      rw [hδ0_symm fEdge, hfEdge_tgt]
    rw [hδ0_u]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      rw [hf0]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hfst := pullback.lift_fst
        (pullback.fst (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj))
        (pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
          (leftRoofToArrow A W).hom)
        (pullback.condition.trans (Category.assoc _ _ _).symm)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op ⦋0⦌)) v
    · have : Mono (leftRoofQCatIncl A W).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (leftRoofQCatIncl A W).hom).1
      have hs1 : uMap ≫ pullback.snd (endpointVertex A.obj x)
          ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) = uLRMap :=
        pullback.lift_snd _ _ _
      have hLHS : (SSet.stdSimplex.δ (0 : Fin 2) ≫ uMap) ≫
          pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
          (leftRoofQCatIncl A W).hom = SSet.stdSimplex.δ (0 : Fin 2) ≫ uCornerMap := by
        rw [Category.assoc, ← Category.assoc uMap, hs1, huLR_incl]; rfl
      rw [Category.assoc, hLHS]
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst]
        rw [hδ0_symm sq, hsq_tgt, hvL]
        have hL : ((SSet.yonedaEquiv.symm v ≫
            pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) ≫
            (leftRoofQCatIncl A W).hom) ≫ (MonoidalClosed.pre pushoutCornerLeftInclusion.{u}).app A.obj =
            SSet.yonedaEquiv.symm v ≫ overSliceRightRoofLeftLeg A W x := by
          simp only [Category.assoc]; rfl
        refine Eq.trans ?_ hL.symm
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · rw [Category.assoc, hpb.lift_snd, ← Category.assoc]
        rw [hf0]
        have hR : ((SSet.yonedaEquiv.symm v ≫
            pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) ≫
            (leftRoofQCatIncl A W).hom) ≫ (MonoidalClosed.pre pushoutCornerRightInclusion.{u}).app A.obj =
            SSet.yonedaEquiv.symm v ≫
              (pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
                (leftRoofToArrow A W).hom) := by
          simp only [Category.assoc]; rfl
        refine Eq.trans ?_ hR.symm
        apply SSet.yonedaEquiv.injective
        erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hsnd := pullback.lift_snd
          (pullback.fst (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj))
          (pullback.snd (endpointVertex A.obj x) ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            (leftRoofToArrow A W).hom)
          (pullback.condition.trans (Category.assoc _ _ _).symm)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hsnd (op ⦋0⦌)) v
  · exact overSliceRightRoofLeftEval_isCartesian_of_arrowCod_isCartesian A W x u
      (by rw [hu_leftLeg]; exact hsq_cart)

end RoofLiftsFromArrowLifts

/-! ## Section 2: Lurie HTT Lemma 6.1.1.1 — Colimit Squares are `arrowDom`-coCartesian -/

section ArrowCoCartesianFromColimitSquare

open scoped CategoryTheory.MonoidalCategory.DayConvolution MonoidalCategory.ExternalProduct

local instance drBaseSquareIndexCategory : Category.{0} BaseSquareIndex :=
  Preorder.smallCategory BaseSquareIndex

local instance drSquareIndexCategory : Category.{0} SquareIndex.{u} :=
  CategoryTheory.uliftCategory BaseSquareIndex

/-- Canonical isomorphism `SquareShape ≅ Δ[1] ⊗ Δ[1]` identifying `(a, b) ∈ Fin 2 × Fin 2`
with the product of the two `Δ[1]` coordinates. -/
noncomputable def squareShapeIsoDeltaOneProd :
    SquareShape.{u} ≅ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  NatIso.ofComponents
    (fun U ↦
      Equiv.toIso
        { toFun := fun f ↦
            (SSet.stdSimplex.objEquiv.symm
                (SimplexCategory.Hom.mk ⟨fun i ↦ (f.obj i).down.1,
                  fun i j hij ↦ (f.map (homOfLE hij)).down.down.1⟩),
             SSet.stdSimplex.objEquiv.symm
                (SimplexCategory.Hom.mk ⟨fun i ↦ (f.obj i).down.2,
                  fun i j hij ↦ (f.map (homOfLE hij)).down.down.2⟩))
          invFun := fun p ↦
            { obj := fun i ↦ ULift.up (SSet.stdSimplex.objEquiv p.1 i, SSet.stdSimplex.objEquiv p.2 i)
              map := fun {i j} hij ↦ ULift.up (PLift.up
                ⟨(SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (leOfHom hij),
                 (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom hij)⟩)
              map_id := fun _ ↦ Subsingleton.elim _ _
              map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
          left_inv := fun f ↦ by
            refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply ULift.ext
            exact Prod.ext rfl rfl
          right_inv := fun p ↦ by
            apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> rfl })
    (fun {U V} θ ↦ by
      apply ConcreteCategory.hom_ext; intro f
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> rfl)

/-- The square diagram `SquareShape ⟶ A` associated to an edge `sq` of `(ihom Δ[1]).obj A`. -/
noncomputable def squareMapOfArrowEdge {A : SSet.{u}}
    (sq : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌) :
    SquareShape.{u} ⟶ A :=
  squareShapeIsoDeltaOneProd.{u}.hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)

/-- The lower triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` with vertices `(0,0), (1,0), (1,1)`. -/
def prodDelta1LowerTriangle : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.lift
    (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩ : ⦋2⦌ ⟶ ⦋1⦌))
    (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩ : ⦋2⦌ ⟶ ⦋1⦌))

/-- The upper triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` with vertices `(0,0), (0,1), (1,1)`. -/
def prodDelta1UpperTriangle : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.lift
    (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 0, 1], by decide⟩ : ⦋2⦌ ⟶ ⦋1⦌))
    (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩ : ⦋2⦌ ⟶ ⦋1⦌))

private def prodDelta1LowerLift {U : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U) : (Δ[2] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if SSet.stdSimplex.objEquiv x.1 i = 0 then 0
      else if SSet.stdSimplex.objEquiv x.2 i = 0 then 1 else 2,
     fun i j hij ↦ by
      have hp := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hij
      have hq := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hij
      dsimp only
      generalize SSet.stdSimplex.objEquiv x.1 i = a₁ at hp ⊢
      generalize SSet.stdSimplex.objEquiv x.1 j = a₂ at hp ⊢
      generalize SSet.stdSimplex.objEquiv x.2 i = b₁ at hq ⊢
      generalize SSet.stdSimplex.objEquiv x.2 j = b₂ at hq ⊢
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | decide | contradiction⟩)

private def prodDelta1UpperLift {U : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U) : (Δ[2] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if SSet.stdSimplex.objEquiv x.2 i = 0 then 0
      else if SSet.stdSimplex.objEquiv x.1 i = 0 then 1 else 2,
     fun i j hij ↦ by
      have hp := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hij
      have hq := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hij
      dsimp only
      generalize SSet.stdSimplex.objEquiv x.1 i = a₁ at hp ⊢
      generalize SSet.stdSimplex.objEquiv x.1 j = a₂ at hp ⊢
      generalize SSet.stdSimplex.objEquiv x.2 i = b₁ at hq ⊢
      generalize SSet.stdSimplex.objEquiv x.2 j = b₂ at hq ⊢
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | decide | contradiction⟩)

private lemma prodDelta1_trichotomy {U : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U) :
    (∀ i, SSet.stdSimplex.objEquiv x.2 i ≤ SSet.stdSimplex.objEquiv x.1 i) ∨
    (∀ i, SSet.stdSimplex.objEquiv x.1 i ≤ SSet.stdSimplex.objEquiv x.2 i) := by
  by_cases h : ∀ i, SSet.stdSimplex.objEquiv x.2 i ≤ SSet.stdSimplex.objEquiv x.1 i
  · exact Or.inl h
  · right; intro j
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    have hi12 : SSet.stdSimplex.objEquiv x.1 i = 0 ∧ SSet.stdSimplex.objEquiv x.2 i = 1 := by
      generalize SSet.stdSimplex.objEquiv x.1 i = a at hi ⊢
      generalize SSet.stdSimplex.objEquiv x.2 i = b at hi ⊢
      fin_cases a <;> fin_cases b <;> first | exact ⟨rfl, rfl⟩ | exact absurd (by decide) hi
    rcases le_total i j with hij | hji
    · have hq := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hij
      change SSet.stdSimplex.objEquiv x.2 i ≤ SSet.stdSimplex.objEquiv x.2 j at hq
      rw [hi12.2] at hq
      exact le_trans (Fin.le_last _) hq
    · have hp := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hji
      change SSet.stdSimplex.objEquiv x.1 j ≤ SSet.stdSimplex.objEquiv x.1 i at hp
      rw [hi12.1] at hp
      exact le_trans hp (Fin.zero_le _)

/-- `Δ[1] ⊗ Δ[1]` is the pushout of its two non-degenerate `2`-simplices along the diagonal `δ₁`. -/
theorem prodDelta1_isPushout :
    IsPushout
      (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}))
      (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}))
      prodDelta1LowerTriangle.{u}
      prodDelta1UpperTriangle.{u} := by
  have hw : SSet.stdSimplex.δ (1 : Fin 3) ≫ prodDelta1LowerTriangle.{u} =
      SSet.stdSimplex.δ (1 : Fin 3) ≫ prodDelta1UpperTriangle.{u} := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm₁ hm₂ ↦ ?_))
  · -- For every `m`-simplex `(p, q)` of `Δ[1] ⊗ Δ[1]`, either `∀ i, q i ≤ p i` (factors through
    -- `prodDelta1LowerTriangle`) or `∀ i, p i ≤ q i` (factors through `prodDelta1UpperTriangle`).
    have hagree : ∀ {U : SimplexCategoryᵒᵖ} (x : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
        (hL : ∀ i, SSet.stdSimplex.objEquiv x.2 i ≤ SSet.stdSimplex.objEquiv x.1 i)
        (hU : ∀ i, SSet.stdSimplex.objEquiv x.1 i ≤ SSet.stdSimplex.objEquiv x.2 i),
        s.inl.app U (prodDelta1LowerLift x) = s.inr.app U (prodDelta1UpperLift x) := by
      intro U x hL hU
      have heq : prodDelta1LowerLift x = (SSet.stdSimplex.δ (1 : Fin 3)).app U x.1 := by
        apply SSet.stdSimplex.ext; intro i
        have h12 : SSet.stdSimplex.objEquiv x.1 i = SSet.stdSimplex.objEquiv x.2 i :=
          le_antisymm (hU i) (hL i)
        change (if SSet.stdSimplex.objEquiv x.1 i = 0 then (0 : Fin 3)
          else if SSet.stdSimplex.objEquiv x.2 i = 0 then 1 else 2) =
          (SimplexCategory.δ (1 : Fin 3)) (SSet.stdSimplex.objEquiv x.1 i)
        rw [← h12]
        generalize SSet.stdSimplex.objEquiv x.1 i = a
        fin_cases a <;> rfl
      have heq' : prodDelta1UpperLift x = (SSet.stdSimplex.δ (1 : Fin 3)).app U x.1 := by
        apply SSet.stdSimplex.ext; intro i
        have h12 : SSet.stdSimplex.objEquiv x.1 i = SSet.stdSimplex.objEquiv x.2 i :=
          le_antisymm (hU i) (hL i)
        change (if SSet.stdSimplex.objEquiv x.2 i = 0 then (0 : Fin 3)
          else if SSet.stdSimplex.objEquiv x.1 i = 0 then 1 else 2) =
          (SimplexCategory.δ (1 : Fin 3)) (SSet.stdSimplex.objEquiv x.1 i)
        rw [← h12]
        generalize SSet.stdSimplex.objEquiv x.1 i = a
        fin_cases a <;> rfl
      rw [heq, heq']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) x.1
    refine
      { app := fun U ↦ TypeCat.ofHom fun x ↦
          if ∀ i, SSet.stdSimplex.objEquiv x.2 i ≤ SSet.stdSimplex.objEquiv x.1 i
          then s.inl.app U (prodDelta1LowerLift x)
          else s.inr.app U (prodDelta1UpperLift x)
        naturality := fun {U V} θ ↦ by
          apply ConcreteCategory.hom_ext; intro x
          simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
          split_ifs with hL1 hL2 hL2
          · exact NatTrans.naturality_apply s.inl θ (prodDelta1LowerLift x)
          · rw [hagree _ hL1 (fun i ↦ ((prodDelta1_trichotomy x).resolve_left hL2) (θ.unop.toOrderHom i))]
            exact NatTrans.naturality_apply s.inr θ (prodDelta1UpperLift x)
          · exfalso; exact hL1 (fun i ↦ hL2 (θ.unop.toOrderHom i))
          · exact NatTrans.naturality_apply s.inr θ (prodDelta1UpperLift x) }
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
    have hL : ∀ i, SSet.stdSimplex.objEquiv (prodDelta1LowerTriangle.{u}.app U t).2 i ≤
        SSet.stdSimplex.objEquiv (prodDelta1LowerTriangle.{u}.app U t).1 i := by
      intro i
      change (![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) ≤
        (![0, 1, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i)
      generalize SSet.stdSimplex.objEquiv t i = a; fin_cases a <;> decide
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
    split_ifs with h
    swap
    · exact absurd hL h
    congr 1; apply SSet.stdSimplex.ext; intro i
    change (if (![0, 1, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) = 0 then (0 : Fin 3)
      else if (![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) = 0 then 1 else 2) =
      SSet.stdSimplex.objEquiv t i
    generalize SSet.stdSimplex.objEquiv t i = a; fin_cases a <;> rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
    have hU : ∀ i, SSet.stdSimplex.objEquiv (prodDelta1UpperTriangle.{u}.app U t).1 i ≤
        SSet.stdSimplex.objEquiv (prodDelta1UpperTriangle.{u}.app U t).2 i := by
      intro i
      change (![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) ≤
        (![0, 1, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i)
      generalize SSet.stdSimplex.objEquiv t i = a; fin_cases a <;> decide
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
    split_ifs with hL
    · have heq : (∀ i, SSet.stdSimplex.objEquiv (prodDelta1UpperTriangle.{u}.app U t).1 i =
          SSet.stdSimplex.objEquiv (prodDelta1UpperTriangle.{u}.app U t).2 i) :=
        fun i ↦ le_antisymm (hU i) (hL i)
      have ht : t = (SSet.stdSimplex.δ (1 : Fin 3)).app U (prodDelta1UpperTriangle.{u}.app U t).1 := by
        apply SSet.stdSimplex.ext; intro i
        have h12 := heq i
        change (![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) =
          (![0, 1, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) at h12
        change SSet.stdSimplex.objEquiv t i =
          (SimplexCategory.δ (1 : Fin 3)) ((![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i))
        generalize SSet.stdSimplex.objEquiv t i = a at h12 ⊢
        fin_cases a
        · rfl
        · exfalso; exact absurd h12 (by decide)
        · rfl
      have hll : prodDelta1LowerLift (prodDelta1UpperTriangle.{u}.app U t) =
          (SSet.stdSimplex.δ (1 : Fin 3)).app U (prodDelta1UpperTriangle.{u}.app U t).1 := by
        apply SSet.stdSimplex.ext; intro i
        have h12 := heq i
        change (![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) =
          (![0, 1, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) at h12
        change (if (![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) = 0 then (0 : Fin 3)
          else if (![0, 1, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) = 0 then 1 else 2) =
          (SimplexCategory.δ (1 : Fin 3)) ((![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i))
        generalize SSet.stdSimplex.objEquiv t i = a at h12 ⊢
        fin_cases a
        · rfl
        · exfalso; exact absurd h12 (by decide)
        · rfl
      rw [hll]
      conv_rhs => rw [ht]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) _
    · congr 1; apply SSet.stdSimplex.ext; intro i
      change (if (![0, 1, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) = 0 then (0 : Fin 3)
        else if (![0, 0, 1] : Fin 3 → Fin 2) (SSet.stdSimplex.objEquiv t i) = 0 then 1 else 2) =
        SSet.stdSimplex.objEquiv t i
      generalize SSet.stdSimplex.objEquiv t i = a; fin_cases a <;> rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    simp only [TypeCat.ofHom_apply]
    split_ifs with hL
    · have hfac : prodDelta1LowerTriangle.{u}.app U (prodDelta1LowerLift x) = x := by
        apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i
        · change (![0, 1, 1] : Fin 3 → Fin 2)
            (if SSet.stdSimplex.objEquiv x.1 i = 0 then 0
              else if SSet.stdSimplex.objEquiv x.2 i = 0 then 1 else 2) =
            SSet.stdSimplex.objEquiv x.1 i
          generalize SSet.stdSimplex.objEquiv x.1 i = a
          generalize SSet.stdSimplex.objEquiv x.2 i = b
          fin_cases a <;> fin_cases b <;> rfl
        · have hle := hL i
          change (![0, 0, 1] : Fin 3 → Fin 2)
            (if SSet.stdSimplex.objEquiv x.1 i = 0 then 0
              else if SSet.stdSimplex.objEquiv x.2 i = 0 then 1 else 2) =
            SSet.stdSimplex.objEquiv x.2 i
          generalize SSet.stdSimplex.objEquiv x.1 i = a at hle ⊢
          generalize SSet.stdSimplex.objEquiv x.2 i = b at hle ⊢
          fin_cases a <;> fin_cases b
          · rfl
          · exfalso; exact absurd hle (by decide)
          · rfl
          · rfl
      rw [← hm₁]; exact congrArg (m.app U) hfac.symm
    · have hU := (prodDelta1_trichotomy x).resolve_left hL
      have hfac : prodDelta1UpperTriangle.{u}.app U (prodDelta1UpperLift x) = x := by
        apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i
        · have hle := hU i
          change (![0, 0, 1] : Fin 3 → Fin 2)
            (if SSet.stdSimplex.objEquiv x.2 i = 0 then 0
              else if SSet.stdSimplex.objEquiv x.1 i = 0 then 1 else 2) =
            SSet.stdSimplex.objEquiv x.1 i
          generalize SSet.stdSimplex.objEquiv x.1 i = a at hle ⊢
          generalize SSet.stdSimplex.objEquiv x.2 i = b at hle ⊢
          fin_cases a <;> fin_cases b
          · rfl
          · rfl
          · exfalso; exact absurd hle (by decide)
          · rfl
        · change (![0, 1, 1] : Fin 3 → Fin 2)
            (if SSet.stdSimplex.objEquiv x.2 i = 0 then 0
              else if SSet.stdSimplex.objEquiv x.1 i = 0 then 1 else 2) =
            SSet.stdSimplex.objEquiv x.2 i
          generalize SSet.stdSimplex.objEquiv x.1 i = a
          generalize SSet.stdSimplex.objEquiv x.2 i = b
          fin_cases a <;> fin_cases b <;> rfl
      rw [← hm₂]; exact congrArg (m.app U) hfac.symm

/-- `simplicialJoin (·) Y` preserves pushouts in the left variable. -/
theorem simplicialJoin_map_isPushout_left
    {X₀ X₁ X₂ X₃ Y : SSet.{u}}
    {f : X₀ ⟶ X₁} {g : X₀ ⟶ X₂} {inl : X₁ ⟶ X₃} {inr : X₂ ⟶ X₃}
    (hpo : IsPushout f g inl inr) :
    IsPushout
      (simplicialJoinMap f (𝟙 Y))
      (simplicialJoinMap g (𝟙 Y))
      (simplicialJoinMap inl (𝟙 Y))
      (simplicialJoinMap inr (𝟙 Y)) := by
  let F₀ := emptyAugmentation.{u}.obj X₀
  let F₁ := emptyAugmentation.{u}.obj X₁
  let F₂ := emptyAugmentation.{u}.obj X₂
  let F₃ := emptyAugmentation.{u}.obj X₃
  let G := emptyAugmentation.{u}.obj Y
  let _ := augmentedDayConvolution F₀ G
  let _ := augmentedDayConvolution F₁ G
  let _ := augmentedDayConvolution F₂ G
  let _ := augmentedDayConvolution F₃ G
  have hw : simplicialJoinMap f (𝟙 Y) ≫ simplicialJoinMap inl (𝟙 Y) =
      simplicialJoinMap g (𝟙 Y) ≫ simplicialJoinMap inr (𝟙 Y) := by
    have h1 := congrArg (fun (k : X₀ ⟶ X₃) ↦
      ordinaryJoinBifunctor.{u}.map (CategoryTheory.Prod.mkHom k (𝟙 Y))) hpo.w
    have hcomp1 : ordinaryJoinBifunctor.{u}.map (CategoryTheory.Prod.mkHom (f ≫ inl) (𝟙 Y)) =
        simplicialJoinMap f (𝟙 Y) ≫ simplicialJoinMap inl (𝟙 Y) := by
      have hc := ordinaryJoinBifunctor.{u}.map_comp
        (CategoryTheory.Prod.mkHom f (𝟙 Y)) (CategoryTheory.Prod.mkHom inl (𝟙 Y))
      rw [CategoryTheory.prod_comp, Category.comp_id] at hc
      exact hc
    have hcomp2 : ordinaryJoinBifunctor.{u}.map (CategoryTheory.Prod.mkHom (g ≫ inr) (𝟙 Y)) =
        simplicialJoinMap g (𝟙 Y) ≫ simplicialJoinMap inr (𝟙 Y) := by
      have hc := ordinaryJoinBifunctor.{u}.map_comp
        (CategoryTheory.Prod.mkHom g (𝟙 Y)) (CategoryTheory.Prod.mkHom inr (𝟙 Y))
      rw [CategoryTheory.prod_comp, Category.comp_id] at hc
      exact hc
    exact hcomp1.symm.trans (h1.trans hcomp2)
  -- Pointwise pushout property for `emptyAugmentation`: on `inclusion.obj m` it is `hpo` evaluated
  -- at `op m`, and on `star` all four objects are terminal.
  have hpo_eval : ∀ (i : AugmentedSimplexCategoryᵒᵖ),
      IsPushout ((emptyAugmentation.{u}.map f).app i) ((emptyAugmentation.{u}.map g).app i)
        ((emptyAugmentation.{u}.map inl).app i) ((emptyAugmentation.{u}.map inr).app i) := by
    intro i
    cases i with
    | op i =>
      cases i with
      | star =>
        have u0 := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X₀)
        have u1 := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X₁)
        have u2 := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X₂)
        have u3 := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X₃)
        refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
          (by apply ConcreteCategory.hom_ext; intro x; exact (u3.uniq _).trans (u3.uniq _).symm)
          (fun s ↦ TypeCat.ofHom fun _ ↦ s.inl u1.default)
          (fun s ↦ by apply ConcreteCategory.hom_ext; intro x; exact congrArg s.inl (u1.uniq x).symm)
          (fun s ↦ by
            apply ConcreteCategory.hom_ext; intro x
            have hc := ConcreteCategory.congr_hom s.condition u0.default
            change s.inl ((emptyAugmentation.{u}.map f).app (op WithInitial.star) u0.default) =
              s.inr ((emptyAugmentation.{u}.map g).app (op WithInitial.star) u0.default) at hc
            rw [u1.uniq ((emptyAugmentation.{u}.map f).app (op WithInitial.star) u0.default),
              u2.uniq ((emptyAugmentation.{u}.map g).app (op WithInitial.star) u0.default)] at hc
            rw [u2.uniq x]; exact hc)
          (fun s m hm₁ _ ↦ by
            apply ConcreteCategory.hom_ext; intro x
            have h1 := ConcreteCategory.congr_hom hm₁ u1.default
            change m ((emptyAugmentation.{u}.map inl).app (op WithInitial.star) u1.default) =
              s.inl u1.default at h1
            rw [u3.uniq x, ← u3.uniq ((emptyAugmentation.{u}.map inl).app (op WithInitial.star) u1.default)]
            exact h1))
      | of m =>
        exact hpo.map ((evaluation _ _).obj (op m))
  have hunit_map : ∀ {A B : SSet.{u}} (k : A ⟶ B),
      letI := augmentedDayConvolution (emptyAugmentation.{u}.obj A) G
      letI := augmentedDayConvolution (emptyAugmentation.{u}.obj B) G
      (augmentedDayConvolution (emptyAugmentation.{u}.obj A) G).unit ≫
          Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ)
            (CategoryTheory.MonoidalCategory.DayConvolution.map (emptyAugmentation.{u}.map k) (𝟙 G)) =
        ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
            (CategoryTheory.Prod.mkHom (emptyAugmentation.{u}.map k) (𝟙 G))) ≫
          (augmentedDayConvolution (emptyAugmentation.{u}.obj B) G).unit := by
    intro A B k
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj A) G
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj B) G
    unfold CategoryTheory.MonoidalCategory.DayConvolution.map
    exact Functor.descOfIsLeftKanExtension_fac _ _ _ _
  have hforget_map : ∀ {A B : SSet.{u}} (k : A ⟶ B),
      letI := augmentedDayConvolution (emptyAugmentation.{u}.obj A) G
      letI := augmentedDayConvolution (emptyAugmentation.{u}.obj B) G
      forgetAugmentation.{u}.map
          (CategoryTheory.MonoidalCategory.DayConvolution.map (emptyAugmentation.{u}.map k) (𝟙 G)) =
        simplicialJoinMap k (𝟙 Y) := by
    intro A B k
    unfold simplicialJoinMap
    rw [emptyAugmentation.{u}.map_id]
    rfl
  -- Descend any pushout cocone on `Xᵢ ⋆ˢ Y` using `augmentedJoinMapOfUnderlying` + `IsLeftKanExtension`.
  let T := CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ
  let descAlpha : (s : PushoutCocone (simplicialJoinMap f (𝟙 Y)) (simplicialJoinMap g (𝟙 Y))) →
      (F₃ ⊠ G ⟶ T ⋙ emptyAugmentation.{u}.obj s.pt) := fun s ↦
    let U₁ := augmentedJoinMapOfUnderlying X₁ Y s.pt s.inl
    let U₂ := augmentedJoinMapOfUnderlying X₂ Y s.pt s.inr
    let H := emptyAugmentation.{u}.obj s.pt
    let α₁ : F₁ ⊠ G ⟶ T ⋙ H :=
      (augmentedDayConvolution F₁ G).unit ≫ Functor.whiskerLeft T U₁
    let α₂ : F₂ ⊠ G ⟶ T ⋙ H :=
      (augmentedDayConvolution F₂ G).unit ≫ Functor.whiskerLeft T U₂
    have hα : ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
          (CategoryTheory.Prod.mkHom (emptyAugmentation.{u}.map f) (𝟙 G))) ≫ α₁ =
        ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
          (CategoryTheory.Prod.mkHom (emptyAugmentation.{u}.map g) (𝟙 G))) ≫ α₂ := by
      have hU : CategoryTheory.MonoidalCategory.DayConvolution.map (emptyAugmentation.{u}.map f) (𝟙 G) ≫ U₁ =
          CategoryTheory.MonoidalCategory.DayConvolution.map (emptyAugmentation.{u}.map g) (𝟙 G) ≫ U₂ := by
        apply augmentedMapToEmptyAugmentation_ext
        rw [Functor.map_comp, Functor.map_comp, forgetAugmentation_augmentedJoinMapOfUnderlying,
          forgetAugmentation_augmentedJoinMapOfUnderlying, hforget_map f, hforget_map g]
        exact s.condition
      dsimp only [α₁, α₂]
      rw [← Category.assoc, ← Category.assoc]
      rw [← hunit_map f, ← hunit_map g, Category.assoc, Category.assoc, ← Functor.whiskerLeft_comp,
        ← Functor.whiskerLeft_comp, hU]
    { app := fun ij ↦ TypeCat.ofHom fun p ↦
        let coc : PushoutCocone ((emptyAugmentation.{u}.map f).app ij.1)
            ((emptyAugmentation.{u}.map g).app ij.1) :=
          PushoutCocone.mk
            (TypeCat.ofHom fun x ↦ α₁.app ij (x, p.2))
            (TypeCat.ofHom fun x ↦ α₂.app ij (x, p.2))
            (by
              apply ConcreteCategory.hom_ext; intro x
              exact congrArg (fun k ↦ k.app ij (x, p.2)) hα)
        ((hpo_eval ij.1).isColimit.desc coc) p.1
      naturality := fun {ij ij'} θ ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨x₃, y⟩
        let coc' : PushoutCocone ((emptyAugmentation.{u}.map f).app ij'.1)
            ((emptyAugmentation.{u}.map g).app ij'.1) :=
          PushoutCocone.mk
            (TypeCat.ofHom fun w ↦ α₁.app ij' (w, G.map θ.2 y))
            (TypeCat.ofHom fun w ↦ α₂.app ij' (w, G.map θ.2 y))
            (by apply ConcreteCategory.hom_ext; intro w
                exact congrArg (fun k ↦ k.app ij' (w, G.map θ.2 y)) hα)
        let coc : PushoutCocone ((emptyAugmentation.{u}.map f).app ij.1)
            ((emptyAugmentation.{u}.map g).app ij.1) :=
          PushoutCocone.mk
            (TypeCat.ofHom fun w ↦ α₁.app ij (w, y))
            (TypeCat.ofHom fun w ↦ α₂.app ij (w, y))
            (by apply ConcreteCategory.hom_ext; intro w
                exact congrArg (fun k ↦ k.app ij (w, y)) hα)
        let lhs : F₃.obj ij.1 ⟶ H.obj (T.obj ij') :=
          TypeCat.ofHom fun z ↦ ((hpo_eval ij'.1).isColimit.desc coc') (F₃.map θ.1 z)
        let rhs : F₃.obj ij.1 ⟶ H.obj (T.obj ij') :=
          TypeCat.ofHom fun z ↦ (T ⋙ H).map θ (((hpo_eval ij.1).isColimit.desc coc) z)
        have heq : lhs = rhs := by
          apply (hpo_eval ij.1).hom_ext
          · apply ConcreteCategory.hom_ext; intro z₁
            dsimp only [lhs, rhs]
            simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
            rw [← NatTrans.naturality_apply (emptyAugmentation.{u}.map inl) θ.1 z₁]
            have h1 := ConcreteCategory.congr_hom
              ((hpo_eval ij'.1).isColimit.fac coc' WalkingSpan.left) (F₁.map θ.1 z₁)
            have h2 := ConcreteCategory.congr_hom
              ((hpo_eval ij.1).isColimit.fac coc WalkingSpan.left) z₁
            change ((hpo_eval ij'.1).cocone.ι.app WalkingSpan.left ≫
              (hpo_eval ij'.1).isColimit.desc coc') (F₁.map θ.1 z₁) =
              (T ⋙ H).map θ (((hpo_eval ij.1).cocone.ι.app WalkingSpan.left ≫
              (hpo_eval ij.1).isColimit.desc coc) z₁)
            rw [h1, h2]
            exact congrArg (fun k ↦ k ((z₁, y) : (F₁ ⊠ G).obj ij)) (α₁.naturality θ)
          · apply ConcreteCategory.hom_ext; intro z₂
            dsimp only [lhs, rhs]
            simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
            rw [← NatTrans.naturality_apply (emptyAugmentation.{u}.map inr) θ.1 z₂]
            have h1 := ConcreteCategory.congr_hom
              ((hpo_eval ij'.1).isColimit.fac coc' WalkingSpan.right) (F₂.map θ.1 z₂)
            have h2 := ConcreteCategory.congr_hom
              ((hpo_eval ij.1).isColimit.fac coc WalkingSpan.right) z₂
            change ((hpo_eval ij'.1).cocone.ι.app WalkingSpan.right ≫
              (hpo_eval ij'.1).isColimit.desc coc') (F₂.map θ.1 z₂) =
              (T ⋙ H).map θ (((hpo_eval ij.1).cocone.ι.app WalkingSpan.right ≫
              (hpo_eval ij.1).isColimit.desc coc) z₂)
            rw [h1, h2]
            exact congrArg (fun k ↦ k ((z₂, y) : (F₂ ⊠ G).obj ij)) (α₂.naturality θ)
        exact ConcreteCategory.congr_hom heq x₃ }
  let descU : (s : PushoutCocone (simplicialJoinMap f (𝟙 Y)) (simplicialJoinMap g (𝟙 Y))) →
      ((augmentedDayConvolution F₃ G).convolution ⟶ emptyAugmentation.{u}.obj s.pt) := fun s ↦
    have : ((augmentedDayConvolution F₃ G).convolution).IsLeftKanExtension
        (augmentedDayConvolution F₃ G).unit :=
      (augmentedDayConvolution F₃ G).isPointwiseLeftKanExtensionUnit.isLeftKanExtension
    Functor.descOfIsLeftKanExtension (augmentedDayConvolution F₃ G).convolution
      (augmentedDayConvolution F₃ G).unit (emptyAugmentation.{u}.obj s.pt) (descAlpha s)
  have halpha_inl : ∀ (s : PushoutCocone (simplicialJoinMap f (𝟙 Y)) (simplicialJoinMap g (𝟙 Y)))
      (ij : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) (x₁ : F₁.obj ij.1) (y : G.obj ij.2),
      (descAlpha s).app ij ((emptyAugmentation.{u}.map inl).app ij.1 x₁, y) =
        ((augmentedDayConvolution F₁ G).unit ≫
          Functor.whiskerLeft T (augmentedJoinMapOfUnderlying X₁ Y s.pt s.inl)).app ij (x₁, y) := by
    intro s ij x₁ y
    exact ConcreteCategory.congr_hom ((hpo_eval ij.1).isColimit.fac _ WalkingSpan.left) x₁
  have halpha_inr : ∀ (s : PushoutCocone (simplicialJoinMap f (𝟙 Y)) (simplicialJoinMap g (𝟙 Y)))
      (ij : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) (x₂ : F₂.obj ij.1) (y : G.obj ij.2),
      (descAlpha s).app ij ((emptyAugmentation.{u}.map inr).app ij.1 x₂, y) =
        ((augmentedDayConvolution F₂ G).unit ≫
          Functor.whiskerLeft T (augmentedJoinMapOfUnderlying X₂ Y s.pt s.inr)).app ij (x₂, y) := by
    intro s ij x₂ y
    exact ConcreteCategory.congr_hom ((hpo_eval ij.1).isColimit.fac _ WalkingSpan.right) x₂
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦ forgetAugmentation.{u}.map (descU s)) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · rw [← hforget_map inl]
    apply (forgetAugmentation.{u}.map_comp _ _).symm.trans
    have hU : CategoryTheory.MonoidalCategory.DayConvolution.map (emptyAugmentation.{u}.map inl) (𝟙 G) ≫
        descU s =
        augmentedJoinMapOfUnderlying X₁ Y s.pt s.inl := by
      have : ((augmentedDayConvolution F₁ G).convolution).IsLeftKanExtension
          (augmentedDayConvolution F₁ G).unit :=
        (augmentedDayConvolution F₁ G).isPointwiseLeftKanExtensionUnit.isLeftKanExtension
      apply Functor.hom_ext_of_isLeftKanExtension (augmentedDayConvolution F₁ G).convolution
        (augmentedDayConvolution F₁ G).unit
      rw [Functor.whiskerLeft_comp, ← Category.assoc,
        hunit_map inl, Category.assoc]
      dsimp only [descU]
      rw [Functor.descOfIsLeftKanExtension_fac]
      apply NatTrans.ext; funext ij; apply ConcreteCategory.hom_ext; intro ⟨x₁, y⟩
      exact halpha_inl s ij x₁ y
    exact (congrArg (forgetAugmentation.{u}.map) hU).trans
      (forgetAugmentation_augmentedJoinMapOfUnderlying X₁ Y s.pt s.inl)
  · rw [← hforget_map inr]
    apply (forgetAugmentation.{u}.map_comp _ _).symm.trans
    have hU : CategoryTheory.MonoidalCategory.DayConvolution.map (emptyAugmentation.{u}.map inr) (𝟙 G) ≫
        descU s =
        augmentedJoinMapOfUnderlying X₂ Y s.pt s.inr := by
      have : ((augmentedDayConvolution F₂ G).convolution).IsLeftKanExtension
          (augmentedDayConvolution F₂ G).unit :=
        (augmentedDayConvolution F₂ G).isPointwiseLeftKanExtensionUnit.isLeftKanExtension
      apply Functor.hom_ext_of_isLeftKanExtension (augmentedDayConvolution F₂ G).convolution
        (augmentedDayConvolution F₂ G).unit
      rw [Functor.whiskerLeft_comp, ← Category.assoc,
        hunit_map inr, Category.assoc]
      dsimp only [descU]
      rw [Functor.descOfIsLeftKanExtension_fac]
      apply NatTrans.ext; funext ij; apply ConcreteCategory.hom_ext; intro ⟨x₂, y⟩
      exact halpha_inr s ij x₂ y
    exact (congrArg (forgetAugmentation.{u}.map) hU).trans
      (forgetAugmentation_augmentedJoinMapOfUnderlying X₂ Y s.pt s.inr)
  · have hM : augmentedJoinMapOfUnderlying X₃ Y s.pt m = descU s := by
      have : ((augmentedDayConvolution F₃ G).convolution).IsLeftKanExtension
          (augmentedDayConvolution F₃ G).unit :=
        (augmentedDayConvolution F₃ G).isPointwiseLeftKanExtensionUnit.isLeftKanExtension
      apply Functor.hom_ext_of_isLeftKanExtension (augmentedDayConvolution F₃ G).convolution
        (augmentedDayConvolution F₃ G).unit
      dsimp only [descU]
      rw [Functor.descOfIsLeftKanExtension_fac]
      apply NatTrans.ext; funext ij; apply ConcreteCategory.hom_ext; intro ⟨x₃, y⟩
      let lhs : F₃.obj ij.1 ⟶ (emptyAugmentation.{u}.obj s.pt).obj (T.obj ij) :=
        TypeCat.ofHom fun z ↦
          ((augmentedDayConvolution F₃ G).unit ≫
            Functor.whiskerLeft T (augmentedJoinMapOfUnderlying X₃ Y s.pt m)).app ij (z, y)
      let rhs : F₃.obj ij.1 ⟶ (emptyAugmentation.{u}.obj s.pt).obj (T.obj ij) :=
        TypeCat.ofHom fun z ↦ (descAlpha s).app ij (z, y)
      have heq : lhs = rhs := by
        apply (hpo_eval ij.1).hom_ext
        · apply ConcreteCategory.hom_ext; intro z₁
          change lhs ((emptyAugmentation.{u}.map inl).app ij.1 z₁) =
            (descAlpha s).app ij ((emptyAugmentation.{u}.map inl).app ij.1 z₁, y)
          rw [halpha_inl s ij z₁ y]
          have hU1 : CategoryTheory.MonoidalCategory.DayConvolution.map
                (emptyAugmentation.{u}.map inl) (𝟙 G) ≫
                augmentedJoinMapOfUnderlying X₃ Y s.pt m =
              augmentedJoinMapOfUnderlying X₁ Y s.pt s.inl := by
            apply augmentedMapToEmptyAugmentation_ext
            rw [Functor.map_comp, forgetAugmentation_augmentedJoinMapOfUnderlying,
              forgetAugmentation_augmentedJoinMapOfUnderlying, hforget_map inl]
            exact hm₁
          have h := congrArg (fun k ↦ k.app ij (z₁, y))
            (show (((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
                (CategoryTheory.Prod.mkHom (emptyAugmentation.{u}.map inl) (𝟙 G))) ≫
                (augmentedDayConvolution F₃ G).unit ≫
                  Functor.whiskerLeft T (augmentedJoinMapOfUnderlying X₃ Y s.pt m)) =
              ((augmentedDayConvolution F₁ G).unit ≫
                Functor.whiskerLeft T (augmentedJoinMapOfUnderlying X₁ Y s.pt s.inl)) by
              rw [← Category.assoc, ← hunit_map inl,
                Category.assoc, ← Functor.whiskerLeft_comp, hU1])
          exact h
        · apply ConcreteCategory.hom_ext; intro z₂
          change lhs ((emptyAugmentation.{u}.map inr).app ij.1 z₂) =
            (descAlpha s).app ij ((emptyAugmentation.{u}.map inr).app ij.1 z₂, y)
          rw [halpha_inr s ij z₂ y]
          have hU2 : CategoryTheory.MonoidalCategory.DayConvolution.map
                (emptyAugmentation.{u}.map inr) (𝟙 G) ≫
                augmentedJoinMapOfUnderlying X₃ Y s.pt m =
              augmentedJoinMapOfUnderlying X₂ Y s.pt s.inr := by
            apply augmentedMapToEmptyAugmentation_ext
            rw [Functor.map_comp, forgetAugmentation_augmentedJoinMapOfUnderlying,
              forgetAugmentation_augmentedJoinMapOfUnderlying, hforget_map inr]
            exact hm₂
          have h := congrArg (fun k ↦ k.app ij (z₂, y))
            (show (((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
                (CategoryTheory.Prod.mkHom (emptyAugmentation.{u}.map inr) (𝟙 G))) ≫
                (augmentedDayConvolution F₃ G).unit ≫
                  Functor.whiskerLeft T (augmentedJoinMapOfUnderlying X₃ Y s.pt m)) =
              ((augmentedDayConvolution F₂ G).unit ≫
                Functor.whiskerLeft T (augmentedJoinMapOfUnderlying X₂ Y s.pt s.inr)) by
              rw [← Category.assoc, ← hunit_map inr,
                Category.assoc, ← Functor.whiskerLeft_comp, hU2])
          exact h
      exact (TypeCat.ofHom_apply _ x₃).symm.trans
        ((ConcreteCategory.congr_hom heq x₃).trans (TypeCat.ofHom_apply _ x₃))
    rw [← forgetAugmentation_augmentedJoinMapOfUnderlying X₃ Y s.pt m, hM]

/-! ### Block 2B: Stage 1 (`K_n ↪ M_n`) via inner-horn simplex attachments -/

/-- Attaching a single non-degenerate simplex `σ` along an inner horn `Λ[d+2, k]` extends any
map into a quasicategory `A`. -/
private lemma extend_subcomplex_along_inner_simplex
    {X A : SSet.{u}} [SSet.Quasicategory A]
    (S : X.Subcomplex) {d : ℕ} (σ : X _⦋d + 2⦌) (k : Fin (d + 3))
    (hk0 : 0 < k) (hk1 : k < Fin.last (d + 2))
    (hmono : ∀ (U : SimplexCategoryᵒᵖ), Function.Injective ((SSet.yonedaEquiv.symm σ).app U))
    (hinter : ∀ (U : SimplexCategoryᵒᵖ) (x : (Δ[d + 2] : SSet.{u}).obj U),
      (SSet.yonedaEquiv.symm σ).app U x ∈ S.obj U ↔ x ∈ (SSet.horn (d + 2) k).obj U)
    (f : (S : SSet.{u}) ⟶ A) :
    ∃ g : ((S ⊔ SSet.Subcomplex.ofSimplex σ : X.Subcomplex) : SSet.{u}) ⟶ A,
      SSet.Subcomplex.homOfLE le_sup_left ≫ g = f := by
  let φ : (Δ[d + 2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm σ
  -- Build the isomorphism `e : Δ[d + 2] ≅ ofSimplex σ`.
  have hrange : SSet.Subcomplex.range φ = SSet.Subcomplex.ofSimplex σ := by
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv.apply_symm_apply]
  have hmem : ∀ (U : SimplexCategoryᵒᵖ) (x : (Δ[d + 2] : SSet.{u}).obj U),
      φ.app U x ∈ (SSet.Subcomplex.ofSimplex σ).obj U := by
    intro U x
    rw [← hrange]
    exact ⟨x, rfl⟩
  have hsurj : ∀ (U : SimplexCategoryᵒᵖ) (y : (SSet.Subcomplex.ofSimplex σ).obj U),
      ∃ x : (Δ[d + 2] : SSet.{u}).obj U, φ.app U x = y.1 := by
    intro U ⟨y, hy⟩
    rw [← hrange] at hy
    exact hy
  let toOfSimplex : (Δ[d + 2] : SSet.{u}) ⟶ (SSet.Subcomplex.ofSimplex σ : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨φ.app U x, hmem U x⟩
      naturality := fun {U V} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (φ.naturality θ) x }
  have hbij : ∀ (U : SimplexCategoryᵒᵖ), Function.Bijective (toOfSimplex.app U) := by
    intro U
    refine ⟨fun x₁ x₂ h ↦ hmono U (congrArg Subtype.val h), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj U y
    exact ⟨x, Subtype.ext hx⟩
  have : ∀ (U : SimplexCategoryᵒᵖ), IsIso (toOfSimplex.app U) :=
    fun U ↦ (isIso_iff_bijective (toOfSimplex.app U)).2 (hbij U)
  have : IsIso toOfSimplex := NatIso.isIso_of_isIso_app toOfSimplex
  let e : (Δ[d + 2] : SSet.{u}) ≅ (SSet.Subcomplex.ofSimplex σ : SSet.{u}) := asIso toOfSimplex
  -- Build the horn map `Λ[d+2, k] ⟶ S ⟶ A` and fill it in the quasicategory `A`.
  let hornToS : (SSet.horn (d + 2) k : SSet.{u}) ⟶ (S : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨φ.app U x.1, (hinter U x.1).2 x.2⟩
      naturality := fun {U V} θ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (φ.naturality θ) x.1 }
  obtain ⟨u, hu⟩ := SSet.Quasicategory.hornFilling hk0 hk1 (hornToS ≫ f)
  -- Glue `f : S ⟶ A` and `e.inv ≫ u : ofSimplex σ ⟶ A` via `SSet.Subcomplex.BicartSq`.
  let sq : SSet.Subcomplex.BicartSq
      (S ⊓ SSet.Subcomplex.ofSimplex σ) S (SSet.Subcomplex.ofSimplex σ)
      (S ⊔ SSet.Subcomplex.ofSimplex σ) :=
    { sup_eq := rfl
      inf_eq := rfl }
  have hcompat : SSet.Subcomplex.homOfLE sq.le₁₂ ≫ f =
      SSet.Subcomplex.homOfLE sq.le₁₃ ≫ (e.inv ≫ u) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨y, hy⟩
    have hyS : y ∈ S.obj U := hy.1
    have hyσ : y ∈ (SSet.Subcomplex.ofSimplex σ).obj U := hy.2
    obtain ⟨x, hx⟩ := hsurj U ⟨y, hyσ⟩
    have hxHorn : x ∈ (SSet.horn (d + 2) k).obj U := (hinter U x).1 (hx.symm ▸ hyS)
    have heinv : e.inv.app U ⟨y, hyσ⟩ = x := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id U) x
      have h2 : e.hom.app U x = ⟨y, hyσ⟩ := Subtype.ext hx
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, h2, NatTrans.id_app,
        types_id_apply] using h1
    have huApp := ConcreteCategory.congr_hom (NatTrans.congr_app hu U) ⟨x, hxHorn⟩
    change f.app U ⟨y, hyS⟩ = u.app U (e.inv.app U ⟨y, hyσ⟩)
    rw [heinv]
    refine Eq.trans ?_ huApp
    change f.app U ⟨y, hyS⟩ = f.app U ⟨φ.app U x, _⟩
    congr 1; apply Subtype.ext; exact hx.symm
  let coc : PushoutCocone (SSet.Subcomplex.homOfLE sq.le₁₂) (SSet.Subcomplex.homOfLE sq.le₁₃) :=
    PushoutCocone.mk f (e.inv ≫ u) hcompat
  refine ⟨sq.isPushout.isColimit.desc coc, sq.isPushout.isColimit.fac coc WalkingSpan.left⟩

/-- The set of vertices `(a, b) ∈ Fin 2 × Fin (n + 3)` hit by a simplex `x` of `Δ[1] ⊗ Δ[n + 2]`. -/
private def prodVertexSet {n : ℕ} {U : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj U) : Set (Fin 2 × Fin (n + 3)) :=
  Set.range (fun i ↦ (SSet.stdSimplex.objEquiv x.1 i, SSet.stdSimplex.objEquiv x.2 i))

private lemma prodVertexSet_map {n : ℕ} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (x : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj U) :
    prodVertexSet (((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).map θ x) ⊆ prodVertexSet x := by
  rintro p ⟨i, rfl⟩
  exact ⟨θ.unop.toOrderHom i, rfl⟩

private lemma prodSimplex_injective_of_strictMono {n d : ℕ}
    (σ : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋d⦌)
    (hσ : StrictMono (fun j : Fin (d + 1) ↦
      (SSet.stdSimplex.objEquiv σ.1 j, SSet.stdSimplex.objEquiv σ.2 j)))
    (U : SimplexCategoryᵒᵖ) :
    Function.Injective ((SSet.yonedaEquiv.symm σ).app U) := by
  intro x y hxy
  apply SSet.stdSimplex.ext; intro i
  have h1 := congrArg (fun p ↦ SSet.stdSimplex.objEquiv p.1 i) hxy
  have h2 := congrArg (fun p ↦ SSet.stdSimplex.objEquiv p.2 i) hxy
  exact hσ.injective (Prod.ext h1 h2)

private lemma mem_ofSimplex_iff_prodVertexSet_subset {n d : ℕ}
    (σ : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋d⦌)
    (hσ : StrictMono (fun j : Fin (d + 1) ↦
      (SSet.stdSimplex.objEquiv σ.1 j, SSet.stdSimplex.objEquiv σ.2 j)))
    {U : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj U) :
    x ∈ (SSet.Subcomplex.ofSimplex σ).obj U ↔
      prodVertexSet x ⊆ Set.range (fun j : Fin (d + 1) ↦
        (SSet.stdSimplex.objEquiv σ.1 j, SSet.stdSimplex.objEquiv σ.2 j)) := by
  have hrange : SSet.Subcomplex.range (SSet.yonedaEquiv.symm σ) = SSet.Subcomplex.ofSimplex σ := by
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv.apply_symm_apply]
  rw [← hrange]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := hx
    rintro p ⟨i, rfl⟩
    exact ⟨(SSet.stdSimplex.objEquiv y).toOrderHom i, rfl⟩
  · intro hsub
    have hex : ∀ i : Fin ((unop U).len + 1), ∃ j : Fin (d + 1),
        (SSet.stdSimplex.objEquiv σ.1 j, SSet.stdSimplex.objEquiv σ.2 j) =
          (SSet.stdSimplex.objEquiv x.1 i, SSet.stdSimplex.objEquiv x.2 i) :=
      fun i ↦ hsub ⟨i, rfl⟩
    choose f hf using hex
    have hmono : Monotone f := by
      intro i₁ i₂ hle
      have hprod : (SSet.stdSimplex.objEquiv σ.1 (f i₁), SSet.stdSimplex.objEquiv σ.2 (f i₁)) ≤
          (SSet.stdSimplex.objEquiv σ.1 (f i₂), SSet.stdSimplex.objEquiv σ.2 (f i₂)) := by
        rw [hf i₁, hf i₂]
        exact ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hle,
               (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hle⟩
      exact hσ.le_iff_le.mp hprod
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨f, hmono⟩), ?_⟩
    apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i
    · exact congrArg Prod.fst (hf i)
    · exact congrArg Prod.snd (hf i)

private lemma mem_horn_iff_prodVertexSet {n d : ℕ}
    (σ : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋d⦌)
    (hσ : StrictMono (fun j : Fin (d + 1) ↦
      (SSet.stdSimplex.objEquiv σ.1 j, SSet.stdSimplex.objEquiv σ.2 j)))
    (k : Fin (d + 1)) {U : SimplexCategoryᵒᵖ} (x : (Δ[d] : SSet.{u}).obj U) :
    x ∈ (SSet.horn d k).obj U ↔
      ∃ j : Fin (d + 1), j ≠ k ∧
        (SSet.stdSimplex.objEquiv σ.1 j, SSet.stdSimplex.objEquiv σ.2 j) ∉
          prodVertexSet ((SSet.yonedaEquiv.symm σ).app U x) := by
  rw [SSet.mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨j, hjk, hj⟩
    refine ⟨j, hjk, ?_⟩
    rintro ⟨i, hi⟩
    exact hj ⟨i, hσ.injective hi⟩
  · rintro ⟨j, hjk, hj⟩
    refine ⟨j, hjk, ?_⟩
    rintro ⟨i, hi⟩
    exact hj ⟨i, by rw [← hi]; rfl⟩

/-- The subcomplex `K_n = (Δ[1] ⊗ Λ[n+2, 0]) ∪ ({0} ⊗ Δ[n+2])` of `Δ[1] ⊗ Δ[n+2]`. -/
private def arrowDomHornSubcomplex (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).Subcomplex where
  obj U := {x | (∀ i, SSet.stdSimplex.objEquiv x.1 i = 0) ∨
    (∃ j : Fin (n + 3), j ≠ 0 ∧ ∀ i, SSet.stdSimplex.objEquiv x.2 i ≠ j)}
  map {U V} θ x hx := by
    rcases hx with h0 | ⟨j, hj0, hj⟩
    · exact Or.inl (fun i ↦ h0 (θ.unop.toOrderHom i))
    · exact Or.inr ⟨j, hj0, fun i ↦ hj (θ.unop.toOrderHom i)⟩

/-- The intermediate subcomplex `M_n = K_n ∪ { σ | (1, 1) ∉ verts σ }` of `Δ[1] ⊗ Δ[n+2]`. -/
private def arrowDomMidSubcomplex (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).Subcomplex where
  obj U := {x | x ∈ (arrowDomHornSubcomplex.{u} n).obj U ∨
    ((1 : Fin 2), (1 : Fin (n + 3))) ∉ prodVertexSet x}
  map {U V} θ x hx := by
    rcases hx with hK | h11
    · exact Or.inl ((arrowDomHornSubcomplex.{u} n).map θ hK)
    · exact Or.inr (fun hmem ↦ h11 (prodVertexSet_map θ x hmem))

/-- Stage-1 simplex `τ_{m, 0}` of dimension `n + 2` (for `2 ≤ m ≤ n + 2`):
vertices `(0,1), ..., (0,m), (1,m), ..., (1,n+2)`. -/
private def stage1Tau0 (n m : ℕ) (_hm2 : 2 ≤ m) (hmn : m ≤ n + 2) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋n + 2⦌ :=
  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j : Fin (n + 3) ↦ if j.val < m then 0 else 1,
       fun i j hij ↦ by
        dsimp only
        split_ifs with h1 h2 h2 <;> first | exact le_rfl | decide | omega⟩),
   SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j : Fin (n + 3) ↦
        if h : j.val < m then ⟨j.val + 1, by change j.val + 1 < n + 3; omega⟩ else j,
       fun i j hij ↦ by
        dsimp only
        split_ifs with h1 h2 h2 <;> exact Fin.mk_le_mk.mpr (by omega)⟩))

/-- Stage-1 simplex `τ_{m, 1}` of dimension `n + 3` (for `2 ≤ m ≤ n + 2`):
vertices `(0,0), (0,1), ..., (0,m), (1,m), ..., (1,n+2)`. -/
private def stage1Tau1 (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 2) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋n + 3⦌ :=
  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j : Fin (n + 4) ↦ if j.val ≤ m then 0 else 1,
       fun i j hij ↦ by
        dsimp only
        split_ifs with h1 h2 h2 <;> first | exact le_rfl | decide | omega⟩),
   SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j : Fin (n + 4) ↦
        if h : j.val ≤ m then ⟨j.val, by change j.val < n + 3; omega⟩
        else ⟨j.val - 1, by change j.val - 1 < n + 3; omega⟩,
       fun i j hij ↦ by
        dsimp only
        split_ifs with h1 h2 h2 <;> exact Fin.mk_le_mk.mpr (by omega)⟩))

private lemma stage1Tau0_fst (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 2) (j : Fin (n + 3)) :
    SSet.stdSimplex.objEquiv (stage1Tau0.{u} n m hm2 hmn).1 j =
      if j.val < m then (0 : Fin 2) else 1 := rfl

private lemma stage1Tau0_snd_val (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 2) (j : Fin (n + 3)) :
    (SSet.stdSimplex.objEquiv (stage1Tau0.{u} n m hm2 hmn).2 j).val =
      if j.val < m then j.val + 1 else j.val := by
  simp only [stage1Tau0, Equiv.apply_symm_apply]
  change (if h : j.val < m then (⟨j.val + 1, _⟩ : Fin (n + 3)) else j).val = _
  split_ifs <;> rfl

private lemma stage1Tau1_fst (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 2) (j : Fin (n + 4)) :
    SSet.stdSimplex.objEquiv (stage1Tau1.{u} n m hm2 hmn).1 j =
      if j.val ≤ m then (0 : Fin 2) else 1 := rfl

private lemma stage1Tau1_snd_val (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 2) (j : Fin (n + 4)) :
    (SSet.stdSimplex.objEquiv (stage1Tau1.{u} n m hm2 hmn).2 j).val =
      if j.val ≤ m then j.val else j.val - 1 := by
  simp only [stage1Tau1, Equiv.apply_symm_apply]
  change (if h : j.val ≤ m then (⟨j.val, _⟩ : Fin (n + 3)) else ⟨j.val - 1, _⟩).val = _
  split_ifs <;> rfl

private lemma stage1Tau0_strictMono (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 2) :
    StrictMono (fun j : Fin (n + 3) ↦
      (SSet.stdSimplex.objEquiv (stage1Tau0.{u} n m hm2 hmn).1 j,
       SSet.stdSimplex.objEquiv (stage1Tau0.{u} n m hm2 hmn).2 j)) := by
  intro i j hij
  have hf1 := stage1Tau0_fst.{u} n m hm2 hmn i
  have hf2 := stage1Tau0_fst.{u} n m hm2 hmn j
  have hs1 := stage1Tau0_snd_val.{u} n m hm2 hmn i
  have hs2 := stage1Tau0_snd_val.{u} n m hm2 hmn j
  rw [Prod.lt_iff]; dsimp only
  rw [hf1, hf2, Fin.lt_def, Fin.le_def, Fin.le_def, Fin.lt_def, hs1, hs2]
  split_ifs with h1 h2 h2
  · exact Or.inr ⟨le_rfl, by omega⟩
  · exact Or.inl ⟨by decide, by omega⟩
  · omega
  · exact Or.inr ⟨le_rfl, hij⟩

private lemma stage1Tau1_strictMono (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 2) :
    StrictMono (fun j : Fin (n + 4) ↦
      (SSet.stdSimplex.objEquiv (stage1Tau1.{u} n m hm2 hmn).1 j,
       SSet.stdSimplex.objEquiv (stage1Tau1.{u} n m hm2 hmn).2 j)) := by
  intro i j hij
  have hf1 := stage1Tau1_fst.{u} n m hm2 hmn i
  have hf2 := stage1Tau1_fst.{u} n m hm2 hmn j
  have hs1 := stage1Tau1_snd_val.{u} n m hm2 hmn i
  have hs2 := stage1Tau1_snd_val.{u} n m hm2 hmn j
  rw [Prod.lt_iff]; dsimp only
  rw [hf1, hf2, Fin.lt_def, Fin.le_def, Fin.le_def, Fin.lt_def, hs1, hs2]
  split_ifs with h1 h2 h2
  · exact Or.inr ⟨le_rfl, by omega⟩
  · exact Or.inl ⟨by decide, by omega⟩
  · omega
  · exact Or.inr ⟨le_rfl, by omega⟩

/-- Filtration `F_r` (`0 ≤ r ≤ n + 1`) from `K_n` (`r = 0`) to `M_n` (`r = n + 1`):
`x ∈ F_r` iff `x ∈ K_n` or `∃ m, n + 3 - r ≤ m ≤ n + 2` and `x ∈ ofSimplex τ_{m, 1}`. -/
private def stage1Filt (n r : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).Subcomplex where
  obj U := {x | x ∈ (arrowDomHornSubcomplex.{u} n).obj U ∨
    ∃ m : ℕ, ∃ (hm2 : 2 ≤ m) (hmn : m ≤ n + 2),
      n + 3 - r ≤ m ∧ x ∈ (SSet.Subcomplex.ofSimplex (stage1Tau1.{u} n m hm2 hmn)).obj U}
  map {U V} θ x hx := by
    rcases hx with hK | ⟨m, hm2, hmn, hmr, hx⟩
    · exact Or.inl ((arrowDomHornSubcomplex.{u} n).map θ hK)
    · exact Or.inr ⟨m, hm2, hmn, hmr, (SSet.Subcomplex.ofSimplex _).map θ hx⟩

/-- Extending a map from `K_n` to `M_n` inside any quasicategory `A` via `2(n + 1)` inner-horn
attachments. -/
private lemma extend_arrowDomHorn_to_mid {A : SSet.{u}} [SSet.Quasicategory A] (n : ℕ)
    (f : (arrowDomHornSubcomplex.{u} n : SSet.{u}) ⟶ A) :
    ∃ hM : (arrowDomMidSubcomplex.{u} n : SSet.{u}) ⟶ A,
      SSet.Subcomplex.homOfLE (show arrowDomHornSubcomplex.{u} n ≤ arrowDomMidSubcomplex.{u} n
        from fun _ _ hx ↦ Or.inl hx) ≫ hM = f := by
  -- First prove by induction on `r ≤ n + 1` that `f` extends to `stage1Filt n r`.
  have hrec : ∀ r ≤ n + 1,
      ∃ g : (stage1Filt.{u} n r : SSet.{u}) ⟶ A,
        SSet.Subcomplex.homOfLE (show arrowDomHornSubcomplex.{u} n ≤ stage1Filt.{u} n r
          from fun _ _ hx ↦ Or.inl hx) ≫ g = f := by
    intro r
    induction r with
    | zero =>
      intro _
      have hLe : stage1Filt.{u} n 0 ≤ arrowDomHornSubcomplex.{u} n := by
        intro U x hx
        rcases hx with hK | ⟨m, _, hmn, hmr, _⟩
        · exact hK
        · omega
      refine ⟨SSet.Subcomplex.homOfLE hLe ≫ f, ?_⟩
      rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp, SSet.Subcomplex.homOfLE_refl,
        Category.id_comp]
    | succ r ih =>
      intro hr
      obtain ⟨gPrev, hgPrev⟩ := ih (Nat.le_of_succ_le hr)
      let m : ℕ := n + 2 - r
      have hm2 : 2 ≤ m := by omega
      have hmn : m ≤ n + 2 := by omega
      let τ0 := stage1Tau0.{u} n m hm2 hmn
      let τ1 := stage1Tau1.{u} n m hm2 hmn
      -- Step A: attach `τ0` along the inner horn `Λ[n+2, m-1]` to `stage1Filt n r`.
      let k0 : Fin (n + 3) := ⟨m - 1, by omega⟩
      have hk0_pos : 0 < k0 := by rw [Fin.lt_def, Fin.val_zero]; dsimp [k0]; omega
      have hk0_lt : k0 < Fin.last (n + 2) := by rw [Fin.lt_def, Fin.val_last]; dsimp [k0]; omega
      have hinter0 : ∀ (U : SimplexCategoryᵒᵖ) (x : (Δ[n + 2] : SSet.{u}).obj U),
          (SSet.yonedaEquiv.symm τ0).app U x ∈ (stage1Filt.{u} n r).obj U ↔
            x ∈ (SSet.horn (n + 2) k0).obj U := by
        intro U x
        rw [mem_horn_iff_prodVertexSet τ0 (stage1Tau0_strictMono.{u} n m hm2 hmn) k0 x]
        let y := (SSet.yonedaEquiv.symm τ0).app U x
        have hverts_sub : prodVertexSet y ⊆ Set.range (fun j : Fin (n + 3) ↦
            (SSet.stdSimplex.objEquiv τ0.1 j, SSet.stdSimplex.objEquiv τ0.2 j)) :=
          (mem_ofSimplex_iff_prodVertexSet_subset τ0
            (stage1Tau0_strictMono.{u} n m hm2 hmn) y).mp
            (by
              have hr0 : SSet.Subcomplex.range (SSet.yonedaEquiv.symm τ0) =
                  SSet.Subcomplex.ofSimplex τ0 := by
                rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv.apply_symm_apply]
              rw [← hr0]; exact ⟨x, rfl⟩)
        constructor
        · intro hy
          by_contra hall
          push Not at hall
          -- Every vertex of `τ0` except possibly `k0 = (0, m)` lies in `prodVertexSet y`.
          have h1m : ((1 : Fin 2), (⟨m, by omega⟩ : Fin (n + 3))) ∈ prodVertexSet y := by
            have hne : (⟨m, by omega⟩ : Fin (n + 3)) ≠ k0 := by
              intro h; have := congrArg Fin.val h; dsimp [k0] at this; omega
            have hm_mem := hall ⟨m, by omega⟩ hne
            have heq : (SSet.stdSimplex.objEquiv τ0.1 ⟨m, by change m < n + 3; omega⟩,
                SSet.stdSimplex.objEquiv τ0.2 ⟨m, by change m < n + 3; omega⟩) =
                ((1 : Fin 2), (⟨m, by omega⟩ : Fin (n + 3))) :=
              Prod.ext (by rw [stage1Tau0_fst]; simp) (Fin.ext (by rw [stage1Tau0_snd_val]; simp))
            exact heq ▸ hm_mem
          rcases hy with (h0 | ⟨j, hj0, hj⟩) | ⟨m', hm'2, hm'n, hm'r, hy'⟩
          · obtain ⟨i, hi⟩ := h1m
            have h1 := congrArg Prod.fst hi
            dsimp only at h1
            rw [h0 i] at h1
            exact absurd h1 (by decide)
          · -- `j ≠ 0` is hit by `τ0` at index `j - 1` (if `j < m`) or `j` (if `j ≥ m`), both `≠ k0`!
            by_cases hjm : j.val < m
            · let idx : Fin (n + 3) := ⟨j.val - 1, by omega⟩
              have hne : idx ≠ k0 := by
                intro h; have := congrArg Fin.val h; dsimp [idx, k0] at this; omega
              obtain ⟨i, hi⟩ := hall idx hne
              have h2 := congrArg Prod.snd hi
              have hval : SSet.stdSimplex.objEquiv τ0.2 idx = j := by
                apply Fin.ext; rw [stage1Tau0_snd_val]
                have hlt : idx.val < m := by dsimp [idx]; omega
                simp only [hlt, ↓reduceIte]; dsimp [idx]; have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega
              rw [hval] at h2
              exact hj i h2
            · have hne : j ≠ k0 := by
                intro h; have := congrArg Fin.val h; dsimp [k0] at this; omega
              obtain ⟨i, hi⟩ := hall j hne
              have h2 := congrArg Prod.snd hi
              have hval : SSet.stdSimplex.objEquiv τ0.2 j = j := by
                apply Fin.ext; rw [stage1Tau0_snd_val]
                simp only [hjm, ↓reduceIte]
              rw [hval] at h2
              exact hj i h2
          · -- `(1, m) ∈ prodVertexSet y ⊆ range τ_{m', 1}` contradicts `m' ≥ n + 3 - r = m + 1 > m`.
            rw [mem_ofSimplex_iff_prodVertexSet_subset _
              (stage1Tau1_strictMono.{u} n m' hm'2 hm'n)] at hy'
            obtain ⟨j, hj⟩ := hy' h1m
            have h1 := congrArg Prod.fst hj
            have h2 := congrArg Prod.snd hj
            dsimp only at h1 h2
            rw [stage1Tau1_fst] at h1
            have hjgt : ¬(j.val ≤ m') := by
              intro hle; simp only [hle, ↓reduceIte] at h1; exact absurd h1 (by decide)
            have hval := congrArg Fin.val h2
            rw [stage1Tau1_snd_val] at hval
            simp only [hjgt, ↓reduceIte] at hval
            omega
        · rintro ⟨j, hjk, hjnot⟩
          by_cases hjm : j.val = m
          · -- `y` omits `(1, m)`: either `m = n + 2` (so `y ∈ K_n` via `{0} ⊗ Δ[n+2]`) or
            -- `m < n + 2` (so `y ∈ ofSimplex τ_{m+1, 1} ⊆ stage1Filt n r`).
            by_cases hmtop : m = n + 2
            · left; left; intro i
              obtain ⟨idx, hidx⟩ := hverts_sub ⟨i, rfl⟩
              have h1 := congrArg Prod.fst hidx
              dsimp only at h1
              have hne : idx ≠ j := fun h ↦ hjnot ⟨i, (h ▸ hidx).symm⟩
              have hlt : idx.val < m := by
                have : idx.val ≠ j.val := fun h ↦ hne (Fin.ext h)
                omega
              rw [stage1Tau0_fst] at h1
              simp only [hlt, ↓reduceIte] at h1
              exact h1.symm
            · right
              refine ⟨m + 1, by omega, by omega, by omega, ?_⟩
              rw [mem_ofSimplex_iff_prodVertexSet_subset _
                (stage1Tau1_strictMono.{u} n (m + 1) (by omega) (by omega))]
              rintro p ⟨i, rfl⟩
              obtain ⟨idx, hidx⟩ := hverts_sub ⟨i, rfl⟩
              have hne : idx ≠ j := fun h ↦ hjnot ⟨i, (h ▸ hidx).symm⟩
              have hne_val : idx.val ≠ m := by
                intro h; apply hne; apply Fin.ext; omega
              rw [← hidx]
              by_cases hlt : idx.val < m
              · refine ⟨⟨idx.val + 1, by omega⟩, Prod.ext ?_ ?_⟩
                · dsimp only; rw [stage1Tau1_fst, stage1Tau0_fst]
                  simp only [show idx.val + 1 ≤ m + 1 by omega, hlt, ↓reduceIte]
                · apply Fin.ext
                  dsimp only; rw [stage1Tau1_snd_val, stage1Tau0_snd_val]
                  simp only [show idx.val + 1 ≤ m + 1 by omega, hlt, ↓reduceIte]
              · refine ⟨⟨idx.val + 1, by omega⟩, Prod.ext ?_ ?_⟩
                · dsimp only; rw [stage1Tau1_fst, stage1Tau0_fst]
                  simp only [show ¬(idx.val + 1 ≤ m + 1) by omega, hlt, ↓reduceIte]
                · apply Fin.ext
                  dsimp only; rw [stage1Tau1_snd_val, stage1Tau0_snd_val]
                  simp only [show ¬(idx.val + 1 ≤ m + 1) by omega, hlt, ↓reduceIte]; omega
          · -- `j ≠ m - 1` and `j ≠ m`, so the second coordinate `b := τ0.2 j` (`b ≠ 0`) is hit ONLY at `j`!
            left; right
            refine ⟨SSet.stdSimplex.objEquiv τ0.2 j, ?_, ?_⟩
            · intro hb0
              have hval := congrArg Fin.val hb0
              rw [stage1Tau0_snd_val, Fin.val_zero] at hval
              by_cases hlt : j.val < m
              · simp only [hlt, ↓reduceIte] at hval; omega
              · simp only [hlt, ↓reduceIte] at hval; omega
            · intro i hi
              obtain ⟨idx, hidx⟩ := hverts_sub ⟨i, rfl⟩
              have h2 := congrArg Prod.snd hidx
              dsimp only at h2
              rw [hi] at h2
              have hidx_eq : idx = j := by
                have hval := congrArg Fin.val h2
                rw [stage1Tau0_snd_val, stage1Tau0_snd_val] at hval
                have hjk_val : j.val ≠ m - 1 := fun h ↦ hjk (Fin.ext h)
                apply Fin.ext
                split_ifs at hval <;> omega
              exact hjnot ⟨i, (hidx_eq ▸ hidx).symm⟩
      obtain ⟨gHalf, hgHalf⟩ := extend_subcomplex_along_inner_simplex (stage1Filt.{u} n r)
        τ0 k0 hk0_pos hk0_lt (prodSimplex_injective_of_strictMono τ0 (stage1Tau0_strictMono.{u} n m hm2 hmn))
        hinter0 gPrev
      -- Step B: attach `τ1` along the inner horn `Λ[n+3, m]` to `stage1Filt n r ⊔ ofSimplex τ0`.
      let k1 : Fin (n + 4) := ⟨m, by omega⟩
      have hk1_pos : 0 < k1 := by rw [Fin.lt_def, Fin.val_zero]; dsimp [k1]; omega
      have hk1_lt : k1 < Fin.last (n + 3) := by rw [Fin.lt_def, Fin.val_last]; dsimp [k1]; omega
      have hinter1 : ∀ (U : SimplexCategoryᵒᵖ) (x : (Δ[n + 3] : SSet.{u}).obj U),
          (SSet.yonedaEquiv.symm τ1).app U x ∈
            ((stage1Filt.{u} n r ⊔ SSet.Subcomplex.ofSimplex τ0 : _).obj U) ↔
            x ∈ (SSet.horn (n + 3) k1).obj U := by
        intro U x
        rw [mem_horn_iff_prodVertexSet τ1 (stage1Tau1_strictMono.{u} n m hm2 hmn) k1 x]
        let y := (SSet.yonedaEquiv.symm τ1).app U x
        have hverts_sub : prodVertexSet y ⊆ Set.range (fun j : Fin (n + 4) ↦
            (SSet.stdSimplex.objEquiv τ1.1 j, SSet.stdSimplex.objEquiv τ1.2 j)) :=
          (mem_ofSimplex_iff_prodVertexSet_subset τ1
            (stage1Tau1_strictMono.{u} n m hm2 hmn) y).mp
            (by
              have hr1 : SSet.Subcomplex.range (SSet.yonedaEquiv.symm τ1) =
                  SSet.Subcomplex.ofSimplex τ1 := by
                rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv.apply_symm_apply]
              rw [← hr1]; exact ⟨x, rfl⟩)
        constructor
        · intro hy
          by_contra hall
          push Not at hall
          have h00 : ((0 : Fin 2), (0 : Fin (n + 3))) ∈ prodVertexSet y := by
            have hne : (0 : Fin (n + 4)) ≠ k1 := by
              intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
            have h0m := hall 0 hne
            have heq : (SSet.stdSimplex.objEquiv τ1.1 0, SSet.stdSimplex.objEquiv τ1.2 0) =
                ((0 : Fin 2), (0 : Fin (n + 3))) :=
              Prod.ext (by rw [stage1Tau1_fst]; simp) (Fin.ext (by rw [stage1Tau1_snd_val]; simp))
            exact heq ▸ h0m
          have h1m : ((1 : Fin 2), (⟨m, by omega⟩ : Fin (n + 3))) ∈ prodVertexSet y := by
            have hne : (⟨m + 1, by omega⟩ : Fin (n + 4)) ≠ k1 := by
              intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
            have hm_mem := hall ⟨m + 1, by omega⟩ hne
            have heq : (SSet.stdSimplex.objEquiv τ1.1 ⟨m + 1, by change m + 1 < n + 4; omega⟩,
                SSet.stdSimplex.objEquiv τ1.2 ⟨m + 1, by change m + 1 < n + 4; omega⟩) =
                ((1 : Fin 2), (⟨m, by omega⟩ : Fin (n + 3))) :=
              Prod.ext (by rw [stage1Tau1_fst]; simp) (Fin.ext (by rw [stage1Tau1_snd_val]; simp))
            exact heq ▸ hm_mem
          rcases hy with ((h0 | ⟨j, hj0, hj⟩) | ⟨m', hm'2, hm'n, hm'r, hy'⟩) | hy0
          · obtain ⟨i, hi⟩ := h1m
            have h1 := congrArg Prod.fst hi
            dsimp only at h1
            rw [h0 i] at h1
            exact absurd h1 (by decide)
          · by_cases hjm : j.val < m
            · let idx : Fin (n + 4) := ⟨j.val, by omega⟩
              have hne : idx ≠ k1 := by
                intro h; have := congrArg Fin.val h; dsimp [idx, k1] at this; omega
              obtain ⟨i, hi⟩ := hall idx hne
              have h2 := congrArg Prod.snd hi
              have hval : SSet.stdSimplex.objEquiv τ1.2 idx = j := by
                apply Fin.ext; rw [stage1Tau1_snd_val]
                simp only [show idx.val ≤ m by dsimp [idx]; omega, ↓reduceIte]
                rfl
              rw [hval] at h2
              exact hj i h2
            · let idx : Fin (n + 4) := ⟨j.val + 1, by omega⟩
              have hne : idx ≠ k1 := by
                intro h; have := congrArg Fin.val h; dsimp [idx, k1] at this; omega
              obtain ⟨i, hi⟩ := hall idx hne
              have h2 := congrArg Prod.snd hi
              have hval : SSet.stdSimplex.objEquiv τ1.2 idx = j := by
                apply Fin.ext; rw [stage1Tau1_snd_val]
                simp only [show ¬(idx.val ≤ m) by dsimp [idx]; omega, ↓reduceIte]; rfl
              rw [hval] at h2
              exact hj i h2
          · rw [mem_ofSimplex_iff_prodVertexSet_subset _
              (stage1Tau1_strictMono.{u} n m' hm'2 hm'n)] at hy'
            obtain ⟨j, hj⟩ := hy' h1m
            have h1 := congrArg Prod.fst hj
            have h2 := congrArg Prod.snd hj
            dsimp only at h1 h2
            rw [stage1Tau1_fst] at h1
            have hjgt : ¬(j.val ≤ m') := by
              intro hle; simp only [hle, ↓reduceIte] at h1; exact absurd h1 (by decide)
            have hval := congrArg Fin.val h2
            rw [stage1Tau1_snd_val] at hval
            simp only [hjgt, ↓reduceIte] at hval
            omega
          · rw [mem_ofSimplex_iff_prodVertexSet_subset τ0
              (stage1Tau0_strictMono.{u} n m hm2 hmn)] at hy0
            obtain ⟨j, hj⟩ := hy0 h00
            have h2 := congrArg Prod.snd hj
            dsimp only at h2
            have hval := congrArg Fin.val h2
            rw [stage1Tau0_snd_val, Fin.val_zero] at hval
            by_cases hlt : j.val < m
            · simp only [hlt, ↓reduceIte] at hval; omega
            · simp only [hlt, ↓reduceIte] at hval; omega
        · rintro ⟨j, hjk, hjnot⟩
          by_cases hj0 : j.val = 0
          · -- `y` omits `(0, 0)`, so `y ∈ ofSimplex τ0`!
            right
            rw [mem_ofSimplex_iff_prodVertexSet_subset τ0 (stage1Tau0_strictMono.{u} n m hm2 hmn)]
            rintro p ⟨i, rfl⟩
            obtain ⟨idx, hidx⟩ := hverts_sub ⟨i, rfl⟩
            have hne : idx ≠ j := fun h ↦ hjnot ⟨i, (h ▸ hidx).symm⟩
            have hpos : 0 < idx.val := by
              have : idx.val ≠ 0 := by intro h; apply hne; apply Fin.ext; omega
              omega
            rw [← hidx]
            refine ⟨⟨idx.val - 1, by omega⟩, Prod.ext ?_ ?_⟩
            · dsimp only; rw [stage1Tau0_fst, stage1Tau1_fst]
              by_cases hle : idx.val ≤ m
              · simp only [show idx.val - 1 < m by omega, hle, ↓reduceIte]
              · simp only [show ¬(idx.val - 1 < m) by omega, hle, ↓reduceIte]
            · apply Fin.ext
              dsimp only; rw [stage1Tau0_snd_val, stage1Tau1_snd_val]
              by_cases hle : idx.val ≤ m
              · simp only [show idx.val - 1 < m by omega, hle, ↓reduceIte]; omega
              · simp only [show ¬(idx.val - 1 < m) by omega, hle, ↓reduceIte]
          · by_cases hjm1 : j.val = m + 1
            · -- `y` omits `(1, m)`: either `m = n + 2` (`y ∈ {0} ⊗ Δ[n+2]`) or `y ∈ ofSimplex τ_{m+1, 1}`.
              left
              by_cases hmtop : m = n + 2
              · left; left; intro i
                obtain ⟨idx, hidx⟩ := hverts_sub ⟨i, rfl⟩
                have h1 := congrArg Prod.fst hidx
                dsimp only at h1
                have hne : idx ≠ j := fun h ↦ hjnot ⟨i, (h ▸ hidx).symm⟩
                have hle : idx.val ≤ m := by
                  have : idx.val ≠ j.val := fun h ↦ hne (Fin.ext h)
                  omega
                rw [stage1Tau1_fst] at h1
                simp only [hle, ↓reduceIte] at h1
                exact h1.symm
              · right
                refine ⟨m + 1, by omega, by omega, by omega, ?_⟩
                rw [mem_ofSimplex_iff_prodVertexSet_subset _
                  (stage1Tau1_strictMono.{u} n (m + 1) (by omega) (by omega))]
                rintro p ⟨i, rfl⟩
                obtain ⟨idx, hidx⟩ := hverts_sub ⟨i, rfl⟩
                have hne : idx ≠ j := fun h ↦ hjnot ⟨i, (h ▸ hidx).symm⟩
                have hne_val : idx.val ≠ m + 1 := by
                  intro h; apply hne; apply Fin.ext; omega
                rw [← hidx]
                refine ⟨idx, Prod.ext ?_ ?_⟩
                · dsimp only; rw [stage1Tau1_fst, stage1Tau1_fst]
                  by_cases hle : idx.val ≤ m
                  · simp only [show idx.val ≤ m + 1 by omega, hle, ↓reduceIte]
                  · simp only [show ¬(idx.val ≤ m + 1) by omega, hle, ↓reduceIte]
                · apply Fin.ext
                  dsimp only; rw [stage1Tau1_snd_val, stage1Tau1_snd_val]
                  by_cases hle : idx.val ≤ m
                  · simp only [show idx.val ≤ m + 1 by omega, hle, ↓reduceIte]
                  · simp only [show ¬(idx.val ≤ m + 1) by omega, hle, ↓reduceIte]
            · -- `j ∉ {0, m, m + 1}`, so `b := τ1.2 j ≠ 0` is hit ONLY at `j`!
              left; left; right
              refine ⟨SSet.stdSimplex.objEquiv τ1.2 j, ?_, ?_⟩
              · intro hb0
                have hval := congrArg Fin.val hb0
                rw [stage1Tau1_snd_val, Fin.val_zero] at hval
                split_ifs at hval <;> omega
              · intro i hi
                obtain ⟨idx, hidx⟩ := hverts_sub ⟨i, rfl⟩
                have h2 := congrArg Prod.snd hidx
                dsimp only at h2
                rw [hi] at h2
                have hidx_eq : idx = j := by
                  have hval := congrArg Fin.val h2
                  rw [stage1Tau1_snd_val, stage1Tau1_snd_val] at hval
                  have hjk_val : j.val ≠ m := fun h ↦ hjk (Fin.ext h)
                  apply Fin.ext
                  split_ifs at hval <;> omega
                exact hjnot ⟨i, (hidx_eq ▸ hidx).symm⟩
      obtain ⟨gNext, hgNext⟩ := extend_subcomplex_along_inner_simplex
        (stage1Filt.{u} n r ⊔ SSet.Subcomplex.ofSimplex τ0)
        τ1 k1 hk1_pos hk1_lt (prodSimplex_injective_of_strictMono τ1 (stage1Tau1_strictMono.{u} n m hm2 hmn))
        hinter1 gHalf
      -- Identify `stage1Filt n (r + 1) ≤ (stage1Filt n r ⊔ ofSimplex τ0) ⊔ ofSimplex τ1`.
      have hleNext : stage1Filt.{u} n (r + 1) ≤
          (stage1Filt.{u} n r ⊔ SSet.Subcomplex.ofSimplex τ0) ⊔ SSet.Subcomplex.ofSimplex τ1 := by
        intro U x hx
        rcases hx with hK | ⟨m', hm'2, hm'n, hm'r, hx'⟩
        · exact Or.inl (Or.inl (Or.inl hK))
        · by_cases heq : m' = m
          · subst heq; exact Or.inr hx'
          · exact Or.inl (Or.inl (Or.inr ⟨m', hm'2, hm'n, by omega, hx'⟩))
      refine ⟨SSet.Subcomplex.homOfLE hleNext ≫ gNext, ?_⟩
      rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp]
      have hfac : SSet.Subcomplex.homOfLE (show
          arrowDomHornSubcomplex.{u} n ≤
            (stage1Filt.{u} n r ⊔ SSet.Subcomplex.ofSimplex τ0) ⊔ SSet.Subcomplex.ofSimplex τ1
          from fun _ _ hx ↦ Or.inl (Or.inl (Or.inl hx))) =
          SSet.Subcomplex.homOfLE (show arrowDomHornSubcomplex.{u} n ≤ stage1Filt.{u} n r
            from fun _ _ hx ↦ Or.inl hx) ≫
          SSet.Subcomplex.homOfLE le_sup_left ≫
          SSet.Subcomplex.homOfLE le_sup_left := by
        simp only [SSet.Subcomplex.homOfLE_comp]
      rw [hfac, Category.assoc, Category.assoc, hgNext, hgHalf, hgPrev]
  obtain ⟨gFinal, hgFinal⟩ := hrec (n + 1) le_rfl
  -- Show `arrowDomMidSubcomplex n ≤ stage1Filt n (n + 1)`.
  have hMidLe : arrowDomMidSubcomplex.{u} n ≤ stage1Filt.{u} n (n + 1) := by
    intro U x hx
    rcases hx with hK | h11
    · exact Or.inl hK
    · by_cases hK : x ∈ (arrowDomHornSubcomplex.{u} n).obj U
      · exact Or.inl hK
      · right
        -- `x ∉ K_n`: `x` hits `1` in coord 1, and hits every `j ≠ 0` in coord 2.
        have hhit1 : ∃ i, SSet.stdSimplex.objEquiv x.1 i = 1 := by
          have hnot0 : ¬∀ i, SSet.stdSimplex.objEquiv x.1 i = 0 := fun h ↦ hK (Or.inl h)
          obtain ⟨i, hi⟩ := Classical.not_forall.mp hnot0
          refine ⟨i, ?_⟩
          generalize SSet.stdSimplex.objEquiv x.1 i = a at hi ⊢
          fin_cases a
          · exact absurd rfl hi
          · rfl
        have hhit_all : ∀ j : Fin (n + 3), j ≠ 0 → ∃ i, SSet.stdSimplex.objEquiv x.2 i = j := by
          intro j hj0
          by_contra hnone
          exact hK (Or.inr ⟨j, hj0, fun i hi ↦ hnone ⟨i, hi⟩⟩)
        -- In particular `x` hits `1` in coord 2, and since `(1, 1) ∉ verts x`, `(0, 1) ∈ verts x`.
        obtain ⟨i01, hi01_2⟩ := hhit_all 1 (Fin.ne_of_val_ne (by simp))
        have hi01_1 : SSet.stdSimplex.objEquiv x.1 i01 = 0 := by
          generalize ha : SSet.stdSimplex.objEquiv x.1 i01 = a
          fin_cases a
          · rfl
          · exfalso; exact h11 ⟨i01, Prod.ext ha hi01_2⟩
        -- Therefore no vertex `(1, 0)` can lie in `verts x` (incomparable with `(0, 1)`).
        have hno10 : ∀ i, SSet.stdSimplex.objEquiv x.1 i = 1 → 2 ≤ (SSet.stdSimplex.objEquiv x.2 i).val := by
          intro i hi1
          by_contra hlt
          rcases le_total i i01 with hle | hle
          · have h1 := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hle
            change SSet.stdSimplex.objEquiv x.1 i ≤ SSet.stdSimplex.objEquiv x.1 i01 at h1
            rw [hi1, hi01_1] at h1
            exact absurd h1 (by decide)
          · have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hle
            change SSet.stdSimplex.objEquiv x.2 i01 ≤ SSet.stdSimplex.objEquiv x.2 i at h2
            rw [hi01_2] at h2
            have h1m : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
            have h2val : (1 : Fin (n + 3)).val ≤ (SSet.stdSimplex.objEquiv x.2 i).val := h2
            rw [h1m] at h2val
            have hval1 : SSet.stdSimplex.objEquiv x.2 i = 1 :=
              Fin.ext (by rw [h1m]; omega)
            exact h11 ⟨i, Prod.ext hi1 hval1⟩
        -- Let `m` be the minimum `k : ℕ` such that `∃ i, x.1 i = 1 ∧ (x.2 i).val = k`.
        have hexM : ∃ k : ℕ, ∃ i, SSet.stdSimplex.objEquiv x.1 i = 1 ∧
            (SSet.stdSimplex.objEquiv x.2 i).val = k := by
          obtain ⟨i, hi⟩ := hhit1; exact ⟨(SSet.stdSimplex.objEquiv x.2 i).val, i, hi, rfl⟩
        let m := Nat.find hexM
        obtain ⟨im, him1, him2⟩ := Nat.find_spec hexM
        have hm2 : 2 ≤ m := by
          change 2 ≤ Nat.find hexM; rw [← him2]; exact hno10 im him1
        have hmn : m ≤ n + 2 := by
          change Nat.find hexM ≤ n + 2; rw [← him2]; exact Nat.le_of_lt_succ (SSet.stdSimplex.objEquiv x.2 im).isLt
        refine ⟨m, hm2, hmn, by omega, ?_⟩
        rw [mem_ofSimplex_iff_prodVertexSet_subset _ (stage1Tau1_strictMono.{u} n m hm2 hmn)]
        rintro p ⟨i, rfl⟩
        generalize ha : SSet.stdSimplex.objEquiv x.1 i = a
        fin_cases a
        · -- `x.1 i = 0`: must have `(x.2 i).val ≤ m` since `(0, j)` and `(1, m)` are incomparable for `j > m`.
          have hleM : (SSet.stdSimplex.objEquiv x.2 i).val ≤ m := by
            by_contra hgt
            rcases le_total i im with hle | hle
            · have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hle
              change SSet.stdSimplex.objEquiv x.2 i ≤ SSet.stdSimplex.objEquiv x.2 im at h2
              have h2v : (SSet.stdSimplex.objEquiv x.2 i).val ≤ (SSet.stdSimplex.objEquiv x.2 im).val := h2
              omega
            · have h1 := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hle
              change SSet.stdSimplex.objEquiv x.1 im ≤ SSet.stdSimplex.objEquiv x.1 i at h1
              rw [him1, ha] at h1
              exact absurd h1 (by decide)
          refine ⟨⟨(SSet.stdSimplex.objEquiv x.2 i).val, by omega⟩, Prod.ext ?_ ?_⟩
          · dsimp only; rw [stage1Tau1_fst]
            simp only [hleM, ↓reduceIte]
            exact ha.symm
          · apply Fin.ext
            dsimp only; rw [stage1Tau1_snd_val]
            simp only [hleM, ↓reduceIte]
        · -- `x.1 i = 1`: by minimality of `m`, `m ≤ (x.2 i).val`.
          have hgeM : m ≤ (SSet.stdSimplex.objEquiv x.2 i).val :=
            Nat.find_min' hexM ⟨i, ha, rfl⟩
          refine ⟨⟨(SSet.stdSimplex.objEquiv x.2 i).val + 1, by
            have hlt := (SSet.stdSimplex.objEquiv x.2 i).isLt
            change (SSet.stdSimplex.objEquiv x.2 i).val < n + 3 at hlt; omega⟩, Prod.ext ?_ ?_⟩
          · dsimp only; rw [stage1Tau1_fst]
            simp only [show ¬((SSet.stdSimplex.objEquiv x.2 i).val + 1 ≤ m) by omega, ↓reduceIte]
            exact ha.symm
          · apply Fin.ext
            dsimp only; rw [stage1Tau1_snd_val]
            simp only [show ¬((SSet.stdSimplex.objEquiv x.2 i).val + 1 ≤ m) by omega, ↓reduceIte]
            omega
  refine ⟨SSet.Subcomplex.homOfLE hMidLe ≫ gFinal, ?_⟩
  rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp, hgFinal]

/-! ### Block 2C: Stage 2 (`M_n ↪ Δ[1] ⊗ Δ[n+2]`) via `SquareShape ⋆ Δ[n]` and Colimit-Square Lifting -/

/-- The Stage-2 lower `(n+3)`-simplex of `Δ[1] ⊗ Δ[n+2]`:
`(0,0), (1,0), (1,1), (1,2), ..., (1,n+2)`. -/
private def stage2Sigma0 (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋n + 3⦌ :=
  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun (j : Fin (n + 4)) ↦ if j.val = 0 then (0 : Fin 2) else 1,
       fun (a b : Fin (n + 4)) hab ↦ by
        dsimp only; split_ifs with ha hb hb
        · exact le_rfl
        · decide
        · exfalso; exact ha (Nat.eq_zero_of_le_zero (hb ▸ hab))
        · exact le_rfl⟩),
   SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun (j : Fin (n + 4)) ↦
          if j.val ≤ 1 then (0 : Fin (n + 3))
          else (⟨j.val - 1, by have hj := j.isLt; omega⟩ : Fin (n + 3)),
       fun (a b : Fin (n + 4)) hab ↦ by
        dsimp only
        change (if a.val ≤ 1 then (0 : Fin (n + 3))
          else (⟨a.val - 1, by have ha := a.isLt; omega⟩ : Fin (n + 3))).val ≤
          (if b.val ≤ 1 then (0 : Fin (n + 3))
          else (⟨b.val - 1, by have hb := b.isLt; omega⟩ : Fin (n + 3))).val
        have hab' : a.val ≤ b.val := hab
        split_ifs with ha hb hb <;> simp <;> omega⟩))

/-- The Stage-2 upper `(n+3)`-simplex of `Δ[1] ⊗ Δ[n+2]`:
`(0,0), (0,1), (1,1), (1,2), ..., (1,n+2)`. -/
private def stage2Sigma1 (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋n + 3⦌ :=
  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun (j : Fin (n + 4)) ↦ if j.val ≤ 1 then (0 : Fin 2) else 1,
       fun (a b : Fin (n + 4)) hab ↦ by
        dsimp only; split_ifs with ha hb hb
        · exact le_rfl
        · decide
        · exfalso; exact ha (le_trans hab hb)
        · exact le_rfl⟩),
   SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun (j : Fin (n + 4)) ↦
          if h : j.val ≤ 1 then (⟨j.val, by omega⟩ : Fin (n + 3))
          else (⟨j.val - 1, by have hj := j.isLt; omega⟩ : Fin (n + 3)),
       fun (a b : Fin (n + 4)) hab ↦ by
        dsimp only
        change (if h : a.val ≤ 1 then (⟨a.val, by omega⟩ : Fin (n + 3))
          else (⟨a.val - 1, by have ha := a.isLt; omega⟩ : Fin (n + 3))).val ≤
          (if h : b.val ≤ 1 then (⟨b.val, by omega⟩ : Fin (n + 3))
          else (⟨b.val - 1, by have hb := b.isLt; omega⟩ : Fin (n + 3))).val
        have hab' : a.val ≤ b.val := hab
        split_ifs with ha hb hb <;> simp <;> omega⟩))

/-- The Stage-2 diagonal `(n+2)`-simplex of `Δ[1] ⊗ Δ[n+2]`:
`(0,0), (1,1), (1,2), ..., (1,n+2)`. -/
private def stage2Diag (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋n + 2⦌ :=
  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j ↦ if j.val = 0 then (0 : Fin 2) else 1,
       fun a b hab ↦ by
        dsimp only; split_ifs with ha hb hb
        · exact le_rfl
        · decide
        · exfalso; exact ha (Nat.eq_zero_of_le_zero (hb ▸ hab))
        · exact le_rfl⟩),
   SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun j ↦ j, fun _ _ hab ↦ hab⟩))

private lemma stage2Sigma0_fst (n : ℕ) (j : Fin (n + 4)) :
    SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1 j = if j.val = 0 then 0 else 1 := by
  dsimp [stage2Sigma0]; rw [Equiv.apply_symm_apply]; rfl

private lemma stage2Sigma0_snd_val (n : ℕ) (j : Fin (n + 4)) :
    (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2 j).val =
      if j.val ≤ 1 then 0 else j.val - 1 := by
  dsimp [stage2Sigma0]; rw [Equiv.apply_symm_apply]
  change (if j.val ≤ 1 then (0 : Fin (n + 3)) else ⟨j.val - 1, by omega⟩).val = _
  split_ifs <;> rfl

private lemma stage2Sigma1_fst (n : ℕ) (j : Fin (n + 4)) :
    SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1 j = if j.val ≤ 1 then 0 else 1 := by
  dsimp [stage2Sigma1]; rw [Equiv.apply_symm_apply]; rfl

private lemma stage2Sigma1_snd_val (n : ℕ) (j : Fin (n + 4)) :
    (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2 j).val =
      if j.val ≤ 1 then j.val else j.val - 1 := by
  dsimp [stage2Sigma1]; rw [Equiv.apply_symm_apply]
  change (if h : j.val ≤ 1 then (⟨j.val, by omega⟩ : Fin (n + 3)) else ⟨j.val - 1, by omega⟩).val = _
  split_ifs <;> rfl

private lemma stage2Diag_fst (n : ℕ) (j : Fin (n + 3)) :
    SSet.stdSimplex.objEquiv (stage2Diag.{u} n).1 j = if j.val = 0 then 0 else 1 := by
  dsimp [stage2Diag]; rw [Equiv.apply_symm_apply]; rfl

private lemma stage2Diag_snd_val (n : ℕ) (j : Fin (n + 3)) :
    (SSet.stdSimplex.objEquiv (stage2Diag.{u} n).2 j).val = j.val := by
  dsimp [stage2Diag]; rw [Equiv.apply_symm_apply]; rfl

private lemma stage2Sigma0_strictMono (n : ℕ) :
    StrictMono (fun j : Fin (n + 4) ↦
      (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1 j,
       SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2 j)) := by
  intro a b hab
  have hle : (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1 a,
      SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2 a) ≤
      (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1 b,
      SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2 b) :=
    ⟨(SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1).toOrderHom.monotone (le_of_lt hab),
     (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2).toOrderHom.monotone (le_of_lt hab)⟩
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (fun p ↦ p.2.val) heq
  dsimp only at h1 h2
  rw [stage2Sigma0_fst, stage2Sigma0_fst] at h1
  rw [stage2Sigma0_snd_val, stage2Sigma0_snd_val] at h2
  have hlt : a.val < b.val := hab
  by_cases ha0 : a.val = 0
  · simp only [ha0, ↓reduceIte, show b.val ≠ 0 by omega] at h1; exact absurd h1 (by decide)
  · by_cases ha1 : a.val ≤ 1
    · simp only [ha1, ↓reduceIte, show ¬(b.val ≤ 1) by omega] at h2; omega
    · simp only [ha1, ↓reduceIte, show ¬(b.val ≤ 1) by omega] at h2; omega

private lemma stage2Sigma1_strictMono (n : ℕ) :
    StrictMono (fun j : Fin (n + 4) ↦
      (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1 j,
       SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2 j)) := by
  intro a b hab
  have hle : (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1 a,
      SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2 a) ≤
      (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1 b,
      SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2 b) :=
    ⟨(SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1).toOrderHom.monotone (le_of_lt hab),
     (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2).toOrderHom.monotone (le_of_lt hab)⟩
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (fun p ↦ p.2.val) heq
  dsimp only at h1 h2
  rw [stage2Sigma1_fst, stage2Sigma1_fst] at h1
  rw [stage2Sigma1_snd_val, stage2Sigma1_snd_val] at h2
  have hlt : a.val < b.val := hab
  by_cases ha0 : a.val = 0
  · by_cases hb1 : b.val ≤ 1
    · simp only [show a.val ≤ 1 by omega, hb1, ↓reduceIte] at h2; omega
    · simp only [show a.val ≤ 1 by omega, hb1, ↓reduceIte] at h1; exact absurd h1 (by decide)
  · by_cases ha1 : a.val ≤ 1
    · simp only [ha1, ↓reduceIte, show ¬(b.val ≤ 1) by omega] at h1; exact absurd h1 (by decide)
    · simp only [ha1, ↓reduceIte, show ¬(b.val ≤ 1) by omega] at h2; omega

private lemma stage2Diag_strictMono (n : ℕ) :
    StrictMono (fun j : Fin (n + 3) ↦
      (SSet.stdSimplex.objEquiv (stage2Diag.{u} n).1 j,
       SSet.stdSimplex.objEquiv (stage2Diag.{u} n).2 j)) := by
  intro a b hab
  have hle : (SSet.stdSimplex.objEquiv (stage2Diag.{u} n).1 a,
      SSet.stdSimplex.objEquiv (stage2Diag.{u} n).2 a) ≤
      (SSet.stdSimplex.objEquiv (stage2Diag.{u} n).1 b,
      SSet.stdSimplex.objEquiv (stage2Diag.{u} n).2 b) :=
    ⟨(SSet.stdSimplex.objEquiv (stage2Diag.{u} n).1).toOrderHom.monotone (le_of_lt hab),
     (SSet.stdSimplex.objEquiv (stage2Diag.{u} n).2).toOrderHom.monotone (le_of_lt hab)⟩
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h2 := congrArg (fun p ↦ p.2.val) heq
  dsimp only at h2
  rw [stage2Diag_snd_val, stage2Diag_snd_val] at h2
  have hlt : a.val < b.val := hab
  omega

/-- The Stage-2 subcomplex `S_n := ofSimplex stage2Sigma0 ⊔ ofSimplex stage2Sigma1` of
`Δ[1] ⊗ Δ[n+2]`. -/
private abbrev arrowDomStage2Subcomplex (n : ℕ) :
    SSet.Subcomplex ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) :=
  SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n) ⊔ SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n)

private lemma arrowDomMid_sup_stage2 (n : ℕ) :
    arrowDomMidSubcomplex.{u} n ⊔ arrowDomStage2Subcomplex.{u} n = ⊤ := by
  ext U x
  change x ∈ (arrowDomMidSubcomplex.{u} n ⊔ arrowDomStage2Subcomplex.{u} n).obj U ↔ True
  simp only [iff_true]
  by_cases h11 : ((1 : Fin 2), (1 : Fin (n + 3))) ∈ prodVertexSet x
  · right
    obtain ⟨i11, hi11⟩ := h11
    have hi11_1 : SSet.stdSimplex.objEquiv x.1 i11 = 1 := congrArg Prod.fst hi11
    have hi11_2 : SSet.stdSimplex.objEquiv x.2 i11 = 1 := congrArg Prod.snd hi11
    have hno0ge2 : ∀ i, SSet.stdSimplex.objEquiv x.1 i = 0 →
        (SSet.stdSimplex.objEquiv x.2 i).val ≤ 1 := by
      intro i hi0
      have hle : i ≤ i11 := by
        by_contra hgt
        have h1 := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone (le_of_not_ge hgt)
        change SSet.stdSimplex.objEquiv x.1 i11 ≤ SSet.stdSimplex.objEquiv x.1 i at h1
        rw [hi11_1, hi0] at h1; exact absurd h1 (by decide)
      have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hle
      change SSet.stdSimplex.objEquiv x.2 i ≤ SSet.stdSimplex.objEquiv x.2 i11 at h2
      rw [hi11_2] at h2
      have h1m : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
      have h2v : (SSet.stdSimplex.objEquiv x.2 i).val ≤ (1 : Fin (n + 3)).val := h2
      omega
    by_cases h01 : ((0 : Fin 2), (1 : Fin (n + 3))) ∈ prodVertexSet x
    · right
      obtain ⟨i01, hi01⟩ := h01
      have hi01_1 : SSet.stdSimplex.objEquiv x.1 i01 = 0 := congrArg Prod.fst hi01
      have hi01_2 : SSet.stdSimplex.objEquiv x.2 i01 = 1 := congrArg Prod.snd hi01
      rw [mem_ofSimplex_iff_prodVertexSet_subset _ (stage2Sigma1_strictMono.{u} n)]
      rintro p ⟨i, rfl⟩
      generalize ha : SSet.stdSimplex.objEquiv x.1 i = a
      fin_cases a
      · have hle1 := hno0ge2 i ha
        by_cases hb0 : (SSet.stdSimplex.objEquiv x.2 i).val = 0
        · refine ⟨0, Prod.ext ?_ (Fin.ext ?_)⟩
          · dsimp only; rw [stage2Sigma1_fst]; simp; exact ha.symm
          · dsimp only; rw [stage2Sigma1_snd_val]; simp; omega
        · refine ⟨1, Prod.ext ?_ (Fin.ext ?_)⟩
          · dsimp only; rw [stage2Sigma1_fst]; simp; exact ha.symm
          · dsimp only; rw [stage2Sigma1_snd_val]; simp; omega
      · have hge1 : 1 ≤ (SSet.stdSimplex.objEquiv x.2 i).val := by
          have hle : i01 ≤ i := by
            by_contra hgt
            have h1 := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone (le_of_not_ge hgt)
            change SSet.stdSimplex.objEquiv x.1 i ≤ SSet.stdSimplex.objEquiv x.1 i01 at h1
            rw [ha, hi01_1] at h1; exact absurd h1 (by decide)
          have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hle
          change SSet.stdSimplex.objEquiv x.2 i01 ≤ SSet.stdSimplex.objEquiv x.2 i at h2
          rw [hi01_2] at h2
          have h1m : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
          have h2v : (1 : Fin (n + 3)).val ≤ (SSet.stdSimplex.objEquiv x.2 i).val := h2
          omega
        refine ⟨⟨(SSet.stdSimplex.objEquiv x.2 i).val + 1, by
          have hlt := (SSet.stdSimplex.objEquiv x.2 i).isLt
          change (SSet.stdSimplex.objEquiv x.2 i).val < n + 3 at hlt; omega⟩,
          Prod.ext ?_ (Fin.ext ?_)⟩
        · dsimp only; rw [stage2Sigma1_fst]
          simp only [show ¬((SSet.stdSimplex.objEquiv x.2 i).val + 1 ≤ 1) by omega, ↓reduceIte]
          exact ha.symm
        · dsimp only; rw [stage2Sigma1_snd_val]
          simp only [show ¬((SSet.stdSimplex.objEquiv x.2 i).val + 1 ≤ 1) by omega, ↓reduceIte]
          omega
    · left
      rw [mem_ofSimplex_iff_prodVertexSet_subset _ (stage2Sigma0_strictMono.{u} n)]
      rintro p ⟨i, rfl⟩
      generalize ha : SSet.stdSimplex.objEquiv x.1 i = a
      fin_cases a
      · have hle1 := hno0ge2 i ha
        have hb0 : (SSet.stdSimplex.objEquiv x.2 i).val = 0 := by
          by_contra hne
          have h1m : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
          exact h01 ⟨i, Prod.ext ha (Fin.ext (by
            change (SSet.stdSimplex.objEquiv x.2 i).val = (1 : Fin (n + 3)).val
            rw [h1m]; omega))⟩
        refine ⟨0, Prod.ext ?_ (Fin.ext ?_)⟩
        · dsimp only; rw [stage2Sigma0_fst]; simp; exact ha.symm
        · dsimp only; rw [stage2Sigma0_snd_val]; simp; omega
      · by_cases hb0 : (SSet.stdSimplex.objEquiv x.2 i).val = 0
        · refine ⟨1, Prod.ext ?_ (Fin.ext ?_)⟩
          · dsimp only; rw [stage2Sigma0_fst]; simp; exact ha.symm
          · dsimp only; rw [stage2Sigma0_snd_val]; simp; omega
        · refine ⟨⟨(SSet.stdSimplex.objEquiv x.2 i).val + 1, by
            have hlt := (SSet.stdSimplex.objEquiv x.2 i).isLt
            change (SSet.stdSimplex.objEquiv x.2 i).val < n + 3 at hlt; omega⟩,
            Prod.ext ?_ (Fin.ext ?_)⟩
          · dsimp only; rw [stage2Sigma0_fst]
            simp only [show (SSet.stdSimplex.objEquiv x.2 i).val + 1 ≠ 0 by omega, ↓reduceIte]
            exact ha.symm
          · dsimp only; rw [stage2Sigma0_snd_val]
            simp only [show ¬((SSet.stdSimplex.objEquiv x.2 i).val + 1 ≤ 1) by omega, ↓reduceIte]
            omega
  · exact Or.inl (Or.inr h11)

private lemma stage2Sigma0_inf_sigma1 (n : ℕ) :
    SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n) ⊓
        SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n) =
      SSet.Subcomplex.ofSimplex (stage2Diag.{u} n) := by
  ext U x
  change (x ∈ (SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n)).obj U ∧
      x ∈ (SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n)).obj U) ↔
    x ∈ (SSet.Subcomplex.ofSimplex (stage2Diag.{u} n)).obj U
  rw [mem_ofSimplex_iff_prodVertexSet_subset _ (stage2Sigma0_strictMono.{u} n),
    mem_ofSimplex_iff_prodVertexSet_subset _ (stage2Sigma1_strictMono.{u} n),
    mem_ofSimplex_iff_prodVertexSet_subset _ (stage2Diag_strictMono.{u} n)]
  constructor
  · rintro ⟨h0, h1⟩ p hp
    obtain ⟨j0, hj0⟩ := h0 hp
    obtain ⟨j1, hj1⟩ := h1 hp
    have heq : (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1 j0,
        SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2 j0) =
        (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1 j1,
         SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2 j1) := hj0.trans hj1.symm
    have hf := congrArg Prod.fst heq
    have hs := congrArg (fun q ↦ q.2.val) heq
    dsimp only at hf hs
    rw [stage2Sigma0_fst, stage2Sigma1_fst] at hf
    rw [stage2Sigma0_snd_val, stage2Sigma1_snd_val] at hs
    by_cases hj00 : j0.val = 0
    · refine ⟨0, ?_⟩
      rw [← hj0]
      apply Prod.ext
      · dsimp only; rw [stage2Diag_fst, stage2Sigma0_fst]; simp [hj00]
      · apply Fin.ext; dsimp only; rw [stage2Diag_snd_val, stage2Sigma0_snd_val]
        simp [show j0.val ≤ 1 by omega]
    · have hj0_ge2 : ¬(j0.val ≤ 1) := by
        intro hle
        simp only [hj00, ↓reduceIte] at hf
        have hj1gt : ¬(j1.val ≤ 1) := by
          intro h1le; simp only [h1le, ↓reduceIte] at hf; exact absurd hf (by decide)
        simp only [hle, hj1gt, ↓reduceIte] at hs; omega
      refine ⟨⟨j0.val - 1, by omega⟩, ?_⟩
      rw [← hj0]
      apply Prod.ext
      · dsimp only; rw [stage2Diag_fst, stage2Sigma0_fst]
        simp only [hj00, show j0.val - 1 ≠ 0 by omega, ↓reduceIte]
      · apply Fin.ext; dsimp only; rw [stage2Diag_snd_val, stage2Sigma0_snd_val]
        simp only [hj0_ge2, ↓reduceIte]
  · intro hd
    constructor
    · intro p hp
      obtain ⟨j, hj⟩ := hd hp
      by_cases hj0 : j.val = 0
      · refine ⟨0, ?_⟩
        rw [← hj]; apply Prod.ext
        · dsimp only; rw [stage2Sigma0_fst, stage2Diag_fst]; simp [hj0]
        · apply Fin.ext; dsimp only; rw [stage2Sigma0_snd_val, stage2Diag_snd_val]; simp [hj0]
      · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        rw [← hj]; apply Prod.ext
        · dsimp only; rw [stage2Sigma0_fst, stage2Diag_fst]
          simp only [hj0, show j.val + 1 ≠ 0 by omega, ↓reduceIte]
        · apply Fin.ext; dsimp only; rw [stage2Sigma0_snd_val, stage2Diag_snd_val]
          simp only [show ¬(j.val + 1 ≤ 1) by omega, ↓reduceIte]; omega
    · intro p hp
      obtain ⟨j, hj⟩ := hd hp
      by_cases hj0 : j.val = 0
      · refine ⟨0, ?_⟩
        rw [← hj]; apply Prod.ext
        · dsimp only; rw [stage2Sigma1_fst, stage2Diag_fst]; simp [hj0]
        · apply Fin.ext; dsimp only; rw [stage2Sigma1_snd_val, stage2Diag_snd_val]; simp [hj0]
      · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        rw [← hj]; apply Prod.ext
        · dsimp only; rw [stage2Sigma1_fst, stage2Diag_fst]
          simp only [hj0, show ¬(j.val + 1 ≤ 1) by omega, ↓reduceIte]
        · apply Fin.ext; dsimp only; rw [stage2Sigma1_snd_val, stage2Diag_snd_val]
          simp only [show ¬(j.val + 1 ≤ 1) by omega, ↓reduceIte]; omega

private lemma simplicialJoinMap_id_id' (X Y : SSet.{u}) :
    simplicialJoinMap (𝟙 X) (𝟙 Y) = 𝟙 (simplicialJoin X Y) := by
  exact ordinaryJoinBifunctor.{u}.map_id (X, Y)

private lemma simplicialJoinMap_comp'
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : SSet.{u}}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    simplicialJoinMap (f₁ ≫ f₂) (g₁ ≫ g₂) =
      simplicialJoinMap f₁ g₁ ≫ simplicialJoinMap f₂ g₂ :=
  ordinaryJoinBifunctor.{u}.map_comp
    (CategoryTheory.Prod.mkHom f₁ g₁) (CategoryTheory.Prod.mkHom f₂ g₂)

private lemma tensorHomOf_toOrderHom_val {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (i : Fin ((AugmentedSimplexCategory.tensorObjOf a b).len + 1)) :
    ((AugmentedSimplexCategory.tensorHomOf f g).toOrderHom i).val =
      if hi : i.val < a.len + 1 then (f.toOrderHom ⟨i.val, hi⟩).val
      else a'.len + 1 + (g.toOrderHom ⟨i.val - (a.len + 1), by
        have hlt := i.isLt
        dsimp [AugmentedSimplexCategory.tensorObjOf] at hlt
        omega⟩).val := by
  have heq_val : ∀ {x y : SimplexCategory} (h : x = y) (k : Fin (x.len + 1)),
      ((eqToHom h).toOrderHom k).val = k.val := by
    rintro x _ rfl k; rfl
  unfold AugmentedSimplexCategory.tensorHomOf
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk]
  rw [heq_val]
  by_cases h1 : i.val < a.len + 1
  · rw [dite_eq_left h1]
    have hk : (eqToHom (congrArg SimplexCategory.mk (by omega : a.len + b.len + 1 = a.len + 1 + (b.len + 1) - 1))).toOrderHom i =
        Fin.castAdd (b.len + 1) ⟨i.val, h1⟩ := Fin.ext (heq_val _ i)
    rw [hk]
    show (Fin.addCases (motive := fun _ ↦ Fin (a'.len + 1 + (b'.len + 1)))
      (fun j ↦ Fin.castAdd (b'.len + 1) (f.toOrderHom j))
      (fun j ↦ Fin.natAdd (a'.len + 1) (g.toOrderHom j))
      (Fin.castAdd (b.len + 1) ⟨i.val, h1⟩)).val = _
    rw [Fin.addCases_left, Fin.val_castAdd]
  · rw [dite_eq_right h1]
    have hlt : i.val - (a.len + 1) < b.len + 1 := by
      have hi := i.isLt; dsimp [AugmentedSimplexCategory.tensorObjOf] at hi; omega
    have hk : (eqToHom (congrArg SimplexCategory.mk (by omega : a.len + b.len + 1 = a.len + 1 + (b.len + 1) - 1))).toOrderHom i =
        Fin.natAdd (a.len + 1) ⟨i.val - (a.len + 1), hlt⟩ :=
      Fin.ext (by rw [heq_val, Fin.val_natAdd]; dsimp only; omega)
    rw [hk]
    show (Fin.addCases (motive := fun _ ↦ Fin (a'.len + 1 + (b'.len + 1)))
      (fun j ↦ Fin.castAdd (b'.len + 1) (f.toOrderHom j))
      (fun j ↦ Fin.natAdd (a'.len + 1) (g.toOrderHom j))
      (Fin.natAdd (a.len + 1) ⟨i.val - (a.len + 1), hlt⟩)).val = _
    rw [Fin.addCases_right, Fin.val_natAdd]

private lemma augmentedInclusion_tensor_leftCoface (m n : ℕ) (j : Fin (m + 2)) :
    AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ j) ⊗ₘ
        AugmentedSimplexCategory.inclusion.map (𝟙 (SimplexCategory.mk n)) =
      AugmentedSimplexCategory.inclusion.map
        (SimplexCategory.δ (⟨j.val, by omega⟩ : Fin (m + n + 3)) ≫
          eqToHom (congrArg SimplexCategory.mk (by omega : m + n + 1 + 1 = m + 1 + n + 1))) := by
  change AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ j)
      (𝟙 (SimplexCategory.mk n)) = _
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  have heq_val : ∀ {x y : SimplexCategory} (h : x = y) (k : Fin (x.len + 1)),
      ((eqToHom h).toOrderHom k).val = k.val := by
    rintro x _ rfl k; rfl
  change ((AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ j)
      (𝟙 (SimplexCategory.mk n))).toOrderHom i).val =
    ((eqToHom (congrArg SimplexCategory.mk (by omega : m + n + 1 + 1 = m + 1 + n + 1))).toOrderHom
      ((SimplexCategory.δ (⟨j.val, by omega⟩ : Fin (m + n + 3))).toOrderHom i)).val
  rw [heq_val, tensorHomOf_toOrderHom_val]
  change (if hi : i.val < m + 1 then (j.succAbove ⟨i.val, hi⟩).val
      else m + 2 + (i.val - (m + 1))) =
    ((⟨j.val, by omega⟩ : Fin (m + n + 3)).succAbove i).val
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h3 h3 <;> simp_all [Fin.lt_def] <;> omega

private lemma simplicialJoinStdSimplexIsoNat_naturality_leftCoface
    (m n : ℕ) (j : Fin (m + 2)) :
    simplicialJoinMap (SSet.stdSimplex.map (SimplexCategory.δ j)) (𝟙 (Δ[n] : SSet.{u})) ≫
        (simplicialJoinStdSimplexIsoNat.{u} (m + 1) n).hom =
      (simplicialJoinStdSimplexIsoNat.{u} m n).hom ≫
        SSet.stdSimplex.map
          (SimplexCategory.δ (⟨j.val, by omega⟩ : Fin (m + n + 3)) ≫
            eqToHom (congrArg SimplexCategory.mk (by omega : m + n + 1 + 1 = m + 1 + n + 1))) := by
  let e0 := (simplicialJoinStdSimplexIsoRaw.{u} (SimplexCategory.mk m) (SimplexCategory.mk n)).hom
  let e1 := (simplicialJoinStdSimplexIsoRaw.{u} (SimplexCategory.mk (m + 1)) (SimplexCategory.mk n)).hom
  let f0 : forgetAugmentation.{u}.obj (CategoryTheory.uliftYoneda.{u}.obj
      (AugmentedSimplexCategory.inclusion.obj (SimplexCategory.mk m) ⊗
        AugmentedSimplexCategory.inclusion.obj (SimplexCategory.mk n))) ⟶
      (Δ[m + n + 1] : SSet.{u}) :=
    (forgetAugmentationULiftYonedaInclusionIso.{u}
      (AugmentedSimplexCategory.tensorObjOf (SimplexCategory.mk m) (SimplexCategory.mk n))).hom
  let f1 : forgetAugmentation.{u}.obj (CategoryTheory.uliftYoneda.{u}.obj
      (AugmentedSimplexCategory.inclusion.obj (SimplexCategory.mk (m + 1)) ⊗
        AugmentedSimplexCategory.inclusion.obj (SimplexCategory.mk n))) ⟶
      (Δ[(m + 1) + n + 1] : SSet.{u}) :=
    (forgetAugmentationULiftYonedaInclusionIso.{u}
      (AugmentedSimplexCategory.tensorObjOf (SimplexCategory.mk (m + 1)) (SimplexCategory.mk n))).hom
  change simplicialJoinMap (SSet.stdSimplex.map (SimplexCategory.δ j)) (𝟙 (Δ[n] : SSet.{u})) ≫
      (e1 ≫ f1) =
    (e0 ≫ f0) ≫ SSet.stdSimplex.map
      (SimplexCategory.δ (⟨j.val, by omega⟩ : Fin (m + n + 3)) ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : m + n + 1 + 1 = m + 1 + n + 1)))
  have hraw : simplicialJoinMap (SSet.stdSimplex.map (SimplexCategory.δ j)) (𝟙 (Δ[n] : SSet.{u})) ≫
      e1 = e0 ≫
      forgetAugmentation.{u}.map (CategoryTheory.uliftYoneda.{u}.map
        (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ j) ⊗ₘ
          AugmentedSimplexCategory.inclusion.map (𝟙 (SimplexCategory.mk n)))) := by
    simpa using simplicialJoinStdSimplexIsoRaw_naturality.{u}
      (SimplexCategory.δ j) (𝟙 (SimplexCategory.mk n))
  rw [← Category.assoc, hraw, augmentedInclusion_tensor_leftCoface, Category.assoc, Category.assoc]
  congr 1

private noncomputable def stdSimplexJoinIso (m n k : ℕ) (h : m + n + 1 = k) :
    simplicialJoin (Δ[m] : SSet.{u}) (Δ[n] : SSet.{u}) ≅ Δ[k] :=
  simplicialJoinStdSimplexIsoNat.{u} m n ≪≫
    SSet.stdSimplex.mapIso (eqToIso (congrArg SimplexCategory.mk h))

private lemma simplicialJoinLeftInclusion_naturality
    {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinLeftInclusion X Y ≫ simplicialJoinMap f g =
      f ≫ simplicialJoinLeftInclusion X' Y' := by
  let F := emptyAugmentation.{u}.obj X
  let F' := emptyAugmentation.{u}.obj X'
  let G := emptyAugmentation.{u}.obj Y
  let G' := emptyAugmentation.{u}.obj Y'
  let _ := augmentedDayConvolution F G
  let _ := augmentedDayConvolution F' G'
  let _ : Unique (G.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Y)
  let _ : Unique (G'.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Y')
  have hunit : (augmentedDayConvolution F G).unit ≫
      Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ)
        (CategoryTheory.MonoidalCategory.DayConvolution.map
          (emptyAugmentation.{u}.map f) (emptyAugmentation.{u}.map g)) =
      ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
        (CategoryTheory.Prod.mkHom (emptyAugmentation.{u}.map f) (emptyAugmentation.{u}.map g))) ≫
        (augmentedDayConvolution F' G').unit := by
    unfold CategoryTheory.MonoidalCategory.DayConvolution.map
    exact Functor.descOfIsLeftKanExtension_fac _ _ _ _
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  have happ := congrArg (fun k ↦ k.app (AugmentedSimplexCategory.inclusion.op.obj U,
      Opposite.op WithInitial.star) (x, default)) hunit
  have hstar : (emptyAugmentation.{u}.map g).app (Opposite.op WithInitial.star) default = default :=
    Subsingleton.elim _ _
  change (CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map f) (emptyAugmentation.{u}.map g)).app
      (AugmentedSimplexCategory.inclusion.op.obj U)
      ((augmentedDayConvolution F G).unit.app
        (AugmentedSimplexCategory.inclusion.op.obj U, Opposite.op WithInitial.star) (x, default)) =
    (augmentedDayConvolution F' G').unit.app
      (AugmentedSimplexCategory.inclusion.op.obj U, Opposite.op WithInitial.star)
      (f.app U x, default)
  rw [← hstar]
  exact happ

/-- For an injective `d`-simplex `σ` of `Δ[1] ⊗ Δ[n+2]`, `yonedaEquiv.symm σ` induces an
isomorphism `Δ[d] ≅ (SSet.Subcomplex.ofSimplex σ : SSet)`. -/
private noncomputable def isoOfSimplexOfStrictMono {n d : ℕ}
    (σ : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋d⦌)
    (hσ : StrictMono (fun j : Fin (d + 1) ↦
      (SSet.stdSimplex.objEquiv σ.1 j, SSet.stdSimplex.objEquiv σ.2 j))) :
    (Δ[d] : SSet.{u}) ≅ (SSet.Subcomplex.ofSimplex σ : SSet.{u}) := by
  let f : (Δ[d] : SSet.{u}) ⟶ (SSet.Subcomplex.ofSimplex σ : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.yonedaEquiv.symm σ) (by
      rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv.apply_symm_apply])
  have hmono : ∀ U, Function.Injective (f.app U) := by
    intro U a b hab
    apply prodSimplex_injective_of_strictMono σ hσ U
    exact congrArg Subtype.val hab
  have hepi : ∀ U, Function.Surjective (f.app U) := by
    intro U ⟨y, hy⟩
    have hrange : SSet.Subcomplex.range (SSet.yonedaEquiv.symm σ) = SSet.Subcomplex.ofSimplex σ := by
      rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv.apply_symm_apply]
    rw [← hrange] at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨a, Subtype.ext ha⟩
  haveI : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    rw [isIso_iff_bijective]
    exact ⟨hmono U, hepi U⟩
  exact asIso f

private lemma subcomplex_sup_isPushout {X : SSet.{u}} (A B : SSet.Subcomplex X) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) := by
  classical
  have hw : SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A) ≫
        SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B) =
      SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ≫
        SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B) := by
    simp only [SSet.Subcomplex.homOfLE_comp]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦
      ({ app := fun U ↦ TypeCat.ofHom (fun ⟨x, hx⟩ ↦
          if hA : x ∈ A.obj U then s.inl.app U ⟨x, hA⟩
          else s.inr.app U ⟨x, hx.resolve_left hA⟩),
         naturality := fun {U V} θ ↦ by
          apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
          change (if h2 : X.map θ x ∈ A.obj V then s.inl.app V ⟨X.map θ x, h2⟩
            else s.inr.app V ⟨X.map θ x, ((A ⊔ B).map θ hx).resolve_left h2⟩) =
            s.pt.map θ (if h1 : x ∈ A.obj U then s.inl.app U ⟨x, h1⟩
              else s.inr.app U ⟨x, hx.resolve_left h1⟩)
          split_ifs with h2 h1 h1
          · exact NatTrans.naturality_apply s.inl θ ⟨x, h1⟩
          · have hB : x ∈ B.obj U := hx.resolve_left h1
            have hAB : X.map θ x ∈ (A ⊓ B).obj V := ⟨h2, B.map θ hB⟩
            have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition V) ⟨X.map θ x, hAB⟩
            exact hcond.trans (NatTrans.naturality_apply s.inr θ ⟨x, hB⟩)
          · exfalso; exact h2 (A.map θ h1)
          · exact NatTrans.naturality_apply s.inr θ ⟨x, hx.resolve_left h1⟩ } :
        ((A ⊔ B : SSet.Subcomplex X) : SSet.{u}) ⟶ s.pt))
    (fun s ↦ by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
      change (if hA : x ∈ A.obj U then s.inl.app U ⟨x, hA⟩ else _) = s.inl.app U ⟨x, hx⟩
      simp only [hx, ↓reduceDIte])
    (fun s ↦ by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
      change (if hA : x ∈ A.obj U then s.inl.app U ⟨x, hA⟩
        else s.inr.app U ⟨x, (Or.inr hx : x ∈ A.obj U ∨ x ∈ B.obj U).resolve_left hA⟩) =
        s.inr.app U ⟨x, hx⟩
      by_cases hA : x ∈ A.obj U
      · simp only [hA, ↓reduceDIte]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) ⟨x, hA, hx⟩
      · simp only [hA, ↓reduceDIte])
    (fun s m hm₁ hm₂ ↦ by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
      simp only [TypeCat.ofHom_apply]
      split_ifs with hA
      · rw [← hm₁]; rfl
      · rw [← hm₂]; rfl))

private lemma squareShape_isPushout :
    IsPushout
      (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}))
      (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}))
      (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
      (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) := by
  exact prodDelta1_isPushout.{u}.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    squareShapeIsoDeltaOneProd.{u}.symm
    (by simp) (by simp) (by simp) (by simp)

private lemma stage2Diag_eq_delta1_sigma0 (n : ℕ) :
    SSet.stdSimplex.δ (1 : Fin (n + 4)) ≫ SSet.yonedaEquiv.symm (stage2Sigma0.{u} n) =
      SSet.yonedaEquiv.symm (stage2Diag.{u} n) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv.apply_symm_apply]
  change ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).map (SimplexCategory.δ (1 : Fin (n + 4))).op
      (stage2Sigma0.{u} n) = stage2Diag.{u} n
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro j
  · change SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1 ((1 : Fin (n + 4)).succAbove j) =
      SSet.stdSimplex.objEquiv (stage2Diag.{u} n).1 j
    rw [stage2Sigma0_fst, stage2Diag_fst]
    by_cases hj0 : j.val = 0
    · have hs : ((1 : Fin (n + 4)).succAbove j).val = 0 := by
        simp only [Fin.succAbove]
        have hlt : j.castSucc < (1 : Fin (n + 4)) := by
          rw [Fin.lt_def]; change j.val < (1 : Fin (n + 4)).val
          have h1 : (1 : Fin (n + 4)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
          omega
        simp only [hlt, ↓reduceIte, Fin.val_castSucc, hj0]
      simp [hj0, hs]
    · have hs : ((1 : Fin (n + 4)).succAbove j).val ≠ 0 := by
        simp only [Fin.succAbove]
        split_ifs <;> simp_all
      simp [hj0, hs]
  · apply Fin.ext
    change (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2 ((1 : Fin (n + 4)).succAbove j)).val =
      (SSet.stdSimplex.objEquiv (stage2Diag.{u} n).2 j).val
    rw [stage2Sigma0_snd_val, stage2Diag_snd_val]
    have h1 : (1 : Fin (n + 4)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
    by_cases hj0 : j.val = 0
    · have hs : ((1 : Fin (n + 4)).succAbove j).val = 0 := by
        simp only [Fin.succAbove]
        have hlt : j.castSucc < (1 : Fin (n + 4)) := by
          rw [Fin.lt_def]; change j.val < (1 : Fin (n + 4)).val; omega
        simp only [hlt, ↓reduceIte, Fin.val_castSucc, hj0]
      simp [hj0, hs]
    · have hs : ((1 : Fin (n + 4)).succAbove j).val = j.val + 1 := by
        simp only [Fin.succAbove]
        have hnotlt : ¬(j.castSucc < (1 : Fin (n + 4))) := by
          rw [Fin.lt_def]; change ¬(j.val < (1 : Fin (n + 4)).val); omega
        simp only [hnotlt, ↓reduceIte, Fin.val_succ]
      rw [hs]; simp only [show ¬(j.val + 1 ≤ 1) by omega, ↓reduceIte]; omega

private lemma stage2Diag_eq_delta1_sigma1 (n : ℕ) :
    SSet.stdSimplex.δ (1 : Fin (n + 4)) ≫ SSet.yonedaEquiv.symm (stage2Sigma1.{u} n) =
      SSet.yonedaEquiv.symm (stage2Diag.{u} n) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv.apply_symm_apply]
  change ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).map (SimplexCategory.δ (1 : Fin (n + 4))).op
      (stage2Sigma1.{u} n) = stage2Diag.{u} n
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro j
  · change SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1 ((1 : Fin (n + 4)).succAbove j) =
      SSet.stdSimplex.objEquiv (stage2Diag.{u} n).1 j
    rw [stage2Sigma1_fst, stage2Diag_fst]
    have h1 : (1 : Fin (n + 4)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
    by_cases hj0 : j.val = 0
    · have hs : ((1 : Fin (n + 4)).succAbove j).val = 0 := by
        simp only [Fin.succAbove]
        have hlt : j.castSucc < (1 : Fin (n + 4)) := by
          rw [Fin.lt_def]; change j.val < (1 : Fin (n + 4)).val; omega
        simp only [hlt, ↓reduceIte, Fin.val_castSucc, hj0]
      simp [hj0, hs]
    · have hs : ((1 : Fin (n + 4)).succAbove j).val = j.val + 1 := by
        simp only [Fin.succAbove]
        have hnotlt : ¬(j.castSucc < (1 : Fin (n + 4))) := by
          rw [Fin.lt_def]; change ¬(j.val < (1 : Fin (n + 4)).val); omega
        simp only [hnotlt, ↓reduceIte, Fin.val_succ]
      rw [hs]; simp only [hj0, show ¬(j.val + 1 ≤ 1) by omega, ↓reduceIte]
  · apply Fin.ext
    change (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2 ((1 : Fin (n + 4)).succAbove j)).val =
      (SSet.stdSimplex.objEquiv (stage2Diag.{u} n).2 j).val
    rw [stage2Sigma1_snd_val, stage2Diag_snd_val]
    have h1 : (1 : Fin (n + 4)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
    by_cases hj0 : j.val = 0
    · have hs : ((1 : Fin (n + 4)).succAbove j).val = 0 := by
        simp only [Fin.succAbove]
        have hlt : j.castSucc < (1 : Fin (n + 4)) := by
          rw [Fin.lt_def]; change j.val < (1 : Fin (n + 4)).val; omega
        simp only [hlt, ↓reduceIte, Fin.val_castSucc, hj0]
      simp [hj0, hs]
    · have hs : ((1 : Fin (n + 4)).succAbove j).val = j.val + 1 := by
        simp only [Fin.succAbove]
        have hnotlt : ¬(j.castSucc < (1 : Fin (n + 4))) := by
          rw [Fin.lt_def]; change ¬(j.val < (1 : Fin (n + 4)).val); omega
        simp only [hnotlt, ↓reduceIte, Fin.val_succ]
      rw [hs]; simp only [show ¬(j.val + 1 ≤ 1) by omega, ↓reduceIte]; omega

private lemma stdSimplexJoinIso_delta1 (n : ℕ) :
    simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
        (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom =
      (stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).hom ≫
        SSet.stdSimplex.δ (1 : Fin (n + 4)) := by
  unfold stdSimplexJoinIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc]
  change (simplicialJoinMap (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))) (𝟙 (Δ[n] : SSet.{u})) ≫
      (simplicialJoinStdSimplexIsoNat.{u} (1 + 1) n).hom) ≫ _ = _
  rw [simplicialJoinStdSimplexIsoNat_naturality_leftCoface 1 n 1, Category.assoc, Category.assoc]
  congr 1
  rw [SSet.stdSimplex.mapIso_hom, SSet.stdSimplex.mapIso_hom]
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
    SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin (n + 4)))
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    eqToIso.hom, SimplexCategory.δ]
  have heq1 : ∀ {a b : SimplexCategory} (h : a = b) (x : Fin (a.len + 1)),
      ((eqToHom h).toOrderHom x).val = x.val := by
    rintro k _ rfl x; rfl
  rw [heq1, heq1]
  change ((⟨(1 : Fin 3).val, by omega⟩ : Fin (1 + n + 3)).succAbove i).val =
    ((1 : Fin (n + 4)).succAbove
      ((eqToHom (congrArg SimplexCategory.mk (by omega : 1 + n + 1 = n + 2))).toOrderHom i)).val
  simp only [Fin.succAbove]
  have h1a : (1 : Fin (n + 4)).val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
  have hiff : i.castSucc < (⟨(1 : Fin 3).val, by omega⟩ : Fin (1 + n + 3)) ↔
      ((eqToHom (congrArg SimplexCategory.mk (by omega : 1 + n + 1 = n + 2))).toOrderHom i).castSucc <
        (1 : Fin (n + 4)) := by
    rw [Fin.lt_def, Fin.lt_def]
    change i.val < 1 ↔ ((eqToHom (congrArg SimplexCategory.mk (by omega : 1 + n + 1 = n + 2))).toOrderHom i).val < (1 : Fin (n + 4)).val
    rw [heq1, h1a]
  split_ifs with h1 h2 h2
  · simp only [Fin.val_castSucc, heq1]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp only [Fin.val_succ, heq1]

/-- Canonical isomorphism `SquareShape ⋆ Δ[n] ≅ arrowDomStage2Subcomplex n`. -/
private noncomputable def joinSquareIsoStage2 (n : ℕ) :
    simplicialJoin SquareShape.{u} (Δ[n] : SSet.{u}) ≅
      (arrowDomStage2Subcomplex.{u} n : SSet.{u}) := by
  let hpoL := simplicialJoin_map_isPushout_left.{u} (Y := (Δ[n] : SSet.{u})) squareShape_isPushout.{u}
  let eInf : ((SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n) ⊓
        SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n) : _) : SSet.{u}) ≅
      (SSet.Subcomplex.ofSimplex (stage2Diag.{u} n) : SSet.{u}) :=
    { hom := SSet.Subcomplex.homOfLE (stage2Sigma0_inf_sigma1.{u} n).le
      inv := SSet.Subcomplex.homOfLE (stage2Sigma0_inf_sigma1.{u} n).ge
      hom_inv_id := by simp [SSet.Subcomplex.homOfLE_comp]
      inv_hom_id := by simp [SSet.Subcomplex.homOfLE_comp] }
  let hpoR : IsPushout
      (eInf.inv ≫ SSet.Subcomplex.homOfLE (inf_le_left :
        SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n) ⊓
          SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n) ≤
        SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n)))
      (eInf.inv ≫ SSet.Subcomplex.homOfLE (inf_le_right :
        SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n) ⊓
          SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n) ≤
        SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n)))
      (SSet.Subcomplex.homOfLE (le_sup_left :
        SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n) ≤
        arrowDomStage2Subcomplex.{u} n))
      (SSet.Subcomplex.homOfLE (le_sup_right :
        SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n) ≤
        arrowDomStage2Subcomplex.{u} n)) :=
    (subcomplex_sup_isPushout.{u}
      (SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n))
      (SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n))).of_iso
      eInf
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [eInf, SSet.Subcomplex.homOfLE_comp])
      (by simp [eInf, SSet.Subcomplex.homOfLE_comp])
      (by simp) (by simp)
  let iD : simplicialJoin (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u}) ≅
      (SSet.Subcomplex.ofSimplex (stage2Diag.{u} n) : SSet.{u}) :=
    stdSimplexJoinIso.{u} 1 n (n + 2) (by omega) ≪≫
      isoOfSimplexOfStrictMono.{u} (stage2Diag.{u} n) (stage2Diag_strictMono.{u} n)
  let i0 : simplicialJoin (Δ[2] : SSet.{u}) (Δ[n] : SSet.{u}) ≅
      (SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n) : SSet.{u}) :=
    stdSimplexJoinIso.{u} 2 n (n + 3) (by omega) ≪≫
      isoOfSimplexOfStrictMono.{u} (stage2Sigma0.{u} n) (stage2Sigma0_strictMono.{u} n)
  let i1 : simplicialJoin (Δ[2] : SSet.{u}) (Δ[n] : SSet.{u}) ≅
      (SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n) : SSet.{u}) :=
    stdSimplexJoinIso.{u} 2 n (n + 3) (by omega) ≪≫
      isoOfSimplexOfStrictMono.{u} (stage2Sigma1.{u} n) (stage2Sigma1_strictMono.{u} n)
  have hsq0 : simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫ i0.hom =
      iD.hom ≫ eInf.inv ≫
        SSet.Subcomplex.homOfLE inf_le_left := by
    rw [← cancel_mono (SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n)).ι]
    dsimp only [i0, iD]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc]
    have hι0 : (isoOfSimplexOfStrictMono.{u} (stage2Sigma0.{u} n) (stage2Sigma0_strictMono.{u} n)).hom ≫
        (SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n)).ι =
        SSet.yonedaEquiv.symm (stage2Sigma0.{u} n) := by
      dsimp [isoOfSimplexOfStrictMono]
    have hιD : (isoOfSimplexOfStrictMono.{u} (stage2Diag.{u} n) (stage2Diag_strictMono.{u} n)).hom ≫
        eInf.inv ≫
        SSet.Subcomplex.homOfLE inf_le_left ≫
        (SSet.Subcomplex.ofSimplex (stage2Sigma0.{u} n)).ι =
        SSet.yonedaEquiv.symm (stage2Diag.{u} n) := by
      dsimp only [eInf]
      rw [SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι]
      dsimp [isoOfSimplexOfStrictMono]
    rw [hι0, ← Category.assoc, stdSimplexJoinIso_delta1, Category.assoc, stage2Diag_eq_delta1_sigma0,
      Category.assoc, Category.assoc, hιD]
  have hsq1 : simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫ i1.hom =
      iD.hom ≫ eInf.inv ≫
        SSet.Subcomplex.homOfLE inf_le_right := by
    rw [← cancel_mono (SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n)).ι]
    dsimp only [i1, iD]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc]
    have hι1 : (isoOfSimplexOfStrictMono.{u} (stage2Sigma1.{u} n) (stage2Sigma1_strictMono.{u} n)).hom ≫
        (SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n)).ι =
        SSet.yonedaEquiv.symm (stage2Sigma1.{u} n) := by
      dsimp [isoOfSimplexOfStrictMono]
    have hιD : (isoOfSimplexOfStrictMono.{u} (stage2Diag.{u} n) (stage2Diag_strictMono.{u} n)).hom ≫
        eInf.inv ≫
        SSet.Subcomplex.homOfLE inf_le_right ≫
        (SSet.Subcomplex.ofSimplex (stage2Sigma1.{u} n)).ι =
        SSet.yonedaEquiv.symm (stage2Diag.{u} n) := by
      dsimp only [eInf]
      rw [SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι]
      dsimp [isoOfSimplexOfStrictMono]
    rw [hι1, ← Category.assoc, stdSimplexJoinIso_delta1, Category.assoc, stage2Diag_eq_delta1_sigma1,
      Category.assoc, Category.assoc, hιD]
  have hhom_cond : simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
        (i0.hom ≫ SSet.Subcomplex.homOfLE le_sup_left) =
      simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
        (i1.hom ≫ SSet.Subcomplex.homOfLE le_sup_right) := by
    calc simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
          (i0.hom ≫ SSet.Subcomplex.homOfLE le_sup_left)
        = (simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫ i0.hom) ≫
            SSet.Subcomplex.homOfLE le_sup_left := (Category.assoc _ _ _).symm
      _ = iD.hom ≫ (eInf.inv ≫ SSet.Subcomplex.homOfLE inf_le_left) ≫
            SSet.Subcomplex.homOfLE le_sup_left := by rw [hsq0]; simp only [Category.assoc]
      _ = iD.hom ≫ (eInf.inv ≫ SSet.Subcomplex.homOfLE inf_le_right) ≫
            SSet.Subcomplex.homOfLE le_sup_right := by rw [hpoR.w]
      _ = (simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫ i1.hom) ≫
            SSet.Subcomplex.homOfLE le_sup_right := by rw [hsq1]; simp only [Category.assoc]
      _ = simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
          (i1.hom ≫ SSet.Subcomplex.homOfLE le_sup_right) := Category.assoc _ _ _
  have hinv_cond : (eInf.inv ≫
        SSet.Subcomplex.homOfLE inf_le_left) ≫
        (i0.inv ≫ simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u}))) =
      (eInf.inv ≫
        SSet.Subcomplex.homOfLE inf_le_right) ≫
        (i1.inv ≫ simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u}))) := by
    rw [← cancel_epi iD.hom]
    calc iD.hom ≫ (eInf.inv ≫ SSet.Subcomplex.homOfLE inf_le_left) ≫
          i0.inv ≫ simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u}))
        = (iD.hom ≫ eInf.inv ≫ SSet.Subcomplex.homOfLE inf_le_left) ≫
            i0.inv ≫ simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
            simp only [Category.assoc]
      _ = simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
            simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
            rw [← hsq0, Category.assoc, Iso.hom_inv_id_assoc]
      _ = simplicialJoinMap (SSet.stdSimplex.δ (1 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
            simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := hpoL.w
      _ = (iD.hom ≫ eInf.inv ≫ SSet.Subcomplex.homOfLE inf_le_right) ≫
            i1.inv ≫ simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
            rw [← hsq1, Category.assoc, Iso.hom_inv_id_assoc]
      _ = iD.hom ≫ (eInf.inv ≫ SSet.Subcomplex.homOfLE inf_le_right) ≫
          i1.inv ≫ simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
            simp only [Category.assoc]
  let hom : simplicialJoin SquareShape.{u} (Δ[n] : SSet.{u}) ⟶
      (arrowDomStage2Subcomplex.{u} n : SSet.{u}) :=
    hpoL.desc (i0.hom ≫ SSet.Subcomplex.homOfLE le_sup_left)
    (i1.hom ≫ SSet.Subcomplex.homOfLE le_sup_right) hhom_cond
  let inv : (arrowDomStage2Subcomplex.{u} n : SSet.{u}) ⟶
      simplicialJoin SquareShape.{u} (Δ[n] : SSet.{u}) :=
    hpoR.desc
    (i0.inv ≫ simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})))
    (i1.inv ≫ simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})))
    hinv_cond
  exact
    { hom := hom
      inv := inv
      hom_inv_id := by
        apply hpoL.hom_ext
        · dsimp only [hom, inv]
          rw [Category.comp_id, ← Category.assoc, hpoL.inl_desc, Category.assoc, hpoR.inl_desc,
            Iso.hom_inv_id_assoc]
        · dsimp only [hom, inv]
          rw [Category.comp_id, ← Category.assoc, hpoL.inr_desc, Category.assoc, hpoR.inr_desc,
            Iso.hom_inv_id_assoc]
      inv_hom_id := by
        apply hpoR.hom_ext
        · dsimp only [hom, inv]
          rw [Category.comp_id, ← Category.assoc, hpoR.inl_desc, Category.assoc, hpoL.inl_desc,
            Iso.inv_hom_id_assoc]
        · dsimp only [hom, inv]
          rw [Category.comp_id, ← Category.assoc, hpoR.inr_desc, Category.assoc, hpoL.inr_desc,
            Iso.inv_hom_id_assoc] }

private lemma joinSquareIsoStage2_hom_lower (n : ℕ) :
    simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
        (𝟙 (Δ[n] : SSet.{u})) ≫
      (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι =
    (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom ≫
      SSet.yonedaEquiv.symm (stage2Sigma0.{u} n) := by
  dsimp only [joinSquareIsoStage2]
  rw [← Category.assoc, IsPushout.inl_desc, Category.assoc, SSet.Subcomplex.homOfLE_ι]
  dsimp [isoOfSimplexOfStrictMono]
  rw [Category.assoc, SSet.Subcomplex.lift_ι]

private lemma joinSquareIsoStage2_hom_upper (n : ℕ) :
    simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
        (𝟙 (Δ[n] : SSet.{u})) ≫
      (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι =
    (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom ≫
      SSet.yonedaEquiv.symm (stage2Sigma1.{u} n) := by
  dsimp only [joinSquareIsoStage2]
  rw [← Category.assoc, IsPushout.inr_desc, Category.assoc, SSet.Subcomplex.homOfLE_ι]
  dsimp [isoOfSimplexOfStrictMono]
  rw [Category.assoc, SSet.Subcomplex.lift_ι]

private def stdSimplexFrontEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun t : Fin 2 ↦ ⟨t.val, by change t.val < n + 3; omega⟩, fun _ _ hij ↦ hij⟩)

private lemma joinSquareIsoStage2_leftInclusion (n : ℕ) :
    simplicialJoinLeftInclusion SquareShape.{u} (Δ[n] : SSet.{u}) ≫
      (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι =
    squareShapeIsoDeltaOneProd.{u}.hom ≫
      ((𝟙 (Δ[1] : SSet.{u})) ⊗ₘ stdSimplexFrontEdge.{u} n) := by
  have heq1 : ∀ {a b : SimplexCategory} (h : a = b) (x : Fin (a.len + 1)),
      ((eqToHom h).toOrderHom x).val = x.val := by
    rintro a _ rfl x; rfl
  apply squareShape_isPushout.{u}.hom_ext
  · rw [← Category.assoc, ← Category.assoc, ← simplicialJoinLeftInclusion_naturality,
      Category.assoc, Category.assoc, joinSquareIsoStage2_hom_lower,
      ← Category.assoc, ← Category.assoc]
    rw [Category.assoc prodDelta1LowerTriangle, Iso.inv_hom_id, Category.comp_id]
    unfold stdSimplexJoinIso
    rw [Iso.trans_hom, ← Category.assoc, simplicialJoinLeftInclusion_stdSimplex,
      Category.assoc, SSet.stdSimplex.mapIso_hom]
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro j
    · change SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1
          ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
            ((standardJoinLeftOperator 2 n).toOrderHom j)) =
        SSet.stdSimplex.objEquiv (SSet.yonedaEquiv prodDelta1LowerTriangle.{u}).1 j
      rw [stage2Sigma0_fst]
      have hval : ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
          ((standardJoinLeftOperator 2 n).toOrderHom j)).val = j.val := by
        rw [heq1]; rfl
      rw [hval]
      fin_cases j <;> rfl
    · apply Fin.ext
      change (SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2
          ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
            ((standardJoinLeftOperator 2 n).toOrderHom j))).val = _
      rw [stage2Sigma0_snd_val]
      have hval : ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
          ((standardJoinLeftOperator 2 n).toOrderHom j)).val = j.val := by
        rw [heq1]; rfl
      rw [hval]
      fin_cases j <;> rfl
  · rw [← Category.assoc, ← Category.assoc, ← simplicialJoinLeftInclusion_naturality,
      Category.assoc, Category.assoc, joinSquareIsoStage2_hom_upper,
      ← Category.assoc, ← Category.assoc]
    rw [Category.assoc prodDelta1UpperTriangle, Iso.inv_hom_id, Category.comp_id]
    unfold stdSimplexJoinIso
    rw [Iso.trans_hom, ← Category.assoc, simplicialJoinLeftInclusion_stdSimplex,
      Category.assoc, SSet.stdSimplex.mapIso_hom]
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro j
    · change SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1
          ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
            ((standardJoinLeftOperator 2 n).toOrderHom j)) =
        SSet.stdSimplex.objEquiv (SSet.yonedaEquiv prodDelta1UpperTriangle.{u}).1 j
      rw [stage2Sigma1_fst]
      have hval : ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
          ((standardJoinLeftOperator 2 n).toOrderHom j)).val = j.val := by
        rw [heq1]; rfl
      rw [hval]
      fin_cases j <;> rfl
    · apply Fin.ext
      change (SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2
          ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
            ((standardJoinLeftOperator 2 n).toOrderHom j))).val = _
      rw [stage2Sigma1_snd_val]
      have hval : ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
          ((standardJoinLeftOperator 2 n).toOrderHom j)).val = j.val := by
        rw [heq1]; rfl
      rw [hval]
      fin_cases j <;> rfl

/-- General transpose of a lifting property against `diagramUnderRestriction j a`:
given `HasLiftingProperty (SSet.boundary n).ι (diagramUnderRestriction j a)`, any pair of
compatible maps `gBdy : K ⋆ˢ ∂Δ[n] ⟶ Q` and `gSub : K' ⋆ˢ Δ[n] ⟶ Q` restricting to `a` on `K`
extends to `g : K ⋆ˢ Δ[n] ⟶ Q`. -/
private lemma join_extension_of_diagramUnderRestriction_lift
    {Q K K' : SSet.{u}} (j : K' ⟶ K) (a : K ⟶ Q) (n : ℕ)
    [HasLiftingProperty (SSet.boundary.{u} n).ι (diagramUnderRestriction j a)]
    (gBdy : simplicialJoin K (SSet.boundary.{u} n : SSet.{u}) ⟶ Q)
    (gSub : simplicialJoin K' (Δ[n] : SSet.{u}) ⟶ Q)
    (hleft_bdy : simplicialJoinLeftInclusion K (SSet.boundary.{u} n : SSet.{u}) ≫ gBdy = a)
    (hleft_sub : simplicialJoinLeftInclusion K' (Δ[n] : SSet.{u}) ≫ gSub = j ≫ a)
    (hcompat : simplicialJoinMap j (𝟙 (SSet.boundary.{u} n : SSet.{u})) ≫ gBdy =
      simplicialJoinMap (𝟙 K') (SSet.boundary.{u} n).ι ≫ gSub) :
    ∃ g : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ Q,
      simplicialJoinMap (𝟙 K) (SSet.boundary.{u} n).ι ≫ g = gBdy ∧
      simplicialJoinMap j (𝟙 (Δ[n] : SSet.{u})) ≫ g = gSub := by
  let F := emptyAugmentation.{u}.obj K
  let F' := emptyAugmentation.{u}.obj K'
  let G := emptyAugmentation.{u}.obj Q
  let aMap := emptyAugmentation.{u}.map a
  let ajMap := emptyAugmentation.{u}.map (j ≫ a)
  let _ := augmentedDayConvolution F (emptyAugmentation.{u}.obj (SSet.boundary.{u} n : SSet.{u}))
  let _ := augmentedDayConvolution F' (emptyAugmentation.{u}.obj (SSet.boundary.{u} n : SSet.{u}))
  let _ := augmentedDayConvolution F (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u}))
  let _ := augmentedDayConvolution F' (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u}))
  let φ := fixedBaseDayConvolutionMapOfJoin gBdy a hleft_bdy
  let ψ := fixedBaseDayConvolutionMapOfJoin gSub (j ≫ a) hleft_sub
  let fBdy : (SSet.boundary.{u} n : SSet.{u}) ⟶ diagramUnderSlice Q K a :=
    (relativeDaySliceOverMapFixedBaseEquiv F G (SSet.boundary.{u} n : SSet.{u}) aMap).symm φ
  let fSub : (Δ[n] : SSet.{u}) ⟶ diagramUnderSlice Q K' (j ≫ a) :=
    (relativeDaySliceOverMapFixedBaseEquiv F' G (Δ[n] : SSet.{u}) ajMap).symm ψ
  have hsq_w : fBdy ≫ diagramUnderRestriction j a = (SSet.boundary.{u} n).ι ≫ fSub := by
    apply (relativeDaySliceOverMapFixedBaseEquiv F' G (SSet.boundary.{u} n : SSet.{u}) ajMap).injective
    apply Subtype.ext
    rw [relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction,
      relativeDaySliceOverMapFixedBaseEquiv_precomp_fst]
    dsimp only [fBdy, fSub]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply augmentedMapToEmptyAugmentation_ext
    have hφ : forgetAugmentation.{u}.map φ.1 = gBdy :=
      forgetAugmentation_augmentedJoinMapOfUnderlying K (SSet.boundary.{u} n : SSet.{u}) Q gBdy
    have hψ : forgetAugmentation.{u}.map ψ.1 = gSub :=
      forgetAugmentation_augmentedJoinMapOfUnderlying K' (Δ[n] : SSet.{u}) Q gSub
    have hmap1 : forgetAugmentation.{u}.map
        (CategoryTheory.MonoidalCategory.DayConvolution.map
          (emptyAugmentation.{u}.map j) (𝟙 (emptyAugmentation.{u}.obj (SSet.boundary.{u} n : SSet.{u}))) ≫ φ.1) =
        forgetAugmentation.{u}.map
          (CategoryTheory.MonoidalCategory.DayConvolution.map
            (emptyAugmentation.{u}.map j) (𝟙 (emptyAugmentation.{u}.obj (SSet.boundary.{u} n : SSet.{u})))) ≫
          forgetAugmentation.{u}.map φ.1 := Functor.map_comp _ _ _
    have hmap2 : forgetAugmentation.{u}.map
        ((augmentedDayTensorLeft F').map (emptyAugmentation.{u}.map (SSet.boundary.{u} n).ι) ≫ ψ.1) =
        forgetAugmentation.{u}.map
          ((augmentedDayTensorLeft F').map (emptyAugmentation.{u}.map (SSet.boundary.{u} n).ι)) ≫
          forgetAugmentation.{u}.map ψ.1 := Functor.map_comp _ _ _
    have hL : forgetAugmentation.{u}.map
        (CategoryTheory.MonoidalCategory.DayConvolution.map
          (emptyAugmentation.{u}.map j) (𝟙 (emptyAugmentation.{u}.obj (SSet.boundary.{u} n : SSet.{u})))) =
        simplicialJoinMap j (𝟙 (SSet.boundary.{u} n : SSet.{u})) := by
      unfold simplicialJoinMap; rw [emptyAugmentation.map_id]; rfl
    have hR : forgetAugmentation.{u}.map
        ((augmentedDayTensorLeft F').map (emptyAugmentation.{u}.map (SSet.boundary.{u} n).ι)) =
        simplicialJoinMap (𝟙 K') (SSet.boundary.{u} n).ι :=
      (simplicialJoinMap_id_eq_augmentedDayTensorLeft_map K' (SSet.boundary.{u} n).ι).symm
    exact (hmap1.trans ((congrArg₂ (· ≫ ·) hL hφ).trans hcompat)).trans
      ((congrArg₂ (· ≫ ·) hR.symm hψ.symm).trans hmap2.symm)
  let sqLift : CommSq fBdy (SSet.boundary.{u} n).ι (diagramUnderRestriction j a) fSub := ⟨hsq_w⟩
  let l : (Δ[n] : SSet.{u}) ⟶ diagramUnderSlice Q K a := sqLift.lift
  let Φ := (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) aMap) l
  let g : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ Q := forgetAugmentation.{u}.map Φ.1
  refine ⟨g, ?_, ?_⟩
  · have hl := congrArg (fun k ↦ ((relativeDaySliceOverMapFixedBaseEquiv F G
        (SSet.boundary.{u} n : SSet.{u}) aMap) k).1) sqLift.fac_left
    rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst] at hl
    dsimp only [fBdy] at hl
    rw [Equiv.apply_symm_apply] at hl
    have hl' := congrArg (forgetAugmentation.{u}.map) hl
    erw [Functor.map_comp] at hl'
    have hR : forgetAugmentation.{u}.map
        ((augmentedDayTensorLeft F).map (emptyAugmentation.{u}.map (SSet.boundary.{u} n).ι)) =
        simplicialJoinMap (𝟙 K) (SSet.boundary.{u} n).ι :=
      (simplicialJoinMap_id_eq_augmentedDayTensorLeft_map K (SSet.boundary.{u} n).ι).symm
    rw [hR] at hl'
    exact hl'.trans (forgetAugmentation_augmentedJoinMapOfUnderlying K (SSet.boundary.{u} n : SSet.{u}) Q gBdy)
  · have hr := congrArg (fun k ↦ ((relativeDaySliceOverMapFixedBaseEquiv F' G
        (Δ[n] : SSet.{u}) ajMap) k).1) sqLift.fac_right
    rw [relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction] at hr
    dsimp only [fSub] at hr
    rw [Equiv.apply_symm_apply] at hr
    have hr' := congrArg (forgetAugmentation.{u}.map) hr
    erw [Functor.map_comp] at hr'
    have hL : forgetAugmentation.{u}.map
        (CategoryTheory.MonoidalCategory.DayConvolution.map
          (emptyAugmentation.{u}.map j) (𝟙 (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u})))) =
        simplicialJoinMap j (𝟙 (Δ[n] : SSet.{u})) := by
      unfold simplicialJoinMap; rw [emptyAugmentation.map_id]; rfl
    rw [hL] at hr'
    exact hr'.trans (forgetAugmentation_augmentedJoinMapOfUnderlying K' (Δ[n] : SSet.{u}) Q gSub)

private lemma squareUpperTriangleInclusion_eq :
    squareUpperTriangleInclusion.{u} =
      prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv := by
  rw [Iso.eq_comp_inv]
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro j <;> fin_cases j <;> rfl

private lemma squareLowerTriangleInclusion_eq :
    squareLowerTriangleInclusion.{u} =
      prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv := by
  rw [Iso.eq_comp_inv]
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro j <;> fin_cases j <;> rfl

private lemma stdSimplexJoinIso_delta2 (n : ℕ) :
    simplicialJoinMap (SSet.stdSimplex.δ (2 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
        (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom =
      (stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).hom ≫
        SSet.stdSimplex.δ (2 : Fin (n + 4)) := by
  unfold stdSimplexJoinIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc]
  change (simplicialJoinMap (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))) (𝟙 (Δ[n] : SSet.{u})) ≫
      (simplicialJoinStdSimplexIsoNat.{u} (1 + 1) n).hom) ≫ _ = _
  rw [simplicialJoinStdSimplexIsoNat_naturality_leftCoface 1 n 2, Category.assoc, Category.assoc]
  congr 1
  rw [SSet.stdSimplex.mapIso_hom, SSet.stdSimplex.mapIso_hom]
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
    SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin (n + 4)))
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    eqToIso.hom, SimplexCategory.δ]
  have heq1 : ∀ {a b : SimplexCategory} (h : a = b) (x : Fin (a.len + 1)),
      ((eqToHom h).toOrderHom x).val = x.val := by
    rintro a _ rfl x; rfl
  rw [heq1, heq1]
  change ((⟨(2 : Fin 3).val, by omega⟩ : Fin (1 + n + 3)).succAbove i).val =
    ((2 : Fin (n + 4)).succAbove
      ((eqToHom (congrArg SimplexCategory.mk (by omega : 1 + n + 1 = n + 2))).toOrderHom i)).val
  simp only [Fin.succAbove]
  have h2a : (2 : Fin (n + 4)).val = 2 := Nat.mod_eq_of_lt (show 2 < n + 4 by omega)
  have hiff : i.castSucc < (⟨(2 : Fin 3).val, by omega⟩ : Fin (1 + n + 3)) ↔
      ((eqToHom (congrArg SimplexCategory.mk (by omega : 1 + n + 1 = n + 2))).toOrderHom i).castSucc <
        (2 : Fin (n + 4)) := by
    rw [Fin.lt_def, Fin.lt_def]
    change i.val < 2 ↔ ((eqToHom (congrArg SimplexCategory.mk (by omega : 1 + n + 1 = n + 2))).toOrderHom i).val < (2 : Fin (n + 4)).val
    rw [heq1, h2a]
  split_ifs with h1 h2 h2
  · simp only [Fin.val_castSucc, heq1]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp only [Fin.val_succ, heq1]

private lemma stage2PushoutCorner_factors_mid (n : ℕ) :
    ∃ f : simplicialJoin PushoutCornerShape.{u} (Δ[n] : SSet.{u}) ⟶
        (arrowDomMidSubcomplex.{u} n : SSet.{u}),
      f ≫ (arrowDomMidSubcomplex.{u} n).ι =
        simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
          (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι := by
  let hpoP := simplicialJoin_map_isPushout_left.{u} (Y := (Δ[n] : SSet.{u})) pushoutCornerShape_isPushout.{u}
  have hL_mem : SSet.Subcomplex.range
      (simplicialJoinMap pushoutCornerLeftInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
        simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
          (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι) ≤
      arrowDomMidSubcomplex.{u} n := by
    rw [← Category.assoc, ← simplicialJoinMap_comp', Category.comp_id,
      pushoutCornerLeftInclusion_comp_pushoutCornerInclusion, squareUpperTriangleInclusion_eq]
    have hsp : simplicialJoinMap (SSet.stdSimplex.δ (2 : Fin 3) ≫
          (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)) (𝟙 (Δ[n] : SSet.{u})) =
        simplicialJoinMap (SSet.stdSimplex.δ (2 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
          simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
      rw [← simplicialJoinMap_comp', Category.comp_id]
    rw [hsp, Category.assoc, joinSquareIsoStage2_hom_lower, ← Category.assoc, stdSimplexJoinIso_delta2, Category.assoc]
    rintro U _ ⟨x, rfl⟩
    right
    intro ⟨i, hi⟩
    set k := (2 : Fin (n + 4)).succAbove
      (SSet.stdSimplex.objEquiv ((stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).hom.app U x) i)
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.snd hi
    change SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).1 k = 1 at h1
    change SSet.stdSimplex.objEquiv (stage2Sigma0.{u} n).2 k = 1 at h2
    rw [stage2Sigma0_fst] at h1
    have h2v := congrArg Fin.val h2
    rw [stage2Sigma0_snd_val] at h2v
    have h1m : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (show 1 < n + 3 by omega)
    rw [h1m] at h2v
    have hne2 : k.val ≠ 2 := by
      intro hk2
      have hne := Fin.succAbove_ne (2 : Fin (n + 4))
        (SSet.stdSimplex.objEquiv ((stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).hom.app U x) i)
      apply hne; apply Fin.ext; rw [hk2]; exact (Nat.mod_eq_of_lt (show 2 < n + 4 by omega)).symm
    by_cases hk : k.val ≤ 1
    · simp [hk] at h2v
    · simp [hk] at h2v; omega
  have hR_mem : SSet.Subcomplex.range
      (simplicialJoinMap pushoutCornerRightInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
        simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
          (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι) ≤
      arrowDomMidSubcomplex.{u} n := by
    rw [← Category.assoc, ← simplicialJoinMap_comp', Category.comp_id,
      pushoutCornerRightInclusion_comp_pushoutCornerInclusion, squareLowerTriangleInclusion_eq]
    have hsp : simplicialJoinMap (SSet.stdSimplex.δ (2 : Fin 3) ≫
          (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)) (𝟙 (Δ[n] : SSet.{u})) =
        simplicialJoinMap (SSet.stdSimplex.δ (2 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
          simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
      rw [← simplicialJoinMap_comp', Category.comp_id]
    rw [hsp, Category.assoc, joinSquareIsoStage2_hom_upper, ← Category.assoc, stdSimplexJoinIso_delta2, Category.assoc]
    rintro U _ ⟨x, rfl⟩
    right
    intro ⟨i, hi⟩
    set k := (2 : Fin (n + 4)).succAbove
      (SSet.stdSimplex.objEquiv ((stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).hom.app U x) i)
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.snd hi
    change SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).1 k = 1 at h1
    change SSet.stdSimplex.objEquiv (stage2Sigma1.{u} n).2 k = 1 at h2
    rw [stage2Sigma1_fst] at h1
    have h2v := congrArg Fin.val h2
    rw [stage2Sigma1_snd_val] at h2v
    have h1m : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (show 1 < n + 3 by omega)
    rw [h1m] at h2v
    have hne2 : k.val ≠ 2 := by
      intro hk2
      have hne := Fin.succAbove_ne (2 : Fin (n + 4))
        (SSet.stdSimplex.objEquiv ((stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).hom.app U x) i)
      apply hne; apply Fin.ext; rw [hk2]; exact (Nat.mod_eq_of_lt (show 2 < n + 4 by omega)).symm
    by_cases hk : k.val ≤ 1
    · simp [hk] at h1
    · simp [hk] at h2v; omega
  let fL := SSet.Subcomplex.lift _ hL_mem
  let fR := SSet.Subcomplex.lift _ hR_mem
  refine ⟨hpoP.desc fL fR (by
    rw [← cancel_mono (arrowDomMidSubcomplex.{u} n).ι, Category.assoc, Category.assoc,
      SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    simpa only [Category.assoc] using congrArg (· ≫ (simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫ (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι)) hpoP.w), ?_⟩
  apply hpoP.hom_ext
  · rw [← Category.assoc, hpoP.inl_desc, SSet.Subcomplex.lift_ι]
  · rw [← Category.assoc, hpoP.inr_desc, SSet.Subcomplex.lift_ι]

set_option maxHeartbeats 600000 in
private lemma stage2Boundary_factors_mid (n : ℕ) :
    ∃ f : simplicialJoin SquareShape.{u} (SSet.boundary.{u} n : SSet.{u}) ⟶
        (arrowDomMidSubcomplex.{u} n : SSet.{u}),
      f ≫ (arrowDomMidSubcomplex.{u} n).ι =
        simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} n).ι ≫
          (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι := by
  let hpoB := simplicialJoin_map_isPushout_left.{u}
    (Y := (SSet.boundary.{u} n : SSet.{u})) squareShape_isPushout.{u}
  have hjoin_bdy : ∀ (σ : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋n + 3⦌)
      (hσ_snd : ∀ k : Fin (n + 4), 2 ≤ k.val → (SSet.stdSimplex.objEquiv σ.2 k).val = k.val - 1)
      (hσ_snd_le : ∀ k : Fin (n + 4), k.val ≤ 1 → (SSet.stdSimplex.objEquiv σ.2 k).val ≤ 1)
      (U : SimplexCategoryᵒᵖ) (x : (simplicialJoin (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u})).obj U),
      ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
        (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom ≫
          SSet.yonedaEquiv.symm σ).app U x) ∈ (arrowDomMidSubcomplex.{u} n).obj U := by
    intro σ hσ_snd hσ_snd_le U x
    left
    right
    set s : (Δ[n + 3] : SSet.{u}).obj U :=
      ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
        (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom).app U x)
    suffices ∃ k : Fin (n + 4), 3 ≤ k.val ∧ ∀ i, SSet.stdSimplex.objEquiv s i ≠ k by
      obtain ⟨k, hk3, hk⟩ := this
      refine ⟨⟨k.val - 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      intro i hi
      have hiv := congrArg Fin.val hi
      change (SSet.stdSimplex.objEquiv σ.2 (SSet.stdSimplex.objEquiv s i)).val = k.val - 1 at hiv
      by_cases hle : (SSet.stdSimplex.objEquiv s i).val ≤ 1
      · have := hσ_snd_le (SSet.stdSimplex.objEquiv s i) hle; omega
      · have hge : 2 ≤ (SSet.stdSimplex.objEquiv s i).val := by omega
        rw [hσ_snd _ hge] at hiv
        exact hk i (Fin.ext (by omega))
    let S_miss : SSet.Subcomplex (Δ[n + 3] : SSet.{u}) :=
      { obj := fun V ↦ {t | ∃ k : Fin (n + 4), 3 ≤ k.val ∧ ∀ i, SSet.stdSimplex.objEquiv t i ≠ k}
        map := fun θ t ⟨k, hk3, hk⟩ ↦ ⟨k, hk3, fun i ↦ hk (θ.unop.toOrderHom i)⟩ }
    change s ∈ S_miss.obj U
    have hmiss : ∀ (V : SimplexCategoryᵒᵖ)
        (y : (simplicialJoin (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u})).obj V),
        ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
          (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom).app V y) ∈ S_miss.obj V := by
      intro V y
      let F := emptyAugmentation.{u}.obj (Δ[2] : SSet.{u})
      let G := emptyAugmentation.{u}.obj (SSet.boundary.{u} n : SSet.{u})
      let GΔ := emptyAugmentation.{u}.obj (Δ[n] : SSet.{u})
      let _ := augmentedDayConvolution F G
      let _ := augmentedDayConvolution F GΔ
      let _ : (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).IsLeftKanExtension
          (CategoryTheory.MonoidalCategory.DayConvolution.unit F G) :=
        (augmentedDayConvolution F G).isPointwiseLeftKanExtensionUnit.isLeftKanExtension
      let Φ : CategoryTheory.MonoidalCategory.DayConvolution.convolution F G ⟶
          emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u}) :=
        augmentedJoinMapOfUnderlying (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u}) (Δ[n + 3] : SSet.{u})
          (simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
            (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom)
      let ψNat : (F ⊠ G) ⟶
          (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ ⋙
            emptyAugmentation.{u}.obj (S_miss : SSet.{u})) := by
        let _ : Unique (G.obj (op WithInitial.star)) :=
          (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal (SSet.boundary.{u} n : SSet.{u}))
        let _ : Unique ((emptyAugmentation.{u}.obj (S_miss : SSet.{u})).obj (op WithInitial.star)) :=
          (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal (S_miss : SSet.{u}))
        refine
          { app := fun ⟨a, b⟩ ↦ TypeCat.ofHom fun ⟨fa, gb⟩ ↦ ?_
            naturality := ?_ }
        · cases b with | op b =>
          cases b with
          | star =>
            cases a with | op a =>
            cases a with
            | star => exact emptyAugmentationStarPoint (S_miss : SSet.{u})
            | of A =>
              refine ⟨(Φ.app (op (WithInitial.of A ⊗ WithInitial.star)))
                ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                  (op (WithInitial.of A), op WithInitial.star) (fa, gb)), ?_⟩
              have hpt : (Φ.app (op (WithInitial.of A ⊗ WithInitial.star)))
                  ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                    (op (WithInitial.of A), op WithInitial.star) (fa, gb)) =
                  ((SSet.stdSimplex.map (standardJoinLeftOperator 2 n) ≫
                    (SSet.stdSimplex.mapIso (eqToIso (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3)))).hom).app
                    (op A) fa) := by
                have hunit := ConcreteCategory.congr_hom
                  (NatTrans.congr_app (forgetAugmentation_augmentedJoinMapOfUnderlying
                    (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u}) (Δ[n + 3] : SSet.{u})
                    (simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
                      (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom)) (op A))
                  ((simplicialJoinLeftInclusion (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u})).app (op A) fa)
                have hleft : simplicialJoinLeftInclusion (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u}) ≫
                    simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
                    (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom =
                    SSet.stdSimplex.map (standardJoinLeftOperator 2 n) ≫
                      (SSet.stdSimplex.mapIso (eqToIso (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3)))).hom := by
                  rw [← Category.assoc, simplicialJoinLeftInclusion_naturality, Category.id_comp]
                  unfold stdSimplexJoinIso
                  rw [Iso.trans_hom, ← Category.assoc, simplicialJoinLeftInclusion_stdSimplex]
                have hunit' : (Φ.app (op (WithInitial.of A ⊗ WithInitial.star)))
                    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                      (op (WithInitial.of A), op WithInitial.star) (fa, gb)) =
                    (forgetAugmentation.{u}.map Φ).app (op A)
                      ((simplicialJoinLeftInclusion (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u})).app (op A) fa) := by
                  dsimp only [simplicialJoinLeftInclusion, forgetAugmentation]
                  exact congrArg (Φ.app (op (WithInitial.of A)))
                    (congrArg ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                      (op (WithInitial.of A), op WithInitial.star))
                      (Prod.ext rfl (Subsingleton.elim gb default)))
                exact hunit'.trans (hunit.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hleft (op A)) fa))
              rw [hpt]
              refine ⟨⟨3, by omega⟩, le_rfl, fun i hi ↦ ?_⟩
              have hv := congrArg Fin.val hi
              have heq1 : ∀ {x y : SimplexCategory} (h : x = y) (t : Fin (x.len + 1)),
                  ((eqToHom h).toOrderHom t).val = t.val := by rintro x _ rfl t; rfl
              have hhv : ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + n + 1 = n + 3))).toOrderHom
                  ((standardJoinLeftOperator 2 n).toOrderHom (SSet.stdSimplex.objEquiv fa i))).val = 3 := hv
              rw [heq1] at hhv
              have hlt : (SSet.stdSimplex.objEquiv fa i).val < 3 := (SSet.stdSimplex.objEquiv fa i).isLt
              change (SSet.stdSimplex.objEquiv fa i).val = 3 at hhv
              omega
          | of B =>
            cases a with | op a =>
            cases a with
            | star =>
              refine ⟨(Φ.app (op (WithInitial.star ⊗ WithInitial.of B)))
                ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                  (op WithInitial.star, op (WithInitial.of B)) (fa, gb)), ?_⟩
              have hgb_bdy : gb.1 ∈ (SSet.boundary.{u} n).obj (op B) := gb.2
              have hnot_surj : ¬ Function.Surjective (SSet.stdSimplex.objEquiv gb.1).toOrderHom := by
                intro hsurj
                exact hgb_bdy hsurj
              unfold Function.Surjective at hnot_surj
              push Not at hnot_surj
              obtain ⟨r, hr⟩ := hnot_surj
              cases n with
              | zero =>
                exact absurd ((Fin.eq_zero _).trans (Fin.eq_zero r).symm) (hr 0)
              | succ m =>
                let ψ_ord : B ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
                  ⟨fun t ↦ if hlt : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val < r.val then
                      ⟨((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val, by
                        have hrlt : r.val < m + 2 := r.isLt; change _ < m + 1; omega⟩
                    else
                      ⟨((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val - 1, by
                        have hlt' : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val < m + 2 :=
                          ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).isLt
                        change _ < m + 1; omega⟩,
                   fun t₁ t₂ ht ↦ by
                    have hm : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₁).val ≤
                        ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₂).val :=
                      (SSet.stdSimplex.objEquiv gb.1).toOrderHom.monotone ht
                    have hne1 : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₁).val ≠ r.val :=
                      fun h ↦ hr t₁ (Fin.ext h)
                    have hne2 : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₂).val ≠ r.val :=
                      fun h ↦ hr t₂ (Fin.ext h)
                    change _ ≤ _; simp only [Fin.le_def]; split_ifs <;> dsimp only <;> omega⟩
                have hgb_fac : SSet.stdSimplex.objEquiv gb.1 = ψ_ord ≫ SimplexCategory.δ r := by
                  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
                  have hne : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val ≠ r.val :=
                    fun h ↦ hr t (Fin.ext h)
                  change ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val =
                    (r.succAbove (if hlt : _ then _ else _)).val
                  simp only [Fin.succAbove]
                  split_ifs with h1 <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega
                have hr_lt : r.val < m + 2 := r.isLt
                refine ⟨⟨3 + r.val, by omega⟩, by dsimp; omega, fun i hi ↦ ?_⟩
                have hfac_b : (SSet.boundary.{u} (m + 1)).ι.app (op B) gb =
                    (SSet.stdSimplex.δ r).app (op B) (SSet.stdSimplex.objEquiv.symm ψ_ord) := by
                  apply SSet.stdSimplex.objEquiv.injective
                  exact hgb_fac
                have hnat_r := simplicialJoinStdSimplexIsoNat_naturality_rightCoface.{u} 2 m r
                let _ := augmentedDayConvolution F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
                have hval_r : (Φ.app (op (WithInitial.star ⊗ WithInitial.of B)))
                    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                      (op WithInitial.star, op (WithInitial.of B)) (fa, gb)) =
                    ((SSet.stdSimplex.map (SimplexCategory.δ (⟨3 + r.val, by omega⟩ : Fin (2 + m + 3))) ≫
                      (SSet.stdSimplex.mapIso (eqToIso (congrArg SimplexCategory.mk (by omega : 2 + (m + 1) + 1 = m + 1 + 3)))).hom).app
                      (op B)
                      (((simplicialJoinStdSimplexIsoNat.{u} 2 m).hom).app (op B)
                        ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                          (op WithInitial.star, op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord)))) := by
                  have h1 : (CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F)
                      (emptyAugmentation.{u}.map (SSet.boundary.{u} (m + 1)).ι)).app
                      (op (WithInitial.star ⊗ WithInitial.of B))
                      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                        (op WithInitial.star, op (WithInitial.of B)) (fa, gb)) =
                    (CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F)
                      (emptyAugmentation.{u}.map (SSet.stdSimplex.δ r))).app
                      (op (WithInitial.star ⊗ WithInitial.of B))
                      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                        (op WithInitial.star, op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord)) := by
                    have hn1 := ConcreteCategory.congr_hom
                      (CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app (F := F) (G := G) (F' := F) (G' := GΔ)
                        (𝟙 F) (emptyAugmentation.{u}.map (SSet.boundary.{u} (m + 1)).ι)
                        (op WithInitial.star) (op (WithInitial.of B))) ((fa, gb) : (F ⊠ G).obj _)
                    have hn2 := ConcreteCategory.congr_hom
                      (CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app (F := F) (G := emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})) (F' := F) (G' := GΔ)
                        (𝟙 F) (emptyAugmentation.{u}.map (SSet.stdSimplex.δ r))
                        (op WithInitial.star) (op (WithInitial.of B))) ((fa, SSet.stdSimplex.objEquiv.symm ψ_ord) : (F ⊠ emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})).obj _)
                    exact hn1.trans (by
                      change ((CategoryTheory.MonoidalCategory.DayConvolution.unit F GΔ).app _ (fa, (SSet.boundary.{u} (m + 1)).ι.app (op B) gb)) = _
                      rw [hfac_b]; exact hn2.symm)
                  have hΦ_eq := ConcreteCategory.congr_hom
                    (NatTrans.congr_app (forgetAugmentation_augmentedJoinMapOfUnderlying
                      (Δ[2] : SSet.{u}) (SSet.boundary.{u} (m + 1) : SSet.{u}) (Δ[m + 1 + 3] : SSet.{u})
                      (simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} (m + 1)).ι ≫
                        (stdSimplexJoinIso.{u} 2 (m + 1) (m + 1 + 3) (by omega)).hom)) (op B))
                    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                      (op WithInitial.star, op (WithInitial.of B)) (fa, gb))
                  have h2 := congrArg ((stdSimplexJoinIso.{u} 2 (m + 1) (m + 1 + 3) (by omega)).hom.app (op B)) h1
                  have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app hnat_r (op B))
                    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                      (op WithInitial.star, op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord))
                  refine hΦ_eq.trans ?_
                  have h1' : ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} (m + 1)).ι).app (op B))
                      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op WithInitial.star, op (WithInitial.of B)) (fa, gb)) =
                    ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.stdSimplex.δ r)).app (op B))
                      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                        (op WithInitial.star, op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord)) := by
                    unfold simplicialJoinMap; rw [emptyAugmentation.map_id]; exact h1
                  exact (congrArg ((stdSimplexJoinIso.{u} 2 (m + 1) (m + 1 + 3) (by omega)).hom.app (op B)) h1').trans
                    (congrArg ((SSet.stdSimplex.mapIso _).hom.app (op B)) h3)
                rw [hval_r] at hi
                have hv := congrArg Fin.val hi
                have heq1 : ∀ {x y : SimplexCategory} (h : x = y) (t : Fin (x.len + 1)),
                    ((eqToHom h).toOrderHom t).val = t.val := by rintro x _ rfl t; rfl
                have hhv : ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + (m + 1) + 1 = m + 1 + 3))).toOrderHom
                    ((SimplexCategory.δ (⟨3 + r.val, by omega⟩ : Fin (2 + m + 3))).toOrderHom _)).val = 3 + r.val := hv
                rw [heq1] at hhv
                exact Fin.succAbove_ne (⟨3 + r.val, by omega⟩ : Fin (2 + m + 3)) _ (Fin.ext hhv)
            | of A =>
              refine ⟨(Φ.app (op (WithInitial.of A ⊗ WithInitial.of B)))
                ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                  (op (WithInitial.of A), op (WithInitial.of B)) (fa, gb)), ?_⟩
              have hgb_bdy : gb.1 ∈ (SSet.boundary.{u} n).obj (op B) := gb.2
              have hnot_surj : ¬ Function.Surjective (SSet.stdSimplex.objEquiv gb.1).toOrderHom := by
                intro hsurj
                exact hgb_bdy hsurj
              unfold Function.Surjective at hnot_surj
              push Not at hnot_surj
              obtain ⟨r, hr⟩ := hnot_surj
              cases n with
              | zero =>
                exact absurd ((Fin.eq_zero _).trans (Fin.eq_zero r).symm) (hr 0)
              | succ m =>
                let ψ_ord : B ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
                  ⟨fun t ↦ if hlt : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val < r.val then
                      ⟨((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val, by
                        have hrlt : r.val < m + 2 := r.isLt; change _ < m + 1; omega⟩
                    else
                      ⟨((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val - 1, by
                        have hlt' : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val < m + 2 :=
                          ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).isLt
                        change _ < m + 1; omega⟩,
                   fun t₁ t₂ ht ↦ by
                    have hm : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₁).val ≤
                        ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₂).val :=
                      (SSet.stdSimplex.objEquiv gb.1).toOrderHom.monotone ht
                    have hne1 : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₁).val ≠ r.val :=
                      fun h ↦ hr t₁ (Fin.ext h)
                    have hne2 : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t₂).val ≠ r.val :=
                      fun h ↦ hr t₂ (Fin.ext h)
                    change _ ≤ _; simp only [Fin.le_def]; split_ifs <;> dsimp only <;> omega⟩
                have hgb_fac : SSet.stdSimplex.objEquiv gb.1 = ψ_ord ≫ SimplexCategory.δ r := by
                  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
                  have hne : ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val ≠ r.val :=
                    fun h ↦ hr t (Fin.ext h)
                  change ((SSet.stdSimplex.objEquiv gb.1).toOrderHom t).val =
                    (r.succAbove (if hlt : _ then _ else _)).val
                  simp only [Fin.succAbove]
                  split_ifs with h1 <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega
                have hr_lt : r.val < m + 2 := r.isLt
                refine ⟨⟨3 + r.val, by omega⟩, by dsimp; omega, fun i hi ↦ ?_⟩
                have hfac_b : (SSet.boundary.{u} (m + 1)).ι.app (op B) gb =
                    (SSet.stdSimplex.δ r).app (op B) (SSet.stdSimplex.objEquiv.symm ψ_ord) := by
                  apply SSet.stdSimplex.objEquiv.injective
                  exact hgb_fac
                have hnat_r := simplicialJoinStdSimplexIsoNat_naturality_rightCoface.{u} 2 m r
                let _ := augmentedDayConvolution F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
                let C := AugmentedSimplexCategory.tensorObjOf A B
                have h1 : (CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F)
                    (emptyAugmentation.{u}.map (SSet.boundary.{u} (m + 1)).ι)).app
                    (op (WithInitial.of A ⊗ WithInitial.of B))
                    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                      (op (WithInitial.of A), op (WithInitial.of B)) (fa, gb)) =
                  (CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F)
                    (emptyAugmentation.{u}.map (SSet.stdSimplex.δ r))).app
                    (op (WithInitial.of A ⊗ WithInitial.of B))
                    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                      (op (WithInitial.of A), op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord)) := by
                  have hn1 := ConcreteCategory.congr_hom
                    (CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app (F := F) (G := G) (F' := F) (G' := GΔ)
                      (𝟙 F) (emptyAugmentation.{u}.map (SSet.boundary.{u} (m + 1)).ι)
                      (op (WithInitial.of A)) (op (WithInitial.of B))) ((fa, gb) : (F ⊠ G).obj _)
                  have hn2 := ConcreteCategory.congr_hom
                    (CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app (F := F) (G := emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})) (F' := F) (G' := GΔ)
                      (𝟙 F) (emptyAugmentation.{u}.map (SSet.stdSimplex.δ r))
                      (op (WithInitial.of A)) (op (WithInitial.of B))) ((fa, SSet.stdSimplex.objEquiv.symm ψ_ord) : (F ⊠ emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})).obj _)
                  exact hn1.trans (by
                    change ((CategoryTheory.MonoidalCategory.DayConvolution.unit F GΔ).app _ (fa, (SSet.boundary.{u} (m + 1)).ι.app (op B) gb)) = _
                    rw [hfac_b]; exact hn2.symm)
                have hΦ_eq := ConcreteCategory.congr_hom
                  (NatTrans.congr_app (forgetAugmentation_augmentedJoinMapOfUnderlying
                    (Δ[2] : SSet.{u}) (SSet.boundary.{u} (m + 1) : SSet.{u}) (Δ[m + 1 + 3] : SSet.{u})
                    (simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} (m + 1)).ι ≫
                      (stdSimplexJoinIso.{u} 2 (m + 1) (m + 1 + 3) (by omega)).hom)) (op C))
                  ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                    (op (WithInitial.of A), op (WithInitial.of B)) (fa, gb))
                have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app hnat_r (op C))
                  ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                    (op (WithInitial.of A), op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord))
                have hval_r : (Φ.app (op (WithInitial.of A ⊗ WithInitial.of B)))
                    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
                      (op (WithInitial.of A), op (WithInitial.of B)) (fa, gb)) =
                    ((SSet.stdSimplex.map (SimplexCategory.δ (⟨3 + r.val, by omega⟩ : Fin (2 + m + 3))) ≫
                      (SSet.stdSimplex.mapIso (eqToIso (congrArg SimplexCategory.mk (by omega : 2 + (m + 1) + 1 = m + 1 + 3)))).hom).app
                      (op C)
                      (((simplicialJoinStdSimplexIsoNat.{u} 2 m).hom).app (op C)
                        ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                          (op (WithInitial.of A), op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord)))) := by
                  refine hΦ_eq.trans ?_
                  have h1' : ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} (m + 1)).ι).app (op C))
                      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op (WithInitial.of A), op (WithInitial.of B)) (fa, gb)) =
                    ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.stdSimplex.δ r)).app (op C))
                      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).app
                        (op (WithInitial.of A), op (WithInitial.of B)) (fa, SSet.stdSimplex.objEquiv.symm ψ_ord)) := by
                    unfold simplicialJoinMap; rw [emptyAugmentation.map_id]; exact h1
                  exact (congrArg ((stdSimplexJoinIso.{u} 2 (m + 1) (m + 1 + 3) (by omega)).hom.app (op C)) h1').trans
                    (congrArg ((SSet.stdSimplex.mapIso _).hom.app (op C)) h3)
                rw [hval_r] at hi
                have hv := congrArg Fin.val hi
                have heq1 : ∀ {x y : SimplexCategory} (h : x = y) (t : Fin (x.len + 1)),
                    ((eqToHom h).toOrderHom t).val = t.val := by rintro x _ rfl t; rfl
                have hhv : ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + (m + 1) + 1 = m + 1 + 3))).toOrderHom
                    ((SimplexCategory.δ (⟨3 + r.val, by omega⟩ : Fin (2 + m + 3))).toOrderHom _)).val = 3 + r.val := hv
                rw [heq1] at hhv
                exact Fin.succAbove_ne (⟨3 + r.val, by omega⟩ : Fin (2 + m + 3)) _ (Fin.ext hhv)
        · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨f, g⟩
          apply ConcreteCategory.hom_ext; intro ⟨fa, gb⟩
          have hnatΦ := ConcreteCategory.congr_hom
            ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G ≫
              Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ) Φ).naturality (f, g))
            ((fa, gb) : (F ⊠ G).obj (a₁, b₁))
          cases b₂ with | op b₂ =>
          cases b₂ with
          | star =>
            cases a₂ with | op a₂ =>
            cases a₂ with
            | star =>
              change _ = (_ : (emptyAugmentation.{u}.obj (S_miss : SSet.{u})).obj (op WithInitial.star))
              exact Subsingleton.elim _ _
            | of A₂ =>
              apply Subtype.ext
              cases b₁ with | op b₁ => cases b₁ with
              | star =>
                cases a₁ with | op a₁ => cases a₁ with
                | star =>
                  refine hnatΦ.trans ?_
                  have hnatι := (NatTrans.naturality_apply (emptyAugmentation.{u}.map S_miss.ι) (f ⊗ₘ g)
                    (emptyAugmentationStarPoint (S_miss : SSet.{u}))).symm
                  refine (congrArg ((emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).map (f ⊗ₘ g)) ?_).trans hnatι
                  let _ : Unique ((emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) :=
                    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal (Δ[n + 3] : SSet.{u}))
                  change (_ : (emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) = _
                  exact Subsingleton.elim _ _
                | of A₁ => exact hnatΦ
              | of B₁ =>
                cases a₁ with | op a₁ => cases a₁ with
                | star => exact hnatΦ
                | of A₁ => exact hnatΦ
          | of B₂ =>
            cases a₂ with | op a₂ =>
            cases a₂ with
            | star =>
              apply Subtype.ext
              cases b₁ with | op b₁ => cases b₁ with
              | star =>
                cases a₁ with | op a₁ => cases a₁ with
                | star =>
                  refine hnatΦ.trans ?_
                  have hnatι := (NatTrans.naturality_apply (emptyAugmentation.{u}.map S_miss.ι) (f ⊗ₘ g)
                    (emptyAugmentationStarPoint (S_miss : SSet.{u}))).symm
                  refine (congrArg ((emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).map (f ⊗ₘ g)) ?_).trans hnatι
                  let _ : Unique ((emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) :=
                    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal (Δ[n + 3] : SSet.{u}))
                  change (_ : (emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) = _
                  exact Subsingleton.elim _ _
                | of A₁ => exact hnatΦ
              | of B₁ =>
                cases a₁ with | op a₁ => cases a₁ with
                | star => exact hnatΦ
                | of A₁ => exact hnatΦ
            | of A₂ =>
              apply Subtype.ext
              cases b₁ with | op b₁ => cases b₁ with
              | star =>
                cases a₁ with | op a₁ => cases a₁ with
                | star =>
                  refine hnatΦ.trans ?_
                  have hnatι := (NatTrans.naturality_apply (emptyAugmentation.{u}.map S_miss.ι) (f ⊗ₘ g)
                    (emptyAugmentationStarPoint (S_miss : SSet.{u}))).symm
                  refine (congrArg ((emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).map (f ⊗ₘ g)) ?_).trans hnatι
                  let _ : Unique ((emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) :=
                    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal (Δ[n + 3] : SSet.{u}))
                  change (_ : (emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) = _
                  exact Subsingleton.elim _ _
                | of A₁ => exact hnatΦ
              | of B₁ =>
                cases a₁ with | op a₁ => cases a₁ with
                | star => exact hnatΦ
                | of A₁ => exact hnatΦ
      let Ψ : CategoryTheory.MonoidalCategory.DayConvolution.convolution F G ⟶
          emptyAugmentation.{u}.obj (S_miss : SSet.{u}) :=
        Functor.descOfIsLeftKanExtension
          (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G)
          (CategoryTheory.MonoidalCategory.DayConvolution.unit F G)
          (emptyAugmentation.{u}.obj (S_miss : SSet.{u})) ψNat
      have hΨ_ι : Ψ ≫ emptyAugmentation.{u}.map S_miss.ι = Φ := by
        apply Functor.hom_ext_of_isLeftKanExtension _ (CategoryTheory.MonoidalCategory.DayConvolution.unit F G)
        apply NatTrans.ext; funext ⟨a, b⟩; apply ConcreteCategory.hom_ext; intro ⟨fa, gb⟩
        have hdesc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Functor.descOfIsLeftKanExtension_fac
            (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G)
            (CategoryTheory.MonoidalCategory.DayConvolution.unit F G)
            (emptyAugmentation.{u}.obj (S_miss : SSet.{u})) ψNat) (a, b))
          ((fa, gb) : (F ⊠ G).obj (a, b))
        change Ψ.app (a ⊗ b) ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (a, b)
            ((fa, gb) : (F ⊠ G).obj (a, b))) = ψNat.app (a, b) ((fa, gb) : (F ⊠ G).obj (a, b)) at hdesc
        change (emptyAugmentation.{u}.map S_miss.ι).app (a ⊗ b)
            (Ψ.app (a ⊗ b) ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (a, b)
              ((fa, gb) : (F ⊠ G).obj (a, b)))) = _
        rw [hdesc]
        cases b with | op b =>
        cases b with
        | star =>
          cases a with | op a =>
          cases a with
          | star =>
            let _ : Unique ((emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) :=
              (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal (Δ[n + 3] : SSet.{u}))
            change (_ : (emptyAugmentation.{u}.obj (Δ[n + 3] : SSet.{u})).obj (op WithInitial.star)) = _
            exact Subsingleton.elim _ _
          | of A => rfl
        | of B =>
          cases a with | op a =>
          cases a with
          | star => rfl
          | of A => rfl
      have hmem := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (forgetAugmentation.{u}.map) hΨ_ι) V) y
      rw [Functor.map_comp] at hmem
      have hΦ_y := ConcreteCategory.congr_hom
        (NatTrans.congr_app (forgetAugmentation_augmentedJoinMapOfUnderlying
          (Δ[2] : SSet.{u}) (SSet.boundary.{u} n : SSet.{u}) (Δ[n + 3] : SSet.{u})
          (simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
            (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom)) V) y
      have hEq : ((simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
          (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom).app V y) =
          ((forgetAugmentation.{u}.map Ψ).app V y).1 := hΦ_y.symm.trans hmem.symm
      rw [hEq]
      exact ((forgetAugmentation.{u}.map Ψ).app V y).2
    exact hmiss U x
  have hL_mem : SSet.Subcomplex.range
      (simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
          (𝟙 (SSet.boundary.{u} n : SSet.{u})) ≫
        simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} n).ι ≫
          (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι) ≤
      arrowDomMidSubcomplex.{u} n := by
    rw [← Category.assoc, ← simplicialJoinMap_comp', Category.comp_id, Category.id_comp]
    have hcomm : simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
        (SSet.boundary.{u} n).ι =
        simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
          simplicialJoinMap (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
      rw [← simplicialJoinMap_comp', Category.id_comp, Category.comp_id]
    rw [hcomm, Category.assoc, joinSquareIsoStage2_hom_lower]
    rintro U _ ⟨x, rfl⟩
    exact hjoin_bdy (stage2Sigma0.{u} n)
      (fun k hk ↦ by rw [stage2Sigma0_snd_val]; simp [show ¬(k.val ≤ 1) by omega])
      (fun k hk ↦ by rw [stage2Sigma0_snd_val]; simp [hk]) U x
  have hR_mem : SSet.Subcomplex.range
      (simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
          (𝟙 (SSet.boundary.{u} n : SSet.{u})) ≫
        simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} n).ι ≫
          (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι) ≤
      arrowDomMidSubcomplex.{u} n := by
    rw [← Category.assoc, ← simplicialJoinMap_comp', Category.comp_id, Category.id_comp]
    have hcomm : simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
        (SSet.boundary.{u} n).ι =
        simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} n).ι ≫
          simplicialJoinMap (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv) (𝟙 (Δ[n] : SSet.{u})) := by
      rw [← simplicialJoinMap_comp', Category.id_comp, Category.comp_id]
    rw [hcomm, Category.assoc, joinSquareIsoStage2_hom_upper]
    rintro U _ ⟨x, rfl⟩
    exact hjoin_bdy (stage2Sigma1.{u} n)
      (fun k hk ↦ by rw [stage2Sigma1_snd_val]; simp [show ¬(k.val ≤ 1) by omega])
      (fun k hk ↦ by rw [stage2Sigma1_snd_val]; simp [hk]) U x
  let fL := SSet.Subcomplex.lift _ hL_mem
  let fR := SSet.Subcomplex.lift _ hR_mem
  refine ⟨hpoB.desc fL fR (by
    rw [← cancel_mono (arrowDomMidSubcomplex.{u} n).ι, Category.assoc, Category.assoc,
      SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    simpa only [Category.assoc] using congrArg (· ≫ (simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} n).ι ≫ (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι)) hpoB.w), ?_⟩
  apply hpoB.hom_ext
  · rw [← Category.assoc, hpoB.inl_desc, SSet.Subcomplex.lift_ι]
  · rw [← Category.assoc, hpoB.inr_desc, SSet.Subcomplex.lift_ι]

private lemma stdSimplexJoinIso_rightCoface (m : ℕ) (r : Fin (m + 2))
    (k : Fin (m + 1 + 4)) (hk : k.val = 3 + r.val) :
    simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.stdSimplex.δ r) ≫
        (stdSimplexJoinIso.{u} 2 (m + 1) (m + 1 + 3) (by omega)).hom =
      (stdSimplexJoinIso.{u} 2 m (m + 3) (by omega)).hom ≫ SSet.stdSimplex.δ k := by
  unfold stdSimplexJoinIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc]
  change (simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.stdSimplex.map (SimplexCategory.δ r)) ≫
    (simplicialJoinStdSimplexIsoNat.{u} 2 (m + 1)).hom) ≫ _ = _
  rw [simplicialJoinStdSimplexIsoNat_naturality_rightCoface 2 m r, Category.assoc, Category.assoc]
  congr 1
  rw [SSet.stdSimplex.mapIso_hom, SSet.stdSimplex.mapIso_hom]
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
    SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (SimplexCategory.δ k)
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    eqToIso.hom, SimplexCategory.δ]
  have heq1 : ∀ {a b : SimplexCategory} (h : a = b) (v : Fin (a.len + 1)),
      ((eqToHom h).toOrderHom v).val = v.val := by rintro a _ rfl v; rfl
  rw [heq1]
  change ((⟨2 + 1 + r.val, by omega⟩ : Fin (2 + m + 3)).succAbove t).val =
    (k.succAbove ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + m + 1 = m + 3))).toOrderHom t)).val
  simp only [Fin.succAbove]
  have hiff : t.castSucc < (⟨2 + 1 + r.val, by omega⟩ : Fin (2 + m + 3)) ↔
      ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + m + 1 = m + 3))).toOrderHom t).castSucc < k := by
    rw [Fin.lt_def, Fin.lt_def]
    change t.val < 2 + 1 + r.val ↔
      ((eqToHom (congrArg SimplexCategory.mk (by omega : 2 + m + 1 = m + 3))).toOrderHom t).val < k.val
    rw [heq1]; omega
  split_ifs with h1 h2 h2
  · simp only [Fin.val_castSucc, heq1]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp only [Fin.val_succ, heq1]

private lemma eval_comp_inv_eq {X Y Z W : SSet.{u}} {U : SimplexCategoryᵒᵖ}
    (e : X ≅ Y) (f : X ⟶ W) (g : Y ⟶ Z) (h : Z ⟶ W)
    (hmor : f = e.hom ≫ g ≫ h) (s' : Y.obj U) (s : Z.obj U) (w : W.obj U)
    (hs_fac : g.app U s' = s) (hs : h.app U s = w) :
    f.app U (e.inv.app U s') = w := by
  rw [hmor]
  change h.app U (g.app U (e.hom.app U (e.inv.app U s'))) = w
  have he : e.hom.app U (e.inv.app U s') = s' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id U) s'
  rw [he, hs_fac, hs]

private lemma arrowDomMid_inf_stage2_covered (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (x : (arrowDomStage2Subcomplex.{u} n).obj U)
    (hxM : x.1 ∈ (arrowDomMidSubcomplex.{u} n).obj U) :
    (∃ y : (simplicialJoin SquareShape.{u} (SSet.boundary.{u} n : SSet.{u})).obj U,
      (simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} n).ι ≫
        (joinSquareIsoStage2.{u} n).hom).app U y = x) ∨
    (∃ z : (simplicialJoin PushoutCornerShape.{u} (Δ[n] : SSet.{u})).obj U,
      (simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
        (joinSquareIsoStage2.{u} n).hom).app U z = x) := by
  have handle_branch : ∀ (σ : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) _⦋n + 3⦌)
      (tri : (Δ[2] : SSet.{u}) ⟶ SquareShape.{u})
      (leg : (Δ[1] : SSet.{u}) ⟶ PushoutCornerShape.{u})
      (htri_eq : simplicialJoinMap tri (𝟙 (Δ[n] : SSet.{u})) ≫
        (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι =
        (stdSimplexJoinIso.{u} 2 n (n + 3) (by omega)).hom ≫ SSet.yonedaEquiv.symm σ)
      (hleg_eq : leg ≫ pushoutCornerInclusion.{u} = SSet.stdSimplex.δ (2 : Fin 3) ≫ tri)
      (hσ_11 : (SSet.stdSimplex.objEquiv σ.1 (2 : Fin (n + 4)),
        SSet.stdSimplex.objEquiv σ.2 (2 : Fin (n + 4))) = (1, 1))
      (hσ_snd : ∀ k : Fin (n + 4), 2 ≤ k.val → (SSet.stdSimplex.objEquiv σ.2 k).val = k.val - 1),
      x.1 ∈ (SSet.Subcomplex.ofSimplex σ).obj U →
      (∃ y : (simplicialJoin SquareShape.{u} (SSet.boundary.{u} n : SSet.{u})).obj U,
        (simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} n).ι ≫
          (joinSquareIsoStage2.{u} n).hom).app U y = x) ∨
      (∃ z : (simplicialJoin PushoutCornerShape.{u} (Δ[n] : SSet.{u})).obj U,
        (simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
          (joinSquareIsoStage2.{u} n).hom).app U z = x) := by
    intro σ tri leg htri_eq hleg_eq hσ_11 hσ_snd hxσ
    have hrange : SSet.Subcomplex.range (SSet.yonedaEquiv.symm σ) = SSet.Subcomplex.ofSimplex σ := by
      rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv.apply_symm_apply]
    rw [← hrange] at hxσ
    obtain ⟨s, hs⟩ := hxσ
    by_cases h11 : ((1 : Fin 2), (1 : Fin (n + 3))) ∈ prodVertexSet x.1
    · left
      have hxK : x.1 ∈ (arrowDomHornSubcomplex.{u} n).obj U := hxM.resolve_right (not_not.mpr h11)
      have hnot0 : ¬ (∀ i, SSet.stdSimplex.objEquiv x.1.1 i = 0) := by
        intro h0
        obtain ⟨i11, hi11⟩ := h11
        have := h0 i11
        have h1 := congrArg Prod.fst hi11; dsimp at h1
        rw [h1] at this
        exact absurd this (by decide)
      obtain ⟨j, hj0, hj_miss⟩ := hxK.resolve_left hnot0
      have hj1 : j ≠ (1 : Fin (n + 3)) := by
        intro hj1_eq
        obtain ⟨i11, hi11⟩ := h11
        exact hj_miss i11 (congrArg Prod.snd hi11 |>.trans hj1_eq.symm)
      have hj2 : 2 ≤ j.val := by
        have h0v : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have h1v : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext (h.trans (Nat.mod_eq_of_lt (show 1 < n + 3 by omega)).symm))
        omega
      have hj_lt : j.val < n + 3 := j.isLt
      have hs_miss : ∀ i, SSet.stdSimplex.objEquiv s i ≠ ⟨j.val + 1, by change j.val + 1 < n + 4; omega⟩ := by
        intro i hi
        apply hj_miss i
        apply Fin.ext
        rw [← hs]
        change (SSet.stdSimplex.objEquiv σ.2 (SSet.stdSimplex.objEquiv s i)).val = j.val
        rw [hi, hσ_snd _ (by dsimp; omega)]; dsimp only; omega
      cases n with
      | zero =>
        have hj_eq2 : j.val = 2 := by omega
        have hs_lt3 : ∀ i, (SSet.stdSimplex.objEquiv s i).val < 3 := by
          intro i
          have hne := hs_miss i
          have hlt : (SSet.stdSimplex.objEquiv s i).val < 4 := (SSet.stdSimplex.objEquiv s i).isLt
          have hne3 : (SSet.stdSimplex.objEquiv s i).val ≠ 3 := fun h ↦ hne (Fin.ext (by dsimp; omega))
          omega
        let s2 : (Δ[2] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk ⟨fun i ↦ ⟨(SSet.stdSimplex.objEquiv s i).val, hs_lt3 i⟩,
            fun i₁ i₂ hle ↦ (SSet.stdSimplex.objEquiv s).toOrderHom.monotone hle⟩)
        let y : (simplicialJoin SquareShape.{u} (SSet.boundary.{u} 0 : SSet.{u})).obj U :=
          (simplicialJoinMap tri (𝟙 (SSet.boundary.{u} 0 : SSet.{u}))).app U
            ((simplicialJoinLeftInclusion (Δ[2] : SSet.{u}) (SSet.boundary.{u} 0 : SSet.{u})).app U s2)
        refine ⟨y, Subtype.ext ?_⟩
        change ((simplicialJoinLeftInclusion (Δ[2] : SSet.{u}) (SSet.boundary.{u} 0 : SSet.{u}) ≫
          simplicialJoinMap tri (𝟙 (SSet.boundary.{u} 0 : SSet.{u})) ≫
          simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} 0).ι ≫
          (joinSquareIsoStage2.{u} 0).hom ≫ (arrowDomStage2Subcomplex.{u} 0).ι).app U s2) = x.1
        rw [← Category.assoc (simplicialJoinMap tri _), ← simplicialJoinMap_comp',
          Category.comp_id, Category.id_comp]
        have hcomm : simplicialJoinMap tri (SSet.boundary.{u} 0).ι =
            simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.boundary.{u} 0).ι ≫
              simplicialJoinMap tri (𝟙 (Δ[0] : SSet.{u})) := by
          rw [← simplicialJoinMap_comp', Category.id_comp, Category.comp_id]
        rw [hcomm, Category.assoc, htri_eq, ← Category.assoc, ← Category.assoc,
          simplicialJoinLeftInclusion_naturality, Category.id_comp]
        unfold stdSimplexJoinIso
        rw [Iso.trans_hom, ← Category.assoc, simplicialJoinLeftInclusion_stdSimplex,
          Category.assoc, SSet.stdSimplex.mapIso_hom]
        rw [← hs]
        change (SSet.yonedaEquiv.symm σ).app U _ = (SSet.yonedaEquiv.symm σ).app U s; congr 1
        apply SSet.stdSimplex.ext; intro i; apply Fin.ext
        have heq1 : ∀ {a b : SimplexCategory} (h : a = b) (t : Fin (a.len + 1)),
            ((eqToHom h).toOrderHom t).val = t.val := by rintro a _ rfl t; rfl
        exact (heq1 (congrArg SimplexCategory.mk (by omega : 2 + 0 + 1 = 0 + 3))
          ((standardJoinLeftOperator 2 0).toOrderHom (SSet.stdSimplex.objEquiv s2 i)))
      | succ m =>
        let r : Fin (m + 2) := ⟨j.val - 2, by omega⟩
        let k : Fin (m + 1 + 4) := ⟨j.val + 1, by omega⟩
        let s' : (Δ[m + 3] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk
            ⟨fun i ↦ if hlt : (SSet.stdSimplex.objEquiv s i).val < k.val then
                ⟨(SSet.stdSimplex.objEquiv s i).val, by
                  change (SSet.stdSimplex.objEquiv s i).val < m + 4; dsimp [k] at hlt; omega⟩
              else
                ⟨(SSet.stdSimplex.objEquiv s i).val - 1, by
                  have hlt_s : (SSet.stdSimplex.objEquiv s i).val < m + 5 :=
                    (SSet.stdSimplex.objEquiv s i).isLt
                  change (SSet.stdSimplex.objEquiv s i).val - 1 < m + 4; omega⟩,
             fun i₁ i₂ hle ↦ by
              have hm : (SSet.stdSimplex.objEquiv s i₁).val ≤ (SSet.stdSimplex.objEquiv s i₂).val :=
                (SSet.stdSimplex.objEquiv s).toOrderHom.monotone hle
              have hne1 : (SSet.stdSimplex.objEquiv s i₁).val ≠ k.val := fun h ↦ hs_miss i₁ (Fin.ext h)
              have hne2 : (SSet.stdSimplex.objEquiv s i₂).val ≠ k.val := fun h ↦ hs_miss i₂ (Fin.ext h)
              change _ ≤ _; simp only [Fin.le_def]; split_ifs <;> dsimp only <;> omega⟩)
        have hs_fac : (SSet.stdSimplex.δ k).app U s' = s := by
          apply SSet.stdSimplex.ext; intro i; apply Fin.ext
          have hne : (SSet.stdSimplex.objEquiv s i).val ≠ k.val := fun h ↦ hs_miss i (Fin.ext h)
          change (k.succAbove (if hlt : _ then _ else _)).val = (SSet.stdSimplex.objEquiv s i).val
          simp only [Fin.succAbove]
          split_ifs with h1
          all_goals simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at *
          all_goals omega
        let δr_bdy : (Δ[m] : SSet.{u}) ⟶ (SSet.boundary.{u} (m + 1) : SSet.{u}) :=
          SSet.Subcomplex.lift (SSet.stdSimplex.δ r) (by
            rintro V _ ⟨t, rfl⟩ hsurj
            obtain ⟨u, hu⟩ := hsurj r
            exact Fin.succAbove_ne r (SSet.stdSimplex.objEquiv t u) hu)
        let y0 : (simplicialJoin (Δ[2] : SSet.{u}) (Δ[m] : SSet.{u})).obj U :=
          (stdSimplexJoinIso.{u} 2 m (m + 3) (by omega)).inv.app U s'
        let y : (simplicialJoin SquareShape.{u} (SSet.boundary.{u} (m + 1) : SSet.{u})).obj U :=
          (simplicialJoinMap tri δr_bdy).app U y0
        refine ⟨y, Subtype.ext ?_⟩
        change ((simplicialJoinMap tri δr_bdy ≫
          simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} (m + 1)).ι ≫
          (joinSquareIsoStage2.{u} (m + 1)).hom ≫ (arrowDomStage2Subcomplex.{u} (m + 1)).ι).app U y0) = x.1
        have hδr : δr_bdy ≫ (SSet.boundary.{u} (m + 1)).ι = SSet.stdSimplex.δ r :=
          SSet.Subcomplex.lift_ι _ _
        have hcomm : simplicialJoinMap tri (SSet.stdSimplex.δ r) =
            simplicialJoinMap (𝟙 (Δ[2] : SSet.{u})) (SSet.stdSimplex.δ r) ≫
              simplicialJoinMap tri (𝟙 (Δ[m + 1] : SSet.{u})) := by
          rw [← simplicialJoinMap_comp', Category.id_comp, Category.comp_id]
        have hmor : simplicialJoinMap tri δr_bdy ≫
            simplicialJoinMap (𝟙 SquareShape.{u}) (SSet.boundary.{u} (m + 1)).ι ≫
            (joinSquareIsoStage2.{u} (m + 1)).hom ≫ (arrowDomStage2Subcomplex.{u} (m + 1)).ι =
            (stdSimplexJoinIso.{u} 2 m (m + 3) (by omega)).hom ≫
              SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm σ := by
          rw [← Category.assoc, ← simplicialJoinMap_comp', Category.comp_id, hδr,
            hcomm, Category.assoc, htri_eq, ← Category.assoc,
            stdSimplexJoinIso_rightCoface.{u} m r k (by dsimp [r, k]; omega), Category.assoc]
        exact eval_comp_inv_eq (stdSimplexJoinIso.{u} 2 m (m + 3) (by omega))
          _ (SSet.stdSimplex.δ k) (SSet.yonedaEquiv.symm σ) hmor s' s x.1 hs_fac hs
    · right
      have hs_miss2 : ∀ i, SSet.stdSimplex.objEquiv s i ≠ (2 : Fin (n + 4)) := by
        intro i hi
        apply h11
        refine ⟨i, ?_⟩
        rw [← hs]
        change (SSet.stdSimplex.objEquiv σ.1 (SSet.stdSimplex.objEquiv s i),
          SSet.stdSimplex.objEquiv σ.2 (SSet.stdSimplex.objEquiv s i)) = (1, 1)
        rw [hi]; exact hσ_11
      let s' : (Δ[n + 2] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk
          ⟨fun i ↦ if hlt : (SSet.stdSimplex.objEquiv s i).val < 2 then
              ⟨(SSet.stdSimplex.objEquiv s i).val, by change (SSet.stdSimplex.objEquiv s i).val < n + 3; omega⟩
            else
              ⟨(SSet.stdSimplex.objEquiv s i).val - 1, by
                have hlt_s : (SSet.stdSimplex.objEquiv s i).val < n + 4 := (SSet.stdSimplex.objEquiv s i).isLt
                change (SSet.stdSimplex.objEquiv s i).val - 1 < n + 3; omega⟩,
           fun i₁ i₂ hle ↦ by
            have hm : (SSet.stdSimplex.objEquiv s i₁).val ≤ (SSet.stdSimplex.objEquiv s i₂).val :=
              (SSet.stdSimplex.objEquiv s).toOrderHom.monotone hle
            have h2v : (2 : Fin (n + 4)).val = 2 := Nat.mod_eq_of_lt (show 2 < n + 4 by omega)
            have hne1 : (SSet.stdSimplex.objEquiv s i₁).val ≠ 2 := fun h ↦ hs_miss2 i₁ (Fin.ext (h.trans h2v.symm))
            have hne2 : (SSet.stdSimplex.objEquiv s i₂).val ≠ 2 := fun h ↦ hs_miss2 i₂ (Fin.ext (h.trans h2v.symm))
            change _ ≤ _; simp only [Fin.le_def]; split_ifs <;> dsimp only <;> omega⟩)
      have hs_fac : (SSet.stdSimplex.δ (2 : Fin (n + 4))).app U s' = s := by
        apply SSet.stdSimplex.ext; intro i; apply Fin.ext
        have h2v : (2 : Fin (n + 4)).val = 2 := Nat.mod_eq_of_lt (show 2 < n + 4 by omega)
        have hne : (SSet.stdSimplex.objEquiv s i).val ≠ 2 := fun h ↦ hs_miss2 i (Fin.ext (h.trans h2v.symm))
        change ((2 : Fin (n + 4)).succAbove (if hlt : _ then _ else _)).val = (SSet.stdSimplex.objEquiv s i).val
        simp only [Fin.succAbove]
        split_ifs with h1
        all_goals simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def, h2v] at *
        all_goals omega
      let z0 : (simplicialJoin (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u})).obj U :=
        (stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).inv.app U s'
      let z : (simplicialJoin PushoutCornerShape.{u} (Δ[n] : SSet.{u})).obj U :=
        (simplicialJoinMap leg (𝟙 (Δ[n] : SSet.{u}))).app U z0
      refine ⟨z, Subtype.ext ?_⟩
      change ((simplicialJoinMap leg (𝟙 (Δ[n] : SSet.{u})) ≫
        simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
        (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι).app U z0) = x.1
      have hsp_leg : simplicialJoinMap (SSet.stdSimplex.δ (2 : Fin 3) ≫ tri) (𝟙 (Δ[n] : SSet.{u})) =
          simplicialJoinMap (SSet.stdSimplex.δ (2 : Fin 3)) (𝟙 (Δ[n] : SSet.{u})) ≫
            simplicialJoinMap tri (𝟙 (Δ[n] : SSet.{u})) := by
        rw [← simplicialJoinMap_comp', Category.comp_id]
      have hmor : simplicialJoinMap leg (𝟙 (Δ[n] : SSet.{u})) ≫
          simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})) ≫
          (joinSquareIsoStage2.{u} n).hom ≫ (arrowDomStage2Subcomplex.{u} n).ι =
          (stdSimplexJoinIso.{u} 1 n (n + 2) (by omega)).hom ≫
            SSet.stdSimplex.δ (2 : Fin (n + 4)) ≫ SSet.yonedaEquiv.symm σ := by
        rw [← Category.assoc, ← simplicialJoinMap_comp', Category.comp_id, hleg_eq,
          hsp_leg, Category.assoc, htri_eq, ← Category.assoc, stdSimplexJoinIso_delta2,
          Category.assoc]
      exact eval_comp_inv_eq (stdSimplexJoinIso.{u} 1 n (n + 2) (by omega))
        _ (SSet.stdSimplex.δ (2 : Fin (n + 4))) (SSet.yonedaEquiv.symm σ) hmor s' s x.1 hs_fac hs
  rcases x.2 with hx0 | hx1
  · exact handle_branch (stage2Sigma0.{u} n)
      (prodDelta1LowerTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
      pushoutCornerLeftInclusion.{u}
      (joinSquareIsoStage2_hom_lower.{u} n)
      (by rw [pushoutCornerLeftInclusion_comp_pushoutCornerInclusion, squareUpperTriangleInclusion_eq])
      (by
        apply Prod.ext
        · rw [stage2Sigma0_fst]; have h2 : 2 % (n + 4) = 2 := Nat.mod_eq_of_lt (by omega); simp [h2]
        · apply Fin.ext; rw [stage2Sigma0_snd_val]
          have h2 : 2 % (n + 4) = 2 := Nat.mod_eq_of_lt (by omega)
          have h1 : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (show 1 < n + 3 by omega)
          rw [h1]; simp [h2])
      (fun k hk ↦ by rw [stage2Sigma0_snd_val]; simp [show ¬(k.val ≤ 1) by omega]) hx0
  · exact handle_branch (stage2Sigma1.{u} n)
      (prodDelta1UpperTriangle.{u} ≫ squareShapeIsoDeltaOneProd.{u}.inv)
      pushoutCornerRightInclusion.{u}
      (joinSquareIsoStage2_hom_upper.{u} n)
      (by rw [pushoutCornerRightInclusion_comp_pushoutCornerInclusion, squareLowerTriangleInclusion_eq])
      (by
        apply Prod.ext
        · rw [stage2Sigma1_fst]; have h2 : 2 % (n + 4) = 2 := Nat.mod_eq_of_lt (by omega); simp [h2]
        · apply Fin.ext; rw [stage2Sigma1_snd_val]
          have h2 : 2 % (n + 4) = 2 := Nat.mod_eq_of_lt (by omega)
          have h1 : (1 : Fin (n + 3)).val = 1 := Nat.mod_eq_of_lt (show 1 < n + 3 by omega)
          rw [h1]; simp [h2])
      (fun k hk ↦ by rw [stage2Sigma1_snd_val]; simp [show ¬(k.val ≤ 1) by omega]) hx1

/-- **Lurie HTT Lemma 6.1.1.1 (colimit squares are `arrowDom`-coCartesian)**:
if `sq : ((ihom Δ[1]).obj A) _⦋1⦌` is a square in a quasicategory `A` whose diagram restriction
`diagramUnderRestriction pushoutCornerInclusion sqMap` has the right lifting property against all
boundary inclusions `∂Δ[n] ↪ Δ[n]`, then `sq` is `internalHomEdgeEval₀ A`-coCartesian. -/
theorem arrowDom_isCoCartesian_of_colimitSquare
    {A : SSet.{u}} [SSet.Quasicategory A]
    (sq : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌)
    (hcolim : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι
      (diagramUnderRestriction pushoutCornerInclusion.{u}
        (squareShapeIsoDeltaOneProd.{u}.hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)))) :
    IsCoCartesianEdge (internalHomEdgeEval₀ A) sq := by
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f g hcomm hedge
  let sqMap : SquareShape.{u} ⟶ A :=
    squareShapeIsoDeltaOneProd.{u}.hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)
  have : HasLiftingProperty (SSet.boundary.{u} n).ι
      (diagramUnderRestriction pushoutCornerInclusion.{u} sqMap) := hcolim n
  -- Build the map `hK : arrowDomHornSubcomplex n ⟶ A` from `f` and `g`.
  let fUnc : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ A :=
    MonoidalClosed.uncurry f
  let hK : (arrowDomHornSubcomplex.{u} n : SSet.{u}) ⟶ A :=
    { app := fun U ↦ TypeCat.ofHom fun ⟨x, hx⟩ ↦ by
        classical
        exact if h0 : ∀ i, SSet.stdSimplex.objEquiv x.1 i = 0 then
          g.app U x.2
        else
          fUnc.app U (x.1, ⟨x.2, by
            rcases hx with h0' | ⟨j, hj0, hj⟩
            · exact absurd h0' h0
            · rw [SSet.mem_horn_iff_notMem_range]; exact ⟨j, hj0, fun ⟨i, hi⟩ ↦ hj i hi⟩⟩)
      naturality := fun U V θ ↦ by
        classical
        apply ConcreteCategory.hom_ext; rintro ⟨x, hx⟩
        change (if h0' : ∀ i, SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ x.1) i = 0 then
            g.app V ((Δ[n + 2] : SSet.{u}).map θ x.2)
          else fUnc.app V _) =
          A.map θ (if h0 : ∀ i, SSet.stdSimplex.objEquiv x.1 i = 0 then
            g.app U x.2
          else fUnc.app U _)
        by_cases h0 : ∀ i, SSet.stdSimplex.objEquiv x.1 i = 0
        · have h0' : ∀ i, SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ x.1) i = 0 :=
            fun i ↦ h0 (θ.unop.toOrderHom i)
          rw [dite_eq_left h0, dite_eq_left h0']
          exact NatTrans.naturality_apply g θ x.2
        · by_cases h0' : ∀ i, SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ x.1) i = 0
          · rw [dite_eq_right h0, dite_eq_left h0']
            have hx2_horn : x.2 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U := by
              rcases hx with h0'' | ⟨j, hj0, hj⟩
              · exact absurd h0'' h0
              · rw [SSet.mem_horn_iff_notMem_range]; exact ⟨j, hj0, fun ⟨i, hi⟩ ↦ hj i hi⟩
            have hx1_const : (Δ[1] : SSet.{u}).map θ x.1 =
                (Δ[1] : SSet.{u}).map (SimplexCategory.const V.unop ⦋0⦌ 0).op stdSimplex1Vertex0.{u} := by
              apply SSet.stdSimplex.ext; intro i; exact h0' i
            have hnat_f := NatTrans.naturality_apply fUnc θ
              ((x.1, ⟨x.2, hx2_horn⟩) : ((Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u})).obj U)
            rw [← hnat_f]
            have hcomm_v := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm V)
              ⟨(Δ[n + 2] : SSet.{u}).map θ x.2, (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).map θ hx2_horn⟩
            have hev_v : (f ≫ internalHomEdgeEval₀ A).app V
                ⟨(Δ[n + 2] : SSet.{u}).map θ x.2, (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).map θ hx2_horn⟩ =
                fUnc.app V ((Δ[1] : SSet.{u}).map (SimplexCategory.const V.unop ⦋0⦌ 0).op stdSimplex1Vertex0.{u}, _) := rfl
            rw [hev_v] at hcomm_v
            rw [← hx1_const] at hcomm_v
            exact hcomm_v.symm
          · rw [dite_eq_right h0, dite_eq_right h0']
            have hx2_horn : x.2 ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U := by
              rcases hx with h0'' | ⟨j, hj0, hj⟩
              · exact absurd h0'' h0
              · rw [SSet.mem_horn_iff_notMem_range]; exact ⟨j, hj0, fun ⟨i, hi⟩ ↦ hj i hi⟩
            exact NatTrans.naturality_apply fUnc θ
              ((x.1, ⟨x.2, hx2_horn⟩) : ((Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u})).obj U) }
  -- Stage 1: extend `hK` to `hM : arrowDomMidSubcomplex n ⟶ A`.
  obtain ⟨hM, hhM⟩ := extend_arrowDomHorn_to_mid n hK
  -- Stage 2: restrict `hM` to `SquareShape ⋆ˢ ∂Δ[n]` and `PushoutCornerShape ⋆ˢ Δ[n]`.
  obtain ⟨fBdy_mid, hfBdy_mid⟩ := stage2Boundary_factors_mid.{u} n
  obtain ⟨fSub_mid, hfSub_mid⟩ := stage2PushoutCorner_factors_mid.{u} n
  let gBdy : simplicialJoin SquareShape.{u} (SSet.boundary.{u} n : SSet.{u}) ⟶ A := fBdy_mid ≫ hM
  let gSub : simplicialJoin PushoutCornerShape.{u} (Δ[n] : SSet.{u}) ⟶ A := fSub_mid ≫ hM
  have hleft_bdy : simplicialJoinLeftInclusion SquareShape.{u} (SSet.boundary.{u} n : SSet.{u}) ≫
      gBdy = sqMap := by
    have h1 : simplicialJoinLeftInclusion SquareShape.{u} (SSet.boundary.{u} n : SSet.{u}) ≫
        fBdy_mid ≫ (arrowDomMidSubcomplex.{u} n).ι =
        squareShapeIsoDeltaOneProd.{u}.hom ≫ ((𝟙 (Δ[1] : SSet.{u})) ⊗ₘ stdSimplexFrontEdge.{u} n) := by
      rw [hfBdy_mid, ← Category.assoc, simplicialJoinLeftInclusion_naturality, Category.id_comp,
        joinSquareIsoStage2_leftInclusion]
    -- The front edge `Δ[1] ⊗ Δ[1] ↪ Δ[1] ⊗ Δ[n+2]` lands in `K_n` (misses vertex `2 ∈ Fin (n + 3)`),
    -- where `hM` agrees with `hK`, and on `Δ[1] ⊗ Λ[n+2, 0]` `hK` agrees with `fUnc`,
    -- whose restriction along `stdSimplexFrontEdge n` is `MonoidalClosed.uncurry (yonedaEquiv.symm sq)`!
    have hfront_horn : SSet.Subcomplex.range (stdSimplexFrontEdge.{u} n) ≤
        SSet.horn.{u} (n + 2) (0 : Fin (n + 3)) := by
      rintro U _ ⟨t, rfl⟩
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨⟨2, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      change (SSet.stdSimplex.objEquiv t i).val = 2 at hv
      have hlt : (SSet.stdSimplex.objEquiv t i).val < 2 := (SSet.stdSimplex.objEquiv t i).isLt
      omega
    let frontToHorn : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) :=
      SSet.Subcomplex.lift (stdSimplexFrontEdge.{u} n) hfront_horn
    have hfront_eq_f : frontToHorn ≫ f = SSet.yonedaEquiv.symm sq := by
      rw [← hedge]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv.apply_symm_apply]
      rfl
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro u
    have hu1 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) u
    set x := (fBdy_mid.app U ((simplicialJoinLeftInclusion SquareShape.{u} (SSet.boundary.{u} n : SSet.{u})).app U u))
    have hx_val : x.1 = (squareShapeIsoDeltaOneProd.{u}.hom ≫
        ((𝟙 (Δ[1] : SSet.{u})) ⊗ₘ stdSimplexFrontEdge.{u} n)).app U u := hu1
    have hxK : x.1 ∈ (arrowDomHornSubcomplex.{u} n).obj U := by
      right
      refine ⟨⟨2, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega, fun i hi ↦ ?_⟩
      rw [hx_val] at hi
      have hv := congrArg Fin.val hi
      change (SSet.stdSimplex.objEquiv (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2 i).val = 2 at hv
      have hlt : (SSet.stdSimplex.objEquiv (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2 i).val < 2 := (SSet.stdSimplex.objEquiv (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2 i).isLt
      omega
    have hhM_x := ConcreteCategory.congr_hom (NatTrans.congr_app hhM U) ⟨x.1, hxK⟩
    change hM.app U x = sqMap.app U u
    have hx_eq : (SSet.Subcomplex.homOfLE (show arrowDomHornSubcomplex.{u} n ≤ arrowDomMidSubcomplex.{u} n from
        fun _ _ h ↦ Or.inl h)).app U ⟨x.1, hxK⟩ = x := Subtype.ext rfl
    rw [← hx_eq]
    refine hhM_x.trans ?_
    -- Evaluate `hK` at `⟨x.1, hxK⟩`:
    have hunc : MonoidalClosed.uncurry (frontToHorn ≫ f) =
        ((𝟙 (Δ[1] : SSet.{u})) ⊗ₘ frontToHorn) ≫ fUnc := by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalCategory.id_tensorHom]
    have hsq_u : sqMap.app U u = fUnc.app U
        ((squareShapeIsoDeltaOneProd.{u}.hom.app U u).1,
         frontToHorn.app U (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2) := by
      dsimp only [sqMap]
      rw [← hfront_eq_f, hunc]
      rfl
    rw [hsq_u]
    dsimp only [hK, TypeCat.ofHom_apply]
    split_ifs with h0
    · have hcomm_u := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm U)
        (frontToHorn.app U (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2)
      have hx1_const : (squareShapeIsoDeltaOneProd.{u}.hom.app U u).1 =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0.{u} := by
        apply SSet.stdSimplex.ext; intro i
        have := h0 i; rw [hx_val] at this; exact this
      have hx2_eq : x.1.2 = ((SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι.app U
          (frontToHorn.app U (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2)) := by
        rw [hx_val]; rfl
      rw [hx2_eq]
      change g.app U _ = fUnc.app U _
      rw [hx1_const]
      exact hcomm_u.symm
    · have hx_val' : (x.1.1, x.1.2) =
          ((squareShapeIsoDeltaOneProd.{u}.hom.app U u).1,
           (stdSimplexFrontEdge.{u} n).app U (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2) := hx_val
      have hfst : x.1.1 = (squareShapeIsoDeltaOneProd.{u}.hom.app U u).1 := congrArg Prod.fst hx_val'
      have hsnd : (⟨x.1.2, by
            rcases hxK with h0'' | ⟨j, hj0, hj⟩
            · exact absurd h0'' h0
            · rw [SSet.mem_horn_iff_notMem_range]; exact ⟨j, hj0, fun ⟨i, hi⟩ ↦ hj i hi⟩⟩ :
            (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).obj U) =
          frontToHorn.app U (squareShapeIsoDeltaOneProd.{u}.hom.app U u).2 :=
        Subtype.ext (congrArg Prod.snd hx_val')
      exact congrArg (fUnc.app U) (Prod.ext hfst hsnd)
  have hleft_sub : simplicialJoinLeftInclusion PushoutCornerShape.{u} (Δ[n] : SSet.{u}) ≫
      gSub = pushoutCornerInclusion.{u} ≫ sqMap := by
    rw [← hleft_bdy, ← Category.assoc pushoutCornerInclusion.{u},
      ← simplicialJoinLeftInclusion_naturality pushoutCornerInclusion.{u} (𝟙 (SSet.boundary.{u} n : SSet.{u}))]
    have heq_mid : simplicialJoinLeftInclusion PushoutCornerShape.{u} (Δ[n] : SSet.{u}) ≫ fSub_mid =
        simplicialJoinLeftInclusion PushoutCornerShape.{u} (SSet.boundary.{u} n : SSet.{u}) ≫
          simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (SSet.boundary.{u} n : SSet.{u})) ≫
          fBdy_mid := by
      rw [← cancel_mono (arrowDomMidSubcomplex.{u} n).ι, Category.assoc, Category.assoc,
        Category.assoc, hfSub_mid, hfBdy_mid, ← Category.assoc, ← Category.assoc,
        simplicialJoinLeftInclusion_naturality pushoutCornerInclusion.{u} (𝟙 (Δ[n] : SSet.{u})),
        ← Category.assoc,
        simplicialJoinLeftInclusion_naturality pushoutCornerInclusion.{u} (𝟙 (SSet.boundary.{u} n : SSet.{u}))]
      simp only [Category.assoc]
      congr 1
      rw [← Category.assoc (simplicialJoinLeftInclusion SquareShape.{u} (SSet.boundary.{u} n : SSet.{u})),
        simplicialJoinLeftInclusion_naturality (𝟙 SquareShape.{u}) (SSet.boundary.{u} n).ι,
        Category.id_comp]
    dsimp only [gSub, gBdy]
    rw [← Category.assoc, heq_mid]
    simp only [Category.assoc]
  have hcompat : simplicialJoinMap pushoutCornerInclusion.{u} (𝟙 (SSet.boundary.{u} n : SSet.{u})) ≫ gBdy =
      simplicialJoinMap (𝟙 PushoutCornerShape.{u}) (SSet.boundary.{u} n).ι ≫ gSub := by
    dsimp only [gBdy, gSub]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (arrowDomMidSubcomplex.{u} n).ι, Category.assoc, Category.assoc,
      hfBdy_mid, hfSub_mid, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc,
      ← simplicialJoinMap_comp', ← simplicialJoinMap_comp',
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  obtain ⟨gJoin, hgJoin_bdy, hgJoin_sub⟩ :=
    join_extension_of_diagramUnderRestriction_lift pushoutCornerInclusion.{u} sqMap n
      gBdy gSub hleft_bdy hleft_sub hcompat
  -- Transport `gJoin` to `hS : arrowDomStage2Subcomplex n ⟶ A` and glue with `hM` on `M_n ⊔ S_n = ⊤`!
  let hS : (arrowDomStage2Subcomplex.{u} n : SSet.{u}) ⟶ A := (joinSquareIsoStage2.{u} n).inv ≫ gJoin
  have hMS_agree : SSet.Subcomplex.homOfLE (inf_le_left :
        arrowDomMidSubcomplex.{u} n ⊓ arrowDomStage2Subcomplex.{u} n ≤ arrowDomMidSubcomplex.{u} n) ≫ hM =
      SSet.Subcomplex.homOfLE (inf_le_right :
        arrowDomMidSubcomplex.{u} n ⊓ arrowDomStage2Subcomplex.{u} n ≤ arrowDomStage2Subcomplex.{u} n) ≫ hS := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨x, hxM, hxS⟩
    rcases arrowDomMid_inf_stage2_covered.{u} n ⟨x, hxS⟩ hxM with ⟨y, hy⟩ | ⟨z, hz⟩
    · have hy_mid : fBdy_mid.app U y = ⟨x, hxM⟩ := by
        apply Subtype.ext
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfBdy_mid U) y
        exact h1.trans (congrArg Subtype.val hy)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hgJoin_bdy U) y
      change hM.app U ⟨x, hxM⟩ = gJoin.app U ((joinSquareIsoStage2.{u} n).inv.app U ⟨x, hxS⟩)
      rw [← hy_mid]
      refine h2.symm.trans (congrArg (gJoin.app U) ?_)
      rw [← hy]
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (joinSquareIsoStage2.{u} n).hom_inv_id U) _).symm
    · have hz_mid : fSub_mid.app U z = ⟨x, hxM⟩ := by
        apply Subtype.ext
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfSub_mid U) z
        exact h1.trans (congrArg Subtype.val hz)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hgJoin_sub U) z
      change hM.app U ⟨x, hxM⟩ = gJoin.app U ((joinSquareIsoStage2.{u} n).inv.app U ⟨x, hxS⟩)
      rw [← hz_mid]
      refine h2.symm.trans (congrArg (gJoin.app U) ?_)
      rw [← hz]
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (joinSquareIsoStage2.{u} n).hom_inv_id U) _).symm
  let hpoTop := subcomplex_sup_isPushout (arrowDomMidSubcomplex.{u} n) (arrowDomStage2Subcomplex.{u} n)
  let hSup : ((arrowDomMidSubcomplex.{u} n ⊔ arrowDomStage2Subcomplex.{u} n : _) : SSet.{u}) ⟶ A :=
    hpoTop.desc hM hS hMS_agree
  let eTop : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})) ≅
      ((arrowDomMidSubcomplex.{u} n ⊔ arrowDomStage2Subcomplex.{u} n : _) : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift (𝟙 _) (by rw [arrowDomMid_sup_stage2]; exact le_top)
      inv := (arrowDomMidSubcomplex.{u} n ⊔ arrowDomStage2Subcomplex.{u} n).ι
      hom_inv_id := by simp
      inv_hom_id := by
        rw [← cancel_mono (arrowDomMidSubcomplex.{u} n ⊔ arrowDomStage2Subcomplex.{u} n).ι,
          Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, Category.id_comp] }
  let hFull : (Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u}) ⟶ A := eTop.hom ≫ hSup
  refine ⟨MonoidalClosed.curry hFull, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s1, ⟨s2, hs2⟩⟩
    have hxK : (s1, s2) ∈ (arrowDomHornSubcomplex.{u} n).obj U := by
      right
      rw [SSet.mem_horn_iff_notMem_range] at hs2
      obtain ⟨j, hj0, hj⟩ := hs2
      exact ⟨j, hj0, fun i hi ↦ hj ⟨i, hi⟩⟩
    have hfull_eq : hFull.app U (s1, s2) = hK.app U ⟨(s1, s2), hxK⟩ := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hpoTop.inl_desc hM hS hMS_agree) U) ⟨(s1, s2), Or.inl hxK⟩
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hhM U) ⟨(s1, s2), hxK⟩
      exact h1.trans h2
    change hFull.app U (s1, s2) = fUnc.app U (s1, ⟨s2, hs2⟩)
    rw [hfull_eq]
    dsimp only [hK, TypeCat.ofHom_apply]
    split_ifs with h0
    · have hcomm_u := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm U) ⟨s2, hs2⟩
      have hs1_const : s1 = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0.{u} := by
        apply SSet.stdSimplex.ext; intro i; exact h0 i
      rw [hs1_const]
      exact hcomm_u.symm
    · rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s2
    let s1 := (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0.{u}
    have hs1_0 : ∀ i, SSet.stdSimplex.objEquiv s1 i = 0 := fun _ ↦ rfl
    have hxK : (s1, s2) ∈ (arrowDomHornSubcomplex.{u} n).obj U := Or.inl hs1_0
    have hfull_eq : hFull.app U (s1, s2) = hK.app U ⟨(s1, s2), hxK⟩ := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hpoTop.inl_desc hM hS hMS_agree) U) ⟨(s1, s2), Or.inl hxK⟩
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hhM U) ⟨(s1, s2), hxK⟩
      exact h1.trans h2
    change (MonoidalClosed.uncurry (MonoidalClosed.curry hFull)).app U (s1, s2) = g.app U s2
    rw [MonoidalClosed.uncurry_curry, hfull_eq]
    dsimp only [hK, TypeCat.ofHom_apply]
    simp [hs1_0]

/-- **Corollary of `arrowDom_isCoCartesian_of_colimitSquare` for acyclic isofibrations**:
if `diagramUnderRestriction pushoutCornerInclusion sqMap` is a `QCatIsofibration` and a
`IsBicategoricalEquivalence` between quasicategories, then `sq` is
`internalHomEdgeEval₀ A`-coCartesian. -/
theorem arrowDom_isCoCartesian_of_colimitSquare_equiv
    {A : SSet.{u}} [SSet.Quasicategory A]
    (sq : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌)
    (hDom : SSet.Quasicategory (diagramUnderSlice A SquareShape.{u}
      (squareShapeIsoDeltaOneProd.{u}.hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (hCod : SSet.Quasicategory (diagramUnderSlice A PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫
        squareShapeIsoDeltaOneProd.{u}.hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (hiso : QCatIsofibration (diagramUnderRestriction pushoutCornerInclusion.{u}
      (squareShapeIsoDeltaOneProd.{u}.hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (heq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u}
        (squareShapeIsoDeltaOneProd.{u}.hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))) :
        (⟨_, hDom⟩ : SSet.QCat.{u}) ⟶ ⟨_, hCod⟩)) :
    IsCoCartesianEdge (internalHomEdgeEval₀ A) sq := by
  apply arrowDom_isCoCartesian_of_colimitSquare sq
  intro n
  have hrlp := monomorphisms_rlp_of_qcatIsofibration_and_isBicategoricalEquivalence
    (ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u}
      (squareShapeIsoDeltaOneProd.{u}.hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))) :
      (⟨_, hDom⟩ : SSet.QCat.{u}) ⟶ ⟨_, hCod⟩) hiso heq
  exact hrlp (SSet.boundary.{u} n).ι (MorphismProperty.monomorphisms.infer_property _)

/-! ### Block 2C Duals: Limit Squares are `arrowCod`-Cartesian via `SSet.opFunctor` -/

/-- The opposite edge in `(ihom Δ[1]).obj A.op` corresponding to `sq` in `(ihom Δ[1]).obj A`
under `ihomDelta1OpIso A`. -/
noncomputable def arrowEdgeOp {A : SSet.{u}}
    (sq : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj A.op) _⦋1⦌ :=
  (ihomDelta1OpIso A).hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm sq)

private lemma ihomDelta1OpIso_hom_comp_eval₀ (Q : SSet.{u}) :
    (ihomDelta1OpIso Q).hom ≫ internalHomEdgeEval₀ Q.op =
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

private lemma isCartesianEdge_of_op_iso_left {E E' B : SSet.{u}} (q : E ⟶ B)
    (eIso : E.op ≅ E') (p' : E' ⟶ B.op)
    (hcomm : eIso.hom ≫ p' = SSet.opFunctor.map q)
    {u : E _⦋1⦌} (hu : IsCoCartesianEdge p' (eIso.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm u))) :
    IsCartesianEdge q u := by
  unfold IsCoCartesianEdge at hu
  have hpb : IsPullback q
      ((SSet.opFunctorCompOpFunctorIso.app E).inv ≫ SSet.opFunctor.map eIso.hom)
      (SSet.opFunctorCompOpFunctorIso.app B).inv
      (SSet.opFunctor.map p') := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Category.assoc, ← Functor.map_comp, hcomm]
    exact (SSet.opFunctorCompOpFunctorIso.inv.naturality q).symm
  have harg : ((SSet.opFunctorCompOpFunctorIso.app E).inv ≫
      SSet.opFunctor.map eIso.hom).app (op ⦋1⦌) u =
      SSet.opObjEquiv.symm (eIso.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm u)) := rfl
  exact IsCartesianEdge.of_pullback hpb (harg.symm ▸ hu)

/-- **Dual of Lurie HTT Lemma 6.1.1.1 (limit squares are `arrowCod`-Cartesian)**:
if `sq` is an edge of `(ihom Δ[1]).obj A` whose opposite square `arrowEdgeOp sq` in `A.op`
is a colimit square (its `diagramUnderRestriction pushoutCornerInclusion` has the right lifting
property against all `∂Δ[n] ↪ Δ[n]`), then `sq` is `internalHomEdgeEval₁ A`-Cartesian. -/
theorem arrowCod_isCartesian_of_limitSquare
    {A : SSet.{u}} [SSet.Quasicategory A]
    (sq : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌)
    (hlim : ∀ (n : ℕ),
      HasLiftingProperty (SSet.boundary.{u} n).ι
        (diagramUnderRestriction pushoutCornerInclusion.{u}
          (squareShapeIsoDeltaOneProd.{u}.hom ≫
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq))))) :
    IsCartesianEdge (internalHomEdgeEval₁ A) sq := by
  have : SSet.Quasicategory A.op := (opQCat ⟨A, inferInstance⟩).property
  have hcoCartOp : IsCoCartesianEdge (internalHomEdgeEval₀ A.op) (arrowEdgeOp sq) :=
    arrowDom_isCoCartesian_of_colimitSquare (arrowEdgeOp sq) hlim
  exact isCartesianEdge_of_op_iso_left (internalHomEdgeEval₁ A) (ihomDelta1OpIso A)
    (internalHomEdgeEval₀ A.op) (ihomDelta1OpIso_hom_comp_eval₀ A) hcoCartOp

/-- **Corollary of `arrowCod_isCartesian_of_limitSquare` for acyclic isofibrations**:
if `diagramUnderRestriction pushoutCornerInclusion (squareMapOfArrowEdge (arrowEdgeOp sq))`
in `A.op` is a `QCatIsofibration` and a `IsBicategoricalEquivalence` between quasicategories,
then `sq` is `internalHomEdgeEval₁ A`-Cartesian. -/
theorem arrowCod_isCartesian_of_limitSquare_equiv
    {A : SSet.{u}} [SSet.Quasicategory A]
    (sq : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋1⦌)
    (hDom : SSet.Quasicategory (diagramUnderSlice A.op SquareShape.{u}
      (squareShapeIsoDeltaOneProd.{u}.hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (hCod : SSet.Quasicategory (diagramUnderSlice A.op PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫
        squareShapeIsoDeltaOneProd.{u}.hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (hiso : QCatIsofibration (diagramUnderRestriction pushoutCornerInclusion.{u}
      (squareShapeIsoDeltaOneProd.{u}.hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (heq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u}
        (squareShapeIsoDeltaOneProd.{u}.hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))) :
        (⟨_, hDom⟩ : SSet.QCat.{u}) ⟶ ⟨_, hCod⟩)) :
    IsCartesianEdge (internalHomEdgeEval₁ A) sq := by
  have : SSet.Quasicategory A.op := (opQCat ⟨A, inferInstance⟩).property
  have hcoCartOp : IsCoCartesianEdge (internalHomEdgeEval₀ A.op) (arrowEdgeOp sq) :=
    arrowDom_isCoCartesian_of_colimitSquare_equiv (arrowEdgeOp sq) hDom hCod hiso heq
  exact isCartesianEdge_of_op_iso_left (internalHomEdgeEval₁ A) (ihomDelta1OpIso A)
    (internalHomEdgeEval₀ A.op) (ihomDelta1OpIso_hom_comp_eval₀ A) hcoCartOp

end ArrowCoCartesianFromColimitSquare

/-! ## Section 3: Colimit/Limit Square Roof Lifts, DirectDG Specializations, and Flatness / `hext₁` Discharge -/

section ColimitSquareRoofLiftsAndDirectDG

open LeanLCAExactChallenge.Infinity.RoofSourceMarkedHornExtensions
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-- **General `underSliceLeftRoofRightEval` coCartesian lifts from colimit squares**:
every edge in `A` admits an `underSliceLeftRoofRightEval A W x`-coCartesian lift whenever every
span `(w ∈ W, e)` in `A` completes to a colimit square whose target vertical leg lies in `W`. -/
theorem underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (hColim : ∀ (w e : A.obj _⦋1⦌),
      W.marked w → A.obj.δ (1 : Fin 2) w = A.obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) sq = e ∧
        W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (e : A.obj _⦋1⦌) (v : (underSliceLeftRoof A W x) _⦋0⦌)
    (hv : (underSliceLeftRoofRightEval A W x).app (op ⦋0⦌) v = A.obj.δ (1 : Fin 2) e) :
    ∃ u : (underSliceLeftRoof A W x) _⦋1⦌,
      (underSliceLeftRoofRightEval A W x).app (op ⦋1⦌) u = e ∧
      (underSliceLeftRoof A W x).δ (1 : Fin 2) u = v ∧
      IsCoCartesianEdge (underSliceLeftRoofRightEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  refine underSliceLeftRoofRightEval_exists_coCartesian_lift_of_leftOre A W x ?_ e v hv
  intro w e' hw hsrc
  obtain ⟨sq, h1, h2, h3, h4⟩ := hColim w e' hw hsrc
  exact ⟨sq, h1, h2, h3, arrowDom_isCoCartesian_of_colimitSquare sq h4⟩

/-- **General `overSliceRightRoofLeftEval` Cartesian lifts from limit squares**:
every edge in `A` admits an `overSliceRightRoofLeftEval A W x`-Cartesian lift whenever every
cospan `(w ∈ W, e)` in `A` completes to a limit square whose source vertical leg lies in `W`. -/
theorem overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (hLim : ∀ (w e : A.obj _⦋1⦌),
      W.marked w → A.obj.δ (0 : Fin 2) w = A.obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) sq = e ∧
        W.marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (e : A.obj _⦋1⦌) (v : (overSliceRightRoof A W x) _⦋0⦌)
    (hv : (overSliceRightRoofLeftEval A W x).app (op ⦋0⦌) v = A.obj.δ (0 : Fin 2) e) :
    ∃ u : (overSliceRightRoof A W x) _⦋1⦌,
      (overSliceRightRoofLeftEval A W x).app (op ⦋1⦌) u = e ∧
      (overSliceRightRoof A W x).δ (0 : Fin 2) u = v ∧
      IsCartesianEdge (overSliceRightRoofLeftEval A W x) u := by
  have : SSet.Quasicategory A.obj := A.property
  refine overSliceRightRoofLeftEval_exists_cartesian_lift_of_rightOre A W x ?_ e v hv
  intro w e' hw htgt
  obtain ⟨sq, h1, h2, h3, h4⟩ := hLim w e' hw htgt
  exact ⟨sq, h1, h2, h3, arrowCod_isCartesian_of_limitSquare sq h4⟩

/-! ### General Discharge of `QCatCoCartesianFlatness` (`hInner.1`) and `QCatRoofSourceMarkedHornExtensions` (`hext₁`) -/

/-- Discharges `hInner.1` (`SSet.InnerFibration (pStarProdProj (underSliceLeftRoofRightEval ...) Q.obj)`)
directly from colimit-square left-Ore completions for `saturatedEdgeMarking ell`. -/
theorem pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_colimitSquares
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hColim : ∀ (w e : A.obj _⦋1⦌),
      (saturatedEdgeMarking ell).marked w → A.obj.δ (1 : Fin 2) w = A.obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking ell).marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj) :=
  pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts ell x
    (underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares A
      (saturatedEdgeMarking ell) x hColim) Q

/-- Marked variant of `pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_colimitSquares`. -/
theorem vfMarkedPStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_colimitSquares
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hColim : ∀ (w e : A.obj _⦋1⦌),
      (saturatedEdgeMarking ell).marked w → A.obj.δ (1 : Fin 2) w = A.obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking ell).marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (VerticalFiberClosure.vfMarkedPStarProdProj
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj) :=
  vfMarkedPStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts ell x
    (underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares A
      (saturatedEdgeMarking ell) x hColim) Q

/-- Discharges `hext₁` in `underSliceLeftRoofPullback_hcart_of_rightHorn_ext` directly from
colimit-square left-Ore completions for `saturatedEdgeMarking ell`, leaving only target-side
`hext₂`. -/
theorem underSliceLeftRoofPullback_hcart_of_colimitSquares_and_hext2
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hColim : ∀ (w e : A.obj _⦋1⦌),
      (saturatedEdgeMarking ell).marked w → A.obj.δ (1 : Fin 2) w = A.obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking ell).marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 0 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 0 u = y ∧
      IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCartesianEdge
        (VerticalFiberClosure.vfMarkedPStarProdProj
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj (underSliceLeftRoofFiberMap_inverts_marked ell x)).app
          (op ⦋1⦌) u) :=
  underSliceLeftRoofPullback_hcart_of_coCartesianLifts_and_hext2 ell x
    (underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares A
      (saturatedEdgeMarking ell) x hColim)
    Q e y hy hext₂

/-- Discharges `hInner.1` (`SSet.InnerFibration (pStarProdProj (overSliceRightRoofLeftEval ...) Q.obj)`)
directly from limit-square right-Ore completions for `saturatedEdgeMarking ell`. -/
theorem pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_limitSquares
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hLim : ∀ (w e : A.obj _⦋1⦌),
      (saturatedEdgeMarking ell).marked w → A.obj.δ (0 : Fin 2) w = A.obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking ell).marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj) :=
  pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_cartesianLifts ell x
    (overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares A
      (saturatedEdgeMarking ell) x hLim) Q

/-- Marked variant of `pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_limitSquares`. -/
theorem vfMarkedPStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_limitSquares
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hLim : ∀ (w e : A.obj _⦋1⦌),
      (saturatedEdgeMarking ell).marked w → A.obj.δ (0 : Fin 2) w = A.obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking ell).marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (VerticalFiberClosure.vfMarkedPStarProdProj
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj) :=
  vfMarkedPStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_cartesianLifts ell x
    (overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares A
      (saturatedEdgeMarking ell) x hLim) Q

/-- Discharges `hext₁` in `overSliceRightRoofPullback_hcoCart_of_leftHorn_ext` directly from
limit-square right-Ore completions for `saturatedEdgeMarking ell`, leaving only target-side
`hext₂`. -/
theorem overSliceRightRoofPullback_hcoCart_of_limitSquares_and_hext2
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hLim : ∀ (w e : A.obj _⦋1⦌),
      (saturatedEdgeMarking ell).marked w → A.obj.δ (0 : Fin 2) w = A.obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq = arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking ell).marked (SSet.yonedaEquiv (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{u} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{u}
            (squareShapeIsoDeltaOneProd.{u}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 1 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 1 u = y ∧
      IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCoCartesianEdge
        (VerticalFiberClosure.vfMarkedPStarProdProj
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj (overSliceRightRoofFiberMap_inverts_marked ell x)).app
          (op ⦋1⦌) u) :=
  overSliceRightRoofPullback_hcoCart_of_cartesianLifts_and_hext2 ell x
    (overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares A
      (saturatedEdgeMarking ell) x hLim)
    Q e y hy hext₂

/-! ### Level 0 Specializations for `directDGCoherentNerveToLocalizedQCatMap` -/

/-- Level 0 (`directDGCoherentNerveToLocalizedQCatMap`): `underSliceLeftRoofRightEval`
coCartesian lifts from colimit squares. -/
theorem directDG_underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hColim : ∀ (w e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌),
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked w →
      directDGHomotopyCoherentNerveQCat.obj.δ (1 : Fin 2) w =
        directDGHomotopyCoherentNerveQCat.obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (1 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀ directDGHomotopyCoherentNerveQCat.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌)
    (v : (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋0⦌)
    (hv : (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).app (op ⦋0⦌) v =
        directDGHomotopyCoherentNerveQCat.obj.δ (1 : Fin 2) e) :
    ∃ u : (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋1⦌,
      (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).app (op ⦋1⦌) u = e ∧
      (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ (1 : Fin 2) u = v ∧
      IsCoCartesianEdge (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) u :=
  underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares
    directDGHomotopyCoherentNerveQCat
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x hColim e v hv

/-- Level 0 (`directDGCoherentNerveToLocalizedQCatMap`): `overSliceRightRoofLeftEval`
Cartesian lifts from limit squares. -/
theorem directDG_overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hLim : ∀ (w e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌),
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked w →
      directDGHomotopyCoherentNerveQCat.obj.δ (0 : Fin 2) w =
        directDGHomotopyCoherentNerveQCat.obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (0 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁ directDGHomotopyCoherentNerveQCat.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌)
    (v : (overSliceRightRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋0⦌)
    (hv : (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).app (op ⦋0⦌) v =
        directDGHomotopyCoherentNerveQCat.obj.δ (0 : Fin 2) e) :
    ∃ u : (overSliceRightRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋1⦌,
      (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).app (op ⦋1⦌) u = e ∧
      (overSliceRightRoof directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ (0 : Fin 2) u = v ∧
      IsCartesianEdge (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) u :=
  overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares
    directDGHomotopyCoherentNerveQCat
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x hLim e v hv

/-- Level 0 (`directDGCoherentNerveToLocalizedQCatMap`): `hInner.1` for `underSliceLeftRoofRightEval`
from colimit squares. -/
theorem directDG_pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_colimitSquares
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hColim : ∀ (w e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌),
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked w →
      directDGHomotopyCoherentNerveQCat.obj.δ (1 : Fin 2) w =
        directDGHomotopyCoherentNerveQCat.obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (1 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀ directDGHomotopyCoherentNerveQCat.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (Q : SSet.QCat.{1}) :
    SSet.InnerFibration
      (pStarProdProj
        (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) Q.obj) :=
  pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_colimitSquares
    directDGCoherentNerveToLocalizedQCatMap x hColim Q

/-- Level 0 (`directDGCoherentNerveToLocalizedQCatMap`): `hInner.1` for `overSliceRightRoofLeftEval`
from limit squares. -/
theorem directDG_pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_limitSquares
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hLim : ∀ (w e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌),
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked w →
      directDGHomotopyCoherentNerveQCat.obj.δ (0 : Fin 2) w =
        directDGHomotopyCoherentNerveQCat.obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (0 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁ directDGHomotopyCoherentNerveQCat.obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (Q : SSet.QCat.{1}) :
    SSet.InnerFibration
      (pStarProdProj
        (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) Q.obj) :=
  pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_limitSquares
    directDGCoherentNerveToLocalizedQCatMap x hLim Q

/-! ### Level 1 Specializations for `functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap` -/

/-- Level 1 (`functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`):
`underSliceLeftRoofRightEval` coCartesian lifts from colimit squares in the arrow quasicategory. -/
theorem directDG_arrow_underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares
    (x : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌)
    (hColim : ∀ (w e : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌),
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked w →
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (1 : Fin 2) w =
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (1 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj
              (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (e : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
    (v : (underSliceLeftRoof
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x) _⦋0⦌)
    (hv : (underSliceLeftRoofRightEval
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x).app (op ⦋0⦌) v =
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (1 : Fin 2) e) :
    ∃ u : (underSliceLeftRoof
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x) _⦋1⦌,
      (underSliceLeftRoofRightEval
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x).app (op ⦋1⦌) u = e ∧
      (underSliceLeftRoof
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x).δ (1 : Fin 2) u = v ∧
      IsCoCartesianEdge (underSliceLeftRoofRightEval
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x) u :=
  underSliceLeftRoofRightEval_exists_coCartesian_lift_of_colimitSquares
    (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
    (saturatedEdgeMarking
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x hColim e v hv

/-- Level 1 (`functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`):
`overSliceRightRoofLeftEval` Cartesian lifts from limit squares in the arrow quasicategory. -/
theorem directDG_arrow_overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares
    (x : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌)
    (hLim : ∀ (w e : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌),
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked w →
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (0 : Fin 2) w =
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (0 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj
              (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (e : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
    (v : (overSliceRightRoof
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x) _⦋0⦌)
    (hv : (overSliceRightRoofLeftEval
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x).app (op ⦋0⦌) v =
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (0 : Fin 2) e) :
    ∃ u : (overSliceRightRoof
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x) _⦋1⦌,
      (overSliceRightRoofLeftEval
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x).app (op ⦋1⦌) u = e ∧
      (overSliceRightRoof
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x).δ (0 : Fin 2) u = v ∧
      IsCartesianEdge (overSliceRightRoofLeftEval
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x) u :=
  overSliceRightRoofLeftEval_exists_cartesian_lift_of_limitSquares
    (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
    (saturatedEdgeMarking
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x hLim e v hv

/-- Level 1 (`functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`): `hInner.1` for
`underSliceLeftRoofRightEval` from colimit squares. -/
theorem directDG_arrow_pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_colimitSquares
    (x : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌)
    (hColim : ∀ (w e : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌),
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked w →
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (1 : Fin 2) w =
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (1 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (1 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₀
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj
              (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (0 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))))
    (Q : SSet.QCat.{1}) :
    SSet.InnerFibration
      (pStarProdProj
        (underSliceLeftRoofRightEval
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
          (saturatedEdgeMarking
            (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x)
        Q.obj) :=
  pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_colimitSquares
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) x hColim Q

/-- Level 1 (`functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`): `hInner.1` for
`overSliceRightRoofLeftEval` from limit squares. -/
theorem directDG_arrow_pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_limitSquares
    (x : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌)
    (hLim : ∀ (w e : (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌),
      (saturatedEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked w →
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (0 : Fin 2) w =
      (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj.δ (0 : Fin 2) e →
      ∃ sq : ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj) _⦋1⦌,
        ((ihom (Δ[1] : SSet.{1})).obj
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (0 : Fin 2) sq =
          arrowVertexOfEdge w ∧
        (internalHomEdgeEval₁
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).app (op ⦋1⦌) sq = e ∧
        (saturatedEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).marked
          (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
            (((ihom (Δ[1] : SSet.{1})).obj
              (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj).δ (1 : Fin 2) sq)))) ∧
        ∀ (n : ℕ), HasLiftingProperty (SSet.boundary.{1} n).ι
          (diagramUnderRestriction pushoutCornerInclusion.{1}
            (squareShapeIsoDeltaOneProd.{1}.hom ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowEdgeOp sq)))))
    (Q : SSet.QCat.{1}) :
    SSet.InnerFibration
      (pStarProdProj
        (overSliceRightRoofLeftEval
          (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
          (saturatedEdgeMarking
            (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) x)
        Q.obj) :=
  pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_limitSquares
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) x hLim Q

end ColimitSquareRoofLiftsAndDirectDG

end LeanLCAExactChallenge.Infinity.DirectRoofCoCartesianLifts
