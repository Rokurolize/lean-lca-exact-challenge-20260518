/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointFiberPosBoundaryLift
import LeanLCAExactChallenge.Infinity.LeftFibrationIsoLift
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCornerExtensions
import LeanLCAExactChallenge.Infinity.QCatLeftRoofFiberLocalization
import LeanLCAExactChallenge.Infinity.QCatMarkedHornExtensions

/-!
# CoCartesian and Cartesian Lifts for Roof Evaluations & Marked Horn Extensions

This module establishes the unconditional fibration, coCartesian/Cartesian lift, and
marked horn-extension discharge theorems for the equivalence-leg roof evaluations
`underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x` and
`overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x`:

1. **Section 1 (`EquivRoofLeftRightFibration`)**:
   - `equivEdgeEval₀_leftFibration` and `equivEdgeEval₁_rightFibration` from the
     trivial-fibration (`monomorphisms.rlp`) results in `EndpointFiberPosBoundaryLift`.
   - Canonical pullback decompositions
     `underSliceLeftRoofEquivPullbackIso : underSliceLeftRoof L (equivEdgeMarking L.obj) x ≅
       pullback (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj)`
     and
     `overSliceRightRoofEquivPullbackIso : overSliceRightRoof L (equivEdgeMarking L.obj) x ≅
       pullback (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj)`.
   - Unconditional instances `underSliceLeftRoofRightEval_leftFibration`,
     `underSliceLeftRoofPullback_leftFibration`,
     `overSliceRightRoofLeftEval_rightFibration`, and
     `overSliceRightRoofPullback_rightFibration`.

2. **Section 2 (`RoofCoCartesianAndCartesianLifts`)**:
   - General `LeftFibration.allEdges_isCoCartesian`, `LeftFibration.exists_coCartesian_lift`,
     `RightFibration.allEdges_isCartesian`, and `RightFibration.exists_cartesian_lift`.
   - Instantiations for `underSliceLeftRoofRightEval`, `underSliceLeftRoofPullback`,
     `overSliceRightRoofLeftEval`, and `overSliceRightRoofPullback`, together with
     unconditional target- and source-fiber retraction existence theorems.

3. **Section 3 (`MarkedRoofHCartCoCartDischarge`)**:
   - Automatic discharge of the `LeftFibration`/`RightFibration` and fiberwise `InvertsMarkedEdges`
     hypotheses (`hW`) in `QCatMarkedHornExtensions`, yielding
     `underSliceLeftRoofPullback_hcart_of_rightHorn_ext` and
     `overSliceRightRoofPullback_hcoCart_of_leftHorn_ext`.

4. **Section 4 (`BaseTransferOfRightAndLeftHornExtensions`)**:
   - Pullback-pasting base-transfer reductions `underSliceLeftRoofPullback_hext2_of_base`
     and `overSliceRightRoofPullback_hext2_of_base` for the adjoint outer-horn extension
     obligations `hext₂`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open MonoidalCategory Simplicial Opposite
open UnderSliceLocalization
open UnderSliceLeftRoofFibration
open FiberwisePStarProd
open VerticalFiberClosure
open LeftRoofRightPullbackEquiv
open MarkedCartesianLifts
open MarkedHornExtensions
open scoped MonoidalClosed Classical

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: Unconditional Left/Right Fibration Structure on Equivalence-Leg Roofs -/

section EquivRoofLeftRightFibration

/-- `equivEdgeEval₀ Q : equivalenceEdgeInternalHom Q ⟶ Q` is a `LeftFibration` for every
quasicategory `Q` (since it has the RLP against all monomorphisms, hence all left horns). -/
instance equivEdgeEval₀_leftFibration (Q : SSet.{u}) [SSet.Quasicategory Q] :
    LeftFibration (equivEdgeEval₀ Q) := by
  refine ⟨fun A B i hi ↦ ?_⟩
  cases hi with
  | intro j _ =>
      exact equivEdgeEval₀_mem_monomorphisms_rlp Q _ (monomorphisms.infer_property _)

/-- `equivEdgeEval₁ Q : equivalenceEdgeInternalHom Q ⟶ Q` is a `RightFibration` for every
quasicategory `Q` (since it has the RLP against all monomorphisms, hence all right horns). -/
instance equivEdgeEval₁_rightFibration (Q : SSet.{u}) [SSet.Quasicategory Q] :
    RightFibration (equivEdgeEval₁ Q) := by
  refine ⟨fun A B i hi ↦ ?_⟩
  cases hi with
  | intro j _ =>
      exact equivEdgeEval₁_mem_monomorphisms_rlp Q _ (monomorphisms.infer_property _)

private noncomputable def stdDelta0IsoUnit_rccl :
    (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

private lemma delta0_eq_unitHom_rccl :
    SSet.stdSimplex.δ (0 : Fin 2) =
      stdDelta0IsoUnit_rccl.{u}.hom ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j
  rfl

private lemma delta1_eq_unitHom_rccl :
    SSet.stdSimplex.δ (1 : Fin 2) =
      stdDelta0IsoUnit_rccl.{u}.hom ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j
  rfl

private lemma uncurry_comp_pre_rccl {A B X Q : SSet.{u}} (i : A ⟶ B)
    (k : X ⟶ (ihom B).obj Q) :
    MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre i).app Q) =
      (i ▷ X) ≫ MonoidalClosed.uncurry k := by
  simp [MonoidalClosed.uncurry_eq, MonoidalClosed.pre, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc]

private lemma pre_delta0_eq_of_eval1_eq_rccl {X Q : SSet.{u}}
    {f g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q}
    (h : f ≫ internalHomEdgeEval₁ Q = g ≫ internalHomEdgeEval₁ Q) :
    f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q =
      g ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q := by
  apply MonoidalClosed.uncurry_injective
  have hunc : ∀ (k : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q),
      MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q) =
        (stdDelta0IsoUnit_rccl.{u}.hom ▷ X) ≫ (λ_ X).hom ≫ (k ≫ internalHomEdgeEval₁ Q) := by
    intro k
    rw [uncurry_comp_pre_rccl, delta0_eq_unitHom_rccl, MonoidalClosed.uncurry_eq]
    dsimp only [internalHomEdgeEval₁, internalHomEvaluationAtVertex]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    congr 1
  rw [hunc f, hunc g, h]

private lemma pre_delta1_eq_of_eval0_eq_rccl {X Q : SSet.{u}}
    {f g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q}
    (h : f ≫ internalHomEdgeEval₀ Q = g ≫ internalHomEdgeEval₀ Q) :
    f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q =
      g ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q := by
  apply MonoidalClosed.uncurry_injective
  have hunc : ∀ (k : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q),
      MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q) =
        (stdDelta0IsoUnit_rccl.{u}.hom ▷ X) ≫ (λ_ X).hom ≫ (k ≫ internalHomEdgeEval₀ Q) := by
    intro k
    rw [uncurry_comp_pre_rccl, delta1_eq_unitHom_rccl, MonoidalClosed.uncurry_eq]
    dsimp only [internalHomEdgeEval₀, internalHomEvaluationAtVertex]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    congr 1
  rw [hunc f, hunc g, h]

private lemma internalHomPrecomp_comp_eval_rccl {A B : SSet.{u}} (f : A ⟶ B) (L : SSet.{u})
    (v : A _⦋0⦌) :
    internalHomPrecomp f L ≫ internalHomEvaluationAtVertex A L v =
      internalHomEvaluationAtVertex B L (f.app (op ⦋0⦌) v) := by
  dsimp only [internalHomPrecomp, internalHomEvaluationAtVertex]
  have hunit : (SSet.unitHomEquiv A).symm v ≫ f =
      (SSet.unitHomEquiv B).symm (f.app (op ⦋0⦌) v) := by
    apply (SSet.unitHomEquiv B).injective
    simp [SSet.unitHomEquiv]
  have h1 : (MonoidalClosed.pre f).app L ≫ (λ_ ((ihom A).obj L)).inv =
      (λ_ ((ihom B).obj L)).inv ≫ (𝟙_ SSet.{u} ◁ (MonoidalClosed.pre f).app L) := by
    simp
  rw [← Category.assoc, h1, Category.assoc]
  congr 1
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hev : A ◁ (MonoidalClosed.pre f).app L ≫ (ihom.ev A).app L =
      f ▷ ((ihom B).obj L) ≫ (ihom.ev B).app L := by
    rw [← MonoidalClosed.uncurry_eq, ← Category.id_comp ((MonoidalClosed.pre f).app L),
      MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_eq,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
    hev, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hunit]

private lemma pullbackCorner_eval1_eq (L : SSet.{u}) :
    internalHomPrecomp pullbackCornerLeftInclusion.{u} L ≫ internalHomEdgeEval₁ L =
      internalHomPrecomp pullbackCornerRightInclusion.{u} L ≫ internalHomEdgeEval₁ L := by
  dsimp only [internalHomEdgeEval₁]
  rw [internalHomPrecomp_comp_eval_rccl, internalHomPrecomp_comp_eval_rccl]
  rfl

private lemma pushoutCorner_eval0_eq (L : SSet.{u}) :
    internalHomPrecomp pushoutCornerLeftInclusion.{u} L ≫ internalHomEdgeEval₀ L =
      internalHomPrecomp pushoutCornerRightInclusion.{u} L ≫ internalHomEdgeEval₀ L := by
  dsimp only [internalHomEdgeEval₀]
  rw [internalHomPrecomp_comp_eval_rccl, internalHomPrecomp_comp_eval_rccl]
  rfl

private lemma leftFibration_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    LeftFibration f := ⟨fun _ _ _ _ ↦ inferInstance⟩

private lemma rightFibration_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    RightFibration f := ⟨fun _ _ _ _ ↦ inferInstance⟩

/-- Canonical pullback decomposition of `underSliceLeftRoof L (equivEdgeMarking L.obj) x`:
a right roof `(x → y' ≃ y)` with equivalence right leg is canonically equivalent to a pair
consisting of an arrow `(x → y')` in `edgeSourceFiber L.obj x` and an equivalence `(y ≃ y')`
in `equivalenceEdgeInternalHom L.obj` with matching target `y'`. -/
noncomputable def underSliceLeftRoofEquivPullbackIso (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    underSliceLeftRoof L (equivEdgeMarking L.obj) x ≅
      pullback (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj) := by
  let W := equivEdgeMarking L.obj
  let pL := rightRoofEvalLeft L W
  let s : underSliceLeftRoof L W x ⟶ (rightRoofQCat L W).obj :=
    pullback.snd (endpointVertex L.obj x) pL
  let toLeft : underSliceLeftRoof L W x ⟶ edgeSourceFiber L.obj x :=
    pullback.lift
      (pullback.fst (endpointVertex L.obj x) pL)
      (s ≫ (rightRoofToArrow L W).hom)
      (by
        rw [Category.assoc]
        exact pullback.condition)
  have hRightRange :
      SSet.Subcomplex.range
        (s ≫ (rightRoofQCatIncl L W).hom ≫
          internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj) ≤
        equivalenceEdgeInternalHom L.obj := by
    rintro U _ ⟨z, rfl⟩ i
    let v0 : (rightRoofQCat L W).obj _⦋0⦌ :=
      (rightRoofQCat L W).obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op (s.app U z)
    have hv0 : isRightRoofVertex L W ((rightRoofQCatIncl L W).hom.app (op ⦋0⦌) v0) :=
      v0.property (0 : Fin 1)
    have hnat1 :
        ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          ((s ≫ (rightRoofQCatIncl L W).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app U z) =
        (internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌)
          ((rightRoofQCatIncl L W).hom.app (op ⦋0⦌) v0) := by
      have h1 := NatTrans.naturality_apply
        ((rightRoofQCatIncl L W).hom ≫ internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op (s.app U z)
      exact h1.symm
    change EdgeIsEquivalence
      (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          (((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((s ≫ (rightRoofQCatIncl L W).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app U z)))))
    rw [hnat1, internalHomVertexMap_precomp]
    exact hv0
  let toRight : underSliceLeftRoof L W x ⟶ (equivalenceEdgeInternalHom L.obj : SSet.{u}) :=
    SSet.Subcomplex.lift
      (s ≫ (rightRoofQCatIncl L W).hom ≫
        internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj)
      hRightRange
  let homMap : underSliceLeftRoof L W x ⟶
      pullback (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj) :=
    pullback.lift toLeft toRight (by
      dsimp only [toLeft, toRight, edgeSourceFiberTarget, equivEdgeEval₁]
      rw [← Category.assoc]
      erw [pullback.lift_snd]
      rw [Category.assoc, SSet.Subcomplex.lift_ι_assoc]
      have hToArrow : (rightRoofToArrow L W).hom =
          (rightRoofQCatIncl L W).hom ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj :=
        rfl
      rw [hToArrow, Category.assoc, Category.assoc, Category.assoc, pullbackCorner_eval1_eq])
  let P := pullback (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj)
  let sqL : P ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    pullback.fst (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj) ≫
      pullback.snd (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj)
  let sqR : P ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    pullback.snd (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj) ≫
      (equivalenceEdgeInternalHom L.obj).ι
  have h1 : sqL ≫ internalHomEdgeEval₁ L.obj = sqR ≫ internalHomEdgeEval₁ L.obj := by
    dsimp only [sqL, sqR]
    rw [Category.assoc, Category.assoc]
    exact pullback.condition
  let hpb := ((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip
  let sqC : P ⟶ (ihom PullbackCornerShape.{u}).obj L.obj :=
    hpb.lift sqL sqR (pre_delta0_eq_of_eval1_eq_rccl h1)
  have hsqCL : sqC ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = sqL :=
    hpb.lift_fst _ _ _
  have hsqCR : sqC ≫ internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj = sqR :=
    hpb.lift_snd _ _ _
  have hsqCRange : SSet.Subcomplex.range sqC ≤
      fullSubcomplexOnVertices ((ihom PullbackCornerShape.{u}).obj L.obj)
        (isRightRoofVertex L W) := by
    rintro U _ ⟨z, rfl⟩ i
    let vR : (equivalenceEdgeInternalHom L.obj : SSet.{u}) _⦋0⦌ :=
      (equivalenceEdgeInternalHom L.obj : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((pullback.snd (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj)).app U z)
    have hvR : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj ((equivalenceEdgeInternalHom L.obj).ι.app (op ⦋0⦌) vR)))) :=
      vR.property (0 : Fin 1)
    have hnatR :
        (internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌)
          (((ihom PullbackCornerShape.{u}).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            (sqC.app U z)) =
        (equivalenceEdgeInternalHom L.obj).ι.app (op ⦋0⦌) vR := by
      have h1' := NatTrans.naturality_apply
        (internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op (sqC.app U z)
      have h2' : (internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app U (sqC.app U z) =
          sqR.app U z := by
        exact congrArg (fun f : P ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj ↦ f.app U z) hsqCR
      rw [h1', h2']
      have h3' := NatTrans.naturality_apply
        (equivalenceEdgeInternalHom L.obj).ι
        (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((pullback.snd (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj)).app U z)
      exact h3'.symm
    unfold isRightRoofVertex W equivEdgeMarking
    have heq :
        ((internalHomVertexMap PullbackCornerShape.{u} L.obj
          (((ihom PullbackCornerShape.{u}).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            (sqC.app U z))).app (op ⦋1⦌)
          (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) =
        SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
            ((equivalenceEdgeInternalHom L.obj).ι.app (op ⦋0⦌) vR)) := by
      rw [← hnatR, internalHomVertexMap_precomp]
      rfl
    rw [heq]
    exact hvR
  let sqRoof : P ⟶ (rightRoofQCat L W).obj :=
    SSet.Subcomplex.lift sqC hsqCRange
  let invMap : P ⟶ underSliceLeftRoof L W x :=
    pullback.lift
      (pullback.fst (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj) ≫
        pullback.fst (endpointVertex L.obj x) (internalHomEdgeEval₀ L.obj))
      sqRoof
      (by
        dsimp only [sqRoof, pL, rightRoofEvalLeft]
        have hcomp : sqRoof ≫ (rightRoofToArrow L W).hom = sqL := by
          change sqRoof ≫ (rightRoofQCatIncl L W).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = sqL
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact hsqCL
        rw [← Category.assoc, hcomp]
        dsimp only [sqL]
        rw [Category.assoc, Category.assoc, ← pullback.condition])
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        apply pullback.hom_ext
        · dsimp only [homMap, invMap, toLeft, pL]
          rw [Category.assoc, Category.id_comp]
          erw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]
          rfl
        · have hMono : Mono (rightRoofQCatIncl L W).hom := by
            change Mono (SSet.Subcomplex.ι _); infer_instance
          apply (cancel_mono (rightRoofQCatIncl L W).hom).1
          rw [Category.id_comp, Category.assoc, Category.assoc]
          have hlift : invMap ≫ pullback.snd (endpointVertex L.obj x) pL ≫
              (rightRoofQCatIncl L W).hom = sqC := by
            rw [← Category.assoc]
            erw [pullback.lift_snd]
            exact SSet.Subcomplex.lift_ι _ _
          erw [hlift]
          apply hpb.hom_ext
          · rw [Category.assoc]
            erw [hsqCL]
            change homMap ≫ sqL = s ≫ (rightRoofToArrow L W).hom
            dsimp only [sqL, homMap, toLeft]
            rw [← Category.assoc, pullback.lift_fst]
            erw [pullback.lift_snd]
          · rw [Category.assoc]
            erw [hsqCR]
            change homMap ≫ sqR = s ≫ (rightRoofQCatIncl L W).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj
            dsimp only [sqR, homMap, toRight]
            rw [← Category.assoc, pullback.lift_snd, SSet.Subcomplex.lift_ι]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · dsimp only [homMap, invMap, toLeft]
            rw [Category.assoc, Category.assoc, Category.id_comp]
            erw [pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
          · dsimp only [homMap, invMap, toLeft]
            rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_fst_assoc]
            erw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
            change sqRoof ≫ (rightRoofQCatIncl L W).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = sqL
            rw [← Category.assoc]
            erw [SSet.Subcomplex.lift_ι]
            exact hsqCL
        · apply (cancel_mono (equivalenceEdgeInternalHom L.obj).ι).1
          dsimp only [homMap, invMap, toRight]
          rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_snd_assoc]
          rw [SSet.Subcomplex.lift_ι _ hRightRange, ← Category.assoc]
          erw [pullback.lift_snd]
          change sqRoof ≫ (rightRoofQCatIncl L W).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj = sqR
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact hsqCR }

lemma underSliceLeftRoofEquivPullbackIso_hom_comp_eval0 (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    (underSliceLeftRoofEquivPullbackIso L x).hom ≫
      pullback.snd (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj) ≫
      equivEdgeEval₀ L.obj =
    underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x := by
  dsimp only [underSliceLeftRoofEquivPullbackIso, underSliceLeftRoofRightEval,
    rightRoofEvalRight, equivEdgeEval₀]
  rw [← Category.assoc, pullback.lift_snd, ← Category.assoc, SSet.Subcomplex.lift_ι,
    Category.assoc, Category.assoc]

/-- **Unconditional `LeftFibration` theorem for `underSliceLeftRoofRightEval`**:
for every quasicategory `L` and vertex `x : L.obj _⦋0⦌`, the right-endpoint evaluation
`underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x` is a `LeftFibration`. -/
instance underSliceLeftRoofRightEval_leftFibration (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    LeftFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) := by
  have : SSet.Quasicategory L.obj := L.property
  have : LeftFibration (edgeSourceFiberTarget L.obj x) := inferInstance
  have : LeftFibration (pullback.snd (edgeSourceFiberTarget L.obj x) (equivEdgeEval₁ L.obj)) :=
    leftFibration_pullback_snd _ _
  have : LeftFibration (equivEdgeEval₀ L.obj) := inferInstance
  have : LeftFibration ((underSliceLeftRoofEquivPullbackIso L x).hom) :=
    leftFibration_of_isIso _
  rw [← underSliceLeftRoofEquivPullbackIso_hom_comp_eval0 L x]
  exact leftFibration_comp _ _

/-- **Unconditional `LeftFibration` theorem for the pulled-back roof projection**
`pullback.fst ell.hom (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell x))`. -/
instance underSliceLeftRoofPullback_leftFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    LeftFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
  ⟨leftFibrations.pullback_fst _ _ LeftFibration.mem⟩

/-- Dual canonical pullback decomposition of `overSliceRightRoof L (equivEdgeMarking L.obj) x`:
a left roof `(y ≃ y' → x)` with equivalence left leg is canonically equivalent to a pair
consisting of an arrow `(y' → x)` in `edgeTargetFiber L.obj x` and an equivalence `(y' ≃ y)`
in `equivalenceEdgeInternalHom L.obj` with matching source `y'`. -/
noncomputable def overSliceRightRoofEquivPullbackIso (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    overSliceRightRoof L (equivEdgeMarking L.obj) x ≅
      pullback (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj) := by
  let W := equivEdgeMarking L.obj
  let pR := leftRoofEvalRight L W
  let s : overSliceRightRoof L W x ⟶ (leftRoofQCat L W).obj :=
    pullback.snd (endpointVertex L.obj x) pR
  let toRight : overSliceRightRoof L W x ⟶ edgeTargetFiber L.obj x :=
    pullback.lift
      (pullback.fst (endpointVertex L.obj x) pR)
      (s ≫ (leftRoofToArrow L W).hom)
      (by
        rw [Category.assoc]
        exact pullback.condition)
  have hLeftRange :
      SSet.Subcomplex.range
        (s ≫ (leftRoofQCatIncl L W).hom ≫
          internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj) ≤
        equivalenceEdgeInternalHom L.obj := by
    rintro U _ ⟨z, rfl⟩ i
    let v0 : (leftRoofQCat L W).obj _⦋0⦌ :=
      (leftRoofQCat L W).obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op (s.app U z)
    have hv0 : isLeftRoofVertex L W ((leftRoofQCatIncl L W).hom.app (op ⦋0⦌) v0) :=
      v0.property (0 : Fin 1)
    have hnat1 :
        ((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          ((s ≫ (leftRoofQCatIncl L W).hom ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app U z) =
        (internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌)
          ((leftRoofQCatIncl L W).hom.app (op ⦋0⦌) v0) := by
      have h1 := NatTrans.naturality_apply
        ((leftRoofQCatIncl L W).hom ≫ internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op (s.app U z)
      exact h1.symm
    change EdgeIsEquivalence
      (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
          (((ihom (Δ[1] : SSet.{u})).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((s ≫ (leftRoofQCatIncl L W).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app U z)))))
    rw [hnat1, internalHomVertexMap_precomp]
    exact hv0
  let toLeft : overSliceRightRoof L W x ⟶ (equivalenceEdgeInternalHom L.obj : SSet.{u}) :=
    SSet.Subcomplex.lift
      (s ≫ (leftRoofQCatIncl L W).hom ≫
        internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj)
      hLeftRange
  let homMap : overSliceRightRoof L W x ⟶
      pullback (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj) :=
    pullback.lift toRight toLeft (by
      dsimp only [toRight, toLeft, edgeTargetFiberSource, equivEdgeEval₀]
      rw [← Category.assoc]
      erw [pullback.lift_snd]
      rw [Category.assoc, SSet.Subcomplex.lift_ι_assoc]
      have hToArrow : (leftRoofToArrow L W).hom =
          (leftRoofQCatIncl L W).hom ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj :=
        rfl
      rw [hToArrow, Category.assoc, Category.assoc, Category.assoc, pushoutCorner_eval0_eq])
  let P := pullback (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj)
  let sqL : P ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    pullback.snd (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj) ≫
      (equivalenceEdgeInternalHom L.obj).ι
  let sqR : P ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    pullback.fst (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj) ≫
      pullback.snd (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj)
  have h0 : sqL ≫ internalHomEdgeEval₀ L.obj = sqR ≫ internalHomEdgeEval₀ L.obj := by
    dsimp only [sqL, sqR]
    rw [Category.assoc, Category.assoc]
    exact pullback.condition.symm
  let hpb := ((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
    pushoutCornerShape_isPushout.{u}.op).flip
  let sqC : P ⟶ (ihom PushoutCornerShape.{u}).obj L.obj :=
    hpb.lift sqL sqR (pre_delta1_eq_of_eval0_eq_rccl h0)
  have hsqCL : sqC ≫ internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj = sqL :=
    hpb.lift_fst _ _ _
  have hsqCR : sqC ≫ internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj = sqR :=
    hpb.lift_snd _ _ _
  have hsqCRange : SSet.Subcomplex.range sqC ≤
      fullSubcomplexOnVertices ((ihom PushoutCornerShape.{u}).obj L.obj)
        (isLeftRoofVertex L W) := by
    rintro U _ ⟨z, rfl⟩ i
    let vL : (equivalenceEdgeInternalHom L.obj : SSet.{u}) _⦋0⦌ :=
      (equivalenceEdgeInternalHom L.obj : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((pullback.snd (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj)).app U z)
    have hvL : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj ((equivalenceEdgeInternalHom L.obj).ι.app (op ⦋0⦌) vL)))) :=
      vL.property (0 : Fin 1)
    have hnatL :
        (internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌)
          (((ihom PushoutCornerShape.{u}).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            (sqC.app U z)) =
        (equivalenceEdgeInternalHom L.obj).ι.app (op ⦋0⦌) vL := by
      have h1' := NatTrans.naturality_apply
        (internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op (sqC.app U z)
      have h2' : (internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj).app U (sqC.app U z) =
          sqL.app U z := by
        exact congrArg (fun f : P ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj ↦ f.app U z) hsqCL
      rw [h1', h2']
      have h3' := NatTrans.naturality_apply
        (equivalenceEdgeInternalHom L.obj).ι
        (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((pullback.snd (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj)).app U z)
      exact h3'.symm
    unfold isLeftRoofVertex W equivEdgeMarking
    have heq :
        ((internalHomVertexMap PushoutCornerShape.{u} L.obj
          (((ihom PushoutCornerShape.{u}).obj L.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            (sqC.app U z))).app (op ⦋1⦌)
          (pushoutCornerLeftInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) =
        SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
            ((equivalenceEdgeInternalHom L.obj).ι.app (op ⦋0⦌) vL)) := by
      rw [← hnatL, internalHomVertexMap_precomp]
      rfl
    rw [heq]
    exact hvL
  let sqRoof : P ⟶ (leftRoofQCat L W).obj :=
    SSet.Subcomplex.lift sqC hsqCRange
  let invMap : P ⟶ overSliceRightRoof L W x :=
    pullback.lift
      (pullback.fst (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj) ≫
        pullback.fst (endpointVertex L.obj x) (internalHomEdgeEval₁ L.obj))
      sqRoof
      (by
        dsimp only [sqRoof, pR, leftRoofEvalRight]
        have hcomp : sqRoof ≫ (leftRoofToArrow L W).hom = sqR := by
          change sqRoof ≫ (leftRoofQCatIncl L W).hom ≫
            internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj = sqR
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact hsqCR
        rw [← Category.assoc, hcomp]
        dsimp only [sqR]
        rw [Category.assoc, Category.assoc, ← pullback.condition])
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        apply pullback.hom_ext
        · dsimp only [homMap, invMap, toRight, pR]
          rw [Category.assoc, Category.id_comp]
          erw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst, pullback.lift_fst]
          rfl
        · have hMono : Mono (leftRoofQCatIncl L W).hom := by
            change Mono (SSet.Subcomplex.ι _); infer_instance
          apply (cancel_mono (leftRoofQCatIncl L W).hom).1
          rw [Category.id_comp, Category.assoc, Category.assoc]
          have hlift : invMap ≫ pullback.snd (endpointVertex L.obj x) pR ≫
              (leftRoofQCatIncl L W).hom = sqC := by
            rw [← Category.assoc]
            erw [pullback.lift_snd]
            exact SSet.Subcomplex.lift_ι _ _
          erw [hlift]
          apply hpb.hom_ext
          · rw [Category.assoc]
            erw [hsqCL]
            change homMap ≫ sqL = s ≫ (leftRoofQCatIncl L W).hom ≫
              internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj
            dsimp only [sqL, homMap, toLeft]
            rw [← Category.assoc, pullback.lift_snd, SSet.Subcomplex.lift_ι]
          · rw [Category.assoc]
            erw [hsqCR]
            change homMap ≫ sqR = s ≫ (leftRoofToArrow L W).hom
            dsimp only [sqR, homMap, toRight]
            rw [← Category.assoc, pullback.lift_fst]
            erw [pullback.lift_snd]
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · dsimp only [homMap, invMap, toRight]
            rw [Category.assoc, Category.assoc, Category.id_comp]
            erw [pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
          · dsimp only [homMap, invMap, toRight]
            rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_fst_assoc]
            erw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
            change sqRoof ≫ (leftRoofQCatIncl L W).hom ≫
              internalHomPrecomp pushoutCornerRightInclusion.{u} L.obj = sqR
            rw [← Category.assoc]
            erw [SSet.Subcomplex.lift_ι]
            exact hsqCR
        · apply (cancel_mono (equivalenceEdgeInternalHom L.obj).ι).1
          dsimp only [homMap, invMap, toLeft]
          rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_snd_assoc]
          rw [SSet.Subcomplex.lift_ι _ hLeftRange, ← Category.assoc]
          erw [pullback.lift_snd]
          change sqRoof ≫ (leftRoofQCatIncl L W).hom ≫
            internalHomPrecomp pushoutCornerLeftInclusion.{u} L.obj = sqL
          rw [← Category.assoc]
          erw [SSet.Subcomplex.lift_ι]
          exact hsqCL }

lemma overSliceRightRoofEquivPullbackIso_hom_comp_eval1 (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    (overSliceRightRoofEquivPullbackIso L x).hom ≫
      pullback.snd (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj) ≫
      equivEdgeEval₁ L.obj =
    overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x := by
  dsimp only [overSliceRightRoofEquivPullbackIso, overSliceRightRoofLeftEval,
    leftRoofEvalLeft, equivEdgeEval₁]
  rw [← Category.assoc, pullback.lift_snd, ← Category.assoc, SSet.Subcomplex.lift_ι,
    Category.assoc, Category.assoc]

/-- **Unconditional `RightFibration` theorem for `overSliceRightRoofLeftEval`**:
for every quasicategory `L` and vertex `x : L.obj _⦋0⦌`, the left-endpoint evaluation
`overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x` is a `RightFibration`. -/
instance overSliceRightRoofLeftEval_rightFibration (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) :
    RightFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) := by
  have : SSet.Quasicategory L.obj := L.property
  have : RightFibration (edgeTargetFiberSource L.obj x) := edgeTargetFiberSource_rightFibration L.obj x
  have : RightFibration (pullback.snd (edgeTargetFiberSource L.obj x) (equivEdgeEval₀ L.obj)) :=
    rightFibration_pullback_snd _ _
  have : RightFibration (equivEdgeEval₁ L.obj) := inferInstance
  have : RightFibration ((overSliceRightRoofEquivPullbackIso L x).hom) :=
    rightFibration_of_isIso _
  rw [← overSliceRightRoofEquivPullbackIso_hom_comp_eval1 L x]
  exact rightFibration_comp _ _

/-- **Unconditional `RightFibration` theorem for the pulled-back roof projection**
`pullback.fst ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell x))`. -/
instance overSliceRightRoofPullback_rightFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    RightFibration (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
  ⟨rightFibrations.pullback_fst _ _ RightFibration.mem⟩

end EquivRoofLeftRightFibration

/-! ## Section 2: CoCartesian & Cartesian Lifts and Unconditional Fiber Retractions -/

section RoofCoCartesianAndCartesianLifts

/-- Every `1`-simplex in the total space of a `RightFibration` is `p`-Cartesian. -/
theorem RightFibration.allEdges_isCartesian
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] (u : E _⦋1⦌) :
    IsCartesianEdge p u := by
  intro n f g hcomm _
  have : HasLiftingProperty (SSet.horn (n + 2) (Fin.last (n + 2))).ι p :=
    RightFibration.hasLiftingProperty p (by simp [Fin.lt_def])
  have hsq : CommSq f (SSet.horn (n + 2) (Fin.last (n + 2))).ι p g := ⟨hcomm⟩
  exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩

/-- Every `1`-simplex in the total space of a `LeftFibration` is `p`-coCartesian. -/
theorem LeftFibration.allEdges_isCoCartesian
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (u : E _⦋1⦌) :
    IsCoCartesianEdge p u :=
  RightFibration.allEdges_isCartesian (SSet.opFunctor.map p) (SSet.opObjEquiv.symm u)

/-- Every `LeftFibration` has a `p`-coCartesian lift of any edge in the base starting
at `p(x)`. -/
theorem LeftFibration.exists_coCartesian_lift
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p]
    (x : E _⦋0⦌) (e : B _⦋1⦌) (hx : B.δ (1 : Fin 2) e = p.app (op ⦋0⦌) x) :
    ∃ u : E _⦋1⦌,
      E.δ (1 : Fin 2) u = x ∧ p.app (op ⦋1⦌) u = e ∧ IsCoCartesianEdge p u := by
  let eEdge : SSet.Edge (p.app (op ⦋0⦌) x) (B.δ (0 : Fin 2) e) :=
    { edge := e, src_eq := hx, tgt_eq := rfl }
  obtain ⟨u, huSrc, huMap⟩ := LeftFibration.exists_edge_lift_source p x eEdge
  exact ⟨u, huSrc, huMap, LeftFibration.allEdges_isCoCartesian p u⟩

/-- Every `RightFibration` has a `p`-Cartesian lift of any edge in the base ending
at `p(x)`. -/
theorem RightFibration.exists_cartesian_lift
    {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p]
    (x : E _⦋0⦌) (e : B _⦋1⦌) (hx : B.δ (0 : Fin 2) e = p.app (op ⦋0⦌) x) :
    ∃ u : E _⦋1⦌,
      E.δ (0 : Fin 2) u = x ∧ p.app (op ⦋1⦌) u = e ∧ IsCartesianEdge p u := by
  let eEdge : SSet.Edge (B.δ (1 : Fin 2) e) (p.app (op ⦋0⦌) x) :=
    { edge := e, src_eq := rfl, tgt_eq := hx }
  obtain ⟨u, huTgt, huMap⟩ := RightFibration.exists_edge_lift_target p x eEdge
  exact ⟨u, huTgt, huMap, RightFibration.allEdges_isCartesian p u⟩

/-- `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x` has coCartesian lifts
of every edge in `L`. -/
theorem underSliceLeftRoofRightEval_exists_coCartesian_lift
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌)
    (y : (underSliceLeftRoof L (equivEdgeMarking L.obj) x) _⦋0⦌)
    (e : L.obj _⦋1⦌)
    (hy : L.obj.δ (1 : Fin 2) e =
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x).app (op ⦋0⦌) y) :
    ∃ u : (underSliceLeftRoof L (equivEdgeMarking L.obj) x) _⦋1⦌,
      (underSliceLeftRoof L (equivEdgeMarking L.obj) x).δ (1 : Fin 2) u = y ∧
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x).app (op ⦋1⦌) u = e ∧
      IsCoCartesianEdge (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) u :=
  LeftFibration.exists_coCartesian_lift _ y e hy

/-- The pulled-back roof projection `pullback.fst ell.hom (underSliceLeftRoofRightEval ...)`
has coCartesian lifts of every edge in `A`. -/
theorem underSliceLeftRoofPullback_exists_coCartesian_lift
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (y : (pullback ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) _⦋0⦌)
    (e : A.obj _⦋1⦌)
    (hy : A.obj.δ (1 : Fin 2) e =
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).app
        (op ⦋0⦌) y) :
    ∃ u : (pullback ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) _⦋1⦌,
      (pullback ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).δ
        (1 : Fin 2) u = y ∧
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).app
        (op ⦋1⦌) u = e ∧
      IsCoCartesianEdge
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) u :=
  LeftFibration.exists_coCartesian_lift _ y e hy

/-- `overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x` has Cartesian lifts
of every edge in `L`. -/
theorem overSliceRightRoofLeftEval_exists_cartesian_lift
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌)
    (y : (overSliceRightRoof L (equivEdgeMarking L.obj) x) _⦋0⦌)
    (e : L.obj _⦋1⦌)
    (hy : L.obj.δ (0 : Fin 2) e =
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x).app (op ⦋0⦌) y) :
    ∃ u : (overSliceRightRoof L (equivEdgeMarking L.obj) x) _⦋1⦌,
      (overSliceRightRoof L (equivEdgeMarking L.obj) x).δ (0 : Fin 2) u = y ∧
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x).app (op ⦋1⦌) u = e ∧
      IsCartesianEdge (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) u :=
  RightFibration.exists_cartesian_lift _ y e hy

/-- The pulled-back roof projection `pullback.fst ell.hom (overSliceRightRoofLeftEval ...)`
has Cartesian lifts of every edge in `A`. -/
theorem overSliceRightRoofPullback_exists_cartesian_lift
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (y : (pullback ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) _⦋0⦌)
    (e : A.obj _⦋1⦌)
    (hy : A.obj.δ (0 : Fin 2) e =
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).app
        (op ⦋0⦌) y) :
    ∃ u : (pullback ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) _⦋1⦌,
      (pullback ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).δ
        (0 : Fin 2) u = y ∧
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))).app
        (op ⦋1⦌) u = e ∧
      IsCartesianEdge
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) u :=
  RightFibration.exists_cartesian_lift _ y e hy

/-- Unconditional target-fiber retraction for `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x`. -/
theorem underSliceLeftRoofRightEval_targetFiber_retraction
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) (e : L.obj _⦋1⦌) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e)
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) ⟶
      pullback (SSet.yonedaEquiv.symm (L.obj.δ (0 : Fin 2) e))
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x),
      targetFiberIncl (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) x) e ≫ r = 𝟙 _ :=
  leftFibration_targetFiber_retraction _ e

/-- Unconditional target-fiber retraction for `underSliceLeftRoofPullback`. -/
theorem underSliceLeftRoofPullback_targetFiber_retraction
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (e : A.obj _⦋1⦌) :
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e)) p₂,
      targetFiberIncl p₂ e ≫ r = 𝟙 _ :=
  leftFibration_targetFiber_retraction _ e

/-- Unconditional source-fiber retraction for `overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x`. -/
theorem overSliceRightRoofLeftEval_sourceFiber_retraction
    (L : SSet.QCat.{u}) (x : L.obj _⦋0⦌) (e : L.obj _⦋1⦌) :
    ∃ r : pullback (SSet.yonedaEquiv.symm e)
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) ⟶
      pullback (SSet.yonedaEquiv.symm (L.obj.δ (1 : Fin 2) e))
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x),
      sourceFiberIncl (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) x) e ≫ r = 𝟙 _ :=
  rightFibration_sourceFiber_retraction _ e

/-- Unconditional source-fiber retraction for `overSliceRightRoofPullback`. -/
theorem overSliceRightRoofPullback_sourceFiber_retraction
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (e : A.obj _⦋1⦌) :
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e)) p₂,
      sourceFiberIncl p₂ e ≫ r = 𝟙 _ :=
  rightFibration_sourceFiber_retraction _ e

end RoofCoCartesianAndCartesianLifts

/-! ## Section 3: Unconditional Discharge of `LeftFibration`/`RightFibration` & `hW` in Marked `hcart`/`hcoCart` -/

section MarkedRoofHCartCoCartDischarge

/-- Unconditional fiberwise `InvertsMarkedEdges` hypothesis `hW` for the `underSliceLeftRoof`
comparison map, combining `underSliceLeftRoofFiber_marking_eq_allEdges` and
`underSliceLeftRoofFiberMap_inverts_allEdges`. -/
theorem underSliceLeftRoofFiberMap_inverts_marked
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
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
          rw [hφ, pullback.condition])) := by
  rw [underSliceLeftRoofFiber_marking_eq_allEdges ell x b]
  exact LeftRoofFiberLocalization.underSliceLeftRoofFiberMap_inverts_allEdges ell x b

/-- Unconditional dual fiberwise `InvertsMarkedEdges` hypothesis `hW` for the `overSliceRightRoof`
comparison map, combining `overSliceRightRoofFiber_marking_eq_allEdges` and
`overSliceRightRoofFiberMap_inverts_allEdges`. -/
theorem overSliceRightRoofFiberMap_inverts_marked
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌) :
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
          rw [hφ, pullback.condition])) := by
  rw [overSliceRightRoofFiber_marking_eq_allEdges ell x b]
  exact LeftRoofFiberLocalization.overSliceRightRoofFiberMap_inverts_allEdges ell x b

/-- **Marked `hcart` assembly for `underSliceLeftRoofPullback` from right outer horn extensions
alone**: both `[LeftFibration]` and `hW` are discharged unconditionally. -/
theorem underSliceLeftRoofPullback_hcart_of_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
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
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩)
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
            (pullback.lift_fst _ _ _) Q.obj (underSliceLeftRoofFiberMap_inverts_marked ell x)).app
            (op ⦋1⦌) (pStarProdLiftOfRetraction _ Q.obj e y hy r)) →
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
          (pullback.lift_fst _ _ _) Q.obj (underSliceLeftRoofFiberMap_inverts_marked ell x)).app
          (op ⦋1⦌) u) :=
  underSliceLeftRoofPullback_hcart_of_leftFibration_and_rightHorn_ext ell x Q
    (underSliceLeftRoofFiberMap_inverts_marked ell x) e y hy hext₂ hext₁

/-- **Marked `hcoCart` assembly for `overSliceRightRoofPullback` from left outer horn extensions
alone**: both `[RightFibration]` and `hW` are discharged unconditionally. -/
theorem overSliceRightRoofPullback_hcoCart_of_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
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
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩)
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
            (pullback.lift_fst _ _ _) Q.obj (overSliceRightRoofFiberMap_inverts_marked ell x)).app
            (op ⦋1⦌) (pStarProdColiftOfRetraction _ Q.obj e y hy r)) →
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
          (pullback.lift_fst _ _ _) Q.obj (overSliceRightRoofFiberMap_inverts_marked ell x)).app
          (op ⦋1⦌) u) :=
  overSliceRightRoofPullback_hcoCart_of_rightFibration_and_leftHorn_ext ell x Q
    (overSliceRightRoofFiberMap_inverts_marked ell x) e y hy hext₂ hext₁

end MarkedRoofHCartCoCartDischarge

/-! ## Section 4: Pullback-Pasting Base-Transfer Reductions for `hext₂` -/

section BaseTransferOfRightAndLeftHornExtensions

/-- **Base-transfer reduction for `hext₂` on `underSliceLeftRoofPullback`**:
extending an adjoint right outer horn map over `g : Δ[n + 2] ⟶ A` along
`pullback.fst ell.hom (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell x))`
reduces directly to extending the pasted map over `g ≫ ell.hom : Δ[n + 2] ⟶ L` along
the unconditional `LeftFibration` `underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell x)`. -/
theorem underSliceLeftRoofPullback_hext2_of_base
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (Q : SSet.QCat.{u})
    {n : ℕ}
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
    (φ : pullback (SSet.horn (n + 2) (Fin.last (n + 2))).ι
        (pullback.fst g
          (pullback.fst ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))) ⟶
      Q.obj)
    (hbase : ∃ lBase : pullback (g ≫ ell.hom)
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι
        (pullback.fst (g ≫ ell.hom)
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ≫
        lBase =
        (LeftRoofFiberLocalization.pullbackHornPasteIso ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
          (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫ φ) :
    ∃ lHat : pullback g
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
      Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι
        (pullback.fst g
          (pullback.fst ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))) ≫
        lHat = φ :=
  LeftRoofFiberLocalization.exists_pullback_horn_extension_of_base ell.hom
    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    Q.obj (SSet.horn (n + 2) (Fin.last (n + 2))).ι g φ hbase

/-- **Dual base-transfer reduction for `hext₂` on `overSliceRightRoofPullback`**:
extending an adjoint left outer horn map over `g : Δ[n + 2] ⟶ A` along
`pullback.fst ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell x))`
reduces directly to extending the pasted map over `g ≫ ell.hom : Δ[n + 2] ⟶ L` along
the unconditional `RightFibration` `overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell x)`. -/
theorem overSliceRightRoofPullback_hext2_of_base
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) (Q : SSet.QCat.{u})
    {n : ℕ}
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
    (φ : pullback (SSet.horn (n + 2) (0 : Fin (n + 3))).ι
        (pullback.fst g
          (pullback.fst ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))) ⟶
      Q.obj)
    (hbase : ∃ lBase : pullback (g ≫ ell.hom)
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι
        (pullback.fst (g ≫ ell.hom)
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ≫
        lBase =
        (LeftRoofFiberLocalization.pullbackHornPasteIso ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
          (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫ φ) :
    ∃ lHat : pullback g
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
      Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι
        (pullback.fst g
          (pullback.fst ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))) ≫
        lHat = φ :=
  LeftRoofFiberLocalization.exists_pullback_horn_extension_of_base ell.hom
    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    Q.obj (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g φ hbase

end BaseTransferOfRightAndLeftHornExtensions

end LeanLCAExactChallenge.Infinity
