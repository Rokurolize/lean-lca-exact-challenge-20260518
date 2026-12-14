/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectBridgeRelaxed
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLeftRoof
import LeanLCAExactChallenge.Infinity.MetrizableDGIteratedVerticalHypotheses
import LeanLCAExactChallenge.Infinity.MetrizableDGFiberwiseHypotheses
import LeanLCAExactChallenge.Infinity.MetrizableDGFiberwiseClosure
import LeanLCAExactChallenge.Infinity.QCatCoCartesianFlatness
import LeanLCAExactChallenge.Infinity.QCatArrowHornExtensions
import LeanLCAExactChallenge.Infinity.QCatRoofCoCartesianLifts
import LeanLCAExactChallenge.Infinity.QCatRoofMarkedHornExtensions
import LeanLCAExactChallenge.Infinity.QCatRoofSourceMarkedHornExtensions
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofDescent
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofFiberEquiv

/-!
# Direct-DG Arrow Localization Closure & Minimal-Leaf Packaging

Assembles the complete end-to-end packaging theorem
`metrizableLCABoundedDerivedInfinityCategory_of_minimal_leaves` for
`MetrizableLCABoundedDerivedInfinityCategory`, wiring all unconditionally proved localization,
inner-fibration, `J`-repleteness, marked horn extension, and left-roof closures at both level 0
(`directDGCoherentNerveToLocalizedQCatMap`) and level 1 (`directDGArrowPostcomp`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

universe u

open CategoryTheory Opposite
open CategoryTheory.Limits
open SSet
open scoped Simplicial MonoidalCategory

namespace LeanLCAExactChallenge
namespace Infinity
namespace DirectArrowLocalizationClosure

open DirectBridgeRelaxed
open IteratedVerticalHypotheses
open FiberwiseHypotheses
open FiberwiseClosure
open ArrowHornExtensions
open RoofMarkedHornExtensions
open RoofSourceMarkedHornExtensions
open DirectRoofDescent
open DirectRoofFiberEquiv
open FiberwisePStarProd
open FiberwiseLocalizationTransfer
open VerticalFiberClosure
open UnderSliceLocalization
open UnderSliceLeftRoofFibration
open UnderSliceLeftRoofClosure
open FullSubcomplexLocalization
open LeftRoofRightPullbackEquiv
open MarkedCartesianLifts
open DirectStabilityBridge
open CornerFirstStageLocalization
open MetrizableBoundedComplexes

/-! ## Section 1: General Quasicategory Roof Closures (`hEssSurj` & `hOreLift`) -/

section GeneralRoofClosures

private lemma edgeIsEquivalence_of_edge_eq_dalc {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} {e₁ : SSet.Edge x₁ y₁} {e₂ : SSet.Edge x₂ y₂}
    (h₁ : EdgeIsEquivalence e₁) (h : e₁.edge = e₂.edge) :
    EdgeIsEquivalence e₂ := by
  have hx : x₁ = x₂ := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hy : y₁ = y₂ := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst hx; subst hy
  have he : e₁ = e₂ := SSet.Edge.ext h
  exact he ▸ h₁

private lemma edgeIsEquivalence_of_isIso_homotopyClass_dalc {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌} (e : SSet.Edge x y) (h : IsIso (edgeHomotopyClass e)) :
    EdgeIsEquivalence e := by
  exact h

private lemma isIso_homotopyClass_of_edgeIsEquivalence_dalc {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌} {e : SSet.Edge x y} (h : EdgeIsEquivalence e) :
    IsIso (edgeHomotopyClass e) := by
  exact h

private noncomputable def stdDelta0IsoUnit_dalc : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  Limits.IsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
    CartesianMonoidalCategory.isTerminalTensorUnit

private lemma mono_rightRoofQCatIncl_dalc (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) :
    Mono (rightRoofQCatIncl A W).hom := by
  have : ∀ U, Mono ((rightRoofQCatIncl A W).hom.app U) := fun U ↦
    (mono_iff_injective _).2 (fun _ _ hab ↦ Subtype.ext hab)
  exact NatTrans.mono_of_mono_app _

private lemma arrowVertexOfEdge_map_dalc {X Y : SSet.{u}} (f : X ⟶ Y) (e : X _⦋1⦌) :
    arrowVertexOfEdge (f.app (op ⦋1⦌) e) =
      ((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) (arrowVertexOfEdge e) := by
  apply (SSet.unitHomEquiv _).symm.injective
  apply MonoidalClosed.uncurry'_injective
  apply SSet.yonedaEquiv.injective
  have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y)).symm
      (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) (arrowVertexOfEdge e)) =
      (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X)).symm (arrowVertexOfEdge e) ≫
        (ihom (Δ[1] : SSet.{u})).map f := by
    ext Δ x
    exact (NatTrans.naturality_apply ((ihom (Δ[1] : SSet.{u})).map f)
      ((unop Δ).const ⦋0⦌ 0).op (arrowVertexOfEdge e)).symm
  have h3 : MonoidalClosed.uncurry'
      ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X)).symm (arrowVertexOfEdge e) ≫
        (ihom (Δ[1] : SSet.{u})).map f) =
      MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X)).symm (arrowVertexOfEdge e)) ≫ f := by
    simp [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_right, Category.assoc]
  rw [h2, h3]
  dsimp only [arrowVertexOfEdge]
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry',
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private lemma delta0_eq_unitHom_dalc :
    SSet.stdSimplex.δ (0 : Fin 2) =
      stdDelta0IsoUnit_dalc.{u}.hom ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private lemma uncurry_comp_pre_dalc {A B C Q : SSet.{u}}
    (m : C ⟶ (ihom B).obj Q) (f : A ⟶ B) :
    MonoidalClosed.uncurry (m ≫ (MonoidalClosed.pre f).app Q) =
      (f ▷ C) ≫ MonoidalClosed.uncurry m := by
  simp [MonoidalClosed.uncurry_eq, MonoidalClosed.pre, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc]

private lemma pre_delta0_eq_of_eval1_eq_dalc {X Q : SSet.{u}}
    {f g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q}
    (h : f ≫ internalHomEdgeEval₁ Q = g ≫ internalHomEdgeEval₁ Q) :
    f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q =
      g ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q := by
  apply MonoidalClosed.uncurry_injective
  have hunc : ∀ (k : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q),
      MonoidalClosed.uncurry (k ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q) =
        (stdDelta0IsoUnit_dalc.{u}.hom ▷ X) ≫ (λ_ X).hom ≫ (k ≫ internalHomEdgeEval₁ Q) := by
    intro k
    rw [uncurry_comp_pre_dalc, delta0_eq_unitHom_dalc, MonoidalClosed.uncurry_eq]
    dsimp only [internalHomEdgeEval₁, internalHomEvaluationAtVertex]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    congr 1
  rw [hunc f, hunc g, h]

private noncomputable def pullbackCornerMapOfArrows_dalc {X : SSet.{u}} (A : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (heq : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj) :
    X ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
  let hpb := ((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip
  hpb.lift sqL sqR (pre_delta0_eq_of_eval1_eq_dalc heq)

private lemma pullbackCornerMapOfArrows_dalc_left {X : SSet.{u}} (A : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (heq : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj) :
    pullbackCornerMapOfArrows_dalc A sqL sqR heq ≫
      internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj = sqL :=
  (((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip).lift_fst _ _ _

private lemma pullbackCornerMapOfArrows_dalc_right {X : SSet.{u}} (A : SSet.QCat.{u})
    (sqL sqR : X ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (heq : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj) :
    pullbackCornerMapOfArrows_dalc A sqL sqR heq ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj = sqR :=
  (((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip).lift_snd _ _ _

private lemma yonedaEquiv_endpointVertex_dalc {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv (endpointVertex Q x) = x := by
  change (SSet.const x).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x
  simp [SSet.const]

private lemma yonedaEquiv_delta_comp_dalc {X : SSet.{u}} (i : Fin 2) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) = X.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv (SSet.stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) =
      (Δ[1] : SSet.{u}).δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h]
  exact (NatTrans.naturality_apply f (SimplexCategory.δ i).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))

private lemma internalHomEdgeEval₀_arrowVertexOfEdge_dalc {Q : SSet.{u}} (e : Q _⦋1⦌) :
    (internalHomEdgeEval₀ Q).app (op ⦋0⦌) (arrowVertexOfEdge e) = Q.δ (1 : Fin 2) e := by
  rw [internalHomEdgeEval₀, internalHomEvaluationAtVertex_app_vertex]
  unfold internalHomVertexMap arrowVertexOfEdge
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  have h0 : stdSimplex1Vertex0 = (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h0]
  change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e) = _
  rw [yonedaEquiv_delta_comp_dalc (1 : Fin 2) (SSet.yonedaEquiv.symm e), Equiv.apply_symm_apply]

private lemma internalHomEdgeEval₁_arrowVertexOfEdge_dalc {Q : SSet.{u}} (e : Q _⦋1⦌) :
    (internalHomEdgeEval₁ Q).app (op ⦋0⦌) (arrowVertexOfEdge e) = Q.δ (0 : Fin 2) e := by
  rw [internalHomEdgeEval₁, internalHomEvaluationAtVertex_app_vertex]
  unfold internalHomVertexMap arrowVertexOfEdge
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  have h1 : stdSimplex1Vertex1 = (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h1]
  change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e) = _
  rw [yonedaEquiv_delta_comp_dalc (0 : Fin 2) (SSet.yonedaEquiv.symm e), Equiv.apply_symm_apply]

private lemma isRightRoofVertex_of_right_edge_dalc (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (v : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋0⦌) (w : A.obj _⦋1⦌)
    (hw : (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) v =
      arrowVertexOfEdge w)
    (hW : W.marked w) :
    isRightRoofVertex A W v := by
  unfold isRightRoofVertex
  have h1 : pullbackCornerRightInclusion.{u} ≫
      internalHomVertexMap PullbackCornerShape.{u} A.obj v =
      internalHomVertexMap (Δ[1] : SSet.{u}) A.obj (arrowVertexOfEdge w) := by
    rw [← hw]; apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  change (pullbackCornerRightInclusion.{u} ≫
    internalHomVertexMap PullbackCornerShape.{u} A.obj v).app (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = _ at h2
  have h3 : (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj (arrowVertexOfEdge w)).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w := by
    unfold internalHomVertexMap arrowVertexOfEdge
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
    exact Equiv.apply_symm_apply SSet.yonedaEquiv w
  rw [show (internalHomVertexMap PullbackCornerShape.{u} A.obj v).app (op ⦋1⦌)
      (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = w
      from h2.trans h3]
  exact hW

private lemma edge_id_yonedaEquiv_dalc {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex Q x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change Q.map (SimplexCategory.σ (0 : Fin 1)).op x =
    (endpointVertex Q x).app (op ⦋1⦌)
      ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  have hnat := ConcreteCategory.congr_hom
    ((endpointVertex Q x).naturality (SimplexCategory.σ (0 : Fin 1)).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have hσ : (Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    apply SSet.stdSimplex.ext; intro j; exact Fin.eq_zero _
  rw [← hσ]
  change Q.map (SimplexCategory.σ (0 : Fin 1)).op x =
    ((Δ[0] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op ≫ (endpointVertex Q x).app (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  erw [hnat]
  exact congrArg (Q.map (SimplexCategory.σ (0 : Fin 1)).op) (yonedaEquiv_endpointVertex_dalc x).symm

private noncomputable def underSliceLeftRoofEdgeOfArrows_dalc
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (heq : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj)
    (hL0 : sqL ≫ internalHomEdgeEval₀ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex A.obj x)
    (hw0 : isRightRoofVertex A W
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR heq).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))
    (hw1 : isRightRoofVertex A W
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR heq).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) :
    (Δ[1] : SSet.{u}) ⟶ underSliceLeftRoof A W x := by
  let cMap := pullbackCornerMapOfArrows_dalc A sqL sqR heq
  have hcRange : SSet.Subcomplex.range cMap ≤
      fullSubcomplexOnVertices
        (functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj
        (isRightRoofVertex A W) := by
    rintro U _ ⟨σ₀, rfl⟩ i
    change isRightRoofVertex A W
      (((ihom PullbackCornerShape.{u}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (cMap.app U σ₀))
    rw [← NatTrans.naturality_apply cMap (SimplexCategory.const ⦋0⦌ U.unop i).op σ₀]
    let v : (Δ[1] : SSet.{u}) _⦋0⦌ :=
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ₀
    have hv : v = stdSimplex1Vertex0 ∨ v = stdSimplex1Vertex1 := by
      generalize hfin : (SSet.stdSimplex.objEquiv v).toOrderHom (0 : Fin 1) = k
      fin_cases k
      · left; apply SSet.stdSimplex.ext; intro j; fin_cases j; exact hfin
      · right; apply SSet.stdSimplex.ext; intro j; fin_cases j; exact hfin
    rcases hv with h0 | h1
    · change isRightRoofVertex A W (cMap.app (op ⦋0⦌) v)
      rw [h0]
      have hst : stdSimplex1Vertex0 =
          (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hst]; exact hw0
    · change isRightRoofVertex A W (cMap.app (op ⦋0⦌) v)
      rw [h1]
      have hst : stdSimplex1Vertex1 =
          (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hst]; exact hw1
  let rrMap : (Δ[1] : SSet.{u}) ⟶ (rightRoofQCat A W).obj := SSet.Subcomplex.lift cMap hcRange
  exact pullback.lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) rrMap (by
    change SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex A.obj x =
      (rrMap ≫ (rightRoofQCatIncl A W).hom ≫
        internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj) ≫ internalHomEdgeEval₀ A.obj
    have hrr : rrMap ≫ (rightRoofQCatIncl A W).hom = cMap := SSet.Subcomplex.lift_ι cMap hcRange
    erw [← Category.assoc rrMap, hrr, pullbackCornerMapOfArrows_dalc_left]
    exact hL0.symm)

private lemma underSliceLeftRoofEdgeOfArrows_dalc_rightEval
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌)
    (sqL sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj)
    (heq : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj)
    (hL0 : sqL ≫ internalHomEdgeEval₀ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex A.obj x)
    (hw0 : isRightRoofVertex A W
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR heq).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))
    (hw1 : isRightRoofVertex A W
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR heq).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))) :
    underSliceLeftRoofEdgeOfArrows_dalc A W x sqL sqR heq hL0 hw0 hw1 ≫
      underSliceLeftRoofRightEval A W x = sqR ≫ internalHomEdgeEval₀ A.obj := by
  unfold underSliceLeftRoofEdgeOfArrows_dalc underSliceLeftRoofRightEval
  dsimp only; erw [← Category.assoc, pullback.lift_snd]
  change (SSet.Subcomplex.lift _ _ ≫ (rightRoofQCatIncl A W).hom ≫
    internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj) ≫ internalHomEdgeEval₀ A.obj = _
  erw [← Category.assoc (SSet.Subcomplex.lift _ _), SSet.Subcomplex.lift_ι, pullbackCornerMapOfArrows_dalc_right]

/-- **General `hEssSurj` for `underSliceLeftRoofToRightPullback`** from
`MappingQuasicategoryLocalizationProperty` and the saturated left Ore condition in `ho(A)`. -/
theorem underSliceLeftRoof_hEssSurj_of_saturatedLeftOre
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} (ell : A ⟶ L)
    (hLoc : MappingQuasicategoryLocalizationProperty W ell)
    (hOre : ∀ {X Y Z : SSet.hoFunctor.obj A.obj} (f : X ⟶ Y) (w : X ⟶ Z),
      IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w) →
        ∃ (P : SSet.hoFunctor.obj A.obj) (w' : Y ⟶ P) (f' : Z ⟶ P),
          IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w') ∧
          f ≫ w' = w ≫ f')
    (x : A.obj _⦋0⦌)
    (z : (underSliceLeftRoofPullback ell x) _⦋0⦌) :
    ∃ u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌,
      Nonempty ((SSet.hoFunctor.map
        (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x)).toFunctor.obj
        (SSet.Truncated.HomotopyCategory.mk u) ≅
        SSet.Truncated.HomotopyCategory.mk z) := by
  let W_sat := saturatedEdgeMarking ell
  let xL : L.obj _⦋0⦌ := ell.hom.app (op ⦋0⦌) x
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory (edgeSourceFiber L.obj xL) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj xL)
  have : SSet.InnerFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL) :=
    (underSliceLeftRoofRightEval_qcatIsofibration L xL).innerFibration
  have : SSet.Quasicategory (underSliceLeftRoof L (equivEdgeMarking L.obj) xL) :=
    SSet.quasicategory_of_innerFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)
  have : SSet.InnerFibration (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)) :=
    (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_of_leftFibration _)).innerFibration
  have : SSet.Quasicategory (pullback ell.hom (edgeSourceFiberTarget L.obj xL)) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL))
  have : SSet.InnerFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)) :=
    (qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration L xL)).innerFibration
  have : SSet.Quasicategory (underSliceLeftRoofPullback ell x) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL))
  let f := underSliceTargetPullbackToLeftRoofPullback ell x
  have hfEq := underSliceTargetPullbackToLeftRoofPullback_isBicategoricalEquivalence ell x
  have : (SSet.hoFunctor.map f).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence hfEq
  let zObj : SSet.hoFunctor.obj (underSliceLeftRoofPullback ell x) :=
    SSet.Truncated.HomotopyCategory.mk z
  let z₀Obj := (SSet.hoFunctor.map f).toFunctor.objPreimage zObj
  let z₀ : (pullback ell.hom (edgeSourceFiberTarget L.obj xL)) _⦋0⦌ := z₀Obj.as.as
  have hIsoZ : SSet.Truncated.HomotopyCategory.mk (f.app (op ⦋0⦌) z₀) ≅ zObj :=
    (SSet.hoFunctor.map f).toFunctor.objObjPreimageIso zObj
  let yA : A.obj _⦋0⦌ := (pullback.fst ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀
  let z₀Snd : (edgeSourceFiber L.obj xL) _⦋0⦌ :=
    (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀
  let gLVert : ((ihom (Δ[1] : SSet.{u})).obj L.obj) _⦋0⦌ :=
    (edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌) z₀Snd
  let g_L : L.obj _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm gLVert))
  have hgLVert : arrowVertexOfEdge g_L = gLVert := by simp [arrowVertexOfEdge, g_L]
  have hgL_src : L.obj.δ (1 : Fin 2) g_L = xL := by
    rw [← internalHomEdgeEval₀_arrowVertexOfEdge_dalc, hgLVert]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := endpointVertex L.obj xL)
        (g := internalHomEdgeEval₀ L.obj)) (op ⦋0⦌)) z₀Snd
    change (pullback.snd _ _ ≫ internalHomEdgeEval₀ L.obj).app (op ⦋0⦌) z₀Snd = xL
    rw [← hcond]; exact yonedaEquiv_endpointVertex_dalc xL
  have hgL_tgt : L.obj.δ (0 : Fin 2) g_L = ell.hom.app (op ⦋0⦌) yA := by
    rw [← internalHomEdgeEval₁_arrowVertexOfEdge_dalc, hgLVert]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := ell.hom)
        (g := edgeSourceFiberTarget L.obj xL)) (op ⦋0⦌)) z₀
    exact hcond.symm
  let eg_L : SSet.Edge xL (ell.hom.app (op ⦋0⦌) yA) := SSet.Edge.mk g_L hgL_src hgL_tgt
  let hα : (SSet.hoFunctor.map ell.hom).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk x) ⟶
      (SSet.hoFunctor.map ell.hom).toFunctor.obj (SSet.Truncated.HomotopyCategory.mk yA) :=
    edgeHomotopyClass eg_L
  obtain ⟨Q_ho, f_ho, w_ho, hw_iso, hroof_ho⟩ :=
    ho_leftRoof_of_saturatedLeftOre ell hLoc hOre hα
  let qA : A.obj _⦋0⦌ := Q_ho.as.as
  obtain ⟨f_trunc, hf_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory f_ho
  obtain ⟨w_trunc, hw_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory w_ho
  let ef_A : SSet.Edge x qA := SSet.Edge.ofTruncated f_trunc
  let ew_A : SSet.Edge yA qA := SSet.Edge.ofTruncated w_trunc
  have hwA_sat : W_sat.marked ew_A.edge := by
    have hIsoW : IsIso (edgeHomotopyClass (ew_A.map ell.hom)) := by
      change IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map
        (SSet.Truncated.HomotopyCategory.homMk w_trunc))
      rw [hw_trunc]; exact hw_iso
    exact edgeIsEquivalence_of_edge_eq_dalc
      (edgeIsEquivalence_of_isIso_homotopyClass_dalc (ew_A.map ell.hom) hIsoW) rfl
  let fVert : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ := arrowVertexOfEdge ef_A.edge
  let wVert : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ := arrowVertexOfEdge ew_A.edge
  have hfw_ev1 : SSet.yonedaEquiv.symm fVert ≫ internalHomEdgeEval₁ A.obj =
      SSet.yonedaEquiv.symm wVert ≫ internalHomEdgeEval₁ A.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, internalHomEdgeEval₁_arrowVertexOfEdge_dalc,
      internalHomEdgeEval₁_arrowVertexOfEdge_dalc, ef_A.tgt_eq, ew_A.tgt_eq]
  let uC_map : (Δ[0] : SSet.{u}) ⟶ (ihom PullbackCornerShape.{u}).obj A.obj :=
    pullbackCornerMapOfArrows_dalc A (SSet.yonedaEquiv.symm fVert)
      (SSet.yonedaEquiv.symm wVert) hfw_ev1
  have huC_range : SSet.Subcomplex.range uC_map ≤
      fullSubcomplexOnVertices
        (functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj
        (isRightRoofVertex A W_sat) := by
    rintro U _ ⟨σ₀, rfl⟩ i
    change isRightRoofVertex A W_sat
      (((ihom PullbackCornerShape.{u}).obj A.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        (uC_map.app U σ₀))
    rw [← NatTrans.naturality_apply uC_map (SimplexCategory.const ⦋0⦌ U.unop i).op σ₀]
    have h0 : (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op σ₀ =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply SSet.stdSimplex.ext; intro k
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [h0]
    refine isRightRoofVertex_of_right_edge_dalc A W_sat _ ew_A.edge ?_ hwA_sat
    change (uC_map ≫ internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = wVert
    rw [pullbackCornerMapOfArrows_dalc_right]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv wVert
  let uRR_map : (Δ[0] : SSet.{u}) ⟶ (rightRoofQCat A W_sat).obj :=
    SSet.Subcomplex.lift uC_map huC_range
  have huRR_ev0 : endpointVertex A.obj x =
      uRR_map ≫ (rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj := by
    change endpointVertex A.obj x =
      (uRR_map ≫ (rightRoofQCatIncl A W_sat).hom ≫
        internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj) ≫ internalHomEdgeEval₀ A.obj
    have huRR_incl : uRR_map ≫ (rightRoofQCatIncl A W_sat).hom = uC_map :=
      SSet.Subcomplex.lift_ι uC_map huC_range
    erw [← Category.assoc uRR_map, huRR_incl, pullbackCornerMapOfArrows_dalc_left]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_endpointVertex_dalc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      internalHomEdgeEval₀_arrowVertexOfEdge_dalc, ef_A.src_eq]
  let u_map : (Δ[0] : SSet.{u}) ⟶ underSliceLeftRoof A W_sat x :=
    pullback.lift (𝟙 (Δ[0] : SSet.{u})) uRR_map (by rw [Category.id_comp]; exact huRR_ev0)
  let u : (underSliceLeftRoof A W_sat x) _⦋0⦌ := SSet.yonedaEquiv u_map
  have hcomp_L : edgeHomotopyClass eg_L ≫ edgeHomotopyClass (ew_A.map ell.hom) =
      edgeHomotopyClass (ef_A.map ell.hom) := by
    change hα ≫ (SSet.hoFunctor.map ell.hom).toFunctor.map
        (SSet.Truncated.HomotopyCategory.homMk w_trunc) =
      (SSet.hoFunctor.map ell.hom).toFunctor.map
        (SSet.Truncated.HomotopyCategory.homMk f_trunc)
    rw [hw_trunc, hf_trunc]; exact hroof_ho
  let csL_top := compStructOfHomotopyCompEq eg_L (ew_A.map ell.hom) (ef_A.map ell.hom) hcomp_L
  let csL_bot := SSet.Edge.CompStruct.idComp (ef_A.map ell.hom)
  let sqL : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    arrowSquareMap csL_top.simplex csL_bot.simplex (csL_top.d₁.trans csL_bot.d₁.symm)
  let csIdW := SSet.Edge.CompStruct.idComp (ew_A.map ell.hom)
  let sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    arrowSquareMap csIdW.simplex csIdW.simplex rfl
  have hsq_ev1 : sqL ≫ internalHomEdgeEval₁ L.obj = sqR ≫ internalHomEdgeEval₁ L.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₁ L.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = (ew_A.map ell.hom).edge from
        (arrowSquareMap_eval1 _ _ _).trans csL_top.d₀,
      show (internalHomEdgeEval₁ L.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqR) = (ew_A.map ell.hom).edge from
        (arrowSquareMap_eval1 _ _ _).trans csIdW.d₀]
  have hsqL_ev0 : sqL ≫ internalHomEdgeEval₀ L.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex L.obj xL := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₀ L.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = (SSet.Edge.id xL).edge from
        (arrowSquareMap_eval0 _ _ _).trans csL_bot.d₂,
      ← edge_id_yonedaEquiv_dalc, Equiv.apply_symm_apply]
  have hw0 : isRightRoofVertex L (equivEdgeMarking L.obj)
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc L sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_dalc L (equivEdgeMarking L.obj) _
      (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge ?_
      ((equivEdgeMarking L.obj).id_marked (ell.hom.app (op ⦋0⦌) yA))
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc L sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_dalc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_src, csIdW.d₂]
  have hw1 : isRightRoofVertex L (equivEdgeMarking L.obj)
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc L sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_dalc L (equivEdgeMarking L.obj) _
      (ew_A.map ell.hom).edge ?_ (edgeIsEquivalence_of_edge_eq_dalc hwA_sat rfl)
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc L sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_dalc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_tgt, csIdW.d₀]
  let η_roof : (Δ[1] : SSet.{u}) ⟶ underSliceLeftRoof L (equivEdgeMarking L.obj) xL :=
    underSliceLeftRoofEdgeOfArrows_dalc L (equivEdgeMarking L.obj) xL sqL sqR hsq_ev1 hsqL_ev0 hw0 hw1
  have hη_cond : SSet.yonedaEquiv.symm (SSet.Edge.id yA).edge ≫ ell.hom =
      η_roof ≫ underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL := by
    rw [underSliceLeftRoofEdgeOfArrows_dalc_rightEval]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hR0 : (internalHomEdgeEval₀ L.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqR) =
        (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge :=
      (arrowSquareMap_eval0 _ _ _).trans csIdW.d₂
    rw [hR0]
    exact NatTrans.naturality_apply ell.hom (SimplexCategory.σ (0 : Fin 1)).op yA
  let η_pb_map : (Δ[1] : SSet.{u}) ⟶ underSliceLeftRoofPullback ell x :=
    pullback.lift (SSet.yonedaEquiv.symm (SSet.Edge.id yA).edge) η_roof hη_cond
  let η_pb : (underSliceLeftRoofPullback ell x) _⦋1⦌ := SSet.yonedaEquiv η_pb_map
  have hη_src : (underSliceLeftRoofPullback ell x).δ (1 : Fin 2) η_pb = f.app (op ⦋0⦌) z₀ := by
    rw [← yonedaEquiv_delta_comp_dalc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_dalc, Equiv.apply_symm_apply]
      change A.obj.δ (1 : Fin 2) (SSet.Edge.id yA).edge = _
      rw [(SSet.Edge.id yA).src_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change yA = (f ≫ pullback.fst ell.hom _).app (op ⦋0⦌) z₀
      unfold f underSliceTargetPullbackToLeftRoofPullback; rw [pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · have hMono : Mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom :=
          mono_rightRoofQCatIncl_dalc L (equivEdgeMarking L.obj)
        apply hMono.right_cancellation
        apply (((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
          pullbackCornerShape_isPushout.{u}.op).flip).hom_ext
        · have hL : η_roof ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = sqL := by
            unfold η_roof underSliceLeftRoofEdgeOfArrows_dalc
            dsimp only; erw [← Category.assoc, pullback.lift_snd]
            erw [← Category.assoc, SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_dalc_left L sqL sqR hsq_ev1
          change SSet.stdSimplex.δ (1 : Fin 2) ≫ η_roof ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = _
          rw [hL]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_src, csL_top.d₂]
          change arrowVertexOfEdge g_L = _
          rw [hgLVert]
          erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change gLVert = (f ≫ pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) z₀
          unfold f underSliceTargetPullbackToLeftRoofPullback
          rw [← Category.assoc, pullback.lift_snd]
          change gLVert = (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL) ≫
            edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL ≫
            pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌) z₀
          have hL_comp : edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL ≫
              pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj =
              edgeSourceFiberToHom L.obj xL := by
            have hStep : (arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = 𝟙 _ := by
              have h1 : ((arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                  (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom) ≫
                  internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj =
                  internalHomPrecomp pullbackCornerLeftRetract.{u} L.obj ≫
                    internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj :=
                congrArg (· ≫ _) (congrArg (·.hom) (arrowToRightRoof_comp_incl L _))
              have h2 : internalHomPrecomp pullbackCornerLeftRetract.{u} L.obj ≫
                  internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = 𝟙 _ := by
                rw [internalHomPrecomp_comp, pullbackCornerLeftInclusion_comp_retract]
                unfold internalHomPrecomp
                simp
              exact (Category.assoc _ _ _).symm.trans (h1.trans h2)
            dsimp only [edgeSourceFiberToUnderSliceLeftRoof]
            rw [pullback.lift_snd_assoc]
            calc (edgeSourceFiberToHom L.obj xL ≫ (arrowToRightRoof L (equivEdgeMarking L.obj)).hom) ≫
                  (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                  internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj
                = edgeSourceFiberToHom L.obj xL ≫
                  ((arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                    (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                    internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj) := Category.assoc _ _ _
              _ = edgeSourceFiberToHom L.obj xL ≫ 𝟙 _ := congrArg (edgeSourceFiberToHom L.obj xL ≫ ·) hStep
              _ = edgeSourceFiberToHom L.obj xL := Category.comp_id _
          rw [hL_comp]; rfl
        · have hR : η_roof ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj = sqR := by
            unfold η_roof underSliceLeftRoofEdgeOfArrows_dalc
            dsimp only; erw [← Category.assoc, pullback.lift_snd]
            erw [← Category.assoc, SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_dalc_right L sqL sqR hsq_ev1
          change SSet.stdSimplex.δ (1 : Fin 2) ≫ η_roof ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj = _
          rw [hR]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_src, csIdW.d₂]
          erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change arrowVertexOfEdge (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (f ≫ pullback.snd ell.hom _ ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) z₀
          unfold f underSliceTargetPullbackToLeftRoofPullback
          rw [← Category.assoc, pullback.lift_snd]
          change arrowVertexOfEdge (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL) ≫
            edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL ≫
            pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌) z₀
          have hR_comp : edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL ≫
              pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj =
              edgeSourceFiberToHom L.obj xL ≫
              internalHomPrecomp (pullbackCornerRightInclusion.{u} ≫
                pullbackCornerLeftRetract.{u}) L.obj := by
            have hStep : (arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj =
                internalHomPrecomp (pullbackCornerRightInclusion.{u} ≫
                  pullbackCornerLeftRetract.{u}) L.obj := by
              have h1 : ((arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                  (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom) ≫
                  internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj =
                  internalHomPrecomp pullbackCornerLeftRetract.{u} L.obj ≫
                    internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj :=
                congrArg (· ≫ _) (congrArg (·.hom) (arrowToRightRoof_comp_incl L _))
              have h2 : internalHomPrecomp pullbackCornerLeftRetract.{u} L.obj ≫
                  internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj =
                  internalHomPrecomp (pullbackCornerRightInclusion.{u} ≫
                    pullbackCornerLeftRetract.{u}) L.obj :=
                internalHomPrecomp_comp _ _ _
              exact (Category.assoc _ _ _).symm.trans (h1.trans h2)
            dsimp only [edgeSourceFiberToUnderSliceLeftRoof]
            rw [pullback.lift_snd_assoc]
            calc (edgeSourceFiberToHom L.obj xL ≫ (arrowToRightRoof L (equivEdgeMarking L.obj)).hom) ≫
                  (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                  internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj
                = edgeSourceFiberToHom L.obj xL ≫
                  ((arrowToRightRoof L (equivEdgeMarking L.obj)).hom ≫
                    (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                    internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj) := Category.assoc _ _ _
              _ = edgeSourceFiberToHom L.obj xL ≫
                  internalHomPrecomp (pullbackCornerRightInclusion.{u} ≫
                    pullbackCornerLeftRetract.{u}) L.obj :=
                  congrArg (edgeSourceFiberToHom L.obj xL ≫ ·) hStep
          rw [hR_comp]
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
          apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj L.obj)).symm.injective
          apply MonoidalClosed.uncurry'_injective
          apply SSet.yonedaEquiv.injective
          dsimp only [arrowVertexOfEdge]
          rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]
          have hR_eq : pullbackCornerRightInclusion.{u} ≫ pullbackCornerLeftRetract.{u} =
              SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
                SSet.stdSimplex.δ (0 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
          rw [hR_eq]
          change (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
              ((edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌)
                ((pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀))).app (op ⦋1⦌)
              ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
                SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
          have hconst : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
              SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
              (SSet.Edge.id stdSimplex1Vertex1).edge := by
            apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl
          rw [hconst]
          change (SSet.Edge.id (ell.hom.app (op ⦋0⦌) yA)).edge =
            (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj _).app (op ⦋1⦌)
              ((Δ[1] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op stdSimplex1Vertex1)
          rw [NatTrans.naturality_apply]
          have htgt : (internalHomVertexMap (Δ[1] : SSet.{u}) L.obj
              ((edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌)
                ((pullback.snd ell.hom (edgeSourceFiberTarget L.obj xL)).app (op ⦋0⦌) z₀))).app (op ⦋0⦌)
              stdSimplex1Vertex1 = ell.hom.app (op ⦋0⦌) yA := by
            rw [← internalHomEvaluationAtVertex_app_vertex]
            have hc := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.condition (f := ell.hom)
                (g := edgeSourceFiberTarget L.obj xL)) (op ⦋0⦌)) z₀
            exact hc.symm
          rw [htgt]; rfl
  have hη_tgt : (underSliceLeftRoofPullback ell x).δ (0 : Fin 2) η_pb =
      (underSliceLeftRoofToRightPullback ell W_sat (saturatedEdgeMarking_inverts ell) x).app
        (op ⦋0⦌) u := by
    rw [← yonedaEquiv_delta_comp_dalc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_dalc, Equiv.apply_symm_apply]
      change A.obj.δ (0 : Fin 2) (SSet.Edge.id yA).edge = _
      rw [(SSet.Edge.id yA).tgt_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change yA = (underSliceLeftRoofToRightPullback ell W_sat (saturatedEdgeMarking_inverts ell) x ≫
        pullback.fst ell.hom _).app (op ⦋0⦌) u
      unfold underSliceLeftRoofToRightPullback; rw [pullback.lift_fst]
      change yA = (u_map ≫ underSliceLeftRoofRightEval A W_sat x).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      unfold u_map underSliceLeftRoofRightEval
      erw [← Category.assoc, pullback.lift_snd]
      change yA = ((uRR_map ≫ (rightRoofQCatIncl A W_sat).hom ≫
        internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj) ≫
        internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      have huRR_incl : uRR_map ≫ (rightRoofQCatIncl A W_sat).hom = uC_map :=
        SSet.Subcomplex.lift_ι uC_map huC_range
      erw [← Category.assoc uRR_map, huRR_incl, pullbackCornerMapOfArrows_dalc_right]
      change yA = (internalHomEdgeEval₀ A.obj).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm wVert))
      rw [Equiv.apply_symm_apply, internalHomEdgeEval₀_arrowVertexOfEdge_dalc, ew_A.src_eq]
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
      · have hMono : Mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom :=
          mono_rightRoofQCatIncl_dalc L (equivEdgeMarking L.obj)
        apply hMono.right_cancellation
        apply (((MonoidalClosed.internalHom.flip.obj L.obj).map_isPullback
          pullbackCornerShape_isPushout.{u}.op).flip).hom_ext
        · have hL : η_roof ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = sqL := by
            unfold η_roof underSliceLeftRoofEdgeOfArrows_dalc
            dsimp only; erw [← Category.assoc, pullback.lift_snd]
            erw [← Category.assoc, SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_dalc_left L sqL sqR hsq_ev1
          change SSet.stdSimplex.δ (0 : Fin 2) ≫ η_roof ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj = _
          rw [hL]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_tgt, csL_bot.d₀]
          erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change arrowVertexOfEdge (ef_A.map ell.hom).edge =
            (u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
            pullback.snd _ _ ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
          have hMapL : u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.snd _ _ ≫ pullback.snd _ _ ≫
              (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj =
              SSet.yonedaEquiv.symm fVert ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom := by
            dsimp only [underSliceLeftRoofToRightPullback]
            rw [pullback.lift_snd_assoc]
            have hStep : u_map ≫ underSliceLeftRoofMap ell W_sat
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.snd _ _ =
                uRR_map ≫ rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) := by
              dsimp only [u_map, underSliceLeftRoofMap, rightRoofEvalLeft]
              erw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
            rw [← Category.assoc (underSliceLeftRoofMap _ _ _ _),
              ← Category.assoc u_map, hStep, Category.assoc]
            have h1 : rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                (rightRoofQCatIncl A W_sat).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom := by
              unfold rightRoofMapOfInverts rightRoofQCatIncl fullSubQCatIncl
              exact SSet.Subcomplex.lift_ι _ _
            have hnat : (ihom PullbackCornerShape.{u}).map ell.hom ≫
                internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj =
                internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫
                (ihom (Δ[1] : SSet.{u})).map ell.hom := by
              unfold internalHomPrecomp
              exact ((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).naturality ell.hom).symm
            have huRR_incl : uRR_map ≫ (rightRoofQCatIncl A W_sat).hom = uC_map :=
              SSet.Subcomplex.lift_ι uC_map huC_range
            have hL1 : rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj =
                (rightRoofQCatIncl A W_sat).hom ≫
                internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj ≫
                (ihom (Δ[1] : SSet.{u})).map ell.hom :=
              (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ internalHomPrecomp pullbackCornerLeftInclusion.{u} L.obj) h1).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg ((rightRoofQCatIncl A W_sat).hom ≫ ·) hnat)))
            exact (congrArg (uRR_map ≫ ·) hL1).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) huRR_incl).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom)
                      (pullbackCornerMapOfArrows_dalc_left A _ _ hfw_ev1)))))
          rw [hMapL]
          exact arrowVertexOfEdge_map_dalc ell.hom ef_A.edge
        · have hR : η_roof ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj = sqR := by
            unfold η_roof underSliceLeftRoofEdgeOfArrows_dalc
            dsimp only; erw [← Category.assoc, pullback.lift_snd]
            erw [← Category.assoc, SSet.Subcomplex.lift_ι]
            exact pullbackCornerMapOfArrows_dalc_right L sqL sqR hsq_ev1
          change SSet.stdSimplex.δ (0 : Fin 2) ≫ η_roof ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj = _
          rw [hR]
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_tgt, csIdW.d₀]
          erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change arrowVertexOfEdge (ew_A.map ell.hom).edge =
            (u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
            pullback.snd _ _ ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
          have hMapR : u_map ≫ underSliceLeftRoofToRightPullback ell W_sat
              (saturatedEdgeMarking_inverts ell) x ≫
              pullback.snd _ _ ≫ pullback.snd _ _ ≫
              (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
              internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj =
              SSet.yonedaEquiv.symm wVert ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom := by
            dsimp only [underSliceLeftRoofToRightPullback]
            rw [pullback.lift_snd_assoc]
            have hStep : u_map ≫ underSliceLeftRoofMap ell W_sat
                (saturatedEdgeMarking_inverts ell) x ≫
                pullback.snd _ _ =
                uRR_map ≫ rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) := by
              dsimp only [u_map, underSliceLeftRoofMap, rightRoofEvalLeft]
              erw [pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
            rw [← Category.assoc (underSliceLeftRoofMap _ _ _ _),
              ← Category.assoc u_map, hStep, Category.assoc]
            have h1 : rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
                (rightRoofQCatIncl A W_sat).hom ≫ (ihom PullbackCornerShape.{u}).map ell.hom := by
              unfold rightRoofMapOfInverts rightRoofQCatIncl fullSubQCatIncl
              exact SSet.Subcomplex.lift_ι _ _
            have hnat : (ihom PullbackCornerShape.{u}).map ell.hom ≫
                internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj =
                internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
                (ihom (Δ[1] : SSet.{u})).map ell.hom := by
              unfold internalHomPrecomp
              exact ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).naturality ell.hom).symm
            have huRR_incl : uRR_map ≫ (rightRoofQCatIncl A W_sat).hom = uC_map :=
              SSet.Subcomplex.lift_ι uC_map huC_range
            have hR1 : rightRoofMapOfInverts ell W_sat (saturatedEdgeMarking_inverts ell) ≫
                (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom ≫
                internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj =
                (rightRoofQCatIncl A W_sat).hom ≫
                internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj ≫
                (ihom (Δ[1] : SSet.{u})).map ell.hom :=
              (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ internalHomPrecomp pullbackCornerRightInclusion.{u} L.obj) h1).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg ((rightRoofQCatIncl A W_sat).hom ≫ ·) hnat)))
            exact (congrArg (uRR_map ≫ ·) hR1).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) huRR_incl).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom)
                      (pullbackCornerMapOfArrows_dalc_right A _ _ hfw_ev1)))))
          rw [hMapR]
          exact arrowVertexOfEdge_map_dalc ell.hom ew_A.edge
  have hη_eq : EdgeIsEquivalence (SSet.Edge.mk η_pb hη_src hη_tgt) := by
    have hProj : ((SSet.Edge.mk η_pb hη_src hη_tgt).map
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL))).edge =
        (SSet.Edge.id yA).edge := by
      change (pullback.fst ell.hom _).app (op ⦋1⦌) (SSet.yonedaEquiv η_pb_map) = _
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have : LeftFibration (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)) :=
      ⟨leftFibrations.pullback_fst _ _ LeftFibration.mem⟩
    exact LeftFibration.edgeIsEquivalence_of_map
      (pullback.fst ell.hom (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL))
      (SSet.Edge.mk η_pb hη_src hη_tgt)
      (edgeIsEquivalence_of_edge_eq_dalc (edgeIsEquivalence_id yA) hProj.symm)
  have hη_iso : IsIso (edgeHomotopyClass (SSet.Edge.mk η_pb hη_src hη_tgt)) :=
    isIso_homotopyClass_of_edgeIsEquivalence_dalc hη_eq
  exact ⟨u, ⟨(asIso (edgeHomotopyClass (SSet.Edge.mk η_pb hη_src hη_tgt))).symm ≪≫ hIsoZ⟩⟩

/-- **General `hOreLift` for `underSliceLeftRoofToRightPullback`** from the saturated left Ore
condition in `ho(A)`. -/
theorem underSliceLeftRoof_hOreLift_of_saturatedLeftOre
    {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (hOre : ∀ {X Y Z : SSet.hoFunctor.obj A.obj} (f : X ⟶ Y) (w : X ⟶ Z),
      IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w) →
        ∃ (P : SSet.hoFunctor.obj A.obj) (w' : Y ⟶ P) (f' : Z ⟶ P),
          IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map w') ∧
          f ≫ w' = w ≫ f')
    (x : A.obj _⦋0⦌)
    (u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌)
    (s : A.obj _⦋1⦌)
    (hs_src : A.obj.δ (1 : Fin 2) s =
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) u) :
    ∃ eLift : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
      (underSliceLeftRoof A (saturatedEdgeMarking ell) x).δ (1 : Fin 2) eLift = u ∧
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) eLift = s := by
  let W_sat := saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let uRR : (rightRoofQCat A W_sat).obj _⦋0⦌ :=
    (pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj)).app (op ⦋0⦌) u
  let uC : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋0⦌ :=
    (rightRoofQCatIncl A W_sat).hom.app (op ⦋0⦌) uRR
  let fVert : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ :=
    (internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj).app (op ⦋0⦌) uC
  let wVert : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌ :=
    (internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌) uC
  let f_e : A.obj _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm fVert))
  let w_e : A.obj _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm wVert))
  have hfVert : arrowVertexOfEdge f_e = fVert := by simp [arrowVertexOfEdge, f_e]
  have hwVert : arrowVertexOfEdge w_e = wVert := by simp [arrowVertexOfEdge, w_e]
  have hw_sat : W_sat.marked w_e := by
    have huMem : isRightRoofVertex A W_sat uC := uRR.2 0
    unfold isRightRoofVertex at huMem
    have hEq : (internalHomVertexMap PullbackCornerShape.{u} A.obj uC).app (op ⦋1⦌)
        (pullbackCornerRightInclusion.{u}.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        w_e := by
      have h1 : pullbackCornerRightInclusion.{u} ≫
          internalHomVertexMap PullbackCornerShape.{u} A.obj uC =
          internalHomVertexMap (Δ[1] : SSet.{u}) A.obj wVert := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      change (pullbackCornerRightInclusion.{u} ≫
        internalHomVertexMap PullbackCornerShape.{u} A.obj uC).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = w_e
      rw [h2, ← hwVert]
      unfold internalHomVertexMap arrowVertexOfEdge
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
      exact Equiv.apply_symm_apply SSet.yonedaEquiv w_e
    rwa [hEq] at huMem
  have hf_src : A.obj.δ (1 : Fin 2) f_e = x := by
    rw [← internalHomEdgeEval₀_arrowVertexOfEdge_dalc, hfVert]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := endpointVertex A.obj x)
        (g := (rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj)) (op ⦋0⦌)) u
    change (pullback.snd _ _ ≫ (rightRoofToArrow A W_sat).hom ≫ internalHomEdgeEval₀ A.obj).app
      (op ⦋0⦌) u = x
    rw [← hcond]; exact yonedaEquiv_endpointVertex_dalc x
  have hw_src : A.obj.δ (1 : Fin 2) w_e = A.obj.δ (1 : Fin 2) s := by
    rw [hs_src, ← internalHomEdgeEval₀_arrowVertexOfEdge_dalc, hwVert]; rfl
  have hfw_tgt : A.obj.δ (0 : Fin 2) f_e = A.obj.δ (0 : Fin 2) w_e := by
    rw [← internalHomEdgeEval₁_arrowVertexOfEdge_dalc, ← internalHomEdgeEval₁_arrowVertexOfEdge_dalc,
      hfVert, hwVert]
    have hpb := ((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
      pullbackCornerShape_isPushout.{u}.op).flip
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) uC
    have hev : ∀ v : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌,
        (internalHomEdgeEval₁ A.obj).app (op ⦋0⦌) v =
          (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).app (op ⦋0⦌)
            (((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app A.obj).app (op ⦋0⦌) v) := by
      intro v
      rw [internalHomEdgeEval₁, internalHomEvaluationAtVertex_app_vertex,
        internalHomEvaluationAtVertex_app_vertex]
      have hnat : SSet.stdSimplex.δ (0 : Fin 2) ≫ internalHomVertexMap (Δ[1] : SSet.{u}) A.obj v =
          internalHomVertexMap (Δ[0] : SSet.{u}) A.obj
            (((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app A.obj).app (op ⦋0⦌) v) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
      have hnat0 := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      rw [← hnat0]
      have h1' : stdSimplex1Vertex1 = (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
      rw [h1']; rfl
    rw [hev fVert, hev wVert]
    exact congrArg ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).app (op ⦋0⦌)) hw
  let e_s : SSet.Edge (A.obj.δ (1 : Fin 2) s) (A.obj.δ (0 : Fin 2) s) := SSet.Edge.mk' s
  let e_w : SSet.Edge (A.obj.δ (1 : Fin 2) s) (A.obj.δ (0 : Fin 2) w_e) :=
    SSet.Edge.mk w_e hw_src rfl
  have hw_iso : IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map (edgeHomotopyClass e_w)) :=
    isIso_homotopyClass_of_edgeIsEquivalence_dalc
      (edgeIsEquivalence_of_edge_eq_dalc hw_sat rfl)
  obtain ⟨P_ho, w'_ho, g_ho, hw'_iso, hsq_ho_raw⟩ :=
    hOre (edgeHomotopyClass e_s) (edgeHomotopyClass e_w) hw_iso
  let q_v : A.obj _⦋0⦌ := P_ho.as.as
  obtain ⟨w'_trunc, hw'_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory w'_ho
  obtain ⟨g_trunc, hg_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory g_ho
  let e_w' : SSet.Edge (A.obj.δ (0 : Fin 2) s) q_v := SSet.Edge.ofTruncated w'_trunc
  let e_g : SSet.Edge (A.obj.δ (0 : Fin 2) w_e) q_v := SSet.Edge.ofTruncated g_trunc
  have hw'_sat : W_sat.marked e_w'.edge := by
    have hIsoW' : IsIso (edgeHomotopyClass (e_w'.map ell.hom)) := by
      change IsIso ((SSet.hoFunctor.map ell.hom).toFunctor.map
        (SSet.Truncated.HomotopyCategory.homMk w'_trunc))
      rw [hw'_trunc]; exact hw'_iso
    exact edgeIsEquivalence_of_edge_eq_dalc
      (edgeIsEquivalence_of_isIso_homotopyClass_dalc (e_w'.map ell.hom) hIsoW') rfl
  have hsq_ho : edgeHomotopyClass e_w ≫ edgeHomotopyClass e_g =
      edgeHomotopyClass e_s ≫ edgeHomotopyClass e_w' := by
    change edgeHomotopyClass e_w ≫ SSet.Truncated.HomotopyCategory.homMk g_trunc =
      edgeHomotopyClass e_s ≫ SSet.Truncated.HomotopyCategory.homMk w'_trunc
    rw [hg_trunc, hw'_trunc]; exact hsq_ho_raw.symm
  obtain ⟨dR_trunc, hdR_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass e_w ≫ edgeHomotopyClass e_g)
  let e_dR := SSet.Edge.ofTruncated dR_trunc
  let csR_top := compStructOfHomotopyCompEq e_w e_g e_dR hdR_trunc.symm
  let csR_bot := compStructOfHomotopyCompEq e_s e_w' e_dR (hsq_ho.symm.trans hdR_trunc.symm)
  let sqR : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    arrowSquareMap csR_top.simplex csR_bot.simplex (csR_top.d₁.trans csR_bot.d₁.symm)
  let e_f : SSet.Edge x (A.obj.δ (0 : Fin 2) w_e) := SSet.Edge.mk f_e hf_src hfw_tgt
  obtain ⟨dL_trunc, hdL_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (edgeHomotopyClass e_f ≫ edgeHomotopyClass e_g)
  let e_dL := SSet.Edge.ofTruncated dL_trunc
  let csL_top := compStructOfHomotopyCompEq e_f e_g e_dL hdL_trunc.symm
  let csL_bot := SSet.Edge.CompStruct.idComp e_dL
  let sqL : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    arrowSquareMap csL_top.simplex csL_bot.simplex (csL_top.d₁.trans csL_bot.d₁.symm)
  have hsq_ev1 : sqL ≫ internalHomEdgeEval₁ A.obj = sqR ≫ internalHomEdgeEval₁ A.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = e_g.edge from
        (arrowSquareMap_eval1 _ _ _).trans csL_top.d₀,
      show (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqR) = e_g.edge from
        (arrowSquareMap_eval1 _ _ _).trans csR_top.d₀]
  have hsqL_ev0 : sqL ≫ internalHomEdgeEval₀ A.obj =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ endpointVertex A.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,
      show (internalHomEdgeEval₀ A.obj).app (op ⦋1⦌) (SSet.yonedaEquiv sqL) = (SSet.Edge.id x).edge from
        (arrowSquareMap_eval0 _ _ _).trans csL_bot.d₂,
      ← edge_id_yonedaEquiv_dalc, Equiv.apply_symm_apply]
  have hw0 : isRightRoofVertex A W_sat
      ((SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_dalc A W_sat _ w_e ?_ hw_sat
    change (SSet.stdSimplex.δ (1 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_dalc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_src, csR_top.d₂]; rfl
  have hw1 : isRightRoofVertex A W_sat
      ((SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR hsq_ev1).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    refine isRightRoofVertex_of_right_edge_dalc A W_sat _ e_w'.edge ?_ hw'_sat
    change (SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerMapOfArrows_dalc A sqL sqR hsq_ev1 ≫
      internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
    rw [pullbackCornerMapOfArrows_dalc_right]
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ sqR) = _
    rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_tgt, csR_bot.d₀]
  let eLift_map := underSliceLeftRoofEdgeOfArrows_dalc A W_sat x sqL sqR hsq_ev1 hsqL_ev0 hw0 hw1
  refine ⟨SSet.yonedaEquiv eLift_map, ?_, ?_⟩
  · rw [← yonedaEquiv_delta_comp_dalc, ← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · have hMono : Mono (rightRoofQCatIncl A W_sat).hom :=
        mono_rightRoofQCatIncl_dalc A W_sat
      apply hMono.right_cancellation
      apply (((MonoidalClosed.internalHom.flip.obj A.obj).map_isPullback
        pullbackCornerShape_isPushout.{u}.op).flip).hom_ext
      · change SSet.stdSimplex.δ (1 : Fin 2) ≫ eLift_map ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj = _
        have hL : eLift_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerLeftInclusion.{u} A.obj = sqL := by
          unfold eLift_map underSliceLeftRoofEdgeOfArrows_dalc
          dsimp only; erw [← Category.assoc, pullback.lift_snd]
          erw [← Category.assoc, SSet.Subcomplex.lift_ι]
          exact pullbackCornerMapOfArrows_dalc_left A sqL sqR hsq_ev1
        rw [hL]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_src, csL_top.d₂]
        change arrowVertexOfEdge f_e = _
        rw [hfVert]
        erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]; rfl
      · change SSet.stdSimplex.δ (1 : Fin 2) ≫ eLift_map ≫ pullback.snd _ _ ≫
            (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj = _
        have hR : eLift_map ≫ pullback.snd _ _ ≫ (rightRoofQCatIncl A W_sat).hom ≫
            internalHomPrecomp pullbackCornerRightInclusion.{u} A.obj = sqR := by
          unfold eLift_map underSliceLeftRoofEdgeOfArrows_dalc
          dsimp only; erw [← Category.assoc, pullback.lift_snd]
          erw [← Category.assoc, SSet.Subcomplex.lift_ι]
          exact pullbackCornerMapOfArrows_dalc_right A sqL sqR hsq_ev1
        rw [hR]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp_dalc, arrowSquareMap_src, csR_top.d₂]
        change arrowVertexOfEdge w_e = _
        rw [hwVert]
        erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]; rfl
  · change (underSliceLeftRoofRightEval A W_sat x).app (op ⦋1⦌) (SSet.yonedaEquiv eLift_map) = s
    rw [← SSet.yonedaEquiv_comp, underSliceLeftRoofEdgeOfArrows_dalc_rightEval,
      SSet.yonedaEquiv_comp]
    dsimp only [internalHomEdgeEval₀, stdSimplex1Vertex0, sqR]
    rw [arrowSquareMap_eval0, csR_bot.d₂]; rfl

end GeneralRoofClosures

/-! ## Section 2: Level-0 Roof & Vertical Localization Closures -/

section Level0RoofAndVerticalClosures

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

open LeanLCAExactChallenge.Infinity.FullSubcomplexLocalization
open LeanLCAExactChallenge.Infinity.FiberwiseHypotheses
open LeanLCAExactChallenge.Infinity.FiberwiseClosure
open LeanLCAExactChallenge.Infinity.ArrowHornExtensions
open LeanLCAExactChallenge.Infinity.RoofMarkedHornExtensions
open LeanLCAExactChallenge.Infinity.RoofSourceMarkedHornExtensions
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne

private lemma quasicategory_of_pullback_right_qcatIsofibration_dalc
    {A B E : SSet.{u}} [SSet.Quasicategory A] (f : A ⟶ B) (p : E ⟶ B)
    (hp : QCatIsofibration p) :
    SSet.Quasicategory (pullback f p) := by
  have : SSet.InnerFibration (pullback.fst f p) :=
    (qcatIsofibration_pullback_fst f p hp).innerFibration
  exact SSet.quasicategory_of_innerFibration (pullback.fst f p)

private lemma saturatedEdgeMarking_eq_factorization {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell =
      UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell := by
  rcases h₁ : LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell with ⟨m₁, _⟩
  rcases h₂ : UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell with ⟨m₂, _⟩
  have hm : m₁ = m₂ := by
    funext e
    have h1 : m₁ e = (LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell).marked e := by rw [h₁]
    have h2 : m₂ e = (UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell).marked e := by rw [h₂]
    rw [h1, h2]
    exact propext
      ⟨fun he ↦ edgeIsEquivalence_of_edge_eq_dalc he rfl,
       fun he ↦ edgeIsEquivalence_of_edge_eq_dalc he rfl⟩
  subst hm
  rfl

private lemma overSliceRightRoofInclOfLe_isWLocalizationEquivalence_cast
    {A : SSet.QCat.{u}} (W W₁ W₂ : EdgeMarking A.obj) (hW : W₁ = W₂)
    (h1 : ∀ e, W.marked e → W₁.marked e) (h2 : ∀ e, W.marked e → W₂.marked e)
    (x : A.obj _⦋0⦌)
    (h : IsWLocalizationEquivalence
      (overSliceRightRoofMarking A W x)
      (overSliceRightRoofMarking A W₂ x)
      (overSliceRightRoofInclOfLe A W W₂ h2 x)
      (overSliceRightRoofInclOfLe_preservesMarking A W W₂ h2 x)) :
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking A W x)
      (overSliceRightRoofMarking A W₁ x)
      (overSliceRightRoofInclOfLe A W W₁ h1 x)
      (overSliceRightRoofInclOfLe_preservesMarking A W W₁ h1 x) := by
  subst hW
  exact h

private lemma underSliceLeftRoofToRightPullback_isWLocalizationEquivalence_cast
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W₁ W₂ : EdgeMarking A.obj) (hW : W₁ = W₂)
    (h1 : ∀ e, W₁.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (h2 : ∀ e, W₂.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (h : IsWLocalizationEquivalence
      (underSliceLeftRoofMarking A W₁ x)
      (underSliceLeftRoofPullbackMarking ell W₁ x)
      (underSliceLeftRoofToRightPullback ell W₁ h1 x)
      (underSliceLeftRoofToRightPullback_preservesMarking ell W₁ h1 x)) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking A W₂ x)
      (underSliceLeftRoofPullbackMarking ell W₂ x)
      (underSliceLeftRoofToRightPullback ell W₂ h2 x)
      (underSliceLeftRoofToRightPullback_preservesMarking ell W₂ h2 x) := by
  subst hW
  exact h

private lemma overSliceRightRoofToLeftPullback_factor_cast
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (W W₁ W₂ : EdgeMarking A.obj) (hW : W₁ = W₂)
    (hInv : ∀ e, W.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (h1 : ∀ e, W.marked e → W₁.marked e)
    (h2 : ∀ e, W.marked e → W₂.marked e)
    (hInv1 : ∀ e, W₁.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (hInv2 : ∀ e, W₂.marked e → EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom))
    (x : A.obj _⦋0⦌)
    (h : overSliceRightRoofToLeftPullback ell W hInv x =
      overSliceRightRoofInclOfLe A W W₂ h2 x ≫ overSliceRightRoofToLeftPullback ell W₂ hInv2 x) :
    overSliceRightRoofToLeftPullback ell W hInv x =
      overSliceRightRoofInclOfLe A W W₁ h1 x ≫ overSliceRightRoofToLeftPullback ell W₁ hInv1 x := by
  subst hW
  exact h

private lemma mappingLocalization_of_isWLocalizationEquivalence_comp_dalc
    {X Y Z : SSet.QCat.{u}} {W₁ : EdgeMarking X.obj} {W₂ : EdgeMarking Y.obj}
    (f : X.obj ⟶ Y.obj) (hMark : ∀ e, W₁.marked e → W₂.marked (f.app (op ⦋1⦌) e))
    (g : Y ⟶ Z) (hg : MappingQuasicategoryLocalizationProperty W₂ g)
    (hW : IsWLocalizationEquivalence W₁ W₂ f hMark) :
    MappingQuasicategoryLocalizationProperty W₁
      (ObjectProperty.homMk (f ≫ g.hom) : X ⟶ Z) := by
  have hInv : InvertsMarkedEdges W₁ (f ≫ g.hom) := by
    intro e he
    exact edgeIsEquivalence_of_edge_eq_dalc (hg.1 (f.app (op ⦋1⦌) e) (hMark e he)) rfl
  refine ⟨hInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W₁
  have : SSet.Quasicategory (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W₂
  have h2 := mappingLocalization_canonical_isBicategoricalEquivalence hg Q
  have hfacQ :
      (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecompToRelative W₂ g.hom Q.obj hg.1) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₂ Q.obj inferInstance) ≫
      relativeInternalHomPrecompQCatOfMarking f hMark Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    have hpre : ((relativeInternalHomPrecompQCatOfMarking f hMark Q).hom :
        (relativeInternalHom W₂ Q.obj : SSet.{u}) ⟶ (relativeInternalHom W₁ Q.obj : SSet.{u})) ≫
        (relativeInternalHom W₁ Q.obj).ι =
        (relativeInternalHom W₂ Q.obj).ι ≫ internalHomPrecomp f Q.obj := by
      dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
      exact SSet.Subcomplex.lift_ι _ _
    exact (internalHomPrecompToRelative_comp_inclusion W₁ (f ≫ g.hom) Q.obj hInv).trans <| by
      rw [← internalHomPrecomp_comp, ← internalHomPrecompToRelative_comp_inclusion W₂ g.hom Q.obj hg.1,
        Category.assoc, ← hpre]
      exact (Category.assoc _ _ _).symm
  have hcomp : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj inferInstance) := by
    rw [hfacQ]
    exact h2.comp (hW Q)
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical W₁ _ Q hInv quasicategory_ihom hcomp⟩

/-- **Group 1 `hfib` reduction with `hPull` unconditionally discharged** via
`DirectRoofDescent.overSliceEdgeSourceProjection_pullback_leftAnodyne_isWLocalizationEquivalence`
(smoothness of `RightFibration`). -/
theorem underSliceLeftRoof_hfib_of_smooth_and_descent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hSmooth :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
            overSliceBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (ψ :
      (⟨pullback (endpointVertex A.obj b) (underSliceLeftRoofOverAReplacementProj ell x),
          by
            have : LeftFibration
                (pullback.fst (endpointVertex A.obj b)
                  (underSliceLeftRoofOverAReplacementProj ell x)) :=
              leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
            exact quasicategory_of_leftFibration
              (pullback.fst (endpointVertex A.obj b)
                (underSliceLeftRoofOverAReplacementProj ell x))⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x)),
        by
          have : SSet.InnerFibration
              (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))) :=
            (qcatIsofibration_pullback_fst _ _
              (qcatIsofibration_of_leftFibration _)).innerFibration
          exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hψ : IsBicategoricalEquivalence ψ)
    (hcomm :
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
          underSliceLeftRoofToOverAReplacement ell x)
        (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj,
          pullback.condition]) ≫ ψ.hom) ≫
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
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) :=
  underSliceLeftRoof_hfib_of_smooth_pullback_and_descent ell x b hSmooth
    (overSliceEdgeSourceProjection_pullback_leftAnodyne_isWLocalizationEquivalence b
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
      (underSliceLeftRoofOverAReplacementProj ell x)
      (underSliceLeftRoofToOverAReplacement ell x)
      (underSliceLeftRoofToOverAReplacement_comp_proj ell x)
      (UnderSliceFibrantReplacement.toLeftFibrantReplacement_leftAnodyne _))
    ψ hψ hcomm

/-- **Group 2 `hfib` reduction with `hPull` unconditionally discharged** via
`DirectRoofDescent.edgeSourceFiberTarget_pullback_rightAnodyne_isWLocalizationEquivalence`
(properness of `LeftFibration`). -/
theorem overSliceRightRoof_hfib_of_proper_and_descent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hProper :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (edgeSourceFiberTarget A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
            edgeSourceFiberBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
        (fun _ _ ↦ trivial))
    (ψ :
      (⟨pullback (endpointVertex A.obj b) (overSliceRightRoofOverAReplacementProj ell x),
          by
            have : RightFibration
                (pullback.fst (endpointVertex A.obj b)
                  (overSliceRightRoofOverAReplacementProj ell x)) :=
              rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
            exact quasicategory_of_rightFibration
              (pullback.fst (endpointVertex A.obj b)
                (overSliceRightRoofOverAReplacementProj ell x))⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
        (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)),
        by
          have : SSet.InnerFibration
              (pullback.fst (endpointVertex L.obj (ell.hom.app (op ⦋0⦌) b))
                (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
            (qcatIsofibration_pullback_fst _ _
              (edgeTargetFiberSource_qcatIsofibration L _)).innerFibration
          exact SSet.quasicategory_of_innerFibration (pullback.fst _ _)⟩)
    (hψ : IsBicategoricalEquivalence ψ)
    (hcomm :
      (pullback.lift
        (pullback.fst (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
        (pullback.snd (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
          overSliceRightRoofToOverAReplacement ell x)
        (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj,
          pullback.condition]) ≫ ψ.hom) ≫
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
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) :=
  overSliceRightRoof_hfib_of_proper_pullback_and_descent ell x b hProper
    (edgeSourceFiberTarget_pullback_rightAnodyne_isWLocalizationEquivalence A b
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
      (overSliceRightRoofOverAReplacementProj ell x)
      (overSliceRightRoofToOverAReplacement ell x)
      (overSliceRightRoofToOverAReplacement_comp_proj ell x)
      (UnderSliceFibrantReplacement.toRightFibrantReplacement_rightAnodyne _))
    ψ hψ hcomm

/-- **Over-slice dual of `underSliceLeftRoofPullback_submarking_isWLocalizationEquivalence`**:
for `directDGCoherentNerveToLocalizedQCatMap`, the identity on `overSliceRightRoofPullback` is an
`IsWLocalizationEquivalence` from `directDGQCatEdgeMarking` to `saturatedEdgeMarking`. -/
theorem directDG_overSliceRightRoofPullback_submarking_isWLocalizationEquivalence
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    IsWLocalizationEquivalence
      (overSliceRightRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
        directDGQCatEdgeMarking x)
      (overSliceRightRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (𝟙 (overSliceRightRoofPullback directDGCoherentNerveToLocalizedQCatMap x))
      (fun e he ↦ by
        change EdgeIsEquivalence
          ((SSet.Edge.mk' ((pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom _).app (op ⦋1⦌) e)).map
            directDGCoherentNerveToLocalizedQCatMap.hom)
        exact directDGQCat_invertsMarkedEdges _ he) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W := directDGQCatEdgeMarking
  let W_sat := saturatedEdgeMarking ell
  let xL : L.obj _⦋0⦌ := ell.hom.app (op ⦋0⦌) x
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : RightFibration (edgeTargetFiberSource L.obj xL) := edgeTargetFiberSource_rightFibration L.obj xL
  have : SSet.Quasicategory (edgeTargetFiber L.obj xL) :=
    quasicategory_of_rightFibration (edgeTargetFiberSource L.obj xL)
  have : RightFibration (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom (edgeTargetFiberSource L.obj xL))
  have : SSet.Quasicategory (pullback ell.hom (edgeTargetFiberSource L.obj xL)) :=
    quasicategory_of_rightFibration (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL))
  have : SSet.Quasicategory (overSliceRightRoofPullback ell x) :=
    quasicategory_of_pullback_right_qcatIsofibration_dalc
      ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL)
      (overSliceRightRoofLeftEval_qcatIsofibration L xL)
  have hSndLoc := directDG_hasRightFibrationPullbackLocalization (edgeTargetFiberSource L.obj xL)
  let f := overSliceSourcePullbackToRightRoofPullback ell x
  have hfEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk f :
        (⟨pullback ell.hom (edgeTargetFiberSource L.obj xL), inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨overSliceRightRoofPullback ell x, inferInstance⟩) :=
    overSliceSourcePullbackToRightRoofPullback_isBicategoricalEquivalence ell x
  have : (SSet.hoFunctor.map f).toFunctor.IsEquivalence :=
    hfEq.hoFunctor_isEquivalence
  refine UnderSliceLeftRoofFactorization.isWLocalizationEquivalence_id_of_submarking_inverts
    (overSliceRightRoofPullbackMarking ell W x)
    (overSliceRightRoofPullbackMarking ell W_sat x)
    (fun e he ↦ directDGQCat_invertsMarkedEdges _ he)
    (fun Q v hv e heSat ↦ ?_)
  have : SSet.Quasicategory Q.obj := Q.property
  have hv_comp : ∀ e₀ : (pullback ell.hom (edgeTargetFiberSource L.obj xL)) _⦋1⦌,
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)) W).marked e₀ →
      EdgeIsEquivalence ((SSet.Edge.mk' e₀).map (f ≫ internalHomVertexMap _ Q.obj v)) := by
    intro e₀ he₀
    have hf_fst : f ≫ pullback.fst ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) =
        pullback.fst ell.hom (edgeTargetFiberSource L.obj xL) := pullback.lift_fst _ _ _
    have hmark : (overSliceRightRoofPullbackMarking ell W x).marked (f.app (op ⦋1⦌) e₀) := by
      change W.marked ((f ≫ pullback.fst ell.hom _).app (op ⦋1⦌) e₀)
      rw [hf_fst]; exact he₀
    exact edgeIsEquivalence_of_edge_eq_dalc (hv (f.app (op ⦋1⦌) e₀) hmark) rfl
  have hv_sat_pb : ∀ e₀ : (pullback ell.hom (edgeTargetFiberSource L.obj xL)) _⦋1⦌,
      (pullbackEdgeMarkingAlong (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)) W_sat).marked e₀ →
      EdgeIsEquivalence ((SSet.Edge.mk' e₀).map (f ≫ internalHomVertexMap _ Q.obj v)) := by
    intro e₀ he₀
    let sndX : (⟨pullback ell.hom (edgeTargetFiberSource L.obj xL), inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨edgeTargetFiber L.obj xL, inferInstance⟩ :=
      ObjectProperty.homMk (pullback.snd ell.hom (edgeTargetFiberSource L.obj xL))
    have hSndEq : EdgeIsEquivalence ((SSet.Edge.mk' e₀).map sndX.hom) := by
      refine ArrowHornExtensions.rightFibration_edgeIsEquivalence_of_map
        (edgeTargetFiberSource L.obj xL) ((SSet.Edge.mk' e₀).map sndX.hom) ?_
      have hcond : sndX.hom ≫ edgeTargetFiberSource L.obj xL =
          pullback.fst ell.hom (edgeTargetFiberSource L.obj xL) ≫ ell.hom := pullback.condition.symm
      have hcomp : (((SSet.Edge.mk' e₀).map sndX.hom).map (edgeTargetFiberSource L.obj xL)).edge =
          (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL) ≫ ell.hom).app (op ⦋1⦌) e₀ := by
        change (sndX.hom ≫ edgeTargetFiberSource L.obj xL).app (op ⦋1⦌) e₀ = _
        rw [hcond]
      exact edgeIsEquivalence_of_edge_eq_dalc he₀ hcomp.symm
    let v' := (internalHomPrecomp f Q.obj).app (op ⦋0⦌) v
    have hv'_map : internalHomVertexMap _ Q.obj v' = f ≫ internalHomVertexMap _ Q.obj v := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl
    have hv' : ∀ e₁, (pullbackEdgeMarkingAlong (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)) W).marked e₁ →
        EdgeIsEquivalence ((SSet.Edge.mk' e₁).map (internalHomVertexMap _ Q.obj v')) := by
      intro e₁ he₁; rw [hv'_map]; exact hv_comp e₁ he₁
    have hres := mappingLocalization_inverts_reflected_equivalences hSndLoc Q v' hv' e₀ hSndEq
    rw [hv'_map] at hres; exact hres
  -- Transport `IsIso` across the equivalence `ho(f)`.
  let ee := SSet.Edge.mk' e
  apply edgeIsEquivalence_of_isIso_homotopyClass_dalc
  have hIso : IsIso ((SSet.hoFunctor.map (internalHomVertexMap _ Q.obj v)).toFunctor.map
      (edgeHomotopyClass ee)) := by
    let F := (SSet.hoFunctor.map f).toFunctor
    let G := (SSet.hoFunctor.map (internalHomVertexMap _ Q.obj v)).toFunctor
    let u₀ := F.objPreimage (SSet.Truncated.HomotopyCategory.mk ((overSliceRightRoofPullback ell x).δ 1 e))
    let u₁ := F.objPreimage (SSet.Truncated.HomotopyCategory.mk ((overSliceRightRoofPullback ell x).δ 0 e))
    let iso₀ := F.objObjPreimageIso (SSet.Truncated.HomotopyCategory.mk ((overSliceRightRoofPullback ell x).δ 1 e))
    let iso₁ := F.objObjPreimageIso (SSet.Truncated.HomotopyCategory.mk ((overSliceRightRoofPullback ell x).δ 0 e))
    let α := F.preimage (iso₀.hom ≫ edgeHomotopyClass ee ≫ iso₁.inv)
    obtain ⟨e₀_trunc, he₀_trunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory α
    let e₀ := SSet.Edge.ofTruncated e₀_trunc
    have hf_e₀ : F.map (edgeHomotopyClass e₀) = iso₀.hom ≫ edgeHomotopyClass ee ≫ iso₁.inv := by
      change F.map (SSet.Truncated.HomotopyCategory.homMk e₀_trunc) = _
      rw [he₀_trunc, Functor.map_preimage]
    have he₀_sat : (pullbackEdgeMarkingAlong
        (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL)) W_sat).marked e₀.edge := by
      have hfst_f : f ≫ pullback.fst ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) =
          pullback.fst ell.hom (edgeTargetFiberSource L.obj xL) := pullback.lift_fst _ _ _
      let H := (SSet.hoFunctor.map
        (pullback.fst ell.hom (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) ≫ ell.hom)).toFunctor
      have hcomp : f ≫ (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) ≫ ell.hom) =
          pullback.fst ell.hom (edgeTargetFiberSource L.obj xL) ≫ ell.hom := by
        rw [← Category.assoc, hfst_f]
      have hIsoE : IsIso (H.map (edgeHomotopyClass ee)) :=
        isIso_homotopyClass_of_edgeIsEquivalence_dalc
          (edgeIsEquivalence_of_edge_eq_dalc heSat rfl)
      have hIso0 : IsIso (H.map (F.map (edgeHomotopyClass e₀))) := by
        rw [hf_e₀, Functor.map_comp, Functor.map_comp]
        have : IsIso (H.map iso₀.hom) := (H.mapIso iso₀).isIso_hom
        have : IsIso (H.map iso₁.inv) := (H.mapIso iso₁).isIso_inv
        infer_instance
      have hIsoComp : IsIso ((SSet.hoFunctor.map
          (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL) ≫ ell.hom)).toFunctor.map
            (edgeHomotopyClass e₀)) := by
        rw [← hcomp, SSet.hoFunctor.map_comp]
        exact hIso0
      exact edgeIsEquivalence_of_edge_eq_dalc
        (edgeIsEquivalence_of_isIso_homotopyClass_dalc
          (e₀.map (pullback.fst ell.hom (edgeTargetFiberSource L.obj xL) ≫ ell.hom)) hIsoComp) rfl
    have hGF : IsIso (G.map (F.map (edgeHomotopyClass e₀))) := by
      have hcomp : IsIso ((SSet.hoFunctor.map (f ≫ internalHomVertexMap _ Q.obj v)).toFunctor.map
          (edgeHomotopyClass e₀)) :=
        isIso_homotopyClass_of_edgeIsEquivalence_dalc
          (edgeIsEquivalence_of_edge_eq_dalc (hv_sat_pb e₀.edge he₀_sat) rfl)
      rw [SSet.hoFunctor.map_comp] at hcomp
      exact hcomp
    rw [hf_e₀, Functor.map_comp, Functor.map_comp] at hGF
    have hIsoG0 : IsIso (G.map iso₀.hom) := (G.mapIso iso₀).isIso_hom
    have hIsoG1 : IsIso (G.map iso₁.inv) := (G.mapIso iso₁).isIso_inv
    have h1 : IsIso (G.map (edgeHomotopyClass ee) ≫ G.map iso₁.inv) :=
      IsIso.of_isIso_comp_left (G.map iso₀.hom) _
    exact IsIso.of_isIso_comp_right _ (G.map iso₁.inv)
  exact hIso

/-- **Direct-DG over-slice Gap 1 reduction with `hIncl` unconditionally discharged**:
dual of `directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof`. -/
theorem directDG_edgeTargetFiberMap_mappingLocalization_of_saturated_rightRoof
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hSat :
      IsWLocalizationEquivalence
        (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
        (overSliceRightRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
        (overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
        (overSliceRightRoofToLeftPullback_preservesMarking directDGCoherentNerveToLocalizedQCatMap
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
          (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)) :
    have : RightFibration (edgeTargetFiberSource directDGHomotopyCoherentNerveQCat.obj x) :=
      edgeTargetFiberSource_rightFibration directDGHomotopyCoherentNerveQCat.obj x
    have : RightFibration (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      edgeTargetFiberSource_rightFibration directDGEquivalenceForcingQCat.obj _
    have : SSet.Quasicategory
        (edgeTargetFiber directDGHomotopyCoherentNerveQCat.obj x) :=
      quasicategory_of_rightFibration
        (edgeTargetFiberSource directDGHomotopyCoherentNerveQCat.obj x)
    have : SSet.Quasicategory
        (edgeTargetFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_rightFibration
        (edgeTargetFiberSource directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (edgeTargetFiberMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking x)
      (ObjectProperty.homMk
        (edgeTargetFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x) :
        (⟨edgeTargetFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨edgeTargetFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let W := directDGQCatEdgeMarking
  let W_sat := saturatedEdgeMarking ell
  have : RightFibration (edgeTargetFiberSource A.obj x) :=
    edgeTargetFiberSource_rightFibration A.obj x
  have : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
  have : SSet.Quasicategory (edgeTargetFiber A.obj x) :=
    quasicategory_of_rightFibration (edgeTargetFiberSource A.obj x)
  have : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_rightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
  have : RightFibration (pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_rightFibration (pullback.fst ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)))
  have hSndLoc := directDG_hasRightFibrationPullbackLocalization
    (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
  have hGap1 : IsWLocalizationEquivalence
      (edgeTargetFiberMarking A.obj W x)
      (edgeTargetFiberPullbackMarking ell W x)
      (edgeTargetFiberToSourcePullback ell.hom x)
      (edgeTargetFiberToSourcePullback_preservesMarking ell.hom W x) := by
    refine (overSlice_gap1_iff_rightRoofToLeftPullback ell W
      directDGQCat_invertsMarkedEdges x hSndLoc).2 ?_
    have hIncl : IsWLocalizationEquivalence
        (overSliceRightRoofMarking A W x)
        (overSliceRightRoofMarking A W_sat x)
        (overSliceRightRoofInclOfLe A W W_sat directDGQCat_invertsMarkedEdges x)
        (overSliceRightRoofInclOfLe_preservesMarking A W W_sat directDGQCat_invertsMarkedEdges x) := by
      exact overSliceRightRoofInclOfLe_isWLocalizationEquivalence_cast W W_sat
        (UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell)
        (saturatedEdgeMarking_eq_factorization ell)
        directDGQCat_invertsMarkedEdges _ x
        (directDG_overSliceRightRoofInclOfLe_isWLocalizationEquivalence x)
    have hId := directDG_overSliceRightRoofPullback_submarking_isWLocalizationEquivalence x
    have hComp := isWLocalizationEquivalence_comp _ _ hIncl hSat
    have hFac : overSliceRightRoofToLeftPullback ell W directDGQCat_invertsMarkedEdges x =
        overSliceRightRoofInclOfLe A W W_sat directDGQCat_invertsMarkedEdges x ≫
        overSliceRightRoofToLeftPullback ell W_sat (saturatedEdgeMarking_inverts ell) x :=
      overSliceRightRoofToLeftPullback_factor_cast ell W W_sat
        (UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell)
        (saturatedEdgeMarking_eq_factorization ell)
        directDGQCat_invertsMarkedEdges directDGQCat_invertsMarkedEdges _
        (saturatedEdgeMarking_inverts ell)
        (fun _ he ↦ edgeIsEquivalence_of_edge_eq_dalc he rfl) x
        (overSliceRightRoofToLeftPullback_factor_saturated ell W directDGQCat_invertsMarkedEdges x)
    intro Q
    have : SSet.Quasicategory Q.obj := Q.property
    have hComm :
        relativeInternalHomPrecompQCatOfMarking (𝟙 (overSliceRightRoofPullback ell x))
          (fun _ he ↦ directDGQCat_invertsMarkedEdges _ he) Q ≫
        relativeInternalHomPrecompQCatOfMarking
          (overSliceRightRoofToLeftPullback ell W directDGQCat_invertsMarkedEdges x)
          (overSliceRightRoofToLeftPullback_preservesMarking ell W directDGQCat_invertsMarkedEdges x) Q =
        relativeInternalHomPrecompQCatOfMarking
          (overSliceRightRoofInclOfLe A W W_sat directDGQCat_invertsMarkedEdges x ≫
          overSliceRightRoofToLeftPullback ell W_sat (saturatedEdgeMarking_inverts ell) x)
          (fun e he ↦ overSliceRightRoofToLeftPullback_preservesMarking ell W_sat
            (saturatedEdgeMarking_inverts ell) x _
            (overSliceRightRoofInclOfLe_preservesMarking A W W_sat directDGQCat_invertsMarkedEdges
              x e he)) Q := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply (cancel_mono (relativeInternalHom _ Q.obj).ι).1
      calc
        ((relativeInternalHomPrecompQCatOfMarking (𝟙 (overSliceRightRoofPullback ell x))
            (fun _ he ↦ directDGQCat_invertsMarkedEdges _ he) Q).hom ≫
          (relativeInternalHomPrecompQCatOfMarking
            (overSliceRightRoofToLeftPullback ell W directDGQCat_invertsMarkedEdges x)
            (overSliceRightRoofToLeftPullback_preservesMarking ell W directDGQCat_invertsMarkedEdges x) Q).hom) ≫
            (relativeInternalHom (overSliceRightRoofMarking A W x) Q.obj).ι
          = (relativeInternalHomPrecompOfMarking (𝟙 (overSliceRightRoofPullback ell x))
              (fun _ he ↦ directDGQCat_invertsMarkedEdges _ he) Q) ≫
            (relativeInternalHomPrecompOfMarking
              (overSliceRightRoofToLeftPullback ell W directDGQCat_invertsMarkedEdges x)
              (overSliceRightRoofToLeftPullback_preservesMarking ell W directDGQCat_invertsMarkedEdges x) Q ≫
              (relativeInternalHom (overSliceRightRoofMarking A W x) Q.obj).ι) := by
              rw [Category.assoc]; rfl
        _ = (relativeInternalHomPrecompOfMarking (𝟙 (overSliceRightRoofPullback ell x))
              (fun _ he ↦ directDGQCat_invertsMarkedEdges _ he) Q) ≫
            ((relativeInternalHom (overSliceRightRoofPullbackMarking ell W x) Q.obj).ι ≫
              internalHomPrecomp (overSliceRightRoofToLeftPullback ell W directDGQCat_invertsMarkedEdges x) Q.obj) := by
              congr 1
        _ = (relativeInternalHom (overSliceRightRoofPullbackMarking ell W_sat x) Q.obj).ι ≫
            internalHomPrecomp (𝟙 (overSliceRightRoofPullback ell x)) Q.obj ≫
            internalHomPrecomp (overSliceRightRoofToLeftPullback ell W directDGQCat_invertsMarkedEdges x) Q.obj := by
              rw [← Category.assoc, relativeInternalHomPrecompOfMarking, SSet.Subcomplex.lift_ι, Category.assoc]
        _ = (relativeInternalHom (overSliceRightRoofPullbackMarking ell W_sat x) Q.obj).ι ≫
            internalHomPrecomp
              (overSliceRightRoofInclOfLe A W W_sat directDGQCat_invertsMarkedEdges x ≫
                overSliceRightRoofToLeftPullback ell W_sat (saturatedEdgeMarking_inverts ell) x) Q.obj := by
              rw [internalHomPrecomp_comp, Category.comp_id, hFac]
        _ = _ := rfl
    exact IsBicategoricalEquivalence.of_comp_left (hId Q)
      (by rw [hComm]; exact hComp Q)
  have hMapEq : edgeTargetFiberToSourcePullback ell.hom x ≫
      pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) =
      edgeTargetFiberMap ell.hom x := pullback.lift_snd _ _ _
  have hRes := mappingLocalization_of_isWLocalizationEquivalence_comp_dalc
    (X := ⟨edgeTargetFiber A.obj x, inferInstance⟩)
    (Y := ⟨pullback ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)), inferInstance⟩)
    (Z := ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩)
    (edgeTargetFiberToSourcePullback ell.hom x)
    (edgeTargetFiberToSourcePullback_preservesMarking ell.hom W x)
    (ObjectProperty.homMk (pullback.snd ell.hom (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))))
    hSndLoc hGap1
  simpa [hMapEq] using hRes

/-- **Level-0 under-slice `hSat` closure** from its 2 exact minimal leaves
(`hcoCart_under₀`, `hfib_under₀`); `hext₁` is discharged unconditionally from `hcoCart`
via `QCatRoofSourceMarkedHornExtensions`. -/
theorem directDG_underSliceLeftRoof_hSat_of_leaves
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hcoCart :
      let p := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (hfib : ∀ (b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (underSliceLeftRoofRightEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                  (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩)) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (underSliceLeftRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
      (underSliceLeftRoofToRightPullback_preservesMarking directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x) :=
  by
    have hRep : ∀ Q : SSet.QCat.{1},
        IsJRepleteFiberwiseMarking
          (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
          Q.obj := by
      intro Q
      rw [saturatedEdgeMarking_eq_factorization directDGCoherentNerveToLocalizedQCatMap]
      exact directDG_underSliceLeftRoof_hRep x Q
    exact underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence
      directDGCoherentNerveToLocalizedQCatMap x
      (fun Q ↦ ⟨pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts
          directDGCoherentNerveToLocalizedQCatMap x hcoCart Q,
        pStarProdProj_underSliceLeftRoofPullback_innerFibration
          directDGCoherentNerveToLocalizedQCatMap x Q⟩)
      hRep
      hfib
      (fun Q e y hy ↦ underSliceLeftRoofPullback_hcart_of_coCartesianLifts_and_hext2
        directDGCoherentNerveToLocalizedQCatMap x hcoCart Q e y hy
        (underSliceLeftRoofPullback_marked_rightHorn_ext
          directDGCoherentNerveToLocalizedQCatMap x Q e y hy))
      (directDG_underSliceLeftRoof_hEssSurj x)
      (directDG_underSliceLeftRoof_hOreLift x)

/-- **Level-0 over-slice `hSat` closure** from its 2 exact minimal leaves
(`hCart_over₀`, `hfib_over₀`); `hext₁` is discharged unconditionally from `hCart`
via `QCatRoofSourceMarkedHornExtensions`. -/
theorem directDG_overSliceRightRoof_hSat_of_leaves
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hCart :
      let p := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (overSliceRightRoof directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 0 u = v ∧
          IsCartesianEdge p u)
    (hfib : ∀ (b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceRightRoofLeftEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (overSliceRightRoofLeftEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (overSliceRightRoofLeftEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                  (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩)) :
    IsWLocalizationEquivalence
      (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (overSliceRightRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
      (overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
      (overSliceRightRoofToLeftPullback_preservesMarking directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x) :=
  by
    have hRep : ∀ Q : SSet.QCat.{1},
        IsJRepleteFiberwiseMarking
          (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)
          Q.obj := by
      intro Q
      rw [saturatedEdgeMarking_eq_factorization directDGCoherentNerveToLocalizedQCatMap]
      exact directDG_overSliceRightRoof_hRep x Q
    exact overSliceRightRoofToLeftPullback_saturated_isWLocalizationEquivalence
      directDGCoherentNerveToLocalizedQCatMap x
      (fun Q ↦ ⟨pStarProdProj_overSliceRightRoofLeftEval_innerFibration_of_cartesianLifts
          directDGCoherentNerveToLocalizedQCatMap x hCart Q,
        pStarProdProj_overSliceRightRoofPullback_innerFibration
          directDGCoherentNerveToLocalizedQCatMap x Q⟩)
      hRep
      hfib
      (fun Q e y hy ↦ overSliceRightRoofPullback_hcoCart_of_cartesianLifts_and_hext2
        directDGCoherentNerveToLocalizedQCatMap x hCart Q e y hy
        (overSliceRightRoofPullback_marked_leftHorn_ext
          directDGCoherentNerveToLocalizedQCatMap x Q e y hy))
      (directDG_overSliceRightRoof_hEssSurj x)
      (directDG_overSliceRightRoof_hOreLift x)

/-- **Level-0 `hVertSource` closure** from the 2 minimal under-slice leaves (`hcoCart`, `hfib`). -/
theorem directDG_verticalSourceLocalization_of_roof_leaves
    (hcoCart : ∀ (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (hfib : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (underSliceLeftRoofRightEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                  (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap) :=
  FiberwiseLocalizationTransfer.directDG_verticalSourceLocalization_of_fiberwise_underSlice
    directDG_verticalSource_hInner
    directDG_verticalSource_hRep
    (fun Q e x hx ↦ arrowDom_hcoCart_unconditional directDGCoherentNerveToLocalizedQCatMap Q e x hx)
    (fun x ↦ directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof x
      (underSliceLeftRoofToRightPullback_isWLocalizationEquivalence_cast
        directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (UnderSliceLeftRoofFactorization.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (saturatedEdgeMarking_eq_factorization directDGCoherentNerveToLocalizedQCatMap)
        (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) _ x
        (directDG_underSliceLeftRoof_hSat_of_leaves x (hcoCart x) (hfib x))))

/-- **Level-0 `hVertTarget` closure** from the 2 minimal over-slice leaves (`hCart`, `hfib`). -/
theorem directDG_verticalTargetLocalization_of_roof_leaves
    (hCart : ∀ (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (overSliceRightRoof directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 0 u = v ∧
          IsCartesianEdge p u)
    (hfib : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceRightRoofLeftEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (overSliceRightRoofLeftEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (overSliceRightRoofLeftEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                  (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap) :=
  FiberwiseLocalizationTransfer.directDG_verticalTargetLocalization_of_fiberwise_overSlice
    directDG_verticalTarget_hInner
    directDG_verticalTarget_hRep
    (fun Q e y hy ↦ arrowCod_hcart_unconditional directDGCoherentNerveToLocalizedQCatMap Q e y hy)
    (fun x ↦ directDG_edgeTargetFiberMap_mappingLocalization_of_saturated_rightRoof x
      (directDG_overSliceRightRoof_hSat_of_leaves x (hCart x) (hfib x)))

end Level0RoofAndVerticalClosures

/-! ## Section 3: Level-1 Arrow Roof & Iterated Vertical Closures -/

section Level1ArrowRoofAndIteratedVerticalClosures

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

open LeanLCAExactChallenge.Infinity.IteratedVerticalHypotheses
open LeanLCAExactChallenge.Infinity.FiberwiseHypotheses
open LeanLCAExactChallenge.Infinity.FiberwiseClosure
open LeanLCAExactChallenge.Infinity.ArrowHornExtensions
open LeanLCAExactChallenge.Infinity.RoofMarkedHornExtensions
open LeanLCAExactChallenge.Infinity.RoofSourceMarkedHornExtensions

private lemma edgeMarkingArrowReplete_pullback_dalc {E B : SSet.{u}}
    [SSet.Quasicategory E] [SSet.Quasicategory B]
    (f : E ⟶ B) (W : EdgeMarking B) (hW : UnderSliceLeftRoofFactorization.EdgeMarkingArrowReplete W) :
    UnderSliceLeftRoofFactorization.EdgeMarkingArrowReplete (pullbackEdgeMarkingAlong f W) := by
  intro a₁ a₂ α hα ha₁
  have hα' : EdgeIsEquivalence (α.map ((ihom (Δ[1] : SSet.{u})).map f)) :=
    edgeIsEquivalence_of_edge_eq_dalc (hα.map ((ihom (Δ[1] : SSet.{u})).map f)) rfl
  have hnat : ∀ a : ((ihom (Δ[1] : SSet.{u})).obj E) _⦋0⦌,
      (internalHomVertexMap (Δ[1] : SSet.{u}) B
        (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) a)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      f.app (op ⦋1⦌) ((internalHomVertexMap (Δ[1] : SSet.{u}) E a).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun _ ↦ rfl
  change W.marked (f.app (op ⦋1⦌) _)
  rw [← hnat a₂]
  exact hW (α.map ((ihom (Δ[1] : SSet.{u})).map f)) hα' (by rw [hnat a₁]; exact ha₁)

private lemma edgeMarkingArrowReplete_pointwise_dalc {K Q : SSet.{u}}
    [SSet.Quasicategory Q] (W : EdgeMarking Q) (hW : UnderSliceLeftRoofFactorization.EdgeMarkingArrowReplete W) :
    have : SSet.Quasicategory ((ihom K).obj Q) := quasicategory_ihom
    UnderSliceLeftRoofFactorization.EdgeMarkingArrowReplete (pointwiseEdgeMarking K W) := by
  intro _ a₁ a₂ α hα ha₁ k
  exact edgeMarkingArrowReplete_pullback_dalc (internalHomEvaluationAtVertex K Q k) W hW α hα (ha₁ k)

/-- **Unconditional `hRep` for Level-1 `directDG_iteratedStrictVert_of_arrowLoc_and_saturated_leftRoof`**. -/
theorem directDGArrow_verticalSource_hRep (Q : SSet.QCat.{1}) :
    IsJRepleteFiberwiseMarking
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCat.obj)
      Q.obj := by
  let A := directDGArrowQCat
  let ell := directDGArrowPostcomp
  let W₀ := directDGArrowQCatEdgeMarking
  let W := UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj A.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj A.obj) := quasicategory_ihom
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj
  have hpIso : QCatIsofibration p :=
    qcatIsofibration_functorQCatRestriction
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A
  have hle : ∀ e, (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀).marked e →
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W).marked e :=
    fun e he k ↦ edgeIsEquivalence_of_edge_eq_dalc
      (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
        directDGQCat_invertsMarkedEdges _ (he k)) rfl
  have hWRep : UnderSliceLeftRoofFactorization.EdgeMarkingArrowReplete (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W) :=
    edgeMarkingArrowReplete_pointwise_dalc W directDGArrow_saturatedEdgeMarking_arrowReplete
  apply isJRepleteFiberwiseMarking_of_submarking_fiberwise_equiv
    (E := ⟨(ihom (Δ[1] : SSet.{1})).obj A.obj, inferInstance⟩)
    (B := ⟨(ihom (Δ[0] : SSet.{1})).obj A.obj, inferInstance⟩)
    p hpIso (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀)
    (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W) hle hWRep
  intro b
  have hb : endpointVertex ((ihom (Δ[0] : SSet.{1})).obj A.obj) b = SSet.yonedaEquiv.symm b := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; exact yonedaEquiv_endpointVertex_dalc b
  rw [← hb]
  intro φ hφ
  let iso := sourceBaseChangeFiber₁Iso A.obj b
  have hm0 := sourceBaseChangeFiber₁Iso_marking W₀ b
  have hmW := sourceBaseChangeFiber₁Iso_marking W b
  have hφ_iso : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj _) W₀)
      (iso.inv ≫ φ) := by
    intro e he
    have he' : (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p)
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) W₀)).marked (iso.inv.app (op ⦋1⦌) e) := by
      have h := congrFun (congrArg EdgeMarking.marked hm0) (iso.inv.app (op ⦋1⦌) e)
      rw [h]
      change (underSliceMarking A.obj W₀ _).marked ((iso.inv ≫ iso.hom).app (op ⦋1⦌) e)
      rw [iso.inv_hom_id]
      exact he
    exact edgeIsEquivalence_of_edge_eq_dalc (hφ (iso.inv.app (op ⦋1⦌) e) he') rfl
  have hφ_iso_W : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj _) W)
      (iso.inv ≫ φ) :=
    leftFibration_inverts_of_arrowIso_surj (edgeSourceFiberTarget A.obj _) W₀ W
      (fun e he ↦ directDGArrow_saturatedEdgeMarking_exists_marked_arrowIso e he)
      Q (iso.inv ≫ φ) hφ_iso
  intro e he
  have he' : (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj _) W).marked
      (iso.hom.app (op ⦋1⦌) e) := by
    have h := congrFun (congrArg EdgeMarking.marked hmW) e
    exact h.mp he
  have heq := hφ_iso_W (iso.hom.app (op ⦋1⦌) e) he'
  have hcomp : (iso.hom ≫ iso.inv ≫ φ).app (op ⦋1⦌) e = φ.app (op ⦋1⦌) e := by
    rw [← Category.assoc, iso.hom_inv_id, Category.id_comp]
  exact edgeIsEquivalence_of_edge_eq_dalc heq hcomp

/-- **Unconditional `hRep` for Level-1 `underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence`**. -/
theorem directDGArrow_underSliceLeftRoof_hRep
    (x : directDGArrowQCat.obj _⦋0⦌) (Q : SSet.QCat.{1}) :
    IsJRepleteFiberwiseMarking
      (underSliceLeftRoofMarking directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x)
      (underSliceLeftRoofRightEval directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x)
      Q.obj := by
  rw [saturatedEdgeMarking_eq_factorization directDGArrowPostcomp]
  let A := directDGArrowQCat
  let ell := directDGArrowPostcomp
  let W := UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell
  have hpIso : QCatIsofibration (underSliceLeftRoofRightEval A W x) :=
    directDGArrow_saturated_underSliceLeftRoofRightEval_qcatIsofibration x
  have : SSet.InnerFibration (underSliceLeftRoofRightEval A W x) := hpIso.innerFibration
  have : SSet.Quasicategory (underSliceLeftRoof A W x) :=
    SSet.quasicategory_of_innerFibration (underSliceLeftRoofRightEval A W x)
  have hEqM : underSliceLeftRoofMarking A W x =
      pullbackEdgeMarkingAlong (underSliceLeftRoofRightEval A W x) W :=
    UnderSliceLeftRoofFactorization.underSliceLeftRoofMarking_eq_pullback_rightEval_of_twoOfThree A W
      directDGArrow_saturatedEdgeMarking_twoOfThree x
  have hRep : UnderSliceLeftRoofFactorization.EdgeMarkingArrowReplete (underSliceLeftRoofMarking A W x) := by
    rw [hEqM]
    exact edgeMarkingArrowReplete_pullback_dalc (underSliceLeftRoofRightEval A W x) W
      directDGArrow_saturatedEdgeMarking_arrowReplete
  exact isJRepleteFiberwiseMarking_of_qcatIsofibration_of_arrowReplete
    (E := ⟨underSliceLeftRoof A W x, inferInstance⟩) (B := A)
    (underSliceLeftRoofRightEval A W x) hpIso (underSliceLeftRoofMarking A W x) hRep Q

/-- **Level-1 saturated left Ore condition** from `DirectDGStrictCornerInputRelaxed`. -/
theorem directDGArrow_saturatedLeftOre_of_strictCornerRelaxed
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed) :
    ∀ {X Y Z : SSet.hoFunctor.obj directDGArrowQCat.obj}
      (f : X ⟶ Y) (w : X ⟶ Z),
      IsIso ((SSet.hoFunctor.map directDGArrowPostcomp.hom).toFunctor.map w) →
      ∃ (P : SSet.hoFunctor.obj directDGArrowQCat.obj)
        (w' : Y ⟶ P) (f' : Z ⟶ P),
        IsIso ((SSet.hoFunctor.map directDGArrowPostcomp.hom).toFunctor.map w') ∧
        f ≫ w' = w ≫ f' := by
  let _ := strict.hDirect.pushoutKanExtension
  intro X Y Z f w hw
  exact directDG_arrowPostcomp_saturatedLeftOre_of_pushoutKan
    (Bicategory.leftAdjoint
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)))
    (Bicategory.Adjunction.ofIsRightAdjoint
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)))
    strict.eUnit
    (DirectBridgeRelaxed.directDG_pushoutKanExtension_invertsMarkedEdges_relaxed strict) f w hw

/-- **Level-1 `hEssSurj` closure** for `directDGArrowPostcomp`. -/
theorem directDGArrow_underSliceLeftRoof_hEssSurj
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hArrowLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowQCatEdgeMarking directDGArrowPostcomp)
    (x : directDGArrowQCat.obj _⦋0⦌) :
    ∀ z : (underSliceLeftRoofPullback directDGArrowPostcomp x) _⦋0⦌,
      ∃ u : (underSliceLeftRoof directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x) _⦋0⦌,
        Nonempty ((SSet.hoFunctor.map
          (underSliceLeftRoofToRightPullback directDGArrowPostcomp
            (saturatedEdgeMarking directDGArrowPostcomp)
            (saturatedEdgeMarking_inverts directDGArrowPostcomp) x)).toFunctor.obj
          (SSet.Truncated.HomotopyCategory.mk u) ≅
          SSet.Truncated.HomotopyCategory.mk z) :=
  underSliceLeftRoof_hEssSurj_of_saturatedLeftOre
    directDGArrowPostcomp hArrowLoc
    (directDGArrow_saturatedLeftOre_of_strictCornerRelaxed strict) x

/-- **Level-1 `hOreLift` closure** for `directDGArrowPostcomp`. -/
theorem directDGArrow_underSliceLeftRoof_hOreLift
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (x : directDGArrowQCat.obj _⦋0⦌) :
    ∀ (u : (underSliceLeftRoof directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x) _⦋0⦌)
      (s : directDGArrowQCat.obj _⦋1⦌),
      directDGArrowQCat.obj.δ (1 : Fin 2) s =
        (underSliceLeftRoofRightEval directDGArrowQCat
          (saturatedEdgeMarking directDGArrowPostcomp) x).app (op ⦋0⦌) u →
      (saturatedEdgeMarking directDGArrowPostcomp).marked s →
      ∃ eLift : (underSliceLeftRoof directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x) _⦋1⦌,
        (underSliceLeftRoof directDGArrowQCat
          (saturatedEdgeMarking directDGArrowPostcomp) x).δ (1 : Fin 2) eLift = u ∧
        (underSliceLeftRoofRightEval directDGArrowQCat
          (saturatedEdgeMarking directDGArrowPostcomp) x).app (op ⦋1⦌) eLift = s :=
  fun u s hs _ ↦
    underSliceLeftRoof_hOreLift_of_saturatedLeftOre directDGArrowPostcomp
      (directDGArrow_saturatedLeftOre_of_strictCornerRelaxed strict) x u s hs

/-- **Level-1 under-slice `hSat` closure** from `strict`, `hArrowLoc`, and the 2 Level-1 leaves
(`hcoCart_under₁`, `hfib_under₁`); `hext₁` is discharged unconditionally from `hcoCart`
via `QCatRoofSourceMarkedHornExtensions`. -/
theorem directDGArrow_underSliceLeftRoof_hSat_of_leaves
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hArrowLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowQCatEdgeMarking directDGArrowPostcomp)
    (x : directDGArrowQCat.obj _⦋0⦌)
    (hcoCart :
      let p := underSliceLeftRoofRightEval directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x
      ∀ (e : directDGArrowQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGArrowQCat.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (underSliceLeftRoof directDGArrowQCat
            (saturatedEdgeMarking directDGArrowPostcomp) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (hfib : ∀ (b : directDGArrowQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x
      let p₂ := pullback.fst directDGArrowPostcomp.hom
        (underSliceLeftRoofRightEval directDGLocalizedArrowQCat
          (equivEdgeMarking directDGLocalizedArrowQCat.obj)
          (directDGArrowPostcomp.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGArrowPostcomp x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGLocalizedArrowQCat
              (directDGArrowPostcomp.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGArrowQCat
            (saturatedEdgeMarking directDGArrowPostcomp) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGArrowPostcomp
                (saturatedEdgeMarking directDGArrowPostcomp)
                (saturatedEdgeMarking_inverts directDGArrowPostcomp) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGArrowPostcomp
                  (saturatedEdgeMarking directDGArrowPostcomp)
                  (saturatedEdgeMarking_inverts directDGArrowPostcomp) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩)) :
    IsWLocalizationEquivalence
      (underSliceLeftRoofMarking directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x)
      (underSliceLeftRoofPullbackMarking directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp) x)
      (underSliceLeftRoofToRightPullback directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp)
        (saturatedEdgeMarking_inverts directDGArrowPostcomp) x)
      (underSliceLeftRoofToRightPullback_preservesMarking directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp)
        (saturatedEdgeMarking_inverts directDGArrowPostcomp) x) :=
  underSliceLeftRoofToRightPullback_saturated_isWLocalizationEquivalence
    directDGArrowPostcomp x
    (fun Q ↦ ⟨pStarProdProj_underSliceLeftRoofRightEval_innerFibration_of_coCartesianLifts
        directDGArrowPostcomp x hcoCart Q,
      pStarProdProj_underSliceLeftRoofPullback_innerFibration
        directDGArrowPostcomp x Q⟩)
    (directDGArrow_underSliceLeftRoof_hRep x)
    hfib
    (fun Q e y hy ↦ underSliceLeftRoofPullback_hcart_of_coCartesianLifts_and_hext2
      directDGArrowPostcomp x hcoCart Q e y hy
      (underSliceLeftRoofPullback_marked_rightHorn_ext
        directDGArrowPostcomp x Q e y hy))
    (directDGArrow_underSliceLeftRoof_hEssSurj strict hArrowLoc x)
    (directDGArrow_underSliceLeftRoof_hOreLift strict x)

/-- **Level-1 `hIterFirst` closure** from `strict`, `hVertSource`, and the 2 Level-1 leaves (`hcoCart`, `hfib`). -/
theorem directDG_iteratedSourceFirstMap_isWLocalizationEquivalence_of_leaves
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hcoCart : ∀ (x : directDGArrowQCat.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x
      ∀ (e : directDGArrowQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGArrowQCat.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (underSliceLeftRoof directDGArrowQCat
            (saturatedEdgeMarking directDGArrowPostcomp) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (hfib : ∀ (x b : directDGArrowQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x
      let p₂ := pullback.fst directDGArrowPostcomp.hom
        (underSliceLeftRoofRightEval directDGLocalizedArrowQCat
          (equivEdgeMarking directDGLocalizedArrowQCat.obj)
          (directDGArrowPostcomp.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGArrowPostcomp x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGLocalizedArrowQCat
              (directDGArrowPostcomp.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGArrowQCat
            (saturatedEdgeMarking directDGArrowPostcomp) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGArrowPostcomp
                (saturatedEdgeMarking directDGArrowPostcomp)
                (saturatedEdgeMarking_inverts directDGArrowPostcomp) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGArrowPostcomp
                  (saturatedEdgeMarking directDGArrowPostcomp)
                  (saturatedEdgeMarking_inverts directDGArrowPostcomp) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩)) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges)) := by
  have hArrowLoc : MappingQuasicategoryLocalizationProperty
      directDGArrowQCatEdgeMarking directDGArrowPostcomp :=
    DirectStabilityBridge.directDG_mappingLocalization_arrow_of_sourceVerticalLocalization
      hVertSource
  have hArrowRoof :=
    directDG_arrowPostcomp_leftRoofProperty_of_strictCornerRelaxed_and_vertSource
      strict hVertSource
  have hIterStrictVert :=
    directDG_iteratedStrictVert_of_arrowLoc_and_saturated_leftRoof
      hArrowLoc
      directDGArrow_verticalSource_hRep
      directDG_iteratedSourceVertical_hcoCart
      (fun x ↦ underSliceLeftRoofToRightPullback_isWLocalizationEquivalence_cast
        directDGArrowPostcomp
        (saturatedEdgeMarking directDGArrowPostcomp)
        (UnderSliceLeftRoofFactorization.saturatedEdgeMarking directDGArrowPostcomp)
        (saturatedEdgeMarking_eq_factorization directDGArrowPostcomp)
        (saturatedEdgeMarking_inverts directDGArrowPostcomp) _ x
        (directDGArrow_underSliceLeftRoof_hSat_of_leaves strict hArrowLoc x (hcoCart x) (hfib x)))
  exact directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical_and_arrowLeftRoof
    hIterStrictVert hArrowRoof

end Level1ArrowRoofAndIteratedVerticalClosures

/-! ## Section 4: Master End-to-End Packaging Theorem from Minimal Leaves -/

section MasterPackagingTheorem

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

open LeanLCAExactChallenge.Infinity.IteratedVerticalHypotheses

/-- **Master end-to-end packaging theorem**: constructs the full
`MetrizableLCABoundedDerivedInfinityCategory` directly from `DirectDGStrictCornerInputRelaxed`
and the exact minimal remaining leaf theorems:
- Level-0 under-slice (`hcoCart_under₀`, `hfib_under₀`),
- Level-0 over-slice (`hCart_over₀`, `hfib_over₀`),
- Level-1 under-slice on `directDGArrowPostcomp` (`hcoCart_under₁`, `hfib_under₁`). -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory_of_minimal_leaves
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hcoCart_under₀ : ∀ (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (hfib_under₀ : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (underSliceLeftRoofRightEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                  (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩))
    (hCart_over₀ : ∀ (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (overSliceRightRoof directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 0 u = v ∧
          IsCartesianEdge p u)
    (hfib_over₀ : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceRightRoofLeftEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (overSliceRightRoofLeftEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (overSliceRightRoofLeftEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
            (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                  (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩))
    (hcoCart_under₁ : ∀ (x : directDGArrowQCat.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x
      ∀ (e : directDGArrowQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = directDGArrowQCat.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧
          (underSliceLeftRoof directDGArrowQCat
            (saturatedEdgeMarking directDGArrowPostcomp) x).δ 1 u = v ∧
          IsCoCartesianEdge p u)
    (hfib_under₁ : ∀ (x b : directDGArrowQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGArrowQCat
        (saturatedEdgeMarking directDGArrowPostcomp) x
      let p₂ := pullback.fst directDGArrowPostcomp.hom
        (underSliceLeftRoofRightEval directDGLocalizedArrowQCat
          (equivEdgeMarking directDGLocalizedArrowQCat.obj)
          (directDGArrowPostcomp.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGArrowPostcomp x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGLocalizedArrowQCat
              (directDGArrowPostcomp.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGArrowQCat
            (saturatedEdgeMarking directDGArrowPostcomp) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGArrowPostcomp
                (saturatedEdgeMarking directDGArrowPostcomp)
                (saturatedEdgeMarking_inverts directDGArrowPostcomp) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGArrowPostcomp
                  (saturatedEdgeMarking directDGArrowPostcomp)
                  (saturatedEdgeMarking_inverts directDGArrowPostcomp) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩))
    : MetrizableLCABoundedDerivedInfinityCategory := by
  have hVertSource :=
    directDG_verticalSourceLocalization_of_roof_leaves hcoCart_under₀ hfib_under₀
  have hVertTarget :=
    directDG_verticalTargetLocalization_of_roof_leaves hCart_over₀ hfib_over₀
  have hPbFirst :=
    CornerFirstStageLocalization.directDG_pullbackCorner_firstMap_isWLocalizationEquivalence_of_verticalTarget
      hVertTarget
  have hPoFirst :=
    CornerFirstStageLocalization.directDG_pushoutCorner_firstMap_isWLocalizationEquivalence_of_verticalSource
      hVertSource
  have hIterFirst :=
    directDG_iteratedSourceFirstMap_isWLocalizationEquivalence_of_leaves
      strict hVertSource hcoCart_under₁ hfib_under₁
  exact DirectBridgeRelaxed.metrizableLCABoundedDerivedInfinityCategory_of_relaxed_components
    strict hVertSource hPbFirst hPoFirst hIterFirst

end MasterPackagingTheorem

end DirectArrowLocalizationClosure
end Infinity
end LeanLCAExactChallenge
