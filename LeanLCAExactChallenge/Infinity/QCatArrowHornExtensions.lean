/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatMarkedCartesianLifts
import LeanLCAExactChallenge.Infinity.QCatMarkedHornExtensions
import LeanLCAExactChallenge.Infinity.QCatLeftRoofRightPullbackEquiv
import LeanLCAExactChallenge.Infinity.EndpointFiberPosBoundaryLift
import LeanLCAExactChallenge.Infinity.LeftFibrationIsoLift
import LeanLCAExactChallenge.Infinity.MetrizableDGIteratedArrowLocalization

/-! # Unconditional Horn Extensions and Cartesian/coCartesian Lifts for `arrowCod` and `arrowDom`

This file proves the unconditional right-horn and left-horn extension hypotheses matching
`QCatMarkedCartesianLifts.hcart_unmarked_of_retraction_and_rightHorn_ext` and
`QCatMarkedCartesianLifts.hcoCart_unmarked_of_retraction_and_leftHorn_ext` for the arrow
endpoint projections `arrowCod = internalHomPrecomp (δ 0)` and
`arrowDom = internalHomPrecomp (δ 1)` on any quasicategory (and their pullbacks along any
morphism `ell : A ⟶ L`), thereby discharging the `hcart` and `hcoCart` obligations
unconditionally.

## Strategy

1. **Pointwise-Equivalence Homotopy Extension (`PointwiseEquivHomotopyExtension`)**:
   Given a monomorphism `j : H ⟶ E`, a quasicategory `Q`, a map `f : H ⟶ Q.obj`, a map
   `ρ : E ⟶ H`, and a homotopy `K : Δ[1] ⊗ H ⟶ Q.obj` between `f` and `j ≫ ρ ≫ f` whose
   evaluation at every vertex of `H` is an equivalence in `Q.obj`, the transpose
   `K' : H ⟶ (ihom Δ[1]).obj Q.obj` factors through `equivalenceEdgeInternalHom Q.obj`,
   and lifting `j` against `equivEdgeEval₀ Q.obj` (or `equivEdgeEval₁ Q.obj`) produces a
   strict extension `l : E ⟶ Q.obj` with `j ≫ l = f`.
2. **Fiber Conservativity**:
   For any quasicategory `X`, the fibers of `arrowCod` (resp. `arrowDom`) project to `X` by a
   right (resp. left) fibration, so any `1`-simplex in the fiber whose opposite endpoint is an
   equivalence in `X` is an equivalence in the fiber.
3. **`arrowCod` Right-Horn Extension & Unconditional `hcart`**:
   The directed deformation retraction `θ_cod : Δ[1] ⊗ Δ[n + 2] ⟶ Δ[n + 2]` sending `(1, n + 1)`
   to `n + 2` and fixing all other vertices lifts along `arrowCod` (via `Λ[2, 1] ↪ Δ[2]`
   inner-anodyne pushout-product relative to `d_{n+1}`) to a deformation retraction of
   `pullback g arrowCod` into `pullback (Λ[n+2, n+2].ι ≫ g) arrowCod` that is constant outside
   vertex `n + 1` and preserves `arrowDom` everywhere. Combining with the dom-preserving target
   fiber retraction yields `arrowCod_rightHorn_ext`, `arrowCodPullback_rightHorn_ext`,
   `arrowCodBaseChange_rightHorn_ext`, `arrowCod_hcart_unconditional`, and
   `directDG_iteratedTargetVertical_hcart`.
4. **`arrowDom` Left-Horn Extension & Unconditional `hcoCart`**:
   Exact dual via `θ_dom : Δ[1] ⊗ Δ[n + 2] ⟶ Δ[n + 2]` sending `(0, 1)` to `0`, yielding
   `arrowDom_leftHorn_ext`, `arrowDomPullback_leftHorn_ext`, `arrowDomBaseChange_leftHorn_ext`,
   `arrowDom_hcoCart_unconditional`, and `directDG_iteratedSourceVertical_hcoCart`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace ArrowHornExtensions

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed Opposite Simplicial
open scoped MonoidalCategory MonoidalClosed
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.MarkedHornExtensions
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.DirectStabilityBridge

/-! ## Section 1: Pointwise-Equivalence Homotopy Extension and Fiber Conservativity -/

section PointwiseEquivHomotopyExtension

private lemma curry_comp_internalHomEdgeEval₀ {H Q : SSet.{u}}
    (K : (Δ[1] : SSet.{u}) ⊗ H ⟶ Q) :
    MonoidalClosed.curry K ≫ internalHomEdgeEval₀ Q =
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫ K := by
  have h := MonoidalClosed.uncurry_curry K
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  exact congrArg (fun ψ ↦ ψ.app U
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, a)) h

private lemma curry_comp_internalHomEdgeEval₁ {H Q : SSet.{u}}
    (K : (Δ[1] : SSet.{u}) ⊗ H ⟶ Q) :
    MonoidalClosed.curry K ≫ internalHomEdgeEval₁ Q =
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫ K := by
  have h := MonoidalClosed.uncurry_curry K
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
  exact congrArg (fun ψ ↦ ψ.app U
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, a)) h

private lemma curry_mem_equivalenceEdgeInternalHom {H Q : SSet.{u}}
    (K : (Δ[1] : SSet.{u}) ⊗ H ⟶ Q)
    (hpt : ∀ z : H _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        (K.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)))) :
    SSet.Subcomplex.range (MonoidalClosed.curry K) ≤ equivalenceEdgeInternalHom Q := by
  rintro U _ ⟨x, rfl⟩ i
  let z : H _⦋0⦌ := H.map (SimplexCategory.const ⦋0⦌ U.unop i).op x
  have hnat : ((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
      ((MonoidalClosed.curry K).app U x) = (MonoidalClosed.curry K).app (op ⦋0⦌) z :=
    (NatTrans.naturality_apply (MonoidalClosed.curry K)
      (SimplexCategory.const ⦋0⦌ U.unop i).op x).symm
  change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
    (internalHomVertexMap (Δ[1] : SSet.{u}) Q _)))
  rw [hnat]
  have hval : SSet.yonedaEquiv
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q ((MonoidalClosed.curry K).app (op ⦋0⦌) z)) =
      K.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) := by
    have hu := MonoidalClosed.uncurry_curry K
    have hpt1 := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)) hu
    change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        ((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((MonoidalClosed.curry K).app (op ⦋0⦌) z)) = _
    rw [← NatTrans.naturality_apply (MonoidalClosed.curry K)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z]
    exact hpt1
  rw [hval]
  exact hpt z

/-- **Pointwise-equivalence homotopy extension (from retract)**:
if `j : H ⟶ E` is a monomorphism, `ρ : E ⟶ H`, `f : H ⟶ Q.obj`, and
`K : Δ[1] ⊗ H ⟶ Q.obj` is a homotopy from `j ≫ ρ ≫ f` (at `0`) to `f` (at `1`) whose
evaluation at every vertex of `H` is an equivalence in `Q.obj`, then `f` extends strictly along
`j` to `l : E ⟶ Q.obj`. -/
theorem exists_extension_of_pointwise_equiv_homotopy_from_retract
    {H E : SSet.{u}} (j : H ⟶ E) [Mono j] (Q : SSet.QCat.{u})
    (f : H ⟶ Q.obj) (ρ : E ⟶ H) (K : (Δ[1] : SSet.{u}) ⊗ H ⟶ Q.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫ K =
      j ≫ ρ ≫ f)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫ K = f)
    (hpt : ∀ z : H _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        (K.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)))) :
    ∃ l : E ⟶ Q.obj, j ≫ l = f := by
  have : SSet.Quasicategory Q.obj := Q.property
  let K_eq : H ⟶ (equivalenceEdgeInternalHom Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (MonoidalClosed.curry K) (curry_mem_equivalenceEdgeInternalHom K hpt)
  have hK0 : K_eq ≫ equivEdgeEval₀ Q.obj = j ≫ ρ ≫ f := by
    dsimp only [equivEdgeEval₀]
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, curry_comp_internalHomEdgeEval₀, h0]
  have hK1 : K_eq ≫ equivEdgeEval₁ Q.obj = f := by
    dsimp only [equivEdgeEval₁]
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, curry_comp_internalHomEdgeEval₁, h1]
  have : HasLiftingProperty j (equivEdgeEval₀ Q.obj) :=
    equivEdgeEval₀_mem_monomorphisms_rlp Q.obj j (MorphismProperty.monomorphisms.infer_property j)
  have hsq : CommSq K_eq j (equivEdgeEval₀ Q.obj) (ρ ≫ f) := ⟨hK0⟩
  refine ⟨hsq.lift ≫ equivEdgeEval₁ Q.obj, ?_⟩
  rw [← Category.assoc, hsq.fac_left, hK1]

/-- **Pointwise-equivalence homotopy extension (to retract)**:
dual direction of `exists_extension_of_pointwise_equiv_homotopy_from_retract`, where
`K : Δ[1] ⊗ H ⟶ Q.obj` runs from `f` (at `0`) to `j ≫ ρ ≫ f` (at `1`). -/
theorem exists_extension_of_pointwise_equiv_homotopy_to_retract
    {H E : SSet.{u}} (j : H ⟶ E) [Mono j] (Q : SSet.QCat.{u})
    (f : H ⟶ Q.obj) (ρ : E ⟶ H) (K : (Δ[1] : SSet.{u}) ⊗ H ⟶ Q.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫ K = f)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫ K =
      j ≫ ρ ≫ f)
    (hpt : ∀ z : H _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        (K.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)))) :
    ∃ l : E ⟶ Q.obj, j ≫ l = f := by
  have : SSet.Quasicategory Q.obj := Q.property
  let K_eq : H ⟶ (equivalenceEdgeInternalHom Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift (MonoidalClosed.curry K) (curry_mem_equivalenceEdgeInternalHom K hpt)
  have hK0 : K_eq ≫ equivEdgeEval₀ Q.obj = f := by
    dsimp only [equivEdgeEval₀]
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, curry_comp_internalHomEdgeEval₀, h0]
  have hK1 : K_eq ≫ equivEdgeEval₁ Q.obj = j ≫ ρ ≫ f := by
    dsimp only [equivEdgeEval₁]
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, curry_comp_internalHomEdgeEval₁, h1]
  have : HasLiftingProperty j (equivEdgeEval₁ Q.obj) :=
    equivEdgeEval₁_mem_monomorphisms_rlp Q.obj j (MorphismProperty.monomorphisms.infer_property j)
  have hsq : CommSq K_eq j (equivEdgeEval₁ Q.obj) (ρ ≫ f) := ⟨hK1⟩
  refine ⟨hsq.lift ≫ equivEdgeEval₀ Q.obj, ?_⟩
  rw [← Category.assoc, hsq.fac_left, hK0]

/-- Any degenerate `1`-simplex in a quasicategory is an equivalence edge. -/
theorem edgeIsEquivalence_of_degenerate {Q : SSet.{u}} [SSet.Quasicategory Q] (v : Q _⦋0⦌) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)) := by
  have hsrc : Q.δ (1 : Fin 2) (Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) = v := by
    change Q.map (SimplexCategory.δ (1 : Fin 2)).op
      (Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) = v
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
    have hc : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext a; fin_cases a; rfl
    rw [hc, op_id, CategoryTheory.Functor.map_id]; rfl
  have htgt : Q.δ (0 : Fin 2) (Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) = v := by
    change Q.map (SimplexCategory.δ (0 : Fin 2)).op
      (Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) = v
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
    have hc : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext a; fin_cases a; rfl
    rw [hc, op_id, CategoryTheory.Functor.map_id]; rfl
  have hid : SSet.Edge.mk' (Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) =
      SSet.Edge.castEndpoints hsrc htgt (SSet.Edge.id v) := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.mk'_edge]
    change Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v = Q.σ (0 : Fin 1) v
    have hc : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext a; fin_cases a <;> rfl
    exact congrArg (fun α ↦ Q.map α.op v) hc
  rw [hid]
  exact (edgeIsEquivalence_id v).castEndpoints hsrc htgt

/-- **Conservativity of right fibrations**: an edge in the total space of a right fibration
over a quasicategory is an equivalence as soon as its image in the base is an equivalence. -/
theorem rightFibration_edgeIsEquivalence_of_map
    {X Y : SSet.{u}} (p : X ⟶ Y) [RightFibration p] [SSet.Quasicategory Y]
    {x y : X _⦋0⦌} (e : SSet.Edge x y) (he : EdgeIsEquivalence (e.map p)) :
    EdgeIsEquivalence e := by
  have : LeftFibration (SSet.opFunctor.map p) := (rightFibration_iff_leftFibration_op p).1 inferInstance
  have : SSet.Quasicategory Y.op := inferInstance
  have : SSet.Quasicategory X.op := SSet.quasicategory_of_innerFibration (SSet.opFunctor.map p)
  have he_op : EdgeIsEquivalence ((edgeOp e).map (SSet.opFunctor.map p)) := by
    have hmap : (edgeOp e).map (SSet.opFunctor.map p) = edgeOp (e.map p) := by
      apply SSet.Edge.ext; rfl
    rw [hmap]
    exact he.op
  have hres_op : EdgeIsEquivalence (edgeOp e) :=
    LeftFibration.edgeIsEquivalence_of_map (SSet.opFunctor.map p) (edgeOp e) he_op
  have hres_op2 : EdgeIsEquivalence (edgeOp (edgeOp e)) := hres_op.op
  have hmap_back : EdgeIsEquivalence
      ((edgeOp (edgeOp e)).map (SSet.opFunctorCompOpFunctorIso.app X).hom) :=
    hres_op2.map (SSet.opFunctorCompOpFunctorIso.app X).hom
  have heq : SSet.Edge.castEndpoints (by rfl) (by rfl)
      ((edgeOp (edgeOp e)).map (SSet.opFunctorCompOpFunctorIso.app X).hom) = e := by
    apply SSet.Edge.ext; rfl
  exact heq ▸ hmap_back.castEndpoints (by rfl) (by rfl)

private lemma arrowCod_comp_ihomDeltaZeroIso (X : SSet.{u}) :
    internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X ≫
      (ihomDeltaZeroIso X).hom = internalHomEdgeEval₁ X := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  have hpre := MonoidalClosed.uncurry_pre
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X
  rw [MonoidalClosed.uncurry_eq] at hpre
  have hpt := congrArg (fun ψ ↦ ψ.app U (SSet.stdSimplex.const 0 0 U, f)) hpre
  refine hpt.trans ?_
  change ((ihom.ev (Δ[1] : SSet.{u})).app X).app U
      ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), f) =
    ((ihom.ev (Δ[1] : SSet.{u})).app X).app U
      (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, f)
  refine congrArg (((ihom.ev (Δ[1] : SSet.{u})).app X).app U) (Prod.ext ?_ rfl)
  apply SSet.stdSimplex.ext; intro a; rfl

private lemma arrowDom_comp_ihomDeltaZeroIso (X : SSet.{u}) :
    internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X ≫
      (ihomDeltaZeroIso X).hom = internalHomEdgeEval₀ X := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  have hpre := MonoidalClosed.uncurry_pre
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X
  rw [MonoidalClosed.uncurry_eq] at hpre
  have hpt := congrArg (fun ψ ↦ ψ.app U (SSet.stdSimplex.const 0 0 U, f)) hpre
  refine hpt.trans ?_
  change ((ihom.ev (Δ[1] : SSet.{u})).app X).app U
      ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), f) =
    ((ihom.ev (Δ[1] : SSet.{u})).app X).app U
      (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit, f)
  refine congrArg (((ihom.ev (Δ[1] : SSet.{u})).app X).app U) (Prod.ext ?_ rfl)
  apply SSet.stdSimplex.ext; intro a; rfl

/-- **Conservativity of the `arrowCod` target fiber**: a `1`-simplex in
`pullback (yonedaEquiv.symm b) (internalHomPrecomp (δ 0) X.obj)` whose `arrowDom` image is an
equivalence in `(ihom Δ[0]).obj X.obj` is an equivalence in the fiber. -/
theorem arrowCodFiber_edgeIsEquivalence_of_dom (X : SSet.QCat.{u})
    (b : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋0⦌)
    (w : (pullback (SSet.yonedaEquiv.symm b)
      (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)) _⦋1⦌)
    (hdom : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd _ _ ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
        (op ⦋1⦌) w))) :
    EdgeIsEquivalence (SSet.Edge.mk' w) := by
  have : SSet.Quasicategory X.obj := X.property
  let x : X.obj _⦋0⦌ := (ihomDeltaZeroIso X.obj).hom.app (op ⦋0⦌) b
  have hcod_eq := arrowCod_comp_ihomDeltaZeroIso X.obj
  have hdom_eq := arrowDom_comp_ihomDeltaZeroIso X.obj
  have hb_eq : SSet.yonedaEquiv.symm b ≫ (ihomDeltaZeroIso X.obj).hom =
      endpointVertex X.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change x = X.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
    have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext a; fin_cases a; rfl
    rw [hc, op_id, CategoryTheory.Functor.map_id]; rfl
  let eFib : pullback (SSet.yonedaEquiv.symm b)
      (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ≅
      edgeTargetFiber X.obj x :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        rw [← hcod_eq, ← Category.assoc, ← pullback.condition, Category.assoc, hb_eq]
        )
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        apply (cancel_mono (ihomDeltaZeroIso X.obj).hom).1
        rw [Category.assoc, Category.assoc, hb_eq, hcod_eq]
        exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have : RightFibration (edgeTargetFiberSource X.obj x) :=
    edgeTargetFiberSource_rightFibration X.obj x
  have hcomp : eFib.hom ≫ edgeTargetFiberSource X.obj x =
      pullback.snd _ _ ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj ≫
        (ihomDeltaZeroIso X.obj).hom := by
    dsimp only [eFib, edgeTargetFiberSource, edgeTargetFiberToHom]
    rw [← Category.assoc, pullback.lift_snd, hdom_eq]
  have he_src : EdgeIsEquivalence
      (((SSet.Edge.mk' w).map eFib.hom).map (edgeTargetFiberSource X.obj x)) := by
    have h1 := hdom.map (ihomDeltaZeroIso X.obj).hom
    have hs : (ihomDeltaZeroIso X.obj).hom.app (op ⦋0⦌)
        (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2)
          ((pullback.snd _ _ ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app
            (op ⦋1⦌) w)) =
        (edgeTargetFiberSource X.obj x).app (op ⦋0⦌)
          (eFib.hom.app (op ⦋0⦌)
            ((pullback (SSet.yonedaEquiv.symm b)
              (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj)).δ (1 : Fin 2) w)) := by
      have hnat := NatTrans.naturality_apply (pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj) (SimplexCategory.δ (1 : Fin 2)).op w
      rw [show (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2)) _ = _ from hnat.symm]
      exact (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌)
        ((pullback (SSet.yonedaEquiv.symm b)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj)).δ (1 : Fin 2) w)) hcomp).symm
    have ht : (ihomDeltaZeroIso X.obj).hom.app (op ⦋0⦌)
        (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2)
          ((pullback.snd _ _ ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app
            (op ⦋1⦌) w)) =
        (edgeTargetFiberSource X.obj x).app (op ⦋0⦌)
          (eFib.hom.app (op ⦋0⦌)
            ((pullback (SSet.yonedaEquiv.symm b)
              (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj)).δ (0 : Fin 2) w)) := by
      have hnat := NatTrans.naturality_apply (pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj) (SimplexCategory.δ (0 : Fin 2)).op w
      rw [show (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2)) _ = _ from hnat.symm]
      exact (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌)
        ((pullback (SSet.yonedaEquiv.symm b)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj)).δ (0 : Fin 2) w)) hcomp).symm
    have heq : SSet.Edge.castEndpoints hs.symm ht.symm
        ((SSet.Edge.mk' ((pullback.snd _ _ ≫
          internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌) w)).map
          (ihomDeltaZeroIso X.obj).hom) =
        ((SSet.Edge.mk' w).map eFib.hom).map (edgeTargetFiberSource X.obj x) := by
      apply SSet.Edge.ext
      simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge]
      exact (congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) w) hcomp).symm
    exact heq ▸ h1.castEndpoints hs.symm ht.symm
  have he_fib : EdgeIsEquivalence ((SSet.Edge.mk' w).map eFib.hom) :=
    rightFibration_edgeIsEquivalence_of_map (edgeTargetFiberSource X.obj x) _ he_src
  have he_back := he_fib.map eFib.inv
  have heq : SSet.Edge.castEndpoints
      (by
        symm; change (eFib.hom ≫ eFib.inv).app (op ⦋0⦌) _ = _
        rw [eFib.hom_inv_id]; rfl)
      (by
        symm; change (eFib.hom ≫ eFib.inv).app (op ⦋0⦌) _ = _
        rw [eFib.hom_inv_id]; rfl)
      (((SSet.Edge.mk' w).map eFib.hom).map eFib.inv) = SSet.Edge.mk' w := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge]
    change (eFib.hom ≫ eFib.inv).app (op ⦋1⦌) w = w
    rw [eFib.hom_inv_id]; rfl
  exact heq ▸ he_back.castEndpoints _ _

/-- **Conservativity of the `arrowDom` source fiber**: a `1`-simplex in
`pullback (yonedaEquiv.symm a) (internalHomPrecomp (δ 1) X.obj)` whose `arrowCod` image is an
equivalence in `(ihom Δ[0]).obj X.obj` is an equivalence in the fiber. -/
theorem arrowDomFiber_edgeIsEquivalence_of_cod (X : SSet.QCat.{u})
    (a : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋0⦌)
    (w : (pullback (SSet.yonedaEquiv.symm a)
      (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)) _⦋1⦌)
    (hcod : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd _ _ ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
        (op ⦋1⦌) w))) :
    EdgeIsEquivalence (SSet.Edge.mk' w) := by
  have : SSet.Quasicategory X.obj := X.property
  let x : X.obj _⦋0⦌ := (ihomDeltaZeroIso X.obj).hom.app (op ⦋0⦌) a
  have hcod_eq := arrowCod_comp_ihomDeltaZeroIso X.obj
  have hdom_eq := arrowDom_comp_ihomDeltaZeroIso X.obj
  have ha_eq : SSet.yonedaEquiv.symm a ≫ (ihomDeltaZeroIso X.obj).hom =
      endpointVertex X.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change x = X.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
    have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext a; fin_cases a; rfl
    rw [hc, op_id, CategoryTheory.Functor.map_id]; rfl
  let eFib : pullback (SSet.yonedaEquiv.symm a)
      (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ≅
      edgeSourceFiber X.obj x :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        rw [← hdom_eq, ← Category.assoc, ← pullback.condition, Category.assoc, ha_eq]
        )
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        apply (cancel_mono (ihomDeltaZeroIso X.obj).hom).1
        rw [Category.assoc, Category.assoc, ha_eq, hdom_eq]
        exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hcomp : eFib.hom ≫ edgeSourceFiberTarget X.obj x =
      pullback.snd _ _ ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj ≫
        (ihomDeltaZeroIso X.obj).hom := by
    dsimp only [eFib, edgeSourceFiberTarget, edgeSourceFiberToHom]
    rw [← Category.assoc, pullback.lift_snd, hcod_eq]
  have he_tgt : EdgeIsEquivalence
      (((SSet.Edge.mk' w).map eFib.hom).map (edgeSourceFiberTarget X.obj x)) := by
    have h1 := hcod.map (ihomDeltaZeroIso X.obj).hom
    have hs : (ihomDeltaZeroIso X.obj).hom.app (op ⦋0⦌)
        (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2)
          ((pullback.snd _ _ ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app
            (op ⦋1⦌) w)) =
        (edgeSourceFiberTarget X.obj x).app (op ⦋0⦌)
          (eFib.hom.app (op ⦋0⦌)
            ((pullback (SSet.yonedaEquiv.symm a)
              (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj)).δ (1 : Fin 2) w)) := by
      have hnat := NatTrans.naturality_apply (pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj) (SimplexCategory.δ (1 : Fin 2)).op w
      rw [show (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2)) _ = _ from hnat.symm]
      exact (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌)
        ((pullback (SSet.yonedaEquiv.symm a)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj)).δ (1 : Fin 2) w)) hcomp).symm
    have ht : (ihomDeltaZeroIso X.obj).hom.app (op ⦋0⦌)
        (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2)
          ((pullback.snd _ _ ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app
            (op ⦋1⦌) w)) =
        (edgeSourceFiberTarget X.obj x).app (op ⦋0⦌)
          (eFib.hom.app (op ⦋0⦌)
            ((pullback (SSet.yonedaEquiv.symm a)
              (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj)).δ (0 : Fin 2) w)) := by
      have hnat := NatTrans.naturality_apply (pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj) (SimplexCategory.δ (0 : Fin 2)).op w
      rw [show (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2)) _ = _ from hnat.symm]
      exact (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌)
        ((pullback (SSet.yonedaEquiv.symm a)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj)).δ (0 : Fin 2) w)) hcomp).symm
    have heq : SSet.Edge.castEndpoints hs.symm ht.symm
        ((SSet.Edge.mk' ((pullback.snd _ _ ≫
          internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app (op ⦋1⦌) w)).map
          (ihomDeltaZeroIso X.obj).hom) =
        ((SSet.Edge.mk' w).map eFib.hom).map (edgeSourceFiberTarget X.obj x) := by
      apply SSet.Edge.ext
      simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge]
      exact (congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) w) hcomp).symm
    exact heq ▸ h1.castEndpoints hs.symm ht.symm
  have he_fib : EdgeIsEquivalence ((SSet.Edge.mk' w).map eFib.hom) :=
    LeftFibration.edgeIsEquivalence_of_map (edgeSourceFiberTarget X.obj x) _ he_tgt
  have he_back := he_fib.map eFib.inv
  have heq : SSet.Edge.castEndpoints
      (by
        symm; change (eFib.hom ≫ eFib.inv).app (op ⦋0⦌) _ = _
        rw [eFib.hom_inv_id]; rfl)
      (by
        symm; change (eFib.hom ≫ eFib.inv).app (op ⦋0⦌) _ = _
        rw [eFib.hom_inv_id]; rfl)
      (((SSet.Edge.mk' w).map eFib.hom).map eFib.inv) = SSet.Edge.mk' w := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge]
    change (eFib.hom ≫ eFib.inv).app (op ⦋1⦌) w = w
    rw [eFib.hom_inv_id]; rfl
  exact heq ▸ he_back.castEndpoints _ _

end PointwiseEquivHomotopyExtension

/-! ## Section 2: `arrowCod` (`δ 0`) Right-Horn Extension and Unconditional `hcart` -/

section ArrowCodRightHornExtension

private lemma mem_horn_two_one_iff {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U) :
    α ∈ (SSet.horn.{u} 2 (1 : Fin 3)).obj U ↔
      (∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1) ∨
      (∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val) := by
  rw [SSet.mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨i, hi, hnot⟩
    fin_cases i
    · right; intro j
      have hne : SSet.stdSimplex.objEquiv α j ≠ (0 : Fin 3) := fun h ↦ hnot ⟨j, h⟩
      have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
      have : (SSet.stdSimplex.objEquiv α j).val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      omega
    · exact absurd rfl hi
    · left; intro j
      have hne : SSet.stdSimplex.objEquiv α j ≠ (2 : Fin 3) := fun h ↦ hnot ⟨j, h⟩
      have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
      have : (SSet.stdSimplex.objEquiv α j).val ≠ 2 := fun hv ↦ hne (Fin.ext hv)
      omega
  · rintro (hle | hge)
    · refine ⟨(2 : Fin 3), by decide, ?_⟩
      rintro ⟨j, hj⟩
      have := hle j
      have hv : (SSet.stdSimplex.objEquiv α j).val = 2 := congrArg Fin.val hj
      omega
    · refine ⟨(0 : Fin 3), by decide, ?_⟩
      rintro ⟨j, hj⟩
      have := hge j
      have hv : (SSet.stdSimplex.objEquiv α j).val = 0 := congrArg Fin.val hj
      omega

private def hornTwoOneLeOne {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
    (hle : ∀ j : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α j).val ≤ 1) :
    (Δ[1] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun j ↦ ⟨(SSet.stdSimplex.objEquiv α j).val, by
        have := hle j; show (SSet.stdSimplex.objEquiv α j).val < 2; omega⟩,
      fun j₁ j₂ h ↦ (SSet.stdSimplex.objEquiv α).toOrderHom.monotone h⟩)

private def hornTwoOneGeOne {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
    (_hge : ∀ j : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α j).val) :
    (Δ[1] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun j ↦ ⟨(SSet.stdSimplex.objEquiv α j).val - 1, by
        have hlt : (SSet.stdSimplex.objEquiv α j).val < 3 := (SSet.stdSimplex.objEquiv α j).isLt
        show (SSet.stdSimplex.objEquiv α j).val - 1 < 2; omega⟩,
      fun j₁ j₂ h ↦ Nat.sub_le_sub_right
        ((SSet.stdSimplex.objEquiv α).toOrderHom.monotone h) 1⟩)

private lemma hornTwoOneLeOne_of_ge {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
    (hle : ∀ j, (SSet.stdSimplex.objEquiv α j).val ≤ 1)
    (hge : ∀ j, 1 ≤ (SSet.stdSimplex.objEquiv α j).val) :
    hornTwoOneLeOne α hle =
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U) := by
  apply SSet.stdSimplex.ext; intro j; apply Fin.ext
  have h1 := hle j; have h2 := hge j
  change (SSet.stdSimplex.objEquiv α j).val = 1
  omega

private lemma hornTwoOneGeOne_of_le {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
    (hle : ∀ j, (SSet.stdSimplex.objEquiv α j).val ≤ 1)
    (hge : ∀ j, 1 ≤ (SSet.stdSimplex.objEquiv α j).val) :
    hornTwoOneGeOne α hge =
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U) := by
  apply SSet.stdSimplex.ext; intro j; apply Fin.ext
  have h1 := hle j; have h2 := hge j
  change (SSet.stdSimplex.objEquiv α j).val - 1 = 0
  omega

/-- Directed deformation retraction `θ_cod : Δ[1] ⊗ Δ[n + 2] ⟶ Δ[n + 2]` sending `(1, n + 1)`
to `n + 2` and fixing all other vertices. -/
private def thetaCod (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦
          if (SSet.stdSimplex.objEquiv p.1 a).val = 1 ∧
              (SSet.stdSimplex.objEquiv p.2 a).val = n + 1
          then Fin.last (n + 2)
          else SSet.stdSimplex.objEquiv p.2 a,
        fun a b hab ↦ by
          have hs : (SSet.stdSimplex.objEquiv p.1 a).val ≤ (SSet.stdSimplex.objEquiv p.1 b).val :=
            (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
          have ht : (SSet.stdSimplex.objEquiv p.2 a).val ≤ (SSet.stdSimplex.objEquiv p.2 b).val :=
            (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
          have hs_lt : (SSet.stdSimplex.objEquiv p.1 b).val < 2 := (SSet.stdSimplex.objEquiv p.1 b).isLt
          have ht_lt : (SSet.stdSimplex.objEquiv p.2 b).val < n + 3 := (SSet.stdSimplex.objEquiv p.2 b).isLt
          by_cases ha : (SSet.stdSimplex.objEquiv p.1 a).val = 1 ∧
              (SSet.stdSimplex.objEquiv p.2 a).val = n + 1
          · by_cases hb : (SSet.stdSimplex.objEquiv p.1 b).val = 1 ∧
                (SSet.stdSimplex.objEquiv p.2 b).val = n + 1
            · simp only [ha, hb, and_self, ↓reduceIte]; exact le_rfl
            · simp only [ha, hb, and_self, ↓reduceIte]
              change n + 2 ≤ (SSet.stdSimplex.objEquiv p.2 b).val
              have hs1 : (SSet.stdSimplex.objEquiv p.1 b).val = 1 := by omega
              have htne : (SSet.stdSimplex.objEquiv p.2 b).val ≠ n + 1 := fun h ↦ hb ⟨hs1, h⟩
              omega
          · by_cases hb : (SSet.stdSimplex.objEquiv p.1 b).val = 1 ∧
                (SSet.stdSimplex.objEquiv p.2 b).val = n + 1
            · simp only [ha, hb, and_self, ↓reduceIte]
              exact Fin.le_last _
            · simp only [ha, hb, ↓reduceIte]; exact ht⟩)
  naturality {_U _V} φ := by
    apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
    apply SSet.stdSimplex.ext; intro a; rfl

private lemma thetaCod_at_zero (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (t : (Δ[n + 2] : SSet.{u}).obj U) :
    (thetaCod n).app U
      ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), t) = t := by
  apply SSet.stdSimplex.ext; intro a; apply Fin.ext
  let s0 : (Δ[1] : SSet.{u}).obj U :=
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
      (SSet.stdSimplex.const 0 0 U)
  have h0 : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
  change (if (SSet.stdSimplex.objEquiv s0 a).val = 1 ∧ (SSet.stdSimplex.objEquiv t a).val = n + 1
    then Fin.last (n + 2) else SSet.stdSimplex.objEquiv t a).val = (SSet.stdSimplex.objEquiv t a).val
  rw [h0]; simp

private lemma thetaCod_at_one_mem_horn (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (t : (Δ[n + 2] : SSet.{u}).obj U) :
    (thetaCod n).app U
      ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), t) ∈
      (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U := by
  rw [SSet.mem_horn_iff_notMem_range]
  refine ⟨⟨n + 1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
  rintro ⟨a, ha⟩
  have hv := congrArg Fin.val ha
  let s1 : (Δ[1] : SSet.{u}).obj U :=
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
      (SSet.stdSimplex.const 0 0 U)
  have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
  change (if (SSet.stdSimplex.objEquiv s1 a).val = 1 ∧ (SSet.stdSimplex.objEquiv t a).val = n + 1
    then Fin.last (n + 2) else SSet.stdSimplex.objEquiv t a).val = n + 1 at hv
  rw [h1] at hv
  by_cases ht : (SSet.stdSimplex.objEquiv t a).val = n + 1
  · simp [ht] at hv
  · simp [ht] at hv

private lemma thetaCod_mem_horn_of_mem (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj U) (t : (Δ[n + 2] : SSet.{u}).obj U)
    (ht : t ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U) :
    (thetaCod n).app U (s, t) ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U := by
  rw [SSet.mem_horn_iff_notMem_range] at ht ⊢
  rcases ht with ⟨j, hjne, hnot⟩
  refine ⟨j, hjne, ?_⟩
  rintro ⟨a, ha⟩
  have hv := congrArg Fin.val ha
  change (if (SSet.stdSimplex.objEquiv s a).val = 1 ∧ (SSet.stdSimplex.objEquiv t a).val = n + 1
    then Fin.last (n + 2) else SSet.stdSimplex.objEquiv t a).val = j.val at hv
  by_cases hcond : (SSet.stdSimplex.objEquiv s a).val = 1 ∧
      (SSet.stdSimplex.objEquiv t a).val = n + 1
  · simp only [hcond, and_self, ↓reduceIte] at hv
    exact hjne (Fin.ext hv.symm)
  · simp only [hcond, ↓reduceIte] at hv
    exact hnot ⟨a, Fin.ext hv⟩

private lemma thetaCod_of_ne_nSucc (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj U) (t : (Δ[n + 2] : SSet.{u}).obj U)
    (hne : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv t a).val ≠ n + 1) :
    (thetaCod n).app U (s, t) = t := by
  apply SSet.stdSimplex.ext; intro a; apply Fin.ext
  change (if (SSet.stdSimplex.objEquiv s a).val = 1 ∧ (SSet.stdSimplex.objEquiv t a).val = n + 1
    then Fin.last (n + 2) else SSet.stdSimplex.objEquiv t a).val = (SSet.stdSimplex.objEquiv t a).val
  simp [hne a]

/-- Monotone collapse `mCod : Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(0, 0), (1, 0) ↦ 0`, `(0, 1) ↦ 1`,
`(1, 1) ↦ 2`. -/
private def mCod :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦
          if (SSet.stdSimplex.objEquiv p.2 a).val = 0 then (0 : Fin 3)
          else if (SSet.stdSimplex.objEquiv p.1 a).val = 0 then (1 : Fin 3)
          else (2 : Fin 3),
        fun a b hab ↦ by
          have hs : (SSet.stdSimplex.objEquiv p.1 a).val ≤ (SSet.stdSimplex.objEquiv p.1 b).val :=
            (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
          have ht : (SSet.stdSimplex.objEquiv p.2 a).val ≤ (SSet.stdSimplex.objEquiv p.2 b).val :=
            (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
          by_cases hta : (SSet.stdSimplex.objEquiv p.2 a).val = 0
          · simp only [hta, ↓reduceIte]; exact Fin.zero_le _
          · have htb : (SSet.stdSimplex.objEquiv p.2 b).val ≠ 0 := by omega
            simp only [hta, htb, ↓reduceIte]
            by_cases hsa : (SSet.stdSimplex.objEquiv p.1 a).val = 0
            · simp only [hsa, ↓reduceIte]
              by_cases hsb : (SSet.stdSimplex.objEquiv p.1 b).val = 0
              · simp only [hsb, ↓reduceIte]; exact le_rfl
              · simp only [hsb, ↓reduceIte]; decide
            · have hsb : (SSet.stdSimplex.objEquiv p.1 b).val ≠ 0 := by omega
              simp only [hsa, hsb, ↓reduceIte]; exact le_rfl⟩)
  naturality {_U _V} φ := by
    apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
    apply SSet.stdSimplex.ext; intro a; rfl

private lemma mCod_comp_sigma1 :
    mCod.{u} ≫ SSet.stdSimplex.σ (1 : Fin 2) = CartesianMonoidalCategory.snd _ _ := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
  apply SSet.stdSimplex.ext; intro a; apply Fin.ext
  have ht_lt : (SSet.stdSimplex.objEquiv t a).val < 2 := (SSet.stdSimplex.objEquiv t a).isLt
  change (SimplexCategory.σ (1 : Fin 2)
    (if (SSet.stdSimplex.objEquiv t a).val = 0 then (0 : Fin 3)
     else if (SSet.stdSimplex.objEquiv s a).val = 0 then (1 : Fin 3) else (2 : Fin 3))).val =
    (SSet.stdSimplex.objEquiv t a).val
  by_cases ht0 : (SSet.stdSimplex.objEquiv t a).val = 0
  · simp only [ht0, ↓reduceIte]; rfl
  · simp only [ht0, ↓reduceIte]
    by_cases hs0 : (SSet.stdSimplex.objEquiv s a).val = 0
    · simp only [hs0, ↓reduceIte]; change 1 = (SSet.stdSimplex.objEquiv t a).val; omega
    · simp only [hs0, ↓reduceIte]; change 1 = (SSet.stdSimplex.objEquiv t a).val; omega

/-- Helper: `SimplexCategory.σ 1` fixes `v ≤ 1` and collapses `v ≥ 1` to `1`. -/
private lemma simplexSigma1_val_of_le_one (v : Fin 3) (hv : v.val ≤ 1) :
    (SimplexCategory.σ (1 : Fin 2) v).val = v.val := by
  fin_cases v <;> simp at hv ⊢ <;> rfl

private lemma simplexSigma1_val_of_ge_one (v : Fin 3) (hv : 1 ≤ v.val) :
    (SimplexCategory.σ (1 : Fin 2) v).val = 1 := by
  fin_cases v <;> simp at hv ⊢ <;> rfl

private def arrowCodSConst (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    SSet.Subcomplex (pullback g (internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)) where
  obj U := { x |
    ∀ a : Fin (U.unop.len + 1),
      (SSet.stdSimplex.objEquiv ((pullback.fst g _).app U x) a).val ≠ n + 1 }
  map {_U _V} φ x hx a := by
    have hnat : (pullback.fst g _).app _V ((pullback g _).map φ x) =
        (Δ[n + 2] : SSet.{u}).map φ ((pullback.fst g _).app _U x) :=
      NatTrans.naturality_apply (pullback.fst g _) φ x
    change (SSet.stdSimplex.objEquiv (((pullback.fst g _).app _) ((pullback g _).map φ x)) a).val ≠ n + 1
    rw [hnat]
    exact hx (φ.unop.toOrderHom a)

private lemma arrowCod_pullback_exists_phi (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let S_const := arrowCodSConst X n g
    let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
      ((Δ[1] : SSet.{u}) ◁ pullback.snd g p) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X.obj
    let ev0 : (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj ⟶ X.obj :=
      (ihom.ev (Δ[0] : SSet.{u})).app X.obj
    ∃ Φ : (Δ[2] : SSet.{u}) ⊗ E ⟶ X.obj,
      ((Δ[2] : SSet.{u}) ◁ S_const.ι) ≫ Φ =
        (SSet.stdSimplex.σ (1 : Fin 2) ▷ (S_const : SSet.{u})) ≫
          ((Δ[1] : SSet.{u}) ◁ S_const.ι) ≫ evE ∧
      (∀ {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
          (hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1) (x : E.obj U),
        Φ.app U (α, x) = evE.app U (hornTwoOneLeOne α hle, x)) ∧
      (∀ {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
          (hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val) (x : E.obj U),
        Φ.app U (α, x) = ev0.app U (SSet.stdSimplex.const 0 0 U,
          g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x)))) := by
  dsimp only
  have : SSet.Quasicategory X.obj := X.property
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let S_const := arrowCodSConst X n g
  let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
    ((Δ[1] : SSet.{u}) ◁ pullback.snd g p) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X.obj
  let ev0 : (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj ⟶ X.obj :=
    (ihom.ev (Δ[0] : SSet.{u})).app X.obj
  have hcompat : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      evE.app U
        ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U), x) =
      ev0.app U
        (SSet.stdSimplex.const 0 0 U,
          g.app U ((pullback.fst g p).app U x)) := by
    intro U x
    have hpre := MonoidalClosed.uncurry_pre
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    rw [MonoidalClosed.uncurry_eq] at hpre
    have hpt : ((ihom.ev (Δ[0] : SSet.{u})).app X.obj).app U
        (SSet.stdSimplex.const 0 0 U, p.app U ((pullback.snd g p).app U x)) =
      ((ihom.ev (Δ[1] : SSet.{u})).app X.obj).app U
        ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U), (pullback.snd g p).app U x) :=
      congrArg (fun ψ ↦ ψ.app U (SSet.stdSimplex.const 0 0 U, (pullback.snd g p).app U x)) hpre
    have hpb := congrArg (fun ψ ↦ ψ.app U x) (pullback.condition (f := g) (g := p))
    exact hpt.symm.trans (congrArg (fun b ↦ ((ihom.ev (Δ[0] : SSet.{u})).app X.obj).app U
      (SSet.stdSimplex.const 0 0 U, b)) hpb.symm)
  -- Build `hornMap : Λ[2, 1] ⊗ E ⟶ X.obj`.
  let hornMap : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E ⟶ X.obj :=
    { app := fun U ↦ TypeCat.ofHom fun ⟨⟨α, hα⟩, x⟩ ↦
        if hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1 then
          evE.app U (hornTwoOneLeOne α hle, x)
        else
          have hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val :=
            ((mem_horn_two_one_iff α).1 hα).resolve_left hle
          ev0.app U
            (SSet.stdSimplex.const 0 0 U,
              g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x)))
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, x⟩
        by_cases hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1
        · have hle' : ∀ b : Fin (V.unop.len + 1),
              (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val ≤ 1 :=
            fun b ↦ hle (φ.unop.toOrderHom b)
          change (if h : _ then evE.app V (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) h, E.map φ x) else _) =
            X.obj.map φ (if h : _ then evE.app U (hornTwoOneLeOne α h, x) else _)
          rw [dite_eq_left_of_eq_true (eq_true hle'), dite_eq_left_of_eq_true (eq_true hle)]
          exact NatTrans.naturality_apply evE φ ((hornTwoOneLeOne α hle, x) : ((Δ[1] : SSet.{u}) ⊗ E).obj U)
        · have hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val :=
            ((mem_horn_two_one_iff α).1 hα).resolve_left hle
          have hge' : ∀ b : Fin (V.unop.len + 1),
              1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val :=
            fun b ↦ hge (φ.unop.toOrderHom b)
          by_cases hle' : ∀ b : Fin (V.unop.len + 1),
              (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val ≤ 1
          · change (if h : _ then evE.app V (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) h, E.map φ x) else _) =
              X.obj.map φ (if h : _ then _ else ev0.app U _)
            rw [dite_eq_left_of_eq_true (eq_true hle'), dite_eq_right_of_eq_false (eq_false hle)]
            have hnat_ev0 := NatTrans.naturality_apply ev0 φ
              ((SSet.stdSimplex.const 0 0 U,
                g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x))) :
                ((Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj).obj U)
            have hnat_g := NatTrans.naturality_apply g φ
              ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x))
            have hnat_th := NatTrans.naturality_apply (thetaCod n) φ
              ((hornTwoOneGeOne α hge, (pullback.fst g p).app U x) : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj U)
            have hnat_fst := NatTrans.naturality_apply (pullback.fst g p) φ x
            rw [hornTwoOneLeOne_of_ge _ hle' hge', hcompat (E.map φ x), ← hnat_ev0]
            refine congrArg (ev0.app V) (Prod.ext (by apply SSet.stdSimplex.ext; intro b; rfl) ?_)
            change g.app V ((pullback.fst g p).app V (E.map φ x)) =
              ((ihom (Δ[0] : SSet.{u})).obj X.obj).map φ
                (g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x)))
            rw [← hnat_g, ← hnat_th]
            refine congrArg (g.app V) ?_
            have hge_eq : (Δ[1] : SSet.{u}).map φ (hornTwoOneGeOne α hge) =
                hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge' := by
              apply SSet.stdSimplex.ext; intro b; rfl
            change (pullback.fst g p).app V (E.map φ x) =
              (thetaCod n).app V ((Δ[1] : SSet.{u}).map φ (hornTwoOneGeOne α hge),
                (Δ[n + 2] : SSet.{u}).map φ ((pullback.fst g p).app U x))
            rw [hge_eq, hornTwoOneGeOne_of_le _ hle' hge', ← hnat_fst, thetaCod_at_zero]
          · change (if h : ∀ b : Fin (V.unop.len + 1),
                (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val ≤ 1 then
                evE.app V (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) h, E.map φ x)
              else ev0.app V (SSet.stdSimplex.const 0 0 V,
                g.app V ((thetaCod n).app V (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge',
                  (pullback.fst g p).app V (E.map φ x))))) =
              X.obj.map φ (if h : ∀ a : Fin (U.unop.len + 1),
                (SSet.stdSimplex.objEquiv α a).val ≤ 1 then
                evE.app U (hornTwoOneLeOne α h, x)
              else ev0.app U (SSet.stdSimplex.const 0 0 U,
                g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x))))
            rw [dite_eq_right (fun h ↦ absurd h hle'), dite_eq_right (fun h ↦ absurd h hle)]
            have hnat_ev0 := NatTrans.naturality_apply ev0 φ
              ((SSet.stdSimplex.const 0 0 U,
                g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x))) :
                ((Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj).obj U)
            have hnat_g := NatTrans.naturality_apply g φ
              ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x))
            have hnat_th := NatTrans.naturality_apply (thetaCod n) φ
              ((hornTwoOneGeOne α hge, (pullback.fst g p).app U x) : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj U)
            have hnat_fst := NatTrans.naturality_apply (pullback.fst g p) φ x
            rw [← hnat_ev0]
            refine congrArg (ev0.app V) (Prod.ext (by apply SSet.stdSimplex.ext; intro b; rfl) ?_)
            change g.app V ((thetaCod n).app V (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge',
                (pullback.fst g p).app V (E.map φ x))) =
              ((ihom (Δ[0] : SSet.{u})).obj X.obj).map φ
                (g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x)))
            rw [← hnat_g, ← hnat_th]
            refine congrArg (g.app V) ?_
            change (thetaCod n).app V (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) hge',
                (pullback.fst g p).app V (E.map φ x)) =
              (thetaCod n).app V ((Δ[1] : SSet.{u}).map φ (hornTwoOneGeOne α hge),
                (Δ[n + 2] : SSet.{u}).map φ ((pullback.fst g p).app U x))
            rw [← hnat_fst]
            exact congrArg (fun s' ↦ (thetaCod n).app V (s', _))
              (by apply SSet.stdSimplex.ext; intro b; rfl) }
  -- Prescribe the degenerate `2`-simplex `(σ₁ ▷ S_const) ≫ (Δ[1] ◁ S_const.ι) ≫ evE` on `S_const`.
  let constFill : (Δ[2] : SSet.{u}) ⊗ (S_const : SSet.{u}) ⟶ X.obj :=
    (SSet.stdSimplex.σ (1 : Fin 2) ▷ (S_const : SSet.{u})) ≫
      ((Δ[1] : SSet.{u}) ◁ S_const.ι) ≫ evE
  have hsq_curry : CommSq (MonoidalClosed.curry constFill) S_const.ι
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj)
      (MonoidalClosed.curry hornMap) := by
    constructor
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, ⟨x, hx⟩⟩
    change evE.app U ((SSet.stdSimplex.σ (1 : Fin 2)).app U α, x) =
      if hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1 then
        evE.app U (hornTwoOneLeOne α hle, x)
      else
        have hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val :=
          ((mem_horn_two_one_iff α).1 hα).resolve_left hle
        ev0.app U
          (SSet.stdSimplex.const 0 0 U,
            g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x)))
    by_cases hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1
    · rw [dite_eq_left_of_eq_true (eq_true hle)]
      refine congrArg (fun s ↦ evE.app U (s, x)) ?_
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext
      exact simplexSigma1_val_of_le_one (SSet.stdSimplex.objEquiv α a) (hle a)
    · have hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val :=
        ((mem_horn_two_one_iff α).1 hα).resolve_left hle
      rw [dite_eq_right_of_eq_false (eq_false hle)]
      dsimp only
      have hth := thetaCod_of_ne_nSucc n (hornTwoOneGeOne α hge) ((pullback.fst g p).app U x) hx
      rw [hth, ← hcompat x]
      refine congrArg (fun s ↦ evE.app U (s, x)) ?_
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext
      exact simplexSigma1_val_of_ge_one (SSet.stdSimplex.objEquiv α a) (hge a)
  have : HasLiftingProperty S_const.ι ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) :=
    pre_mem_monomorphisms_rlp innerAnodyneCartesianPushoutProduct
      (SSet.innerAnodyneExtensions.horn_ι (n := 2) (i := (1 : Fin 3)) (by decide) (by decide))
      S_const.ι (MorphismProperty.monomorphisms.infer_property S_const.ι)
  let Φ : (Δ[2] : SSet.{u}) ⊗ E ⟶ X.obj := MonoidalClosed.uncurry hsq_curry.lift
  have hΦ_horn : ((SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ E) ≫ Φ = hornMap := by
    have h := congrArg MonoidalClosed.uncurry hsq_curry.fac_right
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry] at h
    exact h
  have hΦ_const : ((Δ[2] : SSet.{u}) ◁ S_const.ι) ≫ Φ = constFill := by
    have h := congrArg MonoidalClosed.uncurry hsq_curry.fac_left
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at h
    exact h
  refine ⟨Φ, hΦ_const, ?_, ?_⟩
  · intro U α hle x
    have hmem : α ∈ (SSet.horn.{u} 2 (1 : Fin 3)).obj U := (mem_horn_two_one_iff α).2 (Or.inl hle)
    have hpt := congrArg (fun ψ ↦ ψ.app U (⟨α, hmem⟩, x)) hΦ_horn
    change Φ.app U (α, x) = hornMap.app U (⟨α, hmem⟩, x) at hpt
    rw [hpt]
    change (if h : _ then evE.app U (hornTwoOneLeOne α h, x) else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hle)]
  · intro U α hge x
    have hmem : α ∈ (SSet.horn.{u} 2 (1 : Fin 3)).obj U := (mem_horn_two_one_iff α).2 (Or.inr hge)
    have hpt := congrArg (fun ψ ↦ ψ.app U (⟨α, hmem⟩, x)) hΦ_horn
    change Φ.app U (α, x) = hornMap.app U (⟨α, hmem⟩, x) at hpt
    rw [hpt]
    by_cases hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1
    · change (if h : _ then evE.app U (hornTwoOneLeOne α h, x) else _) = _
      rw [dite_eq_left_of_eq_true (eq_true hle), hornTwoOneLeOne_of_ge α hle hge, hcompat x,
        hornTwoOneGeOne_of_le α hle hge, thetaCod_at_zero]
    · change (if h : _ then _ else ev0.app U (SSet.stdSimplex.const 0 0 U,
        g.app U ((thetaCod n).app U (hornTwoOneGeOne α hge, (pullback.fst g p).app U x)))) = _
      rw [dite_eq_right_of_eq_false (eq_false hle)]

private lemma arrowCod_pullback_exists_HE (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let S_const := arrowCodSConst X n g
    ∃ H_E : (Δ[1] : SSet.{u}) ⊗ E ⟶ E,
      H_E ≫ pullback.fst g p = ((Δ[1] : SSet.{u}) ◁ pullback.fst g p) ≫ thetaCod n ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H_E = 𝟙 E ∧
      ((Δ[1] : SSet.{u}) ◁ S_const.ι) ≫ H_E = CartesianMonoidalCategory.snd _ _ ≫ S_const.ι ∧
      H_E ≫ pullback.snd g p ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj =
        CartesianMonoidalCategory.snd _ _ ≫ pullback.snd g p ≫
          internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let S_const := arrowCodSConst X n g
  let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
    ((Δ[1] : SSet.{u}) ◁ pullback.snd g p) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X.obj
  let ev0 : (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj ⟶ X.obj :=
    (ihom.ev (Δ[0] : SSet.{u})).app X.obj
  rcases arrowCod_pullback_exists_phi X n g with ⟨Φ, hΦ_const, hΦ_le, hΦ_ge⟩
  let Γ : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ E) ⟶ X.obj :=
    (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) E).inv ≫
      ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ▷ E) ≫
      (mCod.{u} ▷ E) ≫ Φ
  let H_E_fst : (Δ[1] : SSet.{u}) ⊗ E ⟶ (Δ[n + 2] : SSet.{u}) :=
    ((Δ[1] : SSet.{u}) ◁ pullback.fst g p) ≫ thetaCod n
  let H_E_snd : (Δ[1] : SSet.{u}) ⊗ E ⟶ (ihom (Δ[1] : SSet.{u})).obj X.obj :=
    MonoidalClosed.curry Γ
  have hH_E_cond : H_E_fst ≫ g = H_E_snd ≫ p := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [p, internalHomPrecomp, H_E_snd]
    rw [MonoidalClosed.uncurry_pre_app]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨c0, ⟨s, x⟩⟩
    have hc0 : c0 = SSet.stdSimplex.const 0 0 U := by
      apply SSet.stdSimplex.ext; intro a; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    subst hc0
    let α2 : (Δ[2] : SSet.{u}).obj U :=
      mCod.app U (s, (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U))
    have hα2_ge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α2 a).val := by
      intro a
      let s1 : (Δ[1] : SSet.{u}).obj U :=
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U)
      have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
      change 1 ≤ (if (SSet.stdSimplex.objEquiv s1 a).val = 0 then (0 : Fin 3)
        else if (SSet.stdSimplex.objEquiv s a).val = 0 then (1 : Fin 3) else (2 : Fin 3)).val
      rw [h1]; by_cases hs : (SSet.stdSimplex.objEquiv s a).val = 0 <;> simp [hs]
    change ev0.app U (SSet.stdSimplex.const 0 0 U, g.app U ((thetaCod n).app U (s, (pullback.fst g p).app U x))) =
      Φ.app U (α2, x)
    rw [hΦ_ge α2 hα2_ge x]
    have hs_eq : hornTwoOneGeOne α2 hα2_ge = s := by
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext
      let s1 : (Δ[1] : SSet.{u}).obj U :=
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U)
      have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
      have hs_lt : (SSet.stdSimplex.objEquiv s a).val < 2 := (SSet.stdSimplex.objEquiv s a).isLt
      change (if (SSet.stdSimplex.objEquiv s1 a).val = 0 then (0 : Fin 3)
        else if (SSet.stdSimplex.objEquiv s a).val = 0 then (1 : Fin 3) else (2 : Fin 3)).val - 1 =
        (SSet.stdSimplex.objEquiv s a).val
      rw [h1]; by_cases hs : (SSet.stdSimplex.objEquiv s a).val = 0
      · simp [hs]
      · simp [hs]; omega
    rw [hs_eq]
  let H_E : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := pullback.lift H_E_fst H_E_snd hH_E_cond
  refine ⟨H_E, pullback.lift_fst _ _ _, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      have h0 : (SSet.const stdSimplex1Vertex0 : E ⟶ (Δ[1] : SSet.{u})).app U x =
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
            (SSet.stdSimplex.const 0 0 U) := by
        apply SSet.stdSimplex.ext; intro a; rfl
      change (thetaCod n).app U ((SSet.const stdSimplex1Vertex0).app U x, (pullback.fst g p).app U x) = _
      rw [h0, thetaCod_at_zero]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [H_E_snd]
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩
      let α2 : (Δ[2] : SSet.{u}).obj U := mCod.app U ((SSet.const stdSimplex1Vertex0).app U x, t)
      have hα2_le : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α2 a).val ≤ 1 := by
        intro a
        let s0 : (Δ[1] : SSet.{u}).obj U := (SSet.const stdSimplex1Vertex0 : E ⟶ (Δ[1] : SSet.{u})).app U x
        have h0' : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
        change (if (SSet.stdSimplex.objEquiv t a).val = 0 then (0 : Fin 3)
          else if (SSet.stdSimplex.objEquiv s0 a).val = 0 then (1 : Fin 3) else (2 : Fin 3)).val ≤ 1
        rw [h0']; by_cases ht : (SSet.stdSimplex.objEquiv t a).val = 0 <;> simp [ht]
      change Φ.app U (α2, x) = evE.app U (t, x)
      rw [hΦ_le α2 hα2_le x]
      refine congrArg (fun t' ↦ evE.app U (t', x)) ?_
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext
      let s0 : (Δ[1] : SSet.{u}).obj U := (SSet.const stdSimplex1Vertex0 : E ⟶ (Δ[1] : SSet.{u})).app U x
      have h0' : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
      have ht_lt : (SSet.stdSimplex.objEquiv t a).val < 2 := (SSet.stdSimplex.objEquiv t a).isLt
      change (if (SSet.stdSimplex.objEquiv t a).val = 0 then (0 : Fin 3)
        else if (SSet.stdSimplex.objEquiv s0 a).val = 0 then (1 : Fin 3) else (2 : Fin 3)).val =
        (SSet.stdSimplex.objEquiv t a).val
      rw [h0']; by_cases ht : (SSet.stdSimplex.objEquiv t a).val = 0
      · simp [ht]
      · simp [ht]; omega
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, ⟨x, hx⟩⟩
      exact thetaCod_of_ne_nSucc n s ((pullback.fst g p).app U x) hx
    · rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [H_E_snd]
      rw [MonoidalClosed.uncurry_curry]
      have h1 : ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ S_const.ι)) ≫ Γ =
          (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (S_const : SSet.{u})).inv ≫
            ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ▷ (S_const : SSet.{u})) ≫
            (mCod.{u} ▷ (S_const : SSet.{u})) ≫ ((Δ[2] : SSet.{u}) ◁ S_const.ι) ≫ Φ := by
        dsimp only [Γ]
        simp only [← Category.assoc]
        congr 1
      rw [h1, hΦ_const]
      have h2 : (mCod.{u} ▷ (S_const : SSet.{u})) ≫
          (SSet.stdSimplex.σ (1 : Fin 2) ▷ (S_const : SSet.{u})) =
          (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) ▷ (S_const : SSet.{u}) := by
        rw [← MonoidalCategory.comp_whiskerRight, mCod_comp_sigma1]
      have h3 : (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (S_const : SSet.{u})).inv ≫
          ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ▷ (S_const : SSet.{u})) ≫
          ((CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) ▷ (S_const : SSet.{u})) =
          (Δ[1] : SSet.{u}) ◁ CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (S_const : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc (mCod.{u} ▷ _), h2]
      rw [← Category.assoc ((β_ _ _).hom ▷ _), ← Category.assoc (α_ _ _ _).inv, h3]
      rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rfl
  · apply MonoidalClosed.uncurry_injective
    rw [← Category.assoc H_E, ← Category.assoc (CartesianMonoidalCategory.snd _ _)]
    change MonoidalClosed.uncurry ((H_E ≫ pullback.snd g p) ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app X.obj) =
      MonoidalClosed.uncurry ((CartesianMonoidalCategory.snd _ _ ≫ pullback.snd g p) ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app X.obj)
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app, pullback.lift_snd]
    dsimp only [H_E_snd]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨c0, ⟨s, x⟩⟩
    have hc0 : c0 = SSet.stdSimplex.const 0 0 U := by
      apply SSet.stdSimplex.ext; intro a; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    subst hc0
    let α0 : (Δ[2] : SSet.{u}).obj U :=
      mCod.app U (s, (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U))
    have hα0_le : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α0 a).val ≤ 1 := by
      intro a
      let s0 : (Δ[1] : SSet.{u}).obj U :=
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U)
      have h0 : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
      change (if (SSet.stdSimplex.objEquiv s0 a).val = 0 then (0 : Fin 3)
        else if (SSet.stdSimplex.objEquiv s a).val = 0 then (1 : Fin 3) else (2 : Fin 3)).val ≤ 1
      rw [h0]; simp
    change Φ.app U (α0, x) = evE.app U
      ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), x)
    rw [hΦ_le α0 hα0_le x]
    refine congrArg (fun t' ↦ evE.app U (t', x)) ?_
    apply SSet.stdSimplex.ext; intro a; apply Fin.ext
    let s0 : (Δ[1] : SSet.{u}).obj U :=
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U)
    have h0 : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
    change (if (SSet.stdSimplex.objEquiv s0 a).val = 0 then (0 : Fin 3)
      else if (SSet.stdSimplex.objEquiv s a).val = 0 then (1 : Fin 3) else (2 : Fin 3)).val = 0
    rw [h0]; rfl

private lemma arrowCod_pullback_exists_rho_HH (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj)
    (H_E : (Δ[1] : SSet.{u}) ⊗ pullback g (internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶
      pullback g (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj))
    (hH_E_fst : H_E ≫ pullback.fst g _ = ((Δ[1] : SSet.{u}) ◁ pullback.fst g _) ≫ thetaCod n) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let H := pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
    let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
    ∃ (ρ : E ⟶ H) (H_H : (Δ[1] : SSet.{u}) ⊗ H ⟶ H),
      H_H ≫ j = ((Δ[1] : SSet.{u}) ◁ j) ≫ H_E ∧
      ρ ≫ j = CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫ H_E := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let H := pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
  let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
  let ρ_fst : E ⟶ (SSet.horn.{u} (n + 2) (Fin.last (n + 2)) : SSet.{u}) :=
    SSet.Subcomplex.lift
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (pullback.fst g p) ≫ thetaCod n)
      (by
        rintro U _ ⟨x, rfl⟩
        have h1 : (SSet.const stdSimplex1Vertex1 : E ⟶ (Δ[1] : SSet.{u})).app U x =
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
              (SSet.stdSimplex.const 0 0 U) := by
          apply SSet.stdSimplex.ext; intro a; rfl
        change (thetaCod n).app U
            ((SSet.const stdSimplex1Vertex1 : E ⟶ (Δ[1] : SSet.{u})).app U x,
              (pullback.fst g p).app U x) ∈ _
        rw [h1]
        exact thetaCod_at_one_mem_horn n ((pullback.fst g p).app U x))
  let ρ : E ⟶ H :=
    pullback.lift ρ_fst
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫ H_E)
      (by
        refine (SSet.Subcomplex.lift_ι _ _).trans ?_
        rw [Category.assoc, hH_E_fst, ← Category.assoc]
        have hlift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst g p) =
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (pullback.fst g p) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hlift])
  let H_H_fst : (Δ[1] : SSet.{u}) ⊗ H ⟶ (SSet.horn.{u} (n + 2) (Fin.last (n + 2)) : SSet.{u}) :=
    SSet.Subcomplex.lift
      (((Δ[1] : SSet.{u}) ◁ (pullback.fst (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι
        (pullback.fst g p) ≫ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι)) ≫ thetaCod n)
      (by
        rintro U _ ⟨⟨s, y⟩, rfl⟩
        let hy := (pullback.fst (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι
          (pullback.fst g p)).app U y
        change (thetaCod n).app U (s, hy.1) ∈ _
        exact thetaCod_mem_horn_of_mem n s hy.1 hy.2)
  let H_H : (Δ[1] : SSet.{u}) ⊗ H ⟶ H :=
    pullback.lift H_H_fst (((Δ[1] : SSet.{u}) ◁ j) ≫ H_E)
      (by
        refine (SSet.Subcomplex.lift_ι _ _).trans ?_
        rw [Category.assoc, hH_E_fst, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, ← pullback.condition])
  exact ⟨ρ, H_H, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _⟩

/-- **Deformation retraction on `pullback g arrowCod` over `Λ[n + 2, n + 2] ↪ Δ[n + 2]`**:
lifts `thetaCod n` along `arrowCod = internalHomPrecomp (δ 0) X.obj` to a homotopy
`H_H : Δ[1] ⊗ H ⟶ H` from `𝟙 H` to `j ≫ ρ` (for `ρ : E ⟶ H`) that is degenerate at every
vertex of `H` not lying over `n + 1`, and at every vertex lying over `n + 1` projects to
`stdSimplexEdgeLastTwo n` with degenerate `arrowDom` image in `(ihom Δ[0]).obj X.obj`. -/
private theorem arrowCod_pullback_rightHorn_deformation (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let H := pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
    let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
    ∃ (ρ : E ⟶ H) (H_H : (Δ[1] : SSet.{u}) ⊗ H ⟶ H),
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫ H_H = 𝟙 H ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫ H_H = j ≫ ρ ∧
      ∀ z : H _⦋0⦌,
        let w : H _⦋1⦌ := H_H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
        ((SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val ≠ n + 1 →
          w = H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) ∧
        ((SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val = n + 1 →
          (pullback.fst g p).app (op ⦋1⦌) (j.app (op ⦋1⦌) w) =
            SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n) ∧
          (pullback.snd g p ≫
            internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
            (op ⦋1⦌) (j.app (op ⦋1⦌) w) =
            ((ihom (Δ[0] : SSet.{u})).obj X.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              ((pullback.snd g p ≫
                internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
                (op ⦋0⦌) (j.app (op ⦋0⦌) z))) := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let H := pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
  let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
  let S_const := arrowCodSConst X n g
  rcases arrowCod_pullback_exists_HE X n g with ⟨H_E, hH_E_fst, hH_E_zero, hH_E_const, hdom_const⟩
  rcases arrowCod_pullback_exists_rho_HH X n g H_E hH_E_fst with ⟨ρ, H_H, hH_H_j, hρ_j⟩
  refine ⟨ρ, H_H, ?_, ?_, ?_⟩
  · apply (cancel_mono j).1
    rw [Category.assoc, Category.id_comp, hH_H_j, ← Category.assoc]
    have hl : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫
        ((Δ[1] : SSet.{u}) ◁ j) =
        j ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, Category.assoc, hH_E_zero, Category.comp_id]
  · apply (cancel_mono j).1
    rw [Category.assoc, Category.assoc, hH_H_j, hρ_j, ← Category.assoc]
    have hl : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫
        ((Δ[1] : SSet.{u}) ◁ j) =
        j ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, Category.assoc]
  · intro z
    let pH : ((Δ[1] : SSet.{u}) ⊗ H) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    let pE : ((Δ[1] : SSet.{u}) ⊗ E) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z))
    let w : H _⦋1⦌ := H_H.app (op ⦋1⦌) pH
    have hjw : j.app (op ⦋1⦌) w = H_E.app (op ⦋1⦌) pE := by
      have h1 := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) pH) hH_H_j
      change j.app (op ⦋1⦌) w =
        H_E.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          j.app (op ⦋1⦌) (H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)) at h1
      have hnat := NatTrans.naturality_apply j (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
      exact h1.trans (congrArg (fun x ↦ H_E.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), x)) hnat)
    constructor
    · intro hne
      -- `j z` lies in `S_const`, so `H_E` is strictly constant on `j z`.
      have hz_mem : j.app (op ⦋0⦌) z ∈ S_const.obj (op ⦋0⦌) := by
        intro a; fin_cases a; exact hne
      -- Deduce `j w = j (const z)`, hence `w = const z` since `j` is mono.
      have hj_eq : j.app (op ⦋1⦌) w = j.app (op ⦋1⦌) (H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) := by
        rw [hjw]
        have hnat := NatTrans.naturality_apply j (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
        rw [hnat]
        let x1 : (S_const : SSet.{u}) _⦋1⦌ :=
          ⟨E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z),
            S_const.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op hz_mem⟩
        let pS : ((Δ[1] : SSet.{u}) ⊗ (S_const : SSet.{u})) _⦋1⦌ :=
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), x1)
        have hc := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) pS) hH_E_const
        change H_E.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z)) =
          E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z) at hc
        exact hc
      have hinj : Function.Injective (j.app (op ⦋1⦌)) :=
        (mono_iff_injective (j.app (op ⦋1⦌))).1 inferInstance
      exact hinj hj_eq
    · intro heq
      constructor
      · -- Base edge is `stdSimplexEdgeLastTwo n`.
        rw [hjw]
        have hfst := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) pE) hH_E_fst
        change (pullback.fst g p).app (op ⦋1⦌) (H_E.app (op ⦋1⦌) pE) =
          (thetaCod n).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (pullback.fst g p).app (op ⦋1⦌) (E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z))) at hfst
        rw [hfst]
        have hnat := NatTrans.naturality_apply (pullback.fst g p)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z)
        refine (congrArg (fun t ↦ (thetaCod n).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), t))
          hnat).trans ?_
        apply SSet.stdSimplex.ext; intro a; apply Fin.ext
        rw [stdSimplexEdgeLastTwo_apply]
        let v0 : Fin (n + 3) := SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0
        have hv0 : v0.val = n + 1 := heq
        fin_cases a
        · change (if (0 : Nat) = 1 ∧ v0.val = n + 1 then Fin.last (n + 2) else v0).val = n + 1
          simp [hv0]
        · change (if (1 : Nat) = 1 ∧ v0.val = n + 1 then Fin.last (n + 2) else v0).val = n + 2
          simp [hv0]
      · -- `arrowDom` image is degenerate because `mCod(s, 0) = 0`.
        rw [hjw]
        have h1 := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) pE) hdom_const
        change (pullback.snd g p ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌)
            (H_E.app (op ⦋1⦌) pE) =
          (pullback.snd g p ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌)
            (E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z)) at h1
        have hnat := NatTrans.naturality_apply (pullback.snd g p ≫
          internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z)
        exact h1.trans hnat

private lemma edgeIsEquivalence_map_mk' {X Y : SSet.{u}}
    (f : X ⟶ Y) {a : X _⦋1⦌} (ha : EdgeIsEquivalence (SSet.Edge.mk' a)) :
    EdgeIsEquivalence (SSet.Edge.mk' (f.app (op ⦋1⦌) a)) := by
  have hm := ha.map f
  have hs : Y.δ (1 : Fin 2) (f.app (op ⦋1⦌) a) = f.app (op ⦋0⦌) (X.δ (1 : Fin 2) a) :=
    (NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op a).symm
  have ht : Y.δ (0 : Fin 2) (f.app (op ⦋1⦌) a) = f.app (op ⦋0⦌) (X.δ (0 : Fin 2) a) :=
    (NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op a).symm
  have heq : SSet.Edge.castEndpoints hs ht ((SSet.Edge.mk' a).map f) =
      SSet.Edge.mk' (f.app (op ⦋1⦌) a) := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge]
  exact heq ▸ hm.castEndpoints hs ht

/-- **Master right-horn extension lemma for `arrowCod`**: any map `fHat : H ⟶ Q.obj` from the
pullback of `arrowCod X` along `Λ[n + 2, n + 2] ↪ Δ[n + 2]` extends to `pullback g (arrowCod X)`
as soon as `fHat` sends every `1`-simplex lying over `stdSimplexEdgeLastTwo n` with equivalence
`arrowDom` image to an equivalence in `Q.obj`. -/
theorem arrowCod_rightHorn_ext_of_dom_equiv (X Q : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj)
    (fHat : pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι
      (pullback.fst g (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)) ⟶ Q.obj)
    (hdom : ∀ w : (pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι
      (pullback.fst g (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj))) _⦋1⦌,
      (pullback.fst g _).app (op ⦋1⦌)
        ((pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _)).app (op ⦋1⦌) w) =
        SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n) →
      EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd g _ ≫ internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
          (op ⦋1⦌) ((pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _)).app (op ⦋1⦌) w))) →
      EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w))) :
    ∃ lHat : pullback g (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶ Q.obj,
      pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
        fHat := by
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let H := pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
  let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)
  rcases arrowCod_pullback_rightHorn_deformation X n g with ⟨ρ, H_H, h0, h1, hpt⟩
  refine exists_extension_of_pointwise_equiv_homotopy_to_retract j Q fHat ρ (H_H ≫ fHat) ?_ ?_ ?_
  · rw [← Category.assoc, h0, Category.id_comp]
  · rw [← Category.assoc, h1, Category.assoc]
  · intro z
    let w : H _⦋1⦌ := H_H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    change EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w))
    by_cases hval : (SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val = n + 1
    · rcases (hpt z).2 hval with ⟨hedge, hdeg⟩
      refine hdom w hedge ?_
      rw [hdeg]
      have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj X.obj) :=
        canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) X
      exact edgeIsEquivalence_of_degenerate _
    · have hw : w = H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z := (hpt z).1 hval
      rw [hw]
      have hnat := NatTrans.naturality_apply fHat (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
      rw [hnat]
      have : SSet.Quasicategory Q.obj := Q.property
      exact edgeIsEquivalence_of_degenerate (fHat.app (op ⦋0⦌) z)

/-- **Dom-preserving target-fiber retraction for `arrowCod`**:
constructed directly from `arrowCod_pullback_exists_HE` on `σ 0 ≫ yonedaEquiv.symm e`, so it
strictly retracts `targetFiberIncl (arrowCod X) e` AND preserves `arrowDom`. -/
theorem arrowCod_targetFiber_retraction_preserving_dom (X : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)) p,
      targetFiberIncl p e ≫ r = 𝟙 _ ∧
      r ≫ pullback.snd _ p ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj =
        pullback.snd _ p ≫
          internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let g₀ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj :=
    SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e
  have hδσ : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by
        ext a; fin_cases a <;> rfl,
      CategoryTheory.Functor.map_id]
  let i_e : pullback (SSet.yonedaEquiv.symm e) p ⟶ pullback g₀ p :=
    pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ SSet.stdSimplex.δ (0 : Fin 3))
      (pullback.snd (SSet.yonedaEquiv.symm e) p)
      (by
        dsimp only [g₀]
        rw [Category.assoc, ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), hδσ,
          Category.id_comp, pullback.condition])
  rcases arrowCod_pullback_exists_HE X 0 g₀ with ⟨H_E, hH_E_fst, _, hH_E_const, hdom_const⟩
  let r_raw : pullback (SSet.yonedaEquiv.symm e) p ⟶ pullback g₀ p :=
    i_e ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback g₀ p)) ≫ H_E
  let const0 : pullback (SSet.yonedaEquiv.symm e) p ⟶ (Δ[0] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun _ ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply SSet.stdSimplex.ext; intro a; rfl }
  have hcond : const0 ≫
      SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e) =
      (r_raw ≫ pullback.snd g₀ p) ≫ p := by
    rw [Category.assoc, ← pullback.condition]
    have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
        SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm e)
        (SimplexCategory.δ (0 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro a; fin_cases a; rfl
      change (SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
        ((SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
      rw [← hstd, hnat]
      exact congrArg (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2))
        (Equiv.apply_symm_apply SSet.yonedaEquiv e)
    rw [← hδ0, ← Category.assoc]
    dsimp only [r_raw]
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc H_E, hH_E_fst]
    have hlift_fst : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback g₀ p)) ≫
        ((Δ[1] : SSet.{u}) ◁ pullback.fst g₀ p) =
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (pullback.fst g₀ p) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change (const0 ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ SSet.yonedaEquiv.symm e =
      i_e ≫ (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback g₀ p)) ≫
        ((Δ[1] : SSet.{u}) ◁ pullback.fst g₀ p) ≫ thetaCod 0) ≫ g₀
    rw [← Category.assoc (CartesianMonoidalCategory.lift _ _), hlift_fst,
      ← Category.assoc i_e]
    change (const0 ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ SSet.yonedaEquiv.symm e =
      (i_e ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (pullback.fst g₀ p) ≫
        thetaCod 0) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e
    rw [← Category.assoc _ (SSet.stdSimplex.σ (0 : Fin 2))]
    refine congrArg (· ≫ SSet.yonedaEquiv.symm e) ?_
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.ext; intro a; apply Fin.ext
    have hfst_i : (pullback.fst g₀ p).app U (i_e.app U x) =
        (SSet.stdSimplex.δ (0 : Fin 3)).app U ((pullback.fst _ p).app U x) :=
      by
        change (i_e ≫ pullback.fst g₀ p).app U x = _
        dsimp only [i_e]; rw [pullback.lift_fst]; rfl
    change (1 : Fin 2).val =
      (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.σ (0 : Fin 2)).app U
        ((thetaCod 0).app U ((SSet.const stdSimplex1Vertex1 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x),
          (pullback.fst g₀ p).app U (i_e.app U x)))) a).val
    rw [hfst_i]
    let t : Fin 2 := SSet.stdSimplex.objEquiv ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x) a
    have h1 : (SSet.stdSimplex.objEquiv
        ((SSet.const stdSimplex1Vertex1 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x)) a).val = 1 := rfl
    have hδ : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 3)).app U
        ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x)) a).val = t.val + 1 := by
      change (Fin.succAbove (0 : Fin 3) t).val = t.val + 1
      simp [Fin.succAbove]
    have hth : (SSet.stdSimplex.objEquiv ((thetaCod 0).app U
        ((SSet.const stdSimplex1Vertex1 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x),
          (SSet.stdSimplex.δ (0 : Fin 3)).app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x))) a) =
        (2 : Fin 3) := by
      apply Fin.ext
      change (if (SSet.stdSimplex.objEquiv
          ((SSet.const stdSimplex1Vertex1 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x)) a).val = 1 ∧
          (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 3)).app U
            ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x)) a).val = 0 + 1
        then Fin.last 2
        else SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 3)).app U
          ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x)) a).val = 2
      rw [h1, hδ]
      by_cases ht0 : t.val = 0
      · simp [ht0]
      · rw [ite_eq_right (by omega), hδ]; have := t.isLt; omega
    change 1 = (Fin.predAbove (0 : Fin 2)
      (SSet.stdSimplex.objEquiv ((thetaCod 0).app U
        ((SSet.const stdSimplex1Vertex1 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x),
          (SSet.stdSimplex.δ (0 : Fin 3)).app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x))) a)).val
    rw [hth]; rfl
  let r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)) p :=
    pullback.lift const0 (r_raw ≫ pullback.snd g₀ p) hcond
  refine ⟨r, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext; simp
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      -- `targetFiberIncl p e ≫ i_e` factors through `arrowCodSConst X 0 g₀` (vertex `2 ≠ 1`).
      let inclS : pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)) p ⟶
          (arrowCodSConst X 0 g₀ : SSet.{u}) :=
        SSet.Subcomplex.lift (targetFiberIncl p e ≫ i_e) (by
          rintro U _ ⟨y, rfl⟩ a
          have hfst : (pullback.fst g₀ p).app U ((targetFiberIncl p e ≫ i_e).app U y) =
              (SSet.stdSimplex.δ (0 : Fin 3)).app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U
                ((pullback.fst _ p).app U y)) := by
            have h1 : (targetFiberIncl p e ≫ i_e) ≫ pullback.fst g₀ p =
                pullback.fst _ p ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
              dsimp only [targetFiberIncl, i_e]
              rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc]
            exact congrArg (fun ψ ↦ ψ.app U y) h1
          change (SSet.stdSimplex.objEquiv ((pullback.fst g₀ p).app U ((targetFiberIncl p e ≫ i_e).app U y)) a).val ≠ 0 + 1
          rw [hfst]
          change (Fin.succAbove (0 : Fin 3) (Fin.succAbove (0 : Fin 2)
            (SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U y) a))).val ≠ 0 + 1
          have hv : (SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U y) a : Fin 1) = (0 : Fin 1) :=
            Fin.ext (Nat.lt_one_iff.mp (SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U y) a).isLt)
          rw [hv]; decide)
      have hfac : targetFiberIncl p e ≫ r_raw = targetFiberIncl p e ≫ i_e := by
        dsimp only [r_raw]
        rw [← Category.assoc, ← SSet.Subcomplex.lift_ι (targetFiberIncl p e ≫ i_e) _]
        change inclS ≫ (arrowCodSConst X 0 g₀).ι ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback g₀ p)) ≫ H_E =
          inclS ≫ (arrowCodSConst X 0 g₀).ι
        have hlift : (arrowCodSConst X 0 g₀).ι ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (pullback g₀ p)) =
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 _) ≫
              ((Δ[1] : SSet.{u}) ◁ (arrowCodSConst X 0 g₀).ι) := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        rw [← Category.assoc (arrowCodSConst X 0 g₀).ι, hlift, Category.assoc, hH_E_const,
          ← Category.assoc (CartesianMonoidalCategory.lift _ _),
          CartesianMonoidalCategory.lift_snd, Category.id_comp]
      rw [← Category.assoc, hfac, Category.assoc]
      dsimp only [targetFiberIncl, i_e]
      rw [pullback.lift_snd, pullback.lift_snd]
  · rw [← Category.assoc r, pullback.lift_snd]
    dsimp only [r_raw]
    rw [Category.assoc, Category.assoc, Category.assoc, hdom_const,
      ← Category.assoc (CartesianMonoidalCategory.lift _ _), CartesianMonoidalCategory.lift_snd,
      Category.id_comp, ← Category.assoc, pullback.lift_snd]

private lemma pullbackTargetFiberRetraction_snd_snd
    {E B B' C : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B') (e : B _⦋1⦌)
    (r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))) p)
    (k : E ⟶ C)
    (hrk : r' ≫ pullback.snd _ p ≫ k = pullback.snd _ p ≫ k) :
    pullbackTargetFiberRetraction f p e r' ≫
      pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k =
    pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k := by
  have heq1 : ∀ {X₀ : SSet.{u}} {g₁ g₂ : X₀ ⟶ B'} (h : g₁ = g₂),
      eqToHom (congrArg (fun g ↦ pullback g p) h) ≫ pullback.snd g₂ p = pullback.snd g₁ p := by
    intro X₀ g₁ g₂ h; subst h; simp
  have hstep_inv : ∀ {X₀ : SSet.{u}} (g : X₀ ⟶ B),
      (pullbackBaseIso f p g).inv ≫ pullback.snd g (pullback.fst f p) ≫ pullback.snd f p =
        pullback.snd (g ≫ f) p := by
    intro X₀ g; dsimp only [pullbackBaseIso]
    rw [pullback.lift_snd_assoc, pullback.lift_snd]
  have hstep_hom : ∀ {X₀ : SSet.{u}} (g : X₀ ⟶ B),
      (pullbackBaseIso f p g).hom ≫ pullback.snd (g ≫ f) p =
        pullback.snd g (pullback.fst f p) ≫ pullback.snd f p := by
    intro X₀ g; dsimp only [pullbackBaseIso]
    rw [pullback.lift_snd]
  have he1 : SSet.yonedaEquiv.symm e ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have he0 : SSet.yonedaEquiv.symm (B'.δ (0 : Fin 2) (f.app (op ⦋1⦌) e)) =
      SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op e).symm
  calc
    pullbackTargetFiberRetraction f p e r' ≫
        pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k
      = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫ r' ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he0) ≫
          ((pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e))).inv ≫
            pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p) ≫ k := by
        dsimp only [pullbackTargetFiberRetraction]; simp only [Category.assoc]
    _ = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫ r' ≫
          (eqToHom (congrArg (fun g ↦ pullback g p) he0) ≫ pullback.snd _ p) ≫ k := by
        rw [hstep_inv]; simp only [Category.assoc]
    _ = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫
          (r' ≫ pullback.snd _ p ≫ k) := by
        rw [heq1 he0]
    _ = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          (eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫ pullback.snd _ p) ≫ k := by
        rw [hrk, ← Category.assoc (eqToHom _)]
    _ = ((pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫ pullback.snd _ p) ≫ k := by
        rw [heq1 he1, ← Category.assoc]
    _ = pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k := by
        rw [hstep_hom, Category.assoc]

/-- **Dom-preserving target-fiber retraction for pulled-back `arrowCod`**:
transfers `arrowCod_targetFiber_retraction_preserving_dom` along `f_ell` via
`pullbackTargetFiberRetraction`. -/
theorem arrowCodPullback_targetFiber_retraction_preserving_dom
    {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌) :
    let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL := internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
    let p₂ := pullback.fst f_ell pL
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)) p₂,
      targetFiberIncl p₂ e ≫ r = 𝟙 _ ∧
      r ≫ pullback.snd _ p₂ ≫ pullback.snd f_ell pL ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj =
        pullback.snd _ p₂ ≫ pullback.snd f_ell pL ≫
          internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj := by
  dsimp only
  let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
  let p₂ := pullback.fst f_ell pL
  obtain ⟨rL, hrL, hrL_dom⟩ :=
    arrowCod_targetFiber_retraction_preserving_dom L (f_ell.app (op ⦋1⦌) e)
  refine ⟨pullbackTargetFiberRetraction f_ell pL e rL,
    pullbackTargetFiberRetraction_spec f_ell pL e rL hrL, ?_⟩
  exact pullbackTargetFiberRetraction_snd_snd f_ell pL e rL
    (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj) hrL_dom

/-- Evaluates the adjoint `fHat` of a right-horn map `f : Λ[n + 2, n + 2] ⟶ pStarProd p Q` on any
`1`-simplex `w` lying over `stdSimplexEdgeLastTwo n` in terms of the adjoint of
`u := specialRightHornEdge f`. -/
private lemma pStarProdEquiv_specialRightHornEdge_eval
    {E B Q : SSet.{u}} (p : E ⟶ B) (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p Q)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ pStarProdProj p Q = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (u : (pStarProd p Q) _⦋1⦌) (hspec : specialRightHornEdge f = u)
    (e : B _⦋1⦌) (he : (pStarProdProj p Q).app (op ⦋1⦌) u = e)
    (w : (pullback (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)) _⦋1⦌)
    (hw : (pullback.fst g p).app (op ⦋1⦌)
      ((pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)).app (op ⦋1⦌) w) =
      SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n)) :
    ∃ w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌,
      (pullback.snd (SSet.yonedaEquiv.symm e) p).app (op ⦋1⦌) w_e =
        (pullback.snd g p).app (op ⦋1⦌)
          ((pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)).app (op ⦋1⦌) w) ∧
      ((pullbackCompIso p (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
        pStarProdEquiv p Q ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩).app (op ⦋1⦌) w =
      (pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)
        ⟨SSet.yonedaEquiv.symm u, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact he⟩).app
        (op ⦋1⦌) w_e := by
  let Λ := SSet.horn.{u} (n + 2) (Fin.last (n + 2))
  have htrail_ι : specialRightHornTrailingEdge.{u} n ≫ Λ.ι = stdSimplexEdgeLastTwo.{u} n := rfl
  have hedge_g : stdSimplexEdgeLastTwo.{u} n ≫ g = SSet.yonedaEquiv.symm e := by
    rw [← htrail_ι, Category.assoc, ← hcomm, ← Category.assoc]
    have hu : specialRightHornTrailingEdge.{u} n ≫ f = SSet.yonedaEquiv.symm u := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; exact hspec
    rw [hu]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact he
  let j := pullback.snd Λ.ι (pullback.fst g p)
  have hw_mor : SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.fst g p =
      stdSimplexEdgeLastTwo.{u} n := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hw
  let w_e_mor : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.yonedaEquiv.symm e) p :=
    pullback.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.snd g p)
      (by
        rw [Category.id_comp, ← hedge_g, Category.assoc, ← pullback.condition, ← Category.assoc, hw_mor])
  let w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌ := SSet.yonedaEquiv w_e_mor
  refine ⟨w_e, ?_, ?_⟩
  · change (pullback.snd (SSet.yonedaEquiv.symm e) p).app (op ⦋1⦌) (SSet.yonedaEquiv w_e_mor) = _
    rw [← SSet.yonedaEquiv_comp]
    dsimp only [w_e_mor]
    rw [pullback.lift_snd, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · have hnat := pStarProdEquiv_natural p Q (specialRightHornTrailingEdge.{u} n)
      (by rw [← Category.assoc, htrail_ι, hedge_g]) ⟨f, hcomm⟩
    have hu_sub : (⟨specialRightHornTrailingEdge.{u} n ≫ f,
        by rw [Category.assoc, hcomm, ← Category.assoc, htrail_ι, hedge_g]⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q // a ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm e }) =
        ⟨SSet.yonedaEquiv.symm u, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact he⟩ := by
      apply Subtype.ext; apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; exact hspec
    rw [← hu_sub, hnat]
    have hlift_eq : w_e_mor ≫ pullback.lift
        (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialRightHornTrailingEdge.{u} n)
        (pullback.snd (SSet.yonedaEquiv.symm e) p)
        (by rw [Category.assoc, ← Category.assoc _ Λ.ι, htrail_ι, hedge_g, pullback.condition]) =
        SSet.yonedaEquiv.symm w ≫ (pullbackCompIso p Λ.ι g).inv := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        dsimp only [w_e_mor]
        rw [pullback.lift_fst, Category.id_comp]
        apply (cancel_mono Λ.ι).1
        rw [htrail_ι, Category.assoc]
        dsimp only [pullbackCompIso]
        rw [Category.assoc, pullback.lift_fst_assoc, pullback.condition, ← Category.assoc]
        have hj_w : SSet.yonedaEquiv.symm w ≫ j = SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hj_w, hw_mor]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [w_e_mor, pullbackCompIso]
        rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
        have hj_w : SSet.yonedaEquiv.symm w ≫ j = SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hj_w]
    have h1 := congrArg (fun ψ ↦ SSet.yonedaEquiv (ψ ≫
      pStarProdEquiv p Q (Λ.ι ≫ g) ⟨f, hcomm⟩)) hlift_eq
    simp only [Category.assoc, SSet.yonedaEquiv_comp] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- **Unconditional right-horn extension for `arrowCod`** using a dom-preserving target-fiber
retraction `r`. -/
theorem arrowCod_rightHorn_ext (X Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌)
    (y : (pStarProd (internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q.obj) _⦋0⦌)
    (hy : (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e))
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj))
    (hr_dom : r ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj =
      pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
      pStarProd (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspec : specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r) :
    ∃ lHat : pullback g (internalHomPrecomp
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩ := by
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  refine arrowCod_rightHorn_ext_of_dom_equiv X Q n g _ ?_
  intro w hw hdom_eq
  rcases pStarProdEquiv_specialRightHornEdge_eval p n f g hcomm
    (pStarProdLiftOfRetraction p Q.obj e y hy r) hspec e
    (pStarProdLiftOfRetraction_proj p Q.obj e y hy r) w hw with ⟨w_e, hw_e_snd, heval⟩
  rw [heval]
  have hu_proj : SSet.yonedaEquiv.symm (pStarProdLiftOfRetraction p Q.obj e y hy r) ≫ pStarProdProj p Q.obj =
      SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact pStarProdLiftOfRetraction_proj p Q.obj e y hy r
  have hu_eq : pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)
      ⟨SSet.yonedaEquiv.symm (pStarProdLiftOfRetraction p Q.obj e y hy r), hu_proj⟩ =
      r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2 := by
    dsimp only [pStarProdLiftOfRetraction]
    have hsub : (⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2)).1), hu_proj⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q.obj // a ≫ pStarProdProj p Q.obj = SSet.yonedaEquiv.symm e }) =
        (pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2) :=
      Subtype.ext (Equiv.symm_apply_apply SSet.yonedaEquiv _)
    rw [hsub, Equiv.apply_symm_apply]
  rw [hu_eq]
  have hrw_dom : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd _ p ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌)
        (r.app (op ⦋1⦌) w_e))) := by
    have h1 : (pullback.snd _ p ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌)
        (r.app (op ⦋1⦌) w_e) =
        (pullback.snd g p ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌)
          ((pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)).app (op ⦋1⦌) w) := by
      change (r ≫ pullback.snd _ p ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌) w_e = _
      rw [hr_dom]
      change (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) X.obj).app (op ⦋1⦌)
        ((pullback.snd _ p).app (op ⦋1⦌) w_e) = _
      rw [hw_e_snd]; rfl
    rw [h1]; exact hdom_eq
  have hfib : EdgeIsEquivalence (SSet.Edge.mk' (r.app (op ⦋1⦌) w_e)) :=
    arrowCodFiber_edgeIsEquivalence_of_dom X
      (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (0 : Fin 2) e) (r.app (op ⦋1⦌) w_e) hrw_dom
  exact edgeIsEquivalence_map_mk'
    (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hy.symm) ≫ y.2) hfib

/-- **Unconditional right-horn extension for pulled-back `arrowCod`** (`hext₂` in `hcart`). -/
theorem arrowCodPullback_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (y : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)))
    (hr_dom : r ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
      pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
        Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspec : specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r) :
    ∃ lHat : pullback g _ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩ := by
  let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
  let p₂ := pullback.fst f_ell pL
  let Λ := SSet.horn.{u} (n + 2) (Fin.last (n + 2))
  let eIso := pullbackBaseIso f_ell pL g
  let hIso : pullback Λ.ι (pullback.fst g p₂) ≅ pullback Λ.ι (pullback.fst (g ≫ f_ell) pL) :=
    (pullbackCompIso p₂ Λ.ι g).symm ≪≫ pullbackBaseIso f_ell pL (Λ.ι ≫ g) ≪≫
      eqToIso (congrArg (fun k ↦ pullback k pL) (Category.assoc Λ.ι g f_ell)) ≪≫
      pullbackCompIso pL Λ.ι (g ≫ f_ell)
  have hIso_j : hIso.hom ≫ pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) =
      pullback.snd Λ.ι (pullback.fst g p₂) ≫ eIso.hom := by
    have hfst_eq : ∀ {k₁ k₂ : (Λ : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
        eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.fst k₂ pL = pullback.fst k₁ pL := by
      intro k₁ k₂ hk; subst hk; simp
    have hsnd_eq : ∀ {k₁ k₂ : (Λ : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
        eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.snd k₂ pL = pullback.snd k₁ pL := by
      intro k₁ k₂ hk; subst hk; simp
    apply pullback.hom_ext
    · dsimp only [hIso, eIso, pullbackCompIso, pullbackBaseIso]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
        pullback.lift_snd_assoc, pullback.lift_fst]
      rw [← Category.assoc (eqToHom _), hfst_eq (Category.assoc Λ.ι g f_ell),
        ← Category.assoc (pullback.lift (pullback.fst _ p₂) _ _),
        pullback.lift_fst, ← Category.assoc (pullback.lift (pullback.fst _ _) _ _),
        pullback.lift_fst, pullback.condition]
    · dsimp only [hIso, eIso, pullbackCompIso, pullbackBaseIso]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
        pullback.lift_snd]
      rw [hsnd_eq (Category.assoc Λ.ι g f_ell),
        pullback.lift_snd, ← Category.assoc (pullback.lift (pullback.fst _ _) _ _),
        pullback.lift_snd, Category.assoc]
  let fHat₂ := (pullbackCompIso p₂ Λ.ι g).inv ≫ pStarProdEquiv p₂ Q.obj (Λ.ι ≫ g) ⟨f, hcomm⟩
  obtain ⟨lHatL, hlHatL⟩ := arrowCod_rightHorn_ext_of_dom_equiv L Q n (g ≫ f_ell) (hIso.inv ≫ fHat₂) (by
    intro wL hwL hdom_eq
    let w₂ := hIso.inv.app (op ⦋1⦌) wL
    have hw₂ : (pullback.fst g p₂).app (op ⦋1⦌) ((pullback.snd Λ.ι (pullback.fst g p₂)).app (op ⦋1⦌) w₂) =
        SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n) := by
      have hfst : hIso.inv ≫ pullback.snd Λ.ι (pullback.fst g p₂) ≫ pullback.fst g p₂ =
          pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) ≫ pullback.fst (g ≫ f_ell) pL := by
        have := congrArg (fun ψ ↦ hIso.inv ≫ ψ ≫ pullback.fst (g ≫ f_ell) pL) hIso_j
        simp only [Iso.inv_hom_id_assoc, Category.assoc] at this
        rw [this]
        dsimp only [eIso, pullbackBaseIso]
        rw [pullback.lift_fst]
      have := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) wL) hfst
      exact this.trans hwL
    rcases pStarProdEquiv_specialRightHornEdge_eval p₂ n f g hcomm
      (pStarProdLiftOfRetraction p₂ Q.obj e y hy r) hspec e
      (pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r) w₂ hw₂ with ⟨w_e, hw_e_snd, heval⟩
    change EdgeIsEquivalence (SSet.Edge.mk' (fHat₂.app (op ⦋1⦌) w₂))
    rw [heval]
    have hu_proj : SSet.yonedaEquiv.symm (pStarProdLiftOfRetraction p₂ Q.obj e y hy r) ≫ pStarProdProj p₂ Q.obj =
        SSet.yonedaEquiv.symm e := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r
    have hu_eq : pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)
        ⟨SSet.yonedaEquiv.symm (pStarProdLiftOfRetraction p₂ Q.obj e y hy r), hu_proj⟩ =
        r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2 := by
      dsimp only [pStarProdLiftOfRetraction]
      have hsub : (⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv
          ((pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
            (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2)).1), hu_proj⟩ :
          { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₂ Q.obj // a ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e }) =
          (pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
            (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) :=
        Subtype.ext (Equiv.symm_apply_apply SSet.yonedaEquiv _)
      rw [hsub, Equiv.apply_symm_apply]
    rw [hu_eq]
    have hfe : SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e) ≫ f_ell =
        SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let fibIso : pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)) p₂ ≅
        pullback (SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e))) pL :=
      pullbackBaseIso f_ell pL _ ≪≫ eqToIso (congrArg (fun k ↦ pullback k pL) hfe)
    have hrw_dom : EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌)
          (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e)))) := by
      have hsnd_fib : fibIso.hom ≫ pullback.snd _ pL = pullback.snd _ p₂ ≫ pullback.snd f_ell pL := by
        dsimp only [fibIso, pullbackBaseIso, Iso.trans_hom, eqToIso.hom]
        have htrans : ∀ {k₁ k₂ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
            eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.snd k₂ pL = pullback.snd k₁ pL := by
          intro k₁ k₂ hk; subst hk; simp
        rw [Category.assoc, htrans hfe, pullback.lift_snd]
      have h1 : (pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌)
          (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e)) =
          (pullback.snd (g ≫ f_ell) pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌)
            ((pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL)).app (op ⦋1⦌) wL) := by
        change (r ≫ fibIso.hom ≫ pullback.snd _ pL ≫
          internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌) w_e = _
        rw [← Category.assoc fibIso.hom, hsnd_fib, Category.assoc, hr_dom]
        change (pullback.snd f_ell pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌)
          ((pullback.snd _ p₂).app (op ⦋1⦌) w_e) = _
        rw [hw_e_snd]
        have hsnd_w : hIso.inv ≫ pullback.snd Λ.ι (pullback.fst g p₂) ≫ pullback.snd g p₂ ≫ pullback.snd f_ell pL =
            pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) ≫ pullback.snd (g ≫ f_ell) pL := by
          have := congrArg (fun ψ ↦ hIso.inv ≫ ψ ≫ pullback.snd (g ≫ f_ell) pL) hIso_j
          simp only [Iso.inv_hom_id_assoc, Category.assoc] at this
          rw [this]
          dsimp only [eIso, pullbackBaseIso]
          rw [pullback.lift_snd]
        have h2 := congrArg (· ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj) hsnd_w
        change ((hIso.inv ≫ pullback.snd Λ.ι (pullback.fst g p₂) ≫ pullback.snd g p₂ ≫ pullback.snd f_ell pL) ≫
          internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌) wL =
          ((pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) ≫ pullback.snd (g ≫ f_ell) pL) ≫
          internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌) wL
        exact congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) wL) h2
      rw [h1]; exact hdom_eq
    have hfibL : EdgeIsEquivalence (SSet.Edge.mk' (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e))) :=
      arrowCodFiber_edgeIsEquivalence_of_dom L _ _ hrw_dom
    have hfib₂ : EdgeIsEquivalence (SSet.Edge.mk' (r.app (op ⦋1⦌) w_e)) := by
      have hback := edgeIsEquivalence_map_mk' fibIso.inv hfibL
      have heq : fibIso.inv.app (op ⦋1⦌) (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e)) =
          r.app (op ⦋1⦌) w_e := by
        change (fibIso.hom ≫ fibIso.inv).app (op ⦋1⦌) _ = _
        rw [fibIso.hom_inv_id]; rfl
      exact heq ▸ hback
    change EdgeIsEquivalence (SSet.Edge.mk'
      ((eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2).app (op ⦋1⦌)
        (r.app (op ⦋1⦌) w_e)))
    exact edgeIsEquivalence_map_mk'
      (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) hfib₂)
  refine ⟨eIso.hom ≫ lHatL, ?_⟩
  rw [← Category.assoc, ← hIso_j, Category.assoc, hlHatL, Iso.hom_inv_id_assoc]

/-- **Unconditional right-horn extension for `arrowCod` after base change `φ`** (`hext₁` in `hcart`). -/
theorem arrowCodBaseChange_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (y : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)))
    (hr_dom : r ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
      pStarProd
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspec : specialRightHornEdge f =
      ((pStarProdPrecomp
        (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
        (by
          dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
          exact pullback.lift_fst _ _ _)
        Q.obj).app (op ⦋1⦌) (pStarProdLiftOfRetraction _ Q.obj e y hy r))) :
    ∃ lHat : pullback g _ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩ := by
  let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pA := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
  let pL := internalHomPrecomp
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
  let p₂ := pullback.fst f_ell pL
  let φ : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ pullback f_ell pL :=
    (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
  have hφ : φ ≫ p₂ = pA := by
    dsimp only [φ, arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
    exact pullback.lift_fst _ _ _
  have hφ_snd : φ ≫ pullback.snd f_ell pL = (ihom (Δ[1] : SSet.{u})).map ell.hom := by
    dsimp only [φ, f_ell, pL, arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
    refine (pullback.lift_snd (f := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫
        internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (g := internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj) _ _ _).trans ?_
    change internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom =
      (ihom (Δ[1] : SSet.{u})).map ell.hom
    have hid : internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj) := by
      apply ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv ((ihom (Δ[1] : SSet.{u})).obj A.obj) A.obj).symm.injective
      dsimp only [internalHomPrecomp]
      change MonoidalClosed.uncurry ((MonoidalClosed.pre (𝟙 (Δ[1] : SSet.{u}))).app A.obj) =
        MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj))
      simp
    rw [hid, Category.id_comp]
  let u₂ := pStarProdLiftOfRetraction p₂ Q.obj e y hy r
  let u₁ := (pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u₂
  have hu₁_proj : (pStarProdProj pA Q.obj).app (op ⦋1⦌) u₁ = e := by
    change (pStarProdPrecomp φ hφ Q.obj ≫ pStarProdProj pA Q.obj).app (op ⦋1⦌) u₂ = e
    rw [pStarProdPrecomp_proj]
    exact pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r
  refine arrowCod_rightHorn_ext_of_dom_equiv A Q n g _ ?_
  intro w hw hdom_eq
  rcases pStarProdEquiv_specialRightHornEdge_eval pA n f g hcomm u₁ hspec e hu₁_proj w hw with
    ⟨w_e, hw_e_snd, heval⟩
  rw [heval]
  let φ_e : pullback (SSet.yonedaEquiv.symm e) pA ⟶ pullback (SSet.yonedaEquiv.symm e) p₂ :=
    pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) pA)
      (pullback.snd (SSet.yonedaEquiv.symm e) pA ≫ φ)
      (by rw [Category.assoc, hφ, pullback.condition])
  have hu₂_proj : SSet.yonedaEquiv.symm u₂ ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r
  have hu₁_proj_mor : SSet.yonedaEquiv.symm u₁ ≫ pStarProdProj pA Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hu₁_proj
  have hu₁_adj : pStarProdEquiv pA Q.obj (SSet.yonedaEquiv.symm e)
      ⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ =
      φ_e ≫ r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2 := by
    have hu₁_mor : SSet.yonedaEquiv.symm u₁ = SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hsub : (⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd pA Q.obj // a ≫ pStarProdProj pA Q.obj = SSet.yonedaEquiv.symm e }) =
        ⟨SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj, by
          rw [Category.assoc, pStarProdPrecomp_proj, hu₂_proj]⟩ :=
      Subtype.ext hu₁_mor
    rw [hsub]
    have hnat1 := pStarProdEquiv_natural pA Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨pStarProdPrecomp φ hφ Q.obj, pStarProdPrecomp_proj φ hφ Q.obj⟩
    rw [hnat1]
    dsimp only [pStarProdPrecomp]
    rw [Equiv.apply_symm_apply]
    have hnat2 := pStarProdEquiv_natural p₂ Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨𝟙 (pStarProd p₂ Q.obj), Category.id_comp _⟩
    have hcomm_pb : pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) pA ≫ SSet.yonedaEquiv.symm u₂)
        (pullback.snd (SSet.yonedaEquiv.symm e) pA)
        (by rw [Category.assoc, hu₂_proj, pullback.condition]) ≫
        pullback.lift (pullback.fst (pStarProdProj p₂ Q.obj) pA)
          (pullback.snd (pStarProdProj p₂ Q.obj) pA ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]) =
        φ_e ≫ pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₂ ≫ SSet.yonedaEquiv.symm u₂)
          (pullback.snd (SSet.yonedaEquiv.symm e) p₂)
          (by rw [Category.assoc, hu₂_proj, pullback.condition]) := by
      apply pullback.hom_ext <;> simp [φ_e]
    rw [← Category.assoc, hcomm_pb, Category.assoc, ← hnat2]
    congr 1
    have hsub2 : (⟨SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj), by
          rw [Category.comp_id, hu₂_proj]⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₂ Q.obj // a ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e }) =
        (pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) := by
      apply Subtype.ext
      calc
        SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj) = SSet.yonedaEquiv.symm u₂ := Category.comp_id _
        _ = ((pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
              (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2)).1 :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
    rw [hsub2, Equiv.apply_symm_apply]
  rw [hu₁_adj]
  have hfe : SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e) ≫ f_ell =
      SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let fibIso : pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e)) p₂ ≅
      pullback (SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e))) pL :=
    pullbackBaseIso f_ell pL _ ≪≫ eqToIso (congrArg (fun k ↦ pullback k pL) hfe)
  have hrw_dom : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌)
        (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e)))) := by
    have hsnd_fib : fibIso.hom ≫ pullback.snd _ pL = pullback.snd _ p₂ ≫ pullback.snd f_ell pL := by
      dsimp only [fibIso, pullbackBaseIso, Iso.trans_hom, eqToIso.hom]
      have htrans : ∀ {k₁ k₂ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
          eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.snd k₂ pL = pullback.snd k₁ pL := by
        intro k₁ k₂ hk; subst hk; simp
      rw [Category.assoc, htrans hfe, pullback.lift_snd]
    have hnat_ell : (ihom (Δ[1] : SSet.{u})).map ell.hom ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj =
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj ≫
          (ihom (Δ[0] : SSet.{u})).map ell.hom := by
      dsimp only [internalHomPrecomp]
      exact ((MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).naturality ell.hom).symm
    have h1 : (pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌)
        (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e)) =
        ((ihom (Δ[0] : SSet.{u})).map ell.hom).app (op ⦋1⦌)
          ((pullback.snd g pA ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj).app (op ⦋1⦌)
            ((pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g pA)).app (op ⦋1⦌) w)) := by
      change (φ_e ≫ r ≫ fibIso.hom ≫ pullback.snd _ pL ≫
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj).app (op ⦋1⦌) w_e = _
      rw [← Category.assoc fibIso.hom, hsnd_fib, Category.assoc, hr_dom]
      rw [← Category.assoc φ_e, pullback.lift_snd, Category.assoc, ← Category.assoc φ, hφ_snd,
        hnat_ell, ← Category.assoc]
      change ((ihom (Δ[0] : SSet.{u})).map ell.hom).app (op ⦋1⦌)
        ((internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj).app (op ⦋1⦌)
          ((pullback.snd _ pA).app (op ⦋1⦌) w_e)) = _
      rw [hw_e_snd]; rfl
    rw [h1]
    exact edgeIsEquivalence_map_mk' ((ihom (Δ[0] : SSet.{u})).map ell.hom) hdom_eq
  have hfibL : EdgeIsEquivalence (SSet.Edge.mk' (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e))) :=
    arrowCodFiber_edgeIsEquivalence_of_dom L _ _ hrw_dom
  have hfib₂ : EdgeIsEquivalence (SSet.Edge.mk' ((φ_e ≫ r).app (op ⦋1⦌) w_e)) := by
    have hback := edgeIsEquivalence_map_mk' fibIso.inv hfibL
    have heq : fibIso.inv.app (op ⦋1⦌) (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e)) =
        (φ_e ≫ r).app (op ⦋1⦌) w_e := by
      change (fibIso.hom ≫ fibIso.inv).app (op ⦋1⦌) _ = _
      rw [fibIso.hom_inv_id]; rfl
    exact heq ▸ hback
  exact edgeIsEquivalence_map_mk'
    (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) hfib₂

/-- **Unconditional `hcart` for `arrowCod` (`δ 0`)**:
discharges the `hcart` hypothesis of
`mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice` unconditionally for any
morphism `ell : A ⟶ L` of quasicategories and any target quasicategory `Q`. -/
theorem arrowCod_hcart_unconditional
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (y : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ 0 e) :
    ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 0 u = y ∧
      IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCartesianEdge
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
          Q.obj)
        ((pStarProdPrecomp
          (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
          (by
            dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
            exact pullback.lift_fst _ _ _)
          Q.obj).app (op ⦋1⦌) u) := by
  obtain ⟨r, hr, hr_dom⟩ := arrowCodPullback_targetFiber_retraction_preserving_dom ell e
  exact hcart_unmarked_of_retraction_and_rightHorn_ext
    (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
    (by
      dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
      exact pullback.lift_fst _ _ _)
    Q e y hy r hr
    (fun n f g hcomm hspec ↦ arrowCodPullback_rightHorn_ext ell Q e y hy r hr_dom n f g hcomm hspec)
    (fun n f g hcomm hspec ↦ arrowCodBaseChange_rightHorn_ext ell Q e y hy r hr_dom n f g hcomm hspec)

/-- **Unconditional `directDG_iteratedTargetVertical_hcart`**:
discharges the `hcart` parameter of
`directDG_iteratedTargetVerticalLocalization_of_fiberwise_overSlice` unconditionally. -/
theorem directDG_iteratedTargetVertical_hcart (Q : SSet.QCat.{1}) :
    let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
    let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
    let ell : A ⟶ L :=
      functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
    ∀ (e : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌)
      (y : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) L.obj))
        Q.obj) _⦋0⦌)
      (_hy : (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ 0 e),
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u) := by
  dsimp only
  intro e y hy
  exact arrowCod_hcart_unconditional
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) Q e y hy

end ArrowCodRightHornExtension

/-! ## Section 3: Unconditional Left-Horn Extensions and `hcoCart` for `arrowDom` (`δ 1`) -/

section ArrowDomLeftHornExtension

/-- Directed deformation retraction `θ_dom : Δ[1] ⊗ Δ[n + 2] ⟶ Δ[n + 2]` sending `(0, 1)`
to `0` and fixing all other vertices. -/
private def thetaDom (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦
          if (SSet.stdSimplex.objEquiv p.1 a).val = 0 ∧
              (SSet.stdSimplex.objEquiv p.2 a).val = 1
          then (0 : Fin (n + 3))
          else SSet.stdSimplex.objEquiv p.2 a,
        fun a b hab ↦ by
          have hs : (SSet.stdSimplex.objEquiv p.1 a).val ≤ (SSet.stdSimplex.objEquiv p.1 b).val :=
            (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
          have ht : (SSet.stdSimplex.objEquiv p.2 a).val ≤ (SSet.stdSimplex.objEquiv p.2 b).val :=
            (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
          by_cases ha : (SSet.stdSimplex.objEquiv p.1 a).val = 0 ∧
              (SSet.stdSimplex.objEquiv p.2 a).val = 1
          · simp only [ha, and_self, ↓reduceIte]; exact Fin.zero_le _
          · simp only [ha, ↓reduceIte]
            by_cases hb : (SSet.stdSimplex.objEquiv p.1 b).val = 0 ∧
                (SSet.stdSimplex.objEquiv p.2 b).val = 1
            · simp only [hb, and_self, ↓reduceIte]
              have hsa0 : (SSet.stdSimplex.objEquiv p.1 a).val = 0 := by omega
              have hta_ne : (SSet.stdSimplex.objEquiv p.2 a).val ≠ 1 := fun h ↦ ha ⟨hsa0, h⟩
              have hta0 : (SSet.stdSimplex.objEquiv p.2 a).val = 0 := by omega
              exact Fin.le_def.2 (by omega)
            · simp only [hb, ↓reduceIte]; exact Fin.le_def.2 ht⟩)
  naturality {_U _V} φ := by
    apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
    apply SSet.stdSimplex.ext; intro a; rfl

private lemma thetaDom_at_one (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (t : (Δ[n + 2] : SSet.{u}).obj U) :
    (thetaDom n).app U
      ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), t) = t := by
  apply SSet.stdSimplex.ext; intro a; apply Fin.ext
  let s1 : (Δ[1] : SSet.{u}).obj U :=
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
      (SSet.stdSimplex.const 0 0 U)
  have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
  change (if (SSet.stdSimplex.objEquiv s1 a).val = 0 ∧ (SSet.stdSimplex.objEquiv t a).val = 1
    then (0 : Fin (n + 3)) else SSet.stdSimplex.objEquiv t a).val = (SSet.stdSimplex.objEquiv t a).val
  rw [h1]; simp

private lemma thetaDom_at_zero_mem_horn (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (t : (Δ[n + 2] : SSet.{u}).obj U) :
    (thetaDom n).app U
      ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), t) ∈
      (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U := by
  rw [SSet.mem_horn_iff_notMem_range]
  refine ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
  rintro ⟨a, ha⟩
  have hv := congrArg Fin.val ha
  let s0 : (Δ[1] : SSet.{u}).obj U :=
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
      (SSet.stdSimplex.const 0 0 U)
  have h0 : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
  change (if (SSet.stdSimplex.objEquiv s0 a).val = 0 ∧ (SSet.stdSimplex.objEquiv t a).val = 1
    then (0 : Fin (n + 3)) else SSet.stdSimplex.objEquiv t a).val = 1 at hv
  rw [h0] at hv
  by_cases ht : (SSet.stdSimplex.objEquiv t a).val = 1
  · simp [ht] at hv
  · simp [ht] at hv

private lemma thetaDom_mem_horn_of_mem (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj U) (t : (Δ[n + 2] : SSet.{u}).obj U)
    (ht : t ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U) :
    (thetaDom n).app U (s, t) ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj U := by
  rw [SSet.mem_horn_iff_notMem_range] at ht ⊢
  rcases ht with ⟨j, hjne, hnot⟩
  refine ⟨j, hjne, ?_⟩
  rintro ⟨a, ha⟩
  have hv := congrArg Fin.val ha
  change (if (SSet.stdSimplex.objEquiv s a).val = 0 ∧ (SSet.stdSimplex.objEquiv t a).val = 1
    then (0 : Fin (n + 3)) else SSet.stdSimplex.objEquiv t a).val = j.val at hv
  by_cases hcond : (SSet.stdSimplex.objEquiv s a).val = 0 ∧
      (SSet.stdSimplex.objEquiv t a).val = 1
  · simp only [hcond, and_self, ↓reduceIte] at hv
    exact hjne (Fin.ext hv.symm)
  · simp only [hcond, ↓reduceIte] at hv
    exact hnot ⟨a, Fin.ext hv⟩

private lemma thetaDom_of_ne_one (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj U) (t : (Δ[n + 2] : SSet.{u}).obj U)
    (hne : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv t a).val ≠ 1) :
    (thetaDom n).app U (s, t) = t := by
  apply SSet.stdSimplex.ext; intro a; apply Fin.ext
  change (if (SSet.stdSimplex.objEquiv s a).val = 0 ∧ (SSet.stdSimplex.objEquiv t a).val = 1
    then (0 : Fin (n + 3)) else SSet.stdSimplex.objEquiv t a).val = (SSet.stdSimplex.objEquiv t a).val
  simp [hne a]

/-- Monotone collapse `mDom : Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(0, 0) ↦ 0`, `(1, 0) ↦ 1`,
`(0, 1), (1, 1) ↦ 2`. -/
private def mDom :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦
          if (SSet.stdSimplex.objEquiv p.2 a).val = 1 then (2 : Fin 3)
          else if (SSet.stdSimplex.objEquiv p.1 a).val = 0 then (0 : Fin 3)
          else (1 : Fin 3),
        fun a b hab ↦ by
          have hs : (SSet.stdSimplex.objEquiv p.1 a).val ≤ (SSet.stdSimplex.objEquiv p.1 b).val :=
            (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
          have ht : (SSet.stdSimplex.objEquiv p.2 a).val ≤ (SSet.stdSimplex.objEquiv p.2 b).val :=
            (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
          have htb_lt : (SSet.stdSimplex.objEquiv p.2 b).val < 2 := (SSet.stdSimplex.objEquiv p.2 b).isLt
          by_cases htb : (SSet.stdSimplex.objEquiv p.2 b).val = 1
          · simp only [htb, ↓reduceIte]
            by_cases hta : (SSet.stdSimplex.objEquiv p.2 a).val = 1
            · simp only [hta, ↓reduceIte]; exact le_rfl
            · simp only [hta, ↓reduceIte]
              by_cases hsa : (SSet.stdSimplex.objEquiv p.1 a).val = 0 <;> simp [hsa]
          · have hta : (SSet.stdSimplex.objEquiv p.2 a).val ≠ 1 := by omega
            simp only [hta, htb, ↓reduceIte]
            by_cases hsa : (SSet.stdSimplex.objEquiv p.1 a).val = 0
            · simp only [hsa, ↓reduceIte]
              by_cases hsb : (SSet.stdSimplex.objEquiv p.1 b).val = 0
              · simp only [hsb, ↓reduceIte]; exact le_rfl
              · simp only [hsb, ↓reduceIte]; decide
            · have hsb : (SSet.stdSimplex.objEquiv p.1 b).val ≠ 0 := by omega
              simp only [hsa, hsb, ↓reduceIte]; exact le_rfl⟩)
  naturality {_U _V} φ := by
    apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
    apply SSet.stdSimplex.ext; intro a; rfl

private lemma mDom_comp_sigma0 :
    mDom.{u} ≫ SSet.stdSimplex.σ (0 : Fin 2) = CartesianMonoidalCategory.snd _ _ := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
  apply SSet.stdSimplex.ext; intro a; apply Fin.ext
  have ht_lt : (SSet.stdSimplex.objEquiv t a).val < 2 := (SSet.stdSimplex.objEquiv t a).isLt
  change (SimplexCategory.σ (0 : Fin 2)
    (if (SSet.stdSimplex.objEquiv t a).val = 1 then (2 : Fin 3)
     else if (SSet.stdSimplex.objEquiv s a).val = 0 then (0 : Fin 3) else (1 : Fin 3))).val =
    (SSet.stdSimplex.objEquiv t a).val
  by_cases ht1 : (SSet.stdSimplex.objEquiv t a).val = 1
  · simp only [ht1, ↓reduceIte]; rfl
  · simp only [ht1, ↓reduceIte]
    by_cases hs0 : (SSet.stdSimplex.objEquiv s a).val = 0
    · simp only [hs0, ↓reduceIte]; change 0 = (SSet.stdSimplex.objEquiv t a).val; omega
    · simp only [hs0, ↓reduceIte]; change 0 = (SSet.stdSimplex.objEquiv t a).val; omega

/-- Helper: `SimplexCategory.σ 0` collapses `v ≤ 1` to `0` and maps `v ≥ 1` to `v - 1`. -/
private lemma simplexSigma0_val_of_le_one (v : Fin 3) (hv : v.val ≤ 1) :
    (SimplexCategory.σ (0 : Fin 2) v).val = 0 := by
  fin_cases v <;> simp at hv ⊢ <;> rfl

private lemma simplexSigma0_val_of_ge_one (v : Fin 3) (hv : 1 ≤ v.val) :
    (SimplexCategory.σ (0 : Fin 2) v).val = v.val - 1 := by
  fin_cases v <;> simp at hv ⊢ <;> rfl

private def arrowDomSConst (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    SSet.Subcomplex (pullback g (internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)) where
  obj U := { x |
    ∀ a : Fin (U.unop.len + 1),
      (SSet.stdSimplex.objEquiv ((pullback.fst g _).app U x) a).val ≠ 1 }
  map {_U _V} φ x hx a := by
    have hnat : (pullback.fst g _).app _V ((pullback g _).map φ x) =
        (Δ[n + 2] : SSet.{u}).map φ ((pullback.fst g _).app _U x) :=
      NatTrans.naturality_apply (pullback.fst g _) φ x
    change (SSet.stdSimplex.objEquiv (((pullback.fst g _).app _) ((pullback g _).map φ x)) a).val ≠ 1
    rw [hnat]
    exact hx (φ.unop.toOrderHom a)

private lemma arrowDom_pullback_exists_phi (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let S_const := arrowDomSConst X n g
    let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
      ((Δ[1] : SSet.{u}) ◁ pullback.snd g p) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X.obj
    let ev0 : (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj ⟶ X.obj :=
      (ihom.ev (Δ[0] : SSet.{u})).app X.obj
    ∃ Φ : (Δ[2] : SSet.{u}) ⊗ E ⟶ X.obj,
      ((Δ[2] : SSet.{u}) ◁ S_const.ι) ≫ Φ =
        (SSet.stdSimplex.σ (0 : Fin 2) ▷ (S_const : SSet.{u})) ≫
          ((Δ[1] : SSet.{u}) ◁ S_const.ι) ≫ evE ∧
      (∀ {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
          (hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1) (x : E.obj U),
        Φ.app U (α, x) = ev0.app U (SSet.stdSimplex.const 0 0 U,
          g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x)))) ∧
      (∀ {U : SimplexCategoryᵒᵖ} (α : (Δ[2] : SSet.{u}).obj U)
          (hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val) (x : E.obj U),
        Φ.app U (α, x) = evE.app U (hornTwoOneGeOne α hge, x)) := by
  dsimp only
  have : SSet.Quasicategory X.obj := X.property
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let S_const := arrowDomSConst X n g
  let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
    ((Δ[1] : SSet.{u}) ◁ pullback.snd g p) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X.obj
  let ev0 : (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj ⟶ X.obj :=
    (ihom.ev (Δ[0] : SSet.{u})).app X.obj
  have hcompat : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      evE.app U
        ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U), x) =
      ev0.app U
        (SSet.stdSimplex.const 0 0 U,
          g.app U ((pullback.fst g p).app U x)) := by
    intro U x
    have hpre := MonoidalClosed.uncurry_pre
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    rw [MonoidalClosed.uncurry_eq] at hpre
    have hpt : ((ihom.ev (Δ[0] : SSet.{u})).app X.obj).app U
        (SSet.stdSimplex.const 0 0 U, p.app U ((pullback.snd g p).app U x)) =
      ((ihom.ev (Δ[1] : SSet.{u})).app X.obj).app U
        ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U), (pullback.snd g p).app U x) :=
      congrArg (fun ψ ↦ ψ.app U (SSet.stdSimplex.const 0 0 U, (pullback.snd g p).app U x)) hpre
    have hpb := congrArg (fun ψ ↦ ψ.app U x) (pullback.condition (f := g) (g := p))
    exact hpt.symm.trans (congrArg (fun b ↦ ((ihom.ev (Δ[0] : SSet.{u})).app X.obj).app U
      (SSet.stdSimplex.const 0 0 U, b)) hpb.symm)
  let hornMap : (SSet.horn.{u} 2 (1 : Fin 3) : SSet.{u}) ⊗ E ⟶ X.obj :=
    { app := fun U ↦ TypeCat.ofHom fun ⟨⟨α, hα⟩, x⟩ ↦
        if hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val then
          evE.app U (hornTwoOneGeOne α hge, x)
        else
          have hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1 :=
            ((mem_horn_two_one_iff α).1 hα).resolve_right hge
          ev0.app U
            (SSet.stdSimplex.const 0 0 U,
              g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x)))
      naturality := fun {U V} φ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, x⟩
        by_cases hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val
        · have hge' : ∀ b : Fin (V.unop.len + 1),
              1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val :=
            fun b ↦ hge (φ.unop.toOrderHom b)
          change (if h : _ then evE.app V (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) h, E.map φ x) else _) =
            X.obj.map φ (if h : _ then evE.app U (hornTwoOneGeOne α h, x) else _)
          rw [dite_eq_left_of_eq_true (eq_true hge'), dite_eq_left_of_eq_true (eq_true hge)]
          exact NatTrans.naturality_apply evE φ ((hornTwoOneGeOne α hge, x) : ((Δ[1] : SSet.{u}) ⊗ E).obj U)
        · have hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1 :=
            ((mem_horn_two_one_iff α).1 hα).resolve_right hge
          have hle' : ∀ b : Fin (V.unop.len + 1),
              (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val ≤ 1 :=
            fun b ↦ hle (φ.unop.toOrderHom b)
          by_cases hge' : ∀ b : Fin (V.unop.len + 1),
              1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val
          · change (if h : _ then evE.app V (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) h, E.map φ x) else _) =
              X.obj.map φ (if h : _ then _ else ev0.app U _)
            rw [dite_eq_left_of_eq_true (eq_true hge'), dite_eq_right_of_eq_false (eq_false hge)]
            have hnat_ev0 := NatTrans.naturality_apply ev0 φ
              ((SSet.stdSimplex.const 0 0 U,
                g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x))) :
                ((Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj).obj U)
            have hnat_g := NatTrans.naturality_apply g φ
              ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x))
            have hnat_th := NatTrans.naturality_apply (thetaDom n) φ
              ((hornTwoOneLeOne α hle, (pullback.fst g p).app U x) : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj U)
            have hnat_fst := NatTrans.naturality_apply (pullback.fst g p) φ x
            rw [hornTwoOneGeOne_of_le _ hle' hge', hcompat (E.map φ x), ← hnat_ev0]
            refine congrArg (ev0.app V) (Prod.ext (by apply SSet.stdSimplex.ext; intro b; rfl) ?_)
            change g.app V ((pullback.fst g p).app V (E.map φ x)) =
              ((ihom (Δ[0] : SSet.{u})).obj X.obj).map φ
                (g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x)))
            rw [← hnat_g, ← hnat_th]
            refine congrArg (g.app V) ?_
            have hle_eq : (Δ[1] : SSet.{u}).map φ (hornTwoOneLeOne α hle) =
                hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle' := by
              apply SSet.stdSimplex.ext; intro b; rfl
            change (pullback.fst g p).app V (E.map φ x) =
              (thetaDom n).app V ((Δ[1] : SSet.{u}).map φ (hornTwoOneLeOne α hle),
                (Δ[n + 2] : SSet.{u}).map φ ((pullback.fst g p).app U x))
            rw [hle_eq, hornTwoOneLeOne_of_ge _ hle' hge', ← hnat_fst, thetaDom_at_one]
          · change (if h : ∀ b : Fin (V.unop.len + 1),
                1 ≤ (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{u}).map φ α) b).val then
                evE.app V (hornTwoOneGeOne ((Δ[2] : SSet.{u}).map φ α) h, E.map φ x)
              else ev0.app V (SSet.stdSimplex.const 0 0 V,
                g.app V ((thetaDom n).app V (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle',
                  (pullback.fst g p).app V (E.map φ x))))) =
              X.obj.map φ (if h : ∀ a : Fin (U.unop.len + 1),
                1 ≤ (SSet.stdSimplex.objEquiv α a).val then
                evE.app U (hornTwoOneGeOne α h, x)
              else ev0.app U (SSet.stdSimplex.const 0 0 U,
                g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x))))
            rw [dite_eq_right (fun h ↦ absurd h hge'), dite_eq_right (fun h ↦ absurd h hge)]
            have hnat_ev0 := NatTrans.naturality_apply ev0 φ
              ((SSet.stdSimplex.const 0 0 U,
                g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x))) :
                ((Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj).obj U)
            have hnat_g := NatTrans.naturality_apply g φ
              ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x))
            have hnat_th := NatTrans.naturality_apply (thetaDom n) φ
              ((hornTwoOneLeOne α hle, (pullback.fst g p).app U x) : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj U)
            have hnat_fst := NatTrans.naturality_apply (pullback.fst g p) φ x
            rw [← hnat_ev0]
            refine congrArg (ev0.app V) (Prod.ext (by apply SSet.stdSimplex.ext; intro b; rfl) ?_)
            change g.app V ((thetaDom n).app V (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle',
                (pullback.fst g p).app V (E.map φ x))) =
              ((ihom (Δ[0] : SSet.{u})).obj X.obj).map φ
                (g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x)))
            rw [← hnat_g, ← hnat_th]
            refine congrArg (g.app V) ?_
            change (thetaDom n).app V (hornTwoOneLeOne ((Δ[2] : SSet.{u}).map φ α) hle',
                (pullback.fst g p).app V (E.map φ x)) =
              (thetaDom n).app V ((Δ[1] : SSet.{u}).map φ (hornTwoOneLeOne α hle),
                (Δ[n + 2] : SSet.{u}).map φ ((pullback.fst g p).app U x))
            rw [← hnat_fst]
            exact congrArg (fun s' ↦ (thetaDom n).app V (s', _))
              (by apply SSet.stdSimplex.ext; intro b; rfl) }
  let constFill : (Δ[2] : SSet.{u}) ⊗ (S_const : SSet.{u}) ⟶ X.obj :=
    (SSet.stdSimplex.σ (0 : Fin 2) ▷ (S_const : SSet.{u})) ≫
      ((Δ[1] : SSet.{u}) ◁ S_const.ι) ≫ evE
  have hsq_curry : CommSq (MonoidalClosed.curry constFill) S_const.ι
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj)
      (MonoidalClosed.curry hornMap) := by
    constructor
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨⟨α, hα⟩, ⟨x, hx⟩⟩
    change evE.app U ((SSet.stdSimplex.σ (0 : Fin 2)).app U α, x) =
      if hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val then
        evE.app U (hornTwoOneGeOne α hge, x)
      else
        have hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1 :=
          ((mem_horn_two_one_iff α).1 hα).resolve_right hge
        ev0.app U
          (SSet.stdSimplex.const 0 0 U,
            g.app U ((thetaDom n).app U (hornTwoOneLeOne α hle, (pullback.fst g p).app U x)))
    by_cases hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val
    · rw [dite_eq_left_of_eq_true (eq_true hge)]
      refine congrArg (fun s ↦ evE.app U (s, x)) ?_
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext
      exact simplexSigma0_val_of_ge_one (SSet.stdSimplex.objEquiv α a) (hge a)
    · have hle : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α a).val ≤ 1 :=
        ((mem_horn_two_one_iff α).1 hα).resolve_right hge
      rw [dite_eq_right_of_eq_false (eq_false hge)]
      dsimp only
      have hsig0 : (SSet.stdSimplex.σ (0 : Fin 2)).app U α =
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
            (SSet.stdSimplex.const 0 0 U) := by
        apply SSet.stdSimplex.ext; intro a; apply Fin.ext
        exact simplexSigma0_val_of_le_one (SSet.stdSimplex.objEquiv α a) (hle a)
      rw [hsig0, hcompat x, thetaDom_of_ne_one n (hornTwoOneLeOne α hle) ((pullback.fst g p).app U x) hx]
  have : HasLiftingProperty S_const.ι ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app X.obj) :=
    pre_mem_monomorphisms_rlp innerAnodyneCartesianPushoutProduct
      (SSet.innerAnodyneExtensions.horn_ι (n := 2) (i := (1 : Fin 3)) (by decide) (by decide))
      S_const.ι (MorphismProperty.monomorphisms.infer_property S_const.ι)
  let Φ : (Δ[2] : SSet.{u}) ⊗ E ⟶ X.obj := MonoidalClosed.uncurry hsq_curry.lift
  have hΦ_horn : ((SSet.horn.{u} 2 (1 : Fin 3)).ι ▷ E) ≫ Φ = hornMap := by
    dsimp only [Φ]
    rw [← MonoidalClosed.uncurry_pre_app, hsq_curry.fac_right, MonoidalClosed.uncurry_curry]
  have hΦ_const : ((Δ[2] : SSet.{u}) ◁ S_const.ι) ≫ Φ = constFill := by
    dsimp only [Φ]
    rw [← MonoidalClosed.uncurry_natural_left, hsq_curry.fac_left, MonoidalClosed.uncurry_curry]
  refine ⟨Φ, hΦ_const, ?_, ?_⟩
  · intro U α hle x
    have hα : α ∈ (SSet.horn.{u} 2 (1 : Fin 3)).obj U := (mem_horn_two_one_iff α).2 (Or.inl hle)
    have hpt := congrArg (fun ψ ↦ ψ.app U (⟨α, hα⟩, x)) hΦ_horn
    change Φ.app U (α, x) = _ at hpt
    rw [hpt]
    change (if hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val then
        evE.app U (hornTwoOneGeOne α hge, x)
      else ev0.app U (SSet.stdSimplex.const 0 0 U,
        g.app U ((thetaDom n).app U (hornTwoOneLeOne α _, (pullback.fst g p).app U x)))) = _
    by_cases hge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val
    · rw [dite_eq_left_of_eq_true (eq_true hge), hornTwoOneGeOne_of_le α hle hge, hcompat x,
        hornTwoOneLeOne_of_ge α hle hge, thetaDom_at_one]
    · rw [dite_eq_right_of_eq_false (eq_false hge)]
  · intro U α hge x
    have hα : α ∈ (SSet.horn.{u} 2 (1 : Fin 3)).obj U := (mem_horn_two_one_iff α).2 (Or.inr hge)
    have hpt := congrArg (fun ψ ↦ ψ.app U (⟨α, hα⟩, x)) hΦ_horn
    change Φ.app U (α, x) = _ at hpt
    rw [hpt]
    change (if h : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α a).val then
        evE.app U (hornTwoOneGeOne α h, x)
      else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hge)]

private lemma arrowDom_pullback_exists_HE (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let S_const := arrowDomSConst X n g
    ∃ H_E : (Δ[1] : SSet.{u}) ⊗ E ⟶ E,
      H_E ≫ pullback.fst g p = ((Δ[1] : SSet.{u}) ◁ pullback.fst g p) ≫ thetaDom n ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫ H_E = 𝟙 E ∧
      ((Δ[1] : SSet.{u}) ◁ S_const.ι) ≫ H_E = CartesianMonoidalCategory.snd _ _ ≫ S_const.ι ∧
      H_E ≫ pullback.snd g p ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj =
        CartesianMonoidalCategory.snd _ _ ≫ pullback.snd g p ≫
          internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let S_const := arrowDomSConst X n g
  let evE : (Δ[1] : SSet.{u}) ⊗ E ⟶ X.obj :=
    ((Δ[1] : SSet.{u}) ◁ pullback.snd g p) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X.obj
  let ev0 : (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X.obj ⟶ X.obj :=
    (ihom.ev (Δ[0] : SSet.{u})).app X.obj
  rcases arrowDom_pullback_exists_phi X n g with ⟨Φ, hΦ_const, hΦ_le, hΦ_ge⟩
  let Γ : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ E) ⟶ X.obj :=
    (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) E).inv ≫
      ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ▷ E) ≫
      (mDom.{u} ▷ E) ≫ Φ
  let H_E_fst : (Δ[1] : SSet.{u}) ⊗ E ⟶ (Δ[n + 2] : SSet.{u}) :=
    ((Δ[1] : SSet.{u}) ◁ pullback.fst g p) ≫ thetaDom n
  let H_E_snd : (Δ[1] : SSet.{u}) ⊗ E ⟶ (ihom (Δ[1] : SSet.{u})).obj X.obj :=
    MonoidalClosed.curry Γ
  have hH_E_cond : H_E_fst ≫ g = H_E_snd ≫ p := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [p, internalHomPrecomp, H_E_snd]
    rw [MonoidalClosed.uncurry_pre_app]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨c0, ⟨s, x⟩⟩
    have hc0 : c0 = SSet.stdSimplex.const 0 0 U := by
      apply SSet.stdSimplex.ext; intro a; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    subst hc0
    let α2 : (Δ[2] : SSet.{u}).obj U :=
      mDom.app U (s, (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U))
    have hα2_le : ∀ a : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv α2 a).val ≤ 1 := by
      intro a
      let s0 : (Δ[1] : SSet.{u}).obj U :=
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U)
      have h0 : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
      change (if (SSet.stdSimplex.objEquiv s0 a).val = 1 then (2 : Fin 3)
        else if (SSet.stdSimplex.objEquiv s a).val = 0 then (0 : Fin 3) else (1 : Fin 3)).val ≤ 1
      rw [h0]; by_cases hs : (SSet.stdSimplex.objEquiv s a).val = 0 <;> simp [hs]
    change ev0.app U (SSet.stdSimplex.const 0 0 U, g.app U ((thetaDom n).app U (s, (pullback.fst g p).app U x))) =
      Φ.app U (α2, x)
    rw [hΦ_le α2 hα2_le x]
    have hs_eq : hornTwoOneLeOne α2 hα2_le = s := by
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext
      let s0 : (Δ[1] : SSet.{u}).obj U :=
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U)
      have h0 : (SSet.stdSimplex.objEquiv s0 a).val = 0 := rfl
      have hs_lt : (SSet.stdSimplex.objEquiv s a).val < 2 := (SSet.stdSimplex.objEquiv s a).isLt
      change (if (SSet.stdSimplex.objEquiv s0 a).val = 1 then (2 : Fin 3)
        else if (SSet.stdSimplex.objEquiv s a).val = 0 then (0 : Fin 3) else (1 : Fin 3)).val =
        (SSet.stdSimplex.objEquiv s a).val
      rw [h0]; by_cases hs : (SSet.stdSimplex.objEquiv s a).val = 0
      · simp [hs]
      · simp [hs]; omega
    rw [hs_eq]
  let H_E : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := pullback.lift H_E_fst H_E_snd hH_E_cond
  refine ⟨H_E, pullback.lift_fst _ _ _, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      have h1 : (SSet.const stdSimplex1Vertex1 : E ⟶ (Δ[1] : SSet.{u})).app U x =
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
            (SSet.stdSimplex.const 0 0 U) := by
        apply SSet.stdSimplex.ext; intro a; rfl
      change (thetaDom n).app U ((SSet.const stdSimplex1Vertex1).app U x, (pullback.fst g p).app U x) = _
      rw [h1, thetaDom_at_one]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [H_E_snd]
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩
      let α2 : (Δ[2] : SSet.{u}).obj U := mDom.app U ((SSet.const stdSimplex1Vertex1).app U x, t)
      have hα2_ge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α2 a).val := by
        intro a
        let s1 : (Δ[1] : SSet.{u}).obj U := (SSet.const stdSimplex1Vertex1 : E ⟶ (Δ[1] : SSet.{u})).app U x
        have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
        change 1 ≤ (if (SSet.stdSimplex.objEquiv t a).val = 1 then (2 : Fin 3)
          else if (SSet.stdSimplex.objEquiv s1 a).val = 0 then (0 : Fin 3) else (1 : Fin 3)).val
        rw [h1]; by_cases ht : (SSet.stdSimplex.objEquiv t a).val = 1 <;> simp [ht]
      change Φ.app U (α2, x) = evE.app U (t, x)
      rw [hΦ_ge α2 hα2_ge x]
      have ht_eq : hornTwoOneGeOne α2 hα2_ge = t := by
        apply SSet.stdSimplex.ext; intro a; apply Fin.ext
        let s1 : (Δ[1] : SSet.{u}).obj U := (SSet.const stdSimplex1Vertex1 : E ⟶ (Δ[1] : SSet.{u})).app U x
        have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
        have ht_lt : (SSet.stdSimplex.objEquiv t a).val < 2 := (SSet.stdSimplex.objEquiv t a).isLt
        change (if (SSet.stdSimplex.objEquiv t a).val = 1 then (2 : Fin 3)
          else if (SSet.stdSimplex.objEquiv s1 a).val = 0 then (0 : Fin 3) else (1 : Fin 3)).val - 1 =
          (SSet.stdSimplex.objEquiv t a).val
        rw [h1]; by_cases ht : (SSet.stdSimplex.objEquiv t a).val = 1
        · simp [ht]
        · simp [ht]; omega
      rw [ht_eq]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, ⟨x, hx⟩⟩
      exact thetaDom_of_ne_one n s ((pullback.fst g p).app U x) hx
    · rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [H_E_snd]
      rw [MonoidalClosed.uncurry_curry]
      have hcomp_s : ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ S_const.ι)) ≫ Γ =
          (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (S_const : SSet.{u})).inv ≫
            ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ▷ (S_const : SSet.{u})) ≫
            (mDom.{u} ▷ (S_const : SSet.{u})) ≫ (((Δ[2] : SSet.{u}) ◁ S_const.ι) ≫ Φ) := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨s, ⟨x, hx⟩⟩⟩; rfl
      rw [hcomp_s, hΦ_const]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨s, ⟨x, hx⟩⟩⟩
      have hm := congrArg (fun ψ ↦ ψ.app U (s, t)) mDom_comp_sigma0.{u}
      change evE.app U ((SSet.stdSimplex.σ (0 : Fin 2)).app U (mDom.app U (s, t)), x) =
        evE.app U (t, x)
      exact congrArg (fun u ↦ evE.app U (u, x)) hm
  · apply MonoidalClosed.uncurry_injective
    rw [← Category.assoc H_E, ← Category.assoc (CartesianMonoidalCategory.snd _ _)]
    change MonoidalClosed.uncurry ((H_E ≫ pullback.snd g p) ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app X.obj) =
      MonoidalClosed.uncurry ((CartesianMonoidalCategory.snd _ _ ≫ pullback.snd g p) ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))).app X.obj)
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app, pullback.lift_snd]
    dsimp only [H_E_snd]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨c0, ⟨s, x⟩⟩
    have hc0 : c0 = SSet.stdSimplex.const 0 0 U := by
      apply SSet.stdSimplex.ext; intro a; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    subst hc0
    let α2 : (Δ[2] : SSet.{u}).obj U :=
      mDom.app U (s, (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U))
    have hα2_ge : ∀ a : Fin (U.unop.len + 1), 1 ≤ (SSet.stdSimplex.objEquiv α2 a).val := by
      intro a
      let s1 : (Δ[1] : SSet.{u}).obj U :=
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
          (SSet.stdSimplex.const 0 0 U)
      have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
      change 1 ≤ (if (SSet.stdSimplex.objEquiv s1 a).val = 1 then (2 : Fin 3)
        else if (SSet.stdSimplex.objEquiv s a).val = 0 then (0 : Fin 3) else (1 : Fin 3)).val
      rw [h1]; simp
    change Φ.app U (α2, x) =
      evE.app U ((SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U), x)
    rw [hΦ_ge α2 hα2_ge x]
    refine congrArg (fun t ↦ evE.app U (t, x)) ?_
    apply SSet.stdSimplex.ext; intro a; apply Fin.ext
    let s1 : (Δ[1] : SSet.{u}).obj U :=
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
        (SSet.stdSimplex.const 0 0 U)
    have h1 : (SSet.stdSimplex.objEquiv s1 a).val = 1 := rfl
    change (if (SSet.stdSimplex.objEquiv s1 a).val = 1 then (2 : Fin 3)
      else if (SSet.stdSimplex.objEquiv s a).val = 0 then (0 : Fin 3) else (1 : Fin 3)).val - 1 = 1
    rw [h1]; simp

private lemma arrowDom_pullback_exists_rho_HH (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj)
    (H_E : (Δ[1] : SSet.{u}) ⊗ pullback g (internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶
      pullback g (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj))
    (hH_E_fst : H_E ≫ pullback.fst g _ = ((Δ[1] : SSet.{u}) ◁ pullback.fst g _) ≫ thetaDom n) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let H := pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
    let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
    ∃ (ρ : E ⟶ H) (H_H : (Δ[1] : SSet.{u}) ⊗ H ⟶ H),
      H_H ≫ j = ((Δ[1] : SSet.{u}) ◁ j) ≫ H_E ∧
      ρ ≫ j = CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H_E := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let H := pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
  let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
  let ρ_fst : E ⟶ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3)) : SSet.{u}) :=
    SSet.Subcomplex.lift
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (pullback.fst g p) ≫ thetaDom n)
      (by
        rintro U _ ⟨x, rfl⟩
        have h0 : (SSet.const stdSimplex1Vertex0 : E ⟶ (Δ[1] : SSet.{u})).app U x =
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})).app U
              (SSet.stdSimplex.const 0 0 U) := by
          apply SSet.stdSimplex.ext; intro a; rfl
        change (thetaDom n).app U
            ((SSet.const stdSimplex1Vertex0 : E ⟶ (Δ[1] : SSet.{u})).app U x,
              (pullback.fst g p).app U x) ∈ _
        rw [h0]
        exact thetaDom_at_zero_mem_horn n ((pullback.fst g p).app U x))
  let ρ : E ⟶ H :=
    pullback.lift ρ_fst
      (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H_E)
      (by
        refine (SSet.Subcomplex.lift_ι _ _).trans ?_
        rw [Category.assoc, hH_E_fst, ← Category.assoc]
        have hlift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫
            ((Δ[1] : SSet.{u}) ◁ pullback.fst g p) =
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (pullback.fst g p) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hlift])
  let H_H_fst : (Δ[1] : SSet.{u}) ⊗ H ⟶ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3)) : SSet.{u}) :=
    SSet.Subcomplex.lift
      (((Δ[1] : SSet.{u}) ◁ (pullback.fst (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι
        (pullback.fst g p) ≫ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι)) ≫ thetaDom n)
      (by
        rintro U _ ⟨⟨s, y⟩, rfl⟩
        let hy := (pullback.fst (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι
          (pullback.fst g p)).app U y
        change (thetaDom n).app U (s, hy.1) ∈ _
        exact thetaDom_mem_horn_of_mem n s hy.1 hy.2)
  let H_H : (Δ[1] : SSet.{u}) ⊗ H ⟶ H :=
    pullback.lift H_H_fst (((Δ[1] : SSet.{u}) ◁ j) ≫ H_E)
      (by
        refine (SSet.Subcomplex.lift_ι _ _).trans ?_
        rw [Category.assoc, hH_E_fst, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, ← pullback.condition])
  exact ⟨ρ, H_H, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _⟩

/-- **Deformation retraction on `pullback g arrowDom` over `Λ[n + 2, 0] ↪ Δ[n + 2]`**:
lifts `thetaDom n` along `arrowDom = internalHomPrecomp (δ 1) X.obj` to a homotopy
`H_H : Δ[1] ⊗ H ⟶ H` from `j ≫ ρ` (at `0`) to `𝟙 H` (at `1`) that is degenerate at every
vertex of `H` not lying over `1`, and at every vertex lying over `1` projects to
`stdSimplexEdgeZeroOne n` with degenerate `arrowCod` image in `(ihom Δ[0]).obj X.obj`. -/
private theorem arrowDom_pullback_leftHorn_deformation (X : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    let E := pullback g p
    let H := pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
    let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
    ∃ (ρ : E ⟶ H) (H_H : (Δ[1] : SSet.{u}) ⊗ H ⟶ H),
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫ H_H = j ≫ ρ ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫ H_H = 𝟙 H ∧
      ∀ z : H _⦋0⦌,
        let w : H _⦋1⦌ := H_H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
        ((SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val ≠ 1 →
          w = H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) ∧
        ((SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val = 1 →
          (pullback.fst g p).app (op ⦋1⦌) (j.app (op ⦋1⦌) w) =
            SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n) ∧
          (pullback.snd g p ≫
            internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
            (op ⦋1⦌) (j.app (op ⦋1⦌) w) =
            ((ihom (Δ[0] : SSet.{u})).obj X.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              ((pullback.snd g p ≫
                internalHomPrecomp
                  (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
                (op ⦋0⦌) (j.app (op ⦋0⦌) z))) := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let H := pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
  let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
  let S_const := arrowDomSConst X n g
  rcases arrowDom_pullback_exists_HE X n g with ⟨H_E, hH_E_fst, hH_E_one, hH_E_const, hcod_const⟩
  rcases arrowDom_pullback_exists_rho_HH X n g H_E hH_E_fst with ⟨ρ, H_H, hH_H_j, hρ_j⟩
  refine ⟨ρ, H_H, ?_, ?_, ?_⟩
  · apply (cancel_mono j).1
    rw [Category.assoc, Category.assoc, hH_H_j, hρ_j, ← Category.assoc]
    have hl : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫
        ((Δ[1] : SSet.{u}) ◁ j) =
        j ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, Category.assoc]
  · apply (cancel_mono j).1
    rw [Category.assoc, Category.id_comp, hH_H_j, ← Category.assoc]
    have hl : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫
        ((Δ[1] : SSet.{u}) ◁ j) =
        j ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, Category.assoc, hH_E_one, Category.comp_id]
  · intro z
    let pH : ((Δ[1] : SSet.{u}) ⊗ H) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    let pE : ((Δ[1] : SSet.{u}) ⊗ E) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z))
    let w : H _⦋1⦌ := H_H.app (op ⦋1⦌) pH
    have hjw : j.app (op ⦋1⦌) w = H_E.app (op ⦋1⦌) pE := by
      have h1 := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) pH) hH_H_j
      change j.app (op ⦋1⦌) w =
        H_E.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          j.app (op ⦋1⦌) (H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)) at h1
      have hnat := NatTrans.naturality_apply j (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
      exact h1.trans (congrArg (fun x ↦ H_E.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), x)) hnat)
    constructor
    · intro hne
      have hz_mem : j.app (op ⦋0⦌) z ∈ S_const.obj (op ⦋0⦌) := by
        intro a; fin_cases a; exact hne
      have hcz_mem : E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z) ∈ S_const.obj (op ⦋1⦌) :=
        S_const.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op hz_mem
      have hce := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), ⟨_, hcz_mem⟩) :
          ((Δ[1] : SSet.{u}) ⊗ (S_const : SSet.{u})).obj (op ⦋1⦌))) hH_E_const
      change H_E.app (op ⦋1⦌) pE = E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z) at hce
      have hj_eq : j.app (op ⦋1⦌) w = j.app (op ⦋1⦌) (H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) := by
        rw [hjw, hce, ← NatTrans.naturality_apply j (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z]
      exact (CategoryTheory.mono_iff_injective (j.app (op ⦋1⦌))).1 inferInstance hj_eq
    · intro hval
      constructor
      · rw [hjw]
        have hf := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) pE) hH_E_fst
        change (pullback.fst g p).app (op ⦋1⦌) (H_E.app (op ⦋1⦌) pE) =
          (thetaDom n).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (pullback.fst g p).app (op ⦋1⦌) (E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z))) at hf
        rw [hf]
        have hnat := NatTrans.naturality_apply (pullback.fst g p)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z)
        refine (congrArg (fun t ↦ (thetaDom n).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), t)) hnat).trans ?_
        apply SSet.stdSimplex.ext; intro a; apply Fin.ext
        change (if (a : Fin 2).val = 0 ∧
            (SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val = 1
          then (0 : Fin (n + 3))
          else SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val =
          (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n)) a).val
        rw [hval]
        fin_cases a
        · rfl
        · simp only [Nat.one_ne_zero, false_and, ↓reduceIte]
          exact hval
      · rw [hjw]
        have hc := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) pE) hcod_const
        change (pullback.snd g p ≫
          internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
            (op ⦋1⦌) (H_E.app (op ⦋1⦌) pE) =
          (pullback.snd g p ≫
            internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
            (op ⦋1⦌)
            (E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z)) at hc
        have hnat := NatTrans.naturality_apply (pullback.snd g p ≫
          internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (j.app (op ⦋0⦌) z)
        exact hc.trans hnat

/-- **Master left-horn extension lemma for `arrowDom`**: any map `fHat : H ⟶ Q.obj` from the
pullback of `arrowDom X` along `Λ[n + 2, 0] ↪ Δ[n + 2]` extends to `pullback g (arrowDom X)`
as soon as `fHat` sends every `1`-simplex lying over `stdSimplexEdgeZeroOne n` with equivalence
`arrowCod` image to an equivalence in `Q.obj`. -/
theorem arrowDom_leftHorn_ext_of_cod_equiv (X Q : SSet.QCat.{u}) (n : ℕ)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj)
    (fHat : pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι
      (pullback.fst g (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)) ⟶ Q.obj)
    (hcod : ∀ w : (pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι
      (pullback.fst g (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj))) _⦋1⦌,
      (pullback.fst g _).app (op ⦋1⦌)
        ((pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _)).app (op ⦋1⦌) w) =
        SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n) →
      EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd g _ ≫ internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj).app
          (op ⦋1⦌) ((pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _)).app (op ⦋1⦌) w))) →
      EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w))) :
    ∃ lHat : pullback g (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶ Q.obj,
      pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
        fHat := by
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let E := pullback g p
  let H := pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
  let j : H ⟶ E := pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)
  rcases arrowDom_pullback_leftHorn_deformation X n g with ⟨ρ, H_H, h0, h1, hpt⟩
  refine exists_extension_of_pointwise_equiv_homotopy_from_retract j Q fHat ρ (H_H ≫ fHat) ?_ ?_ ?_
  · rw [← Category.assoc, h0, Category.assoc]
  · rw [← Category.assoc, h1, Category.id_comp]
  · intro z
    let w : H _⦋1⦌ := H_H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    change EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w))
    by_cases hval : (SSet.stdSimplex.objEquiv ((pullback.fst g p).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) 0).val = 1
    · rcases (hpt z).2 hval with ⟨hedge, hdeg⟩
      refine hcod w hedge ?_
      rw [hdeg]
      have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj X.obj) :=
        canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) X
      exact edgeIsEquivalence_of_degenerate _
    · have hw : w = H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z := (hpt z).1 hval
      rw [hw]
      have hnat := NatTrans.naturality_apply fHat (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
      rw [hnat]
      have : SSet.Quasicategory Q.obj := Q.property
      exact edgeIsEquivalence_of_degenerate (fHat.app (op ⦋0⦌) z)

/-- **Cod-preserving source-fiber retraction for `arrowDom`**:
constructed directly from `arrowDom_pullback_exists_HE` on `σ 1 ≫ yonedaEquiv.symm e`, so it
strictly retracts `sourceFiberIncl (arrowDom X) e` AND preserves `arrowCod`. -/
theorem arrowDom_sourceFiber_retraction_preserving_cod (X : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌) :
    let p := internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)) p,
      sourceFiberIncl p e ≫ r = 𝟙 _ ∧
      r ≫ pullback.snd _ p ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj =
        pullback.snd _ p ≫
          internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj := by
  dsimp only
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  let g₀ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj :=
    SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e
  have hδσ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
        ext a; fin_cases a <;> rfl,
      CategoryTheory.Functor.map_id]
  let i_e : pullback (SSet.yonedaEquiv.symm e) p ⟶ pullback g₀ p :=
    pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ SSet.stdSimplex.δ (2 : Fin 3))
      (pullback.snd (SSet.yonedaEquiv.symm e) p)
      (by
        dsimp only [g₀]
        rw [Category.assoc, ← Category.assoc (SSet.stdSimplex.δ (2 : Fin 3)), hδσ,
          Category.id_comp, pullback.condition])
  rcases arrowDom_pullback_exists_HE X 0 g₀ with ⟨H_E, hH_E_fst, _, hH_E_const, hcod_const⟩
  let r_raw : pullback (SSet.yonedaEquiv.symm e) p ⟶ pullback g₀ p :=
    i_e ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback g₀ p)) ≫ H_E
  let const0 : pullback (SSet.yonedaEquiv.symm e) p ⟶ (Δ[0] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun _ ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply SSet.stdSimplex.ext; intro a; rfl }
  have hcond : const0 ≫
      SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e) =
      (r_raw ≫ pullback.snd g₀ p) ≫ p := by
    rw [Category.assoc, ← pullback.condition]
    have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
        SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm e)
        (SimplexCategory.δ (1 : Fin 2)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hstd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply SSet.stdSimplex.ext; intro a; fin_cases a; rfl
      change (SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
        ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
      rw [← hstd, hnat]
      exact congrArg (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2))
        (Equiv.apply_symm_apply SSet.yonedaEquiv e)
    rw [← hδ1, ← Category.assoc]
    dsimp only [r_raw]
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc H_E, hH_E_fst]
    have hlift_fst : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback g₀ p)) ≫
        ((Δ[1] : SSet.{u}) ◁ pullback.fst g₀ p) =
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (pullback.fst g₀ p) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change (const0 ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ SSet.yonedaEquiv.symm e =
      i_e ≫ (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback g₀ p)) ≫
        ((Δ[1] : SSet.{u}) ◁ pullback.fst g₀ p) ≫ thetaDom 0) ≫ g₀
    rw [← Category.assoc (CartesianMonoidalCategory.lift _ _), hlift_fst, ← Category.assoc i_e]
    change (const0 ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ SSet.yonedaEquiv.symm e =
      (i_e ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (pullback.fst g₀ p) ≫
        thetaDom 0) ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e
    rw [← Category.assoc _ (SSet.stdSimplex.σ (1 : Fin 2))]
    refine congrArg (· ≫ SSet.yonedaEquiv.symm e) ?_
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.ext; intro a; apply Fin.ext
    have hfst_i : (pullback.fst g₀ p).app U (i_e.app U x) =
        (SSet.stdSimplex.δ (2 : Fin 3)).app U ((pullback.fst _ p).app U x) := by
      change (i_e ≫ pullback.fst g₀ p).app U x = _
      dsimp only [i_e]; rw [pullback.lift_fst]; rfl
    change (0 : Fin 2).val =
      (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.σ (1 : Fin 2)).app U
        ((thetaDom 0).app U ((SSet.const stdSimplex1Vertex0 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x),
          (pullback.fst g₀ p).app U (i_e.app U x)))) a).val
    rw [hfst_i]
    let t : Fin 2 := SSet.stdSimplex.objEquiv ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x) a
    have h0 : (SSet.stdSimplex.objEquiv
        ((SSet.const stdSimplex1Vertex0 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x)) a).val = 0 := rfl
    have hδ : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (2 : Fin 3)).app U
        ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x)) a).val = t.val := by
      change (Fin.succAbove (2 : Fin 3) t).val = t.val
      have h : ∀ k : Fin 2, (Fin.succAbove (2 : Fin 3) k).val = k.val := by decide
      exact h t
    have hth : (SSet.stdSimplex.objEquiv ((thetaDom 0).app U
        ((SSet.const stdSimplex1Vertex0 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x),
          (SSet.stdSimplex.δ (2 : Fin 3)).app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x))) a) =
        (0 : Fin 3) := by
      apply Fin.ext
      change (if (SSet.stdSimplex.objEquiv
          ((SSet.const stdSimplex1Vertex0 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x)) a).val = 0 ∧
          (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (2 : Fin 3)).app U
            ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x)) a).val = 1
        then (0 : Fin 3)
        else SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (2 : Fin 3)).app U
          ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x)) a).val = 0
      rw [h0, hδ]
      by_cases ht1 : t.val = 1
      · simp [ht1]
      · rw [ite_eq_right (by omega), hδ]; have := t.isLt; omega
    change 0 = (Fin.predAbove (1 : Fin 2)
      (SSet.stdSimplex.objEquiv ((thetaDom 0).app U
        ((SSet.const stdSimplex1Vertex0 : pullback g₀ p ⟶ (Δ[1] : SSet.{u})).app U (i_e.app U x),
          (SSet.stdSimplex.δ (2 : Fin 3)).app U ((pullback.fst (SSet.yonedaEquiv.symm e) p).app U x))) a)).val
    rw [hth]; rfl
  let r : pullback (SSet.yonedaEquiv.symm e) p ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)) p :=
    pullback.lift const0 (r_raw ≫ pullback.snd g₀ p) hcond
  refine ⟨r, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext; simp
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      let inclS : pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)) p ⟶
          (arrowDomSConst X 0 g₀ : SSet.{u}) :=
        SSet.Subcomplex.lift (sourceFiberIncl p e ≫ i_e) (by
          rintro U _ ⟨y, rfl⟩ a
          have hfst : (pullback.fst g₀ p).app U ((sourceFiberIncl p e ≫ i_e).app U y) =
              (SSet.stdSimplex.δ (2 : Fin 3)).app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U
                ((pullback.fst _ p).app U y)) := by
            have h1 : (sourceFiberIncl p e ≫ i_e) ≫ pullback.fst g₀ p =
                pullback.fst _ p ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
              dsimp only [sourceFiberIncl, i_e]
              rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc]
            exact congrArg (fun ψ ↦ ψ.app U y) h1
          change (SSet.stdSimplex.objEquiv ((pullback.fst g₀ p).app U ((sourceFiberIncl p e ≫ i_e).app U y)) a).val ≠ 1
          rw [hfst]
          change (Fin.succAbove (2 : Fin 3) (Fin.succAbove (1 : Fin 2)
            (SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U y) a))).val ≠ 1
          have hv : (SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U y) a : Fin 1) = (0 : Fin 1) :=
            Fin.ext (Nat.lt_one_iff.mp (SSet.stdSimplex.objEquiv ((pullback.fst _ p).app U y) a).isLt)
          rw [hv]; decide)
      have hfac : sourceFiberIncl p e ≫ r_raw = sourceFiberIncl p e ≫ i_e := by
        dsimp only [r_raw]
        rw [← Category.assoc, ← SSet.Subcomplex.lift_ι (sourceFiberIncl p e ≫ i_e) _]
        change inclS ≫ (arrowDomSConst X 0 g₀).ι ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback g₀ p)) ≫ H_E =
          inclS ≫ (arrowDomSConst X 0 g₀).ι
        have hlift : (arrowDomSConst X 0 g₀).ι ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (pullback g₀ p)) =
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 _) ≫
              ((Δ[1] : SSet.{u}) ◁ (arrowDomSConst X 0 g₀).ι) := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
        rw [← Category.assoc (arrowDomSConst X 0 g₀).ι, hlift, Category.assoc, hH_E_const,
          ← Category.assoc (CartesianMonoidalCategory.lift _ _),
          CartesianMonoidalCategory.lift_snd, Category.id_comp]
      rw [← Category.assoc, hfac, Category.assoc]
      dsimp only [sourceFiberIncl, i_e]
      rw [pullback.lift_snd, pullback.lift_snd]
  · rw [← Category.assoc r, pullback.lift_snd]
    dsimp only [r_raw]
    rw [Category.assoc, Category.assoc, Category.assoc, hcod_const,
      ← Category.assoc (CartesianMonoidalCategory.lift _ _), CartesianMonoidalCategory.lift_snd,
      Category.id_comp, ← Category.assoc, pullback.lift_snd]

private lemma pullbackSourceFiberRetraction_snd_snd
    {E B B' C : SSet.{u}} (f : B ⟶ B') (p : E ⟶ B') (e : B _⦋1⦌)
    (r' : pullback (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e)) p ⟶
      pullback (SSet.yonedaEquiv.symm (B'.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))) p)
    (k : E ⟶ C)
    (hrk : r' ≫ pullback.snd _ p ≫ k = pullback.snd _ p ≫ k) :
    pullbackSourceFiberRetraction f p e r' ≫
      pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k =
    pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k := by
  have heq1 : ∀ {X₀ : SSet.{u}} {g₁ g₂ : X₀ ⟶ B'} (h : g₁ = g₂),
      eqToHom (congrArg (fun g ↦ pullback g p) h) ≫ pullback.snd g₂ p = pullback.snd g₁ p := by
    intro X₀ g₁ g₂ h; subst h; simp
  have hstep_inv : ∀ {X₀ : SSet.{u}} (g : X₀ ⟶ B),
      (pullbackBaseIso f p g).inv ≫ pullback.snd g (pullback.fst f p) ≫ pullback.snd f p =
        pullback.snd (g ≫ f) p := by
    intro X₀ g; dsimp only [pullbackBaseIso]
    rw [pullback.lift_snd_assoc, pullback.lift_snd]
  have hstep_hom : ∀ {X₀ : SSet.{u}} (g : X₀ ⟶ B),
      (pullbackBaseIso f p g).hom ≫ pullback.snd (g ≫ f) p =
        pullback.snd g (pullback.fst f p) ≫ pullback.snd f p := by
    intro X₀ g; dsimp only [pullbackBaseIso]
    rw [pullback.lift_snd]
  have he1 : SSet.yonedaEquiv.symm e ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) e) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have he0 : SSet.yonedaEquiv.symm (B'.δ (1 : Fin 2) (f.app (op ⦋1⦌) e)) =
      SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op e).symm
  calc
    pullbackSourceFiberRetraction f p e r' ≫
        pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k
      = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫ r' ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he0) ≫
          ((pullbackBaseIso f p (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e))).inv ≫
            pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p) ≫ k := by
        dsimp only [pullbackSourceFiberRetraction]; simp only [Category.assoc]
    _ = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫ r' ≫
          (eqToHom (congrArg (fun g ↦ pullback g p) he0) ≫ pullback.snd _ p) ≫ k := by
        rw [hstep_inv]; simp only [Category.assoc]
    _ = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫
          (r' ≫ pullback.snd _ p ≫ k) := by
        rw [heq1 he0]
    _ = (pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫
          (eqToHom (congrArg (fun g ↦ pullback g p) he1) ≫ pullback.snd _ p) ≫ k := by
        rw [hrk, ← Category.assoc (eqToHom _)]
    _ = ((pullbackBaseIso f p (SSet.yonedaEquiv.symm e)).hom ≫ pullback.snd _ p) ≫ k := by
        rw [heq1 he1, ← Category.assoc]
    _ = pullback.snd _ (pullback.fst f p) ≫ pullback.snd f p ≫ k := by
        rw [hstep_hom, Category.assoc]

/-- **Cod-preserving source-fiber retraction for pulled-back `arrowDom`**:
transfers `arrowDom_sourceFiber_retraction_preserving_cod` along `f_ell` via
`pullbackSourceFiberRetraction`. -/
theorem arrowDomPullback_sourceFiber_retraction_preserving_cod
    {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌) :
    let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL := internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
    let p₂ := pullback.fst f_ell pL
    ∃ r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
        pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)) p₂,
      sourceFiberIncl p₂ e ≫ r = 𝟙 _ ∧
      r ≫ pullback.snd _ p₂ ≫ pullback.snd f_ell pL ≫
        internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj =
        pullback.snd _ p₂ ≫ pullback.snd f_ell pL ≫
          internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj := by
  dsimp only
  let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
  let p₂ := pullback.fst f_ell pL
  obtain ⟨rL, hrL, hrL_cod⟩ :=
    arrowDom_sourceFiber_retraction_preserving_cod L (f_ell.app (op ⦋1⦌) e)
  refine ⟨pullbackSourceFiberRetraction f_ell pL e rL,
    pullbackSourceFiberRetraction_spec f_ell pL e rL hrL, ?_⟩
  exact pullbackSourceFiberRetraction_snd_snd f_ell pL e rL
    (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj) hrL_cod

/-- Evaluates the adjoint `fHat` of a left-horn map `f : Λ[n + 2, 0] ⟶ pStarProd p Q` on any
`1`-simplex `w` lying over `stdSimplexEdgeZeroOne n` in terms of the adjoint of
`u := specialLeftHornEdge f`. -/
private lemma pStarProdEquiv_specialLeftHornEdge_eval
    {E B Q : SSet.{u}} (p : E ⟶ B) (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p Q)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ pStarProdProj p Q = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (u : (pStarProd p Q) _⦋1⦌) (hspec : specialLeftHornEdge f = u)
    (e : B _⦋1⦌) (he : (pStarProdProj p Q).app (op ⦋1⦌) u = e)
    (w : (pullback (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)) _⦋1⦌)
    (hw : (pullback.fst g p).app (op ⦋1⦌)
      ((pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)).app (op ⦋1⦌) w) =
      SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n)) :
    ∃ w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌,
      (pullback.snd (SSet.yonedaEquiv.symm e) p).app (op ⦋1⦌) w_e =
        (pullback.snd g p).app (op ⦋1⦌)
          ((pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)).app (op ⦋1⦌) w) ∧
      ((pullbackCompIso p (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
        pStarProdEquiv p Q ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩).app (op ⦋1⦌) w =
      (pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)
        ⟨SSet.yonedaEquiv.symm u, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact he⟩).app (op ⦋1⦌) w_e := by
  let Λ := SSet.horn.{u} (n + 2) (0 : Fin (n + 3))
  have hlead_ι : specialLeftHornLeadingEdge.{u} n ≫ Λ.ι = stdSimplexEdgeZeroOne.{u} n := rfl
  have hedge_g : stdSimplexEdgeZeroOne.{u} n ≫ g = SSet.yonedaEquiv.symm e := by
    rw [← hlead_ι, Category.assoc, ← hcomm, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (congrArg ((pStarProdProj p Q).app (op ⦋1⦌)) hspec).trans he
  let j : pullback Λ.ι (pullback.fst g p) ⟶ pullback g p := pullback.snd Λ.ι (pullback.fst g p)
  have hw_mor : SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.fst g p =
      stdSimplexEdgeZeroOne.{u} n := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hw
  let w_e_mor : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.yonedaEquiv.symm e) p :=
    pullback.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.snd g p)
      (by rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc, hw_mor, hedge_g])
  let w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌ := SSet.yonedaEquiv w_e_mor
  refine ⟨w_e, ?_, ?_⟩
  · change SSet.yonedaEquiv (w_e_mor ≫ pullback.snd (SSet.yonedaEquiv.symm e) p) = _
    dsimp only [w_e_mor]
    rw [pullback.lift_snd, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · have hnat := pStarProdEquiv_natural p Q (specialLeftHornLeadingEdge.{u} n)
      (by rw [← Category.assoc, hlead_ι, hedge_g]) ⟨f, hcomm⟩
    have hu_sub : (⟨specialLeftHornLeadingEdge.{u} n ≫ f, by
        rw [Category.assoc, hcomm, ← Category.assoc, hlead_ι, hedge_g]⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q // a ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm e }) =
      ⟨SSet.yonedaEquiv.symm u, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact he⟩ := by
      apply Subtype.ext
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact hspec
    rw [← hu_sub, hnat]
    have hlift_eq : w_e_mor ≫ pullback.lift
        (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialLeftHornLeadingEdge.{u} n)
        (pullback.snd (SSet.yonedaEquiv.symm e) p)
        (by rw [Category.assoc, ← Category.assoc _ Λ.ι, hlead_ι, hedge_g, pullback.condition]) =
        SSet.yonedaEquiv.symm w ≫ (pullbackCompIso p Λ.ι g).inv := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        dsimp only [w_e_mor]
        rw [pullback.lift_fst, Category.id_comp]
        apply (cancel_mono Λ.ι).1
        rw [hlead_ι, Category.assoc]
        dsimp only [pullbackCompIso]
        rw [Category.assoc, pullback.lift_fst_assoc, pullback.condition, ← Category.assoc]
        have hj_w : SSet.yonedaEquiv.symm w ≫ j = SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hj_w, hw_mor]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [w_e_mor, pullbackCompIso]
        rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
        have hj_w : SSet.yonedaEquiv.symm w ≫ j = SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hj_w]
    have h1 := congrArg (fun ψ ↦ SSet.yonedaEquiv (ψ ≫
      pStarProdEquiv p Q (Λ.ι ≫ g) ⟨f, hcomm⟩)) hlift_eq
    simp only [Category.assoc, SSet.yonedaEquiv_comp] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- **Unconditional left-horn extension for `arrowDom`** using a cod-preserving source-fiber
retraction `r`. -/
theorem arrowDom_leftHorn_ext (X Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj X.obj) _⦋1⦌)
    (x : (pStarProd (internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q.obj) _⦋0⦌)
    (hx : (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e) (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj X.obj).δ (1 : Fin 2) e))
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj))
    (hr_cod : r ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj =
      pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj)
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
      pStarProd (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspec : specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e x hx r) :
    ∃ lHat : pullback g (internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩ := by
  let p := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X.obj
  refine arrowDom_leftHorn_ext_of_cod_equiv X Q n g _ ?_
  intro w hw hcod_eq
  rcases pStarProdEquiv_specialLeftHornEdge_eval p n f g hcomm
    (pStarProdColiftOfRetraction p Q.obj e x hx r) hspec e
    (pStarProdColiftOfRetraction_proj p Q.obj e x hx r) w hw with ⟨w_e, hw_e_snd, heval⟩
  rw [heval]
  have hu_proj : SSet.yonedaEquiv.symm (pStarProdColiftOfRetraction p Q.obj e x hx r) ≫ pStarProdProj p Q.obj =
      SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact pStarProdColiftOfRetraction_proj p Q.obj e x hx r
  have hu_eq : pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)
      ⟨SSet.yonedaEquiv.symm (pStarProdColiftOfRetraction p Q.obj e x hx r), hu_proj⟩ =
      r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hx.symm) ≫ x.2 := by
    dsimp only [pStarProdColiftOfRetraction]
    have hsub : (⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hx.symm) ≫ x.2)).1), hu_proj⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q.obj // a ≫ pStarProdProj p Q.obj = SSet.yonedaEquiv.symm e }) =
        (pStarProdEquiv p Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hx.symm) ≫ x.2) :=
      Subtype.ext (Equiv.symm_apply_apply SSet.yonedaEquiv _)
    rw [hsub, Equiv.apply_symm_apply]
  rw [hu_eq]
  have hrw_cod : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd _ p ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app (op ⦋1⦌)
        (r.app (op ⦋1⦌) w_e))) := by
    have h1 : (pullback.snd _ p ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app (op ⦋1⦌)
        (r.app (op ⦋1⦌) w_e) =
        (pullback.snd g p ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app (op ⦋1⦌)
          ((pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)).app (op ⦋1⦌) w) := by
      change (r ≫ pullback.snd _ p ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app (op ⦋1⦌) w_e = _
      rw [hr_cod]
      change (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) X.obj).app (op ⦋1⦌)
        ((pullback.snd _ p).app (op ⦋1⦌) w_e) = _
      rw [hw_e_snd]; rfl
    rw [h1]; exact hcod_eq
  have hfib : EdgeIsEquivalence (SSet.Edge.mk' (r.app (op ⦋1⦌) w_e)) :=
    arrowDomFiber_edgeIsEquivalence_of_cod X _ _ hrw_cod
  exact edgeIsEquivalence_map_mk'
    (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p) hx.symm) ≫ x.2) hfib

/-- **Unconditional left-horn extension for pulled-back `arrowDom`** (`hext₂` in `hcoCart`). -/
theorem arrowDomPullback_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (x : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hx : (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)))
    (hr_cod : r ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
      pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
        Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspec : specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e x hx r) :
    ∃ lHat : pullback g _ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩ := by
  let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
  let p₂ := pullback.fst f_ell pL
  let Λ := SSet.horn.{u} (n + 2) (0 : Fin (n + 3))
  let eIso := pullbackBaseIso f_ell pL g
  let hIso : pullback Λ.ι (pullback.fst g p₂) ≅ pullback Λ.ι (pullback.fst (g ≫ f_ell) pL) :=
    (pullbackCompIso p₂ Λ.ι g).symm ≪≫ pullbackBaseIso f_ell pL (Λ.ι ≫ g) ≪≫
      eqToIso (congrArg (fun k ↦ pullback k pL) (Category.assoc Λ.ι g f_ell)) ≪≫
      pullbackCompIso pL Λ.ι (g ≫ f_ell)
  have hIso_j : hIso.hom ≫ pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) =
      pullback.snd Λ.ι (pullback.fst g p₂) ≫ eIso.hom := by
    have hfst_eq : ∀ {k₁ k₂ : (Λ : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
        eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.fst k₂ pL = pullback.fst k₁ pL := by
      intro k₁ k₂ hk; subst hk; simp
    have hsnd_eq : ∀ {k₁ k₂ : (Λ : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
        eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.snd k₂ pL = pullback.snd k₁ pL := by
      intro k₁ k₂ hk; subst hk; simp
    apply pullback.hom_ext
    · dsimp only [hIso, eIso, pullbackCompIso, pullbackBaseIso]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
        pullback.lift_snd_assoc, pullback.lift_fst]
      rw [← Category.assoc (eqToHom _), hfst_eq (Category.assoc Λ.ι g f_ell),
        ← Category.assoc (pullback.lift (pullback.fst _ p₂) _ _),
        pullback.lift_fst, ← Category.assoc (pullback.lift (pullback.fst _ _) _ _),
        pullback.lift_fst, pullback.condition]
    · dsimp only [hIso, eIso, pullbackCompIso, pullbackBaseIso]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
        pullback.lift_snd]
      rw [hsnd_eq (Category.assoc Λ.ι g f_ell),
        pullback.lift_snd, ← Category.assoc (pullback.lift (pullback.fst _ _) _ _),
        pullback.lift_snd, Category.assoc]
  let fHat₂ := (pullbackCompIso p₂ Λ.ι g).inv ≫ pStarProdEquiv p₂ Q.obj (Λ.ι ≫ g) ⟨f, hcomm⟩
  obtain ⟨lHatL, hlHatL⟩ := arrowDom_leftHorn_ext_of_cod_equiv L Q n (g ≫ f_ell) (hIso.inv ≫ fHat₂) (by
    intro wL hwL hcod_eq
    let w₂ := hIso.inv.app (op ⦋1⦌) wL
    have hw₂ : (pullback.fst g p₂).app (op ⦋1⦌) ((pullback.snd Λ.ι (pullback.fst g p₂)).app (op ⦋1⦌) w₂) =
        SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n) := by
      have hfst : hIso.inv ≫ pullback.snd Λ.ι (pullback.fst g p₂) ≫ pullback.fst g p₂ =
          pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) ≫ pullback.fst (g ≫ f_ell) pL := by
        have := congrArg (fun ψ ↦ hIso.inv ≫ ψ ≫ pullback.fst (g ≫ f_ell) pL) hIso_j
        simp only [Iso.inv_hom_id_assoc, Category.assoc] at this
        rw [this]
        dsimp only [eIso, pullbackBaseIso]
        rw [pullback.lift_fst]
      have := congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) wL) hfst
      exact this.trans hwL
    rcases pStarProdEquiv_specialLeftHornEdge_eval p₂ n f g hcomm
      (pStarProdColiftOfRetraction p₂ Q.obj e x hx r) hspec e
      (pStarProdColiftOfRetraction_proj p₂ Q.obj e x hx r) w₂ hw₂ with ⟨w_e, hw_e_snd, heval⟩
    change EdgeIsEquivalence (SSet.Edge.mk' (fHat₂.app (op ⦋1⦌) w₂))
    rw [heval]
    have hu_proj : SSet.yonedaEquiv.symm (pStarProdColiftOfRetraction p₂ Q.obj e x hx r) ≫ pStarProdProj p₂ Q.obj =
        SSet.yonedaEquiv.symm e := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact pStarProdColiftOfRetraction_proj p₂ Q.obj e x hx r
    have hu_eq : pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)
        ⟨SSet.yonedaEquiv.symm (pStarProdColiftOfRetraction p₂ Q.obj e x hx r), hu_proj⟩ =
        r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2 := by
      dsimp only [pStarProdColiftOfRetraction]
      have hsub : (⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv
          ((pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
            (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2)).1), hu_proj⟩ :
          { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₂ Q.obj // a ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e }) =
          (pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
            (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2) :=
        Subtype.ext (Equiv.symm_apply_apply SSet.yonedaEquiv _)
      rw [hsub, Equiv.apply_symm_apply]
    rw [hu_eq]
    have hfe : SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e) ≫ f_ell =
        SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let fibIso : pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)) p₂ ≅
        pullback (SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e))) pL :=
      pullbackBaseIso f_ell pL _ ≪≫ eqToIso (congrArg (fun k ↦ pullback k pL) hfe)
    have hrw_cod : EdgeIsEquivalence (SSet.Edge.mk'
        ((pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌)
          (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e)))) := by
      have hsnd_fib : fibIso.hom ≫ pullback.snd _ pL = pullback.snd _ p₂ ≫ pullback.snd f_ell pL := by
        dsimp only [fibIso, pullbackBaseIso, Iso.trans_hom, eqToIso.hom]
        have htrans : ∀ {k₁ k₂ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
            eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.snd k₂ pL = pullback.snd k₁ pL := by
          intro k₁ k₂ hk; subst hk; simp
        rw [Category.assoc, htrans hfe, pullback.lift_snd]
      have h1 : (pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌)
          (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e)) =
          (pullback.snd (g ≫ f_ell) pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌)
            ((pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL)).app (op ⦋1⦌) wL) := by
        change (r ≫ fibIso.hom ≫ pullback.snd _ pL ≫
          internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌) w_e = _
        rw [← Category.assoc fibIso.hom, hsnd_fib, Category.assoc, hr_cod]
        change (pullback.snd f_ell pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌)
          ((pullback.snd _ p₂).app (op ⦋1⦌) w_e) = _
        rw [hw_e_snd]
        have hsnd_w : hIso.inv ≫ pullback.snd Λ.ι (pullback.fst g p₂) ≫ pullback.snd g p₂ ≫ pullback.snd f_ell pL =
            pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) ≫ pullback.snd (g ≫ f_ell) pL := by
          have := congrArg (fun ψ ↦ hIso.inv ≫ ψ ≫ pullback.snd (g ≫ f_ell) pL) hIso_j
          simp only [Iso.inv_hom_id_assoc, Category.assoc] at this
          rw [this]
          dsimp only [eIso, pullbackBaseIso]
          rw [pullback.lift_snd]
        have h2 := congrArg (· ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj) hsnd_w
        change ((hIso.inv ≫ pullback.snd Λ.ι (pullback.fst g p₂) ≫ pullback.snd g p₂ ≫ pullback.snd f_ell pL) ≫
          internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌) wL =
          ((pullback.snd Λ.ι (pullback.fst (g ≫ f_ell) pL) ≫ pullback.snd (g ≫ f_ell) pL) ≫
          internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌) wL
        exact congrArg (fun ψ ↦ ψ.app (op ⦋1⦌) wL) h2
      rw [h1]; exact hcod_eq
    have hfibL : EdgeIsEquivalence (SSet.Edge.mk' (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e))) :=
      arrowDomFiber_edgeIsEquivalence_of_cod L _ _ hrw_cod
    have hfib₂ : EdgeIsEquivalence (SSet.Edge.mk' (r.app (op ⦋1⦌) w_e)) := by
      have hback := edgeIsEquivalence_map_mk' fibIso.inv hfibL
      have heq : fibIso.inv.app (op ⦋1⦌) (fibIso.hom.app (op ⦋1⦌) (r.app (op ⦋1⦌) w_e)) =
          r.app (op ⦋1⦌) w_e := by
        change (fibIso.hom ≫ fibIso.inv).app (op ⦋1⦌) _ = _
        rw [fibIso.hom_inv_id]; rfl
      exact heq ▸ hback
    change EdgeIsEquivalence (SSet.Edge.mk'
      ((eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2).app (op ⦋1⦌)
        (r.app (op ⦋1⦌) w_e)))
    exact edgeIsEquivalence_map_mk'
      (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2) hfib₂)
  refine ⟨eIso.hom ≫ lHatL, ?_⟩
  rw [← Category.assoc, ← hIso_j, Category.assoc, hlHatL, Iso.hom_inv_id_assoc]

/-- **Unconditional left-horn extension for `arrowDom` after base change `φ`** (`hext₁` in `hcoCart`). -/
theorem arrowDomBaseChange_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (x : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hx : (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)
    (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)) ⟶
      pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e))
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)))
    (hr_cod : r ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
      pStarProd
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj)
    (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspec : specialLeftHornEdge f =
      ((pStarProdPrecomp
        (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
        (by
          dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
          exact pullback.lift_fst _ _ _)
        Q.obj).app (op ⦋1⦌) (pStarProdColiftOfRetraction _ Q.obj e x hx r))) :
    ∃ lHat : pullback g _ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩ := by
  let f_ell := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pA := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
  let pL := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
  let p₂ := pullback.fst f_ell pL
  let φ : (ihom (Δ[1] : SSet.{u})).obj A.obj ⟶ pullback f_ell pL :=
    (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
  have hφ : φ ≫ p₂ = pA := by
    dsimp only [φ, arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
    exact pullback.lift_fst _ _ _
  have hφ_snd : φ ≫ pullback.snd f_ell pL = (ihom (Δ[1] : SSet.{u})).map ell.hom := by
    dsimp only [φ, f_ell, pL, arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
    refine (pullback.lift_snd (f := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫
        internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (g := internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj) _ _ _).trans ?_
    change internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom =
      (ihom (Δ[1] : SSet.{u})).map ell.hom
    have hid : internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj) := by
      apply ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv ((ihom (Δ[1] : SSet.{u})).obj A.obj) A.obj).symm.injective
      dsimp only [internalHomPrecomp]
      change MonoidalClosed.uncurry ((MonoidalClosed.pre (𝟙 (Δ[1] : SSet.{u}))).app A.obj) =
        MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj))
      simp
    rw [hid, Category.id_comp]
  let u₂ := pStarProdColiftOfRetraction p₂ Q.obj e x hx r
  let u₁ := (pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u₂
  have hu₁_proj : (pStarProdProj pA Q.obj).app (op ⦋1⦌) u₁ = e := by
    change (pStarProdPrecomp φ hφ Q.obj ≫ pStarProdProj pA Q.obj).app (op ⦋1⦌) u₂ = e
    rw [pStarProdPrecomp_proj]
    exact pStarProdColiftOfRetraction_proj p₂ Q.obj e x hx r
  refine arrowDom_leftHorn_ext_of_cod_equiv A Q n g _ ?_
  intro w hw hcod_eq
  rcases pStarProdEquiv_specialLeftHornEdge_eval pA n f g hcomm u₁ hspec e hu₁_proj w hw with
    ⟨w_e, hw_e_snd, heval⟩
  rw [heval]
  let φ_e : pullback (SSet.yonedaEquiv.symm e) pA ⟶ pullback (SSet.yonedaEquiv.symm e) p₂ :=
    pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) pA)
      (pullback.snd (SSet.yonedaEquiv.symm e) pA ≫ φ)
      (by rw [Category.assoc, hφ, pullback.condition])
  have hu₂_proj : SSet.yonedaEquiv.symm u₂ ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact pStarProdColiftOfRetraction_proj p₂ Q.obj e x hx r
  have hu₁_proj_mor : SSet.yonedaEquiv.symm u₁ ≫ pStarProdProj pA Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hu₁_proj
  have hu₁_adj : pStarProdEquiv pA Q.obj (SSet.yonedaEquiv.symm e)
      ⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ =
      φ_e ≫ r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2 := by
    have hu₁_mor : SSet.yonedaEquiv.symm u₁ = SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hsub : (⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd pA Q.obj // a ≫ pStarProdProj pA Q.obj = SSet.yonedaEquiv.symm e }) =
        ⟨SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj, by
          rw [Category.assoc, pStarProdPrecomp_proj, hu₂_proj]⟩ :=
      Subtype.ext hu₁_mor
    rw [hsub]
    have hnat1 := pStarProdEquiv_natural pA Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨pStarProdPrecomp φ hφ Q.obj, pStarProdPrecomp_proj φ hφ Q.obj⟩
    rw [hnat1]
    dsimp only [pStarProdPrecomp]
    rw [Equiv.apply_symm_apply]
    have hnat2 := pStarProdEquiv_natural p₂ Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨𝟙 (pStarProd p₂ Q.obj), Category.id_comp _⟩
    have hcomm_pb : pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) pA ≫ SSet.yonedaEquiv.symm u₂)
        (pullback.snd (SSet.yonedaEquiv.symm e) pA)
        (by rw [Category.assoc, hu₂_proj, pullback.condition]) ≫
        pullback.lift (pullback.fst (pStarProdProj p₂ Q.obj) pA)
          (pullback.snd (pStarProdProj p₂ Q.obj) pA ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]) =
        φ_e ≫ pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₂ ≫ SSet.yonedaEquiv.symm u₂)
          (pullback.snd (SSet.yonedaEquiv.symm e) p₂)
          (by rw [Category.assoc, hu₂_proj, pullback.condition]) := by
      apply pullback.hom_ext <;> simp [φ_e]
    rw [← Category.assoc, hcomm_pb, Category.assoc, ← hnat2]
    congr 1
    have hsub2 : (⟨SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj), by
          rw [Category.comp_id, hu₂_proj]⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₂ Q.obj // a ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e }) =
        (pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2) := by
      apply Subtype.ext
      calc
        SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj) = SSet.yonedaEquiv.symm u₂ := Category.comp_id _
        _ = ((pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
              (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2)).1 :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
    rw [hsub2, Equiv.apply_symm_apply]
  rw [hu₁_adj]
  have hfe : SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e) ≫ f_ell =
      SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let fibIso : pullback (SSet.yonedaEquiv.symm (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e)) p₂ ≅
      pullback (SSet.yonedaEquiv.symm (f_ell.app (op ⦋0⦌) (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e))) pL :=
    pullbackBaseIso f_ell pL _ ≪≫ eqToIso (congrArg (fun k ↦ pullback k pL) hfe)
  have hrw_cod : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌)
        (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e)))) := by
    have hsnd_fib : fibIso.hom ≫ pullback.snd _ pL = pullback.snd _ p₂ ≫ pullback.snd f_ell pL := by
      dsimp only [fibIso, pullbackBaseIso, Iso.trans_hom, eqToIso.hom]
      have htrans : ∀ {k₁ k₂ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj} (hk : k₁ = k₂),
          eqToHom (congrArg (fun k ↦ pullback k pL) hk) ≫ pullback.snd k₂ pL = pullback.snd k₁ pL := by
        intro k₁ k₂ hk; subst hk; simp
      rw [Category.assoc, htrans hfe, pullback.lift_snd]
    have hnat_ell : (ihom (Δ[1] : SSet.{u})).map ell.hom ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj =
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj ≫
          (ihom (Δ[0] : SSet.{u})).map ell.hom := by
      dsimp only [internalHomPrecomp]
      exact ((MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).naturality ell.hom).symm
    have h1 : (pullback.snd _ pL ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌)
        (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e)) =
        ((ihom (Δ[0] : SSet.{u})).map ell.hom).app (op ⦋1⦌)
          ((pullback.snd g pA ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj).app (op ⦋1⦌)
            ((pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g pA)).app (op ⦋1⦌) w)) := by
      change (φ_e ≫ r ≫ fibIso.hom ≫ pullback.snd _ pL ≫
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj).app (op ⦋1⦌) w_e = _
      rw [← Category.assoc fibIso.hom, hsnd_fib, Category.assoc, hr_cod]
      rw [← Category.assoc φ_e, pullback.lift_snd, Category.assoc, ← Category.assoc φ, hφ_snd,
        hnat_ell, ← Category.assoc]
      change ((ihom (Δ[0] : SSet.{u})).map ell.hom).app (op ⦋1⦌)
        ((internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj).app (op ⦋1⦌)
          ((pullback.snd _ pA).app (op ⦋1⦌) w_e)) = _
      rw [hw_e_snd]; rfl
    rw [h1]
    exact edgeIsEquivalence_map_mk' ((ihom (Δ[0] : SSet.{u})).map ell.hom) hcod_eq
  have hfibL : EdgeIsEquivalence (SSet.Edge.mk' (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e))) :=
    arrowDomFiber_edgeIsEquivalence_of_cod L _ _ hrw_cod
  have hfib₂ : EdgeIsEquivalence (SSet.Edge.mk' ((φ_e ≫ r).app (op ⦋1⦌) w_e)) := by
    have hback := edgeIsEquivalence_map_mk' fibIso.inv hfibL
    have heq : fibIso.inv.app (op ⦋1⦌) (fibIso.hom.app (op ⦋1⦌) ((φ_e ≫ r).app (op ⦋1⦌) w_e)) =
        (φ_e ≫ r).app (op ⦋1⦌) w_e := by
      change (fibIso.hom ≫ fibIso.inv).app (op ⦋1⦌) _ = _
      rw [fibIso.hom_inv_id]; rfl
    exact heq ▸ hback
  exact edgeIsEquivalence_map_mk'
    (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hx.symm) ≫ x.2) hfib₂

/-- **Unconditional `hcoCart` for `arrowDom` (`δ 1`)**:
discharges the `hcoCart` hypothesis of
`mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice` unconditionally for any
morphism `ell : A ⟶ L` of quasicategories and any target quasicategory `Q`. -/
theorem arrowDom_hcoCart_unconditional
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
    (x : (pStarProd
      (pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
      Q.obj) _⦋0⦌)
    (hx : (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e) :
    ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ (1 : Fin 2) u = x ∧
      IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCoCartesianEdge
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
          Q.obj)
        ((pStarProdPrecomp
          (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
          (by
            dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
            exact pullback.lift_fst _ _ _)
          Q.obj).app (op ⦋1⦌) u) := by
  obtain ⟨r, hr, hr_cod⟩ := arrowDomPullback_sourceFiber_retraction_preserving_cod ell e
  exact hcoCart_unmarked_of_retraction_and_leftHorn_ext
    (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
    (by
      dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
      exact pullback.lift_fst _ _ _)
    Q e x hx r hr
    (fun n f g hcomm hspec ↦ arrowDomPullback_leftHorn_ext ell Q e x hx r hr_cod n f g hcomm hspec)
    (fun n f g hcomm hspec ↦ arrowDomBaseChange_leftHorn_ext ell Q e x hx r hr_cod n f g hcomm hspec)

/-- **Unconditional `directDG_iteratedSourceVertical_hcoCart`**:
discharges the `hcoCart` parameter of
`directDG_iteratedSourceVerticalLocalization_of_fiberwise_underSlice` unconditionally. -/
theorem directDG_iteratedSourceVertical_hcoCart (Q : SSet.QCat.{1}) :
    let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
    let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
    let ell : A ⟶ L :=
      functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
    ∀ (e : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) L.obj))
        Q.obj) _⦋0⦌)
      (_hx : (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e),
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ (1 : Fin 2) u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u) := by
  dsimp only
  intro e x hx
  exact arrowDom_hcoCart_unconditional
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) Q e x hx

end ArrowDomLeftHornExtension

end ArrowHornExtensions
end Infinity
end LeanLCAExactChallenge
