/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointFiberCounitSection
import LeanLCAExactChallenge.Infinity.SimplicialOppositeEquivalences
import LeanLCAExactChallenge.Infinity.QCatEnrichedWhiskering
import LeanLCAExactChallenge.Infinity.EquivalenceIntervalExtension

/-! # Positive-dimensional boundary lifting for the counit mapping cylinder

This file establishes:
1. Target evaluation `equivEdgeEval₁ Q : equivalenceEdgeInternalHom Q ⟶ Q` has the right lifting
   property against every monomorphism (by simplicial reversal from `equivEdgeEval₀`).
2. For every `n : ℕ`, lifting `∂Δ[n + 1] ↪ Δ[n + 1]` against `counitMappingCylinderProj F`
   reduces to relative homotopy lifting of `∂Δ[n + 1] ↪ Δ[n + 1]` along `F : X ⟶ Y`
   (using `equivEdgeEval₁` and inner-horn composition in `ihom Δ[n + 1] Y`).
3. For `n = 0` (`∂Δ[1] ↪ Δ[1]`), relative homotopy lifting follows directly from
   `EndpointFiberLocalEquivalenceInput F hX hY`, proving
   `counitMappingCylinderProj_boundaryOne_hasLiftingProperty`.
4. For any bicategorical equivalence `f : A ⟶ B` in `SSet.QCat`, relative homotopy lifting
   `RelativeHomotopyLiftAt f m` holds in every dimension `m : ℕ`, giving
   `counitMappingCylinderProj_hasLiftingProperty_of_isBicategoricalEquivalence` for all `n : ℕ`.
5. Consequences for `EndpointFiberLocalEquivalenceInput F hX hY`:
   - All-dimensional relative homotopy lifting on every `endpointFiberQCatMap F x y`.
   - Reduction of `EndpointFiberMappingCylinderPosBoundaryLiftContract` to `m ≥ 2` relative
     homotopy lifts (`RelativeHomotopyLiftAt F (n + 2)`).
   - Exact `∂Δ[2] ↪ Δ[2]` simplex lifting (`exists_simplex_lift_boundaryTwo`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Target evaluation `equivEdgeEval₁ Q` is a trivial fibration -/

/-- Simplicial reversal commutes with the cartesian product of simplicial sets. -/
def tensorOpIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦
        (SSet.opObjEquiv.symm (SSet.opObjEquiv p).1,
         SSet.opObjEquiv.symm (SSet.opObjEquiv p).2)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦
        SSet.opObjEquiv.symm (SSet.opObjEquiv p.1, SSet.opObjEquiv p.2)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        rfl }
  hom_inv_id := by
    ext U p
    rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · ext U p; rfl
    · ext U p; rfl

/-- Map `((ihom Δ[1]).obj Q).op ⟶ (ihom Δ[1]).obj Q.op` induced by reversing `Δ[1]` and `Q`. -/
def ihomDelta1OpHom (Q : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).op ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.op :=
  MonoidalClosed.curry
    (((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ▷
        ((ihom (Δ[1] : SSet.{u})).obj Q).op) ≫
      (tensorOpIso (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj Q)).inv ≫
      SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app Q))

lemma stdSimplex_opIso_inv_vertex0 :
    (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋0⦌) stdSimplex1Vertex0 =
      SSet.opObjEquiv.symm stdSimplex1Vertex1 := by
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

lemma ihomDelta1OpHom_comp_eval0 (Q : SSet.{u}) :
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

lemma ihomDelta1OpHom_invol (Q : SSet.{u}) :
    SSet.opFunctor.map (ihomDelta1OpHom Q) ≫ ihomDelta1OpHom Q.op ≫
        (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).hom =
      (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q)).hom := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  dsimp only [ihomDelta1OpHom]
  rw [MonoidalClosed.uncurry_curry]
  ext U z
  rcases z with ⟨t, x⟩
  rcases U with ⟨⟨k⟩⟩
  have h1 := congrFun (congrArg (fun φ ↦ φ.app (op ⦋k⦌))
    (MonoidalClosed.uncurry_curry
      (((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ▷
          ((ihom (Δ[1] : SSet.{u})).obj Q).op) ≫
        (tensorOpIso (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj Q)).inv ≫
        SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app Q))))
    (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋k⦌) t),
      SSet.opObjEquiv x)
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app (op ⦋k⦌)
      (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋k⦌) t),
        (ihomDelta1OpHom Q).app (op ⦋k⦌) (SSet.opObjEquiv x)) = _ at h1
  change SSet.opObjEquiv
      (((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app (op ⦋k⦌)
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋k⦌) t),
          (ihomDelta1OpHom Q).app (op ⦋k⦌) (SSet.opObjEquiv x))) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app (op ⦋k⦌) (t, SSet.opObjEquiv (SSet.opObjEquiv x))
  rw [h1]
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app (op ⦋k⦌)
      (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋k⦌)
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋k⦌) t))),
       SSet.opObjEquiv (SSet.opObjEquiv x)) = _
  congr 2
  apply SSet.stdSimplex.ext
  intro i
  change SSet.opObjEquiv (SSet.stdSimplex.opObjEquiv.{u, u}.symm
    (SSet.opObjEquiv (SSet.stdSimplex.opObjEquiv.{u, u}.symm t))) i = t i
  rw [SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply,
    SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  simp

/-- Reversal isomorphism `((ihom Δ[1]).obj Q).op ≅ (ihom Δ[1]).obj Q.op`. -/
def ihomDelta1OpIso (Q : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).op ≅ (ihom (Δ[1] : SSet.{u})).obj Q.op where
  hom := ihomDelta1OpHom Q
  inv := (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).inv ≫
    SSet.opFunctor.map (ihomDelta1OpHom Q.op) ≫
    SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).hom)
  hom_inv_id := by
    apply (SSet.opEquivalence.{u}).faithful_functor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    simp only [Functor.map_comp]
    have h1 := ihomDelta1OpHom_invol Q
    have hinvOp : SSet.opFunctor.map
        (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op)).inv =
      (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op).op).inv := by
      ext U x; rfl
    rw [hinvOp]
    have hnat1 := SSet.opFunctorCompOpFunctorIso.inv.naturality (ihomDelta1OpHom Q.op)
    have hnat2 := SSet.opFunctorCompOpFunctorIso.inv.naturality
      ((ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).hom)
    have h2 : (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op).op).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (ihomDelta1OpHom Q.op)) =
        ihomDelta1OpHom Q.op ≫
          (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op.op)).inv :=
      hnat1.symm
    have h3 : (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q.op.op)).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map
          ((ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).hom)) =
        (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctorCompOpFunctorIso.app Q).hom ≫
          (SSet.opFunctorCompOpFunctorIso.app ((ihom (Δ[1] : SSet.{u})).obj Q)).inv :=
      hnat2.symm
    rw [← Category.assoc _ (SSet.opFunctor.map (SSet.opFunctor.map (ihomDelta1OpHom Q.op))), h2,
      Category.assoc, h3, ← Category.assoc, ← Category.assoc, Category.assoc (SSet.opFunctor.map _),
      h1]
    exact Iso.hom_inv_id _
  inv_hom_id := by
    have h1 := ihomDelta1OpHom_invol Q.op
    have hnat : SSet.opFunctor.map ((ihom (Δ[1] : SSet.{u})).map
        (SSet.opFunctorCompOpFunctorIso.app Q).hom) ≫ ihomDelta1OpHom Q =
      ihomDelta1OpHom Q.op.op ≫
        (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctor.map
          (SSet.opFunctorCompOpFunctorIso.app Q).hom) := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
      dsimp only [ihomDelta1OpHom]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U z
      rfl
    rw [Category.assoc, Category.assoc, hnat, ← Category.assoc (SSet.opFunctor.map (ihomDelta1OpHom Q.op))]
    have hcomp : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app Q).hom =
        (SSet.opFunctorCompOpFunctorIso.app Q.op).hom := by
      ext U x
      rfl
    rw [hcomp, Category.assoc (SSet.opFunctor.map (ihomDelta1OpHom Q.op)), h1]
    exact Iso.inv_hom_id _

lemma internalHomVertexMap_ihomDelta1OpHom (Q : SSet.{u})
    (v : ((ihom (Δ[1] : SSet.{u})).obj Q).op _⦋0⦌) :
    internalHomVertexMap (Δ[1] : SSet.{u}) Q.op ((ihomDelta1OpHom Q).app (op ⦋0⦌) v) =
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ≫
        SSet.opFunctor.map (internalHomVertexMap (Δ[1] : SSet.{u}) Q (SSet.opObjEquiv v)) := by
  ext U t
  dsimp only [internalHomVertexMap, MonoidalClosed.uncurry']
  have h1 := congrFun (congrArg (fun φ ↦ φ.app U)
    (MonoidalClosed.uncurry_curry
      (((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ▷
          ((ihom (Δ[1] : SSet.{u})).obj Q).op) ≫
        (tensorOpIso (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj Q)).inv ≫
        SSet.opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app Q))))
    (t, ((ihom (Δ[1] : SSet.{u})).obj Q).op.map (SimplexCategory.const U.unop ⦋0⦌ 0).op v)
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      (t, (ihomDelta1OpHom Q).app U
        (((ihom (Δ[1] : SSet.{u})).obj Q).op.map (SimplexCategory.const U.unop ⦋0⦌ 0).op v)) = _
    at h1
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q.op).app U
      (t, ((ihom (Δ[1] : SSet.{u})).obj Q.op).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        ((ihomDelta1OpHom Q).app (op ⦋0⦌) v)) = _
  rw [← NatTrans.naturality_apply (ihomDelta1OpHom Q)
    (SimplexCategory.const U.unop ⦋0⦌ 0).op v, h1]
  rfl

lemma yonedaEquiv_internalHomVertexMap_ihomDelta1OpHom (Q : SSet.{u})
    (v : ((ihom (Δ[1] : SSet.{u})).obj Q).op _⦋0⦌) :
    SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Q.op ((ihomDelta1OpHom Q).app (op ⦋0⦌) v)) =
      SSet.opObjEquiv.symm
        (SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q (SSet.opObjEquiv v))) := by
  rw [internalHomVertexMap_ihomDelta1OpHom, SSet.yonedaEquiv_comp]
  change SSet.opObjEquiv.symm
      ((internalHomVertexMap (Δ[1] : SSet.{u}) Q (SSet.opObjEquiv v)).app (op ⦋1⦌)
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))))) = _
  have h1 : SSet.opObjEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
    SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h1]
  rfl

/-- Reversal isomorphism `(equivalenceEdgeInternalHom Q).op ≅ equivalenceEdgeInternalHom Q.op`. -/
def equivalenceEdgeInternalHomOpIso (Q : SSet.{u}) [SSet.Quasicategory Q] :
    ((equivalenceEdgeInternalHom Q).op : SSet.{u}) ≅ (equivalenceEdgeInternalHom Q.op : SSet.{u}) := by
  have hhom : ∀ (U : SimplexCategoryᵒᵖ)
      (x : ((equivalenceEdgeInternalHom Q).op : SSet.{u}).obj U),
      (ihomDelta1OpHom Q).app U x.1 ∈ (equivalenceEdgeInternalHom Q.op).obj U := by
    intro U x i
    rw [← NatTrans.naturality_apply (ihomDelta1OpHom Q)
      (SimplexCategory.const ⦋0⦌ U.unop i).op x.1]
    let w : ((ihom (Δ[1] : SSet.{u})).obj Q).op _⦋0⦌ :=
      ((ihom (Δ[1] : SSet.{u})).obj Q).op.map (SimplexCategory.const ⦋0⦌ U.unop i).op x.1
    change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q.op ((ihomDelta1OpHom Q).app (op ⦋0⦌) w))))
    rw [yonedaEquiv_internalHomVertexMap_ihomDelta1OpHom]
    have hxmem : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Q (SSet.opObjEquiv w)))) := by
      exact x.2 i.rev
    exact edgeIsEquivalence_of_edge_eq _
      (edgeOp (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Q (SSet.opObjEquiv w))))) rfl hxmem.op
  have hinv : ∀ (U : SimplexCategoryᵒᵖ)
      (x : (equivalenceEdgeInternalHom Q.op : SSet.{u}).obj U),
      (ihomDelta1OpIso Q).inv.app U x.1 ∈ (equivalenceEdgeInternalHom Q).op.obj U := by
    intro U x i
    let y : ((ihom (Δ[1] : SSet.{u})).obj Q).op.obj U := (ihomDelta1OpIso Q).inv.app U x.1
    have hy : (ihomDelta1OpHom Q).app U y = x.1 := by
      exact congrFun (congrArg (fun φ ↦ φ.app U) (ihomDelta1OpIso Q).inv_hom_id) x.1
    let w : ((ihom (Δ[1] : SSet.{u})).obj Q).op _⦋0⦌ :=
      ((ihom (Δ[1] : SSet.{u})).obj Q).op.map (SimplexCategory.const ⦋0⦌ U.unop i.rev).op y
    have hw : SSet.opObjEquiv w =
        ((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          (SSet.opObjEquiv y) := by
      change ((ihom (Δ[1] : SSet.{u})).obj Q).map
          (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop i.rev)).op
          (SSet.opObjEquiv y) = _
      have hrev : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop i.rev) =
          SimplexCategory.const ⦋0⦌ U.unop i := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        fin_cases j
        simp
      rw [hrev]; rfl
    have hmemOp : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Q.op ((ihomDelta1OpHom Q).app (op ⦋0⦌) w)))) := by
      have hnat := NatTrans.naturality_apply (ihomDelta1OpHom Q)
        (SimplexCategory.const ⦋0⦌ U.unop i.rev).op y
      change (ihomDelta1OpHom Q).app (op ⦋0⦌) w =
        ((ihom (Δ[1] : SSet.{u})).obj Q.op).map (SimplexCategory.const ⦋0⦌ U.unop i.rev).op
          ((ihomDelta1OpHom Q).app U y) at hnat
      rw [hnat, hy]
      exact x.2 i.rev
    have hmemOp2 : EdgeIsEquivalence (SSet.Edge.mk' (X := Q.op.op)
        (SSet.opObjEquiv.symm (SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) Q.op ((ihomDelta1OpHom Q).app (op ⦋0⦌) w))))) :=
      edgeIsEquivalence_of_edge_eq _
        (edgeOp (SSet.Edge.mk' (SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) Q.op ((ihomDelta1OpHom Q).app (op ⦋0⦌) w))))) rfl hmemOp.op
    have hmap := hmemOp2.map (SSet.opFunctorCompOpFunctorIso.app Q).hom
    change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q
        (((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          (SSet.opObjEquiv y)))))
    rw [← hw]
    refine edgeIsEquivalence_of_edge_eq _ _ ?_ hmap
    simp only [SSet.Edge.map_edge, SSet.Edge.mk'_edge,
      yonedaEquiv_internalHomVertexMap_ihomDelta1OpHom]
    rfl
  refine
    { hom := SSet.Subcomplex.lift ((equivalenceEdgeInternalHom Q).op.ι ≫ ihomDelta1OpHom Q)
        (by rintro U _ ⟨x, rfl⟩; exact hhom U x)
      inv := SSet.Subcomplex.lift ((equivalenceEdgeInternalHom Q.op).ι ≫ (ihomDelta1OpIso Q).inv)
        (by rintro U _ ⟨x, rfl⟩; exact hinv U x)
      hom_inv_id := by
        apply (cancel_mono (equivalenceEdgeInternalHom Q).op.ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
          Category.assoc]
        change _ ≫ (ihomDelta1OpIso Q).hom ≫ (ihomDelta1OpIso Q).inv = _
        rw [(ihomDelta1OpIso Q).hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (equivalenceEdgeInternalHom Q.op).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
          Category.assoc]
        change _ ≫ (ihomDelta1OpIso Q).inv ≫ (ihomDelta1OpIso Q).hom = _
        rw [(ihomDelta1OpIso Q).inv_hom_id, Category.comp_id, Category.id_comp] }

/-- Target evaluation `equivEdgeEval₁ Q` is isomorphic after simplicial reversal to
`equivEdgeEval₀ Q.op`. -/
def equivEdgeEval₁OpArrowIso (Q : SSet.{u}) [SSet.Quasicategory Q] :
    Arrow.mk (SSet.opFunctor.map (equivEdgeEval₁ Q)) ≅ Arrow.mk (equivEdgeEval₀ Q.op) := by
  refine Arrow.isoMk (equivalenceEdgeInternalHomOpIso Q) (Iso.refl Q.op) ?_
  change (equivalenceEdgeInternalHomOpIso Q).hom ≫ (equivalenceEdgeInternalHom Q.op).ι ≫
      internalHomEdgeEval₀ Q.op =
    SSet.opFunctor.map ((equivalenceEdgeInternalHom Q).ι ≫ internalHomEdgeEval₁ Q) ≫ 𝟙 Q.op
  dsimp only [equivalenceEdgeInternalHomOpIso]
  rw [← Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc, ihomDelta1OpHom_comp_eval0,
    Functor.map_comp, Category.comp_id]
  rfl

/-- For any quasicategory `Q`, the target evaluation
`equivEdgeEval₁ Q : equivalenceEdgeInternalHom Q ⟶ Q` has the right lifting property
against every monomorphism. -/
theorem equivEdgeEval₁_mem_monomorphisms_rlp
    (Q : SSet.{u}) [SSet.Quasicategory Q] :
    (monomorphisms SSet.{u}).rlp (equivEdgeEval₁ Q) := by
  intro A B i hi
  have : Mono i := (monomorphisms.iff i).1 hi
  have : Mono (SSet.opFunctor.map i) := (SSet.opEquivalence.{u}).functor.map_mono i
  have h0 : HasLiftingProperty (SSet.opFunctor.map i) (equivEdgeEval₀ Q.op) :=
    equivEdgeEval₀_mem_monomorphisms_rlp Q.op (SSet.opFunctor.map i)
      (monomorphisms.infer_property _)
  have h1 : HasLiftingProperty (SSet.opFunctor.map i)
      (SSet.opFunctor.map (equivEdgeEval₁ Q)) :=
    (HasLiftingProperty.iff_of_arrow_iso_right (SSet.opFunctor.map i)
      (equivEdgeEval₁OpArrowIso Q)).2 h0
  exact (hasLiftingProperty_op_iff i (equivEdgeEval₁ Q)).1 h1

/-! ## Section 2: Reduction of positive boundary lifting to relative homotopy lifting -/

/-- Relative homotopy lifting of `∂Δ[m] ↪ Δ[m]` along `F : X ⟶ Y`:
given `fX : ∂Δ[m] ⟶ X` and `g₀ : Δ[m] ⟶ Y` agreeing on `∂Δ[m]`, there is an extension
`lX : Δ[m] ⟶ X` of `fX` together with a homotopy `K : Δ[m] ⟶ ihom Δ[1] Y` from
`lX ≫ F` to `g₀` which is constant on `∂Δ[m]`. -/
def RelativeHomotopyLiftAt {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (m : ℕ) : Prop :=
  ∀ (fX : (SSet.boundary.{u} m : SSet.{u}) ⟶ X.obj) (g₀ : (Δ[m] : SSet.{u}) ⟶ Y.obj),
    fX ≫ F.hom = (SSet.boundary.{u} m).ι ≫ g₀ →
    ∃ (lX : (Δ[m] : SSet.{u}) ⟶ X.obj)
      (K : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj),
      (SSet.boundary.{u} m).ι ≫ lX = fX ∧
      K ≫ internalHomEdgeEval₀ Y.obj = lX ≫ F.hom ∧
      K ≫ internalHomEdgeEval₁ Y.obj = g₀ ∧
      (SSet.boundary.{u} m).ι ≫ K =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)

private lemma pre_comp_app {A B C Q : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (MonoidalClosed.pre (f ≫ g)).app Q =
      (MonoidalClosed.pre g).app Q ≫ (MonoidalClosed.pre f).app Q := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.id_comp ((MonoidalClosed.pre (f ≫ g)).app Q), MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre g).app Q),
    MonoidalClosed.uncurry_pre_app, MonoidalCategory.comp_whiskerRight_assoc]

private lemma pre_delta1_eq_eval0_comp {A Q : SSet.{u}}
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Q) :
    f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q =
      constantInternalHomFamily (A := (Δ[0] : SSet.{u})) (f ≫ internalHomEdgeEval₀ Q) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app]
  unfold constantInternalHomFamily
  rw [MonoidalClosed.uncurry_curry]
  ext U z
  rcases z with ⟨t, a⟩
  have ht : (SSet.stdSimplex.δ (1 : Fin 2)).app U t =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
    apply SSet.stdSimplex.ext
    intro i
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 0
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom i = j
    fin_cases j
    rfl
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((SSet.stdSimplex.δ (1 : Fin 2)).app U t, f.app U a) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, f.app U a)
  rw [ht]

private lemma pre_delta0_eq_eval1_comp {A Q : SSet.{u}}
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Q) :
    f ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q =
      constantInternalHomFamily (A := (Δ[0] : SSet.{u})) (f ≫ internalHomEdgeEval₁ Q) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app]
  unfold constantInternalHomFamily
  rw [MonoidalClosed.uncurry_curry]
  ext U z
  rcases z with ⟨t, a⟩
  have ht : (SSet.stdSimplex.δ (0 : Fin 2)).app U t =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
    apply SSet.stdSimplex.ext
    intro i
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom i) = 1
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom i = j
    fin_cases j
    rfl
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((SSet.stdSimplex.δ (0 : Fin 2)).app U t, f.app U a) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, f.app U a)
  rw [ht]

private lemma delta2_comp_sigma0_eq_const0 :
    SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 := by
  ext U x
  apply SSet.stdSimplex.ext
  intro i
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)) = 0
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = j
  fin_cases j <;> rfl

private lemma delta0_comp_sigma0_eq_id :
    SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  ext U x
  apply SSet.stdSimplex.ext
  intro i
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)) =
    (SSet.stdSimplex.objEquiv x).toOrderHom i
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = j
  fin_cases j <;> rfl

private lemma delta1_comp_sigma0_eq_id :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  ext U x
  apply SSet.stdSimplex.ext
  intro i
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)) =
    (SSet.stdSimplex.objEquiv x).toOrderHom i
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = j
  fin_cases j <;> rfl

/-- For every `n : ℕ`, relative homotopy lifting of `∂Δ[n + 1] ↪ Δ[n + 1]` along `F`
implies the boundary lifting property `∂Δ[n + 1] ↪ Δ[n + 1]` against
`counitMappingCylinderProj F`. -/
theorem counitMappingCylinderProj_boundary_hasLiftingProperty_of_relativeHomotopyLift
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (n : ℕ)
    (hrel : RelativeHomotopyLiftAt F (n + 1)) :
    HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι (counitMappingCylinderProj F) := by
  let _ : SSet.Quasicategory Y.obj := Y.property
  constructor
  intro f g sq
  let fX : (SSet.boundary.{u} (n + 1) : SSet.{u}) ⟶ X.obj :=
    f ≫ counitMappingCylinderFst F
  let fH : (SSet.boundary.{u} (n + 1) : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Y.obj : SSet.{u}) :=
    f ≫ counitMappingCylinderEdge F
  have : HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι (equivEdgeEval₁ Y.obj) :=
    equivEdgeEval₁_mem_monomorphisms_rlp Y.obj _ (monomorphisms.infer_property _)
  let sqH : CommSq fH (SSet.boundary.{u} (n + 1)).ι (equivEdgeEval₁ Y.obj) g :=
    ⟨by simpa only [fH, counitMappingCylinderProj, Category.assoc] using sq.w⟩
  let H₀ : (Δ[n + 1] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Y.obj : SSet.{u}) := sqH.lift
  have hH₀_left : (SSet.boundary.{u} (n + 1)).ι ≫ H₀ = fH := sqH.fac_left
  have hH₀_right : H₀ ≫ equivEdgeEval₁ Y.obj = g := sqH.fac_right
  let g₀ : (Δ[n + 1] : SSet.{u}) ⟶ Y.obj := H₀ ≫ equivEdgeEval₀ Y.obj
  have hg₀_bd : fX ≫ F.hom = (SSet.boundary.{u} (n + 1)).ι ≫ g₀ := by
    dsimp only [fX, g₀]
    rw [← Category.assoc, hH₀_left]
    dsimp only [fH]
    rw [Category.assoc, Category.assoc, counitMappingCylinder_condition]
  obtain ⟨lX, K, hlX, hK0, hK1, hKbd⟩ := hrel fX g₀ hg₀_bd
  let H₀Raw : (Δ[n + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    H₀ ≫ (equivalenceEdgeInternalHom Y.obj).ι
  have hcompat :
      SSet.stdSimplex.δ (0 : Fin 2) ≫ transposeInternalHom K =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ transposeInternalHom H₀Raw := by
    rw [transposeInternalHom_pre, transposeInternalHom_pre,
      pre_delta0_eq_eval1_comp, pre_delta1_eq_eval0_comp, hK1]
    rfl
  let hornMap : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ (ihom (Δ[n + 1] : SSet.{u})).obj Y.obj :=
    SSet.horn₂₁.isPushout.desc (transposeInternalHom K) (transposeInternalHom H₀Raw) hcompat
  let bot : (Δ[n + 1] : SSet.{u}) ⟶ (ihom (Λ[2, (1 : Fin 3)] : SSet.{u})).obj Y.obj :=
    transposeInternalHom hornMap
  let top : (SSet.boundary.{u} (n + 1) : SSet.{u}) ⟶ (ihom (Δ[2] : SSet.{u})).obj Y.obj :=
    fH ≫ (equivalenceEdgeInternalHom Y.obj).ι ≫
      (MonoidalClosed.pre (SSet.stdSimplex.σ (0 : Fin 2))).app Y.obj
  have hinner : SSet.innerAnodyneExtensions (SSet.horn.{u} 2 (1 : Fin 3)).ι :=
    SSet.innerAnodyneExtensions.horn_ι (by simp) (by simp)
  have : HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app Y.obj) :=
    pre_innerAnodyne_mem_monomorphisms_rlp hinner _ (monomorphisms.infer_property _)
  have hsqPhi : CommSq top (SSet.boundary.{u} (n + 1)).ι
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app Y.obj) bot := by
    constructor
    apply transposeInternalHom_injective
    dsimp only [bot]
    rw [← transposeInternalHom_pre, transposeInternalHom_comp (SSet.boundary.{u} (n + 1)).ι,
      transposeInternalHom_transpose]
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, SSet.horn₂₁.isPushout.inl_desc]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre, transposeInternalHom_transpose,
        transposeInternalHom_comp, transposeInternalHom_transpose, hKbd]
      dsimp only [top]
      have hface : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (2 : Fin 3) := by
        simp
      rw [hface]
      simp only [Category.assoc]
      rw [← pre_comp_app, delta2_comp_sigma0_eq_const0]
      apply MonoidalClosed.uncurry_injective
      rw [← Category.assoc, MonoidalClosed.uncurry_pre_app]
      unfold constantInternalHomFamily
      rw [MonoidalClosed.uncurry_curry]
      ext U z
      rcases z with ⟨t, a⟩
      change ((ihom.ev (Δ[1] : SSet.{u})).app Y.obj).app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
            (fH ≫ (equivalenceEdgeInternalHom Y.obj).ι).app U a) =
        (fX ≫ F.hom).app U a
      have hcond : fH ≫ equivEdgeEval₀ Y.obj = fX ≫ F.hom := by
        dsimp only [fH, fX]
        rw [Category.assoc, Category.assoc, counitMappingCylinder_condition]
      exact congrFun (congrArg (fun φ ↦ φ.app U) hcond) a
    · rw [← Category.assoc, ← Category.assoc, SSet.horn₂₁.isPushout.inr_desc]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre, transposeInternalHom_transpose,
        transposeInternalHom_comp, transposeInternalHom_transpose]
      dsimp only [top, H₀Raw]
      rw [← Category.assoc (SSet.boundary.{u} (n + 1)).ι, hH₀_left]
      have hface : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (0 : Fin 3) := by
        simp
      rw [hface]
      simp only [Category.assoc]
      rw [← pre_comp_app, delta0_comp_sigma0_eq_id]
      simp
  let Φ : (Δ[n + 1] : SSet.{u}) ⟶ (ihom (Δ[2] : SSet.{u})).obj Y.obj := hsqPhi.lift
  let lHRaw : (Δ[n + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    Φ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app Y.obj
  have hlHRaw_bd : (SSet.boundary.{u} (n + 1)).ι ≫ lHRaw =
      fH ≫ (equivalenceEdgeInternalHom Y.obj).ι := by
    dsimp only [lHRaw]
    rw [← Category.assoc, hsqPhi.fac_left]
    dsimp only [top]
    simp only [Category.assoc]
    rw [← pre_comp_app, delta1_comp_sigma0_eq_id]
    simp
  have hlHRaw_ev0 : lHRaw ≫ internalHomEdgeEval₀ Y.obj = lX ≫ F.hom := by
    have h1 : Φ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (2 : Fin 3))).app Y.obj = K := by
      have hface : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (2 : Fin 3) := by simp
      rw [← hface, pre_comp_app, ← Category.assoc, hsqPhi.fac_right]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre]
      dsimp only [bot]
      rw [transposeInternalHom_transpose, SSet.horn₂₁.isPushout.inl_desc]
    have hvertex : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
      ext U x
      apply SSet.stdSimplex.ext
      intro i
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)) =
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i))
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = j
      fin_cases j
      rfl
    have hpre : lHRaw ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Y.obj =
        K ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Y.obj := by
      dsimp only [lHRaw]
      rw [Category.assoc, ← pre_comp_app, hvertex, pre_comp_app,
        ← Category.assoc, h1]
    rw [pre_delta1_eq_eval0_comp, pre_delta1_eq_eval0_comp, hK0] at hpre
    have hpre' := congrArg MonoidalClosed.uncurry hpre
    unfold constantInternalHomFamily at hpre'
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at hpre'
    ext U a
    exact congrFun (congrArg (fun φ ↦ φ.app U) hpre')
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)), a)
  have hlHRaw_ev1 : lHRaw ≫ internalHomEdgeEval₁ Y.obj = g := by
    have h1 : Φ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 3))).app Y.obj = H₀Raw := by
      have hface : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (0 : Fin 3) := by simp
      rw [← hface, pre_comp_app, ← Category.assoc, hsqPhi.fac_right]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre]
      dsimp only [bot]
      rw [transposeInternalHom_transpose, SSet.horn₂₁.isPushout.inr_desc]
    have hvertex : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
      ext U x
      apply SSet.stdSimplex.ext
      intro i
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)) =
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i))
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = j
      fin_cases j
      rfl
    have hpre : lHRaw ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Y.obj =
        H₀Raw ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Y.obj := by
      dsimp only [lHRaw]
      rw [Category.assoc, ← pre_comp_app, hvertex, pre_comp_app,
        ← Category.assoc, h1]
    rw [pre_delta0_eq_eval1_comp, pre_delta0_eq_eval1_comp] at hpre
    have hH₀ev1 : H₀Raw ≫ internalHomEdgeEval₁ Y.obj = g := hH₀_right
    rw [hH₀ev1] at hpre
    have hpre' := congrArg MonoidalClosed.uncurry hpre
    unfold constantInternalHomFamily at hpre'
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at hpre'
    ext U a
    exact congrFun (congrArg (fun φ ↦ φ.app U) hpre')
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)), a)
  let lH : (Δ[n + 1] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Y.obj : SSet.{u}) :=
    SSet.Subcomplex.lift lHRaw (by
      rintro U _ ⟨x, rfl⟩ i
      rw [← NatTrans.naturality_apply lHRaw
        (SimplexCategory.const ⦋0⦌ U.unop i).op x]
      let v0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op x
      have hv0_mem : v0 ∈ (SSet.boundary.{u} (n + 1)).obj (op ⦋0⦌) := by
        change ¬ Function.Surjective (SSet.stdSimplex.objEquiv.{u} v0).toOrderHom
        intro hsurj
        let t : Fin (n + 2) := (SSet.stdSimplex.objEquiv.{u} v0).toOrderHom 0
        by_cases ht : t = 0
        · obtain ⟨j, hj⟩ := hsurj (1 : Fin (n + 2))
          fin_cases j
          change t = 1 at hj
          rw [ht] at hj
          exact absurd (congrArg Fin.val hj) (by simp)
        · obtain ⟨j, hj⟩ := hsurj (0 : Fin (n + 2))
          fin_cases j
          exact ht hj
      let vbd : (SSet.boundary.{u} (n + 1) : SSet.{u}) _⦋0⦌ := ⟨v0, hv0_mem⟩
      have hval := congrFun (congrArg (fun φ ↦ φ.app (op ⦋0⦌)) hlHRaw_bd) vbd
      change lHRaw.app (op ⦋0⦌) v0 =
        (equivalenceEdgeInternalHom Y.obj).ι.app (op ⦋0⦌) (fH.app (op ⦋0⦌) vbd) at hval
      change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Y.obj (lHRaw.app (op ⦋0⦌) v0))))
      rw [hval]
      have hmem := (fH.app (op ⦋0⦌) vbd).2 (0 : Fin 1)
      have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [hconst, op_id, CategoryTheory.Functor.map_id] at hmem
      exact hmem)
  have hlH_cond : lX ≫ F.hom = lH ≫ equivEdgeEval₀ Y.obj := by
    change lX ≫ F.hom = lH ≫ (equivalenceEdgeInternalHom Y.obj).ι ≫ internalHomEdgeEval₀ Y.obj
    rw [← Category.assoc, SSet.Subcomplex.lift_ι, hlHRaw_ev0]
  let l : (Δ[n + 1] : SSet.{u}) ⟶ counitMappingCylinder F :=
    pullback.lift lX lH hlH_cond
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · dsimp only [l]
      rw [Category.assoc, pullback.lift_fst]
      exact hlX
    · dsimp only [l]
      rw [Category.assoc, pullback.lift_snd]
      apply (cancel_mono (equivalenceEdgeInternalHom Y.obj).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      exact hlHRaw_bd
  · dsimp only [l, counitMappingCylinderProj, counitMappingCylinderEdge, equivEdgeEval₁]
    rw [pullback.lift_snd_assoc, ← Category.assoc, SSet.Subcomplex.lift_ι]
    exact hlHRaw_ev1

/-! ## Section 3: The `n = 0` case (`∂Δ[1] ↪ Δ[1]`) -/

private lemma transposeInternalHom_comp_eval {A B Q : SSet.{u}}
    (a : B ⟶ (ihom A).obj Q) (b : B _⦋0⦌) :
    transposeInternalHom a ≫ internalHomEvaluationAtVertex B Q b =
      internalHomVertexMap A Q (a.app (op ⦋0⦌) b) := by
  ext U t
  have h1 := congrFun (congrArg (fun φ ↦ φ.app U)
    (MonoidalClosed.uncurry_curry ((β_ B A).hom ≫ MonoidalClosed.uncurry a)))
    (B.map (SimplexCategory.const U.unop ⦋0⦌ 0).op b, t)
  change ((ihom.ev B).app Q).app U
      (B.map (SimplexCategory.const U.unop ⦋0⦌ 0).op b, (transposeInternalHom a).app U t) =
    ((ihom.ev A).app Q).app U
      (t, a.app U (B.map (SimplexCategory.const U.unop ⦋0⦌ 0).op b)) at h1
  change ((ihom.ev B).app Q).app U
      (B.map (SimplexCategory.const U.unop ⦋0⦌ 0).op b, (transposeInternalHom a).app U t) =
    ((ihom.ev A).app Q).app U
      (t, ((ihom A).obj Q).map (SimplexCategory.const U.unop ⦋0⦌ 0).op (a.app (op ⦋0⦌) b))
  rw [h1, ← NatTrans.naturality_apply a (SimplexCategory.const U.unop ⦋0⦌ 0).op b]

private lemma yonedaEquiv_endpointVertex (Q : SSet.{u}) (z : Q _⦋0⦌) :
    SSet.yonedaEquiv (endpointVertex Q z) = z := by
  change (SSet.const z).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = z
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl
  rw [hconst, op_id, Q.map_id]
  rfl

private lemma curry'_comp_pre {A B Q : SSet.{u}} (f : A ⟶ B) (g : B ⟶ Q) :
    MonoidalClosed.curry' g ≫ (MonoidalClosed.pre f).app Q =
      MonoidalClosed.curry' (f ≫ g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app]
  unfold MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  ext U z
  rfl

/-- Relative homotopy lifting of `∂Δ[1] ↪ Δ[1]` along `F` from local endpoint-fiber
equivalences. -/
theorem relativeHomotopyLift_one
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY) :
    RelativeHomotopyLiftAt F 1 := by
  intro fX g₀ hcompat
  let x₀ : X.obj _⦋0⦌ := SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ fX)
  let x₁ : X.obj _⦋0⦌ := SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ fX)
  let y₀ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₀
  let y₁ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₁
  have hg₀_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ g₀ = endpointVertex Y.obj y₀ := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.boundary.ι_ι (1 : Fin 2), Category.assoc, ← hcompat, ← Category.assoc,
      SSet.yonedaEquiv_comp, yonedaEquiv_endpointVertex]
  have hg₀_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ g₀ = endpointVertex Y.obj y₁ := by
    apply SSet.yonedaEquiv.injective
    rw [← SSet.boundary.ι_ι (0 : Fin 2), Category.assoc, ← hcompat, ← Category.assoc,
      SSet.yonedaEquiv_comp, yonedaEquiv_endpointVertex]
  let u : (endpointFiber Y.obj y₀ y₁) _⦋0⦌ :=
    SSet.unitHomEquiv (endpointFiber Y.obj y₀ y₁)
      (pullback.lift (𝟙 (𝟙_ SSet.{u})) (MonoidalClosed.curry' g₀) (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.id_comp, Category.assoc, endpointPoint, endpointEvaluation,
            CartesianMonoidalCategory.lift_fst]
          rw [curry'_comp_pre, hg₀_0]
        · simp only [Category.id_comp, Category.assoc, endpointPoint, endpointEvaluation,
            CartesianMonoidalCategory.lift_snd]
          rw [curry'_comp_pre, hg₀_1]))
  obtain ⟨e, he⟩ := hlocal x₀ x₁
  let v : (endpointFiber X.obj x₀ x₁) _⦋0⦌ := e.inv.hom.app (op ⦋0⦌) u
  let η : SSet.Edge
      (mapVertex (e.inv ≫ e.hom) u)
      (mapVertex (𝟙 (endpointFiberQCat Y.obj y₀ y₁ (hY y₀ y₁))) u) :=
    internalHomEdgeApp (internalHomEdgeOfTwoIso e.counit) u
  let lX : (Δ[1] : SSet.{u}) ⟶ X.obj :=
    internalHomVertexMap (Δ[1] : SSet.{u}) X.obj
      ((pullback.snd (endpointPoint X.obj x₀ x₁) (endpointEvaluation X.obj)).app (op ⦋0⦌) v)
  let a : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    SSet.yonedaEquiv.symm η.edge ≫
      pullback.snd (endpointPoint Y.obj y₀ y₁) (endpointEvaluation Y.obj)
  let K : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    transposeInternalHom a
  have ha_end : a ≫ endpointEvaluation Y.obj =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ endpointPoint Y.obj y₀ y₁ := by
    dsimp only [a]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    congr 1
  have hlX_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ lX = endpointVertex X.obj x₀ := by
    dsimp only [lX]
    rw [← internalHomVertexMap_precomp]
    change internalHomVertexMap (Δ[0] : SSet.{u}) X.obj
      (((pullback.snd (endpointPoint X.obj x₀ x₁) (endpointEvaluation X.obj) ≫
        endpointEvaluation X.obj) ≫ CartesianMonoidalCategory.fst _ _).app (op ⦋0⦌) v) = _
    rw [← pullback.condition]
    exact internalHomVertexMap_constant x₀ v
  have hlX_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ lX = endpointVertex X.obj x₁ := by
    dsimp only [lX]
    rw [← internalHomVertexMap_precomp]
    change internalHomVertexMap (Δ[0] : SSet.{u}) X.obj
      (((pullback.snd (endpointPoint X.obj x₀ x₁) (endpointEvaluation X.obj) ≫
        endpointEvaluation X.obj) ≫ CartesianMonoidalCategory.snd _ _).app (op ⦋0⦌) v) = _
    rw [← pullback.condition]
    exact internalHomVertexMap_constant x₁ v
  refine ⟨lX, K, ?_, ?_, ?_, ?_⟩
  · apply SSet.boundary.hom_ext
    intro i
    fin_cases i
    · change SSet.boundary.ι (0 : Fin 2) ≫ (SSet.boundary 1).ι ≫ lX =
        SSet.boundary.ι (0 : Fin 2) ≫ fX
      rw [← Category.assoc, SSet.boundary.ι_ι, hlX_1]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_endpointVertex]
    · change SSet.boundary.ι (1 : Fin 2) ≫ (SSet.boundary 1).ι ≫ lX =
        SSet.boundary.ι (1 : Fin 2) ≫ fX
      rw [← Category.assoc, SSet.boundary.ι_ι, hlX_0]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_endpointVertex]
  · dsimp only [K, internalHomEdgeEval₀]
    rw [transposeInternalHom_comp_eval]
    have hv0 : stdSimplex1Vertex0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      fin_cases i
      rfl
    have ha0 : a.app (op ⦋0⦌) stdSimplex1Vertex0 =
        ((ihom (Δ[1] : SSet.{u})).map F.hom).app (op ⦋0⦌)
          ((pullback.snd (endpointPoint X.obj x₀ x₁) (endpointEvaluation X.obj)).app (op ⦋0⦌) v) := by
      dsimp only [a]
      change (pullback.snd (endpointPoint Y.obj y₀ y₁) (endpointEvaluation Y.obj)).app (op ⦋0⦌)
          ((SSet.yonedaEquiv.symm η.edge).app (op ⦋0⦌) stdSimplex1Vertex0) = _
      rw [hv0, SSet.yonedaEquiv_symm_app_objEquiv_symm]
      have hsrc : (endpointFiber Y.obj y₀ y₁).map (SimplexCategory.δ (1 : Fin 2)).op η.edge =
          (endpointFiberMap F.hom x₀ x₁).app (op ⦋0⦌) v := by
        have h1 := η.src_eq
        change (endpointFiber Y.obj y₀ y₁).map (SimplexCategory.δ (1 : Fin 2)).op η.edge =
          e.hom.hom.app (op ⦋0⦌) v at h1
        rw [h1, he]
        rfl
      change (pullback.snd (endpointPoint Y.obj y₀ y₁) (endpointEvaluation Y.obj)).app (op ⦋0⦌)
          ((endpointFiber Y.obj y₀ y₁).map (SimplexCategory.δ (1 : Fin 2)).op η.edge) = _
      rw [hsrc]
      change (endpointFiberMap F.hom x₀ x₁ ≫
          pullback.snd (endpointPoint Y.obj y₀ y₁) (endpointEvaluation Y.obj)).app (op ⦋0⦌) v = _
      dsimp only [endpointFiberMap]
      rw [pullback.lift_snd]
      rfl
    rw [ha0]
    dsimp only [lX]
    unfold internalHomVertexMap
    apply MonoidalClosed.curry'_injective
    rw [MonoidalClosed.curry'_uncurry', unitHomEquiv_symm_natural,
      ← MonoidalClosed.curry'_ihom_map, MonoidalClosed.curry'_uncurry']
  · dsimp only [K, internalHomEdgeEval₁]
    rw [transposeInternalHom_comp_eval]
    have hv1 : stdSimplex1Vertex1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      fin_cases i
      rfl
    have ha1 : a.app (op ⦋0⦌) stdSimplex1Vertex1 =
        SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y.obj) (MonoidalClosed.curry' g₀) := by
      dsimp only [a]
      change (pullback.snd (endpointPoint Y.obj y₀ y₁) (endpointEvaluation Y.obj)).app (op ⦋0⦌)
          ((SSet.yonedaEquiv.symm η.edge).app (op ⦋0⦌) stdSimplex1Vertex1) = _
      rw [hv1, SSet.yonedaEquiv_symm_app_objEquiv_symm]
      have htgt : (endpointFiber Y.obj y₀ y₁).map (SimplexCategory.δ (0 : Fin 2)).op η.edge = u :=
        η.tgt_eq
      change (pullback.snd (endpointPoint Y.obj y₀ y₁) (endpointEvaluation Y.obj)).app (op ⦋0⦌)
          ((endpointFiber Y.obj y₀ y₁).map (SimplexCategory.δ (0 : Fin 2)).op η.edge) = _
      rw [htgt]
      apply (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y.obj)).symm.injective
      rw [Equiv.symm_apply_apply, unitHomEquiv_symm_natural]
      dsimp only [u]
      rw [Equiv.symm_apply_apply, pullback.lift_snd]
    rw [ha1]
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  · apply SSet.boundary.hom_ext
    intro i
    fin_cases i
    · change SSet.boundary.ι (0 : Fin 2) ≫ (SSet.boundary 1).ι ≫ K =
        SSet.boundary.ι (0 : Fin 2) ≫ constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)
      rw [← Category.assoc, SSet.boundary.ι_ι]
      dsimp only [K]
      rw [transposeInternalHom_pre]
      have hy : a ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Y.obj =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            MonoidalClosed.curry' (endpointVertex Y.obj y₁) := by
        have := congrArg (fun φ ↦ φ ≫ CartesianMonoidalCategory.snd _ _) ha_end
        simpa [endpointEvaluation, endpointPoint] using this
      rw [hy]
      apply MonoidalClosed.uncurry_injective
      unfold transposeInternalHom constantInternalHomFamily MonoidalClosed.curry'
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext U z
      change (endpointVertex Y.obj y₁).app U z.2 =
        (SSet.boundary.ι (0 : Fin 2) ≫ fX ≫ F.hom).app U z.2
      have h1 : SSet.boundary.ι (0 : Fin 2) ≫ fX ≫ F.hom = endpointVertex Y.obj y₁ := by
        apply SSet.yonedaEquiv.injective
        rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_endpointVertex]
      rw [h1]
    · change SSet.boundary.ι (1 : Fin 2) ≫ (SSet.boundary 1).ι ≫ K =
        SSet.boundary.ι (1 : Fin 2) ≫ constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)
      rw [← Category.assoc, SSet.boundary.ι_ι]
      dsimp only [K]
      rw [transposeInternalHom_pre]
      have hx : a ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Y.obj =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            MonoidalClosed.curry' (endpointVertex Y.obj y₀) := by
        have := congrArg (fun φ ↦ φ ≫ CartesianMonoidalCategory.fst _ _) ha_end
        simpa [endpointEvaluation, endpointPoint] using this
      rw [hx]
      apply MonoidalClosed.uncurry_injective
      unfold transposeInternalHom constantInternalHomFamily MonoidalClosed.curry'
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext U z
      change (endpointVertex Y.obj y₀).app U z.2 =
        (SSet.boundary.ι (1 : Fin 2) ≫ fX ≫ F.hom).app U z.2
      have h0 : SSet.boundary.ι (1 : Fin 2) ≫ fX ≫ F.hom = endpointVertex Y.obj y₀ := by
        apply SSet.yonedaEquiv.injective
        rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_endpointVertex]
      rw [h0]

/-- The `n = 0` (`∂Δ[1] ↪ Δ[1]`) boundary lifting property for `counitMappingCylinderProj F`
under `EndpointFiberLocalEquivalenceInput F hX hY`. -/
theorem counitMappingCylinderProj_boundaryOne_hasLiftingProperty
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY) :
    HasLiftingProperty (SSet.boundary.{u} 1).ι (counitMappingCylinderProj F) :=
  counitMappingCylinderProj_boundary_hasLiftingProperty_of_relativeHomotopyLift F 0
    (relativeHomotopyLift_one F hX hY hlocal)

/-! ## Section 4: All-dimensional relative homotopy lifting for bicategorical equivalences -/

private lemma edgeHomotopyClass_internalHomEdgeOfTwoIso
    {A B : SSet.QCat.{u}} {f g : A ⟶ B} (a : f ≅ g) :
    edgeHomotopyClass (internalHomEdgeOfTwoIso a) =
      CategoryTheory.CatEnrichedOrdinary.Hom.base a.hom := by
  let _ : SSet.Quasicategory ((ihom A.obj).obj B.obj) :=
    @quasicategory_ihom A.obj B.obj B.property
  let m := CategoryTheory.CatEnrichedOrdinary.Hom.base a.hom
  let s := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj ((ihom A.obj).obj B.obj)) m
  change SSet.Truncated.HomotopyCategory.homMk s.choose = m
  exact s.choose_spec

private lemma transposeInternalHom_comp_ihom_map {A B C Q : SSet.{u}}
    (h : B ⟶ (ihom A).obj C) (k : C ⟶ Q) :
    transposeInternalHom h ≫ (ihom B).map k =
      transposeInternalHom (h ≫ (ihom A).map k) := by
  apply MonoidalClosed.uncurry_injective
  unfold transposeInternalHom
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right, Category.assoc]

private lemma ihom_map_comp_eval₀ {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₀ B =
      internalHomEdgeEval₀ A ≫ f := by
  ext U x
  change ((ihom.ev (Δ[1] : SSet.{u})).app B).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0,
        ((ihom (Δ[1] : SSet.{u})).map f).app U x) =
    f.app U (((ihom.ev (Δ[1] : SSet.{u})).app A).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x))
  have hnat := congrFun (congrArg (fun φ ↦ φ.app U) ((ihom.ev (Δ[1] : SSet.{u})).naturality f))
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x)
  exact hnat

private lemma ihom_map_comp_eval₁ {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₁ B =
      internalHomEdgeEval₁ A ≫ f := by
  ext U x
  change ((ihom.ev (Δ[1] : SSet.{u})).app B).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
        ((ihom (Δ[1] : SSet.{u})).map f).app U x) =
    f.app U (((ihom.ev (Δ[1] : SSet.{u})).app A).app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, x))
  have hnat := congrFun (congrArg (fun φ ↦ φ.app U) ((ihom.ev (Δ[1] : SSet.{u})).naturality f))
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, x)
  exact hnat

private lemma transposeInternalHom_edge_eval₀ {A B : SSet.QCat.{u}} {f g : A ⟶ B}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' g.hom))) :
    transposeInternalHom (SSet.yonedaEquiv.symm e.edge) ≫ internalHomEdgeEval₀ B.obj = f.hom := by
  dsimp only [internalHomEdgeEval₀]
  rw [transposeInternalHom_comp_eval]
  have hv0 : stdSimplex1Vertex0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl
  rw [hv0, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  have hsrc : ((ihom A.obj).obj B.obj).map (SimplexCategory.δ (1 : Fin 2)).op e.edge =
      SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' f.hom) := e.src_eq
  rw [hsrc]
  unfold internalHomVertexMap
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

private lemma transposeInternalHom_edge_eval₁ {A B : SSet.QCat.{u}} {f g : A ⟶ B}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' g.hom))) :
    transposeInternalHom (SSet.yonedaEquiv.symm e.edge) ≫ internalHomEdgeEval₁ B.obj = g.hom := by
  dsimp only [internalHomEdgeEval₁]
  rw [transposeInternalHom_comp_eval]
  have hv1 : stdSimplex1Vertex1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl
  rw [hv1, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  have htgt : ((ihom A.obj).obj B.obj).map (SimplexCategory.δ (0 : Fin 2)).op e.edge =
      SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' g.hom) := e.tgt_eq
  rw [htgt]
  unfold internalHomVertexMap
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

private lemma transposeInternalHom_edge_mem_equiv {A B : SSet.QCat.{u}} {f g : A ⟶ B}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' g.hom)))
    (he : EdgeIsEquivalence e) :
    SSet.Subcomplex.range (transposeInternalHom (SSet.yonedaEquiv.symm e.edge)) ≤
      equivalenceEdgeInternalHom B.obj := by
  let _ : SSet.Quasicategory B.obj := B.property
  rintro U _ ⟨x, rfl⟩ i
  rw [← NatTrans.naturality_apply (transposeInternalHom (SSet.yonedaEquiv.symm e.edge))
    (SimplexCategory.const ⦋0⦌ U.unop i).op x]
  let a : A.obj _⦋0⦌ := A.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op x
  have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) B.obj
      ((transposeInternalHom (SSet.yonedaEquiv.symm e.edge)).app (op ⦋0⦌) a) =
      SSet.yonedaEquiv.symm e.edge ≫ internalHomEvaluationAtVertex A.obj B.obj a := by
    rw [← transposeInternalHom_comp_eval, transposeInternalHom_transpose]
  have hEdgeEq : (SSet.Edge.mk' (SSet.yonedaEquiv
      (internalHomVertexMap (Δ[1] : SSet.{u}) B.obj
        ((transposeInternalHom (SSet.yonedaEquiv.symm e.edge)).app (op ⦋0⦌) a)))).edge =
      (e.map (internalHomEvaluationAtVertex A.obj B.obj a)).edge := by
    simp only [SSet.Edge.mk'_edge, hmap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      SSet.Edge.map_edge]
  exact edgeIsEquivalence_of_edge_eq _ (e.map (internalHomEvaluationAtVertex A.obj B.obj a))
    hEdgeEq (he.map (internalHomEvaluationAtVertex A.obj B.obj a))

private lemma transposeInternalHom_id_edge {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    transposeInternalHom (SSet.yonedaEquiv.symm
      (SSet.Edge.id (SSet.unitHomEquiv ((ihom A.obj).obj B.obj)
        (MonoidalClosed.curry' f.hom))).edge) =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) f.hom := by
  apply MonoidalClosed.uncurry_injective
  unfold transposeInternalHom constantInternalHomFamily
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  ext U z
  rcases z with ⟨t, a⟩
  have hconst : SSet.yonedaEquiv.symm
      (SSet.Edge.id (SSet.unitHomEquiv ((ihom A.obj).obj B.obj)
        (MonoidalClosed.curry' f.hom))).edge =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change ((ihom A.obj).obj B.obj).map (SimplexCategory.σ (0 : Fin 1)).op
        (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' f.hom)) =
      ((ihom A.obj).obj B.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' f.hom))
    have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      fin_cases i <;> rfl
    rw [hσ]
  rw [hconst, MonoidalClosed.uncurry_natural_left]
  unfold MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_curry]
  rfl

/-- Relative homotopy lifting of `∂Δ[m] ↪ Δ[m]` holds in every dimension `m : ℕ` for any
bicategorical equivalence `f : A ⟶ B` in `SSet.QCat`. -/
theorem relativeHomotopyLift_of_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (f : A ⟶ B) (hf : IsBicategoricalEquivalence f) (m : ℕ) :
    RelativeHomotopyLiftAt f m := by
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory ((ihom A.obj).obj B.obj) :=
    @quasicategory_ihom A.obj B.obj B.property
  obtain ⟨e, he⟩ := hf
  subst he
  let η := internalHomEdgeOfTwoIso e.unit
  let ε := internalHomEdgeOfTwoIso e.counit
  have hη : EdgeIsEquivalence η := internalHomEdgeOfTwoIso_isEquivalence e.unit
  let Q := (ihom A.obj).obj B.obj
  have hη_src : ((ihom A.obj).map e.hom.hom).app (op ⦋0⦌)
      (SSet.unitHomEquiv ((ihom A.obj).obj A.obj) (MonoidalClosed.curry' (𝟙 A : A ⟶ A).hom)) =
      SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom) := by
    apply (SSet.unitHomEquiv Q).symm.injective
    rw [Equiv.symm_apply_apply, unitHomEquiv_symm_natural, Equiv.symm_apply_apply,
      MonoidalClosed.curry'_ihom_map]
    change MonoidalClosed.curry' (𝟙 A.obj ≫ e.hom.hom) = MonoidalClosed.curry' e.hom.hom
    rw [Category.id_comp]
  have hη_tgt : ((ihom A.obj).map e.hom.hom).app (op ⦋0⦌)
      (SSet.unitHomEquiv ((ihom A.obj).obj A.obj)
        (MonoidalClosed.curry' (e.hom ≫ e.inv).hom)) =
      SSet.unitHomEquiv Q (MonoidalClosed.curry' ((e.hom ≫ e.inv) ≫ e.hom).hom) := by
    apply (SSet.unitHomEquiv Q).symm.injective
    rw [Equiv.symm_apply_apply, unitHomEquiv_symm_natural, Equiv.symm_apply_apply,
      MonoidalClosed.curry'_ihom_map]
    rfl
  have hε_src : (internalHomPrecomp e.hom.hom B.obj).app (op ⦋0⦌)
      (SSet.unitHomEquiv ((ihom B.obj).obj B.obj)
        (MonoidalClosed.curry' (e.inv ≫ e.hom).hom)) =
      SSet.unitHomEquiv Q (MonoidalClosed.curry' ((e.hom ≫ e.inv) ≫ e.hom).hom) := by
    apply (SSet.unitHomEquiv Q).symm.injective
    rw [Equiv.symm_apply_apply, unitHomEquiv_symm_natural, Equiv.symm_apply_apply]
    dsimp only [internalHomPrecomp]
    rw [curry'_comp_pre]
    change MonoidalClosed.curry' (e.hom.hom ≫ e.inv.hom ≫ e.hom.hom) =
      MonoidalClosed.curry' ((e.hom.hom ≫ e.inv.hom) ≫ e.hom.hom)
    rw [Category.assoc]
  have hε_tgt : (internalHomPrecomp e.hom.hom B.obj).app (op ⦋0⦌)
      (SSet.unitHomEquiv ((ihom B.obj).obj B.obj) (MonoidalClosed.curry' (𝟙 B : B ⟶ B).hom)) =
      SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom) := by
    apply (SSet.unitHomEquiv Q).symm.injective
    rw [Equiv.symm_apply_apply, unitHomEquiv_symm_natural, Equiv.symm_apply_apply]
    dsimp only [internalHomPrecomp]
    rw [curry'_comp_pre]
    change MonoidalClosed.curry' (e.hom.hom ≫ 𝟙 B.obj) = MonoidalClosed.curry' e.hom.hom
    rw [Category.comp_id]
  let ηPost : SSet.Edge
      (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom))
      (SSet.unitHomEquiv Q (MonoidalClosed.curry' ((e.hom ≫ e.inv) ≫ e.hom).hom)) :=
    SSet.Edge.castEndpoints hη_src.symm hη_tgt.symm (η.map ((ihom A.obj).map e.hom.hom))
  let εPre : SSet.Edge
      (SSet.unitHomEquiv Q (MonoidalClosed.curry' ((e.hom ≫ e.inv) ≫ e.hom).hom))
      (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom)) :=
    SSet.Edge.castEndpoints hε_src.symm hε_tgt.symm (ε.map (internalHomPrecomp e.hom.hom B.obj))
  have htri_ho :
      edgeHomotopyClass ηPost ≫ edgeHomotopyClass εPre =
        𝟙 (homotopyObject (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom))) := by
    have h1 : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (e.unit.hom ▷ e.hom))
        (edgeHomotopyClass ηPost) := by
      refine (qcat_base_whiskerRight_heq e.unit.hom e.hom).trans ?_
      rw [← edgeHomotopyClass_internalHomEdgeOfTwoIso e.unit]
      exact (edgeHomotopyClass_map_heq η ((ihom A.obj).map e.hom.hom)).trans
        (edgeHomotopyClass_castEndpoints_heq hη_src.symm hη_tgt.symm _).symm
    have h2 : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (e.hom ◁ e.counit.hom))
        (edgeHomotopyClass εPre) := by
      refine (qcat_base_whiskerLeft_heq e.hom e.counit.hom).trans ?_
      rw [← edgeHomotopyClass_internalHomEdgeOfTwoIso e.counit]
      exact (edgeHomotopyClass_map_heq ε (internalHomPrecomp e.hom.hom B.obj)).trans
        (edgeHomotopyClass_castEndpoints_heq hε_src.symm hε_tgt.symm _).symm
    have htri0 := congrArg (fun α ↦ α.hom) e.left_triangle
    change (e.unit.hom ▷ e.hom) ≫ (Bicategory.associator e.hom e.inv e.hom).hom ≫
        (e.hom ◁ e.counit.hom) =
      (Bicategory.leftUnitor e.hom).hom ≫ (Bicategory.rightUnitor e.hom).inv at htri0
    simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
      Category.id_comp] at htri0
    have htri := congrArg CategoryTheory.CatEnrichedOrdinary.Hom.base htri0
    rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_comp] at htri
    have hbase_id :
        CategoryTheory.CatEnrichedOrdinary.Hom.base (𝟙 (e.hom ≫ 𝟙 B)) =
          𝟙 (CategoryTheory.CatEnrichedOrdinary.homEquiv (e.hom ≫ 𝟙 B)) :=
      CategoryTheory.CatEnrichedOrdinary.Hom.base_id (e.hom ≫ 𝟙 B)
    have htri' :
        HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (e.unit.hom ▷ e.hom) ≫
            CategoryTheory.CatEnrichedOrdinary.Hom.base (e.hom ◁ e.counit.hom))
          (𝟙 (CategoryTheory.CatEnrichedOrdinary.homEquiv (e.hom ≫ 𝟙 B))) :=
      (heq_of_eq htri).trans (heq_of_eq hbase_id)
    have hcomp_heq : ∀ {C : Type u} [Category.{u} C] {a b c a' b' c' : C}
        (ha : a = a') (hb : b = b') (hc : c = c')
        {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'},
        HEq u u' → HEq v v' → HEq (u ≫ v) (u' ≫ v') := by
      rintro C _ a b c _ _ _ rfl rfl rfl u v u' v' hu hv
      cases hu
      cases hv
      rfl
    have hid_heq : ∀ {C : Type u} [Category.{u} C] {a a' : C} (ha : a = a'),
        HEq (𝟙 a) (𝟙 a') := by
      rintro C _ a _ rfl
      rfl
    have ha : CategoryTheory.CatEnrichedOrdinary.homEquiv (𝟙 A ≫ e.hom) =
        homotopyObject (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom)) := by
      rw [Category.id_comp]
      rfl
    have hb : CategoryTheory.CatEnrichedOrdinary.homEquiv ((e.hom ≫ e.inv) ≫ e.hom) =
        homotopyObject (SSet.unitHomEquiv Q (MonoidalClosed.curry' ((e.hom ≫ e.inv) ≫ e.hom).hom)) :=
      rfl
    have hc : CategoryTheory.CatEnrichedOrdinary.homEquiv (e.hom ≫ 𝟙 B) =
        homotopyObject (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom)) := by
      rw [Category.comp_id]
      rfl
    exact eq_of_heq (((hcomp_heq ha hb hc h1 h2).symm.trans htri').trans (hid_heq hc))
  have htri_ho2 :
      SSet.Truncated.HomotopyCategory₂.homMk ηPost.toTruncated ≫
        SSet.Truncated.HomotopyCategory₂.homMk εPre.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk
        (SSet.Edge.id (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom))).toTruncated := by
    have hmap := congrArg
      (Truncated.homotopyCategoryToHomotopyCategory₂ ((SSet.truncation 2).obj Q)).map htri_ho
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hmap
    change (Truncated.homotopyCategoryToHomotopyCategory₂ ((SSet.truncation 2).obj Q)).map
        (SSet.Truncated.HomotopyCategory.homMk ηPost.toTruncated) ≫
      (Truncated.homotopyCategoryToHomotopyCategory₂ ((SSet.truncation 2).obj Q)).map
        (SSet.Truncated.HomotopyCategory.homMk εPre.toTruncated) = 𝟙 _ at hmap
    rw [Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk,
      Truncated.homotopyCategoryToHomotopyCategory₂_map_homMk] at hmap
    exact hmap.trans (SSet.Truncated.HomotopyCategory₂.homMk_id _).symm
  let cs : SSet.Truncated.Edge.CompStruct ηPost.toTruncated εPre.toTruncated
      (SSet.Edge.id (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom))).toTruncated :=
    SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac htri_ho2
  let σTri : Q _⦋2⦌ := cs.simplex
  have hσTri_d2 : Q.map (SimplexCategory.δ (2 : Fin 3)).op σTri = ηPost.edge := cs.d₂
  have hσTri_d0 : Q.map (SimplexCategory.δ (0 : Fin 3)).op σTri = εPre.edge := cs.d₀
  have hσTri_d1 : Q.map (SimplexCategory.δ (1 : Fin 3)).op σTri =
      (SSet.Edge.id (SSet.unitHomEquiv Q (MonoidalClosed.curry' e.hom.hom))).edge := cs.d₁
  let HηRaw : A.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    transposeInternalHom (SSet.yonedaEquiv.symm η.edge)
  let HηEq : A.obj ⟶ (equivalenceEdgeInternalHom A.obj : SSet.{u}) :=
    SSet.Subcomplex.lift HηRaw (transposeInternalHom_edge_mem_equiv η hη)
  let Hε : B.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj B.obj :=
    transposeInternalHom (SSet.yonedaEquiv.symm ε.edge)
  let T : A.obj ⟶ (ihom (Δ[2] : SSet.{u})).obj B.obj :=
    transposeInternalHom (SSet.yonedaEquiv.symm σTri)
  have hT_d2 : T ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (2 : Fin 3))).app B.obj =
      HηRaw ≫ (ihom (Δ[1] : SSet.{u})).map e.hom.hom := by
    dsimp only [T, HηRaw]
    rw [transposeInternalHom_comp_ihom_map]
    apply transposeInternalHom_injective
    rw [← transposeInternalHom_pre, transposeInternalHom_transpose, transposeInternalHom_transpose]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change Q.map (SimplexCategory.δ (2 : Fin 3)).op σTri =
      ((ihom A.obj).map e.hom.hom).app (op ⦋1⦌) η.edge
    rw [hσTri_d2]
    rfl
  have hT_d0 : T ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 3))).app B.obj =
      e.hom.hom ≫ Hε := by
    dsimp only [T, Hε]
    apply transposeInternalHom_injective
    rw [← transposeInternalHom_pre, transposeInternalHom_transpose,
      transposeInternalHom_comp, transposeInternalHom_transpose]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change Q.map (SimplexCategory.δ (0 : Fin 3)).op σTri =
      (internalHomPrecomp e.hom.hom B.obj).app (op ⦋1⦌) ε.edge
    rw [hσTri_d0]
    rfl
  have hT_d1 : T ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app B.obj =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) e.hom.hom := by
    dsimp only [T]
    rw [← transposeInternalHom_id_edge e.hom]
    apply transposeInternalHom_injective
    rw [← transposeInternalHom_pre, transposeInternalHom_transpose, transposeInternalHom_transpose]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hσTri_d1
  intro u v huv
  have : HasLiftingProperty (SSet.boundary.{u} m).ι (equivEdgeEval₁ A.obj) :=
    equivEdgeEval₁_mem_monomorphisms_rlp A.obj _ (monomorphisms.infer_property _)
  have hsqHA : CommSq (u ≫ HηEq) (SSet.boundary.{u} m).ι (equivEdgeEval₁ A.obj)
      (v ≫ e.inv.hom) := by
    constructor
    rw [Category.assoc]
    change u ≫ (HηEq ≫ (equivalenceEdgeInternalHom A.obj).ι) ≫ internalHomEdgeEval₁ A.obj =
      (SSet.boundary.{u} m).ι ≫ v ≫ e.inv.hom
    rw [SSet.Subcomplex.lift_ι, transposeInternalHom_edge_eval₁]
    change u ≫ e.hom.hom ≫ e.inv.hom = (SSet.boundary.{u} m).ι ≫ v ≫ e.inv.hom
    rw [← Category.assoc, huv, Category.assoc]
  let HA : (Δ[m] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom A.obj : SSet.{u}) := hsqHA.lift
  let lA : (Δ[m] : SSet.{u}) ⟶ A.obj := HA ≫ equivEdgeEval₀ A.obj
  have hlA : (SSet.boundary.{u} m).ι ≫ lA = u := by
    dsimp only [lA]
    rw [← Category.assoc, hsqHA.fac_left, Category.assoc]
    change u ≫ (HηEq ≫ (equivalenceEdgeInternalHom A.obj).ι) ≫ internalHomEdgeEval₀ A.obj = u
    rw [SSet.Subcomplex.lift_ι, transposeInternalHom_edge_eval₀]
    exact Category.comp_id u
  let HAB : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B.obj :=
    HA ≫ (equivalenceEdgeInternalHom A.obj).ι ≫ (ihom (Δ[1] : SSet.{u})).map e.hom.hom
  let vε : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B.obj := v ≫ Hε
  have hcompatHorn :
      SSet.stdSimplex.δ (0 : Fin 2) ≫ transposeInternalHom HAB =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ transposeInternalHom vε := by
    rw [transposeInternalHom_pre, transposeInternalHom_pre,
      pre_delta0_eq_eval1_comp, pre_delta1_eq_eval0_comp]
    congr 2
    dsimp only [HAB, vε, Hε]
    rw [Category.assoc, Category.assoc, ihom_map_comp_eval₁, ← Category.assoc,
      Category.assoc v,
      transposeInternalHom_edge_eval₀]
    change (HA ≫ equivEdgeEval₁ A.obj) ≫ e.hom.hom = v ≫ e.inv.hom ≫ e.hom.hom
    rw [hsqHA.fac_right, Category.assoc]
  let hornMap : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ (ihom (Δ[m] : SSet.{u})).obj B.obj :=
    SSet.horn₂₁.isPushout.desc (transposeInternalHom HAB) (transposeInternalHom vε) hcompatHorn
  let bot : (Δ[m] : SSet.{u}) ⟶ (ihom (Λ[2, (1 : Fin 3)] : SSet.{u})).obj B.obj :=
    transposeInternalHom hornMap
  have hinner : SSet.innerAnodyneExtensions (SSet.horn.{u} 2 (1 : Fin 3)).ι :=
    SSet.innerAnodyneExtensions.horn_ι (by simp) (by simp)
  have : HasLiftingProperty (SSet.boundary.{u} m).ι
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app B.obj) :=
    pre_innerAnodyne_mem_monomorphisms_rlp hinner _ (monomorphisms.infer_property _)
  have hsqPsi : CommSq (u ≫ T) (SSet.boundary.{u} m).ι
      ((MonoidalClosed.pre (SSet.horn.{u} 2 (1 : Fin 3)).ι).app B.obj) bot := by
    constructor
    apply transposeInternalHom_injective
    dsimp only [bot]
    rw [← transposeInternalHom_pre, transposeInternalHom_comp (SSet.boundary.{u} m).ι,
      transposeInternalHom_transpose]
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, SSet.horn₂₁.isPushout.inl_desc]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre, transposeInternalHom_transpose,
        transposeInternalHom_comp, transposeInternalHom_transpose]
      have hface : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (2 : Fin 3) := by simp
      rw [hface, Category.assoc, hT_d2]
      dsimp only [HAB]
      rw [← Category.assoc (SSet.boundary.{u} m).ι, hsqHA.fac_left, Category.assoc, ← Category.assoc HηEq,
        SSet.Subcomplex.lift_ι]
    · rw [← Category.assoc, ← Category.assoc, SSet.horn₂₁.isPushout.inr_desc]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre, transposeInternalHom_transpose,
        transposeInternalHom_comp, transposeInternalHom_transpose]
      have hface : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (0 : Fin 3) := by simp
      rw [hface, Category.assoc, hT_d0]
      dsimp only [vε]
      rw [← Category.assoc, huv, Category.assoc]
  let Ψ : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[2] : SSet.{u})).obj B.obj := hsqPsi.lift
  let K : (Δ[m] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj B.obj :=
    Ψ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 3))).app B.obj
  refine ⟨lA, K, hlA, ?_, ?_, ?_⟩
  · have h1 : Ψ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (2 : Fin 3))).app B.obj = HAB := by
      have hface : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (2 : Fin 3) := by simp
      rw [← hface, pre_comp_app, ← Category.assoc, hsqPsi.fac_right]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre]
      dsimp only [bot]
      rw [transposeInternalHom_transpose, SSet.horn₂₁.isPushout.inl_desc]
    have hvertex : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
      ext U x
      apply SSet.stdSimplex.ext
      intro i
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)) =
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i))
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = j
      fin_cases j
      rfl
    have hpre : K ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app B.obj =
        HAB ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app B.obj := by
      dsimp only [K]
      rw [Category.assoc, ← pre_comp_app, hvertex, pre_comp_app, ← Category.assoc, h1]
    rw [pre_delta1_eq_eval0_comp, pre_delta1_eq_eval0_comp] at hpre
    have hHAB0 : HAB ≫ internalHomEdgeEval₀ B.obj = lA ≫ e.hom.hom := by
      dsimp only [HAB, lA, equivEdgeEval₀]
      simp only [Category.assoc, ihom_map_comp_eval₀]
    rw [hHAB0] at hpre
    have hpre' := congrArg MonoidalClosed.uncurry hpre
    unfold constantInternalHomFamily at hpre'
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at hpre'
    ext U a
    exact congrFun (congrArg (fun φ ↦ φ.app U) hpre')
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)), a)
  · have h1 : Ψ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 3))).app B.obj = vε := by
      have hface : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι =
          SSet.stdSimplex.δ (0 : Fin 3) := by simp
      rw [← hface, pre_comp_app, ← Category.assoc, hsqPsi.fac_right]
      apply transposeInternalHom_injective
      rw [← transposeInternalHom_pre]
      dsimp only [bot]
      rw [transposeInternalHom_transpose, SSet.horn₂₁.isPushout.inr_desc]
    have hvertex : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
      ext U x
      apply SSet.stdSimplex.ext
      intro i
      change (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i)) =
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i))
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom i = j
      fin_cases j
      rfl
    have hpre : K ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app B.obj =
        vε ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app B.obj := by
      dsimp only [K]
      rw [Category.assoc, ← pre_comp_app, hvertex, pre_comp_app, ← Category.assoc, h1]
    rw [pre_delta0_eq_eval1_comp, pre_delta0_eq_eval1_comp] at hpre
    have hvε1 : vε ≫ internalHomEdgeEval₁ B.obj = v := by
      dsimp only [vε, Hε]
      rw [Category.assoc, transposeInternalHom_edge_eval₁]
      exact Category.comp_id v
    rw [hvε1] at hpre
    have hpre' := congrArg MonoidalClosed.uncurry hpre
    unfold constantInternalHomFamily at hpre'
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at hpre'
    ext U a
    exact congrFun (congrArg (fun φ ↦ φ.app U) hpre')
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)), a)
  · dsimp only [K]
    rw [← Category.assoc, hsqPsi.fac_left, Category.assoc, hT_d1]
    apply MonoidalClosed.uncurry_injective
    unfold constantInternalHomFamily
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry]
    ext U z
    rfl

/-- Any bicategorical equivalence `f : A ⟶ B` in `SSet.QCat` has the positive-dimensional
boundary lifting property `∂Δ[n + 1] ↪ Δ[n + 1]` against `counitMappingCylinderProj f` for
every `n : ℕ`. -/
theorem counitMappingCylinderProj_hasLiftingProperty_of_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (f : A ⟶ B) (hf : IsBicategoricalEquivalence f) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι (counitMappingCylinderProj f) :=
  counitMappingCylinderProj_boundary_hasLiftingProperty_of_relativeHomotopyLift f n
    (relativeHomotopyLift_of_isBicategoricalEquivalence f hf (n + 1))

/-! ## Section 5: Consequences for `EndpointFiberLocalEquivalenceInput` and `∂Δ[2] ↪ Δ[2]` -/

/-- Under `EndpointFiberLocalEquivalenceInput F hX hY`, every local endpoint-fiber map
`endpointFiberQCatMap F x y` satisfies relative homotopy lifting in every dimension `m : ℕ`. -/
theorem endpointFiberQCatMap_relativeHomotopyLift
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY)
    (x y : X.obj _⦋0⦌) (m : ℕ) :
    RelativeHomotopyLiftAt (endpointFiberQCatMap F x y (hX x y)
      (hY (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))) m :=
  relativeHomotopyLift_of_isBicategoricalEquivalence _ (hlocal x y) m

/-- Reduction of the full `EndpointFiberMappingCylinderPosBoundaryLiftContract` to higher
relative homotopy lifting `RelativeHomotopyLiftAt F (n + 2)` (since `m = 1` is already
discharged by `relativeHomotopyLift_one`). -/
theorem endpointFiberMappingCylinderPosBoundaryLiftContract_of_higherRelativeHomotopyLift
    (hhigh : ∀ {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
      (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
      (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y)),
      EndpointFiberLocalEquivalenceInput F hX hY →
        ∀ n : ℕ, RelativeHomotopyLiftAt F (n + 2)) :
    EndpointFiberMappingCylinderPosBoundaryLiftContract.{u} := by
  intro X Y F hX hY hlocal n
  cases n with
  | zero =>
      exact counitMappingCylinderProj_boundaryOne_hasLiftingProperty F hX hY hlocal
  | succ n =>
      exact counitMappingCylinderProj_boundary_hasLiftingProperty_of_relativeHomotopyLift
        F (n + 1) (hhigh F hX hY hlocal n)

/-- The order-preserving left-cone collapse `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending
`(0, 0) ↦ 0`, `(1, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 1) ↦ 2`. -/
private def squareToTriangle :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ (Δ[2] : SSet.{u}) where
  app U := TypeCat.ofHom fun (z : (Δ[1] : SSet.{u}).obj U × (Δ[1] : SSet.{u}).obj U) ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦
          if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then (0 : Fin 3)
          else if ((SSet.stdSimplex.objEquiv z.2).toOrderHom i : Fin 2) = 0 then (1 : Fin 3)
          else (2 : Fin 3),
        by
          intro i j hij
          have h1 := (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij
          have h2 := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
          dsimp only
          have h1' : ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom j).val := h1
          have h2' : ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.2).toOrderHom j).val := h2
          split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero] at * <;>
            simp only [Fin.le_def] <;> omega⟩)
  naturality U V f := by
    ext z
    apply SSet.stdSimplex.ext
    intro i
    rfl

/-- The lower triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` with vertices `(0, 0) → (0, 1) → (1, 1)`
(first coordinate is the `ihom Δ[1]` parameter, second coordinate is the edge direction). -/
private def triangleToSquareLower :
    (Δ[2] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) :=
  CartesianMonoidalCategory.lift
    (SSet.stdSimplex.σ (0 : Fin 2))
    (SSet.stdSimplex.σ (1 : Fin 2))

/-- The upper triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` with vertices `(0, 0) → (1, 0) → (1, 1)`
(first coordinate is the `ihom Δ[1]` parameter, second coordinate is the edge direction). -/
private def triangleToSquareUpper :
    (Δ[2] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) :=
  CartesianMonoidalCategory.lift
    (SSet.stdSimplex.σ (1 : Fin 2))
    (SSet.stdSimplex.σ (0 : Fin 2))

private lemma yonedaEquiv_delta_comp {Q : SSet.{u}} {n : ℕ} (k : Fin (n + 2))
    (φ : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ φ) = Q.δ k (SSet.yonedaEquiv φ) := by
  rw [SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv (SSet.stdSimplex.δ k) =
      (Δ[n + 1] : SSet.{u}).map (SimplexCategory.δ k).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl
  rw [h, NatTrans.naturality_apply]
  rfl

private lemma endpointFiber_edge_homotopy_eq {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₀ x₂ : Q _⦋0⦌}
    (e₀ e₁ : SSet.Edge x₀ x₂)
    (β : (Δ[1] : SSet.{u}) ⟶ endpointFiber Q x₀ x₂)
    (hβ0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ β ≫
        pullback.snd (endpointPoint Q x₀ x₂) (endpointEvaluation Q) =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
          MonoidalClosed.curry' (SSet.yonedaEquiv.symm e₀.edge))
    (hβ1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ β ≫
        pullback.snd (endpointPoint Q x₀ x₂) (endpointEvaluation Q) =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
          MonoidalClosed.curry' (SSet.yonedaEquiv.symm e₁.edge)) :
    SSet.Truncated.HomotopyCategory₂.homMk e₀.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk e₁.toTruncated := by
  let a : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
    β ≫ pullback.snd (endpointPoint Q x₀ x₂) (endpointEvaluation Q)
  let sq : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ Q := MonoidalClosed.uncurry a
  have ha_end : a ≫ endpointEvaluation Q =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ endpointPoint Q x₀ x₂ := by
    dsimp only [a]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    congr 1
  let sLo : Q _⦋2⦌ := SSet.yonedaEquiv (triangleToSquareLower ≫ sq)
  let sHi : Q _⦋2⦌ := SSet.yonedaEquiv (triangleToSquareUpper ≫ sq)
  let diagEdge : Q _⦋1⦌ := Q.δ 1 sLo
  have hdiag_src : Q.δ 1 diagEdge = x₀ := by
    have hcomp : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫
        triangleToSquareLower =
        CartesianMonoidalCategory.lift
          (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        · dsimp only [triangleToSquareLower]
          simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.lift_snd]
          change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
            SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ _) =
            SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
          rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
          congr 1
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    have hsrc_eval : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫
        SSet.stdSimplex.δ (1 : Fin 3) ≫ triangleToSquareLower ≫ sq) = x₀ := by
      rw [← Category.assoc (SSet.stdSimplex.δ (1 : Fin 3)),
        ← Category.assoc (SSet.stdSimplex.δ (1 : Fin 2)), hcomp]
      have heval : CartesianMonoidalCategory.lift
          (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2)) ≫ sq =
          SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀.edge := by
        have h1' := congrArg MonoidalClosed.uncurry (show SSet.stdSimplex.δ (1 : Fin 2) ≫ a = _ from hβ0)
        rw [MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (1 : Fin 2)),
          MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}))] at h1'
        unfold MonoidalClosed.curry' at h1'
        rw [MonoidalClosed.uncurry_curry] at h1'
        ext U z
        have hz := congrFun (congrArg (fun φ ↦ φ.app U) h1')
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U z, z)
        exact hz
      rw [heval, SSet.yonedaEquiv_comp]
      exact e₀.src_eq
    simpa only [diagEdge, sLo, yonedaEquiv_delta_comp] using hsrc_eval
  have hdiag_tgt : Q.δ 0 diagEdge = x₂ := by
    have hcomp : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫
        triangleToSquareLower =
        CartesianMonoidalCategory.lift
          (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        · dsimp only [triangleToSquareLower]
          simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.lift_snd]
          change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
            SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ _) =
            SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
          rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
          congr 1
    have htgt_eval : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫
        SSet.stdSimplex.δ (1 : Fin 3) ≫ triangleToSquareLower ≫ sq) = x₂ := by
      rw [← Category.assoc (SSet.stdSimplex.δ (1 : Fin 3)),
        ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)), hcomp]
      have heval : CartesianMonoidalCategory.lift
          (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2)) ≫ sq =
          SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₁.edge := by
        have h1' := congrArg MonoidalClosed.uncurry (show SSet.stdSimplex.δ (0 : Fin 2) ≫ a = _ from hβ1)
        rw [MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (0 : Fin 2)),
          MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}))] at h1'
        unfold MonoidalClosed.curry' at h1'
        rw [MonoidalClosed.uncurry_curry] at h1'
        ext U z
        have hz := congrFun (congrArg (fun φ ↦ φ.app U) h1')
          ((SSet.stdSimplex.δ (0 : Fin 2)).app U z, z)
        exact hz
      rw [heval, SSet.yonedaEquiv_comp]
      exact e₁.tgt_eq
    simpa only [diagEdge, sLo, yonedaEquiv_delta_comp] using htgt_eval
  let diag : SSet.Edge x₀ x₂ := SSet.Edge.mk diagEdge hdiag_src hdiag_tgt
  have hsLo_d2 : Q.δ 2 sLo = (SSet.Edge.id x₀).edge := by
    have hcomp : SSet.stdSimplex.δ (2 : Fin 3) ≫ triangleToSquareLower =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0)
          (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [triangleToSquareLower]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, delta2_comp_sigma0_eq_const0]
      · dsimp only [triangleToSquareLower]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        rw [← SSet.stdSimplex.map_id]
        change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = SSet.stdSimplex.map (𝟙 ⦋1⦌)
        rw [← SSet.stdSimplex.map_comp]
        congr 1
        ext i; fin_cases i <;> rfl
    have hfst := congrArg (fun φ ↦ φ ≫ CartesianMonoidalCategory.fst _ _) ha_end
    simp only [endpointEvaluation, endpointPoint, Category.assoc,
      CartesianMonoidalCategory.lift_fst] at hfst
    have hfst' := congrArg MonoidalClosed.uncurry hfst
    rw [MonoidalClosed.uncurry_pre_app] at hfst'
    nth_rw 2 [MonoidalClosed.uncurry_natural_left] at hfst'
    unfold MonoidalClosed.curry' at hfst'
    rw [MonoidalClosed.uncurry_curry] at hfst'
    have heval : SSet.stdSimplex.δ (2 : Fin 3) ≫ triangleToSquareLower ≫ sq =
        CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
          (SSet.unitHomEquiv Q).symm x₀ := by
      rw [← Category.assoc, hcomp]
      ext U z
      have hz := congrFun (congrArg (fun φ ↦ φ.app U) hfst')
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)), z)
      have hpt : (SSet.stdSimplex.δ (1 : Fin 2)).app U
          ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      change sq.app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, z) = _
      rw [← hpt]
      exact hz
    have hy := congrArg SSet.yonedaEquiv heval
    simpa only [sLo, yonedaEquiv_delta_comp] using hy.trans (by
      change Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀ =
        Q.map (SimplexCategory.σ (0 : Fin 1)).op x₀
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      rw [hσ])
  have hsLo_d0 : Q.δ 0 sLo = e₁.edge := by
    have hcomp : SSet.stdSimplex.δ (0 : Fin 3) ≫ triangleToSquareLower =
        CartesianMonoidalCategory.lift
          (𝟙 (Δ[1] : SSet.{u}))
          (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [triangleToSquareLower]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, delta0_comp_sigma0_eq_id]
      · dsimp only [triangleToSquareLower]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        ext U z; apply SSet.stdSimplex.ext; intro i
        change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z).toOrderHom i)) = _
        generalize (SSet.stdSimplex.objEquiv z).toOrderHom i = j; fin_cases j <;> rfl
    have h1' := congrArg MonoidalClosed.uncurry (show SSet.stdSimplex.δ (0 : Fin 2) ≫ a = _ from hβ1)
    rw [MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (0 : Fin 2)),
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}))] at h1'
    unfold MonoidalClosed.curry' at h1'
    rw [MonoidalClosed.uncurry_curry] at h1'
    have heval : SSet.stdSimplex.δ (0 : Fin 3) ≫ triangleToSquareLower ≫ sq =
        SSet.yonedaEquiv.symm e₁.edge := by
      rw [← Category.assoc, hcomp]
      ext U z
      have hz := congrFun (congrArg (fun φ ↦ φ.app U) h1')
        (z, (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      have hpt : (SSet.stdSimplex.δ (0 : Fin 2)).app U
          ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      change sq.app U
          (z, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1) = _
      rw [← hpt]
      exact hz
    have hy := congrArg SSet.yonedaEquiv heval
    simpa only [sLo, yonedaEquiv_delta_comp, Equiv.apply_symm_apply] using hy
  have hsHi_d2 : Q.δ 2 sHi = e₀.edge := by
    have hcomp : SSet.stdSimplex.δ (2 : Fin 3) ≫ triangleToSquareUpper =
        CartesianMonoidalCategory.lift
          (𝟙 (Δ[1] : SSet.{u}))
          (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [triangleToSquareUpper]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [← SSet.stdSimplex.map_id]
        change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = SSet.stdSimplex.map (𝟙 ⦋1⦌)
        rw [← SSet.stdSimplex.map_comp]
        congr 1
        ext i; fin_cases i <;> rfl
      · dsimp only [triangleToSquareUpper]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, delta2_comp_sigma0_eq_const0]
    have h0' := congrArg MonoidalClosed.uncurry (show SSet.stdSimplex.δ (1 : Fin 2) ≫ a = _ from hβ0)
    rw [MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (1 : Fin 2)),
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}))] at h0'
    unfold MonoidalClosed.curry' at h0'
    rw [MonoidalClosed.uncurry_curry] at h0'
    have heval : SSet.stdSimplex.δ (2 : Fin 3) ≫ triangleToSquareUpper ≫ sq =
        SSet.yonedaEquiv.symm e₀.edge := by
      rw [← Category.assoc, hcomp]
      ext U z
      have hz := congrFun (congrArg (fun φ ↦ φ.app U) h0')
        (z, (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      have hpt : (SSet.stdSimplex.δ (1 : Fin 2)).app U
          ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      change sq.app U
          (z, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) = _
      rw [← hpt]
      exact hz
    have hy := congrArg SSet.yonedaEquiv heval
    simpa only [sHi, yonedaEquiv_delta_comp, Equiv.apply_symm_apply] using hy
  have hsHi_d0 : Q.δ 0 sHi = (SSet.Edge.id x₂).edge := by
    have hcomp : SSet.stdSimplex.δ (0 : Fin 3) ≫ triangleToSquareUpper =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1)
          (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [triangleToSquareUpper]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        ext U z; apply SSet.stdSimplex.ext; intro i
        change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z).toOrderHom i)) = _
        generalize (SSet.stdSimplex.objEquiv z).toOrderHom i = j; fin_cases j <;> rfl
      · dsimp only [triangleToSquareUpper]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, delta0_comp_sigma0_eq_id]
    have hsnd := congrArg (fun φ ↦ φ ≫ CartesianMonoidalCategory.snd _ _) ha_end
    simp only [endpointEvaluation, endpointPoint, Category.assoc,
      CartesianMonoidalCategory.lift_snd] at hsnd
    have hsnd' := congrArg MonoidalClosed.uncurry hsnd
    rw [MonoidalClosed.uncurry_pre_app] at hsnd'
    nth_rw 2 [MonoidalClosed.uncurry_natural_left] at hsnd'
    unfold MonoidalClosed.curry' at hsnd'
    rw [MonoidalClosed.uncurry_curry] at hsnd'
    have heval : SSet.stdSimplex.δ (0 : Fin 3) ≫ triangleToSquareUpper ≫ sq =
        CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
          (SSet.unitHomEquiv Q).symm x₂ := by
      rw [← Category.assoc, hcomp]
      ext U z
      have hz := congrFun (congrArg (fun φ ↦ φ.app U) hsnd')
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)), z)
      have hpt : (SSet.stdSimplex.δ (0 : Fin 2)).app U
          ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro i; rfl
      change sq.app U
          ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, z) = _
      rw [← hpt]
      exact hz
    have hy := congrArg SSet.yonedaEquiv heval
    simpa only [sHi, yonedaEquiv_delta_comp] using hy.trans (by
      change Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₂ =
        Q.map (SimplexCategory.σ (0 : Fin 1)).op x₂
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      rw [hσ])
  have hsHi_d1 : Q.δ 1 sHi = diag.edge := by
    have hcomp : SSet.stdSimplex.δ (1 : Fin 3) ≫ triangleToSquareUpper =
        SSet.stdSimplex.δ (1 : Fin 3) ≫ triangleToSquareLower := by
      apply CartesianMonoidalCategory.hom_ext <;>
        · dsimp only [triangleToSquareUpper, triangleToSquareLower]
          rw [Category.assoc, Category.assoc]
          simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
          change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ _) =
            SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
            SSet.stdSimplex.map (SimplexCategory.σ _)
          rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
          congr 1
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hy := congrArg (fun φ ↦ SSet.yonedaEquiv (φ ≫ sq)) hcomp
    rw [Category.assoc, Category.assoc, yonedaEquiv_delta_comp, yonedaEquiv_delta_comp] at hy
    exact hy
  let csLo : SSet.Edge.CompStruct (SSet.Edge.id x₀) e₁ diag :=
    SSet.Edge.CompStruct.mk sLo hsLo_d2 hsLo_d0 rfl
  let csHi : SSet.Edge.CompStruct e₀ (SSet.Edge.id x₂) diag :=
    SSet.Edge.CompStruct.mk sHi hsHi_d2 hsHi_d0 hsHi_d1
  have hLo := csLo.toTruncated.homotopyCategory₂_fac
  have hHi := csHi.toTruncated.homotopyCategory₂_fac
  have hid₀ : SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id x₀).toTruncated = 𝟙 _ :=
    SSet.Truncated.HomotopyCategory₂.homMk_id (X := (SSet.truncation 2).obj Q) ⟨x₀⟩
  have hid₂ : SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id x₂).toTruncated = 𝟙 _ :=
    SSet.Truncated.HomotopyCategory₂.homMk_id (X := (SSet.truncation 2).obj Q) ⟨x₂⟩
  rw [hid₀, Category.id_comp] at hLo
  rw [hid₂, Category.comp_id] at hHi
  exact hHi.trans hLo.symm

/-- Exact `∂Δ[2] ↪ Δ[2]` simplex lifting from `EndpointFiberLocalEquivalenceInput F hX hY`:
every `∂Δ[2]`-boundary in `X` whose image in `Y` extends to a `2`-simplex in `Y` extends to
a `2`-simplex in `X`. -/
theorem exists_simplex_lift_boundaryTwo
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY)
    (fX : (SSet.boundary.{u} 2 : SSet.{u}) ⟶ X.obj)
    (g₀ : (Δ[2] : SSet.{u}) ⟶ Y.obj)
    (hcompat : fX ≫ F.hom = (SSet.boundary.{u} 2).ι ≫ g₀) :
    ∃ lX : (Δ[2] : SSet.{u}) ⟶ X.obj, (SSet.boundary.{u} 2).ι ≫ lX = fX := by
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  let e₀₁Raw : X.obj _⦋1⦌ := SSet.yonedaEquiv (SSet.boundary.ι (2 : Fin 3) ≫ fX)
  let e₁₂Raw : X.obj _⦋1⦌ := SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 3) ≫ fX)
  let e₀₂Raw : X.obj _⦋1⦌ := SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 3) ≫ fX)
  let x₀ : X.obj _⦋0⦌ := X.obj.δ 1 e₀₁Raw
  let x₁ : X.obj _⦋0⦌ := X.obj.δ 0 e₀₁Raw
  let x₂ : X.obj _⦋0⦌ := X.obj.δ 0 e₁₂Raw
  have he₁₂_src : X.obj.δ 1 e₁₂Raw = x₁ := by
    have hface : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.boundary.ι (0 : Fin 3) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.boundary.ι (2 : Fin 3) := by
      apply (cancel_mono (SSet.boundary.{u} 2).ι).1
      rw [Category.assoc, SSet.boundary.ι_ι, Category.assoc, SSet.boundary.ι_ι]
      change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    have hy := congrArg (fun φ ↦ SSet.yonedaEquiv (φ ≫ fX)) hface
    simpa only [e₁₂Raw, e₀₁Raw, x₁, Category.assoc, yonedaEquiv_delta_comp] using hy
  have he₀₂_src : X.obj.δ 1 e₀₂Raw = x₀ := by
    have hface : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.boundary.ι (1 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.boundary.ι (2 : Fin 3) := by
      apply (cancel_mono (SSet.boundary.{u} 2).ι).1
      rw [Category.assoc, SSet.boundary.ι_ι, Category.assoc, SSet.boundary.ι_ι]
      change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    have hy := congrArg (fun φ ↦ SSet.yonedaEquiv (φ ≫ fX)) hface
    simpa only [e₀₂Raw, e₀₁Raw, x₀, Category.assoc, yonedaEquiv_delta_comp] using hy
  have he₀₂_tgt : X.obj.δ 0 e₀₂Raw = x₂ := by
    have hface : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.boundary.ι (1 : Fin 3) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.boundary.ι (0 : Fin 3) := by
      apply (cancel_mono (SSet.boundary.{u} 2).ι).1
      rw [Category.assoc, SSet.boundary.ι_ι, Category.assoc, SSet.boundary.ι_ι]
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1
    have hy := congrArg (fun φ ↦ SSet.yonedaEquiv (φ ≫ fX)) hface
    simpa only [e₀₂Raw, e₁₂Raw, x₂, Category.assoc, yonedaEquiv_delta_comp] using hy
  let e₀₁ : SSet.Edge x₀ x₁ := SSet.Edge.mk e₀₁Raw rfl rfl
  let e₁₂ : SSet.Edge x₁ x₂ := SSet.Edge.mk e₁₂Raw he₁₂_src rfl
  let e₀₂ : SSet.Edge x₀ x₂ := SSet.Edge.mk e₀₂Raw he₀₂_src he₀₂_tgt
  obtain ⟨hTr, hhTr⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    (SSet.Truncated.HomotopyCategory₂.homMk e₀₁.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk e₁₂.toTruncated)
  let h : SSet.Edge x₀ x₂ := SSet.Edge.ofTruncated hTr
  have hh_fac : SSet.Truncated.HomotopyCategory₂.homMk e₀₁.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk e₁₂.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk h.toTruncated := hhTr.symm
  let csX : SSet.Truncated.Edge.CompStruct e₀₁.toTruncated e₁₂.toTruncated h.toTruncated :=
    SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hh_fac
  let sX : X.obj _⦋2⦌ := csX.simplex
  let csY1 : SSet.Edge.CompStruct (e₀₁.map F.hom) (e₁₂.map F.hom) (h.map F.hom) :=
    SSet.Edge.CompStruct.mk (F.hom.app (op ⦋2⦌) sX)
      (by
        change Y.obj.map (SimplexCategory.δ (2 : Fin 3)).op (F.hom.app (op ⦋2⦌) sX) = _
        rw [← NatTrans.naturality_apply]
        exact congrArg (F.hom.app (op ⦋1⦌)) csX.d₂)
      (by
        change Y.obj.map (SimplexCategory.δ (0 : Fin 3)).op (F.hom.app (op ⦋2⦌) sX) = _
        rw [← NatTrans.naturality_apply]
        exact congrArg (F.hom.app (op ⦋1⦌)) csX.d₀)
      (by
        change Y.obj.map (SimplexCategory.δ (1 : Fin 3)).op (F.hom.app (op ⦋2⦌) sX) = _
        rw [← NatTrans.naturality_apply]
        exact congrArg (F.hom.app (op ⦋1⦌)) csX.d₁)
  let sY : Y.obj _⦋2⦌ := SSet.yonedaEquiv g₀
  have hsY_d2 : Y.obj.δ 2 sY = (e₀₁.map F.hom).edge := by
    have hy := congrArg (fun φ ↦ SSet.yonedaEquiv (SSet.boundary.ι (2 : Fin 3) ≫ φ)) hcompat
    rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι] at hy
    rw [yonedaEquiv_delta_comp, SSet.yonedaEquiv_comp] at hy
    exact hy.symm
  have hsY_d0 : Y.obj.δ 0 sY = (e₁₂.map F.hom).edge := by
    have hy := congrArg (fun φ ↦ SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 3) ≫ φ)) hcompat
    rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι] at hy
    rw [yonedaEquiv_delta_comp, SSet.yonedaEquiv_comp] at hy
    exact hy.symm
  have hsY_d1 : Y.obj.δ 1 sY = (e₀₂.map F.hom).edge := by
    have hy := congrArg (fun φ ↦ SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 3) ≫ φ)) hcompat
    rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι] at hy
    rw [yonedaEquiv_delta_comp, SSet.yonedaEquiv_comp] at hy
    exact hy.symm
  let csY2 : SSet.Edge.CompStruct (e₀₁.map F.hom) (e₁₂.map F.hom) (e₀₂.map F.hom) :=
    SSet.Edge.CompStruct.mk sY hsY_d2 hsY_d0 hsY_d1
  have hY_eq : SSet.Truncated.HomotopyCategory₂.homMk (h.map F.hom).toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk (e₀₂.map F.hom).toTruncated :=
    csY1.toTruncated.homotopyCategory₂_fac.symm.trans csY2.toTruncated.homotopyCategory₂_fac
  have hY_α : SSet.Truncated.HomotopyCategory₂.homMk (h.map F.hom).toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id (F.hom.app (op ⦋0⦌) x₂)).toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk (e₀₂.map F.hom).toTruncated := by
    have hid : SSet.Truncated.HomotopyCategory₂.homMk
        (SSet.Edge.id (F.hom.app (op ⦋0⦌) x₂)).toTruncated = 𝟙 _ :=
      SSet.Truncated.HomotopyCategory₂.homMk_id (X := (SSet.truncation 2).obj Y.obj)
        ⟨F.hom.app (op ⦋0⦌) x₂⟩
    rw [hid, Category.comp_id]
    exact hY_eq
  let csα : SSet.Truncated.Edge.CompStruct (h.map F.hom).toTruncated
      (SSet.Edge.id (F.hom.app (op ⦋0⦌) x₂)).toTruncated (e₀₂.map F.hom).toTruncated :=
    SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hY_α
  let α : Y.obj _⦋2⦌ := csα.simplex
  have hα_d2 : Y.obj.δ 2 α = (h.map F.hom).edge := csα.d₂
  have hα_d0 : Y.obj.δ 0 α = (SSet.Edge.id (F.hom.app (op ⦋0⦌) x₂)).edge := csα.d₀
  have hα_d1 : Y.obj.δ 1 α = (e₀₂.map F.hom).edge := csα.d₁
  let y₀ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₀
  let y₂ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₂
  let αSq : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    MonoidalClosed.curry (squareToTriangle ≫ SSet.yonedaEquiv.symm α)
  have hαSq_end : αSq ≫ endpointEvaluation Y.obj =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ endpointPoint Y.obj y₀ y₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply MonoidalClosed.uncurry_injective
      simp only [endpointEvaluation, endpointPoint, Category.assoc,
        CartesianMonoidalCategory.lift_fst]
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
      dsimp only [αSq]
      rw [MonoidalClosed.uncurry_curry]
      unfold MonoidalClosed.curry'
      rw [MonoidalClosed.uncurry_curry]
      ext U z
      have hpt : (squareToTriangle.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1, z.2)) =
          (Δ[2] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
        apply SSet.stdSimplex.ext; intro i
        change (if ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) : Fin 2) = 0 then (0 : Fin 3)
            else _) = 0
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
      change (SSet.yonedaEquiv.symm α).app U
          (squareToTriangle.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1, z.2)) =
        (endpointVertex Y.obj y₀).app U z.1
      rw [hpt, NatTrans.naturality_apply (SSet.yonedaEquiv.symm α)]
      have hv0 : (SSet.yonedaEquiv.symm α).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3)) = y₀ := by
        have hδ : SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 3) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) := by
          apply SSet.stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
        rw [hδ, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_comp, Y.obj.map_comp]
        change Y.obj.δ 1 (Y.obj.δ 2 α) = y₀
        rw [hα_d2]
        exact (h.map F.hom).src_eq
      rw [hv0]
      rfl
    · apply MonoidalClosed.uncurry_injective
      simp only [endpointEvaluation, endpointPoint, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
      dsimp only [αSq]
      rw [MonoidalClosed.uncurry_curry]
      unfold MonoidalClosed.curry'
      rw [MonoidalClosed.uncurry_curry]
      ext U z
      have hpt : (squareToTriangle.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1, z.2)) =
          (SSet.stdSimplex.δ (0 : Fin 3)).app U z.2 := by
        apply SSet.stdSimplex.ext; intro i
        change (if ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) : Fin 2) = 0 then (0 : Fin 3)
            else if ((SSet.stdSimplex.objEquiv z.2).toOrderHom i : Fin 2) = 0 then (1 : Fin 3)
            else (2 : Fin 3)) =
          (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
        generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
        fin_cases j1; fin_cases j2 <;> rfl
      change (SSet.yonedaEquiv.symm α).app U
          (squareToTriangle.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1, z.2)) =
        (endpointVertex Y.obj y₂).app U z.1
      rw [hpt]
      have hd0 : (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm α) =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
            (SSet.unitHomEquiv Y.obj).symm y₂ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        change Y.obj.δ 0 α = Y.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y₂
        rw [hα_d0]
        have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
        change Y.obj.map (SimplexCategory.σ (0 : Fin 1)).op y₂ = _
        rw [hσ]
      exact congrFun (congrArg (fun φ ↦ φ.app U) hd0) z.2
  let αFiber : (Δ[1] : SSet.{u}) ⟶ endpointFiber Y.obj y₀ y₂ :=
    pullback.lift (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) αSq hαSq_end.symm
  let mkFiberPt : ∀ {Q : SSet.{u}} {a b : Q _⦋0⦌} (e : SSet.Edge a b),
      (Δ[0] : SSet.{u}) ⟶ endpointFiber Q a b :=
    fun {Q a b} e ↦
      pullback.lift (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}))
        (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
          MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge)) (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [endpointEvaluation, endpointPoint, Category.assoc,
            CartesianMonoidalCategory.lift_fst]
          rw [curry'_comp_pre]
          congr 2
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointVertex]
          exact e.src_eq.symm
        · simp only [endpointEvaluation, endpointPoint, Category.assoc,
            CartesianMonoidalCategory.lift_snd]
          rw [curry'_comp_pre]
          congr 2
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, yonedaEquiv_endpointVertex]
          exact e.tgt_eq.symm)
  have hconst : ∀ {U : SimplexCategoryᵒᵖ} (z : (SSet.boundary.{u} 1 : SSet.{u}).obj U)
      (i : Fin (U.unop.len + 1)),
      (SSet.stdSimplex.objEquiv z.1).toOrderHom i =
        (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 := by
    intro U z i
    have hns : ¬ Function.Surjective (SSet.stdSimplex.objEquiv z.1).toOrderHom := z.2
    by_contra hne
    apply hns
    intro y
    fin_cases y
    · by_cases h0 : (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = 0
      · exact ⟨0, h0⟩
      · refine ⟨i, ?_⟩
        have h0' : (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = 1 := by
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = a at h0 ⊢
          fin_cases a <;> simp_all
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = b at hne ⊢
        rw [h0'] at hne
        fin_cases b <;> simp_all
    · by_cases h0 : (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = 1
      · exact ⟨0, h0⟩
      · refine ⟨i, ?_⟩
        have h0' : (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = 0 := by
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = a at h0 ⊢
          fin_cases a <;> simp_all
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = b at hne ⊢
        rw [h0'] at hne
        fin_cases b <;> simp_all
  let pt0 (U : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj U :=
    (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have hpt0 : ∀ {U : SimplexCategoryᵒᵖ} (z : (Δ[0] : SSet.{u}).obj U), z = pt0 U := by
    intro U z
    apply SSet.stdSimplex.ext
    intro i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  let bdX : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂ :=
    { app := fun U ↦ TypeCat.ofHom fun z ↦
        if (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = 0 then
          (mkFiberPt h).app U (pt0 U)
        else
          (mkFiberPt e₀₂).app U (pt0 U)
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext
        intro z
        have h0eq : (SSet.stdSimplex.objEquiv (((SSet.boundary.{u} 1 : SSet.{u}).map f z).1)).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 :=
          hconst z (f.unop.toOrderHom 0)
        have hpt : (Δ[0] : SSet.{u}).map f (pt0 U) = pt0 V := hpt0 _
        change (if (SSet.stdSimplex.objEquiv (((SSet.boundary.{u} 1 : SSet.{u}).map f z).1)).toOrderHom 0 = 0
            then (mkFiberPt h).app V (pt0 V) else (mkFiberPt e₀₂).app V (pt0 V)) =
          (endpointFiber X.obj x₀ x₂).map f
            (if (SSet.stdSimplex.objEquiv z.1).toOrderHom 0 = 0
             then (mkFiberPt h).app U (pt0 U) else (mkFiberPt e₀₂).app U (pt0 U))
        rw [h0eq]
        split_ifs
        · rw [← hpt, ← NatTrans.naturality_apply (mkFiberPt h)]
        · rw [← hpt, ← NatTrans.naturality_apply (mkFiberPt e₀₂)] }
  have hbdX_1 : SSet.boundary.ι (1 : Fin 2) ≫ bdX = mkFiberPt h := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro z
    have hpt : z = pt0 U := hpt0 z
    change (if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U z)).toOrderHom 0 = 0
        then (mkFiberPt h).app U (pt0 U) else (mkFiberPt e₀₂).app U (pt0 U)) = (mkFiberPt h).app U z
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U z)).toOrderHom 0 = 0 := by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv z).toOrderHom 0) = 0
      generalize (SSet.stdSimplex.objEquiv z).toOrderHom 0 = j; fin_cases j; rfl
    simp only [h0, ↓reduceIte, ← hpt]
  have hbdX_0 : SSet.boundary.ι (0 : Fin 2) ≫ bdX = mkFiberPt e₀₂ := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro z
    have hpt : z = pt0 U := hpt0 z
    change (if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U z)).toOrderHom 0 = 0
        then (mkFiberPt h).app U (pt0 U) else (mkFiberPt e₀₂).app U (pt0 U)) = (mkFiberPt e₀₂).app U z
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U z)).toOrderHom 0 ≠ 0 := by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv z).toOrderHom 0) ≠ 0
      generalize (SSet.stdSimplex.objEquiv z).toOrderHom 0 = j; fin_cases j; decide
    simp only [h0, ↓reduceIte, ← hpt]
  have hbd_compat : bdX ≫ endpointFiberMap F.hom x₀ x₂ = (SSet.boundary.{u} 1).ι ≫ αFiber := by
    apply SSet.boundary.hom_ext
    intro i
    fin_cases i
    · change SSet.boundary.ι (0 : Fin 2) ≫ bdX ≫ endpointFiberMap F.hom x₀ x₂ =
        SSet.boundary.ι (0 : Fin 2) ≫ (SSet.boundary 1).ι ≫ αFiber
      rw [← Category.assoc (SSet.boundary.ι (0 : Fin 2)),
        ← Category.assoc (SSet.boundary.ι (0 : Fin 2)), SSet.boundary.ι_ι, hbdX_0]
      apply pullback.hom_ext
      · exact Subsingleton.elim _ _
      · dsimp only [mkFiberPt, αFiber, endpointFiberMap]
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})),
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (0 : Fin 2))]
        dsimp only [αSq]
        rw [MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        ext U z
        have hpt : (squareToTriangle.app U (z.1, (SSet.stdSimplex.δ (0 : Fin 2)).app U z.2)) =
            (SSet.stdSimplex.δ (1 : Fin 3)).app U z.1 := by
          apply SSet.stdSimplex.ext; intro j
          change (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom j : Fin 2) = 0 then (0 : Fin 3)
              else if ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
                ((SSet.stdSimplex.objEquiv z.2).toOrderHom j) : Fin 2) = 0 then (1 : Fin 3)
              else (2 : Fin 3)) =
            (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z.1).toOrderHom j)
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom j = j1
          generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom j = j2
          fin_cases j1 <;> fin_cases j2 <;> rfl
        change (SSet.yonedaEquiv.symm e₀₂.edge ≫ F.hom).app U z.1 =
          (SSet.yonedaEquiv.symm α).app U
            (squareToTriangle.app U (z.1, (SSet.stdSimplex.δ (0 : Fin 2)).app U z.2))
        rw [hpt]
        have hd1 : SSet.yonedaEquiv.symm e₀₂.edge ≫ F.hom =
            SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm α := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact hα_d1.symm
        exact congrFun (congrArg (fun φ ↦ φ.app U) hd1) z.1
    · change SSet.boundary.ι (1 : Fin 2) ≫ bdX ≫ endpointFiberMap F.hom x₀ x₂ =
        SSet.boundary.ι (1 : Fin 2) ≫ (SSet.boundary 1).ι ≫ αFiber
      rw [← Category.assoc (SSet.boundary.ι (1 : Fin 2)),
        ← Category.assoc (SSet.boundary.ι (1 : Fin 2)), SSet.boundary.ι_ι, hbdX_1]
      apply pullback.hom_ext
      · exact Subsingleton.elim _ _
      · dsimp only [mkFiberPt, αFiber, endpointFiberMap]
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})),
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (1 : Fin 2))]
        dsimp only [αSq]
        rw [MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        ext U z
        have hpt : (squareToTriangle.app U (z.1, (SSet.stdSimplex.δ (1 : Fin 2)).app U z.2)) =
            (SSet.stdSimplex.δ (2 : Fin 3)).app U z.1 := by
          apply SSet.stdSimplex.ext; intro j
          change (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom j : Fin 2) = 0 then (0 : Fin 3)
              else if ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
                ((SSet.stdSimplex.objEquiv z.2).toOrderHom j) : Fin 2) = 0 then (1 : Fin 3)
              else (2 : Fin 3)) =
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z.1).toOrderHom j)
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom j = j1
          generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom j = j2
          fin_cases j1 <;> fin_cases j2 <;> rfl
        change (SSet.yonedaEquiv.symm h.edge ≫ F.hom).app U z.1 =
          (SSet.yonedaEquiv.symm α).app U
            (squareToTriangle.app U (z.1, (SSet.stdSimplex.δ (1 : Fin 2)).app U z.2))
        rw [hpt]
        have hd2 : SSet.yonedaEquiv.symm h.edge ≫ F.hom =
            SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm α := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact hα_d2.symm
        exact congrFun (congrArg (fun φ ↦ φ.app U) hd2) z.1
  obtain ⟨β, _, hβ_bd, _, _, _⟩ :=
    endpointFiberQCatMap_relativeHomotopyLift F hX hY hlocal x₀ x₂ 1 bdX αFiber hbd_compat
  have hβ0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ β ≫
      pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj) =
      CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
        MonoidalClosed.curry' (SSet.yonedaEquiv.symm h.edge) := by
    rw [← SSet.boundary.ι_ι (1 : Fin 2), Category.assoc, ← Category.assoc (SSet.boundary 1).ι,
      hβ_bd]
    rw [← Category.assoc, hbdX_1]
    exact pullback.lift_snd _ _ _
  have hβ1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ β ≫
      pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj) =
      CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
        MonoidalClosed.curry' (SSet.yonedaEquiv.symm e₀₂.edge) := by
    rw [← SSet.boundary.ι_ι (0 : Fin 2), Category.assoc, ← Category.assoc (SSet.boundary 1).ι,
      hβ_bd]
    rw [← Category.assoc, hbdX_0]
    exact pullback.lift_snd _ _ _
  have hh_eq_e₀₂ : SSet.Truncated.HomotopyCategory₂.homMk h.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk e₀₂.toTruncated :=
    endpointFiber_edge_homotopy_eq h e₀₂ β hβ0 hβ1
  have hfac : SSet.Truncated.HomotopyCategory₂.homMk e₀₁.toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk e₁₂.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk e₀₂.toTruncated :=
    hh_fac.trans hh_eq_e₀₂
  let csLift : SSet.Truncated.Edge.CompStruct e₀₁.toTruncated e₁₂.toTruncated e₀₂.toTruncated :=
    SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hfac
  refine ⟨SSet.yonedaEquiv.symm csLift.simplex, ?_⟩
  apply SSet.boundary.hom_ext
  intro i
  fin_cases i
  · change SSet.boundary.ι (0 : Fin 3) ≫ (SSet.boundary 2).ι ≫ SSet.yonedaEquiv.symm csLift.simplex =
      SSet.boundary.ι (0 : Fin 3) ≫ fX
    rw [← Category.assoc, SSet.boundary.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact csLift.d₀
  · change SSet.boundary.ι (1 : Fin 3) ≫ (SSet.boundary 2).ι ≫ SSet.yonedaEquiv.symm csLift.simplex =
      SSet.boundary.ι (1 : Fin 3) ≫ fX
    rw [← Category.assoc, SSet.boundary.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact csLift.d₁
  · change SSet.boundary.ι (2 : Fin 3) ≫ (SSet.boundary 2).ι ≫ SSet.yonedaEquiv.symm csLift.simplex =
      SSet.boundary.ι (2 : Fin 3) ≫ fX
    rw [← Category.assoc, SSet.boundary.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact csLift.d₂

end LeanLCAExactChallenge.Infinity
