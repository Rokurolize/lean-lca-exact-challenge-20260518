/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointMappingSpaceCoherentInverse
import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceTwoOfThree
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-! # Counit mapping cylinder and section-extension reduction

This file constructs the equivalence-edge mapping cylinder
`counitMappingCylinder F := pullback F.hom (equivEdgeEval₀ Y.obj)` together with its
target projection `counitMappingCylinderProj F : E ⟶ Y.obj` (evaluation at `1`), and:

1. Shows that any section `s : Y.obj ⟶ E` extending the canonical `0`-skeleton section
   `s₀ : Y.obj.skeleton 1 ⟶ E` directly produces `EndpointFiberCounitSectionExtensionData F choices`
   (and hence `EndpointFiberCounitSectionData F choices`).
2. Reduces extending `s₀` to `s : Y.obj ⟶ E` to positive-dimensional boundary lifting
   `∂Δ[n + 1] ↪ Δ[n + 1]` against `p := counitMappingCylinderProj F`, and shows that
   together with `choices` this is equivalent to `(monomorphisms SSet).rlp p`.
3. Proves unconditionally for every quasicategory `Y` that the source evaluation
   `equivEdgeEval₀ Y : equivalenceEdgeInternalHom Y ⟶ Y` has the right lifting property
   against all monomorphisms, so `E` is a quasicategory and `q : E ⟶ X` is a
   bicategorical equivalence with `q ≫ F ≅ p`.
4. Deduces that `(monomorphisms SSet).rlp p` yields both
   `EndpointFiberCounitSectionExtensionData F choices` and full faithfulness of
   `endpointPostcompositionHomFunctor F` (in fact, `IsBicategoricalEquivalence F`).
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

/-! ## Section 1: Endpoint evaluations and the counit mapping cylinder -/

/-- The source vertex `0` of `Δ[1]`. -/
def stdSimplex1Vertex0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)

/-- The target vertex `1` of `Δ[1]`. -/
def stdSimplex1Vertex1 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)

/-- Evaluate an internal-Hom family of edges at the source vertex `0`. -/
def internalHomEdgeEval₀ (Y : SSet.{u}) :
    (ihom (Δ[1] : SSet.{u})).obj Y ⟶ Y :=
  internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Y stdSimplex1Vertex0

/-- Evaluate an internal-Hom family of edges at the target vertex `1`. -/
def internalHomEdgeEval₁ (Y : SSet.{u}) :
    (ihom (Δ[1] : SSet.{u})).obj Y ⟶ Y :=
  internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Y stdSimplex1Vertex1

/-- Evaluate an equivalence-edge family at its source vertex `0`. -/
def equivEdgeEval₀ (Y : SSet.{u}) :
    (equivalenceEdgeInternalHom Y : SSet.{u}) ⟶ Y :=
  (equivalenceEdgeInternalHom Y).ι ≫ internalHomEdgeEval₀ Y

/-- Evaluate an equivalence-edge family at its target vertex `1`. -/
def equivEdgeEval₁ (Y : SSet.{u}) :
    (equivalenceEdgeInternalHom Y : SSet.{u}) ⟶ Y :=
  (equivalenceEdgeInternalHom Y).ι ≫ internalHomEdgeEval₁ Y

lemma internalHomEvaluationAtVertex_app_vertex
    {A Y : SSet.{u}} (v : ((ihom A).obj Y) _⦋0⦌) (a : A _⦋0⦌) :
    (internalHomEvaluationAtVertex A Y a).app (op ⦋0⦌) v =
      (internalHomVertexMap A Y v).app (op ⦋0⦌) a := by
  apply (SSet.unitHomEquiv Y).symm.injective
  rw [unitHomEquiv_symm_natural, unitHomEquiv_symm_natural]
  dsimp only [internalHomVertexMap, internalHomEvaluationAtVertex]
  let f : A ⟶ Y := MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom A).obj Y)).symm v)
  have hv : (SSet.unitHomEquiv ((ihom A).obj Y)).symm v = MonoidalClosed.curry' f := by
    simp [f]
  rw [hv]
  let p := (SSet.unitHomEquiv A).symm a
  change MonoidalClosed.curry' f ≫ (MonoidalCategory.leftUnitor _).inv ≫
      (p ⊗ₘ 𝟙 _) ≫ (ihom.ev A).app Y = p ≫ f
  calc
    _ = p ≫ (MonoidalCategory.rightUnitor A).inv ≫
        (A ◁ MonoidalClosed.curry' f) ≫ (ihom.ev A).app Y := by
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
      simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
      rw [MonoidalCategory.whisker_exchange_assoc]
      monoidal
    _ = p ≫ (MonoidalCategory.rightUnitor A).inv ≫
        (MonoidalCategory.rightUnitor A).hom ≫ f := by
      rw [MonoidalClosed.whiskerLeft_curry'_ihom_ev_app]
    _ = p ≫ f := by simp

/-- Package an equivalence edge in `Y` as a `0`-simplex of `equivalenceEdgeInternalHom Y`. -/
def equivEdgeVertex {Y : SSet.{u}} {y₀ y₁ : Y _⦋0⦌}
    (e : SSet.Edge y₀ y₁) (he : EdgeIsEquivalence e) :
    (equivalenceEdgeInternalHom Y : SSet.{u}) _⦋0⦌ := by
  refine ⟨SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y)
      (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge)), ?_⟩
  intro i
  have hconst : (SimplexCategory.const ⦋0⦌ ⦋0⦌ i) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [hconst, op_id, CategoryTheory.Functor.map_id]
  dsimp only [types_id_apply]
  change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
    (internalHomVertexMap (Δ[1] : SSet.{u}) Y
      (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y)
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge))))))
  have hmap : internalHomVertexMap (Δ[1] : SSet.{u}) Y
      (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y)
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge))) =
      SSet.yonedaEquiv.symm e.edge := by
    unfold internalHomVertexMap
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  rw [hmap, Equiv.apply_symm_apply]
  exact edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' e.edge) e rfl he

lemma internalHomVertexMap_equivEdgeVertex {Y : SSet.{u}} {y₀ y₁ : Y _⦋0⦌}
    (e : SSet.Edge y₀ y₁) (he : EdgeIsEquivalence e) :
    internalHomVertexMap (Δ[1] : SSet.{u}) Y
        ((equivalenceEdgeInternalHom Y).ι.app (op ⦋0⦌) (equivEdgeVertex e he)) =
      SSet.yonedaEquiv.symm e.edge := by
  unfold internalHomVertexMap equivEdgeVertex
  change MonoidalClosed.uncurry'
      ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y)).symm
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Y)
          (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge)))) = _
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

lemma equivEdgeEval₀_equivEdgeVertex {Y : SSet.{u}} {y₀ y₁ : Y _⦋0⦌}
    (e : SSet.Edge y₀ y₁) (he : EdgeIsEquivalence e) :
    (equivEdgeEval₀ Y).app (op ⦋0⦌) (equivEdgeVertex e he) = y₀ := by
  change (internalHomEdgeEval₀ Y).app (op ⦋0⦌)
      ((equivalenceEdgeInternalHom Y).ι.app (op ⦋0⦌) (equivEdgeVertex e he)) = y₀
  rw [internalHomEdgeEval₀, internalHomEvaluationAtVertex_app_vertex,
    internalHomVertexMap_equivEdgeVertex]
  have h0 : stdSimplex1Vertex0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl
  rw [h0, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact e.src_eq

lemma equivEdgeEval₁_equivEdgeVertex {Y : SSet.{u}} {y₀ y₁ : Y _⦋0⦌}
    (e : SSet.Edge y₀ y₁) (he : EdgeIsEquivalence e) :
    (equivEdgeEval₁ Y).app (op ⦋0⦌) (equivEdgeVertex e he) = y₁ := by
  change (internalHomEdgeEval₁ Y).app (op ⦋0⦌)
      ((equivalenceEdgeInternalHom Y).ι.app (op ⦋0⦌) (equivEdgeVertex e he)) = y₁
  rw [internalHomEdgeEval₁, internalHomEvaluationAtVertex_app_vertex,
    internalHomVertexMap_equivEdgeVertex]
  have h1 : stdSimplex1Vertex1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl
  rw [h1, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact e.tgt_eq

/-- The equivalence-edge mapping cylinder `X ×_Y EqEdge(Y)` for `F : X ⟶ Y`. -/
abbrev counitMappingCylinder {X Y : SSet.QCat.{u}} (F : X ⟶ Y) : SSet.{u} :=
  pullback F.hom (equivEdgeEval₀ Y.obj)

/-- First projection `E ⟶ X` of the counit mapping cylinder. -/
def counitMappingCylinderFst {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinder F ⟶ X.obj :=
  pullback.fst F.hom (equivEdgeEval₀ Y.obj)

/-- Second projection `E ⟶ EqEdge(Y)` of the counit mapping cylinder. -/
def counitMappingCylinderEdge {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinder F ⟶ (equivalenceEdgeInternalHom Y.obj : SSet.{u}) :=
  pullback.snd F.hom (equivEdgeEval₀ Y.obj)

/-- Target projection `p : E ⟶ Y` (evaluation at `1`) of the counit mapping cylinder. -/
def counitMappingCylinderProj {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinder F ⟶ Y.obj :=
  counitMappingCylinderEdge F ≫ equivEdgeEval₁ Y.obj

@[reassoc]
lemma counitMappingCylinder_condition {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinderFst F ≫ F.hom =
      counitMappingCylinderEdge F ≫ equivEdgeEval₀ Y.obj :=
  pullback.condition

/-- Construct a `0`-simplex of `counitMappingCylinder F` from a vertex of `X` and an
equivalence edge in `Y` starting at its image. -/
def counitMappingCylinderVertex {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (x : X.obj _⦋0⦌) {y : Y.obj _⦋0⦌}
    (e : SSet.Edge (F.hom.app (op ⦋0⦌) x) y) (he : EdgeIsEquivalence e) :
    (counitMappingCylinder F) _⦋0⦌ :=
  SSet.unitHomEquiv (counitMappingCylinder F)
    (pullback.lift
      ((SSet.unitHomEquiv X.obj).symm x)
      ((SSet.unitHomEquiv (equivalenceEdgeInternalHom Y.obj : SSet.{u})).symm
        (equivEdgeVertex e he))
      (by
        rw [← unitHomEquiv_symm_natural, ← unitHomEquiv_symm_natural,
          equivEdgeEval₀_equivEdgeVertex]))

lemma counitMappingCylinderFst_vertex {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (x : X.obj _⦋0⦌) {y : Y.obj _⦋0⦌}
    (e : SSet.Edge (F.hom.app (op ⦋0⦌) x) y) (he : EdgeIsEquivalence e) :
    (counitMappingCylinderFst F).app (op ⦋0⦌) (counitMappingCylinderVertex F x e he) = x := by
  apply (SSet.unitHomEquiv X.obj).symm.injective
  rw [unitHomEquiv_symm_natural]
  dsimp only [counitMappingCylinderVertex, counitMappingCylinderFst]
  rw [Equiv.symm_apply_apply, pullback.lift_fst]

lemma counitMappingCylinderEdge_vertex {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (x : X.obj _⦋0⦌) {y : Y.obj _⦋0⦌}
    (e : SSet.Edge (F.hom.app (op ⦋0⦌) x) y) (he : EdgeIsEquivalence e) :
    (counitMappingCylinderEdge F).app (op ⦋0⦌) (counitMappingCylinderVertex F x e he) =
      equivEdgeVertex e he := by
  apply (SSet.unitHomEquiv (equivalenceEdgeInternalHom Y.obj : SSet.{u})).symm.injective
  rw [unitHomEquiv_symm_natural]
  dsimp only [counitMappingCylinderVertex, counitMappingCylinderEdge]
  rw [Equiv.symm_apply_apply, pullback.lift_snd]

lemma counitMappingCylinderProj_vertex {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (x : X.obj _⦋0⦌) {y : Y.obj _⦋0⦌}
    (e : SSet.Edge (F.hom.app (op ⦋0⦌) x) y) (he : EdgeIsEquivalence e) :
    (counitMappingCylinderProj F).app (op ⦋0⦌) (counitMappingCylinderVertex F x e he) = y := by
  change (equivEdgeEval₁ Y.obj).app (op ⦋0⦌)
      ((counitMappingCylinderEdge F).app (op ⦋0⦌) (counitMappingCylinderVertex F x e he)) = y
  rw [counitMappingCylinderEdge_vertex, equivEdgeEval₁_equivEdgeVertex]

/-! ## Section 2: Transposing an edge family and producing section-extension data -/

lemma transposeInternalHom_vertex_eval
    {A B Q : SSet.{u}} (f : A ⟶ (ihom B).obj Q) (b : B _⦋0⦌) :
    (transposeInternalHom f).app (op ⦋0⦌) b =
      SSet.unitHomEquiv ((ihom A).obj Q)
        (MonoidalClosed.curry' (f ≫ internalHomEvaluationAtVertex B Q b)) := by
  apply (SSet.unitHomEquiv ((ihom A).obj Q)).symm.injective
  rw [Equiv.symm_apply_apply, unitHomEquiv_symm_natural]
  apply MonoidalClosed.uncurry_injective
  unfold transposeInternalHom internalHomEvaluationAtVertex MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext U z
  rfl

/-- Transpose an internal-Hom family `f : A ⟶ ihom Δ[1] Y` into an edge of `ihom A Y`
between its source and target evaluations. -/
def internalHomEdgeOfFamily {A Y : SSet.{u}}
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) :
    SSet.Edge
      (SSet.unitHomEquiv ((ihom A).obj Y)
        (MonoidalClosed.curry' (f ≫ internalHomEdgeEval₀ Y)))
      (SSet.unitHomEquiv ((ihom A).obj Y)
        (MonoidalClosed.curry' (f ≫ internalHomEdgeEval₁ Y))) :=
  SSet.Edge.castEndpoints
    (by
      have h := transposeInternalHom_vertex_eval f stdSimplex1Vertex0
      have h0 : stdSimplex1Vertex0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        fin_cases i
        rfl
      have hsrc : ((ihom A).obj Y).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.yonedaEquiv (transposeInternalHom f)) =
          (transposeInternalHom f).app (op ⦋0⦌) stdSimplex1Vertex0 := by
        rw [h0, ← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
      exact h.symm.trans hsrc.symm)
    (by
      have h := transposeInternalHom_vertex_eval f stdSimplex1Vertex1
      have h1 : stdSimplex1Vertex1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        fin_cases i
        rfl
      have htgt : ((ihom A).obj Y).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.yonedaEquiv (transposeInternalHom f)) =
          (transposeInternalHom f).app (op ⦋0⦌) stdSimplex1Vertex1 := by
        rw [h1, ← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
      exact h.symm.trans htgt.symm)
    (SSet.Edge.mk' (SSet.yonedaEquiv (transposeInternalHom f)))

lemma internalHomEdgeOfFamily_edge {A Y : SSet.{u}}
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) :
    (internalHomEdgeOfFamily f).edge = SSet.yonedaEquiv (transposeInternalHom f) := by
  simp [internalHomEdgeOfFamily]

lemma internalHomEdgeApp_of_family_edge
    {K Q : SSet.QCat.{u}} {g₀ g₁ : K ⟶ Q}
    (f : K.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj)
    (h₀ : f ≫ internalHomEdgeEval₀ Q.obj = g₀.hom)
    (h₁ : f ≫ internalHomEdgeEval₁ Q.obj = g₁.hom)
    (x : K.obj _⦋0⦌) :
    (internalHomEdgeApp
      (SSet.Edge.castEndpoints
        (congrArg (fun z ↦ SSet.unitHomEquiv ((ihom K.obj).obj Q.obj)
          (MonoidalClosed.curry' z)) h₀.symm)
        (congrArg (fun z ↦ SSet.unitHomEquiv ((ihom K.obj).obj Q.obj)
          (MonoidalClosed.curry' z)) h₁.symm)
        (internalHomEdgeOfFamily f)) x).edge =
      SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj (f.app (op ⦋0⦌) x)) := by
  simp only [internalHomEdgeApp, SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge,
    internalHomEdgeOfFamily_edge]
  have hcomp : transposeInternalHom f ≫ internalHomEvaluationAtVertex K.obj Q.obj x =
      internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj (f.app (op ⦋0⦌) x) := by
    symm
    have hf : f = transposeInternalHom (transposeInternalHom f) :=
      (transposeInternalHom_transpose f).symm
    conv_lhs => rw [hf]
    generalize transposeInternalHom f = a
    apply MonoidalClosed.curry'_injective
    rw [internalHomVertexMap, MonoidalClosed.curry'_uncurry',
      parameterizedUnitHomEquiv_symm_natural]
    apply MonoidalClosed.uncurry_injective
    unfold transposeInternalHom internalHomEvaluationAtVertex MonoidalClosed.curry'
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    rw [BraidedCategory.braiding_naturality_right_assoc]
    ext U z
    rfl
  rw [← hcomp, SSet.yonedaEquiv_comp]

/-- Any section `s : Y ⟶ E` of `counitMappingCylinderProj F` matching `choices` on `0`-simplices
directly produces `EndpointFiberCounitSectionExtensionData F choices`. -/
def endpointFiberCounitSectionExtensionData_of_section
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F)
    (s : Y.obj ⟶ counitMappingCylinder F)
    (hs_sec : s ≫ counitMappingCylinderProj F = 𝟙 Y.obj)
    (hs_fst : ∀ y : Y.obj _⦋0⦌,
      (s ≫ counitMappingCylinderFst F).app (op ⦋0⦌) y = choices.preimage y)
    (hs_edge : ∀ y : Y.obj _⦋0⦌,
      (s ≫ counitMappingCylinderEdge F).app (op ⦋0⦌) y =
        equivEdgeVertex (choices.counitEdge y) (choices.counitEdge_isEquivalence y)) :
    EndpointFiberCounitSectionExtensionData F choices := by
  let inv : Y ⟶ X := ObjectProperty.homMk (s ≫ counitMappingCylinderFst F)
  let fam : Y.obj ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    s ≫ counitMappingCylinderEdge F ≫ (equivalenceEdgeInternalHom Y.obj).ι
  have h₀ : fam ≫ internalHomEdgeEval₀ Y.obj = (inv ≫ F).hom := by
    calc
      fam ≫ internalHomEdgeEval₀ Y.obj
          = s ≫ counitMappingCylinderEdge F ≫ equivEdgeEval₀ Y.obj := by
            simp [fam, equivEdgeEval₀, Category.assoc]
      _ = s ≫ counitMappingCylinderFst F ≫ F.hom := by
            rw [counitMappingCylinder_condition]
      _ = (inv ≫ F).hom := by
            simp [inv, Category.assoc]
  have h₁ : fam ≫ internalHomEdgeEval₁ Y.obj = (𝟙 Y : Y ⟶ Y).hom := by
    calc
      fam ≫ internalHomEdgeEval₁ Y.obj
          = s ≫ counitMappingCylinderProj F := by
            simp [fam, counitMappingCylinderProj, equivEdgeEval₁, Category.assoc]
      _ = (𝟙 Y : Y ⟶ Y).hom := hs_sec
  let counitEdge : SSet.Edge
      (SSet.unitHomEquiv ((ihom Y.obj).obj Y.obj)
        (MonoidalClosed.curry' (inv ≫ F).hom))
      (SSet.unitHomEquiv ((ihom Y.obj).obj Y.obj)
        (MonoidalClosed.curry' ((𝟙 Y : Y ⟶ Y).hom))) :=
    SSet.Edge.castEndpoints
      (congrArg (fun z ↦ SSet.unitHomEquiv ((ihom Y.obj).obj Y.obj)
        (MonoidalClosed.curry' z)) h₀.symm)
      (congrArg (fun z ↦ SSet.unitHomEquiv ((ihom Y.obj).obj Y.obj)
        (MonoidalClosed.curry' z)) h₁.symm)
      (internalHomEdgeOfFamily fam)
  refine
    { inverse := inv
      inverse_obj := hs_fst
      counitEdge := counitEdge
      counitEdge_app := fun y ↦ ?_ }
  rw [internalHomEdgeApp_of_family_edge fam h₀ h₁ y]
  have happ : fam.app (op ⦋0⦌) y =
      (equivalenceEdgeInternalHom Y.obj).ι.app (op ⦋0⦌)
        (equivEdgeVertex (choices.counitEdge y) (choices.counitEdge_isEquivalence y)) := by
    change (equivalenceEdgeInternalHom Y.obj).ι.app (op ⦋0⦌)
        ((s ≫ counitMappingCylinderEdge F).app (op ⦋0⦌) y) = _
    rw [hs_edge y]
  rw [happ, internalHomVertexMap_equivEdgeVertex, Equiv.apply_symm_apply]

/-- Any section `s : Y ⟶ E` matching `choices` on `0`-simplices also produces the full
`EndpointFiberCounitSectionData F choices`. -/
def endpointFiberCounitSectionData_of_section
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F)
    (s : Y.obj ⟶ counitMappingCylinder F)
    (hs_sec : s ≫ counitMappingCylinderProj F = 𝟙 Y.obj)
    (hs_fst : ∀ y : Y.obj _⦋0⦌,
      (s ≫ counitMappingCylinderFst F).app (op ⦋0⦌) y = choices.preimage y)
    (hs_edge : ∀ y : Y.obj _⦋0⦌,
      (s ≫ counitMappingCylinderEdge F).app (op ⦋0⦌) y =
        equivEdgeVertex (choices.counitEdge y) (choices.counitEdge_isEquivalence y)) :
    EndpointFiberCounitSectionData F choices :=
  (endpointFiberCounitSectionExtensionData_of_section F choices s hs_sec hs_fst hs_edge).toSectionData

/-! ## Section 3: The `0`-skeleton section and reduction to positive boundary lifting -/

private lemma mem_skeleton_one_eq_const {Y : SSet.{u}} {n : SimplexCategory}
    {σ : Y.obj (op n)} (hσ : σ ∈ (Y.skeleton 1).obj (op n)) :
    Y.map (SimplexCategory.const n ⦋0⦌ 0).op
      (Y.map (SimplexCategory.const ⦋0⦌ n 0).op σ) = σ := by
  simp only [SSet.skeleton, OrderHom.coe_mk, Subfunctor.iSup_obj,
    Set.iUnion_coe_set, Set.mem_iUnion, exists_prop] at hσ
  obtain ⟨⟨j, hjlt⟩, y, _, ⟨f⟩, rfl⟩ := hσ
  have hj : j = 0 := by omega
  subst hj
  have hf : f = SimplexCategory.const n ⦋0⦌ 0 := Subsingleton.elim _ _
  rw [hf]
  change Y.map (SimplexCategory.const n ⦋0⦌ 0).op
      ((Y.map (SimplexCategory.const n ⦋0⦌ 0).op ≫
        Y.map (SimplexCategory.const ⦋0⦌ n 0).op) y) = _
  rw [← Y.map_comp, ← op_comp]
  have hterm :
      SimplexCategory.const ⦋0⦌ n 0 ≫ SimplexCategory.const n ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    Subsingleton.elim _ _
  rw [hterm, op_id, Y.map_id]
  rfl

/-- The vertex of `counitMappingCylinder F` prescribed by `choices` at `y : Y _⦋0⦌`. -/
def counitMappingCylinderChoiceVertex {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (choices : EndpointFiberObjectChoice F) (y : Y.obj _⦋0⦌) :
    (counitMappingCylinder F) _⦋0⦌ :=
  counitMappingCylinderVertex F (choices.preimage y)
    (choices.counitEdge y) (choices.counitEdge_isEquivalence y)

/-- The canonical `0`-skeleton section `s₀ : Y.obj.skeleton 1 ⟶ counitMappingCylinder F`
realizing `y ↦ (choices.preimage y, choices.counitEdge y)`. -/
def counitMappingCylinderZeroSkeletonSection
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F) :
    (Y.obj.skeleton 1 : SSet.{u}) ⟶ counitMappingCylinder F where
  app U := TypeCat.ofHom fun z ↦
    (counitMappingCylinder F).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
      (counitMappingCylinderChoiceVertex F choices
        (Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop 0).op z.1))
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro z
    change (counitMappingCylinder F).map (SimplexCategory.const V.unop ⦋0⦌ 0).op
        (counitMappingCylinderChoiceVertex F choices
          (Y.obj.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (Y.obj.map f z.1))) =
      (counitMappingCylinder F).map f
        ((counitMappingCylinder F).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (counitMappingCylinderChoiceVertex F choices
            (Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop 0).op z.1)))
    have hy : Y.obj.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (Y.obj.map f z.1) =
        Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop 0).op z.1 := by
      have hz := mem_skeleton_one_eq_const z.2
      conv_lhs => rw [← hz]
      change ((Y.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op ≫ Y.obj.map f) ≫
        Y.obj.map (SimplexCategory.const ⦋0⦌ V.unop 0).op)
          (Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop 0).op z.1) = _
      rw [← Y.obj.map_comp, ← Y.obj.map_comp]
      have hterm :
          ((SimplexCategory.const U.unop ⦋0⦌ 0).op ≫ f) ≫
            (SimplexCategory.const ⦋0⦌ V.unop 0).op = 𝟙 (op ⦋0⦌) := by
        apply Quiver.Hom.unop_inj
        exact Subsingleton.elim _ _
      rw [hterm, Y.obj.map_id]
      rfl
    rw [hy]
    change _ = ((counitMappingCylinder F).map (SimplexCategory.const U.unop ⦋0⦌ 0).op ≫
      (counitMappingCylinder F).map f) _
    rw [← (counitMappingCylinder F).map_comp]
    have hterm : (SimplexCategory.const U.unop ⦋0⦌ 0).op ≫ f =
        (SimplexCategory.const V.unop ⦋0⦌ 0).op := by
      apply Quiver.Hom.unop_inj
      exact Subsingleton.elim _ _
    rw [hterm]

lemma counitMappingCylinderZeroSkeletonSection_comp_proj
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F) :
    counitMappingCylinderZeroSkeletonSection F choices ≫ counitMappingCylinderProj F =
      (Y.obj.skeleton 1).ι := by
  ext U z
  change (counitMappingCylinderProj F).app U
      ((counitMappingCylinder F).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (counitMappingCylinderChoiceVertex F choices
          (Y.obj.map (SimplexCategory.const ⦋0⦌ U.unop 0).op z.1))) = z.1
  rw [NatTrans.naturality_apply (counitMappingCylinderProj F)
    (SimplexCategory.const U.unop ⦋0⦌ 0).op]
  rw [counitMappingCylinderChoiceVertex, counitMappingCylinderProj_vertex]
  exact mem_skeleton_one_eq_const z.2

/-- The commuting square expressing extension of the `0`-skeleton section `s₀` to a full
section `s : Y ⟶ E` of `counitMappingCylinderProj F`. -/
lemma counitMappingCylinderZeroSkeletonSection_commSq
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F) :
    CommSq (counitMappingCylinderZeroSkeletonSection F choices)
      (Y.obj.skeleton 1).ι (counitMappingCylinderProj F) (𝟙 Y.obj) :=
  ⟨by simpa using counitMappingCylinderZeroSkeletonSection_comp_proj F choices⟩

/-- Any section `s : Y ⟶ E` extending `s₀` produces `EndpointFiberCounitSectionExtensionData`. -/
def endpointFiberCounitSectionExtensionData_of_zeroSkeletonLift
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F)
    (s : Y.obj ⟶ counitMappingCylinder F)
    (hs_left : (Y.obj.skeleton 1).ι ≫ s =
      counitMappingCylinderZeroSkeletonSection F choices)
    (hs_right : s ≫ counitMappingCylinderProj F = 𝟙 Y.obj) :
    EndpointFiberCounitSectionExtensionData F choices := by
  apply endpointFiberCounitSectionExtensionData_of_section F choices s hs_right
  · intro y
    have hy_mem : y ∈ (Y.obj.skeleton 1).obj (op ⦋0⦌) := Y.obj.mem_skeleton y (by omega)
    have hval := congrFun (congrArg (fun φ ↦ φ.app (op ⦋0⦌)) hs_left) ⟨y, hy_mem⟩
    change (counitMappingCylinderFst F).app (op ⦋0⦌) (s.app (op ⦋0⦌) y) = choices.preimage y
    change s.app (op ⦋0⦌) y =
      (counitMappingCylinderZeroSkeletonSection F choices).app (op ⦋0⦌) ⟨y, hy_mem⟩ at hval
    rw [hval]
    change (counitMappingCylinderFst F).app (op ⦋0⦌)
        ((counitMappingCylinder F).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
          (counitMappingCylinderChoiceVertex F choices
            (Y.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y))) = choices.preimage y
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    have hy0 : Y.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y := by
      rw [hconst, op_id, Y.obj.map_id]; rfl
    rw [hy0, hconst, op_id, (counitMappingCylinder F).map_id]
    change (counitMappingCylinderFst F).app (op ⦋0⦌)
      (counitMappingCylinderChoiceVertex F choices y) = choices.preimage y
    exact counitMappingCylinderFst_vertex F _ _ _
  · intro y
    have hy_mem : y ∈ (Y.obj.skeleton 1).obj (op ⦋0⦌) := Y.obj.mem_skeleton y (by omega)
    have hval := congrFun (congrArg (fun φ ↦ φ.app (op ⦋0⦌)) hs_left) ⟨y, hy_mem⟩
    change (counitMappingCylinderEdge F).app (op ⦋0⦌) (s.app (op ⦋0⦌) y) = _
    change s.app (op ⦋0⦌) y =
      (counitMappingCylinderZeroSkeletonSection F choices).app (op ⦋0⦌) ⟨y, hy_mem⟩ at hval
    rw [hval]
    change (counitMappingCylinderEdge F).app (op ⦋0⦌)
        ((counitMappingCylinder F).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
          (counitMappingCylinderChoiceVertex F choices
            (Y.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y))) = _
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    have hy0 : Y.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y := by
      rw [hconst, op_id, Y.obj.map_id]; rfl
    rw [hy0, hconst, op_id, (counitMappingCylinder F).map_id]
    change (counitMappingCylinderEdge F).app (op ⦋0⦌)
      (counitMappingCylinderChoiceVertex F choices y) = _
    exact counitMappingCylinderEdge_vertex F _ _ _

/-- `choices : EndpointFiberObjectChoice F` immediately gives the `n = 0` boundary lift
`∂Δ[0] ↪ Δ[0]` against `counitMappingCylinderProj F`. -/
theorem counitMappingCylinderProj_boundaryZero_hasLiftingProperty
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F) :
    HasLiftingProperty (SSet.boundary.{u} 0).ι (counitMappingCylinderProj F) := by
  constructor
  intro f g sq
  let y : Y.obj _⦋0⦌ := SSet.yonedaEquiv g
  let l : (Δ[0] : SSet.{u}) ⟶ counitMappingCylinder F :=
    SSet.yonedaEquiv.symm
      (counitMappingCylinderVertex F (choices.preimage y)
        (choices.counitEdge y) (choices.counitEdge_isEquivalence y))
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    dsimp only [l]
    rw [Equiv.apply_symm_apply, counitMappingCylinderProj_vertex]

/-- Positive-dimensional boundary lifting (`∂Δ[n + 1] ↪ Δ[n + 1]` for all `n`) is sufficient
for any simplicial map `p : E ⟶ Y` to have the right lifting property against the `0`-skeleton
inclusion `Y.skeleton 1 ↪ Y`. -/
theorem hasLiftingProperty_skeletonOne_of_posBoundaryLifts
    {E Y : SSet.{u}} (p : E ⟶ Y)
    (hpos : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι p) :
    HasLiftingProperty (Y.skeleton 1).ι p := by
  let i : (Y.skeleton 1 : SSet.{u}) ⟶ Y := (Y.skeleton 1).ι
  let rc := SSet.relativeCellComplexOfMono i
  let W : MorphismProperty SSet.{u} := (MorphismProperty.ofHoms (fun (_ : Unit) ↦ p)).llp
  rw [← MorphismProperty.llp_ofHoms_iff_hasLiftingProperty Unit]
  change W i
  have hstep : ∀ (d : ℕ), W (SSet.relativeCellComplexOfMono.r i d) := by
    intro d
    dsimp only [W]
    rw [MorphismProperty.llp_ofHoms_iff_hasLiftingProperty Unit]
    have hpo := SSet.relativeCellComplexOfMono.isPushout i d
    cases d with
    | zero =>
      have hempty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i 0) := by
        refine ⟨fun c ↦ c.notMem ?_⟩
        exact ⟨⟨c.simplex, Y.mem_skeleton c.simplex (by omega)⟩, rfl⟩
      have : IsIso (SSet.relativeCellComplexOfMono.l i 0) := by
        refine ⟨⟨Sigma.desc (fun c ↦ hempty.elim c), ?_, ?_⟩⟩
        · apply Sigma.hom_ext
          intro c
          exact hempty.elim c
        · apply Sigma.hom_ext
          intro c
          exact hempty.elim c
      exact hpo.hasLiftingProperty p
    | succ n =>
      have : HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι p := hpos n
      have : HasLiftingProperty (SSet.relativeCellComplexOfMono.l i (n + 1)) p := by
        constructor
        intro f g sq
        have hcell : ∀ c : SSet.relativeCellComplexOfMono.Cell i (n + 1),
            CommSq (c.ιSigmaBoundary ≫ f) (SSet.boundary.{u} (n + 1)).ι p
              (c.ιSigmaStdSimplex ≫ g) := fun c ↦
          ⟨by rw [Category.assoc, sq.w, ← Category.assoc, c.ι_l, Category.assoc]⟩
        refine ⟨⟨{
          l := Sigma.desc fun c ↦ (hcell c).lift
          fac_left := by
            apply Sigma.hom_ext
            intro c
            rw [← Category.assoc, c.ι_l, Category.assoc, Sigma.ι_comp_desc, (hcell c).fac_left]
          fac_right := by
            apply Sigma.hom_ext
            intro c
            rw [← Category.assoc, Sigma.ι_comp_desc, (hcell c).fac_right] }⟩⟩
      exact hpo.hasLiftingProperty p
  exact MorphismProperty.transfiniteCompositionsOfShape_le W ℕ i
    ⟨{ rc.toTransfiniteCompositionOfShape with
        map_mem := fun d _ ↦ hstep d }⟩

/-- Positive-dimensional boundary lifting for `counitMappingCylinderProj F` directly produces
`EndpointFiberCounitSectionExtensionData F choices` by extending `s₀`. -/
def endpointFiberCounitSectionExtensionData_of_posBoundaryLifts
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F)
    (hpos : ∀ n : ℕ,
      HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι (counitMappingCylinderProj F)) :
    EndpointFiberCounitSectionExtensionData F choices := by
  haveI : HasLiftingProperty (Y.obj.skeleton 1).ι (counitMappingCylinderProj F) :=
    hasLiftingProperty_skeletonOne_of_posBoundaryLifts (counitMappingCylinderProj F) hpos
  let sq := counitMappingCylinderZeroSkeletonSection_commSq F choices
  exact endpointFiberCounitSectionExtensionData_of_zeroSkeletonLift F choices
    sq.lift sq.fac_left sq.fac_right

/-- Together with `choices : EndpointFiberObjectChoice F`, positive-dimensional boundary
lifting against `counitMappingCylinderProj F` is equivalent to `(monomorphisms SSet).rlp`. -/
theorem counitMappingCylinderProj_monoRLP_of_posBoundaryLifts
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F)
    (hpos : ∀ n : ℕ,
      HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι (counitMappingCylinderProj F)) :
    (monomorphisms SSet.{u}).rlp (counitMappingCylinderProj F) := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro n
  cases n with
  | zero => exact counitMappingCylinderProj_boundaryZero_hasLiftingProperty F choices
  | succ k => exact hpos k

/-- RLP of `counitMappingCylinderProj F` against `(monomorphisms SSet)` immediately yields
`EndpointFiberCounitSectionExtensionData F choices`. -/
def endpointFiberCounitSectionExtensionData_of_monoRLP
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (choices : EndpointFiberObjectChoice F)
    (hp : (monomorphisms SSet.{u}).rlp (counitMappingCylinderProj F)) :
    EndpointFiberCounitSectionExtensionData F choices := by
  haveI : HasLiftingProperty (Y.obj.skeleton 1).ι (counitMappingCylinderProj F) :=
    hp _ (monomorphisms.infer_property _)
  let sq := counitMappingCylinderZeroSkeletonSection_commSq F choices
  exact endpointFiberCounitSectionExtensionData_of_zeroSkeletonLift F choices
    sq.lift sq.fac_left sq.fac_right

/-! ## Section 4: Source evaluation `equivEdgeEval₀ Y` is a trivial fibration -/

private noncomputable abbrev edgeEvalPairingCore (k : ℕ) :=
  SSet.prodStdSimplex.pairingCore.{u} (0 : Fin 1) (k + 1)

private noncomputable def edgeEvalRank (k : ℕ) :
    (edgeEvalPairingCore.{u} k).pairing.RankFunction ℕ :=
  (edgeEvalPairingCore.{u} k).pairing.rankFunction

private noncomputable def edgeEvalRankCellCore {k r : ℕ}
    (c : (edgeEvalRank.{u} k).Cell r) : (edgeEvalPairingCore.{u} k).ι :=
  (edgeEvalPairingCore.{u} k).equivII.symm c.s

private theorem edgeEvalRank_cell_index_val {k r : ℕ}
    (c : (edgeEvalRank.{u} k).Cell r) :
    c.index.val = ((edgeEvalPairingCore.{u} k).index (edgeEvalRankCellCore c)).val := by
  let core := edgeEvalPairingCore.{u} k
  rcases c with ⟨cs, hcs⟩
  obtain ⟨s, rfl⟩ := core.equivII.surjective cs
  let c' : (edgeEvalRank.{u} k).Cell r := ⟨core.equivII s, hcs⟩
  change c'.index.val = (core.index (core.equivII.symm (core.equivII s))).val
  rw [core.equivII.symm_apply_apply]
  dsimp only [c', SSet.Subcomplex.Pairing.RankFunction.Cell.index]
  convert core.isUniquelyCodimOneFace_index_coe s rfl using 1
  congr 2
  exact congrArg (fun x ↦ x.toS) (core.type₁_pairing s).symm

private theorem edgeEvalRank_cell_index_ne_last (k r : ℕ)
    (c : (edgeEvalRank.{u} k).Cell r) :
    c.index ≠ Fin.last (c.dim + 1) := by
  let core := edgeEvalPairingCore.{u} k
  let s := edgeEvalRankCellCore c
  intro h
  have hindex := edgeEvalRank_cell_index_val c
  have hlt : (core.index s).val < c.dim + 1 := by
    have hs : core.equivII s = c.s := core.equivII.apply_symm_apply c.s
    change s.index.castSucc.val < c.s.val.dim + 1
    rw [← hs]
    exact s.index.isLt
  have hlast := congrArg Fin.val h
  simp only [Fin.val_last] at hlast
  have hx : (core.index s).val = c.dim + 1 := hindex.symm.trans hlast
  omega

private theorem edgeEvalRank_cell_dim {k r : ℕ}
    (c : (edgeEvalRank.{u} k).Cell r) :
    c.dim = (edgeEvalRankCellCore c).d := by
  let core := edgeEvalPairingCore.{u} k
  let s := edgeEvalRankCellCore c
  have hs : core.equivII s = c.s := core.equivII.apply_symm_apply c.s
  calc
    c.dim = c.s.val.dim := rfl
    _ = (core.equivII s).val.dim := by rw [hs]
    _ = (core.type₂ s).dim := by rw [core.equivII_apply_coe]
    _ = s.d := rfl

private theorem edgeEvalCore_dim_pos {k : ℕ} (s : (edgeEvalPairingCore.{u} k).ι)
    (h : (edgeEvalPairingCore.{u} k).index s = 0) :
    0 < s.d := by
  have hsindex : s.index = 0 := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    change s.index.castSucc.val = 0 at hv
    simpa using hv
  by_contra hd
  have hdzero : s.d = 0 := Nat.eq_zero_of_not_pos hd
  have hnotmem : (s.x.cast s.hd).simplex ∉
      (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).obj (op ⦋s.d + 1⦌) := by
    have h1 := (s.x.cast s.hd).notMem
    simpa [SSet.Subcomplex.N.cast] using h1
  have hnotbd : (s.x.cast s.hd).simplex.2 ∉ (SSet.boundary (k + 1)).obj (op ⦋s.d + 1⦌) := by
    intro hmem
    apply hnotmem
    exact (SSet.Subcomplex.mem_unionProd_iff
      (S := SSet.horn 1 (0 : Fin 2)) (T := SSet.boundary (k + 1)) _).2 (Or.inl hmem)
  have hsurj : Function.Surjective (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom := by
    by_contra hns
    apply hnotbd
    change ¬ Function.Surjective (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom
    exact hns
  obtain ⟨i₀, hi₀⟩ := hsurj (0 : Fin (k + 2))
  obtain ⟨i₁, hi₁⟩ := hsurj (1 : Fin (k + 2))
  have hconst : ∀ i : Fin (s.d + 2),
      (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom i =
        (SSet.stdSimplex.objEquiv (s.x.cast s.hd).simplex.2).toOrderHom 0 := by
    intro i
    have hilt : i.val < 2 := by omega
    have hcases : i.val = 0 ∨ i.val = 1 := by omega
    rcases hcases with h0 | h1
    · have : i = 0 := Fin.ext h0
      rw [this]
    · have hi1 : i = s.index.succ := by
        apply Fin.ext
        rw [hsindex]
        exact h1
      have hsec := s.isIndex.simplex_snd_succ
      rw [hi1]
      simpa [hsindex] using hsec
  have h01 : (0 : Fin (k + 2)) = 1 := by
    rw [← hi₀, ← hi₁, hconst i₀, hconst i₁]
  have := congrArg Fin.val h01
  simp at this

private def edgeEvalProductLeadingEdge (k : ℕ) (t : Fin (k + 2)) :
    (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[k + 1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), stdSimplexConstantOneSimplex (k + 1) t)

private def edgeEvalBoundaryVertex (k : ℕ) (t : Fin (k + 2)) :
    (Δ[0] : SSet.{u}) ⟶ (SSet.boundary (k + 1) : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm t)) (by
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
    change ¬ Function.Surjective
      (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.obj₀Equiv.{u}.symm t)).toOrderHom
    intro hsurj
    by_cases ht : t = 0
    · obtain ⟨i, hi⟩ := hsurj (1 : Fin (k + 2))
      fin_cases i
      change t = 1 at hi
      rw [ht] at hi
      have := congrArg Fin.val hi
      simp at this
    · obtain ⟨i, hi⟩ := hsurj (0 : Fin (k + 2))
      fin_cases i
      change t = 0 at hi
      exact ht hi)

private def edgeEvalUnionProdLeadingEdge (k : ℕ) (t : Fin (k + 2)) :
    (Δ[1] : SSet.{u}) ⟶
      (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1] : SSet.{u}) :=
  (ρ_ (Δ[1] : SSet.{u})).inv ≫
    ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
      edgeEvalBoundaryVertex k t)) ≫
    SSet.Subcomplex.unionProd.ι₁ (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1))

private theorem edgeEvalUnionProdLeadingEdge_ι (k : ℕ) (t : Fin (k + 2)) :
    edgeEvalUnionProdLeadingEdge k t ≫
        (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι =
      edgeEvalProductLeadingEdge k t := by
  apply SSet.yonedaEquiv.injective
  apply SSet.prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

private theorem edgeEvalCore_leadingEdge {k : ℕ} (s : (edgeEvalPairingCore.{u} k).ι)
    (h : (edgeEvalPairingCore.{u} k).index s = 0) :
    stdSimplexLeadingEdge s.d ≫ SSet.yonedaEquiv.symm (s.x.cast s.hd).simplex =
      edgeEvalProductLeadingEdge k ((s.x.cast s.hd).simplex.2 0) := by
  have hsindex : s.index = 0 := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    change s.index.castSucc.val = 0 at hv
    simpa using hv
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, edgeEvalProductLeadingEdge, Equiv.apply_symm_apply]
  rw [stdSimplexLeadingEdge, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  apply SSet.prodStdSimplex.objEquiv.injective
  rw [← SSet.prodStdSimplex.objEquiv_naturality]
  apply OrderHom.ext
  funext i
  fin_cases i
  · apply Prod.ext
    · change (s.x.cast s.hd).simplex.1 0 = 0
      have hfirst := s.isIndex.simplex_fst_castSucc
      rw [hsindex] at hfirst
      exact hfirst
    · rfl
  · apply Prod.ext
    · change (s.x.cast s.hd).simplex.1 1 = 1
      have hsecond := s.isIndex.simplex_fst_succ
      rw [hsindex] at hsecond
      exact hsecond
    · change (s.x.cast s.hd).simplex.2 1 = (s.x.cast s.hd).simplex.2 0
      have hsecond := s.isIndex.simplex_snd_succ
      rw [hsindex] at hsecond
      exact hsecond

private def edgeEvalCoreParameterVertex {k : ℕ} (s : (edgeEvalPairingCore.{u} k).ι) :
    Fin (k + 2) :=
  (s.x.cast s.hd).simplex.2 0

private theorem edgeEvalRank_cell_leadingEdge {k r : ℕ}
    (c : (edgeEvalRank.{u} k).Cell r) (h : c.index = 0) :
    stdSimplexLeadingEdge c.dim ≫ c.map =
      edgeEvalProductLeadingEdge k
        (edgeEvalCoreParameterVertex (edgeEvalRankCellCore c)) := by
  let core := edgeEvalPairingCore.{u} k
  rcases c with ⟨cs, hcs⟩
  obtain ⟨s, rfl⟩ := core.equivII.surjective cs
  dsimp only [core] at *
  have hsymm : edgeEvalRankCellCore
      ({ s := (edgeEvalPairingCore.{u} k).equivII s, rank_s := hcs } :
        (edgeEvalRank.{u} k).Cell r) = s :=
    (edgeEvalPairingCore.{u} k).equivII.symm_apply_apply s
  have hindex : (edgeEvalPairingCore.{u} k).index s = 0 := by
    apply Fin.ext
    have hv := edgeEvalRank_cell_index_val
      ({ s := (edgeEvalPairingCore.{u} k).equivII s, rank_s := hcs } :
        (edgeEvalRank.{u} k).Cell r)
    rw [hsymm] at hv
    have hz := congrArg Fin.val h
    simp only [Fin.val_zero] at hz ⊢
    omega
  rw [hsymm]
  dsimp only [edgeEvalCoreParameterVertex]
  rw [← edgeEvalCore_leadingEdge s hindex]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, stdSimplexLeadingEdge, Equiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  congr 1
  have hp :
      ((edgeEvalPairingCore.{u} k).pairing.p
        ((edgeEvalPairingCore.{u} k).equivII s)).val = s.x := by
    rw [← (edgeEvalPairingCore.{u} k).type₁_pairing s]
    exact SSet.prodStdSimplex.type₁_pairingCore (0 : Fin 1) s
  have hcast :
      ((edgeEvalPairingCore.{u} k).pairing.p
          ((edgeEvalPairingCore.{u} k).equivII s)).val.cast
            ((edgeEvalPairingCore.{u} k).pairing.dim_p
              ((edgeEvalPairingCore.{u} k).equivII s)) =
        s.x.cast s.hd := by
    rw [SSet.Subcomplex.N.cast_eq_self, SSet.Subcomplex.N.cast_eq_self, hp]
  rw [← SSet.S.ext_iff]
  exact congrArg (fun z ↦ z.toS) hcast

private lemma horn10_ι_eq_const :
    (SSet.horn.{u} 1 (0 : Fin 2)).ι =
      CartesianMonoidalCategory.toUnit (Λ[1, (0 : Fin 2)] : SSet.{u}) ≫
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 := by
  ext U x
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  have hx := (SSet.mem_horn_iff_notMem_range x.1 0).1 x.2
  obtain ⟨j, hjne, hjnot⟩ := hx
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  have hne : (SSet.stdSimplex.objEquiv x.1).toOrderHom i ≠ 1 := fun heq ↦ hjnot ⟨i, heq⟩
  have hval : (SSet.stdSimplex.objEquiv x.1).toOrderHom i = 0 := by
    have hlt : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val < 2 :=
      ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).isLt
    have hne' : ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val ≠ 1 := fun hv ↦
      hne (Fin.ext hv)
    apply Fin.ext
    change ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).val = 0
    omega
  exact congrArg Fin.val hval

private lemma whiskerLeft_eval0_uncurry {B Q : SSet.{u}}
    (h : B ⟶ (ihom (Δ[1] : SSet.{u})).obj Q) :
    ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ B) ≫ MonoidalClosed.uncurry h =
      CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) B ≫
        h ≫ internalHomEdgeEval₀ Q := by
  rw [horn10_ι_eq_const]
  unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex
  ext U z
  rfl

/-- For any quasicategory `Q`, the source evaluation
`equivEdgeEval₀ Q : equivalenceEdgeInternalHom Q ⟶ Q` has the right lifting property
against every monomorphism. -/
theorem equivEdgeEval₀_mem_monomorphisms_rlp
    (Q : SSet.{u}) [SSet.Quasicategory Q] :
    (monomorphisms SSet.{u}).rlp (equivEdgeEval₀ Q) := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro n
  cases n with
  | zero =>
    constructor
    intro f g sq
    let y : Q _⦋0⦌ := SSet.yonedaEquiv g
    let l : (Δ[0] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Q : SSet.{u}) :=
      SSet.yonedaEquiv.symm (equivEdgeVertex (SSet.Edge.id y) (edgeIsEquivalence_id y))
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      dsimp only [l]
      rw [Equiv.apply_symm_apply, equivEdgeEval₀_equivEdgeVertex]
  | succ k =>
    constructor
    intro f g sq
    let hpo := SSet.Subcomplex.unionProd.isPushout
      (SSet.horn.{u} 1 (0 : Fin 2)) (SSet.boundary.{u} (k + 1))
    let fUncurry : (Δ[1] : SSet.{u}) ⊗ (SSet.boundary (k + 1) : SSet.{u}) ⟶ Q :=
      MonoidalClosed.uncurry (f ≫ (equivalenceEdgeInternalHom Q).ι)
    let gProj : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ (Δ[k + 1] : SSet.{u}) ⟶ Q :=
      CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫ g
    have hcompat :
        ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ (SSet.boundary (k + 1) : SSet.{u})) ≫ fUncurry =
          ((Λ[1, (0 : Fin 2)] : SSet.{u}) ◁ (SSet.boundary (k + 1)).ι) ≫ gProj := by
      dsimp only [fUncurry, gProj]
      rw [whiskerLeft_eval0_uncurry]
      have hw : f ≫ (equivalenceEdgeInternalHom Q).ι ≫ internalHomEdgeEval₀ Q =
          (SSet.boundary (k + 1)).ι ≫ g := by
        simpa only [equivEdgeEval₀, Category.assoc] using sq.w
      rw [Category.assoc, hw]
      ext U z
      rfl
    let a : (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1] : SSet.{u}) ⟶ Q :=
      hpo.desc fUncurry gProj hcompat
    have ha_lead : ∀ t : Fin (k + 2),
        EdgeIsEquivalence (SSet.Edge.mk'
          (SSet.yonedaEquiv (edgeEvalUnionProdLeadingEdge k t ≫ a))) := by
      intro t
      have hcomp : edgeEvalUnionProdLeadingEdge k t ≫ a =
          (ρ_ (Δ[1] : SSet.{u})).inv ≫
            ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
              edgeEvalBoundaryVertex k t)) ≫ fUncurry := by
        dsimp only [edgeEvalUnionProdLeadingEdge, a]
        rw [Category.assoc, Category.assoc, hpo.inl_desc]
      rw [hcomp]
      let v : (SSet.boundary (k + 1) : SSet.{u}) _⦋0⦌ :=
        SSet.yonedaEquiv (edgeEvalBoundaryVertex k t)
      have hv : SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
          edgeEvalBoundaryVertex k t =
          (SSet.unitHomEquiv (SSet.boundary (k + 1) : SSet.{u})).symm v := by
        ext U z
        obtain ⟨⟩ := z
        dsimp only [v]
        apply Subtype.ext
        rfl
      rw [hv]
      have hfmap : (ρ_ (Δ[1] : SSet.{u})).inv ≫
          ((Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv (SSet.boundary (k + 1) : SSet.{u})).symm v) ≫
            fUncurry =
          internalHomVertexMap (Δ[1] : SSet.{u}) Q
            ((f ≫ (equivalenceEdgeInternalHom Q).ι).app (op ⦋0⦌) v) := by
        dsimp only [fUncurry, internalHomVertexMap]
        rw [unitHomEquiv_symm_natural]
        unfold MonoidalClosed.uncurry'
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc]
      rw [hfmap]
      have hmem := (f.app (op ⦋0⦌) v).2 (0 : Fin 1)
      have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [hconst, op_id, CategoryTheory.Functor.map_id] at hmem
      exact hmem
    have hfill : (edgeEvalRank.{u} k).HasFixedCellFillers ((edgeEvalRank.{u} k).initialMap a) := by
      apply (edgeEvalRank.{u} k).hasFixedCellFillers_of_zero_and_inner
        ((edgeEvalRank.{u} k).initialMap a)
        (edgeEvalRank_cell_index_ne_last k)
      intro r φ hφ c hindex
      have hdim : 0 < c.dim := by
        rw [edgeEvalRank_cell_dim]
        apply edgeEvalCore_dim_pos (edgeEvalRankCellCore c)
        apply Fin.ext
        have hv := edgeEvalRank_cell_index_val c
        have hz := congrArg Fin.val hindex
        simp only [Fin.val_zero] at hz ⊢
        omega
      let eHorn : (c.horn : SSet.{u}) ≅ Λ[c.dim + 1, (0 : Fin (c.dim + 2))] :=
        SSet.Subcomplex.eqToIso (by
          dsimp only [SSet.Subcomplex.Pairing.RankFunction.Cell.horn]
          rw [hindex])
      let a₀ : (Λ[c.dim + 1, (0 : Fin (c.dim + 2))] : SSet.{u}) ⟶ Q :=
        eHorn.inv ≫ c.mapHorn ≫ φ
      let t : Fin (k + 2) :=
        edgeEvalCoreParameterVertex (edgeEvalRankCellCore c)
      have hlead : zeroIndexHornLeadingEdge c.dim hdim ≫ eHorn.inv ≫ c.mapHorn =
          edgeEvalUnionProdLeadingEdge k t ≫
            (edgeEvalRank.{u} k).filtrationZeroIso.inv ≫
            (edgeEvalRank.{u} k).filtrationMap (Nat.zero_le r) := by
        apply (cancel_mono ((edgeEvalRank.{u} k).filtration r).ι).1
        simp only [Category.assoc, (edgeEvalRank.{u} k).filtrationMap_ι,
          (edgeEvalRank.{u} k).filtrationZeroIso_inv_ι]
        change zeroIndexHornLeadingEdge c.dim hdim ≫
            eHorn.inv ≫ c.mapHorn ≫ ((edgeEvalRank.{u} k).filtration r).ι =
          edgeEvalUnionProdLeadingEdge k t ≫
            (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι
        rw [edgeEvalUnionProdLeadingEdge_ι]
        rw [c.mapHorn_ι]
        have heι : eHorn.inv ≫ c.horn.ι = (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι := rfl
        rw [← Category.assoc, ← Category.assoc, Category.assoc (zeroIndexHornLeadingEdge c.dim hdim),
          heι, zeroIndexHornLeadingEdge_ι]
        exact edgeEvalRank_cell_leadingEdge c hindex
      have he₀ : EdgeIsEquivalence (SSet.Edge.mk'
          (SSet.yonedaEquiv (zeroIndexHornLeadingEdge c.dim hdim ≫ a₀))) := by
        have hrew : zeroIndexHornLeadingEdge c.dim hdim ≫ a₀ =
            edgeEvalUnionProdLeadingEdge k t ≫ a := by
          dsimp only [a₀]
          rw [← Category.assoc eHorn.inv c.mapHorn φ,
            ← Category.assoc (zeroIndexHornLeadingEdge c.dim hdim) (eHorn.inv ≫ c.mapHorn) φ,
            hlead]
          simp only [Category.assoc, hφ]
          exact congrArg (fun z ↦ edgeEvalUnionProdLeadingEdge k t ≫ z)
            ((edgeEvalRank.{u} k).filtrationZeroIso_inv_initialMap a)
        rw [hrew]
        exact ha_lead t
      obtain ⟨b, hb⟩ := fillPositiveZeroIndexHorn
        (hasAllSpecialLeftHornFillers_direct Q) c.dim hdim a₀ he₀
      refine ⟨b, ?_⟩
      have hhom : eHorn.hom ≫ (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι = c.horn.ι := rfl
      calc
        c.horn.ι ≫ b = eHorn.hom ≫ (SSet.horn (c.dim + 1) (0 : Fin (c.dim + 2))).ι ≫ b := by
          rw [← Category.assoc, hhom]
        _ = eHorn.hom ≫ a₀ := by rw [hb]
        _ = c.mapHorn ≫ φ := by simp [a₀]
    let extMap : (Δ[1] : SSet.{u}) ⊗ (Δ[k + 1] : SSet.{u}) ⟶ Q :=
      (edgeEvalRank.{u} k).extensionFromInitial a hfill
    have hext_restrict :
        (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι ≫ extMap = a :=
      (edgeEvalRank.{u} k).extensionFromInitial_restrict a hfill
    let lRaw : (Δ[k + 1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
      MonoidalClosed.curry extMap
    have hlRaw_bd : (SSet.boundary (k + 1)).ι ≫ lRaw =
        f ≫ (equivalenceEdgeInternalHom Q).ι := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left]
      dsimp only [lRaw]
      rw [MonoidalClosed.uncurry_curry]
      calc
        ((Δ[1] : SSet.{u}) ◁ (SSet.boundary (k + 1)).ι) ≫ extMap
            = SSet.Subcomplex.unionProd.ι₁
                (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫
              (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι ≫ extMap := by
              rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι]
        _ = SSet.Subcomplex.unionProd.ι₁
              (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫ a := by
              rw [hext_restrict]
        _ = fUncurry := hpo.inl_desc _ _ _
    let l : (Δ[k + 1] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Q : SSet.{u}) :=
      SSet.Subcomplex.lift lRaw (by
        rintro U _ ⟨x, rfl⟩ i
        rw [← NatTrans.naturality_apply lRaw
          (SimplexCategory.const ⦋0⦌ U.unop i).op x]
        let v0 : (Δ[k + 1] : SSet.{u}) _⦋0⦌ :=
          (Δ[k + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op x
        let t : Fin (k + 2) := SSet.stdSimplex.obj₀Equiv v0
        let vbd : (SSet.boundary (k + 1) : SSet.{u}) _⦋0⦌ :=
          SSet.yonedaEquiv (edgeEvalBoundaryVertex k t)
        have hvbd : (SSet.boundary (k + 1)).ι.app (op ⦋0⦌) vbd = v0 := by
          have h1 : edgeEvalBoundaryVertex k t ≫ (SSet.boundary (k + 1)).ι =
              SSet.yonedaEquiv.symm v0 := by
            dsimp only [edgeEvalBoundaryVertex, t]
            rw [SSet.Subcomplex.lift_ι, Equiv.symm_apply_apply]
          have h2 := congrArg SSet.yonedaEquiv h1
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
          exact h2
        change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
          (internalHomVertexMap (Δ[1] : SSet.{u}) Q (lRaw.app (op ⦋0⦌) v0))))
        rw [← hvbd]
        have hval := congrFun (congrArg (fun φ ↦ φ.app (op ⦋0⦌)) hlRaw_bd) vbd
        change lRaw.app (op ⦋0⦌) ((SSet.boundary (k + 1)).ι.app (op ⦋0⦌) vbd) =
          (equivalenceEdgeInternalHom Q).ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) vbd) at hval
        rw [hval]
        have hmem := (f.app (op ⦋0⦌) vbd).2 (0 : Fin 1)
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [hconst, op_id, CategoryTheory.Functor.map_id] at hmem
        exact hmem)
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (cancel_mono (equivalenceEdgeInternalHom Q).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      exact hlRaw_bd
    · have hlRaw_ev :
          ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ (Δ[k + 1] : SSet.{u})) ≫ extMap = gProj := by
        calc
          ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ (Δ[k + 1] : SSet.{u})) ≫ extMap
              = SSet.Subcomplex.unionProd.ι₂
                  (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫
                (SSet.Subcomplex.unionProd.{u} Λ[1, (0 : Fin 2)] ∂Δ[k + 1]).ι ≫ extMap := by
                rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι]
          _ = SSet.Subcomplex.unionProd.ι₂
                (SSet.horn 1 (0 : Fin 2)) (SSet.boundary (k + 1)) ≫ a := by
                rw [hext_restrict]
          _ = gProj := hpo.inr_desc _ _ _
      have hlRaw_ev0 : lRaw ≫ internalHomEdgeEval₀ Q = g := by
        have h1 : CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫
            (lRaw ≫ internalHomEdgeEval₀ Q) =
            CartesianMonoidalCategory.snd (Λ[1, (0 : Fin 2)] : SSet.{u}) (Δ[k + 1] : SSet.{u}) ≫ g := by
          rw [← whiskerLeft_eval0_uncurry lRaw]
          dsimp only [lRaw]
          rw [MonoidalClosed.uncurry_curry]
          exact hlRaw_ev
        let v0 : (Λ[1, (0 : Fin 2)] : SSet.{u}) _⦋0⦌ :=
          ⟨stdSimplex1Vertex0, by
            apply (SSet.mem_horn_iff_notMem_range _ 0).2
            refine ⟨1, by simp, ?_⟩
            rintro ⟨i, hi⟩
            fin_cases i
            have h0 : (stdSimplex1Vertex0.{u} : Fin 1 → Fin 2) 0 = 0 := rfl
            have := congrArg Fin.val (h0.symm.trans hi)
            simp at this⟩
        ext U x
        have h2 := congrFun (congrArg (fun φ ↦ φ.app U) h1)
          ((Λ[1, (0 : Fin 2)] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v0, x)
        exact h2
      change l ≫ (equivalenceEdgeInternalHom Q).ι ≫ internalHomEdgeEval₀ Q = g
      rw [← Category.assoc, SSet.Subcomplex.lift_ι]
      exact hlRaw_ev0

/-- The first projection `counitMappingCylinderFst F : E ⟶ X` unconditionally has the right
lifting property against every monomorphism. -/
theorem counitMappingCylinderFst_mem_monomorphisms_rlp
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (counitMappingCylinderFst F) := by
  let _ : SSet.Quasicategory Y.obj := Y.property
  have hev : (monomorphisms SSet.{u}).rlp (equivEdgeEval₀ Y.obj) :=
    equivEdgeEval₀_mem_monomorphisms_rlp Y.obj
  intro A B i hi
  have : HasLiftingProperty i (equivEdgeEval₀ Y.obj) := hev i hi
  exact (IsPullback.of_hasPullback F.hom (equivEdgeEval₀ Y.obj)).flip.hasLiftingProperty i

/-- The counit mapping cylinder `E := counitMappingCylinder F` is always a quasicategory. -/
theorem counitMappingCylinder_quasicategory
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    SSet.Quasicategory (counitMappingCylinder F) := by
  let _ : SSet.Quasicategory X.obj := X.property
  have : SSet.InnerFibration (counitMappingCylinderFst F) :=
    ⟨fun A B i hi ↦ counitMappingCylinderFst_mem_monomorphisms_rlp F i
      (by
        cases hi with
        | intro j _ _ => exact monomorphisms.infer_property _)⟩
  exact SSet.quasicategory_of_innerFibration (counitMappingCylinderFst F)

/-- The counit mapping cylinder packaged as an object of `SSet.QCat`. -/
def counitMappingCylinderQCat {X Y : SSet.QCat.{u}} (F : X ⟶ Y) : SSet.QCat.{u} :=
  ⟨counitMappingCylinder F, counitMappingCylinder_quasicategory F⟩

/-- The first projection `q : E ⟶ X` in `SSet.QCat`. -/
def counitMappingCylinderFstQCat {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinderQCat F ⟶ X :=
  ObjectProperty.homMk (counitMappingCylinderFst F)

/-- The target projection `p : E ⟶ Y` in `SSet.QCat`. -/
def counitMappingCylinderProjQCat {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    counitMappingCylinderQCat F ⟶ Y :=
  ObjectProperty.homMk (counitMappingCylinderProj F)

/-- The first projection `q : E ⟶ X` is unconditionally a bicategorical equivalence. -/
theorem counitMappingCylinderFst_isBicategoricalEquivalence
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    IsBicategoricalEquivalence (counitMappingCylinderFstQCat F) :=
  monoRLP_isBicategoricalEquivalence (counitMappingCylinderFstQCat F)
    (counitMappingCylinderFst_mem_monomorphisms_rlp F)

/-- There is a canonical invertible `2`-cell `q ≫ F ≅ p` in the quasicategory bicategory,
witnessed pointwise by the equivalence-edge component of `E`. -/
def counitMappingCylinder_fst_comp_iso_proj
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) :
    letI : Category (counitMappingCylinderQCat F ⟶ Y) :=
      SSet.QCat.bicategory.homCategory (counitMappingCylinderQCat F) Y
    counitMappingCylinderFstQCat F ≫ F ≅ counitMappingCylinderProjQCat F := by
  let fam : (counitMappingCylinderQCat F).obj ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    counitMappingCylinderEdge F ≫ (equivalenceEdgeInternalHom Y.obj).ι
  have h₀ : fam ≫ internalHomEdgeEval₀ Y.obj = (counitMappingCylinderFstQCat F ≫ F).hom := by
    calc
      fam ≫ internalHomEdgeEval₀ Y.obj
          = counitMappingCylinderEdge F ≫ equivEdgeEval₀ Y.obj := by
            simp [fam, equivEdgeEval₀, Category.assoc]
      _ = counitMappingCylinderFst F ≫ F.hom := (counitMappingCylinder_condition F).symm
      _ = (counitMappingCylinderFstQCat F ≫ F).hom := rfl
  have h₁ : fam ≫ internalHomEdgeEval₁ Y.obj = (counitMappingCylinderProjQCat F).hom := by
    simp [fam, counitMappingCylinderProjQCat, counitMappingCylinderProj, equivEdgeEval₁,
      Category.assoc]
  let e : SSet.Edge
      (SSet.unitHomEquiv ((ihom (counitMappingCylinderQCat F).obj).obj Y.obj)
        (MonoidalClosed.curry' (counitMappingCylinderFstQCat F ≫ F).hom))
      (SSet.unitHomEquiv ((ihom (counitMappingCylinderQCat F).obj).obj Y.obj)
        (MonoidalClosed.curry' (counitMappingCylinderProjQCat F).hom)) :=
    SSet.Edge.castEndpoints
      (congrArg (fun z ↦ SSet.unitHomEquiv ((ihom (counitMappingCylinderQCat F).obj).obj Y.obj)
        (MonoidalClosed.curry' z)) h₀.symm)
      (congrArg (fun z ↦ SSet.unitHomEquiv ((ihom (counitMappingCylinderQCat F).obj).obj Y.obj)
        (MonoidalClosed.curry' z)) h₁.symm)
      (internalHomEdgeOfFamily fam)
  have he : EdgeIsEquivalence e := by
    apply internalHomPointwiseEquivalenceContract e
    intro z
    have hedge := internalHomEdgeApp_of_family_edge fam h₀ h₁ z
    have hmem := ((counitMappingCylinderEdge F).app (op ⦋0⦌) z).2 (0 : Fin 1)
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [hconst, op_id, CategoryTheory.Functor.map_id] at hmem
    exact edgeIsEquivalence_of_edge_eq (internalHomEdgeApp e z)
      (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Y.obj (fam.app (op ⦋0⦌) z))))
      hedge hmem
  exact twoIsoOfInternalHomEquivalenceEdge e he

/-! ## Section 5: RLP of `p : E ⟶ Y` against `(monomorphisms SSet)` yields both contracts -/

/-- If `p : counitMappingCylinder F ⟶ Y` has the RLP against all monomorphisms, then
`F : X ⟶ Y` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_counitMappingCylinderProj_monoRLP
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hp : (monomorphisms SSet.{u}).rlp (counitMappingCylinderProj F)) :
    IsBicategoricalEquivalence F := by
  have hq : IsBicategoricalEquivalence (counitMappingCylinderFstQCat F) :=
    counitMappingCylinderFst_isBicategoricalEquivalence F
  have hpEq : IsBicategoricalEquivalence (counitMappingCylinderProjQCat F) :=
    monoRLP_isBicategoricalEquivalence (counitMappingCylinderProjQCat F) hp
  let _ : Category (counitMappingCylinderQCat F ⟶ Y) :=
    SSet.QCat.bicategory.homCategory (counitMappingCylinderQCat F) Y
  have hcomp : IsBicategoricalEquivalence (counitMappingCylinderFstQCat F ≫ F) := by
    obtain ⟨ep, hep⟩ := hpEq
    let i : ep.hom ≅ counitMappingCylinderFstQCat F ≫ F :=
      eqToIso hep ≪≫ (counitMappingCylinder_fst_comp_iso_proj F).symm
    let unit : 𝟙 (counitMappingCylinderQCat F) ≅ (counitMappingCylinderFstQCat F ≫ F) ≫ ep.inv :=
      ep.unit ≪≫ Bicategory.whiskerRightIso i ep.inv
    let counit : ep.inv ≫ (counitMappingCylinderFstQCat F ≫ F) ≅ 𝟙 Y :=
      Bicategory.whiskerLeftIso ep.inv i.symm ≪≫ ep.counit
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩
  exact IsBicategoricalEquivalence.of_comp_left hq hcomp

local instance counitSectionHomCategory (A B : SSet.QCat.{u}) : Category (A ⟶ B) :=
  SSet.QCat.bicategory.homCategory A B

/-- Postcomposition by a bicategorical equivalence `F : X ⟶ Y` is fully faithful on the
quasicategory hom categories `(X ⟶ X) ⥤ (X ⟶ Y)`. -/
theorem fullyFaithful_endpointPostcompositionHomFunctor_of_isBicategoricalEquivalence
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hF : IsBicategoricalEquivalence F) :
    Nonempty (endpointPostcompositionHomFunctor F).FullyFaithful := by
  obtain ⟨e, rfl⟩ := hF
  let G : (X ⟶ Y) ⥤ (X ⟶ X) :=
    { obj := fun H ↦ H ≫ e.inv
      map := fun α ↦ α ▷ e.inv
      map_id := fun H ↦ Bicategory.id_whiskerRight H e.inv
      map_comp := fun α β ↦ Bicategory.comp_whiskerRight α β e.inv }
  let unitIso : 𝟭 (X ⟶ X) ≅ endpointPostcompositionHomFunctor e.hom ⋙ G :=
    NatIso.ofComponents
      (fun H ↦ (Bicategory.rightUnitor H).symm ≪≫
        Bicategory.whiskerLeftIso H e.unit ≪≫ (α_ H e.hom e.inv).symm)
      (by
        intro H₁ H₂ α
        simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
          endpointPostcompositionHomFunctor, G, Iso.trans_hom, Iso.symm_hom,
          Bicategory.whiskerLeftIso_hom, Category.assoc]
        rw [Bicategory.rightUnitor_inv_naturality_assoc,
          ← Bicategory.whisker_exchange_assoc,
          Bicategory.associator_inv_naturality_left])
  let counitIso : G ⋙ endpointPostcompositionHomFunctor e.hom ≅ 𝟭 (X ⟶ Y) :=
    NatIso.ofComponents
      (fun H ↦ α_ H e.inv e.hom ≪≫
        Bicategory.whiskerLeftIso H e.counit ≪≫ Bicategory.rightUnitor H)
      (by
        intro H₁ H₂ α
        simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
          endpointPostcompositionHomFunctor, G, Iso.trans_hom,
          Bicategory.whiskerLeftIso_hom, Category.assoc]
        rw [Bicategory.associator_naturality_left_assoc,
          ← Bicategory.whisker_exchange_assoc,
          Bicategory.rightUnitor_naturality])
  let eqv : (X ⟶ X) ≌ (X ⟶ Y) :=
    CategoryTheory.Equivalence.mk (endpointPostcompositionHomFunctor e.hom) G unitIso counitIso
  exact ⟨eqv.fullyFaithfulFunctor⟩

/-- RLP of `p : counitMappingCylinder F ⟶ Y` against `(monomorphisms SSet)` immediately
yields full faithfulness of `endpointPostcompositionHomFunctor F`. -/
theorem fullyFaithful_endpointPostcompositionHomFunctor_of_counitMappingCylinderProj_monoRLP
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hp : (monomorphisms SSet.{u}).rlp (counitMappingCylinderProj F)) :
    Nonempty (endpointPostcompositionHomFunctor F).FullyFaithful :=
  fullyFaithful_endpointPostcompositionHomFunctor_of_isBicategoricalEquivalence F
    (isBicategoricalEquivalence_of_counitMappingCylinderProj_monoRLP F hp)

/-- Contract interface: positive-dimensional boundary lifting for `counitMappingCylinderProj F`
under `EndpointFiberLocalEquivalenceInput F`. -/
def EndpointFiberMappingCylinderPosBoundaryLiftContract : Prop :=
  ∀ {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y)),
    EndpointFiberLocalEquivalenceInput F hX hY →
      ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι (counitMappingCylinderProj F)

/-- Contract interface: RLP of `counitMappingCylinderProj F` against `(monomorphisms SSet)`
under `EndpointFiberLocalEquivalenceInput F` (and essential surjectivity / `choices`). -/
def EndpointFiberMappingCylinderMonoRLPWithChoicesContract : Prop :=
  ∀ {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y)),
    EndpointFiberObjectChoice F →
    EndpointFiberLocalEquivalenceInput F hX hY →
      (monomorphisms SSet.{u}).rlp (counitMappingCylinderProj F)

/-- Positive-dimensional boundary lifting implies the mono-RLP contract (with choices). -/
theorem endpointFiberMappingCylinderMonoRLPWithChoices_of_posBoundaryLifts
    (hpos : EndpointFiberMappingCylinderPosBoundaryLiftContract.{u}) :
    EndpointFiberMappingCylinderMonoRLPWithChoicesContract.{u} :=
  fun F hX hY choices hlocal ↦
    counitMappingCylinderProj_monoRLP_of_posBoundaryLifts F choices (hpos F hX hY hlocal)

/-- Positive-dimensional boundary lifting directly discharges
`EndpointFiberCounitSectionExtensionContract`. -/
theorem endpointFiberCounitSectionExtensionContract_of_posBoundaryLifts
    (hpos : EndpointFiberMappingCylinderPosBoundaryLiftContract.{u}) :
    EndpointFiberCounitSectionExtensionContract.{u} :=
  fun F hX hY choices hlocal ↦
    ⟨endpointFiberCounitSectionExtensionData_of_posBoundaryLifts F choices (hpos F hX hY hlocal)⟩

/-- Mono-RLP of `counitMappingCylinderProj F` (with choices) discharges
`EndpointFiberCounitSectionExtensionContract`. -/
theorem endpointFiberCounitSectionExtensionContract_of_monoRLP
    (hrlp : EndpointFiberMappingCylinderMonoRLPWithChoicesContract.{u}) :
    EndpointFiberCounitSectionExtensionContract.{u} :=
  fun F hX hY choices hlocal ↦
    ⟨endpointFiberCounitSectionExtensionData_of_monoRLP F choices (hrlp F hX hY choices hlocal)⟩

/-- Unconditional mono-RLP of `counitMappingCylinderProj F` discharges
`EndpointFiberPostcompositionFullyFaithfulContract`. -/
theorem endpointFiberPostcompositionFullyFaithfulContract_of_monoRLP
    (hrlp : ∀ {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
      (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
      (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y)),
      EndpointFiberLocalEquivalenceInput F hX hY →
        (monomorphisms SSet.{u}).rlp (counitMappingCylinderProj F)) :
    EndpointFiberPostcompositionFullyFaithfulContract.{u} :=
  fun F hX hY hlocal ↦
    fullyFaithful_endpointPostcompositionHomFunctor_of_counitMappingCylinderProj_monoRLP F
      (hrlp F hX hY hlocal)

/-- Positive-dimensional boundary lifting for `counitMappingCylinderProj F` alone is sufficient
to discharge the full `EndpointFiberRecognitionContract` (combining with essential surjectivity
for the `n = 0` lift). -/
theorem endpointFiberRecognitionContract_of_posBoundaryLifts
    (hpos : EndpointFiberMappingCylinderPosBoundaryLiftContract.{u}) :
    EndpointFiberRecognitionContract.{u} := by
  intro X Y F hX hY hess hlocal
  obtain ⟨choices⟩ := endpointFiberEssentialSurjectivityChoices F hess
  exact isBicategoricalEquivalence_of_counitMappingCylinderProj_monoRLP F
    (counitMappingCylinderProj_monoRLP_of_posBoundaryLifts F choices (hpos F hX hY hlocal))

end LeanLCAExactChallenge.Infinity
