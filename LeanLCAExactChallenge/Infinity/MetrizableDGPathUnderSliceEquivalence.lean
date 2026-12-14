/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGHigherChainHomotopyLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGChainHomotopyEquivalence
import LeanLCAExactChallenge.Infinity.QCatMonoPushoutLimitGluing

/-!
# Simplicial path-object under-slice localization equivalences (Obligation A — Theorem D)

For any `K : ComplexCategory`, let:
- `dgOrdinaryUnderSlice K := underSlice (nerve ComplexCategory) (nerveEquiv.symm K)`
- `dgPathUnderSlicePullback K := pullback metrizableComplexNerveToDirectDGHomotopyCoherentNerve
    (underSliceProjection directDGHomotopyCoherentNerve (η K))`
- `dgPathUnderSliceComparison K : dgOrdinaryUnderSlice K ⟶ dgPathUnderSlicePullback K`

equipped with the pulled-back chain-homotopy-equivalence markings along their projections to
`nerve ComplexCategory`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Pulled-back markings and marked-homotopy `2`-isomorphisms -/

section MarkedPullbackAndHomotopy

/-- Pull back an edge marking `W` on `Y` along a simplicial map `p : X ⟶ Y`. -/
def pullbackEdgeMarking {X Y : SSet.{u}} (W : EdgeMarking Y) (p : X ⟶ Y) : EdgeMarking X where
  marked e := W.marked (p.app (op ⦋1⦌) e)
  id_marked x := by
    have hid : p.app (op ⦋1⦌) (SSet.Edge.id x).edge =
        (SSet.Edge.id (p.app (op ⦋0⦌) x)).edge := by
      change p.app (op ⦋1⦌) (X.map (SimplexCategory.σ (0 : Fin 1)).op x) =
        Y.map (SimplexCategory.σ (0 : Fin 1)).op (p.app (op ⦋0⦌) x)
      exact NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op x
    rw [hid]
    exact W.id_marked (p.app (op ⦋0⦌) x)

private lemma edgeIsEquivalence_map_comp_of_mk' {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (e : X _⦋1⦌)
    (h : EdgeIsEquivalence ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g)) :
    EdgeIsEquivalence ((SSet.Edge.mk' e).map (f ≫ g)) := by
  have heq : SSet.Edge.castEndpoints
      (by change g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (X.δ (1 : Fin 2) e)) =
            g.app (op ⦋0⦌) (Y.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))
          exact congrArg (g.app (op ⦋0⦌)) (NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op e))
      (by change g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (X.δ (0 : Fin 2) e)) =
            g.app (op ⦋0⦌) (Y.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))
          exact congrArg (g.app (op ⦋0⦌)) (NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op e))
      ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g) =
      (SSet.Edge.mk' e).map (f ≫ g) := by
    apply SSet.Edge.ext
    rw [SSet.Edge.castEndpoints_edge]
    rfl
  rw [← heq]
  exact h.castEndpoints _ _

/-- Precomposition along a marking-preserving map `f : X ⟶ Y` restricts to a map
`relativeInternalHom WY Q.obj ⟶ relativeInternalHom WX Q.obj`. -/
def relativeInternalHomPrecompOfMarking {X Y : SSet.{u}}
    {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (f : X ⟶ Y) (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u}) :
    (relativeInternalHom WY Q.obj : SSet.{u}) ⟶
      (relativeInternalHom WX Q.obj : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((relativeInternalHom WY Q.obj).ι ≫ internalHomPrecomp f Q.obj)
    (by
      rintro U _ ⟨s, rfl⟩ i
      change InvertsMarkedEdges WX
        (internalHomVertexMap X Q.obj
          (((ihom X).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((internalHomPrecomp f Q.obj).app U s.val)))
      rw [← NatTrans.naturality_apply (internalHomPrecomp f Q.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op s.val]
      rw [internalHomVertexMap_precomp]
      intro e he
      have hs : InvertsMarkedEdges WY
          (internalHomVertexMap Y Q.obj
            (((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val)) :=
        s.property i
      exact edgeIsEquivalence_map_comp_of_mk' f _ e (hs (f.app (op ⦋1⦌) e) (hf e he)))

@[reassoc (attr := simp)]
theorem relativeInternalHomPrecompOfMarking_comp_ι {X Y : SSet.{u}}
    {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (f : X ⟶ Y) (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u}) :
    relativeInternalHomPrecompOfMarking f hf Q ≫ (relativeInternalHom WX Q.obj).ι =
      (relativeInternalHom WY Q.obj).ι ≫ internalHomPrecomp f Q.obj :=
  SSet.Subcomplex.lift_ι _ _

/-- The `SSet.QCat` morphism induced by precomposition along a marking-preserving map. -/
def relativeInternalHomPrecompQCatOfMarking {X Y : SSet.{u}}
    {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (f : X ⟶ Y) (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u}) :
    relativeInternalHomQCat WY Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY) ⟶
      relativeInternalHomQCat WX Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX) :=
  ObjectProperty.homMk (relativeInternalHomPrecompOfMarking f hf Q)

theorem relativeInternalHomPrecompQCatOfMarking_id {X : SSet.{u}}
    (WX : EdgeMarking X) (Q : SSet.QCat.{u}) :
    relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WX) (𝟙 X) (fun _ h ↦ h) Q =
      𝟙 (relativeInternalHomQCat WX Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
  change relativeInternalHomPrecompOfMarking (WX := WX) (WY := WX) (𝟙 X) (fun _ h ↦ h) Q ≫
      (relativeInternalHom WX Q.obj).ι =
    𝟙 (relativeInternalHom WX Q.obj : SSet.{u}) ≫ (relativeInternalHom WX Q.obj).ι
  rw [relativeInternalHomPrecompOfMarking_comp_ι]
  simp [internalHomPrecomp]

theorem relativeInternalHomPrecompQCatOfMarking_comp {X Y Z : SSet.{u}}
    {WX : EdgeMarking X} {WY : EdgeMarking Y} {WZ : EdgeMarking Z}
    (f : X ⟶ Y) (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (g : Y ⟶ Z) (hg : ∀ e : Y _⦋1⦌, WY.marked e → WZ.marked (g.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u}) :
    relativeInternalHomPrecompQCatOfMarking g hg Q ≫
        relativeInternalHomPrecompQCatOfMarking f hf Q =
      relativeInternalHomPrecompQCatOfMarking (f ≫ g)
        (fun e he ↦ hg (f.app (op ⦋1⦌) e) (hf e he)) Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
  change (relativeInternalHomPrecompOfMarking g hg Q ≫
      relativeInternalHomPrecompOfMarking f hf Q) ≫ (relativeInternalHom WX Q.obj).ι =
    relativeInternalHomPrecompOfMarking (f ≫ g)
      (fun e he ↦ hg (f.app (op ⦋1⦌) e) (hf e he)) Q ≫ (relativeInternalHom WX Q.obj).ι
  rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
    relativeInternalHomPrecompOfMarking_comp_ι_assoc,
    relativeInternalHomPrecompOfMarking_comp_ι, internalHomPrecomp_comp]

/-- Given a simplicial homotopy `H : Δ[1] ⊗ X ⟶ Y` from `f` to `g` (both marking-preserving)
such that every vertex component `t ↦ H(t, x)` is marked in `WY`, precomposition along `f`
and `g` are `2`-isomorphic on `relativeInternalHom`. -/
noncomputable def relativeInternalHomPrecomp_twoIso_of_markedHomotopy
    {X Y : SSet.{u}} [SSet.Quasicategory X] {WX : EdgeMarking X} {WY : EdgeMarking Y}
    {f g : X ⟶ Y}
    (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (hg : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (g.app (op ⦋1⦌) e))
    (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ Y)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ H = f)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = g)
    (hmark : ∀ x : X _⦋0⦌,
      WY.marked (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ X).obj (op ⦋1⦌))))
    (Q : SSet.QCat.{u}) :
    letI : Category
      (relativeInternalHomQCat WY Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY) ⟶
        relativeInternalHomQCat WX Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX)) :=
      SSet.QCat.bicategory.homCategory _ _
    relativeInternalHomPrecompQCatOfMarking f hf Q ≅
      relativeInternalHomPrecompQCatOfMarking g hg Q := by
  letI : SSet.Quasicategory Q.obj := Q.property
  letI : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
  letI : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
  let FY : SSet.QCat.{u} :=
    relativeInternalHomQCat WY Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY)
  let FX : SSet.QCat.{u} :=
    relativeInternalHomQCat WX Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX)
  let uncurryHraw : ((Δ[1] : SSet.{u}) ⊗ FY.obj) ⊗ X ⟶ Q.obj :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ FY.obj) X ≫
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) FY.obj)
        (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ FY.obj) X) ≫ H)
      (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ FY.obj) X ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) FY.obj ≫
        (relativeInternalHom WY Q.obj).ι)
      ≫ (ihom.ev Y).app Q.obj
  let Hraw : (Δ[1] : SSet.{u}) ⊗ FY.obj ⟶ (ihom X).obj Q.obj :=
    MonoidalClosed.curry ((β_ X ((Δ[1] : SSet.{u}) ⊗ FY.obj)).hom ≫ uncurryHraw)
  have hHraw_vertex : ∀ (U : SimplexCategoryᵒᵖ) (p : ((Δ[1] : SSet.{u}) ⊗ FY.obj).obj U)
      (i : Fin (U.unop.len + 1)),
      internalHomVertexMap X Q.obj
        (((ihom X).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op (Hraw.app U p)) =
      (if SSet.stdSimplex.asOrderHom p.1 i = 0 then f else g) ≫
        internalHomVertexMap Y Q.obj
          (((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2.val) := by
    intro U p i
    rw [← NatTrans.naturality_apply Hraw (SimplexCategory.const ⦋0⦌ U.unop i).op p]
    let t0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.1
    let s0 : FY.obj _⦋0⦌ :=
      FY.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2
    have ht0 : SSet.stdSimplex.asOrderHom t0 0 = SSet.stdSimplex.asOrderHom p.1 i := rfl
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro x
    change ((ihom.ev Y).app Q.obj).app V
        (H.app V ((Δ[1] : SSet.{u}).map (SimplexCategory.const V.unop ⦋0⦌ 0).op t0, x),
         ((ihom Y).obj Q.obj).map (SimplexCategory.const V.unop ⦋0⦌ 0).op s0.val) = _
    by_cases hi : SSet.stdSimplex.asOrderHom p.1 i = 0
    · simp only [hi, ↓reduceIte]
      have ht0_eq : t0 = stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro j
        rw [Fin.eq_zero j]
        change SSet.stdSimplex.asOrderHom t0 0 = 0
        rw [ht0, hi]
      rw [ht0_eq]
      have h0x : H.app V ((SSet.const stdSimplex1Vertex0).app V x, x) = f.app V x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h0 V) x
      change ((ihom.ev Y).app Q.obj).app V
          (H.app V ((SSet.const stdSimplex1Vertex0).app V x, x),
           ((ihom Y).obj Q.obj).map (SimplexCategory.const V.unop ⦋0⦌ 0).op s0.val) = _
      rw [h0x]
      rfl
    · simp only [hi, ↓reduceIte]
      have ht0_eq : t0 = stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro j
        rw [Fin.eq_zero j]
        change SSet.stdSimplex.asOrderHom t0 0 = 1
        rw [ht0]
        generalize hval : SSet.stdSimplex.asOrderHom p.1 i = a at hi ⊢
        fin_cases a
        · exact absurd rfl hi
        · rfl
      rw [ht0_eq]
      have h1x : H.app V ((SSet.const stdSimplex1Vertex1).app V x, x) = g.app V x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h1 V) x
      change ((ihom.ev Y).app Q.obj).app V
          (H.app V ((SSet.const stdSimplex1Vertex1).app V x, x),
           ((ihom Y).obj Q.obj).map (SimplexCategory.const V.unop ⦋0⦌ 0).op s0.val) = _
      rw [h1x]
      rfl
  let Hlift : (Δ[1] : SSet.{u}) ⊗ FY.obj ⟶ FX.obj :=
    SSet.Subcomplex.lift Hraw (by
      rintro U _ ⟨p, rfl⟩ i
      rw [hHraw_vertex U p i]
      intro e he
      have hs : InvertsMarkedEdges WY
          (internalHomVertexMap Y Q.obj
            (((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2.val)) :=
        p.2.property i
      by_cases hi : SSet.stdSimplex.asOrderHom p.1 i = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
        exact edgeIsEquivalence_map_comp_of_mk' f _ e (hs (f.app (op ⦋1⦌) e) (hf e he))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
        exact edgeIsEquivalence_map_comp_of_mk' g _ e (hs (g.app (op ⦋1⦌) e) (hg e he)))
  have hHraw0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 FY.obj) ≫ Hraw =
      (relativeInternalHom WY Q.obj).ι ≫ internalHomPrecomp f Q.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [Hraw]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h0x : H.app U ((SSet.const stdSimplex1Vertex0).app U p.1, p.1) = f.app U p.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) p.1
    change ((ihom.ev Y).app Q.obj).app U
        (H.app U ((SSet.const stdSimplex1Vertex0).app U p.1, p.1), p.2.val) =
      ((ihom.ev Y).app Q.obj).app U (f.app U p.1, p.2.val)
    rw [h0x]
  have hHlift0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 FY.obj) ≫
      Hlift = (relativeInternalHomPrecompQCatOfMarking f hf Q).hom := by
    apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 FY.obj) ≫ Hraw =
      relativeInternalHomPrecompOfMarking f hf Q ≫ (relativeInternalHom WX Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι]
    exact hHraw0
  have hHraw1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 FY.obj) ≫ Hraw =
      (relativeInternalHom WY Q.obj).ι ≫ internalHomPrecomp g Q.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [Hraw]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h1x : H.app U ((SSet.const stdSimplex1Vertex1).app U p.1, p.1) = g.app U p.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) p.1
    change ((ihom.ev Y).app Q.obj).app U
        (H.app U ((SSet.const stdSimplex1Vertex1).app U p.1, p.1), p.2.val) =
      ((ihom.ev Y).app Q.obj).app U (g.app U p.1, p.2.val)
    rw [h1x]
  have hHlift1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 FY.obj) ≫
      Hlift = (relativeInternalHomPrecompQCatOfMarking g hg Q).hom := by
    apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 FY.obj) ≫ Hraw =
      relativeInternalHomPrecompOfMarking g hg Q ≫ (relativeInternalHom WX Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι]
    exact hHraw1
  refine homotopyToTwoIso Hlift hHlift0 hHlift1 fun F ↦ ?_
  let eFX :=
    SSet.Edge.mk' (Hlift.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F) :
        ((Δ[1] : SSet.{u}) ⊗ FY.obj).obj (op ⦋1⦌)))
  change EdgeIsEquivalence eFX
  rw [fullSubcomplexOnVertices_edgeIsEquivalence_iff
    (X := (ihom X).obj Q.obj)
    (P := fun v ↦ InvertsMarkedEdges WX (internalHomVertexMap X Q.obj v))]
  let eAmb := eFX.map (relativeInternalHom WX Q.obj).ι
  let Fmap : Y ⟶ Q.obj := internalHomVertexMap Y Q.obj F.val
  have hFmap : InvertsMarkedEdges WY Fmap :=
    (mem_relativeInternalHom_zero_iff WY Q.obj F.val).1 F.property
  let XQ : SSet.QCat.{u} := ⟨X, inferInstance⟩
  let srcMap : XQ ⟶ Q := ObjectProperty.homMk (f ≫ Fmap)
  let tgtMap : XQ ⟶ Q := ObjectProperty.homMk (g ≫ Fmap)
  have hsrc : ((relativeInternalHom WX Q.obj).ι.app (op ⦋0⦌) (FX.obj.δ (1 : Fin 2) eFX.edge)) =
      SSet.unitHomEquiv ((ihom XQ.obj).obj Q.obj)
      (MonoidalClosed.curry' srcMap.hom) := by
    change ((ihom X).obj Q.obj).map (SimplexCategory.δ (1 : Fin 2)).op
        (Hraw.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F)) = _
    rw [← NatTrans.naturality_apply Hraw (SimplexCategory.δ (1 : Fin 2)).op]
    have hd1 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    have hconst : FY.obj.map (SimplexCategory.δ (1 : Fin 2)).op
        (FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F) = F := by
      rw [← Functor.map_comp_apply]
      have : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        ext i; fin_cases i; rfl
      rw [← op_comp, this, op_id]
      exact ConcreteCategory.congr_hom (FY.obj.map_id (op ⦋0⦌)) F
    change Hraw.app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
         FY.obj.map (SimplexCategory.δ (1 : Fin 2)).op
          (FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F)) = _
    rw [hd1, hconst]
    apply (SSet.unitHomEquiv ((ihom X).obj Q.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    have hv := hHraw_vertex (op ⦋0⦌) (stdSimplex1Vertex0, F) 0
    have hconst0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
    have hXid : ((ihom X).obj Q.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (Hraw.app (op ⦋0⦌) (stdSimplex1Vertex0, F)) = Hraw.app (op ⦋0⦌) (stdSimplex1Vertex0, F) := by
      rw [hconst0, op_id]; exact ConcreteCategory.congr_hom (((ihom X).obj Q.obj).map_id (op ⦋0⦌)) _
    have hYid : ((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op F.val = F.val := by
      rw [hconst0, op_id]; exact ConcreteCategory.congr_hom (((ihom Y).obj Q.obj).map_id (op ⦋0⦌)) _
    rw [hXid, hYid] at hv
    exact hv
  have htgt : ((relativeInternalHom WX Q.obj).ι.app (op ⦋0⦌) (FX.obj.δ (0 : Fin 2) eFX.edge)) =
      SSet.unitHomEquiv ((ihom XQ.obj).obj Q.obj)
      (MonoidalClosed.curry' tgtMap.hom) := by
    change ((ihom X).obj Q.obj).map (SimplexCategory.δ (0 : Fin 2)).op
        (Hraw.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F)) = _
    rw [← NatTrans.naturality_apply Hraw (SimplexCategory.δ (0 : Fin 2)).op]
    have hd0 : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    have hconst : FY.obj.map (SimplexCategory.δ (0 : Fin 2)).op
        (FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F) = F := by
      rw [← Functor.map_comp_apply]
      have : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        ext i; fin_cases i; rfl
      rw [← op_comp, this, op_id]
      exact ConcreteCategory.congr_hom (FY.obj.map_id (op ⦋0⦌)) F
    change Hraw.app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
         FY.obj.map (SimplexCategory.δ (0 : Fin 2)).op
          (FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F)) = _
    rw [hd0, hconst]
    apply (SSet.unitHomEquiv ((ihom X).obj Q.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    have hv := hHraw_vertex (op ⦋0⦌) (stdSimplex1Vertex1, F) 0
    have hconst0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
    have hXid : ((ihom X).obj Q.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (Hraw.app (op ⦋0⦌) (stdSimplex1Vertex1, F)) = Hraw.app (op ⦋0⦌) (stdSimplex1Vertex1, F) := by
      rw [hconst0, op_id]; exact ConcreteCategory.congr_hom (((ihom X).obj Q.obj).map_id (op ⦋0⦌)) _
    have hYid : ((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op F.val = F.val := by
      rw [hconst0, op_id]; exact ConcreteCategory.congr_hom (((ihom Y).obj Q.obj).map_id (op ⦋0⦌)) _
    rw [hXid, hYid] at hv
    exact hv
  let eCast : SSet.Edge
      (SSet.unitHomEquiv ((ihom XQ.obj).obj Q.obj) (MonoidalClosed.curry' srcMap.hom))
      (SSet.unitHomEquiv ((ihom XQ.obj).obj Q.obj) (MonoidalClosed.curry' tgtMap.hom)) :=
    SSet.Edge.castEndpoints hsrc.symm htgt.symm eAmb
  have hcast_eq : SSet.Edge.castEndpoints hsrc htgt eCast = eAmb := by
    apply SSet.Edge.ext
    simp only [SSet.Edge.castEndpoints_edge, eCast]
  change EdgeIsEquivalence eAmb
  rw [← hcast_eq]
  apply EdgeIsEquivalence.castEndpoints
  refine internalHomPointwiseEquivalence eCast fun x ↦ ?_
  let ex : Y _⦋1⦌ :=
    H.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
        ((Δ[1] : SSet.{u}) ⊗ X).obj (op ⦋1⦌))
  have hinv := hFmap ex (hmark x)
  have hedge : (internalHomEdgeApp eCast x).edge = ((SSet.Edge.mk' ex).map Fmap).edge := by
    have heCast : eCast.edge = Hraw.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F) := by
      simp only [eCast, SSet.Edge.castEndpoints_edge]
      rfl
    have hun_nat : MonoidalClosed.uncurry Hraw =
        (β_ X ((Δ[1] : SSet.{u}) ⊗ FY.obj)).hom ≫ uncurryHraw :=
      MonoidalClosed.uncurry_curry _
    have hun := ConcreteCategory.congr_hom (NatTrans.congr_app hun_nat (op ⦋1⦌))
      ((X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F)) :
        (X ⊗ ((Δ[1] : SSet.{u}) ⊗ FY.obj)).obj (op ⦋1⦌))
    simp only [internalHomEdgeApp, SSet.Edge.castEndpoints_edge]
    change ((ihom.ev X).app Q.obj).app (op ⦋1⦌)
        (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, eCast.edge) =
      ((ihom.ev Y).app Q.obj).app (op ⦋1⦌)
        (ex, ((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F.val)
    rw [heCast]
    exact hun
  have hcast_x :
      SSet.Edge.castEndpoints
        (by rw [← (internalHomEdgeApp eCast x).src_eq, hedge];
            exact ((SSet.Edge.mk' ex).map Fmap).src_eq)
        (by rw [← (internalHomEdgeApp eCast x).tgt_eq, hedge];
            exact ((SSet.Edge.mk' ex).map Fmap).tgt_eq)
        ((SSet.Edge.mk' ex).map Fmap) =
      internalHomEdgeApp eCast x := by
    apply SSet.Edge.ext
    rw [SSet.Edge.castEndpoints_edge]
    exact hedge.symm
  rw [← hcast_x]
  exact hinv.castEndpoints _ _

/-- Functor `Fin 2 × C ⥤ D` associated to a natural transformation `α : F ⟶ G`. -/
private def natTransArrowFunctor {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) : Fin 2 × C ⥤ D where
  obj x := if x.1 = 0 then F.obj x.2 else G.obj x.2
  map {x y} f :=
    match hx : x.1, hy : y.1 with
    | ⟨0, _⟩, ⟨0, _⟩ => F.map f.2
    | ⟨0, _⟩, ⟨1, _⟩ => F.map f.2 ≫ α.app y.2
    | ⟨1, _⟩, ⟨0, _⟩ => by
        have hle : (1 : ℕ) ≤ 0 := by simpa [hx, hy] using f.1.le
        omega
    | ⟨1, _⟩, ⟨1, _⟩ => G.map f.2
  map_id x := by
    rcases x with ⟨⟨i, hi⟩, c⟩
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
  map_comp {x y z} f g := by
    rcases x with ⟨⟨i, hi⟩, cx⟩
    rcases y with ⟨⟨j, hj⟩, cy⟩
    rcases z with ⟨⟨k, hk⟩, cz⟩
    match i, hi, j, hj, k, hk with
    | 0, _, 0, _, 0, _ => simp
    | 0, _, 0, _, 1, _ => simp [Category.assoc]
    | 0, _, 1, _, 0, _ =>
        have hle : (1 : ℕ) ≤ 0 := by simpa using g.1.le
        omega
    | 0, _, 1, _, 1, _ => simp [Category.assoc, α.naturality]
    | 1, _, 0, _, _, _ =>
        have hle : (1 : ℕ) ≤ 0 := by simpa using f.1.le
        omega
    | 1, _, 1, _, 0, _ =>
        have hle : (1 : ℕ) ≤ 0 := by simpa using g.1.le
        omega
    | 1, _, 1, _, 1, _ => simp

private lemma natTransArrowFunctor_map_zero {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) {x y : Fin 2 × C} (f : x ⟶ y)
    (hx : x.1 = 0) (hy : y.1 = 0) :
    (natTransArrowFunctor α).map f =
      eqToHom (by simp [natTransArrowFunctor, hx]) ≫ F.map f.2 ≫
        eqToHom (by simp [natTransArrowFunctor, hy]) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  dsimp only at hx hy; subst hx; subst hy; simp [natTransArrowFunctor]

private lemma natTransArrowFunctor_map_one {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) {x y : Fin 2 × C} (f : x ⟶ y)
    (hx : x.1 = 1) (hy : y.1 = 1) :
    (natTransArrowFunctor α).map f =
      eqToHom (by simp [natTransArrowFunctor, hx]) ≫ G.map f.2 ≫
        eqToHom (by simp [natTransArrowFunctor, hy]) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  dsimp only at hx hy; subst hx; subst hy; simp [natTransArrowFunctor]

/-- Simplicial homotopy `(Δ[1] ⊗ nerve C) ⟶ nerve D` induced by a natural transformation
`α : F ⟶ G`. -/
def nerveNatTransHomotopy {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    (Δ[1] : SSet.{max u v}) ⊗ CategoryTheory.nerve C ⟶ CategoryTheory.nerve D where
  app U := TypeCat.ofHom fun p ↦
    ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone.functor.prod' p.2) ⋙
      natTransArrowFunctor α
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

lemma nerveNatTransHomotopy_zero {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex1Vertex0 : (Δ[1] : SSet.{max u v}) _⦋0⦌))
        (𝟙 (CategoryTheory.nerve C)) ≫
      nerveNatTransHomotopy α = CategoryTheory.nerveMap F := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
  have ht0 : ∀ i, (SSet.stdSimplex.objEquiv
      ((SSet.const (stdSimplex1Vertex0 : (Δ[1] : SSet.{max u v}) _⦋0⦌)).app U σ)).toOrderHom i = 0 :=
    fun _ ↦ rfl
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · change (if (SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex0).app U σ)).toOrderHom i = 0
      then F.obj (σ.obj i) else G.obj (σ.obj i)) = F.obj (σ.obj i)
    rw [ht0 i]; rfl
  · exact natTransArrowFunctor_map_zero α
      (x := ((SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex0).app U σ)).toOrderHom i,
        σ.obj i))
      (y := ((SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex0).app U σ)).toOrderHom j,
        σ.obj j))
      _ (ht0 i) (ht0 j)

lemma nerveNatTransHomotopy_one {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (α : F ⟶ G) :
    CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex1Vertex1 : (Δ[1] : SSet.{max u v}) _⦋0⦌))
        (𝟙 (CategoryTheory.nerve C)) ≫
      nerveNatTransHomotopy α = CategoryTheory.nerveMap G := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
  have ht1 : ∀ i, (SSet.stdSimplex.objEquiv
      ((SSet.const (stdSimplex1Vertex1 : (Δ[1] : SSet.{max u v}) _⦋0⦌)).app U σ)).toOrderHom i = 1 :=
    fun _ ↦ rfl
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · change (if (SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex1).app U σ)).toOrderHom i = 0
      then F.obj (σ.obj i) else G.obj (σ.obj i)) = G.obj (σ.obj i)
    rw [ht1 i]; rfl
  · exact natTransArrowFunctor_map_one α
      (x := ((SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex1).app U σ)).toOrderHom i,
        σ.obj i))
      (y := ((SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex1).app U σ)).toOrderHom j,
        σ.obj j))
      _ (ht1 i) (ht1 j)

lemma nerveNatTransHomotopy_vertex {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} (α : F ⟶ G) (c : C) :
    (nerveNatTransHomotopy α).app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        (CategoryTheory.nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (CategoryTheory.nerveEquiv.symm c)) :
        ((Δ[1] : SSet.{max u v}) ⊗ CategoryTheory.nerve C).obj (op ⦋1⦌)) =
      (CategoryTheory.nerve.edgeMk (α.app c)).edge := by
  apply ComposableArrows.ext
  · intro i hi
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0
    change F.map (𝟙 c) ≫ α.app c = eqToHom rfl ≫ α.app c ≫ eqToHom rfl
    simp
  · intro i
    fin_cases i <;> rfl

/-- A natural transformation `α : F ⟶ G` whose components are marked in `WD` induces a
`2`-isomorphism between precomposition along `nerveMap F` and `nerveMap G` on
`relativeInternalHom`. -/
noncomputable def relativeInternalHomPrecomp_twoIso_of_natTrans
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    {WC : EdgeMarking (CategoryTheory.nerve C)}
    {WD : EdgeMarking (CategoryTheory.nerve D)}
    {F G : C ⥤ D} (α : F ⟶ G)
    (hF : ∀ e : (CategoryTheory.nerve C) _⦋1⦌, WC.marked e →
      WD.marked ((CategoryTheory.nerveMap F).app (op ⦋1⦌) e))
    (hG : ∀ e : (CategoryTheory.nerve C) _⦋1⦌, WC.marked e →
      WD.marked ((CategoryTheory.nerveMap G).app (op ⦋1⦌) e))
    (hα : ∀ c : C, WD.marked (CategoryTheory.nerve.edgeMk (α.app c)).edge)
    (Q : SSet.QCat.{max u v}) :
    letI : Category
      (relativeInternalHomQCat WD Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property WD) ⟶
        relativeInternalHomQCat WC Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property WC)) :=
      SSet.QCat.bicategory.homCategory _ _
    relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap F) hF Q ≅
      relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap G) hG Q :=
  relativeInternalHomPrecomp_twoIso_of_markedHomotopy hF hG
    (nerveNatTransHomotopy α)
    (nerveNatTransHomotopy_zero α)
    (nerveNatTransHomotopy_one α)
    (fun x ↦ by
      obtain ⟨c, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective x
      rw [nerveNatTransHomotopy_vertex α c]
      exact hα c)
    Q

/-- Construct `IsBicategoricalEquivalence` from explicit `2`-isomorphisms witnessing a
quasi-inverse in `SSet.QCat.bicategory`. -/
theorem isBicategoricalEquivalence_of_twoIsos
    {A B : SSet.QCat.{u}} (f : A ⟶ B) (g : B ⟶ A)
    (unit :
      letI : Category (A ⟶ A) := SSet.QCat.bicategory.homCategory A A
      (𝟙 A : A ⟶ A) ≅ f ≫ g)
    (counit :
      letI : Category (B ⟶ B) := SSet.QCat.bicategory.homCategory B B
      g ≫ f ≅ (𝟙 B : B ⟶ B)) :
    IsBicategoricalEquivalence f :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

end MarkedPullbackAndHomotopy

/-! ## Section 2: `E_C(K)`, `U_K`, `j_K`, pulled-back markings, and fiber identification -/

section UnderSlicePullbackSetup

open MetrizableBoundedComplexes

/-- The ordinary under-slice `U_K := underSlice (nerve ComplexCategory) K`. -/
abbrev dgOrdinaryUnderSlice (K : ComplexCategory) : SSet.{1} :=
  underSlice (CategoryTheory.nerve ComplexCategory) (CategoryTheory.nerveEquiv.symm K)

/-- Projection `U_K ⟶ nerve ComplexCategory`. -/
def dgOrdinaryUnderSliceProj (K : ComplexCategory) :
    dgOrdinaryUnderSlice K ⟶ CategoryTheory.nerve ComplexCategory :=
  underSliceProjection (CategoryTheory.nerve ComplexCategory) (CategoryTheory.nerveEquiv.symm K)

/-- The image vertex `η K` in `directDGHomotopyCoherentNerve`. -/
def dgDirectNerveVertex (K : ComplexCategory) : directDGHomotopyCoherentNerve _⦋0⦌ :=
  metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌)
    (CategoryTheory.nerveEquiv.symm K)

/-- The pullback `E_C(K) := pullback η (underSliceProjection N (η K))` of the direct DG
homotopy-coherent under-slice along `η : nerve ComplexCategory ⟶ directDGHomotopyCoherentNerve`. -/
abbrev dgPathUnderSlicePullback (K : ComplexCategory) : SSet.{1} :=
  pullback metrizableComplexNerveToDirectDGHomotopyCoherentNerve
    (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K))

/-- First projection `E_C(K) ⟶ nerve ComplexCategory`. -/
def dgPathUnderSlicePullbackProj (K : ComplexCategory) :
    dgPathUnderSlicePullback K ⟶ CategoryTheory.nerve ComplexCategory :=
  pullback.fst metrizableComplexNerveToDirectDGHomotopyCoherentNerve
    (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K))

/-- Second projection `E_C(K) ⟶ underSlice directDGHomotopyCoherentNerve (η K)`. -/
def dgPathUnderSlicePullbackToDirect (K : ComplexCategory) :
    dgPathUnderSlicePullback K ⟶
      underSlice directDGHomotopyCoherentNerve (dgDirectNerveVertex K) :=
  pullback.snd metrizableComplexNerveToDirectDGHomotopyCoherentNerve
    (underSliceProjection directDGHomotopyCoherentNerve (dgDirectNerveVertex K))

/-- Canonical comparison map `j_K : U_K ⟶ E_C(K)` induced by `η`. -/
def dgPathUnderSliceComparison (K : ComplexCategory) :
    dgOrdinaryUnderSlice K ⟶ dgPathUnderSlicePullback K :=
  pullback.lift
    (dgOrdinaryUnderSliceProj K)
    (underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve
      (CategoryTheory.nerveEquiv.symm K))
    (underSliceMap_comp_projection metrizableComplexNerveToDirectDGHomotopyCoherentNerve
      (CategoryTheory.nerveEquiv.symm K)).symm

@[reassoc]
lemma dgPathUnderSliceComparison_comp_proj (K : ComplexCategory) :
    dgPathUnderSliceComparison K ≫ dgPathUnderSlicePullbackProj K =
      dgOrdinaryUnderSliceProj K :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma dgPathUnderSliceComparison_comp_toDirect (K : ComplexCategory) :
    dgPathUnderSliceComparison K ≫ dgPathUnderSlicePullbackToDirect K =
      underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve
        (CategoryTheory.nerveEquiv.symm K) :=
  pullback.lift_snd _ _ _

/-- Pulled-back chain-homotopy-equivalence marking `W_K` on `U_K`. -/
def dgOrdinaryUnderSliceMarking (K : ComplexCategory) :
    EdgeMarking (dgOrdinaryUnderSlice K) :=
  pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking (dgOrdinaryUnderSliceProj K)

/-- Pulled-back chain-homotopy-equivalence marking `W_K` on `E_C(K)`. -/
def dgPathUnderSlicePullbackMarking (K : ComplexCategory) :
    EdgeMarking (dgPathUnderSlicePullback K) :=
  pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking (dgPathUnderSlicePullbackProj K)

lemma dgPathUnderSliceComparison_preservesMarking (K : ComplexCategory) :
    ∀ e : (dgOrdinaryUnderSlice K) _⦋1⦌,
      (dgOrdinaryUnderSliceMarking K).marked e →
        (dgPathUnderSlicePullbackMarking K).marked
          ((dgPathUnderSliceComparison K).app (op ⦋1⦌) e) := by
  intro e he
  change chainHomotopyEquivalenceEdgeMarking.marked
    (((dgPathUnderSliceComparison K) ≫ dgPathUnderSlicePullbackProj K).app (op ⦋1⦌) e)
  rw [dgPathUnderSliceComparison_comp_proj]
  exact he

/-- Precomposition along `j_K : U_K ⟶ E_C(K)` on `W_K`-inverting functor quasicategories. -/
noncomputable def dgPathUnderSliceComparisonPrecomp (K : ComplexCategory) (Q : SSet.QCat.{1}) :
    relativeInternalHomQCat (dgPathUnderSlicePullbackMarking K) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) ⟶
      relativeInternalHomQCat (dgOrdinaryUnderSliceMarking K) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) :=
  relativeInternalHomPrecompQCatOfMarking
    (dgPathUnderSliceComparison K) (dgPathUnderSliceComparison_preservesMarking K) Q

/-- The fiber of `E_C(K) ⟶ nerve ComplexCategory` over any `L : ComplexCategory` is canonically
isomorphic to `leftMappingSpace directDGHomotopyCoherentNerve (η K) (η L)`. -/
noncomputable def dgPathUnderSlicePullbackFiberIso (K L : ComplexCategory) :
    pullback (dgPathUnderSlicePullbackProj K)
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)) ≅
      leftMappingSpace directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L) where
  hom :=
    pullback.lift
      (pullback.fst _ _ ≫ dgPathUnderSlicePullbackToDirect K)
      (pullback.snd _ _)
      (by
        have hηL : endpointVertex (CategoryTheory.nerve ComplexCategory)
              (CategoryTheory.nerveEquiv.symm L) ≫
              metrizableComplexNerveToDirectDGHomotopyCoherentNerve =
            endpointVertex directDGHomotopyCoherentNerve (dgDirectNerveVertex L) := by
          dsimp only [endpointVertex]
          apply SSet.yonedaEquiv.injective
          simp [dgDirectNerveVertex]
        dsimp only [dgPathUnderSlicePullbackToDirect]
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        change (pullback.fst (dgPathUnderSlicePullbackProj K)
            (endpointVertex (CategoryTheory.nerve ComplexCategory)
              (CategoryTheory.nerveEquiv.symm L)) ≫ dgPathUnderSlicePullbackProj K) ≫
            metrizableComplexNerveToDirectDGHomotopyCoherentNerve = _
        rw [pullback.condition, Category.assoc, hηL])
  inv :=
    pullback.lift
      (pullback.lift
        (leftMappingSpaceToPoint directDGHomotopyCoherentNerve
            (dgDirectNerveVertex K) (dgDirectNerveVertex L) ≫
          endpointVertex (CategoryTheory.nerve ComplexCategory)
            (CategoryTheory.nerveEquiv.symm L))
        (leftMappingSpaceToUnderSlice directDGHomotopyCoherentNerve
          (dgDirectNerveVertex K) (dgDirectNerveVertex L))
        (by
          have hηL : endpointVertex (CategoryTheory.nerve ComplexCategory)
                (CategoryTheory.nerveEquiv.symm L) ≫
                metrizableComplexNerveToDirectDGHomotopyCoherentNerve =
              endpointVertex directDGHomotopyCoherentNerve (dgDirectNerveVertex L) := by
            dsimp only [endpointVertex]
            apply SSet.yonedaEquiv.injective
            simp [dgDirectNerveVertex]
          rw [Category.assoc, hηL, ← leftMappingSpace_condition]))
      (leftMappingSpaceToPoint directDGHomotopyCoherentNerve
        (dgDirectNerveVertex K) (dgDirectNerveVertex L))
      (by simp [dgPathUnderSlicePullbackProj])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [dgPathUnderSlicePullbackProj, leftMappingSpaceToPoint, pullback.condition]
      · simp [dgPathUnderSlicePullbackToDirect, leftMappingSpaceToUnderSlice]
    · simp [leftMappingSpaceToPoint]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp [dgPathUnderSlicePullbackToDirect, leftMappingSpaceToUnderSlice]
    · simp [leftMappingSpaceToPoint]

end UnderSlicePullbackSetup

/-! ## Section 3: Chain-homotopy invariance of `nerve (Under K)` -/

section UnderCategoryChainHomotopyInvariance

open MetrizableBoundedComplexes
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialObject

/-- The `d₁` endpoint projection `dgPathSimp.obj (op ⦋1⦌) ⟶ 𝟭 ComplexCategory`. -/
def dgPathOneFace1 : dgPathSimp.obj (op ⦋1⦌) ⟶ 𝟭 ComplexCategory :=
  dgPathSimp.map (SimplexCategory.δ (1 : Fin 2)).op ≫ dgPathSimpDegZeroIso.inv

/-- The `d₀` endpoint projection `dgPathSimp.obj (op ⦋1⦌) ⟶ 𝟭 ComplexCategory`. -/
def dgPathOneFace0 : dgPathSimp.obj (op ⦋1⦌) ⟶ 𝟭 ComplexCategory :=
  dgPathSimp.map (SimplexCategory.δ (0 : Fin 2)).op ≫ dgPathSimpDegZeroIso.inv

lemma dgPathSimpDegZeroIso_inv_isChainHomotopyEquivalence (L : ComplexCategory) :
    chainHomotopyEquivalencesProp (dgPathSimpDegZeroIso.inv.app L) :=
  chainHomotopyEquivalencesProp_of_comp_left
    (dgPathSimpAug_isChainHomotopyEquivalence (op ⦋0⦌) L)
    (by
      change chainHomotopyEquivalencesProp
        ((dgPathSimpDegZeroIso.hom.app L) ≫ (dgPathSimpDegZeroIso.inv.app L))
      rw [dgPathSimpDegZeroIso.hom_inv_id_app]
      exact chainHomotopyEquivalencesProp_isMultiplicative.id_mem L)

lemma dgPathOneFace1_isChainHomotopyEquivalence (L : ComplexCategory) :
    chainHomotopyEquivalencesProp (dgPathOneFace1.app L) :=
  chainHomotopyEquivalencesProp_isMultiplicative.comp_mem _ _
    (dgPathSimp_map_isChainHomotopyEquivalence (SimplexCategory.δ (1 : Fin 2)).op L)
    (dgPathSimpDegZeroIso_inv_isChainHomotopyEquivalence L)

lemma dgPathOneFace0_isChainHomotopyEquivalence (L : ComplexCategory) :
    chainHomotopyEquivalencesProp (dgPathOneFace0.app L) :=
  chainHomotopyEquivalencesProp_isMultiplicative.comp_mem _ _
    (dgPathSimp_map_isChainHomotopyEquivalence (SimplexCategory.δ (0 : Fin 2)).op L)
    (dgPathSimpDegZeroIso_inv_isChainHomotopyEquivalence L)

/-- Convert a chain homotopy `h : Homotopy f.hom g.hom` into a degree `-1` cochain in
`Cochain (underlyingComplex K) (underlyingComplex K') (-1)`. -/
def homotopyToNegOneCochain {K K' : ComplexCategory} {f g : K ⟶ K'}
    (h : Homotopy f.hom g.hom) :
    CochainComplex.HomComplex.Cochain (underlyingComplex K) (underlyingComplex K') (-(1 : ℕ) : ℤ) :=
  CochainComplex.HomComplex.Cochain.mk fun p q _ ↦ h.hom p q

/-- Lift a chain homotopy `h : Homotopy f.hom g.hom` to a morphism
`K ⟶ (dgPathSimp.obj (op ⦋1⦌)).obj K'` whose `d₁`-face is `g` and whose `d₀`-face is `f`. -/
def dgPathOneLiftOfHomotopy {K K' : ComplexCategory} {f g : K ⟶ K'}
    (h : Homotopy f.hom g.hom) :
    K ⟶ (dgPathSimp.obj (op ⦋1⦌)).obj K' :=
  (g ≫ (dgPathSimpAug (op ⦋1⦌)).app K' : K ⟶ (dgPathSimp.obj (op ⦋1⦌)).obj K') +
    ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
      ((Γ₀.splitting (dgPathChainComplex.obj K')).cofan (op ⦋1⦌)).inj
        (Splitting.IndexSet.mk (𝟙 (⦋1⦌ : SimplexCategory))) :
      K ⟶ (dgPathSimp.obj (op ⦋1⦌)).obj K')

lemma dgPathOneLiftOfHomotopy_comp_face1 {K K' : ComplexCategory} {f g : K ⟶ K'}
    (h : Homotopy f.hom g.hom) :
    dgPathOneLiftOfHomotopy h ≫ dgPathOneFace1.app K' = g := by
  let C := dgPathChainComplex.obj K'
  dsimp only [dgPathOneLiftOfHomotopy, dgPathOneFace1, NatTrans.comp_app]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc]
  have haug : (dgPathSimpAug (op ⦋1⦌)).app K' ≫
      (dgPathSimp.map (SimplexCategory.δ (1 : Fin 2)).op).app K' ≫
      dgPathSimpDegZeroIso.inv.app K' = 𝟙 K' := by
    rw [← Category.assoc, dgPathSimpAug_natural_simplex]
    exact dgPathSimpAug_comp_ret (op ⦋0⦌) K'
  let idIdx : Splitting.IndexSet (op ⦋1⦌) := Splitting.IndexSet.mk (𝟙 (⦋1⦌ : SimplexCategory))
  have hzero : ((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx ≫
      (dgPathSimp.map (SimplexCategory.δ (1 : Fin 2)).op).app K' = 0 := by
    change ((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx ≫
      (Γ₀.obj C).map (SimplexCategory.δ (1 : Fin 2)).op = 0
    rw [Γ₀.Obj.map_on_summand' C idIdx (SimplexCategory.δ (1 : Fin 2)).op]
    let m : ⦋0⦌ ⟶ idIdx.1.unop := (SimplexCategory.δ (1 : Fin 2)).op.unop ≫ idIdx.e
    have hm_eq : m = SimplexCategory.δ (1 : Fin 2) := Category.comp_id _
    have hlen : (image m).len = 0 := by
      rw [hm_eq]
      have hle : (image (SimplexCategory.δ (1 : Fin 2))).len ≤ (⦋0⦌ : SimplexCategory).len :=
        SimplexCategory.len_le_of_epi (factorThruImage (SimplexCategory.δ (1 : Fin 2)))
      have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      omega
    have hobj : image m = ⦋0⦌ := SimplexCategory.ext hlen
    have hι : image.ι m = eqToHom hobj ≫ SimplexCategory.δ (1 : Fin 2) := by
      have hcomp := image.fac m
      have hf : factorThruImage m = eqToHom hobj.symm := by
        apply SimplexCategory.Hom.ext; ext i
        have h1 := ((factorThruImage m).toOrderHom i).isLt
        have h2 := ((eqToHom hobj.symm).toOrderHom i).isLt
        omega
      rw [hf] at hcomp
      calc
        image.ι m = eqToHom hobj ≫ eqToHom hobj.symm ≫ image.ι m := by simp
        _ = eqToHom hobj ≫ m := by rw [hcomp]
        _ = eqToHom hobj ≫ SimplexCategory.δ (1 : Fin 2) := congrArg (eqToHom hobj ≫ ·) hm_eq
    have hmono : Γ₀.Obj.Termwise.mapMono C (image.ι m) = 0 := by
      have hgen : ∀ (n : SimplexCategory) (hn : n = ⦋0⦌) (i : n ⟶ ⦋1⦌) [Mono i]
          (hi : i = eqToHom hn ≫ SimplexCategory.δ (1 : Fin 2)),
          Γ₀.Obj.Termwise.mapMono C i = 0 := by
        rintro _ rfl i _ rfl
        simp only [eqToHom_refl, Category.id_comp]
        unfold Γ₀.Obj.Termwise.mapMono
        split_ifs with h1 h2
        · exfalso
          have := congrArg SimplexCategory.len h1
          norm_num at this
        · exfalso
          have h2eq : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by
            simpa using h2.eq_δ₀
          have hv := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) h2eq
          exact Fin.zero_ne_one hv
        · rfl
      exact hgen (image m) hobj (image.ι m) hι
    change Γ₀.Obj.Termwise.mapMono C (image.ι m) ≫ _ = 0
    rw [hmono, Limits.zero_comp]
  have hzero' : ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
      ((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx) ≫
      (dgPathSimp.map (SimplexCategory.δ (1 : Fin 2)).op).app K' ≫
      dgPathSimpDegZeroIso.inv.app K' = 0 := by
    rw [Category.assoc, ← Category.assoc (((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx),
      hzero, Limits.zero_comp, Limits.comp_zero]
  rw [haug, Category.comp_id]
  change g + (((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
      ((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx) ≫
      (dgPathSimp.map (SimplexCategory.δ (1 : Fin 2)).op).app K' ≫
      dgPathSimpDegZeroIso.inv.app K' : K ⟶ K') = g
  rw [hzero', add_zero]

lemma dgPathOneLiftOfHomotopy_comp_face0 {K K' : ComplexCategory} {f g : K ⟶ K'}
    (h : Homotopy f.hom g.hom) :
    dgPathOneLiftOfHomotopy h ≫ dgPathOneFace0.app K' = f := by
  let C := dgPathChainComplex.obj K'
  dsimp only [dgPathOneLiftOfHomotopy, dgPathOneFace0, NatTrans.comp_app]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc]
  have haug : (dgPathSimpAug (op ⦋1⦌)).app K' ≫
      (dgPathSimp.map (SimplexCategory.δ (0 : Fin 2)).op).app K' ≫
      dgPathSimpDegZeroIso.inv.app K' = 𝟙 K' := by
    rw [← Category.assoc, dgPathSimpAug_natural_simplex]
    exact dgPathSimpAug_comp_ret (op ⦋0⦌) K'
  let idIdx : Splitting.IndexSet (op ⦋1⦌) := Splitting.IndexSet.mk (𝟙 (⦋1⦌ : SimplexCategory))
  have hdiff : ((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx ≫
      (dgPathSimp.map (SimplexCategory.δ (0 : Fin 2)).op).app K' ≫
      dgPathSimpDegZeroIso.inv.app K' = dgPathChainComplexDiff K' 0 := by
    change (((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx ≫
      (Γ₀.obj C).map (SimplexCategory.δ (0 : Fin 2)).op) ≫
      dgPathSimpRet (op ⦋0⦌) K' = dgPathChainComplexDiff K' 0
    rw [Γ₀.Obj.map_on_summand' C idIdx (SimplexCategory.δ (0 : Fin 2)).op]
    let m := (SimplexCategory.δ (0 : Fin 2)) ≫ idIdx.e
    have hm_eq : m = SimplexCategory.δ (0 : Fin 2) := Category.comp_id _
    have hlen : (image m).len = 0 := by
      rw [hm_eq]
      have hle : (image (SimplexCategory.δ (0 : Fin 2))).len ≤ (⦋0⦌ : SimplexCategory).len :=
        SimplexCategory.len_le_of_epi (factorThruImage (SimplexCategory.δ (0 : Fin 2)))
      have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      omega
    have hobj : image m = ⦋0⦌ := SimplexCategory.ext hlen
    have hidx : Splitting.IndexSet.mk (factorThruImage m) = dgPathZeroIndex (op ⦋0⦌) := by
      have hA0 : ∀ A : Splitting.IndexSet (op ⦋0⦌), A = dgPathZeroIndex (op ⦋0⦌) := by
        intro A
        have : Epi A.2.1 := A.2.2
        have hAlen : A.1.unop.len = 0 := by
          have hle : A.1.unop.len ≤ (⦋0⦌ : SimplexCategory).len :=
            SimplexCategory.len_le_of_epi A.2.1
          have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
          omega
        have hAobj : A.1 = op ⦋0⦌ := Opposite.unop_injective (SimplexCategory.ext hAlen)
        cases A with
        | mk fst snd =>
            dsimp only at hAobj; subst hAobj
            dsimp [dgPathZeroIndex, Splitting.IndexSet.mk]
            congr 1; apply Subtype.ext; apply SimplexCategory.Hom.ext; ext i
            dsimp only
            have h1 := ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).toOrderHom i).isLt
            have h2 := (snd.1.toOrderHom i).isLt
            change ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).toOrderHom i).1 < 1 at h1
            change (snd.1.toOrderHom i).1 < 1 at h2
            omega
      exact hA0 _
    have hι : image.ι m = eqToHom hobj ≫ SimplexCategory.δ (0 : Fin 2) := by
      have hcomp := image.fac m
      have hf : factorThruImage m = eqToHom hobj.symm := by
        apply SimplexCategory.Hom.ext; ext i
        have h1 := ((factorThruImage m).toOrderHom i).isLt
        have h2 := ((eqToHom hobj.symm).toOrderHom i).isLt
        omega
      rw [hf] at hcomp
      calc
        image.ι m = eqToHom hobj ≫ eqToHom hobj.symm ≫ image.ι m := by simp
        _ = eqToHom hobj ≫ m := by rw [hcomp]
        _ = eqToHom hobj ≫ SimplexCategory.δ (0 : Fin 2) := congrArg (eqToHom hobj ≫ ·) hm_eq
    have hmap : Γ₀.Obj.Termwise.mapMono C (image.ι m) =
        C.d 1 0 ≫ eqToHom (congrArg (fun n : SimplexCategory ↦ C.X n.len) hobj.symm) := by
      have hgen : ∀ (n : SimplexCategory) (hn : n = ⦋0⦌) (i : n ⟶ ⦋1⦌) [Mono i]
          (hi : i = eqToHom hn ≫ SimplexCategory.δ (0 : Fin 2)),
          Γ₀.Obj.Termwise.mapMono C i =
            C.d 1 0 ≫ eqToHom (congrArg (fun k : SimplexCategory ↦ C.X k.len) hn.symm) := by
        rintro _ rfl i _ rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        unfold Γ₀.Obj.Termwise.mapMono
        split_ifs with h1 h2
        · exfalso
          have := congrArg SimplexCategory.len h1
          norm_num at this
        · rfl
        · exfalso
          exact h2 ⟨rfl, by decide⟩
      exact hgen (image m) hobj (image.ι m) hι
    rw [Category.assoc]
    change Γ₀.Obj.Termwise.mapMono C (image.ι m) ≫
      ((Γ₀.splitting C).cofan (op ⦋0⦌)).inj (Splitting.IndexSet.mk (factorThruImage m)) ≫
      dgPathSimpRet (op ⦋0⦌) K' = dgPathChainComplexDiff K' 0
    rw [hmap, Category.assoc]
    have hret : ∀ (B : Splitting.IndexSet (op ⦋0⦌)) (hB : B = dgPathZeroIndex (op ⦋0⦌))
        (h0 : ⦋0⦌ = B.1.unop),
        eqToHom (congrArg (fun k : SimplexCategory ↦ C.X k.len) h0) ≫
          ((Γ₀.splitting C).cofan (op ⦋0⦌)).inj B ≫ dgPathSimpRet (op ⦋0⦌) K' = 𝟙 K' := by
      rintro _ rfl h0
      simp only [eqToHom_refl, Category.id_comp]
      exact dgPathSimpAug_comp_ret (op ⦋0⦌) K'
    rw [hret (Splitting.IndexSet.mk (factorThruImage m)) hidx hobj.symm]
    change C.d 1 0 ≫ 𝟙 (C.X 0) = dgPathChainComplexDiff K' 0
    rw [Category.comp_id]
    dsimp [C, dgPathChainComplex]
    simp
  have hdiff' : ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
      ((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx) ≫
      (dgPathSimp.map (SimplexCategory.δ (0 : Fin 2)).op).app K' ≫
      dgPathSimpDegZeroIso.inv.app K' =
      (dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
        dgPathChainComplexDiff K' 0 := by
    rw [Category.assoc, hdiff]
  rw [haug, Category.comp_id]
  change g + (((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
      ((Γ₀.splitting C).cofan (op ⦋1⦌)).inj idIdx) ≫
      (dgPathSimp.map (SimplexCategory.δ (0 : Fin 2)).op).app K' ≫
      dgPathSimpDegZeroIso.inv.app K' : K ⟶ K') = f
  rw [hdiff']
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro p
  have hcomm := h.comm p
  have hdnext : dNext p h.hom = (underlyingComplex K).d p (p + 1) ≫ h.hom (p + 1) p := by
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel p (p + 1) by simp)]; rfl
  have hprevd : prevD p h.hom = h.hom p (p - 1) ≫ (underlyingComplex K').d (p - 1) p := by
    rw [prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (p - 1) p by simp)]; rfl
  have hsymm :
      ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h)).hom.f p =
      biprod.lift
        (h.hom p (p - ((1 : ℕ) : ℤ)))
        ((underlyingComplex K).d p (p + 1) ≫ h.hom (p + 1) (p + 1 - ((1 : ℕ) : ℤ))) := rfl
  have hterm :
      ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
        dgPathChainComplexDiff K' 0).hom.f p =
      ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h)).hom.f p ≫
        (biprod.fst ≫ (underlyingComplex K').d (p - ((1 : ℕ) : ℤ)) p +
          biprod.snd ≫ eqToHom (congrArg (underlyingComplex K').X (by push_cast; omega))) := rfl
  let δhom : K.obj.X p ⟶ K'.obj.X p :=
    ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h) ≫
      dgPathChainComplexDiff K' 0).hom.f p
  change g.hom.f p + δhom = f.hom.f p
  have hδ : δhom =
      ((dgDiscShiftHomEquiv K K' 1).symm (homotopyToNegOneCochain h)).hom.f p ≫
        (biprod.fst ≫ (underlyingComplex K').d (p - ((1 : ℕ) : ℤ)) p +
          biprod.snd ≫ eqToHom (congrArg (underlyingComplex K').X (by push_cast; omega))) := hterm
  rw [hδ, hsymm, Preadditive.comp_add]
  erw [biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  have ht1 : h.hom p (p - ((1 : ℕ) : ℤ)) ≫ (underlyingComplex K').d (p - ((1 : ℕ) : ℤ)) p =
      h.hom p (p - 1) ≫ (underlyingComplex K').d (p - 1) p := by
    change h.hom p (p - 1) ≫ (underlyingComplex K').d (p - 1) p = _
    rfl
  have ht2 : ∀ (q : ℤ) (hq : q = p),
      (underlyingComplex K).d p (p + 1) ≫ h.hom (p + 1) q ≫
        eqToHom (congrArg (underlyingComplex K').X hq) =
      (underlyingComplex K).d p (p + 1) ≫ h.hom (p + 1) p := by
    rintro _ rfl; simp
  rw [Category.assoc, ht1, ht2 (p + 1 - ((1 : ℕ) : ℤ)) (by push_cast; omega)]
  rw [hcomm, hdnext, hprevd]
  abel

/-- Edge marking on `nerve (Under K)` pulled back along `Under.forget K`. -/
def underCategoryEdgeMarking (K : ComplexCategory) :
    EdgeMarking (CategoryTheory.nerve (Under K)) :=
  pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking
    (CategoryTheory.nerveMap (Under.forget K))

lemma underCategoryEdgeMarking_of_hom {K : ComplexCategory} {X Y : Under K} (f : X ⟶ Y)
    (hf : chainHomotopyEquivalencesProp f.right) :
    (underCategoryEdgeMarking K).marked (CategoryTheory.nerve.edgeMk f).edge := by
  change chainHomotopyEquivalenceEdgeMarking.marked
    ((CategoryTheory.nerveMap (Under.forget K)).app (op ⦋1⦌) (CategoryTheory.nerve.edgeMk f).edge)
  rw [← relativeNerveEdgeMarking_chainHomotopy_eq]
  refine ⟨X.right, Y.right, f.right, hf, ?_⟩
  apply ComposableArrows.ext
  · intro i hi
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0; rfl
  · intro i; fin_cases i <;> rfl

lemma underMap_preservesMarking {K' K : ComplexCategory} (w : K' ⟶ K) :
    ∀ e : (CategoryTheory.nerve (Under K)) _⦋1⦌,
      (underCategoryEdgeMarking K).marked e →
        (underCategoryEdgeMarking K').marked
          ((CategoryTheory.nerveMap (Under.map w)).app (op ⦋1⦌) e) := by
  intro e he
  exact he

/-- Chain-homotopic morphisms `f, g : K' ⟶ K` induce `2`-isomorphic precomposition functors
on `relativeInternalHom (underCategoryEdgeMarking _) Q` via the 2-step zig-zag through
`dgPathSimp.obj (op ⦋1⦌)`. -/
noncomputable def underMap_relativeInternalHomPrecomp_twoIso_of_homotopy
    {K' K : ComplexCategory} {f g : K' ⟶ K} (h : Homotopy f.hom g.hom)
    (Q : SSet.QCat.{1}) :
    letI : Category
      (relativeInternalHomQCat (underCategoryEdgeMarking K') Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) ⟶
        relativeInternalHomQCat (underCategoryEdgeMarking K) Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _)) :=
      SSet.QCat.bicategory.homCategory _ _
    relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map f)) (underMap_preservesMarking f) Q ≅
      relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map g)) (underMap_preservesMarking g) Q := by
  letI : Category
    (relativeInternalHomQCat (underCategoryEdgeMarking K') Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _) ⟶
      relativeInternalHomQCat (underCategoryEdgeMarking K) Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _)) :=
    SSet.QCat.bicategory.homCategory _ _
  let P₁ : ComplexCategory ⥤ ComplexCategory := dgPathSimp.obj (op ⦋1⦌)
  let φ : K' ⟶ P₁.obj K := dgPathOneLiftOfHomotopy h
  let M : Under K ⥤ Under K' :=
    { obj := fun X ↦ Under.mk (φ ≫ P₁.map X.hom)
      map := fun {X Y} u ↦ Under.homMk (P₁.map u.right) (by
        dsimp only [Under.mk_hom]
        rw [Category.assoc, ← P₁.map_comp, Under.w u])
      map_id := fun X ↦ by
        apply Under.UnderMorphism.ext
        exact P₁.map_id X.right
      map_comp := fun {X Y Z} u v ↦ by
        apply Under.UnderMorphism.ext
        exact P₁.map_comp u.right v.right }
  have hM : ∀ e : (CategoryTheory.nerve (Under K)) _⦋1⦌,
      (underCategoryEdgeMarking K).marked e →
        (underCategoryEdgeMarking K').marked ((CategoryTheory.nerveMap M).app (op ⦋1⦌) e) := by
    intro e he
    dsimp only [underCategoryEdgeMarking, pullbackEdgeMarking] at he
    change chainHomotopyEquivalenceEdgeMarking.marked
      ((CategoryTheory.nerveMap (M ⋙ Under.forget K')).app (op ⦋1⦌) e)
    rw [← relativeNerveEdgeMarking_chainHomotopy_eq] at he ⊢
    rcases he with ⟨A, B, u, hu, hAe⟩
    refine ⟨P₁.obj A, P₁.obj B, P₁.map u,
      dgPathSimp_obj_preserves_chainHomotopyEquivalences (op ⦋1⦌) hu, ?_⟩
    have hcomp : ((CategoryTheory.nerveMap (M ⋙ Under.forget K')).app (op ⦋1⦌) e) =
        (CategoryTheory.nerveMap P₁).app (op ⦋1⦌)
          ((CategoryTheory.nerveMap (Under.forget K)).app (op ⦋1⦌) e) := rfl
    rw [hcomp, hAe]
    apply ComposableArrows.ext
    · intro i hi
      have hi0 : i = 0 := by change i < 1 at hi; omega
      subst hi0; rfl
    · intro i; fin_cases i <;> rfl
  let η₀ : M ⟶ Under.map f :=
    { app := fun X ↦ Under.homMk (dgPathOneFace0.app X.right) (by
        change (φ ≫ P₁.map X.hom) ≫ dgPathOneFace0.app X.right = f ≫ X.hom
        rw [Category.assoc, dgPathOneFace0.naturality X.hom]
        change φ ≫ dgPathOneFace0.app K ≫ X.hom = f ≫ X.hom
        rw [← Category.assoc, dgPathOneLiftOfHomotopy_comp_face0 h])
      naturality := fun X Y u ↦ by
        apply Under.UnderMorphism.ext
        exact dgPathOneFace0.naturality u.right }
  let η₁ : M ⟶ Under.map g :=
    { app := fun X ↦ Under.homMk (dgPathOneFace1.app X.right) (by
        change (φ ≫ P₁.map X.hom) ≫ dgPathOneFace1.app X.right = g ≫ X.hom
        rw [Category.assoc, dgPathOneFace1.naturality X.hom]
        change φ ≫ dgPathOneFace1.app K ≫ X.hom = g ≫ X.hom
        rw [← Category.assoc, dgPathOneLiftOfHomotopy_comp_face1 h])
      naturality := fun X Y u ↦ by
        apply Under.UnderMorphism.ext
        exact dgPathOneFace1.naturality u.right }
  have iso0 := relativeInternalHomPrecomp_twoIso_of_natTrans η₀ hM (underMap_preservesMarking f)
    (fun X ↦ underCategoryEdgeMarking_of_hom (η₀.app X)
      (dgPathOneFace0_isChainHomotopyEquivalence X.right)) Q
  have iso1 := relativeInternalHomPrecomp_twoIso_of_natTrans η₁ hM (underMap_preservesMarking g)
    (fun X ↦ underCategoryEdgeMarking_of_hom (η₁.app X)
      (dgPathOneFace1_isChainHomotopyEquivalence X.right)) Q
  exact iso0.symm ≪≫ iso1

/-- Any chain homotopy equivalence `w : K' ⟶ K` in `ComplexCategory` induces a bicategorical
equivalence on `W`-inverting functor quasicategories out of `nerve (Under _)`. -/
theorem underMap_relativeInternalHomPrecomp_isBicategoricalEquivalence
    {K' K : ComplexCategory} {w : K' ⟶ K} (hw : chainHomotopyEquivalencesProp w)
    (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map w)) (underMap_preservesMarking w) Q) := by
  obtain ⟨e, he⟩ := hw
  let v : K ⟶ K' := ObjectProperty.homMk e.inv
  let idK' : K' ⟶ K' := 𝟙 K'
  let idK : K ⟶ K := 𝟙 K
  have he' : e.hom = w.hom := he
  have hwv : Homotopy (w ≫ v).hom idK'.hom := by
    change Homotopy (w.hom ≫ e.inv) (𝟙 (underlyingComplex K'))
    rw [← he']; exact e.homotopyHomInvId
  have hvw : Homotopy (v ≫ w).hom idK.hom := by
    change Homotopy (e.inv ≫ w.hom) (𝟙 (underlyingComplex K))
    rw [← he']; exact e.homotopyInvHomId
  let FK' : SSet.QCat.{1} :=
    relativeInternalHomQCat (underCategoryEdgeMarking K') Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _)
  let FK : SSet.QCat.{1} :=
    relativeInternalHomQCat (underCategoryEdgeMarking K) Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property _)
  let FW : FK' ⟶ FK := relativeInternalHomPrecompQCatOfMarking
    (CategoryTheory.nerveMap (Under.map w)) (underMap_preservesMarking w) Q
  let FV : FK ⟶ FK' := relativeInternalHomPrecompQCatOfMarking
    (CategoryTheory.nerveMap (Under.map v)) (underMap_preservesMarking v) Q
  let _ : Category (FK' ⟶ FK') := SSet.QCat.bicategory.homCategory FK' FK'
  let _ : Category (FK ⟶ FK) := SSet.QCat.bicategory.homCategory FK FK
  have hcomp_wv :
      relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map (w ≫ v))) (underMap_preservesMarking (w ≫ v)) Q =
      FW ≫ FV := by
    have hmap : CategoryTheory.nerveMap (Under.map (w ≫ v)) =
        CategoryTheory.nerveMap (Under.map v) ≫ CategoryTheory.nerveMap (Under.map w) := by
      have hfunc : Under.map (w ≫ v) = Under.map v ⋙ Under.map w := by
        refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y u ↦ ?_)
        · rcases X with ⟨⟨⟩, r, h⟩
          dsimp only [Under.map, Comma.mapLeft, Functor.comp_obj, Functor.id_obj]
          congr 1
        · apply Under.UnderMorphism.ext; simp [Under.map]
      rw [hfunc]
      rfl
    dsimp only [FW, FV]
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    congr 1
  have hcomp_vw :
      relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map (v ≫ w))) (underMap_preservesMarking (v ≫ w)) Q =
      FV ≫ FW := by
    have hmap : CategoryTheory.nerveMap (Under.map (v ≫ w)) =
        CategoryTheory.nerveMap (Under.map w) ≫ CategoryTheory.nerveMap (Under.map v) := by
      have hfunc : Under.map (v ≫ w) = Under.map w ⋙ Under.map v := by
        refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y u ↦ ?_)
        · rcases X with ⟨⟨⟩, r, h⟩
          dsimp only [Under.map, Comma.mapLeft, Functor.comp_obj, Functor.id_obj]
          congr 1
        · apply Under.UnderMorphism.ext; simp [Under.map]
      rw [hfunc]
      rfl
    dsimp only [FW, FV]
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    congr 1
  have hid_K' :
      relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map (𝟙 K'))) (underMap_preservesMarking (𝟙 K')) Q = 𝟙 _ := by
    have hmap : CategoryTheory.nerveMap (Under.map (𝟙 K')) = 𝟙 (CategoryTheory.nerve (Under K')) := by
      have hfunc : Under.map (𝟙 K') = 𝟭 (Under K') := by
        refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y u ↦ ?_)
        · rcases X with ⟨⟨⟩, r, h⟩
          dsimp only [Under.map, Comma.mapLeft, Functor.id_obj]
          congr 1
        · apply Under.UnderMorphism.ext; simp [Under.map]
      rw [hfunc]
      rfl
    rw [← relativeInternalHomPrecompQCatOfMarking_id (underCategoryEdgeMarking K') Q]
    congr 1
  have hid_K :
      relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map (𝟙 K))) (underMap_preservesMarking (𝟙 K)) Q = 𝟙 _ := by
    have hmap : CategoryTheory.nerveMap (Under.map (𝟙 K)) = 𝟙 (CategoryTheory.nerve (Under K)) := by
      have hfunc : Under.map (𝟙 K) = 𝟭 (Under K) := by
        refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y u ↦ ?_)
        · rcases X with ⟨⟨⟩, r, h⟩
          dsimp only [Under.map, Comma.mapLeft, Functor.id_obj]
          congr 1
        · apply Under.UnderMorphism.ext; simp [Under.map]
      rw [hfunc]
      rfl
    rw [← relativeInternalHomPrecompQCatOfMarking_id (underCategoryEdgeMarking K) Q]
    congr 1
  refine isBicategoricalEquivalence_of_twoIsos FW FV ?_ ?_
  · exact (eqToIso hid_K'.symm) ≪≫
      (underMap_relativeInternalHomPrecomp_twoIso_of_homotopy hwv Q).symm ≪≫
      (eqToIso hcomp_wv)
  · exact (eqToIso hcomp_vw.symm) ≪≫
      (underMap_relativeInternalHomPrecomp_twoIso_of_homotopy hvw Q) ≪≫
      (eqToIso hid_K)

end UnderCategoryChainHomotopyInvariance

/-! ## Section 4: Left adjoint `dgCylSimpObj` to `dgPathSimp.obj Δ` and Theorem D1 -/

section DGPathLevelwiseUnderSliceEquivalence

open MetrizableBoundedComplexes
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialObject

private noncomputable instance : HasFiniteBiproducts ComplexCategory :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

private lemma isZero_biprod_of' {X Y : MetrizableLCA.{0}}
    (hX : IsZero X) (hY : IsZero Y) : IsZero (X ⊞ Y) := by
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · rw [Category.id_comp, Limits.zero_comp]; exact hX.eq_of_tgt _ _
  · rw [Category.id_comp, Limits.zero_comp]; exact hY.eq_of_tgt _ _

/-- The shifted cylinder (contractible left-adjoint) cochain complex: in degree `q`,
`(dgCylShiftCochain K k)^q = K^{q + k} ⊞ K^{q + k - 1}` with differential
`d q (q + 1) = biprod.fst ≫ eqToHom _ ≫ biprod.inr`. -/
def dgCylShiftCochain (K : CochainComplex MetrizableLCA.{0} ℤ) (k : ℕ) :
    CochainComplex MetrizableLCA.{0} ℤ where
  X q := K.X (q + (k : ℤ)) ⊞ K.X (q + (k : ℤ) - 1)
  d p q :=
    if h : p + 1 = q then
      biprod.fst ≫
        eqToHom (congrArg K.X (show p + (k : ℤ) = q + (k : ℤ) - 1 by omega)) ≫
        biprod.inr
    else
      0
  shape p q h := by
    have hne : p + 1 ≠ q := h
    simp [hne]
  d_comp_d' p q r hpq hqr := by
    have hpq' : p + 1 = q := hpq
    have hqr' : q + 1 = r := hqr
    simp [hpq', hqr', Category.assoc]

lemma dgCylShiftCochain_d_succ (K : CochainComplex MetrizableLCA.{0} ℤ) (k : ℕ) (q : ℤ) :
    (dgCylShiftCochain K k).d q (q + 1) =
      biprod.fst ≫
        eqToHom (congrArg K.X (show q + (k : ℤ) = q + 1 + (k : ℤ) - 1 by omega)) ≫
        biprod.inr := by
  simp [dgCylShiftCochain]

/-- `dgCylShiftCochain` preserves boundedness of cochain complexes. -/
theorem dgCylShiftCochain_bounded (K : ComplexCategory) (k : ℕ) :
    boundedCochainComplex MetrizableLCA.{0} (dgCylShiftCochain (underlyingComplex K) k) := by
  obtain ⟨a, b, ha, hb⟩ := K.property
  refine ⟨a - (k : ℤ), b - (k : ℤ) + 1, ⟨fun q hq ↦ ?_⟩, ⟨fun q hq ↦ ?_⟩⟩
  · simp only [ComplexShape.embeddingUpIntGE_f] at hq
    have hq' : q < a - (k : ℤ) := by
      by_contra h
      exact hq (q - (a - (k : ℤ))).toNat (by omega)
    have h1 : IsZero ((underlyingComplex K).X (q + (k : ℤ))) :=
      ha.isZero (q + (k : ℤ)) (by simp only [ComplexShape.embeddingUpIntGE_f]; intro i; omega)
    have h2 : IsZero ((underlyingComplex K).X (q + (k : ℤ) - 1)) :=
      ha.isZero (q + (k : ℤ) - 1) (by simp only [ComplexShape.embeddingUpIntGE_f]; intro i; omega)
    exact isZero_biprod_of' h1 h2
  · simp only [ComplexShape.embeddingUpIntLE_f] at hq
    have hq' : b - (k : ℤ) + 1 < q := by
      by_contra h
      exact hq ((b - (k : ℤ) + 1) - q).toNat (by omega)
    have h1 : IsZero ((underlyingComplex K).X (q + (k : ℤ))) :=
      hb.isZero (q + (k : ℤ)) (by simp only [ComplexShape.embeddingUpIntLE_f]; intro i; omega)
    have h2 : IsZero ((underlyingComplex K).X (q + (k : ℤ) - 1)) :=
      hb.isZero (q + (k : ℤ) - 1) (by simp only [ComplexShape.embeddingUpIntLE_f]; intro i; omega)
    exact isZero_biprod_of' h1 h2

/-- The shifted cylinder complex in `ComplexCategory`, left adjoint to `dgDiscShift _ k`. -/
def dgCylShift (K : ComplexCategory) (k : ℕ) : ComplexCategory :=
  ⟨dgCylShiftCochain (underlyingComplex K) k, dgCylShiftCochain_bounded K k⟩

/-- `dgCylShift K k` is chain-homotopy contractible (`𝟙 ~ 0`). -/
def dgCylShiftContractingHomotopy (K : ComplexCategory) (k : ℕ) :
    Homotopy (𝟙 (underlyingComplex (dgCylShift K k))) 0 where
  hom q p :=
    if h : p + 1 = q then
      biprod.snd ≫
        eqToHom (congrArg (underlyingComplex K).X
          (show q + (k : ℤ) - 1 = p + (k : ℤ) by omega)) ≫
        biprod.inl
    else
      0
  zero q p h := by
    have hne : p + 1 ≠ q := h
    simp [hne]
  comm q := by
    let h : ∀ q' p', (dgCylShiftCochain (underlyingComplex K) k).X q' ⟶
        (dgCylShiftCochain (underlyingComplex K) k).X p' := fun q' p' ↦
        if h : p' + 1 = q' then
          biprod.snd ≫
            eqToHom (congrArg (underlyingComplex K).X
              (show q' + (k : ℤ) - 1 = p' + (k : ℤ) by omega)) ≫
            biprod.inl
        else 0
    have hd_succ : dNext q h =
        (dgCylShiftCochain (underlyingComplex K) k).d q (q + 1) ≫
          (biprod.snd ≫
            eqToHom (congrArg (underlyingComplex K).X
              (show q + 1 + (k : ℤ) - 1 = q + (k : ℤ) by omega)) ≫
            (biprod.inl : (underlyingComplex K).X (q + (k : ℤ)) ⟶
              (dgCylShiftCochain (underlyingComplex K) k).X q)) := by
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel q (q + 1) by simp)]
      simp [h]
    have hd_prev : prevD q h =
        (biprod.snd ≫
          eqToHom (congrArg (underlyingComplex K).X
            (show q + (k : ℤ) - 1 = q - 1 + (k : ℤ) by omega)) ≫
          (biprod.inl : (underlyingComplex K).X (q - 1 + (k : ℤ)) ⟶
            (dgCylShiftCochain (underlyingComplex K) k).X (q - 1))) ≫
        (dgCylShiftCochain (underlyingComplex K) k).d (q - 1) q := by
      rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (q - 1) q by simp)]
      simp [h, show q - 1 + 1 = q by omega]
    change 𝟙 ((dgCylShiftCochain (underlyingComplex K) k).X q) = dNext q h + prevD q h + 0
    simp only [add_zero, hd_succ, hd_prev]
    rw [dgCylShiftCochain_d_succ,
      show (dgCylShiftCochain (underlyingComplex K) k).d (q - 1) q =
        biprod.fst ≫
          eqToHom (congrArg (underlyingComplex K).X
            (show q - 1 + (k : ℤ) = q + (k : ℤ) - 1 by omega)) ≫
          biprod.inr by simp [dgCylShiftCochain, show q - 1 + 1 = q by omega]]
    simp only [Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst_assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (biprod.total (X := (underlyingComplex K).X (q + (k : ℤ)))
      (Y := (underlyingComplex K).X (q + (k : ℤ) - 1))).symm

/-- Universal property of `dgCylShift`: morphisms `dgCylShift K k ⟶ L` are in bijection
with degree `-k` cochains `Cochain (underlyingComplex K) (underlyingComplex L) (-k)`. -/
def dgCylShiftHomCochainEquiv (K L : ComplexCategory) (k : ℕ) :
    (dgCylShift K k ⟶ L) ≃
      CochainComplex.HomComplex.Cochain (underlyingComplex K) (underlyingComplex L) (-(k : ℤ)) where
  toFun f :=
    CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
      eqToHom (congrArg (underlyingComplex K).X (show p = q + (k : ℤ) by omega)) ≫
        biprod.inl ≫ f.hom.f q
  invFun c :=
    ObjectProperty.homMk
      { f := fun q ↦
          biprod.desc
            (c.v (q + (k : ℤ)) q (by omega))
            (c.v (q + (k : ℤ) - 1) (q - 1) (by omega) ≫ (underlyingComplex L).d (q - 1) q)
        comm' := fun p q hpq ↦ by
          have hpq' : p + 1 = q := hpq
          subst hpq'
          change _ ≫ (underlyingComplex L).d p (p + 1) =
            (dgCylShiftCochain (underlyingComplex K) k).d p (p + 1) ≫ _
          rw [dgCylShiftCochain_d_succ]
          apply biprod.hom_ext'
          · simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_desc, biprod.inl_desc_assoc]
            have hidx : ∀ (r s : ℤ) (hr : p + (k : ℤ) = r) (hs : p = s) (hr' : r + (-(k : ℤ)) = s),
                eqToHom (congrArg (underlyingComplex K).X hr) ≫ c.v r s hr' ≫
                  (underlyingComplex L).d s (p + 1) =
                c.v (p + (k : ℤ)) p (by omega) ≫ (underlyingComplex L).d p (p + 1) := by
              rintro _ _ rfl rfl hr'; simp
            exact (hidx (p + 1 + (k : ℤ) - 1) (p + 1 - 1) (by omega) (by omega) (by omega)).symm
          · simp only [Category.assoc, biprod.inr_fst_assoc, Limits.zero_comp,
              biprod.inr_desc_assoc, HomologicalComplex.d_comp_d, Limits.comp_zero] }
  left_inv f := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro q
    apply biprod.hom_ext'
    · simp
    · have hcomm := f.hom.comm (q - 1) q
      change f.hom.f (q - 1) ≫ (underlyingComplex L).d (q - 1) q =
        (dgCylShiftCochain (underlyingComplex K) k).d (q - 1) q ≫ f.hom.f q at hcomm
      have hd : (dgCylShiftCochain (underlyingComplex K) k).d (q - 1) q =
          biprod.fst ≫
            eqToHom (congrArg (underlyingComplex K).X
              (show q - 1 + (k : ℤ) = q + (k : ℤ) - 1 by omega)) ≫
            biprod.inr := by simp [dgCylShiftCochain, show q - 1 + 1 = q by omega]
      rw [hd] at hcomm
      have hinl := congrArg (biprod.inl ≫ ·) hcomm
      simp only [Category.assoc, biprod.inl_fst_assoc] at hinl
      have hshift : ∀ (r : ℤ) (hr : q + (k : ℤ) - 1 = r),
          eqToHom (congrArg (underlyingComplex K).X hr) ≫
            eqToHom (congrArg (underlyingComplex K).X hr.symm) ≫
            biprod.inr ≫ f.hom.f q =
          biprod.inr ≫ f.hom.f q := by
        rintro _ rfl; simp
      erw [biprod.inr_desc]
      simp only [CochainComplex.HomComplex.Cochain.mk_v, Category.assoc]
      calc
        eqToHom (congrArg (underlyingComplex K).X
            (show q + (k : ℤ) - 1 = q - 1 + (k : ℤ) by omega)) ≫
            biprod.inl ≫ f.hom.f (q - 1) ≫ (underlyingComplex L).d (q - 1) q
          = eqToHom (congrArg (underlyingComplex K).X
              (show q + (k : ℤ) - 1 = q - 1 + (k : ℤ) by omega)) ≫
            eqToHom (congrArg (underlyingComplex K).X
              (show q - 1 + (k : ℤ) = q + (k : ℤ) - 1 by omega)) ≫
            biprod.inr ≫ f.hom.f q := by rw [hinl]
        _ = biprod.inr ≫ f.hom.f q := hshift (q - 1 + (k : ℤ)) (by omega)
  right_inv c := by
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    have hp : p = q + (k : ℤ) := by omega
    subst hp
    simp

/-- Adjunction bijection `(dgCylShift K k ⟶ L) ≃ (K ⟶ dgDiscShift L k)`. -/
def dgCylShiftHomEquiv (K L : ComplexCategory) (k : ℕ) :
    (dgCylShift K k ⟶ L) ≃ (K ⟶ dgDiscShift L k) :=
  (dgCylShiftHomCochainEquiv K L k).trans (dgDiscShiftHomEquiv K L k).toEquiv.symm

lemma dgCylShiftHomEquiv_natural_right {K L₁ L₂ : ComplexCategory} (k : ℕ)
    (f : dgCylShift K k ⟶ L₁) (g : L₁ ⟶ L₂) :
    dgCylShiftHomEquiv K L₂ k (f ≫ g) =
      dgCylShiftHomEquiv K L₁ k f ≫ dgDiscShiftMap g k := by
  apply (dgDiscShiftHomEquiv K L₂ k).injective
  dsimp only [dgCylShiftHomEquiv, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  change (dgDiscShiftHomEquiv K L₂ k)
      ((dgDiscShiftHomEquiv K L₂ k).symm (dgCylShiftHomCochainEquiv K L₂ k (f ≫ g))) =
    (dgDiscShiftHomEquiv K L₂ k)
      ((dgDiscShiftHomEquiv K L₁ k).symm (dgCylShiftHomCochainEquiv K L₁ k f) ≫
        dgDiscShiftMap g k)
  rw [AddEquiv.apply_symm_apply]
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  have hq : p - (k : ℤ) = q := by omega
  subst hq
  change eqToHom _ ≫ biprod.inl ≫ f.hom.f (p - (k : ℤ)) ≫ g.hom.f (p - (k : ℤ)) =
    ((dgDiscShiftHomEquiv K L₁ k).symm (dgCylShiftHomCochainEquiv K L₁ k f)).hom.f p ≫
      biprod.map (g.hom.f (p - (k : ℤ))) (g.hom.f (p + 1 - (k : ℤ))) ≫
      biprod.fst ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.comp_id, biprod.map_fst]
  change eqToHom _ ≫ biprod.inl ≫ f.hom.f (p - (k : ℤ)) ≫ g.hom.f (p - (k : ℤ)) =
    biprod.lift
      (eqToHom _ ≫ biprod.inl ≫ f.hom.f (p - (k : ℤ)))
      ((underlyingComplex K).d p (p + 1) ≫ eqToHom _ ≫ biprod.inl ≫ f.hom.f (p + 1 - (k : ℤ))) ≫
      biprod.fst ≫ g.hom.f (p - (k : ℤ))
  simp only [biprod.lift_fst_assoc, Category.assoc]

/-- Degree-`n` left-adjoint object: `K` in degree `0` and `dgCylShift K (k + 1)` in degree
`k + 1`. -/
def dgCylPathObj (K : ComplexCategory) : ℕ → ComplexCategory
  | 0 => K
  | k + 1 => dgCylShift K (k + 1)

/-- Summand of `dgCylSimpObj Δ K` indexed by `A : Splitting.IndexSet Δ`. -/
def dgCylSimpTerm (K : ComplexCategory) {Δ : SimplexCategoryᵒᵖ} (A : Splitting.IndexSet Δ) :
    ComplexCategory :=
  dgCylPathObj K A.1.unop.len

/-- Left adjoint object `dgCylSimpObj Δ K` to `dgPathSimp.obj Δ` at `K`, defined as the finite
biproduct of `dgCylSimpTerm K A` over `A : Splitting.IndexSet Δ`. -/
noncomputable def dgCylSimpObj (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) : ComplexCategory :=
  ⨁ fun A : Splitting.IndexSet Δ ↦ dgCylSimpTerm K A

/-- Canonical augmentation `dgCylSimpObj Δ K ⟶ K` projecting onto the degree-`0` summand. -/
noncomputable def dgCylSimpAug (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    dgCylSimpObj Δ K ⟶ K :=
  biproduct.π (dgCylSimpTerm K) (dgPathZeroIndex Δ) ≫
    eqToHom (rfl : dgCylSimpTerm K (dgPathZeroIndex Δ) = K)

/-- Canonical section `K ⟶ dgCylSimpObj Δ K` including into the degree-`0` summand. -/
noncomputable def dgCylSimpIncl (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    K ⟶ dgCylSimpObj Δ K :=
  eqToHom (rfl : K = dgCylSimpTerm K (dgPathZeroIndex Δ)) ≫
    biproduct.ι (dgCylSimpTerm K) (dgPathZeroIndex Δ)

lemma dgCylSimpIncl_comp_aug (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    dgCylSimpIncl Δ K ≫ dgCylSimpAug Δ K = 𝟙 K := by
  dsimp only [dgCylSimpIncl, dgCylSimpAug]
  rw [Category.assoc, biproduct.ι_π_self_assoc]
  simp only [eqToHom_refl]; rfl

private lemma dgPathZeroIndex_eq_of_len_zero' {Δ : SimplexCategoryᵒᵖ}
    (A : Splitting.IndexSet Δ) (hA : A.1.unop.len = 0) :
    A = dgPathZeroIndex Δ := by
  have hobj : A.1 = op ⦋0⦌ := Opposite.unop_injective (SimplexCategory.ext hA)
  cases A with
  | mk fst snd =>
      dsimp only at hobj; subst hobj
      dsimp [dgPathZeroIndex, Splitting.IndexSet.mk]
      congr 1; apply Subtype.ext; apply SimplexCategory.Hom.ext; ext i
      dsimp only
      have h1 := ((SimplexCategory.const Δ.unop ⦋0⦌ 0).toOrderHom i).isLt
      have h2 := (snd.1.toOrderHom i).isLt
      change ((SimplexCategory.const Δ.unop ⦋0⦌ 0).toOrderHom i).1 < 1 at h1
      change (snd.1.toOrderHom i).1 < 1 at h2
      omega

private noncomputable def homotopyFinsetSum {ι : Type*}
    {C D : CochainComplex MetrizableLCA ℤ}
    (s : Finset ι) (f g : ι → (C ⟶ D)) (h : ∀ i, Homotopy (f i) (g i)) :
    Homotopy (∑ i ∈ s, f i) (∑ i ∈ s, g i) where
  hom i j := ∑ k ∈ s, (h k).hom i j
  zero i j hij := by
    simp [fun k ↦ (h k).zero i j hij]
  comm i := by
    have hd : dNext i (fun i' j' ↦ ∑ k ∈ s, (h k).hom i' j') =
        ∑ k ∈ s, dNext i (h k).hom := by
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp)]
      simp_rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp), Preadditive.comp_sum]
    have hp : prevD i (fun i' j' ↦ ∑ k ∈ s, (h k).hom i' j') =
        ∑ k ∈ s, prevD i (h k).hom := by
      rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
      simp_rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp), Preadditive.sum_comp]
    have hsum_f : ∀ (t : Finset ι) (u : ι → (C ⟶ D)), (∑ k ∈ t, u k).f i = ∑ k ∈ t, (u k).f i := by
      intro t u; classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_f s f, hsum_f s g, hd, hp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ (h k).comm i

/-- The augmentation `dgCylSimpAug Δ K : dgCylSimpObj Δ K ⟶ K` is a chain homotopy
equivalence for every `Δ : SimplexCategoryᵒᵖ` and `K : ComplexCategory`. -/
theorem dgCylSimpAug_isChainHomotopyEquivalence (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    chainHomotopyEquivalencesProp (dgCylSimpAug Δ K) := by
  classical
  let ehom : underlyingComplex (dgCylSimpObj Δ K) ⟶ underlyingComplex K :=
    (dgCylSimpAug Δ K).hom
  let einv : underlyingComplex K ⟶ underlyingComplex (dgCylSimpObj Δ K) :=
    (dgCylSimpIncl Δ K).hom
  have hInvHom : einv ≫ ehom = 𝟙 (underlyingComplex K) := by
    change (dgCylSimpIncl Δ K ≫ dgCylSimpAug Δ K).hom = (𝟙 K : K ⟶ K).hom
    rw [dgCylSimpIncl_comp_aug]
  have hterm_homotopy : ∀ (A : Splitting.IndexSet Δ), A ≠ dgPathZeroIndex Δ →
      Homotopy (𝟙 (underlyingComplex (dgCylSimpTerm K A))) 0 := by
    intro A hne
    have hlen : A.1.unop.len ≠ 0 := fun h0 ↦ hne (dgPathZeroIndex_eq_of_len_zero' A h0)
    cases hk : A.1.unop.len with
    | zero => exact (hlen hk).elim
    | succ k =>
        have hEq : dgCylSimpTerm K A = dgCylShift K (k + 1) := by
          dsimp only [dgCylSimpTerm]; rw [hk]; rfl
        exact hEq ▸ dgCylShiftContractingHomotopy K (k + 1)
  have hHomInv : Homotopy (ehom ≫ einv) (𝟙 (underlyingComplex (dgCylSimpObj Δ K))) := by
    let hterm : ∀ A : Splitting.IndexSet Δ,
        Homotopy
          (((biproduct.π (dgCylSimpTerm K) A ≫ biproduct.ι (dgCylSimpTerm K) A :
            dgCylSimpObj Δ K ⟶ dgCylSimpObj Δ K)).hom)
          (if A = dgPathZeroIndex Δ then ehom ≫ einv else 0) := fun A ↦ by
      by_cases hA : A = dgPathZeroIndex Δ
      · subst hA
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        have heq : (biproduct.π (dgCylSimpTerm K) (dgPathZeroIndex Δ) ≫
              biproduct.ι (dgCylSimpTerm K) (dgPathZeroIndex Δ)).hom = ehom ≫ einv := by
          change (biproduct.π (dgCylSimpTerm K) (dgPathZeroIndex Δ) ≫
              biproduct.ι (dgCylSimpTerm K) (dgPathZeroIndex Δ)).hom =
            (dgCylSimpAug Δ K ≫ dgCylSimpIncl Δ K).hom
          dsimp only [dgCylSimpAug, dgCylSimpIncl]
          simp only [Category.assoc, eqToHom_refl, Category.id_comp]
        exact Homotopy.ofEq heq
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hA h).elim)]
        have h0 := hterm_homotopy A hA
        have h1 := (h0.compLeft (biproduct.π (dgCylSimpTerm K) A).hom).compRight
          (biproduct.ι (dgCylSimpTerm K) A).hom
        have h2 : Homotopy ((biproduct.π (dgCylSimpTerm K) A).hom ≫
            (biproduct.ι (dgCylSimpTerm K) A).hom) 0 := by
          simpa only [Category.comp_id, Limits.comp_zero, Limits.zero_comp] using h1
        exact h2
    have hsum : Homotopy
        (∑ A : Splitting.IndexSet Δ,
          (((biproduct.π (dgCylSimpTerm K) A ≫ biproduct.ι (dgCylSimpTerm K) A :
            dgCylSimpObj Δ K ⟶ dgCylSimpObj Δ K)).hom))
        (∑ A : Splitting.IndexSet Δ, if A = dgPathZeroIndex Δ then ehom ≫ einv else 0) :=
      homotopyFinsetSum Finset.univ _ _ hterm
    have hlhs : ∑ A : Splitting.IndexSet Δ,
        (((biproduct.π (dgCylSimpTerm K) A ≫ biproduct.ι (dgCylSimpTerm K) A :
          dgCylSimpObj Δ K ⟶ dgCylSimpObj Δ K)).hom) =
        𝟙 (underlyingComplex (dgCylSimpObj Δ K)) := by
      change ∑ A : Splitting.IndexSet Δ,
          (BoundedComplexCategory.ι MetrizableLCA.{0}).map
            (biproduct.π (dgCylSimpTerm K) A ≫ biproduct.ι (dgCylSimpTerm K) A) =
        (BoundedComplexCategory.ι MetrizableLCA.{0}).map (𝟙 (dgCylSimpObj Δ K))
      rw [← Functor.map_sum, biproduct.total]; rfl
    have hrhs : ∑ A : Splitting.IndexSet Δ,
        (if A = dgPathZeroIndex Δ then ehom ≫ einv else 0) = ehom ≫ einv := by
      simp
    rw [hlhs, hrhs] at hsum
    exact hsum.symm
  exact ⟨{ hom := ehom
           inv := einv
           homotopyHomInvId := hHomInv
           homotopyInvHomId := Homotopy.ofEq hInvHom }, rfl⟩

/-- Degree-`n` adjunction bijection `(dgCylPathObj K n ⟶ L) ≃ (K ⟶ dgPathChainComplexObj L n)`. -/
def dgCylPathObjHomEquiv (K L : ComplexCategory) :
    ∀ n : ℕ, (dgCylPathObj K n ⟶ L) ≃ (K ⟶ dgPathChainComplexObj L n)
  | 0 => Equiv.refl (K ⟶ L)
  | k + 1 => dgCylShiftHomEquiv K L (k + 1)

lemma dgCylPathObjHomEquiv_natural_right {K L₁ L₂ : ComplexCategory} :
    ∀ (n : ℕ) (f : dgCylPathObj K n ⟶ L₁) (g : L₁ ⟶ L₂),
      dgCylPathObjHomEquiv K L₂ n (f ≫ g) =
        dgCylPathObjHomEquiv K L₁ n f ≫ dgPathChainComplexObjMap g n
  | 0, _, _ => rfl
  | k + 1, f, g => dgCylShiftHomEquiv_natural_right (k + 1) f g

/-- Summand-wise adjunction bijection `(dgCylSimpTerm K A ⟶ L) ≃ (K ⟶ (dgPathChainComplex.obj L).X A.1.unop.len)`. -/
def dgCylSimpTermHomEquiv (K L : ComplexCategory) {Δ : SimplexCategoryᵒᵖ}
    (A : Splitting.IndexSet Δ) :
    (dgCylSimpTerm K A ⟶ L) ≃ (K ⟶ (dgPathChainComplex.obj L).X A.1.unop.len) :=
  dgCylPathObjHomEquiv K L A.1.unop.len

lemma dgCylSimpTermHomEquiv_natural_right {K L₁ L₂ : ComplexCategory} {Δ : SimplexCategoryᵒᵖ}
    (A : Splitting.IndexSet Δ) (f : dgCylSimpTerm K A ⟶ L₁) (g : L₁ ⟶ L₂) :
    dgCylSimpTermHomEquiv K L₂ A (f ≫ g) =
      dgCylSimpTermHomEquiv K L₁ A f ≫ (dgPathChainComplex.map g).f A.1.unop.len := by
  exact dgCylPathObjHomEquiv_natural_right A.1.unop.len f g

/-- Full levelwise adjunction bijection `(dgCylSimpObj Δ K ⟶ L) ≃ (K ⟶ (dgPathSimp.obj Δ).obj L)`. -/
noncomputable def dgCylSimpHomEquiv (Δ : SimplexCategoryᵒᵖ) (K L : ComplexCategory) :
    (dgCylSimpObj Δ K ⟶ L) ≃ (K ⟶ (dgPathSimp.obj Δ).obj L) where
  toFun f :=
    ∑ A : Splitting.IndexSet Δ,
      dgCylSimpTermHomEquiv K L A (biproduct.ι (dgCylSimpTerm K) A ≫ f) ≫
        ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan Δ).inj A
  invFun g :=
    biproduct.desc fun A : Splitting.IndexSet Δ ↦
      (dgCylSimpTermHomEquiv K L A).symm
        (g ≫ gammaSplittingProj (dgPathChainComplex.obj L) Δ A)
  left_inv f := by
    apply biproduct.hom_ext'
    intro B
    rw [biproduct.ι_desc]
    apply (dgCylSimpTermHomEquiv K L B).injective
    rw [Equiv.apply_symm_apply, Preadditive.sum_comp]
    rw [Finset.sum_eq_single B]
    · erw [Category.assoc, gammaSplittingProj_inj_self, Category.comp_id]
    · intro A _ hAB
      erw [Category.assoc, gammaSplittingProj_inj_ne _ _ hAB, Limits.comp_zero]
    · intro hB; exact (hB (Finset.mem_univ B)).elim
  right_inv g := by
    have hsum := gammaSplittingProj_sum_eq_id (dgPathChainComplex.obj L) Δ
    calc
      ∑ A : Splitting.IndexSet Δ,
          dgCylSimpTermHomEquiv K L A
            (biproduct.ι (dgCylSimpTerm K) A ≫
              biproduct.desc fun B ↦ (dgCylSimpTermHomEquiv K L B).symm
                (g ≫ gammaSplittingProj (dgPathChainComplex.obj L) Δ B)) ≫
            ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan Δ).inj A
        = ∑ A : Splitting.IndexSet Δ,
            (g ≫ gammaSplittingProj (dgPathChainComplex.obj L) Δ A) ≫
              ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan Δ).inj A := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [biproduct.ι_desc, Equiv.apply_symm_apply]
      _ = g ≫ ∑ A : Splitting.IndexSet Δ,
            gammaSplittingProj (dgPathChainComplex.obj L) Δ A ≫
              ((Γ₀.splitting (dgPathChainComplex.obj L)).cofan Δ).inj A := by
          rw [Preadditive.comp_sum]; refine Finset.sum_congr rfl fun A _ ↦ Category.assoc _ _ _
      _ = g := by
          rw [hsum]
          exact Category.comp_id g

lemma dgCylSimpHomEquiv_natural_right (Δ : SimplexCategoryᵒᵖ) {K L₁ L₂ : ComplexCategory}
    (f : dgCylSimpObj Δ K ⟶ L₁) (g : L₁ ⟶ L₂) :
    dgCylSimpHomEquiv Δ K L₂ (f ≫ g) =
      dgCylSimpHomEquiv Δ K L₁ f ≫ (dgPathSimp.obj Δ).map g := by
  dsimp only [dgCylSimpHomEquiv, Equiv.coe_fn_mk]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Category.assoc, dgCylSimpTermHomEquiv_natural_right A _ g, Category.assoc, Category.assoc]
  refine congrArg (dgCylSimpTermHomEquiv K L₁ A (biproduct.ι (dgCylSimpTerm K) A ≫ f) ≫ ·) ?_
  change (dgPathChainComplex.map g).f A.1.unop.len ≫
      ((Γ₀.splitting (dgPathChainComplex.obj L₂)).cofan Δ).inj A =
    ((Γ₀.splitting (dgPathChainComplex.obj L₁)).cofan Δ).inj A ≫
      (Γ₀.map (dgPathChainComplex.map g)).app Δ
  rw [Γ₀.map_app, (Γ₀.splitting (dgPathChainComplex.obj L₁)).ι_desc]

lemma dgCylSimpHomEquiv_aug (Δ : SimplexCategoryᵒᵖ) {K L : ComplexCategory} (f : K ⟶ L) :
    dgCylSimpHomEquiv Δ K L (dgCylSimpAug Δ K ≫ f) = f ≫ (dgPathSimpAug Δ).app L := by
  dsimp only [dgCylSimpHomEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single (dgPathZeroIndex Δ)]
  · have hι : biproduct.ι (dgCylSimpTerm K) (dgPathZeroIndex Δ) ≫ dgCylSimpAug Δ K ≫ f =
        eqToHom (rfl : dgCylSimpTerm K (dgPathZeroIndex Δ) = K) ≫ f := by
      dsimp only [dgCylSimpAug]
      rw [← Category.assoc, biproduct.ι_π_self_assoc]
    rw [hι]
    simp only [eqToHom_refl, Category.id_comp]
    congr 1
  · intro A _ hne
    have hι : biproduct.ι (dgCylSimpTerm K) A ≫ dgCylSimpAug Δ K ≫ f = 0 := by
      dsimp only [dgCylSimpAug]
      rw [← Category.assoc, biproduct.ι_π_ne_assoc _ hne, Limits.zero_comp, Limits.zero_comp]
    rw [hι]
    have h0 : dgCylSimpTermHomEquiv K L A 0 = 0 := by
      have hgen : ∀ n : ℕ, dgCylPathObjHomEquiv K L n 0 = 0 := by
        intro n; cases n with
        | zero => rfl
        | succ k =>
            change (dgDiscShiftHomEquiv K L (k + 1)).symm (dgCylShiftHomCochainEquiv K L (k + 1) 0) = 0
            have hc0 : dgCylShiftHomCochainEquiv K L (k + 1) 0 = 0 := by
              apply CochainComplex.HomComplex.Cochain.ext; intro p q hpq
              simp [dgCylShiftHomCochainEquiv]
            rw [hc0, map_zero]
      exact hgen A.1.unop.len
    rw [h0, Limits.zero_comp]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Canonical inclusion functor `Under K ⥤ StructuredArrow K (dgPathSimp.obj Δ)` induced by
`dgPathSimpAug Δ`. -/
def dgPathStructuredArrowIncl (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    Under K ⥤ StructuredArrow K (dgPathSimp.obj Δ) where
  obj X := StructuredArrow.mk (X.hom ≫ (dgPathSimpAug Δ).app X.right)
  map {X Y} u := StructuredArrow.homMk u.right (by
    dsimp only [StructuredArrow.mk]
    rw [Category.assoc, ← (dgPathSimpAug Δ).naturality u.right, ← Category.assoc]
    dsimp only [Functor.id_map]
    rw [Under.w u])
  map_id X := by apply StructuredArrow.hom_ext; rfl
  map_comp u v := by apply StructuredArrow.hom_ext; rfl

/-- Edge marking on `nerve (StructuredArrow K (dgPathSimp.obj Δ))` pulled back along
`StructuredArrow.proj K (dgPathSimp.obj Δ)`. -/
def dgPathStructuredArrowMarking (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    EdgeMarking (CategoryTheory.nerve (StructuredArrow K (dgPathSimp.obj Δ))) :=
  pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking
    (CategoryTheory.nerveMap (StructuredArrow.proj K (dgPathSimp.obj Δ)))

lemma dgPathStructuredArrowIncl_preservesMarking (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    ∀ e : (CategoryTheory.nerve (Under K)) _⦋1⦌,
      (underCategoryEdgeMarking K).marked e →
        (dgPathStructuredArrowMarking Δ K).marked
          ((CategoryTheory.nerveMap (dgPathStructuredArrowIncl Δ K)).app (op ⦋1⦌) e) :=
  fun _ he ↦ he

/-- Forward functor `Under (dgCylSimpObj Δ K) ⥤ StructuredArrow K (dgPathSimp.obj Δ)` of the
explicit isomorphism of categories induced by `dgCylSimpHomEquiv`. -/
noncomputable def dgCylUnderToPathStructuredArrow (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    Under (dgCylSimpObj Δ K) ⥤ StructuredArrow K (dgPathSimp.obj Δ) where
  obj X := StructuredArrow.mk (dgCylSimpHomEquiv Δ K X.right X.hom)
  map {X Y} u := StructuredArrow.homMk u.right (by
    dsimp only [StructuredArrow.mk]
    rw [← dgCylSimpHomEquiv_natural_right Δ X.hom u.right, Under.w u])
  map_id X := by apply StructuredArrow.hom_ext; rfl
  map_comp u v := by apply StructuredArrow.hom_ext; rfl

/-- Inverse functor `StructuredArrow K (dgPathSimp.obj Δ) ⥤ Under (dgCylSimpObj Δ K)`. -/
noncomputable def dgPathStructuredArrowToCylUnder (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) :
    StructuredArrow K (dgPathSimp.obj Δ) ⥤ Under (dgCylSimpObj Δ K) where
  obj Y := Under.mk ((dgCylSimpHomEquiv Δ K Y.right).symm Y.hom)
  map {Y₁ Y₂} u := Under.homMk u.right (by
    change (dgCylSimpHomEquiv Δ K Y₁.right).symm Y₁.hom ≫ u.right =
      (dgCylSimpHomEquiv Δ K Y₂.right).symm Y₂.hom
    apply (dgCylSimpHomEquiv Δ K Y₂.right).injective
    rw [dgCylSimpHomEquiv_natural_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact StructuredArrow.w u)
  map_id Y := by apply Under.UnderMorphism.ext; rfl
  map_comp u v := by apply Under.UnderMorphism.ext; rfl

private lemma isBicategoricalEquivalence_of_strictIso {A B : SSet.QCat.{1}}
    (F : A ⟶ B) (G : B ⟶ A) (h1 : F ≫ G = 𝟙 A) (h2 : G ≫ F = 𝟙 B) :
    IsBicategoricalEquivalence F := by
  let : Category (A ⟶ A) := SSet.QCat.bicategory.homCategory A A
  let : Category (B ⟶ B) := SSet.QCat.bicategory.homCategory B B
  exact isBicategoricalEquivalence_of_twoIsos F G (eqToIso h1.symm) (eqToIso h2)

/-- **Theorem D1 (Levelwise `dgPathSimp` under-slice `W_K`-localization equivalence)**:
For every `Δ : SimplexCategoryᵒᵖ`, every `K : ComplexCategory`, and every quasicategory
`Q : SSet.QCat.{1}`, precomposition along the canonical inclusion
`nerve (Under K) ⟶ nerve (StructuredArrow K (dgPathSimp.obj Δ))` induces a bicategorical
equivalence on `W_K`-inverting functor quasicategories. -/
theorem dgPathStructuredArrowIncl_isWLocalizationEquivalence
    (Δ : SimplexCategoryᵒᵖ) (K : ComplexCategory) (Q : SSet.QCat.{1}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (dgPathStructuredArrowIncl Δ K))
        (dgPathStructuredArrowIncl_preservesMarking Δ K) Q) := by
  let Φ := dgCylUnderToPathStructuredArrow Δ K
  let Ψ := dgPathStructuredArrowToCylUnder Δ K
  have hΦm : ∀ e : (CategoryTheory.nerve (Under (dgCylSimpObj Δ K))) _⦋1⦌,
      (underCategoryEdgeMarking (dgCylSimpObj Δ K)).marked e →
        (dgPathStructuredArrowMarking Δ K).marked ((CategoryTheory.nerveMap Φ).app (op ⦋1⦌) e) :=
    fun _ he ↦ he
  have hΨm : ∀ e : (CategoryTheory.nerve (StructuredArrow K (dgPathSimp.obj Δ))) _⦋1⦌,
      (dgPathStructuredArrowMarking Δ K).marked e →
        (underCategoryEdgeMarking (dgCylSimpObj Δ K)).marked
          ((CategoryTheory.nerveMap Ψ).app (op ⦋1⦌) e) :=
    fun _ he ↦ he
  have hΦΨ : Φ ⋙ Ψ = 𝟭 (Under (dgCylSimpObj Δ K)) := by
    refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y u ↦ ?_)
    · rcases X with ⟨⟨⟩, r, h⟩
      dsimp only [Φ, Ψ, dgCylUnderToPathStructuredArrow, dgPathStructuredArrowToCylUnder,
        Functor.comp_obj, Functor.id_obj, Under.mk, StructuredArrow.mk]
      congr 1; exact Equiv.symm_apply_apply _ _
    · apply Under.UnderMorphism.ext; simp [Φ, Ψ, dgCylUnderToPathStructuredArrow,
        dgPathStructuredArrowToCylUnder]
  have hΨΦ : Ψ ⋙ Φ = 𝟭 (StructuredArrow K (dgPathSimp.obj Δ)) := by
    refine CategoryTheory.Functor.ext (fun Y ↦ ?_) (fun Y₁ Y₂ u ↦ ?_)
    · rcases Y with ⟨⟨⟩, r, h⟩
      dsimp only [Φ, Ψ, dgCylUnderToPathStructuredArrow, dgPathStructuredArrowToCylUnder,
        Functor.comp_obj, Functor.id_obj, Under.mk, StructuredArrow.mk]
      congr 1; exact Equiv.apply_symm_apply _ _
    · apply StructuredArrow.hom_ext; simp [Φ, Ψ, dgCylUnderToPathStructuredArrow,
        dgPathStructuredArrowToCylUnder]
  have hfac : dgPathStructuredArrowIncl Δ K = Under.map (dgCylSimpAug Δ K) ⋙ Φ := by
    refine CategoryTheory.Functor.ext (fun X ↦ ?_) (fun X Y u ↦ ?_)
    · rcases X with ⟨⟨⟩, r, h⟩
      dsimp only [Φ, dgPathStructuredArrowIncl, dgCylUnderToPathStructuredArrow,
        Under.map, Comma.mapLeft, Functor.comp_obj, StructuredArrow.mk]
      congr 1
      exact (dgCylSimpHomEquiv_aug Δ h).symm
    · apply StructuredArrow.hom_ext; simp [Φ, dgPathStructuredArrowIncl,
        dgCylUnderToPathStructuredArrow, Under.map]
  have hmap_fac : CategoryTheory.nerveMap (dgPathStructuredArrowIncl Δ K) =
      CategoryTheory.nerveMap (Under.map (dgCylSimpAug Δ K)) ≫ CategoryTheory.nerveMap Φ := by
    rw [hfac]; rfl
  have hprecomp_fac :
      relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (dgPathStructuredArrowIncl Δ K))
        (dgPathStructuredArrowIncl_preservesMarking Δ K) Q =
      relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Φ) hΦm Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map (dgCylSimpAug Δ K)))
        (underMap_preservesMarking (dgCylSimpAug Δ K)) Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    congr 1
  have hΦ_eq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Φ) hΦm Q) := by
    have h1 : relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Φ) hΦm Q ≫
        relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Ψ) hΨm Q = 𝟙 _ := by
      rw [relativeInternalHomPrecompQCatOfMarking_comp]
      have hcomp : CategoryTheory.nerveMap Ψ ≫ CategoryTheory.nerveMap Φ =
          𝟙 (CategoryTheory.nerve (StructuredArrow K (dgPathSimp.obj Δ))) := by
        change CategoryTheory.nerveMap (Ψ ⋙ Φ) = _; rw [hΨΦ]; rfl
      rw [← relativeInternalHomPrecompQCatOfMarking_id (dgPathStructuredArrowMarking Δ K) Q]
      congr 1
    have h2 : relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Ψ) hΨm Q ≫
        relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Φ) hΦm Q = 𝟙 _ := by
      rw [relativeInternalHomPrecompQCatOfMarking_comp]
      have hcomp : CategoryTheory.nerveMap Φ ≫ CategoryTheory.nerveMap Ψ =
          𝟙 (CategoryTheory.nerve (Under (dgCylSimpObj Δ K))) := by
        change CategoryTheory.nerveMap (Φ ⋙ Ψ) = _; rw [hΦΨ]; rfl
      rw [← relativeInternalHomPrecompQCatOfMarking_id (underCategoryEdgeMarking (dgCylSimpObj Δ K)) Q]
      congr 1
    exact isBicategoricalEquivalence_of_strictIso
      (relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Φ) hΦm Q)
      (relativeInternalHomPrecompQCatOfMarking (CategoryTheory.nerveMap Ψ) hΨm Q)
      h1 h2
  have haug_eq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (CategoryTheory.nerveMap (Under.map (dgCylSimpAug Δ K)))
        (underMap_preservesMarking (dgCylSimpAug Δ K)) Q) :=
    underMap_relativeInternalHomPrecomp_isBicategoricalEquivalence
      (dgCylSimpAug_isChainHomotopyEquivalence Δ K) Q
  rw [hprecomp_fac]
  exact hΦ_eq.comp haug_eq

end DGPathLevelwiseUnderSliceEquivalence

/-! ## Section 5: Diagonal simplicial set `diag(D_•(K))`, fiber identification, and reduction for Theorem D -/

section DGPathDiagonalAssembly

open MetrizableBoundedComplexes
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialObject

/-- An `n`-simplex of the diagonal simplicial set `diag(Δ ↦ nerve (StructuredArrow K (dgPathSimp.obj Δ)))`:
an `n`-simplex `σ` of `nerve ComplexCategory` together with a morphism `K ⟶ (dgPathSimp.obj Δ).obj (σ.obj 0)`. -/
structure DGPathDiagonalSimplex (K : ComplexCategory) (Δ : SimplexCategoryᵒᵖ) : Type 1 where
  nerveSimplex : (CategoryTheory.nerve ComplexCategory).obj Δ
  pathArrow : K ⟶ (dgPathSimp.obj Δ).obj (nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩)

lemma DGPathDiagonalSimplex.ext {K : ComplexCategory} {Δ : SimplexCategoryᵒᵖ}
    {x y : DGPathDiagonalSimplex K Δ}
    (hnerve : x.nerveSimplex = y.nerveSimplex)
    (hpath : x.pathArrow ≫ eqToHom (by rw [hnerve]) = y.pathArrow) :
    x = y := by
  cases x; cases y; dsimp only at hnerve hpath; subst hnerve
  simpa using hpath

/-- Simplicial structure map on `DGPathDiagonalSimplex K`. -/
def dgPathSimpDiagonalMap (K : ComplexCategory) {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ : Δ₁ ⟶ Δ₂)
    (x : DGPathDiagonalSimplex K Δ₁) : DGPathDiagonalSimplex K Δ₂ where
  nerveSimplex := (CategoryTheory.nerve ComplexCategory).map θ x.nerveSimplex
  pathArrow :=
    x.pathArrow ≫
      (dgPathSimp.map θ).app (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩) ≫
      (dgPathSimp.obj Δ₂).map
        (x.nerveSimplex.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))

/-- The diagonal simplicial set `dgPathSimpDiagonal K : SSet.{1}` of the bisimplicial set
`(Δ₁, Δ₂) ↦ (nerve (StructuredArrow K (dgPathSimp.obj Δ₁))).obj Δ₂`. -/
def dgPathSimpDiagonal (K : ComplexCategory) : SSet.{1} where
  obj Δ := DGPathDiagonalSimplex K Δ
  map θ := TypeCat.ofHom (dgPathSimpDiagonalMap K θ)
  map_id Δ := by
    ext x
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · exact congrArg (fun (g : (CategoryTheory.nerve ComplexCategory).obj Δ ⟶
        (CategoryTheory.nerve ComplexCategory).obj Δ) ↦ g x.nerveSimplex)
        ((CategoryTheory.nerve ComplexCategory).map_id Δ)
    · change (dgPathSimpDiagonalMap K (𝟙 Δ) x).pathArrow ≫ eqToHom _ = x.pathArrow
      dsimp only [dgPathSimpDiagonalMap]
      have hmap : x.nerveSimplex.map
          (homOfLE (Fin.zero_le ((𝟙 Δ : Δ ⟶ Δ).unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))) =
          𝟙 (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩) := by
        exact x.nerveSimplex.map_id ⟨0, Nat.zero_lt_succ _⟩
      rw [hmap, (dgPathSimp.obj Δ).map_id, Category.comp_id, dgPathSimp.map_id]
      simp
  map_comp {Δ₁ Δ₂ Δ₃} θ₁ θ₂ := by
    ext x
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · exact congrArg (fun (g : (CategoryTheory.nerve ComplexCategory).obj Δ₁ ⟶
        (CategoryTheory.nerve ComplexCategory).obj Δ₃) ↦ g x.nerveSimplex)
        ((CategoryTheory.nerve ComplexCategory).map_comp θ₁ θ₂)
    · change (dgPathSimpDiagonalMap K (θ₁ ≫ θ₂) x).pathArrow ≫ eqToHom _ =
        (dgPathSimpDiagonalMap K θ₂ (dgPathSimpDiagonalMap K θ₁ x)).pathArrow
      dsimp only [dgPathSimpDiagonalMap]
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
      rw [← Category.assoc ((dgPathSimp.obj Δ₂).map _),
        (dgPathSimp.map θ₂).naturality, Category.assoc,
        ← Functor.map_comp (dgPathSimp.obj Δ₃)]
      have hcomp_nerve :
          x.nerveSimplex.map (homOfLE (Fin.zero_le (θ₁.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))) ≫
            ((CategoryTheory.nerve ComplexCategory).map θ₁ x.nerveSimplex).map
              (homOfLE (Fin.zero_le (θ₂.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))) =
          x.nerveSimplex.map
            (homOfLE (Fin.zero_le ((θ₁ ≫ θ₂).unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))) := by
        exact (x.nerveSimplex.map_comp _ _).symm
      rw [hcomp_nerve, dgPathSimp.map_comp, NatTrans.comp_app, Category.assoc]

/-- Projection `dgPathSimpDiagonal K ⟶ nerve ComplexCategory` forgetting the `dgPathSimp` arrow. -/
def dgPathSimpDiagonalProj (K : ComplexCategory) :
    dgPathSimpDiagonal K ⟶ CategoryTheory.nerve ComplexCategory where
  app _ := TypeCat.ofHom DGPathDiagonalSimplex.nerveSimplex
  naturality _ _ _ := by ext x; rfl

/-- Edge marking on `dgPathSimpDiagonal K` pulled back from chain homotopy equivalences in
`nerve ComplexCategory`. -/
def dgPathSimpDiagonalMarking (K : ComplexCategory) :
    EdgeMarking (dgPathSimpDiagonal K) :=
  pullbackEdgeMarking chainHomotopyEquivalenceEdgeMarking (dgPathSimpDiagonalProj K)

/-- Canonical inclusion `nerve (Under K) ⟶ dgPathSimpDiagonal K` induced by `dgPathSimpAug`. -/
def dgPathSimpDiagonalIncl (K : ComplexCategory) :
    CategoryTheory.nerve (Under K) ⟶ dgPathSimpDiagonal K where
  app Δ := TypeCat.ofHom fun σ ↦
    { nerveSimplex := (CategoryTheory.nerveMap (Under.forget K)).app Δ σ
      pathArrow :=
        (σ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
          (dgPathSimpAug Δ).app (σ.obj ⟨0, Nat.zero_lt_succ _⟩).right }
  naturality Δ₁ Δ₂ θ := by
    ext σ
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · rfl
    · change ((σ.obj (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)).hom ≫
          (dgPathSimpAug Δ₂).app (σ.obj (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)).right) ≫
          eqToHom rfl =
        ((σ.obj ⟨0, Nat.zero_lt_succ _⟩).hom ≫
          (dgPathSimpAug Δ₁).app (σ.obj ⟨0, Nat.zero_lt_succ _⟩).right) ≫
        (dgPathSimp.map θ).app (σ.obj ⟨0, Nat.zero_lt_succ _⟩).right ≫
        (dgPathSimp.obj Δ₂).map
          ((σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)))).right)
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
      rw [← Category.assoc ((dgPathSimpAug Δ₁).app _), dgPathSimpAug_natural_simplex θ]
      have hnat := (dgPathSimpAug Δ₂).naturality
        ((σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩)))).right)
      dsimp only [Functor.id_map] at hnat
      change (σ.obj (θ.unop.toOrderHom 0)).hom ≫
          (dgPathSimpAug Δ₂).app (σ.obj (θ.unop.toOrderHom 0)).right =
        (σ.obj 0).hom ≫ (dgPathSimpAug Δ₂).app (σ.obj 0).right ≫
          (dgPathSimp.obj Δ₂).map ((σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).right)
      rw [← hnat, ← Category.assoc, Under.w]; rfl

lemma dgPathSimpDiagonalIncl_comp_proj (K : ComplexCategory) :
    dgPathSimpDiagonalIncl K ≫ dgPathSimpDiagonalProj K =
      CategoryTheory.nerveMap (Under.forget K) := by
  ext Δ σ; rfl

lemma dgPathSimpDiagonalIncl_preservesMarking (K : ComplexCategory) :
    ∀ e : (CategoryTheory.nerve (Under K)) _⦋1⦌,
      (underCategoryEdgeMarking K).marked e →
        (dgPathSimpDiagonalMarking K).marked
          ((dgPathSimpDiagonalIncl K).app (op ⦋1⦌) e) :=
  fun _ he ↦ he

private lemma endpointVertex_nerve_obj (L : ComplexCategory) (Δ : SimplexCategoryᵒᵖ)
    (y : (Δ[0] : SSet.{1}).obj Δ) (i : Fin (Δ.unop.len + 1)) :
    ((endpointVertex (CategoryTheory.nerve ComplexCategory)
      (CategoryTheory.nerveEquiv.symm L)).app Δ y).obj i = L := rfl

private lemma endpointVertex_nerve_map (L : ComplexCategory) (Δ : SimplexCategoryᵒᵖ)
    (y : (Δ[0] : SSet.{1}).obj Δ) {i j : Fin (Δ.unop.len + 1)} (f : i ⟶ j) :
    ((endpointVertex (CategoryTheory.nerve ComplexCategory)
      (CategoryTheory.nerveEquiv.symm L)).app Δ y).map f = 𝟙 L := rfl

private lemma dgPathDiagonal_eqToHom_congr {K : ComplexCategory} {Δ : SimplexCategoryᵒᵖ}
    {x y : DGPathDiagonalSimplex K Δ} (hxy : x = y) {L : ComplexCategory}
    (hx : (dgPathSimp.obj Δ).obj (x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩) = (dgPathSimp.obj Δ).obj L)
    (hy : (dgPathSimp.obj Δ).obj (y.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩) = (dgPathSimp.obj Δ).obj L) :
    x.pathArrow ≫ eqToHom hx = y.pathArrow ≫ eqToHom hy := by
  subst hxy; rfl

private noncomputable def dgPathSimpDiagonalFiberHom (K L : ComplexCategory) :
    pullback (dgPathSimpDiagonalProj K)
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)) ⟶
      SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L) where
  app Δ := TypeCat.ofHom fun p ↦
    let x : DGPathDiagonalSimplex K Δ := (pullback.fst (dgPathSimpDiagonalProj K)
      (endpointVertex (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm L))).app Δ p
    let y := (pullback.snd (dgPathSimpDiagonalProj K)
      (endpointVertex (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm L))).app Δ p
    have hcond : x.nerveSimplex =
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)).app Δ y :=
      congrArg (fun (f : _ ⟶ CategoryTheory.nerve ComplexCategory) ↦ f.app Δ p)
        (pullback.condition (f := dgPathSimpDiagonalProj K)
          (g := endpointVertex (CategoryTheory.nerve ComplexCategory)
            (CategoryTheory.nerveEquiv.symm L)))
    have hobj : x.nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩ = L := by
      rw [hcond]; rfl
    ULift.up (x.pathArrow ≫ eqToHom (congrArg (dgPathSimp.obj Δ).obj hobj))
  naturality Δ₁ Δ₂ θ := by
    ext p
    apply ULift.ext
    let fst := pullback.fst (dgPathSimpDiagonalProj K)
      (endpointVertex (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm L))
    let snd := pullback.snd (dgPathSimpDiagonalProj K)
      (endpointVertex (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm L))
    have hfst : (fst.app Δ₂ ((pullback (dgPathSimpDiagonalProj K) _).map θ p) :
          DGPathDiagonalSimplex K Δ₂) =
        dgPathSimpDiagonalMap K θ (fst.app Δ₁ p) :=
      congrArg (fun (g : _ ⟶ (dgPathSimpDiagonal K).obj Δ₂) ↦ g p) (fst.naturality θ)
    have hcond₁ : (fst.app Δ₁ p : DGPathDiagonalSimplex K Δ₁).nerveSimplex =
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)).app Δ₁ (snd.app Δ₁ p) :=
      congrArg (fun (f : _ ⟶ CategoryTheory.nerve ComplexCategory) ↦ f.app Δ₁ p)
        pullback.condition
    have hobj₁ : (fst.app Δ₁ p : DGPathDiagonalSimplex K Δ₁).nerveSimplex.obj
        ⟨0, Nat.zero_lt_succ _⟩ = L := by
      rw [hcond₁]; rfl
    have hobj₂ : (dgPathSimpDiagonalMap K θ (fst.app Δ₁ p)).nerveSimplex.obj
        ⟨0, Nat.zero_lt_succ _⟩ = L := by
      dsimp only [dgPathSimpDiagonalMap]
      rw [hcond₁]; rfl
    have hmap_id : (fst.app Δ₁ p : DGPathDiagonalSimplex K Δ₁).nerveSimplex.map
          (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))) =
        eqToHom hobj₁ ≫ 𝟙 L ≫ eqToHom (by rw [hcond₁]; rfl) := by
      generalize hσ : (fst.app Δ₁ p : DGPathDiagonalSimplex K Δ₁).nerveSimplex = σ at hcond₁ hobj₁ ⊢
      subst hcond₁
      simp [endpointVertex_nerve_map]; rfl
    dsimp only [SSet.uliftFunctor, Functor.comp_map, types_comp_apply, dgPathSimpHomSSet,
      zModuleSimplicialForget, dgPathSimpHomZModule, coyonedaZModule]
    change ((fst.app Δ₂ ((pullback (dgPathSimpDiagonalProj K) _).map θ p) :
          DGPathDiagonalSimplex K Δ₂).pathArrow ≫
        eqToHom _) =
      ((fst.app Δ₁ p : DGPathDiagonalSimplex K Δ₁).pathArrow ≫
          eqToHom (congrArg (dgPathSimp.obj Δ₁).obj hobj₁)) ≫
        (dgPathSimp.map θ).app L
    rw [dgPathDiagonal_eqToHom_congr hfst _ (congrArg (dgPathSimp.obj Δ₂).obj hobj₂)]
    dsimp only [dgPathSimpDiagonalMap]
    rw [hmap_id]
    simp only [Category.id_comp, Functor.map_comp, Category.assoc]
    have hnat_eq : (dgPathSimp.map θ).app
          ((fst.app Δ₁ p : DGPathDiagonalSimplex K Δ₁).nerveSimplex.obj ⟨0, Nat.zero_lt_succ _⟩) ≫
        (dgPathSimp.obj Δ₂).map (eqToHom hobj₁) =
        eqToHom (congrArg (dgPathSimp.obj Δ₁).obj hobj₁) ≫ (dgPathSimp.map θ).app L := by
      have h := (dgPathSimp.map θ).naturality (eqToHom hobj₁)
      simpa [eqToHom_map] using h.symm
    rw [← Category.assoc ((dgPathSimp.map θ).app _), hnat_eq, Category.assoc,
      eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]

private def dgPathSimpDiagonalFiberInvLeft (K L : ComplexCategory) :
    SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L) ⟶ dgPathSimpDiagonal K where
  app Δ := TypeCat.ofHom fun u ↦
    { nerveSimplex :=
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)).app Δ
          (SSet.stdSimplex.objMk (SimplexCategory.const Δ.unop ⦋0⦌ 0).toOrderHom)
      pathArrow := u.down }
  naturality Δ₁ Δ₂ θ := by
    ext u
    refine DGPathDiagonalSimplex.ext ?_ ?_
    · have hnat := congrArg (fun (g : (Δ[0] : SSet.{1}).obj Δ₁ ⟶
          (CategoryTheory.nerve ComplexCategory).obj Δ₂) ↦
          g (SSet.stdSimplex.objMk (SimplexCategory.const Δ₁.unop ⦋0⦌ 0).toOrderHom))
        ((endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)).naturality θ)
      change (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)).app Δ₂
          (SSet.stdSimplex.objMk (SimplexCategory.const Δ₂.unop ⦋0⦌ 0).toOrderHom) =
        (CategoryTheory.nerve ComplexCategory).map θ
          ((endpointVertex (CategoryTheory.nerve ComplexCategory)
            (CategoryTheory.nerveEquiv.symm L)).app Δ₁
            (SSet.stdSimplex.objMk (SimplexCategory.const Δ₁.unop ⦋0⦌ 0).toOrderHom))
      rw [← Subsingleton.elim
        ((Δ[0] : SSet.{1}).map θ
          (SSet.stdSimplex.objMk (SimplexCategory.const Δ₁.unop ⦋0⦌ 0).toOrderHom))
        (SSet.stdSimplex.objMk (SimplexCategory.const Δ₂.unop ⦋0⦌ 0).toOrderHom)]
      exact hnat
    · change (u.down ≫ (dgPathSimp.map θ).app L) ≫ eqToHom _ =
        u.down ≫ (dgPathSimp.map θ).app L ≫
          (dgPathSimp.obj Δ₂).map
            (((endpointVertex (CategoryTheory.nerve ComplexCategory)
              (CategoryTheory.nerveEquiv.symm L)).app Δ₁
              (SSet.stdSimplex.objMk (SimplexCategory.const Δ₁.unop ⦋0⦌ 0).toOrderHom)).map
              (homOfLE (Fin.zero_le (θ.unop.toOrderHom ⟨0, Nat.zero_lt_succ _⟩))))
      rw [endpointVertex_nerve_map, (dgPathSimp.obj Δ₂).map_id, Category.comp_id, eqToHom_refl,
        Category.comp_id]

private def dgPathSimpDiagonalFiberInvRight (K L : ComplexCategory) :
    SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L) ⟶ (Δ[0] : SSet.{1}) where
  app Δ := TypeCat.ofHom fun _ ↦
    SSet.stdSimplex.objMk (SimplexCategory.const Δ.unop ⦋0⦌ 0).toOrderHom
  naturality _ _ _ := by ext _; apply Subsingleton.elim

private noncomputable def dgPathSimpDiagonalFiberInv (K L : ComplexCategory) :
    SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L) ⟶
      pullback (dgPathSimpDiagonalProj K)
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)) :=
  pullback.lift (dgPathSimpDiagonalFiberInvLeft K L) (dgPathSimpDiagonalFiberInvRight K L)
    (by ext Δ u; rfl)

/-- **Fiber Identification of `dgPathSimpDiagonal`**: For every `K L : ComplexCategory`, the
fiber of `dgPathSimpDiagonalProj K : dgPathSimpDiagonal K ⟶ nerve ComplexCategory` over `L` is
canonically isomorphic to `ULift (dgPathSimpHomSSet K L)`. -/
noncomputable def dgPathSimpDiagonalFiberIso (K L : ComplexCategory) :
    pullback (dgPathSimpDiagonalProj K)
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)) ≅
      SSet.uliftFunctor.{1, 0}.obj (dgPathSimpHomSSet K L) where
  hom := dgPathSimpDiagonalFiberHom K L
  inv := dgPathSimpDiagonalFiberInv K L
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, dgPathSimpDiagonalFiberInv, pullback.lift_fst, Category.id_comp]
      ext Δ p
      let fst := pullback.fst (dgPathSimpDiagonalProj K)
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L))
      let snd := pullback.snd (dgPathSimpDiagonalProj K)
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L))
      have hcond : (fst.app Δ p : DGPathDiagonalSimplex K Δ).nerveSimplex =
          (endpointVertex (CategoryTheory.nerve ComplexCategory)
            (CategoryTheory.nerveEquiv.symm L)).app Δ (snd.app Δ p) :=
        congrArg (fun (f : _ ⟶ CategoryTheory.nerve ComplexCategory) ↦ f.app Δ p)
          pullback.condition
      have huniq : snd.app Δ p =
          SSet.stdSimplex.objMk (SimplexCategory.const Δ.unop ⦋0⦌ 0).toOrderHom :=
        Subsingleton.elim _ _
      refine DGPathDiagonalSimplex.ext ?_ ?_
      · change (endpointVertex (CategoryTheory.nerve ComplexCategory)
            (CategoryTheory.nerveEquiv.symm L)).app Δ
            (SSet.stdSimplex.objMk (SimplexCategory.const Δ.unop ⦋0⦌ 0).toOrderHom) =
          (fst.app Δ p : DGPathDiagonalSimplex K Δ).nerveSimplex
        rw [hcond, huniq]
      · change ((fst.app Δ p : DGPathDiagonalSimplex K Δ).pathArrow ≫ eqToHom _) ≫ eqToHom _ =
          (fst.app Δ p : DGPathDiagonalSimplex K Δ).pathArrow
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · ext
  inv_hom_id := by
    ext Δ u
    apply ULift.ext
    have hfst : ((pullback.fst (dgPathSimpDiagonalProj K)
          (endpointVertex (CategoryTheory.nerve ComplexCategory)
            (CategoryTheory.nerveEquiv.symm L))).app Δ
          ((dgPathSimpDiagonalFiberInv K L).app Δ u) : DGPathDiagonalSimplex K Δ) =
        (dgPathSimpDiagonalFiberInvLeft K L).app Δ u :=
      congrArg (fun (f : _ ⟶ dgPathSimpDiagonal K) ↦ f.app Δ u)
        (pullback.lift_fst (dgPathSimpDiagonalFiberInvLeft K L)
          (dgPathSimpDiagonalFiberInvRight K L) _)
    refine (dgPathDiagonal_eqToHom_congr hfst _ rfl).trans ?_
    simp [dgPathSimpDiagonalFiberInvLeft]

/-- Composing `dgPathSimpDiagonalFiberIso` with `dgPathSimp_homSSetIso` identifies every fiber
of `dgPathSimpDiagonalProj K` over `L` with `ULift (dgMappingDirectZModuleSSet K L)`. -/
noncomputable def dgPathSimpDiagonalFiberToMappingIso (K L : ComplexCategory) :
    pullback (dgPathSimpDiagonalProj K)
        (endpointVertex (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm L)) ≅
      SSet.uliftFunctor.{1, 0}.obj (dgMappingDirectZModuleSSet K L) :=
  dgPathSimpDiagonalFiberIso K L ≪≫
    SSet.uliftFunctor.{1, 0}.mapIso (dgPathSimp_homSSetIso K L)

/-- **Conditional Reduction Theorem for Full Theorem D**:
Suppose for a fixed `K : ComplexCategory` and quasicategory `Q : SSet.QCat.{1}` we have:
1. a marking-preserving map `ι : dgOrdinaryUnderSlice K ⟶ nerve (Under K)` whose induced
   precomposition on `W_K`-inverting functors into `Q` is a bicategorical equivalence;
2. the bisimplicial diagonal `W_K`-localization upgrade showing that `dgPathSimpDiagonalIncl K`
   induces a bicategorical equivalence on `W_K`-inverting functors into `Q`;
3. a marking-preserving fiberwise comparison `Φ : dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K`
   factoring `dgPathUnderSliceComparison K = ι ≫ dgPathSimpDiagonalIncl K ≫ Φ` and inducing a
   bicategorical equivalence on `W_K`-inverting functors into `Q`.
Then `dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence. -/
theorem dgPathUnderSliceComparison_isWLocalizationEquivalence_of_diagonalBridge
    (K : ComplexCategory) (Q : SSet.QCat.{1})
    (ι : dgOrdinaryUnderSlice K ⟶ CategoryTheory.nerve (Under K))
    (hιm : ∀ e : (dgOrdinaryUnderSlice K) _⦋1⦌,
      (dgOrdinaryUnderSliceMarking K).marked e →
        (underCategoryEdgeMarking K).marked (ι.app (op ⦋1⦌) e))
    (Φ : dgPathSimpDiagonal K ⟶ dgPathUnderSlicePullback K)
    (hΦm : ∀ e : (dgPathSimpDiagonal K) _⦋1⦌,
      (dgPathSimpDiagonalMarking K).marked e →
        (dgPathUnderSlicePullbackMarking K).marked (Φ.app (op ⦋1⦌) e))
    (hfac : dgPathUnderSliceComparison K = ι ≫ dgPathSimpDiagonalIncl K ≫ Φ)
    (hι_eq : IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking ι hιm Q))
    (hdiag_eq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (dgPathSimpDiagonalIncl K) (dgPathSimpDiagonalIncl_preservesMarking K) Q))
    (hΦ_eq : IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking Φ hΦm Q)) :
    IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q) := by
  have hcomp : dgPathUnderSliceComparisonPrecomp K Q =
      relativeInternalHomPrecompQCatOfMarking Φ hΦm Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (dgPathSimpDiagonalIncl K) (dgPathSimpDiagonalIncl_preservesMarking K) Q ≫
      relativeInternalHomPrecompQCatOfMarking ι hιm Q := by
    dsimp only [dgPathUnderSliceComparisonPrecomp]
    rw [relativeInternalHomPrecompQCatOfMarking_comp, relativeInternalHomPrecompQCatOfMarking_comp]
    congr 1
  rw [hcomp]
  exact hΦ_eq.comp (hdiag_eq.comp hι_eq)

end DGPathDiagonalAssembly

end LeanLCAExactChallenge.Infinity
