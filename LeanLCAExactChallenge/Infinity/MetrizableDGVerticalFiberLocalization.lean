/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatArrowBaseChangeLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationBisimplicialBridge

/-! # Vertical-Fiber Localization for Arrow Base Change on Direct-DG Quasicategories

This file develops the vertical-fiber localization framework for the first factor
`φ₁ := arrowVertexBaseChangeFirstMap v ell : Fun(Δ[1], A) ⟶ pullback ((ihom Δ[0]).map ell.hom)
(internalHomPrecomp v L.obj)` of arrow localization on `directDGHomotopyCoherentNerveQCat`:

1. **Section 1 (`VerticalFiberMarkingsAndUpgrade`)**: defines the strictly-vertical and
   equivalence-vertical edge markings on `Fun(Δ[1], A)` over `v : Δ[0] ⟶ Δ[1]`, proves
   unconditionally that `arrowVertexBaseChangeFirstMap v ell` inverts both markings, and proves
   the general submarking-to-full localization upgrade
   `isWLocalizationEquivalence_of_verticalFiberLocalization_and_reflection`.
2. **Section 2 (`QCatSectionsAndPStarProdBridge`)**: defines `qcatSections p`, proves
   `qcatSectionsMap_isBicategoricalEquivalence_of_isofibration_equiv` via
   `isBicategoricalEquivalence_pullback_right_of_isofibration`, establishes the strict
   isomorphism `qcatSections (pStarProdProj p Q) ≅ (ihom E).obj Q`, and packages the
   fiberwise-to-global `pStarProd` localization bridge.
3. **Section 3 (`ArrowSourceFiberUnderSliceBridge`)**: identifies the fibers of
   `arrowVertexBaseChangeFirstMap (δ 1)` over every vertex `x` with `edgeSourceFiber` maps
   factoring through `pullback ell (edgeSourceFiberTarget L (ell x))`, reducing fiberwise
   localization to the left-fibration under-slice comparison map via
   `directDG_edgeSourceFiberTarget_pullback_mappingLocalization`.
4. **Section 4 (`DirectDGVerticalFiberLocalizationAssembly`)**: specializes Sections 1–3 to
   `directDGHomotopyCoherentNerveQCat ⟶ directDGEquivalenceForcingQCat` for both source (`δ 1`)
   and target (`δ 0`) arrow base change and wires them into end-to-end arrow localization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed HomotopicalAlgebra
open MetrizableBoundedComplexes
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Vertical-Fiber Edge Markings & Submarking-to-Full Localization Upgrade -/

section VerticalFiberMarkingsAndUpgrade

private lemma edgeIsEquivalence_of_edge_eq_vf {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₀ x₁ y₀ y₁ : Q _⦋0⦌} {e₁ : SSet.Edge x₀ x₁} {e₂ : SSet.Edge y₀ y₁}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₁) :
    EdgeIsEquivalence e₂ := by
  have hx₀ : x₀ = y₀ := by
    rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hx₁ : x₁ = y₁ := by
    rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst hx₀; subst hx₁
  have heq : e₁ = e₂ := by
    cases e₁; cases e₂; congr
  rwa [← heq]

private lemma edgeIsEquivalence_id_vf {Q : SSet.{u}} [SSet.Quasicategory Q]
    (x : Q _⦋0⦌) :
    EdgeIsEquivalence (SSet.Edge.id x) := by
  change IsIso (SSet.Truncated.HomotopyCategory.homMk
    (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj Q) x))
  rw [SSet.Truncated.HomotopyCategory.homMk_id]
  infer_instance

private lemma map_edge_id_vf {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    f.app (op ⦋1⦌) (SSet.Edge.id x).edge = (SSet.Edge.id (f.app (op ⦋0⦌) x)).edge := by
  exact NatTrans.naturality_apply f
    ((SimplexCategory.Truncated.inclusion 2).op.map
      (SimplexCategory.Truncated.σ₂ 0 (by decide) (by decide)).op) x

/-- **Strictly vertical-fiber edge marking** on `Fun(Δ[1], A)` over `v : Δ[0] ⟶ Δ[1]`:
an edge `e` of `Fun(Δ[1], A)` is marked when its `v`-restriction in `Δ[0] ⟹ A` is degenerate
AND `e` lies in `pointwiseEdgeMarking Δ[1] W`. -/
def strictVerticalFiberEdgeMarking {A : SSet.QCat.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) (W : EdgeMarking A.obj) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj) where
  marked e :=
    (∃ x : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌,
      (internalHomPrecomp v A.obj).app (op ⦋1⦌) e = (SSet.Edge.id x).edge) ∧
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e
  id_marked x := by
    refine ⟨⟨(internalHomPrecomp v A.obj).app (op ⦋0⦌) x, ?_⟩,
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).id_marked x⟩
    exact map_edge_id_vf (internalHomPrecomp v A.obj) x

/-- **Equivalence vertical-fiber edge marking** on `Fun(Δ[1], A)` over `v : Δ[0] ⟶ Δ[1]`:
an edge `e` of `Fun(Δ[1], A)` is marked when its `v`-restriction in `Δ[0] ⟹ A` is an
equivalence AND `e` lies in `pointwiseEdgeMarking Δ[1] W`. -/
def equivVerticalFiberEdgeMarking {A : SSet.QCat.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) (W : EdgeMarking A.obj) :
    EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj) where
  marked e :=
    EdgeIsEquivalence (SSet.Edge.mk' ((internalHomPrecomp v A.obj).app (op ⦋1⦌) e)) ∧
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e
  id_marked x := by
    have : SSet.Quasicategory A.obj := A.property
    have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
    refine ⟨?_, (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).id_marked x⟩
    have hnat := map_edge_id_vf (internalHomPrecomp v A.obj) x
    exact edgeIsEquivalence_of_edge_eq_vf (h := hnat.symm)
      (edgeIsEquivalence_id_vf ((internalHomPrecomp v A.obj).app (op ⦋0⦌) x))

theorem strictVerticalFiberEdgeMarking_le_equiv {A : SSet.QCat.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) (W : EdgeMarking A.obj) :
    ∀ e, (strictVerticalFiberEdgeMarking v W).marked e →
      (equivVerticalFiberEdgeMarking v W).marked e := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  rintro e ⟨⟨x, hx⟩, hpt⟩
  exact ⟨edgeIsEquivalence_of_edge_eq_vf (h := hx.symm) (edgeIsEquivalence_id_vf x), hpt⟩

theorem equivVerticalFiberEdgeMarking_le_pointwise {A : SSet.QCat.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) (W : EdgeMarking A.obj) :
    ∀ e, (equivVerticalFiberEdgeMarking v W).marked e →
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e :=
  fun _ h ↦ h.2

theorem strictVerticalFiberEdgeMarking_le_pointwise {A : SSet.QCat.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) (W : EdgeMarking A.obj) :
    ∀ e, (strictVerticalFiberEdgeMarking v W).marked e →
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e :=
  fun _ h ↦ h.2

/-- **`arrowVertexBaseChangeFirstMap v ell` unconditionally inverts
`equivVerticalFiberEdgeMarking v W`**. -/
theorem arrowVertexBaseChangeFirstMap_inverts_equivVerticalFiberEdgeMarking
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj)
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    (ell : A ⟶ L) (hInv : InvertsMarkedEdges W ell.hom) :
    InvertsMarkedEdges (equivVerticalFiberEdgeMarking v W)
      (arrowVertexBaseChangeFirstMap v ell).hom := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory (arrowVertexBaseChangeQCat v ell).obj :=
    (arrowVertexBaseChangeQCat v ell).property
  intro e ⟨hEqV, hPt⟩
  let g : (ihom (Δ[0] : SSet.{u})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj :=
    (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  have hfst : (arrowVertexBaseChangeFirstMap v ell).hom ≫
      pullback.fst g (internalHomPrecomp v L.obj) = internalHomPrecomp v A.obj := by
    change pullback.lift (internalHomPrecomp v A.obj)
        (internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom) _ ≫
        pullback.fst g (internalHomPrecomp v L.obj) = internalHomPrecomp v A.obj
    exact pullback.lift_fst _ _ _
  have hsnd : (arrowVertexBaseChangeFirstMap v ell).hom ≫
      pullback.snd g (internalHomPrecomp v L.obj) = (ihom (Δ[1] : SSet.{u})).map ell.hom := by
    change pullback.lift (internalHomPrecomp v A.obj)
        (internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom) _ ≫
        pullback.snd g (internalHomPrecomp v L.obj) = (ihom (Δ[1] : SSet.{u})).map ell.hom
    rw [pullback.lift_snd]
    simp [internalHomPrecomp]
  have hX : EdgeIsEquivalence
      (SSet.Edge.mk'
        ((pullback.fst g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
          ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e))) := by
    have hEq1 : (pullback.fst g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
        ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) =
        (internalHomPrecomp v A.obj).app (op ⦋1⦌) e :=
      congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) hfst) e
    exact edgeIsEquivalence_of_edge_eq_vf
      (e₁ := SSet.Edge.mk' ((internalHomPrecomp v A.obj).app (op ⦋1⦌) e))
      (e₂ := SSet.Edge.mk' ((pullback.fst g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
        ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e)))
      hEq1.symm hEqV
  have hE : EdgeIsEquivalence
      (SSet.Edge.mk'
        ((pullback.snd g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
          ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e))) := by
    have hEq2 : (pullback.snd g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
        ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) =
        ((ihom (Δ[1] : SSet.{u})).map ell.hom).app (op ⦋1⦌) e :=
      congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) hsnd) e
    have : SSet.Quasicategory (functorQCat (Δ[1] : SSet.{u}) L (@quasicategory_ihom _ _ L.property)).obj :=
      quasicategory_ihom
    have hInvPt : EdgeIsEquivalence
        ((SSet.Edge.mk' e).map (functorQCatPostcomp (Δ[1] : SSet.{u}) ell).hom) :=
      functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{u}) hInv e hPt
    exact edgeIsEquivalence_of_edge_eq_vf
      (e₁ := (SSet.Edge.mk' e).map (functorQCatPostcomp (Δ[1] : SSet.{u}) ell).hom)
      (e₂ := SSet.Edge.mk' ((pullback.snd g (internalHomPrecomp v L.obj)).app (op ⦋1⦌)
        ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e)))
      hEq2.symm hInvPt
  have hpbEq : EdgeIsEquivalence
      (SSet.Edge.mk' ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e)) :=
    edgeIsEquivalence_pullback_functorRestriction (X := ⟨_, inferInstance⟩) (L := L) v g
      ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) hX hE
  exact edgeIsEquivalence_of_edge_eq_vf
    (e₁ := SSet.Edge.mk' ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e))
    (e₂ := (SSet.Edge.mk' e).map (arrowVertexBaseChangeFirstMap v ell).hom) rfl hpbEq

/-- **`arrowVertexBaseChangeFirstMap v ell` unconditionally inverts
`strictVerticalFiberEdgeMarking v W`**. -/
theorem arrowVertexBaseChangeFirstMap_inverts_strictVerticalFiberEdgeMarking
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj)
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    (ell : A ⟶ L) (hInv : InvertsMarkedEdges W ell.hom) :
    InvertsMarkedEdges (strictVerticalFiberEdgeMarking v W)
      (arrowVertexBaseChangeFirstMap v ell).hom :=
  fun e he ↦ arrowVertexBaseChangeFirstMap_inverts_equivVerticalFiberEdgeMarking W v ell hInv e
    (strictVerticalFiberEdgeMarking_le_equiv v W e he)

/-- **General submarking-to-full localization upgrade**:
if `φ : X ⟶ Y` is a mapping-quasicategory localization at a submarking `W_v ≤ W_X`, preserves
`W_X → W_Y`, and reflects `W_Y`-inversion along `φ` for every target quasicategory `Q`, then
`φ` is a `W`-localization equivalence `(X, W_X) ⟶ (Y, W_Y)`. -/
theorem isWLocalizationEquivalence_of_verticalFiberLocalization_and_reflection
    {X Y : SSet.QCat.{u}} {W_v W_X : EdgeMarking X.obj} {W_Y : EdgeMarking Y.obj}
    (hSub : ∀ e, W_v.marked e → W_X.marked e)
    (φ : X ⟶ Y)
    (hPres : ∀ e : X.obj _⦋1⦌, W_X.marked e → W_Y.marked (φ.hom.app (op ⦋1⦌) e))
    (hLocV : MappingQuasicategoryLocalizationProperty W_v φ)
    (hReflect : ∀ (Q : SSet.QCat.{u}) (F : Y.obj ⟶ Q.obj),
      InvertsMarkedEdges W_X (φ.hom ≫ F) → InvertsMarkedEdges W_Y F) :
    IsWLocalizationEquivalence W_X W_Y φ.hom hPres := by
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom Y.obj).obj Q.obj) := quasicategory_ihom
  have : SSet.Quasicategory (relativeInternalHom W_v Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W_v
  have : SSet.Quasicategory (relativeInternalHom W_X Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W_X
  have : SSet.Quasicategory (relativeInternalHom W_Y Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W_Y
  have hCan := mappingLocalization_canonical_isBicategoricalEquivalence hLocV Q
  obtain ⟨eqv, heqv⟩ := hCan
  let ιX_v : relativeInternalHomQCat W_X Q.obj inferInstance ⟶
      relativeInternalHomQCat W_v Q.obj inferInstance :=
    ObjectProperty.homMk (SSet.Subcomplex.homOfLE (fun U z hz ↦ by
      intro i
      exact fun e he ↦ hz i e (hSub e he)))
  let ιY : relativeInternalHomQCat W_Y Q.obj inferInstance ⟶
      internalHomQCat Y.obj Q.obj inferInstance :=
    ObjectProperty.homMk (relativeInternalHom W_Y Q.obj).ι
  let ιv : relativeInternalHomQCat W_v Q.obj inferInstance ⟶
      internalHomQCat X.obj Q.obj inferInstance :=
    ObjectProperty.homMk (relativeInternalHom W_v Q.obj).ι
  let ιX : relativeInternalHomQCat W_X Q.obj inferInstance ⟶
      internalHomQCat X.obj Q.obj inferInstance :=
    ObjectProperty.homMk (relativeInternalHom W_X Q.obj).ι
  let f : relativeInternalHomQCat W_Y Q.obj inferInstance ⟶
      relativeInternalHomQCat W_X Q.obj inferInstance :=
    relativeInternalHomPrecompQCatOfMarking φ.hom hPres Q
  let _ : Category (relativeInternalHomQCat W_v Q.obj inferInstance ⟶
      internalHomQCat X.obj Q.obj inferInstance) := SSet.QCat.bicategory.homCategory _ _
  let _ : Category (relativeInternalHomQCat W_Y Q.obj inferInstance ⟶
      internalHomQCat Y.obj Q.obj inferInstance) := SSet.QCat.bicategory.homCategory _ _
  let _ : Category (relativeInternalHomQCat W_X Q.obj inferInstance ⟶
      internalHomQCat X.obj Q.obj inferInstance) := SSet.QCat.bicategory.homCategory _ _
  have hg_range : SSet.Subcomplex.range (ιX_v ≫ eqv.inv).hom ≤ relativeInternalHom W_Y Q.obj := by
    intro U z hz
    rcases hz with ⟨w, rfl⟩
    intro i
    let v0 : (relativeInternalHom W_X Q.obj : SSet.{u}) _⦋0⦌ :=
      (relativeInternalHom W_X Q.obj : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op w
    have hv0_eq : ((ihom Y.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((ιX_v ≫ eqv.inv).hom.app U w) = (ιX_v ≫ eqv.inv).hom.app (op ⦋0⦌) v0 :=
      (NatTrans.naturality_apply (ιX_v ≫ eqv.inv).hom (SimplexCategory.const ⦋0⦌ U.unop i).op w).symm
    change InvertsMarkedEdges W_Y
      (internalHomVertexMap Y.obj Q.obj
        (((ihom Y.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          ((ιX_v ≫ eqv.inv).hom.app U w)))
    rw [hv0_eq]
    apply hReflect Q
    let R_v := relativeInternalHomQCat W_v Q.obj inferInstance
    let H_X := internalHomQCat X.obj Q.obj inferInstance
    let ev := internalHomEvaluationAtVertex R_v.obj H_X.obj (ιX_v.hom.app (op ⦋0⦌) v0)
    let α : (eqv.inv ≫ eqv.hom) ≫ ιv ≅ 𝟙 _ ≫ ιv :=
      Bicategory.whiskerRightIso eqv.counit ιv
    let eHom := internalHomEdgeOfTwoIso α
    have heHom : EdgeIsEquivalence eHom := internalHomEdgeOfTwoIso_isEquivalence α
    have hsrc : ev.app (op ⦋0⦌)
        (SSet.unitHomEquiv _ (MonoidalClosed.curry' ((eqv.inv ≫ eqv.hom) ≫ ιv).hom)) =
        (internalHomPrecomp φ.hom Q.obj).app (op ⦋0⦌) ((ιX_v ≫ eqv.inv).hom.app (op ⦋0⦌) v0) := by
      rw [internalHomEvaluationAtVertex_vertex (X := R_v) (Y := H_X)
        (f := (eqv.inv ≫ eqv.hom) ≫ ιv) (x := ιX_v.hom.app (op ⦋0⦌) v0)]
      have hhom : (eqv.hom ≫ ιv).hom = internalHomPrecomp φ.hom Q.obj := by
        rw [heqv]
        change internalHomPrecompToRelative W_v φ.hom Q.obj hLocV.inverts ≫
          (relativeInternalHom W_v Q.obj).ι = internalHomPrecomp φ.hom Q.obj
        unfold internalHomPrecompToRelative
        exact SSet.Subcomplex.lift_ι _ _
      change (((eqv.inv ≫ eqv.hom) ≫ ιv).hom).app (op ⦋0⦌) (ιX_v.hom.app (op ⦋0⦌) v0) = _
      have hcomp : ((eqv.inv ≫ eqv.hom) ≫ ιv).hom = eqv.inv.hom ≫ internalHomPrecomp φ.hom Q.obj := by
        rw [← hhom]; rfl
      rw [hcomp]
      rfl
    have htgt : ev.app (op ⦋0⦌)
        (SSet.unitHomEquiv _ (MonoidalClosed.curry' (𝟙 _ ≫ ιv).hom)) =
        ιX.hom.app (op ⦋0⦌) v0 := by
      rw [internalHomEvaluationAtVertex_vertex (X := R_v) (Y := H_X)
        (f := 𝟙 _ ≫ ιv) (x := ιX_v.hom.app (op ⦋0⦌) v0)]
      rfl
    have hInv_v0 : InvertsMarkedEdges W_X (internalHomVertexMap X.obj Q.obj (ιX.hom.app (op ⦋0⦌) v0)) := by
      have hv0_mem := v0.2 (0 : Fin 1)
      simpa [ιX] using hv0_mem
    have hInv_src : InvertsMarkedEdges W_X
        (internalHomVertexMap X.obj Q.obj
          ((internalHomPrecomp φ.hom Q.obj).app (op ⦋0⦌) ((ιX_v ≫ eqv.inv).hom.app (op ⦋0⦌) v0))) := by
      rw [← hsrc]
      have hev' : EdgeIsEquivalence (eHom.map ev) := heHom.map ev
      have hg' : InvertsMarkedEdges W_X
          (internalHomVertexMap X.obj Q.obj
            (ev.app (op ⦋0⦌) (SSet.unitHomEquiv _ (MonoidalClosed.curry' (𝟙 _ ≫ ιv).hom)))) := by
        rw [htgt]; exact hInv_v0
      exact (invertsMarkedEdges_isReplete W_X Q (eHom.map ev) hev').2 hg'
    have hmap : φ.hom ≫ internalHomVertexMap Y.obj Q.obj ((ιX_v ≫ eqv.inv).hom.app (op ⦋0⦌) v0) =
        internalHomVertexMap X.obj Q.obj
          ((internalHomPrecomp φ.hom Q.obj).app (op ⦋0⦌) ((ιX_v ≫ eqv.inv).hom.app (op ⦋0⦌) v0)) := by
      exact (internalHomVertexMap_precomp φ.hom _).symm
    rw [hmap]
    exact hInv_src
  let g : relativeInternalHomQCat W_X Q.obj inferInstance ⟶
      relativeInternalHomQCat W_Y Q.obj inferInstance :=
    ObjectProperty.homMk (SSet.Subcomplex.lift (ιX_v ≫ eqv.inv).hom hg_range)
  have hgιY : g ≫ ιY = ιX_v ≫ eqv.inv := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact SSet.Subcomplex.lift_ι _ hg_range
  have hfιX_v : f ≫ ιX_v = ιY ≫ eqv.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    rw [← cancel_mono (relativeInternalHom W_v Q.obj).ι]
    change (f ≫ ιX_v ≫ ιv).hom = (ιY ≫ eqv.hom ≫ ιv).hom
    have hhom : (eqv.hom ≫ ιv).hom = internalHomPrecomp φ.hom Q.obj := by
      rw [heqv]
      change internalHomPrecompToRelative W_v φ.hom Q.obj hLocV.inverts ≫
        (relativeInternalHom W_v Q.obj).ι = internalHomPrecomp φ.hom Q.obj
      unfold internalHomPrecompToRelative
      exact SSet.Subcomplex.lift_ι _ _
    have hfι : (f ≫ ιX).hom = ιY.hom ≫ internalHomPrecomp φ.hom Q.obj :=
      relativeInternalHomPrecompOfMarking_comp_ι φ.hom hPres Q
    change (f ≫ ιX).hom = ιY.hom ≫ (eqv.hom ≫ ιv).hom
    rw [hfι, hhom]
  have hunit : (𝟙 (relativeInternalHomQCat W_Y Q.obj inferInstance) : _ ⟶ _) ≅ f ≫ g := by
    apply twoIso_lift_relativeInternalHom W_Y Q
    let α1 : 𝟙 _ ≫ ιY ≅ ιY ≫ 𝟙 _ := (Bicategory.leftUnitor ιY).trans (Bicategory.rightUnitor ιY).symm
    let α2 : ιY ≫ 𝟙 _ ≅ ιY ≫ (eqv.hom ≫ eqv.inv) := Bicategory.whiskerLeftIso ιY eqv.unit
    let α3 : ιY ≫ (eqv.hom ≫ eqv.inv) ≅ (ιY ≫ eqv.hom) ≫ eqv.inv :=
      (Bicategory.associator ιY eqv.hom eqv.inv).symm
    have heq1 : (ιY ≫ eqv.hom) ≫ eqv.inv = (f ≫ g) ≫ ιY := by
      rw [← hfιX_v, Category.assoc, ← hgιY, Category.assoc]
    exact α1.trans (α2.trans (α3.trans (eqToIso heq1)))
  have hcounit : g ≫ f ≅ (𝟙 (relativeInternalHomQCat W_X Q.obj inferInstance) : _ ⟶ _) := by
    apply twoIso_lift_relativeInternalHom W_X Q
    have heq1 : (g ≫ f) ≫ ιX = ((ιX_v ≫ eqv.inv) ≫ eqv.hom) ≫ ιv := by
      change g ≫ (f ≫ ιX_v) ≫ ιv = _
      rw [hfιX_v, ← Category.assoc, ← Category.assoc, hgιY]
    have heq2 : (ιX_v ≫ 𝟙 _) ≫ ιv = 𝟙 _ ≫ ιX := by
      rw [Category.comp_id, Category.id_comp]; rfl
    let β1 : ((ιX_v ≫ eqv.inv) ≫ eqv.hom) ≫ ιv ≅ (ιX_v ≫ (eqv.inv ≫ eqv.hom)) ≫ ιv :=
      Bicategory.whiskerRightIso (Bicategory.associator ιX_v eqv.inv eqv.hom) ιv
    let β2 : (ιX_v ≫ (eqv.inv ≫ eqv.hom)) ≫ ιv ≅ (ιX_v ≫ 𝟙 _) ≫ ιv :=
      Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso ιX_v eqv.counit) ιv
    exact (eqToIso heq1).trans (β1.trans (β2.trans (eqToIso heq2)))
  exact isBicategoricalEquivalence_of_twoIsos f g hunit hcounit

end VerticalFiberMarkingsAndUpgrade

/-! ## Section 2: `qcatSections` and Fiberwise-to-Global `pStarProd` Bridge -/

section QCatSectionsAndPStarProdBridge

/-- The vertex `𝟙 B : Δ[0] ⟶ (B ⟹ B)`. -/
def qcatSectionsIdVertex (B : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj B :=
  MonoidalClosed.curry (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u}))

/-- The simplicial set of sections of `p : E ⟶ B`, defined as the fiber of
`(ihom B).map p : (B ⟹ E) ⟶ (B ⟹ B)` over `𝟙 B`. -/
abbrev qcatSections {E B : SSet.{u}} (p : E ⟶ B) : SSet.{u} :=
  pullback (qcatSectionsIdVertex B) ((ihom B).map p)

/-- Functoriality of `qcatSections` along a morphism `h : E₁ ⟶ E₂` over `B`. -/
def qcatSectionsMap {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (h : E₁ ⟶ E₂) (hh : h ≫ p₂ = p₁) :
    qcatSections p₁ ⟶ qcatSections p₂ :=
  pullback.lift
    (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₁))
    (pullback.snd (qcatSectionsIdVertex B) ((ihom B).map p₁) ≫ (ihom B).map h)
    (by
      rw [Category.assoc, ← Functor.map_comp, hh, pullback.condition])

/-- **Bicategorical invariance of `qcatSections`**: if `h : E₁ ⟶ E₂` is a bicategorical
equivalence over `B` between quasicategories whose `(ihom B).map` projections are
`QCatIsofibration`s, then `qcatSectionsMap h hh` is a bicategorical equivalence. -/
theorem qcatSectionsMap_isBicategoricalEquivalence_of_isofibration_equiv
    {E₁ E₂ B : SSet.{u}} [SSet.Quasicategory E₁] [SSet.Quasicategory E₂] [SSet.Quasicategory B]
    {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (hp₁ : QCatIsofibration ((ihom B).map p₁))
    (hp₂ : QCatIsofibration ((ihom B).map p₂))
    (h : E₁ ⟶ E₂) (hhp : h ≫ p₂ = p₁)
    (hh : IsBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    have : SSet.InnerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₁)) :=
      (qcatIsofibration_of_isPullback (IsPullback.of_hasPullback _ _) hp₁).innerFibration
    have : SSet.InnerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₂)) :=
      (qcatIsofibration_of_isPullback (IsPullback.of_hasPullback _ _) hp₂).innerFibration
    have : SSet.Quasicategory (qcatSections p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₁))
    have : SSet.Quasicategory (qcatSections p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₂))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (qcatSectionsMap h hhp) :
        (⟨qcatSections p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨qcatSections p₂, inferInstance⟩) := by
  have : SSet.Quasicategory ((ihom B).obj E₁) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom B).obj E₂) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom B).obj B) := quasicategory_ihom
  have : SSet.InnerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₁)) :=
    (qcatIsofibration_of_isPullback (IsPullback.of_hasPullback _ _) hp₁).innerFibration
  have : SSet.InnerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₂)) :=
    (qcatIsofibration_of_isPullback (IsPullback.of_hasPullback _ _) hp₂).innerFibration
  have : SSet.Quasicategory (qcatSections p₁) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₁))
  have : SSet.Quasicategory (qcatSections p₂) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₂))
  have hMapEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk ((ihom B).map h) :
        internalHomQCat B E₁ inferInstance ⟶ internalHomQCat B E₂ inferInstance) :=
    internalHomPostcomp_isBicategoricalEquivalence hh B
  have hMapComp : (ihom B).map h ≫ (ihom B).map p₂ = (ihom B).map p₁ := by
    rw [← Functor.map_comp, hhp]
  have hpb := isBicategoricalEquivalence_pullback_right_of_isofibration
    (IsPullback.of_hasPullback (qcatSectionsIdVertex B) ((ihom B).map p₁))
    (IsPullback.of_hasPullback (qcatSectionsIdVertex B) ((ihom B).map p₂))
    hp₁ hp₂ ((ihom B).map h) hMapComp hMapEq
  have heq :
      (ObjectProperty.homMk
        ((IsPullback.of_hasPullback (qcatSectionsIdVertex B) ((ihom B).map p₂)).lift
          (pullback.fst (qcatSectionsIdVertex B) ((ihom B).map p₁))
          (pullback.snd (qcatSectionsIdVertex B) ((ihom B).map p₁) ≫ (ihom B).map h)
          (by rw [Category.assoc, hMapComp, pullback.condition])) :
        (⟨qcatSections p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨qcatSections p₂, inferInstance⟩) =
      ObjectProperty.homMk (qcatSectionsMap h hhp) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · simp [qcatSectionsMap]
    · simp [qcatSectionsMap]
  dsimp only at hpb ⊢
  rwa [heq] at hpb

private lemma uncurry_qcatSectionsIdVertex {B X : SSet.{u}} (f : X ⟶ (Δ[0] : SSet.{u})) :
    MonoidalClosed.uncurry (f ≫ qcatSectionsIdVertex B) =
      CartesianMonoidalCategory.fst B X := by
  rw [MonoidalClosed.uncurry_natural_left, qcatSectionsIdVertex, MonoidalClosed.uncurry_curry]
  exact CartesianMonoidalCategory.whiskerLeft_fst B f

private lemma qcatSections_uncurry_proj {E B : SSet.{u}} (p : E ⟶ B) :
    MonoidalClosed.uncurry (pullback.snd (qcatSectionsIdVertex B) ((ihom B).map p)) ≫ p =
      CartesianMonoidalCategory.fst B (qcatSections p) := by
  rw [← MonoidalClosed.uncurry_natural_right, ← pullback.condition]
  exact uncurry_qcatSectionsIdVertex _

/-- Canonical isomorphism `pullback (fst B X) p ≅ E ⊗ X` for any `p : E ⟶ B` and `X`. -/
def pullbackFstIsoTensor {E B : SSet.{u}} (p : E ⟶ B) (X : SSet.{u}) :
    pullback (CartesianMonoidalCategory.fst B X) p ≅ E ⊗ X where
  hom := CartesianMonoidalCategory.lift
    (pullback.snd (CartesianMonoidalCategory.fst B X) p)
    (pullback.fst (CartesianMonoidalCategory.fst B X) p ≫ CartesianMonoidalCategory.snd B X)
  inv := pullback.lift (p ▷ X) (CartesianMonoidalCategory.fst E X) (by
    rw [CartesianMonoidalCategory.whiskerRight_fst])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [pullback.condition]
      · simp
    · simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp

/-- **Strict isomorphism `qcatSections (pStarProdProj p Q) ≅ (ihom E).obj Q`**:
sections of `p_* (p^* Q) ⟶ B` correspond strictly to maps `E ⟶ Q`. -/
def qcatSections_pStarProd_iso {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) :
    qcatSections (pStarProdProj p Q) ≅ (ihom E).obj Q where
  hom :=
    MonoidalClosed.curry
      ((pullbackFstIsoTensor p (qcatSections (pStarProdProj p Q))).inv ≫
        pStarProdEquiv p Q (CartesianMonoidalCategory.fst B (qcatSections (pStarProdProj p Q)))
          ⟨MonoidalClosed.uncurry (pullback.snd (qcatSectionsIdVertex B)
              ((ihom B).map (pStarProdProj p Q))),
            qcatSections_uncurry_proj (pStarProdProj p Q)⟩)
  inv :=
    pullback.lift
      (toDeltaZero ((ihom E).obj Q))
      (MonoidalClosed.curry
        ((pStarProdEquiv p Q (CartesianMonoidalCategory.fst B ((ihom E).obj Q))).symm
          ((pullbackFstIsoTensor p ((ihom E).obj Q)).hom ≫ (ihom.ev E).app Q)).1)
      (by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
          uncurry_qcatSectionsIdVertex]
        exact ((pStarProdEquiv p Q (CartesianMonoidalCategory.fst B ((ihom E).obj Q))).symm
          ((pullbackFstIsoTensor p ((ihom E).obj Q)).hom ≫ (ihom.ev E).app Q)).2.symm)
  hom_inv_id := by
    let S := qcatSections (pStarProdProj p Q)
    let s : S ⟶ (ihom B).obj (pStarProd p Q) :=
      pullback.snd (qcatSectionsIdVertex B) ((ihom B).map (pStarProdProj p Q))
    let ψ : pullback (CartesianMonoidalCategory.fst B S) p ⟶ Q :=
      pStarProdEquiv p Q (CartesianMonoidalCategory.fst B S)
        ⟨MonoidalClosed.uncurry s, qcatSections_uncurry_proj (pStarProdProj p Q)⟩
    let hHom : S ⟶ (ihom E).obj Q :=
      MonoidalClosed.curry ((pullbackFstIsoTensor p S).inv ≫ ψ)
    apply pullback.hom_ext
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have hSub : (⟨(B ◁ hHom) ≫
          ((pStarProdEquiv p Q (CartesianMonoidalCategory.fst B ((ihom E).obj Q))).symm
            ((pullbackFstIsoTensor p ((ihom E).obj Q)).hom ≫ (ihom.ev E).app Q)).1,
          by
            rw [Category.assoc,
              ((pStarProdEquiv p Q (CartesianMonoidalCategory.fst B ((ihom E).obj Q))).symm _).2,
              CartesianMonoidalCategory.whiskerLeft_fst]⟩ :
          { g : B ⊗ S ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = CartesianMonoidalCategory.fst B S }) =
          ⟨MonoidalClosed.uncurry s, qcatSections_uncurry_proj (pStarProdProj p Q)⟩ := by
        apply (pStarProdEquiv p Q (CartesianMonoidalCategory.fst B S)).injective
        rw [pStarProdEquiv_natural p Q (B ◁ hHom) (CartesianMonoidalCategory.whiskerLeft_fst B hHom)]
        rw [Equiv.apply_symm_apply]
        have hComm : pullback.lift
            (pullback.fst (CartesianMonoidalCategory.fst B S) p ≫ (B ◁ hHom))
            (pullback.snd (CartesianMonoidalCategory.fst B S) p)
            (by rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, pullback.condition]) ≫
            (pullbackFstIsoTensor p ((ihom E).obj Q)).hom =
            (pullbackFstIsoTensor p S).hom ≫ (E ◁ hHom) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [pullbackFstIsoTensor]
          · simp [pullbackFstIsoTensor]
        rw [← Category.assoc, hComm, Category.assoc]
        have hEv : (E ◁ hHom) ≫ (ihom.ev E).app Q = (pullbackFstIsoTensor p S).inv ≫ ψ := by
          exact MonoidalClosed.uncurry_curry ((pullbackFstIsoTensor p S).inv ≫ ψ)
        rw [hEv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact congrArg Subtype.val hSub
  inv_hom_id := by
    let H := (ihom E).obj Q
    let g := (pStarProdEquiv p Q (CartesianMonoidalCategory.fst B H)).symm
      ((pullbackFstIsoTensor p H).hom ≫ (ihom.ev E).app Q)
    let hInv : H ⟶ qcatSections (pStarProdProj p Q) :=
      pullback.lift (toDeltaZero H) (MonoidalClosed.curry g.1)
        (by
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
            uncurry_qcatSectionsIdVertex]
          exact g.2)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
    change (E ◁ hInv) ≫ MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
    rw [MonoidalClosed.uncurry_curry]
    have hNat : (E ◁ hInv) ≫ (pullbackFstIsoTensor p (qcatSections (pStarProdProj p Q))).inv =
        (pullbackFstIsoTensor p H).inv ≫
          pullback.lift
            (pullback.fst (CartesianMonoidalCategory.fst B H) p ≫ (B ◁ hInv))
            (pullback.snd (CartesianMonoidalCategory.fst B H) p)
            (by rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, pullback.condition]) := by
      apply pullback.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [pullbackFstIsoTensor]
        · simp [pullbackFstIsoTensor]
      · simp [pullbackFstIsoTensor]
    rw [← Category.assoc, hNat, Category.assoc]
    rw [← pStarProdEquiv_natural p Q (B ◁ hInv) (CartesianMonoidalCategory.whiskerLeft_fst B hInv)]
    have hg_eq : (⟨(B ◁ hInv) ≫
        MonoidalClosed.uncurry (pullback.snd (qcatSectionsIdVertex B)
          ((ihom B).map (pStarProdProj p Q))),
        by
          rw [Category.assoc, qcatSections_uncurry_proj, CartesianMonoidalCategory.whiskerLeft_fst]⟩ :
        { f : B ⊗ H ⟶ pStarProd p Q // f ≫ pStarProdProj p Q = CartesianMonoidalCategory.fst B H }) = g := by
      apply Subtype.ext
      dsimp only
      rw [← MonoidalClosed.uncurry_natural_left]
      dsimp only [hInv]
      rw [pullback.lift_snd, MonoidalClosed.uncurry_curry]
    rw [hg_eq]
    dsimp only [g]
    rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Strictly vertical edge marking** along any morphism `p : E ⟶ B`:
an edge `e` of `E` is marked when `p(e)` is degenerate AND `W.marked e`. -/
def strictVerticalEdgeMarking {E B : SSet.{u}} (p : E ⟶ B) (W : EdgeMarking E) :
    EdgeMarking E where
  marked e :=
    (∃ b : B _⦋0⦌, p.app (op ⦋1⦌) e = (SSet.Edge.id b).edge) ∧ W.marked e
  id_marked x :=
    ⟨⟨p.app (op ⦋0⦌) x, map_edge_id_vf p x⟩, W.id_marked x⟩

/-- The subcomplex `pStarProdMarked W p Q ⊆ pStarProd p Q` of simplices whose vertex fibers
invert the pulled-back marking `W`. -/
def pStarProdMarked {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u})
    [SSet.Quasicategory Q] : SSet.Subcomplex (pStarProd p Q) where
  obj U :=
    { x : (pStarProd p Q).obj U |
      ∀ i : Fin (U.unop.len + 1),
        let xi := (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op x
        InvertsMarkedEdges
          (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm xi.1) p) W)
          xi.2 }
  map {U V} α := by
    intro x hx j
    have hcomp : ((pStarProd p Q).map (α ≫ (SimplexCategory.const ⦋0⦌ V.unop j).op)) x =
        (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ V.unop j).op ((pStarProd p Q).map α x) :=
      ConcreteCategory.congr_hom
        ((pStarProd p Q).map_comp α (SimplexCategory.const ⦋0⦌ V.unop j).op) x
    have hconst : (SimplexCategory.const ⦋0⦌ V.unop j ≫ α.unop) =
        SimplexCategory.const ⦋0⦌ U.unop (α.unop.toOrderHom j) := by
      ext k; fin_cases k; rfl
    have heq : (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ V.unop j).op
        ((pStarProd p Q).map α x) =
        (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ U.unop (α.unop.toOrderHom j)).op x := by
      have hmor : α ≫ (SimplexCategory.const ⦋0⦌ V.unop j).op =
          (SimplexCategory.const ⦋0⦌ U.unop (α.unop.toOrderHom j)).op := by
        apply Quiver.Hom.unop_inj
        exact hconst
      rw [← hcomp, hmor]
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    rw [heq]
    exact hx (α.unop.toOrderHom j)

/-- Projection `pStarProdMarked W p Q ⟶ B`. -/
def pStarProdMarkedProj {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u})
    [SSet.Quasicategory Q] : (pStarProdMarked W p Q : SSet.{u}) ⟶ B :=
  (pStarProdMarked W p Q).ι ≫ pStarProdProj p Q

/-- Naturality of `pStarProd` under a map `φ : E₁ ⟶ E₂` over `B` (`φ ≫ p₂ = p₁`). -/
def pStarProdPrecomp {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) :
    pStarProd p₂ Q ⟶ pStarProd p₁ Q :=
  (pStarProdEquiv p₁ Q (pStarProdProj p₂ Q)).symm
    (pullback.lift
      (pullback.fst (pStarProdProj p₂ Q) p₁)
      (pullback.snd (pStarProdProj p₂ Q) p₁ ≫ φ)
      (by rw [Category.assoc, hφ, pullback.condition]) ≫
      pStarProdEquiv p₂ Q (pStarProdProj p₂ Q) ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩) |>.1

lemma pStarProdPrecomp_proj {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) :
    pStarProdPrecomp φ hφ Q ≫ pStarProdProj p₁ Q = pStarProdProj p₂ Q :=
  ((pStarProdEquiv p₁ Q (pStarProdProj p₂ Q)).symm _).2

/-- Compatibility of `qcatSections_pStarProd_iso` with `pStarProdPrecomp φ` and
`internalHomPrecomp φ Q`. -/
theorem qcatSectionsMap_pStarProdPrecomp_comm
    {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) :
    qcatSectionsMap (pStarProdPrecomp φ hφ Q) (pStarProdPrecomp_proj φ hφ Q) ≫
      (qcatSections_pStarProd_iso p₁ Q).hom =
    (qcatSections_pStarProd_iso p₂ Q).hom ≫ internalHomPrecomp φ Q := by
  let S₂ := qcatSections (pStarProdProj p₂ Q)
  let S₁ := qcatSections (pStarProdProj p₁ Q)
  let s₂ : S₂ ⟶ (ihom B).obj (pStarProd p₂ Q) :=
    pullback.snd (qcatSectionsIdVertex B) ((ihom B).map (pStarProdProj p₂ Q))
  let s₁ : S₁ ⟶ (ihom B).obj (pStarProd p₁ Q) :=
    pullback.snd (qcatSectionsIdVertex B) ((ihom B).map (pStarProdProj p₁ Q))
  let secMap : S₂ ⟶ S₁ := qcatSectionsMap (pStarProdPrecomp φ hφ Q) (pStarProdPrecomp_proj φ hφ Q)
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left]
  dsimp only [qcatSections_pStarProd_iso]
  rw [MonoidalClosed.uncurry_curry]
  change (E₁ ◁ secMap) ≫
      ((pullbackFstIsoTensor p₁ S₁).inv ≫
        pStarProdEquiv p₁ Q (CartesianMonoidalCategory.fst B S₁)
          ⟨MonoidalClosed.uncurry s₁, qcatSections_uncurry_proj (pStarProdProj p₁ Q)⟩) =
    MonoidalClosed.uncurry (MonoidalClosed.curry _ ≫ (MonoidalClosed.pre φ).app Q)
  rw [MonoidalClosed.uncurry_pre_app]
  rw [MonoidalClosed.uncurry_curry]
  change (E₁ ◁ secMap) ≫
      ((pullbackFstIsoTensor p₁ S₁).inv ≫
        pStarProdEquiv p₁ Q (CartesianMonoidalCategory.fst B S₁)
          ⟨MonoidalClosed.uncurry s₁, qcatSections_uncurry_proj (pStarProdProj p₁ Q)⟩) =
    (φ ▷ S₂) ≫ ((pullbackFstIsoTensor p₂ S₂).inv ≫
      pStarProdEquiv p₂ Q (CartesianMonoidalCategory.fst B S₂)
        ⟨MonoidalClosed.uncurry s₂, qcatSections_uncurry_proj (pStarProdProj p₂ Q)⟩)
  have hL : (E₁ ◁ secMap) ≫ (pullbackFstIsoTensor p₁ S₁).inv =
      (pullbackFstIsoTensor p₁ S₂).inv ≫
        pullback.lift
          (pullback.fst (CartesianMonoidalCategory.fst B S₂) p₁ ≫ (B ◁ secMap))
          (pullback.snd (CartesianMonoidalCategory.fst B S₂) p₁)
          (by rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, pullback.condition]) := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [pullbackFstIsoTensor]
      · simp [pullbackFstIsoTensor]
    · simp [pullbackFstIsoTensor]
  rw [← Category.assoc, hL, Category.assoc]
  rw [← pStarProdEquiv_natural p₁ Q (B ◁ secMap) (CartesianMonoidalCategory.whiskerLeft_fst B secMap)]
  have hSecEq : (⟨(B ◁ secMap) ≫ MonoidalClosed.uncurry s₁,
      by rw [Category.assoc, qcatSections_uncurry_proj, CartesianMonoidalCategory.whiskerLeft_fst]⟩ :
      { g : B ⊗ S₂ ⟶ pStarProd p₁ Q // g ≫ pStarProdProj p₁ Q = CartesianMonoidalCategory.fst B S₂ }) =
      ⟨MonoidalClosed.uncurry s₂ ≫ pStarProdPrecomp φ hφ Q,
        by rw [Category.assoc, pStarProdPrecomp_proj, qcatSections_uncurry_proj]⟩ := by
    apply Subtype.ext
    dsimp only
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_right]
    congr 1
    exact pullback.lift_snd _ _ _
  rw [hSecEq]
  rw [pStarProdEquiv_natural p₁ Q (MonoidalClosed.uncurry s₂)
    (qcatSections_uncurry_proj (pStarProdProj p₂ Q))
    ⟨pStarProdPrecomp φ hφ Q, pStarProdPrecomp_proj φ hφ Q⟩]
  dsimp only [pStarProdPrecomp]
  rw [Equiv.apply_symm_apply]
  have hNat2 := pStarProdEquiv_natural p₂ Q (MonoidalClosed.uncurry s₂)
    (qcatSections_uncurry_proj (pStarProdProj p₂ Q))
    ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩
  have hIdSub :
      (⟨MonoidalClosed.uncurry s₂ ≫ (⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩ :
          { g : pStarProd p₂ Q ⟶ pStarProd p₂ Q // g ≫ pStarProdProj p₂ Q = pStarProdProj p₂ Q }).1,
        by rw [Category.assoc, Category.id_comp, qcatSections_uncurry_proj]⟩ :
        { f : B ⊗ S₂ ⟶ pStarProd p₂ Q // f ≫ pStarProdProj p₂ Q = CartesianMonoidalCategory.fst B S₂ }) =
      ⟨MonoidalClosed.uncurry s₂, qcatSections_uncurry_proj (pStarProdProj p₂ Q)⟩ :=
    Subtype.ext (Category.comp_id _)
  rw [← hIdSub, hNat2]
  have hPbEq :
      (pullbackFstIsoTensor p₁ S₂).inv ≫
        pullback.lift
          (pullback.fst (CartesianMonoidalCategory.fst B S₂) p₁ ≫ MonoidalClosed.uncurry s₂)
          (pullback.snd (CartesianMonoidalCategory.fst B S₂) p₁)
          (by rw [Category.assoc, qcatSections_uncurry_proj, pullback.condition]) ≫
        pullback.lift
          (pullback.fst (pStarProdProj p₂ Q) p₁)
          (pullback.snd (pStarProdProj p₂ Q) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]) =
      (φ ▷ S₂) ≫ (pullbackFstIsoTensor p₂ S₂).inv ≫
        pullback.lift
          (pullback.fst (CartesianMonoidalCategory.fst B S₂) p₂ ≫ MonoidalClosed.uncurry s₂)
          (pullback.snd (CartesianMonoidalCategory.fst B S₂) p₂)
          (by rw [Category.assoc, qcatSections_uncurry_proj, pullback.condition]) := by
    apply pullback.hom_ext
    · simp only [pullbackFstIsoTensor, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hφ]
    · simp [pullbackFstIsoTensor]
  simpa only [Category.assoc] using
    congrArg (· ≫ pStarProdEquiv p₂ Q (pStarProdProj p₂ Q) ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩)
      hPbEq

end QCatSectionsAndPStarProdBridge

/-! ## Section 3: Arrow Source-Fiber Identification & Under-Slice Pullback Factorization -/

section ArrowSourceFiberUnderSliceBridge

/-- The fiber of `internalHomPrecomp (δ 1) Q : Fun(Δ[1], Q) ⟶ (Δ[0] ⟹ Q)` over the vertex
corresponding to `x : Q _⦋0⦌` is canonically isomorphic to `edgeSourceFiber Q x`. -/
def arrowSourceFiberIso (Q : SSet.{u}) (x : Q _⦋0⦌) :
    pullback
      (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj Q) ((ihomDeltaZeroIso Q).inv.app (op ⦋0⦌) x))
      (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) Q) ≅
    edgeSourceFiber Q x := by
  have hComp : internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) Q ≫
      (ihomDeltaZeroIso Q).hom = internalHomEdgeEval₀ Q := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
    rfl
  have hVert : endpointVertex ((ihom (Δ[0] : SSet.{u})).obj Q)
      ((ihomDeltaZeroIso Q).inv.app (op ⦋0⦌) x) ≫ (ihomDeltaZeroIso Q).hom =
      endpointVertex Q x := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change ((ihomDeltaZeroIso Q).hom.app U)
        ((((ihom (Δ[0] : SSet.{u})).obj Q).map (SimplexCategory.const U.unop ⦋0⦌ 0).op)
          ((ihomDeltaZeroIso Q).inv.app (op ⦋0⦌) x)) =
      Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x
    rw [NatTrans.naturality_apply (ihomDeltaZeroIso Q).hom]
    have hid := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) (ihomDeltaZeroIso Q).inv_hom_id) x
    exact congrArg (Q.map (SimplexCategory.const U.unop ⦋0⦌ 0).op) hid
  exact
    { hom :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
          rw [← hVert, ← hComp, ← Category.assoc, ← Category.assoc, pullback.condition])
      inv :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
          rw [← cancel_mono (ihomDeltaZeroIso Q).hom, Category.assoc, Category.assoc, hVert, hComp,
            pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }

/-- First factor of `edgeSourceFiberMap ell x` into the under-slice pullback
`pullback ell (edgeSourceFiberTarget L (ell x))`. -/
def edgeSourceFiberToTargetPullback {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    edgeSourceFiber A x ⟶ pullback ell (edgeSourceFiberTarget L (ell.app (op ⦋0⦌) x)) :=
  pullback.lift
    (edgeSourceFiberTarget A x)
    (edgeSourceFiberMap ell x)
    (by
      have hNat : (ihom (Δ[1] : SSet.{u})).map ell ≫ internalHomEdgeEval₁ L =
          internalHomEdgeEval₁ A ≫ ell := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f; rfl
      change edgeSourceFiberToHom A x ≫ internalHomEdgeEval₁ A ≫ ell =
        (edgeSourceFiberMap ell x ≫ edgeSourceFiberToHom L _) ≫ internalHomEdgeEval₁ L
      have hsnd : edgeSourceFiberMap ell x ≫ edgeSourceFiberToHom L (ell.app (op ⦋0⦌) x) =
          edgeSourceFiberToHom A x ≫ (ihom (Δ[1] : SSet.{u})).map ell :=
        pullback.lift_snd _ _ _
      rw [hsnd, Category.assoc, hNat])

/-- **Canonical factorization of the under-slice comparison map**:
`edgeSourceFiberMap ell x` factors as
`edgeSourceFiberToTargetPullback ell x ≫ pullback.snd ell (edgeSourceFiberTarget L (ell x))`. -/
theorem edgeSourceFiberMap_eq_comp_targetPullback
    {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    edgeSourceFiberMap ell x =
      edgeSourceFiberToTargetPullback ell x ≫
        pullback.snd ell (edgeSourceFiberTarget L (ell.app (op ⦋0⦌) x)) :=
  (pullback.lift_snd _ _ _).symm

/-- **Direct-DG under-slice localization reduction**:
for every vertex `x` of `directDGHomotopyCoherentNerveQCat`, the second factor
`pullback.snd directDGCoherentNerveToLocalizedQCatMap.hom (edgeSourceFiberTarget L (ell x))`
is unconditionally a mapping-quasicategory localization (by
`directDG_edgeSourceFiberTarget_pullback_mappingLocalization`), so `edgeSourceFiberMap` is a
mapping-quasicategory localization as soon as the first factor `edgeSourceFiberToTargetPullback`
is a `W`-localization equivalence. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_targetPullbackFactor
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hFirst :
      have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
        directDGHomotopyCoherentNerveQCat.property
      have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
        directDGEquivalenceForcingQCat.property
      have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
        quasicategory_of_leftFibration
          (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
      have : SSet.Quasicategory
          (edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
        quasicategory_of_leftFibration
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (pullback directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
        quasicategory_of_leftFibration
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
      IsWLocalizationEquivalence
        (pullbackEdgeMarkingAlong
          (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x) directDGQCatEdgeMarking)
        (pullbackEdgeMarkingAlong
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
          directDGQCatEdgeMarking)
        (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x)
        (fun e he ↦ by
          change directDGQCatEdgeMarking.marked
            ((edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x ≫
              pullback.fst _ _).app (op ⦋1⦌) e)
          rw [edgeSourceFiberToTargetPullback, pullback.lift_fst]
          exact he)) :
    have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x) directDGQCatEdgeMarking)
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
    directDGHomotopyCoherentNerveQCat.property
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x) :=
    quasicategory_of_leftFibration
      (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj x)
  have : SSet.Quasicategory
      (edgeSourceFiber directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_leftFibration
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
  have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.Quasicategory (pullback directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :=
    quasicategory_of_leftFibration
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))
  have hSecond := directDG_edgeSourceFiberTarget_pullback_mappingLocalization
    (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)
  have hComp := mappingLocalization_of_isWLocalizationEquivalence_comp
    (u := (ObjectProperty.homMk
      (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x) :
      (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)), inferInstance⟩))
    (v := (ObjectProperty.homMk
      (pullback.snd directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :
      (⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)), inferInstance⟩ :
          SSet.QCat.{1}) ⟶
        ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩))
    _ hFirst hSecond
  have hEq :
      ((ObjectProperty.homMk
        (edgeSourceFiberToTargetPullback directDGCoherentNerveToLocalizedQCatMap.hom x) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj x, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)), inferInstance⟩) ≫
      (ObjectProperty.homMk
        (pullback.snd directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))) :
        (⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)), inferInstance⟩ :
            SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x), inferInstance⟩)) =
      ObjectProperty.homMk (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom x) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (edgeSourceFiberMap_eq_comp_targetPullback
      directDGCoherentNerveToLocalizedQCatMap.hom x).symm
  rwa [hEq] at hComp

end ArrowSourceFiberUnderSliceBridge

/-! ## Section 4: Direct-DG Vertical-Fiber Localization Assembly -/

section DirectDGVerticalFiberLocalizationAssembly

/-- Unconditional inversion of `equivVerticalFiberEdgeMarking v directDGQCatEdgeMarking` by
`arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap`. -/
theorem directDG_arrowVertexBaseChangeFirstMap_inverts_equivVerticalFiberEdgeMarking
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v] :
    InvertsMarkedEdges (equivVerticalFiberEdgeMarking v directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap).hom :=
  arrowVertexBaseChangeFirstMap_inverts_equivVerticalFiberEdgeMarking
    directDGQCatEdgeMarking v directDGCoherentNerveToLocalizedQCatMap
    directDGQCat_invertsMarkedEdges

/-- Unconditional inversion of `strictVerticalFiberEdgeMarking v directDGQCatEdgeMarking` by
`arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap`. -/
theorem directDG_arrowVertexBaseChangeFirstMap_inverts_strictVerticalFiberEdgeMarking
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v] :
    InvertsMarkedEdges (strictVerticalFiberEdgeMarking v directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap).hom :=
  arrowVertexBaseChangeFirstMap_inverts_strictVerticalFiberEdgeMarking
    directDGQCatEdgeMarking v directDGCoherentNerveToLocalizedQCatMap
    directDGQCat_invertsMarkedEdges

/-- **Direct-DG vertical-fiber localization upgrade**:
for any vertex `v : Δ[0] ⟶ Δ[1]`, if `arrowVertexBaseChangeFirstMap v ell` is a
mapping-quasicategory localization at `strictVerticalFiberEdgeMarking v directDGQCatEdgeMarking`
and reflects `arrowVertexBaseChangeEdgeMarking`, then it is a full `W`-localization equivalence
for `pointwiseEdgeMarking Δ[1] directDGQCatEdgeMarking`. -/
theorem directDG_arrowVertexBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v]
    (hLocV : MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking v directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap))
    (hReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat v directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        ((arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
          directDGCoherentNerveToLocalizedQCatMap) F) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking v directDGQCatEdgeMarking
        directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v)
        directDGQCat_invertsMarkedEdges) :=
  isWLocalizationEquivalence_of_verticalFiberLocalization_and_reflection
    (strictVerticalFiberEdgeMarking_le_pointwise v directDGQCatEdgeMarking)
    (arrowVertexBaseChangeFirstMap v directDGCoherentNerveToLocalizedQCatMap)
    (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v)
      directDGQCat_invertsMarkedEdges)
    hLocV hReflect

/-- **End-to-end direct-DG arrow localization from source (`δ 1`) vertical-fiber localization,
reflection, and simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_sourceVerticalFiberLocalization_and_simplex_horn
    (hLocV : MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        ((arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_sourceBaseChange
    (directDG_arrowVertexBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hLocV hReflect)
    (directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hhorn)

/-- **End-to-end direct-DG arrow localization from target (`δ 0`) vertical-fiber localization,
reflection, and simplex inner-horn pullback equivalence**. -/
theorem directDG_mappingLocalization_arrow_of_targetVerticalFiberLocalization_and_simplex_horn
    (hLocV : MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        ((arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F)
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_arrow_of_targetBaseChange
    (directDG_arrowVertexBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hLocV hReflect)
    (directDG_arrowVertexBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) hhorn)

end DirectDGVerticalFiberLocalizationAssembly

end Infinity
end LeanLCAExactChallenge
