/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanLCAExactChallenge.Infinity.QCatFunctorLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGCalculusOfFractions

/-!
# Direct-DG Arrow, Corner, and Square Diagram Localization Bridge

This module connects `QCatFunctorLocalization` and `MetrizableDGCalculusOfFractions` for the
direct-DG localization map
`directDGCoherentNerveToLocalizedQCatMap : directDGHomotopyCoherentNerveQCat ⟶
  directDGEquivalenceForcingQCat`
with edge marking `directDGCoherentNerveEdgeMarking`.

Main results:
1. **Pointwise marking bridge & unconditional `Δ[0]` localization**: identifies
   `pointwiseDirectDGEdgeMarking K` with `pointwiseEdgeMarking K directDGCoherentNerveEdgeMarking`,
   lifts `InvertsMarkedEdges` to arbitrary shapes `K`, and proves unconditional mapping
   localization and `IsWhiskerLeftFullyFaithful` for `K = Δ[0]`.
2. **Canonical pushout base-change edge marking**: for any pushout `K = K₁ ⨿_{K₀} K₂` with
   `Mono g`, constructs `pushoutBaseChangeEdgeMarking f g W ell` on
   `pushoutBaseChangeQCat f g ell = Fun(K₁, A) ×_{Fun(K₀, L)} Fun(K₂, L)`, proving
   unconditionally that `pushoutBaseChangeFirstMap` preserves markings and
   `pushoutBaseChangeSecondMap` inverts markings.
3. **Unified arrow source/target base-change factorization (`Δ[1]`)**: instantiates the
   pushout base-change construction to `IsPushout.id_horiz (δ 1)` (source / left-roof) and
   `IsPushout.id_horiz (δ 0)` (target / right-roof), wiring directly into
   `mappingLocalization_functorQCatPostcomp_arrow_of_factorization` and
   `isWhiskerLeftFullyFaithful_functorQCatPostcomp_arrow_of_factorization`.
4. **Direct-DG `PullbackCornerShape`, `PushoutCornerShape`, and `SquareShape` reductions**:
   discharges the marking, marking-preservation, and marking-inversion obligations for
   `directDGCoherentNerveToLocalizedQCatMap` on `Δ[1]`, `PullbackCornerShape`,
   `PushoutCornerShape`, and `SquareShape`, producing the exact `IsWhiskerLeftFullyFaithful`
   fields required by `DirectDGDiagramLocalizationInput`.
-/

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open SSet
open scoped Simplicial

namespace LeanLCAExactChallenge
namespace Infinity

open MetrizableBoundedComplexes

section GeneralBaseChangeMarkings

private lemma edgeIsEquivalence_of_edge_eq_local {X : SSet.{u}} {a b c d : X _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (heq : e₁.edge = e₂.edge) (h₂ : EdgeIsEquivalence e₂) : EdgeIsEquivalence e₁ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, heq]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, heq]
  subst ha; subst hb
  have hE : e₁ = e₂ := SSet.Edge.ext heq
  exact hE ▸ h₂

private lemma pointwiseEdgeMarking_precomp_preserves {K₁ K₂ A : SSet.{u}}
    (W : EdgeMarking A) (i : K₁ ⟶ K₂) :
    ∀ e : ((ihom K₂).obj A) _⦋1⦌,
      (pointwiseEdgeMarking K₂ W).marked e →
        (pointwiseEdgeMarking K₁ W).marked ((internalHomPrecomp i A).app (op ⦋1⦌) e) := by
  intro e he k₁
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (internalHomPrecomp_comp_evaluationAtVertex (Q := A) i k₁) (op ⦋1⦌)) e
  change W.marked (((internalHomPrecomp i A) ≫ internalHomEvaluationAtVertex K₁ A k₁).app
    (op ⦋1⦌) e)
  rw [internalHomPrecomp_comp_evaluationAtVertex]
  exact he (i.app (op ⦋0⦌) k₁)

/-- Canonical edge marking on the pushout base-change quasicategory
`pushoutBaseChangeQCat f g ell = Fun(K₁, A) ×_{Fun(K₀, L)} Fun(K₂, L)`:
an edge is marked iff its projection to `Fun(K₁, A)` is pointwise `W`-marked and its
projection to `Fun(K₂, L)` is an equivalence. -/
noncomputable def pushoutBaseChangeEdgeMarking
    {K₀ K₁ K₂ : SSet.{u}} (f : K₀ ⟶ K₁) (g : K₀ ⟶ K₂) [Mono g]
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) :
    EdgeMarking (pushoutBaseChangeQCat f g ell).obj where
  marked e :=
    (pointwiseEdgeMarking K₁ W).marked
      ((pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
        (internalHomPrecomp g L.obj)).app (op ⦋1⦌) e) ∧
    EdgeIsEquivalence ((SSet.Edge.mk' e).map
      (pullback.snd ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
        (internalHomPrecomp g L.obj)))
  id_marked v := by
    constructor
    · have hmap := congrArg SSet.Edge.edge
        (SSet.Edge.map_id v
          (pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
            (internalHomPrecomp g L.obj)))
      change (pointwiseEdgeMarking K₁ W).marked
        ((SSet.Edge.id v).map
          (pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
            (internalHomPrecomp g L.obj))).edge
      rw [hmap]
      exact (pointwiseEdgeMarking K₁ W).id_marked _
    · have hmap := congrArg SSet.Edge.edge
        (SSet.Edge.map_id v
          (pullback.snd ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
            (internalHomPrecomp g L.obj)))
      exact edgeIsEquivalence_of_edge_eq_local hmap (edgeIsEquivalence_id _)

/-- `pushoutBaseChangeFirstMap hpo ell` unconditionally preserves markings from
`pointwiseEdgeMarking K W` to `pushoutBaseChangeEdgeMarking f g W ell` whenever `ell`
inverts `W`. -/
theorem pushoutBaseChangeFirstMap_preservesMarking
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    [Mono g] (hpo : IsPushout f g i' g')
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom) :
    ∀ e : ((ihom K).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking K W).marked e →
        (pushoutBaseChangeEdgeMarking f g W ell).marked
          ((pushoutBaseChangeFirstMap hpo ell).hom.app (op ⦋1⦌) e) := by
  intro e he
  constructor
  · change (pointwiseEdgeMarking K₁ W).marked
      (((pushoutBaseChangeFirstMap hpo ell).hom ≫
        pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
          (internalHomPrecomp g L.obj)).app (op ⦋1⦌) e)
    have hfst : (pushoutBaseChangeFirstMap hpo ell).hom ≫
        pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
          (internalHomPrecomp g L.obj) = internalHomPrecomp i' A.obj := by
      dsimp only [pushoutBaseChangeFirstMap, ObjectProperty.homMk]
      exact pullback.lift_fst _ _ _
    rw [hfst]
    exact pointwiseEdgeMarking_precomp_preserves W i' e he
  · have hcomp : (pushoutBaseChangeFirstMap hpo ell).hom ≫
        pullback.snd ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
          (internalHomPrecomp g L.obj) =
        internalHomPrecomp g' A.obj ≫ (ihom K₂).map ell.hom := by
      dsimp only [pushoutBaseChangeFirstMap]
      exact pullback.lift_snd _ _ _
    have hg' : (pointwiseEdgeMarking K₂ W).marked
        ((internalHomPrecomp g' A.obj).app (op ⦋1⦌) e) :=
      pointwiseEdgeMarking_precomp_preserves W g' e he
    have hinv := functorQCatPostcomp_invertsPointwiseMarkedEdges K₂ hEll _ hg'
    refine edgeIsEquivalence_of_edge_eq_local ?_ hinv
    change ((pushoutBaseChangeFirstMap hpo ell).hom ≫
        pullback.snd ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
          (internalHomPrecomp g L.obj)).app (op ⦋1⦌) e =
      (internalHomPrecomp g' A.obj ≫ (ihom K₂).map ell.hom).app (op ⦋1⦌) e
    rw [hcomp]
    rfl

/-- `pushoutBaseChangeSecondMap hpo ell` unconditionally inverts all marked edges in
`pushoutBaseChangeEdgeMarking f g W ell` whenever `ell` inverts `W`. -/
theorem pushoutBaseChangeSecondMap_invertsMarking
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    [Mono g] (hpo : IsPushout f g i' g')
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom) :
    InvertsMarkedEdges (pushoutBaseChangeEdgeMarking f g W ell)
      (pushoutBaseChangeSecondMap hpo ell).hom := by
  intro e he
  have : SSet.Quasicategory L.obj := L.property
  let phi : pullback ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
      (internalHomPrecomp g L.obj) ⟶ ((ihom K).obj L.obj) :=
    (pushoutBaseChangeSecondMap hpo ell).hom
  refine internalHomPointwiseEquivalence_general
    ((SSet.Edge.mk' e).map phi) (fun k ↦ ?_)
  let hpbL := ihom_isPullback_of_isPushout hpo L.obj
  rcases pushout_vertex_surjective hpo k with ⟨k₁, rfl⟩ | ⟨k₂, rfl⟩
  · have hev : phi ≫
        internalHomEvaluationAtVertex K L.obj (i'.app (op ⦋0⦌) k₁) =
        pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
          (internalHomPrecomp g L.obj) ≫
          internalHomEvaluationAtVertex K₁ A.obj k₁ ≫ ell.hom := by
      have hfst : phi ≫ internalHomPrecomp i' L.obj =
          pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
            (internalHomPrecomp g L.obj) ≫ (ihom K₁).map ell.hom :=
        hpbL.lift_fst _ _ _
      rw [← internalHomPrecomp_comp_evaluationAtVertex (Q := L.obj) i' k₁,
        ← Category.assoc, hfst, Category.assoc, internalHomEvaluationAtVertex_comp_map]
    have hEdgeEq :
        SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm (((SSet.Edge.mk' e).map phi).edge) ≫
            internalHomEvaluationAtVertex K L.obj (i'.app (op ⦋0⦌) k₁)) =
        ((SSet.Edge.mk' ((internalHomEvaluationAtVertex K₁ A.obj k₁).app (op ⦋1⦌)
          ((pullback.fst ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
            (internalHomPrecomp g L.obj)).app (op ⦋1⦌) e))).map ell.hom).edge := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hev (op ⦋1⦌)) e
    exact edgeIsEquivalence_of_edge_eq_local hEdgeEq (hEll _ (he.1 k₁))
  · have hev : phi ≫
        internalHomEvaluationAtVertex K L.obj (g'.app (op ⦋0⦌) k₂) =
        pullback.snd ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
          (internalHomPrecomp g L.obj) ≫
          internalHomEvaluationAtVertex K₂ L.obj k₂ := by
      have hsnd : phi ≫ internalHomPrecomp g' L.obj =
          pullback.snd ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
            (internalHomPrecomp g L.obj) :=
        hpbL.lift_snd _ _ _
      rw [← internalHomPrecomp_comp_evaluationAtVertex (Q := L.obj) g' k₂,
        ← Category.assoc, hsnd]
    have hEdgeEq :
        SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm (((SSet.Edge.mk' e).map phi).edge) ≫
            internalHomEvaluationAtVertex K L.obj (g'.app (op ⦋0⦌) k₂)) =
        (((SSet.Edge.mk' e).map
          (pullback.snd ((ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj)
            (internalHomPrecomp g L.obj))).map
          (internalHomEvaluationAtVertex K₂ L.obj k₂)).edge := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hev (op ⦋1⦌)) e
    exact edgeIsEquivalence_of_edge_eq_local hEdgeEq
      (EdgeIsEquivalence.map he.2 (internalHomEvaluationAtVertex K₂ L.obj k₂))

/-- **Arrow vertex base-change quasicategory** `Fun(Δ[0], A) ×_{Fun(Δ[0], L)} Fun(Δ[1], L)`
along a vertex inclusion `v : Δ[0] ⟶ Δ[1]` (taking `v = δ 1` for source / left-roof base change
and `v = δ 0` for target / right-roof base change). -/
noncomputable abbrev arrowVertexBaseChangeQCat
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) : SSet.QCat.{u} :=
  pushoutBaseChangeQCat (𝟙 (Δ[0] : SSet.{u})) v ell

/-- Canonical edge marking on `arrowVertexBaseChangeQCat v ell`. -/
noncomputable abbrev arrowVertexBaseChangeEdgeMarking
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) :
    EdgeMarking (arrowVertexBaseChangeQCat v ell).obj :=
  pushoutBaseChangeEdgeMarking (𝟙 (Δ[0] : SSet.{u})) v W ell

/-- First-stage map `Fun(Δ[1], A) ⟶ Fun(Δ[0], A) ×_{Fun(Δ[0], L)} Fun(Δ[1], L)` for an
arrow vertex base-change factorization. -/
noncomputable abbrev arrowVertexBaseChangeFirstMap
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    functorQCat (Δ[1] : SSet.{u}) A (@quasicategory_ihom (Δ[1] : SSet.{u}) A.obj A.property) ⟶
      arrowVertexBaseChangeQCat v ell :=
  pushoutBaseChangeFirstMap (IsPushout.id_horiz v) ell

/-- Second-stage map `Fun(Δ[0], A) ×_{Fun(Δ[0], L)} Fun(Δ[1], L) ⟶ Fun(Δ[1], L)` for an
arrow vertex base-change factorization. -/
noncomputable abbrev arrowVertexBaseChangeSecondMap
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    arrowVertexBaseChangeQCat v ell ⟶
      functorQCat (Δ[1] : SSet.{u}) L (@quasicategory_ihom (Δ[1] : SSet.{u}) L.obj L.property) :=
  pushoutBaseChangeSecondMap (IsPushout.id_horiz v) ell

/-- Strict factorization of `functorQCatPostcomp Δ[1] ell` through `arrowVertexBaseChangeQCat v ell`. -/
theorem arrowVertexBaseChange_factorization
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    arrowVertexBaseChangeFirstMap v ell ≫ arrowVertexBaseChangeSecondMap v ell =
      functorQCatPostcomp (Δ[1] : SSet.{u}) ell :=
  pushoutBaseChange_factorization (IsPushout.id_horiz v) ell

/-- **Arrow localization from vertex base-change**: instantiates
`mappingLocalization_functorQCatPostcomp_arrow_of_factorization` using the strict
source (`v = δ 1`) or target (`v = δ 0`) base-change factorization. -/
theorem mappingLocalization_functorQCatPostcomp_arrow_of_vertexBaseChange
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom)
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (arrowVertexBaseChangeEdgeMarking v W ell)
      (arrowVertexBaseChangeFirstMap v ell).hom
      (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking v W ell)
      (arrowVertexBaseChangeSecondMap v ell)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (functorQCatPostcomp (Δ[1] : SSet.{u}) ell) := by
  let (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  exact mappingLocalization_functorQCatPostcomp_arrow_of_factorization
    (arrowVertexBaseChangeFirstMap v ell)
    (arrowVertexBaseChangeSecondMap v ell)
    (eqToIso (arrowVertexBaseChange_factorization v ell))
    (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll)
    hFirst hSecond

/-- `IsWhiskerLeftFullyFaithful` corollary for `Δ[1]` from vertex base-change. -/
theorem isWhiskerLeftFullyFaithful_functorQCatPostcomp_arrow_of_vertexBaseChange
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom)
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (arrowVertexBaseChangeEdgeMarking v W ell)
      (arrowVertexBaseChangeFirstMap v ell).hom
      (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking v W ell)
      (arrowVertexBaseChangeSecondMap v ell)) :
    IsWhiskerLeftFullyFaithful (functorQCatPostcomp (Δ[1] : SSet.{u}) ell) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization (Δ[1] : SSet.{u})
    (mappingLocalization_functorQCatPostcomp_arrow_of_vertexBaseChange v hEll hFirst hSecond)

end GeneralBaseChangeMarkings

namespace MetrizableBoundedComplexes

section DirectDGArrowAndDiagramLocalization

/-- Alias for `directDGCoherentNerveEdgeMarking` typed explicitly on
`directDGHomotopyCoherentNerveQCat.obj` for seamless unification with `QCatFunctorLocalization`. -/
abbrev directDGQCatEdgeMarking : EdgeMarking directDGHomotopyCoherentNerveQCat.obj :=
  directDGCoherentNerveEdgeMarking

/-- Alias for `directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges` typed explicitly on
`directDGCoherentNerveToLocalizedQCatMap.hom`. -/
lemma directDGQCat_invertsMarkedEdges :
    InvertsMarkedEdges directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap.hom :=
  directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges

/-- `pointwiseDirectDGEdgeMarking K` coincides strictly with
`pointwiseEdgeMarking K directDGCoherentNerveEdgeMarking`. -/
theorem pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking (K : SSet.{1}) :
    pointwiseDirectDGEdgeMarking K =
      pointwiseEdgeMarking K directDGCoherentNerveEdgeMarking :=
  edgeMarking_ext (fun _ ↦ Iff.rfl)

/-- Postcomposition `functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap` inverts
`pointwiseDirectDGEdgeMarking K` for **any** simplicial set `K` (without requiring
`[SSet.Quasicategory K]`). -/
theorem directDG_functorQCatPostcomp_invertsPointwiseMarkedEdges_general (K : SSet.{1}) :
    InvertsMarkedEdges (pointwiseDirectDGEdgeMarking K)
      (functorQCatPostcomp K directDGCoherentNerveToLocalizedQCatMap).hom := by
  rw [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking]
  exact functorQCatPostcomp_invertsPointwiseMarkedEdges K
    (ell := directDGCoherentNerveToLocalizedQCatMap)
    directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges

/-- **Unconditional `Δ[0]` mapping localization** for `directDGCoherentNerveToLocalizedQCatMap`. -/
theorem directDG_mappingLocalization_functorQCatPostcomp_stdSimplexZero :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[0] : SSet.{1}))
      (functorQCatPostcomp (Δ[0] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) := by
  rw [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking]
  exact mappingLocalization_functorQCatPostcomp_stdSimplexZero
    directDGEquivalenceForcingMappingLocalizationProperty_direct

/-- **Unconditional `Δ[0]` left-whiskering full faithfulness** for
`directDGCoherentNerveToLocalizedQCatMap`. -/
theorem directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_stdSimplexZero :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[0] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[0] : SSet.{1}) directDG_mappingLocalization_functorQCatPostcomp_stdSimplexZero

/-- **Direct-DG arrow localization from source (`δ 1` / left-roof) base-change**:
reduces `functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap` being a
`pointwiseDirectDGEdgeMarking Δ[1]`-localization to the two-stage source base-change
`Fun(Δ[1], N_dg) ⟶ Fun(Δ[0], N_dg) ×_{Fun(Δ[0], L)} Fun(Δ[1], L) ⟶ Fun(Δ[1], L)`. -/
theorem directDG_mappingLocalization_functorQCatPostcomp_arrow_of_sourceBaseChange
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) := by
  rw [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking]
  exact mappingLocalization_functorQCatPostcomp_arrow_of_vertexBaseChange
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    directDGQCat_invertsMarkedEdges
    hFirst hSecond

/-- `IsWhiskerLeftFullyFaithful` for direct-DG arrows from source (`δ 1`) base-change. -/
theorem directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_arrow_of_sourceBaseChange
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[1] : SSet.{1})
    (directDG_mappingLocalization_functorQCatPostcomp_arrow_of_sourceBaseChange hFirst hSecond)

/-- **Direct-DG arrow localization from target (`δ 0` / right-roof) base-change**:
reduces `functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap` being a
`pointwiseDirectDGEdgeMarking Δ[1]`-localization to the two-stage target base-change
`Fun(Δ[1], N_dg) ⟶ Fun(Δ[0], N_dg) ×_{Fun(Δ[0], L)} Fun(Δ[1], L) ⟶ Fun(Δ[1], L)`. -/
theorem directDG_mappingLocalization_functorQCatPostcomp_arrow_of_targetBaseChange
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) := by
  rw [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking]
  exact mappingLocalization_functorQCatPostcomp_arrow_of_vertexBaseChange
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    directDGQCat_invertsMarkedEdges
    hFirst hSecond

/-- `IsWhiskerLeftFullyFaithful` for direct-DG arrows from target (`δ 0`) base-change. -/
theorem directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_arrow_of_targetBaseChange
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[1] : SSet.{1})
    (directDG_mappingLocalization_functorQCatPostcomp_arrow_of_targetBaseChange hFirst hSecond)

/-- **Direct-DG `PullbackCornerShape` localization**: discharges the intermediate marking
`pushoutBaseChangeEdgeMarking` and marking-preservation obligation `hFirstPres`. -/
theorem directDG_mappingLocalization_functorQCatPostcomp_pullbackCorner
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) := by
  rw [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking]
  exact mappingLocalization_functorQCatPostcomp_pullbackCorner
    (pushoutBaseChangeEdgeMarking
      (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
      directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
      directDGQCat_invertsMarkedEdges)
    hFirst hSecond

/-- `IsWhiskerLeftFullyFaithful` for direct-DG `PullbackCornerShape` (discharging
`DirectDGDiagramLocalizationInput.pullbackCornerPostcompFF`). -/
theorem directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_pullbackCorner
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    PullbackCornerShape.{1}
    (directDG_mappingLocalization_functorQCatPostcomp_pullbackCorner hFirst hSecond)

/-- **Direct-DG `PushoutCornerShape` localization**: discharges the intermediate marking
`pushoutBaseChangeEdgeMarking` and marking-preservation obligation `hFirstPres`. -/
theorem directDG_mappingLocalization_functorQCatPostcomp_pushoutCorner
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) := by
  rw [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking]
  exact mappingLocalization_functorQCatPostcomp_pushoutCorner
    (pushoutBaseChangeEdgeMarking
      (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
      directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
      directDGQCat_invertsMarkedEdges)
    hFirst hSecond

/-- `IsWhiskerLeftFullyFaithful` for direct-DG `PushoutCornerShape` (discharging
`DirectDGDiagramLocalizationInput.pushoutCornerPostcompFF`). -/
theorem directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_pushoutCorner
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    PushoutCornerShape.{1}
    (directDG_mappingLocalization_functorQCatPostcomp_pushoutCorner hFirst hSecond)

/-- **Direct-DG `SquareShape` localization** from iterating `Δ[1]` localization twice
(`mappingLocalization_functorQCatPostcomp_squareShape`). -/
theorem directDG_mappingLocalization_functorQCatPostcomp_squareShape
    (hIter : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1})
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGCoherentNerveEdgeMarking))
      (functorQCatPostcomp (Δ[1] : SSet.{1})
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) := by
  rw [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking]
  exact mappingLocalization_functorQCatPostcomp_squareShape
    (ell := directDGCoherentNerveToLocalizedQCatMap) hIter

/-- `IsWhiskerLeftFullyFaithful` for direct-DG `SquareShape` (discharging
`DirectDGDiagramLocalizationInput.squarePostcompFF`). -/
theorem directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_squareShape
    (hIter : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1})
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGCoherentNerveEdgeMarking))
      (functorQCatPostcomp (Δ[1] : SSet.{1})
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    SquareShape.{1}
    (directDG_mappingLocalization_functorQCatPostcomp_squareShape hIter)

/-- Alias for the pointwise edge marking on `functorQCat Δ[1] directDGHomotopyCoherentNerveQCat`,
matching the `SSet.QCat.obj` domain of `functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`. -/
noncomputable abbrev directDGArrowQCatEdgeMarking :
    EdgeMarking (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj :=
  pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking

/-- **Direct-DG `SquareShape` localization from iterated arrow vertex base-change**:
applies `mappingLocalization_functorQCatPostcomp_arrow_of_vertexBaseChange` to
`functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap` and passes the result
through `mappingLocalization_functorQCatPostcomp_squareShape`. -/
theorem directDG_mappingLocalization_functorQCatPostcomp_squareShape_of_vertexBaseChange
    (v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) [Mono v]
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking v directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap v
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v)
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges)))
    (hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking v directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeSecondMap v
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_squareShape
    (mappingLocalization_functorQCatPostcomp_arrow_of_vertexBaseChange v
      (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
        directDGQCat_invertsMarkedEdges)
      hFirst hSecond)

end DirectDGArrowAndDiagramLocalization

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
