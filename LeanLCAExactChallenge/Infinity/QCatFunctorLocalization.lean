/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.Localization
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.QCatUniversalReflection
import LeanLCAExactChallenge.Infinity.SSetDiagonalLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationStability
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCornerExtensions
import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceInternalHom
import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceTwoOfThree

/-!
# Functor-Category Localization Criteria for Quasicategories

This file develops general diagram-level localization criteria for quasicategories, focusing on
`functorQCatPostcomp K ell : Fun(K, A) ⟶ Fun(K, L)` with respect to the pointwise edge marking
`pointwiseEdgeMarking K W`:

1. **Section 1 (`PointwiseMarkingAndLocalizationStability`)**:
   - Defines `pointwiseEdgeMarking K W` on `(ihom K).obj A` and proves unconditionally (for any
     simplicial set `K`) that `functorQCatPostcomp K ell` inverts `pointwiseEdgeMarking K W`
     whenever `ell` inverts `W`.
   - Defines `IsWLocalizationEquivalence` and proves general closure/transfer principles for
     `MappingQuasicategoryLocalizationProperty`: marking extensionality, left-composition with
     `IsWLocalizationEquivalence`, strict-isomorphism transfer, `2`-isomorphism invariance,
     localization factorization equivalence (`ell ≅ q ≫ f`), and `IsWhiskerLeftFullyFaithful`
     extraction.
2. **Section 2 (`ShapeFunctorialityAndTensorReduction`)**:
   - Proves invariance of `MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K W)
     (functorQCatPostcomp K ell)` under simplicial-set isomorphisms `K₁ ≅ K₂`.
   - Proves the `K = Δ[0]` base case directly from `MappingQuasicategoryLocalizationProperty W ell`.
   - Proves the tensor-product reduction `K₁ ⊗ K₂` via `ihomTensorIso`, and constructs the
     explicit isomorphism `squareShapeIsoDelta1TensorDelta1 : SquareShape ≅ Δ[1] ⊗ Δ[1]`,
     reducing `SquareShape` to iterating `Δ[1]` twice.
3. **Section 3 (`MarkedRetractionAndReflectiveLocalization`)**:
   - Proves that any marked deformation retraction (`ell : A ⟶ L`, `r : L ⟶ A` with
     `r ≫ ell = 𝟙 L` and a `W`-marked homotopy between `𝟙 A` and `ell ≫ r`) satisfies
     `MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K W)
     (functorQCatPostcomp K ell)` for **every** simplicial set `K`.
   - Specializes this unconditionally to `ReflectiveAdjointData A P` from
     `QCatUniversalReflection`.
4. **Section 4 (`PushoutShapePullbackDecomposition`)**:
   - Proves that any pushout square `K = K₁ ⨿_{K₀} K₂` in `SSet` maps under `(ihom -).obj Q` to
     a strict pullback square in `SSet`, and characterizes `pointwiseEdgeMarking K W` on the
     two legs.
   - Proves the general two-step pullback localization theorem (`P --α--> M --β--> P'`) for a
     morphism of cospans of quasicategories with `QCatIsofibration` right legs.
   - Specializes this to arbitrary mono-pushout shapes `K = K₁ ⨿_{K₀} K₂` and directly to
     `PullbackCornerShape` and `PushoutCornerShape`.
5. **Section 5 (`ArrowAndRoofLocalizationCriteria`)**:
   - Formulates clean general criteria for `K = Δ[1]`, `PullbackCornerShape`,
     `PushoutCornerShape`, and `SquareShape` via roof / marked-equivalence factorizations and
     base-change stability of localizations, directly ready to be instantiated with calculus of
     fractions and left-fibration pullback invariance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed
open MetrizableBoundedComplexes (functorQCatPostcomp)

/-! ## Section 1: Pointwise Edge Markings, `W`-Localization Equivalences, and Basic Stability -/

section PointwiseMarkingAndLocalizationStability

/-- Naturality of vertex evaluation `internalHomEvaluationAtVertex` with respect to
postcomposition `(ihom K).map f`. -/
theorem internalHomEvaluationAtVertex_comp_map {K X Y : SSet.{u}}
    (f : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map f ≫ internalHomEvaluationAtVertex K Y k =
      internalHomEvaluationAtVertex K X k ≫ f := by
  dsimp only [internalHomEvaluationAtVertex]
  have h1 : (ihom K).map f ≫ (λ_ ((ihom K).obj Y)).inv =
      (λ_ ((ihom K).obj X)).inv ≫ (𝟙_ SSet.{u} ◁ (ihom K).map f) :=
    MonoidalCategory.leftUnitor_inv_naturality ((ihom K).map f)
  have h2 : (𝟙_ SSet.{u} ◁ (ihom K).map f) ≫
      ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj Y)) =
      ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj X)) ≫ (K ◁ (ihom K).map f) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact MonoidalCategory.whisker_exchange _ _
  calc
    (ihom K).map f ≫ (λ_ ((ihom K).obj Y)).inv ≫
        ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj Y)) ≫ (ihom.ev K).app Y
        = ((ihom K).map f ≫ (λ_ ((ihom K).obj Y)).inv) ≫
            ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj Y)) ≫ (ihom.ev K).app Y := by
          simp only [Category.assoc]
    _ = (λ_ ((ihom K).obj X)).inv ≫
          ((𝟙_ SSet.{u} ◁ (ihom K).map f) ≫
            ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj Y))) ≫ (ihom.ev K).app Y := by
          rw [h1]; simp only [Category.assoc]
    _ = (λ_ ((ihom K).obj X)).inv ≫
          ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj X)) ≫
          ((K ◁ (ihom K).map f) ≫ (ihom.ev K).app Y) := by
          rw [h2]; simp only [Category.assoc]
    _ = _ := by
          have hev : (K ◁ (ihom K).map f) ≫ (ihom.ev K).app Y = (ihom.ev K).app X ≫ f :=
            (ihom.ev K).naturality f
          rw [hev]; simp only [Category.assoc]

/-- Naturality of vertex evaluation `internalHomEvaluationAtVertex` with respect to
precomposition `internalHomPrecomp i Q`. -/
theorem internalHomPrecomp_comp_evaluationAtVertex {K L Q : SSet.{u}}
    (i : K ⟶ L) (k : K _⦋0⦌) :
    internalHomPrecomp i Q ≫ internalHomEvaluationAtVertex K Q k =
      internalHomEvaluationAtVertex L Q (i.app (op ⦋0⦌) k) := by
  dsimp only [internalHomPrecomp, internalHomEvaluationAtVertex]
  have h1 : (MonoidalClosed.pre i).app Q ≫ (λ_ ((ihom K).obj Q)).inv =
      (λ_ ((ihom L).obj Q)).inv ≫ (𝟙_ SSet.{u} ◁ (MonoidalClosed.pre i).app Q) :=
    MonoidalCategory.leftUnitor_inv_naturality _
  rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc]
  congr 1
  have h2 : (𝟙_ SSet.{u} ◁ (MonoidalClosed.pre i).app Q) ≫
      ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj Q)) =
      ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom L).obj Q)) ≫
        (K ◁ (MonoidalClosed.pre i).app Q) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact MonoidalCategory.whisker_exchange _ _
  rw [← Category.assoc, h2, Category.assoc]
  have hev : (K ◁ (MonoidalClosed.pre i).app Q) ≫ (ihom.ev K).app Q =
      (i ▷ (ihom L).obj Q) ≫ (ihom.ev L).app Q := by
    simp
  rw [hev, ← Category.assoc]
  congr 1
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [← MonoidalCategory.comp_whiskerRight]
  congr 1
  exact (unitHomEquiv_symm_natural i k).symm

/-- The pointwise edge marking on `(ihom K).obj A` induced by an edge marking `W` on `A`:
an edge in `Fun(K, A)` is marked iff its evaluation at every vertex `k : K _⦋0⦌` is marked in `W`. -/
def pointwiseEdgeMarking (K : SSet.{u}) {A : SSet.{u}} (W : EdgeMarking A) :
    EdgeMarking ((ihom K).obj A) where
  marked e := ∀ k : K _⦋0⦌, W.marked ((internalHomEvaluationAtVertex K A k).app (op ⦋1⦌) e)
  id_marked v k := by
    have hmap := congrArg SSet.Edge.edge
      (SSet.Edge.map_id v (internalHomEvaluationAtVertex K A k))
    change W.marked ((SSet.Edge.id v).map (internalHomEvaluationAtVertex K A k)).edge
    rw [hmap]
    exact W.id_marked _

@[simp]
theorem pointwiseEdgeMarking_marked_iff (K : SSet.{u}) {A : SSet.{u}} (W : EdgeMarking A)
    (e : ((ihom K).obj A) _⦋1⦌) :
    (pointwiseEdgeMarking K W).marked e ↔
      ∀ k : K _⦋0⦌, W.marked ((internalHomEvaluationAtVertex K A k).app (op ⦋1⦌) e) :=
  Iff.rfl

private lemma edgeIsEquivalence_of_edge_eq_local {X : SSet.{u}} {a b c d : X _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (heq : e₁.edge = e₂.edge) (h₂ : EdgeIsEquivalence e₂) : EdgeIsEquivalence e₁ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, heq]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, heq]
  subst ha; subst hb
  have hE : e₁ = e₂ := SSet.Edge.ext heq
  exact hE ▸ h₂

/-- Postcomposition `functorQCatPostcomp K ell` inverts `pointwiseEdgeMarking K W` for **any**
simplicial set `K` whenever `ell` inverts `W`. -/
theorem functorQCatPostcomp_invertsPointwiseMarkedEdges (K : SSet.{u})
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom) :
    InvertsMarkedEdges (pointwiseEdgeMarking K W) (functorQCatPostcomp K ell).hom := by
  intro e he
  refine internalHomPointwiseEquivalence_general
    ((SSet.Edge.mk' e).map (functorQCatPostcomp K ell).hom) (fun k ↦ ?_)
  have hyon : SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm
          (((SSet.Edge.mk' e).map (functorQCatPostcomp K ell).hom).edge) ≫
        internalHomEvaluationAtVertex K L.obj k) =
      (internalHomEvaluationAtVertex K L.obj k).app (op ⦋1⦌)
        (((ihom K).map ell.hom).app (op ⦋1⦌) e) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (internalHomEvaluationAtVertex_comp_map (K := K) ell.hom k) (op ⦋1⦌)) e
  have hEdgeEq :
      SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm
            (((SSet.Edge.mk' e).map (functorQCatPostcomp K ell).hom).edge) ≫
          internalHomEvaluationAtVertex K L.obj k) =
      ((SSet.Edge.mk' ((internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌) e)).map ell.hom).edge := by
    rw [hyon]
    exact hnat
  exact edgeIsEquivalence_of_edge_eq_local hEdgeEq (hEll _ (he k))

/-- A marking-preserving map `u : (X, WX) ⟶ (Y, WY)` of simplicial sets is a
*`W`-localization equivalence* if precomposition along `u` induces a bicategorical equivalence
`Fun_{WY}(Y, Q) ⟶ Fun_{WX}(X, Q)` for every quasicategory `Q`. -/
def IsWLocalizationEquivalence {X Y : SSet.{u}}
    (WX : EdgeMarking X) (WY : EdgeMarking Y)
    (u : X ⟶ Y) (hu : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (u.app (op ⦋1⦌) e)) : Prop :=
  ∀ Q : SSet.QCat.{u},
    IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking u hu Q)

theorem isWLocalizationEquivalence_id {X : SSet.{u}} (WX : EdgeMarking X) :
    IsWLocalizationEquivalence WX WX (𝟙 X) (fun _ h ↦ h) := by
  intro Q
  rw [relativeInternalHomPrecompQCatOfMarking_id]
  exact isBicategoricalEquivalence_of_strictIso (Iso.refl _)

theorem isWLocalizationEquivalence_comp {X Y Z : SSet.{u}}
    {WX : EdgeMarking X} {WY : EdgeMarking Y} {WZ : EdgeMarking Z}
    {u : X ⟶ Y} {v : Y ⟶ Z}
    (hu : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (u.app (op ⦋1⦌) e))
    (hv : ∀ e : Y _⦋1⦌, WY.marked e → WZ.marked (v.app (op ⦋1⦌) e))
    (hEqu : IsWLocalizationEquivalence WX WY u hu)
    (hEqv : IsWLocalizationEquivalence WY WZ v hv) :
    IsWLocalizationEquivalence WX WZ (u ≫ v) (fun e he ↦ hv _ (hu e he)) := by
  intro Q
  rw [← relativeInternalHomPrecompQCatOfMarking_comp u hu v hv Q]
  exact IsBicategoricalEquivalence.comp (hEqv Q) (hEqu Q)

theorem isWLocalizationEquivalence_of_iso {X Y : SSet.{u}}
    {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (e : X ≅ Y)
    (hforw : ∀ s : X _⦋1⦌, WX.marked s → WY.marked (e.hom.app (op ⦋1⦌) s))
    (hback : ∀ s : Y _⦋1⦌, WY.marked s → WX.marked (e.inv.app (op ⦋1⦌) s)) :
    IsWLocalizationEquivalence WX WY e.hom hforw :=
  fun Q ↦ isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso e hforw hback Q

/-- Extract the canonical bicategorical equivalence
`internalHomQCat L.obj Q.obj ⟶ relativeInternalHomQCat W Q.obj` from
`MappingQuasicategoryLocalizationProperty W ell`. -/
theorem mappingLocalization_canonical_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W ell.hom Q.obj hLoc.inverts) :
        internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
          relativeInternalHomQCat W Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W)) := by
  obtain ⟨d⟩ := hLoc.universal Q
  have hcomp : d.comparison = internalHomPrecompToRelative W ell.hom Q.obj hLoc.inverts := by
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
    rw [d.comparison_comp_inclusion, internalHomPrecompToRelative_comp_inclusion]
  have hObj :
      (ObjectProperty.homMk d.comparison :
        internalHomQCat L.obj Q.obj d.sourceQuasicategory ⟶
          relativeInternalHomQCat W Q.obj d.targetQuasicategory) =
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W ell.hom Q.obj hLoc.inverts) :
        internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
          relativeInternalHomQCat W Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W)) := by
    congr 1
  exact hObj ▸ d.isEquivalence

/-- Build `MappingQuasicategoryLocalizationProperty W ell` from the canonical relative
precomposition equivalence at every target quasicategory `Q`. -/
theorem mappingLocalization_of_canonical
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hInv : InvertsMarkedEdges W ell.hom)
    (hUniv : ∀ Q : SSet.QCat.{u},
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecompToRelative W ell.hom Q.obj hInv) :
          internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
            relativeInternalHomQCat W Q.obj
              (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W))) :
    MappingQuasicategoryLocalizationProperty W ell where
  inverts := hInv
  universal Q := ⟨MappingQuasicategoryLocalizationAt.ofCanonicalUnconditional W ell Q hInv (hUniv Q)⟩

/-- Extensionality of `EdgeMarking`: markings with the same predicate are equal. -/
theorem edgeMarking_ext {X : SSet.{u}} {W₁ W₂ : EdgeMarking X}
    (h : ∀ e : X _⦋1⦌, W₁.marked e ↔ W₂.marked e) : W₁ = W₂ := by
  cases W₁ with
  | mk m₁ _ =>
    cases W₂ with
    | mk m₂ _ =>
      have hm : m₁ = m₂ := funext fun e ↦ propext (h e)
      subst hm
      rfl

/-- `MappingQuasicategoryLocalizationProperty` depends only on the marked-edge predicate. -/
theorem mappingLocalization_of_marked_iff
    {A L : SSet.QCat.{u}} {W₁ W₂ : EdgeMarking A.obj} {ell : A ⟶ L}
    (h : ∀ e : A.obj _⦋1⦌, W₁.marked e ↔ W₂.marked e)
    (hLoc : MappingQuasicategoryLocalizationProperty W₁ ell) :
    MappingQuasicategoryLocalizationProperty W₂ ell :=
  edgeMarking_ext h ▸ hLoc

/-- Precomposing a localization with a `W`-localization equivalence yields a localization. -/
theorem mappingLocalization_of_isWLocalizationEquivalence_comp
    {A B L : SSet.QCat.{u}} {WA : EdgeMarking A.obj} {WB : EdgeMarking B.obj}
    {u : A ⟶ B} {v : B ⟶ L}
    (hu : ∀ e : A.obj _⦋1⦌, WA.marked e → WB.marked (u.hom.app (op ⦋1⦌) e))
    (hEqu : IsWLocalizationEquivalence WA WB u.hom hu)
    (hLoc : MappingQuasicategoryLocalizationProperty WB v) :
    MappingQuasicategoryLocalizationProperty WA (u ≫ v) := by
  have hInv : InvertsMarkedEdges WA (u ≫ v).hom := by
    intro e he
    have hv := hLoc.inverts (u.hom.app (op ⦋1⦌) e) (hu e he)
    exact edgeIsEquivalence_of_edge_eq_local
      (e₁ := (SSet.Edge.mk' e).map (u ≫ v).hom)
      (e₂ := (SSet.Edge.mk' (u.hom.app (op ⦋1⦌) e)).map v.hom) rfl hv
  refine mappingLocalization_of_canonical hInv fun Q ↦ ?_
  have hcomp :
      (ObjectProperty.homMk
          (internalHomPrecompToRelative WB v.hom Q.obj hLoc.inverts) :
          internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
            relativeInternalHomQCat WB Q.obj
              (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB)) ≫
        relativeInternalHomPrecompQCatOfMarking u.hom hu Q =
      (ObjectProperty.homMk
          (internalHomPrecompToRelative WA (u ≫ v).hom Q.obj hInv) :
          internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
            relativeInternalHomQCat WA Q.obj
              (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property WA)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
    change (internalHomPrecompToRelative WB v.hom Q.obj hLoc.inverts ≫
        relativeInternalHomPrecompOfMarking u.hom hu Q) ≫
        (relativeInternalHom WA Q.obj).ι =
      internalHomPrecompToRelative WA (u ≫ v).hom Q.obj hInv ≫
        (relativeInternalHom WA Q.obj).ι
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
      internalHomPrecompToRelative_comp_inclusion, internalHomPrecompToRelative_comp_inclusion]
    exact internalHomPrecomp_comp u.hom v.hom Q.obj
  rw [← hcomp]
  exact IsBicategoricalEquivalence.comp
    (mappingLocalization_canonical_isBicategoricalEquivalence hLoc Q) (hEqu Q)

/-- Transfer `MappingQuasicategoryLocalizationProperty` along a strict isomorphism on the left. -/
theorem mappingLocalization_of_strictIso_left
    {A' A L : SSet.QCat.{u}} {W' : EdgeMarking A'.obj} {W : EdgeMarking A.obj}
    (e : A' ≅ A) (ell : A ⟶ L)
    (hforw : ∀ s : A'.obj _⦋1⦌, W'.marked s → W.marked (e.hom.hom.app (op ⦋1⦌) s))
    (hback : ∀ s : A.obj _⦋1⦌, W.marked s → W'.marked (e.inv.hom.app (op ⦋1⦌) s))
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) :
    MappingQuasicategoryLocalizationProperty W' (e.hom ≫ ell) := by
  let eSSet : A'.obj ≅ A.obj :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg (·.hom) e.hom_inv_id
      inv_hom_id := congrArg (·.hom) e.inv_hom_id }
  exact mappingLocalization_of_isWLocalizationEquivalence_comp hforw
    (isWLocalizationEquivalence_of_iso eSSet hforw hback) hLoc

private lemma fullSubcomplex_reflects_edgeIsEquivalence {X : SSet.{u}}
    (W : EdgeMarking X) (Q : SSet.{u}) [SSet.Quasicategory Q]
    {u v : (relativeInternalHom W Q : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge u v)
    (he : EdgeIsEquivalence (e.map (relativeInternalHom W Q).ι)) :
    EdgeIsEquivalence e := by
  let _ : SSet.Quasicategory ((ihom X).obj Q) := quasicategory_ihom
  let _ : SSet.Quasicategory (relativeInternalHom W Q : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W
  let F := (SSet.hoFunctor.map (relativeInternalHom W Q).ι).toFunctor
  have _ : F.Full := fullSubcomplexOnVertices_hoFunctor_full ((ihom X).obj Q) _
  have _ : F.Faithful := fullSubcomplexOnVertices_hoFunctor_faithful ((ihom X).obj Q) _
  have _ : IsIso (F.map (edgeHomotopyClass e)) := by
    change IsIso ((SSet.Truncated.mapHomotopyCategory
      ((SSet.truncation 2).map (relativeInternalHom W Q).ι)).map
      (SSet.Truncated.HomotopyCategory.homMk e.toTruncated))
    rw [SSet.Truncated.mapHomotopyCategory_homMk]
    exact he
  exact isIso_of_fully_faithful F (edgeHomotopyClass e)

/-- General contravariant precomposition action `(ihom A).obj L ⟶ (ihom ((ihom L).obj Q)).obj ((ihom A).obj Q)`
for distinct simplicial sets `A, L, Q`. -/
private def internalHomPrecompositionActionGeneral (A L Q : SSet.{u}) :
    (ihom A).obj L ⟶
      (ihom ((ihom L).obj Q)).obj ((ihom A).obj Q) :=
  MonoidalClosed.curry
    ((β_ ((ihom L).obj Q) ((ihom A).obj L)).hom ≫
      MonoidalClosed.comp A L Q)

private lemma internalHomPrecompositionActionGeneral_vertex
    (A L Q : SSet.{u}) (f : A ⟶ L) :
    (internalHomPrecompositionActionGeneral A L Q).app (op (SimplexCategory.mk 0))
        (SSet.unitHomEquiv ((ihom A).obj L) (MonoidalClosed.curry' f)) =
      SSet.unitHomEquiv
        ((ihom ((ihom L).obj Q)).obj ((ihom A).obj Q))
        (MonoidalClosed.curry' (internalHomPrecomp f Q)) := by
  apply (SSet.unitHomEquiv
    ((ihom ((ihom L).obj Q)).obj ((ihom A).obj Q))).symm.injective
  have hnat :
      (SSet.unitHomEquiv ((ihom ((ihom L).obj Q)).obj ((ihom A).obj Q))).symm
        ((internalHomPrecompositionActionGeneral A L Q).app (op ⦋0⦌)
          (SSet.unitHomEquiv ((ihom A).obj L) (MonoidalClosed.curry' f))) =
      (SSet.unitHomEquiv ((ihom A).obj L)).symm
        (SSet.unitHomEquiv ((ihom A).obj L) (MonoidalClosed.curry' f)) ≫
        internalHomPrecompositionActionGeneral A L Q := by
    apply (SSet.unitHomEquiv _).injective
    simp [SSet.unitHomEquiv]
  rw [Equiv.symm_apply_apply, hnat]
  simp only [internalHomPrecompositionActionGeneral, internalHomPrecomp]
  rw [Equiv.symm_apply_apply, ← MonoidalClosed.curry_natural_left]
  unfold MonoidalClosed.curry'
  congr 1

private noncomputable def internalHomPrecompEdgeOfTwoIsoGeneral
    {A L : SSet.QCat.{u}} {f g : A ⟶ L} (a : f ≅ g) (Q : SSet.QCat.{u}) :
    SSet.Edge
      (SSet.unitHomEquiv
        ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
        (MonoidalClosed.curry' (internalHomPrecomp f.hom Q.obj)))
      (SSet.unitHomEquiv
        ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
        (MonoidalClosed.curry' (internalHomPrecomp g.hom Q.obj))) :=
  SSet.Edge.castEndpoints
    (internalHomPrecompositionActionGeneral_vertex A.obj L.obj Q.obj f.hom).symm
    (internalHomPrecompositionActionGeneral_vertex A.obj L.obj Q.obj g.hom).symm
    ((internalHomEdgeOfTwoIso a).map (internalHomPrecompositionActionGeneral A.obj L.obj Q.obj))

private theorem internalHomPrecompEdgeOfTwoIsoGeneral_isEquivalence
    {A L : SSet.QCat.{u}} {f g : A ⟶ L} (a : f ≅ g) (Q : SSet.QCat.{u}) :
    EdgeIsEquivalence (internalHomPrecompEdgeOfTwoIsoGeneral a Q) :=
  (internalHomEdgeOfTwoIso_isEquivalence a).map
      (internalHomPrecompositionActionGeneral A.obj L.obj Q.obj) |>.castEndpoints
        (internalHomPrecompositionActionGeneral_vertex A.obj L.obj Q.obj f.hom).symm
        (internalHomPrecompositionActionGeneral_vertex A.obj L.obj Q.obj g.hom).symm

/-- Invariance of `MappingQuasicategoryLocalizationProperty` under `2`-isomorphisms in `SSet.QCat`. -/
theorem mappingLocalization_of_twoIso
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell₁ ell₂ : A ⟶ L}
    (e : ell₁ ≅ ell₂)
    (hLoc : MappingQuasicategoryLocalizationProperty W ell₁) :
    MappingQuasicategoryLocalizationProperty W ell₂ := by
  have hInv₂ : InvertsMarkedEdges W ell₂.hom :=
    invertsMarkedEdges_of_twoIso e hLoc.inverts
  refine mappingLocalization_of_canonical hInv₂ fun Q ↦ ?_
  let _ : SSet.Quasicategory Q.obj := Q.property
  let _ : SSet.Quasicategory ((ihom L.obj).obj Q.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory (relativeInternalHom W Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W
  let f₁ : internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
      relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W) :=
    ObjectProperty.homMk (internalHomPrecompToRelative W ell₁.hom Q.obj hLoc.inverts)
  let f₂ : internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
      relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W) :=
    ObjectProperty.homMk (internalHomPrecompToRelative W ell₂.hom Q.obj hInv₂)
  let ι : relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W) ⟶
      internalHomQCat A.obj Q.obj (@quasicategory_ihom A.obj Q.obj Q.property) :=
    ObjectProperty.homMk (relativeInternalHom W Q.obj).ι
  have hPreEdge := internalHomPrecompEdgeOfTwoIsoGeneral_isEquivalence e Q
  let preEdge : SSet.Edge
      (SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
        (MonoidalClosed.curry' (f₁ ≫ ι).hom))
      (SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
        (MonoidalClosed.curry' (f₂ ≫ ι).hom)) := by
    refine SSet.Edge.castEndpoints ?_ ?_ (internalHomPrecompEdgeOfTwoIsoGeneral e Q)
    · exact congrArg (fun g ↦ SSet.unitHomEquiv _ (MonoidalClosed.curry' g))
        (internalHomPrecompToRelative_comp_inclusion W ell₁.hom Q.obj hLoc.inverts).symm
    · exact congrArg (fun g ↦ SSet.unitHomEquiv _ (MonoidalClosed.curry' g))
        (internalHomPrecompToRelative_comp_inclusion W ell₂.hom Q.obj hInv₂).symm
  have hPreEdgeEq : EdgeIsEquivalence preEdge := hPreEdge.castEndpoints _ _
  let eAmb : (Δ[1] : SSet.{u}) ⟶
      (ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj) :=
    SSet.yonedaEquiv.symm preEdge.edge
  let uAmb : ((ihom L.obj).obj Q.obj) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj Q.obj :=
    MonoidalClosed.uncurry eAmb
  have huAmb_range : SSet.Subcomplex.range uAmb ≤ relativeInternalHom W Q.obj := by
    let p0 : (Δ[0] : SSet.{u}) ⟶ 𝟙_ SSet.{u} :=
      CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})
    have hyon_unit : ∀ {X : SSet.{u}} (v : X _⦋0⦌),
        SSet.yonedaEquiv.symm v = p0 ≫ (SSet.unitHomEquiv X).symm v := by
      intro X v
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (Equiv.apply_symm_apply (SSet.unitHomEquiv X) v).symm
    have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ eAmb =
        p0 ≫ MonoidalClosed.curry' (f₁ ≫ ι).hom := by
      have hsrc : SSet.stdSimplex.δ (1 : Fin 2) ≫ eAmb =
          SSet.yonedaEquiv.symm
            (SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
              (MonoidalClosed.curry' (f₁ ≫ ι).hom)) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact preEdge.src_eq
      rw [hsrc, hyon_unit, Equiv.symm_apply_apply]
    have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ eAmb =
        p0 ≫ MonoidalClosed.curry' (f₂ ≫ ι).hom := by
      have htgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ eAmb =
          SSet.yonedaEquiv.symm
            (SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
              (MonoidalClosed.curry' (f₂ ≫ ι).hom)) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact preEdge.tgt_eq
      rw [htgt, hyon_unit, Equiv.symm_apply_apply]
    have hsrc_all : ∀ x0 : ((ihom L.obj).obj Q.obj) _⦋0⦌,
        uAmb.app (op ⦋0⦌) (x0, stdSimplex1Vertex0) = (f₁ ≫ ι).hom.app (op ⦋0⦌) x0 := by
      intro x0
      have hu0 := congrArg MonoidalClosed.uncurry hδ1
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left] at hu0
      rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry] at hu0
      let pt : (((ihom L.obj).obj Q.obj) ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ :=
        (x0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hu0 (op ⦋0⦌)) pt
      have hδ1v : (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro a; fin_cases a; rfl
      change uAmb.app (op ⦋0⦌)
          (x0, (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        (f₁ ≫ ι).hom.app (op ⦋0⦌) x0 at hpt
      rw [hδ1v] at hpt
      exact hpt
    have htgt_all : ∀ x0 : ((ihom L.obj).obj Q.obj) _⦋0⦌,
        uAmb.app (op ⦋0⦌) (x0, stdSimplex1Vertex1) = (f₂ ≫ ι).hom.app (op ⦋0⦌) x0 := by
      intro x0
      have hu1 := congrArg MonoidalClosed.uncurry hδ0
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left] at hu1
      rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry] at hu1
      let pt : (((ihom L.obj).obj Q.obj) ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ :=
        (x0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hu1 (op ⦋0⦌)) pt
      have hδ0v : (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro a; fin_cases a; rfl
      change uAmb.app (op ⦋0⦌)
          (x0, (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        (f₂ ≫ ι).hom.app (op ⦋0⦌) x0 at hpt
      rw [hδ0v] at hpt
      exact hpt
    have hgen : ∀ (u : ((ihom L.obj).obj Q.obj) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj Q.obj),
        (∀ x0, u.app (op ⦋0⦌) (x0, stdSimplex1Vertex0) = (f₁ ≫ ι).hom.app (op ⦋0⦌) x0) →
        (∀ x0, u.app (op ⦋0⦌) (x0, stdSimplex1Vertex1) = (f₂ ≫ ι).hom.app (op ⦋0⦌) x0) →
        SSet.Subcomplex.range u ≤ relativeInternalHom W Q.obj := by
      intro u hs ht
      rintro U _ ⟨p, rfl⟩ i
      let x0 : ((ihom L.obj).obj Q.obj) _⦋0⦌ :=
        ((ihom L.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.1
      let t0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
        (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2
      have hnat : ((ihom A.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          (u.app U p) = u.app (op ⦋0⦌) (x0, t0) :=
        (ConcreteCategory.congr_hom
          (u.naturality (SimplexCategory.const ⦋0⦌ U.unop i).op) p).symm
      change InvertsMarkedEdges W (internalHomVertexMap A.obj Q.obj
        (((ihom A.obj).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op (u.app U p)))
      rw [hnat]
      have ht_cases : t0 = stdSimplex1Vertex0 ∨ t0 = stdSimplex1Vertex1 := by
        have h01 : (SSet.stdSimplex.objEquiv t0).toOrderHom 0 = 0 ∨
            (SSet.stdSimplex.objEquiv t0).toOrderHom 0 = 1 := by
          generalize (SSet.stdSimplex.objEquiv t0).toOrderHom 0 = v
          fin_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h01 with h0 | h1
        · left; apply SSet.stdSimplex.ext; intro a; fin_cases a; exact h0
        · right; apply SSet.stdSimplex.ext; intro a; fin_cases a; exact h1
      rcases ht_cases with ht0 | ht1
      · rw [ht0, hs x0]; exact (f₁.hom.app (op ⦋0⦌) x0).property 0
      · rw [ht1, ht x0]; exact (f₂.hom.app (op ⦋0⦌) x0).property 0
    exact hgen uAmb hsrc_all htgt_all
  let uRel : ((ihom L.obj).obj Q.obj) ⊗ (Δ[1] : SSet.{u}) ⟶ (relativeInternalHom W Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift uAmb huAmb_range
  let eRelSimp : (Δ[1] : SSet.{u}) ⟶
      (ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u}) :=
    MonoidalClosed.curry uRel
  have heRel_comp : eRelSimp ≫ (ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι = eAmb := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact SSet.Subcomplex.lift_ι uAmb huAmb_range
  let eRel : SSet.Edge
      (SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u}))
        (MonoidalClosed.curry' f₁.hom))
      (SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u}))
        (MonoidalClosed.curry' f₂.hom)) :=
    { edge := SSet.yonedaEquiv eRelSimp
      src_eq := by
        change (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
            (SSet.yonedaEquiv eRelSimp)) = _
        apply (SSet.unitHomEquiv _).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
        have h0 : ((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
            (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
              (SSet.yonedaEquiv eRelSimp)) =
            SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
              (MonoidalClosed.curry' (f₁ ≫ ι).hom) := by
          have hnat := ConcreteCategory.congr_hom
            (((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).naturality
              (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv eRelSimp)
          have hmap : ((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).app (op ⦋1⦌)
              (SSet.yonedaEquiv eRelSimp) = preEdge.edge := by
            rw [← SSet.yonedaEquiv_comp, heRel_comp, Equiv.apply_symm_apply]
          simpa [SimplicialObject.δ, hmap] using hnat.trans preEdge.src_eq
        have h0' := congrArg (SSet.unitHomEquiv _).symm h0
        rw [Equiv.symm_apply_apply] at h0'
        have hnat_u :
            (SSet.unitHomEquiv _).symm
              (((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
                (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
                  (SSet.yonedaEquiv eRelSimp))) =
            (SSet.unitHomEquiv _).symm
              (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 1
                (SSet.yonedaEquiv eRelSimp)) ≫
              (ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι := by
          apply (SSet.unitHomEquiv _).injective; simp [SSet.unitHomEquiv]
        rw [hnat_u] at h0'
        have := congrArg MonoidalClosed.uncurry h0'
        rw [MonoidalClosed.uncurry_natural_right] at this
        simpa [ι, MonoidalClosed.curry', MonoidalClosed.uncurry_curry] using this
      tgt_eq := by
        change (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
            (SSet.yonedaEquiv eRelSimp)) = _
        apply (SSet.unitHomEquiv _).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
        have h1 : ((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
            (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
              (SSet.yonedaEquiv eRelSimp)) =
            SSet.unitHomEquiv ((ihom ((ihom L.obj).obj Q.obj)).obj ((ihom A.obj).obj Q.obj))
              (MonoidalClosed.curry' (f₂ ≫ ι).hom) := by
          have hnat := ConcreteCategory.congr_hom
            (((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).naturality
              (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv eRelSimp)
          have hmap : ((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).app (op ⦋1⦌)
              (SSet.yonedaEquiv eRelSimp) = preEdge.edge := by
            rw [← SSet.yonedaEquiv_comp, heRel_comp, Equiv.apply_symm_apply]
          simpa [SimplicialObject.δ, hmap] using hnat.trans preEdge.tgt_eq
        have h1' := congrArg (SSet.unitHomEquiv _).symm h1
        rw [Equiv.symm_apply_apply] at h1'
        have hnat_u :
            (SSet.unitHomEquiv _).symm
              (((ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι).app (op ⦋0⦌)
                (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
                  (SSet.yonedaEquiv eRelSimp))) =
            (SSet.unitHomEquiv _).symm
              (((ihom ((ihom L.obj).obj Q.obj)).obj (relativeInternalHom W Q.obj : SSet.{u})).δ 0
                (SSet.yonedaEquiv eRelSimp)) ≫
              (ihom ((ihom L.obj).obj Q.obj)).map (relativeInternalHom W Q.obj).ι := by
          apply (SSet.unitHomEquiv _).injective; simp [SSet.unitHomEquiv]
        rw [hnat_u] at h1'
        have := congrArg MonoidalClosed.uncurry h1'
        rw [MonoidalClosed.uncurry_natural_right] at this
        simpa [ι, MonoidalClosed.curry', MonoidalClosed.uncurry_curry] using this }
  have heRel_eq : EdgeIsEquivalence eRel := by
    refine internalHomPointwiseEquivalence_general
      (Q := relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W))
      eRel fun x ↦ ?_
    have hpt := hPreEdgeEq.map
      (internalHomEvaluationAtVertex ((ihom L.obj).obj Q.obj) ((ihom A.obj).obj Q.obj) x)
    have hι_edge :
        ((SSet.Edge.mk' (SSet.yonedaEquiv
            (SSet.yonedaEquiv.symm eRel.edge ≫
              internalHomEvaluationAtVertex ((ihom L.obj).obj Q.obj)
                (relativeInternalHom W Q.obj : SSet.{u}) x))).map
            (relativeInternalHom W Q.obj).ι).edge =
        (preEdge.map
          (internalHomEvaluationAtVertex ((ihom L.obj).obj Q.obj) ((ihom A.obj).obj Q.obj) x)).edge := by
      have h1 : SSet.yonedaEquiv.symm eRel.edge = eRelSimp := by
        exact Equiv.symm_apply_apply SSet.yonedaEquiv eRelSimp
      change (relativeInternalHom W Q.obj).ι.app (op ⦋1⦌) (SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm eRel.edge ≫
            internalHomEvaluationAtVertex ((ihom L.obj).obj Q.obj)
              (relativeInternalHom W Q.obj : SSet.{u}) x)) =
        (internalHomEvaluationAtVertex ((ihom L.obj).obj Q.obj) ((ihom A.obj).obj Q.obj) x).app
          (op ⦋1⦌) preEdge.edge
      rw [h1, ← SSet.yonedaEquiv_comp, Category.assoc,
        ← internalHomEvaluationAtVertex_comp_map (relativeInternalHom W Q.obj).ι x,
        ← Category.assoc, heRel_comp]
      rw [SSet.yonedaEquiv_comp]
      rw [Equiv.apply_symm_apply]
    exact fullSubcomplex_reflects_edgeIsEquivalence W Q.obj _
      (edgeIsEquivalence_of_edge_eq_local hι_edge hpt)
  let eTwo : f₁ ≅ f₂ :=
    twoIsoOfInternalHomEquivalenceEdge
      (X := internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property))
      (Y := relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W))
      eRel heRel_eq
  exact isBicategoricalEquivalence_of_twoIso eTwo
    (mappingLocalization_canonical_isBicategoricalEquivalence hLoc Q)

/-- **Localization factorization characterization**: if `q : A ⟶ A'` is a `W`-localization and
`ell : A ⟶ L` factors up to `2`-isomorphism as `ell ≅ q ≫ f`, then `ell` is a `W`-localization
if and only if `f : A' ⟶ L` is a bicategorical equivalence. -/
theorem mappingLocalization_iff_factorization_bicategoricalEquiv
    {A A' L : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {q : A ⟶ A'} {f : A' ⟶ L} {ell : A ⟶ L}
    (hq : MappingQuasicategoryLocalizationProperty W q)
    (e : ell ≅ q ≫ f) :
    MappingQuasicategoryLocalizationProperty W ell ↔ IsBicategoricalEquivalence f := by
  constructor
  · intro hEll
    have hqf : MappingQuasicategoryLocalizationProperty W (q ≫ f) :=
      mappingLocalization_of_twoIso e hEll
    have hfPre : ∀ Q : SSet.QCat.{u},
        IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp f.hom Q.obj) :
            internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
              internalHomQCat A'.obj Q.obj (@quasicategory_ihom A'.obj Q.obj Q.property)) := by
      intro Q
      have hcomp :
          (ObjectProperty.homMk (internalHomPrecomp f.hom Q.obj) :
              internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
                internalHomQCat A'.obj Q.obj (@quasicategory_ihom A'.obj Q.obj Q.property)) ≫
            (ObjectProperty.homMk (internalHomPrecompToRelative W q.hom Q.obj hq.inverts) :
              internalHomQCat A'.obj Q.obj (@quasicategory_ihom A'.obj Q.obj Q.property) ⟶
                relativeInternalHomQCat W Q.obj
                  (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W)) =
          (ObjectProperty.homMk (internalHomPrecompToRelative W (q ≫ f).hom Q.obj hqf.inverts) :
              internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
                relativeInternalHomQCat W Q.obj
                  (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W)) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
        change (internalHomPrecomp f.hom Q.obj ≫
            internalHomPrecompToRelative W q.hom Q.obj hq.inverts) ≫
            (relativeInternalHom W Q.obj).ι =
          internalHomPrecompToRelative W (q ≫ f).hom Q.obj hqf.inverts ≫
            (relativeInternalHom W Q.obj).ι
        rw [Category.assoc, internalHomPrecompToRelative_comp_inclusion,
          internalHomPrecompToRelative_comp_inclusion]
        exact internalHomPrecomp_comp q.hom f.hom Q.obj
      exact IsBicategoricalEquivalence.of_comp_right
        (mappingLocalization_canonical_isBicategoricalEquivalence hq Q)
        (hcomp ▸ mappingLocalization_canonical_isBicategoricalEquivalence hqf Q)
    have _ : (SSet.hoFunctor.map (internalHomPrecomp f.hom A'.obj)).toFunctor.IsEquivalence :=
      IsBicategoricalEquivalence.hoFunctor_isEquivalence (hfPre A')
    let idA' : (SSet.hoFunctor.obj ((ihom A'.obj).obj A'.obj)) :=
      SSet.HomotopyCategory.objEquiv.symm
        (SSet.unitHomEquiv ((ihom A'.obj).obj A'.obj) (MonoidalClosed.curry' (𝟙 A' : A' ⟶ A').hom))
    let gObj := ((SSet.hoFunctor.map (internalHomPrecomp f.hom A'.obj)).toFunctor).objPreimage idA'
    let gIso := ((SSet.hoFunctor.map (internalHomPrecomp f.hom A'.obj)).toFunctor).objObjPreimageIso idA'
    let g : L ⟶ A' :=
      ObjectProperty.homMk (internalHomVertexMap L.obj A'.obj (SSet.HomotopyCategory.objEquiv gObj))
    let _ : Category (A' ⟶ A') := SSet.QCat.bicategory.homCategory _ _
    let _ : Category (L ⟶ L) := SSet.QCat.bicategory.homCategory _ _
    have hfg : Nonempty (f ≫ g ≅ 𝟙 A') := by
      let _ : SSet.Quasicategory A'.obj := A'.property
      let _ : SSet.Quasicategory ((ihom A'.obj).obj A'.obj) := quasicategory_ihom
      have hEqVert :
          (SSet.hoFunctor.map (internalHomPrecomp f.hom A'.obj)).toFunctor.obj gObj =
          SSet.HomotopyCategory.objEquiv.symm
            (SSet.unitHomEquiv ((ihom A'.obj).obj A'.obj) (MonoidalClosed.curry' (f ≫ g).hom)) := by
        apply SSet.HomotopyCategory.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply (SSet.unitHomEquiv _).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry_injective
        have hu : MonoidalClosed.uncurry
            ((SSet.unitHomEquiv ((ihom A'.obj).obj A'.obj)).symm
              (SSet.HomotopyCategory.objEquiv
                ((SSet.hoFunctor.map (internalHomPrecomp f.hom A'.obj)).toFunctor.obj gObj))) =
            (ρ_ A'.obj).hom ≫ (f ≫ g).hom := by
          have h1 := internalHomVertexMap_precomp f.hom
            (SSet.HomotopyCategory.objEquiv gObj)
          dsimp only [internalHomVertexMap, MonoidalClosed.uncurry'] at h1
          have h2 := congrArg ((ρ_ A'.obj).hom ≫ ·) h1
          simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
          exact h2
        rw [hu]
        simp [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
      have hIso' :
          SSet.HomotopyCategory.objEquiv.symm
            (SSet.unitHomEquiv ((ihom A'.obj).obj A'.obj) (MonoidalClosed.curry' (f ≫ g).hom)) ≅
          SSet.HomotopyCategory.objEquiv.symm
            (SSet.unitHomEquiv ((ihom A'.obj).obj A'.obj) (MonoidalClosed.curry' (𝟙 A' : A' ⟶ A').hom)) :=
        (eqToIso hEqVert.symm).trans gIso
      obtain ⟨eEdge, heEdge⟩ :=
        homotopyCategory_homMk_surjective_of_quasicategory hIso'.hom
      let eFull : SSet.Edge
          (SSet.unitHomEquiv ((ihom A'.obj).obj A'.obj) (MonoidalClosed.curry' (f ≫ g).hom))
          (SSet.unitHomEquiv ((ihom A'.obj).obj A'.obj) (MonoidalClosed.curry' (𝟙 A' : A' ⟶ A').hom)) :=
        { edge := eEdge.edge
          src_eq := by simp [eEdge.src_eq]
          tgt_eq := by simp [eEdge.tgt_eq] }
      have heEq : EdgeIsEquivalence eFull := by
        change IsIso (SSet.Truncated.HomotopyCategory.homMk eFull.toTruncated)
        have htr : eFull.toTruncated = eEdge := by
          apply SSet.Truncated.Edge.ext
          rfl
        rw [htr, heEdge]
        infer_instance
      exact ⟨twoIsoOfInternalHomEquivalenceEdge (X := A') (Y := A') eFull heEq⟩
    obtain ⟨η⟩ := hfg
    have hFF : IsWhiskerLeftFullyFaithful f := by
      intro Q h₁ h₂
      have _ : (SSet.hoFunctor.map (internalHomPrecomp f.hom Q.obj)).toFunctor.IsEquivalence :=
        IsBicategoricalEquivalence.hoFunctor_isEquivalence (hfPre Q)
      exact whiskerLeft_bijective_of_hoFunctor_precomp_fullyFaithful f
        inferInstance inferInstance h₁ h₂
    let θ : f ≫ (g ≫ f) ≅ f ≫ (𝟙 L) :=
      (α_ f g f).symm ≪≫ (Bicategory.whiskerRightIso η f) ≪≫
        Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm
    obtain ⟨εHom, hεHom⟩ := (hFF L (g ≫ f) (𝟙 L)).2 θ.hom
    obtain ⟨εInv, hεInv⟩ := (hFF L (𝟙 L) (g ≫ f)).2 θ.inv
    have hεLR : εHom ≫ εInv = 𝟙 (g ≫ f) := by
      apply (hFF L (g ≫ f) (g ≫ f)).1
      dsimp only at hεHom hεInv ⊢
      rw [Bicategory.whiskerLeft_comp, hεHom, hεInv, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
    have hεRL : εInv ≫ εHom = 𝟙 (𝟙 L) := by
      apply (hFF L (𝟙 L) (𝟙 L)).1
      dsimp only at hεHom hεInv ⊢
      rw [Bicategory.whiskerLeft_comp, hεInv, hεHom, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
    let ε : g ≫ f ≅ 𝟙 L := { hom := εHom, inv := εInv, hom_inv_id := hεLR, inv_hom_id := hεRL }
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, rfl⟩
  · intro hf
    exact mappingLocalization_of_twoIso e.symm (hq.postcomp_of_bicategoricalEquivalence W q f hf)

/-- Immediate bridge from `MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K W)` to
`IsWhiskerLeftFullyFaithful (functorQCatPostcomp K ell)` for any simplicial set `K`. -/
theorem isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (K : SSet.{u}) {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K W)
      (functorQCatPostcomp K ell)) :
    IsWhiskerLeftFullyFaithful (functorQCatPostcomp K ell) :=
  mappingLocalization_isWhiskerLeftFullyFaithful hLoc

end PointwiseMarkingAndLocalizationStability

/-! ## Section 2: Shape Functoriality (`Δ[0]`, Shape Isomorphisms, Products `K₁ ⊗ K₂`, and `SquareShape`) -/

section ShapeFunctorialityAndTensorReduction

theorem functorQCatIsoOfShapeIso_natural {K₁ K₂ : SSet.{u}} (e : K₁ ≅ K₂)
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    functorQCatPostcomp K₂ ell ≫ (functorQCatIsoOfShapeIso e L).hom =
      (functorQCatIsoOfShapeIso e A).hom ≫ functorQCatPostcomp K₁ ell := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact ((MonoidalClosed.pre e.hom).naturality ell.hom).symm

/-- `MappingQuasicategoryLocalizationProperty` for `functorQCatPostcomp K ell` is invariant under
isomorphisms of diagram shapes `K₁ ≅ K₂`. -/
theorem mappingLocalization_functorQCatPostcomp_of_shapeIso
    {K₁ K₂ : SSet.{u}} (e : K₁ ≅ K₂) {A L : SSet.QCat.{u}}
    {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K₁ W)
      (functorQCatPostcomp K₁ ell)) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K₂ W)
      (functorQCatPostcomp K₂ ell) := by
  have h1 : MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K₂ W)
      ((functorQCatIsoOfShapeIso e A).hom ≫ functorQCatPostcomp K₁ ell) := by
    refine mappingLocalization_of_strictIso_left (functorQCatIsoOfShapeIso e A)
      (functorQCatPostcomp K₁ ell) ?_ ?_ hLoc
    · intro s hs k₁
      change W.marked ((internalHomPrecomp e.hom A.obj ≫
        internalHomEvaluationAtVertex K₁ A.obj k₁).app (op ⦋1⦌) s)
      rw [internalHomPrecomp_comp_evaluationAtVertex]
      exact hs (e.hom.app (op ⦋0⦌) k₁)
    · intro s hs k₂
      change W.marked ((internalHomPrecomp e.inv A.obj ≫
        internalHomEvaluationAtVertex K₂ A.obj k₂).app (op ⦋1⦌) s)
      rw [internalHomPrecomp_comp_evaluationAtVertex]
      exact hs (e.inv.app (op ⦋0⦌) k₂)
  have h2 := h1.postcomp_of_bicategoricalEquivalence _ _ (functorQCatIsoOfShapeIso e L).inv
    (isBicategoricalEquivalence_of_strictIso (functorQCatIsoOfShapeIso e L).symm)
  have heq : ((functorQCatIsoOfShapeIso e A).hom ≫ functorQCatPostcomp K₁ ell) ≫
      (functorQCatIsoOfShapeIso e L).inv = functorQCatPostcomp K₂ ell := by
    rw [← functorQCatIsoOfShapeIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact heq ▸ h2

/-- Base case `K = Δ[0]`: if `ell : A ⟶ L` is a `W`-localization, then
`functorQCatPostcomp Δ[0] ell` is a `pointwiseEdgeMarking Δ[0] W`-localization. -/
theorem mappingLocalization_functorQCatPostcomp_stdSimplexZero
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W)
      (functorQCatPostcomp (Δ[0] : SSet.{u}) ell) := by
  let eShape : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).uniqueUpToIso
      SSet.stdSimplex.isTerminalObj₀
  refine mappingLocalization_functorQCatPostcomp_of_shapeIso eShape ?_
  let eA := functorQCatUnitIso A
  let eL := functorQCatUnitIso L
  have hnat : functorQCatPostcomp (𝟙_ SSet.{u}) ell ≫ eL.hom = eA.hom ≫ ell := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (MonoidalClosed.unitNatIso (C := SSet.{u})).inv.naturality ell.hom
  have heval0 : ∀ (X : SSet.{u}) (k : (𝟙_ SSet.{u}) _⦋0⦌),
      internalHomEvaluationAtVertex (𝟙_ SSet.{u}) X k =
        (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := X)).hom := by
    intro X k
    have hk : (SSet.unitHomEquiv (𝟙_ SSet.{u})).symm k = 𝟙 (𝟙_ SSet.{u}) :=
      (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext _ _
    dsimp only [internalHomEvaluationAtVertex]
    rw [hk]
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rfl
  have h1 : MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking (𝟙_ SSet.{u}) W)
      (eA.hom ≫ ell) := by
    refine mappingLocalization_of_strictIso_left eA ell ?_ ?_ hLoc
    · intro s hs
      have h0 := hs PUnit.unit
      rw [heval0] at h0
      exact h0
    · intro s hs k
      rw [heval0]
      change W.marked ((eA.inv.hom ≫ eA.hom.hom).app (op ⦋1⦌) s)
      rw [show eA.inv.hom ≫ eA.hom.hom = 𝟙 A.obj from congrArg (·.hom) eA.inv_hom_id]
      exact hs
  have h2 := h1.postcomp_of_bicategoricalEquivalence _ _ eL.inv
    (isBicategoricalEquivalence_of_strictIso eL.symm)
  have heq : (eA.hom ≫ ell) ≫ eL.inv = functorQCatPostcomp (𝟙_ SSet.{u}) ell := by
    rw [← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact heq ▸ h2

/-- Vertex evaluation on `K₁ ⊗ K₂` factors through currying `ihomTensorIso K₁ K₂ X`. -/
theorem ihomTensorIso_comp_eval {K₁ K₂ X : SSet.{u}}
    (k₁ : K₁ _⦋0⦌) (k₂ : K₂ _⦋0⦌) :
    (ihomTensorIso K₁ K₂ X).hom ≫
        internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k₂ ≫
        internalHomEvaluationAtVertex K₁ X k₁ =
      internalHomEvaluationAtVertex (K₁ ⊗ K₂) X (k₁, k₂) := by
  have hk : (SSet.unitHomEquiv (K₁ ⊗ K₂)).symm (k₁, k₂) =
      (λ_ (𝟙_ SSet.{u})).inv ≫
        ((SSet.unitHomEquiv K₁).symm k₁ ⊗ₘ (SSet.unitHomEquiv K₂).symm k₂) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply (SSet.unitHomEquiv K₁).injective
      simp [SSet.unitHomEquiv]; rfl
    · apply (SSet.unitHomEquiv K₂).injective
      simp [SSet.unitHomEquiv]; rfl
  dsimp only [internalHomEvaluationAtVertex]
  rw [hk]
  have hL :
      (ihomTensorIso K₁ K₂ X).hom ≫
        ((λ_ ((ihom K₂).obj ((ihom K₁).obj X))).inv ≫
          ((SSet.unitHomEquiv K₂).symm k₂ ⊗ₘ 𝟙 ((ihom K₂).obj ((ihom K₁).obj X))) ≫
          (ihom.ev K₂).app ((ihom K₁).obj X)) =
      (λ_ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        ((SSet.unitHomEquiv K₂).symm k₂ ⊗ₘ (ihomTensorIso K₁ K₂ X).hom) ≫
        (ihom.ev K₂).app ((ihom K₁).obj X) := by
    rw [← Category.assoc, ← Category.assoc,
      MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
    congr 1
  rw [← Category.assoc, hL]
  have hev₂ : (K₂ ◁ (ihomTensorIso K₁ K₂ X).hom) ≫ (ihom.ev K₂).app ((ihom K₁).obj X) =
      MonoidalClosed.curry ((α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        (ihom.ev (K₁ ⊗ K₂)).app X) := by
    simp [ihomTensorIso]
  have hstep1 :
      ((SSet.unitHomEquiv K₂).symm k₂ ⊗ₘ (ihomTensorIso K₁ K₂ X).hom) ≫
        (ihom.ev K₂).app ((ihom K₁).obj X) =
      ((SSet.unitHomEquiv K₂).symm k₂ ▷ ((ihom (K₁ ⊗ K₂)).obj X)) ≫
        MonoidalClosed.curry ((α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
          (ihom.ev (K₁ ⊗ K₂)).app X) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hev₂]
  rw [Category.assoc, Category.assoc]
  rw [← Category.assoc ((SSet.unitHomEquiv K₂).symm k₂ ⊗ₘ (ihomTensorIso K₁ K₂ X).hom),
    hstep1]
  have hstep2 :
      MonoidalClosed.curry ((α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
          (ihom.ev (K₁ ⊗ K₂)).app X) ≫
        ((λ_ ((ihom K₁).obj X)).inv ≫
          ((SSet.unitHomEquiv K₁).symm k₁ ⊗ₘ 𝟙 ((ihom K₁).obj X)) ≫
          (ihom.ev K₁).app X) =
      (λ_ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        ((SSet.unitHomEquiv K₁).symm k₁ ▷ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)) ≫
        (α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        (ihom.ev (K₁ ⊗ K₂)).app X := by
    let c : K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X ⟶ (ihom K₁).obj X :=
      MonoidalClosed.curry ((α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
      (ihom.ev (K₁ ⊗ K₂)).app X)
    calc
      c ≫ (λ_ ((ihom K₁).obj X)).inv ≫
          ((SSet.unitHomEquiv K₁).symm k₁ ⊗ₘ 𝟙 ((ihom K₁).obj X)) ≫ (ihom.ev K₁).app X
          = (c ≫ (λ_ ((ihom K₁).obj X)).inv) ≫
              ((SSet.unitHomEquiv K₁).symm k₁ ⊗ₘ 𝟙 ((ihom K₁).obj X)) ≫ (ihom.ev K₁).app X := by
            simp only [Category.assoc]
      _ = (λ_ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)).inv ≫
            ((𝟙_ SSet.{u} ◁ c) ≫
              ((SSet.unitHomEquiv K₁).symm k₁ ▷ ((ihom K₁).obj X))) ≫ (ihom.ev K₁).app X := by
            rw [MonoidalCategory.leftUnitor_inv_naturality]
            simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
              Category.comp_id, Category.assoc]
      _ = (λ_ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)).inv ≫
            ((SSet.unitHomEquiv K₁).symm k₁ ▷ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)) ≫
            ((K₁ ◁ c) ≫ (ihom.ev K₁).app X) := by
            rw [MonoidalCategory.whisker_exchange]; simp only [Category.assoc]
      _ = _ := by
            have hc : (K₁ ◁ c) ≫ (ihom.ev K₁).app X =
                (α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫ (ihom.ev (K₁ ⊗ K₂)).app X := by
              simp [c]
            rw [hc]
  rw [Category.assoc, hstep2]
  have hleft :
      (λ_ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        ((SSet.unitHomEquiv K₂).symm k₂ ▷ ((ihom (K₁ ⊗ K₂)).obj X)) ≫
        (λ_ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        ((SSet.unitHomEquiv K₁).symm k₁ ▷ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)) ≫
        (α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv =
      (λ_ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        (((λ_ (𝟙_ SSet.{u})).inv ≫
          ((SSet.unitHomEquiv K₁).symm k₁ ⊗ₘ (SSet.unitHomEquiv K₂).symm k₂)) ⊗ₘ
          𝟙 ((ihom (K₁ ⊗ K₂)).obj X)) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
  calc
    (λ_ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        ((SSet.unitHomEquiv K₂).symm k₂ ▷ ((ihom (K₁ ⊗ K₂)).obj X)) ≫
        (λ_ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        ((SSet.unitHomEquiv K₁).symm k₁ ▷ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)) ≫
        (α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
        (ihom.ev (K₁ ⊗ K₂)).app X
        = ((λ_ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
            ((SSet.unitHomEquiv K₂).symm k₂ ▷ ((ihom (K₁ ⊗ K₂)).obj X)) ≫
            (λ_ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)).inv ≫
            ((SSet.unitHomEquiv K₁).symm k₁ ▷ (K₂ ⊗ (ihom (K₁ ⊗ K₂)).obj X)) ≫
            (α_ K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj X)).inv) ≫
          (ihom.ev (K₁ ⊗ K₂)).app X := by
          simp only [Category.assoc]
    _ = ((λ_ ((ihom (K₁ ⊗ K₂)).obj X)).inv ≫
          (((λ_ (𝟙_ SSet.{u})).inv ≫
            ((SSet.unitHomEquiv K₁).symm k₁ ⊗ₘ (SSet.unitHomEquiv K₂).symm k₂)) ⊗ₘ
            𝟙 ((ihom (K₁ ⊗ K₂)).obj X))) ≫
          (ihom.ev (K₁ ⊗ K₂)).app X := by rw [hleft]
    _ = _ := by simp only [Category.assoc]

/-- **Tensor-product shape reduction**: if `functorQCatPostcomp K₂ (functorQCatPostcomp K₁ ell)`
is a localization at the iterated pointwise marking, then `functorQCatPostcomp (K₁ ⊗ K₂) ell`
is a localization at `pointwiseEdgeMarking (K₁ ⊗ K₂) W`. -/
theorem mappingLocalization_functorQCatPostcomp_tensor
    (K₁ K₂ : SSet.{u}) {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking K₂ (pointwiseEdgeMarking K₁ W))
      (functorQCatPostcomp K₂ (functorQCatPostcomp K₁ ell))) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking (K₁ ⊗ K₂) W)
      (functorQCatPostcomp (K₁ ⊗ K₂) ell) := by
  let eA : functorQCat (K₁ ⊗ K₂) A (canonicalFunctorQuasicategory (K₁ ⊗ K₂) A) ≅
      functorQCat K₂ (functorQCat K₁ A (canonicalFunctorQuasicategory K₁ A))
        (canonicalFunctorQuasicategory K₂ _) :=
    { hom := ObjectProperty.homMk (ihomTensorIso K₁ K₂ A.obj).hom
      inv := ObjectProperty.homMk (ihomTensorIso K₁ K₂ A.obj).inv
      hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory (ihomTensorIso K₁ K₂ A.obj).hom_inv_id
      inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory (ihomTensorIso K₁ K₂ A.obj).inv_hom_id }
  let eL : functorQCat (K₁ ⊗ K₂) L (canonicalFunctorQuasicategory (K₁ ⊗ K₂) L) ≅
      functorQCat K₂ (functorQCat K₁ L (canonicalFunctorQuasicategory K₁ L))
        (canonicalFunctorQuasicategory K₂ _) :=
    { hom := ObjectProperty.homMk (ihomTensorIso K₁ K₂ L.obj).hom
      inv := ObjectProperty.homMk (ihomTensorIso K₁ K₂ L.obj).inv
      hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory (ihomTensorIso K₁ K₂ L.obj).hom_inv_id
      inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory (ihomTensorIso K₁ K₂ L.obj).inv_hom_id }
  have hnat : functorQCatPostcomp (K₁ ⊗ K₂) ell ≫ eL.hom =
      eA.hom ≫ functorQCatPostcomp K₂ (functorQCatPostcomp K₁ ell) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (MonoidalClosed.uncurry
        ((ihom (K₁ ⊗ K₂)).map ell.hom ≫ (ihomTensorIso K₁ K₂ L.obj).hom)) =
      MonoidalClosed.uncurry (MonoidalClosed.uncurry
        ((ihomTensorIso K₁ K₂ A.obj).hom ≫ (ihom K₂).map ((ihom K₁).map ell.hom)))
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right]
    dsimp only [ihomTensorIso]
    simp only [MonoidalClosed.uncurry_curry, Category.assoc]
    rw [MonoidalCategory.associator_inv_naturality_right_assoc]
    exact congrArg ((MonoidalCategory.associator K₁ K₂ ((ihom (K₁ ⊗ K₂)).obj A.obj)).inv ≫ ·)
      ((ihom.ev (K₁ ⊗ K₂)).naturality ell.hom)
  have h1 : MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking (K₁ ⊗ K₂) W)
      (eA.hom ≫ functorQCatPostcomp K₂ (functorQCatPostcomp K₁ ell)) := by
    refine mappingLocalization_of_strictIso_left eA
      (functorQCatPostcomp K₂ (functorQCatPostcomp K₁ ell)) ?_ ?_ hLoc
    · intro s hs k₂ k₁
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ihomTensorIso_comp_eval (X := A.obj) k₁ k₂) (op ⦋1⦌)) s
      exact h.symm ▸ hs (k₁, k₂)
    · intro s hs ⟨k₁, k₂⟩
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ihomTensorIso_comp_eval (X := A.obj) k₁ k₂) (op ⦋1⦌))
        ((ihomTensorIso K₁ K₂ A.obj).inv.app (op ⦋1⦌) s)
      change W.marked ((internalHomEvaluationAtVertex (K₁ ⊗ K₂) A.obj (k₁, k₂)).app (op ⦋1⦌)
        ((ihomTensorIso K₁ K₂ A.obj).inv.app (op ⦋1⦌) s))
      rw [← h]
      change W.marked ((internalHomEvaluationAtVertex K₁ A.obj k₁).app (op ⦋1⦌)
        ((internalHomEvaluationAtVertex K₂ ((ihom K₁).obj A.obj) k₂).app (op ⦋1⦌)
          (((ihomTensorIso K₁ K₂ A.obj).inv ≫ (ihomTensorIso K₁ K₂ A.obj).hom).app (op ⦋1⦌) s)))
      rw [(ihomTensorIso K₁ K₂ A.obj).inv_hom_id]
      exact hs k₂ k₁
  have h2 := h1.postcomp_of_bicategoricalEquivalence _ _ eL.inv
    (isBicategoricalEquivalence_of_strictIso eL.symm)
  have heq : (eA.hom ≫ functorQCatPostcomp K₂ (functorQCatPostcomp K₁ ell)) ≫ eL.inv =
      functorQCatPostcomp (K₁ ⊗ K₂) ell := by
    rw [← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact heq ▸ h2

local instance baseSquareIndexCategoryLoc : Category.{0} BaseSquareIndex :=
  Preorder.smallCategory BaseSquareIndex

local instance squareIndexCategoryLoc : Category.{0} SquareIndex.{u} :=
  CategoryTheory.uliftCategory BaseSquareIndex

/-- Explicit isomorphism `SquareShape.{u} ≅ Δ[1] ⊗ Δ[1]`. -/
def squareShapeIsoDelta1TensorDelta1 :
    SquareShape.{u} ≅ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) where
  hom :=
    { app := fun m ↦ ↾fun φ ↦
        (SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ (φ.obj i).down.1, fun _ _ h ↦ (φ.map (homOfLE h)).down.down.1⟩),
         SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ (φ.obj i).down.2, fun _ _ h ↦ (φ.map (homOfLE h)).down.down.2⟩))
      naturality := fun _ _ _ ↦ by ext φ; rfl }
  inv :=
    { app := fun m ↦ ↾fun p ↦
        { obj := fun i ↦ ULift.up
            ((SSet.stdSimplex.objEquiv p.1).toOrderHom i,
             (SSet.stdSimplex.objEquiv p.2).toOrderHom i)
          map := fun {i j} hij ↦ ULift.up (PLift.up (Prod.mk_le_mk.mpr
            ⟨(SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (leOfHom hij),
             (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom hij)⟩))
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ by ext p <;> rfl }
  hom_inv_id := by
    ext m φ <;> rfl
  inv_hom_id := by
    ext m p <;> (apply SSet.stdSimplex.ext; intro i; rfl)

/-- **`SquareShape` reduction**: `SquareShape` localization reduces to iterating `Δ[1]` twice. -/
theorem mappingLocalization_functorQCatPostcomp_squareShape
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W))
      (functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatPostcomp (Δ[1] : SSet.{u}) ell))) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking SquareShape.{u} W)
      (functorQCatPostcomp SquareShape.{u} ell) :=
  mappingLocalization_functorQCatPostcomp_of_shapeIso
    squareShapeIsoDelta1TensorDelta1.{u}.symm
    (mappingLocalization_functorQCatPostcomp_tensor (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) hLoc)

end ShapeFunctorialityAndTensorReduction

/-! ## Section 3: Marked Deformation Retractions & Reflective Localizations (All Shapes `K`) -/

section MarkedRetractionAndReflectiveLocalization

/-- **Marked deformation retraction criterion**: if `ell : A ⟶ L` inverts `W`, admits a strict
section `r : L ⟶ A` (`r ≫ ell = 𝟙 L`) with `ell ≫ r` preserving `W`, and admits a `W`-marked
homotopy `H : Δ[1] ⊗ A ⟶ A` between `𝟙 A` and `ell ≫ r`, then `ell` satisfies
`MappingQuasicategoryLocalizationProperty W ell`. -/
theorem mappingLocalization_of_markedRetraction
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hInv : InvertsMarkedEdges W ell.hom)
    (r : L ⟶ A) (hr : r ≫ ell = 𝟙 L)
    (her : ∀ e : A.obj _⦋1⦌, W.marked e → W.marked ((ell ≫ r).hom.app (op ⦋1⦌) e))
    (H : (Δ[1] : SSet.{u}) ⊗ A.obj ⟶ A.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 A.obj) ≫ H = 𝟙 A.obj)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A.obj) ≫ H = (ell ≫ r).hom)
    (hmark : ∀ x : A.obj _⦋0⦌,
      W.marked (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ A.obj).obj (op ⦋1⦌)))) :
    MappingQuasicategoryLocalizationProperty W ell := by
  refine mappingLocalization_of_canonical hInv fun Q ↦ ?_
  let _ : SSet.Quasicategory Q.obj := Q.property
  let _ : SSet.Quasicategory ((ihom L.obj).obj Q.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory (relativeInternalHom W Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory W
  let f : internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
      relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W) :=
    ObjectProperty.homMk (internalHomPrecompToRelative W ell.hom Q.obj hInv)
  let g : relativeInternalHomQCat W Q.obj
        (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W) ⟶
      internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) :=
    ObjectProperty.homMk ((relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp r.hom Q.obj)
  have hfg : f ≫ g = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecompToRelative W ell.hom Q.obj hInv ≫
        ((relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp r.hom Q.obj) = 𝟙 _
    rw [← Category.assoc, internalHomPrecompToRelative_comp_inclusion, internalHomPrecomp_comp,
      show r.hom ≫ ell.hom = 𝟙 L.obj from congrArg (·.hom) hr]
    simp [internalHomPrecomp]
  have hgf_eq : g ≫ f =
      relativeInternalHomPrecompQCatOfMarking (WX := W) (WY := W) (ell ≫ r).hom her Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W Q.obj).ι).1
    change ((relativeInternalHom W Q.obj).ι ≫ internalHomPrecomp r.hom Q.obj) ≫
        internalHomPrecompToRelative W ell.hom Q.obj hInv ≫ (relativeInternalHom W Q.obj).ι =
      relativeInternalHomPrecompOfMarking (WX := W) (WY := W) (ell ≫ r).hom her Q ≫
        (relativeInternalHom W Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion, relativeInternalHomPrecompOfMarking_comp_ι,
      Category.assoc, internalHomPrecomp_comp]
    rfl
  let _ : Category
      (relativeInternalHomQCat W Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W) ⟶
        relativeInternalHomQCat W Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W)) :=
    SSet.QCat.bicategory.homCategory _ _
  let _ : Category
      (internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property) ⟶
        internalHomQCat L.obj Q.obj (@quasicategory_ihom L.obj Q.obj Q.property)) :=
    SSet.QCat.bicategory.homCategory _ _
  let hIso := relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
    (WX := W) (WY := W) (fun _ h ↦ h) her H h0 h1 hmark Q
  let ε : g ≫ f ≅ 𝟙 _ :=
    (eqToIso hgf_eq) ≪≫ hIso.symm ≪≫ (eqToIso (relativeInternalHomPrecompQCatOfMarking_id W Q))
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hfg.symm) ε, rfl⟩

/-- **Functor-category marked deformation retraction**: under the same marked-retraction hypotheses
on `ell : A ⟶ L`, postcomposition `functorQCatPostcomp K ell` is a
`pointwiseEdgeMarking K W`-localization for **every** simplicial set `K`. -/
theorem mappingLocalization_functorQCatPostcomp_of_markedRetraction
    (K : SSet.{u}) {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hInv : InvertsMarkedEdges W ell.hom)
    (r : L ⟶ A) (hr : r ≫ ell = 𝟙 L)
    (her : ∀ e : A.obj _⦋1⦌, W.marked e → W.marked ((ell ≫ r).hom.app (op ⦋1⦌) e))
    (H : (Δ[1] : SSet.{u}) ⊗ A.obj ⟶ A.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 A.obj) ≫ H = 𝟙 A.obj)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A.obj) ≫ H = (ell ≫ r).hom)
    (hmark : ∀ x : A.obj _⦋0⦌,
      W.marked (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ A.obj).obj (op ⦋1⦌)))) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K W)
      (functorQCatPostcomp K ell) := by
  let rK := functorQCatPostcomp K r
  have hrK : rK ≫ functorQCatPostcomp K ell = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (ihom K).map r.hom ≫ (ihom K).map ell.hom = 𝟙 _
    rw [← (ihom K).map_comp, show r.hom ≫ ell.hom = 𝟙 L.obj from congrArg (·.hom) hr,
      (ihom K).map_id]
  have herK : ∀ e : ((ihom K).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking K W).marked e →
      (pointwiseEdgeMarking K W).marked
        ((functorQCatPostcomp K ell ≫ rK).hom.app (op ⦋1⦌) e) := by
    intro e he k
    have hcomp : (functorQCatPostcomp K ell ≫ rK).hom = (ihom K).map (ell ≫ r).hom := by
      change (ihom K).map ell.hom ≫ (ihom K).map r.hom = _
      rw [← (ihom K).map_comp]; rfl
    rw [hcomp]
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (internalHomEvaluationAtVertex_comp_map (K := K) (ell ≫ r).hom k) (op ⦋1⦌)) e
    change W.marked (((ihom K).map (ell ≫ r).hom ≫
      internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌) e)
    rw [internalHomEvaluationAtVertex_comp_map]
    exact her _ (he k)
  -- Build the induced homotopy `HK : Δ[1] ⊗ (ihom K).obj A.obj ⟶ (ihom K).obj A.obj` by currying
  -- `K ⊗ (Δ[1] ⊗ (ihom K).obj A.obj) ⟶ Δ[1] ⊗ (K ⊗ (ihom K).obj A.obj) ⟶ Δ[1] ⊗ A.obj ⟶ A.obj`.
  let HK : (Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj ⟶ (ihom K).obj A.obj :=
    MonoidalClosed.curry
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A.obj))
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj))
          (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
            CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A.obj)) ≫
          (ihom.ev K).app A.obj) ≫ H)
  have h0K : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
      (𝟙 ((ihom K).obj A.obj)) ≫ HK = 𝟙 ((ihom K).obj A.obj) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [HK]
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
    have hl : (K ◁ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
          (𝟙 ((ihom K).obj A.obj))) ≫
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A.obj))
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj))
            (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A.obj)) ≫
            (ihom.ev K).app A.obj) =
        (ihom.ev K).app A.obj ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 A.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl
      · rw [Category.assoc]
        have hid : (K ◁ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
            (𝟙 ((ihom K).obj A.obj))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj))
            (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A.obj)) =
          𝟙 (K ⊗ (ihom K).obj A.obj) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        dsimp only [Functor.id_obj]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc, hid, Category.id_comp]
        exact (Category.comp_id _).symm
    rw [hl, Category.assoc, h0]
    simp [MonoidalClosed.uncurry_eq]
  have h1K : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
      (𝟙 ((ihom K).obj A.obj)) ≫ HK = (functorQCatPostcomp K ell ≫ rK).hom := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [HK]
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
    have hl : (K ◁ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
          (𝟙 ((ihom K).obj A.obj))) ≫
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
            CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A.obj))
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj))
            (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A.obj)) ≫
            (ihom.ev K).app A.obj) =
        (ihom.ev K).app A.obj ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 A.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl
      · rw [Category.assoc]
        have hid : (K ◁ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
            (𝟙 ((ihom K).obj A.obj))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj))
            (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
              CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A.obj)) =
          𝟙 (K ⊗ (ihom K).obj A.obj) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        dsimp only [Functor.id_obj]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc, hid, Category.id_comp]
        exact (Category.comp_id _).symm
    rw [hl, Category.assoc, h1]
    change (ihom.ev K).app A.obj ≫ (ell.hom ≫ r.hom) =
      MonoidalClosed.uncurry ((ihom K).map ell.hom ≫ (ihom K).map r.hom)
    rw [← (ihom K).map_comp, MonoidalClosed.uncurry_eq]
    exact ((ihom.ev K).naturality (ell.hom ≫ r.hom)).symm
  have hmarkK : ∀ f : ((ihom K).obj A.obj) _⦋0⦌,
      (pointwiseEdgeMarking K W).marked (HK.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          ((ihom K).obj A.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op f) :
          ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj).obj (op ⦋1⦌))) := by
    intro f k
    have hevalHK : HK ≫ internalHomEvaluationAtVertex K A.obj k =
        ((𝟙 (Δ[1] : SSet.{u})) ⊗ₘ internalHomEvaluationAtVertex K A.obj k) ≫ H := by
      dsimp only [internalHomEvaluationAtVertex]
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
        Category.assoc, Category.assoc]
      have h2 : (𝟙_ SSet.{u} ◁ HK) ≫
          ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((ihom K).obj A.obj)) =
          ((SSet.unitHomEquiv K).symm k ⊗ₘ 𝟙 ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj)) ≫
            (K ◁ HK) := by
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
        exact MonoidalCategory.whisker_exchange _ _
      rw [← Category.assoc _ ((SSet.unitHomEquiv K).symm k ⊗ₘ _), h2, Category.assoc]
      have hevHK : (K ◁ HK) ≫ (ihom.ev K).app A.obj =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
              CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((ihom K).obj A.obj))
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj))
              (CartesianMonoidalCategory.snd K ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj) ≫
                CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((ihom K).obj A.obj)) ≫
              (ihom.ev K).app A.obj) ≫ H := by
        simp [HK]
      rw [hevHK, ← Category.assoc, ← Category.assoc]
      congr 1
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hevalHK (op ⦋1⦌))
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        ((ihom K).obj A.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op f) :
        ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj).obj (op ⦋1⦌))
    change W.marked ((HK ≫ internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌) _)
    rw [hpt]
    have hnatf := ConcreteCategory.congr_hom
      ((internalHomEvaluationAtVertex K A.obj k).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) f
    have harg :
        ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            ((ihom K).obj A.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op f) :
            ((Δ[1] : SSet.{u}) ⊗ (ihom K).obj A.obj).obj (op ⦋1⦌))) =
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            ((internalHomEvaluationAtVertex K A.obj k).app (op ⦋0⦌) f)) :
          ((Δ[1] : SSet.{u}) ⊗ A.obj).obj (op ⦋1⦌)) :=
      Prod.ext rfl hnatf
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, harg]
    exact hmark ((internalHomEvaluationAtVertex K A.obj k).app (op ⦋0⦌) f)
  exact mappingLocalization_of_markedRetraction
    (functorQCatPostcomp_invertsPointwiseMarkedEdges K hInv) rK hrK herK HK h0K h1K hmarkK

/-- The edge marking on `C` consisting of all `1`-simplices sent to equivalences by a
reflective localization `rad : ReflectiveAdjointData C P`. -/
def reflectiveEdgeMarking {C : SSet.QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    (rad : ReflectiveAdjointData C P) : EdgeMarking C.obj where
  marked e := EdgeIsEquivalence (SSet.Edge.mk' (rad.reflector.hom.app (op ⦋1⦌) e))
  id_marked x := by
    let _ : SSet.Quasicategory (fullSubQCat C P).obj := (fullSubQCat C P).property
    have hnat : (SSet.Edge.mk' (rad.reflector.hom.app (op ⦋1⦌) (SSet.Edge.id x).edge)).edge =
        (SSet.Edge.id (rad.reflector.hom.app (op ⦋0⦌) x)).edge :=
      ConcreteCategory.congr_hom
        (rad.reflector.hom.naturality (SimplexCategory.σ (0 : Fin 1)).op) x
    have hid : EdgeIsEquivalence
        (SSet.Edge.id (rad.reflector.hom.app (op ⦋0⦌) x)) := by
      change IsIso (edgeHomotopyClass (SSet.Edge.id (rad.reflector.hom.app (op ⦋0⦌) x)))
      simp [edgeHomotopyClass]
      exact IsIso.id _
    exact edgeIsEquivalence_of_edge_eq_local hnat hid

/-- **Reflective localization for all diagram shapes `K`**: if `rad : ReflectiveAdjointData C P`
is a reflective localization of quasicategories whose unit homotopy `rad.unitHomotopy` sends each
vertex `x : C _⦋0⦌` to a `reflectiveEdgeMarking rad`-marked edge, then for ANY simplicial set `K`,
`functorQCatPostcomp K rad.reflector : Fun(K, C) ⟶ Fun(K, fullSubQCat C P)` is a
`pointwiseEdgeMarking K (reflectiveEdgeMarking rad)`-localization. -/
theorem mappingLocalization_functorQCatPostcomp_of_reflectiveAdjointData
    (K : SSet.{u}) {C : SSet.QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    (rad : ReflectiveAdjointData C P)
    (hUnitMarked : ∀ x : C.obj _⦋0⦌,
      (reflectiveEdgeMarking rad).marked
        (rad.unitHomotopy.app (op ⦋1⦌)
          ((C.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :
            (C.obj ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌)))) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking K (reflectiveEdgeMarking rad))
      (functorQCatPostcomp K rad.reflector) := by
  let W := reflectiveEdgeMarking rad
  have hInv : InvertsMarkedEdges W rad.reflector.hom :=
    fun e he ↦ edgeIsEquivalence_of_edge_eq_local
      (e₁ := (SSet.Edge.mk' e).map rad.reflector.hom)
      (e₂ := SSet.Edge.mk' (rad.reflector.hom.app (op ⦋1⦌) e)) rfl he
  have her : ∀ e : C.obj _⦋1⦌, W.marked e →
      W.marked ((rad.reflector ≫ fullSubQCatIncl C P).hom.app (op ⦋1⦌) e) := by
    intro e he
    change EdgeIsEquivalence (SSet.Edge.mk'
      ((rad.reflector ≫ fullSubQCatIncl C P ≫ rad.reflector).hom.app (op ⦋1⦌) e))
    rw [rad.incl_comp_reflector, Category.comp_id]
    exact he
  let H : (Δ[1] : SSet.{u}) ⊗ C.obj ⟶ C.obj :=
    (β_ (Δ[1] : SSet.{u}) C.obj).hom ≫ rad.unitHomotopy
  have h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 C.obj) ≫ H =
      𝟙 C.obj := by
    have hl : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 C.obj) ≫
        (β_ (Δ[1] : SSet.{u}) C.obj).hom =
        (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalZero) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.stdSimplex.ext; intro i; rfl
    rw [← Category.assoc, hl, Category.assoc]
    exact rad.unitHomotopy_zero
  have h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 C.obj) ≫ H =
      (rad.reflector ≫ fullSubQCatIncl C P).hom := by
    have hl : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 C.obj) ≫
        (β_ (Δ[1] : SSet.{u}) C.obj).hom =
        (ρ_ C.obj).inv ≫ (C.obj ◁ EnrichedMappingCylinder.standardIntervalOne) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.stdSimplex.ext; intro i; rfl
    rw [← Category.assoc, hl, Category.assoc]
    exact rad.unitHomotopy_one
  have hmark : ∀ x : C.obj _⦋0⦌,
      W.marked (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          C.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ C.obj).obj (op ⦋1⦌))) := by
    intro x
    exact hUnitMarked x
  exact mappingLocalization_functorQCatPostcomp_of_markedRetraction K hInv
    (fullSubQCatIncl C P) rad.incl_comp_reflector her H h0 h1 hmark

end MarkedRetractionAndReflectiveLocalization

/-! ## Section 4: Pushout-Shape Pullback Decomposition (`PullbackCornerShape`, `PushoutCornerShape`, General Pushouts) -/

section PushoutShapePullbackDecomposition

/-- For any pushout `K = K₁ ⨿_{K₀} K₂` in `SSet.{u}` and any simplicial set `X`,
`internalHomPrecomp` turns the pushout into a pullback square of internal homs
`Fun(K, X) ≅ Fun(K₁, X) ×_{Fun(K₀, X)} Fun(K₂, X)`. -/
theorem ihom_isPullback_of_isPushout
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    (hpo : IsPushout f g i' g') (X : SSet.{u}) :
    IsPullback
      (internalHomPrecomp i' X) (internalHomPrecomp g' X)
      (internalHomPrecomp f X) (internalHomPrecomp g X) := by
  have hpre_comp : ∀ {U V W : SSet.{u}} (a : U ⟶ V) (b : V ⟶ W),
      internalHomPrecomp b X ≫ internalHomPrecomp a X = internalHomPrecomp (a ≫ b) X := by
    intro U V W a b
    apply MonoidalClosed.uncurry_injective
    simp [internalHomPrecomp, MonoidalClosed.uncurry_eq]
  have hw : internalHomPrecomp i' X ≫ internalHomPrecomp f X =
      internalHomPrecomp g' X ≫ internalHomPrecomp g X := by
    rw [hpre_comp, hpre_comp, hpo.w]
  have hcomp : ∀ (s : PullbackCone (internalHomPrecomp f X) (internalHomPrecomp g X)),
      ((MonoidalCategory.tensorRight s.pt).map f) ≫ MonoidalClosed.uncurry s.fst =
      ((MonoidalCategory.tensorRight s.pt).map g) ≫ MonoidalClosed.uncurry s.snd := by
    intro s
    have h1 : (f ▷ s.pt) ≫ MonoidalClosed.uncurry s.fst =
        MonoidalClosed.uncurry (s.fst ≫ internalHomPrecomp f X) := by
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp [internalHomPrecomp]
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
    have h2 : (g ▷ s.pt) ≫ MonoidalClosed.uncurry s.snd =
        MonoidalClosed.uncurry (s.snd ≫ internalHomPrecomp g X) := by
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp [internalHomPrecomp]
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
    change (f ▷ s.pt) ≫ MonoidalClosed.uncurry s.fst = (g ▷ s.pt) ≫ MonoidalClosed.uncurry s.snd
    rw [h1, h2, s.condition]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_)
  · intro s
    exact MonoidalClosed.curry ((hpo.map (MonoidalCategory.tensorRight s.pt)).desc
      (MonoidalClosed.uncurry s.fst) (MonoidalClosed.uncurry s.snd) (hcomp s))
  · intro s
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hev : (K₁ ◁ internalHomPrecomp i' X) ≫ (ihom.ev K₁).app X =
        (i' ▷ (ihom K).obj X) ≫ (ihom.ev K).app X := by
      simp [internalHomPrecomp]
    rw [hev, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    exact (hpo.map (MonoidalCategory.tensorRight s.pt)).inl_desc
      (MonoidalClosed.uncurry s.fst) (MonoidalClosed.uncurry s.snd) (hcomp s)
  · intro s
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hev : (K₂ ◁ internalHomPrecomp g' X) ≫ (ihom.ev K₂).app X =
        (g' ▷ (ihom K).obj X) ≫ (ihom.ev K).app X := by
      simp [internalHomPrecomp]
    rw [hev, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    exact (hpo.map (MonoidalCategory.tensorRight s.pt)).inr_desc
      (MonoidalClosed.uncurry s.fst) (MonoidalClosed.uncurry s.snd) (hcomp s)
  · intro s m hm1 hm2
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    refine (hpo.map (MonoidalCategory.tensorRight s.pt)).hom_ext ?_ ?_
    · rw [(hpo.map (MonoidalCategory.tensorRight s.pt)).inl_desc]
      rw [← hm1, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp [internalHomPrecomp]
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
    · rw [(hpo.map (MonoidalCategory.tensorRight s.pt)).inr_desc]
      rw [← hm2, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp [internalHomPrecomp]
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]

/-- Every `n`-simplex of a pushout `K = K₁ ⨿_{K₀} K₂` in `SSet.{u}` lies in the image of
`i' : K₁ ⟶ K` or `g' : K₂ ⟶ K`. -/
theorem pushout_simplex_surjective
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    (hpo : IsPushout f g i' g') (U : SimplexCategoryᵒᵖ) (k : K.obj U) :
    (∃ k₁ : K₁.obj U, i'.app U k₁ = k) ∨ (∃ k₂ : K₂.obj U, g'.app U k₂ = k) := by
  let S : K.Subcomplex := SSet.Subcomplex.range i' ⊔ SSet.Subcomplex.range g'
  let i₁ : K₁ ⟶ (S : SSet.{u}) := SSet.Subcomplex.lift i' le_sup_left
  let g₁ : K₂ ⟶ (S : SSet.{u}) := SSet.Subcomplex.lift g' le_sup_right
  have hw : f ≫ i₁ = g ≫ g₁ := by
    apply (cancel_mono S.ι).1
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι]
    exact hpo.w
  let sec : K ⟶ (S : SSet.{u}) := hpo.desc i₁ g₁ hw
  have hsec : sec ≫ S.ι = 𝟙 K := by
    refine hpo.hom_ext ?_ ?_
    · rw [← Category.assoc, hpo.inl_desc, SSet.Subcomplex.lift_ι, Category.comp_id]
    · rw [← Category.assoc, hpo.inr_desc, SSet.Subcomplex.lift_ι, Category.comp_id]
  have hmem : k ∈ S.obj U := by
    have hk : S.ι.app U (sec.app U k) = k :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hsec U) k
    rw [← hk]
    exact (sec.app U k).property
  exact hmem

/-- Every `0`-simplex of a pushout `K = K₁ ⨿_{K₀} K₂` in `SSet.{u}` lies in the image of
`i' : K₁ ⟶ K` or `g' : K₂ ⟶ K`. -/
theorem pushout_vertex_surjective
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    (hpo : IsPushout f g i' g') (k : K _⦋0⦌) :
    (∃ k₁ : K₁ _⦋0⦌, i'.app (op ⦋0⦌) k₁ = k) ∨ (∃ k₂ : K₂ _⦋0⦌, g'.app (op ⦋0⦌) k₂ = k) :=
  pushout_simplex_surjective hpo (op ⦋0⦌) k

/-- On a pushout shape `K = K₁ ⨿_{K₀} K₂`, an edge of `Fun(K, A)` is pointwise `W`-marked
if and only if its restrictions to `Fun(K₁, A)` and `Fun(K₂, A)` are pointwise `W`-marked. -/
theorem pointwiseEdgeMarking_of_isPushout_iff
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    (hpo : IsPushout f g i' g')
    {A : SSet.{u}} (W : EdgeMarking A) (e : ((ihom K).obj A) _⦋1⦌) :
    (pointwiseEdgeMarking K W).marked e ↔
      (pointwiseEdgeMarking K₁ W).marked ((internalHomPrecomp i' A).app (op ⦋1⦌) e) ∧
      (pointwiseEdgeMarking K₂ W).marked ((internalHomPrecomp g' A).app (op ⦋1⦌) e) := by
  constructor
  · intro he
    refine ⟨fun k₁ ↦ ?_, fun k₂ ↦ ?_⟩
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (internalHomPrecomp_comp_evaluationAtVertex (Q := A) i' k₁) (op ⦋1⦌)) e
      change W.marked ((internalHomPrecomp i' A ≫ internalHomEvaluationAtVertex K₁ A k₁).app (op ⦋1⦌) e)
      rw [h]; exact he (i'.app (op ⦋0⦌) k₁)
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (internalHomPrecomp_comp_evaluationAtVertex (Q := A) g' k₂) (op ⦋1⦌)) e
      change W.marked ((internalHomPrecomp g' A ≫ internalHomEvaluationAtVertex K₂ A k₂).app (op ⦋1⦌) e)
      rw [h]; exact he (g'.app (op ⦋0⦌) k₂)
  · rintro ⟨h1, h2⟩ k
    rcases pushout_vertex_surjective hpo k with ⟨k₁, rfl⟩ | ⟨k₂, rfl⟩
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (internalHomPrecomp_comp_evaluationAtVertex (Q := A) i' k₁) (op ⦋1⦌)) e
      rw [← h]; exact h1 k₁
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (internalHomPrecomp_comp_evaluationAtVertex (Q := A) g' k₂) (op ⦋1⦌)) e
      rw [← h]; exact h2 k₂

/-- The base-change intermediate quasicategory
`M := Fun(K₁, A) ×_{Fun(K₀, L)} Fun(K₂, L)` for a pushout shape `K = K₁ ⨿_{K₀} K₂`
with `Mono g` (so `Fun(K₂, L) ⟶ Fun(K₀, L)` is a `QCatIsofibration`). -/
noncomputable def pushoutBaseChangeQCat
    {K₀ K₁ K₂ : SSet.{u}} (f : K₀ ⟶ K₁) (g : K₀ ⟶ K₂) [Mono g]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) : SSet.QCat.{u} :=
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory ((ihom K₁).obj A.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom K₂).obj L.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom K₀).obj L.obj) := quasicategory_ihom
  let pL : (ihom K₂).obj L.obj ⟶ (ihom K₀).obj L.obj := internalHomPrecomp g L.obj
  have hpL : QCatIsofibration pL := qcatIsofibration_functorQCatRestriction g L
  let r₁ : (ihom K₁).obj A.obj ⟶ (ihom K₀).obj L.obj :=
    (ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj
  have _ : SSet.InnerFibration (pullback.fst r₁ pL) :=
    (qcatIsofibration_pullback_fst r₁ pL hpL).innerFibration
  ⟨pullback r₁ pL, SSet.quasicategory_of_innerFibration (pullback.fst r₁ pL)⟩

/-- The natural first-stage map `Fun(K, A) ⟶ Fun(K₁, A) ×_{Fun(K₀, L)} Fun(K₂, L)`
for a pushout `K = K₁ ⨿_{K₀} K₂` with `Mono g`. -/
noncomputable def pushoutBaseChangeFirstMap
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    [Mono g] (hpo : IsPushout f g i' g')
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    functorQCat K A (@quasicategory_ihom K A.obj A.property) ⟶ pushoutBaseChangeQCat f g ell :=
  ObjectProperty.homMk (pullback.lift
    (internalHomPrecomp i' A.obj)
    (internalHomPrecomp g' A.obj ≫ (ihom K₂).map ell.hom)
    (by
      have h1 : internalHomPrecomp i' A.obj ≫ (ihom K₁).map ell.hom =
          (ihom K).map ell.hom ≫ internalHomPrecomp i' L.obj :=
        ((MonoidalClosed.pre i').naturality ell.hom).symm
      have h2 : internalHomPrecomp g' A.obj ≫ (ihom K₂).map ell.hom =
          (ihom K).map ell.hom ≫ internalHomPrecomp g' L.obj :=
        ((MonoidalClosed.pre g').naturality ell.hom).symm
      rw [← Category.assoc, h1, h2, Category.assoc, Category.assoc]
      congr 1
      exact (ihom_isPullback_of_isPushout hpo L.obj).w))

/-- The natural second-stage map `Fun(K₁, A) ×_{Fun(K₀, L)} Fun(K₂, L) ⟶ Fun(K, L)`
for a pushout `K = K₁ ⨿_{K₀} K₂` with `Mono g`. -/
noncomputable def pushoutBaseChangeSecondMap
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    [Mono g] (hpo : IsPushout f g i' g')
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    pushoutBaseChangeQCat f g ell ⟶ functorQCat K L (@quasicategory_ihom K L.obj L.property) :=
  let hpbL := ihom_isPullback_of_isPushout hpo L.obj
  let r₁ : (ihom K₁).obj A.obj ⟶ (ihom K₀).obj L.obj :=
    (ihom K₁).map ell.hom ≫ internalHomPrecomp f L.obj
  let pL : (ihom K₂).obj L.obj ⟶ (ihom K₀).obj L.obj := internalHomPrecomp g L.obj
  ObjectProperty.homMk (hpbL.lift
    (pullback.fst r₁ pL ≫ (ihom K₁).map ell.hom)
    (pullback.snd r₁ pL)
    (by
      rw [Category.assoc]
      exact pullback.condition))

/-- Strict factorization `functorQCatPostcomp K ell = pushoutBaseChangeFirstMap ≫ pushoutBaseChangeSecondMap`. -/
theorem pushoutBaseChange_factorization
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    [Mono g] (hpo : IsPushout f g i' g')
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    pushoutBaseChangeFirstMap hpo ell ≫ pushoutBaseChangeSecondMap hpo ell =
      functorQCatPostcomp K ell := by
  apply ObjectProperty.hom_ext
  let hpbL := ihom_isPullback_of_isPushout hpo L.obj
  refine hpbL.hom_ext ?_ ?_
  · change pullback.lift (internalHomPrecomp i' A.obj)
        (internalHomPrecomp g' A.obj ≫ (ihom K₂).map ell.hom) _ ≫
      hpbL.lift (pullback.fst _ _ ≫ (ihom K₁).map ell.hom) (pullback.snd _ _) _ ≫
        internalHomPrecomp i' L.obj =
      (ihom K).map ell.hom ≫ internalHomPrecomp i' L.obj
    rw [hpbL.lift_fst, ← Category.assoc, pullback.lift_fst]
    exact ((MonoidalClosed.pre i').naturality ell.hom).symm
  · change pullback.lift (internalHomPrecomp i' A.obj)
        (internalHomPrecomp g' A.obj ≫ (ihom K₂).map ell.hom) _ ≫
      hpbL.lift (pullback.fst _ _ ≫ (ihom K₁).map ell.hom) (pullback.snd _ _) _ ≫
        internalHomPrecomp g' L.obj =
      (ihom K).map ell.hom ≫ internalHomPrecomp g' L.obj
    rw [hpbL.lift_snd, pullback.lift_snd]
    exact ((MonoidalClosed.pre g').naturality ell.hom).symm

/-- **Two-step pushout-shape localization criterion**: for any pushout shape `K = K₁ ⨿_{K₀} K₂`
with `Mono g` and any intermediate edge marking `WM` on `M = Fun(K₁, A) ×_{Fun(K₀, L)} Fun(K₂, L)`,
if the first-stage map `Fun(K, A) ⟶ M` is a `(pointwiseEdgeMarking K W, WM)`-localization
equivalence and the second-stage base-change map `M ⟶ Fun(K, L)` is a `WM`-localization, then
`functorQCatPostcomp K ell : Fun(K, A) ⟶ Fun(K, L)` is a `pointwiseEdgeMarking K W`-localization. -/
theorem mappingLocalization_functorQCatPostcomp_of_isPushout
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    [Mono g] (hpo : IsPushout f g i' g')
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (WM : EdgeMarking (pushoutBaseChangeQCat f g ell).obj)
    (hFirstPres : ∀ e : ((ihom K).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking K W).marked e →
        WM.marked ((pushoutBaseChangeFirstMap hpo ell).hom.app (op ⦋1⦌) e))
    (hFirst : IsWLocalizationEquivalence (pointwiseEdgeMarking K W) WM
      (pushoutBaseChangeFirstMap hpo ell).hom hFirstPres)
    (hSecond : MappingQuasicategoryLocalizationProperty WM
      (pushoutBaseChangeSecondMap hpo ell)) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K W)
      (functorQCatPostcomp K ell) := by
  rw [← pushoutBaseChange_factorization hpo ell]
  exact mappingLocalization_of_isWLocalizationEquivalence_comp hFirstPres hFirst hSecond

/-- **`PullbackCornerShape` two-step localization criterion**: instantiates
`mappingLocalization_functorQCatPostcomp_of_isPushout` to `pullbackCornerShape_isPushout`
(`PullbackCornerShape = Δ[1] ⨿_{Δ[0]} Δ[1]` glued at vertex `1` via `δ 0`). -/
theorem mappingLocalization_functorQCatPostcomp_pullbackCorner
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (WM : EdgeMarking (pushoutBaseChangeQCat
      (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2)) ell).obj)
    (hFirstPres : ∀ e : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking PullbackCornerShape.{u} W).marked e →
        WM.marked ((pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{u} ell).hom.app
          (op ⦋1⦌) e))
    (hFirst : IsWLocalizationEquivalence (pointwiseEdgeMarking PullbackCornerShape.{u} W) WM
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{u} ell).hom hFirstPres)
    (hSecond : MappingQuasicategoryLocalizationProperty WM
      (pushoutBaseChangeSecondMap pullbackCornerShape_isPushout.{u} ell)) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking PullbackCornerShape.{u} W)
      (functorQCatPostcomp PullbackCornerShape.{u} ell) :=
  mappingLocalization_functorQCatPostcomp_of_isPushout
    pullbackCornerShape_isPushout.{u} WM hFirstPres hFirst hSecond

/-- **`PushoutCornerShape` two-step localization criterion**: instantiates
`mappingLocalization_functorQCatPostcomp_of_isPushout` to `pushoutCornerShape_isPushout`
(`PushoutCornerShape = Δ[1] ⨿_{Δ[0]} Δ[1]` glued at vertex `0` via `δ 1`). -/
theorem mappingLocalization_functorQCatPostcomp_pushoutCorner
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (WM : EdgeMarking (pushoutBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2)) ell).obj)
    (hFirstPres : ∀ e : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking PushoutCornerShape.{u} W).marked e →
        WM.marked ((pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{u} ell).hom.app
          (op ⦋1⦌) e))
    (hFirst : IsWLocalizationEquivalence (pointwiseEdgeMarking PushoutCornerShape.{u} W) WM
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{u} ell).hom hFirstPres)
    (hSecond : MappingQuasicategoryLocalizationProperty WM
      (pushoutBaseChangeSecondMap pushoutCornerShape_isPushout.{u} ell)) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking PushoutCornerShape.{u} W)
      (functorQCatPostcomp PushoutCornerShape.{u} ell) :=
  mappingLocalization_functorQCatPostcomp_of_isPushout
    pushoutCornerShape_isPushout.{u} WM hFirstPres hFirst hSecond

end PushoutShapePullbackDecomposition

/-! ## Section 5: Arrow / Roof Factorization Criteria & `IsWhiskerLeftFullyFaithful` Corollaries -/

section ArrowAndRoofLocalizationCriteria

/-- **Roof / intermediate factorization criterion for `Δ[1]`**: if
`functorQCatPostcomp Δ[1] ell : Fun(Δ[1], A) ⟶ Fun(Δ[1], L)` factors (up to `2`-isomorphism
`f ≫ g ≅ functorQCatPostcomp Δ[1] ell`) through a marked quasicategory `(R, WR)` (for example,
a roof quasicategory arising from a calculus of fractions) such that `f` is a
`(pointwiseEdgeMarking Δ[1] W, WR)`-localization equivalence and `g` is a `WR`-localization,
then `functorQCatPostcomp Δ[1] ell` is a `pointwiseEdgeMarking Δ[1] W`-localization. -/
theorem mappingLocalization_functorQCatPostcomp_arrow_of_factorization
    {A L R : SSet.QCat.{u}} {W : EdgeMarking A.obj} {WR : EdgeMarking R.obj}
    {ell : A ⟶ L}
    (f : functorQCat (Δ[1] : SSet.{u}) A (@quasicategory_ihom (Δ[1] : SSet.{u}) A.obj A.property) ⟶ R)
    (g : R ⟶ functorQCat (Δ[1] : SSet.{u}) L (@quasicategory_ihom (Δ[1] : SSet.{u}) L.obj L.property))
    (e : f ≫ g ≅ functorQCatPostcomp (Δ[1] : SSet.{u}) ell)
    (hfPres : ∀ x : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked x → WR.marked (f.hom.app (op ⦋1⦌) x))
    (hf : IsWLocalizationEquivalence (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) WR f.hom hfPres)
    (hg : MappingQuasicategoryLocalizationProperty WR g) :
    MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      (functorQCatPostcomp (Δ[1] : SSet.{u}) ell) :=
  mappingLocalization_of_twoIso e
    (mappingLocalization_of_isWLocalizationEquivalence_comp hfPres hf hg)

/-- `IsWhiskerLeftFullyFaithful` corollary for `Δ[1]` from an intermediate roof factorization. -/
theorem isWhiskerLeftFullyFaithful_functorQCatPostcomp_arrow_of_factorization
    {A L R : SSet.QCat.{u}} {W : EdgeMarking A.obj} {WR : EdgeMarking R.obj}
    {ell : A ⟶ L}
    (f : functorQCat (Δ[1] : SSet.{u}) A (@quasicategory_ihom (Δ[1] : SSet.{u}) A.obj A.property) ⟶ R)
    (g : R ⟶ functorQCat (Δ[1] : SSet.{u}) L (@quasicategory_ihom (Δ[1] : SSet.{u}) L.obj L.property))
    (e : f ≫ g ≅ functorQCatPostcomp (Δ[1] : SSet.{u}) ell)
    (hfPres : ∀ x : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked x → WR.marked (f.hom.app (op ⦋1⦌) x))
    (hf : IsWLocalizationEquivalence (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) WR f.hom hfPres)
    (hg : MappingQuasicategoryLocalizationProperty WR g) :
    IsWhiskerLeftFullyFaithful (functorQCatPostcomp (Δ[1] : SSet.{u}) ell) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    (Δ[1] : SSet.{u})
    (mappingLocalization_functorQCatPostcomp_arrow_of_factorization f g e hfPres hf hg)

/-- `IsWhiskerLeftFullyFaithful` corollary for `PullbackCornerShape`. -/
theorem isWhiskerLeftFullyFaithful_functorQCatPostcomp_pullbackCorner
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (WM : EdgeMarking (pushoutBaseChangeQCat
      (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2)) ell).obj)
    (hFirstPres : ∀ e : ((ihom PullbackCornerShape.{u}).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking PullbackCornerShape.{u} W).marked e →
        WM.marked ((pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{u} ell).hom.app
          (op ⦋1⦌) e))
    (hFirst : IsWLocalizationEquivalence (pointwiseEdgeMarking PullbackCornerShape.{u} W) WM
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{u} ell).hom hFirstPres)
    (hSecond : MappingQuasicategoryLocalizationProperty WM
      (pushoutBaseChangeSecondMap pullbackCornerShape_isPushout.{u} ell)) :
    IsWhiskerLeftFullyFaithful (functorQCatPostcomp PullbackCornerShape.{u} ell) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    PullbackCornerShape.{u}
    (mappingLocalization_functorQCatPostcomp_pullbackCorner WM hFirstPres hFirst hSecond)

/-- `IsWhiskerLeftFullyFaithful` corollary for `PushoutCornerShape`. -/
theorem isWhiskerLeftFullyFaithful_functorQCatPostcomp_pushoutCorner
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (WM : EdgeMarking (pushoutBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2)) ell).obj)
    (hFirstPres : ∀ e : ((ihom PushoutCornerShape.{u}).obj A.obj) _⦋1⦌,
      (pointwiseEdgeMarking PushoutCornerShape.{u} W).marked e →
        WM.marked ((pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{u} ell).hom.app
          (op ⦋1⦌) e))
    (hFirst : IsWLocalizationEquivalence (pointwiseEdgeMarking PushoutCornerShape.{u} W) WM
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{u} ell).hom hFirstPres)
    (hSecond : MappingQuasicategoryLocalizationProperty WM
      (pushoutBaseChangeSecondMap pushoutCornerShape_isPushout.{u} ell)) :
    IsWhiskerLeftFullyFaithful (functorQCatPostcomp PushoutCornerShape.{u} ell) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    PushoutCornerShape.{u}
    (mappingLocalization_functorQCatPostcomp_pushoutCorner WM hFirstPres hFirst hSecond)

/-- `IsWhiskerLeftFullyFaithful` corollary for `SquareShape` from iterating `Δ[1]` twice. -/
theorem isWhiskerLeftFullyFaithful_functorQCatPostcomp_squareShape
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W))
      (functorQCatPostcomp (Δ[1] : SSet.{u}) (functorQCatPostcomp (Δ[1] : SSet.{u}) ell))) :
    IsWhiskerLeftFullyFaithful (functorQCatPostcomp SquareShape.{u} ell) :=
  isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    SquareShape.{u} (mappingLocalization_functorQCatPostcomp_squareShape hLoc)

end ArrowAndRoofLocalizationCriteria

end Infinity
end LeanLCAExactChallenge
