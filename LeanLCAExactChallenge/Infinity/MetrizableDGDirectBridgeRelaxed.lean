/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStabilityBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGPathFiberwiseComparison
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceCalculusOfFractions
import LeanLCAExactChallenge.Infinity.QCatFiberwiseLocalizationTransfer

/-!
# Relaxed Direct-DG Stability Bridge & Iterated Vertical Reduction

This module fixes the over-quantified `DirectDGStrictCornerInput.hPbStrict` / `hPoStrict`
hypotheses from `MetrizableDGDirectStabilityBridge.lean` and wires the unconditionally proved
Obligation A closure (`MetrizableDGPathFiberwiseComparison.lean`) and isomorphism-closure theorem
(`MetrizableDGUnderSliceCalculusOfFractions.lean`) directly into the end-to-end assembly:

1. **Section 1 (`RelaxedStrictCornerBridge`)**:
   - Defines `DirectDGStrictCornerInputRelaxed`, replacing the universally quantified homotopy
     parameters `(hf : Homotopy ...)` / `(hg : Homotopy ...)` with existential witnesses
     `∃ hf hg, ∃ φ₁ φ₂, ...` tied to the morphism of cospans (resp. spans) `e`, and discharging
     `hIso` unconditionally via `exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms`.
   - Proves `directDG_pullbackKanExtension_invertsMarkedEdges_relaxed` and
     `directDG_pushoutKanExtension_invertsMarkedEdges_relaxed` unconditionally from
     `DirectDGStrictCornerInputRelaxed`.
   - Proves `directDGEquivalenceForcing_stableSquareCalculus_of_relaxed_components` and
     `metrizableLCABoundedDerivedInfinityCategory_of_relaxed_components` (with Obligation A
     discharged unconditionally via `metrizableOrdinaryToDirectDGBaseChangeIsEquivalence`).

2. **Section 2 (`IteratedVerticalFiberwiseReduction`)**:
   - Specializes `FiberwiseLocalizationTransfer.mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice`
     and `mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice` to the
     iterated arrow map `functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap`,
     reducing strict vertical localization on `Fun(Δ[1], N_dg)` to fiberwise under-slice
     (resp. over-slice) localization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace DirectBridgeRelaxed

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.DirectStabilityBridge
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceCalculusOfFractions
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer

local instance pullbackCornerIndexCategory : Category.{0} PullbackCornerIndex :=
  CategoryTheory.uliftCategory WalkingCospan

local instance pushoutCornerIndexCategory : Category.{0} PushoutCornerIndex :=
  CategoryTheory.uliftCategory WalkingSpan

private lemma edgeIsEquivalence_of_edge_eq_local {X : SSet.{1}} {a b c d : X _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h₂ : EdgeIsEquivalence e₂) (heq : e₁.edge = e₂.edge) : EdgeIsEquivalence e₁ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, heq]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, heq]
  subst ha; subst hb
  exact (SSet.Edge.ext heq) ▸ h₂

/-! ## Section 1: Relaxed Strict-Corner Input and End-to-End Bridge -/

section RelaxedStrictCornerBridge

/-- Relaxed strict-corner hypotheses for descending `StableSquareCalculus` from
`directDGHomotopyCoherentNerveQCat` to `directDGEquivalenceForcingQCat`.

Compared to `DirectDGStrictCornerInput`, `hPbStrict` and `hPoStrict` existentially witness the
homotopies `hf, hg` coming from the 2-simplices of `e` (rather than quantifying universally over
arbitrary unrelated homotopies), and `hIso` is discharged unconditionally via
`exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms`. -/
structure DirectDGStrictCornerInputRelaxed where
  hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat
  eCounit :
    letI := hDirect.pullbackKanExtension
    letI : Category
        (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat) ⟶
          functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    Bicategory.rightAdjoint
        (pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      pullbackRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat) ≅
      𝟙 _
  eUnit :
    letI := hDirect.pushoutKanExtension
    letI : Category
        (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat) ⟶
          functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    𝟙 _ ≅
      Bicategory.leftAdjoint
        (pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)
  hPbStrict :
    letI := hDirect.pullbackKanExtension
    ∀ (e : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
      {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory}
      (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Z₂) (g₂ : Y₂ ⟶ Z₂)
      (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂),
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
        directDGCospanCornerVertex f₁ g₁ →
      ((ihom PullbackCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
        directDGCospanCornerVertex f₂ g₂ →
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.left))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex u →
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.right))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex v →
      (internalHomEvaluationAtVertex PullbackCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PullbackCornerIndex.{1}) (ULift.up WalkingCospan.one))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex w →
      ∃ (hf : Homotopy (f₁.hom ≫ w.hom) (u.hom ≫ f₂.hom))
        (hg : Homotopy (g₁.hom ≫ w.hom) (v.hom ≫ g₂.hom)),
        let a := ((SSet.Edge.mk' e).map
          ((Bicategory.rightAdjoint
              (pullbackRestriction directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory SquareShape.{1}
                  directDGHomotopyCoherentNerveQCat)
                (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                  directDGHomotopyCoherentNerveQCat)) ≫
            functorQCatPostcomp SquareShape.{1}
              directDGCoherentNerveToLocalizedQCatMap).hom ≫
            internalHomEvaluationAtVertex SquareShape.{1}
              directDGEquivalenceForcingQCat.obj squareShapeVertex00.{1})).edge
        let b := ((CategoryTheory.nerve.edgeMk
          (dgCospanPullbackHomotopyMap u v w hf hg)).map
            metrizableComplexNerveToLocalizedDirectDGQCat).edge
        ∃ (φ₁ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) b))
          (φ₂ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) b)),
          edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
            φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b)
  hPoStrict :
    letI := hDirect.pushoutKanExtension
    ∀ (e : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌)
      {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ComplexCategory}
      (f₁ : X₁ ⟶ Y₁) (g₁ : X₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : X₂ ⟶ Z₂)
      (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂) (w : Z₁ ⟶ Z₂),
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (1 : Fin 2) e =
        directDGSpanCornerVertex f₁ g₁ →
      ((ihom PushoutCornerShape.{1}).obj directDGHomotopyCoherentNerve).δ (0 : Fin 2) e =
        directDGSpanCornerVertex f₂ g₂ →
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.zero))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex u →
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.left))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex v →
      (internalHomEvaluationAtVertex PushoutCornerShape.{1} directDGHomotopyCoherentNerve
        (ComposableArrows.mk₀ (C := PushoutCornerIndex.{1}) (ULift.up WalkingSpan.right))).app
          (op ⦋1⦌) e = directDGCoherentEdgeSimplex w →
      ∃ (hf : Homotopy (f₁.hom ≫ v.hom) (u.hom ≫ f₂.hom))
        (hg : Homotopy (g₁.hom ≫ w.hom) (u.hom ≫ g₂.hom)),
        let a := ((SSet.Edge.mk' e).map
          ((Bicategory.leftAdjoint
              (pushoutRestriction directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory SquareShape.{1}
                  directDGHomotopyCoherentNerveQCat)
                (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                  directDGHomotopyCoherentNerveQCat)) ≫
            functorQCatPostcomp SquareShape.{1}
              directDGCoherentNerveToLocalizedQCatMap).hom ≫
            internalHomEvaluationAtVertex SquareShape.{1}
              directDGEquivalenceForcingQCat.obj squareShapeVertex11.{1})).edge
        let b := ((CategoryTheory.nerve.edgeMk
          (dgSpanPushoutHomotopyMap u v w hf hg)).map
            metrizableComplexNerveToLocalizedDirectDGQCat).edge
        ∃ (φ₁ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (1 : Fin 2) b))
          (φ₂ : homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) a) ≅
            homotopyObject (directDGEquivalenceForcingQCat.obj.δ (0 : Fin 2) b)),
          edgeHomotopyClass (SSet.Edge.mk' a) ≫ φ₂.hom =
            φ₁.hom ≫ edgeHomotopyClass (SSet.Edge.mk' b)

/-- Unconditional pullback Kan-extension marked-edge invariance from
`DirectDGStrictCornerInputRelaxed`. -/
theorem directDG_pullbackKanExtension_invertsMarkedEdges_relaxed
    (strict : DirectDGStrictCornerInputRelaxed) :
    letI := strict.hDirect.pullbackKanExtension
    InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  let _ := strict.hDirect.pullbackKanExtension
  refine directDG_pullbackKanExtension_invertsMarkedEdges_of_vertexZero
    strict.hDirect strict.eCounit ?_
  intro e he
  obtain ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, f₁, g₁, f₂, g₂, u, v, w,
    hu_gen, hv_gen, hw_gen, _, _, hc₁, hc₂, heu, hev, hew⟩ :=
    directDG_markedCospanEdge_extract_homotopyMorphism e he
  have hGenEq := generatedWeakEquivalence_eq_correctedWeakEquivalence
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms
  have hu : CorrectedWeakEquivalence u := hGenEq ▸ hu_gen
  have hv : CorrectedWeakEquivalence v := hGenEq ▸ hv_gen
  have hw : CorrectedWeakEquivalence w := hGenEq ▸ hw_gen
  obtain ⟨hf, hg, φ₁, φ₂, hcomm⟩ :=
    strict.hPbStrict e f₁ g₁ f₂ g₂ u v w hc₁ hc₂ heu hev hew
  have hb : EdgeIsEquivalence
      (SSet.Edge.mk' ((CategoryTheory.nerve.edgeMk
        (dgCospanPullbackHomotopyMap u v w hf hg)).map
          metrizableComplexNerveToLocalizedDirectDGQCat).edge) :=
    edgeIsEquivalence_of_edge_eq_local
      (directDG_cospanPullbackHomotopyMap_localizedIsEquivalence u v w hf hg hu hv hw) rfl
  exact edgeIsEquivalence_of_edge_eq_local
    (edgeIsEquivalence_of_hoArrowIso (Q := directDGEquivalenceForcingQCat) φ₁ φ₂ hcomm hb) rfl

/-- Unconditional pushout Kan-extension marked-edge invariance from
`DirectDGStrictCornerInputRelaxed`. -/
theorem directDG_pushoutKanExtension_invertsMarkedEdges_relaxed
    (strict : DirectDGStrictCornerInputRelaxed) :
    letI := strict.hDirect.pushoutKanExtension
    InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  let _ := strict.hDirect.pushoutKanExtension
  refine directDG_pushoutKanExtension_invertsMarkedEdges_of_vertexOne
    strict.hDirect strict.eUnit ?_
  intro e he
  obtain ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, f₁, g₁, f₂, g₂, u, v, w,
    hu_gen, hv_gen, hw_gen, _, _, hs₁, hs₂, heu, hev, hew⟩ :=
    directDG_markedSpanEdge_extract_homotopyMorphism e he
  have hGenEq := generatedWeakEquivalence_eq_correctedWeakEquivalence
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms
  have hu : CorrectedWeakEquivalence u := hGenEq ▸ hu_gen
  have hv : CorrectedWeakEquivalence v := hGenEq ▸ hv_gen
  have hw : CorrectedWeakEquivalence w := hGenEq ▸ hw_gen
  obtain ⟨hf, hg, φ₁, φ₂, hcomm⟩ :=
    strict.hPoStrict e f₁ g₁ f₂ g₂ u v w hs₁ hs₂ heu hev hew
  have hb : EdgeIsEquivalence
      (SSet.Edge.mk' ((CategoryTheory.nerve.edgeMk
        (dgSpanPushoutHomotopyMap u v w hf hg)).map
          metrizableComplexNerveToLocalizedDirectDGQCat).edge) :=
    edgeIsEquivalence_of_edge_eq_local
      (directDG_spanPushoutHomotopyMap_localizedIsEquivalence u v w hf hg hu hv hw) rfl
  exact edgeIsEquivalence_of_edge_eq_local
    (edgeIsEquivalence_of_hoArrowIso (Q := directDGEquivalenceForcingQCat) φ₁ φ₂ hcomm hb) rfl

/-- **End-to-end `StableSquareCalculus directDGEquivalenceForcingQCat` from relaxed strict-corner
components + arrow vertical-source localization + first-stage corner/iterated-arrow
`IsWLocalizationEquivalence`s**. -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_relaxed_components
    (strict : DirectDGStrictCornerInputRelaxed)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hIterFirst : IsWLocalizationEquivalence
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
          directDGQCat_invertsMarkedEdges))) :
    StableSquareCalculus directDGEquivalenceForcingQCat := by
  have hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) := by
    have hArrow' := directDG_mappingLocalization_arrow_of_sourceVerticalLocalization hVertSource
    rwa [pointwiseDirectDGEdgeMarking_eq_pointwiseEdgeMarking] at hArrow'
  have hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
    directDG_mappingLocalization_squareShape_of_arrow_and_iteratedSourceFirstMap hArrow hIterFirst
  have hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
    directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap_unconditional hArrow hPbFirst
  have hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
    directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap_unconditional hArrow hPoFirst
  have hPbInv := directDG_pullbackKanExtension_invertsMarkedEdges_relaxed strict
  have hPoInv := directDG_pushoutKanExtension_invertsMarkedEdges_relaxed strict
  exact directDGEquivalenceForcing_stableSquareCalculus_of_narrowInput strict.hDirect
    (directDG_diagramLocalizationNarrowInput_of_mappingLocalizations strict.hDirect
      hLocSquare hLocPb hLocPo hPbInv hPoInv)

/-- **Top-level end-to-end packaging theorem with Obligation A discharged unconditionally**:
constructs the full `MetrizableLCABoundedDerivedInfinityCategory` directly from the remaining
Obligation B inputs (`DirectDGStrictCornerInputRelaxed`, `hVertSource`, `hPbFirst`, `hPoFirst`,
and `hIterFirst`), using `metrizableOrdinaryToDirectDGBaseChangeIsEquivalence` from
`MetrizableDGPathFiberwiseComparison.lean`. -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory_of_relaxed_components
    (strict : DirectDGStrictCornerInputRelaxed)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hIterFirst : IsWLocalizationEquivalence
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
          directDGQCat_invertsMarkedEdges))) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_obligations
    metrizableOrdinaryToDirectDGBaseChangeIsEquivalence
    (directDGEquivalenceForcing_stableSquareCalculus_of_relaxed_components strict
      hVertSource hPbFirst hPoFirst hIterFirst)

end RelaxedStrictCornerBridge

/-! ## Section 2: Fiberwise Reduction for Iterated Vertical Localization on `Fun(Δ[1], N_dg)` -/

section IteratedVerticalFiberwiseReduction

private lemma quasicategory_edgeSourceFiber_local (A : SSet.QCat.{1}) (x : A.obj _⦋0⦌) :
    SSet.Quasicategory (edgeSourceFiber A.obj x) := by
  have : SSet.Quasicategory A.obj := A.property
  have hEval : QCatIsofibration (internalHomEdgeEval₀ A.obj) := by
    have heq : internalHomEdgeEval₀ A.obj =
        internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj ≫ (ihomDeltaZeroIso A.obj).hom := by
      rw [internalHomPrecomp_delta1_comp_ihomDeltaZeroIso]
      rfl
    rw [heq]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) A)
      (qcatIsofibration_of_iso (ihomDeltaZeroIso A.obj))
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj)) :=
    (qcatIsofibration_pullback_fst _ _ hEval).innerFibration
  exact SSet.quasicategory_of_innerFibration
    (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj))

private lemma quasicategory_edgeTargetFiber_local (A : SSet.QCat.{1}) (x : A.obj _⦋0⦌) :
    SSet.Quasicategory (edgeTargetFiber A.obj x) := by
  have : SSet.Quasicategory A.obj := A.property
  have hEval : QCatIsofibration (internalHomEdgeEval₁ A.obj) := by
    have heq : internalHomEdgeEval₁ A.obj =
        internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj ≫ (ihomDeltaZeroIso A.obj).hom := by
      rw [internalHomPrecomp_delta0_comp_ihomDeltaZeroIso]
      rfl
    rw [heq]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) A)
      (qcatIsofibration_of_iso (ihomDeltaZeroIso A.obj))
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj)) :=
    (qcatIsofibration_pullback_fst _ _ hEval).innerFibration
  exact SSet.quasicategory_of_innerFibration
    (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj))

/-- **Iterated strict source-vertical localization reduction on `Fun(Δ[1], N_dg)`**:
reduces `MappingQuasicategoryLocalizationProperty` for the iterated source-vertical base-change
first map `arrowVertexBaseChangeFirstMap (δ 1) (functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap)`
to fiberwise under-slice localization (`edgeSourceFiberMap`) on `Fun(Δ[1], N_dg)`, together with
the `pStarProdProj` inner-fibration, `J`-repleteness, and coCartesian lift hypotheses. -/
theorem directDG_iteratedSourceVerticalLocalization_of_fiberwise_underSlice
    (hInner : ∀ Q : SSet.QCat.{1},
      let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
      let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
      let ell : A ⟶ L :=
        functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
      SSet.InnerFibration
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
          Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst
            ((ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj)
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) L.obj))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{1},
      let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
        Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{1}),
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
          Q.obj) _⦋0⦌),
        (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ 1 e →
        ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
          (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
          (pStarProd _ Q.obj).δ 1 u = x ∧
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
              Q.obj).app (op ⦋1⦌) u))
    (hUnderSlice :
      let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
      let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
      let ell : A ⟶ L :=
        functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
      ∀ (x : A.obj _⦋0⦌),
        MappingQuasicategoryLocalizationProperty
          (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj x) directDGArrowQCatEdgeMarking)
          (ObjectProperty.homMk (edgeSourceFiberMap ell.hom x) :
            (⟨edgeSourceFiber A.obj x, quasicategory_edgeSourceFiber_local A x⟩ : SSet.QCat.{1}) ⟶
              ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x),
                quasicategory_edgeSourceFiber_local L (ell.hom.app (op ⦋0⦌) x)⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :=
  mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice
    (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
    (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
    directDGArrowQCatEdgeMarking
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
    (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
      directDGQCat_invertsMarkedEdges)
    hInner hRep hcoCart hUnderSlice

/-- **Iterated strict target-vertical localization reduction on `Fun(Δ[1], N_dg)`**:
dual to `directDG_iteratedSourceVerticalLocalization_of_fiberwise_underSlice` for `δ 0` and
fiberwise over-slice localization (`edgeTargetFiberMap`). -/
theorem directDG_iteratedTargetVerticalLocalization_of_fiberwise_overSlice
    (hInner : ∀ Q : SSet.QCat.{1},
      let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
      let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
      let ell : A ⟶ L :=
        functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
      SSet.InnerFibration
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
          Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst
            ((ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj)
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) L.obj))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{1},
      let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) A.obj)
        Q.obj)
    (hcart : ∀ (Q : SSet.QCat.{1}),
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
          Q.obj) _⦋0⦌),
        (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ 0 e →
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
              Q.obj).app (op ⦋1⦌) u))
    (hOverSlice :
      let A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
      let L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
      let ell : A ⟶ L :=
        functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
      ∀ (x : A.obj _⦋0⦌),
        MappingQuasicategoryLocalizationProperty
          (pullbackEdgeMarkingAlong (edgeTargetFiberSource A.obj x) directDGArrowQCatEdgeMarking)
          (ObjectProperty.homMk (edgeTargetFiberMap ell.hom x) :
            (⟨edgeTargetFiber A.obj x, quasicategory_edgeTargetFiber_local A x⟩ : SSet.QCat.{1}) ⟶
              ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x),
                quasicategory_edgeTargetFiber_local L (ell.hom.app (op ⦋0⦌) x)⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking
        (functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)).obj
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :=
  mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice
    (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
    (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
    directDGArrowQCatEdgeMarking
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
    (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
      directDGQCat_invertsMarkedEdges)
    hInner hRep hcart hOverSlice

end IteratedVerticalFiberwiseReduction

end DirectBridgeRelaxed
end Infinity
end LeanLCAExactChallenge
