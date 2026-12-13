/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableLCABoundedDerivedPackage
import LeanLCAExactChallenge.Infinity.MetrizableDGObligationAClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectDiagramLocalization
import LeanLCAExactChallenge.Infinity.StableEquivalenceTransferFull

/-!
# Final Packaging Assembly for `MetrizableLCABoundedDerivedInfinityCategory`

This module provides the clean top-level assembly constructors and diagram-localization bridge
lemmas needed to instantiate `MetrizableLCABoundedDerivedInfinityCategory` (Stage 4 / Objective 4)
directly from Obligation A and Obligation B or from their reduced closure hypotheses:

1. **Section 1 (`EssentialImageAndLocalizationDescent`)**:
   - Bridges homotopy-category essential surjectivity (`EssSurj (SSet.hoFunctor.map F.hom).toFunctor`)
     to vertex-level `InEssentialImage F`.
   - Proves automatically that if the direct-DG pullback and pushout Kan extensions descend along
     the corner diagram localizations and the corner postcomposition maps are essentially surjective,
     then the bicartesian recognition conditions (`pullbackExtension_isPushout` and
     `pushoutExtension_isPullback`) of `DirectDGDiagramLocalizationInput` follow directly from
     `StableSquareCalculus directDGHomotopyCoherentNerveQCat`.
   - Assembles `DirectDGDiagramLocalizationInput` and `StableSquareCalculus directDGEquivalenceForcingQCat`
     directly from monomorphism-pushout limit/colimit gluing, shape-level
     `MappingQuasicategoryLocalizationProperty` (or iterated `Δ[1]` arrow localization for
     `SquareShape`), corner essential surjectivity, and marked-edge invariance of the direct-DG
     pullback/pushout Kan extensions.

2. **Section 2 (`FinalDerivedPackageAssembly`)**:
   - Exports `metrizableLCABoundedDerivedInfinityCategory_of_obligations` and reduced-hypothesis
     constructors accepting:
     - `MetrizableDirectDGMappingLocalizationProperty`,
     - `∀ Q, IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q)`,
     - `∀ K Q, IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q)` (Obligation A closure),
     - `StableInfinityStructure directDGEquivalenceForcingQCat`,
     - transport along any `Bicategory.Equivalence L' directDGEquivalenceForcingQCat`,
     - `StableSquareCalculus directDGHomotopyCoherentNerveQCat` plus
       `DirectDGDiagramLocalizationInput` (or its mapping-localization reduction).

3. **Section 3 (`Objective4SummaryExports`)**:
   - Exposes clean top-level summary accessors and equivalences for Objectives 1–4 from any
     `MetrizableLCABoundedDerivedInfinityCategory` instance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes

open CategoryTheory CategoryTheory.Limits
open Opposite Simplicial
open scoped Bicategory Simplicial

/-! ## Section 1: Homotopy-Category Essential Surjectivity & Bicartesian Descent Helpers -/

section EssentialImageAndLocalizationDescent

/-- Homotopy-category essential surjectivity of a quasicategory morphism `F : X ⟶ Y` implies
vertex-level `InEssentialImage F y` for every vertex `y : Y.obj _⦋0⦌`. -/
theorem inEssentialImage_of_hoFunctor_essSurj.{u} {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    [hEss : (SSet.hoFunctor.map F.hom).toFunctor.EssSurj]
    (y : Y.obj _⦋0⦌) :
    InEssentialImage F y := by
  have : SSet.Quasicategory Y.obj := Y.property
  let yObj : SSet.hoFunctor.obj Y.obj := SSet.Truncated.HomotopyCategory.mk y
  let xObj : SSet.hoFunctor.obj X.obj :=
    (SSet.hoFunctor.map F.hom).toFunctor.objPreimage yObj
  let x : X.obj _⦋0⦌ := xObj.as.as
  have hIso :
      (SSet.hoFunctor.map F.hom).toFunctor.obj xObj ≅ yObj :=
    (SSet.hoFunctor.map F.hom).toFunctor.objObjPreimageIso yObj
  have hFx :
      (SSet.hoFunctor.map F.hom).toFunctor.obj xObj =
        SSet.Truncated.HomotopyCategory.mk (mapVertex F x) := rfl
  let isoHom :
      (SSet.Truncated.HomotopyCategory.mk (mapVertex F x) : SSet.hoFunctor.obj Y.obj) ⟶ yObj :=
    (eqToIso hFx.symm ≪≫ hIso).hom
  have : IsIso isoHom := inferInstance
  obtain ⟨eTrunc, heTrunc⟩ := homotopyCategory_homMk_surjective_of_quasicategory isoHom
  refine ⟨x, SSet.Edge.ofTruncated eTrunc, ?_⟩
  change IsIso (SSet.Truncated.HomotopyCategory.homMk eTrunc)
  rw [heTrunc]
  exact inferInstance

/-- **Automatic bicartesian descent (pullback ↦ pushout)**:
given `hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat` and descended corner
extensions `pullbackExtensionL`, `pushoutExtensionL` intertwining the direct-DG Kan extensions up
to `2`-isomorphism, essential surjectivity of `functorQCatPostcomp PullbackCornerShape.{1}` implies
that every square produced by `pullbackExtensionL` lies in `InEssentialImage pushoutExtensionL`. -/
theorem inEssentialImage_descended_pullback_of_direct
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (pullbackExtensionL :
      functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat))
    (ePb :
      letI := hDirect.pullbackKanExtension
      letI : Category (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
          pullbackExtensionL ≅
        Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    (pushoutExtensionL :
      functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat))
    (ePo :
      letI := hDirect.pushoutKanExtension
      letI : Category (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
          pushoutExtensionL ≅
        Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    (hEssPb :
      ∀ c : (functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGEquivalenceForcingQCat)).obj _⦋0⦌,
        InEssentialImage
          (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) c)
    (c : (functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGEquivalenceForcingQCat)).obj _⦋0⦌) :
    InEssentialImage pushoutExtensionL (mapVertex pullbackExtensionL c) := by
  let _ := hDirect.pullbackKanExtension
  let _ := hDirect.pushoutKanExtension
  let ellPb :=
    functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let ellPo :=
    functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let ellSq :=
    functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let pbA := Bicategory.rightAdjoint
    (pullbackRestriction directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
      (canonicalFunctorQuasicategory PullbackCornerShape.{1}
        directDGHomotopyCoherentNerveQCat))
  let poA := Bicategory.leftAdjoint
    (pushoutRestriction directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
      (canonicalFunctorQuasicategory PushoutCornerShape.{1}
        directDGHomotopyCoherentNerveQCat))
  have : SSet.Quasicategory
      (functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)).obj :=
    (functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)).property
  obtain ⟨c₀, e₁, he₁⟩ := hEssPb c
  have hPbSq :
      IsPullbackSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        hDirect.pullbackKanExtension (mapVertex pbA c₀) :=
    isPullbackSquare_rightAdjoint_obj _ _ _ _ c₀
  have hPoSq :
      IsPushoutSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        hDirect.pushoutKanExtension (mapVertex pbA c₀) :=
    (hDirect.bicartesian _).mp hPbSq
  obtain ⟨s₀, e₂, he₂⟩ := hPoSq
  let edge1 : SSet.Edge
      (mapVertex pushoutExtensionL (mapVertex ellPo s₀))
      (mapVertex ellSq (mapVertex poA s₀)) :=
    twoIsoAppEdge ePo s₀
  let edge2 : SSet.Edge
      (mapVertex ellSq (mapVertex poA s₀))
      (mapVertex ellSq (mapVertex pbA c₀)) :=
    e₂.map ellSq.hom
  let edge3 : SSet.Edge
      (mapVertex ellSq (mapVertex pbA c₀))
      (mapVertex pullbackExtensionL (mapVertex ellPb c₀)) :=
    twoIsoAppEdge ePb.symm c₀
  let edge4 : SSet.Edge
      (mapVertex pullbackExtensionL (mapVertex ellPb c₀))
      (mapVertex pullbackExtensionL c) :=
    e₁.map pullbackExtensionL.hom
  let comp12 := equivalenceEdgeComp edge1 edge2
  let comp123 := equivalenceEdgeComp comp12 edge3
  let comp1234 := equivalenceEdgeComp comp123 edge4
  refine ⟨mapVertex ellPo s₀, comp1234, ?_⟩
  exact equivalenceEdgeComp_isEquivalence
    (equivalenceEdgeComp_isEquivalence
      (equivalenceEdgeComp_isEquivalence
        (twoIsoAppEdge_isEquivalence ePo s₀)
        (he₂.map ellSq.hom))
      (twoIsoAppEdge_isEquivalence ePb.symm c₀))
    (he₁.map pullbackExtensionL.hom)

/-- **Automatic bicartesian descent (pushout ↦ pullback)**:
dual to `inEssentialImage_descended_pullback_of_direct`. -/
theorem inEssentialImage_descended_pushout_of_direct
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (pullbackExtensionL :
      functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat))
    (ePb :
      letI := hDirect.pullbackKanExtension
      letI : Category (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
          pullbackExtensionL ≅
        Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    (pushoutExtensionL :
      functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat))
    (ePo :
      letI := hDirect.pushoutKanExtension
      letI : Category (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat) ⟶
        functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
          pushoutExtensionL ≅
        Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    (hEssPo :
      ∀ s : (functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGEquivalenceForcingQCat)).obj _⦋0⦌,
        InEssentialImage
          (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) s)
    (s : (functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGEquivalenceForcingQCat)).obj _⦋0⦌) :
    InEssentialImage pullbackExtensionL (mapVertex pushoutExtensionL s) := by
  let _ := hDirect.pullbackKanExtension
  let _ := hDirect.pushoutKanExtension
  let ellPb :=
    functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let ellPo :=
    functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let ellSq :=
    functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let pbA := Bicategory.rightAdjoint
    (pullbackRestriction directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
      (canonicalFunctorQuasicategory PullbackCornerShape.{1}
        directDGHomotopyCoherentNerveQCat))
  let poA := Bicategory.leftAdjoint
    (pushoutRestriction directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
      (canonicalFunctorQuasicategory PushoutCornerShape.{1}
        directDGHomotopyCoherentNerveQCat))
  have : SSet.Quasicategory
      (functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)).obj :=
    (functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)).property
  obtain ⟨s₀, e₁, he₁⟩ := hEssPo s
  have hPoSq :
      IsPushoutSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        hDirect.pushoutKanExtension (mapVertex poA s₀) :=
    isPushoutSquare_leftAdjoint_obj _ _ _ _ s₀
  have hPbSq :
      IsPullbackSquare directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat)
        hDirect.pullbackKanExtension (mapVertex poA s₀) :=
    (hDirect.bicartesian _).mpr hPoSq
  obtain ⟨c₀, e₂, he₂⟩ := hPbSq
  let edge1 : SSet.Edge
      (mapVertex pullbackExtensionL (mapVertex ellPb c₀))
      (mapVertex ellSq (mapVertex pbA c₀)) :=
    twoIsoAppEdge ePb c₀
  let edge2 : SSet.Edge
      (mapVertex ellSq (mapVertex pbA c₀))
      (mapVertex ellSq (mapVertex poA s₀)) :=
    e₂.map ellSq.hom
  let edge3 : SSet.Edge
      (mapVertex ellSq (mapVertex poA s₀))
      (mapVertex pushoutExtensionL (mapVertex ellPo s₀)) :=
    twoIsoAppEdge ePo.symm s₀
  let edge4 : SSet.Edge
      (mapVertex pushoutExtensionL (mapVertex ellPo s₀))
      (mapVertex pushoutExtensionL s) :=
    e₁.map pushoutExtensionL.hom
  let comp12 := equivalenceEdgeComp edge1 edge2
  let comp123 := equivalenceEdgeComp comp12 edge3
  let comp1234 := equivalenceEdgeComp comp123 edge4
  refine ⟨mapVertex ellPb c₀, comp1234, ?_⟩
  exact equivalenceEdgeComp_isEquivalence
    (equivalenceEdgeComp_isEquivalence
      (equivalenceEdgeComp_isEquivalence
        (twoIsoAppEdge_isEquivalence ePb c₀)
        (he₂.map ellSq.hom))
      (twoIsoAppEdge_isEquivalence ePo.symm s₀))
    (he₁.map pushoutExtensionL.hom)

/-- **Diagram-level `DirectDGDiagramLocalizationInput` assembly from shape mapping localizations**:
discharges `squarePostcompFF`, `pullbackCornerPostcompFF`, `pushoutCornerPostcompFF`,
`pullbackExtensionL`, `pullbackExtensionDesc`, `pushoutExtensionL`, `pushoutExtensionDesc`,
`pullbackExtension_isPushout`, and `pushoutExtension_isPullback` automatically from:
- monomorphism-pushout limit/colimit gluing on `directDGEquivalenceForcingQCat`,
- `MappingQuasicategoryLocalizationProperty` for `SquareShape`, `PullbackCornerShape`, and
  `PushoutCornerShape`,
- homotopy-category essential surjectivity of the corner postcomposition maps, and
- marked-edge invariance of the direct-DG pullback and pushout Kan extensions. -/
noncomputable def directDG_diagramLocalizationInput_of_mappingLocalizations
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hGlueLim : HasMonoPushoutLimitGluing directDGEquivalenceForcingQCat)
    (hGlueColim : HasMonoPushoutColimitGluing directDGEquivalenceForcingQCat)
    (hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hEssPb :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PullbackCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hEssPo :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PushoutCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hPbInv :
      letI := hDirect.pullbackKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hPoInv :
      letI := hDirect.pushoutKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom) :
    DirectDGDiagramLocalizationInput hDirect := by
  letI := hDirect.pullbackKanExtension
  letI := hDirect.pushoutKanExtension
  letI := hEssPb
  letI := hEssPo
  let pbDesc := mappingLocalization_descend_mor hLocPb
    (Bicategory.rightAdjoint
        (pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    hPbInv
  let poDesc := mappingLocalization_descend_mor hLocPo
    (Bicategory.leftAdjoint
        (pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
      functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    hPoInv
  exact
    { monoPushoutLimitGluing := hGlueLim
      monoPushoutColimitGluing := hGlueColim
      squarePostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          SquareShape.{1} hLocSquare
      pullbackCornerPostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          PullbackCornerShape.{1} hLocPb
      pushoutCornerPostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          PushoutCornerShape.{1} hLocPo
      pullbackExtensionL := pbDesc.1
      pullbackExtensionDesc := pbDesc.2
      pushoutExtensionL := poDesc.1
      pushoutExtensionDesc := poDesc.2
      pullbackExtension_isPushout :=
        inEssentialImage_descended_pullback_of_direct hDirect
          pbDesc.1 pbDesc.2 poDesc.1 poDesc.2
          (fun c ↦ inEssentialImage_of_hoFunctor_essSurj
            (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) c)
      pushoutExtension_isPullback :=
        inEssentialImage_descended_pushout_of_direct hDirect
          pbDesc.1 pbDesc.2 poDesc.1 poDesc.2
          (fun s ↦ inEssentialImage_of_hoFunctor_essSurj
            (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) s) }

/-- Variant of `directDG_diagramLocalizationInput_of_mappingLocalizations` deriving
`SquareShape` localization from iterated `Δ[1]` arrow localization via
`directDG_mappingLocalization_functorQCatPostcomp_squareShape`. -/
noncomputable def directDG_diagramLocalizationInput_of_iteratedArrow_and_corners
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hGlueLim : HasMonoPushoutLimitGluing directDGEquivalenceForcingQCat)
    (hGlueColim : HasMonoPushoutColimitGluing directDGEquivalenceForcingQCat)
    (hIterArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1})
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGCoherentNerveEdgeMarking))
      (functorQCatPostcomp (Δ[1] : SSet.{1})
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)))
    (hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hEssPb :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PullbackCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hEssPo :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PushoutCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hPbInv :
      letI := hDirect.pullbackKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hPoInv :
      letI := hDirect.pushoutKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom) :
    DirectDGDiagramLocalizationInput hDirect :=
  directDG_diagramLocalizationInput_of_mappingLocalizations hDirect hGlueLim hGlueColim
    (directDG_mappingLocalization_functorQCatPostcomp_squareShape hIterArrow)
    hLocPb hLocPo hEssPb hEssPo hPbInv hPoInv

/-- **Stability transfer on `directDGEquivalenceForcingQCat` from shape mapping localizations**. -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_mappingLocalizations
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hGlueLim : HasMonoPushoutLimitGluing directDGEquivalenceForcingQCat)
    (hGlueColim : HasMonoPushoutColimitGluing directDGEquivalenceForcingQCat)
    (hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hEssPb :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PullbackCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hEssPo :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PushoutCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hPbInv :
      letI := hDirect.pullbackKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hPoInv :
      letI := hDirect.pushoutKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom) :
    StableSquareCalculus directDGEquivalenceForcingQCat :=
  directDGEquivalenceForcing_stableSquareCalculus_of_directDG hDirect
    (directDG_diagramLocalizationInput_of_mappingLocalizations hDirect hGlueLim hGlueColim
      hLocSquare hLocPb hLocPo hEssPb hEssPo hPbInv hPoInv)

end EssentialImageAndLocalizationDescent

/-! ## Section 2: Final Packaging Constructors for `MetrizableLCABoundedDerivedInfinityCategory` -/

section FinalDerivedPackageAssembly

/-- **Canonical top-level Stage 4 packaging constructor** taking Obligation A
(`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`) and Obligation B
(`StableSquareCalculus directDGEquivalenceForcingQCat`). -/
def metrizableLCABoundedDerivedInfinityCategory_of_obligations
    (hBaseChange : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    (hStable : StableSquareCalculus directDGEquivalenceForcingQCat) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory hBaseChange hStable

/-- Construct `MetrizableLCABoundedDerivedInfinityCategory` from the relative-nerve mapping
localization property (`MetrizableDirectDGMappingLocalizationProperty`) and Obligation B. -/
def metrizableLCABoundedDerivedInfinityCategory_of_mappingLocalization
    (hMapLoc : MetrizableDirectDGMappingLocalizationProperty)
    (hStable : StableSquareCalculus directDGEquivalenceForcingQCat) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory
    (metrizableDirectDGMappingLocalizationProperty_iff_baseChange.mp hMapLoc)
    hStable

/-- Construct `MetrizableLCABoundedDerivedInfinityCategory` from the relative internal-hom
precomposition equivalence criterion and Obligation B. -/
def metrizableLCABoundedDerivedInfinityCategory_of_relativeInternalHomPrecomp
    (hRel : ∀ Q : SSet.QCat.{1},
      IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q))
    (hStable : StableSquareCalculus directDGEquivalenceForcingQCat) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory
    (metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_iff_relativeInternalHomPrecomp.mpr hRel)
    hStable

/-- Construct `MetrizableLCABoundedDerivedInfinityCategory` from the Obligation A closure
criterion (`dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence for all `K, Q`)
and Obligation B. -/
def metrizableLCABoundedDerivedInfinityCategory_of_dgPathUnderSliceComparison
    (hcomp : ∀ (K : ComplexCategory) (Q : SSet.QCat.{1}),
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q))
    (hStable : StableSquareCalculus directDGEquivalenceForcingQCat) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory
    (metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_dgPathUnderSliceComparison hcomp)
    hStable

/-- Construct `MetrizableLCABoundedDerivedInfinityCategory` from Obligation A and a
`StableInfinityStructure directDGEquivalenceForcingQCat`. -/
def metrizableLCABoundedDerivedInfinityCategory_of_stableInfinityStructure
    (hBaseChange : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    (hStableInf : StableInfinityStructure directDGEquivalenceForcingQCat) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory hBaseChange
    (StableSquareCalculus.ofStableInfinityStructure hStableInf)

/-- Construct `MetrizableLCABoundedDerivedInfinityCategory` by transporting
`StableSquareCalculus` across any bicategorical equivalence
`e : Bicategory.Equivalence L' directDGEquivalenceForcingQCat`. -/
def metrizableLCABoundedDerivedInfinityCategory_of_bicategoricalEquivalence
    (hBaseChange : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    {L' : SSet.QCat.{1}}
    (hStableL' : StableSquareCalculus L')
    (e : Bicategory.Equivalence L' directDGEquivalenceForcingQCat) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory hBaseChange
    (StableSquareCalculus.ofBicategoricalEquivalence hStableL' e)

/-- Construct `MetrizableLCABoundedDerivedInfinityCategory` from Obligation A,
`StableSquareCalculus directDGHomotopyCoherentNerveQCat`, and
`DirectDGDiagramLocalizationInput`. -/
def metrizableLCABoundedDerivedInfinityCategory_of_directDG
    (hBaseChange : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hInput : DirectDGDiagramLocalizationInput hDirect) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory hBaseChange
    (directDGEquivalenceForcing_stableSquareCalculus_of_directDG hDirect hInput)

/-- End-to-end reduced constructor uniting Obligation A closure
(`dgPathUnderSliceComparisonPrecomp`) with direct-DG stability transfer
(`DirectDGDiagramLocalizationInput`). -/
def metrizableLCABoundedDerivedInfinityCategory_of_dgPathUnderSliceComparison_and_directDG
    (hcomp : ∀ (K : ComplexCategory) (Q : SSet.QCat.{1}),
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q))
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hInput : DirectDGDiagramLocalizationInput hDirect) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_directDG
    (metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_dgPathUnderSliceComparison hcomp)
    hDirect hInput

/-- End-to-end reduced constructor uniting Obligation A closure
(`dgPathUnderSliceComparisonPrecomp`), `StableSquareCalculus directDGHomotopyCoherentNerveQCat`,
monomorphism-pushout gluing, shape-level mapping localizations, corner essential surjectivity,
and marked-edge invariance of the direct-DG pullback/pushout Kan extensions. -/
def metrizableLCABoundedDerivedInfinityCategory_of_dgPathUnderSliceComparison_and_mappingLocalizations
    (hcomp : ∀ (K : ComplexCategory) (Q : SSet.QCat.{1}),
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q))
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hGlueLim : HasMonoPushoutLimitGluing directDGEquivalenceForcingQCat)
    (hGlueColim : HasMonoPushoutColimitGluing directDGEquivalenceForcingQCat)
    (hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hEssPb :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PullbackCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hEssPo :
      (SSet.hoFunctor.map
        (functorQCatPostcomp PushoutCornerShape.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom).toFunctor.EssSurj)
    (hPbInv :
      letI := hDirect.pullbackKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
            (pullbackRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hPoInv :
      letI := hDirect.pushoutKanExtension
      InvertsMarkedEdges
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
            (pushoutRestriction directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_dgPathUnderSliceComparison hcomp
    (directDGEquivalenceForcing_stableSquareCalculus_of_mappingLocalizations hDirect
      hGlueLim hGlueColim hLocSquare hLocPb hLocPo hEssPb hEssPo hPbInv hPoInv)

end FinalDerivedPackageAssembly

/-! ## Section 3: Top-Level Objective 4 Summary Accessors -/

section Objective4SummaryExports

/-- Equivalence between Obligation A (`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`) and
the relative-nerve mapping localization property (`MetrizableDirectDGMappingLocalizationProperty`). -/
theorem metrizableDirectDG_baseChange_iff_mappingLocalization :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence ↔
      MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_iff_baseChange.symm

/-- Equivalence between Obligation A (`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`) and
the relative internal-hom precomposition criterion. -/
theorem metrizableDirectDG_baseChange_iff_relativeInternalHomPrecomp :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence ↔
      ∀ Q : SSet.QCat.{1},
        IsBicategoricalEquivalence (directDGRelativeInternalHomPrecompQCat Q) :=
  metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_iff_relativeInternalHomPrecomp

/-- Extract the direct-DG mapping-quasicategory localization universal property from any
packaged `MetrizableLCABoundedDerivedInfinityCategory`. -/
theorem MetrizableLCABoundedDerivedInfinityCategory.directDG_localizationUniversalProperty
    (pkg : MetrizableLCABoundedDerivedInfinityCategory) :
    MappingQuasicategoryLocalizationProperty
      directDGCoherentNerveEdgeMarking
      directDGCoherentNerveToLocalizedQCatMap :=
  pkg.directDGLocalizationProperty

/-- Extract the relative-nerve mapping-quasicategory localization universal property from any
packaged `MetrizableLCABoundedDerivedInfinityCategory`. -/
theorem MetrizableLCABoundedDerivedInfinityCategory.relative_localizationUniversalProperty
    (pkg : MetrizableLCABoundedDerivedInfinityCategory) :
    MetrizableDirectDGMappingLocalizationProperty :=
  pkg.relativeLocalizationProperty

/-- Extract the base-change equivalence (Obligation A) from any packaged
`MetrizableLCABoundedDerivedInfinityCategory`. -/
theorem MetrizableLCABoundedDerivedInfinityCategory.baseChange_isEquivalence
    (pkg : MetrizableLCABoundedDerivedInfinityCategory) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  pkg.baseChangeIsEquivalence

/-- Extract the `StableSquareCalculus` (Obligation B) from any packaged
`MetrizableLCABoundedDerivedInfinityCategory`. -/
def MetrizableLCABoundedDerivedInfinityCategory.toStableSquareCalculus
    (pkg : MetrizableLCABoundedDerivedInfinityCategory) :
    StableSquareCalculus directDGEquivalenceForcingQCat :=
  pkg.stableSquareCalculus

/-- Extract the ordinary Verdier triangulated package on the bounded homotopy category from any
packaged `MetrizableLCABoundedDerivedInfinityCategory`. -/
def MetrizableLCABoundedDerivedInfinityCategory.toOrdinaryTriangulatedPackage
    (pkg : MetrizableLCABoundedDerivedInfinityCategory) :
    BoundedDerivedWithCycles.Metrizable.HomotopyVerdierTriangulatedPackage :=
  pkg.ordinaryTriangulatedPackage

end Objective4SummaryExports

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
