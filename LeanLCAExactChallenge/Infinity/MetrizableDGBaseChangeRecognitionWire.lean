/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointFiberHigherRelativeLift
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeEndpointRecognition
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientLocalizationUniqueness

/-!
# Wiring unconditional endpoint-fiber recognition into the base-change pipeline

This module wires the unconditional `endpointFiberRecognitionContract` proved in
`EndpointFiberHigherRelativeLift.lean` into both:
1. the ordinary-to-direct-DG base-change map `metrizableOrdinaryToDirectDGBaseChangeQCatMap`,
   discharging the previously conditional coherent-section and postcomposition contracts,
   essential surjectivity / coherent object representatives, and reducing
   `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` to complex-indexed fixed-endpoint
   (equivalently, left-mapping-space) bicategorical equivalences;
2. the ordinary-to-corrected-Drinfeld-quotient comparison map
   `DrinfeldWord.metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap`, proving its
   unconditional essential surjectivity and reducing both its bicategorical equivalence and
   `MetrizableCorrectedQuotientMappingLocalizationProperty` to complex-indexed fixed-endpoint
   (equivalently, left-mapping-space) bicategorical equivalences.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory Opposite Simplicial
open CoherentNervePathFiltration

/-! ## Section 1: General unconditional endpoint and left-mapping recognition -/

/-- Every endpoint fiber of a quasicategory is a quasicategory (in fact a Kan complex). -/
theorem endpointFiber_quasicategory (Q : SSet.QCat.{u}) (x y : Q.obj _⦋0⦌) :
    SSet.Quasicategory (endpointFiber Q.obj x y) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.KanComplex (endpointFiber Q.obj x y) := endpointFiber_kan Q.obj x y
  infer_instance

/-- For any morphism `F : X ⟶ Y` between quasicategories and any pair of vertices `x, y`,
the induced map on endpoint fibers is a bicategorical equivalence if and only if the induced
map on left mapping spaces is a bicategorical equivalence. -/
theorem endpointFiberQCatMap_isBicategoricalEquivalence_iff_leftMappingSpace
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y) (x y : X.obj _⦋0⦌) :
    IsBicategoricalEquivalence
        (endpointFiberQCatMap F x y
          (endpointFiber_quasicategory X x y)
          (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))) ↔
      IsBicategoricalEquivalence (leftMappingSpaceQCatMap F x y) := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have hX_eq : IsBicategoricalEquivalence
      (leftMappingSpaceToEndpointFiberQCat X.obj x y (endpointFiber_quasicategory X x y)) :=
    leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence X.obj x y
      (endpointFiber_quasicategory X x y)
  have hY_eq : IsBicategoricalEquivalence
      (leftMappingSpaceToEndpointFiberQCat Y.obj
        (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
        (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))) :=
    leftMappingSpaceToEndpointFiber_isBicategoricalEquivalence Y.obj
      (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
      (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))
  have hnat : leftMappingSpaceQCatMap F x y ≫
      leftMappingSpaceToEndpointFiberQCat Y.obj
        (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
        (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)) =
      leftMappingSpaceToEndpointFiberQCat X.obj x y (endpointFiber_quasicategory X x y) ≫
        endpointFiberQCatMap F x y (endpointFiber_quasicategory X x y)
          (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact leftMappingSpaceToEndpointFiber_naturality F.hom x y
  constructor
  · intro hEF
    have hcomp : IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap F x y ≫
          leftMappingSpaceToEndpointFiberQCat Y.obj
            (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y)
            (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))) := by
      rw [hnat]
      exact IsBicategoricalEquivalence.comp hX_eq hEF
    exact IsBicategoricalEquivalence.of_comp_right hY_eq hcomp
  · intro hL
    have hcomp : IsBicategoricalEquivalence
        (leftMappingSpaceToEndpointFiberQCat X.obj x y (endpointFiber_quasicategory X x y) ≫
          endpointFiberQCatMap F x y (endpointFiber_quasicategory X x y)
            (endpointFiber_quasicategory Y (F.hom.app (op ⦋0⦌) x) (F.hom.app (op ⦋0⦌) y))) := by
      rw [← hnat]
      exact IsBicategoricalEquivalence.comp hL hY_eq
    exact IsBicategoricalEquivalence.of_comp_left hX_eq hcomp

/-- Unconditional endpoint-fiber recognition for quasicategory functors. -/
theorem endpointFiberRecognition
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hess : (SSet.hoFunctor.map F.hom).toFunctor.EssSurj)
    (hlocal : EndpointFiberLocalEquivalenceInput F
      (endpointFiber_quasicategory X) (endpointFiber_quasicategory Y)) :
    IsBicategoricalEquivalence F :=
  endpointFiberRecognitionContract F
    (endpointFiber_quasicategory X) (endpointFiber_quasicategory Y) hess hlocal

/-- Unconditional left-mapping-space recognition for quasicategory functors. -/
theorem leftMappingSpaceRecognition
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hess : (SSet.hoFunctor.map F.hom).toFunctor.EssSurj)
    (hlocal : ∀ x y : X.obj _⦋0⦌,
      IsBicategoricalEquivalence (leftMappingSpaceQCatMap F x y)) :
    IsBicategoricalEquivalence F :=
  endpointFiberRecognition F hess fun x y ↦
    (endpointFiberQCatMap_isBicategoricalEquivalence_iff_leftMappingSpace F x y).2 (hlocal x y)

namespace MetrizableBoundedComplexes

/-! ## Section 2: Ordinary localization vertices and direct-DG base-change wiring -/

/-- The ordinary localization map is bijective on `0`-simplices. -/
theorem metrizableEquivalenceForcingMap_vertex_bijective :
    Function.Bijective (metrizableEquivalenceForcingMap.app (op ⦋0⦌)) := by
  change Function.Bijective (fun x ↦
    (relativeCategory.toEquivalenceForcingQCat).app (op ⦋0⦌)
      ((relativeCategory.toEquivalenceForcingPresentation).app (op ⦋0⦌) x))
  exact (innerAnodyne_vertex_bijective
    relativeCategory.toEquivalenceForcingQCat_innerAnodyne).comp
      relativeCategory.toEquivalenceForcingPresentation_vertex_bijective

/-- The canonical vertex of `metrizableEquivalenceForcingQCat` represented by a bounded complex. -/
def ordinaryLocalizationVertex (K : ComplexCategory) :
    metrizableEquivalenceForcingQCat.obj _⦋0⦌ :=
  metrizableEquivalenceForcingMap.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm K)

/-- Bounded complexes index the vertices of `metrizableEquivalenceForcingQCat` bijectively. -/
theorem ordinaryLocalizationVertex_bijective :
    Function.Bijective ordinaryLocalizationVertex :=
  metrizableEquivalenceForcingMap_vertex_bijective.comp
    CategoryTheory.nerveEquiv.symm.bijective

/-- Evaluating the base-change map on an ordinary-localization vertex agrees with the direct
DG localization map on the corresponding bounded complex. -/
theorem metrizableOrdinaryToDirectDGBaseChange_on_ordinaryLocalizationVertex
    (K : ComplexCategory) :
    metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
        (ordinaryLocalizationVertex K) =
      metrizableComplexNerveToLocalizedDirectDGQCat.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm K) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.app (op ⦋0⦌)) metrizableOrdinaryToDirectDGBaseChange_triangle)
    (CategoryTheory.nerveEquiv.symm K)
  simpa only [ordinaryLocalizationVertex, NatTrans.comp_app, ConcreteCategory.comp_apply] using h

/-- Coherent object representatives and counit equivalence edges for the base-change map exist
unconditionally from essential surjectivity. -/
theorem metrizableOrdinaryToDirectDGBaseChange_objectChoice :
    Nonempty (EndpointFiberObjectChoice metrizableOrdinaryToDirectDGBaseChangeQCatMap) :=
  endpointFiberEssentialSurjectivityChoices
    metrizableOrdinaryToDirectDGBaseChangeQCatMap
    metrizableOrdinaryToDirectDGBaseChange_essSurj

/-- Unconditional wiring of `endpointFiberRecognitionContract` into the ordinary-to-direct-DG
base-change map: only fixed-endpoint local equivalences remain. -/
theorem metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_endpointLocalEquivalence
    (hlocal : EndpointFiberLocalEquivalenceInput
      metrizableOrdinaryToDirectDGBaseChangeQCatMap
      (endpointFiber_quasicategory metrizableEquivalenceForcingQCat)
      (endpointFiber_quasicategory directDGEquivalenceForcingQCat)) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  endpointFiberRecognition
    metrizableOrdinaryToDirectDGBaseChangeQCatMap
    metrizableOrdinaryToDirectDGBaseChange_essSurj
    hlocal

/-- Complex-indexed endpoint-fiber reduction for
`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`. -/
theorem metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_complexEndpointEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap metrizableOrdinaryToDirectDGBaseChangeQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L)
          (endpointFiber_quasicategory metrizableEquivalenceForcingQCat
            (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))
          (endpointFiber_quasicategory directDGEquivalenceForcingQCat
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex K))
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex L))))) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence := by
  apply metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_endpointLocalEquivalence
  intro x y
  obtain ⟨K, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective x
  obtain ⟨L, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective y
  exact hlocal K L

/-- Left-mapping-space reduction for `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`. -/
theorem metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_leftMappingEquivalence
    (hlocal : ∀ x y : metrizableEquivalenceForcingQCat.obj _⦋0⦌,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap metrizableOrdinaryToDirectDGBaseChangeQCatMap x y)) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  leftMappingSpaceRecognition
    metrizableOrdinaryToDirectDGBaseChangeQCatMap
    metrizableOrdinaryToDirectDGBaseChange_essSurj
    hlocal

/-- Complex-indexed left-mapping-space reduction for
`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`. -/
theorem metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_complexLeftMappingEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap metrizableOrdinaryToDirectDGBaseChangeQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence := by
  apply metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_leftMappingEquivalence
  intro x y
  obtain ⟨K, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective x
  obtain ⟨L, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective y
  exact hlocal K L

/-- Complex-indexed endpoint-fiber equivalence implies the full direct-DG mapping localization
property. -/
theorem metrizableDirectDGMappingLocalizationProperty_of_complexEndpointEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap metrizableOrdinaryToDirectDGBaseChangeQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L)
          (endpointFiber_quasicategory metrizableEquivalenceForcingQCat
            (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))
          (endpointFiber_quasicategory directDGEquivalenceForcingQCat
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex K))
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex L))))) :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_baseChange
    (metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_complexEndpointEquivalence hlocal)

/-- Complex-indexed left-mapping-space equivalence implies the full direct-DG mapping
localization property. -/
theorem metrizableDirectDGMappingLocalizationProperty_of_complexLeftMappingEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap metrizableOrdinaryToDirectDGBaseChangeQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))) :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_baseChange
    (metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_complexLeftMappingEquivalence hlocal)

/-- Complex-indexed endpoint-fiber equivalence transfers the corrected-derived homotopy
equivalence to the localized direct-DG carrier. -/
theorem
  metrizableCorrectedDerivedToLocalizedDirectDGHomotopy_isEquivalence_of_complexEndpointEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap metrizableOrdinaryToDirectDGBaseChangeQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L)
          (endpointFiber_quasicategory metrizableEquivalenceForcingQCat
            (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))
          (endpointFiber_quasicategory directDGEquivalenceForcingQCat
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex K))
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex L))))) :
    metrizableCorrectedDerivedToLocalizedDirectDGHomotopy.IsEquivalence :=
  metrizableCorrectedDerivedToLocalizedDirectDGHomotopy_isEquivalence
    (metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_complexEndpointEquivalence hlocal)

/-- Complex-indexed endpoint-fiber equivalence yields an equivalence between the corrected
bounded derived category and the homotopy category of the localized direct-DG carrier. -/
noncomputable def
    metrizableCorrectedDerivedLocalizedDirectDGHomotopyEquivalence_of_complexEndpointEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap metrizableOrdinaryToDirectDGBaseChangeQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L)
          (endpointFiber_quasicategory metrizableEquivalenceForcingQCat
            (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))
          (endpointFiber_quasicategory directDGEquivalenceForcingQCat
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex K))
            (metrizableOrdinaryToDirectDGBaseChangeQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex L))))) :
    DboundedWithCycles MetrizableLCA.{0} ≌
      SSet.hoFunctor.obj directDGEquivalenceForcingQCat.obj :=
  metrizableCorrectedDerivedLocalizedDirectDGHomotopyEquivalence
    (metrizableOrdinaryToDirectDGBaseChange_isEquivalence_of_complexEndpointEquivalence hlocal)

/-! ## Section 3: Corrected Drinfeld quotient comparison wiring -/

namespace DrinfeldWord

/-- Every vertex of the corrected Drinfeld quotient coherent nerve is in the image of the
ordinary bounded-complex nerve. -/
theorem metrizableComplexNerveToCorrectedQuotientDG_vertex_surjective :
    Function.Surjective
      (metrizableComplexNerveToCorrectedQuotientDG.app (op ⦋0⦌)) := by
  intro F
  change CategoryTheory.EnrichedFunctor SSet
    (CategoryTheory.SimplicialThickening (ULift (Fin (0 + 1))))
    CorrectedQuotientDGSimplicialCategory at F
  let i₀ : CategoryTheory.SimplicialThickening (ULift (Fin (0 + 1))) :=
    OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin (0 + 1))
  let K : ComplexCategory :=
    (show CorrectedQuotientDGSimplicialModuleCategory from (F.obj i₀).unop).unop
  refine ⟨CategoryTheory.ComposableArrows.mk₀ K, ?_⟩
  let G := metrizableComplexNerveToCorrectedQuotientDG.app (op ⦋0⦌)
    (CategoryTheory.ComposableArrows.mk₀ K)
  change G = F
  have thickening_eq
      (i : CategoryTheory.SimplicialThickening (ULift (Fin (0 + 1)))) : i = i₀ := by
    rcases i with ⟨i⟩
    apply congrArg CategoryTheory.SimplicialThickening.mk
    apply ULift.ext
    apply Fin.ext
    omega
  have hobj : ∀ i, G.obj i = F.obj i := fun i ↦ by
    rw [thickening_eq i]
    rfl
  apply CategoryTheory.EnrichedFunctor.ext SSet hobj
  intro i j
  rw [thickening_eq i, thickening_eq j]
  have : IsIso (CategoryTheory.eId SSet i₀) :=
    (Path.thickPathSelfEIdIso i₀).isIso_hom
  apply (cancel_epi (CategoryTheory.eId SSet i₀)).1
  rw [← Category.assoc, G.map_id, F.map_id]
  have h := hobj i₀
  cases h
  rfl

/-- The canonical comparison from bounded complexes to the corrected Drinfeld quotient is
essentially surjective on homotopy categories. -/
theorem metrizableComplexNerveToCorrectedQuotientDG_essSurj :
    (SSet.hoFunctor.map metrizableComplexNerveToCorrectedQuotientDG).toFunctor.EssSurj :=
  hoFunctorMap_essSurj_of_vertex_surjective
    metrizableComplexNerveToCorrectedQuotientDGQCatMap
    metrizableComplexNerveToCorrectedQuotientDG_vertex_surjective

/-- The strict comparison triangle transfers essential surjectivity to the ordinary-to-Drinfeld
localization comparison map. -/
theorem metrizableEquivalenceForcingToCorrectedQuotientDG_essSurj :
    (SSet.hoFunctor.map
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor.EssSurj := by
  let ordinary := (SSet.hoFunctor.map metrizableEquivalenceForcingMap).toFunctor
  let comp := (SSet.hoFunctor.map
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom).toFunctor
  let direct := (SSet.hoFunctor.map metrizableComplexNerveToCorrectedQuotientDG).toFunctor
  have hcat :
      SSet.hoFunctor.map metrizableEquivalenceForcingMap ≫
          SSet.hoFunctor.map metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom =
        SSet.hoFunctor.map metrizableComplexNerveToCorrectedQuotientDG := by
    rw [← SSet.hoFunctor.map_comp]
    exact congrArg SSet.hoFunctor.map metrizableEquivalenceForcingToCorrectedQuotientDG_triangle
  have hcomp : ordinary ⋙ comp = direct := congrArg Cat.Hom.toFunctor hcat
  apply functorEssSurj_right_of_comp ordinary comp
  rw [hcomp]
  exact metrizableComplexNerveToCorrectedQuotientDG_essSurj

/-- Coherent object representatives exist unconditionally for the ordinary-to-Drinfeld
comparison. -/
theorem metrizableEquivalenceForcingToCorrectedQuotientDG_objectChoice :
    Nonempty (EndpointFiberObjectChoice
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap) :=
  endpointFiberEssentialSurjectivityChoices
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
    metrizableEquivalenceForcingToCorrectedQuotientDG_essSurj

/-- Unconditional wiring of `endpointFiberRecognitionContract` into the ordinary-to-Drinfeld
quotient comparison. -/
theorem metrizableEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_endpointLocalEquivalence
    (hlocal : EndpointFiberLocalEquivalenceInput
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
      (endpointFiber_quasicategory metrizableEquivalenceForcingQCat)
      (endpointFiber_quasicategory correctedQuotientDGQCat)) :
    IsBicategoricalEquivalence
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap :=
  endpointFiberRecognition
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
    metrizableEquivalenceForcingToCorrectedQuotientDG_essSurj
    hlocal

/-- Complex-indexed endpoint-fiber reduction for the ordinary-to-Drinfeld quotient comparison. -/
theorem
    metrizableEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_complexEndpointEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L)
          (endpointFiber_quasicategory metrizableEquivalenceForcingQCat
            (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))
          (endpointFiber_quasicategory correctedQuotientDGQCat
            (metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex K))
            (metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex L))))) :
    IsBicategoricalEquivalence
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap := by
  apply metrizableEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_endpointLocalEquivalence
  intro x y
  obtain ⟨K, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective x
  obtain ⟨L, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective y
  exact hlocal K L

/-- Complex-indexed left-mapping-space reduction for the ordinary-to-Drinfeld quotient
comparison. -/
theorem
    metrizableEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_complexLeftMappingEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))) :
    IsBicategoricalEquivalence
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap := by
  apply leftMappingSpaceRecognition
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
    metrizableEquivalenceForcingToCorrectedQuotientDG_essSurj
  intro x y
  obtain ⟨K, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective x
  obtain ⟨L, rfl⟩ := ordinaryLocalizationVertex_bijective.surjective y
  exact hlocal K L

/-- Complex-indexed endpoint-fiber equivalence implies the full mapping-localization property
for the corrected Drinfeld quotient. -/
theorem metrizableCorrectedQuotientMappingLocalizationProperty_of_complexEndpointEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (endpointFiberQCatMap metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L)
          (endpointFiber_quasicategory metrizableEquivalenceForcingQCat
            (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))
          (endpointFiber_quasicategory correctedQuotientDGQCat
            (metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex K))
            (metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap.hom.app (op ⦋0⦌)
              (ordinaryLocalizationVertex L))))) :
    MetrizableCorrectedQuotientMappingLocalizationProperty := by
  change MappingQuasicategoryLocalizationProperty
    (relativeNerveEdgeMarking relativeCategory)
    metrizableComplexNerveToCorrectedQuotientDGQCatMap
  have htri : metrizableEquivalenceForcingQCatMap ≫
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap =
      metrizableComplexNerveToCorrectedQuotientDGQCatMap := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact metrizableEquivalenceForcingToCorrectedQuotientDG_triangle
  rw [← htri]
  exact MappingQuasicategoryLocalizationProperty.postcomp_of_bicategoricalEquivalence
    (relativeNerveEdgeMarking relativeCategory)
    metrizableEquivalenceForcingQCatMap
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
    metrizableEquivalenceForcingMappingLocalizationProperty_direct
    (metrizableEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_complexEndpointEquivalence
      hlocal)

/-- Complex-indexed left-mapping-space equivalence implies the full mapping-localization
property for the corrected Drinfeld quotient. -/
theorem metrizableCorrectedQuotientMappingLocalizationProperty_of_complexLeftMappingEquivalence
    (hlocal : ∀ K L : ComplexCategory,
      IsBicategoricalEquivalence
        (leftMappingSpaceQCatMap metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
          (ordinaryLocalizationVertex K) (ordinaryLocalizationVertex L))) :
    MetrizableCorrectedQuotientMappingLocalizationProperty := by
  change MappingQuasicategoryLocalizationProperty
    (relativeNerveEdgeMarking relativeCategory)
    metrizableComplexNerveToCorrectedQuotientDGQCatMap
  have htri : metrizableEquivalenceForcingQCatMap ≫
      metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap =
      metrizableComplexNerveToCorrectedQuotientDGQCatMap := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact metrizableEquivalenceForcingToCorrectedQuotientDG_triangle
  rw [← htri]
  have heq :=
    metrizableEquivalenceForcingToCorrectedQuotientDG_isEquivalence_of_complexLeftMappingEquivalence
      hlocal
  exact MappingQuasicategoryLocalizationProperty.postcomp_of_bicategoricalEquivalence
    (relativeNerveEdgeMarking relativeCategory)
    metrizableEquivalenceForcingQCatMap
    metrizableEquivalenceForcingToCorrectedQuotientDGQCatMap
    metrizableEquivalenceForcingMappingLocalizationProperty_direct
    heq

end DrinfeldWord

end MetrizableBoundedComplexes

end LeanLCAExactChallenge.Infinity
