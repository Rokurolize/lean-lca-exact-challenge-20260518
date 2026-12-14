/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.LCA.IdempotentComplete
import LeanLCAExactChallenge.Ext.Yoneda
import LeanLCAExactChallenge.BoundedDerived.MetrizableStableBridgeWithCycles
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeMappingEquivalence
import LeanLCAExactChallenge.Infinity.StableSquareCalculus

/-!
# Final unified packaging of the bounded derived infinity-category of metrizable LCA groups

This module provides the top-level Stage 4 packaging structure
`MetrizableLCABoundedDerivedInfinityCategory` and its constructor
`metrizableLCABoundedDerivedInfinityCategory` uniting:

1. The idempotent-complete Quillen exact category `(MetrizableLCA, metrizableLCAExactStructure)`
   (Objectives 1–2) and its Yoneda-Ext groups with additive group structure, degree-zero
   identification, Baer sum, and strict short exact long-exact behavior (Objective 3).
2. The bounded derived infinity-category carrier
   `D^b(MetrizableLCA, E) := directDGEquivalenceForcingQCat`.
3. Its unconditional direct-DG mapping-quasicategory localization universal property
   `directDGEquivalenceForcingMappingLocalizationProperty_direct`.
4. Obligation A (`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`), yielding the full
   relative-nerve mapping-localization property `MetrizableDirectDGMappingLocalizationProperty`.
5. Obligation B (`StableSquareCalculus directDGEquivalenceForcingQCat`), yielding
   `StableInfinityStructure directDGEquivalenceForcingQCat`.
6. The ordinary bounded derived homotopy-category comparison equivalence
   `DboundedWithCycles MetrizableLCA.{0} ≌ SSet.hoFunctor.obj directDGEquivalenceForcingQCat.obj`,
   its canonical factorization isomorphism from bounded complexes, and the unconditional ordinary
   triangulated Verdier package `BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

open CategoryTheory

/-- Alias for the canonical Quillen exact-category structure on default-universe metrizable LCA
groups (`MetrizableLCA.quillenExactCategory`). -/
abbrev metrizableLCAExactStructure : QuillenExactCategory MetrizableLCA.{0} :=
  MetrizableLCA.quillenExactCategory

/-- Unified Stage 4 package bundling Objectives 1–3, the bounded derived infinity-category
`D^b(MetrizableLCA, E) := directDGEquivalenceForcingQCat`, its localization universal properties,
Obligation A (base-change equivalence), Obligation B (`StableSquareCalculus`), and the ordinary
bounded derived / triangulated homotopy-category comparison. -/
structure MetrizableLCABoundedDerivedInfinityCategory where
  /-- Objective 1–2: Quillen exact-category structure on `MetrizableLCA`. -/
  exactStructure : QuillenExactCategory MetrizableLCA.{0}
  /-- Definitional identification of `exactStructure` with `metrizableLCAExactStructure`. -/
  exactStructure_eq : exactStructure = metrizableLCAExactStructure
  /-- Objective 1–2: Idempotent completeness of `MetrizableLCA`. -/
  idempotentComplete : IsIdempotentComplete MetrizableLCA.{0}
  /-- Objective 3: Yoneda-Ext additive group structure on `(MetrizableLCA, E)`. -/
  yonedaExtGroup : ∀ (X Y : MetrizableLCA.{0}) (n : ℕ),
    AddCommGroup (MetrizableLCA.yonedaExt X Y n)
  /-- Objective 3: Degree-zero Yoneda-Ext additive isomorphism with morphisms. -/
  yonedaExtZeroIso : ∀ (X Y : MetrizableLCA.{0}),
    MetrizableLCA.yonedaExt X Y 0 ≃+ (X ⟶ Y)
  /-- Objective 3: Baer sum agrees with the additive group operation on Yoneda-Ext. -/
  yonedaExtBaerSumEqAdd : ∀ (X Y : MetrizableLCA.{0}) (n : ℕ)
    (a b : MetrizableLCA.yonedaExt X Y n),
    MetrizableLCA.yonedaExtBaerSum a b = a + b
  /-- The bounded derived infinity-category carrier `D^b(MetrizableLCA, E)`. -/
  derivedQCat : SSet.QCat.{1}
  /-- Definitional identification of the carrier with `directDGEquivalenceForcingQCat`. -/
  derivedQCat_eq : derivedQCat = directDGEquivalenceForcingQCat
  /-- Unconditional direct-DG mapping-quasicategory localization universal property. -/
  directDGLocalizationProperty :
    MappingQuasicategoryLocalizationProperty
      directDGCoherentNerveEdgeMarking
      directDGCoherentNerveToLocalizedQCatMap
  /-- Obligation A: Base-change bicategorical equivalence from ordinary equivalence forcing. -/
  baseChangeIsEquivalence : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence
  /-- Transferred relative-nerve mapping-quasicategory localization property. -/
  relativeLocalizationProperty : MetrizableDirectDGMappingLocalizationProperty
  /-- Obligation B: Canonical stable square calculus on `directDGEquivalenceForcingQCat`. -/
  stableSquareCalculus : StableSquareCalculus directDGEquivalenceForcingQCat
  /-- Full stable infinity-category structure induced by `stableSquareCalculus`. -/
  stableStructure : StableInfinityStructure directDGEquivalenceForcingQCat
  /-- Ordinary bounded derived comparison equivalence with the homotopy category of
  `directDGEquivalenceForcingQCat`. -/
  homotopyDerivedEquivalence :
    BoundedDerivedWithCycles.Metrizable.OrdinaryCategory ≌
      SSet.hoFunctor.obj directDGEquivalenceForcingQCat.obj
  /-- Canonical factorization of the ordinary comparison functor from bounded complexes. -/
  homotopyDerivedFac :
    BoundedDerivedWithCycles.Metrizable.localization ⋙
        metrizableCorrectedDerivedToLocalizedDirectDGHomotopy ≅
      metrizableLocalizedDirectDGQCatHomotopyFunctor
  /-- Unconditional ordinary triangulated package on the bounded homotopy Verdier quotient. -/
  ordinaryTriangulatedPackage :
    BoundedDerivedWithCycles.Metrizable.HomotopyVerdierTriangulatedPackage

/-- Construct the unified Stage 4 bounded derived infinity-category package for
`(MetrizableLCA, metrizableLCAExactStructure)` from Obligation A (`hbase`) and
Obligation B (`hstable`). -/
def metrizableLCABoundedDerivedInfinityCategory
    (hbase : MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence)
    (hstable : StableSquareCalculus directDGEquivalenceForcingQCat) :
    MetrizableLCABoundedDerivedInfinityCategory where
  exactStructure := metrizableLCAExactStructure
  exactStructure_eq := rfl
  idempotentComplete := inferInstance
  yonedaExtGroup := MetrizableLCA.yonedaExtAddCommGroup
  yonedaExtZeroIso := MetrizableLCA.yonedaExtZeroAddEquivHom
  yonedaExtBaerSumEqAdd := fun _ _ _ a b ↦ MetrizableLCA.yonedaExtBaerSum_eq_add a b
  derivedQCat := directDGEquivalenceForcingQCat
  derivedQCat_eq := rfl
  directDGLocalizationProperty :=
    directDGEquivalenceForcingMappingLocalizationProperty_direct
  baseChangeIsEquivalence := hbase
  relativeLocalizationProperty :=
    metrizableDirectDGMappingLocalizationProperty_of_baseChange hbase
  stableSquareCalculus := hstable
  stableStructure := hstable.toStableInfinityStructure
  homotopyDerivedEquivalence :=
    metrizableCorrectedDerivedLocalizedDirectDGHomotopyEquivalence hbase
  homotopyDerivedFac :=
    metrizableCorrectedDerivedToLocalizedDirectDGHomotopy_fac
  ordinaryTriangulatedPackage :=
    BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage

/-- Direct accessor for the stable infinity-category structure from the unified package. -/
def MetrizableLCABoundedDerivedInfinityCategory.toStableInfinityStructure
    (pkg : MetrizableLCABoundedDerivedInfinityCategory) :
    StableInfinityStructure directDGEquivalenceForcingQCat :=
  pkg.stableStructure

/-- The homotopy category of `directDGEquivalenceForcingQCat` is equivalent to the corrected
ordinary bounded derived category `DboundedWithCycles MetrizableLCA.{0}` for any packaged
instance. -/
def MetrizableLCABoundedDerivedInfinityCategory.homotopyCategoryEquiv
    (pkg : MetrizableLCABoundedDerivedInfinityCategory) :
    DboundedWithCycles MetrizableLCA.{0} ≌
      SSet.hoFunctor.obj directDGEquivalenceForcingQCat.obj :=
  pkg.homotopyDerivedEquivalence

end LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
