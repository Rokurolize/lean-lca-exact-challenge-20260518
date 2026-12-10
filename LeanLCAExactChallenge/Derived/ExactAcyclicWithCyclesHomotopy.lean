/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import Mathlib.CategoryTheory.Localization.Composition
import Mathlib.CategoryTheory.Preadditive.Transfer
import LeanLCAExactChallenge.Derived.ExactAcyclicWithCyclesContractible
import LeanLCAExactChallenge.Derived.BoundedDerivedWithCycles

/-!
# Homotopy-category surface for cycle-object acyclicity

This module lifts `exactAcyclicWithCycles` to the homotopy category and relates the
corrected bounded mapping-cone weak equivalences to the corresponding `trW` class.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe v u

namespace LeanLCAExactChallenge

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped ZeroObject

/-- A full essentially-surjective functor maps the inverse image of an isomorphism-respecting
morphism property back onto that property. -/
theorem MorphismProperty.le_map_inverseImage_of_full_essSurj
    {D : Type*} {E : Type*} [Category D] [Category E]
    (F : D ⥤ E) [F.Full] [F.EssSurj] (P : MorphismProperty E) [P.RespectsIso] :
    P ≤ (P.inverseImage F).map F := by
  intro X Y f hf
  let X' := F.objPreimage X
  let Y' := F.objPreimage Y
  let eX := F.objObjPreimageIso X
  let eY := F.objObjPreimageIso Y
  let f' : X' ⟶ Y' := F.preimage (eX.hom ≫ f ≫ eY.inv)
  refine ⟨X', Y', f', ?_, ?_⟩
  · change P (F.map f')
    rw [Functor.map_preimage]
    exact (P.arrow_mk_iso_iff (Arrow.isoMk eX eY (by simp))).2 hf
  · refine ⟨Arrow.isoMk eX eY ?_⟩
    dsimp [f']
    rw [Functor.map_preimage]
    simp

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [QuillenExactCategory C]

/-- Corrected acyclic complexes as an object predicate on the homotopy category. -/
def exactAcyclicWithCyclesHomotopyObject :
    ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
  fun K => exactAcyclicWithCycles C K.as

/-- On quotient objects, the corrected homotopy-object predicate is the original predicate. -/
theorem exactAcyclicWithCyclesHomotopyObject_quotient_obj_iff
    (K : CochainComplex C ℤ) :
    exactAcyclicWithCyclesHomotopyObject C
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) ↔
      exactAcyclicWithCycles C K := by
  rfl

/-- Object-level input for making corrected acyclicity descend to the homotopy category. -/
structure ExactAcyclicWithCyclesHomotopyEquivInvarianceInput : Prop where
  exactAcyclicWithCycles_of_homotopyEquiv :
    ∀ {K L : CochainComplex C ℤ}, HomotopyEquiv K L →
      exactAcyclicWithCycles C K → exactAcyclicWithCycles C L

/-- Homology-level detection input for corrected cycle-object acyclicity.  This isolates the
homotopy-invariant homology part from the exact-category cycle-object realization part. -/
structure ExactAcyclicWithCyclesHomologyDetectionInput : Prop where
  hasHomology : ∀ (K : CochainComplex C ℤ) (i : ℤ), K.HasHomology i
  isZero_homology_of_exactAcyclicWithCycles :
    ∀ (K : CochainComplex C ℤ), exactAcyclicWithCycles C K →
      ∀ i : ℤ, letI : K.HasHomology i := hasHomology K i; IsZero (K.homology i)
  exactAcyclicWithCycles_of_isZero_homology :
    ∀ (K : CochainComplex C ℤ),
      (∀ i : ℤ, letI : K.HasHomology i := hasHomology K i; IsZero (K.homology i)) →
        exactAcyclicWithCycles C K

/-- Degreewise exactness detection input for corrected cycle-object acyclicity. -/
structure ExactAcyclicWithCyclesExactAtDetectionInput : Prop where
  hasHomology : ∀ (K : CochainComplex C ℤ) (i : ℤ), K.HasHomology i
  exactAt_of_exactAcyclicWithCycles :
    ∀ (K : CochainComplex C ℤ), exactAcyclicWithCycles C K → ∀ i : ℤ, K.ExactAt i
  exactAcyclicWithCycles_of_exactAt :
    ∀ (K : CochainComplex C ℤ), (∀ i : ℤ, K.ExactAt i) →
      exactAcyclicWithCycles C K

/-- Reverse degreewise exactness detection input.  For `MetrizableLCA`, the forward
direction is supplied by the cycle-object kernel calculation. -/
structure ExactAcyclicWithCyclesExactAtReverseDetectionInput : Prop where
  hasHomology : ∀ (K : CochainComplex C ℤ) (i : ℤ), K.HasHomology i
  exactAcyclicWithCycles_of_exactAt :
    ∀ (K : CochainComplex C ℤ), (∀ i : ℤ, K.ExactAt i) →
      exactAcyclicWithCycles C K

/-- Canonical strict kernel cycles give the reverse direction for `MetrizableLCA`. -/
theorem exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableCanonicalCycleStrict
    (E : MetrizableLCA.ExactAtCanonicalCycleStrictInput.{u}) :
    ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u} where
  hasHomology := E.hasHomology
  exactAcyclicWithCycles_of_exactAt := by
    intro K hK
    exact MetrizableLCA.exactAcyclicWithCycles_of_exactAtCanonicalCycleStrictInput E K hK

/-- Canonical boundary open maps give the reverse direction for `MetrizableLCA`. -/
theorem exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableCanonicalCycleOpenMap
    (E : MetrizableLCA.ExactAtCanonicalCycleOpenMapInput.{u}) :
    ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u} :=
  exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableCanonicalCycleStrict
    (MetrizableLCA.exactAtCanonicalCycleStrictInput_of_openMapInput E)

/-- Canonical boundary topology gives the reverse direction for `MetrizableLCA`. -/
theorem exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableBoundaryTopology
    (hasHomology : ∀ (K : CochainComplex MetrizableLCA.{u} ℤ) (i : ℤ), K.HasHomology i)
    (E : MetrizableLCA.ExactAtCanonicalCycleBoundaryTopologyInput.{u}) :
    ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u} :=
  exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableCanonicalCycleStrict
    (MetrizableLCA.exactAtCanonicalCycleStrictInput_of_boundaryTopologyInput hasHomology E)

/-- Sigma-compact source boundary maps give the reverse direction for `MetrizableLCA`. -/
theorem exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableSigmaCompactSource
    (E : MetrizableLCA.ExactAtCanonicalCycleSigmaCompactSourceInput.{u}) :
    ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u} :=
  exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableCanonicalCycleOpenMap
    (MetrizableLCA.exactAtCanonicalCycleOpenMapInput_of_sigmaCompactSourceInput E)

/-- Sigma-compact source topology gives the reverse direction for `MetrizableLCA`. -/
theorem exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableSigmaCompactTopology
    (hasHomology : ∀ (K : CochainComplex MetrizableLCA.{u} ℤ) (i : ℤ), K.HasHomology i)
    (E : MetrizableLCA.ExactAtCanonicalCycleSigmaCompactSourceTopologyInput.{u}) :
    ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u} :=
  exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableBoundaryTopology
    hasHomology
    (MetrizableLCA.exactAtCanonicalCycleBoundaryTopologyInput_of_sigmaCompactSourceTopologyInput
      E)

/-- Canonical differential-open maps give the reverse direction for `MetrizableLCA`. -/
theorem
    exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableDifferentialOpenMap
    (E : MetrizableLCA.ExactAtCanonicalCycleDifferentialOpenMapInput.{u}) :
    ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u} :=
  exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableCanonicalCycleOpenMap
    (MetrizableLCA.exactAtCanonicalCycleOpenMapInput_of_differentialOpenMapInput E)

/-- Canonical differential topology gives the reverse direction for `MetrizableLCA`. -/
theorem
    exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableDifferentialTopology
    (hasHomology : ∀ (K : CochainComplex MetrizableLCA.{u} ℤ) (i : ℤ), K.HasHomology i)
    (E : MetrizableLCA.ExactAtCanonicalCycleDifferentialTopologyInput.{u}) :
    ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u} :=
  exactAcyclicWithCyclesExactAtReverseDetectionInput_of_metrizableBoundaryTopology
    hasHomology
    (MetrizableLCA.exactAtCanonicalCycleBoundaryTopologyInput_of_differentialTopologyInput E)

/-- Metrizable cycle-object data imply degreewise exactness, so any reverse
realization input upgrades to two-sided `ExactAt` detection on that route. -/
theorem exactAcyclicWithCyclesExactAtDetectionInput_of_metrizableReverse
    (E : ExactAcyclicWithCyclesExactAtReverseDetectionInput MetrizableLCA.{u}) :
    ExactAcyclicWithCyclesExactAtDetectionInput MetrizableLCA.{u} where
  hasHomology := E.hasHomology
  exactAt_of_exactAcyclicWithCycles := by
    intro K hK i
    exact MetrizableLCA.exactAt_of_exactAcyclicWithCycles E.hasHomology hK i
  exactAcyclicWithCycles_of_exactAt := E.exactAcyclicWithCycles_of_exactAt

/-- Degreewise exactness detection supplies homology detection for corrected cycle-object
acyclicity. -/
theorem exactAcyclicWithCyclesHomologyDetectionInput_of_exactAtDetection
    (E : ExactAcyclicWithCyclesExactAtDetectionInput C) :
    ExactAcyclicWithCyclesHomologyDetectionInput C where
  hasHomology := E.hasHomology
  isZero_homology_of_exactAcyclicWithCycles := by
    intro K hK i
    letI : K.HasHomology i := E.hasHomology K i
    exact (HomologicalComplex.exactAt_iff_isZero_homology (K := K) (i := i)).mp
      (E.exactAt_of_exactAcyclicWithCycles K hK i)
  exactAcyclicWithCycles_of_isZero_homology := by
    intro K hK
    apply E.exactAcyclicWithCycles_of_exactAt
    intro i
    letI : K.HasHomology i := E.hasHomology K i
    exact (HomologicalComplex.exactAt_iff_isZero_homology (K := K) (i := i)).mpr
      (hK i)

/-- Homology detection identifies the corrected homotopy predicate with the homological
kernel of the degree-zero homology functor. -/
theorem exactAcyclicWithCyclesHomotopyObject_eq_homologicalKernel_of_homologyDetection
    [CategoryWithHomology C]
    (H : ExactAcyclicWithCyclesHomologyDetectionInput C) :
    exactAcyclicWithCyclesHomotopyObject C =
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologicalKernel := by
  ext X
  rw [Functor.mem_homologicalKernel_iff]
  constructor
  · intro h n
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    change IsZero ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).obj
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K))
    have hKzero := H.isZero_homology_of_exactAcyclicWithCycles K h n
    change IsZero ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).obj K)
      at hKzero
    exact IsZero.of_iso hKzero
      ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app K)
  · intro h
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    apply H.exactAcyclicWithCycles_of_isZero_homology
    intro n
    have hn := h n
    change IsZero ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).obj
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) at hn
    have hKzero :
        IsZero ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).obj K) :=
      IsZero.of_iso hn
        ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app K).symm
    change IsZero (K.homology n)
    exact hKzero

/-- If the corrected predicate is identified with the homological kernel of a homological
functor, mathlib supplies the middle-object distinguished-triangle closure directly. -/
theorem exactAcyclicWithCyclesHomotopyObject_isTriangulatedClosed2_of_homologicalKernel
    [HasZeroObject C] [HasBinaryBiproducts C]
    {A : Type*} [Category A] [Abelian A]
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ A)
    [F.IsHomological]
    (identify : ∀ X, exactAcyclicWithCyclesHomotopyObject C X ↔ F.homologicalKernel X) :
    (exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂ where
  ext₂' := by
    intro T hT h₁ h₃
    have h₂ : F.homologicalKernel.isoClosure T.obj₂ :=
      ObjectProperty.ext_of_isTriangulatedClosed₂' (P := F.homologicalKernel) T hT
        ((identify T.obj₁).mp h₁) ((identify T.obj₃).mp h₃)
    rcases h₂ with ⟨X₂, hX₂, e⟩
    exact ⟨X₂, (identify X₂).mpr hX₂, e⟩

/-- Homology detection of corrected cycle-object acyclicity implies invariance under
homotopy equivalences, since homotopy equivalences induce isomorphisms on homology. -/
theorem exactAcyclicWithCyclesHomotopyEquivInvarianceInput_of_homologyDetection
    (H : ExactAcyclicWithCyclesHomologyDetectionInput C) :
    ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C where
  exactAcyclicWithCycles_of_homotopyEquiv := by
    intro K L e hK
    apply H.exactAcyclicWithCycles_of_isZero_homology
    intro i
    letI : K.HasHomology i := H.hasHomology K i
    letI : L.HasHomology i := H.hasHomology L i
    exact IsZero.of_iso (H.isZero_homology_of_exactAcyclicWithCycles K hK i)
      (HomotopyEquiv.toHomologyIso e i).symm

/-- Homotopy-equivalence invariance makes the corrected homotopy object predicate iso-closed. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
    (I : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C) :
    (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms where
  of_iso := by
    intro X Y e hX
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    exact I.exactAcyclicWithCycles_of_homotopyEquiv
      (HomotopyCategory.homotopyEquivOfIso e) hX

/-- Homotopy-category iso-closedness gives homotopy-equivalence invariance. -/
theorem
    exactAcyclicWithCyclesHomotopyEquivInvarianceInput_of_isClosedUnderIsomorphisms
    (hP : (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms) :
    ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C := by
  haveI := hP
  exact
    { exactAcyclicWithCycles_of_homotopyEquiv := by
        intro K L e hK
        exact (exactAcyclicWithCyclesHomotopyObject C).prop_of_iso
          (HomotopyCategory.isoOfHomotopyEquiv e) hK }

/-- The explicit homotopy-equivalence input is exactly homotopy-category iso-closedness. -/
theorem
    exactAcyclicWithCyclesHomotopyEquivInvarianceInput_iff_isClosedUnderIsomorphisms :
    ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C ↔
      (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms := by
  constructor
  · exact
      exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
        C
  · exact
      exactAcyclicWithCyclesHomotopyEquivInvarianceInput_of_isClosedUnderIsomorphisms
        C

/-- Corrected acyclic homotopy objects contain a zero object. -/
instance exactAcyclicWithCyclesHomotopyObject_containsZero [HasZeroObject C] :
    (exactAcyclicWithCyclesHomotopyObject C).ContainsZero where
  exists_zero := by
    refine ⟨(HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (0 : CochainComplex C ℤ),
      ?_, ?_⟩
    · exact Functor.map_isZero (HomotopyCategory.quotient C (ComplexShape.up ℤ))
        (isZero_zero (CochainComplex C ℤ) : IsZero (0 : CochainComplex C ℤ))
    · exact exactAcyclicWithCycles_zero C

/-- The isomorphism closure of corrected acyclic homotopy objects. -/
abbrev exactAcyclicWithCyclesHomotopyIsoClosure :
    ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
  (exactAcyclicWithCyclesHomotopyObject C).isoClosure

/-- The isomorphism closure is closed under homotopy-category isomorphisms by construction. -/
instance exactAcyclicWithCyclesHomotopyIsoClosure_isClosedUnderIsomorphisms :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).IsClosedUnderIsomorphisms := by
  dsimp [exactAcyclicWithCyclesHomotopyIsoClosure]
  infer_instance

/-- The isomorphism closure still contains a zero object. -/
instance exactAcyclicWithCyclesHomotopyIsoClosure_containsZero [HasZeroObject C] :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).ContainsZero := by
  dsimp [exactAcyclicWithCyclesHomotopyIsoClosure]
  infer_instance

/-- The isomorphism closure of corrected acyclic homotopy objects is stable under shifts. -/
noncomputable instance exactAcyclicWithCyclesHomotopyIsoClosure_isStableUnderShift :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := by
    refine ⟨?_⟩
    rintro K ⟨K', hK', ⟨e⟩⟩
    obtain ⟨K₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective K'
    refine ⟨(HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (K₀⟦n⟧),
      exactAcyclicWithCycles_shift C K₀ n hK', ?_⟩
    exact ⟨(shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) n).mapIso e ≪≫
      (((HomotopyCategory.quotient C (ComplexShape.up ℤ)).commShiftIso n).app K₀).symm⟩

/-- For metrizable LCA groups, compatible identifications of the first two objects of a
distinguished triangle with a strict mapping-cone triangle transfer corrected acyclicity
to the third object. -/
theorem
    metrizableExactAcyclicWithCyclesHomotopyIsoClosure_distinguished_ext3_of_triangleh_iso12
    {T : Triangle (HomotopyCategory MetrizableLCA.{u} (ComplexShape.up ℤ))}
    (hT : T ∈ distTriang (HomotopyCategory MetrizableLCA.{u} (ComplexShape.up ℤ)))
    {K L : CochainComplex MetrizableLCA.{u} ℤ} (f : K ⟶ L)
    (e₁ : (CochainComplex.mappingCone.triangleh f).obj₁ ≅ T.obj₁)
    (e₂ : (CochainComplex.mappingCone.triangleh f).obj₂ ≅ T.obj₂)
    (comm : (CochainComplex.mappingCone.triangleh f).mor₁ ≫ e₂.hom =
      e₁.hom ≫ T.mor₁)
    (hK : exactAcyclicWithCycles MetrizableLCA.{u} K)
    (hL : exactAcyclicWithCycles MetrizableLCA.{u} L) :
    exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{u} T.obj₃ := by
  let e : CochainComplex.mappingCone.triangleh f ≅ T :=
    isoTriangleOfIso₁₂ (CochainComplex.mappingCone.triangleh f) T
      (HomotopyCategory.mappingCone_triangleh_distinguished f) hT e₁ e₂ comm
  refine ⟨_, MetrizableLCA.exactAcyclicWithCycles_mappingCone f hK hL, ?_⟩
  exact ⟨(Triangle.π₃.mapIso e).symm⟩

/-- The isomorphism closure of corrected acyclic metrizable LCA complexes is closed under
mapping-cone third objects of arbitrary distinguished triangles. -/
theorem metrizableExactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed3 :
    (exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{u}).IsTriangulatedClosed₃ := by
  apply ObjectProperty.IsTriangulatedClosed₃.mk'
  intro T hT h₁ h₂
  rcases h₁ with ⟨X₁, hX₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨X₂, hX₂, ⟨e₂⟩⟩
  obtain ⟨K₁, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₁
  obtain ⟨K₂, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₂
  let F := HomotopyCategory.quotient MetrizableLCA.{u} (ComplexShape.up ℤ)
  let q : F.obj K₁ ⟶ F.obj K₂ := e₁.inv ≫ T.mor₁ ≫ e₂.hom
  let f : K₁ ⟶ K₂ := F.preimage q
  have hmap : F.map f = e₁.inv ≫ T.mor₁ ≫ e₂.hom := by
    exact Functor.map_preimage F q
  have comm : (CochainComplex.mappingCone.triangleh f).mor₁ ≫ e₂.inv =
      e₁.inv ≫ T.mor₁ := by
    dsimp [CochainComplex.mappingCone.triangleh]
    rw [hmap]
    simp
  exact
    metrizableExactAcyclicWithCyclesHomotopyIsoClosure_distinguished_ext3_of_triangleh_iso12
      hT f e₁.symm e₂.symm comm hX₁ hX₂

/-- The corrected acyclic metrizable LCA homotopy iso-closure is unconditionally closed in
the middle-object sense. -/
theorem metrizableExactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_direct :
    (exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{u}).IsTriangulatedClosed₂ := by
  haveI :
      (exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{u}).IsTriangulatedClosed₃ :=
    metrizableExactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed3
  exact ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

noncomputable instance
    metrizableExactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2 :
    (exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{u}).IsTriangulatedClosed₂ :=
  metrizableExactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_direct

/-- In a standard mapping-cone triangle, corrected acyclicity of the target is exactly the
middle-object corrected homotopy predicate. -/
theorem exactAcyclicWithCyclesHomotopyObject_triangleh_ext2 [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hL : exactAcyclicWithCycles C L) :
    exactAcyclicWithCyclesHomotopyObject C (CochainComplex.mappingCone.triangleh f).obj₂ :=
  hL

/-- In a distinguished triangle, compatible isomorphisms on the first and third objects
identify it with a strict mapping-cone triangle enough to transfer corrected acyclicity of
the middle object into the corrected homotopy-object isomorphism closure. -/
theorem exactAcyclicWithCyclesHomotopyObject_distinguished_ext2_of_triangleh_iso13
    [HasZeroObject C] [HasBinaryBiproducts C]
    {T : Triangle (HomotopyCategory C (ComplexShape.up ℤ))}
    (hT : T ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ)))
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (e₁ : (CochainComplex.mappingCone.triangleh f).obj₁ ≅ T.obj₁)
    (e₃ : (CochainComplex.mappingCone.triangleh f).obj₃ ≅ T.obj₃)
    (comm : (CochainComplex.mappingCone.triangleh f).mor₃ ≫
        (shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)).map e₁.hom =
      e₃.hom ≫ T.mor₃)
    (hL : exactAcyclicWithCycles C L) :
    exactAcyclicWithCyclesHomotopyIsoClosure C T.obj₂ := by
  let e : CochainComplex.mappingCone.triangleh f ≅ T :=
    isoTriangleOfIso₁₃ (CochainComplex.mappingCone.triangleh f) T
      (HomotopyCategory.mappingCone_triangleh_distinguished f) hT e₁ e₃ comm
  exact ⟨_, exactAcyclicWithCyclesHomotopyObject_triangleh_ext2 C f hL,
    ⟨(Triangle.π₂.mapIso e).symm⟩⟩

/-- The strict-realization input needed to make the isomorphism closure of corrected
acyclic homotopy objects closed under distinguished triangles. -/
abbrev exactAcyclicWithCyclesHomotopyIsoClosureTrianglehIso13Realization
    [HasZeroObject C] [HasBinaryBiproducts C] : Prop :=
  ∀ {T : Triangle (HomotopyCategory C (ComplexShape.up ℤ))},
    T ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ)) →
    exactAcyclicWithCyclesHomotopyIsoClosure C T.obj₁ →
    exactAcyclicWithCyclesHomotopyIsoClosure C T.obj₃ →
    ∃ (K L : CochainComplex C ℤ) (f : K ⟶ L)
      (e₁ : (CochainComplex.mappingCone.triangleh f).obj₁ ≅ T.obj₁)
      (e₃ : (CochainComplex.mappingCone.triangleh f).obj₃ ≅ T.obj₃),
        (CochainComplex.mappingCone.triangleh f).mor₃ ≫
            (shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)).map e₁.hom =
          e₃.hom ≫ T.mor₃ ∧
        exactAcyclicWithCycles C L

/-- Strict realization gives middle-object distinguished-triangle closure for the corrected
homotopy-object isomorphism closure. -/
theorem
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_of_triangleh_iso13_realization
    [HasZeroObject C] [HasBinaryBiproducts C]
    (realize : exactAcyclicWithCyclesHomotopyIsoClosureTrianglehIso13Realization C) :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂ := by
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT h₁ h₃
  rcases realize hT h₁ h₃ with ⟨K, L, f, e₁, e₃, comm, hL⟩
  exact exactAcyclicWithCyclesHomotopyObject_distinguished_ext2_of_triangleh_iso13 C
    hT f e₁ e₃ comm hL

/-- The isomorphism closure is triangulated once distinguished-triangle closure is supplied. -/
theorem
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulated where

/-- Distinguished-triangle closure of the underlying predicate transfers to its iso-closure. -/
theorem
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_of_homotopyObject
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂ := by
  infer_instance

/-- If corrected acyclicity descends to the homotopy category, `Closed₂` for its iso-closure
reflects back to the underlying corrected homotopy-object predicate. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_isTriangulatedClosed2_of_isoClosure_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂ := by
  rw [← ObjectProperty.isoClosure_eq_self (P := exactAcyclicWithCyclesHomotopyObject C)]
  infer_instance

/-- Homotopy descent plus strict realization make the corrected homotopy-object predicate
itself `Closed₂`, not only its iso-closure. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_isTriangulatedClosed2_of_descent_realization
    [HasZeroObject C] [HasBinaryBiproducts C]
    (descent : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C)
    (realize : exactAcyclicWithCyclesHomotopyIsoClosureTrianglehIso13Realization C) :
    (exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂ := by
  haveI : (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms :=
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
      C descent
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂ :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_of_triangleh_iso13_realization
      C realize
  exact exactAcyclicWithCyclesHomotopyObject_isTriangulatedClosed2_of_isoClosure_closed2 C

/-- Closing corrected acyclic homotopy objects under isomorphism does not change `trW`. -/
theorem exactAcyclicWithCyclesHomotopyIsoClosure_trW
    [HasZeroObject C] [HasBinaryBiproducts C] :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW =
      (exactAcyclicWithCyclesHomotopyObject C).trW := by
  exact ObjectProperty.trW_isoClosure (exactAcyclicWithCyclesHomotopyObject C)

/-- If the corrected predicate descends to the homotopy category, it is shift-stable there. -/
noncomputable instance
    exactAcyclicWithCyclesHomotopyObject_isStableUnderShift_of_isClosedUnderIsomorphisms
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms] :
    (exactAcyclicWithCyclesHomotopyObject C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := by
    refine ⟨?_⟩
    intro K hK
    obtain ⟨K₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    exact (exactAcyclicWithCyclesHomotopyObject C).prop_of_iso
      (((HomotopyCategory.quotient C (ComplexShape.up ℤ)).commShiftIso n).app K₀)
      (exactAcyclicWithCycles_shift C K₀ n hK)

/-- With iso-closedness, the remaining triangulated-subcategory obligation is closed₂. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_isTriangulated_of_isTriangulatedClosed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).IsTriangulated where

/-- A triangulated corrected object predicate gives left calculus for its `trW` class. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasLeftCalculusOfFractions_of_isTriangulated
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulated] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasLeftCalculusOfFractions := by
  infer_instance

/-- A triangulated corrected object predicate gives right calculus for its `trW` class. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasRightCalculusOfFractions_of_isTriangulated
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulated] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasRightCalculusOfFractions := by
  infer_instance

/-- Iso-closedness and closed₂ give left calculus for the corrected object `trW` class. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasLeftCalculusOfFractions_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasLeftCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    exactAcyclicWithCyclesHomotopyObject_isTriangulated_of_isTriangulatedClosed2 C
  exact
    exactAcyclicWithCyclesHomotopyObject_trW_hasLeftCalculusOfFractions_of_isTriangulated
      C

/-- Iso-closedness and closed₂ give right calculus for the corrected object `trW` class. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasRightCalculusOfFractions_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasRightCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    exactAcyclicWithCyclesHomotopyObject_isTriangulated_of_isTriangulatedClosed2 C
  exact
    exactAcyclicWithCyclesHomotopyObject_trW_hasRightCalculusOfFractions_of_isTriangulated
      C

/-- Triangulating the iso-closure gives left calculus for the corrected object `trW`. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasLeftCalculusOfFractions_of_isoClosureClosed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasLeftCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulated :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2 C
  rw [← exactAcyclicWithCyclesHomotopyIsoClosure_trW C]
  infer_instance

/-- Triangulating the iso-closure gives right calculus for the corrected object `trW`. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasRightCalculusOfFractions_of_isoClosureClosed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasRightCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulated :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2 C
  rw [← exactAcyclicWithCyclesHomotopyIsoClosure_trW C]
  infer_instance

/-- Closed₂ for the underlying predicate gives left calculus through the iso-closure. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasLeftCalculusOfFractions_of_homotopyObjectClosed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasLeftCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂ :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_of_homotopyObject C
  exact
    exactAcyclicWithCyclesHomotopyObject_trW_hasLeftCalculusOfFractions_of_isoClosureClosed2
      C

/-- Closed₂ for the underlying predicate gives right calculus through the iso-closure. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_hasRightCalculusOfFractions_of_homotopyObjectClosed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyObject C).trW.HasRightCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂ :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_of_homotopyObject C
  exact
    exactAcyclicWithCyclesHomotopyObject_trW_hasRightCalculusOfFractions_of_isoClosureClosed2
      C

/-- Closed₂ for the iso-closure gives Verdier left calculus directly. -/
theorem
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_hasLeftCalculusOfFractions_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.HasLeftCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulated :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2 C
  infer_instance

/-- Closed₂ for the iso-closure gives Verdier right calculus directly. -/
theorem
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_hasRightCalculusOfFractions_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.HasRightCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulated :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2 C
  infer_instance

/-- Corrected acyclic bounded homotopy objects inside the bounded homotopy category. -/
abbrev boundedExactAcyclicWithCyclesHomotopyObject :
    ObjectProperty (BoundedHomotopyCategory C) :=
  (exactAcyclicWithCyclesHomotopyIsoClosure C).inverseImage (BoundedHomotopyCategory.ι C)

/-- Corrected acyclic bounded homotopy objects are isomorphism-closed. -/
instance boundedExactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms :
    (boundedExactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms := by
  dsimp [boundedExactAcyclicWithCyclesHomotopyObject]
  infer_instance

/-- Corrected acyclic bounded homotopy objects contain zero. -/
instance boundedExactAcyclicWithCyclesHomotopyObject_containsZero [HasZeroObject C] :
    (boundedExactAcyclicWithCyclesHomotopyObject C).ContainsZero := by
  dsimp [boundedExactAcyclicWithCyclesHomotopyObject]
  infer_instance

/-- Corrected acyclic bounded homotopy objects are shift-stable once the source is triangulated. -/
noncomputable instance boundedExactAcyclicWithCyclesHomotopyObject_isStableUnderShift
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    (boundedExactAcyclicWithCyclesHomotopyObject C).IsStableUnderShift ℤ := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  dsimp [boundedExactAcyclicWithCyclesHomotopyObject]
  infer_instance

/-- Under the two closed₂ inputs, corrected acyclic bounded homotopy objects are triangulated. -/
theorem boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  haveI : (boundedHomotopyObject C).IsTriangulated :=
    boundedHomotopyObject_isTriangulated_of_isTriangulatedClosed2 C
  haveI : (exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulated :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2 C
  dsimp [boundedExactAcyclicWithCyclesHomotopyObject]
  infer_instance

/-- The corrected bounded homotopy Verdier quotient under the bounded-source closure input. -/
abbrev BoundedExactAcyclicWithCyclesHomotopyVerdierCategory
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] : Type (max u v) :=
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Localization

/-- The ambient corrected homotopy Verdier quotient. -/
abbrev ExactAcyclicWithCyclesHomotopyVerdierCategory
    [HasZeroObject C] [HasBinaryBiproducts C] : Type (max u v) :=
  (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Localization

/-- The bounded corrected Verdier weak equivalences map to the ambient corrected `trW`. -/
abbrev boundedExactAcyclicWithCyclesHomotopyObjectToIsoClosure_trW
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    LocalizerMorphism (boundedExactAcyclicWithCyclesHomotopyObject C).trW
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  refine
    { functor := BoundedHomotopyCategory.ι C
      map := ?_ }
  intro X Y f hf
  rcases hf with ⟨Z, g, h, hT, hZ⟩
  refine ⟨(BoundedHomotopyCategory.ι C).obj Z, (BoundedHomotopyCategory.ι C).map g,
    (BoundedHomotopyCategory.ι C).map h ≫
      ((BoundedHomotopyCategory.ι C).commShiftIso (1 : ℤ)).hom.app X, ?_, hZ⟩
  exact (BoundedHomotopyCategory.ι C).map_distinguished _ hT

/-- The comparison functor from the bounded corrected homotopy Verdier quotient to the
ambient corrected homotopy Verdier quotient. -/
noncomputable abbrev boundedExactAcyclicWithCyclesHomotopyVerdierComparison
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C ⥤
      ExactAcyclicWithCyclesHomotopyVerdierCategory C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  exact (boundedExactAcyclicWithCyclesHomotopyObjectToIsoClosure_trW C).localizedFunctor
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q

/-- The bounded-to-ambient corrected Verdier comparison commutes with the two Verdier
localization functors. -/
noncomputable def boundedExactAcyclicWithCyclesHomotopyVerdierComparisonLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    BoundedHomotopyCategory.ι C ⋙ (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q ≅
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q ⋙
        boundedExactAcyclicWithCyclesHomotopyVerdierComparison C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactAcyclicWithCyclesHomotopyObjectToIsoClosure_trW C
  letI : CatCommSq Φ.functor (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
      (Φ.localizedFunctor (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
        (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q) :=
    Φ.catCommSq (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
  exact CatCommSq.iso Φ.functor (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
    (Φ.localizedFunctor (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q)

/-- Under closed₂ hypotheses, the corrected bounded homotopy Verdier quotient is preadditive. -/
noncomputable instance
    boundedExactAcyclicWithCyclesHomotopyVerdierCategory_preadditive_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    Preadditive (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  haveI : (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 C
  haveI : W.HasLeftCalculusOfFractions := by
    dsimp [W]
    infer_instance
  exact Localization.preadditive W.Q W

/-- Under closed₂ hypotheses, the corrected bounded homotopy Verdier functor is additive. -/
instance boundedExactAcyclicWithCyclesHomotopyVerdierCategory_localization_additive_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    ((boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q).Additive := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  haveI : (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 C
  haveI : W.HasLeftCalculusOfFractions := by
    dsimp [W]
    infer_instance
  exact Localization.functor_additive W.Q W

/-- Under closed₂ hypotheses, the corrected bounded homotopy Verdier quotient has zero. -/
instance boundedExactAcyclicWithCyclesHomotopyVerdierCategory_hasZeroObject_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    HasZeroObject (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  change HasZeroObject W.Localization
  exact W.Q.hasZeroObject_of_additive

/-- Under closed₂ hypotheses, the corrected bounded homotopy Verdier quotient has shifts. -/
noncomputable instance boundedExactAcyclicWithCyclesHomotopyVerdierCategory_hasShift_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    HasShift (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) ℤ := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  haveI : (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 C
  haveI : W.IsCompatibleWithShift ℤ := by
    dsimp [W]
    infer_instance
  exact HasShift.localized W.Q W ℤ

/-- Under closed₂ hypotheses, the corrected bounded homotopy localization commutes with shifts. -/
noncomputable instance
    boundedExactAcyclicWithCyclesHomotopyVerdierCategory_localization_commShift_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    ((boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q).CommShift ℤ := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  haveI : (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 C
  haveI : W.IsCompatibleWithShift ℤ := by
    dsimp [W]
    infer_instance
  exact Functor.CommShift.localized W.Q W ℤ

/-- Under closed₂ hypotheses, localized shifts on the corrected quotient are additive. -/
instance boundedExactAcyclicWithCyclesHomotopyVerdierCategory_shiftFunctor_additive_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] (n : ℤ) :
    (shiftFunctor (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) n).Additive := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  haveI : (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 C
  haveI : W.HasLeftCalculusOfFractions := by
    dsimp [W]
    infer_instance
  change (shiftFunctor W.Localization n).Additive
  rw [Localization.functor_additive_iff W.Q W]
  exact Functor.additive_of_iso (W.Q.commShiftIso n)

/-- Under closed₂ hypotheses, the corrected bounded homotopy Verdier quotient is pretriangulated. -/
noncomputable instance
    boundedExactAcyclicWithCyclesHomotopyVerdierCategory_pretriangulated_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    Pretriangulated (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  haveI : (boundedHomotopyObject C).IsTriangulated :=
    boundedHomotopyObject_isTriangulated_of_isTriangulatedClosed2 C
  haveI : (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 C
  haveI : W.HasLeftCalculusOfFractions := by
    dsimp [W]
    infer_instance
  haveI : W.IsCompatibleWithTriangulation := by
    dsimp [W]
    infer_instance
  exact Triangulated.Localization.pretriangulated W.Q W

/-- Under closed₂ hypotheses, the corrected bounded homotopy Verdier quotient is triangulated. -/
instance boundedExactAcyclicWithCyclesHomotopyVerdierCategory_isTriangulated_of_closed2
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂] :
    IsTriangulated (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let W : MorphismProperty (BoundedHomotopyCategory C) :=
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW
  haveI : (boundedHomotopyObject C).IsTriangulated :=
    boundedHomotopyObject_isTriangulated_of_isTriangulatedClosed2 C
  haveI : (boundedExactAcyclicWithCyclesHomotopyObject C).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 C
  haveI : W.HasLeftCalculusOfFractions := by
    dsimp [W]
    infer_instance
  haveI : W.IsCompatibleWithTriangulation := by
    dsimp [W]
    infer_instance
  haveI : W.Q.IsTriangulated :=
    Triangulated.Localization.isTriangulated_functor W.Q W
  change IsTriangulated W.Localization
  exact Triangulated.Localization.isTriangulated W.Q W

/-- A map whose cone is corrected acyclic lies in the corrected homotopy `trW` class. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_quotient_map_of_exactAcyclicWithCycles_mappingCone
    [HasZeroObject C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : exactAcyclicWithCycles C (CochainComplex.mappingCone f)) :
    (exactAcyclicWithCyclesHomotopyObject C).trW
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) := by
  exact ⟨_, _, _, HomotopyCategory.mappingCone_triangleh_distinguished f, hf⟩

/-- Under homotopy-category descent, the corrected homotopy `trW` condition is cone acyclicity. -/
theorem
    exactAcyclicWithCyclesHomotopyObject_trW_quotient_map_iff_exactAcyclicWithCycles_mappingCone
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (exactAcyclicWithCyclesHomotopyObject C).trW
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) ↔
      exactAcyclicWithCycles C (CochainComplex.mappingCone f) := by
  constructor
  · intro hf
    exact ((exactAcyclicWithCyclesHomotopyObject C).trW_iff_of_distinguished
      (CochainComplex.mappingCone.triangleh f)
      (HomotopyCategory.mappingCone_triangleh_distinguished f)).1 hf
  · intro hf
    exact
      exactAcyclicWithCyclesHomotopyObject_trW_quotient_map_of_exactAcyclicWithCycles_mappingCone
        C f hf

/-- Exact acyclic mapping cones also give `trW` morphisms for the isomorphism closure. -/
theorem
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_quotient_map_of_exactAcyclicWithCycles_mappingCone
    [HasZeroObject C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : exactAcyclicWithCycles C (CochainComplex.mappingCone f)) :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) := by
  rw [exactAcyclicWithCyclesHomotopyIsoClosure_trW]
  exact
    exactAcyclicWithCyclesHomotopyObject_trW_quotient_map_of_exactAcyclicWithCycles_mappingCone
      C f hf

/-- For the isomorphism closure, `trW` detects the cone object up to homotopy isomorphism. -/
theorem exactAcyclicWithCyclesHomotopyIsoClosure_trW_quotient_map_iff_mappingCone
    [HasZeroObject C] [HasBinaryBiproducts C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) ↔
      exactAcyclicWithCyclesHomotopyIsoClosure C
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
          (CochainComplex.mappingCone f)) := by
  exact ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f))

/-- Under homotopy-category descent, the iso-closed corrected `trW` condition is cone acyclicity. -/
theorem
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_quotient_map_iff_exactAcyclicWithCycles_mappingCone
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) ↔
      exactAcyclicWithCycles C (CochainComplex.mappingCone f) := by
  rw [exactAcyclicWithCyclesHomotopyIsoClosure_trW C]
  exact
    exactAcyclicWithCyclesHomotopyObject_trW_quotient_map_iff_exactAcyclicWithCycles_mappingCone
      C f

/-- Corrected direct bounded weak equivalences map into the corrected homotopy `trW` class. -/
theorem
    boundedExactWeakEquivalenceWithCycles_le_exactAcyclicWithCyclesHomotopy_trW_inverseImage
    [HasZeroObject C] [HasBinaryBiproducts C] :
    boundedExactWeakEquivalenceWithCycles C ≤
      (exactAcyclicWithCyclesHomotopyObject C).trW.inverseImage
        (BoundedComplexCategory.homotopyQuotient C) := by
  intro K L f hf
  exact
    exactAcyclicWithCyclesHomotopyObject_trW_quotient_map_of_exactAcyclicWithCycles_mappingCone
      C ((BoundedComplexCategory.ι C).map f) hf

/-- Under homotopy-category descent, direct corrected weak equivalences are the corrected
`trW` pullback. -/
theorem
    boundedExactWeakEquivalenceWithCycles_eq_exactAcyclicWithCyclesHomotopy_trW_inverseImage
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms] :
    boundedExactWeakEquivalenceWithCycles C =
      (exactAcyclicWithCyclesHomotopyObject C).trW.inverseImage
        (BoundedComplexCategory.homotopyQuotient C) := by
  ext K L f
  constructor
  · intro hf
    exact
      boundedExactWeakEquivalenceWithCycles_le_exactAcyclicWithCyclesHomotopy_trW_inverseImage
        C f hf
  · intro hf
    exact ((exactAcyclicWithCyclesHomotopyObject C).trW_iff_of_distinguished
      (CochainComplex.mappingCone.triangleh ((BoundedComplexCategory.ι C).map f))
      (HomotopyCategory.mappingCone_triangleh_distinguished
        ((BoundedComplexCategory.ι C).map f))).1 hf

/-- Corrected bounded morphisms whose homotopy image lies in the iso-closed `trW` class. -/
abbrev boundedHomotopyExactWeakEquivalenceWithCycles
    [HasZeroObject C] [HasBinaryBiproducts C] :
    MorphismProperty (BoundedComplexCategory C) :=
  (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.inverseImage
    (BoundedComplexCategory.homotopyQuotient C)

/-- The corrected homotopy pullback weak equivalences contain identities. -/
noncomputable instance boundedHomotopyExactWeakEquivalenceWithCycles_containsIdentities
    [HasZeroObject C] [HasBinaryBiproducts C] :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).ContainsIdentities := by
  dsimp [boundedHomotopyExactWeakEquivalenceWithCycles]
  infer_instance

/-- The homotopy pullback class maps to the ambient corrected homotopy `trW`. -/
abbrev boundedHomotopyExactWeakEquivalenceWithCyclesToIsoClosure_trW
    [HasZeroObject C] [HasBinaryBiproducts C] :
    LocalizerMorphism (boundedHomotopyExactWeakEquivalenceWithCycles C)
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW where
  functor := BoundedComplexCategory.homotopyQuotient C
  map := by
    intro K L f hf
    exact hf

/-- The homotopy pullback class maps to the bounded corrected homotopy `trW`. -/
noncomputable abbrev boundedHomotopyExactWeakEquivalenceWithCyclesToBoundedHomotopy_trW
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    LocalizerMorphism (boundedHomotopyExactWeakEquivalenceWithCycles C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  refine
    { functor := BoundedComplexCategory.homotopyQuotientBounded C
      map := ?_ }
  intro K L f hf
  change (boundedExactAcyclicWithCyclesHomotopyObject C).trW
    ((BoundedComplexCategory.homotopyQuotientBounded C).map f)
  rw [ObjectProperty.inverseImage_trW_iff]
  simpa [boundedHomotopyExactWeakEquivalenceWithCycles,
    BoundedComplexCategory.homotopyQuotientBounded] using hf

/-- The homotopy pullback class is the bounded corrected homotopy `trW` pullback. -/
theorem
    boundedHomotopyExactWeakEquivalenceWithCycles_eq_boundedHomotopy_trW_inverseImage
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    boundedHomotopyExactWeakEquivalenceWithCycles C =
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.inverseImage
        (BoundedComplexCategory.homotopyQuotientBounded C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  haveI : (boundedHomotopyObject C).IsTriangulated :=
    boundedHomotopyObject_isTriangulated_of_isTriangulatedClosed2 C
  ext K L f
  change (exactAcyclicWithCyclesHomotopyIsoClosure C).trW
        ((BoundedComplexCategory.homotopyQuotient C).map f) ↔
      ((exactAcyclicWithCyclesHomotopyIsoClosure C).inverseImage
          (BoundedHomotopyCategory.ι C)).trW
        ((BoundedComplexCategory.homotopyQuotientBounded C).map f)
  rw [ObjectProperty.inverseImage_trW_iff]
  let W : MorphismProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW
  let e := Arrow.isoOfNatIso (BoundedComplexCategory.homotopyQuotientBounded_comp_ι_iso C)
    (Arrow.mk f)
  exact (W.arrow_mk_iso_iff e).symm

/-- The bounded-complex functor into the corrected homotopy Verdier quotient. -/
noncomputable abbrev boundedHomotopyWithCyclesLocalizedVerdierFunctor
    [HasZeroObject C] [HasBinaryBiproducts C] :
    BoundedComplexCategory C ⥤
      MorphismProperty.Localization ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW) :=
  BoundedComplexCategory.homotopyQuotient C ⋙
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q

/-- Adjunction input for pulling Verdier left calculus back to bounded complexes. -/
structure BoundedHomotopyWithCyclesLocalizedRightAdjointInput
    [HasZeroObject C] [HasBinaryBiproducts C] : Type (max u v) where
  rightAdjoint :
    MorphismProperty.Localization ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW) ⥤
      BoundedComplexCategory C
  adjunction :
    boundedHomotopyWithCyclesLocalizedVerdierFunctor C ⊣ rightAdjoint
  unit_mem :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).functorCategory
      (BoundedComplexCategory C) adjunction.unit

/-- Adjunction input for pulling Verdier right calculus back to bounded complexes. -/
structure BoundedHomotopyWithCyclesLocalizedLeftAdjointInput
    [HasZeroObject C] [HasBinaryBiproducts C] : Type (max u v) where
  leftAdjoint :
    MorphismProperty.Localization ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW) ⥤
      BoundedComplexCategory C
  adjunction :
    leftAdjoint ⊣ boundedHomotopyWithCyclesLocalizedVerdierFunctor C
  counit_mem :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).functorCategory
      (BoundedComplexCategory C) adjunction.counit

/-- A localized right adjoint gives left calculus for the corrected homotopy pullback. -/
theorem
    boundedHomotopyExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_adjoint
    [HasZeroObject C] [HasBinaryBiproducts C]
    [((exactAcyclicWithCyclesHomotopyIsoClosure C).trW).HasLeftCalculusOfFractions]
    (I : BoundedHomotopyWithCyclesLocalizedRightAdjointInput C) :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions :=
  inverseImage_hasLeftCalculusOfFractions_of_localizedRightAdjoint
    (BoundedComplexCategory.homotopyQuotient C)
    ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW)
    I.rightAdjoint I.adjunction I.unit_mem

/-- Closed₂ plus a localized right adjoint give left calculus for the homotopy pullback. -/
theorem
    boundedHomotopyExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_closed2Adjoint
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (I : BoundedHomotopyWithCyclesLocalizedRightAdjointInput C) :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions := by
  haveI : ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW).HasLeftCalculusOfFractions :=
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_hasLeftCalculusOfFractions_of_closed2 C
  exact
    boundedHomotopyExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_adjoint
      C I

/-- A localized left adjoint gives right calculus for the corrected homotopy pullback. -/
theorem
    boundedHomotopyExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_adjoint
    [HasZeroObject C] [HasBinaryBiproducts C]
    [((exactAcyclicWithCyclesHomotopyIsoClosure C).trW).HasRightCalculusOfFractions]
    (I : BoundedHomotopyWithCyclesLocalizedLeftAdjointInput C) :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions :=
  inverseImage_hasRightCalculusOfFractions_of_localizedLeftAdjoint
    (BoundedComplexCategory.homotopyQuotient C)
    ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW)
    I.leftAdjoint I.adjunction I.counit_mem

/-- Closed₂ plus a localized left adjoint give right calculus for the homotopy pullback. -/
theorem
    boundedHomotopyExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_closed2Adjoint
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (I : BoundedHomotopyWithCyclesLocalizedLeftAdjointInput C) :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions := by
  haveI : ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW).HasRightCalculusOfFractions :=
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_hasRightCalculusOfFractions_of_closed2 C
  exact
    boundedHomotopyExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_adjoint
      C I

/-- Direct corrected weak equivalences map into the iso-closed homotopy pullback class. -/
theorem boundedExactWeakEquivalenceWithCycles_le_boundedHomotopyExactWeakEquivalenceWithCycles
    [HasZeroObject C] [HasBinaryBiproducts C] :
    boundedExactWeakEquivalenceWithCycles C ≤ boundedHomotopyExactWeakEquivalenceWithCycles C := by
  intro K L f hf
  dsimp [boundedHomotopyExactWeakEquivalenceWithCycles, BoundedComplexCategory.homotopyQuotient]
  exact
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_quotient_map_of_exactAcyclicWithCycles_mappingCone
      C ((BoundedComplexCategory.ι C).map f) hf

/-- The identity functor sends direct corrected weak equivalences to the corrected homotopy
pullback weak equivalences. -/
abbrev boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCycles
    [HasZeroObject C] [HasBinaryBiproducts C] :
    LocalizerMorphism (boundedExactWeakEquivalenceWithCycles C)
      (boundedHomotopyExactWeakEquivalenceWithCycles C) where
  functor := 𝟭 _
  map := by
    intro K L f hf
    exact boundedExactWeakEquivalenceWithCycles_le_boundedHomotopyExactWeakEquivalenceWithCycles
      C f hf

/-- The iso-closed homotopy pullback class is membership of the corrected cone object. -/
theorem boundedHomotopyExactWeakEquivalenceWithCycles_iff_mappingCone_isoClosure
    [HasZeroObject C] [HasBinaryBiproducts C] {K L : BoundedComplexCategory C} (f : K ⟶ L) :
    boundedHomotopyExactWeakEquivalenceWithCycles C f ↔
      exactAcyclicWithCyclesHomotopyIsoClosure C
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
          (CochainComplex.mappingCone ((BoundedComplexCategory.ι C).map f))) := by
  dsimp [boundedHomotopyExactWeakEquivalenceWithCycles, BoundedComplexCategory.homotopyQuotient]
  exact exactAcyclicWithCyclesHomotopyIsoClosure_trW_quotient_map_iff_mappingCone
    C ((BoundedComplexCategory.ι C).map f)

/-- If the corrected object predicate descends, the direct and homotopy pullback classes agree. -/
theorem
    boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms] :
    boundedExactWeakEquivalenceWithCycles C =
      boundedHomotopyExactWeakEquivalenceWithCycles C := by
  dsimp [boundedHomotopyExactWeakEquivalenceWithCycles]
  rw [exactAcyclicWithCyclesHomotopyIsoClosure_trW C]
  exact boundedExactWeakEquivalenceWithCycles_eq_exactAcyclicWithCyclesHomotopy_trW_inverseImage C

/-- Under homotopy descent, the identity localizer morphism is induced by equality of the
direct and corrected homotopy pullback weak-equivalence classes. -/
abbrev boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCyclesOfIsoClosed
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms] :
    LocalizerMorphism (boundedExactWeakEquivalenceWithCycles C)
      (boundedHomotopyExactWeakEquivalenceWithCycles C) :=
  LocalizerMorphism.ofEq (F := 𝟭 (BoundedComplexCategory C)) (by
    ext K L f
    simp only [MorphismProperty.inverseImage, Functor.id_map]
    rw [boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed C]
    rfl)

instance boundedExactWeakEquivalenceWithCyclesToHomotopyOfIsoClosed_localizedEquivalence
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms] :
    (boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCyclesOfIsoClosed
      C).IsLocalizedEquivalence := by
  haveI :
      (boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCyclesOfIsoClosed
        C).functor.IsEquivalence := by
    dsimp
      [boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCyclesOfIsoClosed]
    infer_instance
  apply LocalizerMorphism.IsLocalizedEquivalence.of_equivalence
  intro K L f hf
  refine ⟨K, L, f, ?_, ?_⟩
  · rw [boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed C]
    exact hf
  · simpa
      [boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCyclesOfIsoClosed]
      using (Nonempty.intro (Iso.refl (Arrow.mk f)))

/-- Direct corrected weak equivalences also map to the corrected homotopy Verdier weak
equivalences. -/
abbrev boundedExactWeakEquivalenceWithCyclesToExactAcyclicWithCyclesHomotopyIsoClosure_trW
    [HasZeroObject C] [HasBinaryBiproducts C] :
    LocalizerMorphism (boundedExactWeakEquivalenceWithCycles C)
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW :=
  (boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCycles C).comp
    (boundedHomotopyExactWeakEquivalenceWithCyclesToIsoClosure_trW C)

/-- Direct corrected weak equivalences also map to the bounded corrected homotopy Verdier weak
equivalences by first passing through the corrected homotopy pullback class. -/
noncomputable abbrev
    boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    LocalizerMorphism (boundedExactWeakEquivalenceWithCycles C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  exact (boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCycles C).comp
    (boundedHomotopyExactWeakEquivalenceWithCyclesToBoundedHomotopy_trW C)

/-- Input saying that the homotopy-pullback corrected weak-equivalence localization is already
the bounded corrected homotopy Verdier localization. -/
structure BoundedHomotopyExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] : Type (max u v) where
  composite_isLocalization :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    (BoundedComplexCategory.homotopyQuotientBounded C ⋙
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q).IsLocalization
        (boundedHomotopyExactWeakEquivalenceWithCycles C)

/-- The bounded homotopy quotient localization and the bounded corrected homotopy Verdier
localization compose to the homotopy-pullback corrected weak-equivalence localization. -/
def BoundedHomotopyExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput.of_comp
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    BoundedHomotopyExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C where
  composite_isLocalization := by
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    apply Functor.IsLocalization.comp
      (L₁ := BoundedComplexCategory.homotopyQuotientBounded C)
      (W₁ := (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ)).inverseImage
        (BoundedComplexCategory.ι C))
      (L₂ := (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q)
      (W₂ := (boundedExactAcyclicWithCyclesHomotopyObject C).trW)
    · intro K L f hf
      change IsIso
        ((boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q.map
          ((BoundedComplexCategory.homotopyQuotientBounded C).map f))
      apply MorphismProperty.Q_inverts
      change ((boundedExactAcyclicWithCyclesHomotopyObject C).trW.inverseImage
        (BoundedComplexCategory.homotopyQuotientBounded C)) f
      rw [← boundedHomotopyExactWeakEquivalenceWithCycles_eq_boundedHomotopy_trW_inverseImage C]
      exact hf
    · intro K L f hf
      rw [boundedHomotopyExactWeakEquivalenceWithCycles_eq_boundedHomotopy_trW_inverseImage C]
      have : IsIso ((BoundedComplexCategory.homotopyQuotientBounded C).map f) :=
        Localization.inverts (BoundedComplexCategory.homotopyQuotientBounded C) _ f hf
      exact (boundedExactAcyclicWithCyclesHomotopyObject C).trW.of_isIso _
    · intro K L f hf
      rw [boundedHomotopyExactWeakEquivalenceWithCycles_eq_boundedHomotopy_trW_inverseImage C]
      exact MorphismProperty.le_map_inverseImage_of_full_essSurj
        (BoundedComplexCategory.homotopyQuotientBounded C)
        (boundedExactAcyclicWithCyclesHomotopyObject C).trW f hf

/-- Input saying that the direct corrected weak-equivalence localization is already the
bounded corrected homotopy Verdier localization. -/
structure BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] : Type (max u v) where
  composite_isLocalization :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    (BoundedComplexCategory.homotopyQuotientBounded C ⋙
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q).IsLocalization
        (boundedExactWeakEquivalenceWithCycles C)

/-- Homotopy descent turns homotopy-pullback bounded Verdier localization into the direct
corrected bounded Verdier localization input. -/
def BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput.ofHomotopy
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    (descent : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C)
    (input : BoundedHomotopyExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C where
  composite_isLocalization := by
    haveI : (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms :=
      exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
        C descent
    rw [boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed C]
    exact input.composite_isLocalization

/-- The composite-localization input makes the direct map to the bounded corrected homotopy
Verdier localizer a localized equivalence. -/
theorem boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    (boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW
      C).IsLocalizedEquivalence := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : (Φ.functor ⋙ (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q).IsLocalization
      (boundedExactWeakEquivalenceWithCycles C) := input.composite_isLocalization
  exact LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization (Φ := Φ)
    (L₂ := (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q)

set_option linter.unusedVariables false in
/-- The localized functor from the direct corrected bounded derived category to the bounded
corrected homotopy Verdier quotient associated to the composite-localization input. -/
noncomputable abbrev DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    DboundedWithCycles C ⥤ BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  exact Φ.localizedFunctor (DboundedWithCycles.localization C)
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q

/-- The localized functor from the direct corrected bounded derived category commutes with
shifts. -/
noncomputable abbrev DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput_commShift
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    (DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput C input).CommShift ℤ := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  haveI : Φ.functor.CommShift ℤ := by
    dsimp [Φ, boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW]
    infer_instance
  dsimp [DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput]
  infer_instance

/-- A bounded Verdier composite-localization input transports preadditivity back to the
direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    Preadditive (DboundedWithCycles C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  let F :=
    Φ.localizedFunctor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  haveI : F.IsEquivalence := by
    dsimp [F]
    infer_instance
  exact CategoryTheory.Preadditive.ofFullyFaithful
    (F := F) F.asEquivalence.fullyFaithfulFunctor

/-- A bounded Verdier composite-localization input transports a zero object back to the
direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.hasZeroObjectOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    HasZeroObject (DboundedWithCycles C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  let F :=
    Φ.localizedFunctor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  haveI : F.IsEquivalence := by
    dsimp [F]
    infer_instance
  let X₀ : DboundedWithCycles C := F.objPreimage 0
  have hFX₀ : IsZero (F.obj X₀) :=
    IsZero.of_iso (isZero_zero _) (F.objObjPreimageIso 0)
  exact IsZero.hasZeroObject
    { unique_to := by
        intro Y
        refine ⟨⟨⟨F.preimage (hFX₀.to_ (F.obj Y))⟩, ?_⟩⟩
        intro f
        apply F.map_injective
        exact hFX₀.eq_of_src _ _
      unique_from := by
        intro Y
        refine ⟨⟨⟨F.preimage (hFX₀.from_ (F.obj Y))⟩, ?_⟩⟩
        intro f
        apply F.map_injective
        exact hFX₀.eq_of_tgt _ _ }

/-- A bounded Verdier composite-localization input transports finite products back to the
direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.hasFiniteProductsOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    HasFiniteProducts (DboundedWithCycles C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  let F :=
    Φ.localizedFunctor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  haveI : F.IsEquivalence := by
    dsimp [F]
    infer_instance
  exact ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence F⟩

/-- A bounded Verdier composite-localization input transports finite coproducts back to the
direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.hasFiniteCoproductsOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    HasFiniteCoproducts (DboundedWithCycles C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  let F :=
    Φ.localizedFunctor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  haveI : F.IsEquivalence := by
    dsimp [F]
    infer_instance
  exact ⟨fun n => Adjunction.hasColimitsOfShape_of_equivalence F⟩

/-- A bounded Verdier composite-localization input transports finite biproducts back to the
direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.hasFiniteBiproductsOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    letI : Preadditive (DboundedWithCycles C) :=
      DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
    HasFiniteBiproducts (DboundedWithCycles C) := by
  letI : Preadditive (DboundedWithCycles C) :=
    DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
  letI : HasFiniteProducts (DboundedWithCycles C) :=
    DboundedWithCycles.hasFiniteProductsOfBoundedVerdierLocalizationInput C input
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- A bounded Verdier composite-localization input transports shift additivity back to the
direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.shiftFunctor_additiveOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) (n : ℤ) :
    letI : Preadditive (DboundedWithCycles C) :=
      DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
    (shiftFunctor (DboundedWithCycles C) n).Additive := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  letI : Preadditive (DboundedWithCycles C) :=
    DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  let F := DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput C input
  haveI : F.IsEquivalence := by
    dsimp [F]
    infer_instance
  haveI : F.Additive := F.asEquivalence.fullyFaithfulFunctor.additive_ofFullyFaithful
  haveI : Φ.functor.CommShift ℤ := by
    dsimp [Φ, boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW]
    infer_instance
  let comm : F.CommShift ℤ :=
    DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput_commShift C input
  letI : F.CommShift ℤ := comm
  haveI : (F ⋙ shiftFunctor (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) n).Additive :=
    inferInstance
  haveI : (shiftFunctor (DboundedWithCycles C) n ⋙ F).Additive :=
    Functor.additive_of_iso (F.commShiftIso n).symm
  exact Functor.additive_of_comp_faithful (shiftFunctor (DboundedWithCycles C) n) F

/-- A bounded Verdier composite-localization input transports the pretriangulated structure
back to the direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.pretriangulatedOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    letI : Preadditive (DboundedWithCycles C) :=
      DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
    letI : HasZeroObject (DboundedWithCycles C) :=
      DboundedWithCycles.hasZeroObjectOfBoundedVerdierLocalizationInput C input
    letI : ∀ n : ℤ, (shiftFunctor (DboundedWithCycles C) n).Additive :=
      DboundedWithCycles.shiftFunctor_additiveOfBoundedVerdierLocalizationInput C input
    Pretriangulated (DboundedWithCycles C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  letI : Preadditive (DboundedWithCycles C) :=
    DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
  letI : HasZeroObject (DboundedWithCycles C) :=
    DboundedWithCycles.hasZeroObjectOfBoundedVerdierLocalizationInput C input
  letI : ∀ n : ℤ, (shiftFunctor (DboundedWithCycles C) n).Additive :=
    DboundedWithCycles.shiftFunctor_additiveOfBoundedVerdierLocalizationInput C input
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  let F :=
    Φ.localizedFunctor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  haveI : F.IsEquivalence := by
    dsimp [F]
    infer_instance
  haveI : F.Additive := F.asEquivalence.fullyFaithfulFunctor.additive_ofFullyFaithful
  haveI : Φ.functor.CommShift ℤ := by
    dsimp [Φ, boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW]
    infer_instance
  haveI : F.CommShift ℤ := by
    dsimp [F]
    infer_instance
  exact
    { distinguishedTriangles := { T |
        F.mapTriangle.obj T ∈ distTriang (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) }
      isomorphic_distinguished := by
        intro T₁ hT₁ T₂ e
        exact isomorphic_distinguished _ hT₁ _ (F.mapTriangle.mapIso e)
      contractible_distinguished := by
        intro X
        exact isomorphic_distinguished _ (contractible_distinguished (F.obj X)) _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) F.mapZeroObject)
      distinguished_cocone_triangle := by
        intro X Y f
        obtain ⟨Z', g', h', mem⟩ := distinguished_cocone_triangle (F.map f)
        let Z : DboundedWithCycles C := F.objPreimage Z'
        let e : F.obj Z ≅ Z' := F.objObjPreimageIso Z'
        refine ⟨Z, F.preimage (g' ≫ e.inv),
          F.preimage (e.hom ≫ h' ≫ (F.commShiftIso (1 : ℤ)).inv.app X), ?_⟩
        exact isomorphic_distinguished _ mem _
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e
            (by simp) (by simp) (by
              dsimp [Functor.mapTriangle]
              rw [F.map_preimage]
              have hmap :
                  (shiftFunctor (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C)
                    (1 : ℤ)).map (𝟙 (F.obj X)) = 𝟙 _ := by
                simp
              rw [hmap, Category.comp_id]
              simp only [Category.assoc]
              have hinv :
                  (F.commShiftIso (1 : ℤ)).inv.app X ≫
                    (F.commShiftIso (1 : ℤ)).hom.app X = 𝟙 _ := by
                exact congr_app (F.commShiftIso (1 : ℤ)).inv_hom_id X
              have hinv_assoc :
                  h' ≫ (F.commShiftIso (1 : ℤ)).inv.app X ≫
                    (F.commShiftIso (1 : ℤ)).hom.app X = h' := by
                erw [hinv, Category.comp_id]
              simpa only [Category.assoc] using congrArg (fun k => e.hom ≫ k) hinv_assoc))
      rotate_distinguished_triangle := by
        intro T
        exact (rotate_distinguished_triangle (F.mapTriangle.obj T)).trans
          (distinguished_iff_of_iso (F.mapTriangleRotateIso.app T))
      complete_distinguished_triangle_morphism := by
        intro T₁ T₂ hT₁ hT₂ a b comm
        obtain ⟨c, ⟨hc₁, hc₂⟩⟩ := complete_distinguished_triangle_morphism
          (F.mapTriangle.obj T₁) (F.mapTriangle.obj T₂) hT₁ hT₂ (F.map a) (F.map b)
          (by simpa using F.congr_map comm)
        refine ⟨F.preimage c, ⟨?_, ?_⟩⟩
        · apply F.map_injective
          simpa using hc₁
        · apply F.map_injective
          rw [F.map_comp, F.map_comp, F.map_preimage]
          erw [← cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app T₂.obj₁)]
          simpa [Category.assoc] using hc₂ }

/-- The transferred pretriangulated structure has distinguished triangles exactly when their
image in the bounded corrected homotopy Verdier quotient is distinguished. -/
theorem DboundedWithCycles.distinguished_iff_boundedVerdierLocalizedFunctorOfInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C)
    (T : Triangle (DboundedWithCycles C)) :
    letI : Preadditive (DboundedWithCycles C) :=
      DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
    letI : HasZeroObject (DboundedWithCycles C) :=
      DboundedWithCycles.hasZeroObjectOfBoundedVerdierLocalizationInput C input
    letI : ∀ n : ℤ, (shiftFunctor (DboundedWithCycles C) n).Additive :=
      DboundedWithCycles.shiftFunctor_additiveOfBoundedVerdierLocalizationInput C input
    letI : Pretriangulated (DboundedWithCycles C) :=
      DboundedWithCycles.pretriangulatedOfBoundedVerdierLocalizationInput C input
    let F := DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput C input
    haveI : (boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW
        C).functor.CommShift ℤ := by
      dsimp [boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW]
      infer_instance
    letI : F.CommShift ℤ :=
      DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput_commShift C input
    T ∈ distTriang (DboundedWithCycles C) ↔
      F.mapTriangle.obj T ∈
        distTriang (BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C) := by
  rfl

/-- A bounded Verdier composite-localization input transports the triangulated structure
back to the direct corrected bounded derived localization. -/
noncomputable abbrev DboundedWithCycles.isTriangulatedOfBoundedVerdierLocalizationInput
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (input : BoundedExactWeakEquivalenceWithCyclesBoundedVerdierLocalizationInput C) :
    letI : Preadditive (DboundedWithCycles C) :=
      DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
    letI : HasZeroObject (DboundedWithCycles C) :=
      DboundedWithCycles.hasZeroObjectOfBoundedVerdierLocalizationInput C input
    letI : ∀ n : ℤ, (shiftFunctor (DboundedWithCycles C) n).Additive :=
      DboundedWithCycles.shiftFunctor_additiveOfBoundedVerdierLocalizationInput C input
    letI : Pretriangulated (DboundedWithCycles C) :=
      DboundedWithCycles.pretriangulatedOfBoundedVerdierLocalizationInput C input
    IsTriangulated (DboundedWithCycles C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  letI : Preadditive (DboundedWithCycles C) :=
    DboundedWithCycles.preadditiveOfBoundedVerdierLocalizationInput C input
  letI : HasZeroObject (DboundedWithCycles C) :=
    DboundedWithCycles.hasZeroObjectOfBoundedVerdierLocalizationInput C input
  letI : ∀ n : ℤ, (shiftFunctor (DboundedWithCycles C) n).Additive :=
    DboundedWithCycles.shiftFunctor_additiveOfBoundedVerdierLocalizationInput C input
  letI : Pretriangulated (DboundedWithCycles C) :=
    DboundedWithCycles.pretriangulatedOfBoundedVerdierLocalizationInput C input
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence C input
  let F := DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput C input
  haveI : F.IsEquivalence := by
    dsimp [F]
    infer_instance
  haveI : F.Full := F.asEquivalence.fullyFaithfulFunctor.full
  haveI : F.Faithful := F.asEquivalence.fullyFaithfulFunctor.faithful
  haveI : Φ.functor.CommShift ℤ := by
    dsimp [Φ, boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW]
    infer_instance
  let comm : F.CommShift ℤ :=
    DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput_commShift C input
  letI : F.CommShift ℤ := comm
  haveI : F.IsTriangulated := by
    exact
      { map_distinguished := by
          intro T hT
          have hiff :=
            DboundedWithCycles.distinguished_iff_boundedVerdierLocalizedFunctorOfInput
              C input T
          simpa [F] using hiff.mp hT }
  exact IsTriangulated.of_fully_faithful_triangulated_functor F

/-- Homotopy-category descent transfers left calculus from the homotopy pullback class. -/
theorem
    boundedExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_isoClosed
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    [(boundedHomotopyExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions] :
    (boundedExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions := by
  rw [boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed C]
  infer_instance

/-- Homotopy-category descent transfers right calculus from the homotopy pullback class. -/
theorem
    boundedExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_isoClosed
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms]
    [(boundedHomotopyExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions] :
    (boundedExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions := by
  rw [boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed C]
  infer_instance

/-- Homotopy-equivalence invariance is the explicit input needed for the homotopy comparison. -/
theorem
    boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_homotopyEquivInvariance
    [HasZeroObject C] [HasBinaryBiproducts C]
    (I : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C) :
    boundedExactWeakEquivalenceWithCycles C =
      boundedHomotopyExactWeakEquivalenceWithCycles C := by
  haveI : (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms :=
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
      C I
  exact boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed C

/-- Homotopy descent identifies direct weak equivalences with bounded homotopy `trW`. -/
theorem
    boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopy_trW_of_homotopyEquivInvariance
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂]
    (I : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C) :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    boundedExactWeakEquivalenceWithCycles C =
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.inverseImage
        (BoundedComplexCategory.homotopyQuotientBounded C) := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  rw [boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_homotopyEquivInvariance
    C I]
  exact boundedHomotopyExactWeakEquivalenceWithCycles_eq_boundedHomotopy_trW_inverseImage C

/-- Homotopy-equivalence invariance transfers left calculus from the homotopy pullback class. -/
theorem
    boundedExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_homotopyEquivInvariance
    [HasZeroObject C] [HasBinaryBiproducts C]
    (I : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C)
    [(boundedHomotopyExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions] :
    (boundedExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms :=
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
      C I
  exact boundedExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_isoClosed C

/-- Homotopy-equivalence invariance transfers right calculus from the homotopy pullback class. -/
theorem
    boundedExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_homotopyEquivInvariance
    [HasZeroObject C] [HasBinaryBiproducts C]
    (I : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C)
    [(boundedHomotopyExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions] :
    (boundedExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions := by
  haveI : (exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms :=
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
      C I
  exact boundedExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_isoClosed C

/-- Closed₂, a localized right adjoint, and homotopy descent give direct left calculus. -/
theorem
    boundedExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_closed2Adjoint
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (H : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C)
    (I : BoundedHomotopyWithCyclesLocalizedRightAdjointInput C) :
    (boundedExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions := by
  haveI : (boundedHomotopyExactWeakEquivalenceWithCycles C).HasLeftCalculusOfFractions :=
    boundedHomotopyExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_closed2Adjoint
      C I
  exact
    boundedExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_of_homotopyEquivInvariance
      C H

/-- Closed₂, a localized left adjoint, and homotopy descent give direct right calculus. -/
theorem
    boundedExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_closed2Adjoint
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyIsoClosure C).IsTriangulatedClosed₂]
    (H : ExactAcyclicWithCyclesHomotopyEquivInvarianceInput C)
    (I : BoundedHomotopyWithCyclesLocalizedLeftAdjointInput C) :
    (boundedExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions := by
  haveI : (boundedHomotopyExactWeakEquivalenceWithCycles C).HasRightCalculusOfFractions :=
    boundedHomotopyExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_closed2Adjoint
      C I
  exact
    boundedExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_of_homotopyEquivInvariance
      C H

/-!
## Localized comparison categories

The following declarations mirror the legacy Q/Qh comparison layer, but every localizer is
the corrected cycle-object weak equivalence or its corrected homotopy pullback.
-/

/-- The corrected homotopy/Verdier pullback localization. -/
abbrev BoundedHomotopyDerivedCategoryWithCycles
    [HasZeroObject C] [HasBinaryBiproducts C] : Type (max u v) :=
  (boundedHomotopyExactWeakEquivalenceWithCycles C).Localization

namespace BoundedHomotopyDerivedCategoryWithCycles

/-- The comparison from the corrected homotopy pullback localization to the ambient corrected
homotopy Verdier quotient. -/
noncomputable abbrev verdierComparison [HasZeroObject C] [HasBinaryBiproducts C] :
    BoundedHomotopyDerivedCategoryWithCycles C ⥤
      MorphismProperty.Localization ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW) :=
  (boundedHomotopyExactWeakEquivalenceWithCyclesToIsoClosure_trW C).localizedFunctor
    (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q

/-- The corrected homotopy pullback comparison commutes with the two localization functors. -/
noncomputable def verdierComparisonLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C] :
    BoundedComplexCategory.homotopyQuotient C ⋙
        (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q ≅
      (boundedHomotopyExactWeakEquivalenceWithCycles C).Q ⋙
        BoundedHomotopyDerivedCategoryWithCycles.verdierComparison C :=
  let Φ := boundedHomotopyExactWeakEquivalenceWithCyclesToIsoClosure_trW C
  letI : CatCommSq Φ.functor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
      (Φ.localizedFunctor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
        (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q) :=
    Φ.catCommSq (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
  CatCommSq.iso Φ.functor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
    (Φ.localizedFunctor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q)

/-- The corrected homotopy pullback localization factors through the bounded corrected
homotopy Verdier quotient. -/
noncomputable abbrev boundedVerdierComparison
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    BoundedHomotopyDerivedCategoryWithCycles C ⥤
      BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  exact (boundedHomotopyExactWeakEquivalenceWithCyclesToBoundedHomotopy_trW
    C).localizedFunctor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q

/-- The corrected bounded Verdier comparison commutes with the bounded homotopy quotient and
the two localization functors. -/
noncomputable def boundedVerdierComparisonLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    BoundedComplexCategory.homotopyQuotientBounded C ⋙
        (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q ≅
      (boundedHomotopyExactWeakEquivalenceWithCycles C).Q ⋙
        BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedHomotopyExactWeakEquivalenceWithCyclesToBoundedHomotopy_trW C
  letI : CatCommSq Φ.functor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
      (Φ.localizedFunctor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
        (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q) :=
    Φ.catCommSq (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  exact CatCommSq.iso Φ.functor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
    (Φ.localizedFunctor (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q)

/-- Composing the corrected bounded Verdier comparison with the bounded-to-ambient comparison
recovers the corrected homotopy-pullback to ambient comparison. -/
noncomputable def boundedVerdierComparison_comp_ambientIso
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison C ⋙
        boundedExactAcyclicWithCyclesHomotopyVerdierComparison C ≅
      BoundedHomotopyDerivedCategoryWithCycles.verdierComparison C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let source : BoundedComplexCategory C ⥤ ExactAcyclicWithCyclesHomotopyVerdierCategory C :=
    BoundedComplexCategory.homotopyQuotient C ⋙
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
  let boundedSourceIso : source ≅
      (boundedHomotopyExactWeakEquivalenceWithCycles C).Q ⋙
        (BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison C ⋙
          boundedExactAcyclicWithCyclesHomotopyVerdierComparison C) :=
    Functor.isoWhiskerRight
        (BoundedComplexCategory.homotopyQuotientBounded_comp_ι_iso C).symm
        (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (BoundedComplexCategory.homotopyQuotientBounded C)
        (boundedExactAcyclicWithCyclesHomotopyVerdierComparisonLocalizationIso C) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparisonLocalizationIso C)
        (boundedExactAcyclicWithCyclesHomotopyVerdierComparison C) ≪≫
      Functor.associator _ _ _
  haveI : Localization.Lifting (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (boundedHomotopyExactWeakEquivalenceWithCycles C) source
      (BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison C ⋙
        boundedExactAcyclicWithCyclesHomotopyVerdierComparison C) :=
    ⟨boundedSourceIso.symm⟩
  haveI : Localization.Lifting (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (boundedHomotopyExactWeakEquivalenceWithCycles C) source
      (BoundedHomotopyDerivedCategoryWithCycles.verdierComparison C) :=
    ⟨(BoundedHomotopyDerivedCategoryWithCycles.verdierComparisonLocalizationIso C).symm⟩
  exact Localization.liftNatIso (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
    (boundedHomotopyExactWeakEquivalenceWithCycles C) source source
    (BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison C ⋙
      boundedExactAcyclicWithCyclesHomotopyVerdierComparison C)
    (BoundedHomotopyDerivedCategoryWithCycles.verdierComparison C) (Iso.refl source)

end BoundedHomotopyDerivedCategoryWithCycles

namespace DboundedWithCycles

/-- The comparison from the direct corrected bounded localization to the corrected homotopy
pullback localization. -/
noncomputable abbrev homotopyComparison [HasZeroObject C] [HasBinaryBiproducts C] :
    DboundedWithCycles C ⥤ BoundedHomotopyDerivedCategoryWithCycles C :=
  (boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCycles C).localizedFunctor
    (DboundedWithCycles.localization C) (boundedHomotopyExactWeakEquivalenceWithCycles C).Q

/-- The corrected homotopy comparison commutes with the localization functors. -/
noncomputable def homotopyComparisonLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C] :
    (boundedHomotopyExactWeakEquivalenceWithCycles C).Q ≅
      DboundedWithCycles.localization C ⋙ DboundedWithCycles.homotopyComparison C :=
  let Φ := boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCycles C
  letI : CatCommSq Φ.functor (DboundedWithCycles.localization C)
      (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (Φ.localizedFunctor (DboundedWithCycles.localization C)
        (boundedHomotopyExactWeakEquivalenceWithCycles C).Q) :=
    Φ.catCommSq (DboundedWithCycles.localization C)
      (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
  by
    exact CatCommSq.iso Φ.functor (DboundedWithCycles.localization C)
      (boundedHomotopyExactWeakEquivalenceWithCycles C).Q
      (Φ.localizedFunctor (DboundedWithCycles.localization C)
        (boundedHomotopyExactWeakEquivalenceWithCycles C).Q)

/-- The comparison from the direct corrected bounded localization to the ambient corrected
homotopy Verdier quotient, routed through the corrected homotopy pullback localization. -/
noncomputable abbrev verdierComparison [HasZeroObject C] [HasBinaryBiproducts C] :
    DboundedWithCycles C ⥤
      MorphismProperty.Localization ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW) :=
  DboundedWithCycles.homotopyComparison C ⋙
    BoundedHomotopyDerivedCategoryWithCycles.verdierComparison C

/-- The routed corrected bounded-to-Verdier comparison commutes with the localization
functors. -/
noncomputable def verdierComparisonLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C] :
    BoundedComplexCategory.homotopyQuotient C ⋙
        (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q ≅
      DboundedWithCycles.localization C ⋙ DboundedWithCycles.verdierComparison C :=
  BoundedHomotopyDerivedCategoryWithCycles.verdierComparisonLocalizationIso C ≪≫
    Functor.isoWhiskerRight (DboundedWithCycles.homotopyComparisonLocalizationIso C)
      (BoundedHomotopyDerivedCategoryWithCycles.verdierComparison C) ≪≫
    Functor.associator _ _ _

/-- The comparison from the direct corrected bounded localization to the ambient corrected
homotopy Verdier quotient, induced directly by the composite localizer morphism. -/
noncomputable abbrev verdierComparisonDirect [HasZeroObject C] [HasBinaryBiproducts C] :
    DboundedWithCycles C ⥤
      MorphismProperty.Localization ((exactAcyclicWithCyclesHomotopyIsoClosure C).trW) :=
  (boundedExactWeakEquivalenceWithCyclesToExactAcyclicWithCyclesHomotopyIsoClosure_trW
    C).localizedFunctor (DboundedWithCycles.localization C)
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q

/-- The direct corrected bounded-to-Verdier comparison commutes with the localization
functors. -/
noncomputable def verdierComparisonDirectLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C] :
    BoundedComplexCategory.homotopyQuotient C ⋙
        (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q ≅
      DboundedWithCycles.localization C ⋙ DboundedWithCycles.verdierComparisonDirect C :=
  let Φ := boundedExactWeakEquivalenceWithCyclesToExactAcyclicWithCyclesHomotopyIsoClosure_trW C
  letI : CatCommSq Φ.functor (DboundedWithCycles.localization C)
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
      (Φ.localizedFunctor (DboundedWithCycles.localization C)
        (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q) :=
    Φ.catCommSq (DboundedWithCycles.localization C)
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
  CatCommSq.iso Φ.functor (DboundedWithCycles.localization C)
    (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
    (Φ.localizedFunctor (DboundedWithCycles.localization C)
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q)

/-- The routed and direct corrected comparisons to the ambient homotopy Verdier quotient are
canonically isomorphic because they lift the same bounded-complex functor. -/
noncomputable def verdierComparisonDirectIso
    [HasZeroObject C] [HasBinaryBiproducts C] :
    DboundedWithCycles.verdierComparison C ≅ DboundedWithCycles.verdierComparisonDirect C :=
  let source : BoundedComplexCategory C ⥤ ExactAcyclicWithCyclesHomotopyVerdierCategory C :=
    BoundedComplexCategory.homotopyQuotient C ⋙
      (exactAcyclicWithCyclesHomotopyIsoClosure C).trW.Q
  haveI : Localization.Lifting (DboundedWithCycles.localization C)
      (boundedExactWeakEquivalenceWithCycles C) source (DboundedWithCycles.verdierComparison C) :=
    ⟨(DboundedWithCycles.verdierComparisonLocalizationIso C).symm⟩
  haveI : Localization.Lifting (DboundedWithCycles.localization C)
      (boundedExactWeakEquivalenceWithCycles C) source
      (DboundedWithCycles.verdierComparisonDirect C) :=
    ⟨(DboundedWithCycles.verdierComparisonDirectLocalizationIso C).symm⟩
  Localization.liftNatIso (DboundedWithCycles.localization C)
    (boundedExactWeakEquivalenceWithCycles C) source source
    (DboundedWithCycles.verdierComparison C) (DboundedWithCycles.verdierComparisonDirect C)
    (Iso.refl source)

/-- The comparison from the direct corrected bounded localization to the bounded corrected
homotopy Verdier quotient, routed through the corrected homotopy-pullback localization. -/
noncomputable abbrev boundedVerdierComparison
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    DboundedWithCycles C ⥤ BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C :=
  DboundedWithCycles.homotopyComparison C ⋙
    BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison C

/-- The routed direct-to-bounded-corrected-Verdier comparison commutes with the localization
functors. -/
noncomputable def boundedVerdierComparisonLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    BoundedComplexCategory.homotopyQuotientBounded C ⋙
        (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q ≅
      DboundedWithCycles.localization C ⋙ DboundedWithCycles.boundedVerdierComparison C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  exact BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparisonLocalizationIso C ≪≫
    Functor.isoWhiskerRight (DboundedWithCycles.homotopyComparisonLocalizationIso C)
      (BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison C) ≪≫
    Functor.associator _ _ _

/-- The comparison from the direct corrected bounded localization to the bounded corrected
homotopy Verdier quotient, induced directly by the composite localizer morphism. -/
noncomputable abbrev boundedVerdierComparisonDirect
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    DboundedWithCycles C ⥤ BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  exact (boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW
    C).localizedFunctor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q

/-- The direct corrected bounded-to-bounded-Verdier comparison commutes with the localization
functors. -/
noncomputable def boundedVerdierComparisonDirectLocalizationIso
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    letI : Pretriangulated (BoundedHomotopyCategory C) :=
      boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
    BoundedComplexCategory.homotopyQuotientBounded C ⋙
        (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q ≅
      DboundedWithCycles.localization C ⋙ DboundedWithCycles.boundedVerdierComparisonDirect C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW C
  letI : CatCommSq Φ.functor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
      (Φ.localizedFunctor (DboundedWithCycles.localization C)
        (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q) :=
    Φ.catCommSq (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  exact CatCommSq.iso Φ.functor (DboundedWithCycles.localization C)
    (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
    (Φ.localizedFunctor (DboundedWithCycles.localization C)
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q)

/-- The routed and direct corrected comparisons to the bounded homotopy Verdier quotient are
canonically isomorphic because they lift the same bounded-complex functor. -/
noncomputable def boundedVerdierComparisonDirectIso
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    DboundedWithCycles.boundedVerdierComparison C ≅
      DboundedWithCycles.boundedVerdierComparisonDirect C := by
  letI : Pretriangulated (BoundedHomotopyCategory C) :=
    boundedHomotopyCategory_pretriangulated_of_isTriangulatedClosed2 C
  let source : BoundedComplexCategory C ⥤ BoundedExactAcyclicWithCyclesHomotopyVerdierCategory C :=
    BoundedComplexCategory.homotopyQuotientBounded C ⋙
      (boundedExactAcyclicWithCyclesHomotopyObject C).trW.Q
  haveI : Localization.Lifting (DboundedWithCycles.localization C)
      (boundedExactWeakEquivalenceWithCycles C) source
      (DboundedWithCycles.boundedVerdierComparison C) :=
    ⟨(DboundedWithCycles.boundedVerdierComparisonLocalizationIso C).symm⟩
  haveI : Localization.Lifting (DboundedWithCycles.localization C)
      (boundedExactWeakEquivalenceWithCycles C) source
      (DboundedWithCycles.boundedVerdierComparisonDirect C) :=
    ⟨(DboundedWithCycles.boundedVerdierComparisonDirectLocalizationIso C).symm⟩
  exact Localization.liftNatIso (DboundedWithCycles.localization C)
    (boundedExactWeakEquivalenceWithCycles C) source source
    (DboundedWithCycles.boundedVerdierComparison C)
    (DboundedWithCycles.boundedVerdierComparisonDirect C) (Iso.refl source)

/-- Composing the corrected direct-to-bounded-Verdier comparison with the bounded-to-ambient
comparison recovers the corrected direct-to-ambient Verdier comparison. -/
noncomputable def boundedVerdierComparison_comp_ambientIso
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(boundedHomotopyObject C).IsTriangulatedClosed₂] :
    DboundedWithCycles.boundedVerdierComparison C ⋙
        boundedExactAcyclicWithCyclesHomotopyVerdierComparison C ≅
      DboundedWithCycles.verdierComparison C :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DboundedWithCycles.homotopyComparison C)
      (BoundedHomotopyDerivedCategoryWithCycles.boundedVerdierComparison_comp_ambientIso C)

/-- Under homotopy descent, the direct corrected localization and corrected homotopy pullback
localization are equivalent. -/
noncomputable def homotopyComparisonEquivalenceOfIsoClosed
    [HasZeroObject C] [HasBinaryBiproducts C]
    [(exactAcyclicWithCyclesHomotopyObject C).IsClosedUnderIsomorphisms] :
    DboundedWithCycles C ≌ BoundedHomotopyDerivedCategoryWithCycles C :=
  ((boundedExactWeakEquivalenceWithCyclesToHomotopyExactWeakEquivalenceWithCyclesOfIsoClosed
    C).localizedFunctor (DboundedWithCycles.localization C)
      (boundedHomotopyExactWeakEquivalenceWithCycles C).Q).asEquivalence

end DboundedWithCycles

end LeanLCAExactChallenge
