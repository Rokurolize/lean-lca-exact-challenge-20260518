/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableLCADerivedInfinityCategory

/-!
# Degree-0 Heart Embedding and Yoneda `Ext` Comparison for `D^b(MetrizableLCA)`

This module constructs the canonical degree-0 heart embedding of `MetrizableLCA.{0}` into
the bounded derived category (both `BoundedDerivedWithCycles.Metrizable.HomotopyVerdierCategory`
and `BoundedDerivedWithCycles.Metrizable.OrdinaryCategory`), proves its full faithfulness and
negative-degree vanishing, constructs the distinguished triangles attached to Quillen conflations,
and establishes the canonical comparison between `MetrizableLCA.yonedaExt X Y n` and
`Hom_{D^b}(X[0], Y[n])` (including additive isomorphisms in degrees `0` and `1`, compatibility
with Yoneda products, and surjectivity in all degrees `n : ℕ`).
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Derived

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open HomologicalComplex
open CochainComplex.HomComplex
open scoped ZeroObject

abbrev MComplexCategory : Type 1 :=
  BoundedDerivedWithCycles.Metrizable.ComplexCategory

abbrev MOrdinaryCategory : Type 1 :=
  BoundedDerivedWithCycles.Metrizable.OrdinaryCategory

abbrev MHomotopyCategory : Type 1 :=
  BoundedHomotopyCategory MetrizableLCA.{0}

abbrev MVerdierCategory : Type 1 :=
  BoundedDerivedWithCycles.Metrizable.HomotopyVerdierCategory

abbrev MVerdierW : MorphismProperty MHomotopyCategory :=
  BoundedDerivedWithCycles.Metrizable.HomotopyVerdierWeakEquivalence

abbrev MVerdierQ : MHomotopyCategory ⥤ MVerdierCategory :=
  BoundedDerivedWithCycles.Metrizable.homotopyVerdierLocalization

abbrev MHomotopyQ : MComplexCategory ⥤ MHomotopyCategory :=
  BoundedComplexCategory.homotopyQuotientBounded MetrizableLCA.{0}

section HeartEmbedding

/-- A single-degree cochain complex concentrated in degree `0` is bounded. -/
theorem boundedCochainComplex_singleZero (X : MetrizableLCA.{0}) :
    boundedCochainComplex MetrizableLCA.{0}
      ((HomologicalComplex.single MetrizableLCA.{0} (ComplexShape.up ℤ) 0).obj X) := by
  refine ⟨0, 0, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)

/-- The degree-0 heart embedding into bounded cochain complexes over `MetrizableLCA.{0}`. -/
def heartToBoundedComplex : MetrizableLCA.{0} ⥤ MComplexCategory :=
  (boundedCochainComplex MetrizableLCA.{0}).lift
    (HomologicalComplex.single MetrizableLCA.{0} (ComplexShape.up ℤ) 0)
    boundedCochainComplex_singleZero

/-- The degree-0 heart embedding into the bounded homotopy category of `MetrizableLCA.{0}`. -/
def heartToBoundedHomotopy : MetrizableLCA.{0} ⥤ MHomotopyCategory :=
  heartToBoundedComplex ⋙ MHomotopyQ

/-- The degree-0 heart embedding into `BoundedDerivedWithCycles.Metrizable.OrdinaryCategory`. -/
def heartEmbedding : MetrizableLCA.{0} ⥤ MOrdinaryCategory :=
  heartToBoundedComplex ⋙ BoundedDerivedWithCycles.Metrizable.localization

/-- The degree-0 heart embedding into
`BoundedDerivedWithCycles.Metrizable.HomotopyVerdierCategory`. -/
def heartEmbeddingVerdier : MetrizableLCA.{0} ⥤ MVerdierCategory :=
  heartToBoundedHomotopy ⋙ MVerdierQ

instance heartToBoundedComplex_additive : heartToBoundedComplex.Additive where
  map_add {X Y} f g := by
    apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
    exact (HomologicalComplex.single MetrizableLCA.{0} (ComplexShape.up ℤ) 0).map_add

instance heartToBoundedHomotopy_additive : heartToBoundedHomotopy.Additive := by
  dsimp [heartToBoundedHomotopy]
  infer_instance

instance heartEmbeddingVerdier_additive : heartEmbeddingVerdier.Additive := by
  have : (boundedExactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsTriangulated :=
    boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 MetrizableLCA.{0}
  have : MVerdierQ.Additive := by
    dsimp [MVerdierQ, BoundedDerivedWithCycles.Metrizable.homotopyVerdierLocalization]
    infer_instance
  dsimp [heartEmbeddingVerdier]
  infer_instance

/-- Canonical compatibility isomorphism identifying the heart embedding into `OrdinaryCategory`
with the heart embedding into `HomotopyVerdierCategory` along
`Infinity.ordinaryCategoryEquivHomotopyVerdierCategory`. -/
def heartEmbeddingCompEquivIso :
    heartEmbedding ⋙ Infinity.ordinaryCategoryEquivHomotopyVerdierCategory.functor ≅
      heartEmbeddingVerdier := by
  let Φ := boundedExactWeakEquivalenceWithCyclesToBoundedExactAcyclicWithCyclesHomotopy_trW
    MetrizableLCA.{0}
  haveI : Φ.IsLocalizedEquivalence :=
    boundedExactWeakEquivalenceWithCyclesToBoundedVerdier_isLocalizedEquivalence
      MetrizableLCA.{0} Infinity.metrizableBoundedVerdierLocalizationInput
  let eLoc : BoundedDerivedWithCycles.Metrizable.localization ⋙
      Infinity.ordinaryCategoryEquivHomotopyVerdierCategory.functor ≅
      MHomotopyQ ⋙ MVerdierQ :=
    (CatCommSq.iso Φ.functor BoundedDerivedWithCycles.Metrizable.localization
      MVerdierQ
      (DboundedWithCycles.boundedVerdierLocalizedFunctorOfInput
        MetrizableLCA.{0} Infinity.metrizableBoundedVerdierLocalizationInput)).symm
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft heartToBoundedComplex eLoc ≪≫
    (Functor.associator _ _ _).symm

end HeartEmbedding

section CalculusHelpers

/-- `MVerdierW` has a right calculus of fractions. -/
instance mVerdierW_hasRightCalculusOfFractions :
    MVerdierW.HasRightCalculusOfFractions :=
  BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage.rightCalculus

/-- `MVerdierW` has a left calculus of fractions. -/
instance mVerdierW_hasLeftCalculusOfFractions :
    MVerdierW.HasLeftCalculusOfFractions :=
  BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage.leftCalculus

/-- `MVerdierW` contains identities, is closed under composition, and has two-out-of-three. -/
instance mVerdierW_isTriangulatedObject :
    (boundedExactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsTriangulated :=
  boundedExactAcyclicWithCyclesHomotopyObject_isTriangulated_of_closed2 MetrizableLCA.{0}

/-- A bounded complex morphism maps into `MVerdierW` iff its mapping cone is cycle-object
exact acyclic. -/
theorem mVerdierW_homotopyQ_map_iff {K L : MComplexCategory} (f : K ⟶ L) :
    MVerdierW (MHomotopyQ.map f) ↔
      exactAcyclicWithCycles MetrizableLCA.{0}
        (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)) := by
  have hEq :=
    boundedHomotopyExactWeakEquivalenceWithCycles_eq_boundedHomotopy_trW_inverseImage
      MetrizableLCA.{0}
  have hmem : MVerdierW (MHomotopyQ.map f) ↔
      boundedHomotopyExactWeakEquivalenceWithCycles MetrizableLCA.{0} f := by
    change ((boundedExactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).trW.inverseImage
      MHomotopyQ) f ↔ _
    rw [← hEq]
  rw [hmem]
  have : (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsClosedUnderIsomorphisms :=
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
      MetrizableLCA.{0}
      ⟨fun e hK ↦
        Infinity.UnderSliceCalculusOfFractions.exactAcyclicWithCycles_of_homotopyEquiv e hK⟩
  exact
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_quotient_map_iff_exactAcyclicWithCycles_mappingCone
      MetrizableLCA.{0} ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f)

/-- Every morphism between bounded complexes in `MVerdierCategory` is represented by a right
fraction of chain maps in `MComplexCategory` whose denominator has cycle-object acyclic cone. -/
theorem exists_complex_rightFraction {K₀ L₀ : MComplexCategory}
    (ψ : MVerdierQ.obj (MHomotopyQ.obj K₀) ⟶ MVerdierQ.obj (MHomotopyQ.obj L₀)) :
    ∃ (K : MComplexCategory) (s : K ⟶ K₀) (f : K ⟶ L₀),
      exactAcyclicWithCycles MetrizableLCA.{0}
        (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)) ∧
      MVerdierW (MHomotopyQ.map s) ∧
      MVerdierQ.map (MHomotopyQ.map s) ≫ ψ = MVerdierQ.map (MHomotopyQ.map f) := by
  obtain ⟨φ, hφ⟩ :=
    Localization.exists_rightFraction MVerdierQ MVerdierW ψ
  let K : MComplexCategory := MHomotopyQ.objPreimage φ.X'
  let eK : MHomotopyQ.obj K ≅ φ.X' := MHomotopyQ.objObjPreimageIso φ.X'
  let s : K ⟶ K₀ := MHomotopyQ.preimage (eK.hom ≫ φ.s)
  let f : K ⟶ L₀ := MHomotopyQ.preimage (eK.hom ≫ φ.f)
  have hs_map : MHomotopyQ.map s = eK.hom ≫ φ.s := MHomotopyQ.map_preimage _
  have hf_map : MHomotopyQ.map f = eK.hom ≫ φ.f := MHomotopyQ.map_preimage _
  have hsW : MVerdierW (MHomotopyQ.map s) := by
    rw [hs_map]
    exact MVerdierW.comp_mem _ _ (MVerdierW.of_isIso eK.hom) φ.hs
  refine ⟨K, s, f, (mVerdierW_homotopyQ_map_iff s).1 hsW, hsW, ?_⟩
  rw [hs_map, hf_map, Functor.map_comp, Functor.map_comp, Category.assoc, hφ,
    MorphismProperty.RightFraction.map_s_comp_map]

/-- If a chain map `f : K₀ ⟶ L₀` vanishes in `MVerdierCategory`, it becomes null-homotopic after
precomposing with a bounded chain map whose mapping cone is cycle-object acyclic. -/
theorem exists_nullHomotopic_of_map_eq_zero {K₀ L₀ : MComplexCategory} (f : K₀ ⟶ L₀)
    (hf : MVerdierQ.map (MHomotopyQ.map f) = 0) :
    ∃ (K : MComplexCategory) (s : K ⟶ K₀),
      exactAcyclicWithCycles MetrizableLCA.{0}
        (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)) ∧
      Nonempty (Homotopy ((BoundedComplexCategory.ι MetrizableLCA.{0}).map (s ≫ f)) 0) := by
  have h0 : MVerdierQ.map (MHomotopyQ.map f) = MVerdierQ.map (0 : MHomotopyQ.obj K₀ ⟶ _) := by
    have : MVerdierQ.Additive := by
      dsimp [MVerdierQ, BoundedDerivedWithCycles.Metrizable.homotopyVerdierLocalization]
      infer_instance
    simpa using hf
  obtain ⟨Z, sH, _sH', _hsEq, hsf, hsH⟩ :=
    (MorphismProperty.RightFraction.map_eq_iff MVerdierQ MVerdierW
      (MorphismProperty.RightFraction.ofHom MVerdierW (MHomotopyQ.map f))
      (MorphismProperty.RightFraction.ofHom MVerdierW 0)).1
      (by simpa [MorphismProperty.RightFraction.map_ofHom] using h0)
  let K : MComplexCategory := MHomotopyQ.objPreimage Z
  let eK : MHomotopyQ.obj K ≅ Z := MHomotopyQ.objObjPreimageIso Z
  let s : K ⟶ K₀ := MHomotopyQ.preimage (eK.hom ≫ sH)
  have hs_map : MHomotopyQ.map s = eK.hom ≫ sH := MHomotopyQ.map_preimage _
  have hsW : MVerdierW (MHomotopyQ.map s) := by
    rw [hs_map]
    exact MVerdierW.comp_mem _ _ (MVerdierW.of_isIso eK.hom) (by simpa using hsH)
  have hcomp : MHomotopyQ.map (s ≫ f) = 0 := by
    rw [Functor.map_comp, hs_map, Category.assoc]
    have hsf' : sH ≫ MHomotopyQ.map f = 0 := by
      simpa using hsf
    rw [hsf', Limits.comp_zero]
  have hquot :
      (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map
        ((BoundedComplexCategory.ι MetrizableLCA.{0}).map (s ≫ f)) =
      (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map 0 := by
    have := congrArg (BoundedHomotopyCategory.ι MetrizableLCA.{0}).map hcomp
    simpa using this
  exact ⟨K, s, (mVerdierW_homotopyQ_map_iff s).1 hsW,
    ⟨HomotopyCategory.homotopyOfEq _ _ hquot⟩⟩

end CalculusHelpers

section HeartFullFaithfulAndNegVanishing

private abbrev singleZero : MetrizableLCA.{0} ⥤ CochainComplex MetrizableLCA.{0} ℤ :=
  HomologicalComplex.single MetrizableLCA.{0} (ComplexShape.up ℤ) 0

/-- Core cycle-object splitting data extracted from `ExactAcyclicWithCyclesData` on the mapping
cone of a weak equivalence `s : K ⟶ singleZero.obj X`. -/
structure SingleZeroConeData {X : MetrizableLCA.{0}} {K : CochainComplex MetrizableLCA.{0} ℤ}
    (s : K ⟶ singleZero.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0} (CochainComplex.mappingCone s)) where
  j : (singleZero.obj X).X 0 ⟶ hM.Z 0
  j_incl : j ≫ hM.incl 0 = (CochainComplex.mappingCone.inr s).f 0
  r : hM.Z 0 ⟶ (singleZero.obj X).X 0
  j_r : j ≫ r = 𝟙 ((singleZero.obj X).X 0)
  proj_neg1_r :
    (CochainComplex.mappingCone.inl s).v 0 (-1) (by omega) ≫ hM.proj (-1) ≫ r = s.f 0

/-- Extract the canonical section `j : X ⟶ Z 0` and retraction `r : Z 0 ⟶ X` from cycle-object
acyclicity of `mappingCone s` for `s : K ⟶ singleZero.obj X`. -/
def SingleZeroConeData.mkOfData {X : MetrizableLCA.{0}}
    {K : CochainComplex MetrizableLCA.{0} ℤ} (s : K ⟶ singleZero.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0} (CochainComplex.mappingCone s)) :
    SingleZeroConeData s hM := by
  let M := CochainComplex.mappingCone s
  have hinr_d : (CochainComplex.mappingCone.inr s).f 0 ≫ M.d 0 1 = 0 := by
    rw [CochainComplex.mappingCone.inr_f_d]
    have hz : IsZero ((singleZero.obj X).X 1) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    rw [hz.eq_of_tgt ((singleZero.obj X).d 0 1) 0, Limits.zero_comp]
  have hinr_proj : (CochainComplex.mappingCone.inr s).f 0 ≫ hM.proj 0 = 0 := by
    have : Mono (hM.incl 1) :=
      QuillenExactCategory.mono_of_inflation (hM.inflation_incl 1)
    have hd0 : hM.proj 0 ≫ hM.incl 1 = M.d 0 1 := by simpa using hM.d_eq 0
    rw [← cancel_mono (hM.incl 1), Category.assoc, hd0, Limits.zero_comp]
    exact hinr_d
  let hker : IsLimit (KernelFork.ofι (hM.incl 0) (hM.zero 0)) :=
    (QuillenExactCategory.isKernel_of_conflation (hM.conflation 0)).some
  let j : (singleZero.obj X).X 0 ⟶ hM.Z 0 :=
    hker.lift (KernelFork.ofι ((CochainComplex.mappingCone.inr s).f 0) hinr_proj)
  have hj_incl : j ≫ hM.incl 0 = (CochainComplex.mappingCone.inr s).f 0 :=
    hker.fac (KernelFork.ofι ((CochainComplex.mappingCone.inr s).f 0) hinr_proj)
      WalkingParallelPair.zero
  let r : hM.Z 0 ⟶ (singleZero.obj X).X 0 :=
    hM.incl 0 ≫ (CochainComplex.mappingCone.snd s).v 0 0 (add_zero 0)
  have hj_r : j ≫ r = 𝟙 ((singleZero.obj X).X 0) := by
    dsimp [r]
    rw [← Category.assoc, hj_incl, CochainComplex.mappingCone.inr_f_snd_v]
  have hproj_r :
      (CochainComplex.mappingCone.inl s).v 0 (-1) (by omega) ≫ hM.proj (-1) ≫ r = s.f 0 := by
    dsimp [r]
    have hd_neg1 : hM.proj (-1) ≫ hM.incl 0 = M.d (-1) 0 := by simpa using hM.d_eq (-1)
    rw [← Category.assoc (hM.proj (-1)), hd_neg1]
    rw [CochainComplex.mappingCone.d_snd_v s (-1) 0 (by omega)]
    have hz : IsZero ((singleZero.obj X).X (-1)) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    rw [hz.eq_of_src ((singleZero.obj X).d (-1) 0) 0, Limits.comp_zero, add_zero,
      ← Category.assoc, CochainComplex.mappingCone.inl_v_fst_v s 0 (-1) (by omega),
      Category.id_comp]
  exact
    { j := j
      j_incl := hj_incl
      r := r
      j_r := hj_r
      proj_neg1_r := hproj_r }

/-- `heartEmbeddingVerdier` is faithful. -/
instance heartEmbeddingVerdier_faithful : heartEmbeddingVerdier.Faithful where
  map_injective {X Y} g₁ g₂ h := by
    rw [← sub_eq_zero] at h ⊢
    rw [← heartEmbeddingVerdier.map_sub] at h
    obtain ⟨K, s, hsAcyc, ⟨htpy⟩⟩ :=
      exists_nullHomotopic_of_map_eq_zero ((heartToBoundedComplex).map (g₁ - g₂)) h
    obtain ⟨hM⟩ := hsAcyc
    let s' : K.obj ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map s
    let g' : singleZero.obj X ⟶ singleZero.obj Y := singleZero.map (g₁ - g₂)
    let D := SingleZeroConeData.mkOfData s' hM
    have hcomm0 : (s' ≫ g').f 0 = K.obj.d 0 1 ≫ htpy.hom 1 0 := by
      have hc := htpy.comm 0
      simp only [HomologicalComplex.zero_f] at hc
      rw [prevD_eq htpy.hom (show (-1 : ℤ) + 1 = 0 by omega),
        dNext_eq htpy.hom (show (0 : ℤ) + 1 = 1 by omega)] at hc
      have hz : IsZero ((singleZero.obj Y).X (-1)) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      rw [hz.eq_of_tgt (htpy.hom 0 (-1)) 0, Limits.zero_comp, add_zero] at hc
      rw [add_zero] at hc
      exact hc
    let h10 : K.obj.X 1 ⟶ (singleZero.obj Y).X 0 := htpy.hom 1 0
    let ψ : (CochainComplex.mappingCone s').X 0 ⟶ (singleZero.obj Y).X 0 :=
      (CochainComplex.mappingCone.fst s').1.v 0 1 (by omega) ≫ h10 +
        (CochainComplex.mappingCone.snd s').v 0 0 (add_zero 0) ≫ g'.f 0
    have hd_ψ : (CochainComplex.mappingCone s').d (-1) 0 ≫ ψ = 0 := by
      dsimp [ψ]
      rw [Preadditive.comp_add]
      rw [← Category.assoc, CochainComplex.mappingCone.d_fst_v s' (-1) 0 1 (by omega) (by omega),
        Preadditive.neg_comp, Category.assoc]
      rw [← Category.assoc ((CochainComplex.mappingCone s').d (-1) 0),
        CochainComplex.mappingCone.d_snd_v s' (-1) 0 (by omega),
        Preadditive.add_comp, Category.assoc]
      have hz : IsZero ((singleZero.obj X).X (-1)) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      rw [hz.eq_of_src ((singleZero.obj X).d (-1) 0) 0, Limits.comp_zero, Limits.zero_comp,
        add_zero]
      have hsg : s'.f 0 ≫ g'.f 0 = K.obj.d 0 1 ≫ htpy.hom 1 0 := by
        simpa [HomologicalComplex.comp_f] using hcomm0
      rw [hsg]
      abel
    have hincl_ψ : hM.incl 0 ≫ ψ = 0 := by
      have : Epi (hM.proj (-1)) :=
        QuillenExactCategory.epi_of_deflation (hM.deflation_proj (-1))
      have hd_neg1 : hM.proj (-1) ≫ hM.incl 0 = (CochainComplex.mappingCone s').d (-1) 0 := by
        simpa [s'] using hM.d_eq (-1)
      rw [← cancel_epi (hM.proj (-1)), ← Category.assoc, hd_neg1, Limits.comp_zero]
      exact hd_ψ
    have hg0 : g'.f 0 = 0 := by
      have h1 : D.j ≫ hM.incl 0 ≫ ψ = 0 := by rw [hincl_ψ, Limits.comp_zero]
      rw [← Category.assoc, D.j_incl] at h1
      dsimp [ψ] at h1
      rw [Preadditive.comp_add, ← Category.assoc,
        CochainComplex.mappingCone.inr_f_fst_v s' 0 1 (by omega), Limits.zero_comp, zero_add,
        ← Category.assoc, CochainComplex.mappingCone.inr_f_snd_v s' 0, Category.id_comp] at h1
      exact h1
    have hsingle : singleZero.map (g₁ - g₂) = singleZero.map 0 := by
      apply HomologicalComplex.hom_ext
      intro i
      by_cases hi : i = 0
      · subst hi
        change g'.f 0 = (singleZero.map 0).f 0
        rw [hg0, Functor.map_zero, HomologicalComplex.zero_f]
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _
    exact singleZero.map_injective hsingle

/-- Degree-`≤ 1` exact truncation of a bounded complex `K` equipped with a weak equivalence
`s : K ⟶ singleZero.obj X`: agrees with `K` in degrees `≤ 0`, has `B := kernel D.r` in degree `1`,
and is `0` in degrees `≥ 2`. -/
structure TruncLE1 {X : MetrizableLCA.{0}} {K : MComplexCategory}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) where
  K' : MComplexCategory
  t : K' ⟶ K
  ht_isIso : IsIso (MVerdierQ.map (MHomotopyQ.map t))
  tsW : MVerdierW (MHomotopyQ.map (t ≫ s))
  hX_le0 : ∀ i : ℤ, i ≤ 0 → K'.obj.X i = K.obj.X i
  ht_le0 : ∀ (i : ℤ) (hi : i ≤ 0),
    ((BoundedComplexCategory.ι MetrizableLCA.{0}).map t).f i = eqToHom (hX_le0 i hi)
  hX_ge2 : ∀ i : ℤ, 2 ≤ i → IsZero (K'.obj.X i)
  B : MetrizableLCA.{0}
  eX1 : K'.obj.X 1 ≅ B
  iB : B ⟶ hM.Z 0
  qB : hM.Z 0 ⟶ B
  iB_qB : iB ≫ qB = 𝟙 B
  qB_iB_add : qB ≫ iB + (SingleZeroConeData.mkOfData
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s) hM).r ≫
      (SingleZeroConeData.mkOfData
        ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s) hM).j = 𝟙 (hM.Z 0)
  d01_eq : eqToHom (hX_le0 0 le_rfl).symm ≫ K'.obj.d 0 1 ≫ eX1.hom =
    -(CochainComplex.mappingCone.inl
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)).v 0 (-1) (by omega) ≫
      hM.proj (-1) ≫ qB

/-- Construct the degree-`≤ 1` exact truncation `TruncLE1` from cycle-object acyclicity of
`mappingCone s`. -/
def TruncLE1.build {X : MetrizableLCA.{0}} {K : MComplexCategory}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hsW : MVerdierW (MHomotopyQ.map s))
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    TruncLE1 s hM := by
  let s' : K.obj ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map s
  let M := CochainComplex.mappingCone s'
  let D := SingleZeroConeData.mkOfData s' hM
  let B : MetrizableLCA.{0} := kernel D.r
  let iB : B ⟶ hM.Z 0 := kernel.ι D.r
  have hproj_ker : (𝟙 (hM.Z 0) - D.r ≫ D.j) ≫ D.r = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, D.j_r, Category.comp_id, sub_self]
  let qB : hM.Z 0 ⟶ B := kernel.lift D.r (𝟙 (hM.Z 0) - D.r ≫ D.j) hproj_ker
  have hqB_iB : qB ≫ iB = 𝟙 (hM.Z 0) - D.r ≫ D.j := kernel.lift_ι D.r _ hproj_ker
  have hiB_qB : iB ≫ qB = 𝟙 B := by
    rw [← cancel_mono iB, Category.assoc, hqB_iB, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, kernel.condition, Limits.zero_comp, sub_zero]
  have hqB_iB_add : qB ≫ iB + D.r ≫ D.j = 𝟙 (hM.Z 0) := by
    rw [hqB_iB, sub_add_cancel]
  have hj_qB : D.j ≫ qB = 0 := by
    rw [← cancel_mono iB, Category.assoc, hqB_iB, Limits.zero_comp, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, D.j_r, Category.id_comp, sub_self]
  let inl0 : K.obj.X 0 ⟶ M.X (-1) := (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega)
  let d01 : K.obj.X 0 ⟶ B := -(inl0 ≫ hM.proj (-1) ≫ qB)
  let K'_raw : CochainComplex MetrizableLCA.{0} ℤ :=
    { X := fun i => if i ≤ 0 then K.obj.X i else if i = 1 then B else 0
      d := fun i j =>
        if hij : i + 1 = j then
          if hi0 : i < 0 then
            eqToHom (by simp [show i ≤ 0 by omega]) ≫ K.obj.d i j ≫
              eqToHom (by simp [show j ≤ 0 by omega])
          else if hi1 : i = 0 then
            eqToHom (by simp [hi1]) ≫ d01 ≫
              eqToHom (by simp [show j = 1 by omega])
          else 0
        else 0
      shape := fun i j hij => by
        have : ¬(i + 1 = j) := hij
        simp [this]
      d_comp_d' := fun i j k hij hjk => by
        change i + 1 = j at hij
        change j + 1 = k at hjk
        by_cases hi0 : i < -1
        · simp [hij, hjk, show i < 0 by omega, show j < 0 by omega]
        · by_cases hi1 : i = -1
          · subst hi1
            have hj0 : j = 0 := by omega
            subst hj0
            have hk1 : k = 1 := by omega
            subst hk1
            simp only [show (-1 : ℤ) + 1 = 0 by omega, show (0 : ℤ) + 1 = 1 by omega,
              show (-1 : ℤ) < 0 by omega, show ¬((0 : ℤ) < 0) by omega, ↓reduceDIte]
            have hcomp : K.obj.d (-1) 0 ≫ d01 = 0 := by
              dsimp [d01, inl0]
              rw [Preadditive.comp_neg, neg_eq_zero, ← Category.assoc]
              have hinl : K.obj.d (-1) 0 ≫
                  (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) =
                  -(CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) ≫
                    M.d (-2) (-1) := by
                have h1 := CochainComplex.mappingCone.inl_v_d s' (-1) (-2) 0 (by omega) (by omega)
                have hz : IsZero ((singleZero.obj X).X (-1)) :=
                  HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
                rw [hz.eq_of_tgt (s'.f (-1)) 0, Limits.zero_comp, zero_sub] at h1
                exact (neg_eq_iff_eq_neg.2 h1).symm
              have hd_neg2 : hM.proj (-2) ≫ hM.incl (-1) = M.d (-2) (-1) := by
                simpa [M, s'] using hM.d_eq (-2)
              rw [← Category.assoc, hinl, Preadditive.neg_comp, Preadditive.neg_comp,
                Category.assoc, ← hd_neg2, Category.assoc, Category.assoc,
                ← Category.assoc (hM.incl (-1)), hM.zero (-1), Limits.zero_comp,
                Limits.comp_zero, Limits.comp_zero, neg_zero]
            have heq : (eqToHom (by simp) : K.obj.X 0 ⟶
                (if (0 : ℤ) ≤ 0 then K.obj.X 0 else if (0 : ℤ) = 1 then B else 0)) ≫
                eqToHom (by simp) = 𝟙 (K.obj.X 0) := by simp
            rw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom _),
              ← Category.assoc (eqToHom _), heq, Category.id_comp,
              Category.assoc, ← Category.assoc (K.obj.d (-1) 0), hcomp,
              Limits.zero_comp, Limits.comp_zero]
          · by_cases hi2 : i = 0
            · subst hi2
              have hj1 : j = 1 := by omega
              subst hj1
              simp [hij, hjk]
            · simp [hij, hjk, show ¬(i < 0) by omega, hi2] }
  have hK'_bdd : boundedCochainComplex MetrizableLCA.{0} K'_raw := by
    rcases K.property with ⟨a, _, ha, _⟩
    refine ⟨min a 0, 1, ?_, ?_⟩
    · rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      have hi0 : i ≤ 0 := by omega
      have hia : i < a := by omega
      simpa [K'_raw, hi0] using K.obj.isZero_of_isStrictlyGE a i hia
    · rw [CochainComplex.isStrictlyLE_iff]
      intro i hi
      simp [K'_raw, show ¬(i ≤ 0) by omega, show ¬(i = 1) by omega, Limits.isZero_zero]
  let K' : MComplexCategory := ⟨K'_raw, hK'_bdd⟩
  let t_raw : K'_raw ⟶ K.obj :=
    { f := fun i =>
        if hi0 : i ≤ 0 then eqToHom (by simp [K'_raw, hi0])
        else if hi1 : i = 1 then
          eqToHom (by simp [K'_raw, hi1]) ≫ iB ≫ hM.incl 0 ≫
            (CochainComplex.mappingCone.fst s').1.v 0 1 (by omega) ≫ eqToHom (by rw [hi1])
        else 0
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases hi0 : i < 0
        · have hj0 : j ≤ 0 := by omega
          simp [K'_raw, hij, hi0, show i ≤ 0 by omega, hj0]
        · by_cases hi1 : i = 0
          · subst hi1
            have hj1 : j = 1 := by omega
            subst hj1
            simp only [K'_raw, show (0 : ℤ) + 1 = 1 by omega, show ¬((0 : ℤ) < 0) by omega,
              show (0 : ℤ) ≤ 0 by omega, show ¬((1 : ℤ) ≤ 0) by omega, ↓reduceDIte, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            dsimp [d01, inl0]
            rw [Preadditive.neg_comp, Category.assoc, Category.assoc,
              ← Category.assoc qB iB, hqB_iB, Preadditive.sub_comp, Category.id_comp,
              Category.assoc D.r D.j, ← Category.assoc D.j (hM.incl 0), D.j_incl,
              CochainComplex.mappingCone.inr_f_fst_v s' 0 1 (by omega),
              Limits.comp_zero, sub_zero,
              ← Category.assoc (hM.proj (-1)),
              show hM.proj (-1) ≫ hM.incl 0 = M.d (-1) 0 by simpa [M, s'] using hM.d_eq (-1),
              CochainComplex.mappingCone.d_fst_v s' (-1) 0 1 (by omega) (by omega),
              Preadditive.comp_neg, neg_neg, ← Category.assoc,
              CochainComplex.mappingCone.inl_v_fst_v s' 0 (-1) (by omega), Category.id_comp]
          · by_cases hi2 : i = 1
            · subst hi2
              have hj2 : j = 2 := by omega
              subst hj2
              simp only [K'_raw, show (1 : ℤ) + 1 = 2 by omega, show ¬((1 : ℤ) < 0) by omega,
                show ¬((1 : ℤ) ≤ 0) by omega, show ¬((1 : ℤ) = 0) by omega,
                show ¬((2 : ℤ) ≤ 0) by omega, show ¬((2 : ℤ) = 1) by omega, ↓reduceDIte,
                Limits.zero_comp, eqToHom_refl, Category.id_comp, Category.comp_id]
              have hfst_d :
                  (CochainComplex.mappingCone.fst s').1.v 0 1 (by omega) ≫ K.obj.d 1 2 =
                  -M.d 0 1 ≫ (CochainComplex.mappingCone.fst s').1.v 1 2 (by omega) := by
                have h1 := CochainComplex.mappingCone.d_fst_v s' 0 1 2 (by omega) (by omega)
                exact (neg_eq_iff_eq_neg.2 h1).symm
              have hd0 : hM.proj 0 ≫ hM.incl 1 = M.d 0 1 := by simpa [M, s'] using hM.d_eq 0
              rw [Category.assoc, Category.assoc, hfst_d, Preadditive.comp_neg,
                ← Category.assoc (hM.incl 0), ← hd0, ← Category.assoc (hM.incl 0),
                hM.zero 0, Limits.zero_comp, Limits.zero_comp, neg_zero, Limits.comp_zero]
            · simp [K'_raw, hij, show ¬(i < 0) by omega, show ¬(i ≤ 0) by omega, hi1, hi2] }
  let t : K' ⟶ K := ObjectProperty.homMk t_raw
  have hts_acyc :
      exactAcyclicWithCycles MetrizableLCA.{0}
        (CochainComplex.mappingCone
          ((BoundedComplexCategory.ι MetrizableLCA.{0}).map (t ≫ s))) := by
    let ts' : K'_raw ⟶ singleZero.obj X := t_raw ≫ s'
    let M' := CochainComplex.mappingCone ts'
    let eM : ∀ i : ℤ, i ≤ -1 → (M.X i ≅ M'.X i) := fun i hi => by
      have hi1 : i + 1 ≤ 0 := by omega
      have hK_eq : K'_raw.X (i + 1) = K.obj.X (i + 1) := by simp [K'_raw, hi1]
      let e1 : K.obj.X (i + 1) ≅ K'_raw.X (i + 1) := eqToIso hK_eq.symm
      exact
        { hom := (CochainComplex.mappingCone.fst s').1.v i (i + 1) rfl ≫ e1.hom ≫
              (CochainComplex.mappingCone.inl ts').v (i + 1) i (by omega) +
            (CochainComplex.mappingCone.snd s').v i i (add_zero i) ≫
              (CochainComplex.mappingCone.inr ts').f i
          inv := (CochainComplex.mappingCone.fst ts').1.v i (i + 1) rfl ≫ e1.inv ≫
              (CochainComplex.mappingCone.inl s').v (i + 1) i (by omega) +
            (CochainComplex.mappingCone.snd ts').v i i (add_zero i) ≫
              (CochainComplex.mappingCone.inr s').f i
          hom_inv_id := by
            have h1 := CochainComplex.mappingCone.id s'
            have h1i := Cochain.congr_v h1 i i (add_zero i)
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
              CochainComplex.mappingCone.inl_v_fst_v_assoc,
              CochainComplex.mappingCone.inl_v_snd_v_assoc,
              CochainComplex.mappingCone.inr_f_fst_v_assoc,
              CochainComplex.mappingCone.inr_f_snd_v_assoc,
              Iso.hom_inv_id_assoc, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
            simpa [Cochain.add_v, Cochain.comp_v _ _ (add_neg_cancel 1) i (i + 1) i rfl (by omega),
              Cochain.comp_v _ _ (add_zero 0) i i i (add_zero i) (add_zero i)] using h1i
          inv_hom_id := by
            have h1 := CochainComplex.mappingCone.id ts'
            have h1i := Cochain.congr_v h1 i i (add_zero i)
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
              CochainComplex.mappingCone.inl_v_fst_v_assoc,
              CochainComplex.mappingCone.inl_v_snd_v_assoc,
              CochainComplex.mappingCone.inr_f_fst_v_assoc,
              CochainComplex.mappingCone.inr_f_snd_v_assoc,
              Iso.inv_hom_id_assoc, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
            simpa [Cochain.add_v, Cochain.comp_v _ _ (add_neg_cancel 1) i (i + 1) i rfl (by omega),
              Cochain.comp_v _ _ (add_zero 0) i i i (add_zero i) (add_zero i)] using h1i }
    let eB1 : B ≅ K'_raw.X 1 := eqToIso (by simp [K'_raw])
    let eZ0 : hM.Z 0 ≅ M'.X 0 :=
      { hom := qB ≫ eB1.hom ≫ (CochainComplex.mappingCone.inl ts').v 1 0 (by omega) +
          D.r ≫ (CochainComplex.mappingCone.inr ts').f 0
        inv := (CochainComplex.mappingCone.fst ts').1.v 0 1 (by omega) ≫ eB1.inv ≫ iB +
          (CochainComplex.mappingCone.snd ts').v 0 0 (add_zero 0) ≫ D.j
        hom_inv_id := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            CochainComplex.mappingCone.inl_v_fst_v_assoc,
            CochainComplex.mappingCone.inl_v_snd_v_assoc,
            CochainComplex.mappingCone.inr_f_fst_v_assoc,
            CochainComplex.mappingCone.inr_f_snd_v_assoc,
            Iso.hom_inv_id_assoc, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
          exact hqB_iB_add
        inv_hom_id := by
          have h1 := CochainComplex.mappingCone.id ts'
          have h10 := Cochain.congr_v h1 0 0 (add_zero 0)
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
          rw [← Category.assoc iB qB, hiB_qB, Category.id_comp,
            ← Category.assoc eB1.inv eB1.hom, eB1.inv_hom_id, Category.id_comp,
            ← Category.assoc iB D.r, kernel.condition, Limits.zero_comp, Limits.comp_zero,
            Limits.comp_zero,
            ← Category.assoc D.j qB, hj_qB, Limits.zero_comp, Limits.comp_zero,
            ← Category.assoc D.j D.r, D.j_r, Category.id_comp]
          simp only [add_zero, zero_add]
          simpa [Cochain.add_v, Cochain.comp_v _ _ (add_neg_cancel 1) 0 1 0 (by omega) (by omega),
            Cochain.comp_v _ _ (add_zero 0) 0 0 0 (add_zero 0) (add_zero 0)] using h10 }
    have hM'_zero : ∀ i : ℤ, 1 ≤ i → IsZero (M'.X i) := by
      intro i hi
      refine HomologicalComplex.homotopyCofiber.isZero_X ts' i
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)) (fun j hj => ?_)
      simp only [ComplexShape.up_Rel] at hj
      simp [K'_raw, show ¬(j ≤ 0) by omega, show ¬(j = 1) by omega, Limits.isZero_zero]
    refine ⟨{
      Z := fun i => if i ≤ 0 then hM.Z i else 0
      incl := fun i =>
        if hi1 : i ≤ -1 then eqToHom (by simp [show i ≤ 0 by omega]) ≫ hM.incl i ≫ (eM i hi1).hom
        else if hi0 : i = 0 then eqToHom (by simp [hi0]) ≫ eZ0.hom ≫ eqToHom (by subst hi0; rfl)
        else 0
      proj := fun i =>
        if hi1 : i ≤ -1 then
          (eM i hi1).inv ≫ hM.proj i ≫ eqToHom (by simp [show i + 1 ≤ 0 by omega])
        else 0
      zero := fun i => by
        by_cases hi1 : i ≤ -1
        · simp only [hi1, ↓reduceDIte, Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (hM.incl i), hM.zero i, Limits.zero_comp, Limits.comp_zero]
        · simp [hi1]
      conflation := fun i => by
        by_cases hi1 : i ≤ -1
        · have hi0 : i ≤ 0 := by omega
          have hj0 : i + 1 ≤ 0 := by omega
          let f_sc := eqToHom (show (if i ≤ 0 then hM.Z i else 0) = hM.Z i by simp [hi0]) ≫
            hM.incl i ≫ (eM i hi1).hom
          let g_sc := (eM i hi1).inv ≫ hM.proj i ≫
            eqToHom (show hM.Z (i + 1) = (if i + 1 ≤ 0 then hM.Z (i + 1) else 0) by simp [hj0])
          have hSC : hM.shortComplex i ≅ ShortComplex.mk f_sc g_sc (by
              simp only [f_sc, g_sc, Category.assoc, Iso.hom_inv_id_assoc]
              rw [← Category.assoc (hM.incl i), hM.zero i, Limits.zero_comp, Limits.comp_zero]) :=
            ShortComplex.isoMk
              (eqToIso (show (hM.shortComplex i).X₁ = (if i ≤ 0 then hM.Z i else 0) by
                change hM.Z i = _; simp [hi0]))
              (eM i hi1)
              (eqToIso (show (hM.shortComplex i).X₃ = (if i + 1 ≤ 0 then hM.Z (i + 1) else 0) by
                change hM.Z (i + 1) = _; simp [hj0]))
              (by simp [f_sc]) (by simp [g_sc])
          simpa [hi1] using QuillenExactCategory.conflation_iso_transport hSC (hM.conflation i)
        · by_cases hi0 : i = 0
          · subst hi0
            apply QuillenExactCategory.split_conflation
            refine
              { r := (eZ0.inv ≫ eqToHom (by simp))
                s := 0
                f_r := by simp
                s_g := by simp
                id := by simp }
          · apply QuillenExactCategory.split_conflation
            have hz : IsZero (M'.X i) := hM'_zero i (by omega)
            refine
              { r := 0
                s := 0
                f_r := by
                  have : IsZero (if i ≤ 0 then hM.Z i else 0) := by
                    simp [show ¬(i ≤ 0) by omega, Limits.isZero_zero]
                  exact this.eq_of_src _ _
                s_g := by
                  have : IsZero (if i + 1 ≤ 0 then hM.Z (i + 1) else 0) := by
                    simp [show ¬(i + 1 ≤ 0) by omega, Limits.isZero_zero]
                  exact this.eq_of_src _ _
                id := hz.eq_of_src _ _ }
      d_eq := fun i => by
        by_cases hi2 : i ≤ -2
        · have hi1 : i ≤ -1 := by omega
          have hj1 : i + 1 ≤ -1 := by omega
          simp only [hi1, hj1, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
          rw [← Category.assoc (hM.proj i), hM.d_eq i]
          change (eM i hi1).inv ≫ M.d i (i + 1) ≫ (eM (i + 1) hj1).hom = M'.d i (i + 1)
          apply CochainComplex.mappingCone.ext_to ts' (i + 1) (i + 1 + 1) rfl
          · rw [Category.assoc, Category.assoc, CochainComplex.mappingCone.d_fst_v ts' i (i + 1)
              (i + 1 + 1) rfl rfl]
            dsimp only [eM, M]
            simp only [Preadditive.add_comp, Category.assoc,
              CochainComplex.mappingCone.inl_v_fst_v,
              CochainComplex.mappingCone.inr_f_fst_v,
              CochainComplex.mappingCone.d_fst_v_assoc,
              CochainComplex.mappingCone.inl_v_fst_v_assoc,
              CochainComplex.mappingCone.inr_f_fst_v_assoc,
              Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
              Limits.zero_comp, Limits.comp_zero, add_zero]
            simp [K'_raw, show i + 1 < 0 by omega]
          · rw [Category.assoc, Category.assoc,
              CochainComplex.mappingCone.d_snd_v ts' i (i + 1) rfl]
            dsimp only [eM, M]
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
              CochainComplex.mappingCone.inl_v_snd_v,
              CochainComplex.mappingCone.inr_f_snd_v,
              CochainComplex.mappingCone.d_snd_v,
              CochainComplex.mappingCone.inl_v_fst_v_assoc,
              CochainComplex.mappingCone.inl_v_snd_v_assoc,
              CochainComplex.mappingCone.inr_f_fst_v_assoc,
              CochainComplex.mappingCone.inr_f_snd_v_assoc,
              Category.comp_id, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
            simp [ts', t_raw, show i + 1 ≤ 0 by omega]
        · by_cases hi1 : i = -1
          · subst hi1
            simp only [show (-1 : ℤ) ≤ -1 by omega, show ¬((0 : ℤ) ≤ -1) by omega,
              show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte, Category.assoc,
              eqToHom_refl, Category.id_comp, Category.comp_id]
            change (eM (-1) (by omega)).inv ≫ hM.proj (-1) ≫ eZ0.hom = M'.d (-1) 0
            apply CochainComplex.mappingCone.ext_to ts' 0 1 (by omega)
            · rw [Category.assoc, Category.assoc, CochainComplex.mappingCone.d_fst_v ts' (-1) 0 1
                (by omega) (by omega)]
              dsimp [eZ0, eM]
              simp only [Preadditive.add_comp, Category.assoc,
                CochainComplex.mappingCone.inl_v_fst_v,
                CochainComplex.mappingCone.inr_f_fst_v,
                Category.comp_id, Category.id_comp, Limits.comp_zero, add_zero]
              have hz : IsZero ((singleZero.obj X).X (-1)) :=
                HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
              rw [hz.eq_of_src ((CochainComplex.mappingCone.inr s').f (-1)) 0, Limits.zero_comp,
                Limits.comp_zero, add_zero]
              simp only [K'_raw, show (0 : ℤ) + 1 = 1 by omega, show ¬((0 : ℤ) < 0) by omega,
                ↓reduceDIte, d01, inl0, Preadditive.comp_neg, neg_neg,
                eB1, eqToIso_refl, Iso.refl_hom, Category.comp_id,
                eqToHom_refl, Category.id_comp]
            · rw [Category.assoc, Category.assoc, CochainComplex.mappingCone.d_snd_v ts' (-1) 0
                (by omega)]
              dsimp [eZ0, eM]
              simp only [Preadditive.add_comp, Category.assoc,
                CochainComplex.mappingCone.inl_v_snd_v,
                CochainComplex.mappingCone.inr_f_snd_v,
                Category.comp_id, Category.id_comp, Limits.comp_zero, zero_add]
              have hz : IsZero ((singleZero.obj X).X (-1)) :=
                HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
              rw [hz.eq_of_src ((CochainComplex.mappingCone.inr s').f (-1)) 0, Limits.zero_comp,
                Limits.comp_zero, add_zero, add_zero, D.proj_neg1_r]
              simp [ts', t_raw]
          · have hnot : ¬(i ≤ -1) := by omega
            simp only [hnot, ↓reduceDIte, Limits.zero_comp]
            have hz : IsZero (M'.X (i + 1)) := hM'_zero (i + 1) (by omega)
            exact (hz.eq_of_tgt _ _).symm }⟩
  have htsW : MVerdierW (MHomotopyQ.map (t ≫ s)) :=
    (mVerdierW_homotopyQ_map_iff (t ≫ s)).2 hts_acyc
  have ht_isIso : IsIso (MVerdierQ.map (MHomotopyQ.map t)) := by
    have : IsIso (MVerdierQ.map (MHomotopyQ.map (t ≫ s))) :=
      Localization.inverts MVerdierQ MVerdierW _ htsW
    have : IsIso (MVerdierQ.map (MHomotopyQ.map s)) :=
      Localization.inverts MVerdierQ MVerdierW _ hsW
    have : IsIso (MVerdierQ.map (MHomotopyQ.map t) ≫ MVerdierQ.map (MHomotopyQ.map s)) := by
      rwa [← Functor.map_comp, ← Functor.map_comp]
    exact IsIso.of_isIso_comp_right (MVerdierQ.map (MHomotopyQ.map t))
      (MVerdierQ.map (MHomotopyQ.map s))
  exact
    { K' := K'
      t := t
      ht_isIso := ht_isIso
      tsW := htsW
      hX_le0 := fun i hi => by simp [K', K'_raw, hi]
      ht_le0 := fun i hi => by simp [t, t_raw, hi]
      hX_ge2 := fun i hi => by
        simp [K', K'_raw, show ¬(i ≤ 0) by omega, show ¬(i = 1) by omega, Limits.isZero_zero]
      B := B
      eX1 := eqToIso (by simp [K', K'_raw])
      iB := iB
      qB := qB
      iB_qB := hiB_qB
      qB_iB_add := hqB_iB_add
      d01_eq := by
        simp [K', K'_raw, d01, inl0, s'] }

/-- `heartEmbeddingVerdier` is full. -/
instance heartEmbeddingVerdier_full : heartEmbeddingVerdier.Full where
  map_surjective {X Y} φ := by
    obtain ⟨K, s, f, ⟨hM⟩, hsW, hsf⟩ := exists_complex_rightFraction φ
    let s' : K.obj ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map s
    let f' : K.obj ⟶ singleZero.obj Y := (BoundedComplexCategory.ι MetrizableLCA.{0}).map f
    let M := CochainComplex.mappingCone s'
    let D := SingleZeroConeData.mkOfData s' hM
    let T := TruncLE1.build s hsW hM
    let f0_cone : M.X (-1) ⟶ (singleZero.obj Y).X 0 :=
      (CochainComplex.mappingCone.fst s').1.v (-1) 0 (by omega) ≫ f'.f 0
    have hf0_ker : hM.incl (-1) ≫ f0_cone = 0 := by
      have : Epi (hM.proj (-2)) :=
        QuillenExactCategory.epi_of_deflation (hM.deflation_proj (-2))
      have hd_neg2 : hM.proj (-2) ≫ hM.incl (-1) = M.d (-2) (-1) := by
        simpa [M, s'] using hM.d_eq (-2)
      rw [← cancel_epi (hM.proj (-2)), ← Category.assoc, hd_neg2, Limits.comp_zero]
      dsimp [f0_cone]
      rw [← Category.assoc, CochainComplex.mappingCone.d_fst_v s' (-2) (-1) 0 (by omega) (by omega),
        Preadditive.neg_comp, Category.assoc]
      have hcomm := f'.comm (-1) 0
      have hz : IsZero ((singleZero.obj Y).X (-1)) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      rw [hz.eq_of_src ((singleZero.obj Y).d (-1) 0) 0, Limits.comp_zero] at hcomm
      rw [← hcomm, Limits.comp_zero, neg_zero]
    let hcoker : IsColimit (CokernelCofork.ofπ (hM.proj (-1)) (hM.zero (-1))) :=
      (QuillenExactCategory.isCokernel_of_conflation (hM.conflation (-1))).some
    let u : hM.Z 0 ⟶ (singleZero.obj Y).X 0 :=
      hcoker.desc (CokernelCofork.ofπ f0_cone hf0_ker)
    have hu : hM.proj (-1) ≫ u = f0_cone :=
      hcoker.fac (CokernelCofork.ofπ f0_cone hf0_ker) WalkingParallelPair.one
    let g0 : (singleZero.obj X).X 0 ⟶ (singleZero.obj Y).X 0 := D.j ≫ u
    let g : X ⟶ Y :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ g0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom
    have hg_f0 : (singleZero.map g).f 0 = g0 := by
      simp [g, singleZero, HomologicalComplex.single_map_f_self]
    let lhs : T.K'.obj ⟶ singleZero.obj Y :=
      (BoundedComplexCategory.ι MetrizableLCA.{0}).map (T.t ≫ f)
    let rhs : T.K'.obj ⟶ singleZero.obj Y :=
      (BoundedComplexCategory.ι MetrizableLCA.{0}).map (T.t ≫ s ≫ heartToBoundedComplex.map g)
    let h_hom : ∀ i j : ℤ, T.K'.obj.X i ⟶ (singleZero.obj Y).X j := fun i j =>
      if hi : i = 1 then
        if hj : j = 0 then
          eqToHom (by rw [hi]) ≫ T.eX1.hom ≫ (-T.iB ≫ u) ≫ eqToHom (by rw [hj])
        else 0
      else 0
    let htpy : Homotopy lhs rhs :=
      { hom := h_hom
        zero := fun i j hij => by
          have hne : ¬(i = 1 ∧ j = 0) := by
            rintro ⟨rfl, rfl⟩
            exact hij (by simp [ComplexShape.up_Rel])
          by_cases hi : i = 1
          · have hj : j ≠ 0 := fun h => hne ⟨hi, h⟩
            simp [h_hom, hi, hj]
          · simp [h_hom, hi]
        comm := fun i => by
          by_cases hi : i = 0
          · subst hi
            rw [prevD_eq _ (show (-1 : ℤ) + 1 = 0 by omega),
              dNext_eq _ (show (0 : ℤ) + 1 = 1 by omega)]
            have hz : IsZero ((singleZero.obj Y).X (-1)) :=
              HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
            rw [hz.eq_of_tgt (h_hom 0 (-1)) 0, Limits.zero_comp, add_zero]
            simp only [h_hom, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
              Preadditive.neg_comp, Preadditive.comp_neg]
            have hd01 : T.K'.obj.d 0 1 ≫ T.eX1.hom =
                eqToHom (T.hX_le0 0 le_rfl) ≫
                  (-(CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫
                    hM.proj (-1) ≫ T.qB) := by
              have := congrArg (eqToHom (T.hX_le0 0 le_rfl) ≫ ·) T.d01_eq
              simpa [s', Category.assoc] using this
            rw [← Category.assoc (T.K'.obj.d 0 1), hd01, Category.assoc, Preadditive.neg_comp,
              Preadditive.comp_neg, neg_neg, Category.assoc, Category.assoc,
              ← Category.assoc T.qB T.iB]
            have hqB_iB : T.qB ≫ T.iB = 𝟙 (hM.Z 0) - D.r ≫ D.j :=
              eq_sub_of_add_eq T.qB_iB_add
            rw [hqB_iB, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
              Preadditive.comp_sub, Preadditive.comp_sub, hu]
            have h1 : (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫ f0_cone =
                f'.f 0 := by
              dsimp [f0_cone]
              rw [← Category.assoc, CochainComplex.mappingCone.inl_v_fst_v s' 0 (-1) (by omega),
                Category.id_comp]
            rw [h1, Category.assoc D.r D.j, ← Category.assoc (hM.proj (-1)) D.r,
              ← Category.assoc ((CochainComplex.mappingCone.inl s').v 0 (-1) _),
              D.proj_neg1_r]
            have htf0 : lhs.f 0 = eqToHom (T.hX_le0 0 le_rfl) ≫ f'.f 0 := by
              change (((BoundedComplexCategory.ι MetrizableLCA.{0}).map T.t).f 0) ≫ f'.f 0 = _
              rw [T.ht_le0 0 le_rfl]
            have htsg0 : rhs.f 0 = eqToHom (T.hX_le0 0 le_rfl) ≫ s'.f 0 ≫ D.j ≫ u := by
              change (((BoundedComplexCategory.ι MetrizableLCA.{0}).map T.t).f 0) ≫
                s'.f 0 ≫ (singleZero.map g).f 0 = _
              rw [T.ht_le0 0 le_rfl, hg_f0]
            rw [htf0, htsg0, sub_add_cancel]
          · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _ }
    have hEqH : MHomotopyQ.map (T.t ≫ f) =
        MHomotopyQ.map (T.t ≫ s ≫ heartToBoundedComplex.map g) := by
      apply (BoundedHomotopyCategory.ι MetrizableLCA.{0}).map_injective
      exact HomotopyCategory.eq_of_homotopy _ _ htpy
    refine ⟨g, ?_⟩
    have : IsIso (MVerdierQ.map (MHomotopyQ.map T.t)) := T.ht_isIso
    have : IsIso (MVerdierQ.map (MHomotopyQ.map s)) :=
      Localization.inverts MVerdierQ MVerdierW _ hsW
    apply (cancel_epi (MVerdierQ.map (MHomotopyQ.map s))).1
    rw [hsf]
    apply (cancel_epi (MVerdierQ.map (MHomotopyQ.map T.t))).1
    change MVerdierQ.map (MHomotopyQ.map T.t) ≫ MVerdierQ.map (MHomotopyQ.map s) ≫
        MVerdierQ.map (MHomotopyQ.map (heartToBoundedComplex.map g)) =
      MVerdierQ.map (MHomotopyQ.map T.t) ≫ MVerdierQ.map (MHomotopyQ.map f)
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, hEqH]

/-- Negative-degree `Hom` vanishing in the heart: for every `n < 0`, every morphism
`heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦n⟧` is zero. -/
theorem derivedHomNeg_eq_zero {X Y : MetrizableLCA.{0}} {n : ℤ} (hn : n < 0)
    (φ : heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦n⟧) :
    φ = 0 := by
  let L₀ : MComplexCategory := (heartToBoundedComplex.obj Y)⟦n⟧
  have hShiftIso : (heartEmbeddingVerdier.obj Y)⟦n⟧ ≅
      MVerdierQ.obj (MHomotopyQ.obj L₀) :=
    ((MVerdierQ.commShiftIso n).symm.app (heartToBoundedHomotopy.obj Y)) ≪≫
      MVerdierQ.mapIso ((MHomotopyQ.commShiftIso n).symm.app (heartToBoundedComplex.obj Y))
  obtain ⟨K, s, f, ⟨hM⟩, hsW, hsf⟩ := exists_complex_rightFraction (φ ≫ hShiftIso.hom)
  let T := TruncLE1.build s hsW hM
  let tf : T.K'.obj ⟶ L₀.obj := (BoundedComplexCategory.ι MetrizableLCA.{0}).map (T.t ≫ f)
  have htf_zero : tf = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : n + i = 0
    · by_cases hi1 : i = 1
      · subst hi1
        have hcomm := tf.comm 0 1
        have hz0 : IsZero (L₀.obj.X 0) := by
          exact IsZero.of_iso
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Y (n + 0) (by omega))
            (((HomologicalComplex.eval MetrizableLCA.{0} (ComplexShape.up ℤ) 0).mapIso
              (((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso n).app
                (heartToBoundedComplex.obj Y))) ≪≫
              (singleZero.obj Y).shiftFunctorObjXIso n 0 (n + 0) (by omega))
        rw [hz0.eq_of_src (L₀.obj.d 0 1) 0, Limits.comp_zero] at hcomm
        have : Epi (T.K'.obj.d 0 1) := by
          have : Epi (hM.proj (-1)) :=
            QuillenExactCategory.epi_of_deflation (hM.deflation_proj (-1))
          have : Epi T.qB := SplitEpi.epi ⟨T.iB, T.iB_qB⟩
          have : Epi ((CochainComplex.mappingCone.inl
              ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)).v 0 (-1) (by omega)) := by
            have hsplit : SplitEpi ((CochainComplex.mappingCone.inl
                ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)).v 0 (-1) (by omega)) := by
              refine ⟨(CochainComplex.mappingCone.fst
                ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)).1.v (-1) 0 (by omega), ?_⟩
              have h1 := CochainComplex.mappingCone.id
                ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)
              have h1i := Cochain.congr_v h1 (-1) (-1) (add_zero (-1))
              have hz : IsZero ((singleZero.obj X).X (-1)) :=
                HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
              rw [Cochain.add_v,
                Cochain.comp_v _ _ (add_neg_cancel 1) (-1) 0 (-1) (by omega) (by omega),
                Cochain.comp_v _ _ (add_zero 0) (-1) (-1) (-1) (add_zero (-1)) (add_zero (-1)),
                Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
                hz.eq_of_src ((CochainComplex.mappingCone.inr _).f (-1)) 0,
                Limits.comp_zero, add_zero] at h1i
              exact h1i
            exact SplitEpi.epi hsplit
          have hprod : Epi (eqToHom (T.hX_le0 0 le_rfl).symm ≫ T.K'.obj.d 0 1 ≫ T.eX1.hom) := by
            rw [T.d01_eq]
            have h_pos : Epi ((CochainComplex.mappingCone.inl
                ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)).v 0 (-1) (by omega) ≫
                hM.proj (-1) ≫ T.qB) := epi_comp _ _
            refine ⟨fun g h hgh => ?_⟩
            rw [Preadditive.neg_comp, Preadditive.neg_comp, neg_inj] at hgh
            exact (cancel_epi _).1 hgh
          have hprod' : Epi (T.K'.obj.d 0 1 ≫ T.eX1.hom) :=
            epi_of_epi_fac (f := eqToHom (T.hX_le0 0 le_rfl).symm)
              (g := T.K'.obj.d 0 1 ≫ T.eX1.hom) rfl
          have hprod'' : Epi ((T.K'.obj.d 0 1 ≫ T.eX1.hom) ≫ T.eX1.inv) := epi_comp _ _
          simpa [Category.assoc] using hprod''
        rw [HomologicalComplex.zero_f, ← cancel_epi (T.K'.obj.d 0 1), Limits.comp_zero]
        exact hcomm.symm
      · exact (T.hX_ge2 i (by omega)).eq_of_src _ _
    · have hz : IsZero (L₀.obj.X i) := by
        exact IsZero.of_iso
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Y (n + i) hi)
          (((HomologicalComplex.eval MetrizableLCA.{0} (ComplexShape.up ℤ) i).mapIso
            (((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso n).app
              (heartToBoundedComplex.obj Y))) ≪≫
            (singleZero.obj Y).shiftFunctorObjXIso n i (n + i) (by omega))
      exact hz.eq_of_tgt _ _
  have htf_zero' : T.t ≫ f = 0 :=
    (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective htf_zero
  have : IsIso (MVerdierQ.map (MHomotopyQ.map T.t)) := T.ht_isIso
  have : IsIso (MVerdierQ.map (MHomotopyQ.map s)) :=
    Localization.inverts MVerdierQ MVerdierW _ hsW
  have hzero : φ ≫ hShiftIso.hom = 0 := by
    rw [← cancel_epi (MVerdierQ.map (MHomotopyQ.map s)), Limits.comp_zero, hsf,
      ← cancel_epi (MVerdierQ.map (MHomotopyQ.map T.t)), Limits.comp_zero,
      ← Functor.map_comp, ← Functor.map_comp, htf_zero', Functor.map_zero, Functor.map_zero]
  rw [← cancel_mono hShiftIso.hom, Limits.zero_comp]
  exact hzero

/-- `heartEmbedding` into `OrdinaryCategory` is faithful. -/
instance heartEmbedding_faithful : heartEmbedding.Faithful := by
  have : (heartEmbedding ⋙
      Infinity.ordinaryCategoryEquivHomotopyVerdierCategory.functor).Faithful :=
    Functor.Faithful.of_iso heartEmbeddingCompEquivIso.symm
  exact Functor.Faithful.of_comp heartEmbedding
    Infinity.ordinaryCategoryEquivHomotopyVerdierCategory.functor

/-- `heartEmbedding` into `OrdinaryCategory` is full. -/
instance heartEmbedding_full : heartEmbedding.Full := by
  have : (heartEmbedding ⋙
      Infinity.ordinaryCategoryEquivHomotopyVerdierCategory.functor).Full :=
    Functor.Full.of_iso heartEmbeddingCompEquivIso.symm
  exact Functor.Full.of_comp_faithful heartEmbedding
    Infinity.ordinaryCategoryEquivHomotopyVerdierCategory.functor

/-- Degree-0 additive isomorphism between `MetrizableLCA.yonedaExt X Y 0` and
`heartEmbeddingVerdier.obj X ⟶ heartEmbeddingVerdier.obj Y`. -/
def yonedaExtZeroAddEquivDerivedHom (X Y : MetrizableLCA.{0}) :
    MetrizableLCA.yonedaExt X Y 0 ≃+
      (heartEmbeddingVerdier.obj X ⟶ heartEmbeddingVerdier.obj Y) :=
  (MetrizableLCA.yonedaExtZeroAddEquivHom X Y).trans
    { toFun := fun f => heartEmbeddingVerdier.map f
      invFun := fun φ => heartEmbeddingVerdier.preimage φ
      left_inv := fun f => heartEmbeddingVerdier.preimage_map f
      right_inv := fun φ => heartEmbeddingVerdier.map_preimage φ
      map_add' := fun _ _ => heartEmbeddingVerdier.map_add }

/-- Degree-0 equivalence between `MetrizableLCA.yonedaExt X Y 0` and
`heartEmbedding.obj X ⟶ heartEmbedding.obj Y` in `OrdinaryCategory`. -/
def yonedaExtZeroEquivOrdinaryHom (X Y : MetrizableLCA.{0}) :
    MetrizableLCA.yonedaExt X Y 0 ≃
      (heartEmbedding.obj X ⟶ heartEmbedding.obj Y) :=
  (MetrizableLCA.yonedaExtZeroEquivHom X Y).trans
    { toFun := fun f => heartEmbedding.map f
      invFun := fun φ => heartEmbedding.preimage φ
      left_inv := fun f => heartEmbedding.preimage_map f
      right_inv := fun φ => heartEmbedding.map_preimage φ }

end HeartFullFaithfulAndNegVanishing

/-! ### Section 3: Distinguished triangles for Quillen conflations -/

section ShortExactTriangles

open Pretriangulated

/-- Canonical isomorphism identifying `(heartEmbeddingVerdier.obj X)⟦n⟧` with the image of
`(heartToBoundedComplex.obj X)⟦n⟧` in `HomotopyVerdierCategory`. -/
def heartShiftIso (X : MetrizableLCA.{0}) (n : ℤ) :
    (heartEmbeddingVerdier.obj X)⟦n⟧ ≅
      MVerdierQ.obj (MHomotopyQ.obj ((heartToBoundedComplex.obj X)⟦n⟧)) :=
  ((MVerdierQ.commShiftIso n).symm.app (heartToBoundedHomotopy.obj X)) ≪≫
    MVerdierQ.mapIso ((MHomotopyQ.commShiftIso n).symm.app (heartToBoundedComplex.obj X))

lemma heartShiftIso_inv_naturality {X Y : MetrizableLCA.{0}} (f : X ⟶ Y) (n : ℤ) :
    MVerdierQ.map (MHomotopyQ.map ((heartToBoundedComplex.map f)⟦n⟧')) ≫
      (heartShiftIso Y n).inv =
    (heartShiftIso X n).inv ≫ (heartEmbeddingVerdier.map f)⟦n⟧' := by
  dsimp [heartShiftIso, heartEmbeddingVerdier, heartToBoundedHomotopy]
  rw [← Category.assoc, ← MVerdierQ.map_comp]
  have h1 := ((MHomotopyQ.commShiftIso n).hom.naturality (heartToBoundedComplex.map f))
  dsimp at h1
  rw [h1, MVerdierQ.map_comp, Category.assoc]
  have h2 := ((MVerdierQ.commShiftIso n).hom.naturality
    (MHomotopyQ.map (heartToBoundedComplex.map f)))
  dsimp at h2
  rw [h2, Category.assoc]

/-- The mapping cone of `singleZero.map e.i` as a bounded cochain complex concentrated in degrees
`-1` and `0`. -/
def shortExactCone {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    MComplexCategory :=
  { obj := CochainComplex.mappingCone (singleZero.map e.i)
    property := by
      refine ⟨-1, 0, ?_, ?_⟩
      · rw [CochainComplex.isStrictlyGE_iff]
        intro i hi
        refine HomologicalComplex.homotopyCofiber.isZero_X (singleZero.map e.i) i
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)) (fun j hj => ?_)
        simp only [ComplexShape.up_Rel] at hj
        exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      · rw [CochainComplex.isStrictlyLE_iff]
        intro i hi
        refine HomologicalComplex.homotopyCofiber.isZero_X (singleZero.map e.i) i
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)) (fun j hj => ?_)
        simp only [ComplexShape.up_Rel] at hj
        exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega) }

/-- The canonical projection `shortExactCone e ⟶ heartToBoundedComplex.obj X` induced by `e.p`
in degree `0`. -/
def shortExactConeProj {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    shortExactCone e ⟶ heartToBoundedComplex.obj X :=
  ObjectProperty.homMk
    { f := fun i =>
        if hi : i = 0 then
          (CochainComplex.mappingCone.snd (singleZero.map e.i)).v i i (add_zero i) ≫
            (singleZero.map e.p).f i
        else 0
      comm' := fun i j hij => by
        simp only [ComplexShape.up_Rel] at hij
        by_cases hj : j = 0
        · subst hj
          have hi : i = -1 := by omega
          subst hi
          simp only [↓reduceDIte, show (-1 : ℤ) ≠ 0 by omega, Limits.zero_comp]
          dsimp only [shortExactCone]
          rw [← Category.assoc,
            CochainComplex.mappingCone.d_snd_v (singleZero.map e.i) (-1) 0 (by omega),
            Preadditive.add_comp, Category.assoc, Category.assoc]
          have hz : IsZero ((singleZero.obj e.middle).X (-1)) :=
            HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
          rw [hz.eq_of_src ((singleZero.obj e.middle).d (-1) 0) 0, Limits.zero_comp,
            Limits.comp_zero, add_zero]
          have hzero : (singleZero.map e.i).f 0 ≫ (singleZero.map e.p).f 0 = 0 := by
            rw [← HomologicalComplex.comp_f, ← Functor.map_comp, e.zero, Functor.map_zero,
              HomologicalComplex.zero_f]
          rw [hzero, Limits.comp_zero]
        · simp only [hj, ↓reduceDIte, Limits.comp_zero]
          exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _ }

/-- The projection `shortExactConeProj e` has cycle-object acyclic mapping cone and hence lies
in `MVerdierW`. -/
theorem shortExactConeProj_weakEquiv {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    MVerdierW (MHomotopyQ.map (shortExactConeProj e)) := by
  rw [mVerdierW_homotopyQ_map_iff]
  let i' : singleZero.obj Y ⟶ singleZero.obj e.middle := singleZero.map e.i
  let C : CochainComplex MetrizableLCA.{0} ℤ := CochainComplex.mappingCone i'
  let q : C ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map
    (shortExactConeProj e)
  let M : CochainComplex MetrizableLCA.{0} ℤ := CochainComplex.mappingCone q
  have hC_zero : ∀ k : ℤ, k ≠ -1 → k ≠ 0 → IsZero (C.X k) := fun k hk1 hk0 => by
    refine HomologicalComplex.homotopyCofiber.isZero_X i' k
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk0) (fun j hj => ?_)
    simp only [ComplexShape.up_Rel] at hj
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  have hM_zero : ∀ k : ℤ, k ≠ -2 → k ≠ -1 → k ≠ 0 → IsZero (M.X k) := fun k hk2 hk1 hk0 => by
    refine HomologicalComplex.homotopyCofiber.isZero_X q k
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk0) (fun j hj => ?_)
    simp only [ComplexShape.up_Rel] at hj
    exact hC_zero j (by omega) (by omega)
  let eY : Y ≅ (singleZero.obj Y).X 0 := (singleObjXSelf (ComplexShape.up ℤ) 0 Y).symm
  let eMid : e.middle ≅ (singleZero.obj e.middle).X 0 :=
    (singleObjXSelf (ComplexShape.up ℤ) 0 e.middle).symm
  let eX : X ≅ (singleZero.obj X).X 0 := (singleObjXSelf (ComplexShape.up ℤ) 0 X).symm
  let eM_neg2 : Y ≅ M.X (-2) :=
    { hom := eY.hom ≫ (CochainComplex.mappingCone.inl i').v 0 (-1) (by omega) ≫
        (CochainComplex.mappingCone.inl q).v (-1) (-2) (by omega)
      inv := (CochainComplex.mappingCone.fst q).1.v (-2) (-1) (by omega) ≫
        (CochainComplex.mappingCone.fst i').1.v (-1) 0 (by omega) ≫ eY.inv
      hom_inv_id := by
        simp only [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc, Iso.hom_inv_id]
      inv_hom_id := by
        have h1 := Cochain.congr_v (CochainComplex.mappingCone.id q) (-2) (-2) (add_zero (-2))
        have h2 := Cochain.congr_v (CochainComplex.mappingCone.id i') (-1) (-1) (add_zero (-1))
        have hzX : IsZero ((singleZero.obj X).X (-2)) :=
          HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
        have hzM : IsZero ((singleZero.obj e.middle).X (-1)) :=
          HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) (-2) (-1) (-2) (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) (-2) (-2) (-2) (add_zero (-2)) (add_zero (-2)),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzX.eq_of_src ((CochainComplex.mappingCone.inr q).f (-2)) 0,
          Limits.comp_zero, add_zero] at h1
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) (-1) 0 (-1) (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) (-1) (-1) (-1) (add_zero (-1)) (add_zero (-1)),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzM.eq_of_src ((CochainComplex.mappingCone.inr i').f (-1)) 0,
          Limits.comp_zero, add_zero] at h2
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc ((CochainComplex.mappingCone.fst i').1.v (-1) 0 _), h2,
          Category.id_comp]
        exact h1 }
  let eM_neg1 : e.middle ≅ M.X (-1) :=
    { hom := eMid.hom ≫ (CochainComplex.mappingCone.inr i').f 0 ≫
        (CochainComplex.mappingCone.inl q).v 0 (-1) (by omega)
      inv := (CochainComplex.mappingCone.fst q).1.v (-1) 0 (by omega) ≫
        (CochainComplex.mappingCone.snd i').v 0 0 (add_zero 0) ≫ eMid.inv
      hom_inv_id := by
        simp only [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc,
          CochainComplex.mappingCone.inr_f_snd_v_assoc, Iso.hom_inv_id]
      inv_hom_id := by
        have h1 := Cochain.congr_v (CochainComplex.mappingCone.id q) (-1) (-1) (add_zero (-1))
        have h2 := Cochain.congr_v (CochainComplex.mappingCone.id i') 0 0 (add_zero 0)
        have hzX : IsZero ((singleZero.obj X).X (-1)) :=
          HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
        have hzY : IsZero ((singleZero.obj Y).X 1) :=
          HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) (-1) 0 (-1) (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) (-1) (-1) (-1) (add_zero (-1)) (add_zero (-1)),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzX.eq_of_src ((CochainComplex.mappingCone.inr q).f (-1)) 0,
          Limits.comp_zero, add_zero] at h1
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) 0 1 0 (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) 0 0 0 (add_zero 0) (add_zero 0),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzY.eq_of_src ((CochainComplex.mappingCone.inl i').v 1 0 (by omega)) 0,
          Limits.comp_zero, zero_add] at h2
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc ((CochainComplex.mappingCone.snd i').v 0 0 _), h2, Category.id_comp]
        exact h1 }
  let eM_0 : X ≅ M.X 0 :=
    { hom := eX.hom ≫ (CochainComplex.mappingCone.inr q).f 0
      inv := (CochainComplex.mappingCone.snd q).v 0 0 (add_zero 0) ≫ eX.inv
      hom_inv_id := by
        simp only [Category.assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc, Iso.hom_inv_id]
      inv_hom_id := by
        have h1 := Cochain.congr_v (CochainComplex.mappingCone.id q) 0 0 (add_zero 0)
        have hzC : IsZero (C.X 1) := hC_zero 1 (by omega) (by omega)
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) 0 1 0 (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) 0 0 0 (add_zero 0) (add_zero 0),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzC.eq_of_src ((CochainComplex.mappingCone.inl q).v 1 0 (by omega)) 0,
          Limits.comp_zero, zero_add] at h1
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact h1 }
  have hd_neg2 : eM_neg2.inv ≫ (-e.i) ≫ eM_neg1.hom = M.d (-2) (-1) := by
    suffices h : eM_neg2.hom ≫ M.d (-2) (-1) ≫ eM_neg1.inv = -e.i by
      rw [← h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp only [eM_neg2, eM_neg1, M]
    simp only [Category.assoc]
    rw [← Category.assoc ((CochainComplex.mappingCone q).d (-2) (-1)),
      CochainComplex.mappingCone.d_fst_v q (-2) (-1) 0 (by omega) (by omega)]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
      CochainComplex.mappingCone.inl_v_fst_v_assoc]
    rw [← Category.assoc (C.d (-1) 0),
      CochainComplex.mappingCone.d_snd_v i' (-1) 0 (by omega)]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      CochainComplex.mappingCone.inl_v_fst_v_assoc,
      CochainComplex.mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, add_zero]
    have hi0' : eY.hom ≫ i'.f 0 ≫ eMid.inv = e.i := by
      simp [i', eY, eMid, singleZero, HomologicalComplex.single_map_f_self]
    rw [hi0']
  have hd_neg1 : eM_neg1.inv ≫ e.p ≫ eM_0.hom = M.d (-1) 0 := by
    suffices h : eM_neg1.hom ≫ M.d (-1) 0 ≫ eM_0.inv = e.p by
      rw [← h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp only [eM_neg1, eM_0, M]
    simp only [Category.assoc]
    rw [← Category.assoc ((CochainComplex.mappingCone q).d (-1) 0),
      CochainComplex.mappingCone.d_snd_v q (-1) 0 (by omega)]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      CochainComplex.mappingCone.inl_v_fst_v_assoc,
      CochainComplex.mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, add_zero]
    have hq0 : q.f 0 = (CochainComplex.mappingCone.snd i').v 0 0 (add_zero 0) ≫
        (singleZero.map e.p).f 0 := by
      dsimp only [q, shortExactConeProj, i']
      simp
    rw [hq0, Category.assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc]
    have hp0 : eMid.hom ≫ (singleZero.map e.p).f 0 ≫ eX.inv = e.p := by
      simp [eMid, eX, singleZero, HomologicalComplex.single_map_f_self]
    exact hp0
  refine ⟨{
    Z := fun k => if k = -1 then Y else if k = 0 then X else 0
    incl := fun k =>
      if hk1 : k = -1 then
        eqToHom (by simp [hk1]) ≫ (-e.i) ≫ eM_neg1.hom ≫ eqToHom (by subst hk1; rfl)
      else if hk0 : k = 0 then eqToHom (by simp [hk0]) ≫ eM_0.hom ≫ eqToHom (by subst hk0; rfl)
      else 0
    proj := fun k =>
      if hk2 : k = -2 then eqToHom (by subst hk2; rfl) ≫ eM_neg2.inv ≫ eqToHom (by simp [hk2])
      else if hk1 : k = -1 then eqToHom (by subst hk1; rfl) ≫ eM_neg1.inv ≫ e.p ≫
        eqToHom (by simp [hk1])
      else 0
    zero := fun k => by
      by_cases hk1 : k = -1
      · subst hk1
        simp only [↓reduceDIte, show (-1 : ℤ) ≠ -2 by omega, Category.assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc, Preadditive.neg_comp,
          e.zero, neg_zero]
      · by_cases hk0 : k = 0
        · subst hk0
          simp
        · simp [hk1, hk0]
    conflation := fun k => by
      by_cases hk2 : k = -2
      · subst hk2
        apply QuillenExactCategory.split_conflation
        refine
          { r := 0
            s := eqToHom (by simp) ≫ eM_neg2.hom
            f_r := by
              have : IsZero (if (-2 : ℤ) = -1 then Y else if (-2 : ℤ) = 0 then X else 0) := by
                simp [Limits.isZero_zero]
              exact this.eq_of_src _ _
            s_g := by simp
            id := by simp }
      · by_cases hk1 : k = -1
        · subst hk1
          let sc_target : ShortComplex MetrizableLCA.{0} :=
            ShortComplex.mk
              (eqToHom (show (if (-1 : ℤ) = -1 then Y else if (-1 : ℤ) = 0 then X else 0) = Y by
                simp) ≫ (-e.i) ≫ eM_neg1.hom)
              (eM_neg1.inv ≫ e.p ≫
                eqToHom (show X = (if (-1 : ℤ) + 1 = -1 then Y else
                  if (-1 : ℤ) + 1 = 0 then X else 0) by simp))
              (by
                simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.neg_comp]
                rw [← Category.assoc e.i, e.zero, Limits.zero_comp, neg_zero, Limits.comp_zero])
          have hSC : e.shortComplex ≅ sc_target :=
            ShortComplex.isoMk
              ({ hom := (-𝟙 Y) ≫ eqToHom (show Y =
                    (if (-1 : ℤ) = -1 then Y else if (-1 : ℤ) = 0 then X else 0) by simp)
                 inv := eqToHom (show (if (-1 : ℤ) = -1 then Y else if (-1 : ℤ) = 0 then X else 0)
                    = Y by simp) ≫ (-𝟙 Y)
                 hom_inv_id := by dsimp [ShortExactExtension.shortComplex]; simp
                 inv_hom_id := by dsimp [sc_target]; simp })
              eM_neg1
              (eqToIso (show X = (if (-1 : ℤ) + 1 = -1 then Y else
                if (-1 : ℤ) + 1 = 0 then X else 0) by simp))
              (by dsimp [ShortExactExtension.shortComplex, sc_target]; simp)
              (by dsimp [ShortExactExtension.shortComplex, sc_target]; simp)
          simpa [sc_target] using QuillenExactCategory.conflation_iso_transport hSC e.conflation
        · by_cases hk0 : k = 0
          · subst hk0
            apply QuillenExactCategory.split_conflation
            refine
              { r := eM_0.inv ≫ eqToHom (by simp)
                s := 0
                f_r := by simp
                s_g := by
                  have : IsZero (if (0 : ℤ) + 1 = -1 then Y else
                      if (0 : ℤ) + 1 = 0 then X else 0) := by
                    simp [Limits.isZero_zero]
                  exact this.eq_of_src _ _
                id := by simp }
          · apply QuillenExactCategory.split_conflation
            have hzM : IsZero (M.X k) := hM_zero k hk2 hk1 hk0
            refine
              { r := 0
                s := 0
                f_r := by
                  have : IsZero (if k = -1 then Y else if k = 0 then X else 0) := by
                    simp [hk1, hk0, Limits.isZero_zero]
                  exact this.eq_of_src _ _
                s_g := by
                  have : IsZero (if k + 1 = -1 then Y else if k + 1 = 0 then X else 0) := by
                    simp [show k + 1 ≠ -1 by omega, show k + 1 ≠ 0 by omega, Limits.isZero_zero]
                  exact this.eq_of_src _ _
                id := hzM.eq_of_src _ _ }
    d_eq := fun k => by
      by_cases hk2 : k = -2
      · subst hk2
        simp only [↓reduceDIte, show (-2 : ℤ) + 1 = -1 by omega,
          eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hd_neg2
      · by_cases hk1 : k = -1
        · subst hk1
          simp only [↓reduceDIte, show (-1 : ℤ) ≠ -2 by omega, show (-1 : ℤ) + 1 = 0 by omega,
            show (0 : ℤ) ≠ -1 by omega, Category.assoc, eqToHom_refl, Category.id_comp,
            Category.comp_id]
          exact hd_neg1
        · simp only [hk2, hk1, ↓reduceDIte, Limits.zero_comp]
          by_cases hk0 : k = 0
          · subst hk0
            exact (hM_zero 1 (by omega) (by omega) (by omega)).eq_of_tgt _ _
          · exact (hM_zero k hk2 hk1 hk0).eq_of_src _ _ }⟩

/-- `MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e))` is an isomorphism in
`HomotopyVerdierCategory`. -/
instance shortExactConeProj_isIso {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    IsIso (MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e))) :=
  Localization.inverts MVerdierQ MVerdierW _ (shortExactConeProj_weakEquiv e)

/-- The canonical connecting chain map `shortExactCone e ⟶ (heartToBoundedComplex.obj Y)⟦1⟧`
from `CochainComplex.mappingCone.triangle`. -/
def shortExactConeDelta {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    shortExactCone e ⟶ (heartToBoundedComplex.obj Y)⟦(1 : ℤ)⟧ :=
  ObjectProperty.homMk
    ((CochainComplex.mappingCone.triangle (singleZero.map e.i)).mor₃ ≫
      (((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).inv.app
        (heartToBoundedComplex.obj Y)))

/-- The canonical connecting morphism `X[0] ⟶ Y[1]` in `HomotopyVerdierCategory` attached to a
one-fold Quillen conflation `e : 0 ⟶ Y ⟶ E ⟶ X ⟶ 0`. -/
def shortExactConnecting {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦(1 : ℤ)⟧ :=
  inv (MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e))) ≫
    MVerdierQ.map (MHomotopyQ.map (shortExactConeDelta e)) ≫
    (heartShiftIso Y 1).inv

/-- The triangle `Y[0] ⟶ E[0] ⟶ X[0] ⟶ Y[1]` in `HomotopyVerdierCategory` attached to a
Quillen conflation `e`. -/
def shortExactTriangle {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    Triangle MVerdierCategory :=
  Triangle.mk (heartEmbeddingVerdier.map e.i) (heartEmbeddingVerdier.map e.p)
    (shortExactConnecting e)

/-- Every Quillen conflation `0 ⟶ Y ⟶ E ⟶ X ⟶ 0` induces a distinguished triangle
`Y[0] ⟶ E[0] ⟶ X[0] ⟶ Y[1]` in `HomotopyVerdierCategory`. -/
theorem shortExactTriangle_distinguished {X Y : MetrizableLCA.{0}} (e : ShortExactExtension X Y) :
    shortExactTriangle e ∈ distTriang MVerdierCategory := by
  let inrM : heartToBoundedComplex.obj e.middle ⟶ shortExactCone e :=
    ObjectProperty.homMk (CochainComplex.mappingCone.inr (singleZero.map e.i))
  let T_K : Triangle MHomotopyCategory :=
    Triangle.mk
      (MHomotopyQ.map (heartToBoundedComplex.map e.i))
      (MHomotopyQ.map inrM)
      (MHomotopyQ.map (shortExactConeDelta e) ≫
        ((MHomotopyQ.commShiftIso (1 : ℤ)).hom.app (heartToBoundedComplex.obj Y)))
  have hT_K : T_K ∈ distTriang MHomotopyCategory := by
    change (BoundedHomotopyCategory.ι MetrizableLCA.{0}).mapTriangle.obj T_K ∈
      distTriang (HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ))
    refine isomorphic_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished (singleZero.map e.i)) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [T_K, heartToBoundedComplex, MHomotopyQ])
      (by simp [T_K, inrM, MHomotopyQ]) ?_
    dsimp [T_K, shortExactConeDelta, CochainComplex.mappingCone.triangleh, MHomotopyQ]
    simp only [Functor.map_comp, Category.assoc, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]
    congr 1
    have hnat :
        ((Functor.commShiftIso (BoundedComplexCategory.homotopyQuotientBounded MetrizableLCA.{0})
          (1 : ℤ)).hom.app (heartToBoundedComplex.obj Y)).hom ≫
        (Functor.commShiftIso (BoundedHomotopyCategory.ι MetrizableLCA.{0}) (1 : ℤ)).hom.app
          ((BoundedComplexCategory.homotopyQuotientBounded MetrizableLCA.{0}).obj
            (heartToBoundedComplex.obj Y)) =
        (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map
          ((Functor.commShiftIso (BoundedComplexCategory.ι MetrizableLCA.{0}) (1 : ℤ)).hom.app
            (heartToBoundedComplex.obj Y)) ≫
        (Functor.commShiftIso (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ))
          (1 : ℤ)).hom.app (singleZero.obj Y) := by
      have hcomm := NatTrans.shift_app_comm
        ((boundedHomotopyObject MetrizableLCA.{0}).liftCompιIso
          (BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0})
          (fun K => boundedHomotopyObject_quotient_obj MetrizableLCA.{0} K.2)).hom
        (1 : ℤ) (heartToBoundedComplex.obj Y)
      rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hcomm
      simpa [ObjectProperty.liftCompιIso, BoundedComplexCategory.homotopyQuotientBounded,
        BoundedComplexCategory.homotopyQuotient, BoundedHomotopyCategory.ι,
        heartToBoundedComplex] using hcomm
    rw [hnat, ← Category.assoc, ← Functor.map_comp]
    have hid :
        ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).inv.app
          (heartToBoundedComplex.obj Y) ≫
        ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).hom.app
          (heartToBoundedComplex.obj Y) =
        𝟙 (((BoundedComplexCategory.ι MetrizableLCA.{0}) ⋙
          shiftFunctor (CochainComplex MetrizableLCA.{0} ℤ) (1 : ℤ)).obj
            (heartToBoundedComplex.obj Y)) :=
      Iso.inv_hom_id_app ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ))
        (heartToBoundedComplex.obj Y)
    rw [hid]
    change (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map
      (𝟙 (singleZero.obj Y⟦(1 : ℤ)⟧)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hMV : MVerdierQ.mapTriangle.obj T_K ∈ distTriang MVerdierCategory :=
    MVerdierQ.map_distinguished T_K hT_K
  refine isomorphic_distinguished _ hMV _ ?_
  let eProj : MVerdierQ.obj (MHomotopyQ.obj (shortExactCone e)) ≅
      heartEmbeddingVerdier.obj X :=
    asIso (MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e)))
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) eProj.symm (by simp [T_K, shortExactTriangle,
    heartEmbeddingVerdier, heartToBoundedHomotopy]) ?_ ?_
  · change MVerdierQ.map (MHomotopyQ.map (heartToBoundedComplex.map e.p)) ≫
        inv (MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e))) =
      𝟙 _ ≫ MVerdierQ.map (MHomotopyQ.map inrM)
    rw [Category.id_comp, ← cancel_mono (MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e))),
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← MVerdierQ.map_comp,
      ← MHomotopyQ.map_comp]
    congr 2
    apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
    apply HomologicalComplex.hom_ext
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [inrM, shortExactConeProj, CochainComplex.mappingCone.inr_f_snd_v_assoc,
        heartToBoundedComplex]
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_tgt _ _
  · dsimp [T_K, shortExactTriangle, shortExactConnecting, eProj, heartShiftIso,
      heartEmbeddingVerdier, heartToBoundedHomotopy]
    simp [Category.assoc]

/-- Naturality of `shortExactConnecting` under any morphism of one-fold extensions. -/
theorem shortExactConnecting_natural {X X' Y Y' : MetrizableLCA.{0}}
    {e : ShortExactExtension X Y} {e' : ShortExactExtension X' Y'}
    (α : X ⟶ X') (β : Y ⟶ Y') (γ : e.middle ⟶ e'.middle)
    (hi : e.i ≫ γ = β ≫ e'.i) (hp : γ ≫ e'.p = e.p ≫ α) :
    shortExactConnecting e ≫ (heartEmbeddingVerdier.map β)⟦(1 : ℤ)⟧' =
      heartEmbeddingVerdier.map α ≫ shortExactConnecting e' := by
  have hcomm : singleZero.map e.i ≫ singleZero.map γ =
      singleZero.map β ≫ singleZero.map e'.i := by
    rw [← Functor.map_comp, ← Functor.map_comp, hi]
  let mCone : shortExactCone e ⟶ shortExactCone e' :=
    ObjectProperty.homMk
      (CochainComplex.mappingCone.map (singleZero.map e.i) (singleZero.map e'.i)
        (singleZero.map β) (singleZero.map γ) hcomm)
  have hProj : mCone ≫ shortExactConeProj e' =
      shortExactConeProj e ≫ heartToBoundedComplex.map α := by
    apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
    apply HomologicalComplex.hom_ext
    intro k
    by_cases hk : k = 0
    · subst hk
      apply CochainComplex.mappingCone.ext_from (singleZero.map e.i) 1 0 (by omega)
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega : (1 : ℤ) ≠ 0)).eq_of_src
          _ _
      · change (CochainComplex.mappingCone.inr (singleZero.map e.i)).f 0 ≫
            (CochainComplex.mappingCone.map (singleZero.map e.i) (singleZero.map e'.i)
              (singleZero.map β) (singleZero.map γ) hcomm).f 0 ≫
            ((CochainComplex.mappingCone.snd (singleZero.map e'.i)).v 0 0 (add_zero 0) ≫
              (singleZero.map e'.p).f 0) =
          (CochainComplex.mappingCone.inr (singleZero.map e.i)).f 0 ≫
            ((CochainComplex.mappingCone.snd (singleZero.map e.i)).v 0 0 (add_zero 0) ≫
              (singleZero.map e.p).f 0) ≫ (singleZero.map α).f 0
        have hinr : (CochainComplex.mappingCone.inr (singleZero.map e.i)).f 0 ≫
            (CochainComplex.mappingCone.map (singleZero.map e.i) (singleZero.map e'.i)
              (singleZero.map β) (singleZero.map γ) hcomm).f 0 =
            (singleZero.map γ).f 0 ≫
              (CochainComplex.mappingCone.inr (singleZero.map e'.i)).f 0 := by
          have h2 := congrArg (fun u => u.f 0)
            (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂ (Homotopy.ofEq hcomm))
          simpa [CochainComplex.mappingCone.map_eq_mapOfHomotopy] using h2
        rw [← Category.assoc, hinr, Category.assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc,
          ← Category.assoc ((CochainComplex.mappingCone.inr _).f 0),
          CochainComplex.mappingCone.inr_f_snd_v_assoc,
          ← HomologicalComplex.comp_f, ← Functor.map_comp, hp, Functor.map_comp,
          HomologicalComplex.comp_f]
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_tgt _ _
  have hDelta : mCone ≫ shortExactConeDelta e' =
      shortExactConeDelta e ≫ (heartToBoundedComplex.map β)⟦(1 : ℤ)⟧' := by
    apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
    have h3 :
        CochainComplex.mappingCone.map (singleZero.map e.i) (singleZero.map e'.i)
          (singleZero.map β) (singleZero.map γ) hcomm ≫
          (CochainComplex.mappingCone.triangle (singleZero.map e'.i)).mor₃ =
        (CochainComplex.mappingCone.triangle (singleZero.map e.i)).mor₃ ≫
          (singleZero.map β)⟦(1 : ℤ)⟧' := by
      rw [CochainComplex.mappingCone.map_eq_mapOfHomotopy,
        CochainComplex.mappingCone.triangleMapOfHomotopy_comm₃]
    dsimp [mCone, shortExactConeDelta]
    rw [← Category.assoc, h3, Category.assoc]
    have hnat :
        (singleZero.map β)⟦(1 : ℤ)⟧' ≫
          ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).inv.app
            (heartToBoundedComplex.obj Y') =
        ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).inv.app
          (heartToBoundedComplex.obj Y) ≫
          (BoundedComplexCategory.ι MetrizableLCA.{0}).map
            ((heartToBoundedComplex.map β)⟦(1 : ℤ)⟧') :=
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).inv.naturality
        (heartToBoundedComplex.map β)
    rw [hnat, Category.assoc]
    rfl
  dsimp only [shortExactConnecting]
  rw [Category.assoc, Category.assoc, ← heartShiftIso_inv_naturality β 1,
    ← Category.assoc (MVerdierQ.map (MHomotopyQ.map (shortExactConeDelta e))),
    ← MVerdierQ.map_comp, ← MHomotopyQ.map_comp, ← hDelta,
    MHomotopyQ.map_comp, MVerdierQ.map_comp, Category.assoc]
  rw [← cancel_epi (MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e))),
    IsIso.hom_inv_id_assoc]
  have hProjV : MVerdierQ.map (MHomotopyQ.map mCone) ≫
      MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e')) =
    MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e)) ≫
      heartEmbeddingVerdier.map α := by
    dsimp only [heartEmbeddingVerdier, heartToBoundedHomotopy, Functor.comp_map]
    rw [← MVerdierQ.map_comp, ← MHomotopyQ.map_comp, hProj, MHomotopyQ.map_comp,
      MVerdierQ.map_comp]
  rw [← Category.assoc (MVerdierQ.map (MHomotopyQ.map (shortExactConeProj e))),
    ← hProjV, Category.assoc, IsIso.hom_inv_id_assoc]

/-- Any split one-fold extension has zero connecting morphism. -/
theorem shortExactConnecting_eq_zero_of_splitting {X Y : MetrizableLCA.{0}}
    (e : ShortExactExtension X Y) (s : e.shortComplex.Splitting) :
    shortExactConnecting e = 0 := by
  have hcomp : heartEmbeddingVerdier.map e.p ≫ shortExactConnecting e = 0 :=
    comp_distTriang_mor_zero₂₃ (shortExactTriangle e) (shortExactTriangle_distinguished e)
  let sec : X ⟶ e.middle := s.s
  have hsec : sec ≫ e.p = 𝟙 X := s.s_g
  calc
    shortExactConnecting e
        = 𝟙 (heartEmbeddingVerdier.obj X) ≫ shortExactConnecting e := (Category.id_comp _).symm
    _ = heartEmbeddingVerdier.map (sec ≫ e.p) ≫ shortExactConnecting e := by
        rw [hsec, CategoryTheory.Functor.map_id]
    _ = heartEmbeddingVerdier.map sec ≫ (heartEmbeddingVerdier.map e.p ≫
        shortExactConnecting e) := by rw [Functor.map_comp, Category.assoc]
    _ = 0 := by rw [hcomp, Limits.comp_zero]

/-- Additivity of `shortExactConnecting` on Baer sums of one-fold extensions. -/
theorem shortExactConnecting_baerSum {X Y : MetrizableLCA.{0}}
    [HasBinaryBiproduct X X] [HasBinaryBiproduct Y Y]
    {e₁ e₂ sum : ShortExactExtension X Y}
    (h : ShortExactExtension.BaerSumData e₁ e₂ sum) :
    shortExactConnecting sum = shortExactConnecting e₁ + shortExactConnecting e₂ := by
  have h_sum : shortExactConnecting h.pushoutExtension = shortExactConnecting sum := by
    have h1 := shortExactConnecting_natural (𝟙 X) (𝟙 Y) h.sumIso.middleIso.hom
      (by simpa using h.sumIso.i_hom) (by simpa using h.sumIso.hom_p)
    simpa using h1
  have h_push : shortExactConnecting h.pullbackExtension ≫
      (heartEmbeddingVerdier.map (biprod.desc (𝟙 Y) (𝟙 Y)))⟦(1 : ℤ)⟧' =
      shortExactConnecting h.pushoutExtension := by
    have h1 := shortExactConnecting_natural (𝟙 X) (biprod.desc (𝟙 Y) (𝟙 Y)) h.pushoutMap
      h.pushout_i.symm (by simpa using h.pushout_p)
    simpa using h1
  have h_pull : shortExactConnecting h.pullbackExtension =
      heartEmbeddingVerdier.map (biprod.lift (𝟙 X) (𝟙 X)) ≫
        shortExactConnecting h.productExtension := by
    have h1 := shortExactConnecting_natural (biprod.lift (𝟙 X) (𝟙 X)) (𝟙 (Y ⊞ Y)) h.pullbackMap
      (by simpa using h.pullback_i) h.pullback_p
    simpa using h1
  have h_fst : shortExactConnecting h.productExtension ≫
      (heartEmbeddingVerdier.map (biprod.fst : Y ⊞ Y ⟶ Y))⟦(1 : ℤ)⟧' =
      heartEmbeddingVerdier.map (biprod.fst : X ⊞ X ⟶ X) ≫ shortExactConnecting e₁ :=
    shortExactConnecting_natural biprod.fst biprod.fst h.productFst
      h.product_i_fst h.product_p_fst
  have h_snd : shortExactConnecting h.productExtension ≫
      (heartEmbeddingVerdier.map (biprod.snd : Y ⊞ Y ⟶ Y))⟦(1 : ℤ)⟧' =
      heartEmbeddingVerdier.map (biprod.snd : X ⊞ X ⟶ X) ≫ shortExactConnecting e₂ :=
    shortExactConnecting_natural biprod.snd biprod.snd h.productSnd
      h.product_i_snd h.product_p_snd
  have hdesc : (biprod.desc (𝟙 Y) (𝟙 Y) : Y ⊞ Y ⟶ Y) = biprod.fst + biprod.snd := by
    apply biprod.hom_ext' <;> simp
  have hshiftAdd : (shiftFunctor MVerdierCategory (1 : ℤ)).Additive :=
    BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage.suspensionAdditive
  rw [← h_sum, ← h_push, h_pull, Category.assoc, hdesc, heartEmbeddingVerdier.map_add,
    hshiftAdd.map_add, Preadditive.comp_add, h_fst, h_snd, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc, ← heartEmbeddingVerdier.map_comp,
    ← heartEmbeddingVerdier.map_comp]
  simp

end ShortExactTriangles

section YonedaExtComparison

open Triangulated Pretriangulated

private lemma shiftFunctorZero_inv_shift_comp_add'_inv
    (A : MVerdierCategory) :
    ((shiftFunctorZero MVerdierCategory ℤ).inv.app A)⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' MVerdierCategory (0 : ℤ) (1 : ℤ) (1 : ℤ) (zero_add 1)).inv.app A =
    𝟙 (A⟦(1 : ℤ)⟧) := by
  change ((shiftFunctorZero MVerdierCategory ℤ).inv.app A)⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' MVerdierCategory (0 : ℤ) (1 : ℤ) (0 + 1) rfl).inv.app A =
    𝟙 (A⟦(1 : ℤ)⟧)
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  rw [← cancel_mono ((shiftFunctorAdd MVerdierCategory (0 : ℤ) (1 : ℤ)).hom.app A),
    Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, shiftFunctorAdd_zero_add_hom_app]
  simp

private lemma shiftFunctorAdd'_assoc_inv_app_comm
    (A : MVerdierCategory) (a b c ab bc abc : ℤ)
    (hab : a + b = ab) (hbc : b + c = bc) (habc : a + bc = abc) (habc' : ab + c = abc) :
    ((shiftFunctorAdd' MVerdierCategory a b ab hab).inv.app A)⟦c⟧' ≫
      (shiftFunctorAdd' MVerdierCategory ab c abc habc').inv.app A =
    (shiftFunctorAdd' MVerdierCategory b c bc hbc).inv.app (A⟦a⟧) ≫
      (shiftFunctorAdd' MVerdierCategory a bc abc habc).inv.app A := by
  rw [← cancel_mono ((shiftFunctorAdd' MVerdierCategory a bc abc habc).hom.app A),
    ← cancel_mono ((shiftFunctorAdd' MVerdierCategory b c bc hbc).hom.app (A⟦a⟧))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  have hhom := shiftFunctorAdd'_assoc_hom_app (C := MVerdierCategory) a b c ab bc abc
    hab hbc (by omega) A
  rw [← hhom, ← Category.assoc ((shiftFunctorAdd' MVerdierCategory ab c abc habc').inv.app A),
    Iso.inv_hom_id_app, Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id]
  dsimp only [Functor.comp_obj]
  simp only [Category.id_comp, Iso.inv_hom_id_app]
  rfl

/-- Send a raw `n`-fold Yoneda extension `a : YonedaExtension X Y n` to a morphism
`X[0] ⟶ Y[n]` in `HomotopyVerdierCategory` by composing the connecting morphisms of its
constituent short exact sequences. -/
noncomputable def yonedaExtensionToDerivedHom :
    {X Y : MetrizableLCA.{0}} → {n : ℕ} → YonedaExtension X Y n →
      (heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦(n : ℤ)⟧)
  | _, Y, 0, YonedaExtension.ofHom f =>
      heartEmbeddingVerdier.map f ≫
        (shiftFunctorZero MVerdierCategory ℤ).inv.app (heartEmbeddingVerdier.obj Y)
  | _, Y, n + 1, YonedaExtension.cons e tail =>
      shortExactConnecting e ≫
        (yonedaExtensionToDerivedHom tail)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' MVerdierCategory (n : ℤ) (1 : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)).inv.app
          (heartEmbeddingVerdier.obj Y)

@[simp]
theorem yonedaExtensionToDerivedHom_ofHom {X Y : MetrizableLCA.{0}} (f : X ⟶ Y) :
    yonedaExtensionToDerivedHom (YonedaExtension.ofHom f) =
      heartEmbeddingVerdier.map f ≫
        (shiftFunctorZero MVerdierCategory ℤ).inv.app (heartEmbeddingVerdier.obj Y) :=
  rfl

@[simp]
theorem yonedaExtensionToDerivedHom_cons {X Y Z : MetrizableLCA.{0}} {n : ℕ}
    (e : ShortExactExtension X Z) (tail : YonedaExtension Z Y n) :
    yonedaExtensionToDerivedHom (YonedaExtension.cons e tail) =
      shortExactConnecting e ≫
        (yonedaExtensionToDerivedHom tail)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' MVerdierCategory (n : ℤ) (1 : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)).inv.app
          (heartEmbeddingVerdier.obj Y) :=
  rfl

@[simp]
theorem yonedaExtensionToDerivedHom_toYonedaExtension {X Y : MetrizableLCA.{0}}
    (e : ShortExactExtension X Y) :
    yonedaExtensionToDerivedHom e.toYonedaExtension = shortExactConnecting e := by
  simp only [ShortExactExtension.toYonedaExtension, yonedaExtensionToDerivedHom_cons,
    yonedaExtensionToDerivedHom_ofHom, heartEmbeddingVerdier.map_id, Category.id_comp]
  change shortExactConnecting e ≫
      ((shiftFunctorZero MVerdierCategory ℤ).inv.app (heartEmbeddingVerdier.obj Y))⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' MVerdierCategory (0 : ℤ) (1 : ℤ) (1 : ℤ) (by omega)).inv.app
        (heartEmbeddingVerdier.obj Y) = shortExactConnecting e
  rw [shiftFunctorZero_inv_shift_comp_add'_inv, Category.comp_id]

/-- Recursive chain isomorphisms transport `yonedaExtensionToDerivedHom` by precomposition. -/
theorem yonedaExtensionToDerivedHom_relIso {X X' Y : MetrizableLCA.{0}} {α : X ≅ X'} {n : ℕ}
    {a : YonedaExtension X Y n} {b : YonedaExtension X' Y n}
    (h : YonedaExtension.RelIso α a b) :
    yonedaExtensionToDerivedHom a =
      heartEmbeddingVerdier.map α.hom ≫ yonedaExtensionToDerivedHom b := by
  induction h with
  | ofHom α hf =>
      simp [hf, Functor.map_comp, Category.assoc]
  | cons he ht ih =>
      rename_i α β e e' tail tail'
      simp only [yonedaExtensionToDerivedHom_cons]
      rw [ih, Functor.map_comp, Category.assoc, ← Category.assoc (shortExactConnecting e)]
      have hnat : shortExactConnecting e ≫ (heartEmbeddingVerdier.map β.hom)⟦(1 : ℤ)⟧' =
          heartEmbeddingVerdier.map α.hom ≫ shortExactConnecting e' :=
        shortExactConnecting_natural α.hom β.hom he.middleIso.hom he.i_hom he.hom_p
      rw [hnat, Category.assoc]

/-- Termwise isomorphism of chains preserves `yonedaExtensionToDerivedHom`. -/
theorem yonedaExtensionToDerivedHom_rel {X Y : MetrizableLCA.{0}} {n : ℕ}
    {a b : YonedaExtension X Y n} (h : YonedaExtension.Rel a b) :
    yonedaExtensionToDerivedHom a = yonedaExtensionToDerivedHom b := by
  induction h with
  | ofHom hf => simp [hf]
  | cons he ht ih =>
      rename_i e e' tail tail'
      simp only [yonedaExtensionToDerivedHom_cons, ih]
      have hnat : shortExactConnecting e = shortExactConnecting e' := by
        have h1 := shortExactConnecting_natural (𝟙 _) (𝟙 _) he.middleIso.hom
          (by simpa using he.i_hom) (by simpa using he.hom_p)
        simpa using h1
      rw [hnat]

/-- Witnessed Baer sums map to addition in the derived hom group. -/
theorem yonedaExtensionToDerivedHom_baerSum {X Y : MetrizableLCA.{0}} {n : ℕ}
    {a b sum : YonedaExtension X Y (n + 1)}
    (h : YonedaExtension.BaerSumData a b sum) :
    yonedaExtensionToDerivedHom sum =
      yonedaExtensionToDerivedHom a + yonedaExtensionToDerivedHom b := by
  have hshiftAdd : (shiftFunctor MVerdierCategory (1 : ℤ)).Additive :=
    BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage.suspensionAdditive
  induction h with
  | one h1 =>
      simp [shortExactConnecting_baerSum h1]
  | head h1 tail =>
      simp only [yonedaExtensionToDerivedHom_cons, shortExactConnecting_baerSum h1,
        Preadditive.add_comp]
  | cons e htail ih =>
      simp only [yonedaExtensionToDerivedHom_cons, ih, hshiftAdd.map_add,
        Preadditive.add_comp, Preadditive.comp_add]

/-- Chains containing a split factor map to zero in the derived hom group. -/
theorem yonedaExtensionToDerivedHom_splitFactor {X Y : MetrizableLCA.{0}} {n : ℕ}
    {a : YonedaExtension X Y (n + 1)} (h : YonedaExtension.SplitFactorData a) :
    yonedaExtensionToDerivedHom a = 0 := by
  have : (shiftFunctor MVerdierCategory (1 : ℤ)).Additive :=
    BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage.suspensionAdditive
  induction h with
  | head e s tail =>
      simp [shortExactConnecting_eq_zero_of_splitting e s]
  | cons e htail ih =>
      simp [ih]

/-- Pushing out a degree-zero tail preserves `yonedaExtensionToDerivedHom`. -/
theorem yonedaExtensionToDerivedHom_homTail {X Y : MetrizableLCA.{0}} {n : ℕ}
    {a b : YonedaExtension X Y (n + 1)} (h : YonedaExtension.HomTailData a b) :
    yonedaExtensionToDerivedHom a = yonedaExtensionToDerivedHom b := by
  induction h with
  | one e f hp =>
      rename_i out
      simp only [yonedaExtensionToDerivedHom_cons, yonedaExtensionToDerivedHom_ofHom,
        yonedaExtensionToDerivedHom_toYonedaExtension]
      rw [Functor.map_comp, Category.assoc, ← Category.assoc (shortExactConnecting e)]
      have hnat : shortExactConnecting e ≫ (heartEmbeddingVerdier.map f)⟦(1 : ℤ)⟧' =
          shortExactConnecting out := by
        have h1 := shortExactConnecting_natural (𝟙 _) f hp.middleMap
          hp.i_map.symm (by simpa using hp.map_p)
        simpa using h1
      rw [hnat]
      change shortExactConnecting out ≫
          ((shiftFunctorZero MVerdierCategory ℤ).inv.app (heartEmbeddingVerdier.obj _))⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' MVerdierCategory (0 : ℤ) (1 : ℤ) (1 : ℤ) (by omega)).inv.app
            (heartEmbeddingVerdier.obj _) = shortExactConnecting out
      rw [shiftFunctorZero_inv_shift_comp_add'_inv, Category.comp_id]
  | cons e htail ih =>
      simp only [yonedaExtensionToDerivedHom_cons, ih]

/-- Splicing two Yoneda extensions corresponds to shifted composition in
`HomotopyVerdierCategory`. -/
theorem yonedaExtensionToDerivedHom_spliceLeftWith
    (pull : {A B W : MetrizableLCA.{0}} → (f : A ⟶ B) →
      ShortExactExtension B W → ShortExactExtension A W)
    (pullData : ∀ {A B W : MetrizableLCA.{0}} (f : A ⟶ B) (e : ShortExactExtension B W),
      ShortExactExtension.PullbackData e f (pull f e))
    {X Y Z : MetrizableLCA.{0}} {m n : ℕ}
    (a : YonedaExtension X Y m) (b : YonedaExtension Y Z (n + 1)) :
    yonedaExtensionToDerivedHom (YonedaExtension.spliceLeftWith pull a b) =
      yonedaExtensionToDerivedHom a ≫
        (yonedaExtensionToDerivedHom b)⟦(m : ℤ)⟧' ≫
        (shiftFunctorAdd' MVerdierCategory ((n + 1 : ℕ) : ℤ) (m : ℤ)
          ((n + m + 1 : ℕ) : ℤ) (by omega)).inv.app (heartEmbeddingVerdier.obj Z) := by
  induction m generalizing X with
  | zero =>
      cases a with
      | ofHom f =>
          cases b with
          | cons e tail =>
              simp only [YonedaExtension.spliceLeftWith_ofHom, YonedaExtension.pullbackHeadWith,
                yonedaExtensionToDerivedHom_ofHom]
              have hpull : shortExactConnecting (pull f e) =
                  heartEmbeddingVerdier.map f ≫ shortExactConnecting e := by
                have h1 := shortExactConnecting_natural f (𝟙 _) (pullData f e).middleMap
                  (by simpa using (pullData f e).i_map) (pullData f e).map_p
                simpa using h1
              have hhead :
                  yonedaExtensionToDerivedHom (YonedaExtension.cons (pull f e) tail) =
                    heartEmbeddingVerdier.map f ≫
                      yonedaExtensionToDerivedHom (YonedaExtension.cons e tail) := by
                simp only [yonedaExtensionToDerivedHom_cons, hpull, Category.assoc]
              rw [hhead, Category.assoc]
              congr 1
              let φ := yonedaExtensionToDerivedHom (YonedaExtension.cons e tail)
              have hnat0 :
                  (shiftFunctorZero MVerdierCategory ℤ).inv.app (heartEmbeddingVerdier.obj Y) ≫
                    φ⟦((0 : ℕ) : ℤ)⟧' =
                  φ ≫ (shiftFunctorZero MVerdierCategory ℤ).inv.app
                    ((heartEmbeddingVerdier.obj Z)⟦((n + 1 : ℕ) : ℤ)⟧) := by
                simpa using (((shiftFunctorZero MVerdierCategory ℤ).inv).naturality φ).symm
              rw [← Category.assoc ((shiftFunctorZero MVerdierCategory ℤ).inv.app _),
                hnat0, Category.assoc]
              have hzero :
                  (shiftFunctorZero MVerdierCategory ℤ).inv.app
                      ((heartEmbeddingVerdier.obj Z)⟦((n + 1 : ℕ) : ℤ)⟧) ≫
                    (shiftFunctorAdd' MVerdierCategory ((n + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)
                      ((n + 0 + 1 : ℕ) : ℤ) (by omega)).inv.app (heartEmbeddingVerdier.obj Z) =
                  𝟙 ((heartEmbeddingVerdier.obj Z)⟦((n + 1 : ℕ) : ℤ)⟧) := by
                change (shiftFunctorZero MVerdierCategory ℤ).inv.app
                    ((heartEmbeddingVerdier.obj Z)⟦((n + 1 : ℕ) : ℤ)⟧) ≫
                  (shiftFunctorAdd' MVerdierCategory ((n + 1 : ℕ) : ℤ) (0 : ℤ)
                    (((n + 1 : ℕ) : ℤ) + 0) rfl).inv.app (heartEmbeddingVerdier.obj Z) =
                  𝟙 ((heartEmbeddingVerdier.obj Z)⟦((n + 1 : ℕ) : ℤ)⟧)
                rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
                rw [← cancel_mono
                  ((shiftFunctorAdd MVerdierCategory ((n + 1 : ℕ) : ℤ) (0 : ℤ)).hom.app
                    (heartEmbeddingVerdier.obj Z)),
                  Category.assoc, Iso.inv_hom_id_app]
                dsimp only [Functor.comp_obj]
                rw [Category.comp_id, shiftFunctorAdd_add_zero_hom_app]
                simp
              rw [hzero, Category.comp_id]
  | succ m ih =>
      cases a with
      | cons e tail =>
          have hcast :
              yonedaExtensionToDerivedHom
                (YonedaExtension.spliceLeftWith pull (YonedaExtension.cons e tail) b) =
              shortExactConnecting e ≫
                (yonedaExtensionToDerivedHom
                  (YonedaExtension.spliceLeftWith pull tail b))⟦(1 : ℤ)⟧' ≫
                (shiftFunctorAdd' MVerdierCategory ((n + m + 1 : ℕ) : ℤ) (1 : ℤ)
                  ((n + (m + 1) + 1 : ℕ) : ℤ) (by omega)).inv.app
                    (heartEmbeddingVerdier.obj Z) := by
            have hlen : n + m + 1 + 1 = n + (m + 1) + 1 := by omega
            have hspl :
                YonedaExtension.spliceLeftWith pull (YonedaExtension.cons e tail) b =
                cast (congrArg (YonedaExtension X Z) hlen)
                  (YonedaExtension.cons e (YonedaExtension.spliceLeftWith pull tail b)) := by
              simp
            have hdep : ∀ (k : ℕ) (hk : n + m + 1 + 1 = k)
                (u : YonedaExtension X Z (n + m + 1 + 1)),
                yonedaExtensionToDerivedHom (cast (congrArg (YonedaExtension X Z) hk) u) =
                  yonedaExtensionToDerivedHom u ≫
                    (eqToIso (congrArg (fun t : ℤ => (heartEmbeddingVerdier.obj Z)⟦t⟧)
                      (by exact_mod_cast hk))).hom := by
              rintro _ rfl u
              simp
            rw [hspl, hdep (n + (m + 1) + 1) hlen]
            simp only [yonedaExtensionToDerivedHom_cons, Category.assoc]
            congr 1
            congr 1
            rw [← cancel_mono
              ((shiftFunctorAdd' MVerdierCategory ((n + m + 1 : ℕ) : ℤ) (1 : ℤ)
                ((n + (m + 1) + 1 : ℕ) : ℤ) (by omega)).hom.app (heartEmbeddingVerdier.obj Z))]
            simp only [Category.assoc, Iso.inv_hom_id_app]
            have heq :
                (eqToIso (congrArg (fun t : ℤ => (heartEmbeddingVerdier.obj Z)⟦t⟧)
                    (by exact_mod_cast hlen : ((n + m + 1 + 1 : ℕ) : ℤ) =
                      ((n + (m + 1) + 1 : ℕ) : ℤ)))).hom ≫
                  (shiftFunctorAdd' MVerdierCategory ((n + m + 1 : ℕ) : ℤ) (1 : ℤ)
                    ((n + (m + 1) + 1 : ℕ) : ℤ) (by omega)).hom.app (heartEmbeddingVerdier.obj Z) =
                (shiftFunctorAdd' MVerdierCategory ((n + m + 1 : ℕ) : ℤ) (1 : ℤ)
                  ((n + m + 1 + 1 : ℕ) : ℤ) (by omega)).hom.app (heartEmbeddingVerdier.obj Z) := by
              have hfun : ∀ (k : ℕ) (hk : n + m + 1 + 1 = k),
                  (eqToIso (congrArg (fun t : ℤ => (heartEmbeddingVerdier.obj Z)⟦t⟧)
                      (by exact_mod_cast hk : ((n + m + 1 + 1 : ℕ) : ℤ) = (k : ℤ)))).hom ≫
                    (shiftFunctorAdd' MVerdierCategory ((n + m + 1 : ℕ) : ℤ) (1 : ℤ)
                      (k : ℤ) (by omega)).hom.app (heartEmbeddingVerdier.obj Z) =
                  (shiftFunctorAdd' MVerdierCategory ((n + m + 1 : ℕ) : ℤ) (1 : ℤ)
                    ((n + m + 1 + 1 : ℕ) : ℤ) (by omega)).hom.app
                      (heartEmbeddingVerdier.obj Z) := by
                rintro _ rfl
                simp
              exact hfun (n + (m + 1) + 1) hlen
            rw [heq, Iso.inv_hom_id_app]
          rw [hcast, ih tail, Functor.map_comp, Functor.map_comp,
            yonedaExtensionToDerivedHom_cons]
          simp only [Category.assoc]
          refine congrArg (shortExactConnecting e ≫ ·) ?_
          refine congrArg ((yonedaExtensionToDerivedHom tail)⟦(1 : ℤ)⟧' ≫ ·) ?_
          have hnat :
              (yonedaExtensionToDerivedHom b)⟦(m : ℤ)⟧'⟦(1 : ℤ)⟧' ≫
                (shiftFunctorAdd' MVerdierCategory (m : ℤ) (1 : ℤ) ((m + 1 : ℕ) : ℤ)
                  (by omega)).inv.app ((heartEmbeddingVerdier.obj Z)⟦((n + 1 : ℕ) : ℤ)⟧) =
              (shiftFunctorAdd' MVerdierCategory (m : ℤ) (1 : ℤ) ((m + 1 : ℕ) : ℤ)
                  (by omega)).inv.app (heartEmbeddingVerdier.obj Y) ≫
                (yonedaExtensionToDerivedHom b)⟦((m + 1 : ℕ) : ℤ)⟧' := by
            simpa using
              ((shiftFunctorAdd' MVerdierCategory (m : ℤ) (1 : ℤ) ((m + 1 : ℕ) : ℤ)
                (by omega)).inv).naturality (yonedaExtensionToDerivedHom b)
          rw [← Category.assoc
            ((shiftFunctorAdd' MVerdierCategory (m : ℤ) (1 : ℤ) ((m + 1 : ℕ) : ℤ)
              (by omega)).inv.app (heartEmbeddingVerdier.obj Y)),
            ← hnat, Category.assoc]
          congr 1
          exact shiftFunctorAdd'_assoc_inv_app_comm (heartEmbeddingVerdier.obj Z)
            ((n + 1 : ℕ) : ℤ) (m : ℤ) (1 : ℤ)
            ((n + m + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) ((n + (m + 1) + 1 : ℕ) : ℤ)
            (by omega) (by omega) (by omega) (by omega)

/-- The free-abelian-group lift of `yonedaExtensionToDerivedHom` in positive degree `n + 1`. -/
noncomputable def positiveYonedaExtFreeToDerivedHom (X Y : MetrizableLCA.{0}) (n : ℕ) :
    PositiveYonedaExtFree (C := MetrizableLCA.{0}) X Y n →+
      (heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦((n + 1 : ℕ) : ℤ)⟧) :=
  FreeAbelianGroup.lift (fun a => yonedaExtensionToDerivedHom a)

theorem positiveYonedaExtFreeToDerivedHom_vanishes_on_gen
    {X Y : MetrizableLCA.{0}} {n : ℕ}
    {z : PositiveYonedaExtFree (C := MetrizableLCA.{0}) X Y n}
    (h : YonedaRelGenerator (C := MetrizableLCA.{0}) X Y n z) :
    positiveYonedaExtFreeToDerivedHom X Y n z = 0 := by
  have hof : ∀ {k : ℕ} (a : YonedaExtension (C := MetrizableLCA.{0}) X Y (k + 1)),
      positiveYonedaExtFreeToDerivedHom X Y k (FreeAbelianGroup.of a) =
        yonedaExtensionToDerivedHom a := fun a =>
    FreeAbelianGroup.lift_apply_of _ a
  cases h with
  | iso hrel =>
      rw [map_sub, hof, hof, yonedaExtensionToDerivedHom_rel hrel, sub_self]
  | chainIso hrel =>
      have h1 := yonedaExtensionToDerivedHom_relIso hrel
      rw [map_sub, hof, hof, h1]
      simp
  | split e s =>
      rw [hof, yonedaExtensionToDerivedHom_toYonedaExtension,
        shortExactConnecting_eq_zero_of_splitting e s]
  | baer hbaer =>
      rw [map_sub, map_sub, hof, hof, hof, yonedaExtensionToDerivedHom_toYonedaExtension,
        yonedaExtensionToDerivedHom_toYonedaExtension,
        yonedaExtensionToDerivedHom_toYonedaExtension,
        shortExactConnecting_baerSum hbaer, add_sub_cancel_left, sub_self]
  | baerChain hbaer =>
      rw [map_sub, map_sub, hof, hof, hof, yonedaExtensionToDerivedHom_baerSum hbaer,
        add_sub_cancel_left, sub_self]
  | leftSplit e f s =>
      have hsf : YonedaExtension.SplitFactorData (YonedaExtension.cons e f.toYonedaExtension) :=
        YonedaExtension.SplitFactorData.cons e
          (YonedaExtension.SplitFactorData.head f s (YonedaExtension.ofHom (𝟙 Y)))
      rw [hof, yonedaExtensionToDerivedHom_splitFactor hsf]
  | rightSplit hrs =>
      rw [hof, yonedaExtensionToDerivedHom_splitFactor hrs.toSplitFactorData]
  | splitFactor hsf =>
      rw [hof, yonedaExtensionToDerivedHom_splitFactor hsf]
  | homTail hht =>
      rw [map_sub, hof, hof, yonedaExtensionToDerivedHom_homTail hht, sub_self]
  | homTailLeft pull pullData hht c =>
      rw [map_sub, hof, hof]
      rw [yonedaExtensionToDerivedHom_spliceLeftWith pull pullData,
        yonedaExtensionToDerivedHom_spliceLeftWith pull pullData,
        yonedaExtensionToDerivedHom_homTail hht, sub_self]

theorem positiveYonedaExtFreeToDerivedHom_relationSubgroup_le
    (X Y : MetrizableLCA.{0}) (n : ℕ) :
    yonedaRelationSubgroup (C := MetrizableLCA.{0}) X Y n ≤
      (positiveYonedaExtFreeToDerivedHom X Y n).ker := by
  refine (AddSubgroup.closure_le _).mpr ?_
  intro z hz
  exact positiveYonedaExtFreeToDerivedHom_vanishes_on_gen hz

/-- The canonical comparison homomorphism
`Ext^n_Yoneda(X, Y) →+ Hom_{D^b(MetrizableLCA)}(X[0], Y[n])` for all `n : ℕ`. -/
noncomputable def yonedaExtToDerivedHom (X Y : MetrizableLCA.{0}) :
    (n : ℕ) → MetrizableLCA.yonedaExt X Y n →+
      (heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦(n : ℤ)⟧)
  | 0 =>
      { toFun := fun x =>
          heartEmbeddingVerdier.map x.down ≫
            (shiftFunctorZero MVerdierCategory ℤ).inv.app (heartEmbeddingVerdier.obj Y)
        map_zero' := by
          change heartEmbeddingVerdier.map (0 : X ⟶ Y) ≫ _ = 0
          simp
        map_add' := fun x y => by
          change heartEmbeddingVerdier.map (x.down + y.down) ≫ _ = _
          simp [Preadditive.add_comp] }
  | n + 1 =>
      QuotientAddGroup.lift (yonedaRelationSubgroup (C := MetrizableLCA.{0}) X Y n)
        (positiveYonedaExtFreeToDerivedHom X Y n)
        (positiveYonedaExtFreeToDerivedHom_relationSubgroup_le X Y n)

@[simp]
theorem yonedaExtToDerivedHom_ofExtension {X Y : MetrizableLCA.{0}} {n : ℕ}
    (a : YonedaExtension (C := MetrizableLCA.{0}) X Y (n + 1)) :
    yonedaExtToDerivedHom X Y (n + 1)
      (YonedaExt.ofExtension (C := MetrizableLCA.{0}) a) =
      yonedaExtensionToDerivedHom a := by
  change (QuotientAddGroup.lift (yonedaRelationSubgroup (C := MetrizableLCA.{0}) X Y n)
      (positiveYonedaExtFreeToDerivedHom X Y n)
      (positiveYonedaExtFreeToDerivedHom_relationSubgroup_le X Y n))
      ((FreeAbelianGroup.of a :
        PositiveYonedaExtFree (C := MetrizableLCA.{0}) X Y n) :
        PositiveYonedaExt (C := MetrizableLCA.{0}) X Y n) =
      yonedaExtensionToDerivedHom a
  rw [QuotientAddGroup.lift_mk]
  simp [positiveYonedaExtFreeToDerivedHom, FreeAbelianGroup.lift_apply_of]

@[simp]
theorem yonedaExtToDerivedHom_ofShortExact {X Y : MetrizableLCA.{0}}
    (e : ShortExactExtension (C := MetrizableLCA.{0}) X Y) :
    yonedaExtToDerivedHom X Y 1
      (YonedaExt.ofExtension (C := MetrizableLCA.{0}) e.toYonedaExtension) =
      shortExactConnecting e := by
  rw [yonedaExtToDerivedHom_ofExtension, yonedaExtensionToDerivedHom_toYonedaExtension]

/-- `yonedaExtToDerivedHom` is compatible with the Yoneda product on all positive degrees. -/
theorem yonedaExtToDerivedHom_yonedaProduct {X Y Z : MetrizableLCA.{0}} (m n : ℕ)
    (x : MetrizableLCA.yonedaExt X Y (m + 1))
    (y : MetrizableLCA.yonedaExt Y Z (n + 1)) :
    yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
      (YonedaExt.yonedaProduct (X := X) (Y := Y) (Z := Z) m n x y) =
      yonedaExtToDerivedHom X Y (m + 1) x ≫
        (yonedaExtToDerivedHom Y Z (n + 1) y)⟦((m + 1 : ℕ) : ℤ)⟧' ≫
        (shiftFunctorAdd' MVerdierCategory ((n + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ)
          (((n + (m + 1)) + 1 : ℕ) : ℤ) (by omega)).inv.app (heartEmbeddingVerdier.obj Z) := by
  have : (shiftFunctor MVerdierCategory ((m + 1 : ℕ) : ℤ)).Additive :=
    BoundedDerivedWithCycles.Metrizable.homotopyVerdierTriangulatedPackage.shiftAdditiveAll _
  induction x using QuotientAddGroup.induction_on with | H zx =>
  induction zx using FreeAbelianGroup.induction_on with
  | zero =>
      change yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
        (YonedaExt.yonedaProduct m n 0 y) =
        yonedaExtToDerivedHom X Y (m + 1) 0 ≫ _
      rw [map_zero, AddMonoidHom.zero_apply, map_zero, map_zero, Limits.zero_comp]
  | of a =>
      induction y using QuotientAddGroup.induction_on with | H zy =>
      induction zy using FreeAbelianGroup.induction_on with
      | zero =>
          change yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
            (YonedaExt.yonedaProduct m n (YonedaExt.ofExtension a) 0) =
            _ ≫ (yonedaExtToDerivedHom Y Z (n + 1) 0)⟦((m + 1 : ℕ) : ℤ)⟧' ≫ _
          rw [map_zero, map_zero, map_zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
      | of b =>
          change yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
            (YonedaExt.yonedaProduct m n (YonedaExt.ofExtension a) (YonedaExt.ofExtension b)) =
            yonedaExtToDerivedHom X Y (m + 1) (YonedaExt.ofExtension a) ≫
              (yonedaExtToDerivedHom Y Z (n + 1) (YonedaExt.ofExtension b))⟦((m + 1 : ℕ) : ℤ)⟧' ≫ _
          rw [YonedaExt.yonedaProduct_ofExtension_ofExtension,
            yonedaExtToDerivedHom_ofExtension, yonedaExtToDerivedHom_ofExtension,
            yonedaExtToDerivedHom_ofExtension]
          exact yonedaExtensionToDerivedHom_spliceLeftWith
            (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullback e f)
            (fun {_ _ _} f e => MetrizableLCA.shortExactExtensionPullbackData e f) a b
      | neg b ih =>
          change yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
            (YonedaExt.yonedaProduct m n (YonedaExt.ofExtension a) (-YonedaExt.ofExtension b)) =
            _ ≫ (yonedaExtToDerivedHom Y Z (n + 1)
              (-YonedaExt.ofExtension b))⟦((m + 1 : ℕ) : ℤ)⟧' ≫ _
          rw [map_neg, map_neg, map_neg, Functor.map_neg, Preadditive.neg_comp,
            Preadditive.comp_neg]
          exact congrArg Neg.neg ih
      | add u v ihu ihv =>
          let qu : MetrizableLCA.yonedaExt Y Z (n + 1) :=
            QuotientAddGroup.mk' (yonedaRelationSubgroup (C := MetrizableLCA.{0}) Y Z n) u
          let qv : MetrizableLCA.yonedaExt Y Z (n + 1) :=
            QuotientAddGroup.mk' (yonedaRelationSubgroup (C := MetrizableLCA.{0}) Y Z n) v
          change yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
            (YonedaExt.yonedaProduct m n (YonedaExt.ofExtension a) (qu + qv)) =
            _ ≫ (yonedaExtToDerivedHom Y Z (n + 1) (qu + qv))⟦((m + 1 : ℕ) : ℤ)⟧' ≫ _
          rw [map_add, map_add, map_add, Functor.map_add, Preadditive.add_comp,
            Preadditive.comp_add]
          exact congrArg₂ (· + ·) ihu ihv
  | neg a ih =>
      change yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
        (YonedaExt.yonedaProduct m n (-YonedaExt.ofExtension a) y) =
        yonedaExtToDerivedHom X Y (m + 1) (-YonedaExt.ofExtension a) ≫ _
      rw [map_neg, AddMonoidHom.neg_apply, map_neg, map_neg, Preadditive.neg_comp]
      exact congrArg Neg.neg ih
  | add u v ihu ihv =>
      let qu : MetrizableLCA.yonedaExt X Y (m + 1) :=
        QuotientAddGroup.mk' (yonedaRelationSubgroup (C := MetrizableLCA.{0}) X Y m) u
      let qv : MetrizableLCA.yonedaExt X Y (m + 1) :=
        QuotientAddGroup.mk' (yonedaRelationSubgroup (C := MetrizableLCA.{0}) X Y m) v
      change yonedaExtToDerivedHom X Z ((n + (m + 1)) + 1)
        (YonedaExt.yonedaProduct m n (qu + qv) y) =
        yonedaExtToDerivedHom X Y (m + 1) (qu + qv) ≫ _
      rw [map_add, AddMonoidHom.add_apply, map_add, map_add, Preadditive.add_comp]
      exact congrArg₂ (· + ·) ihu ihv

/-- In degree `1`, `yonedaExtToDerivedHom` is injective. -/
theorem yonedaExtOne_injective (X Y : MetrizableLCA.{0}) :
    Function.Injective (yonedaExtToDerivedHom X Y 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨e, he⟩ := Quotient.exists_rep (YonedaExt.ext1AddEquiv X Y x)
  have hx_eq : x = YonedaExt.ofExtension (C := MetrizableLCA.{0}) e.toYonedaExtension := by
    have h1 := congrArg (YonedaExt.ext1AddEquiv X Y).symm he.symm
    rw [AddEquiv.symm_apply_apply] at h1
    exact h1
  rw [hx_eq] at hx ⊢
  rw [yonedaExtToDerivedHom_ofShortExact] at hx
  have htri := shortExactTriangle_distinguished e
  have hcomp : 𝟙 (heartEmbeddingVerdier.obj X) ≫ (shortExactTriangle e).mor₃ = 0 := by
    simp [shortExactTriangle, hx]
  obtain ⟨s', hs'⟩ := Triangle.coyoneda_exact₃ (shortExactTriangle e) htri
    (𝟙 (heartEmbeddingVerdier.obj X)) hcomp
  obtain ⟨s, rfl⟩ := heartEmbeddingVerdier.map_surjective s'
  have hsec : s ≫ e.p = 𝟙 X := by
    apply heartEmbeddingVerdier.map_injective
    simpa [shortExactTriangle] using hs'.symm
  exact (YonedaExt.ofExtension_eq_zero_iff_splitting e).mpr ⟨e.splittingOfSection s hsec⟩

private noncomputable def truncLENeg1Raw (K : CochainComplex MetrizableLCA.{0} ℤ) :
    CochainComplex MetrizableLCA.{0} ℤ where
  X i := if i ≤ -1 then K.X i else 0
  d i j :=
    if hi : i ≤ -1 then
      if hj : j ≤ -1 then
        eqToHom (by simp [hi]) ≫ K.d i j ≫ eqToHom (by simp [hj])
      else 0
    else 0
  shape i j hij := by
    by_cases hi : i ≤ -1
    · by_cases hj : j ≤ -1
      · simp [hi, hj, K.shape i j hij]
      · simp [hi, hj]
    · simp [hi]
  d_comp_d' i j k hij hjk := by
    by_cases hi : i ≤ -1
    · by_cases hj : j ≤ -1
      · by_cases hk : k ≤ -1
        · simp only [hi, hj, hk, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (K.d i j), K.d_comp_d' i j k hij hjk,
            Limits.zero_comp, Limits.comp_zero]
        · simp [hi, hj, hk]
      · simp [hi, hj]
    · simp [hi]

private lemma truncLENeg1Raw_bounded (K : BoundedComplexCategory MetrizableLCA.{0}) :
    boundedCochainComplex MetrizableLCA.{0} (truncLENeg1Raw K.obj) := by
  rcases K.property with ⟨a, b, ha, _⟩
  refine ⟨a, 0, ⟨fun i hi => ?_⟩, ⟨fun i hi => ?_⟩⟩
  · by_cases hi1 : i ≤ -1
    · simpa [truncLENeg1Raw, hi1] using ha.isZero i hi
    · simp [truncLENeg1Raw, hi1, Limits.isZero_zero]
  · have hni : ¬(i ≤ -1) := fun hle =>
      hi (-i).toNat (by simp [ComplexShape.embeddingUpIntLE]; omega)
    simp [truncLENeg1Raw, hni, Limits.isZero_zero]

private noncomputable def truncLENeg1 (K : BoundedComplexCategory MetrizableLCA.{0}) :
    BoundedComplexCategory MetrizableLCA.{0} :=
  ⟨truncLENeg1Raw K.obj, truncLENeg1Raw_bounded K⟩

private noncomputable def truncLENeg1Proj (K : BoundedComplexCategory MetrizableLCA.{0}) :
    K ⟶ truncLENeg1 K :=
  ObjectProperty.homMk
    { f := fun i =>
        if hi : i ≤ -1 then eqToHom (by simp [truncLENeg1, truncLENeg1Raw, hi]) else 0
      comm' := fun i j hij => by
        have hij' : i + 1 = j := hij
        by_cases hj : j ≤ -1
        · have hi : i ≤ -1 := by omega
          simp [truncLENeg1, truncLENeg1Raw, hi, hj]
        · have hz : IsZero ((truncLENeg1Raw K.obj).X j) := by
            simp [truncLENeg1Raw, hj, Limits.isZero_zero]
          exact hz.eq_of_tgt _ _ }

private noncomputable def truncLENeg1Factor {K B : BoundedComplexCategory MetrizableLCA.{0}}
    (f : K ⟶ B) (hB : ∀ i : ℤ, ¬(i ≤ -1) → IsZero (B.obj.X i)) :
    truncLENeg1 K ⟶ B :=
  ObjectProperty.homMk
    { f := fun i =>
        if hi : i ≤ -1 then
          eqToHom (by simp [truncLENeg1, truncLENeg1Raw, hi]) ≫
            ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f).f i
        else 0
      comm' := fun i j hij => by
        have hij' : i + 1 = j := hij
        by_cases hj : j ≤ -1
        · have hi : i ≤ -1 := by omega
          simp only [truncLENeg1, truncLENeg1Raw, hi, hj, ↓reduceDIte, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          exact congrArg (eqToHom _ ≫ ·)
            (((BoundedComplexCategory.ι MetrizableLCA.{0}).map f).comm i j)
        · exact (hB j hj).eq_of_tgt _ _ }

private lemma truncLENeg1Proj_comp_factor {K B : BoundedComplexCategory MetrizableLCA.{0}}
    (f : K ⟶ B) (hB : ∀ i : ℤ, ¬(i ≤ -1) → IsZero (B.obj.X i)) :
    truncLENeg1Proj K ≫ truncLENeg1Factor f hB = f := by
  apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i ≤ -1
  · simp [truncLENeg1Proj, truncLENeg1Factor, hi]
  · exact (hB i hi).eq_of_tgt _ _

private lemma isZero_singleZero_shift (Z : MetrizableLCA.{0}) (m i : ℤ) (h : m + i ≠ 0) :
    IsZero (((singleZero.obj Z)⟦m⟧).X i) := by
  have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z (m + i) h
  exact hz.of_iso ((singleZero.obj Z).shiftFunctorObjXIso m i (m + i) (add_comm m i))

private noncomputable def surjShortExact0 {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    ShortExactExtension (C := MetrizableLCA.{0}) (hM.Z 0) (hM.Z (-1)) where
  middle := (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s)).X (-1)
  i := hM.incl (-1)
  p := hM.proj (-1)
  zero := hM.zero (-1)
  conflation := hM.conflation (-1)

private noncomputable def surjEZ1 {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    hM.Z (-1) ≅ ((singleZero.obj (hM.Z (-1)))⟦(1 : ℤ)⟧).X (-1) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z (-1))).symm ≪≫
    ((singleZero.obj (hM.Z (-1))).shiftFunctorObjXIso (1 : ℤ) (-1) 0 (by omega)).symm

private noncomputable def surjQLRaw {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    truncLENeg1Raw K.obj ⟶ (singleZero.obj (hM.Z (-1)))⟦(1 : ℤ)⟧ :=
  let s' : K.obj ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map s
  { f := fun i =>
      if hi : i = -1 then
        eqToHom (by subst hi; simp [truncLENeg1Raw]) ≫
          (CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) ≫
          hM.proj (-2) ≫ (surjEZ1 s hM).hom ≫ eqToHom (by rw [hi])
      else 0
    comm' := fun i j hij => by
      have hij' : i + 1 = j := hij
      by_cases hj : j = -1
      · subst hj
        have hi : i = -2 := by omega
        subst hi
        simp only [truncLENeg1Raw, show (-2 : ℤ) ≤ -1 by omega,
          show (-1 : ℤ) ≤ -1 by omega, show (-2 : ℤ) ≠ -1 by omega, ↓reduceDIte,
          Limits.zero_comp, eqToHom_refl,
          Category.id_comp, Category.comp_id]
        have hzX : IsZero ((singleZero.obj X).X (-2)) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X (-2) (by omega)
        have hinl : K.obj.d (-2) (-1) ≫
            (CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) =
            -(CochainComplex.mappingCone.inl s').v (-2) (-3) (by omega) ≫
              (CochainComplex.mappingCone s').d (-3) (-2) := by
          have h1 := CochainComplex.mappingCone.inl_v_d s' (-2) (-3) (-1) (by omega) (by omega)
          rw [hzX.eq_of_tgt (s'.f (-2)) 0, Limits.zero_comp, zero_sub] at h1
          have h2 := congrArg Neg.neg h1
          simpa [Preadditive.neg_comp] using h2.symm
        have hd_proj : (CochainComplex.mappingCone s').d (-3) (-2) ≫ hM.proj (-2) = 0 := by
          have hd : (CochainComplex.mappingCone s').d (-3) (-2) =
              hM.proj (-3) ≫ hM.incl (-2) := (hM.d_eq (-3)).symm
          rw [hd, Category.assoc, hM.zero (-2), Limits.comp_zero]
        rw [← Category.assoc (K.obj.d (-2) (-1)), hinl, Preadditive.neg_comp,
          Category.assoc, ← Category.assoc ((CochainComplex.mappingCone s').d (-3) (-2)),
          hd_proj, Limits.zero_comp, Limits.comp_zero, neg_zero]
      · exact (isZero_singleZero_shift (hM.Z (-1)) 1 j (by omega)).eq_of_tgt _ _ }

private lemma surjQLRaw_acyc {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    Nonempty (ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone (surjQLRaw s hM))) := by
  let s' : K.obj ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map s
  let M := CochainComplex.mappingCone s'
  let q_L_raw := surjQLRaw s hM
  let N := CochainComplex.mappingCone q_L_raw
  let Z1_raw := (singleZero.obj (hM.Z (-1)))⟦(1 : ℤ)⟧
  have hZ1_zero : ∀ i : ℤ, i ≠ -1 → IsZero (Z1_raw.X i) := fun i hi =>
    isZero_singleZero_shift (hM.Z (-1)) 1 i (by omega)
  have hN_zero : ∀ k : ℤ, 0 ≤ k → IsZero (N.X k) := by
    intro k hk
    have h1 : IsZero ((truncLENeg1Raw K.obj).X (k + 1)) := by
      simp [truncLENeg1Raw, show ¬(k + 1 ≤ -1) by omega, Limits.isZero_zero]
    have h2 : IsZero (Z1_raw.X k) := hZ1_zero k (by omega)
    refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
    have hid := Cochain.congr_v (CochainComplex.mappingCone.id q_L_raw) k k (add_zero k)
    rw [Cochain.add_v,
      Cochain.comp_v _ _ (add_neg_cancel 1) k (k + 1) k (by omega) (by omega),
      Cochain.comp_v _ _ (add_zero 0) k k k (add_zero k) (add_zero k),
      Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
      h1.eq_of_src ((CochainComplex.mappingCone.inl q_L_raw).v (k + 1) k (by omega)) 0,
      h2.eq_of_src ((CochainComplex.mappingCone.inr q_L_raw).f k) 0,
      Limits.comp_zero, Limits.comp_zero, add_zero] at hid
    exact hid.symm
  let eN : (i : ℤ) → i ≤ -2 → CategoryTheory.Iso (M.X i) (N.X i) := fun i hi =>
    { hom := (CochainComplex.mappingCone.fst s').1.v i (i + 1) (by omega) ≫
        eqToHom (by simp [truncLENeg1Raw, show i + 1 ≤ -1 by omega]) ≫
        (CochainComplex.mappingCone.inl q_L_raw).v (i + 1) i (by omega)
      inv := (CochainComplex.mappingCone.fst q_L_raw).1.v i (i + 1) (by omega) ≫
        eqToHom (by simp [truncLENeg1Raw, show i + 1 ≤ -1 by omega]) ≫
        (CochainComplex.mappingCone.inl s').v (i + 1) i (by omega)
      hom_inv_id := by
        simp only [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hid := Cochain.congr_v (CochainComplex.mappingCone.id s') i i (add_zero i)
        have hzX : IsZero ((singleZero.obj X).X i) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i (by omega)
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) i (i + 1) i (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) i i i (add_zero i) (add_zero i),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzX.eq_of_src ((CochainComplex.mappingCone.inr s').f i) 0,
          Limits.comp_zero, add_zero] at hid
        exact hid
      inv_hom_id := by
        simp only [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hid := Cochain.congr_v (CochainComplex.mappingCone.id q_L_raw) i i (add_zero i)
        have hzZ : IsZero (Z1_raw.X i) := hZ1_zero i (by omega)
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) i (i + 1) i (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) i i i (add_zero i) (add_zero i),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzZ.eq_of_src ((CochainComplex.mappingCone.inr q_L_raw).f i) 0,
          Limits.comp_zero, add_zero] at hid
        exact hid }
  let eN_neg1 : hM.Z (-1) ≅ N.X (-1) :=
    { hom := (surjEZ1 s hM).hom ≫ (CochainComplex.mappingCone.inr q_L_raw).f (-1)
      inv := (CochainComplex.mappingCone.snd q_L_raw).v (-1) (-1) (add_zero (-1)) ≫
        (surjEZ1 s hM).inv
      hom_inv_id := by
        simp only [Category.assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc,
          Iso.hom_inv_id]
      inv_hom_id := by
        have hid := Cochain.congr_v (CochainComplex.mappingCone.id q_L_raw) (-1) (-1)
          (add_zero (-1))
        have hzK0 : IsZero ((truncLENeg1Raw K.obj).X 0) := by
          simp [truncLENeg1Raw, Limits.isZero_zero]
        rw [Cochain.add_v,
          Cochain.comp_v _ _ (add_neg_cancel 1) (-1) 0 (-1) (by omega) (by omega),
          Cochain.comp_v _ _ (add_zero 0) (-1) (-1) (-1) (add_zero (-1)) (add_zero (-1)),
          Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
          hzK0.eq_of_src ((CochainComplex.mappingCone.inl q_L_raw).v 0 (-1) (by omega)) 0,
          Limits.comp_zero, zero_add] at hid
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact hid }
  refine ⟨{
    Z := fun i => if i ≤ -1 then hM.Z i else 0
    incl := fun i =>
      if hi2 : i ≤ -2 then
        eqToHom (by simp [show i ≤ -1 by omega]) ≫ hM.incl i ≫ (eN i hi2).hom
      else if hi1 : i = -1 then
        eqToHom (by simp [hi1]) ≫ eN_neg1.hom ≫ eqToHom (by subst hi1; rfl)
      else 0
    proj := fun i =>
      if hi2 : i ≤ -2 then
        (eN i hi2).inv ≫ hM.proj i ≫ eqToHom (by simp [show i + 1 ≤ -1 by omega])
      else 0
    zero := fun i => by
      by_cases hi2 : i ≤ -2
      · simp only [hi2, ↓reduceDIte, Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc (hM.incl i), hM.zero i, Limits.zero_comp, Limits.comp_zero]
      · simp [hi2]
    conflation := fun i => by
      by_cases hi2 : i ≤ -2
      · have hi1 : i ≤ -1 := by omega
        have hj1 : i + 1 ≤ -1 := by omega
        let f_sc := eqToHom (show (if i ≤ -1 then hM.Z i else 0) = hM.Z i by simp [hi1]) ≫
          hM.incl i ≫ (eN i hi2).hom
        let g_sc := (eN i hi2).inv ≫ hM.proj i ≫
          eqToHom (show hM.Z (i + 1) = (if i + 1 ≤ -1 then hM.Z (i + 1) else 0) by
            simp [hj1])
        have hSC : hM.shortComplex i ≅ ShortComplex.mk f_sc g_sc (by
            simp only [f_sc, g_sc, Category.assoc, Iso.hom_inv_id_assoc]
            rw [← Category.assoc (hM.incl i), hM.zero i, Limits.zero_comp,
              Limits.comp_zero]) :=
          ShortComplex.isoMk
            (eqToIso (show (hM.shortComplex i).X₁ = (if i ≤ -1 then hM.Z i else 0) by
              change hM.Z i = _; simp [hi1]))
            (eN i hi2)
            (eqToIso (show (hM.shortComplex i).X₃ = (if i + 1 ≤ -1 then hM.Z (i + 1) else 0) by
              change hM.Z (i + 1) = _; simp [hj1]))
            (by simp [f_sc]) (by simp [g_sc])
        simpa [hi2] using QuillenExactCategory.conflation_iso_transport hSC (hM.conflation i)
      · by_cases hi1 : i = -1
        · subst hi1
          apply QuillenExactCategory.split_conflation
          refine
            { r := eN_neg1.inv ≫ eqToHom (by simp)
              s := 0
              f_r := by simp
              s_g := by simp
              id := by simp }
        · apply QuillenExactCategory.split_conflation
          have hz : IsZero (N.X i) := hN_zero i (by omega)
          refine
            { r := 0
              s := 0
              f_r := by
                have : IsZero (if i ≤ -1 then hM.Z i else 0) := by
                  simp [show ¬(i ≤ -1) by omega, Limits.isZero_zero]
                exact this.eq_of_src _ _
              s_g := by
                have : IsZero (if i + 1 ≤ -1 then hM.Z (i + 1) else 0) := by
                  simp [show ¬(i + 1 ≤ -1) by omega, Limits.isZero_zero]
                exact this.eq_of_src _ _
              id := hz.eq_of_src _ _ }
    d_eq := fun i => by
      by_cases hi3 : i ≤ -3
      · have hi2 : i ≤ -2 := by omega
        have hj2 : i + 1 ≤ -2 := by omega
        simp only [hi2, hj2, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [← Category.assoc (hM.proj i), hM.d_eq i]
        change (eN i hi2).inv ≫ M.d i (i + 1) ≫ (eN (i + 1) hj2).hom = N.d i (i + 1)
        apply CochainComplex.mappingCone.ext_to q_L_raw (i + 1) (i + 1 + 1) rfl
        · rw [Category.assoc, Category.assoc, CochainComplex.mappingCone.d_fst_v q_L_raw i
            (i + 1) (i + 1 + 1) rfl rfl]
          dsimp only [eN, M]
          simp only [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc,
            CochainComplex.mappingCone.d_fst_v_assoc, Preadditive.comp_neg,
            Preadditive.neg_comp]
          simp [truncLENeg1Raw, show i + 1 ≤ -1 by omega, show i + 1 + 1 ≤ -1 by omega]
        · exact (hZ1_zero (i + 1) (by omega)).eq_of_tgt _ _
      · by_cases hi2 : i = -2
        · subst hi2
          simp only [show (-2 : ℤ) ≤ -2 by omega,
            show (-2 : ℤ) + 1 = -1 by omega, ↓reduceDIte, Category.assoc,
            eqToHom_refl, Category.id_comp, Category.comp_id]
          change (eN (-2) (by omega)).inv ≫ hM.proj (-2) ≫ eN_neg1.hom = N.d (-2) (-1)
          apply CochainComplex.mappingCone.ext_to q_L_raw (-1) 0 (by omega)
          · have hzK0 : IsZero ((truncLENeg1Raw K.obj).X 0) := by
              simp [truncLENeg1Raw, Limits.isZero_zero]
            exact hzK0.eq_of_tgt _ _
          · rw [Category.assoc, Category.assoc,
              CochainComplex.mappingCone.d_snd_v q_L_raw (-2) (-1) (by omega)]
            have hzZ2 : IsZero (Z1_raw.X (-2)) := hZ1_zero (-2) (by omega)
            rw [hzZ2.eq_of_src (Z1_raw.d (-2) (-1)) 0, Limits.comp_zero, add_zero]
            dsimp only [eN, eN_neg1, q_L_raw, surjQLRaw]
            simp only [↓reduceDIte, Category.assoc,
              CochainComplex.mappingCone.inr_f_snd_v, Category.comp_id,
              eqToHom_refl]
            rfl
        · have hge : 0 ≤ i + 1 := by omega
          simp only [show ¬(i ≤ -2) by omega, ↓reduceDIte, Limits.zero_comp]
          exact (hN_zero (i + 1) hge).eq_of_tgt _ _ }⟩

private noncomputable def surjQL {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    truncLENeg1 K ⟶ (heartToBoundedComplex.obj (hM.Z (-1)))⟦(1 : ℤ)⟧ :=
  ObjectProperty.homMk (surjQLRaw s hM ≫
    (((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).symm.app
      (heartToBoundedComplex.obj (hM.Z (-1)))).hom)

private lemma surjQL_isIso {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    IsIso (MVerdierQ.map (MHomotopyQ.map (surjQL s hM))) := by
  let Z1_raw := (singleZero.obj (hM.Z (-1)))⟦(1 : ℤ)⟧
  have hZ1_bdd : boundedCochainComplex MetrizableLCA.{0} Z1_raw :=
    ⟨-1, -1,
      ⟨fun i hi => isZero_singleZero_shift (hM.Z (-1)) 1 i (by
        have hne : i ≠ -1 := fun h => hi 0 (by simp [ComplexShape.embeddingUpIntGE, h])
        omega)⟩,
      ⟨fun i hi => isZero_singleZero_shift (hM.Z (-1)) 1 i (by
        have hne : i ≠ -1 := fun h => hi 0 (by simp [ComplexShape.embeddingUpIntLE, h])
        omega)⟩⟩
  let Z1_bdd : BoundedComplexCategory MetrizableLCA.{0} := ⟨Z1_raw, hZ1_bdd⟩
  let q_L_0 : truncLENeg1 K ⟶ Z1_bdd := ObjectProperty.homMk (surjQLRaw s hM)
  have hq0_W : MVerdierW (MHomotopyQ.map q_L_0) := by
    rw [mVerdierW_homotopyQ_map_iff]
    exact surjQLRaw_acyc s hM
  have hq0_iso : IsIso (MVerdierQ.map (MHomotopyQ.map q_L_0)) :=
    Localization.inverts MVerdierQ MVerdierW _ hq0_W
  let eShift : Z1_raw ≅ ((heartToBoundedComplex.obj (hM.Z (-1)))⟦(1 : ℤ)⟧).obj :=
    ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).symm.app
      (heartToBoundedComplex.obj (hM.Z (-1)))
  let eShift_bdd : Z1_bdd ≅ (heartToBoundedComplex.obj (hM.Z (-1)))⟦(1 : ℤ)⟧ :=
    ObjectProperty.isoMk _ eShift
  have hfac : surjQL s hM = q_L_0 ≫ eShift_bdd.hom := rfl
  rw [hfac, Functor.map_comp, Functor.map_comp]
  infer_instance

private noncomputable def surjAlpha {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hsW : MVerdierW (MHomotopyQ.map s))
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    (TruncLE1.build s hsW hM).K' ⟶ shortExactCone (surjShortExact0 s hM) :=
  let s' : K.obj ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map s
  let M := CochainComplex.mappingCone s'
  let T := TruncLE1.build s hsW hM
  let e₀ := surjShortExact0 s hM
  ObjectProperty.homMk
    { f := fun i =>
        if hi1 : i = -1 then
          eqToHom (by rw [hi1]; exact T.hX_le0 (-1) (by omega)) ≫
            (-(CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) ≫ hM.proj (-2)) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z (-1))).inv ≫
            (CochainComplex.mappingCone.inl (singleZero.map e₀.i)).v 0 (-1) (by omega) ≫
            eqToHom (by rw [hi1]; rfl)
        else if hi0 : i = 0 then
          eqToHom (by rw [hi0]; exact T.hX_le0 0 le_rfl) ≫
            (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 e₀.middle).inv ≫
            (CochainComplex.mappingCone.inr (singleZero.map e₀.i)).f 0 ≫
            eqToHom (by rw [hi0]; rfl)
        else 0
      comm' := fun i j hij => by
        have hij' : i + 1 = j := hij
        by_cases hj1 : j = -1
        · subst hj1
          have hi : i = -2 := by omega
          subst hi
          simp only [show (-2 : ℤ) ≠ -1 by omega, show (-2 : ℤ) ≠ 0 by omega,
            ↓reduceDIte, Limits.zero_comp]
          have hd_t : T.K'.obj.d (-2) (-1) ≫ eqToHom (T.hX_le0 (-1) (by omega)) =
              eqToHom (T.hX_le0 (-2) (by omega)) ≫ K.obj.d (-2) (-1) := by
            have hc := ((BoundedComplexCategory.ι MetrizableLCA.{0}).map T.t).comm (-2) (-1)
            rw [T.ht_le0 (-2) (by omega), T.ht_le0 (-1) (by omega)] at hc
            exact hc
          rw [← Category.assoc (T.K'.obj.d (-2) (-1)), hd_t, Category.assoc]
          have hzX : IsZero ((singleZero.obj X).X (-2)) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X (-2) (by omega)
          have hinl : K.obj.d (-2) (-1) ≫
              (CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) =
              -(CochainComplex.mappingCone.inl s').v (-2) (-3) (by omega) ≫ M.d (-3) (-2) := by
            have h1 := CochainComplex.mappingCone.inl_v_d s' (-2) (-3) (-1) (by omega) (by omega)
            rw [hzX.eq_of_tgt (s'.f (-2)) 0, Limits.zero_comp, zero_sub] at h1
            have h2 := congrArg Neg.neg h1
            simpa [M, Preadditive.neg_comp] using h2.symm
          have hd_proj : M.d (-3) (-2) ≫ hM.proj (-2) = 0 := by
            have hd : M.d (-3) (-2) = hM.proj (-3) ≫ hM.incl (-2) := (hM.d_eq (-3)).symm
            rw [hd, Category.assoc, hM.zero (-2), Limits.comp_zero]
          have hzero : K.obj.d (-2) (-1) ≫
              (CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) ≫ hM.proj (-2) = 0 := by
            rw [← Category.assoc, hinl, Preadditive.neg_comp, Category.assoc, hd_proj,
              Limits.comp_zero, neg_zero]
          simp only [Preadditive.neg_comp, Preadditive.comp_neg]
          rw [← Category.assoc (K.obj.d (-2) (-1))
            ((CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) ≫ hM.proj (-2)),
            hzero, Limits.zero_comp, Limits.comp_zero, neg_zero]
        · by_cases hj0 : j = 0
          · subst hj0
            have hi : i = -1 := by omega
            subst hi
            simp only [show (0 : ℤ) ≠ -1 by omega, ↓reduceDIte, Category.assoc]
            have hd_t : T.K'.obj.d (-1) 0 ≫ eqToHom (T.hX_le0 0 le_rfl) =
                eqToHom (T.hX_le0 (-1) (by omega)) ≫ K.obj.d (-1) 0 := by
              have hc := ((BoundedComplexCategory.ι MetrizableLCA.{0}).map T.t).comm (-1) 0
              rw [T.ht_le0 (-1) (by omega), T.ht_le0 0 le_rfl] at hc
              exact hc
            rw [← Category.assoc (T.K'.obj.d (-1) 0), hd_t, Category.assoc]
            refine congrArg (eqToHom (T.hX_le0 (-1) (by omega)) ≫ ·) ?_
            simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
            have hcone_d :
                (CochainComplex.mappingCone.inl (singleZero.map e₀.i)).v 0 (-1) (by omega) ≫
                  (CochainComplex.mappingCone (singleZero.map e₀.i)).d (-1) 0 =
                (singleZero.map e₀.i).f 0 ≫
                  (CochainComplex.mappingCone.inr (singleZero.map e₀.i)).f 0 := by
              have h1 := CochainComplex.mappingCone.inl_v_d (singleZero.map e₀.i) 0 (-1) 1
                (by omega) (by omega)
              have hz1 : IsZero ((singleZero.obj (hM.Z (-1))).X 1) :=
                HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (hM.Z (-1)) 1
                  (by omega)
              rw [hz1.eq_of_src ((CochainComplex.mappingCone.inl (singleZero.map e₀.i)).v
                1 0 (by omega)) 0, Limits.comp_zero, sub_zero] at h1
              exact h1
            dsimp only [shortExactCone]
            rw [hcone_d]
            have hmap_i :
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z (-1))).inv ≫
                  (singleZero.map e₀.i).f 0 =
                e₀.i ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 e₀.middle).inv := by
              simp [singleZero, HomologicalComplex.single_map_f_self]
            have hmap_i_assoc :
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z (-1))).inv ≫
                  (singleZero.map e₀.i).f 0 ≫
                  (CochainComplex.mappingCone.inr (singleZero.map e₀.i)).f 0 =
                e₀.i ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 e₀.middle).inv ≫
                  (CochainComplex.mappingCone.inr (singleZero.map e₀.i)).f 0 := by
              rw [← Category.assoc, hmap_i, Category.assoc]
            rw [hmap_i_assoc]
            simp only [Preadditive.neg_comp, Category.assoc]
            have hMd : -(CochainComplex.mappingCone.inl s').v (-1) (-2) (by omega) ≫
                hM.proj (-2) ≫ e₀.i =
                K.obj.d (-1) 0 ≫ (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) := by
              rw [show hM.proj (-2) ≫ e₀.i = M.d (-2) (-1) from hM.d_eq (-2)]
              have h1 := CochainComplex.mappingCone.inl_v_d s' (-1) (-2) 0 (by omega) (by omega)
              have hzX1 : IsZero ((singleZero.obj X).X (-1)) :=
                HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X (-1) (by omega)
              rw [hzX1.eq_of_tgt (s'.f (-1)) 0, Limits.zero_comp, zero_sub] at h1
              have h2 := congrArg Neg.neg h1
              simpa [M, Preadditive.neg_comp] using h2
            rw [← Category.assoc (hM.proj (-2)) e₀.i,
              ← Category.assoc ((CochainComplex.mappingCone.inl s').v (-1) (-2) _),
              ← Preadditive.neg_comp, hMd, Category.assoc]
          · have hzCone : IsZero ((shortExactCone e₀).obj.X j) := by
              have h1 : IsZero ((singleZero.obj (hM.Z (-1))).X (j + 1)) :=
                HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (hM.Z (-1)) (j + 1)
                  (by omega)
              have h2 : IsZero ((singleZero.obj e₀.middle).X j) :=
                HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 e₀.middle j
                  (by omega)
              refine (Limits.IsZero.iff_id_eq_zero _).mpr ?_
              have hid := Cochain.congr_v
                (CochainComplex.mappingCone.id (singleZero.map e₀.i)) j j (add_zero j)
              rw [Cochain.add_v,
                Cochain.comp_v _ _ (add_neg_cancel 1) j (j + 1) j (by omega) (by omega),
                Cochain.comp_v _ _ (add_zero 0) j j j (add_zero j) (add_zero j),
                Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f,
                h1.eq_of_src ((CochainComplex.mappingCone.inl _).v (j + 1) j (by omega)) 0,
                h2.eq_of_src ((CochainComplex.mappingCone.inr _).f j) 0,
                Limits.comp_zero, Limits.comp_zero, add_zero] at hid
              exact hid.symm
            exact hzCone.eq_of_tgt _ _ }

private lemma surjAlpha_delta {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hsW : MVerdierW (MHomotopyQ.map s))
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    surjAlpha s hsW hM ≫ shortExactConeDelta (surjShortExact0 s hM) =
      (TruncLE1.build s hsW hM).t ≫ truncLENeg1Proj K ≫ surjQL s hM := by
  let T := TruncLE1.build s hsW hM
  let e₀ := surjShortExact0 s hM
  let eShift := ((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso (1 : ℤ)).symm.app
    (heartToBoundedComplex.obj (hM.Z (-1)))
  apply (BoundedComplexCategory.ι MetrizableLCA.{0}).map_injective
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi1 : i = -1
  · subst hi1
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      T.ht_le0 (-1) (by omega)]
    dsimp only [surjAlpha, shortExactConeDelta, truncLENeg1Proj, surjQL, surjQLRaw, surjEZ1,
      BoundedComplexCategory.ι, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
      HomologicalComplex.comp_f]
    simp only [↓reduceDIte, show (-1 : ℤ) ≤ -1 by omega, Category.assoc]
    refine congrArg (eqToHom (T.hX_le0 (-1) (by omega)) ≫ ·) ?_
    simp only [eqToHom_refl, Category.id_comp, Preadditive.neg_comp]
    rw [← Category.assoc ((CochainComplex.mappingCone.inl (singleZero.map e₀.i)).v 0 (-1) _),
      CochainComplex.mappingCone.inl_v_triangle_mor₃_f (singleZero.map e₀.i) 0 (-1) (by omega)]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.assoc]
    simp [truncLENeg1, truncLENeg1Raw]
  · have hzT : IsZero ((((heartToBoundedComplex.obj (hM.Z (-1)))⟦(1 : ℤ)⟧).obj).X i) :=
      (isZero_singleZero_shift (hM.Z (-1)) 1 i (by omega)).of_iso
        ((HomologicalComplex.eval MetrizableLCA.{0} (ComplexShape.up ℤ) i).mapIso eShift.symm)
    exact hzT.eq_of_tgt _ _

private lemma surjAlpha_proj {X : MetrizableLCA.{0}}
    {K : BoundedComplexCategory MetrizableLCA.{0}}
    (s : K ⟶ heartToBoundedComplex.obj X)
    (hsW : MVerdierW (MHomotopyQ.map s))
    (hM : ExactAcyclicWithCyclesData MetrizableLCA.{0}
      (CochainComplex.mappingCone ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s))) :
    MHomotopyQ.map (surjAlpha s hsW hM ≫ shortExactConeProj (surjShortExact0 s hM)) =
      MHomotopyQ.map ((TruncLE1.build s hsW hM).t ≫ s ≫
        heartToBoundedComplex.map
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫
            (SingleZeroConeData.mkOfData
              ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s) hM).j)) := by
  let s' : K.obj ⟶ singleZero.obj X := (BoundedComplexCategory.ι MetrizableLCA.{0}).map s
  let M := CochainComplex.mappingCone s'
  let D := SingleZeroConeData.mkOfData s' hM
  let T := TruncLE1.build s hsW hM
  let e₀ := surjShortExact0 s hM
  let j₀ : X ⟶ hM.Z 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ D.j
  have hj₀_f0 : (singleZero.map j₀).f 0 =
      D.j ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z 0)).inv := by
    simp [j₀, singleZero, HomologicalComplex.single_map_f_self]
  let lhs : T.K'.obj ⟶ singleZero.obj (hM.Z 0) :=
    (BoundedComplexCategory.ι MetrizableLCA.{0}).map (surjAlpha s hsW hM ≫ shortExactConeProj e₀)
  let rhs : T.K'.obj ⟶ singleZero.obj (hM.Z 0) :=
    (BoundedComplexCategory.ι MetrizableLCA.{0}).map (T.t ≫ s ≫ heartToBoundedComplex.map j₀)
  let h_hom : ∀ i j : ℤ, T.K'.obj.X i ⟶ (singleZero.obj (hM.Z 0)).X j := fun i j =>
    if hi : i = 1 then
      if hj : j = 0 then
        eqToHom (by rw [hi]) ≫ T.eX1.hom ≫ (-T.iB) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z 0)).inv ≫
          eqToHom (by rw [hj])
      else 0
    else 0
  let htpy : Homotopy lhs rhs :=
    { hom := h_hom
      zero := fun i j hij => by
        have hne : ¬(i = 1 ∧ j = 0) := by
          rintro ⟨rfl, rfl⟩
          exact hij (by simp [ComplexShape.up_Rel])
        by_cases hi : i = 1
        · have hj : j ≠ 0 := fun h => hne ⟨hi, h⟩
          simp [h_hom, hi, hj]
        · simp [h_hom, hi]
      comm := fun i => by
        by_cases hi : i = 0
        · subst hi
          rw [prevD_eq _ (show (-1 : ℤ) + 1 = 0 by omega),
            dNext_eq _ (show (0 : ℤ) + 1 = 1 by omega)]
          have hz : IsZero ((singleZero.obj (hM.Z 0)).X (-1)) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (hM.Z 0) (-1) (by omega)
          rw [hz.eq_of_tgt (h_hom 0 (-1)) 0, Limits.zero_comp, add_zero]
          simp only [h_hom, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
            Preadditive.neg_comp, Preadditive.comp_neg]
          have hd01 : T.K'.obj.d 0 1 ≫ T.eX1.hom =
              eqToHom (T.hX_le0 0 le_rfl) ≫
                (-(CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫
                  hM.proj (-1) ≫ T.qB) := by
            have := congrArg (eqToHom (T.hX_le0 0 le_rfl) ≫ ·) T.d01_eq
            simpa [s', Category.assoc] using this
          rw [← Category.assoc (T.K'.obj.d 0 1), hd01, Category.assoc, Preadditive.neg_comp,
            Preadditive.comp_neg, neg_neg, Category.assoc, Category.assoc,
            ← Category.assoc T.qB T.iB]
          have hqB_iB : T.qB ≫ T.iB = 𝟙 (hM.Z 0) - D.r ≫ D.j :=
            eq_sub_of_add_eq T.qB_iB_add
          rw [hqB_iB, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
            Preadditive.comp_sub, Preadditive.comp_sub]
          have hterm2 :
              (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫
                hM.proj (-1) ≫ D.r = s'.f 0 := by
            have h1 : (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫
                M.d (-1) 0 ≫ (CochainComplex.mappingCone.snd s').v 0 0 (add_zero 0) =
                s'.f 0 := by
              rw [CochainComplex.mappingCone.d_snd_v s' (-1) 0 (by omega),
                Preadditive.comp_add,
                CochainComplex.mappingCone.inl_v_fst_v_assoc,
                CochainComplex.mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, add_zero]
            have hDr : hM.proj (-1) ≫ D.r =
                M.d (-1) 0 ≫ (CochainComplex.mappingCone.snd s').v 0 0 (add_zero 0) := by
              change hM.proj (-1) ≫ hM.incl 0 ≫
                (CochainComplex.mappingCone.snd s').v 0 0 (add_zero 0) = _
              rw [← Category.assoc, show hM.proj (-1) ≫ hM.incl 0 = M.d (-1) 0 from hM.d_eq (-1)]
            rw [hDr]
            exact h1
          have hlhs : lhs.f 0 =
              eqToHom (T.hX_le0 0 le_rfl) ≫
                (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫
                hM.proj (-1) ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z 0)).inv := by
            dsimp only [lhs]
            rw [Functor.map_comp, HomologicalComplex.comp_f]
            dsimp only [surjAlpha, shortExactConeProj, e₀, BoundedComplexCategory.ι,
              ObjectProperty.ι_map, ObjectProperty.homMk_hom]
            simp only [show (0 : ℤ) ≠ -1 by omega, ↓reduceDIte, Category.assoc,
              eqToHom_refl, Category.comp_id, CochainComplex.mappingCone.inr_f_snd_v_assoc,
              singleZero, HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc]
            simp only [surjShortExact0]
            rfl
          have hrhs : rhs.f 0 =
              eqToHom (T.hX_le0 0 le_rfl) ≫ s'.f 0 ≫ D.j ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z 0)).inv := by
            change ((BoundedComplexCategory.ι MetrizableLCA.{0}).map T.t).f 0 ≫
              s'.f 0 ≫ (singleZero.map j₀).f 0 = _
            rw [T.ht_le0 0 le_rfl, hj₀_f0]
          have hterm2_assoc :
              (CochainComplex.mappingCone.inl s').v 0 (-1) (by omega) ≫
                (hM.proj (-1) ≫ D.r) ≫ D.j ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z 0)).inv =
              s'.f 0 ≫ D.j ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (hM.Z 0)).inv := by
            rw [← Category.assoc ((CochainComplex.mappingCone.inl s').v 0 (-1) _),
              ← Category.assoc ((CochainComplex.mappingCone.inl s').v 0 (-1) _),
              Category.assoc _ (hM.proj (-1)), hterm2]
          rw [hlhs, hrhs, Category.assoc D.r D.j, ← Category.assoc (hM.proj (-1)) D.r,
            hterm2_assoc]
          abel
        · have hz : IsZero ((singleZero.obj (hM.Z 0)).X i) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (hM.Z 0) i hi
          exact hz.eq_of_tgt _ _ }
  apply (BoundedHomotopyCategory.ι MetrizableLCA.{0}).map_injective
  exact HomotopyCategory.eq_of_homotopy _ _ htpy

/-- For every `n : ℕ`, the comparison map
`yonedaExtToDerivedHom X Y n : Ext^n_Yoneda(X, Y) →+ Hom(X[0], Y[n])` is surjective. -/
theorem yonedaExtToDerivedHom_surjective (X Y : MetrizableLCA.{0}) (n : ℕ) :
    Function.Surjective (yonedaExtToDerivedHom X Y n) := by
  induction n generalizing X with
  | zero =>
      intro φ
      obtain ⟨g, hg⟩ := heartEmbeddingVerdier.map_surjective
        (φ ≫ (shiftFunctorZero MVerdierCategory ℤ).hom.app (heartEmbeddingVerdier.obj Y))
      refine ⟨ULift.up g, ?_⟩
      change heartEmbeddingVerdier.map g ≫
        (shiftFunctorZero MVerdierCategory ℤ).inv.app (heartEmbeddingVerdier.obj Y) = φ
      rw [hg, Category.assoc, Iso.hom_inv_id_app]
      simp
  | succ n ih =>
      intro φ
      let B_obj : BoundedComplexCategory MetrizableLCA.{0} :=
        (heartToBoundedComplex.obj Y)⟦((n + 1 : ℕ) : ℤ)⟧
      obtain ⟨K, s, f, ⟨hM⟩, hsW, hsf⟩ :=
        exists_complex_rightFraction (K₀ := heartToBoundedComplex.obj X) (L₀ := B_obj)
          (φ ≫ (heartShiftIso Y ((n + 1 : ℕ) : ℤ)).hom)
      let D := SingleZeroConeData.mkOfData ((BoundedComplexCategory.ι MetrizableLCA.{0}).map s) hM
      let T := TruncLE1.build s hsW hM
      let e₀ := surjShortExact0 s hM
      let j₀ : X ⟶ hM.Z 0 :=
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ D.j
      let e₁ : ShortExactExtension (C := MetrizableLCA.{0}) X (hM.Z (-1)) :=
        MetrizableLCA.shortExactExtensionPullback e₀ j₀
      have he₁ : shortExactConnecting e₁ =
          heartEmbeddingVerdier.map j₀ ≫ shortExactConnecting e₀ := by
        have hpd := MetrizableLCA.shortExactExtensionPullbackData e₀ j₀
        have h1 := shortExactConnecting_natural j₀ (𝟙 (hM.Z (-1))) hpd.middleMap
          (by simpa using hpd.i_map) hpd.map_p
        simpa using h1
      have hB_zero : ∀ i : ℤ, ¬(i ≤ -1) → IsZero (B_obj.obj.X i) := by
        intro i hi
        exact (isZero_singleZero_shift Y ((n + 1 : ℕ) : ℤ) i (by omega)).of_iso
          ((HomologicalComplex.eval MetrizableLCA.{0} (ComplexShape.up ℤ) i).mapIso
            (((BoundedComplexCategory.ι MetrizableLCA.{0}).commShiftIso ((n + 1 : ℕ) : ℤ)).app
              (heartToBoundedComplex.obj Y)))
      let π_K : K ⟶ truncLENeg1 K := truncLENeg1Proj K
      let f_L : truncLENeg1 K ⟶ B_obj := truncLENeg1Factor f hB_zero
      have hπf : π_K ≫ f_L = f := truncLENeg1Proj_comp_factor f hB_zero
      let q_L := surjQL s hM
      have : IsIso (MVerdierQ.map (MHomotopyQ.map q_L)) := surjQL_isIso s hM
      have : IsIso (MVerdierQ.map (MHomotopyQ.map T.t)) := T.ht_isIso
      have : IsIso (MVerdierQ.map (MHomotopyQ.map s)) :=
        Localization.inverts MVerdierQ MVerdierW _ hsW
      let α := surjAlpha s hsW hM
      have hα_delta : α ≫ shortExactConeDelta e₀ = T.t ≫ π_K ≫ q_L := surjAlpha_delta s hsW hM
      have hα_proj : MHomotopyQ.map (α ≫ shortExactConeProj e₀) =
          MHomotopyQ.map (T.t ≫ s ≫ heartToBoundedComplex.map j₀) := surjAlpha_proj s hsW hM
      let ψ_shifted : (heartEmbeddingVerdier.obj (hM.Z (-1)))⟦(1 : ℤ)⟧ ⟶
          (heartEmbeddingVerdier.obj Y)⟦((n + 1 : ℕ) : ℤ)⟧ :=
        (heartShiftIso (hM.Z (-1)) 1).hom ≫
          inv (MVerdierQ.map (MHomotopyQ.map q_L)) ≫
          MVerdierQ.map (MHomotopyQ.map f_L) ≫
          (heartShiftIso Y ((n + 1 : ℕ) : ℤ)).inv
      obtain ⟨ψ, hψ⟩ := (shiftFunctor MVerdierCategory (1 : ℤ)).map_surjective
        (ψ_shifted ≫
          (shiftFunctorAdd' MVerdierCategory (n : ℤ) (1 : ℤ) ((n + 1 : ℕ) : ℤ)
            (by omega)).hom.app (heartEmbeddingVerdier.obj Y))
      have hψ_eq : ψ⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' MVerdierCategory (n : ℤ) (1 : ℤ) ((n + 1 : ℕ) : ℤ)
            (by omega)).inv.app (heartEmbeddingVerdier.obj Y) = ψ_shifted := by
        rw [hψ, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      have hφ_eq : φ = shortExactConnecting e₁ ≫ ψ_shifted := by
        have hts_iso : IsIso (MVerdierQ.map (MHomotopyQ.map (T.t ≫ s))) := by
          rw [Functor.map_comp, Functor.map_comp]
          infer_instance
        rw [← cancel_epi (MVerdierQ.map (MHomotopyQ.map (T.t ≫ s))), he₁]
        calc
          MVerdierQ.map (MHomotopyQ.map (T.t ≫ s)) ≫ φ
              = MVerdierQ.map (MHomotopyQ.map T.t) ≫
                  (MVerdierQ.map (MHomotopyQ.map s) ≫
                    (φ ≫ (heartShiftIso Y ((n + 1 : ℕ) : ℤ)).hom)) ≫
                  (heartShiftIso Y ((n + 1 : ℕ) : ℤ)).inv := by
                simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = MVerdierQ.map (MHomotopyQ.map (T.t ≫ f)) ≫
                (heartShiftIso Y ((n + 1 : ℕ) : ℤ)).inv := by
                rw [hsf, ← Category.assoc, ← MVerdierQ.map_comp, ← MHomotopyQ.map_comp]
          _ = MVerdierQ.map (MHomotopyQ.map (T.t ≫ π_K ≫ q_L)) ≫
                inv (MVerdierQ.map (MHomotopyQ.map q_L)) ≫
                MVerdierQ.map (MHomotopyQ.map f_L) ≫
                (heartShiftIso Y ((n + 1 : ℕ) : ℤ)).inv := by
                rw [← hπf]
                simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
          _ = MVerdierQ.map (MHomotopyQ.map (α ≫ shortExactConeDelta e₀)) ≫
                (heartShiftIso (hM.Z (-1)) 1).inv ≫ ψ_shifted := by
                rw [hα_delta]
                dsimp only [ψ_shifted]
                simp only [Iso.inv_hom_id_assoc]
          _ = MVerdierQ.map (MHomotopyQ.map (α ≫ shortExactConeProj e₀)) ≫
                shortExactConnecting e₀ ≫ ψ_shifted := by
                dsimp only [shortExactConnecting]
                simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
          _ = MVerdierQ.map (MHomotopyQ.map (T.t ≫ s)) ≫
                (heartEmbeddingVerdier.map j₀ ≫ shortExactConnecting e₀) ≫ ψ_shifted := by
                rw [hα_proj]
                simp only [heartEmbeddingVerdier, heartToBoundedHomotopy, Functor.comp_map,
                  Functor.map_comp, Category.assoc]
      obtain ⟨y, hy⟩ := ih (hM.Z (-1)) ψ
      cases n with
      | zero =>
          refine ⟨YonedaExt.ofExtension (C := MetrizableLCA.{0})
            (YonedaExtension.cons e₁ (YonedaExtension.ofHom y.down)), ?_⟩
          rw [yonedaExtToDerivedHom_ofExtension, yonedaExtensionToDerivedHom_cons]
          change shortExactConnecting e₁ ≫
              (yonedaExtToDerivedHom (hM.Z (-1)) Y 0 y)⟦(1 : ℤ)⟧' ≫ _ = φ
          rw [hy, hψ_eq, hφ_eq]
      | succ n' =>
          refine ⟨YonedaExt.yonedaProduct (X := X) (Y := hM.Z (-1)) (Z := Y) 0 n'
            (YonedaExt.ofExtension (C := MetrizableLCA.{0}) e₁.toYonedaExtension) y, ?_⟩
          rw [yonedaExtToDerivedHom_yonedaProduct, yonedaExtToDerivedHom_ofShortExact, hy]
          simpa [hφ_eq] using congrArg (shortExactConnecting e₁ ≫ ·) hψ_eq

/-- Degree-1 additive isomorphism between `MetrizableLCA.yonedaExt X Y 1` and
`heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦(1 : ℤ)⟧`. -/
noncomputable def yonedaExtOneAddEquivDerivedHom (X Y : MetrizableLCA.{0}) :
    MetrizableLCA.yonedaExt X Y 1 ≃+
      (heartEmbeddingVerdier.obj X ⟶ (heartEmbeddingVerdier.obj Y)⟦(1 : ℤ)⟧) :=
  AddEquiv.ofBijective (yonedaExtToDerivedHom X Y 1)
    ⟨yonedaExtOne_injective X Y, yonedaExtToDerivedHom_surjective X Y 1⟩

end YonedaExtComparison

end Derived
end LeanLCAExactChallenge
