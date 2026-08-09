/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGEnrichedShift
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientEnrichedNaturalTransformationElements

/-!
# Cancellation isomorphisms for enriched shifts

The concrete objects used by the corrected quotient shift are nested cochain shifts.  This
module records their canonical cancellation isomorphisms inside the bounded-complex category
and the naturality and triangle equations needed for the shift/unshift adjunction.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-- Shifting a bounded complex by `a` and then by `-a` canonically returns the original
bounded complex. -/
noncomputable def dgEnrichedShiftCancellationIso
    (K : ComplexCategory) (a : ℤ) :
    dgEnrichedShiftObject (dgEnrichedShiftObject K a) (-a) ≅ K :=
  (boundedCochainComplex MetrizableLCA.{0}).isoMk
    ((shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
      a (-a) (add_neg_cancel a)).app K.obj)

/-- Shifting by `-a` and then by `a` canonically returns the original bounded complex. -/
noncomputable def dgEnrichedUnshiftCancellationIso
    (K : ComplexCategory) (a : ℤ) :
    dgEnrichedShiftObject (dgEnrichedShiftObject K (-a)) a ≅ K :=
  (boundedCochainComplex MetrizableLCA.{0}).isoMk
    ((shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
      (-a) a (neg_add_cancel a)).app K.obj)

/-- The shift cancellation isomorphism is natural in bounded-complex morphisms. -/
@[reassoc]
theorem dgEnrichedShiftCancellationIso_naturality
    {K L : ComplexCategory} (f : K ⟶ L) (a : ℤ) :
    (dgEnrichedShiftCancellationIso K a).inv.hom ≫
        ((f.hom⟦a⟧')⟦-a⟧') ≫
          (dgEnrichedShiftCancellationIso L a).hom.hom =
      f.hom := by
  change
    (shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
        a (-a) (add_neg_cancel a)).inv.app K.obj ≫
      ((f.hom⟦a⟧')⟦-a⟧') ≫
        (shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
          a (-a) (add_neg_cancel a)).hom.app L.obj = f.hom
  exact shiftFunctorCompIsoId_naturality_1
    (C := CochainComplex MetrizableLCA.{0} ℤ) a (-a) (add_neg_cancel a)
    (f := f.hom)

/-- The unshift cancellation isomorphism is natural in bounded-complex morphisms. -/
@[reassoc]
theorem dgEnrichedUnshiftCancellationIso_naturality
    {K L : ComplexCategory} (f : K ⟶ L) (a : ℤ) :
    (dgEnrichedUnshiftCancellationIso K a).inv.hom ≫
        ((f.hom⟦-a⟧')⟦a⟧') ≫
          (dgEnrichedUnshiftCancellationIso L a).hom.hom =
      f.hom := by
  change
    (shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
        (-a) a (neg_add_cancel a)).inv.app K.obj ≫
      ((f.hom⟦-a⟧')⟦a⟧') ≫
        (shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
          (-a) a (neg_add_cancel a)).hom.app L.obj = f.hom
  exact shiftFunctorCompIsoId_naturality_1
    (C := CochainComplex MetrizableLCA.{0} ℤ) (-a) a (neg_add_cancel a)
    (f := f.hom)

/-- The two cancellation isomorphisms satisfy the shift triangle identity. -/
@[reassoc]
theorem dgEnrichedShiftCancellationIso_triangle
    (K : ComplexCategory) (a : ℤ) :
    ((dgEnrichedShiftCancellationIso K a).inv.hom⟦a⟧') ≫
        (dgEnrichedUnshiftCancellationIso (dgEnrichedShiftObject K a) a).hom.hom =
      𝟙 (dgEnrichedShiftObject K a).obj := by
  change
    ((shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
      a (-a) (add_neg_cancel a)).inv.app K.obj)⟦a⟧' ≫
      (shiftFunctorCompIsoId (CochainComplex MetrizableLCA.{0} ℤ)
        (-a) a (neg_add_cancel a)).hom.app (K.obj⟦a⟧) = 𝟙 (K.obj⟦a⟧)
  exact shift_equiv_triangle a K.obj

/-- Applying the signed simultaneous shift by `a` and then by `-a` is conjugation by the
canonical cancellation isomorphisms. -/
theorem dgEnrichedShiftCochainLinearMap_cancel
    (K L : ComplexCategory) (a n : ℤ)
    (γ : CochainComplex.HomComplex.Cochain K.obj L.obj n) :
    dgEnrichedShiftCochainLinearMap
        (dgEnrichedShiftObject K a) (dgEnrichedShiftObject L a) (-a) n
        (dgEnrichedShiftCochainLinearMap K L a n γ) =
      ((CochainComplex.HomComplex.Cochain.ofHom
          (dgEnrichedShiftCancellationIso K a).hom.hom).comp γ
            (by omega : 0 + n = n)).comp
        (CochainComplex.HomComplex.Cochain.ofHom
          (dgEnrichedShiftCancellationIso L a).inv.hom)
            (by omega : n + 0 = n) := by
  change (-a * n).negOnePow •
      ((a * n).negOnePow • γ.shift a).shift (-a) = _
  rw [CochainComplex.HomComplex.Cochain.shift_units_smul, smul_smul,
    ← Int.negOnePow_add]
  have hsign : (-a * n + a * n) = 0 := by ring
  rw [hsign, Int.negOnePow_zero, one_smul]
  apply CochainComplex.HomComplex.Cochain.ext
  intro i j hij
  subst j
  rw [CochainComplex.HomComplex.Cochain.shift_v (γ.shift a) (-a)
      i (i + n) rfl (i - a) (i + n - a) (by omega) (by omega),
    CochainComplex.HomComplex.Cochain.shift_v γ a
      (i - a) (i + n - a) (by omega) i (i + n) (by omega) (by omega)]
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (by omega : n + 0 = n)
      i (i + n) (i + n) rfl (by omega),
    CochainComplex.HomComplex.Cochain.comp_v _ _ (by omega : 0 + n = n)
      i i (i + n) (by omega) rfl]
  simp only [CochainComplex.HomComplex.Cochain.ofHom_v]
  simp [dgEnrichedShiftCancellationIso, shiftFunctorCompIsoId,
    CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctorAdd'_hom_app_f',
    CochainComplex.shiftFunctorZero_inv_app_f,
    CochainComplex.shiftFunctorZero_hom_app_f,
    HomologicalComplex.XIsoOfEq, add_assoc]
  congr 1

/-- Applying the signed simultaneous unshift by `a` and then shift by `a` is conjugation by
the corresponding cancellation isomorphisms. -/
theorem dgEnrichedUnshiftCochainLinearMap_cancel
    (K L : ComplexCategory) (a n : ℤ)
    (γ : CochainComplex.HomComplex.Cochain K.obj L.obj n) :
    dgEnrichedShiftCochainLinearMap
        (dgEnrichedShiftObject K (-a)) (dgEnrichedShiftObject L (-a)) a n
        (dgEnrichedShiftCochainLinearMap K L (-a) n γ) =
      ((CochainComplex.HomComplex.Cochain.ofHom
          (dgEnrichedUnshiftCancellationIso K a).hom.hom).comp γ
            (by omega : 0 + n = n)).comp
        (CochainComplex.HomComplex.Cochain.ofHom
          (dgEnrichedUnshiftCancellationIso L a).inv.hom)
            (by omega : n + 0 = n) := by
  change (a * n).negOnePow •
      (((-a) * n).negOnePow • γ.shift (-a)).shift a = _
  rw [CochainComplex.HomComplex.Cochain.shift_units_smul, smul_smul,
    ← Int.negOnePow_add]
  have hsign : (a * n + (-a) * n) = 0 := by ring
  rw [hsign, Int.negOnePow_zero, one_smul]
  apply CochainComplex.HomComplex.Cochain.ext
  intro i j hij
  subst j
  rw [CochainComplex.HomComplex.Cochain.shift_v (γ.shift (-a)) a
      i (i + n) rfl (i + a) (i + n + a) (by omega) (by omega),
    CochainComplex.HomComplex.Cochain.shift_v γ (-a)
      (i + a) (i + n + a) (by omega) i (i + n) (by omega) (by omega)]
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (by omega : n + 0 = n)
      i (i + n) (i + n) rfl (by omega),
    CochainComplex.HomComplex.Cochain.comp_v _ _ (by omega : 0 + n = n)
      i i (i + n) (by omega) rfl]
  simp only [CochainComplex.HomComplex.Cochain.ofHom_v]
  simp [dgEnrichedUnshiftCancellationIso, shiftFunctorCompIsoId,
    CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctorAdd'_hom_app_f',
    CochainComplex.shiftFunctorZero_inv_app_f,
    CochainComplex.shiftFunctorZero_hom_app_f,
    HomologicalComplex.XIsoOfEq, add_assoc]

namespace DrinfeldWord

open Opposite
open scoped MonoidalCategory

/-- The coefficient-changed Hom map of shift followed by unshift has the expected
elementwise formula. -/
@[simp]
theorem originalCoefficientDGShiftMap_cancel_f_apply
    (K L : ComplexCategory) (a n : ℤ)
    (γ : (dgHomZModuleCochainComplex K L).X n) :
    ConcreteCategory.hom ((originalCoefficientDGShiftMap K L a ≫
      originalCoefficientDGShiftMap
        (dgEnrichedShiftObject K a) (dgEnrichedShiftObject L a) (-a)).f n)
        (ULift.up (ULift.up γ)) =
      ULift.up (ULift.up
        (dgEnrichedShiftCochainLinearMap
          (dgEnrichedShiftObject K a) (dgEnrichedShiftObject L a) (-a) n
          (dgEnrichedShiftCochainLinearMap K L a n γ))) := by
  rfl

/-- The coefficient-changed Hom map of unshift followed by shift has the expected
elementwise formula. -/
@[simp]
theorem originalCoefficientDGUnshiftMap_cancel_f_apply
    (K L : ComplexCategory) (a n : ℤ)
    (γ : (dgHomZModuleCochainComplex K L).X n) :
    ConcreteCategory.hom ((originalCoefficientDGShiftMap K L (-a) ≫
      originalCoefficientDGShiftMap
        (dgEnrichedShiftObject K (-a)) (dgEnrichedShiftObject L (-a)) a).f n)
        (ULift.up (ULift.up γ)) =
      ULift.up (ULift.up
        (dgEnrichedShiftCochainLinearMap
          (dgEnrichedShiftObject K (-a)) (dgEnrichedShiftObject L (-a)) a n
          (dgEnrichedShiftCochainLinearMap K L (-a) n γ))) := by
  rfl

/-- A bounded-complex morphism, regarded as a degree-zero element of its
coefficient-changed DG Hom complex. -/
def originalCoefficientDGMorphismElementSpan
    {K L : ComplexCategory} (f : K ⟶ L) :
    𝟙_ (ModuleCat.{1} QuotientCoefficientRing) ⟶
      (OriginalCoefficientCochainComplex K L).X 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton QuotientCoefficientRing _
    (ULift.up (ULift.up (CochainComplex.HomComplex.Cochain.ofHom f.hom))))

/-- A bounded-complex morphism is closed in degree zero. -/
lemma originalCoefficientDGMorphismElementSpan_d
    {K L : ComplexCategory} (f : K ⟶ L) :
    originalCoefficientDGMorphismElementSpan f ≫
      (OriginalCoefficientCochainComplex K L).d 0 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.down_injective
  apply ULift.down_injective
  change ((dgHomZModuleCochainComplex K L).d 0 1).hom
    (x.down • CochainComplex.HomComplex.Cochain.ofHom f.hom) = 0
  calc
    _ = x.down • ((dgHomZModuleCochainComplex K L).d 0 1).hom
        (CochainComplex.HomComplex.Cochain.ofHom f.hom) :=
      ((dgHomZModuleCochainComplex K L).d 0 1).hom.toAddMonoidHom.map_zsmul _ _
    _ = 0 := by
      change x.down • CochainComplex.HomComplex.δ 0 1
        (CochainComplex.HomComplex.Cochain.ofHom f.hom) = 0
      rw [CochainComplex.HomComplex.δ_ofHom, zsmul_zero]

/-- A bounded-complex morphism as a map from the monoidal unit into its
coefficient-changed DG Hom complex. -/
def originalCoefficientDGMorphismElementMap
    {K L : ComplexCategory} (f : K ⟶ L) :
    𝟙_ QuotientDGCochain ⟶ OriginalCoefficientCochainComplex K L :=
  HomologicalComplex.mkHomFromSingle
    (originalCoefficientDGMorphismElementSpan f) (by
      rintro _ rfl
      exact originalCoefficientDGMorphismElementSpan_d f)

@[simp]
theorem originalCoefficientDGMorphismElementMap_element
    {K L : ComplexCategory} (f : K ⟶ L) :
    ((originalCoefficientDGMorphismElementMap f).f 0).hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (ModuleCat.{1} QuotientCoefficientRing))).inv.hom 1) =
      ULift.up (ULift.up (CochainComplex.HomComplex.Cochain.ofHom f.hom)) := by
  unfold originalCoefficientDGMorphismElementMap
  rw [HomologicalComplex.mkHomFromSingle_f]
  change (originalCoefficientDGMorphismElementSpan f).hom 1 = _
  exact LinearMap.toSpanSingleton_apply_one _ _ _

/-- Homogeneous enriched composition in the original coefficient-changed DG category is
the concrete Hom-complex composition component. -/
theorem originalCoefficientDGComposeElement_eq
    (X Y Z : OriginalCoefficientDGCategory) (p q n : ℤ) (h : p + q = n)
    (x : (X ⟶[QuotientDGCochain] Y).X p)
    (y : (Y ⟶[QuotientDGCochain] Z).X q) :
    quotientDGComposeElement X Y Z p q n h x y =
      (originalDGCompositionComponent Z.unop Y.unop X.unop h).hom
        (x ⊗ₜ[QuotientCoefficientRing] y) := by
  unfold quotientDGComposeElement
  change ((HomologicalComplex.ιTensorObj
      (OriginalCoefficientCochainComplex Y.unop X.unop)
      (OriginalCoefficientCochainComplex Z.unop Y.unop)
      p q n h ≫ (OriginalCoefficientDGComposition
        Z.unop Y.unop X.unop).f n).hom)
      (x ⊗ₜ[QuotientCoefficientRing] y) = _
  rw [ιTensorObj_originalDGComposition]

/-- The original enriched shift followed by its inverse shift. -/
noncomputable def originalCoefficientDGEnrichedShiftThenUnshift (a : ℤ) :
    EnrichedFunctor QuotientDGCochain
      OriginalCoefficientDGCategory OriginalCoefficientDGCategory :=
  EnrichedFunctor.comp QuotientDGCochain
    (originalCoefficientDGEnrichedShift a)
    (originalCoefficientDGEnrichedShift (-a))

/-- The original enriched unshift followed by shift. -/
noncomputable def originalCoefficientDGEnrichedUnshiftThenShift (a : ℤ) :
    EnrichedFunctor QuotientDGCochain
      OriginalCoefficientDGCategory OriginalCoefficientDGCategory :=
  EnrichedFunctor.comp QuotientDGCochain
    (originalCoefficientDGEnrichedShift (-a))
    (originalCoefficientDGEnrichedShift a)

/-- Substituting `-a` in shift-then-unshift gives unshift-then-shift. -/
theorem originalCoefficientDGEnrichedShiftThenUnshift_neg (a : ℤ) :
    originalCoefficientDGEnrichedShiftThenUnshift (-a) =
      originalCoefficientDGEnrichedUnshiftThenShift a := by
  apply EnrichedFunctor.ext
  · intro K L
    dsimp [originalCoefficientDGEnrichedShiftThenUnshift,
      originalCoefficientDGEnrichedUnshiftThenShift,
      EnrichedFunctor.comp, originalCoefficientDGEnrichedShift]
    simp
  · intro K
    change Opposite.op (dgEnrichedShiftObject
        (dgEnrichedShiftObject K.unop (-a)) (-(-a))) =
      Opposite.op (dgEnrichedShiftObject
        (dgEnrichedShiftObject K.unop (-a)) a)
    rw [neg_neg]

/-- The canonical enriched unit from the identity to shift followed by unshift. -/
noncomputable def originalCoefficientDGEnrichedShiftUnit (a : ℤ) :
    QuotientDGUnitGradedNatTrans
      (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory)
      (originalCoefficientDGEnrichedShiftThenUnshift a) :=
  quotientDGUnitGradedNatTransOfElements
    (fun K ↦ originalCoefficientDGMorphismElementMap
      (dgEnrichedShiftCancellationIso K.unop a).hom)
    (fun X Y p x ↦ by
      rw [originalCoefficientDGComposeElement_eq,
        originalCoefficientDGComposeElement_eq]
      rcases x with ⟨x⟩
      rcases x with ⟨x⟩
      dsimp only [EnrichedFunctor.id,
        originalCoefficientDGEnrichedShiftThenUnshift,
        EnrichedFunctor.comp, originalCoefficientDGEnrichedShift]
      erw [originalCoefficientDGMorphismElementMap_element,
        originalCoefficientDGMorphismElementMap_element]
      simp only [HomologicalComplex.id_f, ModuleCat.id_apply]
      erw [originalCoefficientDGShiftMap_cancel_f_apply]
      erw [originalDGCompositionComponent_tmul,
        originalDGCompositionComponent_tmul,
        dgCochainCompTensorReversed_tmul,
        dgCochainCompTensorReversed_tmul]
      apply ULift.down_injective
      apply ULift.down_injective
      rw [dgEnrichedShiftCochainLinearMap_cancel]
      rw [CochainComplex.HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
      rw [← CochainComplex.HomComplex.Cochain.ofHom_comp]
      simp)

/-- The inverse of the canonical enriched shift-unit transformation. -/
noncomputable def originalCoefficientDGEnrichedShiftUnitInv (a : ℤ) :
    QuotientDGUnitGradedNatTrans
      (originalCoefficientDGEnrichedShiftThenUnshift a)
      (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory) :=
  quotientDGUnitGradedNatTransOfElements
    (fun K ↦ originalCoefficientDGMorphismElementMap
      (dgEnrichedShiftCancellationIso K.unop a).inv)
    (fun X Y p x ↦ by
      change ComplexCategoryᵒᵖ at X Y
      rw [originalCoefficientDGComposeElement_eq,
        originalCoefficientDGComposeElement_eq]
      rcases x with ⟨x⟩
      rcases x with ⟨x⟩
      dsimp only [EnrichedFunctor.id,
        originalCoefficientDGEnrichedShiftThenUnshift,
        EnrichedFunctor.comp, originalCoefficientDGEnrichedShift]
      erw [originalCoefficientDGMorphismElementMap_element,
        originalCoefficientDGMorphismElementMap_element]
      simp only [HomologicalComplex.id_f, ModuleCat.id_apply]
      erw [originalCoefficientDGShiftMap_cancel_f_apply]
      erw [originalDGCompositionComponent_tmul,
        originalDGCompositionComponent_tmul,
        dgCochainCompTensorReversed_tmul,
        dgCochainCompTensorReversed_tmul]
      apply ULift.down_injective
      apply ULift.down_injective
      rw [dgEnrichedShiftCochainLinearMap_cancel]
      apply CochainComplex.HomComplex.Cochain.ext
      intro i j hij
      subst j
      simp only [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
        CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
        CochainComplex.HomComplex.Cochain.ofHom_v]
      simp [dgEnrichedShiftCancellationIso, shiftFunctorCompIsoId,
        CochainComplex.shiftFunctorAdd'_inv_app_f',
        CochainComplex.shiftFunctorAdd'_hom_app_f',
        CochainComplex.shiftFunctorZero_inv_app_f,
        CochainComplex.shiftFunctorZero_hom_app_f,
        HomologicalComplex.XIsoOfEq, Category.assoc])

/-- The identity element of the original coefficient-changed DG category is its ordinary
identity cochain. -/
@[simp]
theorem originalCoefficientDGTargetIdentityElement
    (K : OriginalCoefficientDGCategory) :
    targetDGIdentityElement K =
      ULift.up (ULift.up
        (CochainComplex.HomComplex.Cochain.ofHom (𝟙 K.unop.obj))) := by
  unfold targetDGIdentityElement originalCoefficientDGEnrichedCategory
  change (OriginalCoefficientDGIdentity K.unop).f 0
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (𝟙_ (ModuleCat.{1} QuotientCoefficientRing))).inv.hom 1) = _
  rw [OriginalCoefficientDGIdentity_f_zero]
  change (OriginalCoefficientDGIdentitySpan K.unop).hom 1 = _
  exact LinearMap.toSpanSingleton_apply_one _ _ _

@[simp]
theorem originalCoefficientDGEnrichedShiftUnit_element
    (a : ℤ) (K : OriginalCoefficientDGCategory) :
    quotientDGUnitGradedNatTransElement
        (originalCoefficientDGEnrichedShiftUnit a) K =
      ULift.up (ULift.up (CochainComplex.HomComplex.Cochain.ofHom
        (dgEnrichedShiftCancellationIso K.unop a).hom.hom)) := by
  exact originalCoefficientDGMorphismElementMap_element _

@[simp]
theorem originalCoefficientDGEnrichedShiftUnitInv_element
    (a : ℤ) (K : OriginalCoefficientDGCategory) :
    quotientDGUnitGradedNatTransElement
        (originalCoefficientDGEnrichedShiftUnitInv a) K =
      ULift.up (ULift.up (CochainComplex.HomComplex.Cochain.ofHom
        (dgEnrichedShiftCancellationIso K.unop a).inv.hom)) := by
  exact originalCoefficientDGMorphismElementMap_element _

/-- The shift unit followed by its inverse is the identity enriched transformation. -/
theorem originalCoefficientDGEnrichedShiftUnit_hom_inv_id (a : ℤ) :
    quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftUnit a)
        (originalCoefficientDGEnrichedShiftUnitInv a) =
      quotientDGUnitGradedNatTransId
        (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory) := by
  apply GradedNatTrans.ext
  funext K
  apply quotientDGUnitHom_ext
  change quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftUnit a)
        (originalCoefficientDGEnrichedShiftUnitInv a)) K =
    quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransId
        (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory)) K
  rw [quotientDGUnitGradedNatTransComp_element,
    quotientDGUnitGradedNatTransId_element,
    originalCoefficientDGEnrichedShiftUnit_element,
    originalCoefficientDGEnrichedShiftUnitInv_element,
    originalCoefficientDGTargetIdentityElement,
    originalCoefficientDGComposeElement_eq]
  erw [originalDGCompositionComponent_tmul,
    dgCochainCompTensorReversed_tmul]
  apply ULift.down_injective
  apply ULift.down_injective
  rw [← CochainComplex.HomComplex.Cochain.ofHom_comp]
  simp

/-- The inverse shift unit followed by the unit is the identity enriched transformation. -/
theorem originalCoefficientDGEnrichedShiftUnit_inv_hom_id (a : ℤ) :
    quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftUnitInv a)
        (originalCoefficientDGEnrichedShiftUnit a) =
      quotientDGUnitGradedNatTransId
        (originalCoefficientDGEnrichedShiftThenUnshift a) := by
  apply GradedNatTrans.ext
  funext K
  apply quotientDGUnitHom_ext
  change quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftUnitInv a)
        (originalCoefficientDGEnrichedShiftUnit a)) K =
    quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransId
        (originalCoefficientDGEnrichedShiftThenUnshift a)) K
  rw [quotientDGUnitGradedNatTransComp_element,
    quotientDGUnitGradedNatTransId_element,
    originalCoefficientDGEnrichedShiftUnitInv_element,
    originalCoefficientDGEnrichedShiftUnit_element,
    originalCoefficientDGTargetIdentityElement,
    originalCoefficientDGComposeElement_eq]
  erw [originalDGCompositionComponent_tmul,
    dgCochainCompTensorReversed_tmul]
  apply ULift.down_injective
  apply ULift.down_injective
  rw [← CochainComplex.HomComplex.Cochain.ofHom_comp]
  simp
  change CochainComplex.HomComplex.Cochain.ofHom
      (𝟙 (dgEnrichedShiftObject
        (dgEnrichedShiftObject K.unop a) (-a)).obj) = _
  rfl

/-- The canonical enriched counit from unshift followed by shift to the identity. -/
noncomputable def originalCoefficientDGEnrichedShiftCounit (a : ℤ) :
    QuotientDGUnitGradedNatTrans
      (originalCoefficientDGEnrichedUnshiftThenShift a)
      (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory) :=
  quotientDGUnitGradedNatTransOfElements
    (fun K ↦ originalCoefficientDGMorphismElementMap
      (dgEnrichedUnshiftCancellationIso K.unop a).inv)
    (fun X Y p x ↦ by
      change ComplexCategoryᵒᵖ at X Y
      rw [originalCoefficientDGComposeElement_eq,
        originalCoefficientDGComposeElement_eq]
      rcases x with ⟨x⟩
      rcases x with ⟨x⟩
      dsimp only [EnrichedFunctor.id,
        originalCoefficientDGEnrichedUnshiftThenShift,
        EnrichedFunctor.comp, originalCoefficientDGEnrichedShift]
      erw [originalCoefficientDGMorphismElementMap_element,
        originalCoefficientDGMorphismElementMap_element]
      simp only [HomologicalComplex.id_f, ModuleCat.id_apply]
      erw [originalCoefficientDGUnshiftMap_cancel_f_apply]
      erw [originalDGCompositionComponent_tmul,
        originalDGCompositionComponent_tmul,
        dgCochainCompTensorReversed_tmul,
        dgCochainCompTensorReversed_tmul]
      apply ULift.down_injective
      apply ULift.down_injective
      rw [dgEnrichedUnshiftCochainLinearMap_cancel]
      apply CochainComplex.HomComplex.Cochain.ext
      intro i j hij
      subst j
      simp only [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
        CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
        CochainComplex.HomComplex.Cochain.ofHom_v]
      simp [dgEnrichedUnshiftCancellationIso, shiftFunctorCompIsoId,
        CochainComplex.shiftFunctorAdd'_inv_app_f',
        CochainComplex.shiftFunctorAdd'_hom_app_f',
        CochainComplex.shiftFunctorZero_inv_app_f,
        CochainComplex.shiftFunctorZero_hom_app_f,
        HomologicalComplex.XIsoOfEq, Category.assoc])

/-- The inverse of the canonical enriched shift counit. -/
noncomputable def originalCoefficientDGEnrichedShiftCounitInv (a : ℤ) :
    QuotientDGUnitGradedNatTrans
      (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory)
      (originalCoefficientDGEnrichedUnshiftThenShift a) :=
  quotientDGUnitGradedNatTransOfElements
    (fun K ↦ originalCoefficientDGMorphismElementMap
      (dgEnrichedUnshiftCancellationIso K.unop a).hom)
    (fun X Y p x ↦ by
      rw [originalCoefficientDGComposeElement_eq,
        originalCoefficientDGComposeElement_eq]
      rcases x with ⟨x⟩
      rcases x with ⟨x⟩
      dsimp only [EnrichedFunctor.id,
        originalCoefficientDGEnrichedUnshiftThenShift,
        EnrichedFunctor.comp, originalCoefficientDGEnrichedShift]
      erw [originalCoefficientDGMorphismElementMap_element,
        originalCoefficientDGMorphismElementMap_element]
      simp only [HomologicalComplex.id_f, ModuleCat.id_apply]
      erw [originalCoefficientDGUnshiftMap_cancel_f_apply]
      erw [originalDGCompositionComponent_tmul,
        originalDGCompositionComponent_tmul,
        dgCochainCompTensorReversed_tmul,
        dgCochainCompTensorReversed_tmul]
      apply ULift.down_injective
      apply ULift.down_injective
      rw [dgEnrichedUnshiftCochainLinearMap_cancel]
      rw [CochainComplex.HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
      rw [← CochainComplex.HomComplex.Cochain.ofHom_comp]
      simp)

@[simp]
theorem originalCoefficientDGEnrichedShiftCounit_element
    (a : ℤ) (K : OriginalCoefficientDGCategory) :
    quotientDGUnitGradedNatTransElement
        (originalCoefficientDGEnrichedShiftCounit a) K =
      ULift.up (ULift.up (CochainComplex.HomComplex.Cochain.ofHom
        (dgEnrichedUnshiftCancellationIso K.unop a).inv.hom)) := by
  exact originalCoefficientDGMorphismElementMap_element _

@[simp]
theorem originalCoefficientDGEnrichedShiftCounitInv_element
    (a : ℤ) (K : OriginalCoefficientDGCategory) :
    quotientDGUnitGradedNatTransElement
        (originalCoefficientDGEnrichedShiftCounitInv a) K =
      ULift.up (ULift.up (CochainComplex.HomComplex.Cochain.ofHom
        (dgEnrichedUnshiftCancellationIso K.unop a).hom.hom)) := by
  exact originalCoefficientDGMorphismElementMap_element _

/-- The shift counit followed by its inverse is the identity enriched transformation. -/
theorem originalCoefficientDGEnrichedShiftCounit_hom_inv_id (a : ℤ) :
    quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftCounit a)
        (originalCoefficientDGEnrichedShiftCounitInv a) =
      quotientDGUnitGradedNatTransId
        (originalCoefficientDGEnrichedUnshiftThenShift a) := by
  apply GradedNatTrans.ext
  funext K
  apply quotientDGUnitHom_ext
  change quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftCounit a)
        (originalCoefficientDGEnrichedShiftCounitInv a)) K =
    quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransId
        (originalCoefficientDGEnrichedUnshiftThenShift a)) K
  rw [quotientDGUnitGradedNatTransComp_element,
    quotientDGUnitGradedNatTransId_element,
    originalCoefficientDGEnrichedShiftCounit_element,
    originalCoefficientDGEnrichedShiftCounitInv_element,
    originalCoefficientDGTargetIdentityElement,
    originalCoefficientDGComposeElement_eq]
  erw [originalDGCompositionComponent_tmul,
    dgCochainCompTensorReversed_tmul]
  apply ULift.down_injective
  apply ULift.down_injective
  rw [← CochainComplex.HomComplex.Cochain.ofHom_comp]
  simp
  change CochainComplex.HomComplex.Cochain.ofHom
      (𝟙 (dgEnrichedShiftObject
        (dgEnrichedShiftObject K.unop (-a)) a).obj) = _
  rfl

/-- The inverse shift counit followed by the counit is the identity enriched
transformation. -/
theorem originalCoefficientDGEnrichedShiftCounit_inv_hom_id (a : ℤ) :
    quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftCounitInv a)
        (originalCoefficientDGEnrichedShiftCounit a) =
      quotientDGUnitGradedNatTransId
        (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory) := by
  apply GradedNatTrans.ext
  funext K
  apply quotientDGUnitHom_ext
  change quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransComp
        (originalCoefficientDGEnrichedShiftCounitInv a)
        (originalCoefficientDGEnrichedShiftCounit a)) K =
    quotientDGUnitGradedNatTransElement
      (quotientDGUnitGradedNatTransId
        (EnrichedFunctor.id QuotientDGCochain OriginalCoefficientDGCategory)) K
  rw [quotientDGUnitGradedNatTransComp_element,
    quotientDGUnitGradedNatTransId_element,
    originalCoefficientDGEnrichedShiftCounitInv_element,
    originalCoefficientDGEnrichedShiftCounit_element,
    originalCoefficientDGTargetIdentityElement,
    originalCoefficientDGComposeElement_eq]
  erw [originalDGCompositionComponent_tmul,
    dgCochainCompTensorReversed_tmul]
  apply ULift.down_injective
  apply ULift.down_injective
  rw [← CochainComplex.HomComplex.Cochain.ofHom_comp]
  simp

end DrinfeldWord

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
