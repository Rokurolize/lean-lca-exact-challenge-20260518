/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientBiproductLimits
import LeanLCAExactChallenge.Infinity.EnrichedMappingCylinderWhiskering

/-!
# Quasicategorical binary biproduct adjunctions for the corrected Drinfeld quotient

This file transports the strict simplicially enriched binary biproduct adjunctions
`Δ ⊣ ⊞` and `⊞ ⊣ Δ` from `MetrizableDGQuotientBiproductLimits.lean` across the homotopy
coherent nerve `SimplicialNerve` and `simplicialNerveProductIso` into bicategorical
adjunctions in `SSet.QCat` for `correctedQuotientDGQCat`.

It also identifies the coherent nerve of the product simplicial category `C × C` with
`functorQCat BinaryDiscreteShape correctedQuotientDGQCat`, yielding
`HasLimitsOfShape BinaryDiscreteShape correctedQuotientDGQCat` and
`HasColimitsOfShape BinaryDiscreteShape correctedQuotientDGQCat`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped MonoidalCategory Bicategory

/-! ### Part 1: General transport of strict enriched adjunctions to `SSet.QCat` -/

section StrictEnrichedAdjunctionTransport

universe v

local instance qcatStrictAdjHomCategory (X Y : SSet.QCat.{v}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem qcat_eqToHom_whiskerRight
    {A B D : SSet.QCat.{v}} {f g : A ⟶ B} (h : f = g) (R : B ⟶ D) :
    eqToHom h ▷ R = eqToHom (congrArg (fun k ↦ k ≫ R) h) := by
  subst h
  simp

private theorem qcat_whiskerLeft_eqToHom
    {A B D : SSet.QCat.{v}} (L : A ⟶ B) {f g : B ⟶ D} (h : f = g) :
    L ◁ eqToHom h = eqToHom (congrArg (fun k ↦ L ≫ k) h) := by
  subst h
  simp

private theorem qcat_hom_eq_of_heq
    {A B : SSet.QCat.{v}} {f g f' g' : A ⟶ B}
    (hf : f = f') (hg : g = g')
    (α : f ⟶ g) (β : f' ⟶ g') (h : HEq α β) :
    α = eqToHom hf ≫ β ≫ eqToHom hg.symm := by
  subst hf
  subst hg
  simpa using eq_of_heq h

private theorem enrichedFunctor_id_comp_strict
    {C D : Type v} [EnrichedCategory SSet.{v} C] [EnrichedCategory SSet.{v} D]
    (F : EnrichedFunctor SSet C D) :
    EnrichedFunctor.comp SSet (EnrichedFunctor.id SSet C) F = F := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) ?_
  intro X Y
  simp [EnrichedFunctor.comp, EnrichedFunctor.id]

private theorem enrichedFunctor_comp_id_strict
    {C D : Type v} [EnrichedCategory SSet.{v} C] [EnrichedCategory SSet.{v} D]
    (F : EnrichedFunctor SSet C D) :
    EnrichedFunctor.comp SSet F (EnrichedFunctor.id SSet D) = F := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) ?_
  intro X Y
  simp [EnrichedFunctor.comp, EnrichedFunctor.id]

private theorem enrichedFunctor_comp_assoc_strict
    {B C D E : Type v}
    [EnrichedCategory SSet.{v} B] [EnrichedCategory SSet.{v} C]
    [EnrichedCategory SSet.{v} D] [EnrichedCategory SSet.{v} E]
    (F : EnrichedFunctor SSet B C)
    (G : EnrichedFunctor SSet C D)
    (H : EnrichedFunctor SSet D E) :
    EnrichedFunctor.comp SSet (EnrichedFunctor.comp SSet F G) H =
      EnrichedFunctor.comp SSet F (EnrichedFunctor.comp SSet G H) := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) ?_
  intro X Y
  simp [EnrichedFunctor.comp, Category.assoc]

private theorem simplicialNerveMap_id_strict
    (C : Type v) [Category.{v} C] [CategoryTheory.SimplicialCategory C] :
    simplicialNerveMap (EnrichedFunctor.id SSet C) =
      𝟙 (CategoryTheory.SimplicialNerve C) := by
  ext U σ
  exact enrichedFunctor_comp_id_strict σ

theorem coherentNerveQCatMap_id
    {C : Type v} [Category.{v} C] [CategoryTheory.SimplicialCategory C]
    (hC : SSet.Quasicategory (CategoryTheory.SimplicialNerve C)) :
    EnrichedMappingCylinder.coherentNerveQCatMap hC hC (EnrichedFunctor.id SSet C) =
      𝟙 (EnrichedMappingCylinder.coherentNerveQCat C hC) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact simplicialNerveMap_id_strict C

private theorem coherentNerveTwoCell_comp_eq_id_aux
    {C D : Type v} [Category.{v} C] [Category.{v} D]
    [CategoryTheory.SimplicialCategory C] [CategoryTheory.SimplicialCategory D]
    (hC : SSet.Quasicategory (CategoryTheory.SimplicialNerve C))
    (hD : SSet.Quasicategory (CategoryTheory.SimplicialNerve D))
    {F₁ F₂ F₂' F₃ F : EnrichedFunctor SSet C D}
    (h₁ : F₁ = F) (h₂ : F₂ = F₂') (h₃ : F₃ = F)
    (α : SSetUnitGradedNatTrans F₁ F₂)
    (β : SSetUnitGradedNatTrans F₂' F₃)
    (hcomp : ∀ X : C,
      eqToHom (congrArg (fun H ↦ H.obj X) h₁.symm) ≫
        α.componentHom X ≫
        eqToHom (congrArg (fun H ↦ H.obj X) h₂) ≫
        β.componentHom X ≫
        eqToHom (congrArg (fun H ↦ H.obj X) h₃) =
      𝟙 (F.obj X)) :
    eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hC hD) h₁.symm) ≫
      EnrichedMappingCylinder.coherentNerveTwoCell F₁ F₂ α hC hD ≫
      eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hC hD) h₂) ≫
      EnrichedMappingCylinder.coherentNerveTwoCell F₂' F₃ β hC hD ≫
      eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hC hD) h₃) =
    𝟙 (EnrichedMappingCylinder.coherentNerveQCatMap hC hD F) := by
  subst h₁
  subst h₂
  subst h₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [EnrichedMappingCylinder.coherentNerveTwoCell_comp]
  have hαβ : SSetUnitGradedNatTrans.comp α β = SSetUnitGradedNatTrans.id F₃ := by
    apply GradedNatTrans.ext
    funext X
    rw [← SSetUnitGradedNatTrans.eHomEquiv_componentHom,
      ← SSetUnitGradedNatTrans.eHomEquiv_componentHom]
    congr 1
    rw [SSetUnitGradedNatTrans.componentHom_comp, SSetUnitGradedNatTrans.componentHom_id]
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hcomp X
  rw [hαβ]
  exact EnrichedMappingCylinder.coherentNerveTwoCell_id F₃ hC hD

/-- Transport a strict simplicially enriched adjunction (`SSetUnitGradedNatTrans` unit and
counit satisfying strict triangle identities) to a `Bicategory.Adjunction` in `SSet.QCat`. -/
noncomputable def coherentNerveAdjunction
    {C D : Type v} [Category.{v} C] [Category.{v} D]
    [CategoryTheory.SimplicialCategory C] [CategoryTheory.SimplicialCategory D]
    (hC : SSet.Quasicategory (CategoryTheory.SimplicialNerve C))
    (hD : SSet.Quasicategory (CategoryTheory.SimplicialNerve D))
    (F : EnrichedFunctor SSet C D)
    (G : EnrichedFunctor SSet D C)
    (η : SSetUnitGradedNatTrans
      (EnrichedFunctor.id SSet C) (EnrichedFunctor.comp SSet F G))
    (ε : SSetUnitGradedNatTrans
      (EnrichedFunctor.comp SSet G F) (EnrichedFunctor.id SSet D))
    (hleft : ∀ X : C,
      EnrichedMappingCylinder.targetMapHom F (η.componentHom X) ≫
        ε.componentHom (F.obj X) = 𝟙 (F.obj X))
    (hright : ∀ Y : D,
      η.componentHom (G.obj Y) ≫
        EnrichedMappingCylinder.targetMapHom G (ε.componentHom Y) = 𝟙 (G.obj Y)) :
    Bicategory.Adjunction
      (EnrichedMappingCylinder.coherentNerveQCatMap hC hD F)
      (EnrichedMappingCylinder.coherentNerveQCatMap hD hC G) where
  unit :=
    eqToHom (coherentNerveQCatMap_id hC).symm ≫
      EnrichedMappingCylinder.coherentNerveTwoCell _ _ η hC hC ≫
      eqToHom (EnrichedMappingCylinder.coherentNerveQCatMap_comp hC hD hC F G)
  counit :=
    eqToHom (EnrichedMappingCylinder.coherentNerveQCatMap_comp hD hC hD G F).symm ≫
      EnrichedMappingCylinder.coherentNerveTwoCell _ _ ε hD hD ≫
      eqToHom (coherentNerveQCatMap_id hD)
  left_triangle := by
    let f := EnrichedMappingCylinder.coherentNerveQCatMap hC hD F
    let g := EnrichedMappingCylinder.coherentNerveQCatMap hD hC G
    have hWR := qcat_hom_eq_of_heq
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hC hC hD
        (EnrichedFunctor.id SSet C) F).symm
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hC hC hD
        (EnrichedFunctor.comp SSet F G) F).symm
      (EnrichedMappingCylinder.coherentNerveTwoCell _ _ η hC hC ▷ f)
      (EnrichedMappingCylinder.coherentNerveTwoCell _ _
        (SSetUnitGradedNatTrans.whiskerRight η F) hC hD)
      (EnrichedMappingCylinder.coherentNerveTwoCell_whiskerRight hC hC hD _ _ η F)
    have hWL := qcat_hom_eq_of_heq
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hC hD hD
        F (EnrichedFunctor.comp SSet G F)).symm
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hC hD hD
        F (EnrichedFunctor.id SSet D)).symm
      (f ◁ EnrichedMappingCylinder.coherentNerveTwoCell _ _ ε hD hD)
      (EnrichedMappingCylinder.coherentNerveTwoCell _ _
        (SSetUnitGradedNatTrans.whiskerLeft F ε) hC hD)
      (EnrichedMappingCylinder.coherentNerveTwoCell_whiskerLeft hC hD hD F _ _ ε)
    have hmid := coherentNerveTwoCell_comp_eq_id_aux hC hD
      (enrichedFunctor_id_comp_strict F)
      (enrichedFunctor_comp_assoc_strict F G F)
      (enrichedFunctor_comp_id_strict F)
      (SSetUnitGradedNatTrans.whiskerRight η F)
      (SSetUnitGradedNatTrans.whiskerLeft F ε)
      (fun X ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
          EnrichedMappingCylinder.componentHom_whiskerRight,
          SSetUnitGradedNatTrans.componentHom_whiskerLeft]
        exact hleft X)
    dsimp only [Bicategory.leftZigzag]
    rw [bicategoricalComp]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      qcat_eqToHom_whiskerRight, qcat_whiskerLeft_eqToHom]
    rw [hWR, hWL]
    have hmid' :
        eqToHom (Category.id_comp f) ≫
          (eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hC hD)
              (enrichedFunctor_id_comp_strict F).symm) ≫
            EnrichedMappingCylinder.coherentNerveTwoCell _ _
              (SSetUnitGradedNatTrans.whiskerRight η F) hC hD ≫
            eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hC hD)
              (enrichedFunctor_comp_assoc_strict F G F)) ≫
            EnrichedMappingCylinder.coherentNerveTwoCell _ _
              (SSetUnitGradedNatTrans.whiskerLeft F ε) hC hD ≫
            eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hC hD)
              (enrichedFunctor_comp_id_strict F))) ≫
          eqToHom (Category.comp_id f).symm =
        eqToHom (Category.id_comp f) ≫ eqToHom (Category.comp_id f).symm := by
      rw [hmid]
      congr 1
    have hbic : (BicategoricalCoherence.iso (f := (f ≫ g) ≫ f) (g := f ≫ g ≫ f)).hom =
        eqToHom (Category.assoc f g f) := by
      change (α_ f g f).hom = eqToHom (Category.assoc f g f)
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso f g f)
    rw [hbic]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv] using hmid'
  right_triangle := by
    let f := EnrichedMappingCylinder.coherentNerveQCatMap hC hD F
    let g := EnrichedMappingCylinder.coherentNerveQCatMap hD hC G
    have hWL := qcat_hom_eq_of_heq
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hD hC hC
        G (EnrichedFunctor.id SSet C)).symm
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hD hC hC
        G (EnrichedFunctor.comp SSet F G)).symm
      (g ◁ EnrichedMappingCylinder.coherentNerveTwoCell _ _ η hC hC)
      (EnrichedMappingCylinder.coherentNerveTwoCell _ _
        (SSetUnitGradedNatTrans.whiskerLeft G η) hD hC)
      (EnrichedMappingCylinder.coherentNerveTwoCell_whiskerLeft hD hC hC G _ _ η)
    have hWR := qcat_hom_eq_of_heq
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hD hD hC
        (EnrichedFunctor.comp SSet G F) G).symm
      (EnrichedMappingCylinder.coherentNerveQCatMap_comp hD hD hC
        (EnrichedFunctor.id SSet D) G).symm
      (EnrichedMappingCylinder.coherentNerveTwoCell _ _ ε hD hD ▷ g)
      (EnrichedMappingCylinder.coherentNerveTwoCell _ _
        (SSetUnitGradedNatTrans.whiskerRight ε G) hD hC)
      (EnrichedMappingCylinder.coherentNerveTwoCell_whiskerRight hD hD hC _ _ ε G)
    have hmid := coherentNerveTwoCell_comp_eq_id_aux hD hC
      (enrichedFunctor_comp_id_strict G)
      (enrichedFunctor_comp_assoc_strict G F G).symm
      (enrichedFunctor_id_comp_strict G)
      (SSetUnitGradedNatTrans.whiskerLeft G η)
      (SSetUnitGradedNatTrans.whiskerRight ε G)
      (fun Y ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
          EnrichedMappingCylinder.componentHom_whiskerRight,
          SSetUnitGradedNatTrans.componentHom_whiskerLeft]
        exact hright Y)
    dsimp only [Bicategory.rightZigzag]
    rw [bicategoricalComp]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      qcat_eqToHom_whiskerRight, qcat_whiskerLeft_eqToHom]
    rw [hWL, hWR]
    have hmid' :
        eqToHom (Category.comp_id g) ≫
          (eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hD hC)
              (enrichedFunctor_comp_id_strict G).symm) ≫
            EnrichedMappingCylinder.coherentNerveTwoCell _ _
              (SSetUnitGradedNatTrans.whiskerLeft G η) hD hC ≫
            eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hD hC)
              (enrichedFunctor_comp_assoc_strict G F G).symm) ≫
            EnrichedMappingCylinder.coherentNerveTwoCell _ _
              (SSetUnitGradedNatTrans.whiskerRight ε G) hD hC ≫
            eqToHom (congrArg (EnrichedMappingCylinder.coherentNerveQCatMap hD hC)
              (enrichedFunctor_id_comp_strict G))) ≫
          eqToHom (Category.id_comp g).symm =
        eqToHom (Category.comp_id g) ≫ eqToHom (Category.id_comp g).symm := by
      rw [hmid]
      congr 1
    have hbic : (BicategoricalCoherence.iso (f := g ≫ f ≫ g) (g := (g ≫ f) ≫ g)).hom =
        eqToHom (Category.assoc g f g).symm := by
      change (α_ g f g).inv = eqToHom (Category.assoc g f g).symm
      exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso g f g)
    rw [hbic]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv] using hmid'

end StrictEnrichedAdjunctionTransport

/-! ### Part 2: Quasicategory structure on products and binary discrete diagrams -/

section BinaryDiscreteFunctorQCat

universe u

/-- Product of two quasicategories is a quasicategory. -/
theorem quasicategory_tensor {X Y : SSet.{u}}
    [SSet.Quasicategory X] [SSet.Quasicategory Y] :
    SSet.Quasicategory (X ⊗ Y) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ₁, hσ₁⟩ := SSet.Quasicategory.hornFilling' (S := X)
      (σ₀ ≫ CartesianMonoidalCategory.fst X Y) h0 hn
    obtain ⟨σ₂, hσ₂⟩ := SSet.Quasicategory.hornFilling' (S := Y)
      (σ₀ ≫ CartesianMonoidalCategory.snd X Y) h0 hn
    refine ⟨CartesianMonoidalCategory.lift σ₁ σ₂, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hσ₁]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hσ₂]

/-- The quasicategory property transfers across an isomorphism of simplicial sets. -/
theorem quasicategory_ofIso {X Y : SSet.{u}} [SSet.Quasicategory X] (e : X ≅ Y) :
    SSet.Quasicategory Y where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling' (S := X) (σ₀ ≫ e.inv) h0 hn
    refine ⟨σ ≫ e.hom, ?_⟩
    rw [← Category.assoc, ← hσ, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The binary discrete simplicial shape `𝟙 ⨿ 𝟙` indexing binary products and coproducts. -/
abbrev BinaryDiscreteShape : SSet.{u} :=
  (𝟙_ SSet.{u}) ⨿ (𝟙_ SSet.{u})

private noncomputable def binaryDiscreteTensorIso (X : SSet.{u}) :
    ((𝟙_ SSet.{u}) ⊗ X) ⨿ ((𝟙_ SSet.{u}) ⊗ X) ≅ BinaryDiscreteShape.{u} ⊗ X :=
  asIso (coprodComparison (tensorRight X) (𝟙_ SSet.{u}) (𝟙_ SSet.{u}))

private theorem inl_binaryDiscreteTensorIso_hom (X : SSet.{u}) :
    coprod.inl ≫ (binaryDiscreteTensorIso X).hom = coprod.inl ▷ X := by
  simp [binaryDiscreteTensorIso, coprodComparison]

private theorem inr_binaryDiscreteTensorIso_hom (X : SSet.{u}) :
    coprod.inr ≫ (binaryDiscreteTensorIso X).hom = coprod.inr ▷ X := by
  simp [binaryDiscreteTensorIso, coprodComparison]

private theorem inl_whisker_binaryDiscreteTensorIso_inv (X : SSet.{u}) :
    (coprod.inl ▷ X) ≫ (binaryDiscreteTensorIso X).inv = coprod.inl := by
  rw [← inl_binaryDiscreteTensorIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem inr_whisker_binaryDiscreteTensorIso_inv (X : SSet.{u}) :
    (coprod.inr ▷ X) ≫ (binaryDiscreteTensorIso X).inv = coprod.inr := by
  rw [← inr_binaryDiscreteTensorIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem whiskerLeft_pre_ev {A B Q : SSet.{u}} (g : A ⟶ B) :
    (A ◁ (MonoidalClosed.pre g).app Q) ≫ (ihom.ev A).app Q =
      (g ▷ (ihom B).obj Q) ≫ (ihom.ev B).app Q := by
  simp [MonoidalClosed.pre]

private theorem curry_comp_pre {A B X Q : SSet.{u}} (g : A ⟶ B) (f : B ⊗ X ⟶ Q) :
    curry f ≫ (MonoidalClosed.pre g).app Q = curry ((g ▷ X) ≫ f) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  change (A ◁ (curry f ≫ (MonoidalClosed.pre g).app Q)) ≫ (ihom.ev A).app Q = (g ▷ X) ≫ f
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_pre_ev, whisker_exchange_assoc]
  congr 1
  exact MonoidalClosed.uncurry_curry f

private noncomputable def binaryDiscreteProdToFun
    (Q : SSet.{u}) :
    Q ⊗ Q ⟶ (ihom BinaryDiscreteShape.{u}).obj Q :=
  curry
    ((binaryDiscreteTensorIso (Q ⊗ Q)).inv ≫
      coprod.desc
        ((λ_ (Q ⊗ Q)).hom ≫ CartesianMonoidalCategory.fst Q Q)
        ((λ_ (Q ⊗ Q)).hom ≫ CartesianMonoidalCategory.snd Q Q))

private noncomputable def binaryDiscreteFunToProd
    (Q : SSet.{u}) :
    (ihom BinaryDiscreteShape.{u}).obj Q ⟶ Q ⊗ Q :=
  CartesianMonoidalCategory.lift
    ((MonoidalClosed.pre (coprod.inl : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})).app Q ≫
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Q)).hom)
    ((MonoidalClosed.pre (coprod.inr : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})).app Q ≫
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Q)).hom)

private lemma leftUnitor_comp_unitIsoSelf_hom {X Q : SSet.{u}}
    (f : X ⟶ (ihom (𝟙_ SSet.{u})).obj Q) :
    (λ_ X).hom ≫ f ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Q)).hom =
      MonoidalClosed.uncurry f := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_uncurry, ← leftUnitor_naturality,
    MonoidalClosed.curry_natural_left]
  change (f ≫ (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Q)).hom) ≫
      (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := Q)).inv = f
  simp

/-- The internal Hom from `BinaryDiscreteShape` into `Q` is canonically isomorphic to `Q ⊗ Q`. -/
noncomputable def binaryDiscreteInternalHomIso (Q : SSet.{u}) :
    Q ⊗ Q ≅ (ihom BinaryDiscreteShape.{u}).obj Q where
  hom := binaryDiscreteProdToFun Q
  inv := binaryDiscreteFunToProd Q
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.id_comp, Category.assoc]
      dsimp only [binaryDiscreteFunToProd, binaryDiscreteProdToFun]
      rw [CartesianMonoidalCategory.lift_fst, ← Category.assoc, curry_comp_pre,
        ← Category.assoc, inl_whisker_binaryDiscreteTensorIso_inv, coprod.inl_desc]
      rw [← Iso.eq_comp_inv]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
      change (λ_ (Q ⊗ Q)).hom ≫ CartesianMonoidalCategory.fst Q Q =
        𝟙_ SSet.{u} ◁ CartesianMonoidalCategory.fst Q Q ≫
          MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q).hom)
      rw [MonoidalClosed.uncurry_curry, leftUnitor_naturality]
    · rw [Category.id_comp, Category.assoc]
      dsimp only [binaryDiscreteFunToProd, binaryDiscreteProdToFun]
      rw [CartesianMonoidalCategory.lift_snd, ← Category.assoc, curry_comp_pre,
        ← Category.assoc, inr_whisker_binaryDiscreteTensorIso_inv, coprod.inr_desc]
      rw [← Iso.eq_comp_inv]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
      change (λ_ (Q ⊗ Q)).hom ≫ CartesianMonoidalCategory.snd Q Q =
        𝟙_ SSet.{u} ◁ CartesianMonoidalCategory.snd Q Q ≫
          MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ Q).hom)
      rw [MonoidalClosed.uncurry_curry, leftUnitor_naturality]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_id_eq_ev]
    dsimp only [binaryDiscreteProdToFun, binaryDiscreteFunToProd]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rw [← cancel_epi (binaryDiscreteTensorIso ((ihom BinaryDiscreteShape.{u}).obj Q)).hom]
    apply coprod.hom_ext
    · rw [← Category.assoc, inl_binaryDiscreteTensorIso_hom,
        ← Category.assoc, ← whisker_exchange, Category.assoc,
        ← Category.assoc (MonoidalCategory.whiskerRight coprod.inl (Q ⊗ Q)),
        inl_whisker_binaryDiscreteTensorIso_inv, coprod.inl_desc,
        leftUnitor_naturality_assoc, CartesianMonoidalCategory.lift_fst,
        leftUnitor_comp_unitIsoSelf_hom]
      rw [← Category.assoc, inl_binaryDiscreteTensorIso_hom]
      rw [MonoidalClosed.uncurry_eq]
      exact whiskerLeft_pre_ev (coprod.inl : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})
    · rw [← Category.assoc, inr_binaryDiscreteTensorIso_hom,
        ← Category.assoc, ← whisker_exchange, Category.assoc,
        ← Category.assoc (MonoidalCategory.whiskerRight coprod.inr (Q ⊗ Q)),
        inr_whisker_binaryDiscreteTensorIso_inv, coprod.inr_desc,
        leftUnitor_naturality_assoc, CartesianMonoidalCategory.lift_snd,
        leftUnitor_comp_unitIsoSelf_hom]
      rw [← Category.assoc, inr_binaryDiscreteTensorIso_hom]
      rw [MonoidalClosed.uncurry_eq]
      exact whiskerLeft_pre_ev (coprod.inr : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})

private lemma diag_comp_binaryDiscreteInternalHomIso (Q : SSet.{u}) :
    CartesianMonoidalCategory.lift (𝟙 Q) (𝟙 Q) ≫ (binaryDiscreteInternalHomIso Q).hom =
      curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{u} Q) := by
  apply MonoidalClosed.uncurry_injective
  dsimp only [binaryDiscreteInternalHomIso, binaryDiscreteProdToFun]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  rw [← cancel_epi (binaryDiscreteTensorIso Q).hom]
  apply coprod.hom_ext
  · rw [← Category.assoc, inl_binaryDiscreteTensorIso_hom,
      ← Category.assoc, ← whisker_exchange, Category.assoc,
      ← Category.assoc (MonoidalCategory.whiskerRight coprod.inl (Q ⊗ Q)),
      inl_whisker_binaryDiscreteTensorIso_inv, coprod.inl_desc,
      leftUnitor_naturality_assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    rw [← Category.assoc, inl_binaryDiscreteTensorIso_hom]
    simp only [CartesianMonoidalCategory.whiskerRight_snd]
    ext U x
    rfl
  · rw [← Category.assoc, inr_binaryDiscreteTensorIso_hom,
      ← Category.assoc, ← whisker_exchange, Category.assoc,
      ← Category.assoc (MonoidalCategory.whiskerRight coprod.inr (Q ⊗ Q)),
      inr_whisker_binaryDiscreteTensorIso_inv, coprod.inr_desc,
      leftUnitor_naturality_assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    rw [← Category.assoc, inr_binaryDiscreteTensorIso_hom]
    simp only [CartesianMonoidalCategory.whiskerRight_snd]
    ext U x
    rfl

/-- A strict isomorphism in `SSet.QCat` yields a bicategorical adjoint equivalence. -/
noncomputable def bicategoricalEquivalenceOfIso {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id)

end BinaryDiscreteFunctorQCat

/-! ### Part 3: Binary biproduct adjunctions for `correctedQuotientDGQCat` -/

namespace MetrizableBoundedComplexes
namespace DrinfeldWord

local instance correctedQuotientBiproductQCatHomCategory
    (X Y : SSet.QCat.{1}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- The homotopy coherent nerve of `CorrectedQuotientDGProductSimplicialCategory` is a
quasicategory. -/
theorem correctedQuotientDGProductHomotopyCoherentNerve_quasicategory :
    SSet.Quasicategory
      (CategoryTheory.SimplicialNerve CorrectedQuotientDGProductSimplicialCategory) := by
  let : SSet.Quasicategory
      (CategoryTheory.SimplicialNerve CorrectedQuotientDGSimplicialCategory) :=
    correctedQuotientDGHomotopyCoherentNerve_quasicategory
  let : SSet.Quasicategory
      (CategoryTheory.SimplicialNerve CorrectedQuotientDGSimplicialCategory ⊗
        CategoryTheory.SimplicialNerve CorrectedQuotientDGSimplicialCategory) :=
    quasicategory_tensor
  exact quasicategory_ofIso
    (simplicialNerveProductIso
      CorrectedQuotientDGSimplicialCategory
      CorrectedQuotientDGSimplicialCategory)

/-- The product quasicategory `SimplicialNerve (C × C)` for the corrected Drinfeld DG quotient. -/
abbrev correctedQuotientDGProductQCat : SSet.QCat.{1} :=
  EnrichedMappingCylinder.coherentNerveQCat
    CorrectedQuotientDGProductSimplicialCategory
    correctedQuotientDGProductHomotopyCoherentNerve_quasicategory

/-- The diagonal map `Δ : correctedQuotientDGQCat ⟶ correctedQuotientDGProductQCat`. -/
def correctedQuotientDGDiagonalQCatMap :
    correctedQuotientDGQCat ⟶ correctedQuotientDGProductQCat :=
  EnrichedMappingCylinder.coherentNerveQCatMap
    correctedQuotientDGHomotopyCoherentNerve_quasicategory
    correctedQuotientDGProductHomotopyCoherentNerve_quasicategory
    correctedQuotientDGDiagonalEnrichedFunctor

/-- The binary biproduct map `⊞ : correctedQuotientDGProductQCat ⟶ correctedQuotientDGQCat`. -/
noncomputable def correctedQuotientDGBiprodQCatMap :
    correctedQuotientDGProductQCat ⟶ correctedQuotientDGQCat :=
  EnrichedMappingCylinder.coherentNerveQCatMap
    correctedQuotientDGProductHomotopyCoherentNerve_quasicategory
    correctedQuotientDGHomotopyCoherentNerve_quasicategory
    correctedQuotientDGBiprodEnrichedFunctor

/-- The `QCat` bicategorical binary-product adjunction `Δ ⊣ ⊞` for `correctedQuotientDGQCat`. -/
noncomputable def correctedQuotientDGProdQCatAdjunction :
    Bicategory.Adjunction
      correctedQuotientDGDiagonalQCatMap
      correctedQuotientDGBiprodQCatMap :=
  coherentNerveAdjunction
    correctedQuotientDGHomotopyCoherentNerve_quasicategory
    correctedQuotientDGProductHomotopyCoherentNerve_quasicategory
    correctedQuotientDGDiagonalEnrichedFunctor
    correctedQuotientDGBiprodEnrichedFunctor
    correctedQuotientDGProdUnit
    correctedQuotientDGProdCounit
    correctedQuotientDGProd_left_triangle
    correctedQuotientDGProd_right_triangle

/-- The `QCat` bicategorical binary-coproduct adjunction `⊞ ⊣ Δ` for `correctedQuotientDGQCat`. -/
noncomputable def correctedQuotientDGCoprodQCatAdjunction :
    Bicategory.Adjunction
      correctedQuotientDGBiprodQCatMap
      correctedQuotientDGDiagonalQCatMap :=
  coherentNerveAdjunction
    correctedQuotientDGProductHomotopyCoherentNerve_quasicategory
    correctedQuotientDGHomotopyCoherentNerve_quasicategory
    correctedQuotientDGBiprodEnrichedFunctor
    correctedQuotientDGDiagonalEnrichedFunctor
    correctedQuotientDGCoprodUnit
    correctedQuotientDGCoprodCounit
    correctedQuotientDGCoprod_left_triangle
    correctedQuotientDGCoprod_right_triangle

/-- Strict isomorphism in `SSet.QCat` identifying `correctedQuotientDGProductQCat` with the
binary discrete diagram quasicategory `functorQCat BinaryDiscreteShape correctedQuotientDGQCat`. -/
noncomputable def correctedQuotientDGProductIsoFunctorQCat :
    correctedQuotientDGProductQCat ≅
      functorQCat BinaryDiscreteShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} correctedQuotientDGQCat) :=
  { hom := ObjectProperty.homMk
      ((simplicialNerveProductIso
          CorrectedQuotientDGSimplicialCategory
          CorrectedQuotientDGSimplicialCategory).inv ≫
        (binaryDiscreteInternalHomIso correctedQuotientDGQCat.obj).hom)
    inv := ObjectProperty.homMk
      ((binaryDiscreteInternalHomIso correctedQuotientDGQCat.obj).inv ≫
        (simplicialNerveProductIso
          CorrectedQuotientDGSimplicialCategory
          CorrectedQuotientDGSimplicialCategory).hom)
    hom_inv_id := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      simp
    inv_hom_id := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      simp }

/-- Under `correctedQuotientDGProductIsoFunctorQCat`, the coherent-nerve diagonal map agrees
strictly with `constantDiagram BinaryDiscreteShape correctedQuotientDGQCat`. -/
theorem correctedQuotientDGDiagonalQCatMap_comp_iso :
    correctedQuotientDGDiagonalQCatMap ≫
        correctedQuotientDGProductIsoFunctorQCat.hom =
      constantDiagram BinaryDiscreteShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} correctedQuotientDGQCat) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  have hdiag :
      simplicialNerveMap correctedQuotientDGDiagonalEnrichedFunctor ≫
        (simplicialNerveProductIso
          CorrectedQuotientDGSimplicialCategory
          CorrectedQuotientDGSimplicialCategory).inv =
      CartesianMonoidalCategory.lift
        (𝟙 correctedQuotientDGQCat.obj) (𝟙 correctedQuotientDGQCat.obj) := by
    apply CategoryTheory.NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro σ
    apply Prod.ext
    · change EnrichedFunctor.comp SSet
        (EnrichedFunctor.comp SSet σ correctedQuotientDGDiagonalEnrichedFunctor)
        (SimplicialEnrichedProduct.fst _ _) = σ
      rw [enrichedFunctor_comp_assoc_strict]
      change EnrichedFunctor.comp SSet σ
        (EnrichedFunctor.comp SSet
          (SimplicialEnrichedProduct.pair _ _
            (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory)
            (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory))
          (SimplicialEnrichedProduct.fst _ _)) = σ
      rw [SimplicialEnrichedProduct.pair_fst, enrichedFunctor_comp_id_strict]
    · change EnrichedFunctor.comp SSet
        (EnrichedFunctor.comp SSet σ correctedQuotientDGDiagonalEnrichedFunctor)
        (SimplicialEnrichedProduct.snd _ _) = σ
      rw [enrichedFunctor_comp_assoc_strict]
      change EnrichedFunctor.comp SSet σ
        (EnrichedFunctor.comp SSet
          (SimplicialEnrichedProduct.pair _ _
            (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory)
            (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory))
          (SimplicialEnrichedProduct.snd _ _)) = σ
      rw [SimplicialEnrichedProduct.pair_snd, enrichedFunctor_comp_id_strict]
  change (simplicialNerveMap correctedQuotientDGDiagonalEnrichedFunctor ≫
      (simplicialNerveProductIso
        CorrectedQuotientDGSimplicialCategory
        CorrectedQuotientDGSimplicialCategory).inv) ≫
      (binaryDiscreteInternalHomIso correctedQuotientDGQCat.obj).hom =
    curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} correctedQuotientDGQCat.obj)
  rw [hdiag]
  exact diag_comp_binaryDiscreteInternalHomIso correctedQuotientDGQCat.obj

/-- The binary biproduct functor on `functorQCat BinaryDiscreteShape correctedQuotientDGQCat`. -/
noncomputable def correctedQuotientDGBinaryBiprodFunctorQCatMap :
    functorQCat BinaryDiscreteShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} correctedQuotientDGQCat) ⟶
      correctedQuotientDGQCat :=
  correctedQuotientDGProductIsoFunctorQCat.inv ≫ correctedQuotientDGBiprodQCatMap

/-- Explicit `QCat` bicategorical binary-product adjunction for
`constantDiagram BinaryDiscreteShape`. -/
noncomputable def correctedQuotientDGBinaryProductAdjunction :
    Bicategory.Adjunction
      (constantDiagram BinaryDiscreteShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} correctedQuotientDGQCat))
      correctedQuotientDGBinaryBiprodFunctorQCatMap :=
  (correctedQuotientDGProdQCatAdjunction.comp
    (bicategoricalEquivalenceAdjunction
      (bicategoricalEquivalenceOfIso correctedQuotientDGProductIsoFunctorQCat))).ofIsoLeft
    (eqToIso correctedQuotientDGDiagonalQCatMap_comp_iso.symm)

/-- Explicit `QCat` bicategorical binary-coproduct adjunction for
`constantDiagram BinaryDiscreteShape`. -/
noncomputable def correctedQuotientDGBinaryCoproductAdjunction :
    Bicategory.Adjunction
      correctedQuotientDGBinaryBiprodFunctorQCatMap
      (constantDiagram BinaryDiscreteShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} correctedQuotientDGQCat)) :=
  ((reverseBicategoricalEquivalenceAdjunction
      (bicategoricalEquivalenceOfIso correctedQuotientDGProductIsoFunctorQCat)).comp
    correctedQuotientDGCoprodQCatAdjunction).ofIsoRight
    (eqToIso correctedQuotientDGDiagonalQCatMap_comp_iso.symm)

/-- `correctedQuotientDGQCat` has infinity-categorical binary products
(`HasLimitsOfShape BinaryDiscreteShape`). -/
theorem correctedQuotientDGQCat_hasBinaryProducts :
    HasLimitsOfShape BinaryDiscreteShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} correctedQuotientDGQCat) :=
  Bicategory.IsLeftAdjoint.mk correctedQuotientDGBinaryProductAdjunction

/-- `correctedQuotientDGQCat` has infinity-categorical binary coproducts
(`HasColimitsOfShape BinaryDiscreteShape`). -/
theorem correctedQuotientDGQCat_hasBinaryCoproducts :
    HasColimitsOfShape BinaryDiscreteShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} correctedQuotientDGQCat) :=
  Bicategory.IsRightAdjoint.mk correctedQuotientDGBinaryCoproductAdjunction

end DrinfeldWord
end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
