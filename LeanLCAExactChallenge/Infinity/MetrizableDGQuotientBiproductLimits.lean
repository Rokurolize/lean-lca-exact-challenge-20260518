/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientBiproducts
import LeanLCAExactChallenge.Infinity.StableEquivalenceTransfer

/-!
# Enriched biproduct functor and quasicategorical binary limits and colimits

This file completes the quasicategorical binary limit/colimit layer for the corrected
Drinfeld DG quotient `correctedQuotientDGQCat`:

1. **Strict enriched biproduct functor**: constructs
   `correctedQuotientDGBiprodEnrichedFunctor` via explicit projection lemmas on
   `SimplicialEnrichedProduct` without slow `erw` unfolding.
2. **Strict enriched adjunctions `Δ ⊣ ⊞` and `⊞ ⊣ Δ`**: constructs the strict unit-graded
   enriched natural transformations (`SSetUnitGradedNatTrans`) and proves both strict
   triangle identities.
3. **Quasicategorical transfer**: transports strict enriched adjunctions through
   `EnrichedMappingCylinder.coherentNerveTwoCell` to `Bicategory.Adjunction` in `SSet.QCat`,
   identifies `SimplicialNerve (C × C)` with `functorQCat BinaryDiscreteShape`,
   and proves `HasLimitsOfShape BinaryDiscreteShape correctedQuotientDGQCat` and
   `HasColimitsOfShape BinaryDiscreteShape correctedQuotientDGQCat`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
attribute [-instance] ULift.semiring

namespace LeanLCAExactChallenge
namespace Infinity
namespace MetrizableBoundedComplexes
namespace DrinfeldWord

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial QuotientDoldKanMonoidal
open scoped MonoidalCategory Bicategory ZeroObject Simplicial

/-! ### Part 1: Additive/bilinear simplicial-category helpers and product projections -/

local instance biprodLimits_complexCategory_hasBinaryBiproducts :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

local instance biprodLimits_homObj_addCommGroup
    (X Y : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ) :
    AddCommGroup ((X ⟶[SSet] Y).obj U) :=
  (((show CorrectedQuotientDGSimplicialModuleCategoryOp from X) ⟶[CorrectedQuotientDGSimp]
    (show CorrectedQuotientDGSimplicialModuleCategoryOp from Y)).obj U).isAddCommGroup

local instance biprodLimits_doldKanInverse_additive :
    quotientModuleDoldKanEquivalence.inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem biprodLimits_homObj_map_add
    {X Y : CorrectedQuotientDGSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (a b : (X ⟶[SSet] Y).obj U) :
    (X ⟶[SSet] Y).map θ (a + b) =
      (X ⟶[SSet] Y).map θ a + (X ⟶[SSet] Y).map θ b := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  exact map_add (((Xm ⟶[CorrectedQuotientDGSimp] Ym).map θ).hom) a b

private theorem biprodLimits_forget_μ_apply
    (M N : ModuleCat.{1} QuotientCoefficientRing) (a : M) (b : N) :
    Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) M N (a, b) =
      a ⊗ₜ[QuotientCoefficientRing] b := by
  have hμ := ModuleCat.FreeMonoidal.μIso_inv_freeMk (R := QuotientCoefficientRing)
    (X := (M : Type 1)) (Y := (N : Type 1)) (a, b)
  have hstep := congrArg ((ModuleCat.freeHomEquiv.symm (𝟙 (ToType M)) ⊗ₘ
    ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom) hμ
  change ((ModuleCat.freeHomEquiv.symm (𝟙 (ToType M)) ⊗ₘ
      ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom)
    ((ModuleCat.FreeMonoidal.μIso QuotientCoefficientRing (ToType M) (ToType N)).inv.hom
      (ModuleCat.freeMk (a, b))) = a ⊗ₜ[QuotientCoefficientRing] b
  rw [hstep]
  change (ModuleCat.freeHomEquiv.symm (𝟙 (ToType M))).hom (ModuleCat.freeMk a)
      ⊗ₜ[QuotientCoefficientRing]
    (ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom (ModuleCat.freeMk b) =
    a ⊗ₜ[QuotientCoefficientRing] b
  have ha : (ModuleCat.freeHomEquiv.symm (𝟙 (ToType M))).hom (ModuleCat.freeMk a) = a := by
    change Finsupp.linearCombination QuotientCoefficientRing
      (fun x : M ↦ x) (Finsupp.single a 1) = a
    rw [Finsupp.linearCombination_single, one_smul]
  have hb : (ModuleCat.freeHomEquiv.symm (𝟙 (ToType N))).hom (ModuleCat.freeMk b) = b := by
    change Finsupp.linearCombination QuotientCoefficientRing
      (fun x : N ↦ x) (Finsupp.single b 1) = b
    rw [Finsupp.linearCombination_single, one_smul]
  rw [ha, hb]

private theorem biprodLimits_eComp_add_left
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (a₁ a₂ : (X ⟶[SSet] Y).obj U) (b : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet X Y Z).app U (a₁ + a₂, b) =
      (eComp SSet X Y Z).app U (a₁, b) + (eComp SSet X Y Z).app U (a₂, b) := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  have hμ : ∀ (u : (Xm ⟶[CorrectedQuotientDGSimp] Ym).obj U)
      (v : (Ym ⟶[CorrectedQuotientDGSimp] Zm).obj U),
      (eComp SSet X Y Z).app U (u, v) =
        ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
          (u ⊗ₜ[QuotientCoefficientRing] v) := by
    intro u v
    change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
        (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _ (u, v)) = _
    rw [biprodLimits_forget_μ_apply]
  rw [hμ, hμ, hμ, TensorProduct.add_tmul, map_add]

private theorem biprodLimits_eComp_add_right
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet] Y).obj U) (b₁ b₂ : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet X Y Z).app U (a, b₁ + b₂) =
      (eComp SSet X Y Z).app U (a, b₁) + (eComp SSet X Y Z).app U (a, b₂) := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  have hμ : ∀ (u : (Xm ⟶[CorrectedQuotientDGSimp] Ym).obj U)
      (v : (Ym ⟶[CorrectedQuotientDGSimp] Zm).obj U),
      (eComp SSet X Y Z).app U (u, v) =
        ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
          (u ⊗ₜ[QuotientCoefficientRing] v) := by
    intro u v
    change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
        (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _ (u, v)) = _
    rw [biprodLimits_forget_μ_apply]
  rw [hμ, hμ, hμ, TensorProduct.tmul_add, map_add]

private theorem biprodLimits_eComp_zero_left
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (b : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet X Y Z).app U ((0 : (X ⟶[SSet] Y).obj U), b) = 0 := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
      (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _
        ((0 : (Xm ⟶[CorrectedQuotientDGSimp] Ym).obj U), b)) = 0
  rw [biprodLimits_forget_μ_apply, TensorProduct.zero_tmul, map_zero]

private theorem biprodLimits_eComp_zero_right
    (X Y Z : CorrectedQuotientDGSimplicialCategory) (U : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet] Y).obj U) :
    (eComp SSet X Y Z).app U (a, (0 : (Y ⟶[SSet] Z).obj U)) = 0 := by
  let Xm : CorrectedQuotientDGSimplicialModuleCategoryOp := X
  let Ym : CorrectedQuotientDGSimplicialModuleCategoryOp := Y
  let Zm : CorrectedQuotientDGSimplicialModuleCategoryOp := Z
  change ((eComp CorrectedQuotientDGSimp Xm Ym Zm).app U).hom
      (Functor.LaxMonoidal.μ (forget (ModuleCat.{1} QuotientCoefficientRing)) _ _
        (a, (0 : (Ym ⟶[CorrectedQuotientDGSimp] Zm).obj U))) = 0
  rw [biprodLimits_forget_μ_apply, TensorProduct.tmul_zero, map_zero]

private theorem biprodLimits_eHomEquiv_zero
    (K L : ComplexCategory) (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eHomEquiv SSet (correctedQuotientDGBiprodMorphism (0 : K ⟶ L))).app U x = 0 := by
  have h0 : quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (0 : K ⟶ L))
      (quotientOriginalMorphismElement_closed (0 : K ⟶ L)) = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    rw [quotientDGChainMorphismMapOfClosed_f_zero]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).truncLE'XIsoCycles
        ComplexShape.embeddingDownNat rfl ⟨by simp, fun k hk ↦ by
          dsimp [ComplexShape.embeddingDownNat] at hk; omega⟩).hom]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).iCycles 0)]
    dsimp only [quotientDGChainZeroMapOfClosed]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.liftCycles_i,
      HomologicalComplex.zero_f_apply, zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (LinearMap.toSpanSingleton QuotientCoefficientRing _
        (ULift.up (quotientOriginalMorphismElement (0 : K ⟶ L)))) r = 0
    rw [quotientOriginalMorphismElement_zero']
    change ULift.up (r.down • (0 : quotientGradedModule K L 0)) = 0
    exact congrArg ULift.up (zsmul_zero r.down)
  change ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (0 : K ⟶ L))
        (quotientOriginalMorphismElement_closed (0 : K ⟶ L)))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x)) = 0
  rw [h0, Functor.map_zero]
  rfl

private theorem biprodLimits_eHomEquiv_add
    {K L : ComplexCategory} (f g : K ⟶ L) (U : SimplexCategoryᵒᵖ)
    (x : (𝟙_ SSet.{1}).obj U) :
    (eHomEquiv SSet (correctedQuotientDGBiprodMorphism (f + g))).app U x =
      (eHomEquiv SSet (correctedQuotientDGBiprodMorphism f)).app U x +
      (eHomEquiv SSet (correctedQuotientDGBiprodMorphism g)).app U x := by
  have hadd : quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (f + g))
      (quotientOriginalMorphismElement_closed (f + g)) =
      quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement_closed f) +
      quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement g)
        (quotientOriginalMorphismElement_closed g) := by
    apply HomologicalComplex.from_single_hom_ext
    change (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (f + g))
        (quotientOriginalMorphismElement_closed (f + g))).f 0 =
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement_closed f)).f 0 +
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement g)
        (quotientOriginalMorphismElement_closed g)).f 0
    rw [quotientDGChainMorphismMapOfClosed_f_zero,
      quotientDGChainMorphismMapOfClosed_f_zero,
      quotientDGChainMorphismMapOfClosed_f_zero]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).truncLE'XIsoCycles
        ComplexShape.embeddingDownNat rfl ⟨by simp, fun k hk ↦ by
          dsimp [ComplexShape.embeddingDownNat] at hk; omega⟩).hom]
    rw [← cancel_mono ((quotientCoefficientCochainComplex K L).iCycles 0)]
    dsimp only [quotientDGChainZeroMapOfClosed]
    simp only [Preadditive.add_comp, Category.assoc, Iso.inv_hom_id_assoc,
      HomologicalComplex.liftCycles_i]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ULift.up (r.down • quotientOriginalMorphismElement (f + g)) =
      ULift.up (r.down • quotientOriginalMorphismElement f) +
      ULift.up (r.down • quotientOriginalMorphismElement g)
    rw [quotientOriginalMorphismElement_add']
    exact congrArg ULift.up
      (zsmul_add (quotientOriginalMorphismElement f) (quotientOriginalMorphismElement g) r.down)
  change ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement (f + g))
        (quotientOriginalMorphismElement_closed (f + g)))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x)) =
    ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement_closed f))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x)) +
    ((quotientModuleDoldKanEquivalence.inverse.map
      (quotientDGChainMorphismMapOfClosed (quotientOriginalMorphismElement g)
        (quotientOriginalMorphismElement_closed g))).app U).hom
      (((Functor.LaxMonoidal.ε quotientModuleDoldKanEquivalence.inverse).app U).hom
        ((Functor.LaxMonoidal.ε quotientCoefficientSimplicialForget).app U x))
  rw [hadd, Functor.map_add]
  rfl

private theorem biprodLimits_eHomWhiskerLeft_apply
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X g).app U f =
      (eComp SSet X Y Z).app U (f, (eHomEquiv SSet g).app U PUnit.unit) := rfl

private theorem biprodLimits_eHomWhiskerRight_apply
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y)
    (U : SimplexCategoryᵒᵖ) (g : (Y ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet f Z).app U g =
      (eComp SSet X Y Z).app U ((eHomEquiv SSet f).app U PUnit.unit, g) := rfl

private theorem biprodLimits_eHomWhiskerLeft_add
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (a b : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X g).app U (a + b) =
      (eHomWhiskerLeft SSet X g).app U a + (eHomWhiskerLeft SSet X g).app U b :=
  biprodLimits_eComp_add_left X Y Z U a b ((eHomEquiv SSet g).app U PUnit.unit)

private theorem biprodLimits_eHomWhiskerRight_add
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y)
    (U : SimplexCategoryᵒᵖ) (a b : (Y ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet f Z).app U (a + b) =
      (eHomWhiskerRight SSet f Z).app U a + (eHomWhiskerRight SSet f Z).app U b :=
  biprodLimits_eComp_add_right X Y Z U ((eHomEquiv SSet f).app U PUnit.unit) a b

private theorem biprodLimits_eHomWhiskerLeft_zero
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) :
    (eHomWhiskerLeft SSet X g).app U (0 : (X ⟶[SSet] Y).obj U) = 0 :=
  biprodLimits_eComp_zero_left X Y Z U ((eHomEquiv SSet g).app U PUnit.unit)

private theorem biprodLimits_eHomWhiskerRight_zero
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y)
    (U : SimplexCategoryᵒᵖ) :
    (eHomWhiskerRight SSet f Z).app U (0 : (Y ⟶[SSet] Z).obj U) = 0 :=
  biprodLimits_eComp_zero_right X Y Z U ((eHomEquiv SSet f).app U PUnit.unit)

private theorem biprodLimits_eHomWhiskerLeft_biprod_zero
    (X : CorrectedQuotientDGSimplicialCategory) {K L : ComplexCategory}
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] correctedQuotientDGObject K).obj U) :
    (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism (0 : K ⟶ L))).app U f = 0 := by
  rw [biprodLimits_eHomWhiskerLeft_apply, biprodLimits_eHomEquiv_zero,
    biprodLimits_eComp_zero_right]

private theorem biprodLimits_eHomWhiskerRight_biprod_zero
    {K L : ComplexCategory} (Z : CorrectedQuotientDGSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (g : (correctedQuotientDGObject L ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism (0 : K ⟶ L)) Z).app U g = 0 := by
  rw [biprodLimits_eHomWhiskerRight_apply, biprodLimits_eHomEquiv_zero,
    biprodLimits_eComp_zero_left]

private theorem biprodLimits_eHomWhiskerLeft_biprod_add
    (X : CorrectedQuotientDGSimplicialCategory) {K L : ComplexCategory} (g₁ g₂ : K ⟶ L)
    (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] correctedQuotientDGObject K).obj U) :
    (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism (g₁ + g₂))).app U f =
      (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism g₁)).app U f +
      (eHomWhiskerLeft SSet X (correctedQuotientDGBiprodMorphism g₂)).app U f := by
  rw [biprodLimits_eHomWhiskerLeft_apply, biprodLimits_eHomEquiv_add,
    biprodLimits_eComp_add_right]
  rfl

private theorem biprodLimits_eHomWhiskerRight_biprod_add
    {K L : ComplexCategory} (f₁ f₂ : K ⟶ L) (Z : CorrectedQuotientDGSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (g : (correctedQuotientDGObject L ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism (f₁ + f₂)) Z).app U g =
      (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism f₁) Z).app U g +
      (eHomWhiskerRight SSet (correctedQuotientDGBiprodMorphism f₂) Z).app U g := by
  rw [biprodLimits_eHomWhiskerRight_apply, biprodLimits_eHomEquiv_add,
    biprodLimits_eComp_add_left]
  rfl

private theorem biprodLimits_sset_hom_ext {A B : SSet.{1}} {f g : A ⟶ B}
    (h : ∀ (U : SimplexCategoryᵒᵖ) (x : A.obj U), f.app U x = g.app U x) : f = g := by
  apply CategoryTheory.NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  exact h U

private theorem biprodLimits_sset_enriched_eComp_assoc_apply
    {C : Type*} [EnrichedCategory SSet.{1} C]
    {W X Y Z : C} (U : SimplexCategoryᵒᵖ)
    (f : (W ⟶[SSet] X).obj U) (g : (X ⟶[SSet] Y).obj U) (h : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet W Y Z).app U ((eComp SSet W X Y).app U (f, g), h) =
      (eComp SSet W X Z).app U (f, (eComp SSet X Y Z).app U (g, h)) :=
  congrArg (fun k ↦ k.app U (f, (g, h))) (e_assoc SSet W X Y Z)

private theorem biprodLimits_eComp_assoc_apply
    {W X Y Z : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f : (W ⟶[SSet] X).obj U) (g : (X ⟶[SSet] Y).obj U) (h : (Y ⟶[SSet] Z).obj U) :
    (eComp SSet W Y Z).app U ((eComp SSet W X Y).app U (f, g), h) =
      (eComp SSet W X Z).app U (f, (eComp SSet X Y Z).app U (g, h)) :=
  biprodLimits_sset_enriched_eComp_assoc_apply U f g h

private theorem biprodLimits_eHomWhiskerLeft_id_apply
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X (𝟙 Y)).app U a = a :=
  congrArg (fun k ↦ k.app U a) (eHomWhiskerLeft_id SSet X Y)

private theorem biprodLimits_eHomWhiskerRight_id_apply
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerRight SSet (𝟙 X) Y).app U a = a :=
  congrArg (fun k ↦ k.app U a) (eHomWhiskerRight_id SSet X Y)

private theorem biprodLimits_eHomWhiskerLeft_comp_apply
    {X Y Z W : CorrectedQuotientDGSimplicialCategory} (f : Y ⟶ Z) (g : Z ⟶ W)
    (U : SimplexCategoryᵒᵖ) (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X g).app U ((eHomWhiskerLeft SSet X f).app U a) =
      (eHomWhiskerLeft SSet X (f ≫ g)).app U a :=
  congrArg (fun k ↦ k.app U a) (eHomWhiskerLeft_comp SSet X f g).symm

private theorem biprodLimits_eHomWhiskerRight_comp_apply
    {X Y Z W : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (a : (Z ⟶[SSet] W).obj U) :
    (eHomWhiskerRight SSet f W).app U ((eHomWhiskerRight SSet g W).app U a) =
      (eHomWhiskerRight SSet (f ≫ g) W).app U a :=
  congrArg (fun k ↦ k.app U a) (eHomWhiskerRight_comp SSet f g W).symm

private theorem biprodLimits_eHomWhisker_comm_apply
    {W X Y Z : CorrectedQuotientDGSimplicialCategory} (f : W ⟶ X) (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet W g).app U ((eHomWhiskerRight SSet f Y).app U a) =
      (eHomWhiskerRight SSet f Z).app U ((eHomWhiskerLeft SSet X g).app U a) := by
  simp only [biprodLimits_eHomWhiskerLeft_apply, biprodLimits_eHomWhiskerRight_apply,
    biprodLimits_eComp_assoc_apply]

private theorem biprodLimits_eHomWhiskerRight_eId_apply
    {X Y : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eHomWhiskerRight SSet f Y).app U ((eId SSet Y).app U x) =
      (eHomEquiv SSet f).app U x := by
  rcases x with ⟨⟩
  rw [biprodLimits_eHomWhiskerRight_apply]
  exact congrArg (fun k ↦ k.app U ((eHomEquiv SSet f).app U PUnit.unit))
    (e_comp_id SSet X Y)

private theorem biprodLimits_eHomWhiskerLeft_eHomEquiv_apply
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eHomWhiskerLeft SSet X g).app U ((eHomEquiv SSet f).app U x) =
      (eHomEquiv SSet (f ≫ g)).app U x := by
  rcases x with ⟨⟩
  rw [biprodLimits_eHomWhiskerLeft_apply]
  exact (congrArg (fun k ↦ k.app U PUnit.unit) (eHomEquiv_comp SSet f g)).symm

private theorem biprodLimits_eHomWhiskerRight_eHomEquiv_apply
    {X Y Z : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eHomWhiskerRight SSet f Z).app U ((eHomEquiv SSet g).app U x) =
      (eHomEquiv SSet (f ≫ g)).app U x := by
  rcases x with ⟨⟩
  rw [biprodLimits_eHomWhiskerRight_apply]
  exact (congrArg (fun k ↦ k.app U PUnit.unit) (eHomEquiv_comp SSet f g)).symm

private theorem biprodLimits_eComp_whisker_sandwich
    {A K L B L' M C : CorrectedQuotientDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ)
    (p : A ⟶ K) (i : L ⟶ B) (q : B ⟶ L') (j : M ⟶ C)
    (f : (K ⟶[SSet] L).obj U) (g : (L' ⟶[SSet] M).obj U) :
    (eComp SSet A B C).app U
      ((eHomWhiskerLeft SSet A i).app U ((eHomWhiskerRight SSet p L).app U f),
       (eHomWhiskerLeft SSet B j).app U ((eHomWhiskerRight SSet q M).app U g)) =
    (eHomWhiskerLeft SSet A j).app U
      ((eHomWhiskerRight SSet p M).app U
        ((eComp SSet K L' M).app U
          ((eHomWhiskerLeft SSet K (i ≫ q)).app U f, g))) := by
  simp only [biprodLimits_eHomWhiskerLeft_apply, biprodLimits_eHomWhiskerRight_apply]
  have hiq : (eHomEquiv SSet (i ≫ q)).app U PUnit.unit =
      (eComp SSet L B L').app U
        ((eHomEquiv SSet i).app U PUnit.unit, (eHomEquiv SSet q).app U PUnit.unit) :=
    congrArg (fun k ↦ k.app U PUnit.unit) (eHomEquiv_comp SSet i q)
  rw [hiq]
  simp only [biprodLimits_eComp_assoc_apply]

/-! #### Explicit projection helpers for `CorrectedQuotientDGProductSimplicialCategory` -/

private abbrev prodFst (X : CorrectedQuotientDGProductSimplicialCategory) :
    CorrectedQuotientDGSimplicialCategory :=
  (ForgetEnrichment.to SSet X).1

private abbrev prodSnd (X : CorrectedQuotientDGProductSimplicialCategory) :
    CorrectedQuotientDGSimplicialCategory :=
  (ForgetEnrichment.to SSet X).2

private abbrev prodObj (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    CorrectedQuotientDGProductSimplicialCategory :=
  ForgetEnrichment.of SSet (X₁, X₂)

private def prodHom
    {X Y : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : prodFst X ⟶ prodFst Y) (f₂ : prodSnd X ⟶ prodSnd Y) : X ⟶ Y :=
  (eHomEquiv SSet).symm
    (CartesianMonoidalCategory.lift (eHomEquiv SSet f₁) (eHomEquiv SSet f₂))

private theorem prod_eHomEquiv_prodHom
    {X Y : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : prodFst X ⟶ prodFst Y) (f₂ : prodSnd X ⟶ prodSnd Y) :
    eHomEquiv SSet (prodHom f₁ f₂) =
      CartesianMonoidalCategory.lift (eHomEquiv SSet f₁) (eHomEquiv SSet f₂) :=
  Equiv.apply_symm_apply _ _

private theorem prod_eHomEquiv_prodHom_app
    {X Y : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : prodFst X ⟶ prodFst Y) (f₂ : prodSnd X ⟶ prodSnd Y)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eHomEquiv SSet (prodHom f₁ f₂)).app U x =
      ((eHomEquiv SSet f₁).app U x, (eHomEquiv SSet f₂).app U x) := by
  rw [prod_eHomEquiv_prodHom]
  rfl

private theorem prod_eId_app
    (X : CorrectedQuotientDGProductSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eId SSet X).app U x =
      ((eId SSet (prodFst X)).app U x, (eId SSet (prodSnd X)).app U x) := rfl

private theorem prod_eComp_app
    (X Y Z : CorrectedQuotientDGProductSimplicialCategory)
    (U : SimplexCategoryᵒᵖ)
    (f₁ : (prodFst X ⟶[SSet] prodFst Y).obj U)
    (f₂ : (prodSnd X ⟶[SSet] prodSnd Y).obj U)
    (g₁ : (prodFst Y ⟶[SSet] prodFst Z).obj U)
    (g₂ : (prodSnd Y ⟶[SSet] prodSnd Z).obj U) :
    (eComp SSet X Y Z).app U ((f₁, f₂), (g₁, g₂)) =
      ((eComp SSet (prodFst X) (prodFst Y) (prodFst Z)).app U (f₁, g₁),
       (eComp SSet (prodSnd X) (prodSnd Y) (prodSnd Z)).app U (f₂, g₂)) := rfl

private theorem prod_eHomWhiskerLeft_app
    {X Y Z : CorrectedQuotientDGProductSimplicialCategory}
    (g₁ : prodFst Y ⟶ prodFst Z) (g₂ : prodSnd Y ⟶ prodSnd Z)
    (U : SimplexCategoryᵒᵖ)
    (f₁ : (prodFst X ⟶[SSet] prodFst Y).obj U)
    (f₂ : (prodSnd X ⟶[SSet] prodSnd Y).obj U) :
    (eHomWhiskerLeft SSet X (prodHom g₁ g₂)).app U (f₁, f₂) =
      ((eHomWhiskerLeft SSet (prodFst X) g₁).app U f₁,
       (eHomWhiskerLeft SSet (prodSnd X) g₂).app U f₂) := by
  change (eComp SSet X Y Z).app U
    ((f₁, f₂), (eHomEquiv SSet (prodHom g₁ g₂)).app U PUnit.unit) = _
  rw [prod_eHomEquiv_prodHom_app, prod_eComp_app]
  rfl

private theorem prod_eHomWhiskerRight_app
    {X Y Z : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : prodFst X ⟶ prodFst Y) (f₂ : prodSnd X ⟶ prodSnd Y)
    (U : SimplexCategoryᵒᵖ)
    (g₁ : (prodFst Y ⟶[SSet] prodFst Z).obj U)
    (g₂ : (prodSnd Y ⟶[SSet] prodSnd Z).obj U) :
    (eHomWhiskerRight SSet (prodHom f₁ f₂) Z).app U (g₁, g₂) =
      ((eHomWhiskerRight SSet f₁ (prodFst Z)).app U g₁,
       (eHomWhiskerRight SSet f₂ (prodSnd Z)).app U g₂) := by
  change (eComp SSet X Y Z).app U
    ((eHomEquiv SSet (prodHom f₁ f₂)).app U PUnit.unit, (g₁, g₂)) = _
  rw [prod_eHomEquiv_prodHom_app, prod_eComp_app]
  rfl

private theorem prodHom_id (X : CorrectedQuotientDGProductSimplicialCategory) :
    prodHom (𝟙 (prodFst X)) (𝟙 (prodSnd X)) = 𝟙 X := by
  apply (eHomEquiv SSet).injective
  apply biprodLimits_sset_hom_ext; intro U x
  rw [prod_eHomEquiv_prodHom_app, eHomEquiv_id, eHomEquiv_id, eHomEquiv_id]
  exact (prod_eId_app X U x).symm

private theorem prodHom_comp
    {X Y Z : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : prodFst X ⟶ prodFst Y) (f₂ : prodSnd X ⟶ prodSnd Y)
    (g₁ : prodFst Y ⟶ prodFst Z) (g₂ : prodSnd Y ⟶ prodSnd Z) :
    prodHom f₁ f₂ ≫ prodHom g₁ g₂ = prodHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  apply (eHomEquiv SSet).injective
  apply biprodLimits_sset_hom_ext; intro U x
  have hL : (eHomEquiv SSet (prodHom f₁ f₂ ≫ prodHom g₁ g₂)).app U x =
      (eComp SSet X Y Z).app U
        ((eHomEquiv SSet (prodHom f₁ f₂)).app U x,
         (eHomEquiv SSet (prodHom g₁ g₂)).app U x) :=
    congrArg (fun k ↦ k.app U x) (eHomEquiv_comp SSet (prodHom f₁ f₂) (prodHom g₁ g₂))
  rw [hL, prod_eHomEquiv_prodHom_app, prod_eHomEquiv_prodHom_app, prod_eComp_app,
    prod_eHomEquiv_prodHom_app]
  apply Prod.ext
  · exact (congrArg (fun k ↦ k.app U x) (eHomEquiv_comp SSet f₁ g₁)).symm
  · exact (congrArg (fun k ↦ k.app U x) (eHomEquiv_comp SSet f₂ g₂)).symm

private theorem biprod_lift_id_eq_inl_add_inr (K : ComplexCategory) :
    biprod.lift (𝟙 K) (𝟙 K) = (biprod.inl : K ⟶ K ⊞ K) + biprod.inr := by
  apply biprod.hom_ext <;> simp

private theorem biprod_desc_id_eq_fst_add_snd (K : ComplexCategory) :
    biprod.desc (𝟙 K) (𝟙 K) = (biprod.fst : K ⊞ K ⟶ K) + biprod.snd := by
  apply biprod.hom_ext' <;> simp

private theorem biprod_map_eq_sum {K₁ K₂ L₁ L₂ : ComplexCategory}
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) :
    biprod.map f₁ f₂ =
      biprod.fst ≫ f₁ ≫ biprod.inl + biprod.snd ≫ f₂ ≫ biprod.inr := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext <;> simp
  · apply biprod.hom_ext <;> simp

private theorem correctedQuotientDG_obj_eq (X : CorrectedQuotientDGSimplicialCategory) :
    ∃ K : ComplexCategory, correctedQuotientDGObject K = X :=
  ⟨correctedQuotientDGUnderlying X, correctedQuotientDGObjectEquiv.apply_symm_apply X⟩

private theorem correctedQuotientDG_prodObj_eq (X : CorrectedQuotientDGProductSimplicialCategory) :
    ∃ K₁ K₂ : ComplexCategory,
      prodObj (correctedQuotientDGObject K₁) (correctedQuotientDGObject K₂) = X := by
  refine ⟨correctedQuotientDGUnderlying (prodFst X),
    correctedQuotientDGUnderlying (prodSnd X), ?_⟩
  have h1 : correctedQuotientDGObject (correctedQuotientDGUnderlying (prodFst X)) = prodFst X :=
    correctedQuotientDGObjectEquiv.apply_symm_apply (prodFst X)
  have h2 : correctedQuotientDGObject (correctedQuotientDGUnderlying (prodSnd X)) = prodSnd X :=
    correctedQuotientDGObjectEquiv.apply_symm_apply (prodSnd X)
  rw [h1, h2]
  rfl

/-! ### Part 2: Strict enriched biproduct functor `⊞ : C × C ⥤[SSet] C` -/

/-- Lifts a morphism between underlying bounded complexes to `CorrectedQuotientDGSimplicialCategory`
without relying on definitional unfolding of `correctedQuotientDGObjectEquiv`. -/
private theorem correctedQuotientDGObject_underlying
    (X : CorrectedQuotientDGSimplicialCategory) :
    correctedQuotientDGObject (correctedQuotientDGUnderlying X) = X :=
  correctedQuotientDGObjectEquiv.apply_symm_apply X

private noncomputable def liftMorphism {X Y : CorrectedQuotientDGSimplicialCategory}
    (f : correctedQuotientDGUnderlying X ⟶ correctedQuotientDGUnderlying Y) : X ⟶ Y :=
  eqToHom (correctedQuotientDGObject_underlying X).symm ≫
    correctedQuotientDGBiprodMorphism f ≫
    eqToHom (correctedQuotientDGObject_underlying Y)

private theorem liftMorphism_id (X : CorrectedQuotientDGSimplicialCategory) :
    liftMorphism (X := X) (Y := X) (𝟙 (correctedQuotientDGUnderlying X)) = 𝟙 X := by
  rw [liftMorphism, correctedQuotientDGBiprodMorphism_id, Category.id_comp,
    eqToHom_trans, eqToHom_refl]

private theorem liftMorphism_id_obj (K : ComplexCategory) :
    liftMorphism (X := correctedQuotientDGObject K)
      (Y := correctedQuotientDGObject K) (𝟙 K) =
      𝟙 (correctedQuotientDGObject K) :=
  liftMorphism_id (correctedQuotientDGObject K)

private theorem liftMorphism_comp {X Y Z : CorrectedQuotientDGSimplicialCategory}
    (f : correctedQuotientDGUnderlying X ⟶ correctedQuotientDGUnderlying Y)
    (g : correctedQuotientDGUnderlying Y ⟶ correctedQuotientDGUnderlying Z) :
    liftMorphism (X := X) (Y := Y) f ≫ liftMorphism (X := Y) (Y := Z) g =
      liftMorphism (X := X) (Y := Z) (f ≫ g) := by
  simp [liftMorphism, correctedQuotientDGBiprodMorphism_comp]

private theorem liftMorphism_eq_of_eq {X Y : CorrectedQuotientDGSimplicialCategory}
    {f g : correctedQuotientDGUnderlying X ⟶ correctedQuotientDGUnderlying Y} (h : f = g) :
    liftMorphism (X := X) (Y := Y) f = liftMorphism (X := X) (Y := Y) g :=
  congrArg (liftMorphism (X := X) (Y := Y)) h

private theorem biprodLimits_eHomEquiv_liftMorphism_add
    {X Y : CorrectedQuotientDGSimplicialCategory}
    (f₁ f₂ : correctedQuotientDGUnderlying X ⟶ correctedQuotientDGUnderlying Y)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    (eHomEquiv SSet (liftMorphism (X := X) (Y := Y) (f₁ + f₂))).app U x =
      (eHomEquiv SSet (liftMorphism (X := X) (Y := Y) f₁)).app U x +
      (eHomEquiv SSet (liftMorphism (X := X) (Y := Y) f₂)).app U x := by
  obtain ⟨K, rfl⟩ := correctedQuotientDG_obj_eq X
  obtain ⟨L, rfl⟩ := correctedQuotientDG_obj_eq Y
  have hL : ∀ f : correctedQuotientDGUnderlying (correctedQuotientDGObject K) ⟶
      correctedQuotientDGUnderlying (correctedQuotientDGObject L),
      liftMorphism (X := correctedQuotientDGObject K) (Y := correctedQuotientDGObject L) f =
        correctedQuotientDGBiprodMorphism f := by
    intro f; simp [liftMorphism]
  rw [hL, hL, hL]
  exact biprodLimits_eHomEquiv_add f₁ f₂ U x

private theorem biprodLimits_eHomWhiskerLeft_liftMorphism_add
    {X Y Z : CorrectedQuotientDGSimplicialCategory}
    (f₁ f₂ : correctedQuotientDGUnderlying Y ⟶ correctedQuotientDGUnderlying Z)
    (U : SimplexCategoryᵒᵖ) (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X (liftMorphism (X := Y) (Y := Z) (f₁ + f₂))).app U a =
      (eHomWhiskerLeft SSet X (liftMorphism (X := Y) (Y := Z) f₁)).app U a +
      (eHomWhiskerLeft SSet X (liftMorphism (X := Y) (Y := Z) f₂)).app U a := by
  rw [biprodLimits_eHomWhiskerLeft_apply, biprodLimits_eHomWhiskerLeft_apply,
    biprodLimits_eHomWhiskerLeft_apply, biprodLimits_eHomEquiv_liftMorphism_add,
    biprodLimits_eComp_add_right]

private theorem biprodLimits_eHomWhiskerRight_liftMorphism_add
    {X Y Z : CorrectedQuotientDGSimplicialCategory}
    (f₁ f₂ : correctedQuotientDGUnderlying X ⟶ correctedQuotientDGUnderlying Y)
    (U : SimplexCategoryᵒᵖ) (a : (Y ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet (liftMorphism (X := X) (Y := Y) (f₁ + f₂)) Z).app U a =
      (eHomWhiskerRight SSet (liftMorphism (X := X) (Y := Y) f₁) Z).app U a +
      (eHomWhiskerRight SSet (liftMorphism (X := X) (Y := Y) f₂) Z).app U a := by
  rw [biprodLimits_eHomWhiskerRight_apply, biprodLimits_eHomWhiskerRight_apply,
    biprodLimits_eHomWhiskerRight_apply, biprodLimits_eHomEquiv_liftMorphism_add,
    biprodLimits_eComp_add_left]

private theorem biprodLimits_eHomWhiskerLeft_liftMorphism_zero
    {X Y Z : CorrectedQuotientDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ) (a : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X (liftMorphism (X := Y) (Y := Z) 0)).app U a = 0 := by
  obtain ⟨K, rfl⟩ := correctedQuotientDG_obj_eq Y
  obtain ⟨L, rfl⟩ := correctedQuotientDG_obj_eq Z
  have h0 : liftMorphism (X := correctedQuotientDGObject K) (Y := correctedQuotientDGObject L) 0 =
      correctedQuotientDGBiprodMorphism (0 : K ⟶ L) := by
    simp [liftMorphism]
  rw [h0]
  exact biprodLimits_eHomWhiskerLeft_biprod_zero X U a

private theorem biprodLimits_eHomWhiskerRight_liftMorphism_zero
    {X Y Z : CorrectedQuotientDGSimplicialCategory}
    (U : SimplexCategoryᵒᵖ) (a : (Y ⟶[SSet] Z).obj U) :
    (eHomWhiskerRight SSet (liftMorphism (X := X) (Y := Y) 0) Z).app U a = 0 := by
  obtain ⟨K, rfl⟩ := correctedQuotientDG_obj_eq X
  obtain ⟨L, rfl⟩ := correctedQuotientDG_obj_eq Y
  have h0 : liftMorphism (X := correctedQuotientDGObject K) (Y := correctedQuotientDGObject L) 0 =
      correctedQuotientDGBiprodMorphism (0 : K ⟶ L) := by
    simp [liftMorphism]
  rw [h0]
  exact biprodLimits_eHomWhiskerRight_biprod_zero Z U a

/-- Object map of the strict enriched biproduct functor. -/
abbrev correctedQuotientDGBiprodObj
    (X : CorrectedQuotientDGProductSimplicialCategory) :
    CorrectedQuotientDGSimplicialCategory :=
  correctedQuotientDGObject
    (correctedQuotientDGUnderlying (prodFst X) ⊞
      correctedQuotientDGUnderlying (prodSnd X))

/-- Structural biproduct projection `X₁ ⊞ X₂ ⟶ X₁` in `CorrectedQuotientDGSimplicialCategory`. -/
private noncomputable def biprodObjFst (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    correctedQuotientDGObject
        (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂) ⟶ X₁ :=
  liftMorphism
    (biprod.fst :
      correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂ ⟶
        correctedQuotientDGUnderlying X₁)

/-- Structural biproduct projection `X₁ ⊞ X₂ ⟶ X₂` in `CorrectedQuotientDGSimplicialCategory`. -/
private noncomputable def biprodObjSnd (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    correctedQuotientDGObject
        (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂) ⟶ X₂ :=
  liftMorphism
    (biprod.snd :
      correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂ ⟶
        correctedQuotientDGUnderlying X₂)

/-- Structural biproduct inclusion `X₁ ⟶ X₁ ⊞ X₂` in `CorrectedQuotientDGSimplicialCategory`. -/
private noncomputable def biprodObjInl (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    X₁ ⟶ correctedQuotientDGObject
        (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂) :=
  liftMorphism
    (biprod.inl :
      correctedQuotientDGUnderlying X₁ ⟶
        correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂)

/-- Structural biproduct inclusion `X₂ ⟶ X₁ ⊞ X₂` in `CorrectedQuotientDGSimplicialCategory`. -/
private noncomputable def biprodObjInr (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    X₂ ⟶ correctedQuotientDGObject
        (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂) :=
  liftMorphism
    (biprod.inr :
      correctedQuotientDGUnderlying X₂ ⟶
        correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂)

private theorem biprodObjInl_fst (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    biprodObjInl X₁ X₂ ≫ biprodObjFst X₁ X₂ = 𝟙 X₁ := by
  unfold biprodObjInl biprodObjFst
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inl_fst), liftMorphism_id]

private theorem biprodObjInr_snd (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    biprodObjInr X₁ X₂ ≫ biprodObjSnd X₁ X₂ = 𝟙 X₂ := by
  unfold biprodObjInr biprodObjSnd
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inr_snd), liftMorphism_id]

private theorem biprodObjInl_snd (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    biprodObjInl X₁ X₂ ≫ biprodObjSnd X₁ X₂ = liftMorphism (X := X₁) (Y := X₂) 0 := by
  unfold biprodObjInl biprodObjSnd
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inl_snd)]

private theorem biprodObjInr_fst (X₁ X₂ : CorrectedQuotientDGSimplicialCategory) :
    biprodObjInr X₁ X₂ ≫ biprodObjFst X₁ X₂ = liftMorphism (X := X₂) (Y := X₁) 0 := by
  unfold biprodObjInr biprodObjFst
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inr_fst)]

/-- Pointwise formula for the simplicial hom-object map of the biproduct functor:
`(f₁, f₂) ↦ fst ≫ f₁ ≫ inl + snd ≫ f₂ ≫ inr`. -/
private noncomputable def biprodHomMapApply
    {X₁ X₂ Y₁ Y₂ : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f₁ : (X₁ ⟶[SSet] Y₁).obj U) (f₂ : (X₂ ⟶[SSet] Y₂).obj U) :
    (correctedQuotientDGObject
        (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂) ⟶[SSet]
      correctedQuotientDGObject
        (correctedQuotientDGUnderlying Y₁ ⊞ correctedQuotientDGUnderlying Y₂)).obj U :=
  (eHomWhiskerLeft SSet _ (biprodObjInl Y₁ Y₂)).app U
    ((eHomWhiskerRight SSet (biprodObjFst X₁ X₂) Y₁).app U f₁) +
  (eHomWhiskerLeft SSet _ (biprodObjInr Y₁ Y₂)).app U
    ((eHomWhiskerRight SSet (biprodObjSnd X₁ X₂) Y₂).app U f₂)

private theorem sset_natTrans_naturality_apply {F G : SSet.{1}} (α : F ⟶ G)
    {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : F.obj U) :
    α.app V (F.map θ x) = G.map θ (α.app U x) :=
  congrArg (fun k ↦ k x) (α.naturality θ)

private theorem biprodHomMapApply_naturality
    {X₁ X₂ Y₁ Y₂ : CorrectedQuotientDGSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (f₁ : (X₁ ⟶[SSet] Y₁).obj U) (f₂ : (X₂ ⟶[SSet] Y₂).obj U) :
    biprodHomMapApply V
        ((X₁ ⟶[SSet] Y₁).map θ f₁) ((X₂ ⟶[SSet] Y₂).map θ f₂) =
      (correctedQuotientDGObject
          (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂) ⟶[SSet]
        correctedQuotientDGObject
          (correctedQuotientDGUnderlying Y₁ ⊞ correctedQuotientDGUnderlying Y₂)).map θ
        (biprodHomMapApply U f₁ f₂) := by
  unfold biprodHomMapApply
  rw [biprodLimits_homObj_map_add]
  rw [sset_natTrans_naturality_apply, sset_natTrans_naturality_apply,
    sset_natTrans_naturality_apply, sset_natTrans_naturality_apply]

private theorem biprodHomMapApply_id
    (X₁ X₂ : CorrectedQuotientDGSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{1}).obj U) :
    biprodHomMapApply U ((eId SSet X₁).app U x) ((eId SSet X₂).app U x) =
      (eId SSet (correctedQuotientDGObject
        (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂))).app U x := by
  unfold biprodHomMapApply biprodObjFst biprodObjSnd biprodObjInl biprodObjInr
  rw [biprodLimits_eHomWhiskerRight_eId_apply, biprodLimits_eHomWhiskerRight_eId_apply,
    biprodLimits_eHomWhiskerLeft_eHomEquiv_apply, biprodLimits_eHomWhiskerLeft_eHomEquiv_apply,
    liftMorphism_comp, liftMorphism_comp,
    ← biprodLimits_eHomEquiv_liftMorphism_add,
    liftMorphism_eq_of_eq (biprod.total), liftMorphism_id_obj, eHomEquiv_id]

private theorem biprodHomMapApply_comp
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f₁ : (X₁ ⟶[SSet] Y₁).obj U) (f₂ : (X₂ ⟶[SSet] Y₂).obj U)
    (g₁ : (Y₁ ⟶[SSet] Z₁).obj U) (g₂ : (Y₂ ⟶[SSet] Z₂).obj U) :
    biprodHomMapApply U
        ((eComp SSet X₁ Y₁ Z₁).app U (f₁, g₁))
        ((eComp SSet X₂ Y₂ Z₂).app U (f₂, g₂)) =
      (eComp SSet
          (correctedQuotientDGObject
            (correctedQuotientDGUnderlying X₁ ⊞ correctedQuotientDGUnderlying X₂))
          (correctedQuotientDGObject
            (correctedQuotientDGUnderlying Y₁ ⊞ correctedQuotientDGUnderlying Y₂))
          (correctedQuotientDGObject
            (correctedQuotientDGUnderlying Z₁ ⊞ correctedQuotientDGUnderlying Z₂))).app U
        (biprodHomMapApply U f₁ f₂, biprodHomMapApply U g₁ g₂) := by
  unfold biprodHomMapApply
  rw [biprodLimits_eComp_add_left, biprodLimits_eComp_add_right, biprodLimits_eComp_add_right]
  rw [biprodLimits_eComp_whisker_sandwich, biprodLimits_eComp_whisker_sandwich,
    biprodLimits_eComp_whisker_sandwich, biprodLimits_eComp_whisker_sandwich]
  rw [biprodObjInl_fst, biprodObjInl_snd, biprodObjInr_fst, biprodObjInr_snd,
    biprodLimits_eHomWhiskerLeft_id_apply, biprodLimits_eHomWhiskerLeft_id_apply,
    biprodLimits_eHomWhiskerLeft_liftMorphism_zero, biprodLimits_eHomWhiskerLeft_liftMorphism_zero,
    biprodLimits_eComp_zero_left, biprodLimits_eComp_zero_left,
    biprodLimits_eHomWhiskerRight_zero, biprodLimits_eHomWhiskerRight_zero,
    biprodLimits_eHomWhiskerLeft_zero, biprodLimits_eHomWhiskerLeft_zero,
    add_zero, zero_add]

private theorem sset_tensorHom_app_apply {F₁ F₂ G₁ G₂ : SSet.{1}}
    (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂) (U : SimplexCategoryᵒᵖ)
    (x : F₁.obj U) (y : F₂.obj U) :
    (α ⊗ₘ β).app U (x, y) = (α.app U x, β.app U y) := rfl

private theorem prod_homObj_map_apply
    {X Y : CorrectedQuotientDGProductSimplicialCategory}
    {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (f₁ : (prodFst X ⟶[SSet] prodFst Y).obj U)
    (f₂ : (prodSnd X ⟶[SSet] prodSnd Y).obj U) :
    (X ⟶[SSet] Y).map θ (f₁, f₂) =
      ((prodFst X ⟶[SSet] prodFst Y).map θ f₁,
       (prodSnd X ⟶[SSet] prodSnd Y).map θ f₂) := rfl

private theorem types_ofHom_apply {A B : Type 1} (f : A → B) (x : A) :
    (↾f : A ⟶ B) x = f x := rfl

/-- Simplicial hom-object map of the strict enriched biproduct functor:
`(f₁, f₂) ↦ fst ≫ f₁ ≫ inl + snd ≫ f₂ ≫ inr`. -/
noncomputable def correctedQuotientDGBiprodHomMap
    (X Y : CorrectedQuotientDGProductSimplicialCategory) :
    (X ⟶[SSet] Y) ⟶
      (correctedQuotientDGBiprodObj X ⟶[SSet] correctedQuotientDGBiprodObj Y) where
  app U := ↾fun p ↦
    biprodHomMapApply (X₁ := prodFst X) (X₂ := prodSnd X)
      (Y₁ := prodFst Y) (Y₂ := prodSnd Y) U p.1 p.2
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro ⟨f₁, f₂⟩
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, prod_homObj_map_apply,
      types_ofHom_apply, types_ofHom_apply]
    exact biprodHomMapApply_naturality (X₁ := prodFst X) (X₂ := prodSnd X)
      (Y₁ := prodFst Y) (Y₂ := prodSnd Y) θ f₁ f₂

private theorem correctedQuotientDGBiprodHomMap_app
    {X Y : CorrectedQuotientDGProductSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f₁ : (prodFst X ⟶[SSet] prodFst Y).obj U)
    (f₂ : (prodSnd X ⟶[SSet] prodSnd Y).obj U) :
    (correctedQuotientDGBiprodHomMap X Y).app U (f₁, f₂) =
      biprodHomMapApply U f₁ f₂ :=
  types_ofHom_apply _ (f₁, f₂)

private theorem correctedQuotientDGDiagonal_map_app
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet] Y).obj U) :
    (correctedQuotientDGDiagonalEnrichedFunctor.map X Y).app U f =
      (f, f) := rfl

private theorem correctedQuotientDGBiprodHomMap_diag_app
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f₁ f₂ : (X ⟶[SSet] Y).obj U) :
    (correctedQuotientDGBiprodHomMap
      (correctedQuotientDGDiagonalEnrichedFunctor.obj X)
      (correctedQuotientDGDiagonalEnrichedFunctor.obj Y)).app U (f₁, f₂) =
      biprodHomMapApply (X₁ := X) (X₂ := X) (Y₁ := Y) (Y₂ := Y) U f₁ f₂ :=
  types_ofHom_apply _ (f₁, f₂)

private def prodHomFromDiag
    {A : CorrectedQuotientDGSimplicialCategory}
    {Y : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : A ⟶ prodFst Y) (f₂ : A ⟶ prodSnd Y) :
    correctedQuotientDGDiagonalEnrichedFunctor.obj A ⟶ Y :=
  prodHom f₁ f₂

private def prodHomToDiag
    {X : CorrectedQuotientDGProductSimplicialCategory}
    {B : CorrectedQuotientDGSimplicialCategory}
    (f₁ : prodFst X ⟶ B) (f₂ : prodSnd X ⟶ B) :
    X ⟶ correctedQuotientDGDiagonalEnrichedFunctor.obj B :=
  prodHom f₁ f₂

private theorem prodHomFromDiag_eHomWhiskerLeft_app
    {A₀ A₁ : CorrectedQuotientDGSimplicialCategory}
    {Y : CorrectedQuotientDGProductSimplicialCategory}
    (g₁ : A₁ ⟶ prodFst Y) (g₂ : A₁ ⟶ prodSnd Y)
    (U : SimplexCategoryᵒᵖ)
    (f₁ f₂ : (A₀ ⟶[SSet] A₁).obj U) :
    (eHomWhiskerLeft SSet (correctedQuotientDGDiagonalEnrichedFunctor.obj A₀)
        (prodHomFromDiag g₁ g₂)).app U (f₁, f₂) =
      ((eHomWhiskerLeft SSet A₀ g₁).app U f₁,
       (eHomWhiskerLeft SSet A₀ g₂).app U f₂) :=
  prod_eHomWhiskerLeft_app
    (X := correctedQuotientDGDiagonalEnrichedFunctor.obj A₀)
    (Y := correctedQuotientDGDiagonalEnrichedFunctor.obj A₁) (Z := Y) g₁ g₂ U f₁ f₂

private theorem prodHomFromDiag_eHomWhiskerRight_app
    {A : CorrectedQuotientDGSimplicialCategory}
    {Y Z : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : A ⟶ prodFst Y) (f₂ : A ⟶ prodSnd Y)
    (U : SimplexCategoryᵒᵖ)
    (g₁ : (prodFst Y ⟶[SSet] prodFst Z).obj U)
    (g₂ : (prodSnd Y ⟶[SSet] prodSnd Z).obj U) :
    (eHomWhiskerRight SSet (prodHomFromDiag f₁ f₂) Z).app U (g₁, g₂) =
      ((eHomWhiskerRight SSet f₁ (prodFst Z)).app U g₁,
       (eHomWhiskerRight SSet f₂ (prodSnd Z)).app U g₂) :=
  prod_eHomWhiskerRight_app
    (X := correctedQuotientDGDiagonalEnrichedFunctor.obj A) (Y := Y) (Z := Z) f₁ f₂ U g₁ g₂

private theorem prodHomToDiag_eHomWhiskerLeft_app
    {X Y : CorrectedQuotientDGProductSimplicialCategory}
    {B : CorrectedQuotientDGSimplicialCategory}
    (g₁ : prodFst Y ⟶ B) (g₂ : prodSnd Y ⟶ B)
    (U : SimplexCategoryᵒᵖ)
    (f₁ : (prodFst X ⟶[SSet] prodFst Y).obj U)
    (f₂ : (prodSnd X ⟶[SSet] prodSnd Y).obj U) :
    (eHomWhiskerLeft SSet X (prodHomToDiag g₁ g₂)).app U (f₁, f₂) =
      ((eHomWhiskerLeft SSet (prodFst X) g₁).app U f₁,
       (eHomWhiskerLeft SSet (prodSnd X) g₂).app U f₂) :=
  prod_eHomWhiskerLeft_app (X := X) (Y := Y)
    (Z := correctedQuotientDGDiagonalEnrichedFunctor.obj B) g₁ g₂ U f₁ f₂

private theorem prodHomToDiag_eHomWhiskerRight_app
    {X : CorrectedQuotientDGProductSimplicialCategory}
    {B₀ B₁ : CorrectedQuotientDGSimplicialCategory}
    (f₁ : prodFst X ⟶ B₀) (f₂ : prodSnd X ⟶ B₀)
    (U : SimplexCategoryᵒᵖ)
    (g₁ g₂ : (B₀ ⟶[SSet] B₁).obj U) :
    (eHomWhiskerRight SSet (prodHomToDiag f₁ f₂)
        (correctedQuotientDGDiagonalEnrichedFunctor.obj B₁)).app U (g₁, g₂) =
      ((eHomWhiskerRight SSet f₁ B₁).app U g₁,
       (eHomWhiskerRight SSet f₂ B₁).app U g₂) :=
  prod_eHomWhiskerRight_app (X := X)
    (Y := correctedQuotientDGDiagonalEnrichedFunctor.obj B₀)
    (Z := correctedQuotientDGDiagonalEnrichedFunctor.obj B₁) f₁ f₂ U g₁ g₂

private noncomputable def biprodLiftDiag (X : CorrectedQuotientDGSimplicialCategory) :
    X ⟶ correctedQuotientDGObject
      (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X) :=
  liftMorphism
    (biprod.lift (𝟙 (correctedQuotientDGUnderlying X))
      (𝟙 (correctedQuotientDGUnderlying X)))

private noncomputable def biprodDescDiag (X : CorrectedQuotientDGSimplicialCategory) :
    correctedQuotientDGObject
      (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X) ⟶ X :=
  liftMorphism
    (biprod.desc (𝟙 (correctedQuotientDGUnderlying X))
      (𝟙 (correctedQuotientDGUnderlying X)))

private theorem biprodLiftDiag_fst (X : CorrectedQuotientDGSimplicialCategory) :
    biprodLiftDiag X ≫ biprodObjFst X X = 𝟙 X := by
  unfold biprodLiftDiag biprodObjFst
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.lift_fst _ _), liftMorphism_id]

private theorem biprodLiftDiag_snd (X : CorrectedQuotientDGSimplicialCategory) :
    biprodLiftDiag X ≫ biprodObjSnd X X = 𝟙 X := by
  unfold biprodLiftDiag biprodObjSnd
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.lift_snd _ _), liftMorphism_id]

private theorem biprodObjInl_descDiag (X : CorrectedQuotientDGSimplicialCategory) :
    biprodObjInl X X ≫ biprodDescDiag X = 𝟙 X := by
  unfold biprodObjInl biprodDescDiag
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inl_desc _ _), liftMorphism_id]

private theorem biprodObjInr_descDiag (X : CorrectedQuotientDGSimplicialCategory) :
    biprodObjInr X X ≫ biprodDescDiag X = 𝟙 X := by
  unfold biprodObjInr biprodDescDiag
  rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inr_desc _ _), liftMorphism_id]

private theorem eHomWhiskerLeft_biprodLiftDiag_apply
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X (biprodLiftDiag Y)).app U f =
      (eHomWhiskerLeft SSet X (biprodObjInl Y Y)).app U f +
      (eHomWhiskerLeft SSet X (biprodObjInr Y Y)).app U f := by
  unfold biprodLiftDiag biprodObjInl biprodObjInr
  rw [liftMorphism_eq_of_eq (biprod_lift_id_eq_inl_add_inr _),
    biprodLimits_eHomWhiskerLeft_liftMorphism_add]

private theorem eHomWhiskerRight_biprodDescDiag_apply
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerRight SSet (biprodDescDiag X) Y).app U f =
      (eHomWhiskerRight SSet (biprodObjFst X X) Y).app U f +
      (eHomWhiskerRight SSet (biprodObjSnd X X) Y).app U f := by
  unfold biprodDescDiag biprodObjFst biprodObjSnd
  rw [liftMorphism_eq_of_eq (biprod_desc_id_eq_fst_add_snd _),
    biprodLimits_eHomWhiskerRight_liftMorphism_add]

private theorem biprodLiftDiag_naturality_apply
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet X (biprodLiftDiag Y)).app U f =
      (eHomWhiskerRight SSet (biprodLiftDiag X)
        (correctedQuotientDGObject
          (correctedQuotientDGUnderlying Y ⊞ correctedQuotientDGUnderlying Y))).app U
        (biprodHomMapApply (X₁ := X) (X₂ := X) (Y₁ := Y) (Y₂ := Y) U f f) := by
  unfold biprodHomMapApply
  rw [eHomWhiskerLeft_biprodLiftDiag_apply,
    biprodLimits_eHomWhiskerRight_add,
    ← biprodLimits_eHomWhisker_comm_apply, ← biprodLimits_eHomWhisker_comm_apply,
    biprodLimits_eHomWhiskerRight_comp_apply, biprodLimits_eHomWhiskerRight_comp_apply,
    biprodLiftDiag_fst, biprodLiftDiag_snd,
    biprodLimits_eHomWhiskerRight_id_apply]

private theorem biprodDescDiag_naturality_apply
    {X Y : CorrectedQuotientDGSimplicialCategory} (U : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet] Y).obj U) :
    (eHomWhiskerLeft SSet
        (correctedQuotientDGObject
          (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X))
        (biprodDescDiag Y)).app U
        (biprodHomMapApply (X₁ := X) (X₂ := X) (Y₁ := Y) (Y₂ := Y) U f f) =
      (eHomWhiskerRight SSet (biprodDescDiag X) Y).app U f := by
  unfold biprodHomMapApply
  rw [eHomWhiskerRight_biprodDescDiag_apply,
    biprodLimits_eHomWhiskerLeft_add,
    biprodLimits_eHomWhiskerLeft_comp_apply, biprodLimits_eHomWhiskerLeft_comp_apply,
    biprodObjInl_descDiag, biprodObjInr_descDiag,
    biprodLimits_eHomWhiskerLeft_id_apply, biprodLimits_eHomWhiskerLeft_id_apply]

private theorem prodUnit_nat_aux
    {X Y FX FY : CorrectedQuotientDGSimplicialCategory}
    (hX : FX = correctedQuotientDGObject
      (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X))
    (hY : FY = correctedQuotientDGObject
      (correctedQuotientDGUnderlying Y ⊞ correctedQuotientDGUnderlying Y))
    (ηX : X ⟶ FX) (ηY : Y ⟶ FY)
    (hηX : HEq ηX (biprodLiftDiag X)) (hηY : HEq ηY (biprodLiftDiag Y))
    (m : (X ⟶[SSet] Y) ⟶ (FX ⟶[SSet] FY))
    (hm : ∀ (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] Y).obj U),
      HEq (m.app U f) (biprodHomMapApply (X₁ := X) (X₂ := X) (Y₁ := Y) (Y₂ := Y) U f f)) :
    𝟙 (X ⟶[SSet] Y) ≫ eHomWhiskerLeft SSet X ηY = m ≫ eHomWhiskerRight SSet ηX FY := by
  subst hX; subst hY
  cases eq_of_heq hηX
  cases eq_of_heq hηY
  apply biprodLimits_sset_hom_ext; intro U f
  rw [Category.id_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, eq_of_heq (hm U f)]
  exact biprodLiftDiag_naturality_apply U f

private theorem coprodCounit_nat_aux
    {X Y FX FY : CorrectedQuotientDGSimplicialCategory}
    (hX : FX = correctedQuotientDGObject
      (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X))
    (hY : FY = correctedQuotientDGObject
      (correctedQuotientDGUnderlying Y ⊞ correctedQuotientDGUnderlying Y))
    (εX : FX ⟶ X) (εY : FY ⟶ Y)
    (hεX : HEq εX (biprodDescDiag X)) (hεY : HEq εY (biprodDescDiag Y))
    (m : (X ⟶[SSet] Y) ⟶ (FX ⟶[SSet] FY))
    (hm : ∀ (U : SimplexCategoryᵒᵖ) (f : (X ⟶[SSet] Y).obj U),
      HEq (m.app U f) (biprodHomMapApply (X₁ := X) (X₂ := X) (Y₁ := Y) (Y₂ := Y) U f f)) :
    m ≫ eHomWhiskerLeft SSet FX εY = 𝟙 (X ⟶[SSet] Y) ≫ eHomWhiskerRight SSet εX Y := by
  subst hX; subst hY
  cases eq_of_heq hεX
  cases eq_of_heq hεY
  apply biprodLimits_sset_hom_ext; intro U f
  rw [Category.id_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, eq_of_heq (hm U f)]
  exact biprodDescDiag_naturality_apply U f

/-- The strict enriched biproduct functor `⊞ : C × C ⥤[SSet] C` in the corrected Drinfeld
DG quotient. -/
noncomputable def correctedQuotientDGBiprodEnrichedFunctor :
    EnrichedFunctor SSet
      CorrectedQuotientDGProductSimplicialCategory
      CorrectedQuotientDGSimplicialCategory where
  obj := correctedQuotientDGBiprodObj
  map := correctedQuotientDGBiprodHomMap
  map_id X := by
    apply biprodLimits_sset_hom_ext; intro U x
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, prod_eId_app,
      correctedQuotientDGBiprodHomMap_app]
    exact biprodHomMapApply_id (prodFst X) (prodSnd X) U x
  map_comp X Y Z := by
    apply biprodLimits_sset_hom_ext; intro U p
    rcases p with ⟨⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply,
      prod_eComp_app, correctedQuotientDGBiprodHomMap_app]
    rw [sset_tensorHom_app_apply,
      correctedQuotientDGBiprodHomMap_app, correctedQuotientDGBiprodHomMap_app]
    exact biprodHomMapApply_comp U f₁ f₂ g₁ g₂

private theorem correctedQuotientDGBiprodEnrichedFunctor_targetMapHom
    {X Y : CorrectedQuotientDGProductSimplicialCategory}
    (f₁ : correctedQuotientDGUnderlying (prodFst X) ⟶ correctedQuotientDGUnderlying (prodFst Y))
    (f₂ : correctedQuotientDGUnderlying (prodSnd X) ⟶ correctedQuotientDGUnderlying (prodSnd Y)) :
    EnrichedMappingCylinder.targetMapHom correctedQuotientDGBiprodEnrichedFunctor
        (prodHom (X := X) (Y := Y)
          (liftMorphism f₁)
          (liftMorphism f₂)) =
      liftMorphism (X := correctedQuotientDGBiprodObj X)
        (Y := correctedQuotientDGBiprodObj Y) (biprod.map f₁ f₂) := by
  apply (eHomEquiv SSet).injective
  rw [EnrichedMappingCylinder.eHomEquiv_targetMapHom]
  apply biprodLimits_sset_hom_ext; intro U x
  have hL : ((eHomEquiv SSet
        (prodHom (X := X) (Y := Y)
          (liftMorphism f₁)
          (liftMorphism f₂)) ≫
      correctedQuotientDGBiprodEnrichedFunctor.map X Y).app U x) =
      biprodHomMapApply U
        ((eHomEquiv SSet (liftMorphism f₁)).app U x)
        ((eHomEquiv SSet (liftMorphism f₂)).app U x) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, prod_eHomEquiv_prodHom_app]
    dsimp only [correctedQuotientDGBiprodEnrichedFunctor]
    exact correctedQuotientDGBiprodHomMap_app U
      ((eHomEquiv SSet (liftMorphism f₁)).app U x)
      ((eHomEquiv SSet (liftMorphism f₂)).app U x)
  rw [hL]
  unfold biprodHomMapApply biprodObjFst biprodObjSnd biprodObjInl biprodObjInr
  rw [biprodLimits_eHomWhiskerRight_eHomEquiv_apply,
    biprodLimits_eHomWhiskerRight_eHomEquiv_apply,
    biprodLimits_eHomWhiskerLeft_eHomEquiv_apply,
    biprodLimits_eHomWhiskerLeft_eHomEquiv_apply,
    liftMorphism_comp, liftMorphism_comp, liftMorphism_comp, liftMorphism_comp,
    ← biprodLimits_eHomEquiv_liftMorphism_add]
  exact congrArg (fun k ↦ (eHomEquiv SSet k).app U x)
    (liftMorphism_eq_of_eq (by rw [Category.assoc, Category.assoc, ← biprod_map_eq_sum]))

private theorem correctedQuotientDGDiagonalEnrichedFunctor_targetMapHom
    {X Y : CorrectedQuotientDGSimplicialCategory} (f : X ⟶ Y) :
    EnrichedMappingCylinder.targetMapHom correctedQuotientDGDiagonalEnrichedFunctor f =
      prodHom (X := correctedQuotientDGDiagonalEnrichedFunctor.obj X)
        (Y := correctedQuotientDGDiagonalEnrichedFunctor.obj Y) f f := by
  apply (eHomEquiv SSet).injective
  rw [EnrichedMappingCylinder.eHomEquiv_targetMapHom]
  apply biprodLimits_sset_hom_ext; intro U x
  rw [prod_eHomEquiv_prodHom_app]
  rfl

/-! ### Part 3: Strict enriched adjunctions `Δ ⊣ ⊞` and `⊞ ⊣ Δ` -/

/-- Unit of the strict enriched binary-product adjunction `Δ ⊣ ⊞`:
`η_X = biprod.lift (𝟙 X) (𝟙 X) : X ⟶ X ⊞ X`. -/
noncomputable def correctedQuotientDGProdUnit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory)
      (EnrichedFunctor.comp SSet
        correctedQuotientDGDiagonalEnrichedFunctor
        correctedQuotientDGBiprodEnrichedFunctor) :=
  SSetUnitGradedNatTrans.ofComponentHom
    biprodLiftDiag
    (fun X Y ↦ by
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id,
        correctedQuotientDGBiprodEnrichedFunctor]
      exact prodUnit_nat_aux rfl rfl (biprodLiftDiag X) (biprodLiftDiag Y)
        HEq.rfl HEq.rfl _ (fun U f ↦ by
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
            correctedQuotientDGDiagonal_map_app]
          exact heq_of_eq (correctedQuotientDGBiprodHomMap_diag_app U f f)))

/-- Counit of the strict enriched binary-product adjunction `Δ ⊣ ⊞`:
`ε_(X₁, X₂) = (biprod.fst, biprod.snd) : (X₁ ⊞ X₂, X₁ ⊞ X₂) ⟶ (X₁, X₂)`. -/
noncomputable def correctedQuotientDGProdCounit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.comp SSet
        correctedQuotientDGBiprodEnrichedFunctor
        correctedQuotientDGDiagonalEnrichedFunctor)
      (EnrichedFunctor.id SSet CorrectedQuotientDGProductSimplicialCategory) :=
  SSetUnitGradedNatTrans.ofComponentHom
    (fun X ↦
      prodHomFromDiag
        (biprodObjFst (prodFst X) (prodSnd X))
        (biprodObjSnd (prodFst X) (prodSnd X)))
    (fun X Y ↦ by
      apply biprodLimits_sset_hom_ext; intro U p
      rcases p with ⟨f₁, f₂⟩
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id,
        correctedQuotientDGBiprodEnrichedFunctor]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.id_app, ConcreteCategory.id_apply]
      rw [correctedQuotientDGBiprodHomMap_app, correctedQuotientDGDiagonal_map_app,
        prodHomFromDiag_eHomWhiskerLeft_app, prodHomFromDiag_eHomWhiskerRight_app]
      apply Prod.ext
      · dsimp only
        unfold biprodHomMapApply
        rw [biprodLimits_eHomWhiskerLeft_add,
          biprodLimits_eHomWhiskerLeft_comp_apply, biprodLimits_eHomWhiskerLeft_comp_apply,
          biprodObjInl_fst, biprodObjInr_fst,
          biprodLimits_eHomWhiskerLeft_id_apply,
          biprodLimits_eHomWhiskerLeft_liftMorphism_zero, add_zero]
      · dsimp only
        unfold biprodHomMapApply
        rw [biprodLimits_eHomWhiskerLeft_add,
          biprodLimits_eHomWhiskerLeft_comp_apply, biprodLimits_eHomWhiskerLeft_comp_apply,
          biprodObjInl_snd, biprodObjInr_snd,
          biprodLimits_eHomWhiskerLeft_id_apply,
          biprodLimits_eHomWhiskerLeft_liftMorphism_zero, zero_add])

private theorem prodHom_diag_eq_id {X : CorrectedQuotientDGSimplicialCategory}
    {f₁ f₂ : X ⟶ X} (h₁ : f₁ = 𝟙 X) (h₂ : f₂ = 𝟙 X) :
    prodHom (X := correctedQuotientDGDiagonalEnrichedFunctor.obj X)
      (Y := correctedQuotientDGDiagonalEnrichedFunctor.obj X) f₁ f₂ =
      𝟙 (correctedQuotientDGDiagonalEnrichedFunctor.obj X) := by
  subst h₁; subst h₂
  exact prodHom_id (correctedQuotientDGDiagonalEnrichedFunctor.obj X)

/-- Strict left triangle identity for `Δ ⊣ ⊞`. -/
theorem correctedQuotientDGProd_left_triangle
    (X : CorrectedQuotientDGSimplicialCategory) :
    EnrichedMappingCylinder.targetMapHom correctedQuotientDGDiagonalEnrichedFunctor
        (correctedQuotientDGProdUnit.componentHom X) ≫
      correctedQuotientDGProdCounit.componentHom
        (correctedQuotientDGDiagonalEnrichedFunctor.obj X) =
      𝟙 (correctedQuotientDGDiagonalEnrichedFunctor.obj X) := by
  simp only [correctedQuotientDGProdUnit, correctedQuotientDGProdCounit,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  unfold biprodLiftDiag prodHomFromDiag
  rw [correctedQuotientDGDiagonalEnrichedFunctor_targetMapHom, prodHom_comp]
  have hfst :
      liftMorphism (X := X)
        (Y := correctedQuotientDGObject
          (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X))
        (biprod.lift (𝟙 (correctedQuotientDGUnderlying X))
          (𝟙 (correctedQuotientDGUnderlying X))) ≫
        biprodObjFst X X = 𝟙 X := by
    unfold biprodObjFst
    rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.lift_fst _ _), liftMorphism_id]
  have hsnd :
      liftMorphism (X := X)
        (Y := correctedQuotientDGObject
          (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X))
        (biprod.lift (𝟙 (correctedQuotientDGUnderlying X))
          (𝟙 (correctedQuotientDGUnderlying X))) ≫
        biprodObjSnd X X = 𝟙 X := by
    unfold biprodObjSnd
    rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.lift_snd _ _), liftMorphism_id]
  exact prodHom_diag_eq_id hfst hsnd

/-- Strict right triangle identity for `Δ ⊣ ⊞`. -/
theorem correctedQuotientDGProd_right_triangle
    (X : CorrectedQuotientDGProductSimplicialCategory) :
    correctedQuotientDGProdUnit.componentHom
        (correctedQuotientDGBiprodEnrichedFunctor.obj X) ≫
      EnrichedMappingCylinder.targetMapHom correctedQuotientDGBiprodEnrichedFunctor
        (correctedQuotientDGProdCounit.componentHom X) =
      𝟙 (correctedQuotientDGBiprodEnrichedFunctor.obj X) := by
  simp only [correctedQuotientDGProdUnit, correctedQuotientDGProdCounit,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  unfold biprodLiftDiag prodHomFromDiag biprodObjFst biprodObjSnd
  rw [correctedQuotientDGBiprodEnrichedFunctor_targetMapHom,
    liftMorphism_comp]
  have h : biprod.lift (𝟙 (correctedQuotientDGUnderlying (prodFst X) ⊞
      correctedQuotientDGUnderlying (prodSnd X)))
      (𝟙 (correctedQuotientDGUnderlying (prodFst X) ⊞
        correctedQuotientDGUnderlying (prodSnd X))) ≫
      biprod.map biprod.fst biprod.snd = 𝟙 _ := by
    apply biprod.hom_ext <;> simp
  exact (liftMorphism_eq_of_eq h).trans (liftMorphism_id _)

/-- Unit of the strict enriched binary-coproduct adjunction `⊞ ⊣ Δ`:
`η_(X₁, X₂) = (biprod.inl, biprod.inr) : (X₁, X₂) ⟶ (X₁ ⊞ X₂, X₁ ⊞ X₂)`. -/
noncomputable def correctedQuotientDGCoprodUnit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.id SSet CorrectedQuotientDGProductSimplicialCategory)
      (EnrichedFunctor.comp SSet
        correctedQuotientDGBiprodEnrichedFunctor
        correctedQuotientDGDiagonalEnrichedFunctor) :=
  SSetUnitGradedNatTrans.ofComponentHom
    (fun X ↦
      prodHomToDiag
        (biprodObjInl (prodFst X) (prodSnd X))
        (biprodObjInr (prodFst X) (prodSnd X)))
    (fun X Y ↦ by
      apply biprodLimits_sset_hom_ext; intro U p
      rcases p with ⟨f₁, f₂⟩
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id,
        correctedQuotientDGBiprodEnrichedFunctor]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.id_app, ConcreteCategory.id_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [correctedQuotientDGBiprodHomMap_app, correctedQuotientDGDiagonal_map_app,
        prodHomToDiag_eHomWhiskerLeft_app, prodHomToDiag_eHomWhiskerRight_app]
      apply Prod.ext
      · dsimp only
        unfold biprodHomMapApply
        rw [biprodLimits_eHomWhiskerRight_add,
          ← biprodLimits_eHomWhisker_comm_apply, ← biprodLimits_eHomWhisker_comm_apply,
          biprodLimits_eHomWhiskerRight_comp_apply, biprodLimits_eHomWhiskerRight_comp_apply,
          biprodObjInl_fst, biprodObjInl_snd,
          biprodLimits_eHomWhiskerRight_id_apply,
          biprodLimits_eHomWhiskerRight_liftMorphism_zero, biprodLimits_eHomWhiskerLeft_zero,
          add_zero]
      · dsimp only
        unfold biprodHomMapApply
        rw [biprodLimits_eHomWhiskerRight_add,
          ← biprodLimits_eHomWhisker_comm_apply, ← biprodLimits_eHomWhisker_comm_apply,
          biprodLimits_eHomWhiskerRight_comp_apply, biprodLimits_eHomWhiskerRight_comp_apply,
          biprodObjInr_fst, biprodObjInr_snd,
          biprodLimits_eHomWhiskerRight_id_apply,
          biprodLimits_eHomWhiskerRight_liftMorphism_zero, biprodLimits_eHomWhiskerLeft_zero,
          zero_add])

/-- Counit of the strict enriched binary-coproduct adjunction `⊞ ⊣ Δ`:
`ε_X = biprod.desc (𝟙 X) (𝟙 X) : X ⊞ X ⟶ X`. -/
noncomputable def correctedQuotientDGCoprodCounit :
    SSetUnitGradedNatTrans
      (EnrichedFunctor.comp SSet
        correctedQuotientDGDiagonalEnrichedFunctor
        correctedQuotientDGBiprodEnrichedFunctor)
      (EnrichedFunctor.id SSet CorrectedQuotientDGSimplicialCategory) :=
  SSetUnitGradedNatTrans.ofComponentHom
    biprodDescDiag
    (fun X Y ↦ by
      dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id,
        correctedQuotientDGBiprodEnrichedFunctor]
      exact coprodCounit_nat_aux rfl rfl (biprodDescDiag X) (biprodDescDiag Y)
        HEq.rfl HEq.rfl _ (fun U f ↦ by
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
            correctedQuotientDGDiagonal_map_app]
          exact heq_of_eq (correctedQuotientDGBiprodHomMap_diag_app U f f)))

/-- Strict left triangle identity for `⊞ ⊣ Δ`. -/
theorem correctedQuotientDGCoprod_left_triangle
    (X : CorrectedQuotientDGProductSimplicialCategory) :
    EnrichedMappingCylinder.targetMapHom correctedQuotientDGBiprodEnrichedFunctor
        (correctedQuotientDGCoprodUnit.componentHom X) ≫
      correctedQuotientDGCoprodCounit.componentHom
        (correctedQuotientDGBiprodEnrichedFunctor.obj X) =
      𝟙 (correctedQuotientDGBiprodEnrichedFunctor.obj X) := by
  simp only [correctedQuotientDGCoprodUnit, correctedQuotientDGCoprodCounit,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  unfold biprodDescDiag prodHomToDiag biprodObjInl biprodObjInr
  rw [correctedQuotientDGBiprodEnrichedFunctor_targetMapHom,
    liftMorphism_comp]
  have h : biprod.map biprod.inl biprod.inr ≫
      biprod.desc (𝟙 (correctedQuotientDGUnderlying (prodFst X) ⊞
          correctedQuotientDGUnderlying (prodSnd X)))
        (𝟙 (correctedQuotientDGUnderlying (prodFst X) ⊞
          correctedQuotientDGUnderlying (prodSnd X))) = 𝟙 _ := by
    apply biprod.hom_ext' <;> simp
  exact (liftMorphism_eq_of_eq h).trans (liftMorphism_id _)

/-- Strict right triangle identity for `⊞ ⊣ Δ`. -/
theorem correctedQuotientDGCoprod_right_triangle
    (X : CorrectedQuotientDGSimplicialCategory) :
    correctedQuotientDGCoprodUnit.componentHom
        (correctedQuotientDGDiagonalEnrichedFunctor.obj X) ≫
      EnrichedMappingCylinder.targetMapHom correctedQuotientDGDiagonalEnrichedFunctor
        (correctedQuotientDGCoprodCounit.componentHom X) =
      𝟙 (correctedQuotientDGDiagonalEnrichedFunctor.obj X) := by
  simp only [correctedQuotientDGCoprodUnit, correctedQuotientDGCoprodCounit,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  unfold biprodDescDiag prodHomToDiag
  rw [correctedQuotientDGDiagonalEnrichedFunctor_targetMapHom, prodHom_comp]
  have hinl :
      biprodObjInl X X ≫
        liftMorphism
          (X := correctedQuotientDGObject
            (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X))
          (Y := X)
          (biprod.desc (𝟙 (correctedQuotientDGUnderlying X))
            (𝟙 (correctedQuotientDGUnderlying X))) = 𝟙 X := by
    unfold biprodObjInl
    rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inl_desc _ _), liftMorphism_id]
  have hinr :
      biprodObjInr X X ≫
        liftMorphism
          (X := correctedQuotientDGObject
            (correctedQuotientDGUnderlying X ⊞ correctedQuotientDGUnderlying X))
          (Y := X)
          (biprod.desc (𝟙 (correctedQuotientDGUnderlying X))
            (𝟙 (correctedQuotientDGUnderlying X))) = 𝟙 X := by
    unfold biprodObjInr
    rw [liftMorphism_comp, liftMorphism_eq_of_eq (biprod.inr_desc _ _), liftMorphism_id]
  exact prodHom_diag_eq_id hinl hinr

end DrinfeldWord
end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
