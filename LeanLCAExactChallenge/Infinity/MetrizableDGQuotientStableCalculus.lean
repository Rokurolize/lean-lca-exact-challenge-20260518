/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientFiniteBicomplete
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeRecognitionWire
import LeanLCAExactChallenge.Infinity.InnerAnodyneMapping

/-!
# Comma-category adjoint functor theorem in `SSet.QCat` and stable square calculus assembly

This file builds the general `SSet.QCat` comma-category adjoint functor theorem and connects it
with `endpointFiberRecognition` and the finite-bicompleteness skeletal induction of
`MetrizableDGQuotientFiniteBicomplete`:

1. **General retract-homotopy adjunctions in `SSet.QCat`**:
   `qcatAdjunction_of_retractHomotopy_left` and `qcatAdjunction_of_retractHomotopy_right`.
2. **Comma and cocomma quasicategories** `qcatComma L` (`A ×_B B^{Δ[1]}`) and `qcatCocomma R`
   (`B^{Δ[1]} ×_B A`), proved to be quasicategories via inner fibrations, together with their
   canonical strict simplicial-homotopy adjunctions
   `qcatComma_section_adj_fst : qcatCommaSection L ⊣ qcatCommaFst L` and
   `qcatCocomma_snd_adj_section : qcatCocommaSnd R ⊣ qcatCocommaSection R`.
3. **Comma-category adjoint functor theorems** `isLeftAdjoint_of_commaEquiv`,
   `isRightAdjoint_of_cocommaEquiv`, and their `endpointFiberRecognition` specializations
   `isLeftAdjoint_of_commaEndpointFiber` and `isRightAdjoint_of_cocommaEndpointFiber`.
4. **End-to-end assembly for `correctedQuotientDGQCat`**:
   `correctedQuotientDG_stableCornerExtensionData_of_commaEquiv` and
   `correctedQuotientDG_stableSquareCalculus_of_pushoutGluing`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
attribute [-instance] ULift.semiring

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped MonoidalCategory Bicategory Simplicial

universe u

/-! ### Part 1: General retract-homotopy adjunctions in `SSet.QCat` -/

section RetractHomotopyAdjunction

local instance qcatStableCalcHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private def qcatMapVertexLocal {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    ((ihom A.obj).obj B.obj) _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom A.obj).obj B.obj) (MonoidalClosed.curry' f.hom)

private def qcatHomotopySimplexLocal {A B : SSet.QCat.{u}}
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    ((ihom A.obj).obj B.obj) _⦋1⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry η)

private theorem qcatHomotopySimplexLocal_const {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    qcatHomotopySimplexLocal (CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom) =
      (SSet.Edge.id (qcatMapVertexLocal f)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  rw [qcatHomotopySimplexLocal, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)))
  have hσ : SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)) =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom := by
    have h1 : SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)) =
        SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm (qcatMapVertexLocal f) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv.symm (qcatMapVertexLocal f)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1))) =
        ((ihom A.obj).obj B.obj).σ 0 (qcatMapVertexLocal f)
      rw [SSet.yonedaEquiv_symm_app]
      rfl
    rw [h1]
    have h2 : SSet.yonedaEquiv.symm (qcatMapVertexLocal f) =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change qcatMapVertexLocal f =
        (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom).app
          (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      rfl
    rw [h2, ← Category.assoc]
    congr 1
  rw [hσ, MonoidalClosed.uncurry_natural_left]
  change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom =
    (A.obj ◁ CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) ≫ (ρ_ A.obj).hom ≫ f.hom
  rw [← Category.assoc]
  congr 1

private theorem internalHomPrecomp_app_qcatHomotopySimplexLocal
    {X A B : SSet.QCat.{u}} (L : X ⟶ A) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    (internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplexLocal η) =
      qcatHomotopySimplexLocal ((L.hom ▷ (Δ[1] : SSet.{u})) ≫ η) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm
      ((internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplexLocal η)) =
      MonoidalClosed.curry η ≫ internalHomPrecomp L.hom B.obj := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [h1, qcatHomotopySimplexLocal, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_natural_left, internalHomPrecomp, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private theorem ihomMap_app_qcatHomotopySimplexLocal
    {A B Y : SSet.QCat.{u}} (R : B ⟶ Y) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    ((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplexLocal η) =
      qcatHomotopySimplexLocal (η ≫ R.hom) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm
      (((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplexLocal η)) =
      MonoidalClosed.curry η ≫ (ihom A.obj).map R.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [h1, qcatHomotopySimplexLocal, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]

private theorem qcat_base_eqToHom_heq_local
    {A B : SSet.QCat.{u}} {f g : A ⟶ B} (h : f = g) :
    HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom h))
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertexLocal f))) := by
  subst h
  simp only [eqToHom_refl]
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_id]
  have hid : edgeHomotopyClass (SSet.Edge.id (qcatMapVertexLocal f)) = 𝟙 _ := by
    dsimp only [edgeHomotopyClass]
    rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rfl
  exact heq_of_eq hid.symm

/-- Left whiskering of a homotopy `2`-cell along `L` collapses to `eqToHom` when the
precomposed homotopy is constant. -/
theorem qcatTwoCellOfHomotopy_whiskerLeft_const
    {X A B : SSet.QCat.{u}} (L : X ⟶ A) {f g : A ⟶ B}
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom)
    (hfg : L ≫ f = L ≫ g)
    (hconst : (L.hom ▷ (Δ[1] : SSet.{u})) ≫ η =
      CartesianMonoidalCategory.fst X.obj (Δ[1] : SSet.{u}) ≫ (L ≫ f).hom) :
    L ◁ qcatTwoCellOfHomotopy f g η h0 h1 = eqToHom hfg := by
  have hheq : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      (L ◁ qcatTwoCellOfHomotopy f g η h0 h1))
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertexLocal (L ≫ f)))) := by
    refine (qcat_base_whiskerLeft_heq L (qcatTwoCellOfHomotopy f g η h0 h1)).trans ?_
    change HEq ((SSet.hoFunctor.map (internalHomPrecomp L.hom B.obj)).toFunctor.map
      (edgeHomotopyClass _)) _
    refine (edgeHomotopyClass_map_heq _ (internalHomPrecomp L.hom B.obj)).trans ?_
    have hsrc : (internalHomPrecomp L.hom B.obj).app (op ⦋0⦌) (qcatMapVertexLocal f) =
        qcatMapVertexLocal (L ≫ f) := by
      apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    have htgt : (internalHomPrecomp L.hom B.obj).app (op ⦋0⦌) (qcatMapVertexLocal g) =
        qcatMapVertexLocal (L ≫ f) := by
      rw [hfg]; apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    refine (edgeHomotopyClass_castEndpoints_heq hsrc.symm htgt.symm _).symm.trans ?_
    refine heq_of_eq (congrArg edgeHomotopyClass ?_)
    apply SSet.Edge.ext
    have hcast : ∀ {Y : SSet.{u}} {x₀ x₁ y₀ y₁ : Y _⦋0⦌}
        (p₀ : x₀ = y₀) (p₁ : x₁ = y₁) (e : SSet.Edge y₀ y₁),
        (SSet.Edge.castEndpoints p₀ p₁ e).edge = e.edge := by
      intro _ _ _ _ _ p₀ p₁ _; subst p₀; subst p₁; rfl
    rw [hcast]
    change (internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplexLocal η) =
      (SSet.Edge.id (qcatMapVertexLocal (L ≫ f))).edge
    rw [internalHomPrecomp_app_qcatHomotopySimplexLocal, hconst, qcatHomotopySimplexLocal_const]
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  exact eq_of_heq (hheq.trans (qcat_base_eqToHom_heq_local hfg).symm)

/-- Right whiskering of a homotopy `2`-cell along `R` collapses to `eqToHom` when the
postcomposed homotopy is constant. -/
theorem qcatTwoCellOfHomotopy_whiskerRight_const
    {A B Y : SSet.QCat.{u}} {f g : A ⟶ B} (R : B ⟶ Y)
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom)
    (hfg : f ≫ R = g ≫ R)
    (hconst : η ≫ R.hom =
      CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ (f ≫ R).hom) :
    qcatTwoCellOfHomotopy f g η h0 h1 ▷ R = eqToHom hfg := by
  have hheq : HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base
      (qcatTwoCellOfHomotopy f g η h0 h1 ▷ R))
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertexLocal (f ≫ R)))) := by
    refine (qcat_base_whiskerRight_heq (qcatTwoCellOfHomotopy f g η h0 h1) R).trans ?_
    change HEq ((SSet.hoFunctor.map ((ihom A.obj).map R.hom)).toFunctor.map
      (edgeHomotopyClass _)) _
    refine (edgeHomotopyClass_map_heq _ ((ihom A.obj).map R.hom)).trans ?_
    have hsrc : ((ihom A.obj).map R.hom).app (op ⦋0⦌) (qcatMapVertexLocal f) =
        qcatMapVertexLocal (f ≫ R) := by
      apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    have htgt : ((ihom A.obj).map R.hom).app (op ⦋0⦌) (qcatMapVertexLocal g) =
        qcatMapVertexLocal (f ≫ R) := by
      rw [hfg]; apply EnrichedMappingCylinder.internalHomVertexMap_injective; rfl
    refine (edgeHomotopyClass_castEndpoints_heq hsrc.symm htgt.symm _).symm.trans ?_
    refine heq_of_eq (congrArg edgeHomotopyClass ?_)
    apply SSet.Edge.ext
    have hcast : ∀ {Z : SSet.{u}} {x₀ x₁ y₀ y₁ : Z _⦋0⦌}
        (p₀ : x₀ = y₀) (p₁ : x₁ = y₁) (e : SSet.Edge y₀ y₁),
        (SSet.Edge.castEndpoints p₀ p₁ e).edge = e.edge := by
      intro _ _ _ _ _ p₀ p₁ _; subst p₀; subst p₁; rfl
    rw [hcast]
    change ((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplexLocal η) =
      (SSet.Edge.id (qcatMapVertexLocal (f ≫ R))).edge
    rw [ihomMap_app_qcatHomotopySimplexLocal, hconst, qcatHomotopySimplexLocal_const]
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  exact eq_of_heq (hheq.trans (qcat_base_eqToHom_heq_local hfg).symm)

private theorem whiskerRight_eqToHom_local {A B C : SSet.QCat.{u}}
    {u v : A ⟶ B} (h : u = v) (R : B ⟶ C) :
    eqToHom h ▷ R = eqToHom (congrArg (fun k ↦ k ≫ R) h) := by
  subst h; simp

private theorem whiskerLeft_eqToHom_local {A B C : SSet.QCat.{u}}
    (L : A ⟶ B) {u v : B ⟶ C} (h : u = v) :
    L ◁ eqToHom h = eqToHom (congrArg (fun k ↦ L ≫ k) h) := by
  subst h; simp

/-- A strict retract `F ≫ G = 𝟙 A` with a simplicial homotopy `η : G ≫ F ⇒ 𝟙 B` that is
constant along `F` and `G` induces a bicategorical adjunction `F ⊣ G` in `SSet.QCat`. -/
def qcatAdjunction_of_retractHomotopy_left {A B : SSet.QCat.{u}}
    (F : A ⟶ B) (G : B ⟶ A) (hFG : F ≫ G = 𝟙 A)
    (η : B.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ B.obj).inv ≫ (B.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η =
      (G ≫ F).hom)
    (h1 : (ρ_ B.obj).inv ≫ (B.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η =
      𝟙 B.obj)
    (hpre : (F.hom ▷ (Δ[1] : SSet.{u})) ≫ η =
      CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ (F ≫ G ≫ F).hom)
    (hpost : η ≫ G.hom =
      CartesianMonoidalCategory.fst B.obj (Δ[1] : SSet.{u}) ≫ ((G ≫ F) ≫ G).hom) :
    Bicategory.Adjunction F G where
  unit := eqToHom hFG.symm
  counit := qcatTwoCellOfHomotopy (G ≫ F) (𝟙 B) η h0 h1
  left_triangle := by
    dsimp only [Bicategory.leftZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := (F ≫ G) ≫ F) (g := F ≫ G ≫ F)).hom =
        eqToHom (Category.assoc F G F) := by
      change (α_ F G F).hom = _
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F G F)
    have hWR := whiskerRight_eqToHom_local hFG.symm F
    have hWL : F ◁ qcatTwoCellOfHomotopy (G ≫ F) (𝟙 B) η h0 h1 =
        eqToHom (show F ≫ G ≫ F = F ≫ 𝟙 B by
          rw [← Category.assoc, hFG, Category.id_comp, Category.comp_id]) :=
      qcatTwoCellOfHomotopy_whiskerLeft_const F η h0 h1
        (show F ≫ G ≫ F = F ≫ 𝟙 B by
          rw [← Category.assoc, hFG, Category.id_comp, Category.comp_id]) hpre
    rw [hbic, hWR, hWL]
    simp only [eqToHom_trans, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  right_triangle := by
    dsimp only [Bicategory.rightZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := G ≫ F ≫ G) (g := (G ≫ F) ≫ G)).hom =
        eqToHom (Category.assoc G F G).symm := by
      change (α_ G F G).inv = _
      exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G F G)
    have hWL := whiskerLeft_eqToHom_local G hFG.symm
    have hWR : qcatTwoCellOfHomotopy (G ≫ F) (𝟙 B) η h0 h1 ▷ G =
        eqToHom (show (G ≫ F) ≫ G = 𝟙 B ≫ G by
          rw [Category.assoc, hFG, Category.comp_id, Category.id_comp]) :=
      qcatTwoCellOfHomotopy_whiskerRight_const G η h0 h1
        (show (G ≫ F) ≫ G = 𝟙 B ≫ G by
          rw [Category.assoc, hFG, Category.comp_id, Category.id_comp]) hpost
    rw [hbic, hWL, hWR]
    simp only [eqToHom_trans, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

/-- Dual strict retract-homotopy adjunction: a strict retract `F ≫ G = 𝟙 A` with a simplicial
homotopy `η : 𝟙 B ⇒ G ≫ F` that is constant along `F` and `G` induces `G ⊣ F` in `SSet.QCat`. -/
def qcatAdjunction_of_retractHomotopy_right {A B : SSet.QCat.{u}}
    (F : A ⟶ B) (G : B ⟶ A) (hFG : F ≫ G = 𝟙 A)
    (η : B.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ B.obj).inv ≫ (B.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η =
      𝟙 B.obj)
    (h1 : (ρ_ B.obj).inv ≫ (B.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η =
      (G ≫ F).hom)
    (hpre : (F.hom ▷ (Δ[1] : SSet.{u})) ≫ η =
      CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ (F ≫ 𝟙 B).hom)
    (hpost : η ≫ G.hom =
      CartesianMonoidalCategory.fst B.obj (Δ[1] : SSet.{u}) ≫ (𝟙 B ≫ G).hom) :
    Bicategory.Adjunction G F where
  unit := qcatTwoCellOfHomotopy (𝟙 B) (G ≫ F) η h0 h1
  counit := eqToHom hFG
  left_triangle := by
    dsimp only [Bicategory.leftZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := (G ≫ F) ≫ G) (g := G ≫ F ≫ G)).hom =
        eqToHom (Category.assoc G F G) := by
      change (α_ G F G).hom = _
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso G F G)
    have hWL := whiskerLeft_eqToHom_local G hFG
    have hWR : qcatTwoCellOfHomotopy (𝟙 B) (G ≫ F) η h0 h1 ▷ G =
        eqToHom (show 𝟙 B ≫ G = (G ≫ F) ≫ G by
          rw [Category.id_comp, Category.assoc, hFG, Category.comp_id]) :=
      qcatTwoCellOfHomotopy_whiskerRight_const G η h0 h1
        (show 𝟙 B ≫ G = (G ≫ F) ≫ G by
          rw [Category.id_comp, Category.assoc, hFG, Category.comp_id]) hpost
    rw [hbic, hWL, hWR]
    simp only [eqToHom_trans, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  right_triangle := by
    dsimp only [Bicategory.rightZigzag]
    rw [bicategoricalComp]
    have hbic : (BicategoricalCoherence.iso (f := F ≫ G ≫ F) (g := (F ≫ G) ≫ F)).hom =
        eqToHom (Category.assoc F G F).symm := by
      change (α_ F G F).inv = _
      exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso F G F)
    have hWR := whiskerRight_eqToHom_local hFG F
    have hWL : F ◁ qcatTwoCellOfHomotopy (𝟙 B) (G ≫ F) η h0 h1 =
        eqToHom (show F ≫ 𝟙 B = F ≫ G ≫ F by
          rw [Category.comp_id, ← Category.assoc, hFG, Category.id_comp]) :=
      qcatTwoCellOfHomotopy_whiskerLeft_const F η h0 h1
        (show F ≫ 𝟙 B = F ≫ G ≫ F by
          rw [Category.comp_id, ← Category.assoc, hFG, Category.id_comp]) hpre
    rw [hbic, hWR, hWL]
    simp only [eqToHom_trans, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

end RetractHomotopyAdjunction

/-! ### Part 2: Comma and cocomma quasicategories and their canonical homotopy adjunctions -/

section CommaQuasicategories

local instance qcatCommaHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- The arrow quasicategory `B^{Δ[1]}` of a quasicategory `B`. -/
abbrev qcatArrow (B : SSet.QCat.{u}) : SSet.QCat.{u} :=
  functorQCat (Δ[1] : SSet.{u}) B (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) B)

/-- Domain evaluation `B^{Δ[1]} ⟶ B` (at vertex `0 : 𝟙_ SSet ⟶ Δ[1]`). -/
def qcatArrowDom (B : SSet.QCat.{u}) : qcatArrow B ⟶ B :=
  functorQCatRestriction EnrichedMappingCylinder.standardIntervalZero B ≫
    (functorQCatUnitIso B).hom

/-- Codomain evaluation `B^{Δ[1]} ⟶ B` (at vertex `1 : 𝟙_ SSet ⟶ Δ[1]`). -/
def qcatArrowCod (B : SSet.QCat.{u}) : qcatArrow B ⟶ B :=
  functorQCatRestriction EnrichedMappingCylinder.standardIntervalOne B ≫
    (functorQCatUnitIso B).hom

/-- Constant-arrow inclusion `B ⟶ B^{Δ[1]}`. -/
def qcatArrowId (B : SSet.QCat.{u}) : B ⟶ qcatArrow B :=
  constantDiagram (Δ[1] : SSet.{u}) B (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) B)

theorem qcatArrowId_comp_dom (B : SSet.QCat.{u}) :
    qcatArrowId B ≫ qcatArrowDom B = 𝟙 B := by
  dsimp only [qcatArrowId, qcatArrowDom]
  rw [← Category.assoc, constantDiagram_comp_restriction]
  exact (functorQCatUnitIso B).inv_hom_id

theorem qcatArrowId_comp_cod (B : SSet.QCat.{u}) :
    qcatArrowId B ≫ qcatArrowCod B = 𝟙 B := by
  dsimp only [qcatArrowId, qcatArrowCod]
  rw [← Category.assoc, constantDiagram_comp_restriction]
  exact (functorQCatUnitIso B).inv_hom_id

private theorem mono_of_domain_unit {X : SSet.{u}} (f : 𝟙_ SSet.{u} ⟶ X) : Mono f := by
  refine ⟨fun {Z} a b _ ↦ ?_⟩
  exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext a b

private theorem qcatArrowDom_innerFibration (B : SSet.QCat.{u}) :
    SSet.InnerFibration (qcatArrowDom B).hom := by
  have : SSet.Quasicategory B.obj := B.property
  have : Mono (EnrichedMappingCylinder.standardIntervalZero : 𝟙_ SSet.{u} ⟶ Δ[1]) :=
    mono_of_domain_unit _
  have hpre : SSet.InnerFibration
      ((MonoidalClosed.pre (EnrichedMappingCylinder.standardIntervalZero :
        𝟙_ SSet.{u} ⟶ Δ[1])).app B.obj) :=
    innerFibration_precomp_of_mono EnrichedMappingCylinder.standardIntervalZero
  have : IsIso (functorQCatUnitIso B).hom.hom :=
    ⟨(functorQCatUnitIso B).inv.hom,
      congrArg (fun f ↦ f.hom) (functorQCatUnitIso B).hom_inv_id,
      congrArg (fun f ↦ f.hom) (functorQCatUnitIso B).inv_hom_id⟩
  rw [SSet.innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _ hpre.mem (SSet.innerFibrations.of_isIso _)

private theorem qcatArrowCod_innerFibration (B : SSet.QCat.{u}) :
    SSet.InnerFibration (qcatArrowCod B).hom := by
  have : SSet.Quasicategory B.obj := B.property
  have : Mono (EnrichedMappingCylinder.standardIntervalOne : 𝟙_ SSet.{u} ⟶ Δ[1]) :=
    mono_of_domain_unit _
  have hpre : SSet.InnerFibration
      ((MonoidalClosed.pre (EnrichedMappingCylinder.standardIntervalOne :
        𝟙_ SSet.{u} ⟶ Δ[1])).app B.obj) :=
    innerFibration_precomp_of_mono EnrichedMappingCylinder.standardIntervalOne
  have : IsIso (functorQCatUnitIso B).hom.hom :=
    ⟨(functorQCatUnitIso B).inv.hom,
      congrArg (fun f ↦ f.hom) (functorQCatUnitIso B).hom_inv_id,
      congrArg (fun f ↦ f.hom) (functorQCatUnitIso B).inv_hom_id⟩
  rw [SSet.innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _ hpre.mem (SSet.innerFibrations.of_isIso _)

private theorem qcatArrowDom_comp_id (B : SSet.QCat.{u}) :
    (qcatArrowDom B).hom ≫ (qcatArrowId B).hom =
      (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
        EnrichedMappingCylinder.standardIntervalZero)).app B.obj := by
  have h1 : (functorQCatUnitIso B).hom ≫ qcatArrowId B =
      functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) B := by
    rw [← Iso.eq_inv_comp]
    exact (constantDiagram_comp_restriction
      (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) B).symm
  have h2 := congrArg (fun f ↦ f.hom) h1
  change (functorQCatUnitIso B).hom.hom ≫ (qcatArrowId B).hom =
    (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}))).app B.obj at h2
  change ((functorQCatRestriction EnrichedMappingCylinder.standardIntervalZero B).hom ≫
      (functorQCatUnitIso B).hom.hom) ≫ (qcatArrowId B).hom =
    (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
      EnrichedMappingCylinder.standardIntervalZero)).app B.obj
  rw [Category.assoc, h2]
  simp [functorQCatRestriction]

/-- The comma quasicategory `L ↓ B := A ×_B B^{Δ[1]}` for any `L : A ⟶ B` in `SSet.QCat`. -/
def qcatComma {A B : SSet.QCat.{u}} (L : A ⟶ B) : SSet.QCat.{u} :=
  ⟨Limits.pullback L.hom (qcatArrowDom B).hom, by
    have : SSet.Quasicategory A.obj := A.property
    have hdom : SSet.InnerFibration (qcatArrowDom B).hom := qcatArrowDom_innerFibration B
    have hfst : SSet.InnerFibration
        (Limits.pullback.fst L.hom (qcatArrowDom B).hom) := by
      rw [SSet.innerFibration_iff]
      exact SSet.innerFibrations.pullback_fst L.hom (qcatArrowDom B).hom hdom.mem
    exact SSet.quasicategory_of_innerFibration (Limits.pullback.fst L.hom (qcatArrowDom B).hom)⟩

/-- First projection `L ↓ B ⟶ A`. -/
def qcatCommaFst {A B : SSet.QCat.{u}} (L : A ⟶ B) : qcatComma L ⟶ A :=
  ObjectProperty.homMk (Limits.pullback.fst L.hom (qcatArrowDom B).hom)

/-- Arrow projection `L ↓ B ⟶ B^{Δ[1]}`. -/
def qcatCommaArrow {A B : SSet.QCat.{u}} (L : A ⟶ B) : qcatComma L ⟶ qcatArrow B :=
  ObjectProperty.homMk (Limits.pullback.snd L.hom (qcatArrowDom B).hom)

/-- Second projection `L ↓ B ⟶ B` (evaluating the arrow at its codomain `1`). -/
def qcatCommaSnd {A B : SSet.QCat.{u}} (L : A ⟶ B) : qcatComma L ⟶ B :=
  qcatCommaArrow L ≫ qcatArrowCod B

/-- Canonical section `A ⟶ L ↓ B` sending `a ↦ (a, id_{L(a)})`. -/
def qcatCommaSection {A B : SSet.QCat.{u}} (L : A ⟶ B) : A ⟶ qcatComma L :=
  ObjectProperty.homMk
    (Limits.pullback.lift (𝟙 A.obj) (L.hom ≫ (qcatArrowId B).hom) (by
      rw [Category.id_comp, Category.assoc]
      have h := congrArg (fun f ↦ f.hom) (qcatArrowId_comp_dom B)
      change L.hom = L.hom ≫ ((qcatArrowId B ≫ qcatArrowDom B).hom)
      rw [h]
      exact (Category.comp_id L.hom).symm))

theorem qcatCommaSection_comp_fst {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    qcatCommaSection L ≫ qcatCommaFst L = 𝟙 A := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_fst _ _ _

theorem qcatCommaSection_comp_arrow {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    qcatCommaSection L ≫ qcatCommaArrow L = L ≫ qcatArrowId B := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_snd _ _ _

theorem qcatCommaSection_comp_snd {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    qcatCommaSection L ≫ qcatCommaSnd L = L := by
  dsimp only [qcatCommaSnd]
  rw [← Category.assoc, qcatCommaSection_comp_arrow, Category.assoc,
    qcatArrowId_comp_cod, Category.comp_id]

/-- The `min` homotopy `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, sending `(t, s) ↦ min t s`. -/
private def intervalMinHomotopy :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app n := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦ min ((SSet.stdSimplex.objEquiv p.1).toOrderHom a)
                     ((SSet.stdSimplex.objEquiv p.2).toOrderHom a),
         fun a b hab ↦ min_le_min
           ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab)
           ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab)⟩)
  naturality m n f := by
    ext p
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    rfl

private theorem intervalMinHomotopy_zero :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      intervalMinHomotopy =
    CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
      EnrichedMappingCylinder.standardIntervalZero := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  change min ((SSet.stdSimplex.objEquiv x).toOrderHom a) (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

private theorem intervalMinHomotopy_one :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      intervalMinHomotopy = 𝟙 (Δ[1] : SSet.{u}) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  change min ((SSet.stdSimplex.objEquiv x).toOrderHom a) (1 : Fin 2) =
    (SSet.stdSimplex.objEquiv x).toOrderHom a
  exact min_eq_left (Fin.le_last _)

private theorem intervalMinHomotopy_at_zero :
    (EnrichedMappingCylinder.standardIntervalZero ▷ (Δ[1] : SSet.{u})) ≫ intervalMinHomotopy =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫
        EnrichedMappingCylinder.standardIntervalZero := by
  ext m p
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  change min (0 : Fin 2) ((SSet.stdSimplex.objEquiv p.2).toOrderHom a) = (0 : Fin 2)
  exact min_eq_left (Fin.zero_le _)

/-- The canonical strict simplicial-homotopy adjunction `qcatCommaSection L ⊣ qcatCommaFst L`. -/
def qcatComma_section_adj_fst {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    Bicategory.Adjunction (qcatCommaSection L) (qcatCommaFst L) := by
  let arrowH : (qcatArrow B).obj ⊗ (Δ[1] : SSet.{u}) ⟶ (qcatArrow B).obj :=
    internalHomContravariantHomotopy intervalMinHomotopy B
  have harrowH_dom : arrowH ≫ (qcatArrowDom B).hom =
      CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u}) ≫
        (qcatArrowDom B).hom := by
    have hpre : arrowH ≫
        (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj =
        CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u}) ≫
          (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj := by
      apply MonoidalClosed.uncurry_injective
      dsimp only [qcatArrow, functorQCat]
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc, ← MonoidalClosed.uncurry_eq]
      dsimp only [arrowH, internalHomContravariantHomotopy]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc]
      have hcomm :
          (EnrichedMappingCylinder.standardIntervalZero ▷
              ((qcatArrow B).obj ⊗ (Δ[1] : SSet.{u}))) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                intervalMinHomotopy)
              (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) _ ≫
              EnrichedMappingCylinder.standardIntervalZero)
            (CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) _ ≫
              CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
          have hlift :
              (EnrichedMappingCylinder.standardIntervalZero ▷
                  ((qcatArrow B).obj ⊗ (Δ[1] : SSet.{u}))) ≫
                CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) =
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) _)
                (CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) _ ≫
                  CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                (EnrichedMappingCylinder.standardIntervalZero ▷ (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
          rw [← Category.assoc _ _ intervalMinHomotopy, hlift, Category.assoc,
            intervalMinHomotopy_at_zero, ← Category.assoc]
          simp
        · simp [Category.assoc]
      dsimp only [qcatArrow, functorQCat] at hcomm
      rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), hcomm]
      rw [← Category.assoc (EnrichedMappingCylinder.standardIntervalZero ▷ _)]
      refine congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app B.obj) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    change arrowH ≫
        (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj ≫
        (functorQCatUnitIso B).hom.hom = _
    rw [← Category.assoc, hpre, Category.assoc]
    rfl
  let η : (qcatComma L).obj ⊗ (Δ[1] : SSet.{u}) ⟶ (qcatComma L).obj :=
    Limits.pullback.lift
      (CartesianMonoidalCategory.fst (qcatComma L).obj (Δ[1] : SSet.{u}) ≫ (qcatCommaFst L).hom)
      (((qcatCommaArrow L).hom ▷ (Δ[1] : SSet.{u})) ≫ arrowH)
      (by
        rw [Category.assoc, Category.assoc, harrowH_dom,
          ← Category.assoc ((qcatCommaArrow L).hom ▷ (Δ[1] : SSet.{u})),
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
        congr 1
        exact Limits.pullback.condition)
  have h0 : (ρ_ (qcatComma L).obj).inv ≫
      ((qcatComma L).obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η =
      (qcatCommaFst L ≫ qcatCommaSection L).hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst]
      change (ρ_ (qcatComma L).obj).inv ≫
        ((qcatComma L).obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
        CartesianMonoidalCategory.fst (qcatComma L).obj (Δ[1] : SSet.{u}) ≫
        (qcatCommaFst L).hom = (qcatCommaFst L).hom ≫ (qcatCommaSection L ≫ qcatCommaFst L).hom
      rw [qcatCommaSection_comp_fst]
      simp [Category.assoc]
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd,
        ← Category.assoc ((qcatComma L).obj ◁ _), MonoidalCategory.whisker_exchange,
        Category.assoc, ← Category.assoc (MonoidalCategory.rightUnitor _).inv,
        ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
      have hbot : (ρ_ (qcatArrow B).obj).inv ≫
          ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ arrowH =
          (qcatArrowDom B).hom ≫ (qcatArrowId B).hom := by
        apply MonoidalClosed.uncurry_injective
        dsimp only [qcatArrow, functorQCat]
        rw [qcatArrowDom_comp_id, MonoidalClosed.uncurry_pre]
        dsimp only [arrowH, internalHomContravariantHomotopy]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        have harg :
            ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
              ((Δ[1] : SSet.{u}) ◁
                ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalZero)) ≫
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                  intervalMinHomotopy)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) =
            ((CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
              EnrichedMappingCylinder.standardIntervalZero) ▷ (qcatArrow B).obj) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
            have h1 :
                ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
                  ((Δ[1] : SSet.{u}) ◁
                    ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalZero)) ≫
                  CartesianMonoidalCategory.lift
                    (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                    (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                      CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) =
                CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (qcatArrow B).obj ≫
                  (ρ_ (Δ[1] : SSet.{u})).inv ≫
                  ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
            rw [← Category.assoc _ _ intervalMinHomotopy,
              ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
                intervalMinHomotopy,
              h1, Category.assoc, Category.assoc, intervalMinHomotopy_zero, ← Category.assoc]
            simp
          · simp [Category.assoc]
        dsimp only [qcatArrow, functorQCat] at harg
        rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj),
          ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
            ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), harg]
      rw [hbot]
      have hcond : (qcatCommaArrow L).hom ≫ (qcatArrowDom B).hom =
          (qcatCommaFst L).hom ≫ L.hom := Limits.pullback.condition.symm
      change (qcatCommaArrow L).hom ≫ (qcatArrowDom B).hom ≫ (qcatArrowId B).hom =
        (qcatCommaFst L).hom ≫ (qcatCommaSection L ≫ qcatCommaArrow L).hom
      rw [qcatCommaSection_comp_arrow, ← Category.assoc, hcond, Category.assoc]
      rfl
  have h1 : (ρ_ (qcatComma L).obj).inv ≫
      ((qcatComma L).obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η =
      𝟙 (qcatComma L).obj := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst]
      simp [Category.assoc]
      rfl
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd,
        ← Category.assoc ((qcatComma L).obj ◁ _), MonoidalCategory.whisker_exchange,
        Category.assoc, ← Category.assoc (MonoidalCategory.rightUnitor _).inv,
        ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
      have htop : (ρ_ (qcatArrow B).obj).inv ≫
          ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ arrowH =
          𝟙 (qcatArrow B).obj := by
        apply MonoidalClosed.uncurry_injective
        dsimp only [qcatArrow, functorQCat]
        rw [MonoidalClosed.uncurry_id_eq_ev]
        dsimp only [arrowH, internalHomContravariantHomotopy]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        have harg :
            ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
              ((Δ[1] : SSet.{u}) ◁
                ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalOne)) ≫
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                  intervalMinHomotopy)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) =
            𝟙 ((Δ[1] : SSet.{u}) ⊗ (qcatArrow B).obj) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
            have h1' :
                ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
                  ((Δ[1] : SSet.{u}) ◁
                    ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalOne)) ≫
                  CartesianMonoidalCategory.lift
                    (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                    (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                      CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) =
                CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (qcatArrow B).obj ≫
                  (ρ_ (Δ[1] : SSet.{u})).inv ≫
                  ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
            rw [← Category.assoc _ _ intervalMinHomotopy,
              ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
                intervalMinHomotopy,
              h1', Category.assoc, Category.assoc, intervalMinHomotopy_one, Category.comp_id]
          · simp [Category.assoc]
        dsimp only [qcatArrow, functorQCat] at harg
        rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj),
          ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
            ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), harg,
          Category.id_comp]
      rw [htop, Category.comp_id, Category.id_comp]
      rfl
  have hpre : ((qcatCommaSection L).hom ▷ (Δ[1] : SSet.{u})) ≫ η =
      CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
        (qcatCommaSection L ≫ qcatCommaFst L ≫ qcatCommaSection L).hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
        (qcatCommaSection L ≫ qcatCommaFst L).hom =
        CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
        ((qcatCommaSection L ≫ qcatCommaFst L) ≫ (qcatCommaSection L ≫ qcatCommaFst L)).hom
      rw [qcatCommaSection_comp_fst]
      simp
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight]
      have hsec : (qcatCommaSection L).hom ≫ (qcatCommaArrow L).hom =
          L.hom ≫ (qcatArrowId B).hom :=
        congrArg (fun f ↦ f.hom) (qcatCommaSection_comp_arrow L)
      rw [hsec, MonoidalCategory.comp_whiskerRight, Category.assoc]
      have hidH : ((qcatArrowId B).hom ▷ (Δ[1] : SSet.{u})) ≫ arrowH =
          CartesianMonoidalCategory.fst B.obj (Δ[1] : SSet.{u}) ≫ (qcatArrowId B).hom := by
        apply MonoidalClosed.uncurry_injective
        dsimp only [qcatArrow, functorQCat]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
        dsimp only [arrowH, internalHomContravariantHomotopy, qcatArrowId, constantDiagram]
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        have hlift :
            ((Δ[1] : SSet.{u}) ◁
              (MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) B.obj) ▷
                (Δ[1] : SSet.{u}))) ≫
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd ((ihom (Δ[1] : SSet.{u})).obj B.obj)
                      (Δ[1] : SSet.{u})) ≫
                  intervalMinHomotopy)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.fst ((ihom (Δ[1] : SSet.{u})).obj B.obj)
                    (Δ[1] : SSet.{u})) =
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.snd B.obj (Δ[1] : SSet.{u})) ≫
                intervalMinHomotopy)
              (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                CartesianMonoidalCategory.fst B.obj (Δ[1] : SSet.{u})) ≫
              ((Δ[1] : SSet.{u}) ◁
                MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) B.obj)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
            rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ _)]
            refine congrArg (· ≫ intervalMinHomotopy) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
          · simp [Category.assoc]
        rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), hlift,
          Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        simp
      rw [hidH, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ (L ≫ qcatArrowId B).hom =
        CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
        ((qcatCommaSection L ≫ qcatCommaFst L) ≫ (qcatCommaSection L ≫ qcatCommaArrow L)).hom
      rw [qcatCommaSection_comp_fst, Category.id_comp, qcatCommaSection_comp_arrow]
  have hpost : η ≫ (qcatCommaFst L).hom =
      CartesianMonoidalCategory.fst (qcatComma L).obj (Δ[1] : SSet.{u}) ≫
        ((qcatCommaFst L ≫ qcatCommaSection L) ≫ qcatCommaFst L).hom := by
    change η ≫ Limits.pullback.fst L.hom (qcatArrowDom B).hom =
      CartesianMonoidalCategory.fst (qcatComma L).obj (Δ[1] : SSet.{u}) ≫
        (qcatCommaFst L ≫ (qcatCommaSection L ≫ qcatCommaFst L)).hom
    rw [Limits.pullback.lift_fst, qcatCommaSection_comp_fst, Category.comp_id]
  exact qcatAdjunction_of_retractHomotopy_left (qcatCommaSection L) (qcatCommaFst L)
    (qcatCommaSection_comp_fst L) η h0 h1 hpre hpost

/-- The cocomma quasicategory `B ↓ R := B^{Δ[1]} ×_B A` for any `R : A ⟶ B` in `SSet.QCat`. -/
def qcatCocomma {A B : SSet.QCat.{u}} (R : A ⟶ B) : SSet.QCat.{u} :=
  ⟨Limits.pullback (qcatArrowCod B).hom R.hom, by
    have : SSet.Quasicategory A.obj := A.property
    have hcod : SSet.InnerFibration (qcatArrowCod B).hom := qcatArrowCod_innerFibration B
    have hsnd : SSet.InnerFibration
        (Limits.pullback.snd (qcatArrowCod B).hom R.hom) := by
      rw [SSet.innerFibration_iff]
      exact SSet.innerFibrations.pullback_snd (qcatArrowCod B).hom R.hom hcod.mem
    exact SSet.quasicategory_of_innerFibration (Limits.pullback.snd (qcatArrowCod B).hom R.hom)⟩

/-- Arrow projection `B ↓ R ⟶ B^{Δ[1]}`. -/
def qcatCocommaArrow {A B : SSet.QCat.{u}} (R : A ⟶ B) : qcatCocomma R ⟶ qcatArrow B :=
  ObjectProperty.homMk (Limits.pullback.fst (qcatArrowCod B).hom R.hom)

/-- First projection `B ↓ R ⟶ B` (evaluating the arrow at its domain `0`). -/
def qcatCocommaFst {A B : SSet.QCat.{u}} (R : A ⟶ B) : qcatCocomma R ⟶ B :=
  qcatCocommaArrow R ≫ qcatArrowDom B

/-- Second projection `B ↓ R ⟶ A`. -/
def qcatCocommaSnd {A B : SSet.QCat.{u}} (R : A ⟶ B) : qcatCocomma R ⟶ A :=
  ObjectProperty.homMk (Limits.pullback.snd (qcatArrowCod B).hom R.hom)

/-- Canonical section `A ⟶ B ↓ R` sending `a ↦ (id_{R(a)}, a)`. -/
def qcatCocommaSection {A B : SSet.QCat.{u}} (R : A ⟶ B) : A ⟶ qcatCocomma R :=
  ObjectProperty.homMk
    (Limits.pullback.lift (R.hom ≫ (qcatArrowId B).hom) (𝟙 A.obj) (by
      rw [Category.id_comp, Category.assoc]
      have h := congrArg (fun f ↦ f.hom) (qcatArrowId_comp_cod B)
      change R.hom ≫ ((qcatArrowId B ≫ qcatArrowCod B).hom) = R.hom
      rw [h]
      exact Category.comp_id R.hom))

theorem qcatCocommaSection_comp_snd {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    qcatCocommaSection R ≫ qcatCocommaSnd R = 𝟙 A := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_snd _ _ _

theorem qcatCocommaSection_comp_arrow {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    qcatCocommaSection R ≫ qcatCocommaArrow R = R ≫ qcatArrowId B := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_fst _ _ _

theorem qcatCocommaSection_comp_fst {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    qcatCocommaSection R ≫ qcatCocommaFst R = R := by
  dsimp only [qcatCocommaFst]
  rw [← Category.assoc, qcatCocommaSection_comp_arrow, Category.assoc,
    qcatArrowId_comp_dom, Category.comp_id]

/-- The `max` homotopy `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, sending `(t, s) ↦ max t s`. -/
private def intervalMaxHomotopy :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app n := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦ max ((SSet.stdSimplex.objEquiv p.1).toOrderHom a)
                     ((SSet.stdSimplex.objEquiv p.2).toOrderHom a),
         fun a b hab ↦ max_le_max
           ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab)
           ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab)⟩)
  naturality m n f := by
    ext p
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    rfl

private theorem intervalMaxHomotopy_zero :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      intervalMaxHomotopy = 𝟙 (Δ[1] : SSet.{u}) := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  change max ((SSet.stdSimplex.objEquiv x).toOrderHom a) (0 : Fin 2) =
    (SSet.stdSimplex.objEquiv x).toOrderHom a
  exact max_eq_left (Fin.zero_le _)

private theorem intervalMaxHomotopy_one :
    (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      intervalMaxHomotopy =
    CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
      EnrichedMappingCylinder.standardIntervalOne := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  change max ((SSet.stdSimplex.objEquiv x).toOrderHom a) (1 : Fin 2) = (1 : Fin 2)
  exact max_eq_right (Fin.le_last _)

private theorem intervalMaxHomotopy_at_one :
    (EnrichedMappingCylinder.standardIntervalOne ▷ (Δ[1] : SSet.{u})) ≫ intervalMaxHomotopy =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫
        EnrichedMappingCylinder.standardIntervalOne := by
  ext m p
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  change max (1 : Fin 2) ((SSet.stdSimplex.objEquiv p.2).toOrderHom a) = (1 : Fin 2)
  exact max_eq_left (Fin.le_last _)

private theorem qcatArrowCod_comp_id (B : SSet.QCat.{u}) :
    (qcatArrowCod B).hom ≫ (qcatArrowId B).hom =
      (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
        EnrichedMappingCylinder.standardIntervalOne)).app B.obj := by
  have h1 : (functorQCatUnitIso B).hom ≫ qcatArrowId B =
      functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) B := by
    rw [← Iso.eq_inv_comp]
    exact (constantDiagram_comp_restriction
      (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) B).symm
  have h2 := congrArg (fun f ↦ f.hom) h1
  change (functorQCatUnitIso B).hom.hom ≫ (qcatArrowId B).hom =
    (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}))).app B.obj at h2
  change ((functorQCatRestriction EnrichedMappingCylinder.standardIntervalOne B).hom ≫
      (functorQCatUnitIso B).hom.hom) ≫ (qcatArrowId B).hom =
    (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
      EnrichedMappingCylinder.standardIntervalOne)).app B.obj
  rw [Category.assoc, h2]
  simp [functorQCatRestriction]

/-- The canonical strict simplicial-homotopy adjunction `qcatCocommaSnd R ⊣ qcatCocommaSection R`. -/
def qcatCocomma_snd_adj_section {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    Bicategory.Adjunction (qcatCocommaSnd R) (qcatCocommaSection R) := by
  let arrowH : (qcatArrow B).obj ⊗ (Δ[1] : SSet.{u}) ⟶ (qcatArrow B).obj :=
    internalHomContravariantHomotopy intervalMaxHomotopy B
  have harrowH_cod : arrowH ≫ (qcatArrowCod B).hom =
      CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u}) ≫
        (qcatArrowCod B).hom := by
    have hpre : arrowH ≫
        (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj =
        CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u}) ≫
          (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj := by
      apply MonoidalClosed.uncurry_injective
      dsimp only [qcatArrow, functorQCat]
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc, ← MonoidalClosed.uncurry_eq]
      dsimp only [arrowH, internalHomContravariantHomotopy]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc]
      have hcomm :
          (EnrichedMappingCylinder.standardIntervalOne ▷
              ((qcatArrow B).obj ⊗ (Δ[1] : SSet.{u}))) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                intervalMaxHomotopy)
              (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) _ ≫
              EnrichedMappingCylinder.standardIntervalOne)
            (CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) _ ≫
              CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
          have hlift :
              (EnrichedMappingCylinder.standardIntervalOne ▷
                  ((qcatArrow B).obj ⊗ (Δ[1] : SSet.{u}))) ≫
                CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) =
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) _)
                (CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) _ ≫
                  CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                (EnrichedMappingCylinder.standardIntervalOne ▷ (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
          rw [← Category.assoc _ _ intervalMaxHomotopy, hlift, Category.assoc,
            intervalMaxHomotopy_at_one, ← Category.assoc]
          simp
        · simp [Category.assoc]
      dsimp only [qcatArrow, functorQCat] at hcomm
      rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), hcomm]
      rw [← Category.assoc (EnrichedMappingCylinder.standardIntervalOne ▷ _)]
      refine congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app B.obj) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    change arrowH ≫
        (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj ≫
        (functorQCatUnitIso B).hom.hom = _
    rw [← Category.assoc, hpre, Category.assoc]
    rfl
  let η : (qcatCocomma R).obj ⊗ (Δ[1] : SSet.{u}) ⟶ (qcatCocomma R).obj :=
    Limits.pullback.lift
      (((qcatCocommaArrow R).hom ▷ (Δ[1] : SSet.{u})) ≫ arrowH)
      (CartesianMonoidalCategory.fst (qcatCocomma R).obj (Δ[1] : SSet.{u}) ≫ (qcatCocommaSnd R).hom)
      (by
        rw [Category.assoc, Category.assoc, harrowH_cod,
          ← Category.assoc ((qcatCocommaArrow R).hom ▷ (Δ[1] : SSet.{u})),
          CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
        congr 1
        exact Limits.pullback.condition)
  have h0 : (ρ_ (qcatCocomma R).obj).inv ≫
      ((qcatCocomma R).obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η =
      𝟙 (qcatCocomma R).obj := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst,
        ← Category.assoc ((qcatCocomma R).obj ◁ _), MonoidalCategory.whisker_exchange,
        Category.assoc, ← Category.assoc (MonoidalCategory.rightUnitor _).inv,
        ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
      have hbot : (ρ_ (qcatArrow B).obj).inv ≫
          ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ arrowH =
          𝟙 (qcatArrow B).obj := by
        apply MonoidalClosed.uncurry_injective
        dsimp only [qcatArrow, functorQCat]
        rw [MonoidalClosed.uncurry_id_eq_ev]
        dsimp only [arrowH, internalHomContravariantHomotopy]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        have harg :
            ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
              ((Δ[1] : SSet.{u}) ◁
                ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalZero)) ≫
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                  intervalMaxHomotopy)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) =
            𝟙 ((Δ[1] : SSet.{u}) ⊗ (qcatArrow B).obj) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
            have h1' :
                ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
                  ((Δ[1] : SSet.{u}) ◁
                    ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalZero)) ≫
                  CartesianMonoidalCategory.lift
                    (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                    (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                      CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) =
                CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (qcatArrow B).obj ≫
                  (ρ_ (Δ[1] : SSet.{u})).inv ≫
                  ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalZero) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
            rw [← Category.assoc _ _ intervalMaxHomotopy,
              ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
                intervalMaxHomotopy,
              h1', Category.assoc, Category.assoc, intervalMaxHomotopy_zero, Category.comp_id]
          · simp [Category.assoc]
        dsimp only [qcatArrow, functorQCat] at harg
        rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj),
          ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
            ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), harg,
          Category.id_comp]
      rw [hbot, Category.comp_id, Category.id_comp]
      rfl
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd]
      simp [Category.assoc]
      rfl
  have h1 : (ρ_ (qcatCocomma R).obj).inv ≫
      ((qcatCocomma R).obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η =
      (qcatCocommaSnd R ≫ qcatCocommaSection R).hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst,
        ← Category.assoc ((qcatCocomma R).obj ◁ _), MonoidalCategory.whisker_exchange,
        Category.assoc, ← Category.assoc (MonoidalCategory.rightUnitor _).inv,
        ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]
      have htop : (ρ_ (qcatArrow B).obj).inv ≫
          ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ arrowH =
          (qcatArrowCod B).hom ≫ (qcatArrowId B).hom := by
        apply MonoidalClosed.uncurry_injective
        dsimp only [qcatArrow, functorQCat]
        rw [qcatArrowCod_comp_id, MonoidalClosed.uncurry_pre]
        dsimp only [arrowH, internalHomContravariantHomotopy]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        have harg :
            ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
              ((Δ[1] : SSet.{u}) ◁
                ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalOne)) ≫
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) ≫
                  intervalMaxHomotopy)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.fst (qcatArrow B).obj (Δ[1] : SSet.{u})) =
            ((CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
              EnrichedMappingCylinder.standardIntervalOne) ▷ (qcatArrow B).obj) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
            have h1' :
                ((Δ[1] : SSet.{u}) ◁ (ρ_ (qcatArrow B).obj).inv) ≫
                  ((Δ[1] : SSet.{u}) ◁
                    ((qcatArrow B).obj ◁ EnrichedMappingCylinder.standardIntervalOne)) ≫
                  CartesianMonoidalCategory.lift
                    (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                    (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                      CartesianMonoidalCategory.snd (qcatArrow B).obj (Δ[1] : SSet.{u})) =
                CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (qcatArrow B).obj ≫
                  (ρ_ (Δ[1] : SSet.{u})).inv ≫
                  ((Δ[1] : SSet.{u}) ◁ EnrichedMappingCylinder.standardIntervalOne) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
            rw [← Category.assoc _ _ intervalMaxHomotopy,
              ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
                intervalMaxHomotopy,
              h1', Category.assoc, Category.assoc, intervalMaxHomotopy_one, ← Category.assoc]
            simp
          · simp [Category.assoc]
        dsimp only [qcatArrow, functorQCat] at harg
        rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj),
          ← Category.assoc ((Δ[1] : SSet.{u}) ◁ (MonoidalCategory.rightUnitor _).inv) _
            ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), harg]
      rw [htop]
      have hcond : (qcatCocommaArrow R).hom ≫ (qcatArrowCod B).hom =
          (qcatCocommaSnd R).hom ≫ R.hom := Limits.pullback.condition
      change (qcatCocommaArrow R).hom ≫ (qcatArrowCod B).hom ≫ (qcatArrowId B).hom =
        (qcatCocommaSnd R).hom ≫ (qcatCocommaSection R ≫ qcatCocommaArrow R).hom
      rw [qcatCocommaSection_comp_arrow, ← Category.assoc, hcond, Category.assoc]
      rfl
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd]
      change (ρ_ (qcatCocomma R).obj).inv ≫
        ((qcatCocomma R).obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
        CartesianMonoidalCategory.fst (qcatCocomma R).obj (Δ[1] : SSet.{u}) ≫
        (qcatCocommaSnd R).hom = (qcatCocommaSnd R).hom ≫ (qcatCocommaSection R ≫ qcatCocommaSnd R).hom
      rw [qcatCocommaSection_comp_snd]
      simp [Category.assoc]
  have hpre : ((qcatCocommaSection R).hom ▷ (Δ[1] : SSet.{u})) ≫ η =
      CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
        (qcatCocommaSection R ≫ 𝟙 (qcatCocomma R)).hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight]
      have hsec : (qcatCocommaSection R).hom ≫ (qcatCocommaArrow R).hom =
          R.hom ≫ (qcatArrowId B).hom :=
        congrArg (fun f ↦ f.hom) (qcatCocommaSection_comp_arrow R)
      rw [hsec, MonoidalCategory.comp_whiskerRight, Category.assoc]
      have hidH : ((qcatArrowId B).hom ▷ (Δ[1] : SSet.{u})) ≫ arrowH =
          CartesianMonoidalCategory.fst B.obj (Δ[1] : SSet.{u}) ≫ (qcatArrowId B).hom := by
        apply MonoidalClosed.uncurry_injective
        dsimp only [qcatArrow, functorQCat]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
        dsimp only [arrowH, internalHomContravariantHomotopy, qcatArrowId, constantDiagram]
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        have hlift :
            ((Δ[1] : SSet.{u}) ◁
              (MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) B.obj) ▷
                (Δ[1] : SSet.{u}))) ≫
              CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.lift
                  (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                  (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                    CartesianMonoidalCategory.snd ((ihom (Δ[1] : SSet.{u})).obj B.obj)
                      (Δ[1] : SSet.{u})) ≫
                  intervalMaxHomotopy)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.fst ((ihom (Δ[1] : SSet.{u})).obj B.obj)
                    (Δ[1] : SSet.{u})) =
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) _)
                (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                  CartesianMonoidalCategory.snd B.obj (Δ[1] : SSet.{u})) ≫
                intervalMaxHomotopy)
              (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) _ ≫
                CartesianMonoidalCategory.fst B.obj (Δ[1] : SSet.{u})) ≫
              ((Δ[1] : SSet.{u}) ◁
                MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) B.obj)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
            rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ _)]
            refine congrArg (· ≫ intervalMaxHomotopy) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
          · simp [Category.assoc]
        rw [← Category.assoc _ _ ((ihom.ev (Δ[1] : SSet.{u})).app B.obj), hlift,
          Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        simp
      rw [hidH, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
          (R.hom ≫ (qcatArrowId B).hom) =
        CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
          ((qcatCocommaSection R ≫ 𝟙 (qcatCocomma R)).hom ≫ (qcatCocommaArrow R).hom)
      rw [Category.comp_id, ← hsec]
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
          ((qcatCocommaSection R).hom ≫ (qcatCocommaSnd R).hom) =
        CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫
          ((qcatCocommaSection R ≫ 𝟙 (qcatCocomma R)).hom ≫ (qcatCocommaSnd R).hom)
      rw [Category.comp_id]
  have hpost : η ≫ (qcatCocommaSnd R).hom =
      CartesianMonoidalCategory.fst (qcatCocomma R).obj (Δ[1] : SSet.{u}) ≫
        (𝟙 (qcatCocomma R) ≫ qcatCocommaSnd R).hom := by
    change η ≫ Limits.pullback.snd (qcatArrowCod B).hom R.hom =
      CartesianMonoidalCategory.fst (qcatCocomma R).obj (Δ[1] : SSet.{u}) ≫
        (𝟙 (qcatCocomma R) ≫ qcatCocommaSnd R).hom
    rw [Limits.pullback.lift_snd, Category.id_comp]
  exact qcatAdjunction_of_retractHomotopy_right (qcatCocommaSection R) (qcatCocommaSnd R)
    (qcatCocommaSection_comp_snd R) η h0 h1 hpre hpost

end CommaQuasicategories

/-! ### Part 3: Comma-category adjoint functor theorem in `SSet.QCat` -/

section CommaAdjointFunctorTheorem

local instance qcatCommaAFTHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- **Comma-category Left Adjoint Functor Theorem in `SSet.QCat`**:
If `ι : U ⟶ qcatComma L` admits a left adjoint `r : qcatComma L ⟶ U` and
`q := ι ≫ qcatCommaSnd L : U ⟶ B` is a bicategorical equivalence such that
`r ≫ q ≅ qcatCommaSnd L`, then `L : A ⟶ B` is a left adjoint (`Bicategory.IsLeftAdjoint L`). -/
theorem isLeftAdjoint_of_commaEquiv {A B U : SSet.QCat.{u}} (L : A ⟶ B)
    (ι : U ⟶ qcatComma L) (r : qcatComma L ⟶ U)
    (hAdj : Bicategory.Adjunction r ι)
    (hEquiv : IsBicategoricalEquivalence (ι ≫ qcatCommaSnd L))
    (hTri : r ≫ (ι ≫ qcatCommaSnd L) ≅ qcatCommaSnd L) :
    Bicategory.IsLeftAdjoint L := by
  obtain ⟨e, he⟩ := hEquiv
  have hSec := qcatComma_section_adj_fst L
  have hQ := bicategoricalEquivalenceAdjunction e
  have hComp := hSec.comp (hAdj.comp hQ)
  have hLeftIso : qcatCommaSection L ≫ r ≫ e.hom ≅ L :=
    eqToIso (congrArg (fun k ↦ qcatCommaSection L ≫ r ≫ k) he) ≪≫
      (Bicategory.whiskerLeftIso (qcatCommaSection L) hTri) ≪≫
      eqToIso (qcatCommaSection_comp_snd L)
  exact Bicategory.IsLeftAdjoint.mk (hComp.ofIsoLeft hLeftIso.symm)

/-- **Cocomma-category Right Adjoint Functor Theorem in `SSet.QCat`**:
If `ι : U ⟶ qcatCocomma R` admits a right adjoint `l : qcatCocomma R ⟶ U` and
`q := ι ≫ qcatCocommaFst R : U ⟶ B` is a bicategorical equivalence such that
`l ≫ q ≅ qcatCocommaFst R`, then `R : A ⟶ B` is a right adjoint (`Bicategory.IsRightAdjoint R`). -/
theorem isRightAdjoint_of_cocommaEquiv {A B U : SSet.QCat.{u}} (R : A ⟶ B)
    (ι : U ⟶ qcatCocomma R) (l : qcatCocomma R ⟶ U)
    (hAdj : Bicategory.Adjunction ι l)
    (hEquiv : IsBicategoricalEquivalence (ι ≫ qcatCocommaFst R))
    (hTri : l ≫ (ι ≫ qcatCocommaFst R) ≅ qcatCocommaFst R) :
    Bicategory.IsRightAdjoint R := by
  obtain ⟨e, he⟩ := hEquiv
  have hSec := qcatCocomma_snd_adj_section R
  have hQ := reverseBicategoricalEquivalenceAdjunction e
  have hComp := (hQ.comp hAdj).comp hSec
  have hRightIso : qcatCocommaSection R ≫ l ≫ e.hom ≅ R :=
    eqToIso (congrArg (fun k ↦ qcatCocommaSection R ≫ l ≫ k) he) ≪≫
      (Bicategory.whiskerLeftIso (qcatCocommaSection R) hTri) ≪≫
      eqToIso (qcatCocommaSection_comp_fst R)
  exact Bicategory.IsRightAdjoint.mk (hComp.ofIsoRight hRightIso.symm)

/-- Specialization of `isLeftAdjoint_of_commaEquiv` using `endpointFiberRecognition`:
to prove `IsBicategoricalEquivalence (ι ≫ qcatCommaSnd L)` it suffices that it is essentially
surjective on `hoFunctor` and induces bicategorical equivalences on all `endpointFiber`s. -/
theorem isLeftAdjoint_of_commaEndpointFiber {A B U : SSet.QCat.{u}} (L : A ⟶ B)
    (ι : U ⟶ qcatComma L) (r : qcatComma L ⟶ U)
    (hAdj : Bicategory.Adjunction r ι)
    (hEss : (SSet.hoFunctor.map (ι ≫ qcatCommaSnd L).hom).toFunctor.EssSurj)
    (hFib : EndpointFiberLocalEquivalenceInput (ι ≫ qcatCommaSnd L)
      (endpointFiber_quasicategory U)
      (endpointFiber_quasicategory B))
    (hTri : r ≫ (ι ≫ qcatCommaSnd L) ≅ qcatCommaSnd L) :
    Bicategory.IsLeftAdjoint L :=
  isLeftAdjoint_of_commaEquiv L ι r hAdj
    (endpointFiberRecognition (ι ≫ qcatCommaSnd L) hEss hFib) hTri

/-- Specialization of `isRightAdjoint_of_cocommaEquiv` using `endpointFiberRecognition`. -/
theorem isRightAdjoint_of_cocommaEndpointFiber {A B U : SSet.QCat.{u}} (R : A ⟶ B)
    (ι : U ⟶ qcatCocomma R) (l : qcatCocomma R ⟶ U)
    (hAdj : Bicategory.Adjunction ι l)
    (hEss : (SSet.hoFunctor.map (ι ≫ qcatCocommaFst R).hom).toFunctor.EssSurj)
    (hFib : EndpointFiberLocalEquivalenceInput (ι ≫ qcatCocommaFst R)
      (endpointFiber_quasicategory U)
      (endpointFiber_quasicategory B))
    (hTri : l ≫ (ι ≫ qcatCocommaFst R) ≅ qcatCocommaFst R) :
    Bicategory.IsRightAdjoint R :=
  isRightAdjoint_of_cocommaEquiv R ι l hAdj
    (endpointFiberRecognition (ι ≫ qcatCocommaFst R) hEss hFib) hTri

end CommaAdjointFunctorTheorem

/-! ### Part 4: Assembly toward `StableSquareCalculus correctedQuotientDGQCat` -/

namespace MetrizableBoundedComplexes
namespace DrinfeldWord

/-- Construct `StableCornerExtensionData correctedQuotientDGQCat` from comma/cocomma
universal-arrow equivalences for `pullbackRestriction` and `pushoutRestriction`. -/
def correctedQuotientDG_stableCornerExtensionData_of_commaEquiv
    {U_pb U_po : SSet.QCat.{1}}
    (ι_pb : U_pb ⟶ qcatComma (pullbackRestriction correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape correctedQuotientDGQCat)
      (canonicalFunctorQuasicategory PullbackCornerShape correctedQuotientDGQCat)))
    (r_pb : qcatComma (pullbackRestriction correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape correctedQuotientDGQCat)
      (canonicalFunctorQuasicategory PullbackCornerShape correctedQuotientDGQCat)) ⟶ U_pb)
    (hAdj_pb : Bicategory.Adjunction r_pb ι_pb)
    (hEquiv_pb : IsBicategoricalEquivalence (ι_pb ≫ qcatCommaSnd _))
    (hTri_pb : r_pb ≫ (ι_pb ≫ qcatCommaSnd _) ≅ qcatCommaSnd _)
    (ι_po : U_po ⟶ qcatCocomma (pushoutRestriction correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape correctedQuotientDGQCat)
      (canonicalFunctorQuasicategory PushoutCornerShape correctedQuotientDGQCat)))
    (l_po : qcatCocomma (pushoutRestriction correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape correctedQuotientDGQCat)
      (canonicalFunctorQuasicategory PushoutCornerShape correctedQuotientDGQCat)) ⟶ U_po)
    (hAdj_po : Bicategory.Adjunction ι_po l_po)
    (hEquiv_po : IsBicategoricalEquivalence (ι_po ≫ qcatCocommaFst _))
    (hTri_po : l_po ≫ (ι_po ≫ qcatCocommaFst _) ≅ qcatCocommaFst _) :
    StableCornerExtensionData correctedQuotientDGQCat :=
  StableCornerExtensionData.ofAdjointExistence
    (isLeftAdjoint_of_commaEquiv _ ι_pb r_pb hAdj_pb hEquiv_pb hTri_pb)
    (isRightAdjoint_of_cocommaEquiv _ ι_po l_po hAdj_po hEquiv_po hTri_po)

/-- Assemble `StableSquareCalculus correctedQuotientDGQCat` from monomorphism-pushout
limit/colimit gluing, corner extensions, and bicartesian square recognition. -/
def correctedQuotientDG_stableSquareCalculus_of_pushoutGluing
    (hGlueLim : HasMonoPushoutLimitGluing correctedQuotientDGQCat)
    (hGlueColim : HasMonoPushoutColimitGluing correctedQuotientDGQCat)
    (extensions : StableCornerExtensionData correctedQuotientDGQCat)
    (recognition : StableSquareRecognition extensions) :
    StableSquareCalculus correctedQuotientDGQCat :=
  StableSquareCalculus.ofCornerExtensions
    correctedQuotientDGPointedStructure
    (correctedQuotientDGQCat_hasFiniteInfinityBicompleteness_of_pushoutGluing hGlueLim hGlueColim)
    extensions
    recognition

end DrinfeldWord
end MetrizableBoundedComplexes

end Infinity
end LeanLCAExactChallenge
