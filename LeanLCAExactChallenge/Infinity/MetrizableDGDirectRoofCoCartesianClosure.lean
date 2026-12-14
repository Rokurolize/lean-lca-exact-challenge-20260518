/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofFiberClosure
import LeanLCAExactChallenge.Infinity.QCatDirectRoofCoCartesianLifts
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCornerExtensions
import LeanLCAExactChallenge.Infinity.JoyalDiagramProjection
import LeanLCAExactChallenge.Infinity.JoinBoundaryHornCorner
import LeanLCAExactChallenge.Infinity.JoyalBoundaryDiagram

/-!
# Direct-DG CoCartesian & Cartesian Lift Closure for Minimal Leaves

Unconditionally bridges `QCatDirectRoofCoCartesianLifts` and `MetrizableDGArrowLeftRoof` to
the three coCartesian/Cartesian lift leaves (`hcoCart_under₀`, `hCart_over₀`, `hcoCart_under₁`)
of `DirectArrowLocalizationClosure.metrizableLCABoundedDerivedInfinityCategory_of_minimal_leaves`
from `DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace DirectRoofCoCartesianClosure

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.DirectStabilityBridge
open LeanLCAExactChallenge.Infinity.DirectBridgeRelaxed
open LeanLCAExactChallenge.Infinity.DirectArrowLocalizationClosure
open LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceCalculusOfFractions
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

/-! ## Section 1: Eckmann–Hilton Unit/Counit Invertibility in Any Bicategory -/

section EckmannHilton

private lemma eqToHom_whiskerRight_strict {B : Type*} [Bicategory B] {a b c : B}
    {f g : a ⟶ b} (h : f = g) (k : b ⟶ c) :
    eqToHom h ▷ k = eqToHom (congrArg (· ≫ k) h) := by
  subst h; simp

private lemma whiskerLeft_eqToHom_strict {B : Type*} [Bicategory B] {a b c : B}
    (f : a ⟶ b) {g h : b ⟶ c} (e : g = h) :
    f ◁ eqToHom e = eqToHom (congrArg (f ≫ ·) e) := by
  subst e; simp

/-- Eckmann–Hilton commutativity for `2`-endomorphisms of `𝟙 a` in any bicategory. -/
theorem bicategory_end_id_comm {B : Type*} [Bicategory B] {a : B}
    (f g : 𝟙 a ⟶ 𝟙 a) : f ≫ g = g ≫ f := by
  have huinv : (Bicategory.leftUnitor (𝟙 a)).inv = (Bicategory.rightUnitor (𝟙 a)).inv :=
    congrArg Iso.inv (Iso.ext Bicategory.unitors_equal)
  have h1 : f ≫ g = (Bicategory.leftUnitor (𝟙 a)).inv ≫ (f ▷ 𝟙 a) ≫ (𝟙 a ◁ g) ≫ (Bicategory.leftUnitor (𝟙 a)).hom := by
    have hr : (Bicategory.leftUnitor (𝟙 a)).inv ≫ (f ▷ 𝟙 a) = f ≫ (Bicategory.leftUnitor (𝟙 a)).inv := by
      rw [huinv, ← Bicategory.rightUnitor_inv_naturality]
    rw [← Category.assoc, hr, Category.assoc, Bicategory.leftUnitor_inv_naturality_assoc]
    simp
  have h2 : g ≫ f = (Bicategory.leftUnitor (𝟙 a)).inv ≫ (𝟙 a ◁ g) ≫ (f ▷ 𝟙 a) ≫ (Bicategory.leftUnitor (𝟙 a)).hom := by
    have hl : (Bicategory.leftUnitor (𝟙 a)).inv ≫ (𝟙 a ◁ g) = g ≫ (Bicategory.leftUnitor (𝟙 a)).inv := by
      rw [← Bicategory.leftUnitor_inv_naturality]
    rw [← Category.assoc, hl, Category.assoc, huinv, Bicategory.unitors_equal,
      Bicategory.rightUnitor_inv_naturality_assoc]
    simp
  rw [h1, h2]
  congr 1
  rw [← Category.assoc, ← Bicategory.whisker_exchange, Category.assoc]

/-- For any bicategorical adjunction `L ⊣ R` in a strict bicategory, if `𝟙 a ≅ L ≫ R` via some
`2`-isomorphism `e`, then the adjunction unit `adj.unit : 𝟙 a ⟶ L ≫ R` is itself a
`2`-isomorphism. -/
theorem isIso_adjunction_unit_of_iso {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B}
    {L : a ⟶ b} {R : b ⟶ a} (adj : Bicategory.Adjunction L R) (e : 𝟙 a ≅ L ≫ R) :
    IsIso adj.unit := by
  let η' : 𝟙 a ⟶ 𝟙 a := adj.unit ≫ e.inv
  let μ : (L ≫ R) ≫ (L ≫ R) ⟶ L ≫ R :=
    (α_ L R (L ≫ R)).hom ≫ (L ◁ (α_ R L R).inv) ≫ (L ◁ (adj.counit ▷ R)) ≫
      (L ◁ (Bicategory.leftUnitor R).hom)
  let μ' : 𝟙 a ⟶ 𝟙 a :=
    (Bicategory.leftUnitor (𝟙 a)).inv ≫ (e.hom ▷ 𝟙 a) ≫ ((L ≫ R) ◁ e.hom) ≫ μ ≫ e.inv
  have hleft_monad : (adj.unit ▷ (L ≫ R)) ≫ μ = (Bicategory.leftUnitor (L ≫ R)).hom := by
    have htri := adj.left_triangle
    dsimp only [Bicategory.leftZigzag, bicategoricalComp] at htri
    have htriR := congrArg (· ▷ R) htri
    have hbic : (BicategoricalCoherence.iso (f := (L ≫ R) ≫ L) (g := L ≫ R ≫ L)).hom =
        (α_ L R L).hom := by bicategory_coherence
    rw [hbic] at htriR
    have h1 : (adj.unit ▷ (L ≫ R)) =
        (α_ (𝟙 a) L R).inv ≫ ((adj.unit ▷ L) ▷ R) ≫ (α_ (L ≫ R) L R).hom := by
      rw [← Bicategory.associator_inv_naturality_left_assoc]; simp
    have h2 : (L ◁ (adj.counit ▷ R)) =
        (α_ L (R ≫ L) R).inv ≫ ((L ◁ adj.counit) ▷ R) ≫ (α_ L (𝟙 b) R).hom := by
      rw [← Bicategory.associator_inv_naturality_middle_assoc]; simp
    dsimp only [μ]
    rw [h1, h2]
    simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.comp_whiskerRight, eqToHom_whiskerRight_strict, whiskerLeft_eqToHom_strict,
      Category.assoc, eqToHom_trans_assoc] at htriR ⊢
    have h := congrArg (fun x ↦
      eqToHom (Bicategory.Strict.assoc (𝟙 a) L R).symm ≫ x ≫
      eqToHom (by rw [Bicategory.Strict.comp_id])) htriR
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h
  have hημ : η' ≫ μ' = 𝟙 (𝟙 a) := by
    dsimp only [η', μ']
    have huinv : (Bicategory.leftUnitor (𝟙 a)).inv = (Bicategory.rightUnitor (𝟙 a)).inv :=
      congrArg Iso.inv (Iso.ext Bicategory.unitors_equal)
    have h1 : (adj.unit ≫ e.inv) ≫ (Bicategory.leftUnitor (𝟙 a)).inv ≫ (e.hom ▷ 𝟙 a) =
        (Bicategory.leftUnitor (𝟙 a)).inv ≫ (adj.unit ▷ 𝟙 a) := by
      rw [huinv, ← Category.assoc (adj.unit ≫ e.inv),
        Bicategory.rightUnitor_inv_naturality]
      simp only [Category.assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Category.comp_id]
    calc (adj.unit ≫ e.inv) ≫ (Bicategory.leftUnitor (𝟙 a)).inv ≫
            (e.hom ▷ 𝟙 a) ≫ ((L ≫ R) ◁ e.hom) ≫ μ ≫ e.inv
        = ((adj.unit ≫ e.inv) ≫ (Bicategory.leftUnitor (𝟙 a)).inv ≫ (e.hom ▷ 𝟙 a)) ≫
            ((L ≫ R) ◁ e.hom) ≫ μ ≫ e.inv := by simp only [Category.assoc]
      _ = (Bicategory.leftUnitor (𝟙 a)).inv ≫ ((adj.unit ▷ 𝟙 a) ≫ ((L ≫ R) ◁ e.hom)) ≫
            μ ≫ e.inv := by rw [h1]; simp only [Category.assoc]
      _ = ((Bicategory.leftUnitor (𝟙 a)).inv ≫ (𝟙 a ◁ e.hom)) ≫
            ((adj.unit ▷ (L ≫ R)) ≫ μ) ≫ e.inv := by
          rw [← Bicategory.whisker_exchange]; simp only [Category.assoc]
      _ = e.hom ≫ ((Bicategory.leftUnitor (L ≫ R)).inv ≫ (Bicategory.leftUnitor (L ≫ R)).hom) ≫
            e.inv := by
          rw [hleft_monad, ← Bicategory.leftUnitor_inv_naturality]; simp only [Category.assoc]
      _ = 𝟙 (𝟙 a) := by simp
  have hμη : μ' ≫ η' = 𝟙 (𝟙 a) := (bicategory_end_id_comm μ' η').trans hημ
  have : IsIso η' := ⟨⟨μ', hημ, hμη⟩⟩
  have hEq : adj.unit = η' ≫ e.hom := by simp [η']
  rw [hEq]
  infer_instance

/-- Dual of `isIso_adjunction_unit_of_iso`: for `L ⊣ R` in a strict bicategory, if `R ≫ L ≅ 𝟙 b`
via some `2`-iso `e`, then the adjunction counit `adj.counit : R ≫ L ⟶ 𝟙 b` is itself a
`2`-isomorphism. -/
theorem isIso_adjunction_counit_of_iso {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B}
    {L : a ⟶ b} {R : b ⟶ a} (adj : Bicategory.Adjunction L R) (e : R ≫ L ≅ 𝟙 b) :
    IsIso adj.counit := by
  let ε' : 𝟙 b ⟶ 𝟙 b := e.inv ≫ adj.counit
  let δ : R ≫ L ⟶ (R ≫ L) ≫ (R ≫ L) :=
    (R ◁ (Bicategory.leftUnitor L).inv) ≫ (R ◁ (adj.unit ▷ L)) ≫ (R ◁ (α_ L R L).hom) ≫ (α_ R L (R ≫ L)).inv
  let δ' : 𝟙 b ⟶ 𝟙 b :=
    e.inv ≫ δ ≫ ((R ≫ L) ◁ e.hom) ≫ (e.hom ▷ 𝟙 b) ≫ (Bicategory.leftUnitor (𝟙 b)).hom
  have hright_comonad : δ ≫ (adj.counit ▷ (R ≫ L)) = (Bicategory.leftUnitor (R ≫ L)).inv := by
    have htri := adj.right_triangle
    dsimp only [Bicategory.rightZigzag, bicategoricalComp] at htri
    have htriL := congrArg (· ▷ L) htri
    have hbic : (BicategoricalCoherence.iso (f := R ≫ L ≫ R) (g := (R ≫ L) ≫ R)).hom =
        (α_ R L R).inv := by bicategory_coherence
    rw [hbic] at htriL
    have h1 : (adj.counit ▷ (R ≫ L)) =
        (α_ (R ≫ L) R L).inv ≫ ((adj.counit ▷ R) ▷ L) ≫ (α_ (𝟙 b) R L).hom := by
      rw [← Bicategory.associator_inv_naturality_left_assoc]; simp
    have h2 : (R ◁ (adj.unit ▷ L)) =
        (α_ R (𝟙 a) L).inv ≫ ((R ◁ adj.unit) ▷ L) ≫ (α_ R (L ≫ R) L).hom := by
      rw [← Bicategory.associator_inv_naturality_middle_assoc]; simp
    dsimp only [δ]
    rw [h1, h2]
    simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.comp_whiskerRight, eqToHom_whiskerRight_strict, whiskerLeft_eqToHom_strict,
      Category.assoc, eqToHom_trans_assoc] at htriL ⊢
    have h := congrArg (fun x ↦
      eqToHom (by rw [Bicategory.Strict.comp_id] : R ≫ L = (R ≫ 𝟙 a) ≫ L) ≫ x ≫
      eqToHom (Bicategory.Strict.assoc (𝟙 b) R L)) htriL
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h
  have hδε : δ' ≫ ε' = 𝟙 (𝟙 b) := by
    dsimp only [ε', δ']
    have h1 : (e.hom ▷ 𝟙 b) ≫ (Bicategory.leftUnitor (𝟙 b)).hom ≫ e.inv ≫ adj.counit =
        (adj.counit ▷ 𝟙 b) ≫ (Bicategory.leftUnitor (𝟙 b)).hom := by
      rw [Bicategory.unitors_equal, ← Category.assoc (e.hom ▷ 𝟙 b),
        Bicategory.rightUnitor_naturality]
      calc ((Bicategory.rightUnitor (R ≫ L)).hom ≫ e.hom) ≫ e.inv ≫ adj.counit
          = (Bicategory.rightUnitor (R ≫ L)).hom ≫ adj.counit := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = (adj.counit ▷ 𝟙 b) ≫ (Bicategory.rightUnitor (𝟙 b)).hom :=
            (Bicategory.rightUnitor_naturality adj.counit).symm
    have h2 : ((R ≫ L) ◁ e.hom) ≫ (adj.counit ▷ 𝟙 b) ≫ (Bicategory.leftUnitor (𝟙 b)).hom =
        (adj.counit ▷ (R ≫ L)) ≫ (Bicategory.leftUnitor (R ≫ L)).hom ≫ e.hom := by
      calc ((R ≫ L) ◁ e.hom) ≫ (adj.counit ▷ 𝟙 b) ≫ (Bicategory.leftUnitor (𝟙 b)).hom
          = (((R ≫ L) ◁ e.hom) ≫ (adj.counit ▷ 𝟙 b)) ≫ (Bicategory.leftUnitor (𝟙 b)).hom := by
            simp only [Category.assoc]
        _ = ((adj.counit ▷ (R ≫ L)) ≫ (𝟙 b ◁ e.hom)) ≫ (Bicategory.leftUnitor (𝟙 b)).hom := by
            rw [Bicategory.whisker_exchange]
        _ = (adj.counit ▷ (R ≫ L)) ≫ (Bicategory.leftUnitor (R ≫ L)).hom ≫ e.hom := by
            simp only [Category.assoc, Bicategory.leftUnitor_naturality]
    simp only [Category.assoc]
    rw [h1, h2, ← Category.assoc δ, hright_comonad]
    simp
  have hεδ : ε' ≫ δ' = 𝟙 (𝟙 b) := (bicategory_end_id_comm ε' δ').trans hδε
  have : IsIso ε' := ⟨⟨δ', hεδ, hδε⟩⟩
  have hEq : adj.counit = e.hom ≫ ε' := by simp [ε']
  rw [hEq]
  infer_instance

end EckmannHilton

/-! ## Section 2: Fat Under-Slice Equivalences from Bicategorical Adjunctions -/

section FatUnderSliceEquivalence

universe u

attribute [local instance] SSet.QCat.bicategory

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- Arrow map `qcatArrowMap F : qcatArrow A ⟶ qcatArrow B` induced by `F : A ⟶ B`. -/
def qcatArrowMap {A B : SSet.QCat.{u}} (F : A ⟶ B) : qcatArrow A ⟶ qcatArrow B :=
  functorQCatPostcomp (Δ[1] : SSet.{u}) F

theorem qcatArrowMap_comp_dom {A B : SSet.QCat.{u}} (F : A ⟶ B) :
    qcatArrowMap F ≫ qcatArrowDom B = qcatArrowDom A ≫ F := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change ((ihom (Δ[1] : SSet.{u})).map F.hom ≫
    (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj) ≫
    ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B.obj)).inv ≫
      (ihom.ev (𝟙_ SSet.{u})).app B.obj) =
    ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app A.obj ≫
    ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj A.obj)).inv ≫
      (ihom.ev (𝟙_ SSet.{u})).app A.obj)) ≫ F.hom
  rw [(MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).naturality F.hom,
    Category.assoc, Category.assoc]
  rw [← Category.assoc ((ihom (𝟙_ SSet.{u})).map F.hom),
    MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
  congr 2

theorem qcatArrowMap_comp_cod {A B : SSet.QCat.{u}} (F : A ⟶ B) :
    qcatArrowMap F ≫ qcatArrowCod B = qcatArrowCod A ≫ F := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change ((ihom (Δ[1] : SSet.{u})).map F.hom ≫
    (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj) ≫
    ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B.obj)).inv ≫
      (ihom.ev (𝟙_ SSet.{u})).app B.obj) =
    ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app A.obj ≫
    ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj A.obj)).inv ≫
      (ihom.ev (𝟙_ SSet.{u})).app A.obj)) ≫ F.hom
  rw [(MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).naturality F.hom,
    Category.assoc, Category.assoc]
  rw [← Category.assoc ((ihom (𝟙_ SSet.{u})).map F.hom),
    MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
  congr 2

/-- Combined endpoint evaluation `(dom, cod) : qcatArrow B ⟶ B ⊗ B`. -/
def qcatArrowEndpoints (B : SSet.QCat.{u}) : (qcatArrow B).obj ⟶ B.obj ⊗ B.obj :=
  CartesianMonoidalCategory.lift (qcatArrowDom B).hom (qcatArrowCod B).hom

private lemma boundary1_simplex_cases {n : SimplexCategory}
    (s : (SSet.boundary.{u} 1 : SSet.{u}).obj (op n)) :
    s.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋1⦌ 0) ∨
    s.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋1⦌ 1) := by
  have hns : ¬ Function.Surjective (SSet.stdSimplex.objEquiv s.1).toOrderHom := by
    intro hsurj
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
    exact hj (hsurj j)
  by_cases h0 : ∃ x, (SSet.stdSimplex.objEquiv s.1).toOrderHom x = 0
  · left
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext y
    by_contra hne
    have hy1 : (SSet.stdSimplex.objEquiv s.1).toOrderHom y = 1 := by
      generalize hv : (SSet.stdSimplex.objEquiv s.1).toOrderHom y = v
      rw [hv] at hne
      fin_cases v
      · exact absurd rfl hne
      · rfl
    apply hns; intro j; fin_cases j
    · exact h0
    · exact ⟨y, hy1⟩
  · right
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext y
    generalize hv : (SSet.stdSimplex.objEquiv s.1).toOrderHom y = v
    fin_cases v
    · exact absurd ⟨y, hv⟩ h0
    · rfl

private def boundary1Zero : 𝟙_ SSet.{u} ⟶ (SSet.boundary.{u} 1 : SSet.{u}) where
  app U := TypeCat.ofHom fun _ ↦ ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0), by
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨1, fun ⟨x, hx⟩ ↦ (show (0 : Fin 2) ≠ 1 by decide) ?_⟩
    exact hx⟩
  naturality _ _ _ := by
    ext _; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

private def boundary1One : 𝟙_ SSet.{u} ⟶ (SSet.boundary.{u} 1 : SSet.{u}) where
  app U := TypeCat.ofHom fun _ ↦ ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1), by
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨0, fun ⟨x, hx⟩ ↦ (show (1 : Fin 2) ≠ 0 by decide) ?_⟩
    exact hx⟩
  naturality _ _ _ := by
    ext _; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

private lemma boundary1Zero_comp_ι :
    boundary1Zero.{u} ≫ (SSet.boundary.{u} 1).ι =
      EnrichedMappingCylinder.standardIntervalZero.{u} := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change (0 : Fin 2) = (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0
  rfl

private lemma boundary1One_comp_ι :
    boundary1One.{u} ≫ (SSet.boundary.{u} 1).ι =
      EnrichedMappingCylinder.standardIntervalOne.{u} := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change (1 : Fin 2) = (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0
  rfl

private def boundary1PairEval (B : SSet.QCat.{u}) :
    (SSet.boundary.{u} 1 : SSet.{u}) ⊗ (B.obj ⊗ B.obj) ⟶ B.obj where
  app U := TypeCat.ofHom fun p : ((SSet.boundary.{u} 1 : SSet.{u}) ⊗ (B.obj ⊗ B.obj)).obj U ↦
    if p.1.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0) then
      p.2.1
    else
      p.2.2
  naturality {U V} f := by
    ext p
    change (if ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1 =
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋1⦌ 0) then
        B.obj.map f p.2.1
      else B.obj.map f p.2.2) =
      B.obj.map f (if p.1.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0) then
        p.2.1 else p.2.2)
    by_cases h : p.1.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)
    · have h' : ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1 =
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋1⦌ 0) := by
        change (Δ[1] : SSet.{u}).map f p.1.1 = _
        rw [h]; apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
      simp only [h', h, ↓reduceIte]
    · have h1 : p.1.1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1) :=
        (boundary1_simplex_cases p.1).resolve_left h
      have h' : ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1 ≠
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋1⦌ 0) := by
        change (Δ[1] : SSet.{u}).map f p.1.1 ≠ _
        rw [h1]; intro heq
        have h0 := congrArg (fun k ↦ (SSet.stdSimplex.objEquiv k).toOrderHom 0) heq
        have h0' : (1 : Fin 2) = 0 := h0
        exact (show (1 : Fin 2) ≠ 0 by decide) h0'
      simp only [h', h, ↓reduceIte]

/-- `(ihom (∂Δ[1])).obj B ≅ B ⊗ B` compatible with `(qcatArrowDom B, qcatArrowCod B)`. -/
private def ihomBoundary1IsoQCat (B : SSet.QCat.{u}) :
    (ihom (SSet.boundary.{u} 1 : SSet.{u})).obj B.obj ≅ B.obj ⊗ B.obj where
  hom := CartesianMonoidalCategory.lift
    ((MonoidalClosed.pre boundary1Zero.{u}).app B.obj ≫ (functorQCatUnitIso B).hom.hom)
    ((MonoidalClosed.pre boundary1One.{u}).app B.obj ≫ (functorQCatUnitIso B).hom.hom)
  inv := MonoidalClosed.curry (boundary1PairEval B)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨p1, p2⟩
    dsimp only [types_comp_apply, MonoidalClosed.uncurry_id_eq_ev, boundary1PairEval]
    rcases boundary1_simplex_cases p1 with h0 | h1
    · have hp1 : p1 = boundary1Zero.{u}.app U PUnit.unit := Subtype.ext h0
      change (if p1.1 = _ then _ else _) = _
      simp only [h0, ↓reduceIte]
      rw [hp1]
      have hpre : ((boundary1Zero.{u} ▷ ((ihom (SSet.boundary.{u} 1 : SSet.{u})).obj B.obj)) ≫
          (ihom.ev (SSet.boundary.{u} 1 : SSet.{u})).app B.obj) =
          ((𝟙_ SSet.{u} ◁ (MonoidalClosed.pre boundary1Zero.{u}).app B.obj) ≫
            (ihom.ev (𝟙_ SSet.{u})).app B.obj) := by
        rw [← MonoidalClosed.uncurry_id_eq_ev, ← MonoidalClosed.uncurry_id_eq_ev,
          ← MonoidalClosed.uncurry_natural_left, Category.comp_id]
        exact (MonoidalClosed.uncurry_pre boundary1Zero.{u} B.obj).symm
      exact (congrArg (fun φ ↦ φ
        (show (𝟙_ SSet.{u} ⊗ (ihom (SSet.boundary.{u} 1 : SSet.{u})).obj B.obj).obj U from
          (PUnit.unit, p2))) (NatTrans.congr_app hpre U)).symm
    · have hne : p1.1 ≠ SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0) := by
        rw [h1]; intro heq
        have h0 := congrArg (fun k ↦ (SSet.stdSimplex.objEquiv k).toOrderHom 0) heq
        simp [SSet.stdSimplex.objEquiv] at h0
      have hp1 : p1 = boundary1One.{u}.app U PUnit.unit := Subtype.ext h1
      change (if p1.1 = _ then _ else _) = _
      simp only [hne, ↓reduceIte]
      rw [hp1]
      have hpre : ((boundary1One.{u} ▷ ((ihom (SSet.boundary.{u} 1 : SSet.{u})).obj B.obj)) ≫
          (ihom.ev (SSet.boundary.{u} 1 : SSet.{u})).app B.obj) =
          ((𝟙_ SSet.{u} ◁ (MonoidalClosed.pre boundary1One.{u}).app B.obj) ≫
            (ihom.ev (𝟙_ SSet.{u})).app B.obj) := by
        rw [← MonoidalClosed.uncurry_id_eq_ev, ← MonoidalClosed.uncurry_id_eq_ev,
          ← MonoidalClosed.uncurry_natural_left, Category.comp_id]
        exact (MonoidalClosed.uncurry_pre boundary1One.{u} B.obj).symm
      exact (congrArg (fun φ ↦ φ
        (show (𝟙_ SSet.{u} ⊗ (ihom (SSet.boundary.{u} 1 : SSet.{u})).obj B.obj).obj U from
          (PUnit.unit, p2))) (NatTrans.congr_app hpre U)).symm
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      rw [← Category.assoc, MonoidalClosed.curry_pre_app]
      change MonoidalClosed.curry ((boundary1Zero.{u} ▷ (B.obj ⊗ B.obj)) ≫ boundary1PairEval B) ≫
        ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B.obj)).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app B.obj) = CartesianMonoidalCategory.fst B.obj B.obj
      rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
      change (MonoidalCategory.leftUnitor (B.obj ⊗ B.obj)).inv ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry ((boundary1Zero.{u} ▷ (B.obj ⊗ B.obj)) ≫
          boundary1PairEval B)) = CartesianMonoidalCategory.fst B.obj B.obj
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      change (if (boundary1Zero.{u}.app U PUnit.unit).1 = _ then p.1 else p.2) = p.1
      simp [boundary1Zero]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      rw [← Category.assoc, MonoidalClosed.curry_pre_app]
      change MonoidalClosed.curry ((boundary1One.{u} ▷ (B.obj ⊗ B.obj)) ≫ boundary1PairEval B) ≫
        ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B.obj)).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app B.obj) = CartesianMonoidalCategory.snd B.obj B.obj
      rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
      change (MonoidalCategory.leftUnitor (B.obj ⊗ B.obj)).inv ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry ((boundary1One.{u} ▷ (B.obj ⊗ B.obj)) ≫
          boundary1PairEval B)) = CartesianMonoidalCategory.snd B.obj B.obj
      rw [MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hne : (boundary1One.{u}.app U PUnit.unit).1 ≠
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0) := by
        intro heq
        have h0 := congrArg (fun k ↦ (SSet.stdSimplex.objEquiv k).toOrderHom 0) heq
        simp [boundary1One, SSet.stdSimplex.objEquiv] at h0
      change (if (boundary1One.{u}.app U PUnit.unit).1 = _ then p.1 else p.2) = p.2
      simp only [hne, ↓reduceIte]

/-- Endpoint evaluation `(qcatArrowDom B, qcatArrowCod B) : qcatArrow B ⟶ B ⊗ B` is a
`QCatIsofibration`. -/
theorem qcatIsofibration_qcatArrowEndpoints (B : SSet.QCat.{u}) :
    QCatIsofibration (qcatArrowEndpoints B) := by
  have hfac : qcatArrowEndpoints B =
      (MonoidalClosed.pre (SSet.boundary.{u} 1).ι).app B.obj ≫
        (ihomBoundary1IsoQCat B).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [qcatArrowEndpoints, ihomBoundary1IsoQCat, Category.assoc,
        CartesianMonoidalCategory.lift_fst]
      rw [← Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        boundary1Zero_comp_ι]; rfl
    · simp only [qcatArrowEndpoints, ihomBoundary1IsoQCat, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        boundary1One_comp_ι]; rfl
  rw [hfac]
  exact qcatIsofibration_comp
    (qcatIsofibration_functorQCatRestriction (SSet.boundary.{u} 1).ι B)
    (qcatIsofibration_of_isIso (ihomBoundary1IsoQCat B).hom)

private theorem qcatIsofibration_toUnit (Q : SSet.QCat.{u}) :
    QCatIsofibration (CartesianMonoidalCategory.toUnit Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have hInner : SSet.InnerFibration (CartesianMonoidalCategory.toUnit Q.obj) :=
    (SSet.quasicategory_iff_of_isTerminal (CartesianMonoidalCategory.toUnit Q.obj)
      CartesianMonoidalCategory.isTerminalTensorUnit).1 Q.property
  refine ⟨hInner, ?_⟩
  constructor
  intro u v sq
  let l : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Q.obj :=
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ u
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · dsimp only [l]
    rw [← Category.assoc]
    have h1 : equivalenceIntervalZeroInclusion.{u} ≫
        SSet.stdSimplex.isTerminalObj₀.from (CategoryTheory.nerve EquivalenceInterval.{u}) =
        𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, Category.id_comp]
  · apply CartesianMonoidalCategory.toUnit_unique

/-- `(qcatCommaFst L, qcatCommaSnd L) : (qcatComma L).obj ⟶ A.obj ⊗ B.obj` is a
`QCatIsofibration`. -/
theorem qcatIsofibration_qcatCommaEndpoints {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    QCatIsofibration (CartesianMonoidalCategory.lift (qcatCommaFst L).hom (qcatCommaSnd L).hom) := by
  have hcomm : CartesianMonoidalCategory.lift (qcatCommaFst L).hom (qcatCommaSnd L).hom ≫
      (L.hom ⊗ₘ 𝟙 B.obj) = (qcatCommaArrow L).hom ≫ qcatArrowEndpoints B := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [qcatArrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc]
      exact Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)
    · simp only [qcatArrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.tensorHom_snd,
        Category.comp_id]
      rfl
  have hpb : IsPullback
      (CartesianMonoidalCategory.lift (qcatCommaFst L).hom (qcatCommaSnd L).hom)
      (qcatCommaArrow L).hom
      (L.hom ⊗ₘ 𝟙 B.obj)
      (qcatArrowEndpoints B) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hcomm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift
        (s.fst ≫ CartesianMonoidalCategory.fst A.obj B.obj) s.snd ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst B.obj B.obj) s.condition
      simpa [qcatArrowEndpoints, Category.assoc] using h1
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [PullbackCone.mk_fst]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact Limits.pullback.lift_fst _ _ _
      · dsimp only [PullbackCone.mk_fst]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd B.obj B.obj) s.condition
        simp only [qcatArrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.tensorHom_snd, Category.comp_id] at h2
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod B).hom = _
        rw [Limits.pullback.lift_snd, ← h2]
    · exact Limits.pullback.lift_snd _ _ _
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]
        have := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj B.obj) hm1
        simpa [qcatCommaFst, Category.assoc] using this
      · rw [Limits.pullback.lift_snd]
        exact hm2
  exact qcatIsofibration_of_isPullback hpb (qcatIsofibration_qcatArrowEndpoints B)

/-- `(qcatCocommaFst R, qcatCocommaSnd R) : (qcatCocomma R).obj ⟶ B.obj ⊗ A.obj` is a
`QCatIsofibration`. -/
theorem qcatIsofibration_qcatCocommaEndpoints {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift (qcatCocommaFst R).hom (qcatCocommaSnd R).hom) := by
  have hcomm : CartesianMonoidalCategory.lift (qcatCocommaFst R).hom (qcatCocommaSnd R).hom ≫
      (𝟙 B.obj ⊗ₘ R.hom) = (qcatCocommaArrow R).hom ≫ qcatArrowEndpoints B := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [qcatArrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.tensorHom_fst,
        Category.comp_id]
      rfl
    · simp only [qcatArrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc]
      exact (Limits.pullback.condition (f := (qcatArrowCod B).hom) (g := R.hom)).symm
  have hpb : IsPullback
      (CartesianMonoidalCategory.lift (qcatCocommaFst R).hom (qcatCocommaSnd R).hom)
      (qcatCocommaArrow R).hom
      (𝟙 B.obj ⊗ₘ R.hom)
      (qcatArrowEndpoints B) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hcomm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift s.snd
        (s.fst ≫ CartesianMonoidalCategory.snd B.obj A.obj) ?_, ?_, ?_, ?_⟩
    · have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd B.obj B.obj) s.condition
      simpa [qcatArrowEndpoints, Category.assoc] using h2.symm
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [PullbackCone.mk_fst]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst B.obj B.obj) s.condition
        simp only [qcatArrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.tensorHom_fst, Category.comp_id] at h1
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom B).hom = _
        rw [Limits.pullback.lift_fst, ← h1]
      · dsimp only [PullbackCone.mk_fst]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact Limits.pullback.lift_snd _ _ _
    · exact Limits.pullback.lift_fst _ _ _
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]; exact hm2
      · rw [Limits.pullback.lift_snd]
        have := congrArg (· ≫ CartesianMonoidalCategory.snd B.obj A.obj) hm1
        simpa [qcatCocommaSnd, Category.assoc] using this
  exact qcatIsofibration_of_isPullback hpb (qcatIsofibration_qcatArrowEndpoints B)

theorem qcatIsofibration_qcatCommaSnd {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    QCatIsofibration (qcatCommaSnd L).hom := by
  have hfac : (qcatCommaSnd L).hom =
      CartesianMonoidalCategory.lift (qcatCommaFst L).hom (qcatCommaSnd L).hom ≫
        CartesianMonoidalCategory.snd A.obj B.obj := by
    simp
  rw [hfac]
  refine qcatIsofibration_comp (qcatIsofibration_qcatCommaEndpoints L) ?_
  have hpb : IsPullback (CartesianMonoidalCategory.snd A.obj B.obj)
      (CartesianMonoidalCategory.fst A.obj B.obj)
      (CartesianMonoidalCategory.toUnit B.obj)
      (CartesianMonoidalCategory.toUnit A.obj) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ (CartesianMonoidalCategory.toUnit_unique _ _)) fun s ↦ ?_)
    refine ⟨CartesianMonoidalCategory.lift s.snd s.fst, by simp, by simp, ?_⟩
    intro m hm1 hm2
    dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
    apply CartesianMonoidalCategory.hom_ext <;> simp [hm1, hm2]
  exact qcatIsofibration_of_isPullback hpb (qcatIsofibration_toUnit A)

theorem qcatIsofibration_qcatCocommaFst {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    QCatIsofibration (qcatCocommaFst R).hom := by
  have hfac : (qcatCocommaFst R).hom =
      CartesianMonoidalCategory.lift (qcatCocommaFst R).hom (qcatCocommaSnd R).hom ≫
        CartesianMonoidalCategory.fst B.obj A.obj := by
    simp
  rw [hfac]
  refine qcatIsofibration_comp (qcatIsofibration_qcatCocommaEndpoints R) ?_
  have hpb : IsPullback (CartesianMonoidalCategory.fst B.obj A.obj)
      (CartesianMonoidalCategory.snd B.obj A.obj)
      (CartesianMonoidalCategory.toUnit B.obj)
      (CartesianMonoidalCategory.toUnit A.obj) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ (CartesianMonoidalCategory.toUnit_unique _ _)) fun s ↦ ?_)
    refine ⟨CartesianMonoidalCategory.lift s.fst s.snd, by simp, by simp, ?_⟩
    intro m hm1 hm2
    dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
    apply CartesianMonoidalCategory.hom_ext <;> simp [hm1, hm2]
  exact qcatIsofibration_of_isPullback hpb (qcatIsofibration_toUnit A)

/-- For `L : A ⟶ B` and `R : B ⟶ A`, the endpoint map
`M := pullback (qcatCommaSnd (L ≫ R)).hom R.hom ⟶ A.obj ⊗ B.obj` is a `QCatIsofibration`. -/
theorem qcatIsofibration_commaCompPullbackEndpoints {A B : SSet.QCat.{u}}
    (L : A ⟶ B) (R : B ⟶ A) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift
        (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ (qcatCommaFst (L ≫ R)).hom)
        (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom)) := by
  have hcomm : CartesianMonoidalCategory.lift
      (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ (qcatCommaFst (L ≫ R)).hom)
      (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom) ≫ (𝟙 A.obj ⊗ₘ R.hom) =
      Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫
        CartesianMonoidalCategory.lift (qcatCommaFst (L ≫ R)).hom (qcatCommaSnd (L ≫ R)).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.tensorHom_fst,
        Category.comp_id]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc]
      exact (Limits.pullback.condition (f := (qcatCommaSnd (L ≫ R)).hom) (g := R.hom)).symm
  have hpb : IsPullback
      (CartesianMonoidalCategory.lift
        (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ (qcatCommaFst (L ≫ R)).hom)
        (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom))
      (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom)
      (𝟙 A.obj ⊗ₘ R.hom)
      (CartesianMonoidalCategory.lift (qcatCommaFst (L ≫ R)).hom (qcatCommaSnd (L ≫ R)).hom) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hcomm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift s.snd
        (s.fst ≫ CartesianMonoidalCategory.snd A.obj B.obj) ?_, ?_, ?_, ?_⟩
    · have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj A.obj) s.condition
      simpa [Category.assoc] using h2.symm
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [PullbackCone.mk_fst]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj A.obj) s.condition
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.tensorHom_fst, Category.comp_id] at h1
        rw [← Category.assoc, Limits.pullback.lift_fst, ← h1]
      · dsimp only [PullbackCone.mk_fst]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact Limits.pullback.lift_snd _ _ _
    · exact Limits.pullback.lift_fst _ _ _
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]; exact hm2
      · rw [Limits.pullback.lift_snd]
        have := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj B.obj) hm1
        simpa [Category.assoc] using this
  exact qcatIsofibration_of_isPullback hpb (qcatIsofibration_qcatCommaEndpoints (L ≫ R))

/-- The fat under-slice `Q_{a/}^{fat}` for a diagram vertex `aV : Fun(K, Q)_0`, defined as the
fiber of `qcatCocommaFst (constantDiagram K Q _)` over `aV`. -/
def fatUnderSlice (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) : SSet.QCat.{u} :=
  ⟨Limits.pullback (endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj aV)
      (qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).hom, by
    have hfst : SSet.InnerFibration
        (Limits.pullback.fst
          (endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj aV)
          (qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).hom) :=
      (qcatIsofibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (qcatIsofibration_qcatCocommaFst _)).innerFibration
    exact SSet.quasicategory_of_innerFibration
      (Limits.pullback.fst
        (endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj aV)
        (qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).hom)⟩

/-- Projection `fatUnderSlice Q K aV ⟶ Q` to the cone vertex. -/
def fatUnderSliceProj (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    fatUnderSlice Q K aV ⟶ Q :=
  ObjectProperty.homMk
    (Limits.pullback.snd
      (endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj aV)
      (qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).hom ≫
      (qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).hom)

/-- Restriction map on cocomma objects induced by `j : K' ⟶ K`. -/
def qcatCocommaConstantRes (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K) :
    qcatCocomma (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ⟶
      qcatCocomma (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) :=
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let res := functorQCatRestriction j Q
  ObjectProperty.homMk
    (Limits.pullback.lift
      ((qcatCocommaArrow cK ≫ qcatArrowMap res).hom)
      (qcatCocommaSnd cK).hom
      (by
        have h1 : (qcatCocommaArrow cK ≫ qcatArrowMap res) ≫
            qcatArrowCod (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
            (qcatCocommaArrow cK ≫
              qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q))) ≫ res := by
          rw [Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc]
        have h2 : qcatCocommaArrow cK ≫
            qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q)) =
            qcatCocommaSnd cK ≫ cK := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          exact Limits.pullback.condition (f := (qcatArrowCod _).hom) (g := cK.hom)
        have h3 : cK ≫ res = cK' := constantDiagram_comp_restriction j Q
        have h4 : (qcatCocommaArrow cK ≫ qcatArrowMap res) ≫
            qcatArrowCod (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) =
            qcatCocommaSnd cK ≫ cK' := by
          rw [h1, h2, Category.assoc, h3]
        exact congrArg (fun f ↦ f.hom) h4))

lemma qcatCocommaConstantRes_comp_fst (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K) :
    qcatCocommaConstantRes Q j ≫
        qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) =
      qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        functorQCatRestriction j Q := by
  dsimp only [qcatCocommaFst]
  rw [← Category.assoc]
  have harr : qcatCocommaConstantRes Q j ≫
      qcatCocommaArrow (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) =
      qcatCocommaArrow (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) ≫
        qcatArrowMap (functorQCatRestriction j Q) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_fst _ _ _
  rw [harr, Category.assoc, qcatArrowMap_comp_dom, ← Category.assoc]

lemma qcatCocommaConstantRes_comp_snd (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K) :
    qcatCocommaConstantRes Q j ≫
        qcatCocommaSnd (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)) =
      qcatCocommaSnd (constantDiagram K Q (canonicalFunctorQuasicategory K Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact Limits.pullback.lift_snd _ _ _

/-- Restriction map `fatUnderRestriction Q j aV : fatUnderSlice Q K aV ⟶ fatUnderSlice Q K' (j^* aV)`
induced by `j : K' ⟶ K`. -/
def fatUnderRestriction (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K)
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    fatUnderSlice Q K aV ⟶
      fatUnderSlice Q K' ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) aV) :=
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let res := functorQCatRestriction j Q
  ObjectProperty.homMk
    (Limits.pullback.lift
      (Limits.pullback.fst (endpointVertex _ aV) (qcatCocommaFst cK).hom)
      (Limits.pullback.snd (endpointVertex _ aV) (qcatCocommaFst cK).hom ≫
        (qcatCocommaConstantRes Q j).hom)
      (by
        rw [Category.assoc]
        have hfst := congrArg (fun f ↦ f.hom) (qcatCocommaConstantRes_comp_fst Q j)
        change _ = Limits.pullback.snd _ _ ≫
          ((qcatCocommaConstantRes Q j ≫ qcatCocommaFst cK').hom)
        rw [hfst]
        change _ = Limits.pullback.snd _ _ ≫ ((qcatCocommaFst cK).hom ≫ res.hom)
        rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
        exact congrArg (Limits.pullback.fst (endpointVertex _ aV) (qcatCocommaFst cK).hom ≫ ·)
          (by apply SSet.yonedaEquiv.injective; simp [endpointVertex]; rfl)))

lemma fatUnderRestriction_comp_proj (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K)
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    fatUnderRestriction Q j aV ≫
        fatUnderSliceProj Q K' ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) aV) =
      fatUnderSliceProj Q K aV := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  dsimp only [fatUnderRestriction, fatUnderSliceProj]
  change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatCocommaSnd _).hom = _
  rw [Limits.pullback.lift_snd, Category.assoc]
  have hsnd := congrArg (fun f ↦ f.hom) (qcatCocommaConstantRes_comp_snd Q j)
  exact congrArg (Limits.pullback.snd _ _ ≫ ·) hsnd

private lemma twoCellOfQCatArrow_eq_of_eq {Z W : SSet.QCat.{u}} {a b : Z ⟶ qcatArrow W}
    (h : a = b) :
    twoCellOfQCatArrow a =
      eqToHom (congrArg (· ≫ qcatArrowDom W) h) ≫ twoCellOfQCatArrow b ≫
        eqToHom (congrArg (· ≫ qcatArrowCod W) h).symm := by
  subst h; simp

private lemma whiskerLeft_eq_of_eq {X Y Z : SSet.QCat.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    {g₁ g₂ : Y ⟶ Z} (α : g₁ ⟶ g₂) :
    f₁ ◁ α = eqToHom (by rw [h]) ≫ (f₂ ◁ α) ≫ eqToHom (by rw [h]) := by
  subst h; simp

private lemma whiskerRight_eq_of_eq {X Y Z : SSet.QCat.{u}} {f₁ f₂ : X ⟶ Y} (α : f₁ ⟶ f₂)
    {g₁ g₂ : Y ⟶ Z} (h : g₁ = g₂) :
    α ▷ g₁ = eqToHom (by rw [h]) ≫ (α ▷ g₂) ≫ eqToHom (by rw [h]) := by
  subst h; simp

private lemma twoCellOfQCatArrow_qcatArrowComp {Z W : SSet.QCat.{u}} (a b : Z ⟶ qcatArrow W)
    (hab : a ≫ qcatArrowCod W = b ≫ qcatArrowDom W) :
    twoCellOfQCatArrow (qcatArrowComp a b hab) =
      eqToHom (qcatArrowComp_dom a b hab) ≫ twoCellOfQCatArrow a ≫ eqToHom hab ≫
        twoCellOfQCatArrow b ≫ eqToHom (qcatArrowComp_cod a b hab).symm := by
  have h := congrArg (eqToHom (qcatArrowComp_dom a b hab) ≫ · ≫
    eqToHom (qcatArrowComp_cod a b hab).symm) (twoCellOfQCatArrow_comp a b hab)
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] at h
  simpa only [Category.assoc] using h

private lemma twoCellOfQCatArrow_qcatArrowMap {Z W W' : SSet.QCat.{u}}
    (a : Z ⟶ qcatArrow W) (k : W ⟶ W') :
    twoCellOfQCatArrow (a ≫ qcatArrowMap k) =
      eqToHom (show (a ≫ qcatArrowMap k) ≫ qcatArrowDom W' = (a ≫ qcatArrowDom W) ≫ k by
        rw [Category.assoc, qcatArrowMap_comp_dom, ← Category.assoc]) ≫
        (twoCellOfQCatArrow a ▷ k) ≫
        eqToHom (show (a ≫ qcatArrowMap k) ≫ qcatArrowCod W' = (a ≫ qcatArrowCod W) ≫ k by
          rw [Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc]).symm := by
  have hdom : (a ≫ qcatArrowMap k) ≫ qcatArrowDom W' = (a ≫ qcatArrowDom W) ≫ k := by
    rw [Category.assoc, qcatArrowMap_comp_dom, ← Category.assoc]
  have hcod : (a ≫ qcatArrowMap k) ≫ qcatArrowCod W' = (a ≫ qcatArrowCod W) ≫ k := by
    rw [Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc]
  have h := twoCellOfQCatArrow_comp_right a k
  change eqToHom hdom.symm ≫ twoCellOfQCatArrow (a ≫ qcatArrowMap k) ≫ eqToHom hcod =
    twoCellOfQCatArrow a ▷ k at h
  calc twoCellOfQCatArrow (a ≫ qcatArrowMap k)
      = eqToHom hdom ≫ (eqToHom hdom.symm ≫ twoCellOfQCatArrow (a ≫ qcatArrowMap k) ≫
          eqToHom hcod) ≫ eqToHom hcod.symm := by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    _ = eqToHom hdom ≫ (twoCellOfQCatArrow a ▷ k) ≫ eqToHom hcod.symm := by rw [h]

/-- Precomposing a comma object `qcatComma F` with a `2`-isomorphism `e : G ≅ F` yields a
bicategorical equivalence `qcatComma F ⟶ qcatComma G` strictly over `A` and `B`. -/
private theorem qcatComma_precomp_iso_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} {F G : A ⟶ B} (e : G ≅ F) :
    ∃ u : qcatComma F ⟶ qcatComma G,
      IsBicategoricalEquivalence u ∧
      u ≫ qcatCommaFst G = qcatCommaFst F ∧
      u ≫ qcatCommaSnd G = qcatCommaSnd F ∧
      ∃ (hdom : (u ≫ qcatCommaArrow G) ≫ qcatArrowDom B = qcatCommaFst F ≫ G)
        (hcod : (u ≫ qcatCommaArrow G) ≫ qcatArrowCod B = qcatCommaSnd F)
        (hFdom : qcatCommaArrow F ≫ qcatArrowDom B = qcatCommaFst F ≫ F),
        twoCellOfQCatArrow (u ≫ qcatCommaArrow G) =
          eqToHom hdom ≫ (qcatCommaFst F ◁ e.hom) ≫ eqToHom hFdom.symm ≫
            twoCellOfQCatArrow (qcatCommaArrow F) ≫ eqToHom hcod.symm := by
  obtain ⟨arrE, harrE_dom, harrE_cod, harrE_cell⟩ := exists_qcatArrow_of_twoCell e.hom
  obtain ⟨arrEInv, harrEInv_dom, harrEInv_cod, harrEInv_cell⟩ := exists_qcatArrow_of_twoCell e.inv
  have harrE_cell' : twoCellOfQCatArrow arrE =
      eqToHom harrE_dom ≫ e.hom ≫ eqToHom harrE_cod.symm := by
    have := congrArg (eqToHom harrE_dom ≫ · ≫ eqToHom harrE_cod.symm) harrE_cell
    simpa [Category.assoc] using this
  have harrEInv_cell' : twoCellOfQCatArrow arrEInv =
      eqToHom harrEInv_dom ≫ e.inv ≫ eqToHom harrEInv_cod.symm := by
    have := congrArg (eqToHom harrEInv_dom ≫ · ≫ eqToHom harrEInv_cod.symm) harrEInv_cell
    simpa [Category.assoc] using this
  have hFdom : qcatCommaArrow F ≫ qcatArrowDom B = qcatCommaFst F ≫ F := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (Limits.pullback.condition (f := F.hom) (g := (qcatArrowDom B).hom)).symm
  have hGdom : qcatCommaArrow G ≫ qcatArrowDom B = qcatCommaFst G ≫ G := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (Limits.pullback.condition (f := G.hom) (g := (qcatArrowDom B).hom)).symm
  let uArr : qcatComma F ⟶ qcatArrow B :=
    qcatArrowComp (qcatCommaFst F ≫ arrE) (qcatCommaArrow F)
      (by rw [Category.assoc, harrE_cod, hFdom])
  let u : qcatComma F ⟶ qcatComma G :=
    ObjectProperty.homMk
      (Limits.pullback.lift (qcatCommaFst F).hom uArr.hom
        (by
          have h : uArr ≫ qcatArrowDom B = qcatCommaFst F ≫ G := by
            dsimp only [uArr]; rw [qcatArrowComp_dom, Category.assoc, harrE_dom]
          exact (congrArg (fun f ↦ f.hom) h).symm))
  let vArr : qcatComma G ⟶ qcatArrow B :=
    qcatArrowComp (qcatCommaFst G ≫ arrEInv) (qcatCommaArrow G)
      (by rw [Category.assoc, harrEInv_cod, hGdom])
  let v : qcatComma G ⟶ qcatComma F :=
    ObjectProperty.homMk
      (Limits.pullback.lift (qcatCommaFst G).hom vArr.hom
        (by
          have h : vArr ≫ qcatArrowDom B = qcatCommaFst G ≫ F := by
            dsimp only [vArr]; rw [qcatArrowComp_dom, Category.assoc, harrEInv_dom]
          exact (congrArg (fun f ↦ f.hom) h).symm))
  have hu_fst : u ≫ qcatCommaFst G = qcatCommaFst F := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_fst _ _ _
  have hu_arr : u ≫ qcatCommaArrow G = uArr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_snd _ _ _
  have hu_snd : u ≫ qcatCommaSnd G = qcatCommaSnd F := by
    dsimp only [qcatCommaSnd]; rw [← Category.assoc, hu_arr]; exact qcatArrowComp_cod _ _ _
  have hv_fst : v ≫ qcatCommaFst F = qcatCommaFst G := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_fst _ _ _
  have hv_arr : v ≫ qcatCommaArrow F = vArr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_snd _ _ _
  have hv_snd : v ≫ qcatCommaSnd F = qcatCommaSnd G := by
    dsimp only [qcatCommaSnd]; rw [← Category.assoc, hv_arr]; exact qcatArrowComp_cod _ _ _
  have hu_cell : twoCellOfQCatArrow (u ≫ qcatCommaArrow G) =
      eqToHom (by rw [hu_arr]; dsimp only [uArr]; rw [qcatArrowComp_dom, Category.assoc, harrE_dom]) ≫
      (qcatCommaFst F ◁ e.hom) ≫ eqToHom hFdom.symm ≫
      twoCellOfQCatArrow (qcatCommaArrow F) ≫
      eqToHom (show (u ≫ qcatCommaArrow G) ≫ qcatArrowCod B = qcatCommaSnd F from hu_snd).symm := by
    rw [twoCellOfQCatArrow_eq_of_eq hu_arr]
    dsimp only [uArr]
    rw [twoCellOfQCatArrow_qcatArrowComp, twoCellOfQCatArrow_comp_left (qcatCommaFst F) arrE, harrE_cell']
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hv_cell : twoCellOfQCatArrow (v ≫ qcatCommaArrow F) =
      eqToHom (by rw [hv_arr]; dsimp only [vArr]; rw [qcatArrowComp_dom, Category.assoc, harrEInv_dom]) ≫
      (qcatCommaFst G ◁ e.inv) ≫ eqToHom hGdom.symm ≫
      twoCellOfQCatArrow (qcatCommaArrow G) ≫
      eqToHom (show (v ≫ qcatCommaArrow F) ≫ qcatArrowCod B = qcatCommaSnd G from hv_snd).symm := by
    rw [twoCellOfQCatArrow_eq_of_eq hv_arr]
    dsimp only [vArr]
    rw [twoCellOfQCatArrow_qcatArrowComp, twoCellOfQCatArrow_comp_left (qcatCommaFst G) arrEInv, harrEInv_cell']
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have he1 : Nonempty (u ≫ v ≅ 𝟙 (qcatComma F)) := by
    have hcomp_arr : (u ≫ v) ≫ qcatCommaArrow F = u ≫ (v ≫ qcatCommaArrow F) := Category.assoc _ _ _
    refine qcatComma_twoIso_of_arrow_twoCell_eq (u ≫ v) (𝟙 (qcatComma F))
      (by rw [Category.assoc, hv_fst, hu_fst, Category.id_comp])
      (by rw [Category.assoc, hv_snd, hu_snd, Category.id_comp])
      (by rw [hcomp_arr, Category.assoc, hv_arr, Category.id_comp]
          dsimp only [vArr]
          rw [qcatArrowComp_dom, Category.assoc (qcatCommaFst G), harrEInv_dom,
            ← Category.assoc, hu_fst, hFdom])
      (by rw [hcomp_arr, Category.assoc, hv_arr, Category.id_comp]
          dsimp only [vArr]
          rw [qcatArrowComp_cod, ← Category.assoc, hu_arr, qcatArrowComp_cod])
      ?_
    rw [twoCellOfQCatArrow_eq_of_eq hcomp_arr, twoCellOfQCatArrow_comp_left u (v ≫ qcatCommaArrow F),
      hv_cell, twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCommaArrow F))]
    have hu_arr_cell : u ◁ twoCellOfQCatArrow (qcatCommaArrow G) =
        (α_ u (qcatCommaArrow G) (qcatArrowDom B)).inv ≫
        twoCellOfQCatArrow (u ≫ qcatCommaArrow G) ≫
        (α_ u (qcatCommaArrow G) (qcatArrowCod B)).hom := by
      rw [twoCellOfQCatArrow_comp_left]; simp [Category.assoc]
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict, hu_arr_cell, hu_cell,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hcancel : u ◁ (qcatCommaFst G ◁ e.inv) =
        eqToHom (by rw [← Category.assoc, hu_fst]) ≫ (qcatCommaFst F ◁ e.inv) ≫
          eqToHom (by rw [← Category.assoc, hu_fst]) := by
      have h1 := (Bicategory.associator_naturality_right u (qcatCommaFst G) e.inv).symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at h1
      calc u ◁ (qcatCommaFst G ◁ e.inv)
          = eqToHom (Category.assoc u (qcatCommaFst G) F).symm ≫
              (eqToHom (Category.assoc u (qcatCommaFst G) F) ≫ u ◁ (qcatCommaFst G ◁ e.inv)) := by
            simp only [eqToHom_refl, Category.id_comp]
        _ = eqToHom (Category.assoc u (qcatCommaFst G) F).symm ≫
              ((u ≫ qcatCommaFst G) ◁ e.inv ≫ eqToHom (Category.assoc u (qcatCommaFst G) G)) := by
            rw [h1]
        _ = eqToHom (by rw [← Category.assoc, hu_fst]) ≫ (qcatCommaFst F ◁ e.inv) ≫
              eqToHom (by rw [← Category.assoc, hu_fst]) := by
            rw [whiskerLeft_eq_of_eq hu_fst e.inv]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hcancel]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← Category.assoc (qcatCommaFst F ◁ e.inv),
      eqToHom_refl, Category.comp_id, ← Category.assoc (qcatCommaFst F ◁ e.inv),
      ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Category.id_comp, eqToHom_trans_assoc]
  have he2 : Nonempty (v ≫ u ≅ 𝟙 (qcatComma G)) := by
    have hcomp_arr : (v ≫ u) ≫ qcatCommaArrow G = v ≫ (u ≫ qcatCommaArrow G) := Category.assoc _ _ _
    refine qcatComma_twoIso_of_arrow_twoCell_eq (v ≫ u) (𝟙 (qcatComma G))
      (by rw [Category.assoc, hu_fst, hv_fst, Category.id_comp])
      (by rw [Category.assoc, hu_snd, hv_snd, Category.id_comp])
      (by rw [hcomp_arr, Category.assoc, hu_arr, Category.id_comp]
          dsimp only [uArr]
          rw [qcatArrowComp_dom, Category.assoc (qcatCommaFst F), harrE_dom,
            ← Category.assoc, hv_fst, hGdom])
      (by rw [hcomp_arr, Category.assoc, hu_arr, Category.id_comp]
          dsimp only [uArr]
          rw [qcatArrowComp_cod, ← Category.assoc, hv_arr, qcatArrowComp_cod])
      ?_
    rw [twoCellOfQCatArrow_eq_of_eq hcomp_arr, twoCellOfQCatArrow_comp_left v (u ≫ qcatCommaArrow G),
      hu_cell, twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCommaArrow G))]
    have hv_arr_cell : v ◁ twoCellOfQCatArrow (qcatCommaArrow F) =
        (α_ v (qcatCommaArrow F) (qcatArrowDom B)).inv ≫
        twoCellOfQCatArrow (v ≫ qcatCommaArrow F) ≫
        (α_ v (qcatCommaArrow F) (qcatArrowCod B)).hom := by
      rw [twoCellOfQCatArrow_comp_left]; simp [Category.assoc]
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict, hv_arr_cell, hv_cell,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hcancel : v ◁ (qcatCommaFst F ◁ e.hom) =
        eqToHom (by rw [← Category.assoc, hv_fst]) ≫ (qcatCommaFst G ◁ e.hom) ≫
          eqToHom (by rw [← Category.assoc, hv_fst]) := by
      have h1 := (Bicategory.associator_naturality_right v (qcatCommaFst F) e.hom).symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at h1
      calc v ◁ (qcatCommaFst F ◁ e.hom)
          = eqToHom (Category.assoc v (qcatCommaFst F) G).symm ≫
              (eqToHom (Category.assoc v (qcatCommaFst F) G) ≫ v ◁ (qcatCommaFst F ◁ e.hom)) := by
            simp only [eqToHom_refl, Category.id_comp]
        _ = eqToHom (Category.assoc v (qcatCommaFst F) G).symm ≫
              ((v ≫ qcatCommaFst F) ◁ e.hom ≫ eqToHom (Category.assoc v (qcatCommaFst F) F)) := by
            rw [h1]
        _ = eqToHom (by rw [← Category.assoc, hv_fst]) ≫ (qcatCommaFst G ◁ e.hom) ≫
              eqToHom (by rw [← Category.assoc, hv_fst]) := by
            rw [whiskerLeft_eq_of_eq hv_fst e.hom]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hcancel]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← Category.assoc (qcatCommaFst G ◁ e.hom),
      eqToHom_refl, Category.comp_id, ← Category.assoc (qcatCommaFst G ◁ e.hom),
      ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.id_comp, eqToHom_trans_assoc]
  obtain ⟨e1⟩ := he1; obtain ⟨e2⟩ := he2
  exact ⟨u, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e1.symm e2, rfl⟩,
    hu_fst, hu_snd, _, hu_snd, hFdom, hu_cell⟩

/-- Any morphism `Φ : qcatComma L ⟶ qcatCocomma R` over `A` and `B` whose induced `2`-cell
is the unit-mate `(qcatCommaFst L ◁ adj.unit) ≫ (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R)`
is a bicategorical equivalence. -/
private theorem qcatComma_to_qcatCocomma_isBicategoricalEquivalence_of_cell
    {A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R)
    (Φ : qcatComma L ⟶ qcatCocomma R)
    (hΦ_fst : Φ ≫ qcatCocommaFst R = qcatCommaFst L)
    (hΦ_snd : Φ ≫ qcatCocommaSnd R = qcatCommaSnd L)
    (hLdom : qcatCommaArrow L ≫ qcatArrowDom B = qcatCommaFst L ≫ L)
    (hRcod : qcatCocommaArrow R ≫ qcatArrowCod A = qcatCocommaSnd R ≫ R)
    (hΦ_dom : (Φ ≫ qcatCocommaArrow R) ≫ qcatArrowDom A = qcatCommaFst L)
    (hΦ_cod : (Φ ≫ qcatCocommaArrow R) ≫ qcatArrowCod A = qcatCommaSnd L ≫ R)
    (hΦ_cell : twoCellOfQCatArrow (Φ ≫ qcatCocommaArrow R) =
      eqToHom hΦ_dom ≫ (qcatCommaFst L ◁ adj.unit) ≫
      eqToHom (by rw [← Category.assoc, ← hLdom]) ≫
      (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ≫
      eqToHom hΦ_cod.symm) :
    IsBicategoricalEquivalence Φ := by
  obtain ⟨arrε, harrε_dom, harrε_cod, harrε_cell⟩ := exists_qcatArrow_of_twoCell adj.counit
  have harrε_cell' : twoCellOfQCatArrow arrε =
      eqToHom harrε_dom ≫ adj.counit ≫ eqToHom harrε_cod.symm := by
    have := congrArg (eqToHom harrε_dom ≫ · ≫ eqToHom harrε_cod.symm) harrε_cell
    simpa [Category.assoc] using this
  let ψArr : qcatCocomma R ⟶ qcatArrow B :=
    qcatArrowComp (qcatCocommaArrow R ≫ qcatArrowMap L) (qcatCocommaSnd R ≫ arrε)
      (by rw [Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc, hRcod, Category.assoc,
            Category.assoc (qcatCocommaSnd R), harrε_dom])
  let Ψ : qcatCocomma R ⟶ qcatComma L :=
    ObjectProperty.homMk
      (Limits.pullback.lift (qcatCocommaFst R).hom ψArr.hom
        (by
          have h : ψArr ≫ qcatArrowDom B = qcatCocommaFst R ≫ L := by
            dsimp only [ψArr]
            rw [qcatArrowComp_dom, Category.assoc, qcatArrowMap_comp_dom]; rfl
          exact (congrArg (fun f ↦ f.hom) h).symm))
  have hΨ_fst : Ψ ≫ qcatCommaFst L = qcatCocommaFst R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_fst _ _ _
  have hΨ_arr : Ψ ≫ qcatCommaArrow L = ψArr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_snd _ _ _
  have hΨ_snd : Ψ ≫ qcatCommaSnd L = qcatCocommaSnd R := by
    dsimp only [qcatCommaSnd]
    rw [← Category.assoc, hΨ_arr]
    dsimp only [ψArr]
    rw [qcatArrowComp_cod, Category.assoc, harrε_cod, Category.comp_id]
  have he1 : Nonempty (Φ ≫ Ψ ≅ 𝟙 (qcatComma L)) := by
    have hcomp_arr : (Φ ≫ Ψ) ≫ qcatCommaArrow L = Φ ≫ ψArr := by
      rw [Category.assoc, hΨ_arr]
    refine qcatComma_twoIso_of_arrow_twoCell_eq (Φ ≫ Ψ) (𝟙 (qcatComma L))
      (by rw [Category.assoc, hΨ_fst, hΦ_fst, Category.id_comp])
      (by rw [Category.assoc, hΨ_snd, hΦ_snd, Category.id_comp])
      (by rw [hcomp_arr, Category.assoc, Category.id_comp]
          dsimp only [ψArr]
          rw [qcatArrowComp_dom, Category.assoc (qcatCocommaArrow R), qcatArrowMap_comp_dom,
            ← Category.assoc, ← Category.assoc, hΦ_dom, hLdom])
      (by rw [hcomp_arr, Category.assoc, Category.id_comp]
          dsimp only [ψArr]
          rw [qcatArrowComp_cod, Category.assoc (qcatCocommaSnd R), harrε_cod,
            Category.comp_id, hΦ_snd]; rfl)
      ?_
    rw [twoCellOfQCatArrow_eq_of_eq hcomp_arr, twoCellOfQCatArrow_comp_left Φ ψArr,
      twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCommaArrow L))]
    dsimp only [ψArr]
    rw [twoCellOfQCatArrow_qcatArrowComp, twoCellOfQCatArrow_qcatArrowMap (qcatCocommaArrow R) L,
      twoCellOfQCatArrow_comp_left (qcatCocommaSnd R) arrε, harrε_cell']
    have hΦ_arr_cell : Φ ◁ twoCellOfQCatArrow (qcatCocommaArrow R) =
        (α_ Φ (qcatCocommaArrow R) (qcatArrowDom A)).inv ≫
        twoCellOfQCatArrow (Φ ≫ qcatCocommaArrow R) ≫
        (α_ Φ (qcatCocommaArrow R) (qcatArrowCod A)).hom := by
      rw [twoCellOfQCatArrow_comp_left]; simp [Category.assoc]
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict]
    have hwhL : Φ ◁ (twoCellOfQCatArrow (qcatCocommaArrow R) ▷ L) =
        eqToHom (Category.assoc Φ (qcatCocommaArrow R ≫ qcatArrowDom A) L).symm ≫
        ((Φ ◁ twoCellOfQCatArrow (qcatCocommaArrow R)) ▷ L) ≫
        eqToHom (Category.assoc Φ (qcatCocommaArrow R ≫ qcatArrowCod A) L) := by
      have h := (Bicategory.associator_naturality_middle Φ
        (twoCellOfQCatArrow (qcatCocommaArrow R)) L).symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at h
      rw [← h]; simp
    rw [hwhL, hΦ_arr_cell, hΦ_cell]
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_strict,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have htri := adj.left_triangle
    dsimp only [Bicategory.leftZigzag, bicategoricalComp] at htri
    have hbic : (BicategoricalCoherence.iso (f := (L ≫ R) ≫ L) (g := L ≫ R ≫ L)).hom =
        eqToHom (Category.assoc L R L) := by
      change (Bicategory.associator L R L).hom = eqToHom _
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso L R L)
    rw [hbic] at htri
    simp only [Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans] at htri
    have h1 : (qcatCommaFst L ◁ adj.unit) ▷ L =
        eqToHom (by simp) ≫
        (qcatCommaFst L ◁ (adj.unit ▷ L)) ≫
        eqToHom (by simp) := by
      have hb := Bicategory.associator_naturality_middle (qcatCommaFst L) adj.unit L
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at hb
      calc (qcatCommaFst L ◁ adj.unit) ▷ L
          = ((qcatCommaFst L ◁ adj.unit) ▷ L ≫
              eqToHom (Category.assoc (qcatCommaFst L) (L ≫ R) L)) ≫
              eqToHom (Category.assoc (qcatCommaFst L) (L ≫ R) L).symm := by
            simp only [eqToHom_refl, Category.comp_id]
        _ = (eqToHom (Category.assoc (qcatCommaFst L) (𝟙 A) L) ≫
              (qcatCommaFst L ◁ (adj.unit ▷ L))) ≫
              eqToHom (Category.assoc (qcatCommaFst L) (L ≫ R) L).symm := by rw [hb]
        _ = _ := by simp only [Category.assoc]
    have h2 : Φ ◁ (qcatCocommaSnd R ◁ adj.counit) =
        eqToHom (by rw [← Category.assoc, hΦ_snd]) ≫
        (qcatCommaSnd L ◁ adj.counit) ≫
        eqToHom (by rw [← Category.assoc, hΦ_snd]) := by
      have ha := (Bicategory.associator_naturality_right Φ (qcatCocommaSnd R) adj.counit).symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at ha
      calc Φ ◁ (qcatCocommaSnd R ◁ adj.counit)
          = eqToHom (Category.assoc Φ (qcatCocommaSnd R) (R ≫ L)).symm ≫
              (eqToHom (Category.assoc Φ (qcatCocommaSnd R) (R ≫ L)) ≫
                Φ ◁ (qcatCocommaSnd R ◁ adj.counit)) := by
            simp only [eqToHom_refl, Category.id_comp]
        _ = eqToHom (Category.assoc Φ (qcatCocommaSnd R) (R ≫ L)).symm ≫
              ((Φ ≫ qcatCocommaSnd R) ◁ adj.counit ≫
                eqToHom (Category.assoc Φ (qcatCocommaSnd R) (𝟙 B))) := by rw [ha]
        _ = eqToHom (by rw [← Category.assoc, hΦ_snd]) ≫
              (qcatCommaSnd L ◁ adj.counit) ≫
              eqToHom (by rw [← Category.assoc, hΦ_snd]) := by
            rw [whiskerLeft_eq_of_eq hΦ_snd adj.counit]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have h3 : ((twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ▷ L) ≫
        eqToHom (rfl : (qcatCommaArrow L ≫ qcatArrowCod B) ≫ R ≫ L = qcatCommaSnd L ≫ R ≫ L) ≫
        (qcatCommaSnd L ◁ adj.counit) =
        eqToHom (by rw [hLdom]; simp) ≫
        (qcatCommaFst L ◁ (L ◁ adj.counit)) ≫
        eqToHom (by rw [hLdom]; simp) ≫
        twoCellOfQCatArrow (qcatCommaArrow L) ≫
        eqToHom (by simp; rfl) := by
      have hex := Bicategory.whisker_exchange (twoCellOfQCatArrow (qcatCommaArrow L)) adj.counit
      have ha1 := Bicategory.associator_naturality_left (twoCellOfQCatArrow (qcatCommaArrow L)) R L
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at ha1
      have ha2 : ((twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ▷ L) =
          eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowDom B) R L) ≫
          (twoCellOfQCatArrow (qcatCommaArrow L) ▷ (R ≫ L)) ≫
          eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowCod B) R L).symm := by
        calc ((twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ▷ L)
            = (((twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ▷ L) ≫
                eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowCod B) R L)) ≫
                eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowCod B) R L).symm := by
              simp only [eqToHom_refl, Category.comp_id]
          _ = (eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowDom B) R L) ≫
                (twoCellOfQCatArrow (qcatCommaArrow L) ▷ (R ≫ L))) ≫
                eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowCod B) R L).symm := by rw [ha1]
          _ = _ := by simp only [Category.assoc]
      rw [ha2]
      simp only [Category.assoc, eqToHom_trans_assoc]
      have hdom_wh : (qcatCommaArrow L ≫ qcatArrowDom B) ◁ adj.counit =
          eqToHom (by rw [hLdom, Bicategory.Strict.assoc]) ≫
          (qcatCommaFst L ◁ (L ◁ adj.counit)) ≫
          eqToHom (by rw [hLdom, Bicategory.Strict.assoc]) := by
        have ha3 := Bicategory.associator_naturality_right (qcatCommaFst L) L adj.counit
        simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at ha3
        rw [whiskerLeft_eq_of_eq hLdom adj.counit]
        have h_mid : ((qcatCommaFst L ≫ L) ◁ adj.counit) =
            eqToHom (Category.assoc (qcatCommaFst L) L (R ≫ L)) ≫
            (qcatCommaFst L ◁ (L ◁ adj.counit)) ≫
            eqToHom (Category.assoc (qcatCommaFst L) L (𝟙 B)).symm := by
          calc ((qcatCommaFst L ≫ L) ◁ adj.counit)
              = (((qcatCommaFst L ≫ L) ◁ adj.counit) ≫
                  eqToHom (Category.assoc (qcatCommaFst L) L (𝟙 B))) ≫
                  eqToHom (Category.assoc (qcatCommaFst L) L (𝟙 B)).symm := by
                simp only [eqToHom_refl, Category.comp_id]
            _ = (eqToHom (Category.assoc (qcatCommaFst L) L (R ≫ L)) ≫
                  (qcatCommaFst L ◁ (L ◁ adj.counit))) ≫
                  eqToHom (Category.assoc (qcatCommaFst L) L (𝟙 B)).symm := by rw [ha3]
            _ = _ := by simp only [Category.assoc]
        rw [h_mid]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      have hright_id : twoCellOfQCatArrow (qcatCommaArrow L) ▷ 𝟙 B =
          eqToHom (by simp) ≫
          twoCellOfQCatArrow (qcatCommaArrow L) ≫
          eqToHom (by simp) := by
        have hr := (Bicategory.rightUnitor_naturality (twoCellOfQCatArrow (qcatCommaArrow L))).symm
        simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom] at hr
        calc twoCellOfQCatArrow (qcatCommaArrow L) ▷ 𝟙 B
            = (twoCellOfQCatArrow (qcatCommaArrow L) ▷ 𝟙 B ≫
                eqToHom (Category.comp_id (qcatCommaArrow L ≫ qcatArrowCod B))) ≫
                eqToHom (Category.comp_id (qcatCommaArrow L ≫ qcatArrowCod B)).symm := by
              simp only [eqToHom_refl, Category.comp_id]
          _ = (eqToHom (Category.comp_id (qcatCommaArrow L ≫ qcatArrowDom B)) ≫
                twoCellOfQCatArrow (qcatCommaArrow L)) ≫
                eqToHom (Category.comp_id (qcatCommaArrow L ≫ qcatArrowCod B)).symm := by rw [← hr]
          _ = _ := by simp only [Category.assoc]
      rw [show (eqToHom _ : ((qcatCommaArrow L ≫ qcatArrowCod B) ≫ R ≫ L) ⟶ (qcatCommaSnd L ≫ R ≫ L)) =
          𝟙 _ from rfl, Category.id_comp]
      change eqToHom _ ≫
        (twoCellOfQCatArrow (qcatCommaArrow L) ▷ (R ≫ L) ≫
          (qcatCommaArrow L ≫ qcatArrowCod B) ◁ adj.counit) = _
      rw [← hex, hdom_wh, hright_id]
      simp only [Category.assoc, eqToHom_trans_assoc]
    rw [h1, h2]
    simp only [whiskerLeft_eqToHom_strict, Category.assoc, eqToHom_trans_assoc]
    have htri_wh := congrArg (qcatCommaFst L ◁ ·) htri
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict] at htri_wh
    have h3_reassoc := reassoc_of% h3
    have htri_wh_reassoc := reassoc_of% htri_wh
    rw [h3_reassoc]
    simp only [eqToHom_trans_assoc]
    rw [htri_wh_reassoc]
    simp only [eqToHom_trans_assoc, eqToHom_trans]
  have he2 : Nonempty (Ψ ≫ Φ ≅ 𝟙 (qcatCocomma R)) := by
    have hcomp_arr : (Ψ ≫ Φ) ≫ qcatCocommaArrow R = Ψ ≫ (Φ ≫ qcatCocommaArrow R) :=
      Category.assoc _ _ _
    refine qcatCocomma_twoIso_of_arrow_twoCell_eq (Ψ ≫ Φ) (𝟙 (qcatCocomma R))
      (by rw [Category.assoc, hΦ_fst, hΨ_fst, Category.id_comp])
      (by rw [Category.assoc, hΦ_snd, hΨ_snd, Category.id_comp])
      (by rw [hcomp_arr, Category.assoc, hΦ_dom, hΨ_fst, Category.id_comp]; rfl)
      (by rw [hcomp_arr, Category.assoc, hΦ_cod, ← Category.assoc, hΨ_snd,
            Category.id_comp, hRcod])
      ?_
    rw [twoCellOfQCatArrow_eq_of_eq hcomp_arr,
      twoCellOfQCatArrow_comp_left Ψ (Φ ≫ qcatCocommaArrow R), hΦ_cell,
      twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCocommaArrow R))]
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict]
    have hΨ_whR : Ψ ◁ (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) =
        eqToHom (Category.assoc Ψ (qcatCommaArrow L ≫ qcatArrowDom B) R).symm ≫
        ((Ψ ◁ twoCellOfQCatArrow (qcatCommaArrow L)) ▷ R) ≫
        eqToHom (Category.assoc Ψ (qcatCommaArrow L ≫ qcatArrowCod B) R) := by
      have h := (Bicategory.associator_naturality_middle Ψ
        (twoCellOfQCatArrow (qcatCommaArrow L)) R).symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at h
      calc Ψ ◁ (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R)
          = eqToHom (Category.assoc Ψ (qcatCommaArrow L ≫ qcatArrowDom B) R).symm ≫
              (eqToHom (Category.assoc Ψ (qcatCommaArrow L ≫ qcatArrowDom B) R) ≫
                Ψ ◁ (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R)) := by
            simp only [eqToHom_refl, Category.id_comp]
        _ = eqToHom (Category.assoc Ψ (qcatCommaArrow L ≫ qcatArrowDom B) R).symm ≫
              (((Ψ ◁ twoCellOfQCatArrow (qcatCommaArrow L)) ▷ R) ≫
                eqToHom (Category.assoc Ψ (qcatCommaArrow L ≫ qcatArrowCod B) R)) := by rw [h]
        _ = _ := by simp only
    have hΨ_arr_cell : Ψ ◁ twoCellOfQCatArrow (qcatCommaArrow L) =
        (α_ Ψ (qcatCommaArrow L) (qcatArrowDom B)).inv ≫
        twoCellOfQCatArrow (Ψ ≫ qcatCommaArrow L) ≫
        (α_ Ψ (qcatCommaArrow L) (qcatArrowCod B)).hom := by
      rw [twoCellOfQCatArrow_comp_left]; simp [Category.assoc]
    rw [hΨ_whR, hΨ_arr_cell, twoCellOfQCatArrow_eq_of_eq hΨ_arr]
    dsimp only [ψArr]
    rw [twoCellOfQCatArrow_qcatArrowComp, twoCellOfQCatArrow_qcatArrowMap (qcatCocommaArrow R) L,
      twoCellOfQCatArrow_comp_left (qcatCocommaSnd R) arrε, harrε_cell']
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_strict,
      Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have htri := adj.right_triangle
    dsimp only [Bicategory.rightZigzag, bicategoricalComp] at htri
    have hbic : (BicategoricalCoherence.iso (f := R ≫ L ≫ R) (g := (R ≫ L) ≫ R)).hom =
        eqToHom (Category.assoc R L R).symm := by
      change (Bicategory.associator R L R).inv = eqToHom _
      exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso R L R)
    rw [hbic] at htri
    simp only [Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans] at htri
    have h1 : Ψ ◁ (qcatCommaFst L ◁ adj.unit) =
        eqToHom (by rw [← Category.assoc, hΨ_fst]) ≫
        (qcatCocommaFst R ◁ adj.unit) ≫
        eqToHom (by rw [← hΨ_fst, Category.assoc]) := by
      have hb := (Bicategory.associator_naturality_right Ψ (qcatCommaFst L) adj.unit).symm
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at hb
      calc Ψ ◁ (qcatCommaFst L ◁ adj.unit)
          = eqToHom (Category.assoc Ψ (qcatCommaFst L) (𝟙 A)).symm ≫
              (eqToHom (Category.assoc Ψ (qcatCommaFst L) (𝟙 A)) ≫
                Ψ ◁ (qcatCommaFst L ◁ adj.unit)) := by
            simp only [eqToHom_refl, Category.id_comp]
        _ = eqToHom (Category.assoc Ψ (qcatCommaFst L) (𝟙 A)).symm ≫
              ((Ψ ≫ qcatCommaFst L) ◁ adj.unit ≫
                eqToHom (Category.assoc Ψ (qcatCommaFst L) (L ≫ R))) := by rw [hb]
        _ = _ := by
            rw [whiskerLeft_eq_of_eq hΨ_fst adj.unit]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have h2 : (qcatCocommaSnd R ◁ adj.counit) ▷ R =
        eqToHom (Category.assoc (qcatCocommaSnd R) (R ≫ L) R) ≫
        (qcatCocommaSnd R ◁ (adj.counit ▷ R)) ≫
        eqToHom (Category.assoc (qcatCocommaSnd R) (𝟙 B) R).symm := by
      have hb := Bicategory.associator_naturality_middle (qcatCocommaSnd R) adj.counit R
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at hb
      calc (qcatCocommaSnd R ◁ adj.counit) ▷ R
          = ((qcatCocommaSnd R ◁ adj.counit) ▷ R ≫
              eqToHom (Category.assoc (qcatCocommaSnd R) (𝟙 B) R)) ≫
              eqToHom (Category.assoc (qcatCocommaSnd R) (𝟙 B) R).symm := by
            simp only [eqToHom_refl, Category.comp_id]
        _ = (eqToHom (Category.assoc (qcatCocommaSnd R) (R ≫ L) R) ≫
              (qcatCocommaSnd R ◁ (adj.counit ▷ R))) ≫
              eqToHom (Category.assoc (qcatCocommaSnd R) (𝟙 B) R).symm := by rw [hb]
        _ = _ := by simp only [Category.assoc]
    have h3 : (qcatCocommaFst R ◁ adj.unit) ≫
        eqToHom (rfl : qcatCocommaFst R ≫ L ≫ R = (qcatCocommaArrow R ≫ qcatArrowDom A) ≫ L ≫ R) ≫
        ((twoCellOfQCatArrow (qcatCocommaArrow R) ▷ L) ▷ R) =
        eqToHom (by simp; rfl) ≫
        twoCellOfQCatArrow (qcatCocommaArrow R) ≫
        eqToHom (by rw [hRcod]; simp) ≫
        (qcatCocommaSnd R ◁ (R ◁ adj.unit)) ≫
        eqToHom (by rw [hRcod]; simp) := by
      have hex := Bicategory.whisker_exchange (twoCellOfQCatArrow (qcatCocommaArrow R)) adj.unit
      have ha1 := Bicategory.associator_naturality_left (twoCellOfQCatArrow (qcatCocommaArrow R)) L R
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at ha1
      have ha2 : ((twoCellOfQCatArrow (qcatCocommaArrow R) ▷ L) ▷ R) =
          eqToHom (Category.assoc (qcatCocommaArrow R ≫ qcatArrowDom A) L R) ≫
          (twoCellOfQCatArrow (qcatCocommaArrow R) ▷ (L ≫ R)) ≫
          eqToHom (Category.assoc (qcatCocommaArrow R ≫ qcatArrowCod A) L R).symm := by
        calc ((twoCellOfQCatArrow (qcatCocommaArrow R) ▷ L) ▷ R)
            = (((twoCellOfQCatArrow (qcatCocommaArrow R) ▷ L) ▷ R) ≫
                eqToHom (Category.assoc (qcatCocommaArrow R ≫ qcatArrowCod A) L R)) ≫
                eqToHom (Category.assoc (qcatCocommaArrow R ≫ qcatArrowCod A) L R).symm := by
              simp only [eqToHom_refl, Category.comp_id]
          _ = (eqToHom (Category.assoc (qcatCocommaArrow R ≫ qcatArrowDom A) L R) ≫
                (twoCellOfQCatArrow (qcatCocommaArrow R) ▷ (L ≫ R))) ≫
                eqToHom (Category.assoc (qcatCocommaArrow R ≫ qcatArrowCod A) L R).symm := by rw [ha1]
          _ = _ := by simp only [Category.assoc]
      rw [ha2]
      simp only [eqToHom_trans_assoc]
      have hcod_wh : (qcatCocommaArrow R ≫ qcatArrowCod A) ◁ adj.unit =
          eqToHom (by rw [hRcod, Bicategory.Strict.assoc]) ≫
          (qcatCocommaSnd R ◁ (R ◁ adj.unit)) ≫
          eqToHom (by rw [hRcod, Bicategory.Strict.assoc]) := by
        have ha3 := Bicategory.associator_naturality_right (qcatCocommaSnd R) R adj.unit
        simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at ha3
        rw [whiskerLeft_eq_of_eq hRcod adj.unit]
        have h_mid : ((qcatCocommaSnd R ≫ R) ◁ adj.unit) =
            eqToHom (Category.assoc (qcatCocommaSnd R) R (𝟙 A)) ≫
            (qcatCocommaSnd R ◁ (R ◁ adj.unit)) ≫
            eqToHom (Category.assoc (qcatCocommaSnd R) R (L ≫ R)).symm := by
          calc ((qcatCocommaSnd R ≫ R) ◁ adj.unit)
              = (((qcatCocommaSnd R ≫ R) ◁ adj.unit) ≫
                  eqToHom (Category.assoc (qcatCocommaSnd R) R (L ≫ R))) ≫
                  eqToHom (Category.assoc (qcatCocommaSnd R) R (L ≫ R)).symm := by
                simp only [eqToHom_refl, Category.comp_id]
            _ = (eqToHom (Category.assoc (qcatCocommaSnd R) R (𝟙 A)) ≫
                  (qcatCocommaSnd R ◁ (R ◁ adj.unit))) ≫
                  eqToHom (Category.assoc (qcatCocommaSnd R) R (L ≫ R)).symm := by rw [ha3]
            _ = _ := by simp only [Category.assoc]
        rw [h_mid]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      have hleft_id : twoCellOfQCatArrow (qcatCocommaArrow R) ▷ 𝟙 A =
          eqToHom (by simp) ≫
          twoCellOfQCatArrow (qcatCocommaArrow R) ≫
          eqToHom (by simp) := by
        have hr := (Bicategory.rightUnitor_naturality (twoCellOfQCatArrow (qcatCocommaArrow R))).symm
        simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom] at hr
        calc twoCellOfQCatArrow (qcatCocommaArrow R) ▷ 𝟙 A
            = (twoCellOfQCatArrow (qcatCocommaArrow R) ▷ 𝟙 A ≫
                eqToHom (Category.comp_id (qcatCocommaArrow R ≫ qcatArrowCod A))) ≫
                eqToHom (Category.comp_id (qcatCocommaArrow R ≫ qcatArrowCod A)).symm := by
              simp only [eqToHom_refl, Category.comp_id]
          _ = (eqToHom (Category.comp_id (qcatCocommaArrow R ≫ qcatArrowDom A)) ≫
                twoCellOfQCatArrow (qcatCocommaArrow R)) ≫
                eqToHom (Category.comp_id (qcatCocommaArrow R ≫ qcatArrowCod A)).symm := by rw [← hr]
          _ = _ := by simp only [Category.assoc]
      rw [show (eqToHom _ : (qcatCocommaFst R ≫ L ≫ R) ⟶ ((qcatCocommaArrow R ≫ qcatArrowDom A) ≫ L ≫ R)) =
          𝟙 _ from rfl, Category.id_comp]
      change ((qcatCocommaArrow R ≫ qcatArrowDom A) ◁ adj.unit) ≫
        (twoCellOfQCatArrow (qcatCocommaArrow R) ▷ (L ≫ R)) ≫ _ = _
      rw [← Category.assoc ((qcatCocommaArrow R ≫ qcatArrowDom A) ◁ adj.unit),
        hex, hleft_id, hcod_wh]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [h1, h2]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have htri_wh := congrArg (qcatCocommaSnd R ◁ ·) htri
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict] at htri_wh
    have h3_reassoc := reassoc_of% h3
    have htri_wh_reassoc := reassoc_of% htri_wh
    rw [h3_reassoc]
    simp only [eqToHom_trans_assoc]
    rw [htri_wh_reassoc]
    simp only [eqToHom_trans]
  obtain ⟨e1⟩ := he1; obtain ⟨e2⟩ := he2
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e1.symm e2, rfl⟩

/-- For `L ⊣ R` in `SSet.QCat` with `eUnit : 𝟙 A ≅ L ≫ R`, the functorial map
`rMap : qcatComma L ⟶ pullback (qcatCommaSnd (L ≫ R)).hom R.hom` applying `R` to arrows is a
bicategorical equivalence commuting strictly with projections to `A` and `B`. -/
private theorem qcatComma_to_commaCompPullback_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) (eUnit : 𝟙 A ≅ L ≫ R) :
    let M : SSet.QCat.{u} :=
      ⟨Limits.pullback (qcatCommaSnd (L ≫ R)).hom R.hom, by
        have : SSet.Quasicategory B.obj := B.property
        have hfst : SSet.InnerFibration
            (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom) :=
          (qcatIsofibration_of_isPullback
            (IsPullback.of_hasPullback (qcatCommaSnd (L ≫ R)).hom R.hom).flip
            (qcatIsofibration_qcatCommaSnd (L ≫ R))).innerFibration
        exact SSet.quasicategory_of_innerFibration
          (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom)⟩
    let rFst : qcatComma L ⟶ qcatComma (L ≫ R) :=
      ObjectProperty.homMk
        (Limits.pullback.lift (qcatCommaFst L).hom (qcatCommaArrow L ≫ qcatArrowMap R).hom
          (by
            have h1 : (qcatCommaArrow L ≫ qcatArrowMap R) ≫ qcatArrowDom A =
                (qcatCommaArrow L ≫ qcatArrowDom B) ≫ R := by
              rw [Category.assoc, qcatArrowMap_comp_dom, ← Category.assoc]
            have h2 : qcatCommaArrow L ≫ qcatArrowDom B = qcatCommaFst L ≫ L := by
              apply ObjectProperty.hom_ext SSet.Quasicategory
              exact (Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)).symm
            have h3 : (qcatCommaArrow L ≫ qcatArrowMap R) ≫ qcatArrowDom A =
                qcatCommaFst L ≫ (L ≫ R) := by
              rw [h1, h2, Category.assoc]
            exact (congrArg (fun f ↦ f.hom) h3).symm))
    let rMap : qcatComma L ⟶ M :=
      ObjectProperty.homMk
        (Limits.pullback.lift rFst.hom (qcatCommaSnd L).hom
          (by
            have h1 : rFst ≫ qcatCommaArrow (L ≫ R) = qcatCommaArrow L ≫ qcatArrowMap R := by
              apply ObjectProperty.hom_ext SSet.Quasicategory
              exact Limits.pullback.lift_snd _ _ _
            have h2 : rFst ≫ qcatCommaSnd (L ≫ R) = qcatCommaSnd L ≫ R := by
              dsimp only [qcatCommaSnd]
              rw [← Category.assoc, h1, Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc]
            exact congrArg (fun f ↦ f.hom) h2))
    IsBicategoricalEquivalence rMap := by
  intro M rFst rMap
  have : IsIso adj.unit := isIso_adjunction_unit_of_iso adj eUnit
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory (qcatComma (L ≫ R)).obj := (qcatComma (L ≫ R)).property
  have : SSet.Quasicategory (qcatComma (𝟙 A)).obj := (qcatComma (𝟙 A)).property
  have : SSet.Quasicategory M.obj := M.property
  have : SSet.Quasicategory (qcatCocomma R).obj := (qcatCocomma R).property
  obtain ⟨uComma, huComma_eq, huComma_fst, huComma_snd, hu_dom, hu_cod, hLRdom, huComma_cell⟩ :=
    qcatComma_precomp_iso_isBicategoricalEquivalence (asIso adj.unit)
  -- Step 2: Pull back `uComma` along `R` to get `uMap : M ⟶ qcatCocomma R` as a bicategorical
  -- equivalence. Note `qcatCocomma R` is a pullback of `qcatCommaSnd (𝟙 A)` along `R`.
  let cocommaToCommaId : (qcatCocomma R).obj ⟶ (qcatComma (𝟙 A)).obj :=
    Limits.pullback.lift (qcatCocommaFst R).hom (qcatCocommaArrow R).hom (by
      change (qcatCocommaFst R).hom ≫ 𝟙 A.obj = (qcatCocommaArrow R).hom ≫ (qcatArrowDom A).hom
      rw [Category.comp_id]; rfl)
  have hpbCocomma_comm : cocommaToCommaId ≫ (qcatCommaSnd (𝟙 A)).hom = (qcatCocommaSnd R).hom ≫ R.hom := by
    dsimp only [cocommaToCommaId, qcatCommaSnd, qcatCommaArrow]
    change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod A).hom = _
    rw [Limits.pullback.lift_snd]
    exact Limits.pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom)
  have hpbCocomma : IsPullback cocommaToCommaId (qcatCocommaSnd R).hom (qcatCommaSnd (𝟙 A)).hom R.hom := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hpbCocomma_comm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift (s.fst ≫ (qcatCommaArrow (𝟙 A)).hom) s.snd ?_, ?_, ?_, ?_⟩
    · simpa [qcatCommaSnd, Category.assoc] using s.condition
    · apply Limits.pullback.hom_ext
      · dsimp only [PullbackCone.mk_fst, cocommaToCommaId]
        rw [Category.assoc, Limits.pullback.lift_fst]
        dsimp only [qcatCocommaFst, qcatCocommaArrow]
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom A).hom = _
        rw [Limits.pullback.lift_fst, Category.assoc]
        have hcond := (Limits.pullback.condition
          (f := (𝟙 A : A ⟶ A).hom) (g := (qcatArrowDom A).hom)).symm
        change s.fst ≫ (Limits.pullback.snd (𝟙 A : A ⟶ A).hom (qcatArrowDom A).hom ≫
          (qcatArrowDom A).hom) = _
        rw [hcond]; simp
      · dsimp only [PullbackCone.mk_fst, cocommaToCommaId]
        rw [Category.assoc, Limits.pullback.lift_snd]
        exact Limits.pullback.lift_fst _ _ _
    · exact Limits.pullback.lift_snd _ _ _
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]
        have := congrArg (· ≫ (qcatCommaArrow (𝟙 A)).hom) hm1
        simpa [cocommaToCommaId, qcatCommaArrow, qcatCocommaArrow, Category.assoc] using this
      · rw [Limits.pullback.lift_snd]; exact hm2
  have huMap_eq_raw := isBicategoricalEquivalence_pullback_right_of_isofibration
    (IsPullback.of_hasPullback (qcatCommaSnd (L ≫ R)).hom R.hom).flip
    hpbCocomma.flip
    (qcatIsofibration_qcatCommaSnd (L ≫ R))
    (qcatIsofibration_qcatCommaSnd (𝟙 A))
    uComma.hom
    (congrArg (fun f ↦ f.hom) huComma_snd)
    huComma_eq
  let uMap : M ⟶ qcatCocomma R :=
    ObjectProperty.homMk
      (hpbCocomma.flip.lift (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom)
        (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ uComma.hom)
        (by
          rw [Category.assoc]
          have hs := congrArg (fun f ↦ f.hom) huComma_snd
          change _ = Limits.pullback.fst _ _ ≫ ((uComma ≫ qcatCommaSnd (𝟙 A)).hom)
          rw [hs]
          exact Limits.pullback.condition.symm))
  have huMap_eq : IsBicategoricalEquivalence uMap := huMap_eq_raw
  have huMap_fst : uMap ≫ qcatCocommaFst R =
      ObjectProperty.homMk (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫
        (qcatCommaFst (L ≫ R)).hom) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have h1 : uMap.hom ≫ cocommaToCommaId =
        Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ uComma.hom :=
      hpbCocomma.flip.lift_snd _ _ _
    have h2 := congrArg (· ≫ (qcatCommaFst (𝟙 A)).hom) h1
    have h3 : cocommaToCommaId ≫ (qcatCommaFst (𝟙 A)).hom = (qcatCocommaFst R).hom :=
      Limits.pullback.lift_fst _ _ _
    simp only [Category.assoc] at h2
    rw [h3] at h2
    change uMap.hom ≫ (qcatCocommaFst R).hom = _
    rw [h2]
    exact congrArg (Limits.pullback.fst _ _ ≫ ·) (congrArg (fun f ↦ f.hom) huComma_fst)
  have huMap_snd : uMap ≫ qcatCocommaSnd R =
      ObjectProperty.homMk (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hpbCocomma.flip.lift_fst _ _ _
  have huMap_arr : uMap ≫ qcatCocommaArrow R =
      ObjectProperty.homMk (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom) ≫
        (uComma ≫ qcatCommaArrow (𝟙 A)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have h1 : uMap.hom ≫ cocommaToCommaId =
        Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ uComma.hom :=
      hpbCocomma.flip.lift_snd _ _ _
    calc uMap.hom ≫ (qcatCocommaArrow R).hom
        = uMap.hom ≫ (cocommaToCommaId ≫ (qcatCommaArrow (𝟙 A)).hom) := by
          dsimp only [cocommaToCommaId, qcatCommaArrow]
          exact congrArg (uMap.hom ≫ ·) (Limits.pullback.lift_snd _ _ _).symm
      _ = (uMap.hom ≫ cocommaToCommaId) ≫ (qcatCommaArrow (𝟙 A)).hom := (Category.assoc _ _ _).symm
      _ = (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ uComma.hom) ≫
            (qcatCommaArrow (𝟙 A)).hom := congrArg (· ≫ (qcatCommaArrow (𝟙 A)).hom) h1
      _ = _ := Category.assoc _ _ _
  -- Step 3: Show `rMap ≫ uMap : qcatComma L ⟶ qcatCocomma R` is a bicategorical equivalence
  -- by constructing its counit-mate inverse `Ψ : qcatCocomma R ⟶ qcatComma L`.
  have hru_fst : (rMap ≫ uMap) ≫ qcatCocommaFst R = qcatCommaFst L := by
    rw [Category.assoc, huMap_fst]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (Limits.pullback.lift rFst.hom _ _ ≫ Limits.pullback.fst _ _) ≫ _ = _
    rw [Limits.pullback.lift_fst]; exact Limits.pullback.lift_fst _ _ _
  have hru_snd : (rMap ≫ uMap) ≫ qcatCocommaSnd R = qcatCommaSnd L := by
    rw [Category.assoc, huMap_snd]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.lift_snd _ _ _
  have hru_arr : (rMap ≫ uMap) ≫ qcatCocommaArrow R = rFst ≫ (uComma ≫ qcatCommaArrow (𝟙 A)) := by
    rw [Category.assoc, huMap_arr]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change rMap.hom ≫ Limits.pullback.fst _ _ ≫ (uComma ≫ qcatCommaArrow (𝟙 A)).hom = _
    rw [← Category.assoc]
    change (Limits.pullback.lift rFst.hom _ _ ≫ Limits.pullback.fst _ _) ≫ _ = _
    rw [Limits.pullback.lift_fst]; rfl
  have hRcod : qcatCocommaArrow R ≫ qcatArrowCod A = qcatCocommaSnd R ≫ R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom)
  have hru_eq : IsBicategoricalEquivalence (rMap ≫ uMap) := by
    have hLdom : qcatCommaArrow L ≫ qcatArrowDom B = qcatCommaFst L ≫ L := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact (Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)).symm
    have hrFst_fst : rFst ≫ qcatCommaFst (L ≫ R) = qcatCommaFst L := by
      apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_fst _ _ _
    have hrFst_arr : rFst ≫ qcatCommaArrow (L ≫ R) = qcatCommaArrow L ≫ qcatArrowMap R := by
      apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_snd _ _ _
    have hru_arr_dom : ((rMap ≫ uMap) ≫ qcatCocommaArrow R) ≫ qcatArrowDom A = qcatCommaFst L := by
      exact hru_fst
    have hru_arr_cod : ((rMap ≫ uMap) ≫ qcatCocommaArrow R) ≫ qcatArrowCod A =
        qcatCommaSnd L ≫ R := by
      rw [Category.assoc, hRcod, ← Category.assoc, hru_snd]
    have hru_cell : twoCellOfQCatArrow ((rMap ≫ uMap) ≫ qcatCocommaArrow R) =
        eqToHom hru_arr_dom ≫ (qcatCommaFst L ◁ adj.unit) ≫
        eqToHom (by rw [← Category.assoc, ← hLdom]) ≫
        (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ≫
        eqToHom hru_arr_cod.symm := by
      rw [twoCellOfQCatArrow_eq_of_eq hru_arr,
        twoCellOfQCatArrow_comp_left rFst (uComma ≫ qcatCommaArrow (𝟙 A)), huComma_cell]
      have hrFst_arr_cell : rFst ◁ twoCellOfQCatArrow (qcatCommaArrow (L ≫ R)) =
          (α_ rFst (qcatCommaArrow (L ≫ R)) (qcatArrowDom A)).inv ≫
          twoCellOfQCatArrow (rFst ≫ qcatCommaArrow (L ≫ R)) ≫
          (α_ rFst (qcatCommaArrow (L ≫ R)) (qcatArrowCod A)).hom := by
        rw [twoCellOfQCatArrow_comp_left]; simp [Category.assoc]
      simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict, hrFst_arr_cell,
        twoCellOfQCatArrow_eq_of_eq hrFst_arr, asIso_hom,
        Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rw [twoCellOfQCatArrow_qcatArrowMap (qcatCommaArrow L) R]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      have h1 : rFst ◁ (qcatCommaFst (L ≫ R) ◁ adj.unit) =
          eqToHom (by rw [← Category.assoc, hrFst_fst]) ≫ (qcatCommaFst L ◁ adj.unit) ≫
            eqToHom (by rw [← hrFst_fst, Category.assoc]) := by
        have ha := (Bicategory.associator_naturality_right rFst (qcatCommaFst (L ≫ R)) adj.unit).symm
        simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at ha
        calc rFst ◁ (qcatCommaFst (L ≫ R) ◁ adj.unit)
            = eqToHom (Category.assoc rFst (qcatCommaFst (L ≫ R)) (𝟙 A)).symm ≫
                (eqToHom (Category.assoc rFst (qcatCommaFst (L ≫ R)) (𝟙 A)) ≫
                  rFst ◁ (qcatCommaFst (L ≫ R) ◁ adj.unit)) := by
              simp only [eqToHom_refl, Category.id_comp]
          _ = eqToHom (Category.assoc rFst (qcatCommaFst (L ≫ R)) (𝟙 A)).symm ≫
                ((rFst ≫ qcatCommaFst (L ≫ R)) ◁ adj.unit ≫
                  eqToHom (Category.assoc rFst (qcatCommaFst (L ≫ R)) (L ≫ R))) := by rw [ha]
          _ = _ := by
              rw [whiskerLeft_eq_of_eq hrFst_fst adj.unit]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rw [h1]; simp only [Category.assoc, eqToHom_trans_assoc]
    exact qcatComma_to_qcatCocomma_isBicategoricalEquivalence_of_cell adj (rMap ≫ uMap)
      hru_fst hru_snd hLdom hRcod hru_arr_dom hru_arr_cod hru_cell
  exact IsBicategoricalEquivalence.of_comp_right huMap_eq hru_eq

private lemma endpointVertex_comp_hom {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    endpointVertex X x ≫ f = endpointVertex Y (f.app (op ⦋0⦌) x) := by
  ext Δ t
  exact NatTrans.naturality_apply f (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x

/-- If `L ⊣ functorQCatRestriction j Q` with `𝟙 Fun(K', Q) ≅ L ≫ functorQCatRestriction j Q`,
then for every diagram `bV : Fun(K', Q)_0`, the fat under-slice restriction
`fatUnderRestriction Q j (L bV)` is a bicategorical equivalence. -/
theorem fatUnderRestriction_isBicategoricalEquivalence_of_leftAdjoint_unitIso
    (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K)
    {L : functorQCat K' Q (canonicalFunctorQuasicategory K' Q) ⟶
      functorQCat K Q (canonicalFunctorQuasicategory K Q)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction j Q))
    (eUnit : 𝟙 (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)) ≅
      L ≫ functorQCatRestriction j Q)
    (bV : (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj _⦋0⦌) :
    IsBicategoricalEquivalence (fatUnderRestriction Q j (L.hom.app (op ⦋0⦌) bV)) := by
  let A := functorQCat K' Q (canonicalFunctorQuasicategory K' Q)
  let B := functorQCat K Q (canonicalFunctorQuasicategory K Q)
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory B.obj := B.property
  let R : B ⟶ A := functorQCatRestriction j Q
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let M : SSet.QCat.{u} :=
    ⟨Limits.pullback (qcatCommaSnd (L ≫ R)).hom R.hom, by
      have hfst : SSet.InnerFibration
          (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom) :=
        (qcatIsofibration_of_isPullback
          (IsPullback.of_hasPullback (qcatCommaSnd (L ≫ R)).hom R.hom).flip
          (qcatIsofibration_qcatCommaSnd (L ≫ R))).innerFibration
      exact SSet.quasicategory_of_innerFibration
        (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom)⟩
  let rFst : qcatComma L ⟶ qcatComma (L ≫ R) :=
    ObjectProperty.homMk
      (Limits.pullback.lift (qcatCommaFst L).hom (qcatCommaArrow L ≫ qcatArrowMap R).hom
        (by
          have h1 : (qcatCommaArrow L ≫ qcatArrowMap R) ≫ qcatArrowDom A =
              (qcatCommaArrow L ≫ qcatArrowDom B) ≫ R := by
            rw [Category.assoc, qcatArrowMap_comp_dom, ← Category.assoc]
          have h2 : qcatCommaArrow L ≫ qcatArrowDom B = qcatCommaFst L ≫ L := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            exact (Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)).symm
          have h3 : (qcatCommaArrow L ≫ qcatArrowMap R) ≫ qcatArrowDom A =
              qcatCommaFst L ≫ (L ≫ R) := by
            rw [h1, h2, Category.assoc]
          exact (congrArg (fun f ↦ f.hom) h3).symm))
  let rMap : qcatComma L ⟶ M :=
    ObjectProperty.homMk
      (Limits.pullback.lift rFst.hom (qcatCommaSnd L).hom
        (by
          have h1 : rFst ≫ qcatCommaArrow (L ≫ R) = qcatCommaArrow L ≫ qcatArrowMap R := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            exact Limits.pullback.lift_snd _ _ _
          have h2 : rFst ≫ qcatCommaSnd (L ≫ R) = qcatCommaSnd L ≫ R := by
            dsimp only [qcatCommaSnd]
            rw [← Category.assoc, h1, Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc]
          exact congrArg (fun f ↦ f.hom) h2))
  have hrMap_eq : IsBicategoricalEquivalence rMap :=
    qcatComma_to_commaCompPullback_isBicategoricalEquivalence adj eUnit
  let g : Q.obj ⟶ A.obj ⊗ B.obj :=
    CartesianMonoidalCategory.lift
      (SSet.stdSimplex.isTerminalObj₀.from Q.obj ≫ endpointVertex A.obj bV)
      cK.hom
  let p₁ : (qcatComma L).obj ⟶ A.obj ⊗ B.obj :=
    CartesianMonoidalCategory.lift (qcatCommaFst L).hom (qcatCommaSnd L).hom
  let p₂ : M.obj ⟶ A.obj ⊗ B.obj :=
    CartesianMonoidalCategory.lift
      (Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫ (qcatCommaFst (L ≫ R)).hom)
      (Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom)
  have hrp : rMap.hom ≫ p₂ = p₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [p₁, p₂, Category.assoc, CartesianMonoidalCategory.lift_fst]
      rw [← Category.assoc]
      change (Limits.pullback.lift rFst.hom _ _ ≫ Limits.pullback.fst _ _) ≫ _ = _
      rw [Limits.pullback.lift_fst]
      exact Limits.pullback.lift_fst _ _ _
    · simp only [p₁, p₂, Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact Limits.pullback.lift_snd _ _ _
  have hconst_L : endpointVertex A.obj bV ≫ L.hom = endpointVertex B.obj (L.hom.app (op ⦋0⦌) bV) :=
    endpointVertex_comp_hom L.hom bV
  have hconst_LR : endpointVertex A.obj bV ≫ (L ≫ R).hom =
      endpointVertex A.obj (R.hom.app (op ⦋0⦌) (L.hom.app (op ⦋0⦌) bV)) :=
    endpointVertex_comp_hom (L ≫ R).hom bV
  let LbV : B.obj _⦋0⦌ := L.hom.app (op ⦋0⦌) bV
  let RLbV : A.obj _⦋0⦌ := R.hom.app (op ⦋0⦌) LbV
  have : SSet.Quasicategory (qcatComma L).obj := (qcatComma L).property
  have : SSet.Quasicategory M.obj := M.property
  have : SSet.Quasicategory (fatUnderSlice Q K LbV).obj := (fatUnderSlice Q K LbV).property
  have : SSet.Quasicategory (fatUnderSlice Q K' RLbV).obj := (fatUnderSlice Q K' RLbV).property
  let φ₁ : (fatUnderSlice Q K LbV).obj ⟶ (qcatComma L).obj :=
    Limits.pullback.lift
      (Limits.pullback.fst (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
        endpointVertex A.obj bV)
      (Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
        (qcatCocommaArrow cK).hom)
      (by
        rw [Category.assoc, hconst_L, Category.assoc]
        exact Limits.pullback.condition (f := endpointVertex B.obj LbV) (g := (qcatCocommaFst cK).hom))
  have hpb₁_comm : (fatUnderSliceProj Q K LbV).hom ≫ g = φ₁ ≫ p₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [g, p₁, Category.assoc, CartesianMonoidalCategory.lift_fst]
      calc (fatUnderSliceProj Q K LbV).hom ≫
            SSet.stdSimplex.isTerminalObj₀.from Q.obj ≫ endpointVertex A.obj bV
          = ((fatUnderSliceProj Q K LbV).hom ≫
              SSet.stdSimplex.isTerminalObj₀.from Q.obj) ≫ endpointVertex A.obj bV :=
            (Category.assoc _ _ _).symm
        _ = (Limits.pullback.fst (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom) ≫
              endpointVertex A.obj bV :=
            congrArg (· ≫ endpointVertex A.obj bV) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        _ = φ₁ ≫ (qcatCommaFst L).hom := (Limits.pullback.lift_fst _ _ _).symm
    · simp only [g, p₁, Category.assoc, CartesianMonoidalCategory.lift_snd]
      calc (fatUnderSliceProj Q K LbV).hom ≫ cK.hom
          = Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
              ((qcatCocommaSnd cK).hom ≫ cK.hom) := Category.assoc _ _ _
        _ = Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
              ((qcatCocommaArrow cK).hom ≫ (qcatArrowCod B).hom) :=
            congrArg (Limits.pullback.snd _ _ ≫ ·)
              (Limits.pullback.condition (f := (qcatArrowCod B).hom) (g := cK.hom)).symm
        _ = (Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
              (qcatCocommaArrow cK).hom) ≫ (qcatArrowCod B).hom := (Category.assoc _ _ _).symm
        _ = (φ₁ ≫ (qcatCommaArrow L).hom) ≫ (qcatArrowCod B).hom :=
            congrArg (· ≫ (qcatArrowCod B).hom) (Limits.pullback.lift_snd _ _ _).symm
        _ = φ₁ ≫ (qcatCommaSnd L).hom := Category.assoc _ _ _
  have hpb₁ : IsPullback (fatUnderSliceProj Q K LbV).hom φ₁ g p₁ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hpb₁_comm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift
        (SSet.stdSimplex.isTerminalObj₀.from s.pt)
        (Limits.pullback.lift (s.snd ≫ (qcatCommaArrow L).hom) s.fst (by
          have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj B.obj) s.condition
          simpa [g, p₁, qcatCommaSnd, Category.assoc] using h2.symm))
        ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj B.obj) s.condition
      simp only [g, p₁, Category.assoc, CartesianMonoidalCategory.lift_fst] at h1
      dsimp only [qcatCocommaFst, qcatCocommaArrow]
      change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom B).hom
      rw [Limits.pullback.lift_fst, Category.assoc]
      have hcond := (Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)).symm
      change _ = s.snd ≫ (Limits.pullback.snd L.hom (qcatArrowDom B).hom ≫ (qcatArrowDom B).hom)
      rw [hcond, ← Category.assoc]
      change _ = (s.snd ≫ (qcatCommaFst L).hom) ≫ L.hom
      rw [← h1, Category.assoc, Category.assoc, hconst_L, ← Category.assoc]
      exact congrArg (· ≫ endpointVertex B.obj LbV) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · dsimp only [PullbackCone.mk_fst, fatUnderSliceProj]
      calc Limits.pullback.lift _ _ _ ≫
            (Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
              (qcatCocommaSnd cK).hom)
          = (Limits.pullback.lift _ _ _ ≫
              Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom) ≫
              (qcatCocommaSnd cK).hom := (Category.assoc _ _ _).symm
        _ = Limits.pullback.lift _ s.fst _ ≫ (qcatCocommaSnd cK).hom :=
            congrArg (· ≫ (qcatCocommaSnd cK).hom) (Limits.pullback.lift_snd _ _ _)
        _ = s.fst := Limits.pullback.lift_snd _ _ _
    · dsimp only [PullbackCone.mk_snd, φ₁]
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc]
        calc Limits.pullback.lift _ _ _ ≫ (φ₁ ≫ (qcatCommaFst L).hom)
            = Limits.pullback.lift _ _ _ ≫
                (Limits.pullback.fst (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
                  endpointVertex A.obj bV) :=
              congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_fst _ _ _)
          _ = (Limits.pullback.lift _ _ _ ≫
                Limits.pullback.fst (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom) ≫
                endpointVertex A.obj bV := (Category.assoc _ _ _).symm
          _ = SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex A.obj bV :=
              congrArg (· ≫ endpointVertex A.obj bV) (Limits.pullback.lift_fst _ _ _)
          _ = s.snd ≫ (qcatCommaFst L).hom := by
              have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj B.obj) s.condition
              simp only [g, p₁, Category.assoc, CartesianMonoidalCategory.lift_fst] at h1
              rw [← h1, ← Category.assoc]
              exact congrArg (· ≫ endpointVertex A.obj bV) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · simp only [Category.assoc]
        calc Limits.pullback.lift _ _ _ ≫ (φ₁ ≫ (qcatCommaArrow L).hom)
            = Limits.pullback.lift _ _ _ ≫
                (Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
                  (qcatCocommaArrow cK).hom) :=
              congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_snd _ _ _)
          _ = (Limits.pullback.lift _ _ _ ≫
                Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom) ≫
                (qcatCocommaArrow cK).hom := (Category.assoc _ _ _).symm
          _ = Limits.pullback.lift _ s.fst _ ≫ (qcatCocommaArrow cK).hom :=
              congrArg (· ≫ (qcatCocommaArrow cK).hom) (Limits.pullback.lift_snd _ _ _)
          _ = s.snd ≫ (qcatCommaArrow L).hom := Limits.pullback.lift_fst _ _ _
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Limits.pullback.lift_snd]
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          have := congrArg (· ≫ (qcatCommaArrow L).hom) hm2
          simpa [φ₁, qcatCommaArrow, qcatCocommaArrow, Category.assoc] using this
        · rw [Limits.pullback.lift_snd]; exact hm1
  let φ₂Fst : (fatUnderSlice Q K' RLbV).obj ⟶ (qcatComma (L ≫ R)).obj :=
    Limits.pullback.lift
      (Limits.pullback.fst (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom ≫
        endpointVertex A.obj bV)
      (Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom ≫
        (qcatCocommaArrow cK').hom)
      (by
        rw [Category.assoc, hconst_LR, Category.assoc]
        exact Limits.pullback.condition (f := endpointVertex A.obj RLbV) (g := (qcatCocommaFst cK').hom))
  let φ₂ : (fatUnderSlice Q K' RLbV).obj ⟶ M.obj :=
    Limits.pullback.lift φ₂Fst ((fatUnderSliceProj Q K' RLbV).hom ≫ cK.hom)
      (by
        dsimp only [φ₂Fst, qcatCommaSnd, qcatCommaArrow, fatUnderSliceProj]
        change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod A).hom = _
        rw [Limits.pullback.lift_snd, Category.assoc]
        have hcR : cK.hom ≫ R.hom = cK'.hom :=
          congrArg (fun f ↦ f.hom) (constantDiagram_comp_restriction j Q)
        change _ = (Limits.pullback.snd _ _ ≫ (qcatCocommaSnd cK').hom) ≫ (cK.hom ≫ R.hom)
        rw [hcR, Category.assoc]
        exact congrArg (Limits.pullback.snd _ _ ≫ ·)
          (Limits.pullback.condition (f := (qcatArrowCod A).hom) (g := cK'.hom)))
  have hpb₂_comm : (fatUnderSliceProj Q K' RLbV).hom ≫ g = φ₂ ≫ p₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [g, p₂, Category.assoc, CartesianMonoidalCategory.lift_fst]
      dsimp only [φ₂, φ₂Fst, qcatCommaFst]
      rw [← Category.assoc (Limits.pullback.lift _ _ _), Limits.pullback.lift_fst]
      change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _)
      rw [Limits.pullback.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ endpointVertex A.obj bV) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [g, p₂, Category.assoc, CartesianMonoidalCategory.lift_snd]
      dsimp only [φ₂]; exact (Limits.pullback.lift_snd _ _ _).symm
  have hpb₂ : IsPullback (fatUnderSliceProj Q K' RLbV).hom φ₂ g p₂ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hpb₂_comm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift
        (SSet.stdSimplex.isTerminalObj₀.from s.pt)
        (Limits.pullback.lift
          (s.snd ≫ Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom ≫
            (qcatCommaArrow (L ≫ R)).hom)
          s.fst
          (by
            have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj B.obj) s.condition
            simp only [g, p₂, Category.assoc, CartesianMonoidalCategory.lift_snd] at h2
            have hcR : cK.hom ≫ R.hom = cK'.hom :=
              congrArg (fun f ↦ f.hom) (constantDiagram_comp_restriction j Q)
            rw [← hcR, ← Category.assoc s.fst, h2, Category.assoc]
            change (s.snd ≫ Limits.pullback.fst _ _ ≫ (qcatCommaSnd (L ≫ R)).hom) =
              s.snd ≫ Limits.pullback.snd _ _ ≫ R.hom
            exact congrArg (s.snd ≫ ·)
              (Limits.pullback.condition (f := (qcatCommaSnd (L ≫ R)).hom) (g := R.hom))))
        ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj B.obj) s.condition
      simp only [g, p₂, Category.assoc, CartesianMonoidalCategory.lift_fst] at h1
      dsimp only [qcatCocommaFst, qcatCocommaArrow]
      change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom A).hom
      rw [Limits.pullback.lift_fst, Category.assoc, Category.assoc]
      have hcond := (Limits.pullback.condition (f := (L ≫ R).hom) (g := (qcatArrowDom A).hom)).symm
      change _ = s.snd ≫ Limits.pullback.fst _ _ ≫
        (Limits.pullback.snd (L ≫ R).hom (qcatArrowDom A).hom ≫ (qcatArrowDom A).hom)
      rw [hcond, ← Category.assoc (Limits.pullback.fst _ _), ← Category.assoc s.snd]
      change _ = (s.snd ≫ Limits.pullback.fst _ _ ≫ (qcatCommaFst (L ≫ R)).hom) ≫ (L ≫ R).hom
      rw [← h1, Category.assoc, Category.assoc, hconst_LR, ← Category.assoc]
      exact congrArg (· ≫ endpointVertex A.obj RLbV) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · dsimp only [PullbackCone.mk_fst, fatUnderSliceProj]
      calc Limits.pullback.lift _ _ _ ≫
            (Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom ≫
              (qcatCocommaSnd cK').hom)
          = (Limits.pullback.lift _ _ _ ≫
              Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom) ≫
              (qcatCocommaSnd cK').hom := (Category.assoc _ _ _).symm
        _ = Limits.pullback.lift _ s.fst _ ≫ (qcatCocommaSnd cK').hom :=
            congrArg (· ≫ (qcatCocommaSnd cK').hom) (Limits.pullback.lift_snd _ _ _)
        _ = s.fst := Limits.pullback.lift_snd _ _ _
    · dsimp only [PullbackCone.mk_snd, φ₂]
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc]
        calc Limits.pullback.lift _ _ _ ≫
              (Limits.pullback.lift φ₂Fst ((fatUnderSliceProj Q K' RLbV).hom ≫ cK.hom) _ ≫
                Limits.pullback.fst _ _)
            = Limits.pullback.lift _ _ _ ≫ φ₂Fst :=
              congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_fst _ _ _)
          _ = s.snd ≫ Limits.pullback.fst _ _ := by
              apply Limits.pullback.hom_ext
              · simp only [φ₂Fst, Category.assoc]
                calc Limits.pullback.lift _ _ _ ≫
                      (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _)
                    = Limits.pullback.lift _ _ _ ≫
                        (SSet.stdSimplex.isTerminalObj₀.from _ ≫ endpointVertex A.obj bV) :=
                      congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_fst _ _ _)
                  _ = s.snd ≫ Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _ := by
                      have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst A.obj B.obj) s.condition
                      simp only [g, p₂, Category.assoc, CartesianMonoidalCategory.lift_fst] at h1
                      change _ = s.snd ≫ Limits.pullback.fst _ _ ≫ (qcatCommaFst (L ≫ R)).hom
                      refine Eq.trans ?_ h1
                      calc _ = (_ ≫ _) ≫ endpointVertex A.obj bV := (Category.assoc _ _ _).symm
                        _ = (s.fst ≫ SSet.stdSimplex.isTerminalObj₀.from Q.obj) ≫ endpointVertex A.obj bV :=
                          congrArg (· ≫ endpointVertex A.obj bV) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
                        _ = _ := Category.assoc _ _ _
              · simp only [φ₂Fst, Category.assoc]
                calc Limits.pullback.lift _ _ _ ≫
                      (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _)
                    = Limits.pullback.lift _ _ _ ≫
                        (Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom ≫
                          (qcatCocommaArrow cK').hom) :=
                      congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_snd _ _ _)
                  _ = (Limits.pullback.lift _ _ _ ≫
                        Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom) ≫
                        (qcatCocommaArrow cK').hom := (Category.assoc _ _ _).symm
                  _ = Limits.pullback.lift _ s.fst _ ≫ (qcatCocommaArrow cK').hom :=
                      congrArg (· ≫ (qcatCocommaArrow cK').hom) (Limits.pullback.lift_snd _ _ _)
                  _ = s.snd ≫ Limits.pullback.fst _ _ ≫ (qcatCommaArrow (L ≫ R)).hom :=
                      Limits.pullback.lift_fst _ _ _
      · simp only [Category.assoc]
        change Limits.pullback.lift _ _ _ ≫
          (Limits.pullback.lift φ₂Fst ((fatUnderSliceProj Q K' RLbV).hom ≫ cK.hom) _ ≫
            Limits.pullback.snd _ _) = _
        have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd A.obj B.obj) s.condition
        simp only [g, p₂, Category.assoc, CartesianMonoidalCategory.lift_snd] at h2
        calc Limits.pullback.lift _ _ _ ≫
              (Limits.pullback.lift φ₂Fst ((fatUnderSliceProj Q K' RLbV).hom ≫ cK.hom) _ ≫
                Limits.pullback.snd _ _)
            = (Limits.pullback.lift _ _ _ ≫ (fatUnderSliceProj Q K' RLbV).hom) ≫ cK.hom := by
              rw [Limits.pullback.lift_snd, ← Category.assoc]
          _ = s.fst ≫ cK.hom := by
              refine congrArg (· ≫ cK.hom) ?_
              calc Limits.pullback.lift _ _ _ ≫
                    (Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom ≫
                      (qcatCocommaSnd cK').hom)
                  = (Limits.pullback.lift _ _ _ ≫
                      Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom) ≫
                      (qcatCocommaSnd cK').hom := (Category.assoc _ _ _).symm
                _ = Limits.pullback.lift _ s.fst _ ≫ (qcatCocommaSnd cK').hom :=
                    congrArg (· ≫ (qcatCocommaSnd cK').hom) (Limits.pullback.lift_snd _ _ _)
                _ = s.fst := Limits.pullback.lift_snd _ _ _
          _ = s.snd ≫ Limits.pullback.snd _ _ := h2
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Limits.pullback.lift_snd]
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          have := congrArg (· ≫ Limits.pullback.fst _ _ ≫ (qcatCommaArrow (L ≫ R)).hom) hm2
          simpa [φ₂, φ₂Fst, qcatCommaArrow, qcatCocommaArrow, Category.assoc] using this
        · rw [Limits.pullback.lift_snd]; exact hm1
  have hres_raw := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpb₁ hpb₂
    (qcatIsofibration_qcatCommaEndpoints L)
    (qcatIsofibration_commaCompPullbackEndpoints L R)
    rMap.hom hrp hrMap_eq
  have hEq : (ObjectProperty.homMk
      (hpb₂.lift (fatUnderSliceProj Q K LbV).hom (φ₁ ≫ rMap.hom)
        (by rw [Category.assoc, hrp, hpb₁.w])) :
      fatUnderSlice Q K LbV ⟶ fatUnderSlice Q K' RLbV) =
      fatUnderRestriction Q j LbV := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hpb₂.hom_ext
    · change hpb₂.lift _ _ _ ≫ (fatUnderSliceProj Q K' RLbV).hom = _
      rw [hpb₂.lift_fst]
      exact (congrArg (fun f ↦ f.hom) (fatUnderRestriction_comp_proj Q j _)).symm
    · change hpb₂.lift _ _ _ ≫ φ₂ = _
      rw [hpb₂.lift_snd]
      have hφ₁_fst : φ₁ ≫ (qcatCommaFst L).hom =
          Limits.pullback.fst (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
            endpointVertex A.obj bV := Limits.pullback.lift_fst _ _ _
      have hφ₁_arr : φ₁ ≫ (qcatCommaArrow L).hom =
          Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
            (qcatCocommaArrow cK).hom := Limits.pullback.lift_snd _ _ _
      have hφ₂_fst : φ₂ ≫ Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom = φ₂Fst :=
        Limits.pullback.lift_fst _ _ _
      have hφ₂_snd : φ₂ ≫ Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom =
          (fatUnderSliceProj Q K' RLbV).hom ≫ cK.hom := Limits.pullback.lift_snd _ _ _
      have hφ₂Fst_fst : φ₂Fst ≫ (qcatCommaFst (L ≫ R)).hom =
          Limits.pullback.fst (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom ≫
            endpointVertex A.obj bV := Limits.pullback.lift_fst _ _ _
      have hφ₂Fst_arr : φ₂Fst ≫ (qcatCommaArrow (L ≫ R)).hom =
          Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom ≫
            (qcatCocommaArrow cK').hom := Limits.pullback.lift_snd _ _ _
      have hrMap_fst : rMap.hom ≫ Limits.pullback.fst (qcatCommaSnd (L ≫ R)).hom R.hom = rFst.hom :=
        Limits.pullback.lift_fst _ _ _
      have hrMap_snd : rMap.hom ≫ Limits.pullback.snd (qcatCommaSnd (L ≫ R)).hom R.hom =
          (qcatCommaSnd L).hom := Limits.pullback.lift_snd _ _ _
      have hrFst_fst : rFst.hom ≫ (qcatCommaFst (L ≫ R)).hom = (qcatCommaFst L).hom :=
        Limits.pullback.lift_fst _ _ _
      have hrFst_arr : rFst.hom ≫ (qcatCommaArrow (L ≫ R)).hom =
          (qcatCommaArrow L).hom ≫ (qcatArrowMap R).hom := Limits.pullback.lift_snd _ _ _
      apply Limits.pullback.hom_ext
      · apply Limits.pullback.hom_ext
        · change (φ₁ ≫ rMap.hom) ≫ Limits.pullback.fst _ _ ≫ (qcatCommaFst (L ≫ R)).hom =
            (fatUnderRestriction Q j LbV).hom ≫ φ₂ ≫ Limits.pullback.fst _ _ ≫ (qcatCommaFst (L ≫ R)).hom
          rw [Category.assoc φ₁, ← Category.assoc rMap.hom, hrMap_fst, hrFst_fst, hφ₁_fst,
            ← Category.assoc φ₂, hφ₂_fst, hφ₂Fst_fst, ← Category.assoc]
          exact congrArg (· ≫ endpointVertex A.obj bV) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        · change (φ₁ ≫ rMap.hom) ≫ Limits.pullback.fst _ _ ≫ (qcatCommaArrow (L ≫ R)).hom =
            (fatUnderRestriction Q j LbV).hom ≫ φ₂ ≫ Limits.pullback.fst _ _ ≫ (qcatCommaArrow (L ≫ R)).hom
          rw [Category.assoc φ₁, ← Category.assoc rMap.hom, hrMap_fst, hrFst_arr, ← Category.assoc, hφ₁_arr,
            ← Category.assoc φ₂, hφ₂_fst, hφ₂Fst_arr, ← Category.assoc]
          have hres_snd : (fatUnderRestriction Q j LbV).hom ≫
              Limits.pullback.snd (endpointVertex A.obj RLbV) (qcatCocommaFst cK').hom =
              Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫
                (qcatCocommaConstantRes Q j).hom := Limits.pullback.lift_snd _ _ _
          have hcoc_arr : (qcatCocommaConstantRes Q j).hom ≫ (qcatCocommaArrow cK').hom =
              (qcatCocommaArrow cK).hom ≫ (qcatArrowMap R).hom := Limits.pullback.lift_fst _ _ _
          rw [hres_snd, Category.assoc _ (qcatCocommaConstantRes Q j).hom, hcoc_arr, Category.assoc]
      · rw [Category.assoc, hrMap_snd, Category.assoc, hφ₂_snd,
          ← Category.assoc (fatUnderRestriction Q j LbV).hom]
        change φ₁ ≫ (qcatCommaArrow L).hom ≫ (qcatArrowCod B).hom =
          (fatUnderRestriction Q j LbV ≫ fatUnderSliceProj Q K' RLbV).hom ≫ cK.hom
        rw [← Category.assoc, hφ₁_arr, Category.assoc,
          congrArg (fun f ↦ f.hom) (fatUnderRestriction_comp_proj Q j LbV)]
        exact congrArg (Limits.pullback.snd (endpointVertex B.obj LbV) (qcatCocommaFst cK).hom ≫ ·)
          (Limits.pullback.condition (f := (qcatArrowCod B).hom) (g := cK.hom))
  exact Eq.mp (congrArg IsBicategoricalEquivalence hEq) hres_raw

private lemma isBicategoricalEquivalence_eqToHom {X Y : SSet.QCat.{u}} (h : X = Y) :
    IsBicategoricalEquivalence (eqToHom h) := by
  subst h; exact isBicategoricalEquivalence_id X

private lemma isBicategoricalEquivalence_of_comp_left
    {X Y Z : SSet.QCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsBicategoricalEquivalence f) (hfg : IsBicategoricalEquivalence (f ≫ g)) :
    IsBicategoricalEquivalence g := by
  obtain ⟨e, rfl⟩ := hf
  have hinv : IsBicategoricalEquivalence e.inv :=
    isBicategoricalEquivalence_of_twoIsos e.inv e.hom e.counit.symm e.unit.symm
  have hcomp : IsBicategoricalEquivalence (e.inv ≫ e.hom ≫ g) := hinv.comp hfg
  have h2 : e.inv ≫ e.hom ≫ g ≅ g :=
    (Bicategory.associator e.inv e.hom g).symm ≪≫
      Bicategory.whiskerRightIso e.counit g ≪≫ Bicategory.leftUnitor g
  exact isBicategoricalEquivalence_of_twoIso h2 hcomp

private lemma isBicategoricalEquivalence_of_comp_right
    {X Y Z : SSet.QCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsBicategoricalEquivalence g) (hfg : IsBicategoricalEquivalence (f ≫ g)) :
    IsBicategoricalEquivalence f := by
  obtain ⟨e, rfl⟩ := hg
  have hinv : IsBicategoricalEquivalence e.inv :=
    isBicategoricalEquivalence_of_twoIsos e.inv e.hom e.counit.symm e.unit.symm
  have hcomp : IsBicategoricalEquivalence ((f ≫ e.hom) ≫ e.inv) := hfg.comp hinv
  have h2 : (f ≫ e.hom) ≫ e.inv ≅ f :=
    Bicategory.associator f e.hom e.inv ≪≫
      Bicategory.whiskerLeftIso f e.unit.symm ≪≫ Bicategory.rightUnitor f
  exact isBicategoricalEquivalence_of_twoIso h2 hcomp

theorem qcatIsofibration_qcatCommaFst {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    QCatIsofibration (qcatCommaFst L).hom := by
  have hfac : (qcatCommaFst L).hom =
      CartesianMonoidalCategory.lift (qcatCommaFst L).hom (qcatCommaSnd L).hom ≫
        CartesianMonoidalCategory.fst A.obj B.obj := by
    simp
  rw [hfac]
  refine qcatIsofibration_comp (qcatIsofibration_qcatCommaEndpoints L) ?_
  have hpb : IsPullback (CartesianMonoidalCategory.fst A.obj B.obj)
      (CartesianMonoidalCategory.snd A.obj B.obj)
      (CartesianMonoidalCategory.toUnit A.obj)
      (CartesianMonoidalCategory.toUnit B.obj) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ (CartesianMonoidalCategory.toUnit_unique _ _)) fun s ↦ ?_)
    refine ⟨CartesianMonoidalCategory.lift s.fst s.snd, by simp, by simp, ?_⟩
    intro m hm1 hm2
    dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
    apply CartesianMonoidalCategory.hom_ext <;> simp [hm1, hm2]
  exact qcatIsofibration_of_isPullback hpb (qcatIsofibration_toUnit B)

/-- When `adj : L ⊣ R` has strict counit `adj.counit = eqToHom hRL` (`R ≫ L = 𝟙 B`),
the direct arrow-mapping functor `qcatCocomma R ⟶ qcatComma L` sending `(f ⟶ R q)` to
`(L f ⟶ L (R q) = q)` is a bicategorical equivalence. -/
private theorem qcatCocomma_to_qcatComma_isBicategoricalEquivalence_of_counitEq
    {A B : SSet.QCat.{u}} (L : A ⟶ B) (R : B ⟶ A)
    (adj : Bicategory.Adjunction L R)
    (hRL : R ≫ L = 𝟙 B)
    (hcounit : adj.counit = eqToHom hRL) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (Limits.pullback.lift (qcatCocommaFst R).hom
          ((qcatCocommaArrow R ≫ qcatArrowMap L).hom)
          (by
            have h : (qcatCocommaArrow R ≫ qcatArrowMap L) ≫ qcatArrowDom B =
                qcatCocommaFst R ≫ L := by
              rw [Category.assoc, qcatArrowMap_comp_dom]; rfl
            exact (congrArg (fun f ↦ f.hom) h).symm)) :
        qcatCocomma R ⟶ qcatComma L) := by
  have hLdom : qcatCommaArrow L ≫ qcatArrowDom B = qcatCommaFst L ≫ L := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (Limits.pullback.condition (f := L.hom) (g := (qcatArrowDom B).hom)).symm
  have hRcod : qcatCocommaArrow R ≫ qcatArrowCod A = qcatCocommaSnd R ≫ R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom)
  let Ψ₀ : qcatCocomma R ⟶ qcatComma L :=
    ObjectProperty.homMk
      (Limits.pullback.lift (qcatCocommaFst R).hom
        ((qcatCocommaArrow R ≫ qcatArrowMap L).hom)
        (by
          have h : (qcatCocommaArrow R ≫ qcatArrowMap L) ≫ qcatArrowDom B =
              qcatCocommaFst R ≫ L := by
            rw [Category.assoc, qcatArrowMap_comp_dom]; rfl
          exact (congrArg (fun f ↦ f.hom) h).symm))
  have hΨ₀_fst : Ψ₀ ≫ qcatCommaFst L = qcatCocommaFst R := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_fst _ _ _
  have hΨ₀_arr : Ψ₀ ≫ qcatCommaArrow L = qcatCocommaArrow R ≫ qcatArrowMap L := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_snd _ _ _
  have hΨ₀_snd : Ψ₀ ≫ qcatCommaSnd L = qcatCocommaSnd R := by
    dsimp only [qcatCommaSnd]
    rw [← Category.assoc, hΨ₀_arr, Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc,
      hRcod, Category.assoc, hRL, Category.comp_id]
  obtain ⟨arrη, harrη_dom, harrη_cod, harrη_cell⟩ := exists_qcatArrow_of_twoCell adj.unit
  have harrη_cell' : twoCellOfQCatArrow arrη =
      eqToHom harrη_dom ≫ adj.unit ≫ eqToHom harrη_cod.symm := by
    have := congrArg (eqToHom harrη_dom ≫ · ≫ eqToHom harrη_cod.symm) harrη_cell
    simpa [Category.assoc] using this
  let φArr : qcatComma L ⟶ qcatArrow A :=
    qcatArrowComp (qcatCommaFst L ≫ arrη) (qcatCommaArrow L ≫ qcatArrowMap R)
      (by rw [Category.assoc, harrη_cod, Category.assoc, qcatArrowMap_comp_dom,
            ← Category.assoc (qcatCommaArrow L), hLdom, Category.assoc])
  let Φ : qcatComma L ⟶ qcatCocomma R :=
    ObjectProperty.homMk
      (Limits.pullback.lift φArr.hom (qcatCommaSnd L).hom
        (by
          have h : φArr ≫ qcatArrowCod A = qcatCommaSnd L ≫ R := by
            dsimp only [φArr]
            rw [qcatArrowComp_cod, Category.assoc, qcatArrowMap_comp_cod]; rfl
          exact congrArg (fun f ↦ f.hom) h))
  have hΦ_arr : Φ ≫ qcatCocommaArrow R = φArr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_fst _ _ _
  have hΦ_snd : Φ ≫ qcatCocommaSnd R = qcatCommaSnd L := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact Limits.pullback.lift_snd _ _ _
  have hΦ_dom : (Φ ≫ qcatCocommaArrow R) ≫ qcatArrowDom A = qcatCommaFst L := by
    rw [hΦ_arr]; dsimp only [φArr]
    rw [qcatArrowComp_dom, Category.assoc, harrη_dom, Category.comp_id]
  have hΦ_cod : (Φ ≫ qcatCocommaArrow R) ≫ qcatArrowCod A = qcatCommaSnd L ≫ R := by
    rw [hΦ_arr]; dsimp only [φArr]
    rw [qcatArrowComp_cod, Category.assoc, qcatArrowMap_comp_cod]; rfl
  have hΦ_fst : Φ ≫ qcatCocommaFst R = qcatCommaFst L := by
    dsimp only [qcatCocommaFst]; rw [← Category.assoc, hΦ_dom]
  have hΦ_cell : twoCellOfQCatArrow (Φ ≫ qcatCocommaArrow R) =
      eqToHom hΦ_dom ≫ (qcatCommaFst L ◁ adj.unit) ≫
      eqToHom (by rw [← Category.assoc, ← hLdom]) ≫
      (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ≫
      eqToHom hΦ_cod.symm := by
    rw [twoCellOfQCatArrow_eq_of_eq hΦ_arr]
    dsimp only [φArr]
    rw [twoCellOfQCatArrow_qcatArrowComp, twoCellOfQCatArrow_comp_left (qcatCommaFst L) arrη,
      harrη_cell', twoCellOfQCatArrow_qcatArrowMap (qcatCommaArrow L) R]
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom_strict,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
  have hΦ : IsBicategoricalEquivalence Φ :=
    qcatComma_to_qcatCocomma_isBicategoricalEquivalence_of_cell adj Φ
      hΦ_fst hΦ_snd hLdom hRcod hΦ_dom hΦ_cod hΦ_cell
  have hcomp_iso : Nonempty (Φ ≫ Ψ₀ ≅ 𝟙 (qcatComma L)) := by
    have hcomp_arr : (Φ ≫ Ψ₀) ≫ qcatCommaArrow L = (Φ ≫ qcatCocommaArrow R) ≫ qcatArrowMap L := by
      rw [Category.assoc, hΨ₀_arr, Category.assoc]
    refine qcatComma_twoIso_of_arrow_twoCell_eq (Φ ≫ Ψ₀) (𝟙 (qcatComma L))
      (by rw [Category.assoc, hΨ₀_fst, hΦ_fst, Category.id_comp])
      (by rw [Category.assoc, hΨ₀_snd, hΦ_snd, Category.id_comp])
      (by rw [hcomp_arr, Category.assoc, qcatArrowMap_comp_dom, ← Category.assoc, hΦ_dom,
            Category.id_comp, hLdom])
      (by rw [hcomp_arr, Category.assoc, qcatArrowMap_comp_cod, ← Category.assoc, hΦ_cod,
            Category.assoc, hRL, Category.comp_id, Category.id_comp]; rfl)
      ?_
    rw [twoCellOfQCatArrow_eq_of_eq hcomp_arr,
      twoCellOfQCatArrow_qcatArrowMap (Φ ≫ qcatCocommaArrow R) L,
      twoCellOfQCatArrow_eq_of_eq (Category.id_comp (qcatCommaArrow L)),
      hΦ_cell]
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight_strict, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
    have htri := adj.left_triangle
    dsimp only [Bicategory.leftZigzag, bicategoricalComp] at htri
    have hbic : (BicategoricalCoherence.iso (f := (L ≫ R) ≫ L) (g := L ≫ R ≫ L)).hom =
        eqToHom (Category.assoc L R L) := by
      change (Bicategory.associator L R L).hom = eqToHom _
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso L R L)
    rw [hbic, hcounit] at htri
    simp only [whiskerLeft_eqToHom_strict, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans] at htri
    have hunitL : adj.unit ▷ L =
        eqToHom (by rw [Category.id_comp, Category.assoc, hRL, Category.comp_id]) := by
      have h1 : (L ≫ R) ≫ L = L ≫ 𝟙 B := by rw [Category.assoc, hRL]
      have := congrArg (· ≫ eqToHom h1.symm) htri
      simpa [Category.assoc] using this
    have h1 : (qcatCommaFst L ◁ adj.unit) ▷ L =
        eqToHom (by rw [Category.comp_id, Category.assoc, Category.assoc, hRL, Category.comp_id]) := by
      have hb := Bicategory.associator_naturality_middle (qcatCommaFst L) adj.unit L
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at hb
      calc (qcatCommaFst L ◁ adj.unit) ▷ L
          = ((qcatCommaFst L ◁ adj.unit) ▷ L ≫
              eqToHom (Category.assoc (qcatCommaFst L) (L ≫ R) L)) ≫
              eqToHom (Category.assoc (qcatCommaFst L) (L ≫ R) L).symm := by
            simp only [eqToHom_refl, Category.comp_id]
        _ = (eqToHom (Category.assoc (qcatCommaFst L) (𝟙 A) L) ≫
              (qcatCommaFst L ◁ (adj.unit ▷ L))) ≫
              eqToHom (Category.assoc (qcatCommaFst L) (L ≫ R) L).symm := by rw [hb]
        _ = _ := by
            rw [hunitL, whiskerLeft_eqToHom_strict]
            simp only [eqToHom_trans]
    have h2 : (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ▷ L =
        eqToHom (by rw [Category.assoc, hRL, Category.comp_id]) ≫
        twoCellOfQCatArrow (qcatCommaArrow L) ≫
        eqToHom (by rw [Category.assoc, hRL, Category.comp_id]) := by
      have ha := Bicategory.associator_naturality_left (twoCellOfQCatArrow (qcatCommaArrow L)) R L
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at ha
      have hR_id : twoCellOfQCatArrow (qcatCommaArrow L) ▷ (R ≫ L) =
          eqToHom (by rw [hRL, Category.comp_id]) ≫
          twoCellOfQCatArrow (qcatCommaArrow L) ≫
          eqToHom (by rw [hRL, Category.comp_id]) := by
        have hr := Bicategory.rightUnitor_naturality (twoCellOfQCatArrow (qcatCommaArrow L))
        simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom] at hr
        have hwh := whiskerRight_eq_of_eq (twoCellOfQCatArrow (qcatCommaArrow L)) hRL
        rw [hwh]
        calc _ = eqToHom (by rw [hRL]) ≫ (twoCellOfQCatArrow (qcatCommaArrow L) ▷ 𝟙 B ≫
              eqToHom (Category.comp_id _)) ≫ eqToHom (by rw [hRL, Category.comp_id]) := by
                simp only [Category.assoc, eqToHom_trans]
          _ = eqToHom (by rw [hRL]) ≫ (eqToHom (Category.comp_id _) ≫
              twoCellOfQCatArrow (qcatCommaArrow L)) ≫ eqToHom (by rw [hRL, Category.comp_id]) := by
                rw [hr]
          _ = _ := by simp only [Category.assoc, eqToHom_trans_assoc]
      calc (twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ▷ L
          = ((twoCellOfQCatArrow (qcatCommaArrow L) ▷ R) ▷ L ≫
              eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowCod B) R L)) ≫
              eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowCod B) R L).symm := by
            simp only [eqToHom_refl, Category.comp_id]
        _ = (eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowDom B) R L) ≫
              (twoCellOfQCatArrow (qcatCommaArrow L) ▷ (R ≫ L))) ≫
              eqToHom (Category.assoc (qcatCommaArrow L ≫ qcatArrowCod B) R L).symm := by rw [ha]
        _ = _ := by
            rw [hR_id]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [h1, h2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  obtain ⟨eComp⟩ := hcomp_iso
  exact isBicategoricalEquivalence_of_comp_left hΦ
    (isBicategoricalEquivalence_of_twoIso eComp.symm (isBicategoricalEquivalence_id _))

/-- Strict functoriality of `functorQCatRestriction` under composition. -/
private lemma functorQCatRestriction_comp_strict {K L M : SSet.{u}}
    (f : K ⟶ L) (g : L ⟶ M) (Q : SSet.QCat.{u}) :
    functorQCatRestriction (f ≫ g) Q =
      functorQCatRestriction g Q ≫ functorQCatRestriction f Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (MonoidalClosed.pre (f ≫ g)).app Q.obj =
    (MonoidalClosed.pre g).app Q.obj ≫ (MonoidalClosed.pre f).app Q.obj
  apply MonoidalClosed.uncurry_injective
  simp [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]

private lemma functorQCatRestriction_id_strict (K : SSet.{u}) (Q : SSet.QCat.{u}) :
    functorQCatRestriction (𝟙 K) Q = 𝟙 _ := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (MonoidalClosed.pre (𝟙 K)).app Q.obj = 𝟙 _
  exact congrArg (fun η ↦ η.app Q.obj) (MonoidalClosed.pre_id K)

/-- Helper: the 0-simplex of `Fun(K, Q)` corresponding to a diagram `a : K ⟶ Q.obj`. -/
def diagramVertexOfMap (Q : SSet.QCat.{u}) (K : SSet.{u}) (a : K ⟶ Q.obj) :
    (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌ :=
  SSet.yonedaEquiv
    (MonoidalClosed.curry (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫ a))

lemma functorQCatRestriction_diagramVertexOfMap (Q : SSet.QCat.{u}) {K' K : SSet.{u}}
    (j : K' ⟶ K) (a : K ⟶ Q.obj) :
    (functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a) =
      diagramVertexOfMap Q K' (j ≫ a) := by
  apply SSet.yonedaEquiv.symm.injective
  have hcomp : SSet.yonedaEquiv.symm (diagramVertexOfMap Q K a) ≫ (functorQCatRestriction j Q).hom =
      SSet.yonedaEquiv.symm ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a)) := by
    ext Δ t
    exact NatTrans.naturality_apply (functorQCatRestriction j Q).hom (SSet.stdSimplex.objEquiv t).op _
  rw [← hcomp]
  dsimp only [diagramVertexOfMap]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  change (MonoidalClosed.uncurry
    (MonoidalClosed.curry (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫ a) ≫
      (MonoidalClosed.pre j).app Q.obj)) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
  change (j ▷ (Δ[0] : SSet.{u})) ≫ MonoidalClosed.uncurry (MonoidalClosed.curry _) = _
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]

lemma fatUnderRestriction_comp (Q : SSet.QCat.{u}) {K'' K' K : SSet.{u}}
    (j₁ : K'' ⟶ K') (j₂ : K' ⟶ K)
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    fatUnderRestriction Q (j₁ ≫ j₂) aV =
      fatUnderRestriction Q j₂ aV ≫
        fatUnderRestriction Q j₁ ((functorQCatRestriction j₂ Q).hom.app (op ⦋0⦌) aV) ≫
        eqToHom (by
          have h := congrArg (fun f ↦ f.hom.app (op ⦋0⦌) aV)
            (functorQCatRestriction_comp_strict j₁ j₂ Q)
          exact congrArg (fatUnderSlice Q K'') h.symm) := by
  have hres : (functorQCatRestriction (j₁ ≫ j₂) Q).hom.app (op ⦋0⦌) aV =
      (functorQCatRestriction j₁ Q).hom.app (op ⦋0⦌)
        ((functorQCatRestriction j₂ Q).hom.app (op ⦋0⦌) aV) :=
    congrArg (fun f ↦ f.hom.app (op ⦋0⦌) aV) (functorQCatRestriction_comp_strict j₁ j₂ Q)
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply Limits.pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · dsimp only [fatUnderRestriction]
    have heqToHom_snd : ∀ {v₁ v₂ : (functorQCat K'' Q _).obj _⦋0⦌} (hv : v₁ = v₂),
        (eqToHom (congrArg (fatUnderSlice Q K'') hv) :
          fatUnderSlice Q K'' v₁ ⟶ fatUnderSlice Q K'' v₂).hom ≫
          Limits.pullback.snd (endpointVertex _ v₂) (qcatCocommaFst _).hom =
          Limits.pullback.snd (endpointVertex _ v₁) (qcatCocommaFst _).hom := by
      intro v₁ v₂ hv; subst hv; simp
    change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ =
      (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _ ≫ _) ≫ Limits.pullback.snd _ _
    rw [Limits.pullback.lift_snd, Category.assoc, Category.assoc, heqToHom_snd hres.symm,
      Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd, Category.assoc]
    refine congrArg (Limits.pullback.snd _ _ ≫ ·) ?_
    apply Limits.pullback.hom_ext
    · dsimp only [qcatCocommaConstantRes]
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ =
        (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.fst _ _
      rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]
      change (qcatCocommaArrow _).hom ≫ (qcatArrowMap (functorQCatRestriction (j₁ ≫ j₂) Q)).hom =
        Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ (qcatArrowMap (functorQCatRestriction j₁ Q)).hom
      rw [← Category.assoc, Limits.pullback.lift_fst]
      change (qcatCocommaArrow _).hom ≫ (qcatArrowMap (functorQCatRestriction (j₁ ≫ j₂) Q)).hom =
        ((qcatCocommaArrow _).hom ≫ (qcatArrowMap (functorQCatRestriction j₂ Q)).hom) ≫
          (qcatArrowMap (functorQCatRestriction j₁ Q)).hom
      rw [Category.assoc]
      have hmap : (qcatArrowMap (functorQCatRestriction (j₁ ≫ j₂) Q)).hom =
          (qcatArrowMap (functorQCatRestriction j₂ Q)).hom ≫
            (qcatArrowMap (functorQCatRestriction j₁ Q)).hom := by
        change (ihom (Δ[1] : SSet.{u})).map (functorQCatRestriction (j₁ ≫ j₂) Q).hom =
          (ihom (Δ[1] : SSet.{u})).map (functorQCatRestriction j₂ Q).hom ≫
            (ihom (Δ[1] : SSet.{u})).map (functorQCatRestriction j₁ Q).hom
        rw [← Functor.map_comp, congrArg (fun f ↦ f.hom) (functorQCatRestriction_comp_strict j₁ j₂ Q)]
        rfl
      exact congrArg ((qcatCocommaArrow _).hom ≫ ·) hmap
    · dsimp only [qcatCocommaConstantRes]
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ =
        (Limits.pullback.lift _ _ _ ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.snd _ _
      rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
      exact (Limits.pullback.lift_snd _ _ _).symm

lemma fatUnderRestriction_id_eq_eqToHom (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    fatUnderRestriction Q (𝟙 K) aV =
      eqToHom (by
        have h : (functorQCatRestriction (𝟙 K) Q).hom.app (op ⦋0⦌) aV = aV :=
          congrArg (fun f ↦ f.hom.app (op ⦋0⦌) aV) (functorQCatRestriction_id_strict K Q)
        exact congrArg (fatUnderSlice Q K) h.symm) := by
  have hid : (functorQCatRestriction (𝟙 K) Q).hom.app (op ⦋0⦌) aV = aV :=
    congrArg (fun f ↦ f.hom.app (op ⦋0⦌) aV) (functorQCatRestriction_id_strict K Q)
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply Limits.pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · dsimp only [fatUnderRestriction]
    have heqToHom_snd : ∀ {v₁ v₂ : (functorQCat K Q _).obj _⦋0⦌} (hv : v₁ = v₂),
        (eqToHom (congrArg (fatUnderSlice Q K) hv) :
          fatUnderSlice Q K v₁ ⟶ fatUnderSlice Q K v₂).hom ≫
          Limits.pullback.snd (endpointVertex _ v₂) (qcatCocommaFst _).hom =
          Limits.pullback.snd (endpointVertex _ v₁) (qcatCocommaFst _).hom := by
      intro v₁ v₂ hv; subst hv; simp
    change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
    rw [Limits.pullback.lift_snd, heqToHom_snd hid.symm]
    have hcoc : (qcatCocommaConstantRes Q (𝟙 K)).hom = 𝟙 _ := by
      apply Limits.pullback.hom_ext
      · dsimp only [qcatCocommaConstantRes]
        change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = 𝟙 _ ≫ _
        rw [Limits.pullback.lift_fst, Category.id_comp]
        have hmap : (qcatArrowMap (functorQCatRestriction (𝟙 K) Q)).hom = 𝟙 _ := by
          dsimp only [qcatArrowMap, functorQCatPostcomp]
          rw [congrArg (fun f ↦ f.hom) (functorQCatRestriction_id_strict K Q)]
          exact (ihom (Δ[1] : SSet.{u})).map_id _
        change (qcatCocommaArrow _).hom ≫ (qcatArrowMap (functorQCatRestriction (𝟙 K) Q)).hom = _
        rw [hmap, Category.comp_id]; rfl
      · dsimp only [qcatCocommaConstantRes]
        change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = 𝟙 _ ≫ _
        rw [Limits.pullback.lift_snd, Category.id_comp]; rfl
    rw [hcoc, Category.comp_id]

theorem fatUnderRestriction_isBicategoricalEquivalence_of_iso (Q : SSet.QCat.{u})
    {K' K : SSet.{u}} (e : K' ≅ K)
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    IsBicategoricalEquivalence (fatUnderRestriction Q e.hom aV) := by
  let f := fatUnderRestriction Q e.hom aV
  have hba : (functorQCatRestriction e.inv Q).hom.app (op ⦋0⦌)
      ((functorQCatRestriction e.hom Q).hom.app (op ⦋0⦌) aV) = aV := by
    change ((functorQCatRestriction e.hom Q ≫ functorQCatRestriction e.inv Q).hom.app (op ⦋0⦌)) aV = aV
    rw [← functorQCatRestriction_comp_strict, e.inv_hom_id, functorQCatRestriction_id_strict]
    rfl
  let g : fatUnderSlice Q K' ((functorQCatRestriction e.hom Q).hom.app (op ⦋0⦌) aV) ⟶
      fatUnderSlice Q K aV :=
    fatUnderRestriction Q e.inv ((functorQCatRestriction e.hom Q).hom.app (op ⦋0⦌) aV) ≫
      eqToHom (congrArg (fatUnderSlice Q K) hba)
  have hres_eq : ∀ {L : SSet.{u}} {j₁ j₂ : L ⟶ L} (hj : j₁ = j₂)
      (v : (functorQCat L Q _).obj _⦋0⦌),
      fatUnderRestriction Q j₁ v = fatUnderRestriction Q j₂ v ≫ eqToHom (by subst hj; rfl) := by
    intro L j₁ j₂ hj v; subst hj; simp
  have hfg : f ≫ g = 𝟙 _ := by
    dsimp only [f, g]
    have hc := fatUnderRestriction_comp Q e.inv e.hom aV
    have h1 := (hres_eq e.inv_hom_id aV).symm.trans hc
    rw [fatUnderRestriction_id_eq_eqToHom] at h1
    have he1 : fatUnderSlice Q K ((functorQCatRestriction (e.inv ≫ e.hom) Q).hom.app (op ⦋0⦌) aV) =
        fatUnderSlice Q K aV :=
      congrArg (fatUnderSlice Q K) (by
        rw [e.inv_hom_id, functorQCatRestriction_id_strict]; rfl)
    have hc' := congrArg (· ≫ eqToHom he1) h1.symm
    simpa [Category.assoc] using hc'
  have hgf : g ≫ f = 𝟙 _ := by
    dsimp only [f, g]
    let bV := (functorQCatRestriction e.hom Q).hom.app (op ⦋0⦌) aV
    have hb : (functorQCatRestriction e.inv Q).hom.app (op ⦋0⦌) bV = aV := hba
    have hnat : ∀ {v₁ v₂ : (functorQCat K Q _).obj _⦋0⦌} (hv : v₁ = v₂),
        eqToHom (congrArg (fatUnderSlice Q K) hv) ≫ fatUnderRestriction Q e.hom v₂ =
        fatUnderRestriction Q e.hom v₁ ≫
          eqToHom (congrArg (fatUnderSlice Q K')
            (congrArg ((functorQCatRestriction e.hom Q).hom.app (op ⦋0⦌)) hv)) := by
      intro v₁ v₂ hv; subst hv; simp
    rw [Category.assoc, hnat hb, ← Category.assoc]
    have hc := fatUnderRestriction_comp Q e.hom e.inv bV
    have h1 := (hres_eq e.hom_inv_id bV).symm.trans hc
    rw [fatUnderRestriction_id_eq_eqToHom] at h1
    have he2 : fatUnderSlice Q K' ((functorQCatRestriction (e.hom ≫ e.inv) Q).hom.app (op ⦋0⦌) bV) =
        fatUnderSlice Q K' bV :=
      congrArg (fatUnderSlice Q K') (by
        rw [e.hom_inv_id, functorQCatRestriction_id_strict]; rfl)
    have hc' := congrArg (· ≫ eqToHom he2) h1.symm
    simpa [Category.assoc] using hc'
  exact isBicategoricalEquivalence_of_twoIsos f g (eqToIso hfg.symm) (eqToIso hgf)

/-- If `i : 𝟙_ SSet ⟶ K` is a terminal vertex of `K` (admitting a terminal contracting homotopy
`H : K ⊗ Δ[1] ⟶ K`), then restricting any diagram `aV : Fun(K, Q)_0` to `i` induces a
bicategorical equivalence `fatUnderSlice Q K aV ⟶ fatUnderSlice Q (𝟙_ SSet) (i^* aV)`. -/
theorem fatUnderRestriction_isBicategoricalEquivalence_of_terminalVertex
    (Q : SSet.QCat.{u}) {K : SSet.{u}}
    (i : (𝟙_ SSet.{u}) ⟶ K)
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ K)
    (h0 : (ρ_ K).inv ≫ (K ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ H = 𝟙 K)
    (h1 : (ρ_ K).inv ≫ (K ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ H =
      CartesianMonoidalCategory.toUnit K ≫ i)
    (hHi : (i ▷ (Δ[1] : SSet.{u})) ≫ H =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫ i)
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    IsBicategoricalEquivalence (fatUnderRestriction Q i aV) := by
  let p : K ⟶ (𝟙_ SSet.{u}) := CartesianMonoidalCategory.toUnit K
  let F := functorQCatRestriction i Q
  let G := functorQCatRestriction p Q
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let c1 := constantDiagram (𝟙_ SSet.{u}) Q (canonicalFunctorQuasicategory (𝟙_ SSet.{u}) Q)
  have hGF : G ≫ F = 𝟙 (functorQCat (𝟙_ SSet.{u}) Q (canonicalFunctorQuasicategory _ Q)) := by
    dsimp only [F, G, p]
    rw [← functorQCatRestriction_comp_strict,
      CartesianMonoidalCategory.toUnit_unique (i ≫ CartesianMonoidalCategory.toUnit K) (𝟙 _),
      functorQCatRestriction_id_strict]
  let adj : Bicategory.Adjunction F G :=
    functorQCatRestriction_adj_of_terminalHomotopy i p
      (CartesianMonoidalCategory.toUnit_unique _ _) H h0 h1 hHi
      (CartesianMonoidalCategory.toUnit_unique _ _) Q
  have hcounit : adj.counit = eqToHom hGF := rfl
  let Ψ₀ : qcatCocomma G ⟶ qcatComma F :=
    ObjectProperty.homMk
      (Limits.pullback.lift (qcatCocommaFst G).hom
        ((qcatCocommaArrow G ≫ qcatArrowMap F).hom)
        (by
          have h : (qcatCocommaArrow G ≫ qcatArrowMap F) ≫ qcatArrowDom _ =
              qcatCocommaFst G ≫ F := by
            rw [Category.assoc, qcatArrowMap_comp_dom]; rfl
          exact (congrArg (fun f ↦ f.hom) h).symm))
  have hΨ₀_eq : IsBicategoricalEquivalence Ψ₀ :=
    qcatCocomma_to_qcatComma_isBicategoricalEquivalence_of_counitEq F G adj hGF hcounit
  have hΨ₀_fst : Ψ₀.hom ≫ (qcatCommaFst F).hom = (qcatCocommaFst G).hom :=
    Limits.pullback.lift_fst _ _ _
  have hc1_eq : c1 = (functorQCatUnitIso Q).inv := by
    dsimp only [c1]
    rw [constantDiagram_eq_unitIso_comp_restriction (𝟙_ SSet.{u}) Q,
      CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit _) (𝟙 _),
      functorQCatRestriction_id_strict, Category.comp_id]
  have hcK_eq : cK = c1 ≫ G := by
    dsimp only [cK, G, p]
    rw [hc1_eq]
    exact constantDiagram_eq_unitIso_comp_restriction K Q
  let uIso := functorQCatUnitIso Q
  have hc1_hom : c1.hom ≫ uIso.hom.hom = 𝟙 Q.obj := by
    rw [hc1_eq]; exact congrArg (fun f ↦ f.hom) uIso.inv_hom_id
  have hc1_inv : uIso.hom.hom ≫ c1.hom = 𝟙 _ := by
    rw [hc1_eq]; exact congrArg (fun f ↦ f.hom) uIso.hom_inv_id
  let g := endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj aV
  let FaV := F.hom.app (op ⦋0⦌) aV
  let φ₁ : (fatUnderSlice Q K aV).obj ⟶ (qcatCocomma G).obj :=
    Limits.pullback.lift
      (Limits.pullback.snd g (qcatCocommaFst cK).hom ≫ (qcatCocommaArrow cK).hom)
      ((fatUnderSliceProj Q K aV).hom ≫ c1.hom)
      (by
        rw [Category.assoc, Category.assoc]
        change Limits.pullback.snd g (qcatCocommaFst cK).hom ≫
            (Limits.pullback.fst (qcatArrowCod _).hom cK.hom ≫ (qcatArrowCod _).hom) =
          (Limits.pullback.snd g (qcatCocommaFst cK).hom ≫ (qcatCocommaSnd cK).hom) ≫ c1.hom ≫ G.hom
        rw [Limits.pullback.condition (f := (qcatArrowCod _).hom) (g := cK.hom), Category.assoc]
        exact congrArg (Limits.pullback.snd g (qcatCocommaFst cK).hom ≫ (qcatCocommaSnd cK).hom ≫ ·)
          (congrArg (fun f ↦ f.hom) hcK_eq))
  have hpb₁_comm : Limits.pullback.fst g (qcatCocommaFst cK).hom ≫ g =
      φ₁ ≫ (qcatCocommaFst G).hom := by
    dsimp only [qcatCocommaFst, qcatCocommaArrow]
    change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom _).hom
    rw [Limits.pullback.lift_fst, Category.assoc]
    exact Limits.pullback.condition (f := g) (g := (qcatCocommaFst cK).hom)
  have hpb₁ : IsPullback (Limits.pullback.fst g (qcatCocommaFst cK).hom) φ₁ g (qcatCocommaFst G).hom := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hpb₁_comm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift s.fst
        (Limits.pullback.lift (s.snd ≫ (qcatCocommaArrow G).hom)
          (s.snd ≫ (qcatCocommaSnd G).hom ≫ uIso.hom.hom)
          (by
            rw [Category.assoc]
            change s.snd ≫ (Limits.pullback.fst (qcatArrowCod _).hom G.hom ≫ (qcatArrowCod _).hom) = _
            rw [Limits.pullback.condition (f := (qcatArrowCod _).hom) (g := G.hom),
              Category.assoc, Category.assoc, congrArg (fun f ↦ f.hom) hcK_eq]
            change s.snd ≫ (qcatCocommaSnd G).hom ≫ G.hom =
              s.snd ≫ (qcatCocommaSnd G).hom ≫ (uIso.hom.hom ≫ c1.hom) ≫ G.hom
            rw [hc1_inv, Category.id_comp]))
        (by
          dsimp only [qcatCocommaFst, qcatCocommaArrow]
          change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom _).hom
          rw [Limits.pullback.lift_fst, Category.assoc]
          exact s.condition), ?_, ?_, ?_⟩
    · exact Limits.pullback.lift_fst _ _ _
    · dsimp only [PullbackCone.mk_snd, φ₁]
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc]
        calc Limits.pullback.lift _ _ _ ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _)
            = Limits.pullback.lift _ _ _ ≫
                (Limits.pullback.snd g (qcatCocommaFst cK).hom ≫ (qcatCocommaArrow cK).hom) :=
              congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_fst _ _ _)
          _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd g (qcatCocommaFst cK).hom) ≫
                (qcatCocommaArrow cK).hom := (Category.assoc _ _ _).symm
          _ = Limits.pullback.lift _ _ _ ≫ (qcatCocommaArrow cK).hom :=
              congrArg (· ≫ (qcatCocommaArrow cK).hom) (Limits.pullback.lift_snd _ _ _)
          _ = s.snd ≫ (qcatCocommaArrow G).hom := Limits.pullback.lift_fst _ _ _
      · simp only [Category.assoc]
        calc Limits.pullback.lift _ _ _ ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _)
            = Limits.pullback.lift _ _ _ ≫ ((fatUnderSliceProj Q K aV).hom ≫ c1.hom) :=
              congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_snd _ _ _)
          _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd g (qcatCocommaFst cK).hom) ≫
                (qcatCocommaSnd cK).hom ≫ c1.hom := by
              dsimp only [fatUnderSliceProj]; exact (Category.assoc _ _ _).symm
          _ = (Limits.pullback.lift _ _ _ ≫ (qcatCocommaSnd cK).hom) ≫ c1.hom :=
              (congrArg (· ≫ (qcatCocommaSnd cK).hom ≫ c1.hom) (Limits.pullback.lift_snd _ _ _)).trans
                (Category.assoc _ _ _).symm
          _ = (s.snd ≫ (qcatCocommaSnd G).hom ≫ uIso.hom.hom) ≫ c1.hom :=
              congrArg (· ≫ c1.hom) (Limits.pullback.lift_snd _ _ _)
          _ = s.snd ≫ (qcatCocommaSnd G).hom := by
              rw [Category.assoc, Category.assoc, hc1_inv, Category.comp_id]
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]; exact hm1
      · rw [Limits.pullback.lift_snd]
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          have := congrArg (· ≫ (qcatCocommaArrow G).hom) hm2
          simpa [φ₁, qcatCocommaArrow, Category.assoc] using this
        · rw [Limits.pullback.lift_snd]
          have := congrArg (· ≫ (qcatCocommaSnd G).hom ≫ uIso.hom.hom) hm2
          have hφ₁_snd : φ₁ ≫ (qcatCocommaSnd G).hom = (fatUnderSliceProj Q K aV).hom ≫ c1.hom :=
            Limits.pullback.lift_snd _ _ _
          calc (m ≫ Limits.pullback.snd _ _) ≫ (qcatCocommaSnd cK).hom
              = m ≫ (fatUnderSliceProj Q K aV).hom := by
                dsimp only [fatUnderSliceProj]; exact Category.assoc _ _ _
            _ = m ≫ (fatUnderSliceProj Q K aV).hom ≫ (c1.hom ≫ uIso.hom.hom) := by
                rw [hc1_hom, Category.comp_id]
            _ = m ≫ (φ₁ ≫ (qcatCocommaSnd G).hom) ≫ uIso.hom.hom := by
                rw [hφ₁_snd, Category.assoc]
            _ = s.snd ≫ (qcatCocommaSnd G).hom ≫ uIso.hom.hom := by
                rw [Category.assoc] at this ⊢; exact this
  let φ₂ : (fatUnderSlice Q (𝟙_ SSet.{u}) FaV).obj ⟶ (qcatComma F).obj :=
    Limits.pullback.lift
      (Limits.pullback.fst (endpointVertex _ FaV) (qcatCocommaFst c1).hom ≫ g)
      (Limits.pullback.snd (endpointVertex _ FaV) (qcatCocommaFst c1).hom ≫ (qcatCocommaArrow c1).hom)
      (by
        rw [Category.assoc, endpointVertex_comp_hom F.hom aV]
        exact Limits.pullback.condition (f := endpointVertex _ FaV) (g := (qcatCocommaFst c1).hom))
  have hpb₂_comm : Limits.pullback.fst (endpointVertex _ FaV) (qcatCocommaFst c1).hom ≫ g =
      φ₂ ≫ (qcatCommaFst F).hom :=
    (Limits.pullback.lift_fst _ _ _).symm
  have hpb₂ : IsPullback (Limits.pullback.fst (endpointVertex _ FaV) (qcatCocommaFst c1).hom)
      φ₂ g (qcatCommaFst F).hom := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ hpb₂_comm) fun s ↦ ?_)
    refine ⟨Limits.pullback.lift s.fst
        (Limits.pullback.lift (s.snd ≫ (qcatCommaArrow F).hom)
          (s.snd ≫ (qcatCommaSnd F).hom ≫ uIso.hom.hom)
          (by
            rw [Category.assoc, Category.assoc, Category.assoc, hc1_inv, Category.comp_id]; rfl))
        (by
          dsimp only [qcatCocommaFst, qcatCocommaArrow]
          change _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ (qcatArrowDom _).hom
          rw [Limits.pullback.lift_fst, Category.assoc]
          change _ = s.snd ≫ (Limits.pullback.snd F.hom (qcatArrowDom _).hom ≫ (qcatArrowDom _).hom)
          rw [
            ← Limits.pullback.condition (f := F.hom) (g := (qcatArrowDom _).hom),
            ← Category.assoc]
          change _ = (s.snd ≫ (qcatCommaFst F).hom) ≫ F.hom
          rw [← s.condition, Category.assoc]
          exact congrArg (s.fst ≫ ·) (endpointVertex_comp_hom F.hom aV).symm), ?_, ?_, ?_⟩
    · exact Limits.pullback.lift_fst _ _ _
    · dsimp only [PullbackCone.mk_snd, φ₂]
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc]
        calc Limits.pullback.lift _ _ _ ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _)
            = Limits.pullback.lift _ _ _ ≫ (Limits.pullback.fst _ _ ≫ g) :=
              congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_fst _ _ _)
          _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) ≫ g :=
              (Category.assoc _ _ _).symm
          _ = s.fst ≫ g := congrArg (· ≫ g) (Limits.pullback.lift_fst _ _ _)
          _ = s.snd ≫ (qcatCommaFst F).hom := s.condition
      · simp only [Category.assoc]
        calc Limits.pullback.lift _ _ _ ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _)
            = Limits.pullback.lift _ _ _ ≫ (Limits.pullback.snd _ _ ≫ (qcatCocommaArrow c1).hom) :=
              congrArg (Limits.pullback.lift _ _ _ ≫ ·) (Limits.pullback.lift_snd _ _ _)
          _ = (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatCocommaArrow c1).hom :=
              (Category.assoc _ _ _).symm
          _ = Limits.pullback.lift _ _ _ ≫ (qcatCocommaArrow c1).hom :=
              congrArg (· ≫ (qcatCocommaArrow c1).hom) (Limits.pullback.lift_snd _ _ _)
          _ = s.snd ≫ (qcatCommaArrow F).hom := Limits.pullback.lift_fst _ _ _
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm1 hm2 ⊢
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]; exact hm1
      · rw [Limits.pullback.lift_snd]
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
          have := congrArg (· ≫ (qcatCommaArrow F).hom) hm2
          simpa [φ₂, qcatCommaArrow, qcatCocommaArrow, Category.assoc] using this
        · rw [Limits.pullback.lift_snd]
          have h1 := congrArg (· ≫ (qcatCommaSnd F).hom ≫ uIso.hom.hom) hm2
          have hφ₂_snd : φ₂ ≫ (qcatCommaSnd F).hom =
              Limits.pullback.snd (endpointVertex _ FaV) (qcatCocommaFst c1).hom ≫
                (qcatCocommaSnd c1).hom ≫ c1.hom := by
            dsimp only [φ₂, qcatCommaSnd]
            change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) ≫ (qcatArrowCod _).hom = _
            rw [Limits.pullback.lift_snd, Category.assoc]
            exact congrArg (Limits.pullback.snd _ _ ≫ ·)
              (Limits.pullback.condition (f := (qcatArrowCod _).hom) (g := c1.hom))
          calc (m ≫ Limits.pullback.snd _ _) ≫ (qcatCocommaSnd c1).hom
              = m ≫ (Limits.pullback.snd _ _ ≫ (qcatCocommaSnd c1).hom ≫ (c1.hom ≫ uIso.hom.hom)) := by
                rw [hc1_hom, Category.comp_id, Category.assoc]
            _ = m ≫ (φ₂ ≫ (qcatCommaSnd F).hom) ≫ uIso.hom.hom := by
                rw [hφ₂_snd, Category.assoc, Category.assoc]
            _ = s.snd ≫ (qcatCommaSnd F).hom ≫ uIso.hom.hom := by
                rw [Category.assoc] at h1 ⊢; exact h1
  have : SSet.Quasicategory (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj :=
    (functorQCat K Q (canonicalFunctorQuasicategory K Q)).property
  have : SSet.Quasicategory (qcatCocomma G).obj := (qcatCocomma G).property
  have : SSet.Quasicategory (qcatComma F).obj := (qcatComma F).property
  have : SSet.Quasicategory (fatUnderSlice Q K aV).obj := (fatUnderSlice Q K aV).property
  have : SSet.Quasicategory (fatUnderSlice Q (𝟙_ SSet.{u}) FaV).obj :=
    (fatUnderSlice Q (𝟙_ SSet.{u}) FaV).property
  have hres_raw := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpb₁ hpb₂
    (qcatIsofibration_qcatCocommaFst G)
    (qcatIsofibration_qcatCommaFst F)
    Ψ₀.hom hΨ₀_fst hΨ₀_eq
  have hEq : (ObjectProperty.homMk
      (hpb₂.lift (Limits.pullback.fst g (qcatCocommaFst cK).hom) (φ₁ ≫ Ψ₀.hom)
        (by rw [Category.assoc, hΨ₀_fst, hpb₁.w])) :
      fatUnderSlice Q K aV ⟶ fatUnderSlice Q (𝟙_ SSet.{u}) FaV) =
      fatUnderRestriction Q i aV := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hpb₂.hom_ext
    · change hpb₂.lift _ _ _ ≫ Limits.pullback.fst _ _ = _
      rw [hpb₂.lift_fst]
      exact (Limits.pullback.lift_fst _ _ _).symm
    · change hpb₂.lift _ _ _ ≫ φ₂ = _
      rw [hpb₂.lift_snd]
      apply Limits.pullback.hom_ext
      · dsimp only [φ₂]
        change (φ₁ ≫ Ψ₀.hom) ≫ (qcatCommaFst F).hom =
          ((fatUnderRestriction Q i aV).hom ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.fst _ _
        rw [Category.assoc, hΨ₀_fst, ← hpb₁_comm, Category.assoc, Limits.pullback.lift_fst,
          ← Category.assoc]
        exact congrArg (· ≫ g) (Limits.pullback.lift_fst _ _ _).symm
      · have hΨ₀_snd : Ψ₀.hom ≫ (qcatCommaArrow F).hom =
            (qcatCocommaArrow G).hom ≫ (qcatArrowMap F).hom := Limits.pullback.lift_snd _ _ _
        have hφ₁_arr : φ₁ ≫ (qcatCocommaArrow G).hom =
            Limits.pullback.snd g (qcatCocommaFst cK).hom ≫ (qcatCocommaArrow cK).hom :=
          Limits.pullback.lift_fst _ _ _
        have hφ₂_arr : φ₂ ≫ (qcatCommaArrow F).hom =
            Limits.pullback.snd (endpointVertex _ FaV) (qcatCocommaFst c1).hom ≫
              (qcatCocommaArrow c1).hom := Limits.pullback.lift_snd _ _ _
        have hres_snd : (fatUnderRestriction Q i aV).hom ≫
            Limits.pullback.snd (endpointVertex _ FaV) (qcatCocommaFst c1).hom =
            Limits.pullback.snd g (qcatCocommaFst cK).hom ≫
              (qcatCocommaConstantRes Q i).hom := Limits.pullback.lift_snd _ _ _
        have hcoc_arr : (qcatCocommaConstantRes Q i).hom ≫ (qcatCocommaArrow c1).hom =
            (qcatCocommaArrow cK).hom ≫ (qcatArrowMap F).hom := Limits.pullback.lift_fst _ _ _
        change (φ₁ ≫ Ψ₀.hom) ≫ (qcatCommaArrow F).hom =
          ((fatUnderRestriction Q i aV).hom ≫ φ₂) ≫ (qcatCommaArrow F).hom
        calc (φ₁ ≫ Ψ₀.hom) ≫ (qcatCommaArrow F).hom
            = φ₁ ≫ (Ψ₀.hom ≫ (qcatCommaArrow F).hom) := Category.assoc _ _ _
          _ = (φ₁ ≫ (qcatCocommaArrow G).hom) ≫ (qcatArrowMap F).hom := by
              rw [hΨ₀_snd, ← Category.assoc]
          _ = Limits.pullback.snd g (qcatCocommaFst cK).hom ≫
                ((qcatCocommaArrow cK).hom ≫ (qcatArrowMap F).hom) := by
              rw [hφ₁_arr, Category.assoc]
          _ = (Limits.pullback.snd g (qcatCocommaFst cK).hom ≫ (qcatCocommaConstantRes Q i).hom) ≫
                (qcatCocommaArrow c1).hom := by
              rw [← hcoc_arr, ← Category.assoc]
          _ = ((fatUnderRestriction Q i aV).hom ≫
                Limits.pullback.snd (endpointVertex _ FaV) (qcatCocommaFst c1).hom) ≫
                (qcatCocommaArrow c1).hom := congrArg (· ≫ (qcatCocommaArrow c1).hom) hres_snd.symm
          _ = (fatUnderRestriction Q i aV).hom ≫ (φ₂ ≫ (qcatCommaArrow F).hom) := by
              rw [hφ₂_arr, Category.assoc]
          _ = ((fatUnderRestriction Q i aV).hom ≫ φ₂) ≫ (qcatCommaArrow F).hom :=
              (Category.assoc _ _ _).symm
  exact Eq.mp (congrArg IsBicategoricalEquivalence hEq) hres_raw

private def stdDelta0IsoUnit_rc : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  (SSet.stdSimplex.isTerminalObj₀).uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

private def delta1TerminalHomotopy : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app m := ↾fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun a ↦
        max ((SSet.stdSimplex.objEquiv p.1).toOrderHom a)
            ((SSet.stdSimplex.objEquiv p.2).toOrderHom a),
        fun _ _ h ↦ max_le_max ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h)
          ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by ext p; rfl

private def equivIntervalTerminalHomotopy (c₁ : EquivalenceInterval.{u}) :
    CategoryTheory.nerve EquivalenceInterval.{u} ⊗ (Δ[1] : SSet.{u}) ⟶
      CategoryTheory.nerve EquivalenceInterval.{u} where
  app m := ↾fun p ↦
    { obj := fun a ↦ if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then p.1.obj a else c₁
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality _ _ _ := by ext p; rfl

/-- Restricting along the initial vertex `δ 1 : Δ[0] ⟶ Δ[1]` of an equivalence edge in `Q`
induces a bicategorical equivalence on fat under-slices. -/
theorem fatUnderRestriction_isBicategoricalEquivalence_of_edgeIsEquivalence
    (Q : SSet.QCat.{u}) (e : Q.obj _⦋1⦌)
    (he : EdgeIsEquivalence (SSet.Edge.mk' e)) :
    IsBicategoricalEquivalence
      (fatUnderRestriction Q (SSet.stdSimplex.δ (1 : Fin 2))
        (diagramVertexOfMap Q (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm e))) := by
  have : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨eJ, heJ_incl, _, _⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence (SSet.Edge.mk' e) he
  let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
  let ι : (Δ[1] : SSet.{u}) ⟶ J := equivalenceIntervalInclusion.{u}
  let eJV := diagramVertexOfMap Q J eJ
  let eV := diagramVertexOfMap Q (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm e)
  have heV : (functorQCatRestriction ι Q).hom.app (op ⦋0⦌) eJV = eV := by
    dsimp only [eJV, eV]
    rw [functorQCatRestriction_diagramVertexOfMap, heJ_incl]
    rfl
  have hterm_delta1 : IsBicategoricalEquivalence
      (fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2)) eV) := by
    refine fatUnderRestriction_isBicategoricalEquivalence_of_terminalVertex Q
      (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2))
      delta1TerminalHomotopy ?_ ?_ ?_ eV
    · ext m x
      apply SSet.stdSimplex.objEquiv.injective
      ext a
      change (max ((SSet.stdSimplex.objEquiv x).toOrderHom a) (0 : Fin 2) : ℕ) = _
      exact congrArg Fin.val (max_eq_left (Fin.zero_le _))
    · ext m x
      apply SSet.stdSimplex.objEquiv.injective
      ext a
      change (max ((SSet.stdSimplex.objEquiv x).toOrderHom a) (1 : Fin 2) : ℕ) = (1 : ℕ)
      exact congrArg Fin.val (max_eq_right (Fin.le_last _))
    · ext m p
      apply SSet.stdSimplex.objEquiv.injective
      ext a
      change (max (1 : Fin 2) ((SSet.stdSimplex.objEquiv p.2).toOrderHom a) : ℕ) = (1 : ℕ)
      exact congrArg Fin.val (max_eq_left (Fin.le_last _))
  have hterm_J : ∀ (c₁ : EquivalenceInterval.{u}) (v : (Δ[0] : SSet.{u}) ⟶ J),
      (∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u}).obj m) (a : Fin (m.unop.len + 1)),
        (v.app m x).obj a = c₁) →
      IsBicategoricalEquivalence
        (fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ v) eJV) := by
    intro c₁ v hv
    refine fatUnderRestriction_isBicategoricalEquivalence_of_terminalVertex Q
      (stdDelta0IsoUnit_rc.{u}.inv ≫ v) (equivIntervalTerminalHomotopy c₁) ?_ ?_ ?_ eJV
    · ext m x
      refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ rfl)
      change (if (0 : Fin 2) = 0 then x.obj a else c₁) = x.obj a
      rfl
    · ext m x
      refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ rfl)
      change (if (1 : Fin 2) = 0 then x.obj a else c₁) = (v.app m _).obj a
      rw [hv]; rfl
    · ext m p
      refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ rfl)
      change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then
        (v.app m _).obj a else c₁) = (v.app m _).obj a
      rw [hv, hv]; split_ifs <;> rfl
  have hδ0ι : SSet.stdSimplex.δ (0 : Fin 2) ≫ ι = equivalenceIntervalOneInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ rfl)
    fin_cases a; rfl
  have hδ1ι : SSet.stdSimplex.δ (1 : Fin 2) ≫ ι = equivalenceIntervalZeroInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ rfl)
    fin_cases a; rfl
  have hterm_J1 : IsBicategoricalEquivalence
      (fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ equivalenceIntervalOneInclusion.{u}) eJV) :=
    hterm_J EquivalenceInterval.one equivalenceIntervalOneInclusion.{u} (fun _ _ _ ↦ rfl)
  have hterm_J0 : IsBicategoricalEquivalence
      (fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ equivalenceIntervalZeroInclusion.{u}) eJV) :=
    hterm_J EquivalenceInterval.zero equivalenceIntervalZeroInclusion.{u} (fun _ _ _ ↦ rfl)
  have hres_iff_eq : ∀ {K' K : SSet.{u}} {j₁ j₂ : K' ⟶ K} (hj : j₁ = j₂)
      (aV : (functorQCat K Q _).obj _⦋0⦌),
      IsBicategoricalEquivalence (fatUnderRestriction Q j₁ aV) ↔
        IsBicategoricalEquivalence (fatUnderRestriction Q j₂ aV) := by
    intro K' K j₁ j₂ hj aV; subst hj; rfl
  have hterm_delta1' : IsBicategoricalEquivalence
      (fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2))
        ((functorQCatRestriction ι Q).hom.app (op ⦋0⦌) eJV)) := by
    rw [heV]; exact hterm_delta1
  have hι : IsBicategoricalEquivalence (fatUnderRestriction Q ι eJV) := by
    have hc := fatUnderRestriction_comp Q
      (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2)) ι eJV
    have hterm_lhs : IsBicategoricalEquivalence
        (fatUnderRestriction Q ((stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ ι) eJV) :=
      (hres_iff_eq (by rw [Category.assoc, hδ0ι]) eJV).mpr hterm_J1
    have hcomp_eq : IsBicategoricalEquivalence
        (fatUnderRestriction Q ι eJV ≫
          fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2))
            ((functorQCatRestriction ι Q).hom.app (op ⦋0⦌) eJV)) := by
      rw [hc, ← Category.assoc] at hterm_lhs
      exact isBicategoricalEquivalence_of_comp_right (isBicategoricalEquivalence_eqToHom _) hterm_lhs
    exact isBicategoricalEquivalence_of_comp_right hterm_delta1' hcomp_eq
  have hδ1_unit : IsBicategoricalEquivalence
      (fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (1 : Fin 2)) eV) := by
    have hc := fatUnderRestriction_comp Q
      (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (1 : Fin 2)) ι eJV
    have hterm_lhs : IsBicategoricalEquivalence
        (fatUnderRestriction Q ((stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ ι) eJV) :=
      (hres_iff_eq (by rw [Category.assoc, hδ1ι]) eJV).mpr hterm_J0
    have hcomp_eq : IsBicategoricalEquivalence
        (fatUnderRestriction Q ι eJV ≫
          fatUnderRestriction Q (stdDelta0IsoUnit_rc.{u}.inv ≫ SSet.stdSimplex.δ (1 : Fin 2))
            ((functorQCatRestriction ι Q).hom.app (op ⦋0⦌) eJV)) := by
      rw [hc, ← Category.assoc] at hterm_lhs
      exact isBicategoricalEquivalence_of_comp_right (isBicategoricalEquivalence_eqToHom _) hterm_lhs
    have h1 := isBicategoricalEquivalence_of_comp_left hι hcomp_eq
    rw [heV] at h1
    exact h1
  have hc_iso := fatUnderRestriction_comp Q
    stdDelta0IsoUnit_rc.{u}.inv (SSet.stdSimplex.δ (1 : Fin 2)) eV
  have hiso : IsBicategoricalEquivalence
      (fatUnderRestriction Q stdDelta0IsoUnit_rc.{u}.inv
        ((functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q).hom.app (op ⦋0⦌) eV)) :=
    fatUnderRestriction_isBicategoricalEquivalence_of_iso Q stdDelta0IsoUnit_rc.{u}.symm _
  have hcomp_eq : IsBicategoricalEquivalence
      (fatUnderRestriction Q (SSet.stdSimplex.δ (1 : Fin 2)) eV ≫
        fatUnderRestriction Q stdDelta0IsoUnit_rc.{u}.inv
          ((functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q).hom.app (op ⦋0⦌) eV)) := by
    rw [hc_iso, ← Category.assoc] at hδ1_unit
    exact isBicategoricalEquivalence_of_comp_right (isBicategoricalEquivalence_eqToHom _) hδ1_unit
  exact isBicategoricalEquivalence_of_comp_right hiso hcomp_eq

end FatUnderSliceEquivalence

universe u

/-! ## Section 3: Joyal-to-Fat Under-Slice Equivalence & Colimit-Square CoCartesian Lifts -/

section JoyalToFatUnderSliceAndColimitCoCartesian

/-- `diagramUnderProjection` on any standard simplex `Δ[m]` is a left fibration. -/
theorem diagramUnderProjection_stdSimplex_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q) :
    LeftFibration (diagramUnderProjection Q (Δ[m] : SSet.{u}) a) :=
  diagramUnderProjection_leftFibration_of_innerAnodyne_corners Q (Δ[m] : SSet.{u}) a
    (fun s i hi ↦ representableProjectionHornCornerMap_innerAnodyne m s i hi)

/-- `diagramUnderRestriction` along `(∂Δ[m+1]).ι` is a left fibration. -/
theorem diagramUnderRestriction_boundary_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (m : ℕ) (a : (Δ[m + 1] : SSet.{u}) ⟶ Q) :
    LeftFibration (diagramUnderRestriction (SSet.boundary.{u} (m + 1)).ι a) :=
  diagramUnderRestriction_boundary_leftFibration_of_normalized_corners Q m a
    (fun s i hi ↦ normalizedJoinBoundaryHornCornerMap_innerAnodyne m s i hi)

lemma leftFibration_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [LeftFibration f] [LeftFibration g] :
    LeftFibration (f ≫ g) := by
  refine ⟨fun A B i hi ↦ ?_⟩
  have : HasLiftingProperty i f := LeftFibration.mem i hi
  have : HasLiftingProperty i g := LeftFibration.mem i hi
  infer_instance

lemma leftFibration_of_iso_left {X X' Y : SSet.{u}} (e : X ≅ X') (p : X' ⟶ Y)
    [LeftFibration p] : LeftFibration (e.hom ≫ p) := by
  refine ⟨fun A B i hi ↦ ?_⟩
  have : HasLiftingProperty i p := LeftFibration.mem i hi
  have : HasLiftingProperty i e.hom := by
    refine ⟨fun {f g} sq ↦ ⟨⟨⟨g ≫ e.inv, by
      rw [← Category.assoc, ← sq.w, Category.assoc, Iso.hom_inv_id, Category.comp_id], by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩⟩⟩
  infer_instance

lemma leftFibration_of_iso_right {X Y Y' : SSet.{u}} (p : X ⟶ Y) (e : Y ≅ Y')
    [LeftFibration p] : LeftFibration (p ≫ e.hom) := by
  refine ⟨fun A B i hi ↦ ?_⟩
  have : HasLiftingProperty i p := LeftFibration.mem i hi
  have : HasLiftingProperty i e.hom := by
    refine ⟨fun {f g} sq ↦ ⟨⟨⟨g ≫ e.inv, by
      rw [← Category.assoc, ← sq.w, Category.assoc, Iso.hom_inv_id, Category.comp_id], by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩⟩⟩
  infer_instance

lemma diagramUnderSlice_eqToHom_transpose
    {Q K L : SSet.{u}} {a a' : K ⟶ Q} (ha : a = a')
    (f : L ⟶ diagramUnderSlice Q K a) :
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
    ((relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj Q) L
      (emptyAugmentation.{u}.map a'))
        (f ≫ eqToHom (congrArg (diagramUnderSlice Q K) ha))).1 =
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj Q) L
        (emptyAugmentation.{u}.map a)) f).1 := by
  subst ha; simp

lemma diagramUnderRestriction_comp {Q K'' K' K : SSet.{u}}
    (j₁ : K'' ⟶ K') (j₂ : K' ⟶ K) (a : K ⟶ Q) :
    diagramUnderRestriction (j₁ ≫ j₂) a =
      diagramUnderRestriction j₂ a ≫
        diagramUnderRestriction j₁ (j₂ ≫ a) ≫
        eqToHom (congrArg (diagramUnderSlice Q K'') (Category.assoc j₁ j₂ a).symm) := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K)
    (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K')
    (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K'')
    (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
  apply (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj K'') (emptyAugmentation.{u}.obj Q)
    (diagramUnderSlice Q K a) (emptyAugmentation.{u}.map ((j₁ ≫ j₂) ≫ a))).injective
  apply Subtype.ext
  have hL := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction
    (j₁ ≫ j₂) a (𝟙 (diagramUnderSlice Q K a))
  rw [Category.id_comp] at hL
  rw [hL]
  rw [← Category.assoc, diagramUnderSlice_eqToHom_transpose (Category.assoc j₁ j₂ a).symm]
  rw [relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction j₁ (j₂ ≫ a)]
  have h2 := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction
    j₂ a (𝟙 (diagramUnderSlice Q K a))
  rw [Category.id_comp] at h2
  rw [h2, ← Category.assoc]
  congr 1
  have hmap := (augmentedDayTensorRight (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))).map_comp
    (emptyAugmentation.{u}.map j₁) (emptyAugmentation.{u}.map j₂)
  rw [← Functor.map_comp] at hmap
  simpa [augmentedDayTensorRight_map] using hmap

lemma diagramUnderRestriction_id {Q K : SSet.{u}} (a : K ⟶ Q) :
    diagramUnderRestriction (𝟙 K) a =
      eqToHom (congrArg (diagramUnderSlice Q K) (Category.id_comp a).symm) := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K)
    (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
  apply (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj Q)
    (diagramUnderSlice Q K a) (emptyAugmentation.{u}.map (𝟙 K ≫ a))).injective
  apply Subtype.ext
  have hL := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction
    (𝟙 K) a (𝟙 (diagramUnderSlice Q K a))
  rw [Category.id_comp (diagramUnderRestriction (𝟙 K) a)] at hL
  rw [hL]
  have hR := diagramUnderSlice_eqToHom_transpose (Category.id_comp a).symm
    (𝟙 (diagramUnderSlice Q K a))
  rw [Category.id_comp (eqToHom _)] at hR
  rw [hR]
  have hid : CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map (𝟙 K))
      (𝟙 (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))) = 𝟙 _ := by
    rw [emptyAugmentation.map_id, ← augmentedDayTensorRight_map,
      CategoryTheory.Functor.map_id]; rfl
  rw [hid, Category.id_comp]

lemma diagramUnderRestriction_comp_projection {Q K' K : SSet.{u}}
    (j : K' ⟶ K) (a : K ⟶ Q) :
    diagramUnderRestriction j a ≫ diagramUnderProjection Q K' (j ≫ a) =
      diagramUnderProjection Q K a := by
  rw [diagramUnderProjection_comp_eq_fixedBaseCone]
  have hproj : diagramUnderProjection Q K a =
      simplicialJoinRightInclusion K (diagramUnderSlice Q K a) ≫
        forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv
            (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj Q)
            (diagramUnderSlice Q K a) (emptyAugmentation.{u}.map a))
              (𝟙 (diagramUnderSlice Q K a))).1 := rfl
  rw [hproj]
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K)
    (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K')
    (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
  have hres := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction
    j a (𝟙 (diagramUnderSlice Q K a))
  rw [Category.id_comp] at hres
  rw [hres, Functor.map_comp, ← Category.assoc]
  congr 1
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let F := emptyAugmentation.{u}.obj K
  let F' := emptyAugmentation.{u}.obj K'
  let G := emptyAugmentation.{u}.obj (diagramUnderSlice Q K a)
  let uF := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K)
  let uF' := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K')
  have hunit : (augmentedDayConvolution F' G).unit ≫
      Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ)
        (CategoryTheory.MonoidalCategory.DayConvolution.map (emptyAugmentation.{u}.map j) (𝟙 G)) =
      ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
          (CategoryTheory.Prod.mkHom (emptyAugmentation.{u}.map j) (𝟙 G))) ≫
        (augmentedDayConvolution F G).unit := by
    unfold CategoryTheory.MonoidalCategory.DayConvolution.map
    exact Functor.descOfIsLeftKanExtension_fac _ _ _ _
  have hpt := congrArg (fun f ↦ f (uF'.default, x))
    (congrArg (fun η ↦ η.app (op WithInitial.star, AugmentedSimplexCategory.inclusion.op.obj U)) hunit)
  have hpair :
      ((F.obj (op WithInitial.star) ◁ 𝟙 (G.obj (op (AugmentedSimplexCategory.inclusion.obj U.unop))))
        (((emptyAugmentation.{u}.map j).app (op WithInitial.star) ▷
          G.obj (op (AugmentedSimplexCategory.inclusion.obj U.unop))) (uF'.default, x))) =
      (uF.default, x) := by
    change ((emptyAugmentation.{u}.map j).app (op WithInitial.star) uF'.default, x) = (uF.default, x)
    exact congrArg (·, x) (uF.uniq _)
  dsimp [simplicialJoinRightInclusion] at hpt ⊢
  rw [hpair] at hpt
  exact hpt

private lemma diagramUnderRestriction_eq_comp_eqToHom {Q K' K : SSet.{u}}
    {j₁ j₂ : K' ⟶ K} (hj : j₁ = j₂) (a : K ⟶ Q) :
    diagramUnderRestriction j₁ a ≫
        eqToHom (congrArg (diagramUnderSlice Q K') (congrArg (· ≫ a) hj)) =
      diagramUnderRestriction j₂ a := by
  subst hj; simp

private def diagramUnderSlicePushoutLift
    (Q : SSet.{u}) {K₀ K₁ K₂ K₃ L : SSet.{u}}
    {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {inl : K₁ ⟶ K₃} {inr : K₂ ⟶ K₃}
    (hpo : IsPushout f g inl inr) (a : K₃ ⟶ Q)
    (fst : L ⟶ diagramUnderSlice Q K₁ (inl ≫ a))
    (snd : L ⟶ diagramUnderSlice Q K₂ (inr ≫ a))
    (hcond : fst ≫ diagramUnderRestriction f (inl ≫ a) =
      snd ≫ diagramUnderRestriction g (inr ≫ a) ≫
        eqToHom (congrArg (diagramUnderSlice Q K₀)
          (by rw [← Category.assoc, hpo.w.symm, Category.assoc]))) :
    L ⟶ diagramUnderSlice Q K₃ a := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₀) (emptyAugmentation.{u}.obj L)
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₁) (emptyAugmentation.{u}.obj L)
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₂) (emptyAugmentation.{u}.obj L)
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj L)
  let c₁ := (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj K₁) (emptyAugmentation.{u}.obj Q) L
    (emptyAugmentation.{u}.map (inl ≫ a))) fst
  let c₂ := (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj K₂) (emptyAugmentation.{u}.obj Q) L
    (emptyAugmentation.{u}.map (inr ≫ a))) snd
  have hs₀ := emptyAugmentation_map_isPushout hpo
  have hpo_join := hs₀.map (augmentedDayTensorRight (emptyAugmentation.{u}.obj L))
  have hw_a : g ≫ inr ≫ a = f ≫ inl ≫ a := by rw [← Category.assoc, ← hpo.w, Category.assoc]
  have hcompat :
      (augmentedDayTensorRight (emptyAugmentation.{u}.obj L)).map (emptyAugmentation.{u}.map f) ≫ c₁.1 =
      (augmentedDayTensorRight (emptyAugmentation.{u}.obj L)).map (emptyAugmentation.{u}.map g) ≫ c₂.1 := by
    rw [augmentedDayTensorRight_map, augmentedDayTensorRight_map]
    have h1 := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction f (inl ≫ a) fst
    have h2 := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction g (inr ≫ a) snd
    rw [← h1, ← h2]
    have h3 := diagramUnderSlice_eqToHom_transpose hw_a (snd ≫ diagramUnderRestriction g (inr ≫ a))
    rw [Category.assoc] at h3
    rw [← h3, ← hcond]
  let c₃ : CategoryTheory.MonoidalCategory.DayConvolution.convolution
      (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj L) ⟶
      emptyAugmentation.{u}.obj Q :=
    hpo_join.desc c₁.1 c₂.1 hcompat
  refine (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj Q) L
    (emptyAugmentation.{u}.map a)).symm ⟨c₃, ?_⟩
  apply Subtype.ext
  funext j
  have hpo_j := hs₀.map ((evaluation _ _).obj j)
  apply hpo_j.hom_ext
  · have hpre := augmentedDayHomEquiv_precomp_left (emptyAugmentation.{u}.map inl) c₃
    have hpre_pt := congrFun (congrArg (fun η ↦ η.app (op WithInitial.star)) hpre)
      (emptyAugmentationStarPoint L)
    have hinl : CategoryTheory.MonoidalCategory.DayConvolution.map
          (emptyAugmentation.{u}.map inl) (𝟙 (emptyAugmentation.{u}.obj L)) ≫ c₃ = c₁.1 := by
      rw [← augmentedDayTensorRight_map]; exact hpo_join.inl_desc c₁.1 c₂.1 hcompat
    rw [hinl, c₁.2] at hpre_pt
    have hcomp_j := congrArg (fun x ↦ x.1 j) hpre_pt
    have hstar := augmentedDayInternalHomPre_starOfMap (emptyAugmentation.{u}.map inl)
      (emptyAugmentation.{u}.map a)
    rw [← Functor.map_comp] at hstar
    have hstar_j := congrArg (fun x ↦ x.1 j) hstar
    exact hcomp_j.symm.trans hstar_j.symm
  · have hpre := augmentedDayHomEquiv_precomp_left (emptyAugmentation.{u}.map inr) c₃
    have hpre_pt := congrFun (congrArg (fun η ↦ η.app (op WithInitial.star)) hpre)
      (emptyAugmentationStarPoint L)
    have hinr : CategoryTheory.MonoidalCategory.DayConvolution.map
          (emptyAugmentation.{u}.map inr) (𝟙 (emptyAugmentation.{u}.obj L)) ≫ c₃ = c₂.1 := by
      rw [← augmentedDayTensorRight_map]; exact hpo_join.inr_desc c₁.1 c₂.1 hcompat
    rw [hinr, c₂.2] at hpre_pt
    have hcomp_j := congrArg (fun x ↦ x.1 j) hpre_pt
    have hstar := augmentedDayInternalHomPre_starOfMap (emptyAugmentation.{u}.map inr)
      (emptyAugmentation.{u}.map a)
    rw [← Functor.map_comp] at hstar
    have hstar_j := congrArg (fun x ↦ x.1 j) hstar
    exact hcomp_j.symm.trans hstar_j.symm

private lemma diagramUnderSlicePushoutLift_transpose
    (Q : SSet.{u}) {K₀ K₁ K₂ K₃ L : SSet.{u}}
    {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {inl : K₁ ⟶ K₃} {inr : K₂ ⟶ K₃}
    (hpo : IsPushout f g inl inr) (a : K₃ ⟶ Q)
    (fst : L ⟶ diagramUnderSlice Q K₁ (inl ≫ a))
    (snd : L ⟶ diagramUnderSlice Q K₂ (inr ≫ a))
    (hcond : fst ≫ diagramUnderRestriction f (inl ≫ a) =
      snd ≫ diagramUnderRestriction g (inr ≫ a) ≫
        eqToHom (congrArg (diagramUnderSlice Q K₀)
          (by rw [← Category.assoc, hpo.w.symm, Category.assoc]))) :
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₁) (emptyAugmentation.{u}.obj L)
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₂) (emptyAugmentation.{u}.obj L)
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj L)
    (CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.{u}.map inl) (𝟙 (emptyAugmentation.{u}.obj L)) ≫
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj Q) L
        (emptyAugmentation.{u}.map a))
          (diagramUnderSlicePushoutLift Q hpo a fst snd hcond)).1 =
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj K₁) (emptyAugmentation.{u}.obj Q) L
        (emptyAugmentation.{u}.map (inl ≫ a))) fst).1) ∧
    (CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.{u}.map inr) (𝟙 (emptyAugmentation.{u}.obj L)) ≫
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj Q) L
        (emptyAugmentation.{u}.map a))
          (diagramUnderSlicePushoutLift Q hpo a fst snd hcond)).1 =
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj K₂) (emptyAugmentation.{u}.obj Q) L
        (emptyAugmentation.{u}.map (inr ≫ a))) snd).1) := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₁) (emptyAugmentation.{u}.obj L)
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₂) (emptyAugmentation.{u}.obj L)
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj L)
  unfold diagramUnderSlicePushoutLift
  rw [Equiv.apply_symm_apply]
  dsimp only
  constructor
  · rw [← augmentedDayTensorRight_map]
    exact ((emptyAugmentation_map_isPushout hpo).map
      (augmentedDayTensorRight (emptyAugmentation.{u}.obj L))).inl_desc _ _ _
  · rw [← augmentedDayTensorRight_map]
    exact ((emptyAugmentation_map_isPushout hpo).map
      (augmentedDayTensorRight (emptyAugmentation.{u}.obj L))).inr_desc _ _ _

/-- For any pushout square of diagram shapes, `diagramUnderSlice` turns it into a pullback square. -/
theorem diagramUnderSlice_isPullback_of_isPushout
    (Q : SSet.{u}) {K₀ K₁ K₂ K₃ : SSet.{u}}
    {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {inl : K₁ ⟶ K₃} {inr : K₂ ⟶ K₃}
    (hpo : IsPushout f g inl inr) (a : K₃ ⟶ Q) :
    IsPullback
      (diagramUnderRestriction inl a)
      (diagramUnderRestriction inr a)
      (diagramUnderRestriction f (inl ≫ a))
      (diagramUnderRestriction g (inr ≫ a) ≫
        eqToHom (congrArg (diagramUnderSlice Q K₀)
          (by rw [← Category.assoc, hpo.w.symm, Category.assoc]))) := by
  have hw_a : g ≫ inr ≫ a = f ≫ inl ≫ a := by rw [← Category.assoc, ← hpo.w, Category.assoc]
  have hw : diagramUnderRestriction inl a ≫ diagramUnderRestriction f (inl ≫ a) =
      diagramUnderRestriction inr a ≫
        (diagramUnderRestriction g (inr ≫ a) ≫
          eqToHom (congrArg (diagramUnderSlice Q K₀) hw_a)) := by
    have h1 := diagramUnderRestriction_comp f inl a
    have h2 := diagramUnderRestriction_comp g inr a
    have heq1 : diagramUnderRestriction (f ≫ inl) a ≫
        eqToHom (congrArg (diagramUnderSlice Q K₀) (Category.assoc f inl a)) =
        diagramUnderRestriction inl a ≫ diagramUnderRestriction f (inl ≫ a) := by
      rw [h1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have heq2 : diagramUnderRestriction (g ≫ inr) a ≫
        eqToHom (congrArg (diagramUnderSlice Q K₀) ((Category.assoc g inr a).trans hw_a)) =
        diagramUnderRestriction inr a ≫ diagramUnderRestriction g (inr ≫ a) ≫
          eqToHom (congrArg (diagramUnderSlice Q K₀) hw_a) := by
      rw [h2, Category.assoc, Category.assoc, eqToHom_trans]
    rw [← heq1, ← heq2]
    have h3 := diagramUnderRestriction_eq_comp_eqToHom hpo.w a
    rw [← h3]
    simp only [Category.assoc, eqToHom_trans]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ diagramUnderSlicePushoutLift Q hpo a s.fst s.snd s.condition)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · apply (relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj K₁) (emptyAugmentation.{u}.obj Q) s.pt
      (emptyAugmentation.{u}.map (inl ≫ a))).injective
    apply Subtype.ext
    rw [relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction]
    exact (diagramUnderSlicePushoutLift_transpose Q hpo a s.fst s.snd s.condition).1
  · apply (relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj K₂) (emptyAugmentation.{u}.obj Q) s.pt
      (emptyAugmentation.{u}.map (inr ≫ a))).injective
    apply Subtype.ext
    rw [relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction]
    exact (diagramUnderSlicePushoutLift_transpose Q hpo a s.fst s.snd s.condition).2
  · apply (relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj K₃) (emptyAugmentation.{u}.obj Q) s.pt
      (emptyAugmentation.{u}.map a)).injective
    apply Subtype.ext
    have hpo_join := (emptyAugmentation_map_isPushout hpo).map
      (augmentedDayTensorRight (emptyAugmentation.{u}.obj s.pt))
    have ht := diagramUnderSlicePushoutLift_transpose Q hpo a s.fst s.snd s.condition
    apply hpo_join.hom_ext
    · rw [augmentedDayTensorRight_map, ht.1,
        ← relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction, hm₁]
    · rw [augmentedDayTensorRight_map, ht.2,
        ← relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction, hm₂]

lemma diagramUnderRestriction_leftFibration_of_isPushout
    (Q : SSet.{u}) {K₀ K₁ K₂ K₃ : SSet.{u}}
    {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {inl : K₁ ⟶ K₃} {inr : K₂ ⟶ K₃}
    (hpo : IsPushout f g inl inr) (a : K₃ ⟶ Q)
    [LeftFibration (diagramUnderRestriction f (inl ≫ a))] :
    LeftFibration (diagramUnderRestriction inr a) :=
  leftFibration_of_isPullback (diagramUnderSlice_isPullback_of_isPushout Q hpo a).flip

lemma diagramUnderRestriction_leftFibration_of_comp
    {Q K'' K' K : SSet.{u}} (j₁ : K'' ⟶ K') (j₂ : K' ⟶ K) (a : K ⟶ Q)
    [LeftFibration (diagramUnderRestriction j₂ a)]
    [LeftFibration (diagramUnderRestriction j₁ (j₂ ≫ a))] :
    LeftFibration (diagramUnderRestriction (j₁ ≫ j₂) a) := by
  rw [diagramUnderRestriction_comp j₁ j₂ a]
  have : LeftFibration (diagramUnderRestriction j₁ (j₂ ≫ a) ≫
      eqToHom (congrArg (diagramUnderSlice Q K'') (Category.assoc j₁ j₂ a).symm)) :=
    leftFibration_of_iso_right _
      (eqToIso (congrArg (diagramUnderSlice Q K'') (Category.assoc j₁ j₂ a).symm))
  exact leftFibration_comp _ _

lemma diagramUnderRestriction_leftFibration_of_eq
    {Q K' K : SSet.{u}} {j₁ j₂ : K' ⟶ K} (hj : j₁ = j₂) (a : K ⟶ Q)
    [LeftFibration (diagramUnderRestriction j₁ a)] :
    LeftFibration (diagramUnderRestriction j₂ a) := by
  subst hj; infer_instance

lemma diagramUnderRestriction_iso_leftFibration
    {Q K' K : SSet.{u}} (e : K' ≅ K) (a : K ⟶ Q) :
    LeftFibration (diagramUnderRestriction e.hom a) := by
  have heq : IsIso (diagramUnderRestriction e.hom a) := by
    refine ⟨diagramUnderRestriction e.inv (e.hom ≫ a) ≫
        eqToHom (congrArg (diagramUnderSlice Q K) (by rw [← Category.assoc, e.inv_hom_id, Category.id_comp])),
      ?_, ?_⟩
    · have h1 := diagramUnderRestriction_comp e.inv e.hom a
      have h2 := diagramUnderRestriction_id a
      have h3 := diagramUnderRestriction_eq_comp_eqToHom e.inv_hom_id a
      have hcomp : diagramUnderRestriction e.hom a ≫ diagramUnderRestriction e.inv (e.hom ≫ a) ≫
          eqToHom (congrArg (diagramUnderSlice Q K) (Category.assoc e.inv e.hom a).symm) =
          diagramUnderRestriction (e.inv ≫ e.hom) a := h1.symm
      rw [← h3] at h2
      have h4 : diagramUnderRestriction (e.inv ≫ e.hom) a ≫
          eqToHom (congrArg (diagramUnderSlice Q K) (by rw [e.inv_hom_id, Category.id_comp])) = 𝟙 _ := by
        have := congrArg (· ≫ eqToHom (congrArg (diagramUnderSlice Q K) (Category.id_comp a))) h2
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
      rw [← hcomp] at h4
      simpa only [Category.assoc, eqToHom_trans] using h4
    · have h1 := diagramUnderRestriction_comp e.hom e.inv (e.hom ≫ a)
      have h2 := diagramUnderRestriction_id (e.hom ≫ a)
      have h3 := diagramUnderRestriction_eq_comp_eqToHom e.hom_inv_id (e.hom ≫ a)
      rw [← h3] at h2
      have h4 : diagramUnderRestriction (e.hom ≫ e.inv) (e.hom ≫ a) ≫
          eqToHom (congrArg (diagramUnderSlice Q K') (by rw [e.hom_inv_id, Category.id_comp])) = 𝟙 _ := by
        have := congrArg (· ≫ eqToHom (congrArg (diagramUnderSlice Q K') (Category.id_comp (e.hom ≫ a)))) h2
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
      have h5 : eqToHom (congrArg (diagramUnderSlice Q K) (by rw [← Category.assoc, e.inv_hom_id, Category.id_comp])) ≫
          diagramUnderRestriction e.hom a =
          diagramUnderRestriction e.hom (e.inv ≫ e.hom ≫ a) ≫
          eqToHom (congrArg (diagramUnderSlice Q K') (by rw [← Category.assoc, e.hom_inv_id, Category.id_comp])) := by
        generalize_proofs p1 p2
        have h : e.inv ≫ e.hom ≫ a = a := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
        revert p1 p2; rw [h]; intro p1 p2; simp
      rw [Category.assoc, h5, ← Category.assoc]
      rw [h1] at h4
      simpa only [Category.assoc, eqToHom_trans] using h4
  refine ⟨fun A B i hi ↦ ?_⟩
  refine ⟨fun {f g} sq ↦ ⟨⟨⟨g ≫ inv (diagramUnderRestriction e.hom a), by
    rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id], by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩⟩⟩

/-- The diagram under-slice of an initial simplicial set is canonically isomorphic to `Q`
via `diagramUnderProjection`. -/
def diagramUnderSlice_isInitial_iso (Q X : SSet.{u}) (hX : Limits.IsInitial X) (a : X ⟶ Q) :
    diagramUnderSlice Q X a ≅ Q := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q)
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj X)
    (emptyAugmentation.{u}.obj (diagramUnderSlice Q X a))
  let hU : CategoryTheory.MonoidalCategory.DayConvolutionUnit augmentedYonedaStar.{u} :=
    augmentedYonedaStarDayConvolutionUnit.{u}
  let eF : emptyAugmentation.{u}.obj X ≅ augmentedYonedaStar.{u} :=
    emptyAugmentationInitialIso X hX
  let _ : CategoryTheory.MonoidalCategory.DayConvolutionUnit (emptyAugmentation.{u}.obj X) :=
    dayConvolutionUnitOfIso eF hU
  let eQ : CategoryTheory.MonoidalCategory.DayConvolution.convolution
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q) ≅ emptyAugmentation.{u}.obj Q :=
    CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitor
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q)
  let invMap : Q ⟶ diagramUnderSlice Q X a :=
    (relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q) Q
      (emptyAugmentation.{u}.map a)).symm ⟨eQ.hom, by
        apply Subtype.ext
        funext j
        cases j with
        | op j =>
          cases j with
          | star =>
            have uQ := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
            apply ConcreteCategory.hom_ext
            intro x
            exact (uQ.uniq _).trans (uQ.uniq _).symm
          | of m =>
            apply ConcreteCategory.hom_ext
            intro x
            exact PEmpty.elim ((hX.to ((Functor.const _).obj PEmpty)).app (op m) x)⟩
  refine
    { hom := diagramUnderProjection Q X a
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q)
      (diagramUnderSlice Q X a) (emptyAugmentation.{u}.map a)).injective
    apply Subtype.ext
    rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    let eS := CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitor
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj (diagramUnderSlice Q X a))
    have hinv := simplicialJoinRightInclusion_initial_iso_hom X hX (diagramUnderSlice Q X a)
    have hinvQ := simplicialJoinRightInclusion_initial_iso_hom X hX Q
    have hisoS : IsIso (simplicialJoinRightInclusion X (diagramUnderSlice Q X a)) := by
      refine ⟨(simplicialJoinInitialIso X hX (diagramUnderSlice Q X a)).hom, hinv, ?_⟩
      have h1 : (simplicialJoinInitialIso X hX (diagramUnderSlice Q X a)).hom ≫
          simplicialJoinRightInclusion X (diagramUnderSlice Q X a) ≫
          (simplicialJoinInitialIso X hX (diagramUnderSlice Q X a)).hom =
          (simplicialJoinInitialIso X hX (diagramUnderSlice Q X a)).hom := by
        rw [hinv, Category.comp_id]
      exact (cancel_mono (simplicialJoinInitialIso X hX (diagramUnderSlice Q X a)).hom).mp
        (by simpa [Category.assoc] using h1)
    have hnat : CategoryTheory.MonoidalCategory.DayConvolution.map
          (𝟙 (emptyAugmentation.{u}.obj X))
          (emptyAugmentation.{u}.map (diagramUnderProjection Q X a)) ≫ eQ.hom =
        eS.hom ≫ emptyAugmentation.{u}.map (diagramUnderProjection Q X a) := by
      apply NatTrans.ext
      funext j
      cases j with
      | op j =>
        cases j with
        | star =>
          have uQ := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
          apply ConcreteCategory.hom_ext; intro x
          exact (uQ.uniq _).trans (uQ.uniq _).symm
        | of m =>
          have heq_f : forgetAugmentation.{u}.map
              (CategoryTheory.MonoidalCategory.DayConvolution.map
                (𝟙 (emptyAugmentation.{u}.obj X))
                (emptyAugmentation.{u}.map (diagramUnderProjection Q X a)) ≫ eQ.hom) =
              forgetAugmentation.{u}.map
                (eS.hom ≫ emptyAugmentation.{u}.map (diagramUnderProjection Q X a)) := by
            rw [← cancel_epi (simplicialJoinRightInclusion X (diagramUnderSlice Q X a))]
            rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
            have h1 : forgetAugmentation.{u}.map eS.hom =
                (simplicialJoinInitialIso X hX (diagramUnderSlice Q X a)).hom := rfl
            have h2 : forgetAugmentation.{u}.map eQ.hom =
                (simplicialJoinInitialIso X hX Q).hom := rfl
            have h3 : forgetAugmentation.{u}.map (emptyAugmentation.{u}.map (diagramUnderProjection Q X a)) =
                diagramUnderProjection Q X a := rfl
            rw [h1, h2, h3, hinv, Category.id_comp]
            have hnatR : diagramUnderProjection Q X a ≫ simplicialJoinRightInclusion X Q =
                simplicialJoinRightInclusion X (diagramUnderSlice Q X a) ≫
                  forgetAugmentation.{u}.map
                    (CategoryTheory.MonoidalCategory.DayConvolution.map
                      (𝟙 (emptyAugmentation.{u}.obj X))
                      (emptyAugmentation.{u}.map (diagramUnderProjection Q X a))) := by
              apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
              let F := emptyAugmentation.{u}.obj X
              let G1 := emptyAugmentation.{u}.obj (diagramUnderSlice Q X a)
              let G2 := emptyAugmentation.{u}.obj Q
              let uF := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X)
              have hunit : (augmentedDayConvolution F G1).unit ≫
                  Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ)
                    (CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F)
                      (emptyAugmentation.{u}.map (diagramUnderProjection Q X a))) =
                  ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
                      (CategoryTheory.Prod.mkHom (𝟙 F)
                        (emptyAugmentation.{u}.map (diagramUnderProjection Q X a)))) ≫
                    (augmentedDayConvolution F G2).unit := by
                unfold CategoryTheory.MonoidalCategory.DayConvolution.map
                exact Functor.descOfIsLeftKanExtension_fac _ _ _ _
              have hpt := congrArg (fun f ↦ f (uF.default, y))
                (congrArg (fun η ↦ η.app (op WithInitial.star,
                  AugmentedSimplexCategory.inclusion.op.obj U)) hunit)
              exact hpt.symm
            rw [← hnatR, Category.assoc, hinvQ, Category.comp_id]
          exact congrArg (fun η ↦ η.app (op m)) heq_f
    change CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj X))
        (emptyAugmentation.{u}.map (diagramUnderProjection Q X a)) ≫ eQ.hom = _
    rw [hnat]
    apply NatTrans.ext
    funext j
    cases j with
    | op j =>
      cases j with
      | star =>
        have uQ := (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
        apply ConcreteCategory.hom_ext; intro x
        exact (uQ.uniq _).trans (uQ.uniq _).symm
      | of m =>
        have heq_f : forgetAugmentation.{u}.map
            (eS.hom ≫ emptyAugmentation.{u}.map (diagramUnderProjection Q X a)) =
            forgetAugmentation.{u}.map
              ((relativeDaySliceOverMapFixedBaseEquiv
                (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q)
                (diagramUnderSlice Q X a) (emptyAugmentation.{u}.map a))
                  (𝟙 (diagramUnderSlice Q X a))).1 := by
          rw [← cancel_epi (simplicialJoinRightInclusion X (diagramUnderSlice Q X a))]
          rw [Functor.map_comp, ← Category.assoc]
          have h1 : forgetAugmentation.{u}.map eS.hom =
              (simplicialJoinInitialIso X hX (diagramUnderSlice Q X a)).hom := rfl
          have h3 : forgetAugmentation.{u}.map (emptyAugmentation.{u}.map (diagramUnderProjection Q X a)) =
              diagramUnderProjection Q X a := rfl
          rw [h1, h3, hinv, Category.id_comp]
          rfl
        exact congrArg (fun η ↦ η.app (op m)) heq_f
  · rw [diagramUnderProjection_comp_eq_fixedBaseCone]
    dsimp only [invMap]
    rw [Equiv.apply_symm_apply]
    exact simplicialJoinRightInclusion_initial_iso_hom X hX Q

lemma diagramUnderRestriction_isInitial_leftFibration
    (Q K X : SSet.{u}) [SSet.Quasicategory Q] (hX : Limits.IsInitial X)
    (j : X ⟶ K) (a : K ⟶ Q)
    [LeftFibration (diagramUnderProjection Q K a)] :
    LeftFibration (diagramUnderRestriction j a) := by
  have hcomp : diagramUnderRestriction j a ≫ (diagramUnderSlice_isInitial_iso Q X hX (j ≫ a)).hom =
      diagramUnderProjection Q K a :=
    diagramUnderRestriction_comp_projection j a
  have : diagramUnderRestriction j a =
      diagramUnderProjection Q K a ≫ (diagramUnderSlice_isInitial_iso Q X hX (j ≫ a)).inv := by
    rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this]
  exact leftFibration_of_iso_right _ (diagramUnderSlice_isInitial_iso Q X hX (j ≫ a)).symm

/-- For any two subcomplexes `A, B : X.Subcomplex`, `A ⊔ B` is the pushout of `A` and `B`
over `A ⊓ B`. -/
lemma subcomplex_sup_isPushout {X : SSet.{u}} (A B : X.Subcomplex) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) := by
  classical
  have hw : SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A) ≫
        SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B) =
      SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ≫
        SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B) := by
    ext U x; rfl
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · refine
      { app := fun U ↦ TypeCat.ofHom fun x ↦
          if hA : x.1 ∈ A.obj U then s.inl.app U ⟨x.1, hA⟩
          else s.inr.app U ⟨x.1, x.2.resolve_left hA⟩
        naturality := fun U V f ↦ by
          apply ConcreteCategory.hom_ext
          intro x
          dsimp
          by_cases hU : x.1 ∈ A.obj U
          · have hV : X.map f x.1 ∈ A.obj V := A.map f hU
            simp only [hU, hV, ↓reduceDIte]
            exact ConcreteCategory.congr_hom (s.inl.naturality f) ⟨x.1, hU⟩
          · have hBU : x.1 ∈ B.obj U := x.2.resolve_left hU
            have hBV : X.map f x.1 ∈ B.obj V := B.map f hBU
            by_cases hV : X.map f x.1 ∈ A.obj V
            · simp only [hU, hV, ↓reduceDIte]
              have hc := ConcreteCategory.congr_hom (congrArg (fun η ↦ η.app V) s.condition)
                ⟨X.map f x.1, ⟨hV, hBV⟩⟩
              exact hc.trans (ConcreteCategory.congr_hom (s.inr.naturality f) ⟨x.1, hBU⟩)
            · simp only [hU, hV, ↓reduceDIte]
              exact ConcreteCategory.congr_hom (s.inr.naturality f) ⟨x.1, hBU⟩ }
  · ext U x
    change (if hA : x.1 ∈ A.obj U then s.inl.app U ⟨x.1, hA⟩ else _) = s.inl.app U x
    simp only [x.2, ↓reduceDIte]; rfl
  · ext U x
    change (if hA : x.1 ∈ A.obj U then s.inl.app U ⟨x.1, hA⟩ else s.inr.app U _) = s.inr.app U x
    by_cases hA : x.1 ∈ A.obj U
    · simp only [hA, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (congrArg (fun η ↦ η.app U) s.condition) ⟨x.1, ⟨hA, x.2⟩⟩
    · simp only [hA, ↓reduceDIte]; rfl
  · ext U x
    change m.app U x = if hA : x.1 ∈ A.obj U then s.inl.app U ⟨x.1, hA⟩ else _
    by_cases hA : x.1 ∈ A.obj U
    · simp only [hA, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (congrArg (fun η ↦ η.app U) hm₁) ⟨x.1, hA⟩
    · simp only [hA, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (congrArg (fun η ↦ η.app U) hm₂) ⟨x.1, x.2.resolve_left hA⟩

/-- Helper: `diagramUnderRestriction` along `δ i : Δ[0] ⟶ Δ[1]` is a left fibration. -/
theorem diagramUnderRestriction_delta_one_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (i : Fin 2) (a : (Δ[1] : SSet.{u}) ⟶ Q) :
    LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ i) a) := by
  let A : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face ({0} : Finset (Fin 2))
  let B : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face ({1} : Finset (Fin 2))
  have hsup : A ⊔ B = SSet.boundary.{u} 1 := by
    ext ⟨⟨d⟩⟩ x
    change (x ∈ A.obj (op ⦋d⦌) ∨ x ∈ B.obj (op ⦋d⦌)) ↔
      ¬ Function.Surjective (SSet.stdSimplex.objEquiv x).toOrderHom
    rw [SSet.stdSimplex.mem_face_iff, SSet.stdSimplex.mem_face_iff]
    constructor
    · rintro (h0 | h1) hsurj
      · obtain ⟨k, hk⟩ := hsurj 1
        have := h0 k
        simp only [Finset.mem_singleton] at this
        exact absurd (this.symm.trans hk) (by decide)
      · obtain ⟨k, hk⟩ := hsurj 0
        have := h1 k
        simp only [Finset.mem_singleton] at this
        exact absurd (this.symm.trans hk) (by decide)
    · intro hnsurj
      by_contra h
      have h0 : ∃ k, (SSet.stdSimplex.objEquiv x).toOrderHom k ≠ 0 := by
        by_contra h'
        apply h; left
        intro k
        simp only [Finset.mem_singleton]
        by_contra hne; exact h' ⟨k, hne⟩
      have h1 : ∃ k, (SSet.stdSimplex.objEquiv x).toOrderHom k ≠ 1 := by
        by_contra h'
        apply h; right
        intro k
        simp only [Finset.mem_singleton]
        by_contra hne; exact h' ⟨k, hne⟩
      obtain ⟨k0, hk0⟩ := h0
      obtain ⟨k1, hk1⟩ := h1
      apply hnsurj
      intro j
      fin_cases j
      · refine ⟨k1, ?_⟩; dsimp; cases h : (SSet.stdSimplex.objEquiv x).toOrderHom k1 using Fin.cases with
        | zero => rfl
        | succ j => fin_cases j; exact absurd h hk1
      · refine ⟨k0, ?_⟩; dsimp; cases h : (SSet.stdSimplex.objEquiv x).toOrderHom k0 using Fin.cases with
        | zero => exact absurd h hk0
        | succ j => fin_cases j; rfl
  have hinf : IsInitial (A ⊓ B).toSSet := by
    have hbot : ∀ (U : SimplexCategoryᵒᵖ) (x : (A ⊓ B).toSSet.obj U), False := by
      intro ⟨⟨d⟩⟩ x
      have h0 := (SSet.stdSimplex.mem_face_iff _ _).mp x.2.1 (0 : Fin (d + 1))
      have h1 := (SSet.stdSimplex.mem_face_iff _ _).mp x.2.2 (0 : Fin (d + 1))
      simp only [Finset.mem_singleton] at h0 h1
      rw [h0] at h1; exact absurd h1 (by decide)
    refine IsInitial.ofUniqueHom (fun Y ↦
      { app := fun U ↦ TypeCat.ofHom fun x ↦ False.elim (hbot U x)
        naturality := fun U _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact False.elim (hbot U x) })
      (fun Y m ↦ by ext U x; exact False.elim (hbot U x))
  let hA_iso : (Δ[0] : SSet.{u}) ≅ A.toSSet :=
    { hom := SSet.Subcomplex.lift (SSet.stdSimplex.δ (1 : Fin 2)) (by
        intro U x hx
        rcases hx with ⟨y, rfl⟩
        rw [SSet.stdSimplex.mem_face_iff]
        intro k
        simp only [Finset.mem_singleton]
        have h0 : (SSet.stdSimplex.objEquiv y).toOrderHom k = 0 := Fin.eq_zero _
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv y).toOrderHom k) = 0
        rw [h0]; rfl)
      inv := SSet.stdSimplex.isTerminalObj₀.from _
      hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        ext ⟨⟨d⟩⟩ x
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext k
        have hx := (SSet.stdSimplex.mem_face_iff _ _).mp x.2 k
        simp only [Finset.mem_singleton] at hx
        have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from A.toSSet).app (op ⦋d⦌) x)).toOrderHom k = 0 := Fin.eq_zero _
        change ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
          ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from A.toSSet).app (op ⦋d⦌) x)).toOrderHom k)).val = (x.1 k).val
        rw [h0, hx]; rfl }
  let hB_iso : (Δ[0] : SSet.{u}) ≅ B.toSSet :=
    { hom := SSet.Subcomplex.lift (SSet.stdSimplex.δ (0 : Fin 2)) (by
        intro U x hx
        rcases hx with ⟨y, rfl⟩
        rw [SSet.stdSimplex.mem_face_iff]
        intro k
        simp only [Finset.mem_singleton]
        have h0 : (SSet.stdSimplex.objEquiv y).toOrderHom k = 0 := Fin.eq_zero _
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv y).toOrderHom k) = 1
        rw [h0]; rfl)
      inv := SSet.stdSimplex.isTerminalObj₀.from _
      hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        ext ⟨⟨d⟩⟩ x
        apply Subtype.ext
        apply SSet.stdSimplex.objEquiv.injective
        ext k
        have hx := (SSet.stdSimplex.mem_face_iff _ _).mp x.2 k
        simp only [Finset.mem_singleton] at hx
        have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from B.toSSet).app (op ⦋d⦌) x)).toOrderHom k = 0 := Fin.eq_zero _
        change ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
          ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.isTerminalObj₀.from B.toSSet).app (op ⦋d⦌) x)).toOrderHom k)).val = (x.1 k).val
        rw [h0, hx]; rfl }
  have hA_proj : LeftFibration (diagramUnderProjection Q A.toSSet (A.ι ≫ a)) := by
    have hcomp := diagramUnderRestriction_comp_projection hA_iso.hom (A.ι ≫ a)
    have : diagramUnderProjection Q A.toSSet (A.ι ≫ a) =
        diagramUnderRestriction hA_iso.hom (A.ι ≫ a) ≫
          diagramUnderProjection Q (Δ[0] : SSet.{u}) (hA_iso.hom ≫ A.ι ≫ a) := hcomp.symm
    rw [this]
    have := diagramUnderRestriction_iso_leftFibration hA_iso (A.ι ≫ a)
    have := diagramUnderProjection_stdSimplex_leftFibration Q 0 (hA_iso.hom ≫ A.ι ≫ a)
    exact leftFibration_comp _ _
  have hB_proj : LeftFibration (diagramUnderProjection Q B.toSSet (B.ι ≫ a)) := by
    have hcomp := diagramUnderRestriction_comp_projection hB_iso.hom (B.ι ≫ a)
    have : diagramUnderProjection Q B.toSSet (B.ι ≫ a) =
        diagramUnderRestriction hB_iso.hom (B.ι ≫ a) ≫
          diagramUnderProjection Q (Δ[0] : SSet.{u}) (hB_iso.hom ≫ B.ι ≫ a) := hcomp.symm
    rw [this]
    have := diagramUnderRestriction_iso_leftFibration hB_iso (B.ι ≫ a)
    have := diagramUnderProjection_stdSimplex_leftFibration Q 0 (hB_iso.hom ≫ B.ι ≫ a)
    exact leftFibration_comp _ _
  have hpo := subcomplex_sup_isPushout A B
  have : LeftFibration (diagramUnderRestriction (SSet.boundary.{u} 1).ι a) :=
    diagramUnderRestriction_boundary_leftFibration Q 0 a
  let hsup_iso : (A ⊔ B).toSSet ≅ (SSet.boundary.{u} 1).toSSet :=
    eqToIso (congrArg SSet.Subcomplex.toSSet hsup)
  have hsup_ι : hsup_iso.hom ≫ (SSet.boundary.{u} 1).ι = (A ⊔ B).ι := by
    have haux : ∀ {S T : (Δ[1] : SSet.{u}).Subcomplex} (e : S = T),
        (eqToIso (congrArg SSet.Subcomplex.toSSet e)).hom ≫ T.ι = S.ι := by
      rintro S _ rfl; simp
    exact haux hsup
  have : LeftFibration (diagramUnderRestriction (A ⊔ B).ι a) := by
    rw [← hsup_ι]
    have := diagramUnderRestriction_iso_leftFibration hsup_iso ((SSet.boundary.{u} 1).ι ≫ a)
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a
  fin_cases i
  · dsimp
    have hA_proj' : LeftFibration (diagramUnderProjection Q A.toSSet
        (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B) ≫ (A ⊔ B).ι ≫ a)) := by
      rwa [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
    have : LeftFibration (diagramUnderRestriction
        (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
        (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B) ≫ (A ⊔ B).ι ≫ a)) :=
      diagramUnderRestriction_isInitial_leftFibration Q A.toSSet (A ⊓ B).toSSet hinf _ _
    have : LeftFibration (diagramUnderRestriction
        (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) ((A ⊔ B).ι ≫ a)) :=
      diagramUnderRestriction_leftFibration_of_isPushout Q hpo ((A ⊔ B).ι ≫ a)
    have hfac : hB_iso.hom ≫ SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B) ≫ (A ⊔ B).ι =
        SSet.stdSimplex.δ (0 : Fin 2) := by
      rw [SSet.Subcomplex.homOfLE_ι]; simp [hB_iso]
    rw [← hfac]
    have := diagramUnderRestriction_leftFibration_of_comp
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (A ⊔ B).ι a
    have := diagramUnderRestriction_iso_leftFibration hB_iso
      ((SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B) ≫ (A ⊔ B).ι) ≫ a)
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a
  · dsimp
    have hB_proj' : LeftFibration (diagramUnderProjection Q B.toSSet
        (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B) ≫ (A ⊔ B).ι ≫ a)) := by
      rwa [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
    have : LeftFibration (diagramUnderRestriction
        (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
        (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B) ≫ (A ⊔ B).ι ≫ a)) :=
      diagramUnderRestriction_isInitial_leftFibration Q B.toSSet (A ⊓ B).toSSet hinf _ _
    have : LeftFibration (diagramUnderRestriction
        (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) ((A ⊔ B).ι ≫ a)) :=
      diagramUnderRestriction_leftFibration_of_isPushout Q hpo.flip ((A ⊔ B).ι ≫ a)
    have hfac : hA_iso.hom ≫ SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B) ≫ (A ⊔ B).ι =
        SSet.stdSimplex.δ (1 : Fin 2) := by
      rw [SSet.Subcomplex.homOfLE_ι]; simp [hA_iso]
    rw [← hfac]
    have := diagramUnderRestriction_leftFibration_of_comp
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (A ⊔ B).ι a
    have := diagramUnderRestriction_iso_leftFibration hA_iso
      ((SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B) ≫ (A ⊔ B).ι) ≫ a)
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a

/-- `diagramUnderProjection` on `PushoutCornerShape` is a left fibration. -/
theorem diagramUnderProjection_pushoutCornerShape_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (a : PushoutCornerShape.{u} ⟶ Q) :
    LeftFibration (diagramUnderProjection Q PushoutCornerShape.{u} a) := by
  have : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (1 : Fin 2))
      (pushoutCornerLeftInclusion.{u} ≫ a)) :=
    diagramUnderRestriction_delta_one_leftFibration Q 1 _
  have : LeftFibration (diagramUnderRestriction pushoutCornerRightInclusion.{u} a) :=
    diagramUnderRestriction_leftFibration_of_isPushout Q pushoutCornerShape_isPushout.{u} a
  have : LeftFibration (diagramUnderProjection Q (Δ[1] : SSet.{u})
      (pushoutCornerRightInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q 1 _
  rw [← diagramUnderRestriction_comp_projection pushoutCornerRightInclusion.{u} a]
  exact leftFibration_comp _ _

private def predAboveFin3 (i y : Fin 3) : Fin 2 :=
  if h : y.val < i.val then ⟨y.val, by omega⟩ else ⟨y.val - 1, by omega⟩

private lemma predAboveFin3_mono (i : Fin 3) {y₁ y₂ : Fin 3} (hle : y₁ ≤ y₂) :
    predAboveFin3 i y₁ ≤ predAboveFin3 i y₂ := by
  dsimp [predAboveFin3]
  split_ifs <;> simp only [Fin.le_iff_val_le_val] <;> omega

private lemma predAboveFin3_succAbove (i : Fin 3) (k : Fin 2) :
    predAboveFin3 i (i.succAbove k) = k := by
  fin_cases i <;> fin_cases k <;> rfl

private lemma succAbove_predAboveFin3 (i y : Fin 3) (hne : y ≠ i) :
    i.succAbove (predAboveFin3 i y) = y := by
  fin_cases i <;> fin_cases y <;> first | exact absurd rfl hne | rfl

private lemma mem_horn2_iff {i : Fin 3} {d : ℕ} (x : (Δ[2] : SSet.{u}) _⦋d⦌) :
    x ∈ (SSet.horn.{u} 2 i).obj (op ⦋d⦌) ↔ ∃ j : Fin 3, j ≠ i ∧ ∀ k : Fin (d + 1), x k ≠ j := by
  change Set.range (SSet.stdSimplex.objEquiv x).toOrderHom ∪ {i} ≠ Set.univ ↔ _
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext j
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases hji : j = i
    · exact Or.inr hji
    · left; exact hall j hji
  · rintro ⟨j, hji, hj⟩ huniv
    have hmem : j ∈ Set.range (SSet.stdSimplex.objEquiv x).toOrderHom ∪ {i} := by
      rw [huniv]; trivial
    rcases hmem with ⟨k, hk⟩ | rfl
    · exact hj k hk
    · exact hji rfl

private lemma mem_face_compl_iff {i : Fin 3} {d : ℕ} (x : (Δ[2] : SSet.{u}) _⦋d⦌) :
    x ∈ (SSet.stdSimplex.face ({i}ᶜ : Finset (Fin 3))).obj (op ⦋d⦌) ↔
      ∀ k : Fin (d + 1), x k ≠ i := by
  rw [SSet.stdSimplex.mem_face_iff]
  simp only [Finset.mem_compl, Finset.mem_singleton]

private def horn2FaceIso (i : Fin 3) :
    (Δ[1] : SSet.{u}) ≅ (SSet.stdSimplex.face ({i}ᶜ : Finset (Fin 3))).toSSet :=
  { hom := SSet.Subcomplex.lift (SSet.stdSimplex.δ i) (by
      intro ⟨⟨d⟩⟩ x hx
      rcases hx with ⟨y, rfl⟩
      rw [mem_face_compl_iff]
      intro k
      change i.succAbove ((SSet.stdSimplex.objEquiv y).toOrderHom k) ≠ i
      exact Fin.succAbove_ne i _)
    inv :=
      { app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun x ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          { toFun := fun k ↦ predAboveFin3 i (x.1 k)
            monotone' := fun k₁ k₂ hle ↦
              predAboveFin3_mono i ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hle) })
        naturality := fun ⟨⟨d₁⟩⟩ ⟨⟨d₂⟩⟩ f ↦ by
          apply ConcreteCategory.hom_ext; intro x
          apply SSet.stdSimplex.objEquiv.injective; ext k; rfl }
    hom_inv_id := by
      ext ⟨⟨d⟩⟩ y k
      change (predAboveFin3 i (i.succAbove ((SSet.stdSimplex.objEquiv y).toOrderHom k))).val =
        ((SSet.stdSimplex.objEquiv y).toOrderHom k).val
      rw [predAboveFin3_succAbove]
    inv_hom_id := by
      ext ⟨⟨d⟩⟩ x
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext k
      have hne : x.1 k ≠ i := (mem_face_compl_iff x.1).mp x.2 k
      change (i.succAbove (predAboveFin3 i (x.1 k))).val = (x.1 k).val
      rw [succAbove_predAboveFin3 i (x.1 k) hne] }

private def horn2InterIso (i : Fin 3) :
    (SSet.boundary.{u} 1).toSSet ≅
      (SSet.horn.{u} 2 i ⊓ SSet.stdSimplex.face ({i}ᶜ : Finset (Fin 3))).toSSet :=
  { hom := SSet.Subcomplex.lift ((SSet.boundary.{u} 1).ι ≫ SSet.stdSimplex.δ i) (by
      intro ⟨⟨d⟩⟩ x hx
      rcases hx with ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_horn2_iff]
        have hnsurj : ¬ Function.Surjective (SSet.stdSimplex.objEquiv y.1).toOrderHom := y.2
        have hm : ∃ m : Fin 2, ∀ k : Fin (d + 1), y.1 k ≠ m := by
          by_contra hall; push Not at hall; exact hnsurj hall
        rcases hm with ⟨m, hm⟩
        refine ⟨i.succAbove m, Fin.succAbove_ne i m, fun k hEq ↦ hm k ?_⟩
        exact Fin.succAbove_right_injective hEq
      · rw [mem_face_compl_iff]
        intro k
        change i.succAbove ((SSet.stdSimplex.objEquiv y.1).toOrderHom k) ≠ i
        exact Fin.succAbove_ne i _)
    inv := SSet.Subcomplex.lift
      (SSet.Subcomplex.homOfLE (inf_le_right : SSet.horn.{u} 2 i ⊓ SSet.stdSimplex.face ({i}ᶜ : Finset (Fin 3)) ≤
          SSet.stdSimplex.face ({i}ᶜ : Finset (Fin 3))) ≫ (horn2FaceIso.{u} i).inv) (by
      intro ⟨⟨d⟩⟩ y hy
      rcases hy with ⟨x, rfl⟩
      change ¬ Function.Surjective _
      intro hsurj
      obtain ⟨j, hji, hj⟩ := (mem_horn2_iff x.1).mp x.2.1
      obtain ⟨k, hk⟩ := hsurj (predAboveFin3 i j)
      have hne : x.1 k ≠ i := (mem_face_compl_iff x.1).mp x.2.2 k
      have hEq : x.1 k = j := by
        have h1 : i.succAbove (predAboveFin3 i (x.1 k)) = i.succAbove (predAboveFin3 i j) :=
          congrArg i.succAbove hk
        rwa [succAbove_predAboveFin3 i (x.1 k) hne, succAbove_predAboveFin3 i j hji] at h1
      exact hj k hEq)
    hom_inv_id := by
      apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro y
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext k
      change (predAboveFin3 i (i.succAbove ((SSet.stdSimplex.objEquiv y.1).toOrderHom k))).val =
        ((SSet.stdSimplex.objEquiv y.1).toOrderHom k).val
      rw [predAboveFin3_succAbove]
    inv_hom_id := by
      ext ⟨⟨d⟩⟩ x
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext k
      have hne : x.1 k ≠ i := (mem_face_compl_iff x.1).mp x.2.2 k
      change (i.succAbove (predAboveFin3 i (x.1 k))).val = (x.1 k).val
      rw [succAbove_predAboveFin3 i (x.1 k) hne] }

/-- Helper: `diagramUnderRestriction` along `(horn 2 i).ι : Λ[2, i] ⟶ Δ[2]` is a left fibration. -/
theorem diagramUnderRestriction_horn2_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (i : Fin 3) (a : (Δ[2] : SSet.{u}) ⟶ Q) :
    LeftFibration (diagramUnderRestriction (SSet.horn.{u} 2 i).ι a) := by
  let H : (Δ[2] : SSet.{u}).Subcomplex := SSet.horn.{u} 2 i
  let F : (Δ[2] : SSet.{u}).Subcomplex := SSet.stdSimplex.face ({i}ᶜ : Finset (Fin 3))
  have hsup : H ⊔ F = SSet.boundary.{u} 2 := by
    ext ⟨⟨d⟩⟩ x
    change (x ∈ H.obj (op ⦋d⦌) ∨ x ∈ F.obj (op ⦋d⦌)) ↔
      ¬ Function.Surjective (SSet.stdSimplex.objEquiv x).toOrderHom
    rw [mem_horn2_iff, mem_face_compl_iff]
    constructor
    · rintro (⟨j, _, hj⟩ | hi) hsurj
      · obtain ⟨k, hk⟩ := hsurj j; exact hj k hk
      · obtain ⟨k, hk⟩ := hsurj i; exact hi k hk
    · intro hnsurj
      by_contra h
      push Not at h
      rcases h with ⟨hH, ⟨ki, hki⟩⟩
      apply hnsurj
      intro j
      by_cases hji : j = i
      · exact ⟨ki, hki.trans hji.symm⟩
      · exact hH j hji
  have hsq : (horn2InterIso.{u} i).hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : H ⊓ F ≤ F) =
      (SSet.boundary.{u} 1).ι ≫ (horn2FaceIso.{u} i).hom := by
    apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro y; rfl
  have hHF_lf : LeftFibration (diagramUnderRestriction
      (SSet.Subcomplex.homOfLE (inf_le_right : H ⊓ F ≤ F))
      (SSet.Subcomplex.homOfLE (le_sup_right : F ≤ H ⊔ F) ≫ (H ⊔ F).ι ≫ a)) := by
    have h1 : LeftFibration (diagramUnderRestriction ((SSet.boundary.{u} 1).ι ≫ (horn2FaceIso.{u} i).hom)
        (SSet.Subcomplex.homOfLE (le_sup_right : F ≤ H ⊔ F) ≫ (H ⊔ F).ι ≫ a)) := by
      have := diagramUnderRestriction_iso_leftFibration (horn2FaceIso.{u} i)
        (SSet.Subcomplex.homOfLE (le_sup_right : F ≤ H ⊔ F) ≫ (H ⊔ F).ι ≫ a)
      have := diagramUnderRestriction_boundary_leftFibration Q 0
        ((horn2FaceIso.{u} i).hom ≫ SSet.Subcomplex.homOfLE (le_sup_right : F ≤ H ⊔ F) ≫ (H ⊔ F).ι ≫ a)
      exact diagramUnderRestriction_leftFibration_of_comp _ _ _
    have h2 : LeftFibration (diagramUnderRestriction
        ((horn2InterIso.{u} i).hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : H ⊓ F ≤ F))
        (SSet.Subcomplex.homOfLE (le_sup_right : F ≤ H ⊔ F) ≫ (H ⊔ F).ι ≫ a)) := by
      rwa [hsq]
    have hfac : SSet.Subcomplex.homOfLE (inf_le_right : H ⊓ F ≤ F) =
        (horn2InterIso.{u} i).inv ≫ ((horn2InterIso.{u} i).hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : H ⊓ F ≤ F)) := by
      simp
    rw [hfac]
    have : LeftFibration (diagramUnderRestriction (horn2InterIso.{u} i).inv
        (((horn2InterIso.{u} i).hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : H ⊓ F ≤ F)) ≫
          SSet.Subcomplex.homOfLE (le_sup_right : F ≤ H ⊔ F) ≫ (H ⊔ F).ι ≫ a)) :=
      diagramUnderRestriction_iso_leftFibration (horn2InterIso.{u} i).symm _
    exact diagramUnderRestriction_leftFibration_of_comp _ _ _
  have hpo := subcomplex_sup_isPushout H F
  have hH_le : LeftFibration (diagramUnderRestriction
      (SSet.Subcomplex.homOfLE (le_sup_left : H ≤ H ⊔ F)) ((H ⊔ F).ι ≫ a)) :=
    diagramUnderRestriction_leftFibration_of_isPushout Q hpo.flip ((H ⊔ F).ι ≫ a)
  have hbd2 : LeftFibration (diagramUnderRestriction (SSet.boundary.{u} 2).ι a) :=
    diagramUnderRestriction_boundary_leftFibration Q 1 a
  let hsup_iso : (H ⊔ F).toSSet ≅ (SSet.boundary.{u} 2).toSSet :=
    eqToIso (congrArg SSet.Subcomplex.toSSet hsup)
  have hsup_ι : hsup_iso.hom ≫ (SSet.boundary.{u} 2).ι = (H ⊔ F).ι := by
    have haux : ∀ {S T : (Δ[2] : SSet.{u}).Subcomplex} (e : S = T),
        (eqToIso (congrArg SSet.Subcomplex.toSSet e)).hom ≫ T.ι = S.ι := by
      rintro S _ rfl; simp
    exact haux hsup
  have hsup_lf : LeftFibration (diagramUnderRestriction (H ⊔ F).ι a) := by
    rw [← hsup_ι]
    have := diagramUnderRestriction_iso_leftFibration hsup_iso ((SSet.boundary.{u} 2).ι ≫ a)
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a
  have hcomp : SSet.Subcomplex.homOfLE (le_sup_left : H ≤ H ⊔ F) ≫ (H ⊔ F).ι = H.ι :=
    SSet.Subcomplex.homOfLE_ι _
  rw [← hcomp]
  exact diagramUnderRestriction_leftFibration_of_comp _ _ a

/-- `diagramUnderRestriction` along `δ k : Δ[1] ⟶ Δ[2]` is a left fibration. -/
theorem diagramUnderRestriction_delta_two_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (k : Fin 3) (a : (Δ[2] : SSet.{u}) ⟶ Q) :
    LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ k) a) := by
  fin_cases k
  · dsimp
    have : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (0 : Fin 2))
        (SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 1).ι ≫ a)) :=
      diagramUnderRestriction_delta_one_leftFibration Q 0 _
    have : LeftFibration (diagramUnderRestriction SSet.horn₂₁.ι₁₂ ((SSet.horn.{u} 2 1).ι ≫ a)) :=
      diagramUnderRestriction_leftFibration_of_isPushout Q SSet.horn₂₁.isPushout ((SSet.horn.{u} 2 1).ι ≫ a)
    have : LeftFibration (diagramUnderRestriction (SSet.horn.{u} 2 1).ι a) :=
      diagramUnderRestriction_horn2_leftFibration Q 1 a
    have hfac : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 1).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
    rw [← hfac]
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a
  · dsimp
    have : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (1 : Fin 2))
        (SSet.horn₂₀.ι₀₁ ≫ (SSet.horn.{u} 2 0).ι ≫ a)) :=
      diagramUnderRestriction_delta_one_leftFibration Q 1 _
    have : LeftFibration (diagramUnderRestriction SSet.horn₂₀.ι₀₂ ((SSet.horn.{u} 2 0).ι ≫ a)) :=
      diagramUnderRestriction_leftFibration_of_isPushout Q SSet.horn₂₀.isPushout ((SSet.horn.{u} 2 0).ι ≫ a)
    have : LeftFibration (diagramUnderRestriction (SSet.horn.{u} 2 0).ι a) :=
      diagramUnderRestriction_horn2_leftFibration Q 0 a
    have hfac : SSet.horn₂₀.ι₀₂ ≫ (SSet.horn.{u} 2 0).ι = SSet.stdSimplex.δ (1 : Fin 3) := rfl
    rw [← hfac]
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a
  · dsimp
    have : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (1 : Fin 2))
        (SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 1).ι ≫ a)) :=
      diagramUnderRestriction_delta_one_leftFibration Q 1 _
    have : LeftFibration (diagramUnderRestriction SSet.horn₂₁.ι₀₁ ((SSet.horn.{u} 2 1).ι ≫ a)) :=
      diagramUnderRestriction_leftFibration_of_isPushout Q SSet.horn₂₁.isPushout.flip ((SSet.horn.{u} 2 1).ι ≫ a)
    have : LeftFibration (diagramUnderRestriction (SSet.horn.{u} 2 1).ι a) :=
      diagramUnderRestriction_horn2_leftFibration Q 1 a
    have hfac : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 1).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
    rw [← hfac]
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a

/-- `diagramUnderProjection` on `SquareShape` is a left fibration. -/
theorem diagramUnderProjection_squareShape_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (a : SquareShape.{u} ⟶ Q) :
    LeftFibration (diagramUnderProjection Q SquareShape.{u} a) := by
  have : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (1 : Fin 3))
      (squareUpperTriangleInclusion.{u} ≫ a)) :=
    diagramUnderRestriction_delta_two_leftFibration Q 1 _
  have : LeftFibration (diagramUnderRestriction squareLowerTriangleInclusion.{u} a) :=
    diagramUnderRestriction_leftFibration_of_isPushout Q squareShape_isPushout.{u} a
  have : LeftFibration (diagramUnderProjection Q (Δ[2] : SSet.{u})
      (squareLowerTriangleInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q 2 _
  rw [← diagramUnderRestriction_comp_projection squareLowerTriangleInclusion.{u} a]
  exact leftFibration_comp _ _

private local instance baseSquareIndexCategory' : Category.{0} BaseSquareIndex :=
  Preorder.smallCategory BaseSquareIndex

private local instance squareIndexCategory' : Category.{0} SquareIndex.{u} :=
  CategoryTheory.uliftCategory BaseSquareIndex

private local instance pushoutCornerIndexCategory' : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

private def sqObj {d : ℕ} (φ : SquareShape.{u} _⦋d⦌) (k : Fin (d + 1)) : Fin 2 × Fin 2 :=
  (φ.obj k).down

private def sqSubAvoid (v : Fin 2 × Fin 2) : SquareShape.{u}.Subcomplex where
  obj := fun ⟨⟨d⟩⟩ ↦ { φ | ∀ k : Fin (d + 1), sqObj φ k ≠ v }
  map := fun {U V} f φ hφ k ↦ hφ ((SimplexCategory.Hom.toOrderHom f.unop) k)

private def sqFin3ToU : Fin 3 → Fin 2 × Fin 2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (1, 1)

private def sqUToFin3 : Fin 2 × Fin 2 → Fin 3
  | (0, 0) => 0
  | (1, 0) => 1
  | _ => 2

private def sqFin3ToL : Fin 3 → Fin 2 × Fin 2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)

private def sqLToFin3 : Fin 2 × Fin 2 → Fin 3
  | (0, 0) => 0
  | (0, 1) => 1
  | _ => 2

private def sqPToSpan : Fin 2 × Fin 2 → WalkingSpan
  | (0, 0) => WalkingSpan.zero
  | (1, 0) => WalkingSpan.left
  | _ => WalkingSpan.right

private lemma sqObj_le {d : ℕ} (φ : SquareShape.{u} _⦋d⦌) {a b : Fin (d + 1)} (hab : a ≤ b) :
    (sqObj φ a).1 ≤ (sqObj φ b).1 ∧ (sqObj φ a).2 ≤ (sqObj φ b).2 :=
  leOfHom (φ.map (homOfLE hab))

private def spanObj {d : ℕ} (φ : PushoutCornerShape.{u} _⦋d⦌) (k : Fin (d + 1)) : WalkingSpan :=
  (φ.obj k).down

private lemma sqObj_upper {d : ℕ} (y : (Δ[2] : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    sqObj (squareUpperTriangleInclusion.{u}.app (op ⦋d⦌) y) k =
      sqFin3ToU ((SSet.stdSimplex.objEquiv y).toOrderHom k) := by
  change (squareUpperTriangleFunctor.{u}.obj
    (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom k))).down = _
  cases h : (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
  | zero => rfl
  | succ j => fin_cases j <;> rfl

private lemma sqObj_lower {d : ℕ} (y : (Δ[2] : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) y) k =
      sqFin3ToL ((SSet.stdSimplex.objEquiv y).toOrderHom k) := by
  change (squareLowerTriangleFunctor.{u}.obj
    (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom k))).down = _
  cases h : (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
  | zero => rfl
  | succ j => fin_cases j <;> rfl

private lemma sqObj_pushoutCorner {d : ℕ} (φ : PushoutCornerShape.{u} _⦋d⦌) (k : Fin (d + 1)) :
    sqObj (pushoutCornerInclusion.{u}.app (op ⦋d⦌) φ) k =
      match spanObj φ k with
      | WalkingSpan.zero => (0, 0)
      | WalkingSpan.left => (1, 0)
      | WalkingSpan.right => (0, 1) := by
  change (basePushoutCornerFunctor.obj (spanObj φ k)) = _
  rcases spanObj φ k with _ | ⟨⟩ | ⟨⟩ <;> rfl

private lemma composableArrows_sq_ext {d : ℕ}
    {φ ψ : SquareShape.{u} _⦋d⦌}
    (h : ∀ k : Fin (d + 1), sqObj φ k = sqObj ψ k) : φ = ψ := by
  refine CategoryTheory.Functor.ext (fun k ↦ congrArg ULift.up (h k)) (fun a b f ↦ Subsingleton.elim _ _)

private def sqPToSpanHom (a b : Fin 2 × Fin 2) (hle : a.1 ≤ b.1 ∧ a.2 ≤ b.2)
    (ha : a ≠ (1, 1)) (hb : b ≠ (1, 1)) :
    ((ULift.up.{u} (sqPToSpan a) : PushoutCornerIndex.{u}) ⟶ ULift.up.{u} (sqPToSpan b)) :=
  if hab : a = b then eqToHom (by rw [hab])
  else if h1 : a = (0, 0) ∧ b = (1, 0) then
    eqToHom (by rw [h1.1]; rfl) ≫ (WalkingSpan.Hom.fst : ULift.up WalkingSpan.zero ⟶ ULift.up WalkingSpan.left) ≫
      eqToHom (by rw [h1.2]; rfl)
  else if h2 : a = (0, 0) ∧ b = (0, 1) then
    eqToHom (by rw [h2.1]; rfl) ≫ (WalkingSpan.Hom.snd : ULift.up WalkingSpan.zero ⟶ ULift.up WalkingSpan.right) ≫
      eqToHom (by rw [h2.2]; rfl)
  else False.elim (by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      first | exact hab rfl | exact ha rfl | exact hb rfl
            | exact h1 ⟨rfl, rfl⟩ | exact h2 ⟨rfl, rfl⟩
            | exact absurd hle.1 (by decide) | exact absurd hle.2 (by decide))

private lemma walkingSpan_hom_subsingleton_s34 {x y : PushoutCornerIndex.{u}} (f g : x ⟶ y) : f = g := by
  have h : ∀ {a b : WalkingSpan} (u v : WalkingSpan.Hom a b), u = v := by
    intro a b u v
    cases u <;> cases v <;> rfl
  exact h f g

private def sqSubPIso : PushoutCornerShape.{u} ≅ (sqSubAvoid.{u} (1, 1)).toSSet :=
  { hom := SSet.Subcomplex.lift pushoutCornerInclusion.{u} (by
      intro ⟨⟨d⟩⟩ x hx
      rcases hx with ⟨φ, rfl⟩
      intro k
      rw [sqObj_pushoutCorner]
      rcases spanObj φ k with _ | ⟨⟩ | ⟨⟩ <;> decide)
    inv :=
      { app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun φ ↦
          ({ obj := fun k ↦ ULift.up (sqPToSpan (sqObj φ.1 k))
             map := fun {a b} f ↦ sqPToSpanHom.{u} (sqObj φ.1 a) (sqObj φ.1 b) (sqObj_le φ.1 (leOfHom f)) (φ.2 a) (φ.2 b)
             map_id := fun _ ↦ walkingSpan_hom_subsingleton_s34 _ _
             map_comp := fun _ _ ↦ walkingSpan_hom_subsingleton_s34 _ _ } :
            PushoutCornerShape.{u} _⦋d⦌)
        naturality := fun ⟨⟨d₁⟩⟩ ⟨⟨d₂⟩⟩ f ↦ by
          apply ConcreteCategory.hom_ext; intro φ
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ walkingSpan_hom_subsingleton_s34 _ _) }
    hom_inv_id := by
      ext ⟨⟨d⟩⟩ φ k
      change sqPToSpan (sqObj (pushoutCornerInclusion.{u}.app (op ⦋d⦌) φ) k) = spanObj φ k
      rw [sqObj_pushoutCorner]
      rcases spanObj φ k with _ | ⟨⟩ | ⟨⟩ <;> rfl
    inv_hom_id := by
      ext ⟨⟨d⟩⟩ φ
      apply Subtype.ext
      apply composableArrows_sq_ext
      intro k
      change sqObj (pushoutCornerInclusion.{u}.app (op ⦋d⦌) _) k = sqObj φ.1 k
      rw [sqObj_pushoutCorner]
      change (match sqPToSpan (sqObj φ.1 k) with
        | WalkingSpan.zero => (0, 0)
        | WalkingSpan.left => (1, 0)
        | WalkingSpan.right => (0, 1)) = sqObj φ.1 k
      have hk := φ.2 k
      rcases h : sqObj φ.1 k with ⟨a1, a2⟩
      rw [h] at hk
      fin_cases a1 <;> fin_cases a2 <;> first | exact False.elim (hk rfl) | rfl }

private def sqSubUIso : (Δ[2] : SSet.{u}) ≅ (sqSubAvoid.{u} (0, 1)).toSSet :=
  { hom := SSet.Subcomplex.lift squareUpperTriangleInclusion.{u} (by
      intro ⟨⟨d⟩⟩ x hx
      rcases hx with ⟨y, rfl⟩
      intro k
      rw [sqObj_upper]
      cases (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
      | zero => decide
      | succ j => fin_cases j <;> decide)
    inv :=
      { app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun φ ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          { toFun := fun k ↦ sqUToFin3 (sqObj φ.1 k)
            monotone' := fun a b hab ↦ by
              have hle := sqObj_le φ.1 hab
              have ha := φ.2 a; have hb := φ.2 b
              rcases ha' : sqObj φ.1 a with ⟨a1, a2⟩
              rcases hb' : sqObj φ.1 b with ⟨b1, b2⟩
              rw [ha'] at hle ha; rw [hb'] at hle hb
              dsimp only; rw [ha', hb']
              fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
                first | decide | exact False.elim (ha rfl)
                      | exact False.elim (by exact absurd hle.1 (by decide))
                      | exact False.elim (by exact absurd hle.2 (by decide)) })
        naturality := fun ⟨⟨d₁⟩⟩ ⟨⟨d₂⟩⟩ f ↦ by
          apply ConcreteCategory.hom_ext; intro φ
          apply SSet.stdSimplex.objEquiv.injective; ext k; rfl }
    hom_inv_id := by
      ext ⟨⟨d⟩⟩ y k
      change (sqUToFin3 (sqObj (squareUpperTriangleInclusion.{u}.app (op ⦋d⦌) y) k)).val =
        ((SSet.stdSimplex.objEquiv y).toOrderHom k).val
      rw [sqObj_upper]
      cases (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
      | zero => rfl
      | succ j => fin_cases j <;> rfl
    inv_hom_id := by
      ext ⟨⟨d⟩⟩ φ
      apply Subtype.ext
      apply composableArrows_sq_ext
      intro k
      change sqObj (squareUpperTriangleInclusion.{u}.app (op ⦋d⦌) _) k = sqObj φ.1 k
      rw [sqObj_upper]
      have hk := φ.2 k
      rcases h : sqObj φ.1 k with ⟨a1, a2⟩
      rw [h] at hk
      change sqFin3ToU (sqUToFin3 (sqObj φ.1 k)) = (a1, a2)
      rw [h]
      fin_cases a1 <;> fin_cases a2 <;> first | exact False.elim (hk rfl) | rfl }

private def sqSubLIso : (Δ[2] : SSet.{u}) ≅ (sqSubAvoid.{u} (1, 0)).toSSet :=
  { hom := SSet.Subcomplex.lift squareLowerTriangleInclusion.{u} (by
      intro ⟨⟨d⟩⟩ x hx
      rcases hx with ⟨y, rfl⟩
      intro k
      rw [sqObj_lower]
      cases (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
      | zero => decide
      | succ j => fin_cases j <;> decide)
    inv :=
      { app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun φ ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          { toFun := fun k ↦ sqLToFin3 (sqObj φ.1 k)
            monotone' := fun a b hab ↦ by
              have hle := sqObj_le φ.1 hab
              have ha := φ.2 a; have hb := φ.2 b
              rcases ha' : sqObj φ.1 a with ⟨a1, a2⟩
              rcases hb' : sqObj φ.1 b with ⟨b1, b2⟩
              rw [ha'] at hle ha; rw [hb'] at hle hb
              dsimp only; rw [ha', hb']
              fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
                first | decide | exact False.elim (ha rfl)
                      | exact False.elim (by exact absurd hle.1 (by decide))
                      | exact False.elim (by exact absurd hle.2 (by decide)) })
        naturality := fun ⟨⟨d₁⟩⟩ ⟨⟨d₂⟩⟩ f ↦ by
          apply ConcreteCategory.hom_ext; intro φ
          apply SSet.stdSimplex.objEquiv.injective; ext k; rfl }
    hom_inv_id := by
      ext ⟨⟨d⟩⟩ y k
      change (sqLToFin3 (sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) y) k)).val =
        ((SSet.stdSimplex.objEquiv y).toOrderHom k).val
      rw [sqObj_lower]
      cases (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
      | zero => rfl
      | succ j => fin_cases j <;> rfl
    inv_hom_id := by
      ext ⟨⟨d⟩⟩ φ
      apply Subtype.ext
      apply composableArrows_sq_ext
      intro k
      change sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) _) k = sqObj φ.1 k
      rw [sqObj_lower]
      have hk := φ.2 k
      rcases h : sqObj φ.1 k with ⟨a1, a2⟩
      rw [h] at hk
      change sqFin3ToL (sqLToFin3 (sqObj φ.1 k)) = (a1, a2)
      rw [h]
      fin_cases a1 <;> fin_cases a2 <;> first | exact False.elim (hk rfl) | rfl }

private def sqSubPUInterIso :
    (Δ[1] : SSet.{u}) ≅ (sqSubAvoid.{u} (1, 1) ⊓ sqSubAvoid.{u} (0, 1)).toSSet :=
  { hom := SSet.Subcomplex.lift (SSet.stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangleInclusion.{u}) (by
      intro ⟨⟨d⟩⟩ x hx
      rcases hx with ⟨y, rfl⟩
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;>
      · change sqObj (squareUpperTriangleInclusion.{u}.app (op ⦋d⦌) ((SSet.stdSimplex.δ (2 : Fin 3)).app (op ⦋d⦌) y)) k ≠ _
        rw [sqObj_upper]
        change sqFin3ToU ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv y).toOrderHom k)) ≠ _
        cases (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
        | zero => decide
        | succ j => fin_cases j; decide)
    inv :=
      { app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun φ ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          { toFun := fun k ↦ (sqObj φ.1 k).1
            monotone' := fun a b hab ↦ (sqObj_le φ.1 hab).1 })
        naturality := fun ⟨⟨d₁⟩⟩ ⟨⟨d₂⟩⟩ f ↦ by
          apply ConcreteCategory.hom_ext; intro φ
          apply SSet.stdSimplex.objEquiv.injective; ext k; rfl }
    hom_inv_id := by
      ext ⟨⟨d⟩⟩ y k
      change ((sqObj (squareUpperTriangleInclusion.{u}.app (op ⦋d⦌) ((SSet.stdSimplex.δ (2 : Fin 3)).app (op ⦋d⦌) y)) k).1).val =
        ((SSet.stdSimplex.objEquiv y).toOrderHom k).val
      rw [sqObj_upper]
      change ((sqFin3ToU ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv y).toOrderHom k))).1).val = _
      cases (SSet.stdSimplex.objEquiv y).toOrderHom k using Fin.cases with
      | zero => rfl
      | succ j => fin_cases j; rfl
    inv_hom_id := by
      ext ⟨⟨d⟩⟩ φ
      apply Subtype.ext
      apply composableArrows_sq_ext
      intro k
      change sqObj (squareUpperTriangleInclusion.{u}.app (op ⦋d⦌) ((SSet.stdSimplex.δ (2 : Fin 3)).app (op ⦋d⦌) _)) k = sqObj φ.1 k
      rw [sqObj_upper]
      change sqFin3ToU ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (sqObj φ.1 k).1) = sqObj φ.1 k
      have h1 := φ.2.1 k; have h2 := φ.2.2 k
      rcases h : sqObj φ.1 k with ⟨a1, a2⟩
      rw [h] at h1 h2
      fin_cases a1 <;> fin_cases a2 <;>
        first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | rfl }

private def sqSubPULInterIso :
    (SSet.horn.{u} 2 0).toSSet ≅
      ((sqSubAvoid.{u} (1, 1) ⊔ sqSubAvoid.{u} (0, 1)) ⊓ sqSubAvoid.{u} (1, 0)).toSSet :=
  { hom := SSet.Subcomplex.lift ((SSet.horn.{u} 2 0).ι ≫ squareLowerTriangleInclusion.{u}) (by
      intro ⟨⟨d⟩⟩ x hx
      rcases hx with ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj0, hj⟩ := (mem_horn2_iff y.1).mp y.2
        fin_cases j
        · exact False.elim (hj0 rfl)
        · right
          intro k
          change sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) y.1) k ≠ (0, 1)
          rw [sqObj_lower]
          have hne : (SSet.stdSimplex.objEquiv y.1).toOrderHom k ≠ 1 := hj k
          cases h : (SSet.stdSimplex.objEquiv y.1).toOrderHom k using Fin.cases with
          | zero => decide
          | succ m =>
            fin_cases m
            · exact False.elim (hne h)
            · decide
        · left
          intro k
          change sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) y.1) k ≠ (1, 1)
          rw [sqObj_lower]
          have hne : (SSet.stdSimplex.objEquiv y.1).toOrderHom k ≠ 2 := hj k
          cases h : (SSet.stdSimplex.objEquiv y.1).toOrderHom k using Fin.cases with
          | zero => decide
          | succ m =>
            fin_cases m
            · decide
            · exact False.elim (hne h)
      · intro k
        change sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) y.1) k ≠ (1, 0)
        rw [sqObj_lower]
        cases (SSet.stdSimplex.objEquiv y.1).toOrderHom k using Fin.cases with
        | zero => decide
        | succ m => fin_cases m <;> decide)
    inv := SSet.Subcomplex.lift
      (SSet.Subcomplex.homOfLE (inf_le_right :
        (sqSubAvoid.{u} (1, 1) ⊔ sqSubAvoid.{u} (0, 1)) ⊓ sqSubAvoid.{u} (1, 0) ≤
          sqSubAvoid.{u} (1, 0)) ≫ sqSubLIso.{u}.inv) (by
      intro ⟨⟨d⟩⟩ y hy
      rcases hy with ⟨φ, rfl⟩
      rw [mem_horn2_iff]
      rcases φ.2.1 with h11 | h01
      · refine ⟨2, by decide, fun k ↦ ?_⟩
        have h1 := h11 k; have h2 := φ.2.2 k
        change sqLToFin3 (sqObj φ.1 k) ≠ 2
        rcases h : sqObj φ.1 k with ⟨a1, a2⟩
        rw [h] at h1 h2
        fin_cases a1 <;> fin_cases a2 <;>
          first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | decide
      · refine ⟨1, by decide, fun k ↦ ?_⟩
        have h1 := h01 k; have h2 := φ.2.2 k
        change sqLToFin3 (sqObj φ.1 k) ≠ 1
        rcases h : sqObj φ.1 k with ⟨a1, a2⟩
        rw [h] at h1 h2
        fin_cases a1 <;> fin_cases a2 <;>
          first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | decide)
    hom_inv_id := by
      apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro y
      apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext k
      change (sqLToFin3 (sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) y.1) k)).val =
        ((SSet.stdSimplex.objEquiv y.1).toOrderHom k).val
      rw [sqObj_lower]
      cases (SSet.stdSimplex.objEquiv y.1).toOrderHom k using Fin.cases with
      | zero => rfl
      | succ m => fin_cases m <;> rfl
    inv_hom_id := by
      ext ⟨⟨d⟩⟩ φ
      apply Subtype.ext
      apply composableArrows_sq_ext
      intro k
      change sqObj (squareLowerTriangleInclusion.{u}.app (op ⦋d⦌) _) k = sqObj φ.1 k
      rw [sqObj_lower]
      change sqFin3ToL (sqLToFin3 (sqObj φ.1 k)) = sqObj φ.1 k
      have hk := φ.2.2 k
      rcases h : sqObj φ.1 k with ⟨a1, a2⟩
      rw [h] at hk
      fin_cases a1 <;> fin_cases a2 <;> first | exact False.elim (hk rfl) | rfl }

/-- `diagramUnderRestriction` along `pushoutCornerInclusion : PushoutCornerShape ⟶ SquareShape`
is a left fibration. -/
theorem diagramUnderRestriction_pushoutCornerInclusion_leftFibration
    (Q : SSet.{u}) [SSet.Quasicategory Q] (a : SquareShape.{u} ⟶ Q) :
    LeftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) := by
  let P : SquareShape.{u}.Subcomplex := sqSubAvoid.{u} (1, 1)
  let U : SquareShape.{u}.Subcomplex := sqSubAvoid.{u} (0, 1)
  let L : SquareShape.{u}.Subcomplex := sqSubAvoid.{u} (1, 0)
  have htop : (P ⊔ U) ⊔ L = ⊤ := by
    ext ⟨⟨d⟩⟩ φ
    change _ ↔ True
    simp only [iff_true]
    by_cases h01 : ∀ k : Fin (d + 1), sqObj φ k ≠ (0, 1)
    · exact Or.inl (Or.inr h01)
    · right
      push Not at h01
      obtain ⟨k01, hk01⟩ := h01
      intro k hk10
      rcases le_total k k01 with hle | hle
      · have h := sqObj_le φ hle
        rw [hk10, hk01] at h; exact absurd h.1 (by decide)
      · have h := sqObj_le φ hle
        rw [hk01, hk10] at h; exact absurd h.2 (by decide)
  have hsq1 : sqSubPUInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : P ⊓ U ≤ U) =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ sqSubUIso.{u}.hom := by
    ext ⟨⟨d⟩⟩ y; apply Subtype.ext; rfl
  have hPU_lf : LeftFibration (diagramUnderRestriction
      (SSet.Subcomplex.homOfLE (inf_le_right : P ⊓ U ≤ U))
      (SSet.Subcomplex.homOfLE (le_sup_right : U ≤ P ⊔ U) ≫ (P ⊔ U).ι ≫ a)) := by
    have h1 : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (2 : Fin 3) ≫ sqSubUIso.{u}.hom)
        (SSet.Subcomplex.homOfLE (le_sup_right : U ≤ P ⊔ U) ≫ (P ⊔ U).ι ≫ a)) := by
      have := diagramUnderRestriction_iso_leftFibration sqSubUIso.{u}
        (SSet.Subcomplex.homOfLE (le_sup_right : U ≤ P ⊔ U) ≫ (P ⊔ U).ι ≫ a)
      have := diagramUnderRestriction_delta_two_leftFibration Q 2
        (sqSubUIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (le_sup_right : U ≤ P ⊔ U) ≫ (P ⊔ U).ι ≫ a)
      exact diagramUnderRestriction_leftFibration_of_comp _ _ _
    have h2 : LeftFibration (diagramUnderRestriction
        (sqSubPUInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : P ⊓ U ≤ U))
        (SSet.Subcomplex.homOfLE (le_sup_right : U ≤ P ⊔ U) ≫ (P ⊔ U).ι ≫ a)) := by
      rwa [hsq1]
    have hfac : SSet.Subcomplex.homOfLE (inf_le_right : P ⊓ U ≤ U) =
        sqSubPUInterIso.{u}.inv ≫
          (sqSubPUInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : P ⊓ U ≤ U)) := by
      simp
    rw [hfac]
    have : LeftFibration (diagramUnderRestriction sqSubPUInterIso.{u}.inv
        ((sqSubPUInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : P ⊓ U ≤ U)) ≫
          SSet.Subcomplex.homOfLE (le_sup_right : U ≤ P ⊔ U) ≫ (P ⊔ U).ι ≫ a)) :=
      diagramUnderRestriction_iso_leftFibration sqSubPUInterIso.{u}.symm _
    exact diagramUnderRestriction_leftFibration_of_comp _ _ _
  have hP_le_PU : LeftFibration (diagramUnderRestriction
      (SSet.Subcomplex.homOfLE (le_sup_left : P ≤ P ⊔ U)) ((P ⊔ U).ι ≫ a)) :=
    diagramUnderRestriction_leftFibration_of_isPushout Q (subcomplex_sup_isPushout P U).flip ((P ⊔ U).ι ≫ a)
  have hsq2 : sqSubPULInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : (P ⊔ U) ⊓ L ≤ L) =
      (SSet.horn.{u} 2 0).ι ≫ sqSubLIso.{u}.hom := by
    apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; rfl
  have hPUL_lf : LeftFibration (diagramUnderRestriction
      (SSet.Subcomplex.homOfLE (inf_le_right : (P ⊔ U) ⊓ L ≤ L))
      (SSet.Subcomplex.homOfLE (le_sup_right : L ≤ (P ⊔ U) ⊔ L) ≫ ((P ⊔ U) ⊔ L).ι ≫ a)) := by
    have h1 : LeftFibration (diagramUnderRestriction ((SSet.horn.{u} 2 0).ι ≫ sqSubLIso.{u}.hom)
        (SSet.Subcomplex.homOfLE (le_sup_right : L ≤ (P ⊔ U) ⊔ L) ≫ ((P ⊔ U) ⊔ L).ι ≫ a)) := by
      have := diagramUnderRestriction_iso_leftFibration sqSubLIso.{u}
        (SSet.Subcomplex.homOfLE (le_sup_right : L ≤ (P ⊔ U) ⊔ L) ≫ ((P ⊔ U) ⊔ L).ι ≫ a)
      have := diagramUnderRestriction_horn2_leftFibration Q 0
        (sqSubLIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (le_sup_right : L ≤ (P ⊔ U) ⊔ L) ≫ ((P ⊔ U) ⊔ L).ι ≫ a)
      exact diagramUnderRestriction_leftFibration_of_comp _ _ _
    have h2 : LeftFibration (diagramUnderRestriction
        (sqSubPULInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : (P ⊔ U) ⊓ L ≤ L))
        (SSet.Subcomplex.homOfLE (le_sup_right : L ≤ (P ⊔ U) ⊔ L) ≫ ((P ⊔ U) ⊔ L).ι ≫ a)) := by
      rwa [hsq2]
    have hfac : SSet.Subcomplex.homOfLE (inf_le_right : (P ⊔ U) ⊓ L ≤ L) =
        sqSubPULInterIso.{u}.inv ≫
          (sqSubPULInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : (P ⊔ U) ⊓ L ≤ L)) := by
      simp
    rw [hfac]
    have : LeftFibration (diagramUnderRestriction sqSubPULInterIso.{u}.inv
        ((sqSubPULInterIso.{u}.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : (P ⊔ U) ⊓ L ≤ L)) ≫
          SSet.Subcomplex.homOfLE (le_sup_right : L ≤ (P ⊔ U) ⊔ L) ≫ ((P ⊔ U) ⊔ L).ι ≫ a)) :=
      diagramUnderRestriction_iso_leftFibration sqSubPULInterIso.{u}.symm _
    exact diagramUnderRestriction_leftFibration_of_comp _ _ _
  have hPU_le_top : LeftFibration (diagramUnderRestriction
      (SSet.Subcomplex.homOfLE (le_sup_left : P ⊔ U ≤ (P ⊔ U) ⊔ L)) (((P ⊔ U) ⊔ L).ι ≫ a)) :=
    diagramUnderRestriction_leftFibration_of_isPushout Q
      (subcomplex_sup_isPushout (P ⊔ U) L).flip (((P ⊔ U) ⊔ L).ι ≫ a)
  let htop_iso : ((P ⊔ U) ⊔ L).toSSet ≅ SquareShape.{u} :=
    eqToIso (congrArg SSet.Subcomplex.toSSet htop) ≪≫ SSet.Subcomplex.topIso SquareShape.{u}
  have htop_ι : htop_iso.hom = ((P ⊔ U) ⊔ L).ι := by
    have haux : ∀ {S T : SquareShape.{u}.Subcomplex} (e : S = T),
        (eqToIso (congrArg SSet.Subcomplex.toSSet e)).hom ≫ T.ι = S.ι := by
      rintro S _ rfl; simp
    exact haux htop
  have htop_lf : LeftFibration (diagramUnderRestriction ((P ⊔ U) ⊔ L).ι a) := by
    rw [← htop_ι]
    exact diagramUnderRestriction_iso_leftFibration htop_iso a
  have hPU_lf' : LeftFibration (diagramUnderRestriction (P ⊔ U).ι a) := by
    have hcomp : SSet.Subcomplex.homOfLE (le_sup_left : P ⊔ U ≤ (P ⊔ U) ⊔ L) ≫ ((P ⊔ U) ⊔ L).ι = (P ⊔ U).ι :=
      SSet.Subcomplex.homOfLE_ι _
    rw [← hcomp]
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a
  have hP_lf : LeftFibration (diagramUnderRestriction P.ι a) := by
    have hcomp : SSet.Subcomplex.homOfLE (le_sup_left : P ≤ P ⊔ U) ≫ (P ⊔ U).ι = P.ι :=
      SSet.Subcomplex.homOfLE_ι _
    rw [← hcomp]
    exact diagramUnderRestriction_leftFibration_of_comp _ _ a
  have hP_iso : sqSubPIso.{u}.hom ≫ P.ι = pushoutCornerInclusion.{u} := by
    simp [sqSubPIso, P]
  rw [← hP_iso]
  have := diagramUnderRestriction_iso_leftFibration sqSubPIso.{u} (P.ι ≫ a)
  exact diagramUnderRestriction_leftFibration_of_comp _ _ a

open scoped Prod
open scoped CategoryTheory.MonoidalCategory.DayConvolution MonoidalCategory.ExternalProduct

/-! ### Section 3B: Prism-Collapse Comparison `Φ_K : diagramUnderSlice ⟶ fatUnderSlice` -/

private def augCard : AugmentedSimplexCategory → ℕ
  | WithInitial.star => 0
  | WithInitial.of U => U.len + 1

private lemma augCard_ofCard (c : ℕ) : augCard (augmentedSimplexOfCard c) = c := by
  cases c <;> rfl

private lemma augCard_tensorObj (A B : AugmentedSimplexCategory) :
    augCard (AugmentedSimplexCategory.tensorObj A B) = augCard A + augCard B := by
  cases A <;> cases B <;> simp [augCard, AugmentedSimplexCategory.tensorObj,
    AugmentedSimplexCategory.tensorObjOf]
  omega

private def augEval : ∀ {A B : AugmentedSimplexCategory}, (A ⟶ B) → Fin (augCard A) → Fin (augCard B)
  | WithInitial.star, _, _, i => Fin.elim0 i
  | WithInitial.of _, WithInitial.star, g, _ => PEmpty.elim g
  | WithInitial.of _, WithInitial.of _, g, i => (AugmentedSimplexCategory.inclusion.preimage g).toOrderHom i

private lemma augEval_ext {A B : AugmentedSimplexCategory} {g h : A ⟶ B}
    (hgh : ∀ i : Fin (augCard A), (augEval g i).val = (augEval h i).val) : g = h := by
  cases A with
  | star => exact WithInitial.starInitial.hom_ext g h
  | of U =>
    cases B with
    | star => exact PEmpty.elim g
    | of V =>
      rw [← AugmentedSimplexCategory.inclusion.map_preimage g,
        ← AugmentedSimplexCategory.inclusion.map_preimage h]
      congr 1; apply SimplexCategory.Hom.ext; ext i; exact hgh i

private lemma augEval_comp {A B C : AugmentedSimplexCategory} (g : A ⟶ B) (h : B ⟶ C)
    (i : Fin (augCard A)) :
    (augEval (g ≫ h) i).val = (augEval h (augEval g i)).val := by
  cases A with
  | star => exact Fin.elim0 i
  | of U =>
    cases B with
    | star => exact PEmpty.elim g
    | of V =>
      cases C with
      | star => exact PEmpty.elim h
      | of W =>
        have hg := AugmentedSimplexCategory.inclusion.map_preimage g
        have hh := AugmentedSimplexCategory.inclusion.map_preimage h
        have hcomp : g ≫ h = AugmentedSimplexCategory.inclusion.map
            (AugmentedSimplexCategory.inclusion.preimage g ≫
              AugmentedSimplexCategory.inclusion.preimage h) := by
          rw [AugmentedSimplexCategory.inclusion.map_comp, hg, hh]
        dsimp only [augEval]
        rw [hcomp, AugmentedSimplexCategory.inclusion.preimage_map]
        rfl

private lemma augEval_eqToHom {A B : AugmentedSimplexCategory} (h : A = B) (i : Fin (augCard A)) :
    (augEval (eqToHom h) i).val = i.val := by
  subst h
  cases A with
  | star => exact Fin.elim0 i
  | of U =>
    dsimp only [augEval]
    have h1 : eqToHom (rfl : WithInitial.of U = WithInitial.of U) =
        AugmentedSimplexCategory.inclusion.map (𝟙 U) := by
      change 𝟙 (WithInitial.of U) = _
      exact (AugmentedSimplexCategory.inclusion.map_id U).symm
    rw [h1, AugmentedSimplexCategory.inclusion.preimage_map]
    rfl

private lemma augEval_map {U V : SimplexCategory} (f : U ⟶ V) (i : Fin (U.len + 1)) :
    (augEval (A := WithInitial.of U) (B := WithInitial.of V)
      (AugmentedSimplexCategory.inclusion.map f) i).val = (f.toOrderHom i).val := by
  dsimp only [augEval]
  rw [AugmentedSimplexCategory.inclusion.preimage_map]

private lemma simplex_eqToHom_apply {U V : SimplexCategory} (h : U = V) (i : Fin (U.len + 1)) :
    ((eqToHom h : U ⟶ V).toOrderHom i).val = i.val := by
  subst h; rfl

private lemma augEval_tensorHom {A' B' A B : AugmentedSimplexCategory}
    (gL : A' ⟶ A) (gR : B' ⟶ B) (i : Fin (augCard (AugmentedSimplexCategory.tensorObj A' B'))) :
    (augEval (AugmentedSimplexCategory.tensorHom gL gR) i).val =
      if h : i.val < augCard A' then (augEval gL ⟨i.val, h⟩).val
      else augCard A + (augEval gR ⟨i.val - augCard A', by
        have hi : i.val < augCard A' + augCard B' := lt_of_lt_of_eq i.isLt (augCard_tensorObj A' B')
        omega⟩).val := by
  cases A' with
  | star =>
    cases B' with
    | star => exact Fin.elim0 i
    | of V' =>
      cases A with
      | star =>
        cases B with
        | star => exact PEmpty.elim gR
        | of V =>
          simp only [augCard, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Nat.zero_add]
          rfl
      | of U =>
        cases B with
        | star => exact PEmpty.elim gR
        | of V =>
          simp only [augCard, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
          let fR := AugmentedSimplexCategory.inclusion.preimage gR
          have hgR : gR = AugmentedSimplexCategory.inclusion.map fR :=
            (AugmentedSimplexCategory.inclusion.map_preimage gR).symm
          have h1 : AugmentedSimplexCategory.tensorHom gL gR =
              AugmentedSimplexCategory.inclusion.map
                (fR ≫ SimplexCategory.mkHom (Fin.natAddOrderEmb (U.len + 1)).toOrderHom) ≫
                eqToHom (by simp [AugmentedSimplexCategory.tensorObj,
                  AugmentedSimplexCategory.tensorObjOf]; omega) := by
            rw [hgR]
            dsimp only [AugmentedSimplexCategory.tensorHom]
            rw [AugmentedSimplexCategory.inclusion.map_comp, Category.assoc]
            rfl
          rw [h1, augEval_comp, augEval_eqToHom, augEval_map]
          rfl
  | of U' =>
    cases B' with
    | star =>
      have hi : i.val < augCard (WithInitial.of U') := i.isLt
      simp only [hi, ↓reduceDIte]
      cases A with
      | star => exact PEmpty.elim gL
      | of U =>
        cases B with
        | star => rfl
        | of V =>
          let fL := AugmentedSimplexCategory.inclusion.preimage gL
          have hgL : gL = AugmentedSimplexCategory.inclusion.map fL :=
            (AugmentedSimplexCategory.inclusion.map_preimage gL).symm
          have h1 : AugmentedSimplexCategory.tensorHom gL gR =
              AugmentedSimplexCategory.inclusion.map
                (fL ≫ SimplexCategory.mkHom (Fin.castAddOrderEmb (V.len + 1)).toOrderHom) ≫
                eqToHom (by simp [AugmentedSimplexCategory.tensorObj,
                  AugmentedSimplexCategory.tensorObjOf]; omega) := by
            rw [hgL]
            dsimp only [AugmentedSimplexCategory.tensorHom]
            rw [AugmentedSimplexCategory.inclusion.map_comp, Category.assoc]
            rfl
          rw [h1, augEval_comp, augEval_eqToHom, augEval_map]
          rfl
    | of V' =>
      cases A with
      | star => exact PEmpty.elim gL
      | of U =>
        cases B with
        | star => exact PEmpty.elim gR
        | of V =>
          let fL := AugmentedSimplexCategory.inclusion.preimage gL
          let fR := AugmentedSimplexCategory.inclusion.preimage gR
          have hgL : gL = AugmentedSimplexCategory.inclusion.map fL :=
            (AugmentedSimplexCategory.inclusion.map_preimage gL).symm
          have hgR : gR = AugmentedSimplexCategory.inclusion.map fR :=
            (AugmentedSimplexCategory.inclusion.map_preimage gR).symm
          have h1 : AugmentedSimplexCategory.tensorHom gL gR =
              AugmentedSimplexCategory.inclusion.map
                (AugmentedSimplexCategory.tensorHomOf fL fR) := by
            rw [hgL, hgR]
            rfl
          rw [h1, augEval_map]
          unfold AugmentedSimplexCategory.tensorHomOf
          have hcomp : ∀ {X Y Z : SimplexCategory} (p : X ⟶ Y) (q : Y ⟶ Z) (x : Fin (X.len + 1)),
              ((p ≫ q).toOrderHom x).val = (q.toOrderHom (p.toOrderHom x)).val :=
            fun _ _ _ ↦ rfl
          rw [hcomp, hcomp, simplex_eqToHom_apply]
          have hobj : AugmentedSimplexCategory.tensorObjOf U' V' = ⦋U'.len + 1 + V'.len⦌ := by
            unfold AugmentedSimplexCategory.tensorObjOf; congr 1; omega
          have hcast1 : ((eqToHom hobj).toOrderHom i).val = i.val := simplex_eqToHom_apply hobj i
          set q := (eqToHom hobj).toOrderHom i
          change (Fin.addCases (m := U'.len + 1) (n := V'.len + 1)
            (motive := fun _ ↦ Fin (U.len + 1 + (V.len + 1)))
            (fun a ↦ Fin.castAdd (V.len + 1) (fL.toOrderHom a))
            (fun b ↦ Fin.natAdd (U.len + 1) (fR.toOrderHom b)) q).val = _
          by_cases h_lt : i.val < augCard (WithInitial.of U')
          · simp only [h_lt, ↓reduceDIte]
            have hq_lt : q.val < U'.len + 1 := by dsimp [augCard] at h_lt; omega
            have hq_eq : q = Fin.castAdd (V'.len + 1) ⟨q.val, hq_lt⟩ := Fin.ext rfl
            rw [hq_eq, Fin.addCases_left]
            simp only [Fin.val_castAdd]
            congr 2; exact Fin.ext hcast1
          · simp only [h_lt, ↓reduceDIte]
            have hq_ge : U'.len + 1 ≤ q.val := by dsimp [augCard] at h_lt; omega
            have hq_sub : q.val - (U'.len + 1) < V'.len + 1 := by
              have hqlt := q.isLt; dsimp at hqlt; omega
            have hq_eq : q = Fin.natAdd (U'.len + 1) ⟨q.val - (U'.len + 1), hq_sub⟩ := by
              apply Fin.ext; simp only [Fin.val_natAdd]; omega
            rw [hq_eq, Fin.addCases_right]
            simp only [Fin.val_natAdd, augCard]
            congr 3; exact Fin.ext (by dsimp; omega)

private def augHomOfFun {A B : AugmentedSimplexCategory}
    (f : Fin (augCard A) → Fin (augCard B)) (hmono : Monotone f) : A ⟶ B :=
  match A, B, f, hmono with
  | WithInitial.star, _, _, _ => WithInitial.starInitial.to _
  | WithInitial.of _, WithInitial.star, f, _ => Fin.elim0 (f ⟨0, Nat.succ_pos _⟩)
  | WithInitial.of _, WithInitial.of _, f, hmono =>
    AugmentedSimplexCategory.inclusion.map (SimplexCategory.Hom.mk ⟨f, hmono⟩)

private lemma augEval_augHomOfFun {A B : AugmentedSimplexCategory}
    (f : Fin (augCard A) → Fin (augCard B)) (hmono : Monotone f) (i : Fin (augCard A)) :
    (augEval (augHomOfFun f hmono) i).val = (f i).val := by
  cases A with
  | star => exact Fin.elim0 i
  | of U =>
    cases B with
    | star => exact Fin.elim0 (f ⟨0, Nat.succ_pos _⟩)
    | of V =>
      dsimp only [augHomOfFun, augEval]
      rw [AugmentedSimplexCategory.inclusion.preimage_map]
      rfl

private def delta1Cut {n : ℕ} (t : (Δ[1] : SSet.{u}) _⦋n⦌) : ℕ :=
  ordinalSumCut (U := ⦋n⦌) (A := ⦋0⦌) (B := ⦋0⦌) (SSet.stdSimplex.objEquiv t : ⦋n⦌ ⟶ ⦋1⦌)

private lemma delta1Cut_le {n : ℕ} (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    delta1Cut t ≤ n + 1 :=
  ordinalSumCut_le (U := ⦋n⦌) (A := ⦋0⦌) (B := ⦋0⦌) (SSet.stdSimplex.objEquiv t : ⦋n⦌ ⟶ ⦋1⦌)

private lemma lt_delta1Cut_iff {n : ℕ} (t : (Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) :
    i.val < delta1Cut t ↔ (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 := by
  have h := lt_ordinalSumCut_iff (U := ⦋n⦌) (A := ⦋0⦌) (B := ⦋0⦌)
    (SSet.stdSimplex.objEquiv t : ⦋n⦌ ⟶ ⦋1⦌) i
  change i.val < delta1Cut t ↔ ((SSet.stdSimplex.objEquiv t).toOrderHom i).val < 1 at h
  rw [h]
  constructor
  · intro hlt; exact Fin.ext (Nat.lt_one_iff.mp hlt)
  · intro h0; rw [h0]; decide

private lemma delta1Cut_tensorObj_eq {n : ℕ} (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    AugmentedSimplexCategory.tensorObj
        (augmentedSimplexOfCard (delta1Cut t))
        (augmentedSimplexOfCard (n + 1 - delta1Cut t)) =
      WithInitial.of ⦋n⦌ :=
  ordinalSumCut_tensorObj_eq (U := ⦋n⦌) (A := ⦋0⦌) (B := ⦋0⦌)
    (SSet.stdSimplex.objEquiv t : ⦋n⦌ ⟶ ⦋1⦌)

private def augPrefixIncl (n c : ℕ) (hc : c ≤ n + 1) :
    augmentedSimplexOfCard c ⟶ WithInitial.of ⦋n⦌ :=
  augHomOfFun
    (fun i ↦ ⟨i.val, by
      have hi : i.val < c := lt_of_lt_of_eq i.isLt (augCard_ofCard c)
      dsimp [augCard]; omega⟩)
    (fun _ _ h ↦ h)

private def augSuffixIncl (n c : ℕ) (hc : c ≤ n + 1) :
    augmentedSimplexOfCard (n + 1 - c) ⟶ WithInitial.of ⦋n⦌ :=
  augHomOfFun
    (fun j ↦ ⟨c + j.val, by
      have hj : j.val < n + 1 - c := lt_of_lt_of_eq j.isLt (augCard_ofCard _)
      dsimp [augCard]; omega⟩)
    (fun _ _ h ↦ by simp only [Fin.le_iff_val_le_val]; omega)

private def delta1CutMapLeft {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    augmentedSimplexOfCard (delta1Cut ((Δ[1] : SSet.{u}).map f.op t)) ⟶
      augmentedSimplexOfCard (delta1Cut t) :=
  augHomOfFun
    (fun i ↦
      ⟨(f.toOrderHom ⟨i.val, by
          have hi : i.val < delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
            lt_of_lt_of_eq i.isLt (augCard_ofCard _)
          have hle := delta1Cut_le ((Δ[1] : SSet.{u}).map f.op t); dsimp; omega⟩).val, by
        have hi : i.val < delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
          lt_of_lt_of_eq i.isLt (augCard_ofCard _)
        have hle := delta1Cut_le ((Δ[1] : SSet.{u}).map f.op t)
        rw [augCard_ofCard (delta1Cut t)]
        have ht0 := (lt_delta1Cut_iff ((Δ[1] : SSet.{u}).map f.op t) ⟨i.val, by omega⟩).mp hi
        exact (lt_delta1Cut_iff t (f.toOrderHom ⟨i.val, by dsimp; omega⟩)).mpr ht0⟩)
    (fun _ _ h ↦ f.toOrderHom.monotone h)

private def delta1CutMapRight {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    augmentedSimplexOfCard (m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t)) ⟶
      augmentedSimplexOfCard (n + 1 - delta1Cut t) :=
  augHomOfFun
    (fun j ↦
      ⟨(f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by
          have hj : j.val < m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
            lt_of_lt_of_eq j.isLt (augCard_ofCard _)
          dsimp; omega⟩).val - delta1Cut t, by
        have hj : j.val < m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
          lt_of_lt_of_eq j.isLt (augCard_ofCard _)
        rw [augCard_ofCard (n + 1 - delta1Cut t)]
        have hlt := (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by dsimp; omega⟩).isLt
        have hge : delta1Cut t ≤ (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by dsimp; omega⟩).val := by
          by_contra hlt'; push Not at hlt'
          have ht0 := (lt_delta1Cut_iff t (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by dsimp; omega⟩)).mp hlt'
          have hlt'' := (lt_delta1Cut_iff ((Δ[1] : SSet.{u}).map f.op t)
            ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by omega⟩).mpr ht0
          dsimp at hlt''; omega
        dsimp at hlt; omega⟩)
    (fun a b hab ↦ by
      have ha : a.val < m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
        lt_of_lt_of_eq a.isLt (augCard_ofCard _)
      have hb : b.val < m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
        lt_of_lt_of_eq b.isLt (augCard_ofCard _)
      have hmono : (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + a.val, by dsimp; omega⟩).val ≤
          (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + b.val, by dsimp; omega⟩).val :=
        f.toOrderHom.monotone (by simp only [Fin.le_iff_val_le_val]; omega)
      simp only [Fin.le_iff_val_le_val]; omega)

private lemma delta1CutMapLeft_comp_incl {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    delta1CutMapLeft f t ≫ augPrefixIncl n (delta1Cut t) (delta1Cut_le t) =
      augPrefixIncl m (delta1Cut ((Δ[1] : SSet.{u}).map f.op t)) (delta1Cut_le _) ≫
        AugmentedSimplexCategory.inclusion.map f := by
  apply augEval_ext; intro i
  rw [augEval_comp, augEval_comp, augEval_map]
  simp only [augPrefixIncl, delta1CutMapLeft, augEval_augHomOfFun]
  congr 2; apply Fin.ext; simp only [augEval_augHomOfFun]

private lemma delta1CutMapRight_comp_incl {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    delta1CutMapRight f t ≫ augSuffixIncl n (delta1Cut t) (delta1Cut_le t) =
      augSuffixIncl m (delta1Cut ((Δ[1] : SSet.{u}).map f.op t)) (delta1Cut_le _) ≫
        AugmentedSimplexCategory.inclusion.map f := by
  apply augEval_ext; intro j
  have hj : j.val < m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
    lt_of_lt_of_eq j.isLt (augCard_ofCard _)
  rw [augEval_comp, augEval_comp, augEval_map]
  simp only [augSuffixIncl, delta1CutMapRight, augEval_augHomOfFun]
  have hge : delta1Cut t ≤ (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by dsimp; omega⟩).val := by
    by_contra hlt; push Not at hlt
    have ht0 := (lt_delta1Cut_iff t (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by dsimp; omega⟩)).mp hlt
    have hlt' := (lt_delta1Cut_iff ((Δ[1] : SSet.{u}).map f.op t)
      ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by omega⟩).mpr ht0
    dsimp at hlt'; omega
  have harg : augEval (augHomOfFun (A := augmentedSimplexOfCard (m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t)))
      (B := WithInitial.of ⦋m⦌)
      (fun j ↦ ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by
        have hj' : j.val < m + 1 - delta1Cut ((Δ[1] : SSet.{u}).map f.op t) :=
          lt_of_lt_of_eq j.isLt (augCard_ofCard _)
        dsimp [augCard]; omega⟩)
      (fun _ _ h ↦ by simp only [Fin.le_iff_val_le_val]; omega)) j =
      ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) + j.val, by dsimp [augCard]; omega⟩ := by
    apply Fin.ext; simp only [augEval_augHomOfFun]
  rw [harg]
  omega

private lemma delta1CutMap_tensor_eq {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    eqToHom (delta1Cut_tensorObj_eq ((Δ[1] : SSet.{u}).map f.op t)).symm ≫
      AugmentedSimplexCategory.tensorHom (delta1CutMapLeft f t) (delta1CutMapRight f t) ≫
      eqToHom (delta1Cut_tensorObj_eq t) =
      AugmentedSimplexCategory.inclusion.map f := by
  apply augEval_ext; intro i
  have hi : i.val < m + 1 := i.isLt
  rw [augEval_comp, augEval_comp, augEval_eqToHom, augEval_tensorHom, augEval_map]
  have hq := augEval_eqToHom (delta1Cut_tensorObj_eq ((Δ[1] : SSet.{u}).map f.op t)).symm i
  set q := augEval (eqToHom (delta1Cut_tensorObj_eq ((Δ[1] : SSet.{u}).map f.op t)).symm) i
  split_ifs with h
  · simp only [delta1CutMapLeft, augEval_augHomOfFun]
    congr 2; exact Fin.ext hq
  · have h' : ¬ i.val < delta1Cut ((Δ[1] : SSet.{u}).map f.op t) := by
      rw [augCard_ofCard, hq] at h; exact h
    simp only [delta1CutMapRight, augEval_augHomOfFun, augCard_ofCard]
    have hidx : delta1Cut ((Δ[1] : SSet.{u}).map f.op t) +
        (q.val - delta1Cut ((Δ[1] : SSet.{u}).map f.op t)) = i.val := by omega
    have hge : delta1Cut t ≤ (f.toOrderHom i).val := by
      by_contra hlt; push Not at hlt
      have ht0 := (lt_delta1Cut_iff t (f.toOrderHom i)).mp hlt
      have hlt' := (lt_delta1Cut_iff ((Δ[1] : SSet.{u}).map f.op t) i).mpr ht0
      omega
    have hEq : (f.toOrderHom ⟨delta1Cut ((Δ[1] : SSet.{u}).map f.op t) +
        (q.val - delta1Cut ((Δ[1] : SSet.{u}).map f.op t)), by dsimp; omega⟩).val =
        (f.toOrderHom i).val := by
      congr 2; exact Fin.ext hidx
    omega

/-- Natural prism-collapse map `K ⊗ (Δ[1] ⊗ X) ⟶ K ⋆ˢ X`. -/
def joinPrismCollapse (K X : SSet.{u}) :
    K ⊗ ((Δ[1] : SSet.{u}) ⊗ X) ⟶ simplicialJoin K X := by
  let F := emptyAugmentation.{u}.obj K
  let G := emptyAugmentation.{u}.obj X
  letI := augmentedDayConvolution F G
  refine
    { app := fun ⟨⟨n⟩⟩ ↦ TypeCat.ofHom fun p ↦ by
        rcases p with ⟨k, t, x⟩
        let c := delta1Cut t
        let A := augmentedSimplexOfCard c
        let B := augmentedSimplexOfCard (n + 1 - c)
        let k' : F.obj (op A) := F.map (augPrefixIncl n c (delta1Cut_le t)).op k
        let x' : G.obj (op B) := G.map (augSuffixIncl n c (delta1Cut_le t)).op x
        let input : (F ⊠ G).obj (op A, op B) := by
          change F.obj (op A) × G.obj (op B)
          exact (k', x')
        let u := (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B) input
        exact (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map
          (eqToHom (delta1Cut_tensorObj_eq t).symm).op u
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨k, t, x⟩
        let f' : ⦋m⦌ ⟶ ⦋n⦌ := f.unop
        let t' : (Δ[1] : SSet.{u}) _⦋m⦌ := (Δ[1] : SSet.{u}).map f t
        let c := delta1Cut t
        let c' := delta1Cut t'
        let A := augmentedSimplexOfCard c
        let B := augmentedSimplexOfCard (n + 1 - c)
        let A' := augmentedSimplexOfCard c'
        let B' := augmentedSimplexOfCard (m + 1 - c')
        let gL : A' ⟶ A := delta1CutMapLeft f' t
        let gR : B' ⟶ B := delta1CutMapRight f' t
        let fg : (op A, op B) ⟶ (op A', op B') := gL.op ×ₘ gR.op
        let input : (F ⊠ G).obj (op A, op B) := by
          change F.obj (op A) × G.obj (op B)
          exact (F.map (augPrefixIncl n c (delta1Cut_le t)).op k,
            G.map (augSuffixIncl n c (delta1Cut_le t)).op x)
        have hnat := ConcreteCategory.congr_hom
          ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).naturality fg) input
        have hk : F.map gL.op (F.map (augPrefixIncl n c (delta1Cut_le t)).op k) =
            F.map (augPrefixIncl m c' (delta1Cut_le t')).op (K.map f k) := by
          change (F.map (augPrefixIncl n c (delta1Cut_le t)).op ≫ F.map gL.op) k = _
          rw [← F.map_comp, ← op_comp, delta1CutMapLeft_comp_incl f' t, op_comp, F.map_comp]
          rfl
        have hx : G.map gR.op (G.map (augSuffixIncl n c (delta1Cut_le t)).op x) =
            G.map (augSuffixIncl m c' (delta1Cut_le t')).op (X.map f x) := by
          change (G.map (augSuffixIncl n c (delta1Cut_le t)).op ≫ G.map gR.op) x = _
          rw [← G.map_comp, ← op_comp, delta1CutMapRight_comp_incl f' t, op_comp, G.map_comp]
          rfl
        change (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map
            (eqToHom (delta1Cut_tensorObj_eq t').symm).op
            ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A', op B')
              (F.map (augPrefixIncl m c' (delta1Cut_le t')).op (K.map f k),
                G.map (augSuffixIncl m c' (delta1Cut_le t')).op (X.map f x))) =
          (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map
            (AugmentedSimplexCategory.inclusion.map f').op
            ((CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map
              (eqToHom (delta1Cut_tensorObj_eq t).symm).op
              ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B) input))
        rw [← hk, ← hx]
        have hnat' : (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A', op B')
            (F.map gL.op (F.map (augPrefixIncl n c (delta1Cut_le t)).op k),
              G.map gR.op (G.map (augSuffixIncl n c (delta1Cut_le t)).op x)) =
            (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map
              (AugmentedSimplexCategory.tensorHom gL gR).op
              ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B) input) :=
          hnat
        rw [hnat']
        have hEq : eqToHom (delta1Cut_tensorObj_eq t').symm ≫
            AugmentedSimplexCategory.tensorHom gL gR =
            AugmentedSimplexCategory.inclusion.map f' ≫
              eqToHom (delta1Cut_tensorObj_eq t).symm := by
          have := congrArg (· ≫ eqToHom (delta1Cut_tensorObj_eq t).symm)
            (delta1CutMap_tensor_eq f' t)
          simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
        have hLHS : (F ⊛ G).map (eqToHom (delta1Cut_tensorObj_eq t').symm).op
            ((F ⊛ G).map (AugmentedSimplexCategory.tensorHom gL gR).op
              ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B) input)) =
            (F ⊛ G).map (eqToHom (delta1Cut_tensorObj_eq t').symm ≫
              AugmentedSimplexCategory.tensorHom gL gR).op
              ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B) input) := by
          rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
        have hRHS : (F ⊛ G).map (AugmentedSimplexCategory.inclusion.map f').op
            ((F ⊛ G).map (eqToHom (delta1Cut_tensorObj_eq t).symm).op
              ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B) input)) =
            (F ⊛ G).map (AugmentedSimplexCategory.inclusion.map f' ≫
              eqToHom (delta1Cut_tensorObj_eq t).symm).op
              ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B) input) := by
          rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]; rfl
        exact (hLHS.trans (by rw [hEq]; rfl)).trans hRHS.symm }

lemma joinPrismCollapse_naturality {K' K X' X : SSet.{u}}
    (j : K' ⟶ K) (g : X' ⟶ X) :
    (j ⊗ₘ (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ g)) ≫ joinPrismCollapse K X =
      joinPrismCollapse K' X' ≫ simplicialJoinMap j g := by
  let F := emptyAugmentation.{u}.obj K
  let G := emptyAugmentation.{u}.obj X
  let F' := emptyAugmentation.{u}.obj K'
  let G' := emptyAugmentation.{u}.obj X'
  let _ := augmentedDayConvolution F G
  let _ := augmentedDayConvolution F' G'
  ext ⟨⟨n⟩⟩ p
  rcases p with ⟨k', t, x'⟩
  let c := delta1Cut t
  let A := augmentedSimplexOfCard c
  let B := augmentedSimplexOfCard (n + 1 - c)
  let input' : (F' ⊠ G').obj (op A, op B) := by
    change F'.obj (op A) × G'.obj (op B)
    exact (F'.map (augPrefixIncl n c (delta1Cut_le t)).op k',
      G'.map (augSuffixIncl n c (delta1Cut_le t)).op x')
  have hunitMap :
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F' G') ≫
        Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor _)
          (CategoryTheory.MonoidalCategory.DayConvolution.map
            (emptyAugmentation.{u}.map j) (emptyAugmentation.{u}.map g)) =
      (CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
          (emptyAugmentation.{u}.map j ×ₘ emptyAugmentation.{u}.map g) ≫
        CategoryTheory.MonoidalCategory.DayConvolution.unit F G := by
    unfold CategoryTheory.MonoidalCategory.DayConvolution.map
    exact Functor.descOfIsLeftKanExtension_fac _ _ _ _
  have hmu := ConcreteCategory.congr_hom
    (NatTrans.congr_app hunitMap (op A, op B)) input'
  have hnat := ConcreteCategory.congr_hom
    ((CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map j) (emptyAugmentation.{u}.map g)).naturality
      (eqToHom (delta1Cut_tensorObj_eq t).symm).op)
    ((CategoryTheory.MonoidalCategory.DayConvolution.unit F' G').app (op A, op B) input')
  have hjk : F.map (augPrefixIncl n c (delta1Cut_le t)).op (j.app (op ⦋n⦌) k') =
      (emptyAugmentation.{u}.map j).app (op A) (F'.map (augPrefixIncl n c (delta1Cut_le t)).op k') :=
    (ConcreteCategory.congr_hom ((emptyAugmentation.{u}.map j).naturality
      (augPrefixIncl n c (delta1Cut_le t)).op) k').symm
  have hgx : G.map (augSuffixIncl n c (delta1Cut_le t)).op (g.app (op ⦋n⦌) x') =
      (emptyAugmentation.{u}.map g).app (op B) (G'.map (augSuffixIncl n c (delta1Cut_le t)).op x') :=
    (ConcreteCategory.congr_hom ((emptyAugmentation.{u}.map g).naturality
      (augSuffixIncl n c (delta1Cut_le t)).op) x').symm
  change (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map
      (eqToHom (delta1Cut_tensorObj_eq t).symm).op
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B)
        (F.map (augPrefixIncl n c (delta1Cut_le t)).op (j.app (op ⦋n⦌) k'),
          G.map (augSuffixIncl n c (delta1Cut_le t)).op (g.app (op ⦋n⦌) x'))) =
    (CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map j) (emptyAugmentation.{u}.map g)).app (op (WithInitial.of ⦋n⦌))
      ((CategoryTheory.MonoidalCategory.DayConvolution.convolution F' G').map
        (eqToHom (delta1Cut_tensorObj_eq t).symm).op
        ((CategoryTheory.MonoidalCategory.DayConvolution.unit F' G').app (op A, op B) input'))
  rw [hjk, hgx]
  exact (congrArg _ hmu).symm.trans hnat.symm

private lemma joinPrismCollapse_unit_left_eq {K X : SSet.{u}} (n c : ℕ) (hc : c = n + 1)
    (hle : c ≤ n + 1)
    (heq : AugmentedSimplexCategory.tensorObj (augmentedSimplexOfCard c)
        (augmentedSimplexOfCard (n + 1 - c)) = WithInitial.of ⦋n⦌)
    (k : (emptyAugmentation.{u}.obj K).obj (op (WithInitial.of ⦋n⦌)))
    (x : (emptyAugmentation.{u}.obj X).obj (op (WithInitial.of ⦋n⦌))) :
    let F := emptyAugmentation.{u}.obj K
    let G := emptyAugmentation.{u}.obj X
    letI := augmentedDayConvolution F G
    letI : Unique (G.obj (op WithInitial.star)) :=
      (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X)
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map (eqToHom heq.symm).op
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (op (augmentedSimplexOfCard c), op (augmentedSimplexOfCard (n + 1 - c)))
        (F.map (augPrefixIncl n c hle).op k, G.map (augSuffixIncl n c hle).op x)) =
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (op (WithInitial.of ⦋n⦌), op WithInitial.star) (k, default) := by
  subst hc
  intro F G
  let _ := augmentedDayConvolution F G
  let _ : Unique (G.obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X)
  have hinc : augPrefixIncl n (n + 1) hle = 𝟙 (WithInitial.of ⦋n⦌) := by
    apply augEval_ext; intro i
    have h1 : (𝟙 (WithInitial.of ⦋n⦌) : WithInitial.of ⦋n⦌ ⟶ WithInitial.of ⦋n⦌) =
        eqToHom rfl := rfl
    rw [h1, augEval_eqToHom]; simp only [augPrefixIncl, augEval_augHomOfFun]
  have hsub : augmentedSimplexOfCard (n + 1 - (n + 1)) = WithInitial.star := by
    simp [augmentedSimplexOfCard]
  have hmain : ∀ (B : AugmentedSimplexCategory) (hB : B = WithInitial.star)
      (g : B ⟶ WithInitial.of ⦋n⦌)
      (heq' : AugmentedSimplexCategory.tensorObj (WithInitial.of ⦋n⦌) B = WithInitial.of ⦋n⦌),
      (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map (eqToHom heq'.symm).op
        ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
          (op (WithInitial.of ⦋n⦌), op B)
          (F.map (𝟙 (WithInitial.of ⦋n⦌)).op k, G.map g.op x)) =
        (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
          (op (WithInitial.of ⦋n⦌), op WithInitial.star) (k, default) := by
    rintro _ rfl g heq'
    have hun : G.map g.op x = default := Subsingleton.elim _ _
    have hid : ∀ {Z : AugmentedSimplexCategory} (h : Z = Z) (v : (F ⊛ G).obj (op Z)),
        (F ⊛ G).map (eqToHom h).op v = v := by
      intro Z h v
      rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have hk_id : F.map (𝟙 (WithInitial.of ⦋n⦌)).op k = k := by
      rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    rw [hun, hk_id]
    exact hid heq'.symm _
  rw [hinc]
  exact hmain _ hsub _ heq

private lemma joinPrismCollapse_unit_right_eq {K X : SSet.{u}} (n c : ℕ) (hc : c = 0)
    (hle : c ≤ n + 1)
    (heq : AugmentedSimplexCategory.tensorObj (augmentedSimplexOfCard c)
        (augmentedSimplexOfCard (n + 1 - c)) = WithInitial.of ⦋n⦌)
    (k : (emptyAugmentation.{u}.obj K).obj (op (WithInitial.of ⦋n⦌)))
    (x : (emptyAugmentation.{u}.obj X).obj (op (WithInitial.of ⦋n⦌))) :
    let F := emptyAugmentation.{u}.obj K
    let G := emptyAugmentation.{u}.obj X
    letI := augmentedDayConvolution F G
    letI : Unique (F.obj (op WithInitial.star)) :=
      (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K)
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map (eqToHom heq.symm).op
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (op (augmentedSimplexOfCard c), op (augmentedSimplexOfCard (n + 1 - c)))
        (F.map (augPrefixIncl n c hle).op k, G.map (augSuffixIncl n c hle).op x)) =
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (op WithInitial.star, op (WithInitial.of ⦋n⦌)) (default, x) := by
  subst hc
  intro F G
  let _ := augmentedDayConvolution F G
  let _ : Unique (F.obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K)
  have hinc : augSuffixIncl n 0 hle = 𝟙 (WithInitial.of ⦋n⦌) := by
    apply augEval_ext; intro j
    have h1 : (𝟙 (WithInitial.of ⦋n⦌) : WithInitial.of ⦋n⦌ ⟶ WithInitial.of ⦋n⦌) =
        eqToHom rfl := rfl
    rw [h1, augEval_eqToHom]; simp only [augSuffixIncl, augEval_augHomOfFun, Nat.zero_add]
  have hmain : ∀ (A B : AugmentedSimplexCategory) (hA : A = WithInitial.star)
      (hB : B = WithInitial.of ⦋n⦌) (gL : A ⟶ WithInitial.of ⦋n⦌)
      (gR : B ⟶ WithInitial.of ⦋n⦌) (hgR : gR = eqToHom hB)
      (heq' : AugmentedSimplexCategory.tensorObj A B = WithInitial.of ⦋n⦌),
      (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).map (eqToHom heq'.symm).op
        ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app (op A, op B)
          (F.map gL.op k, G.map gR.op x)) =
        (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
          (op WithInitial.star, op (WithInitial.of ⦋n⦌)) (default, x) := by
    rintro _ _ rfl rfl gL _ rfl heq'
    have hun : F.map gL.op k = default := Subsingleton.elim _ _
    have hid : ∀ {Z : AugmentedSimplexCategory} (h : Z = Z) (v : (F ⊛ G).obj (op Z)),
        (F ⊛ G).map (eqToHom h).op v = v := by
      intro Z h v
      rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have hx_id : G.map (eqToHom (rfl : WithInitial.of ⦋n⦌ = WithInitial.of ⦋n⦌)).op x = x := by
      rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    rw [hun, hx_id]
    exact hid heq'.symm _
  exact hmain _ _ rfl rfl _ _ hinc heq

lemma joinPrismCollapse_comp_delta1 (K X : SSet.{u}) :
    (𝟙 K ⊗ₘ (SSet.stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 X)) ≫ joinPrismCollapse K X =
      CartesianMonoidalCategory.fst K ((Δ[0] : SSet.{u}) ⊗ X) ≫
        simplicialJoinLeftInclusion K X := by
  ext ⟨⟨n⟩⟩ p
  rcases p with ⟨k, u0, x⟩
  let t : (Δ[1] : SSet.{u}) _⦋n⦌ := (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) u0
  have hc : delta1Cut t = n + 1 := by
    have hle := delta1Cut_le t
    by_contra hne
    have hlt : delta1Cut t < n + 1 := by omega
    have ht0 : (SSet.stdSimplex.objEquiv t).toOrderHom ⟨delta1Cut t, hlt⟩ = 0 := by
      have h0 : (SSet.stdSimplex.objEquiv u0).toOrderHom ⟨delta1Cut t, hlt⟩ = 0 := Fin.eq_zero _
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv u0).toOrderHom ⟨delta1Cut t, hlt⟩) = 0
      rw [h0]; rfl
    have := (lt_delta1Cut_iff t ⟨delta1Cut t, hlt⟩).mpr ht0
    exact Nat.lt_irrefl _ this
  exact joinPrismCollapse_unit_left_eq n (delta1Cut t) hc (delta1Cut_le t)
    (delta1Cut_tensorObj_eq t) k x

lemma joinPrismCollapse_comp_delta0 (K X : SSet.{u}) :
    (𝟙 K ⊗ₘ (SSet.stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 X)) ≫ joinPrismCollapse K X =
      CartesianMonoidalCategory.snd K ((Δ[0] : SSet.{u}) ⊗ X) ≫
        CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) X ≫
        simplicialJoinRightInclusion K X := by
  ext ⟨⟨n⟩⟩ p
  rcases p with ⟨k, u0, x⟩
  let t : (Δ[1] : SSet.{u}) _⦋n⦌ := (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋n⦌) u0
  have hc : delta1Cut t = 0 := by
    by_contra hne
    have hgt : 0 < delta1Cut t := Nat.pos_of_ne_zero hne
    have ht0 := (lt_delta1Cut_iff t 0).mp hgt
    have h0 : (SSet.stdSimplex.objEquiv u0).toOrderHom 0 = 0 := Fin.eq_zero _
    have ht1 : (SSet.stdSimplex.objEquiv t).toOrderHom 0 = 1 := by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv u0).toOrderHom 0) = 1
      rw [h0]; rfl
    exact absurd (ht0.symm.trans ht1) (by decide)
  exact joinPrismCollapse_unit_right_eq n (delta1Cut t) hc (delta1Cut_le t)
    (delta1Cut_tensorObj_eq t) k x

private lemma standardIntervalZero_eq :
    EnrichedMappingCylinder.standardIntervalZero.{u} =
      SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
  apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i
  have hL : (SSet.stdSimplex.objEquiv
      (EnrichedMappingCylinder.standardIntervalZero.{u}.app (op ⦋n⦌) p)).toOrderHom i = 0 := by
    rfl
  have hR : (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) p)).toOrderHom i = 0 := by
    let x := (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋n⦌) p
    have hx : (SSet.stdSimplex.objEquiv x).toOrderHom i = 0 := Fin.eq_zero _
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i) = 0
    rw [hx]; rfl
  rw [hL, hR]

private lemma standardIntervalOne_eq :
    EnrichedMappingCylinder.standardIntervalOne.{u} =
      SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
  apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro p
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i
  have hL : (SSet.stdSimplex.objEquiv
      (EnrichedMappingCylinder.standardIntervalOne.{u}.app (op ⦋n⦌) p)).toOrderHom i = 1 := by
    rfl
  have hR : (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋n⦌) p)).toOrderHom i = 1 := by
    let x := (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})).app (op ⦋n⦌) p
    have hx : (SSet.stdSimplex.objEquiv x).toOrderHom i = 0 := Fin.eq_zero _
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i) = 1
    rw [hx]; rfl
  rw [hL, hR]

private lemma curry_comp_qcatArrowDom {X : SSet.{u}} {B : SSet.QCat.{u}}
    (g : (Δ[1] : SSet.{u}) ⊗ X ⟶ B.obj) :
    MonoidalClosed.curry g ≫ (qcatArrowDom B).hom =
      (MonoidalCategory.leftUnitor X).inv ≫
        (EnrichedMappingCylinder.standardIntervalZero ▷ X) ≫ g := by
  dsimp only [qcatArrowDom, functorQCatRestriction, functorQCatUnitIso]
  change (MonoidalClosed.curry g ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj) ≫
      (MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj = _
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1
  change (𝟙_ SSet.{u} ◁ (MonoidalClosed.curry g ≫
      (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj)) ≫
      (ihom.ev (𝟙_ SSet.{u})).app B.obj = _
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, ← Category.assoc, MonoidalCategory.whisker_exchange,
    Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private lemma curry_comp_qcatArrowCod {X : SSet.{u}} {B : SSet.QCat.{u}}
    (g : (Δ[1] : SSet.{u}) ⊗ X ⟶ B.obj) :
    MonoidalClosed.curry g ≫ (qcatArrowCod B).hom =
      (MonoidalCategory.leftUnitor X).inv ≫
        (EnrichedMappingCylinder.standardIntervalOne ▷ X) ≫ g := by
  dsimp only [qcatArrowCod, functorQCatRestriction, functorQCatUnitIso]
  change (MonoidalClosed.curry g ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj) ≫
      (MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj = _
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1
  change (𝟙_ SSet.{u} ◁ (MonoidalClosed.curry g ≫
      (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj)) ≫
      (ihom.ev (𝟙_ SSet.{u})).app B.obj = _
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, ← Category.assoc, MonoidalCategory.whisker_exchange,
    Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private lemma diagramUnderUniversalCone_left (Q K : SSet.{u}) (a : K ⟶ Q) :
    simplicialJoinLeftInclusion K (diagramUnderSlice Q K a) ≫
      forgetAugmentation.{u}.map (diagramUnderUniversalCone Q K a).1 = a := by
  apply NatTrans.ext; funext ⟨j⟩; apply ConcreteCategory.hom_ext; intro k
  have hstar := dayInternalHomStarOfMap_emptyAugmentation_apply a j k
  let φ := (diagramUnderUniversalCone Q K a).1
  have h2 : ((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
      (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
      (emptyAugmentation.{u}.obj Q)) φ).app (op WithInitial.star)
        (emptyAugmentationStarPoint (diagramUnderSlice Q K a)) =
      dayInternalHomStarOfMap (emptyAugmentation.{u}.map a) :=
    (diagramUnderUniversalCone Q K a).2
  let u : Unique ((emptyAugmentation.{u}.obj (diagramUnderSlice Q K a)).obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal (diagramUnderSlice Q K a))
  have hsub : emptyAugmentationStarPoint (diagramUnderSlice Q K a) = u.default :=
    u.uniq _
  have hEq : ConcreteCategory.hom
      ((((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
          (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
          (emptyAugmentation.{u}.obj Q)) φ).app (op WithInitial.star)
            (emptyAugmentationStarPoint (diagramUnderSlice Q K a))).1
        (op (WithInitial.of j))) k =
      ConcreteCategory.hom ((dayInternalHomStarOfMap (emptyAugmentation.{u}.map a)).1
        (op (WithInitial.of j))) k := by
    rw [h2]
  have hL : (simplicialJoinLeftInclusion K (diagramUnderSlice Q K a) ≫
      forgetAugmentation.{u}.map φ).app (op j) k =
      ConcreteCategory.hom
        ((((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
            (emptyAugmentation.{u}.obj (diagramUnderSlice Q K a))
            (emptyAugmentation.{u}.obj Q)) φ).app (op WithInitial.star)
              (emptyAugmentationStarPoint (diagramUnderSlice Q K a))).1
          (op (WithInitial.of j))) k := by
    rw [hsub]; rfl
  exact hL.trans (hEq.trans hstar)

/-- The underlying arrow component `diagramUnderSlice Q K a ⟶ Fun(Δ[1], Fun(K, Q))` of the
prism-collapse comparison map `Φ_K`. -/
def joyalToFatUnderSliceArrow (Q : SSet.QCat.{u}) (K : SSet.{u}) (a : K ⟶ Q.obj) :
    diagramUnderSlice Q.obj K a ⟶
      (qcatArrow (functorQCat K Q (canonicalFunctorQuasicategory K Q))).obj :=
  MonoidalClosed.curry
    (MonoidalClosed.curry
      (joinPrismCollapse K (diagramUnderSlice Q.obj K a) ≫
        forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj K a).1))

lemma joyalToFatUnderSliceArrow_comp_cod (Q : SSet.QCat.{u}) (K : SSet.{u}) (a : K ⟶ Q.obj) :
    joyalToFatUnderSliceArrow Q K a ≫
        (qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom =
      diagramUnderProjection Q.obj K a ≫
        (constantDiagram K Q (canonicalFunctorQuasicategory K Q)).hom := by
  refine (curry_comp_qcatArrowCod (B := functorQCat K Q (canonicalFunctorQuasicategory K Q)) _).trans ?_
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  change (K ◁ (MonoidalCategory.leftUnitor _).inv) ≫
      (K ◁ (EnrichedMappingCylinder.standardIntervalOne ▷ _)) ≫
      joinPrismCollapse K _ ≫ forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj K a).1 =
    MonoidalClosed.uncurry (diagramUnderProjection Q.obj K a ≫
      MonoidalClosed.curry (CartesianMonoidalCategory.snd K Q.obj))
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rw [standardIntervalOne_eq, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h0 := joinPrismCollapse_comp_delta0 K (diagramUnderSlice Q.obj K a)
  have h0' : (K ◁ (SSet.stdSimplex.δ (0 : Fin 2) ▷ diagramUnderSlice Q.obj K a)) ≫
      joinPrismCollapse K (diagramUnderSlice Q.obj K a) =
      CartesianMonoidalCategory.snd K ((Δ[0] : SSet.{u}) ⊗ diagramUnderSlice Q.obj K a) ≫
        CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj K a) ≫
        simplicialJoinRightInclusion K (diagramUnderSlice Q.obj K a) := by
    simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using h0
  rw [← Category.assoc (K ◁ (SSet.stdSimplex.δ (0 : Fin 2) ▷ _)), h0']
  simp only [Category.assoc]
  ext ⟨⟨n⟩⟩ p
  rcases p with ⟨k, x⟩
  rfl

lemma joyalToFatUnderSliceArrow_comp_dom (Q : SSet.QCat.{u}) (K : SSet.{u}) (a : K ⟶ Q.obj) :
    joyalToFatUnderSliceArrow Q K a ≫
        (qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom =
      SSet.stdSimplex.isTerminalObj₀.from (diagramUnderSlice Q.obj K a) ≫
        endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj
          (diagramVertexOfMap Q K a) := by
  refine (curry_comp_qcatArrowDom (B := functorQCat K Q (canonicalFunctorQuasicategory K Q)) _).trans ?_
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  change (K ◁ (MonoidalCategory.leftUnitor _).inv) ≫
      (K ◁ (EnrichedMappingCylinder.standardIntervalZero ▷ _)) ≫
      joinPrismCollapse K _ ≫ forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj K a).1 =
    MonoidalClosed.uncurry (SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.yonedaEquiv.symm (diagramVertexOfMap Q K a))
  have hvy : (SSet.yonedaEquiv (X := (ihom K).obj Q.obj)).symm (diagramVertexOfMap Q K a) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫ a) :=
    (SSet.yonedaEquiv (X := (ihom K).obj Q.obj)).symm_apply_apply _
  have hRHS : MonoidalClosed.uncurry
      (SSet.stdSimplex.isTerminalObj₀.from (diagramUnderSlice Q.obj K a) ≫
        (SSet.yonedaEquiv (X := (ihom K).obj Q.obj)).symm (diagramVertexOfMap Q K a)) =
      (K ◁ SSet.stdSimplex.isTerminalObj₀.from (diagramUnderSlice Q.obj K a)) ≫
        CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫ a := by
    rw [hvy, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  refine Eq.trans ?_ hRHS.symm
  rw [standardIntervalZero_eq, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h1 := joinPrismCollapse_comp_delta1 K (diagramUnderSlice Q.obj K a)
  have h1' : (K ◁ (SSet.stdSimplex.δ (1 : Fin 2) ▷ diagramUnderSlice Q.obj K a)) ≫
      joinPrismCollapse K (diagramUnderSlice Q.obj K a) =
      CartesianMonoidalCategory.fst K ((Δ[0] : SSet.{u}) ⊗ diagramUnderSlice Q.obj K a) ≫
        simplicialJoinLeftInclusion K (diagramUnderSlice Q.obj K a) := by
    simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using h1
  rw [← Category.assoc (K ◁ (SSet.stdSimplex.δ (1 : Fin 2) ▷ _)), h1', Category.assoc,
    diagramUnderUniversalCone_left Q.obj K a]
  ext ⟨⟨n⟩⟩ p
  rcases p with ⟨k, x⟩
  rfl

/-- Natural comparison morphism `Φ_K : Q_{a/} ⟶ Q^{fat}_{a/}` from Joyal's under-slice to the
fat under-slice, induced by the prism-collapse map `K ⊗ (Δ[1] ⊗ X) ⟶ K ⋆ˢ X`. -/
def joyalToFatUnderSlice (Q : SSet.QCat.{u}) (K : SSet.{u}) (a : K ⟶ Q.obj) :
    diagramUnderSlice Q.obj K a ⟶ (fatUnderSlice Q K (diagramVertexOfMap Q K a)).obj :=
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let toCocomma : diagramUnderSlice Q.obj K a ⟶ (qcatCocomma cK).obj :=
    Limits.pullback.lift
      (joyalToFatUnderSliceArrow Q K a)
      (diagramUnderProjection Q.obj K a)
      (joyalToFatUnderSliceArrow_comp_cod Q K a)
  Limits.pullback.lift
    (SSet.stdSimplex.isTerminalObj₀.from (diagramUnderSlice Q.obj K a))
    toCocomma
    (by
      change SSet.stdSimplex.isTerminalObj₀.from _ ≫ endpointVertex _ _ =
        toCocomma ≫ (qcatCocommaArrow cK).hom ≫ (qcatArrowDom _).hom
      rw [← Category.assoc]
      have hfst : toCocomma ≫ (qcatCocommaArrow cK).hom = joyalToFatUnderSliceArrow Q K a :=
        Limits.pullback.lift_fst _ _ _
      rw [hfst, joyalToFatUnderSliceArrow_comp_dom Q K a])

/-- `Φ_K` commutes with the cone-vertex projections `Q_{a/} ⟶ Q` and `Q^{fat}_{a/} ⟶ Q`. -/
lemma joyalToFatUnderSlice_comp_proj (Q : SSet.QCat.{u}) (K : SSet.{u}) (a : K ⟶ Q.obj) :
    joyalToFatUnderSlice Q K a ≫ (fatUnderSliceProj Q K (diagramVertexOfMap Q K a)).hom =
      diagramUnderProjection Q.obj K a := by
  change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ ≫ (qcatCocommaSnd _).hom = _
  rw [← Category.assoc, Limits.pullback.lift_snd]
  exact Limits.pullback.lift_snd _ _ _

/-- `Φ_K` is natural with respect to restriction along `j : K' ⟶ K`. -/
lemma joyalToFatUnderSlice_naturality (Q : SSet.QCat.{u}) {K' K : SSet.{u}}
    (j : K' ⟶ K) (a : K ⟶ Q.obj) :
    joyalToFatUnderSlice Q K a ≫
        (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫
        eqToHom (congrArg (fun v ↦ (fatUnderSlice Q K' v).obj)
          (functorQCatRestriction_diagramVertexOfMap Q j a)) =
      diagramUnderRestriction j a ≫ joyalToFatUnderSlice Q K' (j ≫ a) := by
  have heq_snd : ∀ {v₁ v₂ : (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj _⦋0⦌}
      (hv : v₁ = v₂),
      eqToHom (congrArg (fun v ↦ (fatUnderSlice Q K' v).obj) hv) ≫
        Limits.pullback.snd (endpointVertex _ v₂)
          (qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))).hom =
        Limits.pullback.snd (endpointVertex _ v₁)
          (qcatCocommaFst (constantDiagram K' Q (canonicalFunctorQuasicategory K' Q))).hom := by
    rintro v _ rfl; simp
  apply Limits.pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, Category.assoc, heq_snd (functorQCatRestriction_diagramVertexOfMap Q j a)]
    change Limits.pullback.lift _ _ _ ≫ (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) =
      (diagramUnderRestriction j a ≫ Limits.pullback.lift _ _ _) ≫ Limits.pullback.snd _ _
    rw [Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd,
      Category.assoc, Limits.pullback.lift_snd]
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      dsimp only [qcatCocommaConstantRes]
      change Limits.pullback.lift _ _ _ ≫
          (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _) =
        diagramUnderRestriction j a ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _
      rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫
          (qcatArrowMap (functorQCatRestriction j Q)).hom =
        diagramUnderRestriction j a ≫ joyalToFatUnderSliceArrow Q K' (j ≫ a)
      rw [← Category.assoc, Limits.pullback.lift_fst]
      -- Now prove: joyalToFatUnderSliceArrow Q K a ≫ qcatArrowMap (res j) =
      --   diagramUnderRestriction j a ≫ joyalToFatUnderSliceArrow Q K' (j ≫ a)
      unfold joyalToFatUnderSliceArrow
      apply MonoidalClosed.uncurry_injective
      apply MonoidalClosed.uncurry_injective
      change MonoidalClosed.uncurry (MonoidalClosed.uncurry
        (MonoidalClosed.curry (MonoidalClosed.curry _) ≫
          (ihom (Δ[1] : SSet.{u})).map ((MonoidalClosed.pre j).app Q.obj))) =
        MonoidalClosed.uncurry (MonoidalClosed.uncurry
          (diagramUnderRestriction j a ≫ MonoidalClosed.curry (MonoidalClosed.curry _)))
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have hnat := joinPrismCollapse_naturality j (𝟙 (diagramUnderSlice Q.obj K a))
      have hnat1 : (j ▷ ((Δ[1] : SSet.{u}) ⊗ diagramUnderSlice Q.obj K a)) ≫
          joinPrismCollapse K (diagramUnderSlice Q.obj K a) =
          joinPrismCollapse K' (diagramUnderSlice Q.obj K a) ≫
            simplicialJoinMap j (𝟙 (diagramUnderSlice Q.obj K a)) := by
        simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight] using hnat
      have hnat2 := joinPrismCollapse_naturality (𝟙 K') (diagramUnderRestriction j a)
      have hnat2' : (K' ◁ ((Δ[1] : SSet.{u}) ◁ diagramUnderRestriction j a)) ≫
          joinPrismCollapse K' (diagramUnderSlice Q.obj K' (j ≫ a)) =
          joinPrismCollapse K' (diagramUnderSlice Q.obj K a) ≫
            simplicialJoinMap (𝟙 K') (diagramUnderRestriction j a) := by
        simpa only [MonoidalCategory.id_tensorHom] using hnat2
      rw [← Category.assoc, hnat1, Category.assoc]
      rw [← Category.assoc (K' ◁ ((Δ[1] : SSet.{u}) ◁ diagramUnderRestriction j a)), hnat2',
        Category.assoc]
      congr 1
      have hres := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction j a
        (𝟙 (diagramUnderSlice Q.obj K a))
      rw [Category.id_comp] at hres
      have hres' := congrArg forgetAugmentation.{u}.map hres
      have hL : simplicialJoinMap j (𝟙 (diagramUnderSlice Q.obj K a)) ≫
          forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj K a).1 =
          forgetAugmentation.{u}.map
            ((augmentedDayTensorRight (emptyAugmentation.{u}.obj (diagramUnderSlice Q.obj K a))).map
              (emptyAugmentation.{u}.map j) ≫ (diagramUnderUniversalCone Q.obj K a).1) := by
        rw [CategoryTheory.Functor.map_comp]
        congr 1
        dsimp only [simplicialJoinMap, augmentedDayTensorRight]
        rw [emptyAugmentation.map_id]
        rfl
      have hR : simplicialJoinMap (𝟙 K') (diagramUnderRestriction j a) ≫
          forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj K' (j ≫ a)).1 =
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv
              (emptyAugmentation.{u}.obj K')
              (emptyAugmentation.{u}.obj Q.obj)
              (diagramUnderSlice Q.obj K a)
              (emptyAugmentation.{u}.map (j ≫ a))) (diagramUnderRestriction j a)).1 := by
        have hnatR := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
          (emptyAugmentation.{u}.obj K') (emptyAugmentation.{u}.obj Q.obj)
          (emptyAugmentation.{u}.map (j ≫ a)) (diagramUnderRestriction j a)
          (𝟙 (diagramUnderSlice Q.obj K' (j ≫ a)))
        rw [Category.comp_id] at hnatR
        refine Eq.trans ?_ (congrArg forgetAugmentation.{u}.map hnatR).symm
        rw [forgetAugmentation.{u}.map_comp]
        congr 1
        dsimp only [simplicialJoinMap, augmentedDayTensorLeft]
        rw [emptyAugmentation.map_id]
        rfl
      rw [hL, hR, hres']
      rfl
    · rw [Category.assoc, Category.assoc]
      dsimp only [qcatCocommaConstantRes]
      change Limits.pullback.lift _ _ _ ≫
          (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _) =
        diagramUnderRestriction j a ≫ Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ =
        diagramUnderRestriction j a ≫ diagramUnderProjection Q.obj K' (j ≫ a)
      rw [Limits.pullback.lift_snd]
      exact (diagramUnderRestriction_comp_projection j a).symm

end JoyalToFatUnderSliceAndColimitCoCartesian

section Section3C

open scoped Prod
open scoped CategoryTheory.MonoidalCategory.DayConvolution MonoidalCategory.ExternalProduct
open LeanLCAExactChallenge.Infinity.DirectRoofDescent

/-! ### Section 3C: `IsBicategoricalEquivalence Φ_K` and CoCartesian Deduction -/

/-- If `f : E₁ ⟶ E₂` is a morphism over `B` between two `LeftFibration`s `p₁ : E₁ ⟶ B` and
`p₂ : E₂ ⟶ B` that sends a left-anodyne morphism `i₁ : K ⟶ E₁` to a left-anodyne morphism
`i₂ : K ⟶ E₂`, then `f` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_leftFibrations_basepoint
    {K : SSet.{u}} {E₁ E₂ B : SSet.QCat.{u}}
    {p₁ : E₁.obj ⟶ B.obj} [LeftFibration p₁]
    {p₂ : E₂.obj ⟶ B.obj} [LeftFibration p₂]
    (f : E₁ ⟶ E₂) (hproj : f.hom ≫ p₂ = p₁)
    {i₁ : K ⟶ E₁.obj} (hi₁ : leftAnodyneExtensions i₁)
    {i₂ : K ⟶ E₂.obj} (hi₂ : leftAnodyneExtensions i₂)
    (hbase : i₁ ≫ f.hom = i₂) :
    IsBicategoricalEquivalence f := by
  have hlift : HasLiftingProperty i₂ p₁ := leftAnodyneExtensions_hasLiftingProperty hi₂
  have hsq : CommSq i₁ i₂ p₁ p₂ := ⟨by rw [← hbase, Category.assoc, hproj]⟩
  let gHom : E₂.obj ⟶ E₁.obj := hsq.lift
  let g : E₂ ⟶ E₁ := ObjectProperty.homMk gHom
  have hg_base : i₂ ≫ g.hom = i₁ := hsq.fac_left
  have hg_proj : g.hom ≫ p₁ = p₂ := hsq.fac_right
  let _ : Category (E₁ ⟶ E₁) := SSet.QCat.bicategory.homCategory E₁ E₁
  let _ : Category (E₂ ⟶ E₂) := SSet.QCat.bicategory.homCategory E₂ E₂
  obtain ⟨H₁, hH₁0, hH₁1, hH₁p⟩ :=
    leftFibration_verticalHomotopy_of_agree_on_leftAnodyne (p := p₁) hi₁
      (f := (𝟙 E₁ : E₁ ⟶ E₁).hom) (g := (f ≫ g).hom)
      (by
        change 𝟙 E₁.obj ≫ p₁ = (f.hom ≫ g.hom) ≫ p₁
        rw [Category.id_comp, Category.assoc, hg_proj, hproj])
      (by
        change i₁ ≫ 𝟙 E₁.obj = i₁ ≫ f.hom ≫ g.hom
        rw [Category.comp_id, ← Category.assoc, hbase, hg_base])
  obtain ⟨H₂, hH₂0, hH₂1, hH₂p⟩ :=
    leftFibration_verticalHomotopy_of_agree_on_leftAnodyne (p := p₂) hi₂
      (f := (g ≫ f).hom) (g := (𝟙 E₂ : E₂ ⟶ E₂).hom)
      (by
        change (g.hom ≫ f.hom) ≫ p₂ = 𝟙 E₂.obj ≫ p₂
        rw [Category.id_comp, Category.assoc, hproj, hg_proj])
      (by
        change i₂ ≫ g.hom ≫ f.hom = i₂ ≫ 𝟙 E₂.obj
        rw [Category.comp_id, ← Category.assoc, hg_base, hbase])
  exact isBicategoricalEquivalence_of_twoIsos f g
    (twoIso_of_verticalHomotopy_leftFibration (p := p₁) H₁ hH₁0 hH₁1 hH₁p)
    (twoIso_of_verticalHomotopy_leftFibration (p := p₂) H₂ hH₂0 hH₂1 hH₂p)

/-! #### Lifting Maps into `emptyAugmentation.obj Q` -/

private def liftToEmptyAugmentation {A : AugmentedSSet.{u}} {Q : SSet.{u}}
    (g : forgetAugmentation.{u}.obj A ⟶ Q) :
    A ⟶ emptyAugmentation.{u}.obj Q :=
  letI : Unique ((emptyAugmentation.{u}.obj Q).obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
  { app := fun X ↦
      match X with
      | op WithInitial.star => ↾fun _ ↦ default
      | op (WithInitial.of U) => g.app (op U)
    naturality := fun X Y f ↦ by
      rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
      cases X with
      | star =>
        cases Y with
        | star => apply ConcreteCategory.hom_ext; intro _; exact Subsingleton.elim _ _
        | of V => exact PEmpty.elim f.unop
      | of U =>
        cases Y with
        | star => apply ConcreteCategory.hom_ext; intro _; exact Subsingleton.elim _ _
        | of V =>
          obtain ⟨f', hf'⟩ : ∃ f' : V ⟶ U,
              (AugmentedSimplexCategory.inclusion.map f').op = f :=
            ⟨AugmentedSimplexCategory.inclusion.preimage f.unop,
              Quiver.Hom.unop_inj (AugmentedSimplexCategory.inclusion.map_preimage f.unop)⟩
          subst hf'
          exact g.naturality f'.op }

private lemma forgetAugmentation_liftToEmptyAugmentation {A : AugmentedSSet.{u}} {Q : SSet.{u}}
    (g : forgetAugmentation.{u}.obj A ⟶ Q) :
    forgetAugmentation.{u}.map (liftToEmptyAugmentation g) = g := by
  apply NatTrans.ext; funext U; rfl

private lemma emptyAugmentation_hom_ext_of_forget {A : AugmentedSSet.{u}} {Q : SSet.{u}}
    {φ ψ : A ⟶ emptyAugmentation.{u}.obj Q}
    (h : forgetAugmentation.{u}.map φ = forgetAugmentation.{u}.map ψ) : φ = ψ := by
  let _ : Unique ((emptyAugmentation.{u}.obj Q).obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
  apply NatTrans.ext; funext X
  rcases X with ⟨X⟩
  cases X with
  | star => apply ConcreteCategory.hom_ext; intro _; exact Subsingleton.elim _ _
  | of U => exact congrArg (fun η ↦ η.app (op U)) h

private lemma fixedBaseCond_of_leftIncl {Q K L : SSet.{u}} (a : K ⟶ Q)
    (g : simplicialJoin K L ⟶ Q) (hg : simplicialJoinLeftInclusion K L ≫ g = a) :
    letI := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
    ((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj L) (emptyAugmentation.{u}.obj Q)
        (liftToEmptyAugmentation g)).app (op WithInitial.star))
        (emptyAugmentationStarPoint L) =
      dayInternalHomStarOfMap (emptyAugmentation.{u}.map a) := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
  let _ : Unique ((emptyAugmentation.{u}.obj L).obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal L)
  let _ : Unique ((emptyAugmentation.{u}.obj Q).obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
  apply Subtype.ext; funext X
  rcases X with ⟨X⟩
  cases X with
  | star =>
    apply ConcreteCategory.hom_ext; intro _
    have huniq : Unique ((emptyAugmentation.{u}.obj Q).obj (op (WithInitial.star ⊗ WithInitial.star))) :=
      (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
    exact (huniq.uniq _).trans (huniq.uniq _).symm
  | of U =>
    apply ConcreteCategory.hom_ext; intro x
    have hL : (simplicialJoinLeftInclusion K L ≫ g).app (op U) x = a.app (op U) x :=
      congrFun (congrArg (fun η : K ⟶ Q ↦ (η.app (op U) : K.obj (op U) → Q.obj (op U))) hg) x
    have hstar : ConcreteCategory.hom
        ((dayInternalHomStarOfMap (emptyAugmentation.{u}.map a)).1
          (op (WithInitial.of U))) x = ConcreteCategory.hom (a.app (op U)) x :=
      dayInternalHomStarOfMap_emptyAugmentation_apply a U x
    rw [hstar]
    change ConcreteCategory.hom ((liftToEmptyAugmentation g).app (op (WithInitial.of U)))
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)).app
        (op (WithInitial.of U), op WithInitial.star) (x, emptyAugmentationStarPoint L)) =
      a.app (op U) x
    have hpt : emptyAugmentationStarPoint L = default := Subsingleton.elim _ _
    rw [hpt]
    exact hL

private lemma leftIncl_of_fixedBaseCond {Q K L : SSet.{u}} (a : K ⟶ Q)
    (φ : FixedBaseDayConvolutionMapOver (emptyAugmentation.{u}.obj K)
      (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) :
    simplicialJoinLeftInclusion K L ≫ forgetAugmentation.{u}.map φ.1 = a := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
  let _ : Unique ((emptyAugmentation.{u}.obj L).obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal L)
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  have h2 := congrArg
    (fun v : (augmentedDayInternalHom (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q)).obj (op WithInitial.star) ↦
      ConcreteCategory.hom (v.1 (op (WithInitial.of U.unop))) x) φ.2
  have hstar : ConcreteCategory.hom
      ((dayInternalHomStarOfMap (emptyAugmentation.{u}.map a)).1
        (op (WithInitial.of U.unop))) x = ConcreteCategory.hom (a.app U) x :=
    dayInternalHomStarOfMap_emptyAugmentation_apply a U.unop x
  rw [hstar] at h2
  refine Eq.trans ?_ h2
  have hpt : default = emptyAugmentationStarPoint L := Subsingleton.elim _ _
  change ConcreteCategory.hom (φ.1.app (op (WithInitial.of U.unop)))
    ((CategoryTheory.MonoidalCategory.DayConvolution.unit
      (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)).app
      (op (WithInitial.of U.unop), op WithInitial.star) (x, default)) = _
  rw [hpt]
  rfl

private lemma relativeDaySliceOverMapFixedBaseEquiv_comp_left {Q K L' L : SSet.{u}}
    (a : K ⟶ Q) (u : L' ⟶ L) (f : L ⟶ diagramUnderSlice Q K a) :
    letI := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')
    letI := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
    ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).1 =
      CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj K)) (emptyAugmentation.{u}.map u) ≫
      ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1 := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
  apply (augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
    (emptyAugmentation.{u}.obj L') (emptyAugmentation.{u}.obj Q)).injective
  have hL : (augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
      (emptyAugmentation.{u}.obj L') (emptyAugmentation.{u}.obj Q))
      ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).1 =
      emptyAugmentation.{u}.map u ≫
        (augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
          (emptyAugmentation.{u}.obj L) (emptyAugmentation.{u}.obj Q))
          ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
            (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1 := by
    let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
    apply E.functor.map_injective
    apply CommaMorphism.ext
    · have h1 : forgetAugmentation.{u}.map
          ((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
            (emptyAugmentation.{u}.obj L') (emptyAugmentation.{u}.obj Q))
            ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
              (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).1) =
          (u ≫ f) ≫ Limits.pullback.fst _ _ := by
        dsimp only [relativeDaySliceOverMapFixedBaseEquiv, relativeDaySliceFixedBaseEquiv,
          Equiv.coe_fn_mk]
        rw [Equiv.apply_symm_apply, forgetAugmentation_augmentedMapOfFixedUnderlying]
        rfl
      have h2 : forgetAugmentation.{u}.map
          ((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
            (emptyAugmentation.{u}.obj L) (emptyAugmentation.{u}.obj Q))
            ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
              (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1) =
          f ≫ Limits.pullback.fst _ _ := by
        dsimp only [relativeDaySliceOverMapFixedBaseEquiv, relativeDaySliceFixedBaseEquiv,
          Equiv.coe_fn_mk]
        rw [Equiv.apply_symm_apply, forgetAugmentation_augmentedMapOfFixedUnderlying]
        rfl
      rw [E.functor.map_comp]
      exact h1.trans (by rw [Category.assoc, ← h2]; rfl)
    · let hU' : Unique ((emptyAugmentation.{u}.obj L').obj (op WithInitial.star)) :=
        (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal L')
      let hU : Unique ((emptyAugmentation.{u}.obj L).obj (op WithInitial.star)) :=
        (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal L)
      apply ConcreteCategory.hom_ext; intro x
      have hx : x = emptyAugmentationStarPoint L' := (hU'.uniq _).trans (hU'.uniq _).symm
      rw [hx]
      have h1 := ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).2
      have h2 := ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).2
      have hu : (emptyAugmentation.{u}.map u).app (op WithInitial.star)
          (emptyAugmentationStarPoint L') = emptyAugmentationStarPoint L :=
        (hU.uniq _).trans (hU.uniq _).symm
      change ((augmentedDayHomEquiv _ _ _ _).app (op WithInitial.star))
          (emptyAugmentationStarPoint L') =
        ((augmentedDayHomEquiv _ _ _ _).app (op WithInitial.star))
          ((emptyAugmentation.{u}.map u).app (op WithInitial.star)
            (emptyAugmentationStarPoint L'))
      rw [hu, h1, h2]
  rw [hL]
  symm
  let φ := ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
    (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1
  apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro y
  apply Subtype.ext; funext Y; apply ConcreteCategory.hom_ext; intro z
  change ConcreteCategory.hom
      ((CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj K)) (emptyAugmentation.{u}.map u) ≫ φ).app (Y ⊗ X))
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')).app (Y, X) (z, y)) =
    ConcreteCategory.hom (φ.app (Y ⊗ X))
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)).app (Y, X)
        (z, (emptyAugmentation.{u}.map u).app X y))
  rw [NatTrans.comp_app]
  change ConcreteCategory.hom (φ.app (Y ⊗ X))
    (((CategoryTheory.MonoidalCategory.DayConvolution.unit
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')).app (Y, X) ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj K)) (emptyAugmentation.{u}.map u)).app (Y ⊗ X)) (z, y)) = _
  rw [CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app]
  rfl

/-! #### Left-Anodyne Basepoint of `diagramUnderSlice Q Δ[m] a` -/

/-- Retraction `⦋m + n + 1⦌ ⟶ ⦋m⦌` sending `i ≤ m` to `i` and `i > m` to `m`. -/
private def stdJoinRetractOp (m n : ℕ) :
    SimplexCategory.mk (m + n + 1) ⟶ SimplexCategory.mk m :=
  SimplexCategory.Hom.mk ⟨fun i ↦ ⟨min i.val m, by dsimp [SimplexCategory.len_mk]; omega⟩,
    fun a b hab ↦ by
      change min a.val m ≤ min b.val m
      exact min_le_min_right m hab⟩

private lemma standardJoinLeftOperator_comp_stdJoinRetractOp (m n : ℕ) :
    standardJoinLeftOperator m n ≫ stdJoinRetractOp m n = 𝟙 (SimplexCategory.mk m) := by
  apply SimplexCategory.Hom.ext; ext i
  change min i.val m = i.val
  have hi : i.val < m + 1 := i.isLt
  omega

private def stdJoinRightMapOp (m : ℕ) {n n' : ℕ}
    (φ : SimplexCategory.mk n ⟶ SimplexCategory.mk n') :
    SimplexCategory.mk (m + n + 1) ⟶ SimplexCategory.mk (m + n' + 1) :=
  SimplexCategory.Hom.mk ⟨fun i ↦
    if h : i.val < m + 1 then ⟨i.val, by dsimp [SimplexCategory.len_mk]; omega⟩
    else ⟨m + 1 + (φ.toOrderHom ⟨i.val - (m + 1), by
        have hi : i.val < m + n + 2 := i.isLt
        dsimp [SimplexCategory.len_mk]; omega⟩).val, by
      have hlt : (φ.toOrderHom ⟨i.val - (m + 1), by
          have hi : i.val < m + n + 2 := i.isLt
          dsimp [SimplexCategory.len_mk]; omega⟩).val < n' + 1 :=
        (φ.toOrderHom _).isLt
      dsimp [SimplexCategory.len_mk]; omega⟩,
    fun a b hab ↦ by
      by_cases ha : a.val < m + 1 <;> by_cases hb : b.val < m + 1
      · simp only [ha, hb, ↓reduceDIte]; exact hab
      · simp only [ha, hb, ↓reduceDIte]
        change a.val ≤ m + 1 + _; omega
      · exfalso; exact ha (lt_of_le_of_lt hab hb)
      · simp only [ha, hb, ↓reduceDIte]
        have ha' : a.val < m + n + 2 := a.isLt
        have hb' : b.val < m + n + 2 := b.isLt
        have hsub : (⟨a.val - (m + 1), by dsimp [SimplexCategory.len_mk]; omega⟩ : Fin (⦋n⦌.len + 1)) ≤
            ⟨b.val - (m + 1), by dsimp [SimplexCategory.len_mk]; omega⟩ := by
          change a.val - (m + 1) ≤ b.val - (m + 1); omega
        have hmon := φ.toOrderHom.monotone hsub
        change m + 1 + _ ≤ m + 1 + _
        omega⟩

private lemma stdJoinRightMapOp_apply_val (m : ℕ) {n n' : ℕ}
    (φ : SimplexCategory.mk n ⟶ SimplexCategory.mk n') (i : Fin (⦋m + n + 1⦌.len + 1)) :
    ((stdJoinRightMapOp m φ).toOrderHom i).val =
      if h : i.val < m + 1 then i.val
      else m + 1 + (φ.toOrderHom ⟨i.val - (m + 1), by
        have hi : i.val < m + n + 2 := i.isLt
        dsimp [SimplexCategory.len_mk]; omega⟩).val := by
  change (if h : i.val < m + 1 then (⟨i.val, _⟩ : Fin (⦋m + n' + 1⦌.len + 1))
    else ⟨m + 1 + (φ.toOrderHom ⟨i.val - (m + 1), _⟩).val, _⟩).val = _
  split_ifs <;> rfl

private lemma simplex_eqToHom_apply_val {U V : SimplexCategory} (h : U = V) (i : Fin (U.len + 1)) :
    ((eqToHom h : U ⟶ V).toOrderHom i).val = i.val := by
  subst h; rfl

private lemma simplicialJoinStdSimplexIsoNat_naturality_right
    (m : ℕ) {n n' : ℕ} (φ : SimplexCategory.mk n ⟶ SimplexCategory.mk n') :
    simplicialJoinMap (𝟙 (Δ[m] : SSet.{u})) (SSet.stdSimplex.map φ) ≫
        (simplicialJoinStdSimplexIsoNat m n').hom =
      (simplicialJoinStdSimplexIsoNat m n).hom ≫
        SSet.stdSimplex.map (stdJoinRightMapOp m φ) := by
  have hraw := simplicialJoinStdSimplexIsoRaw_naturality.{u} (𝟙 (SimplexCategory.mk m)) φ
  have hid : SSet.stdSimplex.map (𝟙 (SimplexCategory.mk m)) = 𝟙 (Δ[m] : SSet.{u}) :=
    CategoryTheory.Functor.map_id SSet.stdSimplex (SimplexCategory.mk m)
  rw [hid] at hraw
  unfold simplicialJoinStdSimplexIsoNat simplicialJoinStdSimplexIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hraw, Category.assoc]
  congr 1
  have hmap : AugmentedSimplexCategory.inclusion.map (𝟙 (SimplexCategory.mk m)) ⊗ₘ
      AugmentedSimplexCategory.inclusion.map φ =
      AugmentedSimplexCategory.inclusion.map
        (AugmentedSimplexCategory.tensorHomOf (𝟙 (SimplexCategory.mk m)) φ) := rfl
  rw [hmap, forgetAugmentationULiftYonedaInclusionIso_naturality]
  dsimp only [forgetAugmentationULiftYonedaInclusionIso, Iso.refl_hom]
  rw [Category.id_comp]
  congr 1
  apply SimplexCategory.Hom.ext; ext i
  rw [stdJoinRightMapOp_apply_val]
  have heqn : AugmentedSimplexCategory.tensorObjOf ⦋m⦌ ⦋n⦌ =
      SimplexCategory.mk (m + 1 + (n + 1) - 1) := by
    dsimp [AugmentedSimplexCategory.tensorObjOf]; congr 1; omega
  have heqn' : SimplexCategory.mk (m + 1 + (n' + 1) - 1) =
      AugmentedSimplexCategory.tensorObjOf ⦋m⦌ ⦋n'⦌ := by
    dsimp [AugmentedSimplexCategory.tensorObjOf]; congr 1; omega
  dsimp only [AugmentedSimplexCategory.tensorHomOf]
  change ((eqToHom heqn').toOrderHom
    ((SimplexCategory.mkHom _).toOrderHom ((eqToHom heqn).toOrderHom i))).val = _
  rw [simplex_eqToHom_apply_val]
  have heqi : ((eqToHom heqn).toOrderHom i).val = i.val := simplex_eqToHom_apply_val heqn i
  let x : Fin (m + 1 + (n + 1)) := (eqToHom heqn).toOrderHom i
  have hx : x.val = i.val := heqi
  change (Fin.addCases (motive := fun _ ↦ Fin (m + 1 + (n' + 1)))
    (fun j ↦ Fin.castAdd (n' + 1) (SimplexCategory.Hom.toOrderHom (𝟙 ⦋m⦌) j))
    (fun j ↦ Fin.natAdd (m + 1) (φ.toOrderHom j)) x).val = _
  by_cases hi : i.val < m + 1
  · have hlt : x.val < m + 1 := by omega
    have hx' : Fin.castAdd (n + 1) (x.castLT hlt) = x := by ext; simp
    rw [← hx', Fin.addCases_left]
    simp only [hi, ↓reduceDIte, Fin.val_castAdd]
    exact hx
  · let y : Fin (n + 1) := ⟨x.val - (m + 1), by have := x.isLt; omega⟩
    have hx' : Fin.natAdd (m + 1) y = x := by ext; simp [y]; omega
    rw [← hx', Fin.addCases_right]
    simp only [hi, ↓reduceDIte, Fin.val_natAdd]
    congr 1; congr 1; congr 1; ext; exact congrArg (· - (m + 1)) hx

/-- The homotopy operator `θ_α : ⦋m + n + 1⦌ ⟶ ⦋m + n + 1⦌` for `α : ⦋n⦌ ⟶ ⦋1⦌`:
fixes `0..m`, sends `m + 1 + j` to `m` if `α(j) = 0`, and fixes `m + 1 + j` if `α(j) = 1`. -/
private def stdJoinShiftOp (m n : ℕ) (α : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) :
    SimplexCategory.mk (m + n + 1) ⟶ SimplexCategory.mk (m + n + 1) :=
  SimplexCategory.Hom.mk ⟨fun i ↦
    if h : i.val < m + 1 then i
    else if (α.toOrderHom ⟨i.val - (m + 1), by
        have hi : i.val < m + n + 2 := i.isLt
        dsimp [SimplexCategory.len_mk]; omega⟩).val = 0 then
      ⟨m, by dsimp [SimplexCategory.len_mk]; omega⟩
    else i,
    fun a b hab ↦ by
      by_cases ha : a.val < m + 1 <;> by_cases hb : b.val < m + 1
      · simp only [ha, hb, ↓reduceDIte]; exact hab
      · simp only [ha, hb, ↓reduceDIte]
        split_ifs
        · change a.val ≤ m; omega
        · exact hab
      · exfalso; exact ha (lt_of_le_of_lt hab hb)
      · simp only [ha, hb, ↓reduceDIte]
        have ha' : a.val < m + n + 2 := a.isLt
        have hb' : b.val < m + n + 2 := b.isLt
        have hsub : (⟨a.val - (m + 1), by dsimp [SimplexCategory.len_mk]; omega⟩ : Fin (⦋n⦌.len + 1)) ≤
            ⟨b.val - (m + 1), by dsimp [SimplexCategory.len_mk]; omega⟩ := by
          change a.val - (m + 1) ≤ b.val - (m + 1); omega
        have hmon : (α.toOrderHom ⟨a.val - (m + 1), by dsimp [SimplexCategory.len_mk]; omega⟩).val ≤
            (α.toOrderHom ⟨b.val - (m + 1), by dsimp [SimplexCategory.len_mk]; omega⟩).val :=
          α.toOrderHom.monotone hsub
        split_ifs with h1 h2 h2
        · exact le_refl _
        · change m ≤ b.val; omega
        · omega
        · exact hab⟩

private lemma stdJoinShiftOp_apply_val (m n : ℕ)
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) (i : Fin (⦋m + n + 1⦌.len + 1)) :
    ((stdJoinShiftOp m n α).toOrderHom i).val =
      if h : i.val < m + 1 then i.val
      else if (α.toOrderHom ⟨i.val - (m + 1), by
          have hi : i.val < m + n + 2 := i.isLt
          dsimp [SimplexCategory.len_mk]; omega⟩).val = 0 then m
      else i.val := by
  change (if h : i.val < m + 1 then i
    else if (α.toOrderHom ⟨i.val - (m + 1), _⟩).val = 0 then ⟨m, _⟩ else i).val = _
  split_ifs <;> rfl

private lemma stdJoinRightMapOp_comp_stdJoinShiftOp (m : ℕ) {n n' : ℕ}
    (φ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) :
    stdJoinRightMapOp m φ ≫ stdJoinShiftOp m n α =
      stdJoinShiftOp m n' (φ ≫ α) ≫ stdJoinRightMapOp m φ := by
  apply SimplexCategory.Hom.ext; ext i
  change ((stdJoinShiftOp m n α).toOrderHom ((stdJoinRightMapOp m φ).toOrderHom i)).val =
    ((stdJoinRightMapOp m φ).toOrderHom ((stdJoinShiftOp m n' (φ ≫ α)).toOrderHom i)).val
  simp only [stdJoinShiftOp_apply_val, stdJoinRightMapOp_apply_val]
  by_cases hi : i.val < m + 1
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    have hge : ¬ (m + 1 + (φ.toOrderHom ⟨i.val - (m + 1), by
        have hi' : i.val < m + n' + 2 := i.isLt
        dsimp [SimplexCategory.len_mk]; omega⟩).val < m + 1) := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : (⟨m + 1 + (φ.toOrderHom ⟨i.val - (m + 1), by
        have hi' : i.val < m + n' + 2 := i.isLt
        dsimp [SimplexCategory.len_mk]; omega⟩).val - (m + 1), by
        have hlt := (φ.toOrderHom ⟨i.val - (m + 1), by
          have hi' : i.val < m + n' + 2 := i.isLt
          dsimp [SimplexCategory.len_mk]; omega⟩).isLt
        dsimp [SimplexCategory.len_mk] at hlt ⊢; omega⟩ : Fin (⦋n⦌.len + 1)) =
      φ.toOrderHom ⟨i.val - (m + 1), by
        have hi' : i.val < m + n' + 2 := i.isLt
        dsimp [SimplexCategory.len_mk]; omega⟩ := by
      ext; dsimp; omega
    rw [hsub]
    by_cases h0 : ((φ ≫ α).toOrderHom ⟨i.val - (m + 1), by
        have hi' : i.val < m + n' + 2 := i.isLt
        dsimp [SimplexCategory.len_mk]; omega⟩).val = 0
    · have h0' : (α.toOrderHom (φ.toOrderHom ⟨i.val - (m + 1), by
          have hi' : i.val < m + n' + 2 := i.isLt
          dsimp [SimplexCategory.len_mk]; omega⟩)).val = 0 := h0
      simp only [h0, h0', ↓reduceIte, show m < m + 1 by omega, ↓reduceDIte]
    · have h0' : (α.toOrderHom (φ.toOrderHom ⟨i.val - (m + 1), by
          have hi' : i.val < m + n' + 2 := i.isLt
          dsimp [SimplexCategory.len_mk]; omega⟩)).val ≠ 0 := h0
      simp only [h0, h0', ↓reduceIte, hi, ↓reduceDIte]

private def stdUnderToStd {Q : SSet.{u}} {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) (σ : (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌) :
    (Δ[m + n + 1] : SSet.{u}) ⟶ Q :=
  (simplicialJoinStdSimplexIsoNat m n).inv ≫
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
        (emptyAugmentation.{u}.map a)) (SSet.yonedaEquiv.symm σ)).1

private lemma stdUnderToStd_left {Q : SSet.{u}} {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) (σ : (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌) :
    SSet.stdSimplex.map (standardJoinLeftOperator m n) ≫ stdUnderToStd a n σ = a := by
  dsimp only [stdUnderToStd]
  rw [← simplicialJoinLeftInclusion_stdSimplex m n, Category.assoc, Iso.hom_inv_id_assoc]
  exact leftIncl_of_fixedBaseCond a _

private def stdUnderOfStd {Q : SSet.{u}} {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) (g : (Δ[m + n + 1] : SSet.{u}) ⟶ Q)
    (hg : SSet.stdSimplex.map (standardJoinLeftOperator m n) ≫ g = a) :
    (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌ :=
  SSet.yonedaEquiv
    ((relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
      (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
      (emptyAugmentation.{u}.map a)).symm
      ⟨liftToEmptyAugmentation ((simplicialJoinStdSimplexIsoNat m n).hom ≫ g),
        fixedBaseCond_of_leftIncl a _ (by
          rw [← Category.assoc, simplicialJoinLeftInclusion_stdSimplex m n, hg])⟩)

private lemma stdUnderToStd_ofStd {Q : SSet.{u}} {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) (g : (Δ[m + n + 1] : SSet.{u}) ⟶ Q)
    (hg : SSet.stdSimplex.map (standardJoinLeftOperator m n) ≫ g = a) :
    stdUnderToStd a n (stdUnderOfStd a n g hg) = g := by
  dsimp only [stdUnderToStd, stdUnderOfStd]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    forgetAugmentation_liftToEmptyAugmentation, Iso.inv_hom_id_assoc]

private lemma stdUnderOfStd_toStd {Q : SSet.{u}} {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) (σ : (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌) :
    stdUnderOfStd a n (stdUnderToStd a n σ) (stdUnderToStd_left a n σ) = σ := by
  dsimp only [stdUnderOfStd, stdUnderToStd]
  let φ := (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
    (emptyAugmentation.{u}.map a)) (SSet.yonedaEquiv.symm σ)
  have hinner : liftToEmptyAugmentation
      ((simplicialJoinStdSimplexIsoNat m n).hom ≫
        (simplicialJoinStdSimplexIsoNat m n).inv ≫ forgetAugmentation.{u}.map φ.1) = φ.1 := by
    apply emptyAugmentation_hom_ext_of_forget
    rw [forgetAugmentation_liftToEmptyAugmentation, Iso.hom_inv_id_assoc]
  have hsub : (⟨liftToEmptyAugmentation
      ((simplicialJoinStdSimplexIsoNat m n).hom ≫
        (simplicialJoinStdSimplexIsoNat m n).inv ≫ forgetAugmentation.{u}.map φ.1),
      fixedBaseCond_of_leftIncl a _ (by
        rw [← Category.assoc, simplicialJoinLeftInclusion_stdSimplex m n,
          ← simplicialJoinLeftInclusion_stdSimplex m n, Category.assoc, Iso.hom_inv_id_assoc]
        exact leftIncl_of_fixedBaseCond a φ)⟩ :
      FixedBaseDayConvolutionMapOver (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u}) (emptyAugmentation.{u}.map a)) = φ :=
    Subtype.ext hinner
  change SSet.yonedaEquiv ((relativeDaySliceOverMapFixedBaseEquiv _ _ _ _).symm _) = σ
  rw [hsub]
  dsimp only [φ]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private lemma stdUnderToStd_injective {Q : SSet.{u}} {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) {x y : (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌}
    (h : stdUnderToStd a n x = stdUnderToStd a n y) : x = y := by
  rw [← stdUnderOfStd_toStd a n x, ← stdUnderOfStd_toStd a n y]
  congr 1

private lemma stdUnderToStd_map {Q : SSet.{u}} {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ Q)
    {n n' : ℕ} (φ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (σ : (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌) :
    stdUnderToStd a n' ((diagramUnderSlice Q (Δ[m] : SSet.{u}) a).map φ.op σ) =
      SSet.stdSimplex.map (stdJoinRightMapOp m φ) ≫ stdUnderToStd a n σ := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj (Δ[n'] : SSet.{u}))
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u}))
  dsimp only [stdUnderToStd]
  have hyon : SSet.yonedaEquiv.symm ((diagramUnderSlice Q (Δ[m] : SSet.{u}) a).map φ.op σ) =
      SSet.stdSimplex.map φ ≫ SSet.yonedaEquiv.symm σ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have hnat : ((SSet.yonedaEquiv.symm σ).app (op ⦋n'⦌))
          ((Δ[n] : SSet.{u}).map φ.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) =
        (diagramUnderSlice Q (Δ[m] : SSet.{u}) a).map φ.op
          (((SSet.yonedaEquiv.symm σ).app (op ⦋n⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) :=
      ConcreteCategory.congr_hom
        ((SSet.yonedaEquiv.symm σ).naturality φ.op) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    have harg : (Δ[n] : SSet.{u}).map φ.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
        SSet.yonedaEquiv (SSet.stdSimplex.map φ) := by
      apply SSet.stdSimplex.objEquiv.injective
      change φ ≫ 𝟙 ⦋n⦌ = 𝟙 ⦋n'⦌ ≫ φ; simp
    rw [harg] at hnat
    rw [hnat]
    congr 1
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv σ).symm
  rw [hyon, relativeDaySliceOverMapFixedBaseEquiv_comp_left]
  have hfg : forgetAugmentation.{u}.map
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})))
        (emptyAugmentation.{u}.map (SSet.stdSimplex.map φ))) =
      simplicialJoinMap (𝟙 (Δ[m] : SSet.{u})) (SSet.stdSimplex.map φ) := by
    unfold simplicialJoinMap
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [forgetAugmentation.{u}.map_comp, hfg, ← Category.assoc]
  have hiso := simplicialJoinStdSimplexIsoNat_naturality_right.{u} m φ
  have hiso' : (simplicialJoinStdSimplexIsoNat m n').inv ≫
      simplicialJoinMap (𝟙 (Δ[m] : SSet.{u})) (SSet.stdSimplex.map φ) =
      SSet.stdSimplex.map (stdJoinRightMapOp m φ) ≫ (simplicialJoinStdSimplexIsoNat m n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hiso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hiso', Category.assoc]

/-- The canonical initial cone vertex `Δ[0] ⟶ diagramUnderSlice Q Δ[m] a` corresponding to
`stdJoinRetractOp m 0 ≫ a : Δ[m] ⋆ˢ Δ[0] ≅ Δ[m + 1] ⟶ Q`. -/
def diagramUnderSliceStdSimplexBasepoint (Q : SSet.{u}) (m : ℕ)
    (a : (Δ[m] : SSet.{u}) ⟶ Q) :
    (Δ[0] : SSet.{u}) ⟶ diagramUnderSlice Q (Δ[m] : SSet.{u}) a :=
  (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj Q) (Δ[0] : SSet.{u})
    (emptyAugmentation.{u}.map a)).symm
    ⟨liftToEmptyAugmentation
        ((simplicialJoinStdSimplexIsoNat m 0).hom ≫
          SSet.stdSimplex.map (stdJoinRetractOp m 0) ≫ a),
      fixedBaseCond_of_leftIncl a _ (by
        rw [← Category.assoc, simplicialJoinLeftInclusion_stdSimplex m 0,
          ← Category.assoc, ← SSet.stdSimplex.map_comp,
          standardJoinLeftOperator_comp_stdJoinRetractOp,
          CategoryTheory.Functor.map_id, Category.id_comp])⟩

private lemma stdUnderToStd_basepoint (Q : SSet.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q) :
    stdUnderToStd a 0 (SSet.yonedaEquiv (diagramUnderSliceStdSimplexBasepoint Q m a)) =
      SSet.stdSimplex.map (stdJoinRetractOp m 0) ≫ a := by
  dsimp only [stdUnderToStd, diagramUnderSliceStdSimplexBasepoint]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    forgetAugmentation_liftToEmptyAugmentation, Iso.inv_hom_id_assoc]

private lemma standardJoinLeftOperator_comp_stdJoinShiftOp (m n : ℕ)
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) :
    standardJoinLeftOperator m n ≫ stdJoinShiftOp m n α = standardJoinLeftOperator m n := by
  apply SimplexCategory.Hom.ext; ext i
  change ((stdJoinShiftOp m n α).toOrderHom ((standardJoinLeftOperator m n).toOrderHom i)).val = i.val
  rw [stdJoinShiftOp_apply_val]
  have hi : i.val < m + 1 := i.isLt
  simp [standardJoinLeftOperator, hi]

private def stdUnderStrongHomotopyApp (Q : SSet.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) (p : ((Δ[1] : SSet.{u}) _⦋n⦌) × ((diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌)) :
    (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌ :=
  stdUnderOfStd a n
    (SSet.stdSimplex.map (stdJoinShiftOp m n (SSet.stdSimplex.objEquiv p.1)) ≫
      stdUnderToStd a n p.2)
    (by
      rw [← Category.assoc, ← SSet.stdSimplex.map_comp,
        standardJoinLeftOperator_comp_stdJoinShiftOp, stdUnderToStd_left])

private lemma stdUnderToStd_strongHomotopyApp (Q : SSet.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q)
    (n : ℕ) (α : (Δ[1] : SSet.{u}) _⦋n⦌)
    (σ : (diagramUnderSlice Q (Δ[m] : SSet.{u}) a) _⦋n⦌) :
    stdUnderToStd a n (stdUnderStrongHomotopyApp Q m a n (α, σ)) =
      SSet.stdSimplex.map (stdJoinShiftOp m n (SSet.stdSimplex.objEquiv α)) ≫
        stdUnderToStd a n σ :=
  stdUnderToStd_ofStd a n _ _

private def stdUnderStrongHomotopy (Q : SSet.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q) :
    (Δ[1] : SSet.{u}) ⊗ diagramUnderSlice Q (Δ[m] : SSet.{u}) a ⟶
      diagramUnderSlice Q (Δ[m] : SSet.{u}) a where
  app U := ↾stdUnderStrongHomotopyApp Q m a U.unop.len
  naturality := fun ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ φ ↦ by
    apply ConcreteCategory.hom_ext
    rintro ⟨α, σ⟩
    apply stdUnderToStd_injective a n'
    change stdUnderToStd a n'
        (stdUnderStrongHomotopyApp Q m a n'
          ((Δ[1] : SSet.{u}).map φ α, (diagramUnderSlice Q (Δ[m] : SSet.{u}) a).map φ σ)) =
      stdUnderToStd a n'
        ((diagramUnderSlice Q (Δ[m] : SSet.{u}) a).map φ (stdUnderStrongHomotopyApp Q m a n (α, σ)))
    rw [show φ = φ.unop.op from rfl, stdUnderToStd_strongHomotopyApp, stdUnderToStd_map a φ.unop,
      stdUnderToStd_map a φ.unop, stdUnderToStd_strongHomotopyApp,
      ← Category.assoc, ← Category.assoc, ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
    have hα : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ.unop.op α) =
        φ.unop ≫ SSet.stdSimplex.objEquiv α := rfl
    rw [hα, stdJoinRightMapOp_comp_stdJoinShiftOp]

/-- The canonical initial cone vertex `diagramUnderSliceStdSimplexBasepoint Q m a :
Δ[0] ⟶ diagramUnderSlice Q Δ[m] a` is left-anodyne for every `m : ℕ`. -/
theorem diagramUnderSliceStdSimplexBasepoint_mem_leftAnodyne
    (Q : SSet.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q) :
    leftAnodyneExtensions (diagramUnderSliceStdSimplexBasepoint Q m a) := by
  let E := diagramUnderSlice Q (Δ[m] : SSet.{u}) a
  let ι : (Δ[0] : SSet.{u}) ⟶ E := diagramUnderSliceStdSimplexBasepoint Q m a
  let r : E ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from E
  have hr : ι ≫ r = 𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono ι := mono_of_mono_fac hr
  refine leftAnodyneExtensions_of_strongRetraction ι r hr (stdUnderStrongHomotopy Q m a) ?_ ?_ ?_
  · apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨t, σ⟩
    apply stdUnderToStd_injective a n
    have hL : stdUnderToStd a n
        (((SSet.stdSimplex.δ (1 : Fin 2) ▷ E) ≫ stdUnderStrongHomotopy Q m a).app (op ⦋n⦌) (t, σ)) =
        SSet.stdSimplex.map (stdJoinShiftOp m n
          (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) t))) ≫
          stdUnderToStd a n σ :=
      stdUnderToStd_strongHomotopyApp Q m a n ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) t) σ
    have hιn : ι.app (op ⦋n⦌) (r.app (op ⦋n⦌) σ) =
        E.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv ι) := by
      have hconst : r.app (op ⦋n⦌) σ =
          (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := Subsingleton.elim _ _
      rw [hconst]
      exact ConcreteCategory.congr_hom (ι.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) _
    have hR : stdUnderToStd a n
        ((CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) E ≫ r ≫ ι).app (op ⦋n⦌) (t, σ)) =
        SSet.stdSimplex.map (stdJoinRightMapOp m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
          stdJoinRetractOp m 0) ≫ a := by
      change stdUnderToStd a n (ι.app (op ⦋n⦌) (r.app (op ⦋n⦌) σ)) = _
      rw [hιn, stdUnderToStd_map, stdUnderToStd_basepoint, ← Category.assoc,
        ← SSet.stdSimplex.map_comp]
    rw [hL, hR]
    have hshift0 : stdJoinShiftOp m n
        (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) t)) =
        stdJoinRetractOp m n ≫ standardJoinLeftOperator m n := by
      apply SimplexCategory.Hom.ext; ext i
      rw [stdJoinShiftOp_apply_val]
      have hi' : i.val < m + n + 2 := i.isLt
      by_cases hi : i.val < m + 1
      · simp [stdJoinRetractOp, standardJoinLeftOperator, hi]; omega
      · have h0 : ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) t)).toOrderHom
            ⟨i.val - (m + 1), by dsimp [SimplexCategory.len_mk]; omega⟩).val = 0 := by
          change ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (t.down.toOrderHom _)).val = 0
          rw [Fin.eq_zero (t.down.toOrderHom _)]; rfl
        simp only [hi, ↓reduceDIte, h0, ↓reduceIte]
        simp [stdJoinRetractOp, standardJoinLeftOperator]; omega
    rw [hshift0, SSet.stdSimplex.map_comp, Category.assoc, stdUnderToStd_left]
    congr 2
    apply SimplexCategory.Hom.ext; ext i
    change min i.val m = min ((stdJoinRightMapOp m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom i).val m
    rw [stdJoinRightMapOp_apply_val]
    by_cases hi : i.val < m + 1
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have h0 : ((SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom
          ⟨i.val - (m + 1), by have hi' : i.val < m + n + 2 := i.isLt; dsimp [SimplexCategory.len_mk]; omega⟩).val = 0 := rfl
      rw [h0]; omega
  · apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro σ
    apply stdUnderToStd_injective a n
    have hL : stdUnderToStd a n
        ((CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫
          stdUnderStrongHomotopy Q m a).app (op ⦋n⦌) σ) =
        SSet.stdSimplex.map (stdJoinShiftOp m n
          (SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex1).app (op ⦋n⦌) σ))) ≫
          stdUnderToStd a n σ :=
      stdUnderToStd_strongHomotopyApp Q m a n ((SSet.const stdSimplex1Vertex1).app (op ⦋n⦌) σ) σ
    rw [hL]
    have hshift1 : stdJoinShiftOp m n
        (SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex1).app (op ⦋n⦌) σ)) =
        𝟙 (SimplexCategory.mk (m + n + 1)) := by
      apply SimplexCategory.Hom.ext; ext i
      rw [stdJoinShiftOp_apply_val]
      by_cases hi : i.val < m + 1
      · simp [hi]
      · have h1 : ((SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex1).app (op ⦋n⦌) σ)).toOrderHom
            ⟨i.val - (m + 1), by have hi' : i.val < m + n + 2 := i.isLt; dsimp [SimplexCategory.len_mk]; omega⟩).val = 1 := rfl
        have hne : ((SSet.stdSimplex.objEquiv ((SSet.const stdSimplex1Vertex1).app (op ⦋n⦌) σ)).toOrderHom
            ⟨i.val - (m + 1), by have hi' : i.val < m + n + 2 := i.isLt; dsimp [SimplexCategory.len_mk]; omega⟩).val ≠ 0 := by omega
        simp only [hi, ↓reduceDIte, hne, ↓reduceIte]; rfl
    rw [hshift1, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  · apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨α, t⟩
    apply stdUnderToStd_injective a n
    have hL : stdUnderToStd a n
        ((((Δ[1] : SSet.{u}) ◁ ι) ≫ stdUnderStrongHomotopy Q m a).app (op ⦋n⦌) (α, t)) =
        SSet.stdSimplex.map (stdJoinShiftOp m n (SSet.stdSimplex.objEquiv α)) ≫
          stdUnderToStd a n (ι.app (op ⦋n⦌) t) :=
      stdUnderToStd_strongHomotopyApp Q m a n α (ι.app (op ⦋n⦌) t)
    have hιn : ι.app (op ⦋n⦌) t =
        E.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (SSet.yonedaEquiv ι) := by
      have ht : t = (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := Subsingleton.elim _ _
      rw [ht]
      exact ConcreteCategory.congr_hom (ι.naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) _
    change stdUnderToStd a n _ = stdUnderToStd a n (ι.app (op ⦋n⦌) t)
    rw [hL, hιn, stdUnderToStd_map, stdUnderToStd_basepoint, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
    congr 2
    apply SimplexCategory.Hom.ext; ext i
    change min ((stdJoinRightMapOp m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom
        ((stdJoinShiftOp m n (SSet.stdSimplex.objEquiv α)).toOrderHom i)).val m =
      min ((stdJoinRightMapOp m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom i).val m
    simp only [stdJoinRightMapOp_apply_val, stdJoinShiftOp_apply_val]
    by_cases hi : i.val < m + 1
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      by_cases h0 : ((SSet.stdSimplex.objEquiv α).toOrderHom
          ⟨i.val - (m + 1), by have hi' : i.val < m + n + 2 := i.isLt; dsimp [SimplexCategory.len_mk]; omega⟩).val = 0
      · simp only [h0, ↓reduceIte, show m < m + 1 by omega, ↓reduceDIte]
        have hconst0 : ((SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom
            ⟨i.val - (m + 1), by have hi' : i.val < m + n + 2 := i.isLt; dsimp [SimplexCategory.len_mk]; omega⟩).val = 0 := rfl
        rw [hconst0]; omega
      · simp only [h0, ↓reduceIte, hi, ↓reduceDIte]

end Section3C

section Section3C2

open scoped Prod
open scoped CategoryTheory.MonoidalCategory.DayConvolution MonoidalCategory.ExternalProduct
open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne

private def stdDelta0IsoUnit_c2 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  (SSet.stdSimplex.isTerminalObj₀).uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

private lemma isBicategoricalEquivalence_eqToHom_c2 {X Y : SSet.QCat.{u}} (h : X = Y) :
    IsBicategoricalEquivalence (eqToHom h) := by
  subst h; exact isBicategoricalEquivalence_id X

private lemma functorQCatRestriction_comp_strict_c2 {K L M : SSet.{u}}
    (f : K ⟶ L) (g : L ⟶ M) (Q : SSet.QCat.{u}) :
    functorQCatRestriction (f ≫ g) Q =
      functorQCatRestriction g Q ≫ functorQCatRestriction f Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  dsimp only [functorQCatRestriction]
  change (MonoidalClosed.pre (f ≫ g)).app Q.obj =
    (MonoidalClosed.pre g).app Q.obj ≫ (MonoidalClosed.pre f).app Q.obj
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, ← Category.assoc, MonoidalCategory.whisker_exchange,
    Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]

private lemma functorQCatRestriction_id_strict_c2 (K : SSet.{u}) (Q : SSet.QCat.{u}) :
    functorQCatRestriction (𝟙 K) Q =
      𝟙 (functorQCat K Q (canonicalFunctorQuasicategory K Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  dsimp only [functorQCatRestriction]
  change (MonoidalClosed.pre (𝟙 K)).app Q.obj = 𝟙 _
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalCategory.id_whiskerRight, Category.id_comp,
    MonoidalClosed.uncurry_id_eq_ev]

/-! ### Part 1: `K = Δ[0]` — `fatUnderSlice Q Δ[0] aV ≅ edgeSourceFiber Q x` and `Φ_{Δ[0]}` -/

private lemma qcatArrowDom_hom_eq_internalHomEdgeEval₀ (Q : SSet.QCat.{u}) :
    (qcatArrowDom Q).hom = internalHomEdgeEval₀ Q.obj := by
  dsimp only [qcatArrowDom, internalHomEdgeEval₀, internalHomEvaluationAtVertex,
    functorQCatRestriction, functorQCatUnitIso]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  rfl

private lemma qcatArrowCod_hom_eq_internalHomEdgeEval₁ (Q : SSet.QCat.{u}) :
    (qcatArrowCod Q).hom = internalHomEdgeEval₁ Q.obj := by
  dsimp only [qcatArrowCod, internalHomEdgeEval₁, internalHomEvaluationAtVertex,
    functorQCatRestriction, functorQCatUnitIso]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  rfl

private def functorQCatDelta0Iso (Q : SSet.QCat.{u}) :
    functorQCat (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q) ≅ Q where
  hom := functorQCatRestriction stdDelta0IsoUnit_c2.{u}.inv Q ≫ (functorQCatUnitIso Q).hom
  inv := constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)
  hom_inv_id := by
    have hc : constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q) =
        (functorQCatUnitIso Q).inv ≫
          functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})) Q :=
      constantDiagram_eq_unitIso_comp_restriction (Δ[0] : SSet.{u}) Q
    rw [hc, Category.assoc, ← Category.assoc (functorQCatUnitIso Q).hom,
      (functorQCatUnitIso Q).hom_inv_id, Category.id_comp]
    have htu : CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) = stdDelta0IsoUnit_c2.{u}.hom :=
      CartesianMonoidalCategory.toUnit_unique _ _
    rw [htu, ← functorQCatRestriction_comp_strict_c2, stdDelta0IsoUnit_c2.{u}.hom_inv_id,
      functorQCatRestriction_id_strict_c2]
  inv_hom_id := by
    have hc : constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q) =
        (functorQCatUnitIso Q).inv ≫
          functorQCatRestriction (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})) Q :=
      constantDiagram_eq_unitIso_comp_restriction (Δ[0] : SSet.{u}) Q
    rw [hc, Category.assoc, ← Category.assoc (functorQCatRestriction _ Q),
      ← functorQCatRestriction_comp_strict_c2]
    have htu : stdDelta0IsoUnit_c2.{u}.inv ≫ CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) =
        𝟙 (𝟙_ SSet.{u}) :=
      CartesianMonoidalCategory.toUnit_unique _ _
    rw [htu, functorQCatRestriction_id_strict_c2, Category.id_comp, (functorQCatUnitIso Q).inv_hom_id]

private lemma functorQCatDelta0Iso_hom_diagramVertexOfMap (Q : SSet.QCat.{u})
    (a : (Δ[0] : SSet.{u}) ⟶ Q.obj) :
    (functorQCatDelta0Iso Q).hom.hom.app (op ⦋0⦌)
      (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a) = SSet.yonedaEquiv a := by
  change (functorQCatUnitIso Q).hom.hom.app (op ⦋0⦌)
    ((functorQCatRestriction stdDelta0IsoUnit_c2.{u}.inv Q).hom.app (op ⦋0⦌)
      (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a)) = SSet.yonedaEquiv a
  rw [functorQCatRestriction_diagramVertexOfMap]
  have hev : (functorQCatUnitIso Q).hom.hom.app (op ⦋0⦌)
      (diagramVertexOfMap Q (𝟙_ SSet.{u}) (stdDelta0IsoUnit_c2.{u}.inv ≫ a)) =
      (stdDelta0IsoUnit_c2.{u}.inv ≫ a).app (op ⦋0⦌) (PUnit.unit) := rfl
  rw [hev]
  have h0 : stdDelta0IsoUnit_c2.{u}.inv.app (op ⦋0⦌) PUnit.unit =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := Subsingleton.elim _ _
  change a.app (op ⦋0⦌) (stdDelta0IsoUnit_c2.{u}.inv.app (op ⦋0⦌) PUnit.unit) = _
  rw [h0]
  rfl

/-- Isomorphism `fatUnderSlice Q Δ[0] aV ≅ edgeSourceFiber Q.obj (yonedaEquiv a)` over `Q`. -/
def fatUnderSliceDelta0IsoEdgeSourceFiber (Q : SSet.QCat.{u})
    (a : (Δ[0] : SSet.{u}) ⟶ Q.obj) :
    (fatUnderSlice Q (Δ[0] : SSet.{u}) (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a)).obj ≅
      edgeSourceFiber Q.obj (SSet.yonedaEquiv a) :=
  let c0 := constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)
  let aV := diagramVertexOfMap Q (Δ[0] : SSet.{u}) a
  let x : Q.obj _⦋0⦌ := SSet.yonedaEquiv a
  let e0 := functorQCatDelta0Iso Q
  have he0_x : e0.hom.hom.app (op ⦋0⦌) aV = x :=
    functorQCatDelta0Iso_hom_diagramVertexOfMap Q a
  have he0_ev : endpointVertex _ aV ≫ e0.hom.hom = endpointVertex Q.obj x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have h1 : SSet.yonedaEquiv (endpointVertex _ aV) = aV := by
      change uliftYonedaEquiv (SSet.const aV) = aV
      simp [uliftYonedaEquiv, SSet.const]
    have h2 : SSet.yonedaEquiv (endpointVertex Q.obj x) = x := by
      change uliftYonedaEquiv (SSet.const x) = x
      simp [uliftYonedaEquiv, SSet.const]
    rw [h1, h2]; exact he0_x
  have he0_inv_ev : endpointVertex Q.obj x ≫ e0.inv.hom = endpointVertex _ aV := by
    rw [← he0_ev, Category.assoc]
    change endpointVertex _ aV ≫ (e0.hom ≫ e0.inv).hom = _
    rw [e0.hom_inv_id]; exact Category.comp_id _
  have hdom_hom : (qcatArrowMap e0.hom).hom ≫ internalHomEdgeEval₀ Q.obj =
      (qcatArrowDom _).hom ≫ e0.hom.hom := by
    rw [← qcatArrowDom_hom_eq_internalHomEdgeEval₀]
    exact congrArg (·.hom) (qcatArrowMap_comp_dom e0.hom)
  have hcod_hom : (qcatArrowMap e0.hom).hom ≫ internalHomEdgeEval₁ Q.obj =
      (qcatArrowCod _).hom ≫ e0.hom.hom := by
    rw [← qcatArrowCod_hom_eq_internalHomEdgeEval₁]
    exact congrArg (·.hom) (qcatArrowMap_comp_cod e0.hom)
  have hdom_inv : (qcatArrowMap e0.inv).hom ≫ (qcatArrowDom _).hom =
      internalHomEdgeEval₀ Q.obj ≫ e0.inv.hom := by
    rw [← qcatArrowDom_hom_eq_internalHomEdgeEval₀]
    exact congrArg (·.hom) (qcatArrowMap_comp_dom e0.inv)
  have hcod_inv : (qcatArrowMap e0.inv).hom ≫ (qcatArrowCod _).hom =
      internalHomEdgeEval₁ Q.obj ≫ e0.inv.hom := by
    rw [← qcatArrowCod_hom_eq_internalHomEdgeEval₁]
    exact congrArg (·.hom) (qcatArrowMap_comp_cod e0.inv)
  have he0_arr_hom_inv : (qcatArrowMap e0.hom).hom ≫ (qcatArrowMap e0.inv).hom = 𝟙 _ := by
    dsimp only [qcatArrowMap]
    change (ihom (Δ[1] : SSet.{u})).map e0.hom.hom ≫ (ihom (Δ[1] : SSet.{u})).map e0.inv.hom = _
    rw [← CategoryTheory.Functor.map_comp]
    change (ihom (Δ[1] : SSet.{u})).map (e0.hom ≫ e0.inv).hom = _
    rw [e0.hom_inv_id]; exact CategoryTheory.Functor.map_id _ _
  have he0_arr_inv_hom : (qcatArrowMap e0.inv).hom ≫ (qcatArrowMap e0.hom).hom = 𝟙 _ := by
    dsimp only [qcatArrowMap]
    change (ihom (Δ[1] : SSet.{u})).map e0.inv.hom ≫ (ihom (Δ[1] : SSet.{u})).map e0.hom.hom = _
    rw [← CategoryTheory.Functor.map_comp]
    change (ihom (Δ[1] : SSet.{u})).map (e0.inv ≫ e0.hom).hom = _
    rw [e0.inv_hom_id]; exact CategoryTheory.Functor.map_id _ _
  { hom := Limits.pullback.lift
      (Limits.pullback.fst (endpointVertex _ aV) (qcatCocommaFst c0).hom)
      (Limits.pullback.snd (endpointVertex _ aV) (qcatCocommaFst c0).hom ≫
        (qcatCocommaArrow c0).hom ≫ (qcatArrowMap e0.hom).hom)
      (by
        rw [Category.assoc, Category.assoc, hdom_hom, ← Category.assoc, ← Category.assoc]
        change _ = (Limits.pullback.snd (endpointVertex _ aV) (qcatCocommaFst c0).hom ≫
          (qcatCocommaFst c0).hom) ≫ e0.hom.hom
        rw [← Limits.pullback.condition, Category.assoc, he0_ev])
    inv := Limits.pullback.lift
      (Limits.pullback.fst (endpointVertex Q.obj x) (internalHomEdgeEval₀ Q.obj))
      (Limits.pullback.lift
        (edgeSourceFiberToHom Q.obj x ≫ (qcatArrowMap e0.inv).hom)
        (edgeSourceFiberTarget Q.obj x)
        (by
          rw [Category.assoc, hcod_inv, ← Category.assoc]
          rfl))
      (by
        have hlf : Limits.pullback.lift
            (edgeSourceFiberToHom Q.obj x ≫ (qcatArrowMap e0.inv).hom)
            (edgeSourceFiberTarget Q.obj x)
            (by rw [Category.assoc, hcod_inv, ← Category.assoc]; rfl) ≫
            (qcatCocommaArrow c0).hom =
            edgeSourceFiberToHom Q.obj x ≫ (qcatArrowMap e0.inv).hom :=
          Limits.pullback.lift_fst _ _ _
        change _ = Limits.pullback.lift _ _ _ ≫ (qcatCocommaArrow c0).hom ≫ (qcatArrowDom _).hom
        rw [← Category.assoc, hlf, Category.assoc, hdom_inv, ← Category.assoc]
        change _ = (Limits.pullback.snd (endpointVertex Q.obj x) (internalHomEdgeEval₀ Q.obj) ≫
          internalHomEdgeEval₀ Q.obj) ≫ e0.inv.hom
        rw [← Limits.pullback.condition, Category.assoc, he0_inv_ev])
    hom_inv_id := by
      apply Limits.pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst]
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ ≫ (qcatArrowMap e0.inv).hom = _
          rw [← Category.assoc, Limits.pullback.lift_snd, Category.assoc, Category.assoc,
            he0_arr_hom_inv, Category.comp_id]
          rfl
        · rw [Category.assoc, Limits.pullback.lift_snd]
          change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ ≫ internalHomEdgeEval₁ Q.obj = _
          rw [← Category.assoc, Limits.pullback.lift_snd, Category.assoc, Category.assoc,
            hcod_hom, ← Category.assoc]
          have hcond : (qcatCocommaArrow c0).hom ≫ (qcatArrowCod _).hom =
              (qcatCocommaSnd c0).hom ≫ e0.inv.hom :=
            Limits.pullback.condition
          change (Limits.pullback.snd (endpointVertex _ aV) (qcatCocommaFst c0).hom ≫
            (qcatCocommaArrow c0).hom ≫ (qcatArrowCod _).hom) ≫ e0.hom.hom = _
          rw [hcond, Category.assoc, Category.assoc]
          change _ ≫ (qcatCocommaSnd c0).hom ≫ (e0.inv ≫ e0.hom).hom = _
          rw [e0.inv_hom_id]
          exact congrArg (_ ≫ ·) (Category.comp_id _)
    inv_hom_id := by
      apply Limits.pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
        rw [← Category.assoc, Limits.pullback.lift_snd, ← Category.assoc]
        have hlf : Limits.pullback.lift
            (edgeSourceFiberToHom Q.obj x ≫ (qcatArrowMap e0.inv).hom)
            (edgeSourceFiberTarget Q.obj x)
            (by rw [Category.assoc, hcod_inv, ← Category.assoc]; rfl) ≫
            (qcatCocommaArrow c0).hom =
            edgeSourceFiberToHom Q.obj x ≫ (qcatArrowMap e0.inv).hom :=
          Limits.pullback.lift_fst _ _ _
        rw [hlf, Category.assoc, he0_arr_inv_hom]
        exact Category.comp_id _ }

private lemma fatUnderSliceDelta0IsoEdgeSourceFiber_comp_target (Q : SSet.QCat.{u})
    (a : (Δ[0] : SSet.{u}) ⟶ Q.obj) :
    (fatUnderSliceDelta0IsoEdgeSourceFiber Q a).hom ≫
        edgeSourceFiberTarget Q.obj (SSet.yonedaEquiv a) =
      (fatUnderSliceProj Q (Δ[0] : SSet.{u}) (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a)).hom := by
  let c0 := constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)
  let e0 := functorQCatDelta0Iso Q
  change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ ≫ internalHomEdgeEval₁ Q.obj = _
  rw [← Category.assoc, Limits.pullback.lift_snd, Category.assoc, Category.assoc]
  have hcod_hom : (qcatArrowMap e0.hom).hom ≫ internalHomEdgeEval₁ Q.obj =
      (qcatArrowCod _).hom ≫ e0.hom.hom := by
    rw [← qcatArrowCod_hom_eq_internalHomEdgeEval₁]
    exact congrArg (·.hom) (qcatArrowMap_comp_cod e0.hom)
  rw [hcod_hom, ← Category.assoc]
  have hcond : (qcatCocommaArrow c0).hom ≫ (qcatArrowCod _).hom =
      (qcatCocommaSnd c0).hom ≫ e0.inv.hom :=
    Limits.pullback.condition
  change (Limits.pullback.snd (endpointVertex _ (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a))
      (qcatCocommaFst c0).hom ≫ (qcatCocommaArrow c0).hom ≫ (qcatArrowCod _).hom) ≫ e0.hom.hom = _
  rw [hcond, Category.assoc, Category.assoc]
  change _ ≫ (qcatCocommaSnd c0).hom ≫ (e0.inv ≫ e0.hom).hom = _
  rw [e0.inv_hom_id]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

private def stdJoinRetractOp_c2 (m : ℕ) :
    SimplexCategory.mk (m + 0 + 1) ⟶ SimplexCategory.mk m :=
  SimplexCategory.Hom.mk ⟨fun i ↦ ⟨min i.val m, by dsimp [SimplexCategory.len_mk]; omega⟩,
    fun _ _ h ↦ min_le_min_right m h⟩

private lemma relativeDaySliceOverMapFixedBaseEquiv_comp_left_c2 {Q K L' L : SSet.{u}}
    (a : K ⟶ Q) (u : L' ⟶ L) (f : L ⟶ diagramUnderSlice Q K a) :
    letI := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')
    letI := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
    ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).1 =
      CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj K)) (emptyAugmentation.{u}.map u) ≫
      ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1 := by
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')
  let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
  apply (augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
    (emptyAugmentation.{u}.obj L') (emptyAugmentation.{u}.obj Q)).injective
  have hL : (augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
      (emptyAugmentation.{u}.obj L') (emptyAugmentation.{u}.obj Q))
      ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).1 =
      emptyAugmentation.{u}.map u ≫
        (augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
          (emptyAugmentation.{u}.obj L) (emptyAugmentation.{u}.obj Q))
          ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
            (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1 := by
    let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
    apply E.functor.map_injective
    apply CommaMorphism.ext
    · have h1 : forgetAugmentation.{u}.map
          ((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
            (emptyAugmentation.{u}.obj L') (emptyAugmentation.{u}.obj Q))
            ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
              (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).1) =
          (u ≫ f) ≫ Limits.pullback.fst _ _ := by
        dsimp only [relativeDaySliceOverMapFixedBaseEquiv, relativeDaySliceFixedBaseEquiv,
          Equiv.coe_fn_mk]
        rw [Equiv.apply_symm_apply, forgetAugmentation_augmentedMapOfFixedUnderlying]
        rfl
      have h2 : forgetAugmentation.{u}.map
          ((augmentedDayHomEquiv (emptyAugmentation.{u}.obj K)
            (emptyAugmentation.{u}.obj L) (emptyAugmentation.{u}.obj Q))
            ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
              (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1) =
          f ≫ Limits.pullback.fst _ _ := by
        dsimp only [relativeDaySliceOverMapFixedBaseEquiv, relativeDaySliceFixedBaseEquiv,
          Equiv.coe_fn_mk]
        rw [Equiv.apply_symm_apply, forgetAugmentation_augmentedMapOfFixedUnderlying]
        rfl
      rw [E.functor.map_comp]
      exact h1.trans (by rw [Category.assoc, ← h2]; rfl)
    · let hU' : Unique ((emptyAugmentation.{u}.obj L').obj (op WithInitial.star)) :=
        (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal L')
      let hU : Unique ((emptyAugmentation.{u}.obj L).obj (op WithInitial.star)) :=
        (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal L)
      apply ConcreteCategory.hom_ext; intro x
      have hx : x = emptyAugmentationStarPoint L' := (hU'.uniq _).trans (hU'.uniq _).symm
      rw [hx]
      have h1 := ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L' (emptyAugmentation.{u}.map a)) (u ≫ f)).2
      have h2 := ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
        (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).2
      have hu : (emptyAugmentation.{u}.map u).app (op WithInitial.star)
          (emptyAugmentationStarPoint L') = emptyAugmentationStarPoint L :=
        (hU.uniq _).trans (hU.uniq _).symm
      change ((augmentedDayHomEquiv _ _ _ _).app (op WithInitial.star))
          (emptyAugmentationStarPoint L') =
        ((augmentedDayHomEquiv _ _ _ _).app (op WithInitial.star))
          ((emptyAugmentation.{u}.map u).app (op WithInitial.star)
            (emptyAugmentationStarPoint L'))
      rw [hu, h1, h2]
  rw [hL]
  symm
  let φ := ((relativeDaySliceOverMapFixedBaseEquiv (emptyAugmentation.{u}.obj K)
    (emptyAugmentation.{u}.obj Q) L (emptyAugmentation.{u}.map a)) f).1
  apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro y
  apply Subtype.ext; funext Y; apply ConcreteCategory.hom_ext; intro z
  change ConcreteCategory.hom
      ((CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj K)) (emptyAugmentation.{u}.map u) ≫ φ).app (Y ⊗ X))
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')).app (Y, X) (z, y)) =
    ConcreteCategory.hom (φ.app (Y ⊗ X))
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)).app (Y, X)
        (z, (emptyAugmentation.{u}.map u).app X y))
  rw [NatTrans.comp_app]
  change ConcreteCategory.hom (φ.app (Y ⊗ X))
    (((CategoryTheory.MonoidalCategory.DayConvolution.unit
        (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L')).app (Y, X) ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (𝟙 (emptyAugmentation.{u}.obj K)) (emptyAugmentation.{u}.map u)).app (Y ⊗ X)) (z, y)) = _
  rw [CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app]
  rfl

private lemma diagramUnderSliceStdSimplexBasepoint_transpose (Q : SSet.{u}) (m : ℕ)
    (a : (Δ[m] : SSet.{u}) ⟶ Q) :
    simplicialJoinMap (𝟙 (Δ[m] : SSet.{u})) (diagramUnderSliceStdSimplexBasepoint Q m a) ≫
        forgetAugmentation.{u}.map (diagramUnderUniversalCone Q (Δ[m] : SSet.{u}) a).1 =
      (simplicialJoinStdSimplexIsoNat m 0).hom ≫
        SSet.stdSimplex.map (stdJoinRetractOp_c2 m) ≫ a := by
  have hcomp := congrArg forgetAugmentation.{u}.map
    (relativeDaySliceOverMapFixedBaseEquiv_comp_left_c2 a
      (diagramUnderSliceStdSimplexBasepoint Q m a) (𝟙 (diagramUnderSlice Q (Δ[m] : SSet.{u}) a)))
  rw [Category.comp_id, CategoryTheory.Functor.map_comp] at hcomp
  have hlhs : simplicialJoinMap (𝟙 (Δ[m] : SSet.{u})) (diagramUnderSliceStdSimplexBasepoint Q m a) ≫
      forgetAugmentation.{u}.map (diagramUnderUniversalCone Q (Δ[m] : SSet.{u}) a).1 =
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv
          (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
          (emptyAugmentation.{u}.obj Q) (Δ[0] : SSet.{u})
          (emptyAugmentation.{u}.map a)) (diagramUnderSliceStdSimplexBasepoint Q m a)).1 := by
    rw [hcomp]
    dsimp only [simplicialJoinMap, diagramUnderUniversalCone]
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hlhs]
  change forgetAugmentation.{u}.map
    ((relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
      (emptyAugmentation.{u}.obj Q) (Δ[0] : SSet.{u})
      (emptyAugmentation.{u}.map a)) (diagramUnderSliceStdSimplexBasepoint Q m a)).1 = _
  dsimp only [diagramUnderSliceStdSimplexBasepoint]
  rw [Equiv.apply_symm_apply]
  rfl

private lemma joyalToFatUnderSlice_delta0_basepoint (Q : SSet.QCat.{u})
    (a : (Δ[0] : SSet.{u}) ⟶ Q.obj) :
    diagramUnderSliceStdSimplexBasepoint Q.obj 0 a ≫
        joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) a ≫
        (fatUnderSliceDelta0IsoEdgeSourceFiber Q a).hom =
      edgeSourceFiberBasepointHom Q.obj (SSet.yonedaEquiv a) := by
  apply Limits.pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · change diagramUnderSliceStdSimplexBasepoint Q.obj 0 a ≫
        (joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) a ≫
          (fatUnderSliceDelta0IsoEdgeSourceFiber Q a).hom ≫
          edgeSourceFiberToHom Q.obj (SSet.yonedaEquiv a)) =
      edgeSourceFiberBasepointHom Q.obj (SSet.yonedaEquiv a) ≫
        edgeSourceFiberToHom Q.obj (SSet.yonedaEquiv a)
    have hL : joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) a ≫
        (fatUnderSliceDelta0IsoEdgeSourceFiber Q a).hom ≫
        edgeSourceFiberToHom Q.obj (SSet.yonedaEquiv a) =
        joyalToFatUnderSliceArrow Q (Δ[0] : SSet.{u}) a ≫
          (qcatArrowMap (functorQCatDelta0Iso Q).hom).hom := by
      let c0 := constantDiagram (Δ[0] : SSet.{u}) Q (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)
      dsimp only [fatUnderSliceDelta0IsoEdgeSourceFiber, edgeSourceFiberToHom,
        joyalToFatUnderSlice]
      rw [Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd, ← Category.assoc]
      have hlf : Limits.pullback.lift
          (joyalToFatUnderSliceArrow Q (Δ[0] : SSet.{u}) a)
          (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) a)
          (joyalToFatUnderSliceArrow_comp_cod Q (Δ[0] : SSet.{u}) a) ≫
          (qcatCocommaArrow c0).hom =
          joyalToFatUnderSliceArrow Q (Δ[0] : SSet.{u}) a :=
        Limits.pullback.lift_fst _ _ _
      rw [hlf]
    rw [hL]
    apply MonoidalClosed.uncurry_injective
    have hR : MonoidalClosed.uncurry
        (edgeSourceFiberBasepointHom Q.obj (SSet.yonedaEquiv a) ≫
          edgeSourceFiberToHom Q.obj (SSet.yonedaEquiv a)) =
        SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ≫ a := by
      rw [edgeSourceFiberBasepointHom_comp_toHom, MonoidalClosed.uncurry_curry]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, s⟩
      change Q.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (SSet.yonedaEquiv a) =
        a.app U ((SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))).app U (t, s))
      have hs : (SSet.stdSimplex.isTerminalObj₀.from ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))).app U (t, s) =
          (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := Subsingleton.elim _ _
      rw [hs]
      exact (ConcreteCategory.congr_hom (a.naturality (SimplexCategory.const U.unop ⦋0⦌ 0).op) _).symm
    rw [hR]
    have hL2 : MonoidalClosed.uncurry
        (diagramUnderSliceStdSimplexBasepoint Q.obj 0 a ≫
          joyalToFatUnderSliceArrow Q (Δ[0] : SSet.{u}) a ≫
          (qcatArrowMap (functorQCatDelta0Iso Q).hom).hom) =
        ((Δ[1] : SSet.{u}) ◁ diagramUnderSliceStdSimplexBasepoint Q.obj 0 a) ≫
          (MonoidalCategory.leftUnitor _).inv ≫ (stdDelta0IsoUnit_c2.{u}.inv ▷ _) ≫
          joinPrismCollapse (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ≫
          forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj (Δ[0] : SSet.{u}) a).1 := by
      rw [MonoidalClosed.uncurry_natural_left]
      congr 1
      change MonoidalClosed.uncurry
        (MonoidalClosed.curry (MonoidalClosed.curry
          (joinPrismCollapse (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ≫
            forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj (Δ[0] : SSet.{u}) a).1)) ≫
          (ihom (Δ[1] : SSet.{u})).map (functorQCatDelta0Iso Q).hom.hom) = _
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
      change MonoidalClosed.curry
          (joinPrismCollapse (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ≫
            forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj (Δ[0] : SSet.{u}) a).1) ≫
        (MonoidalClosed.pre stdDelta0IsoUnit_c2.{u}.inv).app Q.obj ≫
        (MonoidalClosed.unitIsoSelf Q.obj).hom = _
      rw [← Category.assoc]
      have hpre : MonoidalClosed.curry
          (joinPrismCollapse (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ≫
            forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj (Δ[0] : SSet.{u}) a).1) ≫
          (MonoidalClosed.pre stdDelta0IsoUnit_c2.{u}.inv).app Q.obj =
          MonoidalClosed.curry
            ((stdDelta0IsoUnit_c2.{u}.inv ▷ _) ≫
              joinPrismCollapse (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ≫
              forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj (Δ[0] : SSet.{u}) a).1) := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc]
        let f : (Δ[0] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ⟶ Q.obj :=
          joinPrismCollapse (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ≫
            forgetAugmentation.{u}.map (diagramUnderUniversalCone Q.obj (Δ[0] : SSet.{u}) a).1
        have hw : (𝟙_ SSet.{u}) ◁ MonoidalClosed.curry f ≫
            stdDelta0IsoUnit_c2.{u}.inv ▷ ((ihom (Δ[0] : SSet.{u})).obj Q.obj) =
            stdDelta0IsoUnit_c2.{u}.inv ▷ ((Δ[1] : SSet.{u}) ⊗ diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) ≫
            (Δ[0] : SSet.{u}) ◁ MonoidalClosed.curry f :=
          (MonoidalCategory.whisker_exchange stdDelta0IsoUnit_c2.{u}.inv (MonoidalClosed.curry f)).symm
        rw [hw, Category.assoc, ← MonoidalClosed.uncurry_eq,
          MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      rw [hpre]
      have hunit : ∀ {X : SSet.{u}} (f : (𝟙_ SSet.{u}) ⊗ X ⟶ Q.obj),
          MonoidalClosed.curry f ≫ (MonoidalClosed.unitIsoSelf Q.obj).hom =
            (MonoidalCategory.leftUnitor X).inv ≫ f := by
        intro X f
        calc MonoidalClosed.curry f ≫ (MonoidalClosed.unitIsoSelf Q.obj).hom
            = (MonoidalCategory.leftUnitor X).inv ≫ ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry f) ≫
                (MonoidalCategory.leftUnitor _).hom ≫
                (MonoidalClosed.unitIsoSelf Q.obj).hom := by
              rw [← Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality,
                Category.assoc, Iso.inv_hom_id_assoc]
          _ = (MonoidalCategory.leftUnitor X).inv ≫ ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry f) ≫
                (ihom.ev (𝟙_ SSet.{u})).app Q.obj := rfl
          _ = (MonoidalCategory.leftUnitor X).inv ≫ f := by
              rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      exact hunit _
    rw [hL2]
    have hnat := joinPrismCollapse_naturality (𝟙 (Δ[0] : SSet.{u}))
      (diagramUnderSliceStdSimplexBasepoint Q.obj 0 a)
    have hnat' : ((Δ[0] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ diagramUnderSliceStdSimplexBasepoint Q.obj 0 a)) ≫
        joinPrismCollapse (Δ[0] : SSet.{u}) (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) =
        joinPrismCollapse (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (diagramUnderSliceStdSimplexBasepoint Q.obj 0 a) := by
      simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.id_whiskerRight] using hnat
    have hslide : ((Δ[1] : SSet.{u}) ◁ diagramUnderSliceStdSimplexBasepoint Q.obj 0 a) ≫
        (MonoidalCategory.leftUnitor _).inv ≫ (stdDelta0IsoUnit_c2.{u}.inv ▷ _) =
        (MonoidalCategory.leftUnitor _).inv ≫ (stdDelta0IsoUnit_c2.{u}.inv ▷ _) ≫
        ((Δ[0] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ diagramUnderSliceStdSimplexBasepoint Q.obj 0 a)) := by
      rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
        ← MonoidalCategory.whisker_exchange]
    rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ _), ← Category.assoc _ (stdDelta0IsoUnit_c2.{u}.inv ▷ _),
      Category.assoc ((Δ[1] : SSet.{u}) ◁ _), hslide, Category.assoc, Category.assoc,
      ← Category.assoc ((Δ[0] : SSet.{u}) ◁ _), hnat', Category.assoc,
      diagramUnderSliceStdSimplexBasepoint_transpose Q.obj 0 a]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For `K = Δ[0]`, the natural comparison `Φ_{Δ[0]} : Q_{a/} ⟶ Q^{fat}_{a/}` is a
bicategorical equivalence. -/
theorem joyalToFatUnderSlice_delta0_isBicategoricalEquivalence
    (Q : SSet.QCat.{u}) (a : (Δ[0] : SSet.{u}) ⟶ Q.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : LeftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) a) :=
      diagramUnderProjection_stdSimplex_leftFibration Q.obj 0 a
    have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) a)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) a) :
        (⟨diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a, inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q (Δ[0] : SSet.{u}) (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a)) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) a) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 0 a
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) a)
  let e := fatUnderSliceDelta0IsoEdgeSourceFiber Q a
  have : LeftFibration (fatUnderSliceProj Q (Δ[0] : SSet.{u})
      (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a)).hom := by
    rw [← fatUnderSliceDelta0IsoEdgeSourceFiber_comp_target Q a]
    exact leftFibration_of_iso_left e (edgeSourceFiberTarget Q.obj (SSet.yonedaEquiv a))
  have hi2 : leftAnodyneExtensions
      (diagramUnderSliceStdSimplexBasepoint Q.obj 0 a ≫
        joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) a) := by
    have heq : diagramUnderSliceStdSimplexBasepoint Q.obj 0 a ≫
        joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) a =
        edgeSourceFiberBasepointHom Q.obj (SSet.yonedaEquiv a) ≫ e.inv := by
      rw [← joyalToFatUnderSlice_delta0_basepoint Q a, Category.assoc, Category.assoc,
        e.hom_inv_id, Category.comp_id]
    rw [heq]
    exact leftAnodyneExtensions.comp_mem _ _
      (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions Q.obj (SSet.yonedaEquiv a))
      (leftAnodyneExtensions.of_isIso e.inv)
  exact isBicategoricalEquivalence_of_leftFibrations_basepoint
    (p₁ := diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) a)
    (p₂ := (fatUnderSliceProj Q (Δ[0] : SSet.{u})
      (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a)).hom)
    (ObjectProperty.homMk (joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) a) :
      (⟨diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) a, inferInstance⟩ : SSet.QCat.{u}) ⟶
        fatUnderSlice Q (Δ[0] : SSet.{u}) (diagramVertexOfMap Q (Δ[0] : SSet.{u}) a))
    (by exact joyalToFatUnderSlice_comp_proj Q (Δ[0] : SSet.{u}) a)
    (diagramUnderSliceStdSimplexBasepoint_mem_leftAnodyne Q.obj 0 a)
    hi2
    rfl

/-! ### Part 2: `K = Δ[m]` (all `m : ℕ`) via terminal vertex `vLast m : Δ[0] ⟶ Δ[m]` -/

/-- The terminal vertex `Δ[0] ⟶ Δ[m]` selecting `Fin.last m`. -/
def stdSimplexTerminalVertex (m : ℕ) : (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))

private def deltaMTerminalHomotopy (m : ℕ) :
    (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) where
  app n := ↾fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i ↦
        if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0
        then (SSet.stdSimplex.objEquiv p.1).toOrderHom i
        else Fin.last m,
        fun i j hij ↦ by
          by_cases hi : (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0
          · by_cases hj : (SSet.stdSimplex.objEquiv p.2).toOrderHom j = 0
            · simp only [hi, hj, ↓reduceIte]
              exact (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hij
            · simp only [hi, hj, ↓reduceIte]
              exact Fin.le_last _
          · have hj : (SSet.stdSimplex.objEquiv p.2).toOrderHom j ≠ 0 := by
              intro h0
              have hle := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hij
              rw [h0] at hle
              exact hi (le_antisymm hle (Fin.zero_le _))
            simp only [hi, hj, ↓reduceIte]
            exact le_rfl⟩)
  naturality _ _ _ := by
    ext ⟨p1, p2⟩
    apply SSet.stdSimplex.ext; intro i
    rfl

private theorem fatUnderRestriction_stdSimplexTerminalVertex_isBicategoricalEquivalence
    (Q : SSet.QCat.{u}) (m : ℕ)
    (aV : (functorQCat (Δ[m] : SSet.{u}) Q
      (canonicalFunctorQuasicategory (Δ[m] : SSet.{u}) Q)).obj _⦋0⦌) :
    IsBicategoricalEquivalence
      (fatUnderRestriction Q (stdSimplexTerminalVertex.{u} m) aV) := by
  let vUnit : (𝟙_ SSet.{u}) ⟶ (Δ[m] : SSet.{u}) :=
    stdDelta0IsoUnit_c2.{u}.inv ≫ stdSimplexTerminalVertex.{u} m
  have hvUnit : IsBicategoricalEquivalence (fatUnderRestriction Q vUnit aV) := by
    refine fatUnderRestriction_isBicategoricalEquivalence_of_terminalVertex Q
      vUnit (deltaMTerminalHomotopy m) ?_ ?_ ?_ aV
    · apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.ext; intro i
      change (if (0 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv x).toOrderHom i else Fin.last m) = _
      rfl
    · apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.ext; intro i
      change (if (1 : Fin 2) = 0 then (SSet.stdSimplex.objEquiv x).toOrderHom i else Fin.last m) =
        Fin.last m
      rfl
    · apply NatTrans.ext; funext ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨u, t⟩
      apply SSet.stdSimplex.ext; intro i
      change (if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then Fin.last m else Fin.last m) =
        Fin.last m
      simp
  have hcomp := fatUnderRestriction_comp Q stdDelta0IsoUnit_c2.{u}.inv
    (stdSimplexTerminalVertex.{u} m) aV
  have hiso : IsBicategoricalEquivalence
      (fatUnderRestriction Q stdDelta0IsoUnit_c2.{u}.inv
        ((functorQCatRestriction (stdSimplexTerminalVertex.{u} m) Q).hom.app (op ⦋0⦌) aV)) :=
    fatUnderRestriction_isBicategoricalEquivalence_of_iso Q stdDelta0IsoUnit_c2.{u}.symm _
  have hcomp_eq : IsBicategoricalEquivalence
      (fatUnderRestriction Q (stdSimplexTerminalVertex.{u} m) aV ≫
        fatUnderRestriction Q stdDelta0IsoUnit_c2.{u}.inv
          ((functorQCatRestriction (stdSimplexTerminalVertex.{u} m) Q).hom.app (op ⦋0⦌) aV)) := by
    rw [← Category.assoc] at hcomp
    exact IsBicategoricalEquivalence.of_comp_right (isBicategoricalEquivalence_eqToHom_c2 _)
      (by rw [← hcomp]; exact hvUnit)
  exact IsBicategoricalEquivalence.of_comp_right hiso hcomp_eq

private lemma emptyAugmentation_hom_ext_of_forget_c2 {A : AugmentedSSet.{u}} {Q : SSet.{u}}
    {φ ψ : A ⟶ emptyAugmentation.{u}.obj Q}
    (h : forgetAugmentation.{u}.map φ = forgetAugmentation.{u}.map ψ) : φ = ψ := by
  let _ : Unique ((emptyAugmentation.{u}.obj Q).obj (op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Q)
  apply NatTrans.ext; funext X
  rcases X with ⟨X⟩
  cases X with
  | star => apply ConcreteCategory.hom_ext; intro _; exact Subsingleton.elim _ _
  | of U => exact congrArg (fun η ↦ η.app (op U)) h

private lemma simplicialJoinMap_id_c2 (A B : SSet.{u}) :
    simplicialJoinMap (𝟙 A) (𝟙 B) = 𝟙 (simplicialJoin A B) :=
  ordinaryJoinBifunctor.map_id (A, B)

private lemma simplicialJoinMap_comp_c2 {A B C D E F : SSet.{u}}
    (f₁ : A ⟶ B) (f₂ : B ⟶ C) (g₁ : D ⟶ E) (g₂ : E ⟶ F) :
    simplicialJoinMap (f₁ ≫ f₂) (g₁ ≫ g₂) =
      simplicialJoinMap f₁ g₁ ≫ simplicialJoinMap f₂ g₂ :=
  ordinaryJoinBifunctor.map_comp (X := (A, D)) (Y := (B, E)) (Z := (C, F)) (f₁, g₁) (f₂, g₂)

private def stdJoinVLastOp (m : ℕ) : ⦋1⦌ ⟶ ⦋m + 0 + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin 2 ↦
    if i.val = 0 then ⟨m, by dsimp [SimplexCategory.len_mk]; omega⟩
    else ⟨m + 1, by dsimp [SimplexCategory.len_mk]; omega⟩,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma simplicialJoinStdSimplexIsoNat_naturality_vLast (m : ℕ) :
    simplicialJoinMap (stdSimplexTerminalVertex.{u} m) (𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdSimplexIsoNat.{u} m 0).hom =
      (simplicialJoinStdSimplexIsoNat.{u} 0 0).hom ≫
        SSet.stdSimplex.map (stdJoinVLastOp m) := by
  induction m with
  | zero =>
    have hv0 : stdSimplexTerminalVertex.{u} 0 = 𝟙 (Δ[0] : SSet.{u}) := by
      dsimp only [stdSimplexTerminalVertex]
      have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
      rw [h]; exact CategoryTheory.Functor.map_id _ _
    have hm0 : stdJoinVLastOp 0 = 𝟙 ⦋1⦌ := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
    rw [hv0, simplicialJoinMap_id_c2, Category.id_comp, hm0, CategoryTheory.Functor.map_id,
      Category.comp_id]
  | succ m ih =>
    have hstep : stdSimplexTerminalVertex.{u} (m + 1) =
        stdSimplexTerminalVertex.{u} m ≫ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (m + 2))) := by
      dsimp only [stdSimplexTerminalVertex]
      rw [← SSet.stdSimplex.map_comp]
      congr 1
    rw [hstep, show (𝟙 (Δ[0] : SSet.{u})) = 𝟙 (Δ[0] : SSet.{u}) ≫ 𝟙 (Δ[0] : SSet.{u}) from
        (Category.id_comp _).symm,
      simplicialJoinMap_comp_c2, Category.assoc,
      simplicialJoinStdSimplexIsoNat_naturality_leftCoface m 0 (0 : Fin (m + 2)),
      ← Category.assoc, ih, Category.assoc, ← SSet.stdSimplex.map_comp]
    congr 2; apply SimplexCategory.Hom.ext; ext i
    fin_cases i <;> simp [stdJoinVLastOp, leftJoinCoface, SimplexCategory.δ]

private lemma diagramUnderSliceStdSimplexBasepoint_comp_vLast
    (Q : SSet.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q) :
    diagramUnderSliceStdSimplexBasepoint Q m a ≫
        diagramUnderRestriction (stdSimplexTerminalVertex.{u} m) a =
      diagramUnderSliceStdSimplexBasepoint Q 0 (stdSimplexTerminalVertex.{u} m ≫ a) := by
  apply (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj Q) (Δ[0] : SSet.{u})
    (emptyAugmentation.{u}.map (stdSimplexTerminalVertex.{u} m ≫ a))).injective
  apply Subtype.ext
  apply emptyAugmentation_hom_ext_of_forget_c2
  have hL1 := congrArg forgetAugmentation.{u}.map
    (relativeDaySliceOverMapFixedBaseEquiv_comp_left_c2 (stdSimplexTerminalVertex.{u} m ≫ a)
      (diagramUnderSliceStdSimplexBasepoint Q m a)
      (diagramUnderRestriction (stdSimplexTerminalVertex.{u} m) a))
  rw [forgetAugmentation.{u}.map_comp] at hL1
  have hres : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (diagramUnderSlice Q (Δ[m] : SSet.{u}) a)
        (emptyAugmentation.{u}.map (stdSimplexTerminalVertex.{u} m ≫ a)))
        (diagramUnderRestriction (stdSimplexTerminalVertex.{u} m) a)).1 =
      simplicialJoinMap (stdSimplexTerminalVertex.{u} m) (𝟙 (diagramUnderSlice Q (Δ[m] : SSet.{u}) a)) ≫
      forgetAugmentation.{u}.map (diagramUnderUniversalCone Q (Δ[m] : SSet.{u}) a).1 := by
    have h0 := relativeDaySliceOverMapFixedBaseEquiv_diagramUnderRestriction
      (stdSimplexTerminalVertex.{u} m) a (𝟙 (diagramUnderSlice Q (Δ[m] : SSet.{u}) a))
    rw [Category.id_comp] at h0
    have h1 := congrArg forgetAugmentation.{u}.map h0
    rw [h1, forgetAugmentation.{u}.map_comp]
    congr 1
    dsimp only [simplicialJoinMap, augmentedDayTensorRight]
    rw [emptyAugmentation.map_id]
    rfl
  have hR1 := congrArg forgetAugmentation.{u}.map
    (relativeDaySliceOverMapFixedBaseEquiv_comp_left_c2 (stdSimplexTerminalVertex.{u} m ≫ a)
      (diagramUnderSliceStdSimplexBasepoint Q 0 (stdSimplexTerminalVertex.{u} m ≫ a))
      (𝟙 (diagramUnderSlice Q (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a))))
  rw [Category.comp_id, forgetAugmentation.{u}.map_comp] at hR1
  rw [hL1, hres, hR1]
  have hmap_id : ∀ {Y Z : SSet.{u}} (g : Y ⟶ Z),
      letI := augmentedDayConvolution (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})) (emptyAugmentation.{u}.obj Y)
      letI := augmentedDayConvolution (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})) (emptyAugmentation.{u}.obj Z)
      forgetAugmentation.{u}.map
        (CategoryTheory.MonoidalCategory.DayConvolution.map
          (𝟙 (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))) (emptyAugmentation.{u}.map g)) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) g := by
    intro Y Z g
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})) (emptyAugmentation.{u}.obj Y)
    let _ := augmentedDayConvolution (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})) (emptyAugmentation.{u}.obj Z)
    dsimp only [simplicialJoinMap]
    rw [emptyAugmentation.map_id]
    rfl
  rw [hmap_id, hmap_id]
  change simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (diagramUnderSliceStdSimplexBasepoint Q m a) ≫
      simplicialJoinMap (stdSimplexTerminalVertex.{u} m) (𝟙 (diagramUnderSlice Q (Δ[m] : SSet.{u}) a)) ≫
      forgetAugmentation.{u}.map (diagramUnderUniversalCone Q (Δ[m] : SSet.{u}) a).1 =
    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
      (diagramUnderSliceStdSimplexBasepoint Q 0 (stdSimplexTerminalVertex.{u} m ≫ a)) ≫
      forgetAugmentation.{u}.map
        (diagramUnderUniversalCone Q (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a)).1
  rw [← Category.assoc, ← simplicialJoinMap_comp_c2, Category.id_comp, Category.comp_id,
    show simplicialJoinMap (stdSimplexTerminalVertex.{u} m) (diagramUnderSliceStdSimplexBasepoint Q m a) =
      simplicialJoinMap (stdSimplexTerminalVertex.{u} m) (𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinMap (𝟙 (Δ[m] : SSet.{u})) (diagramUnderSliceStdSimplexBasepoint Q m a) by
      rw [← simplicialJoinMap_comp_c2, Category.comp_id, Category.id_comp],
    Category.assoc,
    diagramUnderSliceStdSimplexBasepoint_transpose Q m a,
    diagramUnderSliceStdSimplexBasepoint_transpose Q 0 (stdSimplexTerminalVertex.{u} m ≫ a),
    ← Category.assoc, simplicialJoinStdSimplexIsoNat_naturality_vLast m,
    Category.assoc]
  congr 1
  dsimp only [stdSimplexTerminalVertex]
  rw [← Category.assoc, ← Category.assoc, ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 2; apply SimplexCategory.Hom.ext; ext i
  fin_cases i <;> simp [stdJoinRetractOp_c2, stdJoinVLastOp]

/-- Restricting `diagramUnderSlice Q.obj Δ[m] a` along `stdSimplexTerminalVertex m` is a
bicategorical equivalence. -/
theorem diagramUnderRestriction_stdSimplexTerminalVertex_isBicategoricalEquivalence
    (Q : SSet.QCat.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : LeftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a) :=
      diagramUnderProjection_stdSimplex_leftFibration Q.obj m a
    have : LeftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u})
        (stdSimplexTerminalVertex.{u} m ≫ a)) :=
      diagramUnderProjection_stdSimplex_leftFibration Q.obj 0 (stdSimplexTerminalVertex.{u} m ≫ a)
    have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a)
    have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[0] : SSet.{u})
        (stdSimplexTerminalVertex.{u} m ≫ a)) :=
      quasicategory_of_leftFibration
        (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (diagramUnderRestriction (stdSimplexTerminalVertex.{u} m) a) :
        (⟨diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a),
            inferInstance⟩) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj m a
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u})
      (stdSimplexTerminalVertex.{u} m ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 0 (stdSimplexTerminalVertex.{u} m ≫ a)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[0] : SSet.{u})
      (stdSimplexTerminalVertex.{u} m ≫ a)) :=
    quasicategory_of_leftFibration
      (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a))
  exact isBicategoricalEquivalence_of_leftFibrations_basepoint
    (p₁ := diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a)
    (p₂ := diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a))
    (ObjectProperty.homMk (diagramUnderRestriction (stdSimplexTerminalVertex.{u} m) a) :
      (⟨diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a),
          inferInstance⟩)
    (by exact diagramUnderRestriction_comp_projection (stdSimplexTerminalVertex.{u} m) a)
    (diagramUnderSliceStdSimplexBasepoint_mem_leftAnodyne Q.obj m a)
    (diagramUnderSliceStdSimplexBasepoint_mem_leftAnodyne Q.obj 0 (stdSimplexTerminalVertex.{u} m ≫ a))
    (diagramUnderSliceStdSimplexBasepoint_comp_vLast Q.obj m a)

/-- For every `m : ℕ`, the natural comparison `Φ_{Δ[m]} : Q_{a/} ⟶ Q^{fat}_{a/}` is a
bicategorical equivalence. -/
theorem joyalToFatUnderSlice_stdSimplex_isBicategoricalEquivalence
    (Q : SSet.QCat.{u}) (m : ℕ) (a : (Δ[m] : SSet.{u}) ⟶ Q.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : LeftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a) :=
      diagramUnderProjection_stdSimplex_leftFibration Q.obj m a
    have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q (Δ[m] : SSet.{u}) a) :
        (⟨diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a, inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q (Δ[m] : SSet.{u}) (diagramVertexOfMap Q (Δ[m] : SSet.{u}) a)) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj m a
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u})
      (stdSimplexTerminalVertex.{u} m ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 0 (stdSimplexTerminalVertex.{u} m ≫ a)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[m] : SSet.{u}) a)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[0] : SSet.{u})
      (stdSimplexTerminalVertex.{u} m ≫ a)) :=
    quasicategory_of_leftFibration
      (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a))
  let Dm : SSet.QCat.{u} := ⟨diagramUnderSlice Q.obj (Δ[m] : SSet.{u}) a, inferInstance⟩
  let D0 : SSet.QCat.{u} :=
    ⟨diagramUnderSlice Q.obj (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a), inferInstance⟩
  let Φm : Dm ⟶ fatUnderSlice Q (Δ[m] : SSet.{u}) (diagramVertexOfMap Q (Δ[m] : SSet.{u}) a) :=
    ObjectProperty.homMk (joyalToFatUnderSlice Q (Δ[m] : SSet.{u}) a)
  let Φ0 : D0 ⟶ fatUnderSlice Q (Δ[0] : SSet.{u})
      (diagramVertexOfMap Q (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a)) :=
    ObjectProperty.homMk (joyalToFatUnderSlice Q (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a))
  let rD : Dm ⟶ D0 :=
    ObjectProperty.homMk (diagramUnderRestriction (stdSimplexTerminalVertex.{u} m) a)
  let rF := fatUnderRestriction Q (stdSimplexTerminalVertex.{u} m)
    (diagramVertexOfMap Q (Δ[m] : SSet.{u}) a)
  let eqF : fatUnderSlice Q (Δ[0] : SSet.{u})
      ((functorQCatRestriction (stdSimplexTerminalVertex.{u} m) Q).hom.app (op ⦋0⦌)
        (diagramVertexOfMap Q (Δ[m] : SSet.{u}) a)) ⟶
      fatUnderSlice Q (Δ[0] : SSet.{u})
        (diagramVertexOfMap Q (Δ[0] : SSet.{u}) (stdSimplexTerminalVertex.{u} m ≫ a)) :=
    eqToHom (congrArg (fun v ↦ fatUnderSlice Q (Δ[0] : SSet.{u}) v)
      (functorQCatRestriction_diagramVertexOfMap Q (stdSimplexTerminalVertex.{u} m) a))
  have heqF : ∀ {v₁ v₂ : (functorQCat (Δ[0] : SSet.{u}) Q
        (canonicalFunctorQuasicategory (Δ[0] : SSet.{u}) Q)).obj _⦋0⦌} (h : v₁ = v₂),
      (eqToHom (congrArg (fun v ↦ fatUnderSlice Q (Δ[0] : SSet.{u}) v) h)).hom =
        eqToHom (congrArg (fun v ↦ (fatUnderSlice Q (Δ[0] : SSet.{u}) v).obj) h) := by
    rintro v _ rfl; rfl
  have hsq : Φm ≫ (rF ≫ eqF) = rD ≫ Φ0 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have hnat := joyalToFatUnderSlice_naturality Q (stdSimplexTerminalVertex.{u} m) a
    change Φm.hom ≫ rF.hom ≫ eqF.hom = rD.hom ≫ Φ0.hom
    rw [heqF (functorQCatRestriction_diagramVertexOfMap Q (stdSimplexTerminalVertex.{u} m) a)]
    exact hnat
  have hrD : IsBicategoricalEquivalence rD :=
    diagramUnderRestriction_stdSimplexTerminalVertex_isBicategoricalEquivalence Q m a
  have hΦ0 : IsBicategoricalEquivalence Φ0 :=
    joyalToFatUnderSlice_delta0_isBicategoricalEquivalence Q (stdSimplexTerminalVertex.{u} m ≫ a)
  have hrF : IsBicategoricalEquivalence (rF ≫ eqF) :=
    IsBicategoricalEquivalence.comp
      (fatUnderRestriction_stdSimplexTerminalVertex_isBicategoricalEquivalence Q m _)
      (isBicategoricalEquivalence_eqToHom_c2 _)
  exact IsBicategoricalEquivalence.of_comp_right hrF
    (hsq.symm ▸ IsBicategoricalEquivalence.comp hrD hΦ0)

/-! #### Part 3: Pushout Gluing (`PushoutCornerShape` & `SquareShape`) -/

/-- The diagram `K ⟶ Q.obj` corresponding to a vertex `aV` of `functorQCat K Q`. -/
def diagramMapOfVertex (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) : K ⟶ Q.obj :=
  CartesianMonoidalCategory.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm aV)

lemma diagramVertexOfMap_diagramMapOfVertex (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    diagramVertexOfMap Q K (diagramMapOfVertex Q K aV) = aV := by
  dsimp only [diagramVertexOfMap, diagramMapOfVertex]
  have h1 : CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) =
      𝟙 (K ⊗ (Δ[0] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, h1, Category.id_comp, MonoidalClosed.curry_uncurry]
  exact SSet.yonedaEquiv.apply_symm_apply aV

/-- Helper: `fatUnderRestriction` transported to `diagramVertexOfMap Q K' (j ≫ a)`. -/
def fatUnderRestrictionMap (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K) (a : K ⟶ Q.obj) :
    fatUnderSlice Q K (diagramVertexOfMap Q K a) ⟶
      fatUnderSlice Q K' (diagramVertexOfMap Q K' (j ≫ a)) :=
  fatUnderRestriction Q j (diagramVertexOfMap Q K a) ≫
    eqToHom (congrArg (fun v ↦ fatUnderSlice Q K' v)
      (functorQCatRestriction_diagramVertexOfMap Q j a))

private lemma fatUnderRestrictionMap_comp_proj (Q : SSet.QCat.{u}) {K' K : SSet.{u}}
    (j : K' ⟶ K) (a : K ⟶ Q.obj) :
    fatUnderRestrictionMap Q j a ≫ fatUnderSliceProj Q K' (diagramVertexOfMap Q K' (j ≫ a)) =
      fatUnderSliceProj Q K (diagramVertexOfMap Q K a) := by
  dsimp only [fatUnderRestrictionMap]
  have h : ∀ {v₁ v₂ : (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj _⦋0⦌}
      (hv : v₁ = v₂),
      eqToHom (congrArg (fun v ↦ fatUnderSlice Q K' v) hv) ≫ fatUnderSliceProj Q K' v₂ =
        fatUnderSliceProj Q K' v₁ := by
    rintro v _ rfl; simp
  rw [Category.assoc, h (functorQCatRestriction_diagramVertexOfMap Q j a)]
  exact fatUnderRestriction_comp_proj Q j (diagramVertexOfMap Q K a)

private lemma joyalToFatUnderSlice_naturality_map (Q : SSet.QCat.{u}) {K' K : SSet.{u}}
    (j : K' ⟶ K) (a : K ⟶ Q.obj) :
    joyalToFatUnderSlice Q K a ≫ (fatUnderRestrictionMap Q j a).hom =
      diagramUnderRestriction j a ≫ joyalToFatUnderSlice Q K' (j ≫ a) := by
  have h : (fatUnderRestrictionMap Q j a).hom =
      (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫
        eqToHom (congrArg (fun v ↦ (fatUnderSlice Q K' v).obj)
          (functorQCatRestriction_diagramVertexOfMap Q j a)) := by
    dsimp only [fatUnderRestrictionMap]
    have heq : ∀ {v₁ v₂ : (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj _⦋0⦌}
        (hv : v₁ = v₂),
        (eqToHom (congrArg (fun v ↦ fatUnderSlice Q K' v) hv)).hom =
          eqToHom (congrArg (fun v ↦ (fatUnderSlice Q K' v).obj) hv) := by
      rintro v _ rfl; rfl
    exact congrArg ((fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫ ·)
      (heq (functorQCatRestriction_diagramVertexOfMap Q j a))
  rw [h, ← Category.assoc]
  exact joyalToFatUnderSlice_naturality Q j a

private lemma uncurry_comp_qcatArrowDom_c2 {B : SSet.QCat.{u}} {W : SSet.{u}}
    (f : W ⟶ (ihom (Δ[1] : SSet.{u})).obj B.obj) :
    f ≫ (qcatArrowDom B).hom =
      (MonoidalCategory.leftUnitor W).inv ≫
        (EnrichedMappingCylinder.standardIntervalZero ▷ W) ≫
        MonoidalClosed.uncurry f := by
  have hdom : (qcatArrowDom B).hom =
      (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj ≫
        (MonoidalClosed.unitIsoSelf B.obj).hom := rfl
  rw [hdom, ← Category.assoc]
  have hpre : f ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj =
      MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalZero ▷ W) ≫
        MonoidalClosed.uncurry f) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc]
    have hw := MonoidalCategory.whisker_exchange EnrichedMappingCylinder.standardIntervalZero f
    rw [hw, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rw [hpre]
  calc MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalZero ▷ W) ≫
          MonoidalClosed.uncurry f) ≫ (MonoidalClosed.unitIsoSelf B.obj).hom
      = (MonoidalCategory.leftUnitor W).inv ≫
          ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalZero ▷ W) ≫
            MonoidalClosed.uncurry f)) ≫
          (MonoidalCategory.leftUnitor _).hom ≫ (MonoidalClosed.unitIsoSelf B.obj).hom := by
        rw [← Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality,
          Category.assoc, Iso.inv_hom_id_assoc]
    _ = (MonoidalCategory.leftUnitor W).inv ≫
          ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalZero ▷ W) ≫
            MonoidalClosed.uncurry f)) ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj := rfl
    _ = (MonoidalCategory.leftUnitor W).inv ≫
          (EnrichedMappingCylinder.standardIntervalZero ▷ W) ≫ MonoidalClosed.uncurry f := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private lemma uncurry_comp_qcatArrowCod_c2 {B : SSet.QCat.{u}} {W : SSet.{u}}
    (f : W ⟶ (ihom (Δ[1] : SSet.{u})).obj B.obj) :
    f ≫ (qcatArrowCod B).hom =
      (MonoidalCategory.leftUnitor W).inv ≫
        (EnrichedMappingCylinder.standardIntervalOne ▷ W) ≫
        MonoidalClosed.uncurry f := by
  have hcod : (qcatArrowCod B).hom =
      (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj ≫
        (MonoidalClosed.unitIsoSelf B.obj).hom := rfl
  rw [hcod, ← Category.assoc]
  have hpre : f ≫ (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj =
      MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalOne ▷ W) ≫
        MonoidalClosed.uncurry f) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc]
    have hw := MonoidalCategory.whisker_exchange EnrichedMappingCylinder.standardIntervalOne f
    rw [hw, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rw [hpre]
  calc MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalOne ▷ W) ≫
          MonoidalClosed.uncurry f) ≫ (MonoidalClosed.unitIsoSelf B.obj).hom
      = (MonoidalCategory.leftUnitor W).inv ≫
          ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalOne ▷ W) ≫
            MonoidalClosed.uncurry f)) ≫
          (MonoidalCategory.leftUnitor _).hom ≫ (MonoidalClosed.unitIsoSelf B.obj).hom := by
        rw [← Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality,
          Category.assoc, Iso.inv_hom_id_assoc]
    _ = (MonoidalCategory.leftUnitor W).inv ≫
          ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry ((EnrichedMappingCylinder.standardIntervalOne ▷ W) ≫
            MonoidalClosed.uncurry f)) ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj := rfl
    _ = (MonoidalCategory.leftUnitor W).inv ≫
          (EnrichedMappingCylinder.standardIntervalOne ▷ W) ≫ MonoidalClosed.uncurry f := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private lemma standardIntervalZero_ne_one (U : SimplexCategoryᵒᵖ) :
    EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit ≠
      EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit := by
  intro h
  have h0 : (SimplexCategory.const (op ⦋0⦌).unop U.unop ⟨0, Nat.zero_lt_succ _⟩).op =
      (SimplexCategory.const ⦋0⦌ U.unop ⟨0, Nat.zero_lt_succ _⟩).op := rfl
  have hmap := congrArg (fun s ↦ (Δ[1] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ U.unop ⟨0, Nat.zero_lt_succ _⟩).op s) h
  have hL : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop ⟨0, Nat.zero_lt_succ _⟩).op
      (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) := by
    have hnat := NatTrans.naturality_apply EnrichedMappingCylinder.standardIntervalZero.{u}
      (SimplexCategory.const ⦋0⦌ U.unop ⟨0, Nat.zero_lt_succ _⟩).op PUnit.unit
    exact hnat.symm.trans (by simp [EnrichedMappingCylinder.standardIntervalZero, SSet.const])
  have hR : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop ⟨0, Nat.zero_lt_succ _⟩).op
      (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) := by
    have hnat := NatTrans.naturality_apply EnrichedMappingCylinder.standardIntervalOne.{u}
      (SimplexCategory.const ⦋0⦌ U.unop ⟨0, Nat.zero_lt_succ _⟩).op PUnit.unit
    exact hnat.symm.trans (by simp [EnrichedMappingCylinder.standardIntervalOne, SSet.const])
  rw [hL, hR] at hmap
  have hval := congrArg (fun s ↦ (SSet.stdSimplex.objEquiv s).toOrderHom (0 : Fin 1)) hmap
  exact absurd hval (by decide)

private lemma uncurry_uncurry_qcatArrowDom_app {Q : SSet.QCat.{u}} {K W : SSet.{u}}
    (f : W ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj Q.obj))
    (U : SimplexCategoryᵒᵖ) (k : K.obj U) (w : W.obj U) :
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry f)).app U
        (k, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) =
      (MonoidalClosed.uncurry (f ≫ (qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom)).app U
        (k, w) := by
  have h := uncurry_comp_qcatArrowDom_c2 (B := functorQCat K Q (canonicalFunctorQuasicategory K Q)) f
  rw [h, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  rfl

private lemma uncurry_uncurry_qcatArrowCod_app {Q : SSet.QCat.{u}} {K W : SSet.{u}}
    (f : W ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj Q.obj))
    (U : SimplexCategoryᵒᵖ) (k : K.obj U) (w : W.obj U) :
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry f)).app U
        (k, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) =
      (MonoidalClosed.uncurry (f ≫ (qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom)).app U
        (k, w) := by
  have h := uncurry_comp_qcatArrowCod_c2 (B := functorQCat K Q (canonicalFunctorQuasicategory K Q)) f
  rw [h, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  rfl

private lemma uncurry_constantDiagram_app (Q : SSet.QCat.{u}) (K : SSet.{u})
    (U : SimplexCategoryᵒᵖ) (k : K.obj U) (q : Q.obj.obj U) :
    (MonoidalClosed.uncurry
      (constantDiagram K Q (canonicalFunctorQuasicategory K Q)).hom).app U (k, q) = q := by
  dsimp only [constantDiagram]
  rw [MonoidalClosed.uncurry_curry]
  rfl

private lemma uncurry_endpointVertex_app (Q : SSet.QCat.{u}) (K : SSet.{u}) (a : K ⟶ Q.obj)
    (U : SimplexCategoryᵒᵖ) (k : K.obj U) (t : (Δ[0] : SSet.{u}).obj U) :
    (MonoidalClosed.uncurry
      (endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj
        (diagramVertexOfMap Q K a))).app U (k, t) = a.app U k := by
  have heq : endpointVertex (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj
      (diagramVertexOfMap Q K a) =
      MonoidalClosed.curry (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫ a) := by
    apply SSet.yonedaEquiv.injective
    have h1 : SSet.yonedaEquiv (endpointVertex _ (diagramVertexOfMap Q K a)) =
        diagramVertexOfMap Q K a := by
      change uliftYonedaEquiv (SSet.const (diagramVertexOfMap Q K a)) = diagramVertexOfMap Q K a
      simp [uliftYonedaEquiv, SSet.const]
    rw [h1]
    rfl
  rw [heq, MonoidalClosed.uncurry_curry]
  rfl

/-- Helper: extract the arrow map `fatUnderSlice Q K aV ⟶ Arr(Fun(K, Q))`. -/
private def fatUnderSliceArr (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    (fatUnderSlice Q K aV).obj ⟶
      (ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj Q.obj) :=
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  Limits.pullback.snd (endpointVertex _ aV) (qcatCocommaFst cK).hom ≫
    Limits.pullback.fst (qcatArrowCod _).hom cK.hom

private lemma fatUnderSliceArr_comp_dom (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    fatUnderSliceArr Q K aV ≫
        (qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom =
      Limits.pullback.fst (endpointVertex _ aV)
        (qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).hom ≫
        endpointVertex _ aV := by
  dsimp only [fatUnderSliceArr]
  rw [Category.assoc]
  exact (Limits.pullback.condition (f := endpointVertex _ aV)
    (g := (qcatCocommaFst (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).hom)).symm

private lemma fatUnderSliceArr_comp_cod (Q : SSet.QCat.{u}) (K : SSet.{u})
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    fatUnderSliceArr Q K aV ≫
        (qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom =
      (fatUnderSliceProj Q K aV).hom ≫
        (constantDiagram K Q (canonicalFunctorQuasicategory K Q)).hom := by
  dsimp only [fatUnderSliceArr, fatUnderSliceProj]
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
  rfl

private lemma fatUnderRestriction_comp_arr (Q : SSet.QCat.{u}) {K' K : SSet.{u}}
    (j : K' ⟶ K) (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    (fatUnderRestriction Q j aV).hom ≫
        fatUnderSliceArr Q K' ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) aV) =
      fatUnderSliceArr Q K aV ≫ (qcatArrowMap (functorQCatRestriction j Q)).hom := by
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  have h1 : (fatUnderRestriction Q j aV).hom ≫
      Limits.pullback.snd (endpointVertex _ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) aV))
        (qcatCocommaFst cK').hom =
      Limits.pullback.snd (endpointVertex _ aV) (qcatCocommaFst cK).hom ≫
        (qcatCocommaConstantRes Q j).hom :=
    Limits.pullback.lift_snd _ _ _
  have h2 : (qcatCocommaConstantRes Q j).hom ≫
      Limits.pullback.fst (qcatArrowCod _).hom cK'.hom =
      Limits.pullback.fst (qcatArrowCod _).hom cK.hom ≫
        (qcatArrowMap (functorQCatRestriction j Q)).hom :=
    Limits.pullback.lift_fst _ _ _
  dsimp only [fatUnderSliceArr]
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

/-- For any monomorphism `j : K₀ ⟶ K`, the fat under-slice restriction
`fatUnderRestriction Q j aV` is a `QCatIsofibration`. -/
private theorem qcatIsofibration_fatUnderRestriction_of_mono_map
    (Q : SSet.QCat.{u}) {K₀ K : SSet.{u}} (j : K₀ ⟶ K) [Mono j] (a : K ⟶ Q.obj) :
    QCatIsofibration (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom := by
  let a₀ : K₀ ⟶ Q.obj := j ≫ a
  have ha₀V : (functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a) =
      diagramVertexOfMap Q K₀ a₀ := functorQCatRestriction_diagramVertexOfMap Q j a
  let S : (K ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
    { obj := fun U ↦
        { p : (K ⊗ (Δ[1] : SSet.{u})).obj U |
            p.2 = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit ∨
            p.2 = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit ∨
            ∃ k₀ : K₀.obj U, j.app U k₀ = p.1 }
      map := fun {U V} f p hp ↦ by
        rcases hp with h0 | h1 | ⟨k₀, hk₀⟩
        · left
          change (Δ[1] : SSet.{u}).map f p.2 = _
          rw [h0]
          exact (NatTrans.naturality_apply EnrichedMappingCylinder.standardIntervalZero.{u} f PUnit.unit).symm
        · right; left
          change (Δ[1] : SSet.{u}).map f p.2 = _
          rw [h1]
          exact (NatTrans.naturality_apply EnrichedMappingCylinder.standardIntervalOne.{u} f PUnit.unit).symm
        · right; right
          refine ⟨K₀.map f k₀, ?_⟩
          change j.app V (K₀.map f k₀) = K.map f p.1
          rw [← hk₀]
          exact NatTrans.naturality_apply j f k₀ }
  let X := (fatUnderSlice Q K (diagramVertexOfMap Q K a)).obj
  let Y := (fatUnderSlice Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌)
    (diagramVertexOfMap Q K a))).obj
  let topMap : X ⟶ (ihom (K ⊗ (Δ[1] : SSet.{u}))).obj Q.obj :=
    MonoidalClosed.curry ((α_ K (Δ[1] : SSet.{u}) X).hom ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry (fatUnderSliceArr Q K (diagramVertexOfMap Q K a))))
  have hj_inj : ∀ (U : SimplexCategoryᵒᵖ), Function.Injective (j.app U) := by
    intro U
    rw [← CategoryTheory.mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app j).mp inferInstance U
  let hYarr := MonoidalClosed.uncurry (MonoidalClosed.uncurry
    (fatUnderSliceArr Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a))))
  let projY := (fatUnderSliceProj Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌)
    (diagramVertexOfMap Q K a))).hom
  have hY0 : ∀ (U : SimplexCategoryᵒᵖ) (k₀ : K₀.obj U) (y : Y.obj U),
      hYarr.app U (k₀, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, y)) =
        a.app U (j.app U k₀) := by
    intro U k₀ y
    dsimp only [hYarr]
    rw [uncurry_uncurry_qcatArrowDom_app, fatUnderSliceArr_comp_dom,
      MonoidalClosed.uncurry_natural_left, NatTrans.comp_app]
    let p0 := (Limits.pullback.fst
      (endpointVertex (functorQCat K₀ Q (canonicalFunctorQuasicategory K₀ Q)).obj
        ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a)))
      (qcatCocommaFst (constantDiagram K₀ Q (canonicalFunctorQuasicategory K₀ Q))).hom).app U y
    change (MonoidalClosed.uncurry
      (endpointVertex (functorQCat K₀ Q (canonicalFunctorQuasicategory K₀ Q)).obj
        ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a)))).app U
      (k₀, p0) = _
    have hpt : (MonoidalClosed.uncurry
        (endpointVertex (functorQCat K₀ Q (canonicalFunctorQuasicategory K₀ Q)).obj
          ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a)))).app U =
        (MonoidalClosed.uncurry
        (endpointVertex (functorQCat K₀ Q (canonicalFunctorQuasicategory K₀ Q)).obj
          (diagramVertexOfMap Q K₀ a₀))).app U := by rw [ha₀V]
    rw [hpt, uncurry_endpointVertex_app]
    rfl
  have hY1 : ∀ (U : SimplexCategoryᵒᵖ) (k₀ : K₀.obj U) (y : Y.obj U),
      hYarr.app U (k₀, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, y)) =
        projY.app U y := by
    intro U k₀ y
    dsimp only [hYarr, projY]
    rw [uncurry_uncurry_qcatArrowCod_app, fatUnderSliceArr_comp_cod,
      MonoidalClosed.uncurry_natural_left]
    exact uncurry_constantDiagram_app Q K₀ U k₀ _
  let botUncurry : (S : SSet.{u}) ⊗ Y ⟶ Q.obj :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ by
        classical
        rcases p with ⟨⟨⟨k, t⟩, hp⟩, y⟩
        exact if _ : t = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit then
          a.app U k
        else if _ : t = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit then
          projY.app U y
        else
          hYarr.app U (Classical.choose (hp.resolve_left ‹_› |>.resolve_left ‹_›), (t, y))
      naturality := fun {U V} f ↦ by
        ext ⟨⟨⟨k, t⟩, hp⟩, y⟩
        classical
        change (if h0' : (Δ[1] : SSet.{u}).map f t = EnrichedMappingCylinder.standardIntervalZero.{u}.app V PUnit.unit then
            a.app V (K.map f k)
          else if h1' : (Δ[1] : SSet.{u}).map f t = EnrichedMappingCylinder.standardIntervalOne.{u}.app V PUnit.unit then
            projY.app V (Y.map f y)
          else
            hYarr.app V (Classical.choose _, ((Δ[1] : SSet.{u}).map f t, Y.map f y))) =
          Q.obj.map f (if h0 : t = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit then
            a.app U k
          else if h1 : t = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit then
            projY.app U y
          else
            hYarr.app U (Classical.choose _, (t, y)))
        by_cases h0 : t = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit
        · have h0' : (Δ[1] : SSet.{u}).map f t =
              EnrichedMappingCylinder.standardIntervalZero.{u}.app V PUnit.unit := by
            rw [h0]
            exact (NatTrans.naturality_apply EnrichedMappingCylinder.standardIntervalZero.{u} f PUnit.unit).symm
          rw [dite_eq_left h0', dite_eq_left h0]
          exact NatTrans.naturality_apply a f k
        · by_cases h1 : t = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit
          · have h1' : (Δ[1] : SSet.{u}).map f t =
                EnrichedMappingCylinder.standardIntervalOne.{u}.app V PUnit.unit := by
              rw [h1]
              exact (NatTrans.naturality_apply EnrichedMappingCylinder.standardIntervalOne.{u} f PUnit.unit).symm
            have h0' : (Δ[1] : SSet.{u}).map f t ≠
                EnrichedMappingCylinder.standardIntervalZero.{u}.app V PUnit.unit := by
              rw [h1']; exact (standardIntervalZero_ne_one V).symm
            rw [dite_eq_right h0', dite_eq_left h1', dite_eq_right h0, dite_eq_left h1]
            exact NatTrans.naturality_apply projY f y
          · rw [dite_eq_right h0, dite_eq_right h1]
            let k₀ := Classical.choose (hp.resolve_left h0 |>.resolve_left h1)
            have hk₀ : j.app U k₀ = k :=
              Classical.choose_spec (hp.resolve_left h0 |>.resolve_left h1)
            have hnat : hYarr.app V (K₀.map f k₀, ((Δ[1] : SSet.{u}).map f t, Y.map f y)) =
                Q.obj.map f (hYarr.app U (k₀, (t, y))) :=
              congrArg (fun (φ : (K₀ ⊗ ((Δ[1] : SSet.{u}) ⊗ Y)).obj U ⟶ Q.obj.obj V) ↦
                φ (k₀, (t, y))) (hYarr.naturality f)
            rw [← hnat]
            by_cases h0' : (Δ[1] : SSet.{u}).map f t =
                EnrichedMappingCylinder.standardIntervalZero.{u}.app V PUnit.unit
            · rw [dite_eq_left h0', h0', hY0 V (K₀.map f k₀) (Y.map f y)]
              have hjf : j.app V (K₀.map f k₀) = K.map f k := by
                rw [← hk₀]; exact NatTrans.naturality_apply j f k₀
              rw [hjf]
            · by_cases h1' : (Δ[1] : SSet.{u}).map f t =
                  EnrichedMappingCylinder.standardIntervalOne.{u}.app V PUnit.unit
              · rw [dite_eq_right h0', dite_eq_left h1', h1', hY1 V (K₀.map f k₀) (Y.map f y)]
              · rw [dite_eq_right h0', dite_eq_right h1']
                refine congrArg (hYarr.app V) (Prod.ext ?_ rfl)
                apply hj_inj V
                trans K.map f k
                · dsimp only; exact Classical.choose_spec (p := fun k₀' ↦ j.app V k₀' = K.map f k) _
                · rw [← hk₀]; exact (NatTrans.naturality_apply j f k₀).symm }
  let botMap : Y ⟶ (ihom (S : SSet.{u})).obj Q.obj := MonoidalClosed.curry botUncurry
  have hcomm : topMap ≫ (functorQCatRestriction S.ι Q).hom =
      (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫ botMap := by
    change topMap ≫ (MonoidalClosed.pre S.ι).app Q.obj =
      (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫ botMap
    apply MonoidalClosed.uncurry_injective
    dsimp only [topMap, botMap]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      ← Category.assoc]
    have hw := MonoidalCategory.whisker_exchange S.ι (MonoidalClosed.curry
      ((α_ K (Δ[1] : SSet.{u}) X).hom ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry (fatUnderSliceArr Q K (diagramVertexOfMap Q K a)))))
    rw [hw, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨k, t⟩, hp⟩, x⟩
    classical
    change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
        (fatUnderSliceArr Q K (diagramVertexOfMap Q K a)))).app U (k, (t, x)) =
      (if h0 : t = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit then
          a.app U k
        else if h1 : t = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit then
          projY.app U ((fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom.app U x)
        else
          hYarr.app U (Classical.choose _, (t, (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom.app U x)))
    by_cases h0 : t = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit
    · rw [dite_eq_left h0, h0, uncurry_uncurry_qcatArrowDom_app, fatUnderSliceArr_comp_dom,
        MonoidalClosed.uncurry_natural_left]
      exact uncurry_endpointVertex_app Q K a U k _
    · by_cases h1 : t = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit
      · rw [dite_eq_right h0, dite_eq_left h1, h1, uncurry_uncurry_qcatArrowCod_app, fatUnderSliceArr_comp_cod,
          MonoidalClosed.uncurry_natural_left, NatTrans.comp_app]
        change (MonoidalClosed.uncurry (constantDiagram K Q (canonicalFunctorQuasicategory K Q)).hom).app U
            (k, (fatUnderSliceProj Q K (diagramVertexOfMap Q K a)).hom.app U x) = _
        rw [uncurry_constantDiagram_app]
        have hpj := congrArg (fun φ ↦ φ.hom.app U x)
          (fatUnderRestriction_comp_proj Q j (diagramVertexOfMap Q K a))
        exact hpj.symm
      · rw [dite_eq_right h0, dite_eq_right h1]
        let k₀ := Classical.choose (hp.resolve_left h0 |>.resolve_left h1)
        have hk₀ : j.app U k₀ = k :=
          Classical.choose_spec (hp.resolve_left h0 |>.resolve_left h1)
        have harr := congrArg
          (fun (φ : X ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom K₀).obj Q.obj)) ↦
            (MonoidalClosed.uncurry (MonoidalClosed.uncurry φ)).app U (k₀, (t, x)))
          (fatUnderRestriction_comp_arr Q j (diagramVertexOfMap Q K a))
        have hL : (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            ((fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫
              fatUnderSliceArr Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a))))).app U
              (k₀, (t, x)) =
            hYarr.app U (k₀, (t, (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom.app U x)) := by
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]; rfl
        have hR : (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (fatUnderSliceArr Q K (diagramVertexOfMap Q K a) ≫
              (qcatArrowMap (functorQCatRestriction j Q)).hom))).app U (k₀, (t, x)) =
            (MonoidalClosed.uncurry (MonoidalClosed.uncurry
              (fatUnderSliceArr Q K (diagramVertexOfMap Q K a)))).app U (j.app U k₀, (t, x)) := by
          change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (fatUnderSliceArr Q K (diagramVertexOfMap Q K a) ≫
              (ihom (Δ[1] : SSet.{u})).map ((MonoidalClosed.pre j).app Q.obj)))).app U (k₀, (t, x)) = _
          rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_pre, ← Category.assoc, MonoidalCategory.whisker_exchange,
            Category.assoc, ← MonoidalClosed.uncurry_eq]
          rfl
        rw [hL, hR, hk₀] at harr
        exact harr.symm
  have hpb : IsPullback (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom topMap
      botMap (functorQCatRestriction S.ι Q).hom := by
    have hlift_exists : ∀ s : PullbackCone botMap (functorQCatRestriction S.ι Q).hom,
        ∃ l : s.pt ⟶ X,
          l ≫ (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom = s.fst ∧
          l ≫ topMap = s.snd := by
      intro s
      let u : s.pt ⟶ Y := s.fst
      let v : s.pt ⟶ (ihom (K ⊗ (Δ[1] : SSet.{u}))).obj Q.obj := s.snd
      have hsv : u ≫ botMap = v ≫ (functorQCatRestriction S.ι Q).hom := s.condition
      have hsv_app : ∀ (U : SimplexCategoryᵒᵖ) (k : K.obj U) (t : (Δ[1] : SSet.{u}).obj U)
          (hp : (k, t) ∈ S.obj U) (w : s.pt.obj U),
          botUncurry.app U (⟨(k, t), hp⟩, u.app U w) =
            (MonoidalClosed.uncurry v).app U ((k, t), w) := by
        intro U k t hp w
        have hsv' : u ≫ botMap = v ≫ (MonoidalClosed.pre S.ι).app Q.obj := hsv
        have h := congrArg (fun (φ : s.pt ⟶ (ihom (S : SSet.{u})).obj Q.obj) ↦
          (MonoidalClosed.uncurry φ).app U (⟨(k, t), hp⟩, w)) hsv'
        dsimp only [botMap] at h
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc] at h
        have hw := MonoidalCategory.whisker_exchange S.ι v
        rw [hw, Category.assoc, ← MonoidalClosed.uncurry_eq] at h
        exact h
      let arrW : s.pt ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj Q.obj) :=
        MonoidalClosed.curry (MonoidalClosed.curry ((α_ K (Δ[1] : SSet.{u}) s.pt).inv ≫
          MonoidalClosed.uncurry v))
      let qW : s.pt ⟶ Q.obj := u ≫ projY
      have hdomW : arrW ≫ (qcatArrowDom (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom =
          SSet.stdSimplex.isTerminalObj₀.from s.pt ≫
            endpointVertex _ (diagramVertexOfMap Q K a) := by
        apply MonoidalClosed.uncurry_injective
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨k, w⟩
        have h1 := uncurry_uncurry_qcatArrowDom_app arrW U k w
        have h2 : (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
            (k, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) =
            (MonoidalClosed.uncurry v).app U
              ((k, EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit), w) := by
          dsimp only [arrW]
          rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]; rfl
        rw [← h1, h2, ← hsv_app U k (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit)
          (Or.inl rfl) w]
        classical
        change (if h0 : _ = _ then a.app U k else _) = _
        rw [dite_eq_left rfl]
        rw [MonoidalClosed.uncurry_natural_left]
        exact (uncurry_endpointVertex_app Q K a U k _).symm
      have hcodW : arrW ≫ (qcatArrowCod (functorQCat K Q (canonicalFunctorQuasicategory K Q))).hom =
          qW ≫ (constantDiagram K Q (canonicalFunctorQuasicategory K Q)).hom := by
        apply MonoidalClosed.uncurry_injective
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨k, w⟩
        have h1 := uncurry_uncurry_qcatArrowCod_app arrW U k w
        have h2 : (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
            (k, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) =
            (MonoidalClosed.uncurry v).app U
              ((k, EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit), w) := by
          dsimp only [arrW]
          rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]; rfl
        rw [← h1, h2, ← hsv_app U k (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit)
          (Or.inr (Or.inl rfl)) w]
        classical
        change (if h0 : _ = _ then _ else if h1 : _ = _ then projY.app U (u.app U w) else _) = _
        rw [dite_eq_right (standardIntervalZero_ne_one U).symm, dite_eq_left rfl]
        rw [MonoidalClosed.uncurry_natural_left]
        exact (uncurry_constantDiagram_app Q K U k _).symm
      let cocW : s.pt ⟶ (qcatCocomma (constantDiagram K Q (canonicalFunctorQuasicategory K Q))).obj :=
        Limits.pullback.lift arrW qW hcodW
      let l : s.pt ⟶ X := Limits.pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) cocW (by
        change SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex _ _ =
          cocW ≫ Limits.pullback.fst _ _ ≫ (qcatArrowDom _).hom
        rw [← Category.assoc, Limits.pullback.lift_fst]
        exact hdomW.symm)
      have hl_arr : l ≫ fatUnderSliceArr Q K (diagramVertexOfMap Q K a) = arrW := by
        dsimp only [l, fatUnderSliceArr, cocW]
        rw [← Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_fst]
      have hl_proj : l ≫ (fatUnderSliceProj Q K (diagramVertexOfMap Q K a)).hom = qW := by
        change l ≫ (Limits.pullback.snd _ _ ≫ Limits.pullback.snd _ _) = qW
        rw [← Category.assoc l, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      refine ⟨l, ?_, ?_⟩
      · apply Limits.pullback.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply Limits.pullback.hom_ext
          · change (l ≫ (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom) ≫
                fatUnderSliceArr Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a)) =
              s.fst ≫ fatUnderSliceArr Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a))
            apply MonoidalClosed.uncurry_injective
            apply MonoidalClosed.uncurry_injective
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨k₀, ⟨t, w⟩⟩
            have hL : (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                ((l ≫ (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom) ≫
                  fatUnderSliceArr Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) (diagramVertexOfMap Q K a))))).app U
                  (k₀, (t, w)) =
                (MonoidalClosed.uncurry v).app U ((j.app U k₀, t), w) := by
              rw [Category.assoc, fatUnderRestriction_comp_arr, ← Category.assoc, hl_arr]
              change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                (arrW ≫ (ihom (Δ[1] : SSet.{u})).map ((MonoidalClosed.pre j).app Q.obj)))).app U (k₀, (t, w)) = _
              dsimp only [arrW]
              rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
                MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
                ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
                ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
              rfl
            have hR : (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                (s.fst ≫ fatUnderSliceArr Q K₀ ((functorQCatRestriction j Q).hom.app (op ⦋0⦌)
                  (diagramVertexOfMap Q K a))))).app U (k₀, (t, w)) =
                hYarr.app U (k₀, (t, u.app U w)) := by
              rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]; rfl
            rw [hL, hR, ← hsv_app U (j.app U k₀) t (Or.inr (Or.inr ⟨k₀, rfl⟩)) w]
            classical
            change (if h0 : t = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit then
                a.app U (j.app U k₀)
              else if h1 : t = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit then
                projY.app U (u.app U w)
              else
                hYarr.app U (Classical.choose _, (t, u.app U w))) = hYarr.app U (k₀, (t, u.app U w))
            by_cases h0 : t = EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit
            · rw [dite_eq_left h0, h0, hY0 U k₀ (u.app U w)]
            · by_cases h1 : t = EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit
              · rw [dite_eq_right h0, dite_eq_left h1, h1, hY1 U k₀ (u.app U w)]
              · rw [dite_eq_right h0, dite_eq_right h1]
                refine congrArg (hYarr.app U) (Prod.ext (hj_inj U ?_) rfl)
                dsimp only; exact Classical.choose_spec (p := fun k₀' ↦ j.app U k₀' = j.app U k₀) _
          · change (l ≫ (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom) ≫ projY = u ≫ projY
            have hpj : (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫ projY =
                (fatUnderSliceProj Q K (diagramVertexOfMap Q K a)).hom :=
              congrArg (·.hom) (fatUnderRestriction_comp_proj Q j (diagramVertexOfMap Q K a))
            rw [Category.assoc, hpj, hl_proj]
      · apply MonoidalClosed.uncurry_injective
        dsimp only [topMap]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          ← Category.assoc, MonoidalCategory.associator_naturality_right, Category.assoc]
        have h2 : K ◁ ((Δ[1] : SSet.{u}) ◁ l) ≫
            MonoidalClosed.uncurry (MonoidalClosed.uncurry
              (fatUnderSliceArr Q K (diagramVertexOfMap Q K a))) =
            MonoidalClosed.uncurry (MonoidalClosed.uncurry
              (l ≫ fatUnderSliceArr Q K (diagramVertexOfMap Q K a))) := by
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
        rw [h2, hl_arr]
        dsimp only [arrW]
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
          ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hlift_uniq : ∀ (s : PullbackCone botMap (functorQCatRestriction S.ι Q).hom)
        (l₁ l₂ : s.pt ⟶ X),
        l₁ ≫ (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom =
          l₂ ≫ (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom →
        l₁ ≫ topMap = l₂ ≫ topMap → l₁ = l₂ := by
      intro s l₁ l₂ h1 h2
      apply Limits.pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply Limits.pullback.hom_ext
        · change l₁ ≫ fatUnderSliceArr Q K (diagramVertexOfMap Q K a) =
            l₂ ≫ fatUnderSliceArr Q K (diagramVertexOfMap Q K a)
          apply MonoidalClosed.uncurry_injective
          apply MonoidalClosed.uncurry_injective
          have htop' := congrArg (fun φ ↦ (α_ K (Δ[1] : SSet.{u}) s.pt).inv ≫
            MonoidalClosed.uncurry φ) h2
          dsimp only [topMap] at htop'
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
            ← Category.assoc ((K ⊗ (Δ[1] : SSet.{u})) ◁ l₁),
            ← Category.assoc ((K ⊗ (Δ[1] : SSet.{u})) ◁ l₂),
            MonoidalCategory.associator_naturality_right,
            MonoidalCategory.associator_naturality_right,
            ← Category.assoc (α_ K (Δ[1] : SSet.{u}) s.pt).inv,
            ← Category.assoc (α_ K (Δ[1] : SSet.{u}) s.pt).inv,
            ← Category.assoc (α_ K (Δ[1] : SSet.{u}) s.pt).inv,
            ← Category.assoc (α_ K (Δ[1] : SSet.{u}) s.pt).inv,
            Iso.inv_hom_id, Category.id_comp, Category.id_comp] at htop'
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
          exact htop'
        · change l₁ ≫ (fatUnderSliceProj Q K (diagramVertexOfMap Q K a)).hom =
            l₂ ≫ (fatUnderSliceProj Q K (diagramVertexOfMap Q K a)).hom
          have hpj : (fatUnderSliceProj Q K (diagramVertexOfMap Q K a)).hom =
              (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫ projY :=
            (congrArg (·.hom) (fatUnderRestriction_comp_proj Q j (diagramVertexOfMap Q K a))).symm
          rw [hpj, ← Category.assoc, ← Category.assoc, h1]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm.symm
      (fun s ↦ (hlift_exists s).choose)
      (fun s ↦ (hlift_exists s).choose_spec.1)
      (fun s ↦ (hlift_exists s).choose_spec.2)
      (fun s m hm1 hm2 ↦ hlift_uniq s m (hlift_exists s).choose
        (hm1.trans (hlift_exists s).choose_spec.1.symm)
        (hm2.trans (hlift_exists s).choose_spec.2.symm)))
  exact qcatIsofibration_of_isPullback hpb (qcatIsofibration_functorQCatRestriction S.ι Q)

/-- For any monomorphism `j : K₀ ⟶ K`, the fat under-slice restriction
`fatUnderRestriction Q j aV` is a `QCatIsofibration`. -/
theorem qcatIsofibration_fatUnderRestriction_of_mono
    (Q : SSet.QCat.{u}) {K₀ K : SSet.{u}} (j : K₀ ⟶ K) [Mono j]
    (aV : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    QCatIsofibration (fatUnderRestriction Q j aV).hom := by
  rw [← diagramVertexOfMap_diagramMapOfVertex Q K aV]
  exact qcatIsofibration_fatUnderRestriction_of_mono_map Q j (diagramMapOfVertex Q K aV)

/-- `fatUnderSlice` turns any pushout square of simplicial sets into a strict pullback square
of quasicategories. -/
theorem fatUnderSlice_isPullback_of_isPushout
    (Q : SSet.QCat.{u}) {K₀ K₁ K₂ K₃ : SSet.{u}}
    {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {inl : K₁ ⟶ K₃} {inr : K₂ ⟶ K₃}
    (hpo : IsPushout f g inl inr) (a : K₃ ⟶ Q.obj) :
    IsPullback
      (fatUnderRestrictionMap Q inl a).hom
      (fatUnderRestrictionMap Q inr a).hom
      (fatUnderRestrictionMap Q f (inl ≫ a)).hom
      ((fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
        eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj)
          (by rw [← Category.assoc, hpo.w.symm, Category.assoc]))) := by
  have hw_a : g ≫ inr ≫ a = f ≫ inl ≫ a := by rw [← Category.assoc, ← hpo.w, Category.assoc]
  have hres_comp : ∀ {A B C : SSet.{u}} (u : A ⟶ B) (v : B ⟶ C) (c : C ⟶ Q.obj),
      (fatUnderRestrictionMap Q v c).hom ≫ (fatUnderRestrictionMap Q u (v ≫ c)).hom =
        (fatUnderRestrictionMap Q (u ≫ v) c).hom ≫
          eqToHom (congrArg (fun b ↦ (fatUnderSlice Q A (diagramVertexOfMap Q A b)).obj)
            (Category.assoc u v c)) := by
    intro A B C u v c
    apply Limits.pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply Limits.pullback.hom_ext
      · change ((fatUnderRestrictionMap Q v c).hom ≫ (fatUnderRestrictionMap Q u (v ≫ c)).hom) ≫
            fatUnderSliceArr Q A (diagramVertexOfMap Q A (u ≫ v ≫ c)) =
          ((fatUnderRestrictionMap Q (u ≫ v) c).hom ≫ eqToHom _) ≫
            fatUnderSliceArr Q A (diagramVertexOfMap Q A (u ≫ v ≫ c))
        have htr : ∀ {v₁ v₂ : (functorQCat A Q (canonicalFunctorQuasicategory A Q)).obj _⦋0⦌}
            (hv : v₁ = v₂),
            eqToHom (congrArg (fun w ↦ (fatUnderSlice Q A w).obj) hv) ≫
              fatUnderSliceArr Q A v₂ = fatUnderSliceArr Q A v₁ := by
          rintro _ _ rfl; simp
        have htrB : ∀ {v₁ v₂ : (functorQCat B Q (canonicalFunctorQuasicategory B Q)).obj _⦋0⦌}
            (hv : v₁ = v₂),
            eqToHom (congrArg (fun w ↦ (fatUnderSlice Q B w).obj) hv) ≫
              (fatUnderRestriction Q u v₂).hom ≫
              fatUnderSliceArr Q A ((functorQCatRestriction u Q).hom.app (op ⦋0⦌) v₂) =
            (fatUnderRestriction Q u v₁).hom ≫
              fatUnderSliceArr Q A ((functorQCatRestriction u Q).hom.app (op ⦋0⦌) v₁) := by
          rintro _ _ rfl; simp
        dsimp only [fatUnderRestrictionMap]
        have heqA : ∀ {K' : SSet.{u}} {D : SSet.QCat.{u}}
            {v₁ v₂ : (functorQCat K' Q (canonicalFunctorQuasicategory K' Q)).obj _⦋0⦌}
            (p : D ⟶ fatUnderSlice Q K' v₁) (hv : v₁ = v₂),
            (p ≫ eqToHom (congrArg (fun w ↦ fatUnderSlice Q K' w) hv)).hom =
              p.hom ≫ eqToHom (congrArg (fun w ↦ (fatUnderSlice Q K' w).obj) hv) := by
          rintro _ _ _ _ _ rfl; rfl
        rw [heqA (fatUnderRestriction Q v (diagramVertexOfMap Q C c))
            (functorQCatRestriction_diagramVertexOfMap Q v c),
          heqA (fatUnderRestriction Q u (diagramVertexOfMap Q B (v ≫ c)))
            (functorQCatRestriction_diagramVertexOfMap Q u (v ≫ c)),
          heqA (fatUnderRestriction Q (u ≫ v) (diagramVertexOfMap Q C c))
            (functorQCatRestriction_diagramVertexOfMap Q (u ≫ v) c)]
        have htr' : ∀ {b₁ b₂ : A ⟶ Q.obj} (hb : b₁ = b₂),
            eqToHom (congrArg (fun b ↦ (fatUnderSlice Q A (diagramVertexOfMap Q A b)).obj) hb) ≫
              fatUnderSliceArr Q A (diagramVertexOfMap Q A b₂) =
            fatUnderSliceArr Q A (diagramVertexOfMap Q A b₁) := by
          rintro _ _ rfl; simp
        simp only [Category.assoc]
        conv_lhs =>
          rw [htr (functorQCatRestriction_diagramVertexOfMap Q u (v ≫ c)),
            htrB (functorQCatRestriction_diagramVertexOfMap Q v c)]
        conv_rhs =>
          rw [htr' (Category.assoc u v c),
            htr (functorQCatRestriction_diagramVertexOfMap Q (u ≫ v) c)]
        rw [fatUnderRestriction_comp_arr, ← Category.assoc, fatUnderRestriction_comp_arr,
          fatUnderRestriction_comp_arr, Category.assoc]
        congr 1
      · change ((fatUnderRestrictionMap Q v c).hom ≫ (fatUnderRestrictionMap Q u (v ≫ c)).hom) ≫
            (fatUnderSliceProj Q A (diagramVertexOfMap Q A (u ≫ v ≫ c))).hom =
          ((fatUnderRestrictionMap Q (u ≫ v) c).hom ≫ eqToHom _) ≫
            (fatUnderSliceProj Q A (diagramVertexOfMap Q A (u ≫ v ≫ c))).hom
        have hp1 : (fatUnderRestrictionMap Q u (v ≫ c)).hom ≫
            (fatUnderSliceProj Q A (diagramVertexOfMap Q A (u ≫ v ≫ c))).hom =
            (fatUnderSliceProj Q B (diagramVertexOfMap Q B (v ≫ c))).hom :=
          congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q u (v ≫ c))
        have hp2 : (fatUnderRestrictionMap Q v c).hom ≫
            (fatUnderSliceProj Q B (diagramVertexOfMap Q B (v ≫ c))).hom =
            (fatUnderSliceProj Q C (diagramVertexOfMap Q C c)).hom :=
          congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q v c)
        have hp3 : (fatUnderRestrictionMap Q (u ≫ v) c).hom ≫
            (fatUnderSliceProj Q A (diagramVertexOfMap Q A ((u ≫ v) ≫ c))).hom =
            (fatUnderSliceProj Q C (diagramVertexOfMap Q C c)).hom :=
          congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q (u ≫ v) c)
        have htr : ∀ {b₁ b₂ : A ⟶ Q.obj} (hb : b₁ = b₂),
            eqToHom (congrArg (fun b ↦ (fatUnderSlice Q A (diagramVertexOfMap Q A b)).obj) hb) ≫
              (fatUnderSliceProj Q A (diagramVertexOfMap Q A b₂)).hom =
            (fatUnderSliceProj Q A (diagramVertexOfMap Q A b₁)).hom := by
          rintro _ _ rfl; simp
        rw [Category.assoc, hp1, hp2, Category.assoc, htr (Category.assoc u v c), hp3]
  have hw : (fatUnderRestrictionMap Q inl a).hom ≫ (fatUnderRestrictionMap Q f (inl ≫ a)).hom =
      (fatUnderRestrictionMap Q inr a).hom ≫
        ((fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
          eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hw_a)) := by
    have hfg_eq : ∀ {j₁ j₂ : K₀ ⟶ K₃} (hj : j₁ = j₂)
        (h₁ : j₁ ≫ a = f ≫ inl ≫ a) (h₂ : j₂ ≫ a = f ≫ inl ≫ a),
        (fatUnderRestrictionMap Q j₁ a).hom ≫
          eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) h₁) =
        (fatUnderRestrictionMap Q j₂ a).hom ≫
          eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) h₂) := by
      rintro _ _ rfl _ _; rfl
    calc (fatUnderRestrictionMap Q inl a).hom ≫ (fatUnderRestrictionMap Q f (inl ≫ a)).hom
        = (fatUnderRestrictionMap Q (f ≫ inl) a).hom ≫
            eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj)
              (Category.assoc f inl a)) := hres_comp f inl a
      _ = (fatUnderRestrictionMap Q (g ≫ inr) a).hom ≫
            eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj)
              ((Category.assoc g inr a).trans hw_a)) := hfg_eq hpo.w (Category.assoc f inl a) ((Category.assoc g inr a).trans hw_a)
      _ = ((fatUnderRestrictionMap Q (g ≫ inr) a).hom ≫
            eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj)
              (Category.assoc g inr a))) ≫
            eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hw_a) := by
          rw [Category.assoc (fatUnderRestrictionMap Q (g ≫ inr) a).hom, eqToHom_trans]
      _ = ((fatUnderRestrictionMap Q inr a).hom ≫ (fatUnderRestrictionMap Q g (inr ≫ a)).hom) ≫
            eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hw_a) := by
          rw [← hres_comp g inr a]
      _ = _ := Category.assoc _ _ _
  have harr_map : ∀ {A B : SSet.{u}} (j : A ⟶ B) (b : B ⟶ Q.obj),
      (fatUnderRestrictionMap Q j b).hom ≫ fatUnderSliceArr Q A (diagramVertexOfMap Q A (j ≫ b)) =
        fatUnderSliceArr Q B (diagramVertexOfMap Q B b) ≫
          (qcatArrowMap (functorQCatRestriction j Q)).hom := by
    intro A B j b
    dsimp only [fatUnderRestrictionMap]
    have heq : ∀ {v₁ v₂ : (functorQCat A Q (canonicalFunctorQuasicategory A Q)).obj _⦋0⦌}
        (hv : v₁ = v₂),
        (eqToHom (congrArg (fun w ↦ fatUnderSlice Q A w) hv)).hom ≫
          fatUnderSliceArr Q A v₂ = fatUnderSliceArr Q A v₁ := by
      rintro _ _ rfl; simp
    change ((fatUnderRestriction Q j (diagramVertexOfMap Q B b)).hom ≫
      (eqToHom (congrArg (fun w ↦ fatUnderSlice Q A w)
        (functorQCatRestriction_diagramVertexOfMap Q j b))).hom) ≫
      fatUnderSliceArr Q A (diagramVertexOfMap Q A (j ≫ b)) = _
    rw [Category.assoc, heq (functorQCatRestriction_diagramVertexOfMap Q j b)]
    exact fatUnderRestriction_comp_arr Q j (diagramVertexOfMap Q B b)
  have hlift_exists : ∀ s : PullbackCone (fatUnderRestrictionMap Q f (inl ≫ a)).hom
      ((fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
        eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hw_a)),
      ∃ l : s.pt ⟶ (fatUnderSlice Q K₃ (diagramVertexOfMap Q K₃ a)).obj,
        l ≫ (fatUnderRestrictionMap Q inl a).hom = s.fst ∧
        l ≫ (fatUnderRestrictionMap Q inr a).hom = s.snd := by
    intro s
    let qW : s.pt ⟶ Q.obj := s.fst ≫ (fatUnderSliceProj Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))).hom
    have hq_eq : s.snd ≫ (fatUnderSliceProj Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).hom = qW := by
      have hp1 : (fatUnderRestrictionMap Q f (inl ≫ a)).hom ≫
          (fatUnderSliceProj Q K₀ (diagramVertexOfMap Q K₀ (f ≫ inl ≫ a))).hom =
          (fatUnderSliceProj Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))).hom :=
        congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q f (inl ≫ a))
      have hp2 : (fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
          (fatUnderSliceProj Q K₀ (diagramVertexOfMap Q K₀ (g ≫ inr ≫ a))).hom =
          (fatUnderSliceProj Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).hom :=
        congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q g (inr ≫ a))
      have htr : ∀ {b₁ b₂ : K₀ ⟶ Q.obj} (hb : b₁ = b₂),
          eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hb) ≫
            (fatUnderSliceProj Q K₀ (diagramVertexOfMap Q K₀ b₂)).hom =
          (fatUnderSliceProj Q K₀ (diagramVertexOfMap Q K₀ b₁)).hom := by
        rintro _ _ rfl; simp
      calc s.snd ≫ (fatUnderSliceProj Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).hom
          = s.snd ≫ (fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
              (fatUnderSliceProj Q K₀ (diagramVertexOfMap Q K₀ (g ≫ inr ≫ a))).hom := by rw [hp2]
        _ = (s.snd ≫ (fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫ eqToHom _) ≫
              (fatUnderSliceProj Q K₀ (diagramVertexOfMap Q K₀ (f ≫ inl ≫ a))).hom := by
            rw [Category.assoc, Category.assoc, htr hw_a]
        _ = (s.fst ≫ (fatUnderRestrictionMap Q f (inl ≫ a)).hom) ≫
              (fatUnderSliceProj Q K₀ (diagramVertexOfMap Q K₀ (f ≫ inl ≫ a))).hom := by
            rw [s.condition]
        _ = qW := by rw [Category.assoc, hp1]
    let toK : ∀ {K : SSet.{u}} (b : K ⟶ Q.obj) (u : s.pt ⟶ (fatUnderSlice Q K (diagramVertexOfMap Q K b)).obj),
        K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj := fun {K} b u ↦
      MonoidalClosed.curry ((β_ ((Δ[1] : SSet.{u}) ⊗ s.pt) K).hom ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry (u ≫ fatUnderSliceArr Q K (diagramVertexOfMap Q K b))))
    have htoK_nat : ∀ {A B : SSet.{u}} (j : A ⟶ B) (b : B ⟶ Q.obj)
        (u : s.pt ⟶ (fatUnderSlice Q B (diagramVertexOfMap Q B b)).obj),
        j ≫ toK b u = toK (j ≫ b) (u ≫ (fatUnderRestrictionMap Q j b).hom) := by
      intro A B j b u
      dsimp only [toK]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry, Category.assoc u, harr_map j b,
        ← Category.assoc (((Δ[1] : SSet.{u}) ⊗ s.pt) ◁ j)]
      have hbr : ((Δ[1] : SSet.{u}) ⊗ s.pt) ◁ j ≫ (β_ ((Δ[1] : SSet.{u}) ⊗ s.pt) B).hom =
          (β_ ((Δ[1] : SSet.{u}) ⊗ s.pt) A).hom ≫ (j ▷ ((Δ[1] : SSet.{u}) ⊗ s.pt)) := by
        exact (BraidedCategory.braiding_naturality_right ((Δ[1] : SSet.{u}) ⊗ s.pt) j).symm
      rw [hbr, Category.assoc]
      congr 1
    have hdesc_eq : f ≫ toK (inl ≫ a) s.fst = g ≫ toK (inr ≫ a) s.snd := by
      rw [htoK_nat f (inl ≫ a) s.fst, htoK_nat g (inr ≫ a) s.snd]
      have htr : ∀ {b₁ b₂ : K₀ ⟶ Q.obj} (hb : b₁ = b₂)
          (u : s.pt ⟶ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b₁)).obj),
          toK b₂ (u ≫ eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hb)) =
            toK b₁ u := by
        rintro _ _ rfl u; simp
      rw [← htr hw_a (s.snd ≫ (fatUnderRestrictionMap Q g (inr ≫ a)).hom), Category.assoc, ← s.condition]
    let k3Map : K₃ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj :=
      hpo.desc (toK (inl ≫ a) s.fst) (toK (inr ≫ a) s.snd) hdesc_eq
    let arrW : s.pt ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom K₃).obj Q.obj) :=
      MonoidalClosed.curry (MonoidalClosed.curry
        ((β_ K₃ ((Δ[1] : SSet.{u}) ⊗ s.pt)).hom ≫ MonoidalClosed.uncurry k3Map))
    have hdomW : arrW ≫ (qcatArrowDom (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom =
        SSet.stdSimplex.isTerminalObj₀.from s.pt ≫
          endpointVertex _ (diagramVertexOfMap Q K₃ a) := by
      apply MonoidalClosed.uncurry_injective
      have hcheck : MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
            MonoidalClosed.uncurry (arrW ≫ (qcatArrowDom (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom)) =
          MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
            MonoidalClosed.uncurry (SSet.stdSimplex.isTerminalObj₀.from s.pt ≫
              endpointVertex _ (diagramVertexOfMap Q K₃ a))) := by
        apply hpo.hom_ext
        · apply MonoidalClosed.uncurry_injective
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨w, k₁⟩
          have hL : (MonoidalClosed.uncurry (inl ≫ MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
              MonoidalClosed.uncurry (arrW ≫ (qcatArrowDom (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom)))).app U
              (w, k₁) =
            (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inl.app U k₁, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) := by
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
            exact (uncurry_uncurry_qcatArrowDom_app arrW U (inl.app U k₁) w).symm
          rw [hL]
          have hk3 : (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inl.app U k₁, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) =
            (MonoidalClosed.uncurry (toK (inl ≫ a) s.fst)).app U
              ((EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w), k₁) := by
            dsimp only [arrW]
            rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
            have h1 := congrArg (fun (φ : K₁ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj) ↦
              (MonoidalClosed.uncurry φ).app U
                ((EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w), k₁))
              (hpo.inl_desc (toK (inl ≫ a) s.fst) (toK (inr ≫ a) s.snd) hdesc_eq)
            rw [MonoidalClosed.uncurry_natural_left] at h1
            exact h1
          rw [hk3]
          dsimp only [toK]
          rw [MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (s.fst ≫ fatUnderSliceArr Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))))).app U
            (k₁, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) = _
          rw [uncurry_uncurry_qcatArrowDom_app, Category.assoc, fatUnderSliceArr_comp_dom,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry
            (endpointVertex (functorQCat K₁ Q (canonicalFunctorQuasicategory K₁ Q)).obj
              (diagramVertexOfMap Q K₁ (inl ≫ a)))).app U (k₁, _) =
            (MonoidalClosed.uncurry (SSet.stdSimplex.isTerminalObj₀.from s.pt ≫
              endpointVertex (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q)).obj
                (diagramVertexOfMap Q K₃ a))).app U (inl.app U k₁, w)
          rw [uncurry_endpointVertex_app, MonoidalClosed.uncurry_natural_left]
          change (inl ≫ a).app U k₁ = (MonoidalClosed.uncurry
            (endpointVertex (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q)).obj
              (diagramVertexOfMap Q K₃ a))).app U (inl.app U k₁, _)
          rw [uncurry_endpointVertex_app]; rfl
        · apply MonoidalClosed.uncurry_injective
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨w, k₂⟩
          have hL : (MonoidalClosed.uncurry (inr ≫ MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
              MonoidalClosed.uncurry (arrW ≫ (qcatArrowDom (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom)))).app U
              (w, k₂) =
            (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inr.app U k₂, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) := by
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
            exact (uncurry_uncurry_qcatArrowDom_app arrW U (inr.app U k₂) w).symm
          rw [hL]
          have hk3 : (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inr.app U k₂, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) =
            (MonoidalClosed.uncurry (toK (inr ≫ a) s.snd)).app U
              ((EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w), k₂) := by
            dsimp only [arrW]
            rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
            have h1 := congrArg (fun (φ : K₂ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj) ↦
              (MonoidalClosed.uncurry φ).app U
                ((EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w), k₂))
              (hpo.inr_desc (toK (inl ≫ a) s.fst) (toK (inr ≫ a) s.snd) hdesc_eq)
            rw [MonoidalClosed.uncurry_natural_left] at h1
            exact h1
          rw [hk3]
          dsimp only [toK]
          rw [MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (s.snd ≫ fatUnderSliceArr Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))))).app U
            (k₂, (EnrichedMappingCylinder.standardIntervalZero.{u}.app U PUnit.unit, w)) = _
          rw [uncurry_uncurry_qcatArrowDom_app, Category.assoc, fatUnderSliceArr_comp_dom,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry
            (endpointVertex (functorQCat K₂ Q (canonicalFunctorQuasicategory K₂ Q)).obj
              (diagramVertexOfMap Q K₂ (inr ≫ a)))).app U (k₂, _) =
            (MonoidalClosed.uncurry (SSet.stdSimplex.isTerminalObj₀.from s.pt ≫
              endpointVertex (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q)).obj
                (diagramVertexOfMap Q K₃ a))).app U (inr.app U k₂, w)
          rw [uncurry_endpointVertex_app, MonoidalClosed.uncurry_natural_left]
          change (inr ≫ a).app U k₂ = (MonoidalClosed.uncurry
            (endpointVertex (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q)).obj
              (diagramVertexOfMap Q K₃ a))).app U (inr.app U k₂, _)
          rw [uncurry_endpointVertex_app]; rfl
      have hcheck' := congrArg (fun φ ↦ (β_ K₃ s.pt).hom ≫ MonoidalClosed.uncurry φ) hcheck
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
        ← Category.assoc (β_ K₃ s.pt).hom, ← Category.assoc (β_ K₃ s.pt).hom,
        SymmetricCategory.symmetry, Category.id_comp, Category.id_comp] at hcheck'
      exact hcheck'
    have hcodW : arrW ≫ (qcatArrowCod (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom =
        qW ≫ (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q)).hom := by
      apply MonoidalClosed.uncurry_injective
      have hcheck : MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
            MonoidalClosed.uncurry (arrW ≫ (qcatArrowCod (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom)) =
          MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
            MonoidalClosed.uncurry (qW ≫ (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q)).hom)) := by
        apply hpo.hom_ext
        · apply MonoidalClosed.uncurry_injective
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨w, k₁⟩
          have hL : (MonoidalClosed.uncurry (inl ≫ MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
              MonoidalClosed.uncurry (arrW ≫ (qcatArrowCod (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom)))).app U
              (w, k₁) =
            (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inl.app U k₁, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) := by
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
            exact (uncurry_uncurry_qcatArrowCod_app arrW U (inl.app U k₁) w).symm
          rw [hL]
          have hk3 : (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inl.app U k₁, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) =
            (MonoidalClosed.uncurry (toK (inl ≫ a) s.fst)).app U
              ((EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w), k₁) := by
            dsimp only [arrW]
            rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
            have h1 := congrArg (fun (φ : K₁ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj) ↦
              (MonoidalClosed.uncurry φ).app U
                ((EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w), k₁))
              (hpo.inl_desc (toK (inl ≫ a) s.fst) (toK (inr ≫ a) s.snd) hdesc_eq)
            rw [MonoidalClosed.uncurry_natural_left] at h1
            exact h1
          rw [hk3]
          dsimp only [toK]
          rw [MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (s.fst ≫ fatUnderSliceArr Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))))).app U
            (k₁, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) = _
          rw [uncurry_uncurry_qcatArrowCod_app, Category.assoc, fatUnderSliceArr_comp_cod,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry (constantDiagram K₁ Q (canonicalFunctorQuasicategory K₁ Q)).hom).app U
              (k₁, qW.app U w) =
            (MonoidalClosed.uncurry (qW ≫ (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q)).hom)).app U
              (inl.app U k₁, w)
          rw [uncurry_constantDiagram_app, MonoidalClosed.uncurry_natural_left]
          change qW.app U w = (MonoidalClosed.uncurry
            (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q)).hom).app U (inl.app U k₁, qW.app U w)
          rw [uncurry_constantDiagram_app]
        · apply MonoidalClosed.uncurry_injective
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨w, k₂⟩
          have hL : (MonoidalClosed.uncurry (inr ≫ MonoidalClosed.curry ((β_ s.pt K₃).hom ≫
              MonoidalClosed.uncurry (arrW ≫ (qcatArrowCod (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom)))).app U
              (w, k₂) =
            (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inr.app U k₂, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) := by
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
            exact (uncurry_uncurry_qcatArrowCod_app arrW U (inr.app U k₂) w).symm
          rw [hL]
          have hk3 : (MonoidalClosed.uncurry (MonoidalClosed.uncurry arrW)).app U
              (inr.app U k₂, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) =
            (MonoidalClosed.uncurry (toK (inr ≫ a) s.snd)).app U
              ((EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w), k₂) := by
            dsimp only [arrW]
            rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
            have h1 := congrArg (fun (φ : K₂ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj) ↦
              (MonoidalClosed.uncurry φ).app U
                ((EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w), k₂))
              (hpo.inr_desc (toK (inl ≫ a) s.fst) (toK (inr ≫ a) s.snd) hdesc_eq)
            rw [MonoidalClosed.uncurry_natural_left] at h1
            exact h1
          rw [hk3]
          dsimp only [toK]
          rw [MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (s.snd ≫ fatUnderSliceArr Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))))).app U
            (k₂, (EnrichedMappingCylinder.standardIntervalOne.{u}.app U PUnit.unit, w)) = _
          rw [uncurry_uncurry_qcatArrowCod_app, Category.assoc, fatUnderSliceArr_comp_cod,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
          change (MonoidalClosed.uncurry (constantDiagram K₂ Q (canonicalFunctorQuasicategory K₂ Q)).hom).app U
              (k₂, (s.snd ≫ (fatUnderSliceProj Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).hom).app U w) =
            (MonoidalClosed.uncurry (qW ≫ (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q)).hom)).app U
              (inr.app U k₂, w)
          rw [uncurry_constantDiagram_app, MonoidalClosed.uncurry_natural_left]
          change _ = (MonoidalClosed.uncurry
            (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q)).hom).app U (inr.app U k₂, qW.app U w)
          rw [uncurry_constantDiagram_app]
          exact congrArg (fun φ ↦ φ.app U w) hq_eq
      have hcheck' := congrArg (fun φ ↦ (β_ K₃ s.pt).hom ≫ MonoidalClosed.uncurry φ) hcheck
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
        ← Category.assoc (β_ K₃ s.pt).hom, ← Category.assoc (β_ K₃ s.pt).hom,
        SymmetricCategory.symmetry, Category.id_comp, Category.id_comp] at hcheck'
      exact hcheck'
    let cocW : s.pt ⟶ (qcatCocomma (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q))).obj :=
      Limits.pullback.lift arrW qW hcodW
    let l : s.pt ⟶ (fatUnderSlice Q K₃ (diagramVertexOfMap Q K₃ a)).obj := Limits.pullback.lift (SSet.stdSimplex.isTerminalObj₀.from s.pt) cocW (by
      change SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ endpointVertex _ _ =
        Limits.pullback.lift arrW qW hcodW ≫
          Limits.pullback.fst (qcatArrowCod (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom
            (constantDiagram K₃ Q (canonicalFunctorQuasicategory K₃ Q)).hom ≫
          (qcatArrowDom (functorQCat K₃ Q (canonicalFunctorQuasicategory K₃ Q))).hom
      rw [← Category.assoc (Limits.pullback.lift arrW qW hcodW), Limits.pullback.lift_fst]
      exact hdomW.symm)
    have hl_arr : l ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a) = arrW := by
      change l ≫ (Limits.pullback.snd _ _ ≫ Limits.pullback.fst _ _) = arrW
      rw [← Category.assoc l, Limits.pullback.lift_snd, Limits.pullback.lift_fst]
    have hl_proj : l ≫ (fatUnderSliceProj Q K₃ (diagramVertexOfMap Q K₃ a)).hom = qW := by
      change l ≫ (Limits.pullback.snd _ _ ≫ Limits.pullback.snd _ _) = qW
      rw [← Category.assoc l, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
    refine ⟨l, ?_, ?_⟩
    · apply Limits.pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply Limits.pullback.hom_ext
        · change (l ≫ (fatUnderRestrictionMap Q inl a).hom) ≫
              fatUnderSliceArr Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a)) =
            s.fst ≫ fatUnderSliceArr Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))
          rw [Category.assoc l, harr_map inl a, ← Category.assoc l, hl_arr]
          apply MonoidalClosed.uncurry_injective
          apply MonoidalClosed.uncurry_injective
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨k₁, ⟨t, w⟩⟩
          change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (arrW ≫ (ihom (Δ[1] : SSet.{u})).map ((MonoidalClosed.pre inl).app Q.obj)))).app U (k₁, (t, w)) = _
          dsimp only [arrW]
          rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
            ← Category.assoc (K₁ ◁ _), MonoidalCategory.whisker_exchange,
            Category.assoc (inl ▷ _), ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
          have h1 := congrArg (fun (φ : K₁ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj) ↦
            (MonoidalClosed.uncurry φ).app U ((t, w), k₁))
            (hpo.inl_desc (toK (inl ≫ a) s.fst) (toK (inr ≫ a) s.snd) hdesc_eq)
          rw [MonoidalClosed.uncurry_natural_left] at h1
          exact h1.trans (by dsimp only [toK]; rw [MonoidalClosed.uncurry_curry]; rfl)
        · change (l ≫ (fatUnderRestrictionMap Q inl a).hom) ≫
              (fatUnderSliceProj Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))).hom =
            s.fst ≫ (fatUnderSliceProj Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))).hom
          have hpj : (fatUnderRestrictionMap Q inl a).hom ≫
              (fatUnderSliceProj Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))).hom =
              (fatUnderSliceProj Q K₃ (diagramVertexOfMap Q K₃ a)).hom :=
            congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q inl a)
          rw [Category.assoc l, hpj, hl_proj]
    · apply Limits.pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply Limits.pullback.hom_ext
        · change (l ≫ (fatUnderRestrictionMap Q inr a).hom) ≫
              fatUnderSliceArr Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a)) =
            s.snd ≫ fatUnderSliceArr Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))
          rw [Category.assoc l, harr_map inr a, ← Category.assoc l, hl_arr]
          apply MonoidalClosed.uncurry_injective
          apply MonoidalClosed.uncurry_injective
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨k₂, ⟨t, w⟩⟩
          change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (arrW ≫ (ihom (Δ[1] : SSet.{u})).map ((MonoidalClosed.pre inr).app Q.obj)))).app U (k₂, (t, w)) = _
          dsimp only [arrW]
          rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
            ← Category.assoc (K₂ ◁ _), MonoidalCategory.whisker_exchange,
            Category.assoc (inr ▷ _), ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
          have h1 := congrArg (fun (φ : K₂ ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ s.pt)).obj Q.obj) ↦
            (MonoidalClosed.uncurry φ).app U ((t, w), k₂))
            (hpo.inr_desc (toK (inl ≫ a) s.fst) (toK (inr ≫ a) s.snd) hdesc_eq)
          rw [MonoidalClosed.uncurry_natural_left] at h1
          exact h1.trans (by dsimp only [toK]; rw [MonoidalClosed.uncurry_curry]; rfl)
        · change (l ≫ (fatUnderRestrictionMap Q inr a).hom) ≫
              (fatUnderSliceProj Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).hom =
            s.snd ≫ (fatUnderSliceProj Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).hom
          have hpj : (fatUnderRestrictionMap Q inr a).hom ≫
              (fatUnderSliceProj Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).hom =
              (fatUnderSliceProj Q K₃ (diagramVertexOfMap Q K₃ a)).hom :=
            congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q inr a)
          rw [Category.assoc l, hpj, hl_proj]
          exact hq_eq.symm
  have hlift_uniq : ∀ (s : PullbackCone (fatUnderRestrictionMap Q f (inl ≫ a)).hom
      ((fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
        eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hw_a)))
      (l₁ l₂ : s.pt ⟶ (fatUnderSlice Q K₃ (diagramVertexOfMap Q K₃ a)).obj),
      l₁ ≫ (fatUnderRestrictionMap Q inl a).hom = l₂ ≫ (fatUnderRestrictionMap Q inl a).hom →
      l₁ ≫ (fatUnderRestrictionMap Q inr a).hom = l₂ ≫ (fatUnderRestrictionMap Q inr a).hom →
      l₁ = l₂ := by
    intro s l₁ l₂ h1 h2
    apply Limits.pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply Limits.pullback.hom_ext
      · change l₁ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a) =
          l₂ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)
        have hm_eq : MonoidalClosed.curry ((β_ ((Δ[1] : SSet.{u}) ⊗ s.pt) K₃).hom ≫
            MonoidalClosed.uncurry (MonoidalClosed.uncurry
              (l₁ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))) =
          MonoidalClosed.curry ((β_ ((Δ[1] : SSet.{u}) ⊗ s.pt) K₃).hom ≫
            MonoidalClosed.uncurry (MonoidalClosed.uncurry
              (l₂ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))) := by
          apply hpo.hom_ext
          · apply MonoidalClosed.uncurry_injective
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨⟨t, w⟩, k₁⟩
            rw [MonoidalClosed.uncurry_natural_left inl, MonoidalClosed.uncurry_curry,
              MonoidalClosed.uncurry_natural_left inl, MonoidalClosed.uncurry_curry]
            have hstep : ∀ (m : s.pt ⟶ (fatUnderSlice Q K₃ (diagramVertexOfMap Q K₃ a)).obj),
                (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                  (m ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))).app U (inl.app U k₁, (t, w)) =
                (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                  ((m ≫ (fatUnderRestrictionMap Q inl a).hom) ≫
                    fatUnderSliceArr Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))))).app U (k₁, (t, w)) := by
              intro m
              rw [Category.assoc m, harr_map inl a, ← Category.assoc m]
              change _ = (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                ((m ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)) ≫
                  (ihom (Δ[1] : SSet.{u})).map ((MonoidalClosed.pre inl).app Q.obj)))).app U (k₁, (t, w))
              conv_rhs =>
                rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
                  MonoidalClosed.uncurry_pre, ← Category.assoc (K₁ ◁ _),
                  MonoidalCategory.whisker_exchange, Category.assoc (inl ▷ _),
                  ← MonoidalClosed.uncurry_eq]
              rfl
            change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                (l₁ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))).app U (inl.app U k₁, (t, w)) =
              (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                (l₂ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))).app U (inl.app U k₁, (t, w))
            rw [hstep l₁, hstep l₂, h1]
          · apply MonoidalClosed.uncurry_injective
            apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨⟨t, w⟩, k₂⟩
            rw [MonoidalClosed.uncurry_natural_left inr, MonoidalClosed.uncurry_curry,
              MonoidalClosed.uncurry_natural_left inr, MonoidalClosed.uncurry_curry]
            have hstep : ∀ (m : s.pt ⟶ (fatUnderSlice Q K₃ (diagramVertexOfMap Q K₃ a)).obj),
                (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                  (m ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))).app U (inr.app U k₂, (t, w)) =
                (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                  ((m ≫ (fatUnderRestrictionMap Q inr a).hom) ≫
                    fatUnderSliceArr Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))))).app U (k₂, (t, w)) := by
              intro m
              rw [Category.assoc m, harr_map inr a, ← Category.assoc m]
              change _ = (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                ((m ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)) ≫
                  (ihom (Δ[1] : SSet.{u})).map ((MonoidalClosed.pre inr).app Q.obj)))).app U (k₂, (t, w))
              conv_rhs =>
                rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
                  MonoidalClosed.uncurry_pre, ← Category.assoc (K₂ ◁ _),
                  MonoidalCategory.whisker_exchange, Category.assoc (inr ▷ _),
                  ← MonoidalClosed.uncurry_eq]
              rfl
            change (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                (l₁ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))).app U (inr.app U k₂, (t, w)) =
              (MonoidalClosed.uncurry (MonoidalClosed.uncurry
                (l₂ ≫ fatUnderSliceArr Q K₃ (diagramVertexOfMap Q K₃ a)))).app U (inr.app U k₂, (t, w))
            rw [hstep l₁, hstep l₂, h2]
        apply MonoidalClosed.uncurry_injective
        apply MonoidalClosed.uncurry_injective
        have hm_eq' := congrArg (fun φ ↦ (β_ K₃ ((Δ[1] : SSet.{u}) ⊗ s.pt)).hom ≫
          MonoidalClosed.uncurry φ) hm_eq
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
          ← Category.assoc (β_ K₃ ((Δ[1] : SSet.{u}) ⊗ s.pt)).hom,
          ← Category.assoc (β_ K₃ ((Δ[1] : SSet.{u}) ⊗ s.pt)).hom,
          SymmetricCategory.symmetry, Category.id_comp, Category.id_comp] at hm_eq'
        exact hm_eq'
      · change l₁ ≫ (fatUnderSliceProj Q K₃ (diagramVertexOfMap Q K₃ a)).hom =
          l₂ ≫ (fatUnderSliceProj Q K₃ (diagramVertexOfMap Q K₃ a)).hom
        have hpj : (fatUnderRestrictionMap Q inl a).hom ≫
            (fatUnderSliceProj Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))).hom =
            (fatUnderSliceProj Q K₃ (diagramVertexOfMap Q K₃ a)).hom :=
          congrArg (·.hom) (fatUnderRestrictionMap_comp_proj Q inl a)
        rw [← hpj, ← Category.assoc l₁, ← Category.assoc l₂, h1]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ (hlift_exists s).choose)
    (fun s ↦ (hlift_exists s).choose_spec.1)
    (fun s ↦ (hlift_exists s).choose_spec.2)
    (fun s m hm1 hm2 ↦ hlift_uniq s m (hlift_exists s).choose
      (hm1.trans (hlift_exists s).choose_spec.1.symm)
      (hm2.trans (hlift_exists s).choose_spec.2.symm)))

/-- If `K₃ = K₁ ⊔_{K₀} K₂` is a pushout along a monomorphism `g : K₀ ⟶ K₂` and the
Joyal-to-fat comparison `Φ_K` is a bicategorical equivalence for `K₁`, `K₂`, and `K₀`,
then `Φ_{K₃}` is a bicategorical equivalence. -/
theorem joyalToFatUnderSlice_isBicategoricalEquivalence_of_isPushout
    (Q : SSet.QCat.{u}) {K₀ K₁ K₂ K₃ : SSet.{u}}
    {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {inl : K₁ ⟶ K₃} {inr : K₂ ⟶ K₃}
    (hpo : IsPushout f g inl inr) [Mono g] (a : K₃ ⟶ Q.obj)
    [SSet.Quasicategory (diagramUnderSlice Q.obj K₀ (f ≫ inl ≫ a))]
    [SSet.Quasicategory (diagramUnderSlice Q.obj K₁ (inl ≫ a))]
    [SSet.Quasicategory (diagramUnderSlice Q.obj K₂ (inr ≫ a))]
    [SSet.Quasicategory (diagramUnderSlice Q.obj K₃ a)]
    [LeftFibration (diagramUnderRestriction g (inr ≫ a))]
    (hf1 : IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q K₁ (inl ≫ a)) :
        (⟨diagramUnderSlice Q.obj K₁ (inl ≫ a), inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))))
    (hf2 : IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q K₂ (inr ≫ a)) :
        (⟨diagramUnderSlice Q.obj K₂ (inr ≫ a), inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))))
    (hf0 : IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q K₀ (f ≫ inl ≫ a)) :
        (⟨diagramUnderSlice Q.obj K₀ (f ≫ inl ≫ a), inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ (f ≫ inl ≫ a)))) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q K₃ a) :
        (⟨diagramUnderSlice Q.obj K₃ a, inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q K₃ (diagramVertexOfMap Q K₃ a)) := by
  have hw_a : g ≫ inr ≫ a = f ≫ inl ≫ a := by rw [← Category.assoc, ← hpo.w, Category.assoc]
  have hpbJ := diagramUnderSlice_isPullback_of_isPushout Q.obj hpo a
  have hpbF := fatUnderSlice_isPullback_of_isPushout Q hpo a
  have hqJ : QCatIsofibration
      (diagramUnderRestriction g (inr ≫ a) ≫
        eqToHom (congrArg (diagramUnderSlice Q.obj K₀) hw_a)) :=
    qcatIsofibration_comp (qcatIsofibration_of_leftFibration (diagramUnderRestriction g (inr ≫ a)))
      (qcatIsofibration_of_isIso _)
  have hqF : QCatIsofibration
      ((fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
        eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hw_a)) := by
    have h1 : QCatIsofibration (fatUnderRestrictionMap Q g (inr ≫ a)).hom := by
      dsimp only [fatUnderRestrictionMap]
      exact qcatIsofibration_comp
        (qcatIsofibration_fatUnderRestriction_of_mono Q g (diagramVertexOfMap Q K₂ (inr ≫ a)))
        (qcatIsofibration_of_isIso _)
    exact qcatIsofibration_comp h1 (qcatIsofibration_of_isIso _)
  have hAg : joyalToFatUnderSlice Q K₁ (inl ≫ a) ≫ (fatUnderRestrictionMap Q f (inl ≫ a)).hom =
      diagramUnderRestriction f (inl ≫ a) ≫ joyalToFatUnderSlice Q K₀ (f ≫ inl ≫ a) :=
    joyalToFatUnderSlice_naturality_map Q f (inl ≫ a)
  have hBq : joyalToFatUnderSlice Q K₂ (inr ≫ a) ≫
        ((fatUnderRestrictionMap Q g (inr ≫ a)).hom ≫
          eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hw_a)) =
      (diagramUnderRestriction g (inr ≫ a) ≫
        eqToHom (congrArg (diagramUnderSlice Q.obj K₀) hw_a)) ≫
        joyalToFatUnderSlice Q K₀ (f ≫ inl ≫ a) := by
    rw [← Category.assoc (joyalToFatUnderSlice Q K₂ (inr ≫ a)),
      joyalToFatUnderSlice_naturality_map Q g (inr ≫ a),
      Category.assoc, Category.assoc]
    congr 1
    have htr : ∀ {b₁ b₂ : K₀ ⟶ Q.obj} (hb : b₁ = b₂),
        joyalToFatUnderSlice Q K₀ b₁ ≫
          eqToHom (congrArg (fun b ↦ (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ b)).obj) hb) =
        eqToHom (congrArg (diagramUnderSlice Q.obj K₀) hb) ≫
          joyalToFatUnderSlice Q K₀ b₂ := by
      rintro _ _ rfl; simp
    exact htr hw_a
  have : SSet.Quasicategory (fatUnderSlice Q K₁ (diagramVertexOfMap Q K₁ (inl ≫ a))).obj :=
    (fatUnderSlice Q K₁ _).property
  have : SSet.Quasicategory (fatUnderSlice Q K₂ (diagramVertexOfMap Q K₂ (inr ≫ a))).obj :=
    (fatUnderSlice Q K₂ _).property
  have : SSet.Quasicategory (fatUnderSlice Q K₀ (diagramVertexOfMap Q K₀ (f ≫ inl ≫ a))).obj :=
    (fatUnderSlice Q K₀ _).property
  have hPhi_pb := isBicategoricalEquivalence_pullback_of_isofibrations
    hpbJ hpbF hqJ hqF
    (joyalToFatUnderSlice Q K₁ (inl ≫ a))
    (joyalToFatUnderSlice Q K₂ (inr ≫ a))
    (joyalToFatUnderSlice Q K₀ (f ≫ inl ≫ a))
    hAg hBq hf1 hf2 hf0
  have huniq : joyalToFatUnderSlice Q K₃ a =
      hpbF.lift
        (diagramUnderRestriction inl a ≫ joyalToFatUnderSlice Q K₁ (inl ≫ a))
        (diagramUnderRestriction inr a ≫ joyalToFatUnderSlice Q K₂ (inr ≫ a))
        (by
          rw [Category.assoc, hAg, Category.assoc, hBq,
            ← Category.assoc (diagramUnderRestriction inl a),
            ← Category.assoc (diagramUnderRestriction inr a), hpbJ.w]) := by
    apply hpbF.hom_ext
    · rw [hpbF.lift_fst]
      exact joyalToFatUnderSlice_naturality_map Q inl a
    · rw [hpbF.lift_snd]
      exact joyalToFatUnderSlice_naturality_map Q inr a
  convert hPhi_pb using 1
  apply ObjectProperty.hom_ext
  exact huniq

/-- For `K = PushoutCornerShape`, the natural comparison `Φ : Q_{a/} ⟶ Q^{fat}_{a/}` is a
bicategorical equivalence. -/
theorem joyalToFatUnderSlice_pushoutCorner_isBicategoricalEquivalence
    (Q : SSet.QCat.{u}) (a : PushoutCornerShape.{u} ⟶ Q.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : LeftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u} a) :=
      diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj a
    have : SSet.Quasicategory (diagramUnderSlice Q.obj PushoutCornerShape.{u} a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u} a)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q PushoutCornerShape.{u} a) :
        (⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q PushoutCornerShape.{u}
            (diagramVertexOfMap Q PushoutCornerShape.{u} a)) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : LeftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u} a) :=
    diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj a
  have : SSet.Quasicategory (diagramUnderSlice Q.obj PushoutCornerShape.{u} a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u} a)
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[1] : SSet.{u}) (pushoutCornerLeftInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 1 _
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[1] : SSet.{u}) (pushoutCornerRightInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 1 _
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerLeftInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 0 _
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[1] : SSet.{u}) (pushoutCornerLeftInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[1] : SSet.{u}) _)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[1] : SSet.{u}) (pushoutCornerRightInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[1] : SSet.{u}) _)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[0] : SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerLeftInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[0] : SSet.{u}) _)
  have : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (1 : Fin 2))
      (pushoutCornerRightInclusion.{u} ≫ a)) :=
    diagramUnderRestriction_delta_one_leftFibration Q.obj (1 : Fin 2) _
  exact joyalToFatUnderSlice_isBicategoricalEquivalence_of_isPushout Q
    pushoutCornerShape_isPushout.{u} a
    (joyalToFatUnderSlice_stdSimplex_isBicategoricalEquivalence Q 1 _)
    (joyalToFatUnderSlice_stdSimplex_isBicategoricalEquivalence Q 1 _)
    (joyalToFatUnderSlice_stdSimplex_isBicategoricalEquivalence Q 0 _)

/-- For `K = SquareShape`, the natural comparison `Φ : Q_{a/} ⟶ Q^{fat}_{a/}` is a
bicategorical equivalence. -/
theorem joyalToFatUnderSlice_square_isBicategoricalEquivalence
    (Q : SSet.QCat.{u}) (a : SquareShape.{u} ⟶ Q.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : LeftFibration (diagramUnderProjection Q.obj SquareShape.{u} a) :=
      diagramUnderProjection_squareShape_leftFibration Q.obj a
    have : SSet.Quasicategory (diagramUnderSlice Q.obj SquareShape.{u} a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj SquareShape.{u} a)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (joyalToFatUnderSlice Q SquareShape.{u} a) :
        (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
          fatUnderSlice Q SquareShape.{u} (diagramVertexOfMap Q SquareShape.{u} a)) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : LeftFibration (diagramUnderProjection Q.obj SquareShape.{u} a) :=
    diagramUnderProjection_squareShape_leftFibration Q.obj a
  have : SSet.Quasicategory (diagramUnderSlice Q.obj SquareShape.{u} a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj SquareShape.{u} a)
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[2] : SSet.{u}) (squareUpperTriangleInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 2 _
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[2] : SSet.{u}) (squareLowerTriangleInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 2 _
  have : LeftFibration (diagramUnderProjection Q.obj (Δ[1] : SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 3) ≫ squareUpperTriangleInclusion.{u} ≫ a)) :=
    diagramUnderProjection_stdSimplex_leftFibration Q.obj 1 _
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[2] : SSet.{u}) (squareUpperTriangleInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[2] : SSet.{u}) _)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[2] : SSet.{u}) (squareLowerTriangleInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[2] : SSet.{u}) _)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj (Δ[1] : SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 3) ≫ squareUpperTriangleInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj (Δ[1] : SSet.{u}) _)
  have : LeftFibration (diagramUnderRestriction (SSet.stdSimplex.δ (1 : Fin 3))
      (squareLowerTriangleInclusion.{u} ≫ a)) :=
    diagramUnderRestriction_delta_two_leftFibration Q.obj (1 : Fin 3) _
  exact joyalToFatUnderSlice_isBicategoricalEquivalence_of_isPushout Q
    squareShape_isPushout.{u} a
    (joyalToFatUnderSlice_stdSimplex_isBicategoricalEquivalence Q 2 _)
    (joyalToFatUnderSlice_stdSimplex_isBicategoricalEquivalence Q 2 _)
    (joyalToFatUnderSlice_stdSimplex_isBicategoricalEquivalence Q 1 _)

/-! #### Part 4: CoCartesian & Cartesian Deduction from Left-Adjoint Unit-Iso -/

/-- If `L ⊣ functorQCatRestriction pushoutCornerInclusion Q` with invertible unit `eUnit`,
then for every span vertex `bV`, the Joyal under-slice restriction
`diagramUnderRestriction pushoutCornerInclusion a` (for the square `a` corresponding to `L(bV)`)
is a bicategorical equivalence. -/
theorem diagramUnderRestriction_pushoutCorner_isBicategoricalEquivalence_of_leftAdjoint_unitIso
    (Q : SSet.QCat.{u})
    {L : functorQCat PushoutCornerShape.{u} Q (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) ⟶
      functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction pushoutCornerInclusion.{u} Q))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) ≅
      L ≫ functorQCatRestriction pushoutCornerInclusion.{u} Q)
    (bV : (functorQCat PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj _⦋0⦌)
    (a : SquareShape.{u} ⟶ Q.obj)
    (ha : diagramVertexOfMap Q SquareShape.{u} a = L.hom.app (op ⦋0⦌) bV) :
    have : SSet.Quasicategory Q.obj := Q.property
    have : LeftFibration (diagramUnderProjection Q.obj SquareShape.{u} a) :=
      diagramUnderProjection_squareShape_leftFibration Q.obj a
    have : LeftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u}
        (pushoutCornerInclusion.{u} ≫ a)) :=
      diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj (pushoutCornerInclusion.{u} ≫ a)
    have : SSet.Quasicategory (diagramUnderSlice Q.obj SquareShape.{u} a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj SquareShape.{u} a)
    have : SSet.Quasicategory (diagramUnderSlice Q.obj PushoutCornerShape.{u}
        (pushoutCornerInclusion.{u} ≫ a)) :=
      quasicategory_of_leftFibration
        (diagramUnderProjection Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u} a) :
        (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
            inferInstance⟩) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : LeftFibration (diagramUnderProjection Q.obj SquareShape.{u} a) :=
    diagramUnderProjection_squareShape_leftFibration Q.obj a
  have : LeftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫ a)) :=
    diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj (pushoutCornerInclusion.{u} ≫ a)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj SquareShape.{u} a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj SquareShape.{u} a)
  have : SSet.Quasicategory (diagramUnderSlice Q.obj PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration
      (diagramUnderProjection Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a))
  have hfat_raw : IsBicategoricalEquivalence
      (fatUnderRestriction Q pushoutCornerInclusion.{u} (L.hom.app (op ⦋0⦌) bV)) :=
    fatUnderRestriction_isBicategoricalEquivalence_of_leftAdjoint_unitIso Q
      pushoutCornerInclusion.{u} adj eUnit bV
  have hfat : IsBicategoricalEquivalence
      (fatUnderRestrictionMap Q pushoutCornerInclusion.{u} a) := by
    have h1 : IsBicategoricalEquivalence
        (fatUnderRestriction Q pushoutCornerInclusion.{u} (diagramVertexOfMap Q SquareShape.{u} a)) := by
      rw [ha]; exact hfat_raw
    exact IsBicategoricalEquivalence.comp h1 (isBicategoricalEquivalence_eqToHom_c2 _)
  have hPhiSq := joyalToFatUnderSlice_square_isBicategoricalEquivalence Q a
  have hPhiPC := joyalToFatUnderSlice_pushoutCorner_isBicategoricalEquivalence Q
    (pushoutCornerInclusion.{u} ≫ a)
  have hcomp_eq :
      ((ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u} a) :
          (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩) ≫
        (ObjectProperty.homMk (joyalToFatUnderSlice Q PushoutCornerShape.{u}
          (pushoutCornerInclusion.{u} ≫ a)) :
            (⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            fatUnderSlice Q PushoutCornerShape.{u}
              (diagramVertexOfMap Q PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a)))) =
      (ObjectProperty.homMk (joyalToFatUnderSlice Q SquareShape.{u} a) :
          (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
            fatUnderSlice Q SquareShape.{u} (diagramVertexOfMap Q SquareShape.{u} a)) ≫
        fatUnderRestrictionMap Q pushoutCornerInclusion.{u} a := by
    apply ObjectProperty.hom_ext
    exact (joyalToFatUnderSlice_naturality_map Q pushoutCornerInclusion.{u} a).symm
  have hcomp_eqv : IsBicategoricalEquivalence
      ((ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u} a) :
          (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩) ≫
        (ObjectProperty.homMk (joyalToFatUnderSlice Q PushoutCornerShape.{u}
          (pushoutCornerInclusion.{u} ≫ a)) :
            (⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            fatUnderSlice Q PushoutCornerShape.{u}
              (diagramVertexOfMap Q PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a)))) := by
    rw [hcomp_eq]
    exact IsBicategoricalEquivalence.comp hPhiSq hfat
  exact IsBicategoricalEquivalence.of_comp_right hPhiPC hcomp_eqv

/-- Any arrow `sq` in `Arr(Q)` whose associated `SquareShape ⟶ Q` diagram is `L(bV)` for a
left adjoint `L ⊣ functorQCatRestriction pushoutCornerInclusion Q` with invertible unit is
`internalHomEdgeEval₀ Q`-coCartesian. -/
theorem arrowDom_isCoCartesian_of_leftAdjoint_unitIso
    (Q : SSet.QCat.{u})
    {L : functorQCat PushoutCornerShape.{u} Q (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) ⟶
      functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction pushoutCornerInclusion.{u} Q))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) ≅
      L ≫ functorQCatRestriction pushoutCornerInclusion.{u} Q)
    (bV : (functorQCat PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj _⦋0⦌)
    (sq : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (hsq : diagramVertexOfMap Q SquareShape.{u}
        (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)) =
      L.hom.app (op ⦋0⦌) bV) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsCoCartesianEdge (internalHomEdgeEval₀ Q.obj) sq := by
  have : SSet.Quasicategory Q.obj := Q.property
  let a : SquareShape.{u} ⟶ Q.obj :=
    DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)
  have : LeftFibration (diagramUnderProjection Q.obj SquareShape.{u} a) :=
    diagramUnderProjection_squareShape_leftFibration Q.obj a
  have : LeftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫ a)) :=
    diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj (pushoutCornerInclusion.{u} ≫ a)
  have : LeftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
    diagramUnderRestriction_pushoutCornerInclusion_leftFibration Q.obj a
  have hDom : SSet.Quasicategory (diagramUnderSlice Q.obj SquareShape.{u} a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj SquareShape.{u} a)
  have hCod : SSet.Quasicategory (diagramUnderSlice Q.obj PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration
      (diagramUnderProjection Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a))
  have hiso : QCatIsofibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
    qcatIsofibration_of_leftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a)
  have heq := diagramUnderRestriction_pushoutCorner_isBicategoricalEquivalence_of_leftAdjoint_unitIso
    Q adj eUnit bV a hsq
  exact DirectRoofCoCartesianLifts.arrowDom_isCoCartesian_of_colimitSquare_equiv sq
    hDom hCod hiso heq

/-- Dual: any arrow `sq` in `Arr(Q)` whose opposite diagram `SquareShape ⟶ Q.op` is `L(bV)` for
a left adjoint `L ⊣ functorQCatRestriction pushoutCornerInclusion (opQCat Q)` with invertible
unit is `internalHomEdgeEval₁ Q`-Cartesian. -/
theorem arrowCod_isCartesian_of_leftAdjoint_unitIso_op
    (Q : SSet.QCat.{u})
    (Qop : SSet.QCat.{u}) (hQop : Qop.obj = Q.obj.op)
    {L : functorQCat PushoutCornerShape.{u} Qop
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Qop) ⟶
      functorQCat SquareShape.{u} Qop (canonicalFunctorQuasicategory SquareShape.{u} Qop)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction pushoutCornerInclusion.{u} Qop))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Qop
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Qop)) ≅
      L ≫ functorQCatRestriction pushoutCornerInclusion.{u} Qop)
    (bV : (functorQCat PushoutCornerShape.{u} Qop
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Qop)).obj _⦋0⦌)
    (sq : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (hsq : diagramVertexOfMap Qop SquareShape.{u}
        (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (DirectRoofCoCartesianLifts.arrowEdgeOp sq)) ≫
          eqToHom hQop.symm) =
      L.hom.app (op ⦋0⦌) bV) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsCartesianEdge (internalHomEdgeEval₁ Q.obj) sq := by
  have : SSet.Quasicategory Q.obj := Q.property
  cases Qop with
  | mk QopObj hQopProp =>
    dsimp only at hQop
    subst hQop
    let a : SquareShape.{u} ⟶ Q.obj.op :=
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (DirectRoofCoCartesianLifts.arrowEdgeOp sq))
    have : LeftFibration (diagramUnderProjection Q.obj.op SquareShape.{u} a) :=
      diagramUnderProjection_squareShape_leftFibration Q.obj.op a
    have : LeftFibration (diagramUnderProjection Q.obj.op PushoutCornerShape.{u}
        (pushoutCornerInclusion.{u} ≫ a)) :=
      diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj.op (pushoutCornerInclusion.{u} ≫ a)
    have : LeftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
      diagramUnderRestriction_pushoutCornerInclusion_leftFibration Q.obj.op a
    have hDom : SSet.Quasicategory (diagramUnderSlice Q.obj.op SquareShape.{u} a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj.op SquareShape.{u} a)
    have hCod : SSet.Quasicategory (diagramUnderSlice Q.obj.op PushoutCornerShape.{u}
        (pushoutCornerInclusion.{u} ≫ a)) :=
      quasicategory_of_leftFibration
        (diagramUnderProjection Q.obj.op PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a))
    have hiso : QCatIsofibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
      qcatIsofibration_of_leftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a)
    have hsq' : diagramVertexOfMap ⟨Q.obj.op, hQopProp⟩ SquareShape.{u} a = L.hom.app (op ⦋0⦌) bV := by
      simpa [a] using hsq
    have heq := diagramUnderRestriction_pushoutCorner_isBicategoricalEquivalence_of_leftAdjoint_unitIso
      ⟨Q.obj.op, hQopProp⟩ adj eUnit bV a hsq'
    exact DirectRoofCoCartesianLifts.arrowCod_isCartesian_of_limitSquare_equiv sq
      hDom hCod hiso heq

end Section3C2

/-! ## Section 4A: Equivalence-Edge Invariance of `fatUnderRestriction` and CoCartesian/Cartesian Lifts -/

section Section4A

open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem

attribute [local instance] SSet.QCat.bicategory
attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem isBicategoricalEquivalence_of_iso_s4 {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

private theorem isBicategoricalEquivalence_eqToHom_s4 {X Y : SSet.QCat.{u}} (h : X = Y) :
    IsBicategoricalEquivalence (eqToHom h) := by
  subst h
  exact isBicategoricalEquivalence_of_iso_s4 (Iso.refl X)

private lemma nerveMap_comp_s4 {C D E : Type u} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    CategoryTheory.nerveMap F ≫ CategoryTheory.nerveMap G =
      CategoryTheory.nerveMap (F ⋙ G) := by
  rfl

private lemma nerveMap_id_s4 (C : Type u) [Category.{0} C] :
    CategoryTheory.nerveMap (𝟭 C) = 𝟙 (CategoryTheory.nerve C) := by
  rfl

/-- Swap automorphism of `EquivalenceInterval` exchanging `zero` and `one`. -/
private def equivIntervalSwapFunctor : EquivalenceInterval.{u} ⥤ EquivalenceInterval.{u} where
  obj
    | .zero => .one
    | .one => .zero
  map _ := PUnit.unit

private def equivIntervalSwapIso :
    (⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩ where
  hom := ObjectProperty.homMk (CategoryTheory.nerveMap equivIntervalSwapFunctor.{u})
  inv := ObjectProperty.homMk (CategoryTheory.nerveMap equivIntervalSwapFunctor.{u})
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change CategoryTheory.nerveMap equivIntervalSwapFunctor.{u} ≫
      CategoryTheory.nerveMap equivIntervalSwapFunctor.{u} = 𝟙 _
    rw [nerveMap_comp_s4]
    have hid : equivIntervalSwapFunctor.{u} ⋙ equivIntervalSwapFunctor.{u} = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun _ _ _ ↦ rfl)
    rw [hid]
    exact nerveMap_id_s4 _
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change CategoryTheory.nerveMap equivIntervalSwapFunctor.{u} ≫
      CategoryTheory.nerveMap equivIntervalSwapFunctor.{u} = 𝟙 _
    rw [nerveMap_comp_s4]
    have hid : equivIntervalSwapFunctor.{u} ⋙ equivIntervalSwapFunctor.{u} = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun _ _ _ ↦ rfl)
    rw [hid]
    exact nerveMap_id_s4 _

private theorem equivalenceIntervalOneInclusion_isBicategoricalEquivalence :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk equivalenceIntervalOneInclusion.{u} :
        (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) := by
  have hcomp :
      (ObjectProperty.homMk equivalenceIntervalZeroInclusion.{u} :
          (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) ≫
        equivIntervalSwapIso.{u}.hom =
      ObjectProperty.homMk equivalenceIntervalOneInclusion.{u} := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ rfl)
    fin_cases k; rfl
  rw [← hcomp]
  exact IsBicategoricalEquivalence.comp
    equivalenceIntervalZeroInclusion_isBicategoricalEquivalence.{u}
    (isBicategoricalEquivalence_of_iso_s4 equivIntervalSwapIso.{u})

private lemma endpointVertex_eq_yonedaEquiv_symm {Q : SSet.{u}} (x : Q _⦋0⦌) :
    endpointVertex Q x = SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  unfold endpointVertex
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i; fin_cases i; rfl
  rw [hconst, op_id]
  exact ConcreteCategory.congr_hom (Q.map_id (op ⦋0⦌)) x

/-- If `α : s₀ ⟶ s₁` is an equivalence edge in `Fun(K, Q)`, then `fatUnderRestriction Q j s₀`
is a bicategorical equivalence if and only if `fatUnderRestriction Q j s₁` is. -/
theorem fatUnderRestriction_isBicategoricalEquivalence_of_edgeIsEquivalence_in_functorQCat
    (Q : SSet.QCat.{u}) {K' K : SSet.{u}} (j : K' ⟶ K)
    (α : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋1⦌)
    (hα : EdgeIsEquivalence (SSet.Edge.mk' α))
    (h0 : IsBicategoricalEquivalence
      (fatUnderRestriction Q j
        ((functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj.δ (1 : Fin 2) α))) :
    IsBicategoricalEquivalence
      (fatUnderRestriction Q j
        ((functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj.δ (0 : Fin 2) α)) := by
  let FK := functorQCat K Q (canonicalFunctorQuasicategory K Q)
  let FK' := functorQCat K' Q (canonicalFunctorQuasicategory K' Q)
  let res : FK ⟶ FK' := functorQCatRestriction j Q
  let s₀ : FK.obj _⦋0⦌ := FK.obj.δ (1 : Fin 2) α
  let s₁ : FK.obj _⦋0⦌ := FK.obj.δ (0 : Fin 2) α
  let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
  obtain ⟨αJ, _, hαJ0, hαJ1⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence (SSet.Edge.mk' α) hα
  have hαJ0' : equivalenceIntervalZeroInclusion.{u} ≫ αJ = endpointVertex FK.obj s₀ := by
    rw [hαJ0, endpointVertex_eq_yonedaEquiv_symm]
  have hαJ1' : equivalenceIntervalOneInclusion.{u} ≫ αJ = endpointVertex FK.obj s₁ := by
    rw [hαJ1, endpointVertex_eq_yonedaEquiv_symm]
  let αJ' : J ⟶ FK'.obj := αJ ≫ res.hom
  have hαJ'0 : equivalenceIntervalZeroInclusion.{u} ≫ αJ' =
      endpointVertex FK'.obj (res.hom.app (op ⦋0⦌) s₀) := by
    dsimp only [αJ']
    rw [← Category.assoc, hαJ0']
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, endpointVertex_eq_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rfl
  have hαJ'1 : equivalenceIntervalOneInclusion.{u} ≫ αJ' =
      endpointVertex FK'.obj (res.hom.app (op ⦋0⦌) s₁) := by
    dsimp only [αJ']
    rw [← Category.assoc, hαJ1']
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, endpointVertex_eq_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rfl
  let cK := constantDiagram K Q (canonicalFunctorQuasicategory K Q)
  let cK' := constantDiagram K' Q (canonicalFunctorQuasicategory K' Q)
  let pK := qcatCocommaFst cK
  let pK' := qcatCocommaFst cK'
  have hpK : QCatIsofibration pK.hom := qcatIsofibration_qcatCocommaFst cK
  have hpK' : QCatIsofibration pK'.hom := qcatIsofibration_qcatCocommaFst cK'
  have : SSet.InnerFibration (pullback.fst αJ pK.hom) :=
    (qcatIsofibration_pullback_fst αJ pK.hom hpK).innerFibration
  have : SSet.InnerFibration (pullback.fst αJ' pK'.hom) :=
    (qcatIsofibration_pullback_fst αJ' pK'.hom hpK').innerFibration
  let EK : SSet.QCat.{u} :=
    ⟨pullback αJ pK.hom, SSet.quasicategory_of_innerFibration (pullback.fst αJ pK.hom)⟩
  let EK' : SSet.QCat.{u} :=
    ⟨pullback αJ' pK'.hom, SSet.quasicategory_of_innerFibration (pullback.fst αJ' pK'.hom)⟩
  let hpbK := IsPullback.of_hasPullback αJ pK.hom
  let hpbK' := IsPullback.of_hasPullback αJ' pK'.hom
  let hpbK0 := IsPullback.of_hasPullback (endpointVertex FK.obj s₀) pK.hom
  let hpbK1 := IsPullback.of_hasPullback (endpointVertex FK.obj s₁) pK.hom
  let hpbK'0 := IsPullback.of_hasPullback (endpointVertex FK'.obj (res.hom.app (op ⦋0⦌) s₀)) pK'.hom
  let hpbK'1 := IsPullback.of_hasPullback (endpointVertex FK'.obj (res.hom.app (op ⦋0⦌) s₁)) pK'.hom
  let iK0 : fatUnderSlice Q K s₀ ⟶ EK :=
    ObjectProperty.homMk (hpbK.lift (pullback.fst _ _ ≫ equivalenceIntervalZeroInclusion.{u})
      (pullback.snd _ _) (by rw [Category.assoc, hαJ0', pullback.condition]))
  let iK1 : fatUnderSlice Q K s₁ ⟶ EK :=
    ObjectProperty.homMk (hpbK.lift (pullback.fst _ _ ≫ equivalenceIntervalOneInclusion.{u})
      (pullback.snd _ _) (by rw [Category.assoc, hαJ1', pullback.condition]))
  let iK'0 : fatUnderSlice Q K' (res.hom.app (op ⦋0⦌) s₀) ⟶ EK' :=
    ObjectProperty.homMk (hpbK'.lift (pullback.fst _ _ ≫ equivalenceIntervalZeroInclusion.{u})
      (pullback.snd _ _) (by rw [Category.assoc, hαJ'0, pullback.condition]))
  let iK'1 : fatUnderSlice Q K' (res.hom.app (op ⦋0⦌) s₁) ⟶ EK' :=
    ObjectProperty.homMk (hpbK'.lift (pullback.fst _ _ ≫ equivalenceIntervalOneInclusion.{u})
      (pullback.snd _ _) (by rw [Category.assoc, hαJ'1, pullback.condition]))
  have hiK0 : IsBicategoricalEquivalence iK0 :=
    isBicategoricalEquivalence_pullback_left_of_isofibration hpbK0 hpbK hpK
      equivalenceIntervalZeroInclusion.{u} hαJ0'
      equivalenceIntervalZeroInclusion_isBicategoricalEquivalence.{u}
  have hiK1 : IsBicategoricalEquivalence iK1 :=
    isBicategoricalEquivalence_pullback_left_of_isofibration hpbK1 hpbK hpK
      equivalenceIntervalOneInclusion.{u} hαJ1'
      equivalenceIntervalOneInclusion_isBicategoricalEquivalence.{u}
  have hiK'0 : IsBicategoricalEquivalence iK'0 :=
    isBicategoricalEquivalence_pullback_left_of_isofibration hpbK'0 hpbK' hpK'
      equivalenceIntervalZeroInclusion.{u} hαJ'0
      equivalenceIntervalZeroInclusion_isBicategoricalEquivalence.{u}
  have hiK'1 : IsBicategoricalEquivalence iK'1 :=
    isBicategoricalEquivalence_pullback_left_of_isofibration hpbK'1 hpbK' hpK'
      equivalenceIntervalOneInclusion.{u} hαJ'1
      equivalenceIntervalOneInclusion_isBicategoricalEquivalence.{u}
  let resE : EK ⟶ EK' :=
    ObjectProperty.homMk (pullback.lift (pullback.fst αJ pK.hom)
      (pullback.snd αJ pK.hom ≫ (qcatCocommaConstantRes Q j).hom)
      (by
        rw [Category.assoc]
        have h1 : (qcatCocommaConstantRes Q j).hom ≫ pK'.hom = pK.hom ≫ res.hom :=
          congrArg (fun f ↦ f.hom) (qcatCocommaConstantRes_comp_fst Q j)
        rw [h1, ← Category.assoc, pullback.condition, Category.assoc]))
  have hsq0 : iK0 ≫ resE = fatUnderRestriction Q j s₀ ≫ iK'0 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (hpbK.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
        (pullback.lift _ _ _ ≫ hpbK'.lift _ _ _) ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, hpbK.lift_fst,
        Category.assoc, hpbK'.lift_fst, pullback.lift_fst_assoc]
    · change (hpbK.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ =
        (pullback.lift _ _ _ ≫ hpbK'.lift _ _ _) ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, hpbK.lift_snd_assoc,
        Category.assoc, hpbK'.lift_snd, pullback.lift_snd]
  have hsq1 : iK1 ≫ resE = fatUnderRestriction Q j s₁ ≫ iK'1 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (hpbK.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
        (pullback.lift _ _ _ ≫ hpbK'.lift _ _ _) ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, hpbK.lift_fst,
        Category.assoc, hpbK'.lift_fst, pullback.lift_fst_assoc]
    · change (hpbK.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ =
        (pullback.lift _ _ _ ≫ hpbK'.lift _ _ _) ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, hpbK.lift_snd_assoc,
        Category.assoc, hpbK'.lift_snd, pullback.lift_snd]
  have hresE : IsBicategoricalEquivalence resE := by
    have hcomp0 : IsBicategoricalEquivalence (iK0 ≫ resE) := by
      rw [hsq0]
      exact IsBicategoricalEquivalence.comp h0 hiK'0
    exact IsBicategoricalEquivalence.of_comp_left hiK0 hcomp0
  have hcomp1 : IsBicategoricalEquivalence (fatUnderRestriction Q j s₁ ≫ iK'1) := by
    rw [← hsq1]
    exact IsBicategoricalEquivalence.comp hiK1 hresE
  exact IsBicategoricalEquivalence.of_comp_right hiK'1 hcomp1

private lemma joyalToFatUnderSlice_naturality_map_s4 (Q : SSet.QCat.{u}) {K' K : SSet.{u}}
    (j : K' ⟶ K) (a : K ⟶ Q.obj) :
    joyalToFatUnderSlice Q K a ≫ (fatUnderRestrictionMap Q j a).hom =
      diagramUnderRestriction j a ≫ joyalToFatUnderSlice Q K' (j ≫ a) := by
  change joyalToFatUnderSlice Q K a ≫
      (fatUnderRestriction Q j (diagramVertexOfMap Q K a)).hom ≫
      (eqToHom (congrArg (fatUnderSlice Q K')
        (functorQCatRestriction_diagramVertexOfMap Q j a))).hom = _
  rw [← Category.assoc]
  exact joyalToFatUnderSlice_naturality Q j a

/-- Any arrow `sq` in `Arr(Q)` whose associated `SquareShape ⟶ Q` diagram is connected by an
equivalence edge `α` in `Fun(SquareShape, Q)` from `L(bV)` for a left adjoint
`L ⊣ functorQCatRestriction pushoutCornerInclusion Q` with invertible unit is
`internalHomEdgeEval₀ Q`-coCartesian. -/
theorem arrowDom_isCoCartesian_of_leftAdjoint_unitIso_equiv
    (Q : SSet.QCat.{u})
    {L : functorQCat PushoutCornerShape.{u} Q (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) ⟶
      functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction pushoutCornerInclusion.{u} Q))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) ≅
      L ≫ functorQCatRestriction pushoutCornerInclusion.{u} Q)
    (bV : (functorQCat PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj _⦋0⦌)
    (sq : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (α : (functorQCat SquareShape.{u} Q
      (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj _⦋1⦌)
    (hα : EdgeIsEquivalence (SSet.Edge.mk' α))
    (hα1 : (functorQCat SquareShape.{u} Q
      (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj.δ (1 : Fin 2) α =
      L.hom.app (op ⦋0⦌) bV)
    (hα0 : (functorQCat SquareShape.{u} Q
      (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj.δ (0 : Fin 2) α =
      diagramVertexOfMap Q SquareShape.{u}
        (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))) :
    IsCoCartesianEdge (internalHomEdgeEval₀ Q.obj) sq := by
  let a : SquareShape.{u} ⟶ Q.obj :=
    DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)
  have : LeftFibration (diagramUnderProjection Q.obj SquareShape.{u} a) :=
    diagramUnderProjection_squareShape_leftFibration Q.obj a
  have : LeftFibration (diagramUnderProjection Q.obj PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫ a)) :=
    diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj (pushoutCornerInclusion.{u} ≫ a)
  have : LeftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
    diagramUnderRestriction_pushoutCornerInclusion_leftFibration Q.obj a
  have hDom : SSet.Quasicategory (diagramUnderSlice Q.obj SquareShape.{u} a) :=
    quasicategory_of_leftFibration (diagramUnderProjection Q.obj SquareShape.{u} a)
  have hCod : SSet.Quasicategory (diagramUnderSlice Q.obj PushoutCornerShape.{u}
      (pushoutCornerInclusion.{u} ≫ a)) :=
    quasicategory_of_leftFibration
      (diagramUnderProjection Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a))
  have hiso : QCatIsofibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
    qcatIsofibration_of_leftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a)
  have hfat0 : IsBicategoricalEquivalence
      (fatUnderRestriction Q pushoutCornerInclusion.{u} (L.hom.app (op ⦋0⦌) bV)) :=
    fatUnderRestriction_isBicategoricalEquivalence_of_leftAdjoint_unitIso Q
      pushoutCornerInclusion.{u} adj eUnit bV
  have hfat1 : IsBicategoricalEquivalence
      (fatUnderRestriction Q pushoutCornerInclusion.{u} (diagramVertexOfMap Q SquareShape.{u} a)) := by
    rw [← hα0]
    exact fatUnderRestriction_isBicategoricalEquivalence_of_edgeIsEquivalence_in_functorQCat Q
      pushoutCornerInclusion.{u} α hα (hα1.symm ▸ hfat0)
  have hfatMap : IsBicategoricalEquivalence
      (fatUnderRestrictionMap Q pushoutCornerInclusion.{u} a) := by
    unfold fatUnderRestrictionMap
    exact IsBicategoricalEquivalence.comp hfat1 (isBicategoricalEquivalence_eqToHom_s4 _)
  have hPhiSq := joyalToFatUnderSlice_square_isBicategoricalEquivalence Q a
  have hPhiPC := joyalToFatUnderSlice_pushoutCorner_isBicategoricalEquivalence Q
    (pushoutCornerInclusion.{u} ≫ a)
  have hcomp_eq :
      (ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u} a) :
          (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩) ≫
        (ObjectProperty.homMk (joyalToFatUnderSlice Q PushoutCornerShape.{u}
          (pushoutCornerInclusion.{u} ≫ a)) :
            (⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            fatUnderSlice Q PushoutCornerShape.{u}
              (diagramVertexOfMap Q PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a))) =
      (ObjectProperty.homMk (joyalToFatUnderSlice Q SquareShape.{u} a) :
          (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
            fatUnderSlice Q SquareShape.{u} (diagramVertexOfMap Q SquareShape.{u} a)) ≫
        fatUnderRestrictionMap Q pushoutCornerInclusion.{u} a := by
    apply ObjectProperty.hom_ext
    exact (joyalToFatUnderSlice_naturality_map_s4 Q pushoutCornerInclusion.{u} a).symm
  have hcomp_eqv : IsBicategoricalEquivalence
      ((ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u} a) :
          (⟨diagramUnderSlice Q.obj SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩) ≫
        (ObjectProperty.homMk (joyalToFatUnderSlice Q PushoutCornerShape.{u}
          (pushoutCornerInclusion.{u} ≫ a)) :
            (⟨diagramUnderSlice Q.obj PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            fatUnderSlice Q PushoutCornerShape.{u}
              (diagramVertexOfMap Q PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a)))) := by
    rw [hcomp_eq]
    exact IsBicategoricalEquivalence.comp hPhiSq hfatMap
  have heq := IsBicategoricalEquivalence.of_comp_right hPhiPC hcomp_eqv
  exact DirectRoofCoCartesianLifts.arrowDom_isCoCartesian_of_colimitSquare_equiv sq
    hDom hCod hiso heq

/-- Dual: any arrow `sq` in `Arr(Q)` whose opposite diagram `SquareShape ⟶ Q.op` is connected by
an equivalence edge `α` in `Fun(SquareShape, Qop)` from `L(bV)` for a left adjoint
`L ⊣ functorQCatRestriction pushoutCornerInclusion Qop` with invertible unit is
`internalHomEdgeEval₁ Q`-Cartesian. -/
theorem arrowCod_isCartesian_of_leftAdjoint_unitIso_op_equiv
    (Q : SSet.QCat.{u})
    (Qop : SSet.QCat.{u}) (hQop : Qop.obj = Q.obj.op)
    {L : functorQCat PushoutCornerShape.{u} Qop
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Qop) ⟶
      functorQCat SquareShape.{u} Qop (canonicalFunctorQuasicategory SquareShape.{u} Qop)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction pushoutCornerInclusion.{u} Qop))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Qop
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Qop)) ≅
      L ≫ functorQCatRestriction pushoutCornerInclusion.{u} Qop)
    (bV : (functorQCat PushoutCornerShape.{u} Qop
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Qop)).obj _⦋0⦌)
    (sq : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (α : (functorQCat SquareShape.{u} Qop
      (canonicalFunctorQuasicategory SquareShape.{u} Qop)).obj _⦋1⦌)
    (hα : EdgeIsEquivalence (SSet.Edge.mk' α))
    (hα1 : (functorQCat SquareShape.{u} Qop
      (canonicalFunctorQuasicategory SquareShape.{u} Qop)).obj.δ (1 : Fin 2) α =
      L.hom.app (op ⦋0⦌) bV)
    (hα0 : (functorQCat SquareShape.{u} Qop
      (canonicalFunctorQuasicategory SquareShape.{u} Qop)).obj.δ (0 : Fin 2) α =
      diagramVertexOfMap Qop SquareShape.{u}
        (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (DirectRoofCoCartesianLifts.arrowEdgeOp sq)) ≫
          eqToHom hQop.symm)) :
    IsCartesianEdge (internalHomEdgeEval₁ Q.obj) sq := by
  cases Qop with
  | mk QopObj hQopProp =>
    dsimp only at hQop
    subst hQop
    let a : SquareShape.{u} ⟶ Q.obj.op :=
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (DirectRoofCoCartesianLifts.arrowEdgeOp sq))
    have : LeftFibration (diagramUnderProjection Q.obj.op SquareShape.{u} a) :=
      diagramUnderProjection_squareShape_leftFibration Q.obj.op a
    have : LeftFibration (diagramUnderProjection Q.obj.op PushoutCornerShape.{u}
        (pushoutCornerInclusion.{u} ≫ a)) :=
      diagramUnderProjection_pushoutCornerShape_leftFibration Q.obj.op (pushoutCornerInclusion.{u} ≫ a)
    have : LeftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
      diagramUnderRestriction_pushoutCornerInclusion_leftFibration Q.obj.op a
    have hDom : SSet.Quasicategory (diagramUnderSlice Q.obj.op SquareShape.{u} a) :=
      quasicategory_of_leftFibration (diagramUnderProjection Q.obj.op SquareShape.{u} a)
    have hCod : SSet.Quasicategory (diagramUnderSlice Q.obj.op PushoutCornerShape.{u}
        (pushoutCornerInclusion.{u} ≫ a)) :=
      quasicategory_of_leftFibration
        (diagramUnderProjection Q.obj.op PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a))
    have hiso : QCatIsofibration (diagramUnderRestriction pushoutCornerInclusion.{u} a) :=
      qcatIsofibration_of_leftFibration (diagramUnderRestriction pushoutCornerInclusion.{u} a)
    have hα0' : (functorQCat SquareShape.{u} ⟨Q.obj.op, hQopProp⟩
        (canonicalFunctorQuasicategory SquareShape.{u} ⟨Q.obj.op, hQopProp⟩)).obj.δ (0 : Fin 2) α =
        diagramVertexOfMap ⟨Q.obj.op, hQopProp⟩ SquareShape.{u} a := by
      simpa [a] using hα0
    have hfat0 : IsBicategoricalEquivalence
        (fatUnderRestriction ⟨Q.obj.op, hQopProp⟩ pushoutCornerInclusion.{u} (L.hom.app (op ⦋0⦌) bV)) :=
      fatUnderRestriction_isBicategoricalEquivalence_of_leftAdjoint_unitIso ⟨Q.obj.op, hQopProp⟩
        pushoutCornerInclusion.{u} adj eUnit bV
    have hfat1 : IsBicategoricalEquivalence
        (fatUnderRestriction ⟨Q.obj.op, hQopProp⟩ pushoutCornerInclusion.{u}
          (diagramVertexOfMap ⟨Q.obj.op, hQopProp⟩ SquareShape.{u} a)) := by
      rw [← hα0']
      exact fatUnderRestriction_isBicategoricalEquivalence_of_edgeIsEquivalence_in_functorQCat
        ⟨Q.obj.op, hQopProp⟩ pushoutCornerInclusion.{u} α hα (hα1.symm ▸ hfat0)
    have hfatMap : IsBicategoricalEquivalence
        (fatUnderRestrictionMap ⟨Q.obj.op, hQopProp⟩ pushoutCornerInclusion.{u} a) := by
      unfold fatUnderRestrictionMap
      exact IsBicategoricalEquivalence.comp hfat1 (isBicategoricalEquivalence_eqToHom_s4 _)
    have hPhiSq := joyalToFatUnderSlice_square_isBicategoricalEquivalence ⟨Q.obj.op, hQopProp⟩ a
    have hPhiPC := joyalToFatUnderSlice_pushoutCorner_isBicategoricalEquivalence ⟨Q.obj.op, hQopProp⟩
      (pushoutCornerInclusion.{u} ≫ a)
    have hcomp_eq :
        (ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u} a) :
            (⟨diagramUnderSlice Q.obj.op SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨diagramUnderSlice Q.obj.op PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
                inferInstance⟩) ≫
          (ObjectProperty.homMk (joyalToFatUnderSlice ⟨Q.obj.op, hQopProp⟩ PushoutCornerShape.{u}
            (pushoutCornerInclusion.{u} ≫ a)) :
              (⟨diagramUnderSlice Q.obj.op PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
                inferInstance⟩ : SSet.QCat.{u}) ⟶
              fatUnderSlice ⟨Q.obj.op, hQopProp⟩ PushoutCornerShape.{u}
                (diagramVertexOfMap ⟨Q.obj.op, hQopProp⟩ PushoutCornerShape.{u}
                  (pushoutCornerInclusion.{u} ≫ a))) =
        (ObjectProperty.homMk (joyalToFatUnderSlice ⟨Q.obj.op, hQopProp⟩ SquareShape.{u} a) :
            (⟨diagramUnderSlice Q.obj.op SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
              fatUnderSlice ⟨Q.obj.op, hQopProp⟩ SquareShape.{u}
                (diagramVertexOfMap ⟨Q.obj.op, hQopProp⟩ SquareShape.{u} a)) ≫
          fatUnderRestrictionMap ⟨Q.obj.op, hQopProp⟩ pushoutCornerInclusion.{u} a := by
      apply ObjectProperty.hom_ext
      exact (joyalToFatUnderSlice_naturality_map_s4 ⟨Q.obj.op, hQopProp⟩ pushoutCornerInclusion.{u} a).symm
    have hcomp_eqv : IsBicategoricalEquivalence
        ((ObjectProperty.homMk (diagramUnderRestriction pushoutCornerInclusion.{u} a) :
            (⟨diagramUnderSlice Q.obj.op SquareShape.{u} a, inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨diagramUnderSlice Q.obj.op PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
                inferInstance⟩) ≫
          (ObjectProperty.homMk (joyalToFatUnderSlice ⟨Q.obj.op, hQopProp⟩ PushoutCornerShape.{u}
            (pushoutCornerInclusion.{u} ≫ a)) :
              (⟨diagramUnderSlice Q.obj.op PushoutCornerShape.{u} (pushoutCornerInclusion.{u} ≫ a),
                inferInstance⟩ : SSet.QCat.{u}) ⟶
              fatUnderSlice ⟨Q.obj.op, hQopProp⟩ PushoutCornerShape.{u}
                (diagramVertexOfMap ⟨Q.obj.op, hQopProp⟩ PushoutCornerShape.{u}
                  (pushoutCornerInclusion.{u} ≫ a)))) := by
      rw [hcomp_eq]
      exact IsBicategoricalEquivalence.comp hPhiSq hfatMap
    have heq := IsBicategoricalEquivalence.of_comp_right hPhiPC hcomp_eqv
    exact DirectRoofCoCartesianLifts.arrowCod_isCartesian_of_limitSquare_equiv sq
      hDom hCod hiso heq

end Section4A


/-! ## Section 4B: Level-0 Under-Slice CoCartesian Lift Closure (`directDG_hcoCart_under0_of_strict`) -/

section Section4B

open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem

attribute [local instance] SSet.QCat.bicategory
attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

noncomputable def stdDelta0IsoUnit_s4 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

lemma unitHomEquiv_eq_yonedaEquiv {X : SSet.{u}} (f : 𝟙_ SSet.{u} ⟶ X) :
    SSet.unitHomEquiv X f = SSet.yonedaEquiv (stdDelta0IsoUnit_s4.{u}.hom ≫ f) := by
  change f.app (op ⦋0⦌) _ = f.app (op ⦋0⦌) _
  congr 1

lemma yonedaEquiv_symm_eq_stdDelta0_comp_unitHomEquiv_symm {X : SSet.{u}} (v : X _⦋0⦌) :
    SSet.yonedaEquiv.symm v = stdDelta0IsoUnit_s4.{u}.hom ≫ (SSet.unitHomEquiv X).symm v := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← unitHomEquiv_eq_yonedaEquiv, Equiv.apply_symm_apply]

/-- Strict QCat isomorphism induces a bicategorical adjunction `e.hom ⊣ e.inv`. -/
def qcatIsoAdjunction {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    Bicategory.Adjunction e.hom e.inv :=
  bicategoricalEquivalenceAdjunction
    (Bicategory.Equivalence.mkOfAdjointifyCounit
      (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id))

/-- Functor `BaseSquareIndex ⥤ BaseSquareIndex` transposing `(a, b) ↦ (b, a)`. -/
def baseSquareTransposeFunctor : BaseSquareIndex ⥤ BaseSquareIndex where
  obj p := (p.2, p.1)
  map {p q} h := homOfLE ⟨(leOfHom h).2, (leOfHom h).1⟩

def squareTransposeFunctor : SquareIndex.{u} ⥤ SquareIndex.{u} :=
  ULift.downFunctor ⋙ baseSquareTransposeFunctor ⋙ ULift.upFunctor

def squareTransposeIso : SquareShape.{u} ≅ SquareShape.{u} where
  hom := CategoryTheory.nerveMap squareTransposeFunctor.{u}
  inv := CategoryTheory.nerveMap squareTransposeFunctor.{u}
  hom_inv_id := by
    rw [nerveMap_comp_s4]
    have hid : squareTransposeFunctor.{u} ⋙ squareTransposeFunctor.{u} = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [hid]; exact nerveMap_id_s4 _
  inv_hom_id := by
    rw [nerveMap_comp_s4]
    have hid : squareTransposeFunctor.{u} ⋙ squareTransposeFunctor.{u} = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [hid]; exact nerveMap_id_s4 _

lemma walkingSpan_hom_subsingleton {x y : Limits.WalkingSpan}
    (f g : Limits.WidePushoutShape.Hom x y) : f = g := by
  cases f <;> cases g <;> rfl

lemma pushoutCornerIndex_hom_subsingleton {x y : PushoutCornerIndex.{u}}
    (f g : x ⟶ y) : f = g :=
  walkingSpan_hom_subsingleton f g

/-- Swap functor `WalkingSpan ⥤ WalkingSpan` exchanging `left` and `right`. -/
def basePushoutCornerSwapObj : Limits.WalkingSpan → Limits.WalkingSpan
  | .none => .none
  | .some .left => .some .right
  | .some .right => .some .left

def basePushoutCornerSwapMap :
    ∀ {x y : Limits.WalkingSpan}, (x ⟶ y) →
      (basePushoutCornerSwapObj x ⟶ basePushoutCornerSwapObj y)
  | _, _, Limits.WidePushoutShape.Hom.id _ => Limits.WidePushoutShape.Hom.id _
  | _, _, Limits.WidePushoutShape.Hom.init Limits.WalkingPair.left =>
      Limits.WidePushoutShape.Hom.init Limits.WalkingPair.right
  | _, _, Limits.WidePushoutShape.Hom.init Limits.WalkingPair.right =>
      Limits.WidePushoutShape.Hom.init Limits.WalkingPair.left

def basePushoutCornerSwapFunctor : Limits.WalkingSpan ⥤ Limits.WalkingSpan where
  obj := basePushoutCornerSwapObj
  map := basePushoutCornerSwapMap
  map_id _ := rfl
  map_comp _ _ := walkingSpan_hom_subsingleton _ _

def pushoutCornerSwapFunctor : PushoutCornerIndex.{u} ⥤ PushoutCornerIndex.{u} :=
  ULift.downFunctor ⋙ basePushoutCornerSwapFunctor ⋙ ULift.upFunctor

def pushoutCornerSwapIso : PushoutCornerShape.{u} ≅ PushoutCornerShape.{u} where
  hom := CategoryTheory.nerveMap pushoutCornerSwapFunctor.{u}
  inv := CategoryTheory.nerveMap pushoutCornerSwapFunctor.{u}
  hom_inv_id := by
    rw [nerveMap_comp_s4]
    have hid : pushoutCornerSwapFunctor.{u} ⋙ pushoutCornerSwapFunctor.{u} = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
      rcases x with ⟨x⟩; cases x with | none => rfl | some p => cases p <;> rfl
    rw [hid]; exact nerveMap_id_s4 _
  inv_hom_id := by
    rw [nerveMap_comp_s4]
    have hid : pushoutCornerSwapFunctor.{u} ⋙ pushoutCornerSwapFunctor.{u} = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
      rcases x with ⟨x⟩; cases x with | none => rfl | some p => cases p <;> rfl
    rw [hid]; exact nerveMap_id_s4 _

lemma pushoutCornerSwap_comp_inclusion :
    pushoutCornerSwapIso.{u}.hom ≫ pushoutCornerInclusion.{u} =
      pushoutCornerInclusion.{u} ≫ squareTransposeIso.{u}.hom := by
  dsimp only [pushoutCornerSwapIso, squareTransposeIso, pushoutCornerInclusion]
  rw [nerveMap_comp_s4, nerveMap_comp_s4]
  congr 1
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rcases x with ⟨x⟩
  cases x with
  | none => rfl
  | some p => cases p <;> rfl

/-- Inclusion of the bottom-horizontal edge `(0, 1) → (1, 1)` into `SquareShape.{u}`. -/
def squareBottomHorizInclusion : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (C := SquareIndex.{u})
      (show (ULift.up ((0 : Fin 2), (1 : Fin 2)) : SquareIndex.{u}) ⟶
          ULift.up ((1 : Fin 2), (1 : Fin 2)) from
        homOfLE (show ((0 : Fin 2), (1 : Fin 2)) ≤ ((1 : Fin 2), (1 : Fin 2)) by decide)))

/-- Inclusion of the right-vertical edge `(1, 0) → (1, 1)` into `SquareShape.{u}`. -/
def squareRightVertInclusion_s4 : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (C := SquareIndex.{u})
      (show (ULift.up ((1 : Fin 2), (0 : Fin 2)) : SquareIndex.{u}) ⟶
          ULift.up ((1 : Fin 2), (1 : Fin 2)) from
        homOfLE (show ((1 : Fin 2), (0 : Fin 2)) ≤ ((1 : Fin 2), (1 : Fin 2)) by decide)))

lemma squareBottomHoriz_comp_transpose :
    squareBottomHorizInclusion.{u} ≫ squareTransposeIso.{u}.hom =
      squareRightVertInclusion_s4.{u} := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, squareBottomHorizInclusion, squareRightVertInclusion_s4,
    Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

lemma functorQCatRestriction_comp_s4 {K₁ K₂ K₃ : SSet.{u}} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃)
    (Q : SSet.QCat.{u}) :
    functorQCatRestriction g Q ≫ functorQCatRestriction f Q =
      functorQCatRestriction (f ≫ g) Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (MonoidalClosed.pre g).app Q.obj ≫ (MonoidalClosed.pre f).app Q.obj =
    (MonoidalClosed.pre (f ≫ g)).app Q.obj
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app,
    ← Category.id_comp ((MonoidalClosed.pre g).app Q.obj),
    MonoidalClosed.uncurry_pre_app,
    ← Category.id_comp ((MonoidalClosed.pre (f ≫ g)).app Q.obj),
    MonoidalClosed.uncurry_pre_app, ← Category.assoc]
  simp [Category.assoc]

lemma functorQCatRestriction_id_s4 (K : SSet.{u}) (Q : SSet.QCat.{u}) :
    functorQCatRestriction (𝟙 K) Q =
      𝟙 (functorQCat K Q (canonicalFunctorQuasicategory K Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact congrArg (fun F ↦ F.app Q.obj) (MonoidalClosed.pre_id K)

/-- Induced QCat isomorphism on `functorQCat` from an isomorphism of shapes. -/
def functorQCatRestrictionIso {K₁ K₂ : SSet.{u}} (e : K₁ ≅ K₂) (Q : SSet.QCat.{u}) :
    functorQCat K₂ Q (canonicalFunctorQuasicategory K₂ Q) ≅
      functorQCat K₁ Q (canonicalFunctorQuasicategory K₁ Q) where
  hom := functorQCatRestriction e.hom Q
  inv := functorQCatRestriction e.inv Q
  hom_inv_id := by
    rw [functorQCatRestriction_comp_s4, e.inv_hom_id, functorQCatRestriction_id_s4]
  inv_hom_id := by
    rw [functorQCatRestriction_comp_s4, e.hom_inv_id, functorQCatRestriction_id_s4]

/-- Helper: `Q.δ k (yonedaEquiv f) = yonedaEquiv (stdSimplex.δ k ≫ f)`. -/
lemma delta_yonedaEquiv_s4 {Q : SSet.{u}} {n : ℕ} (k : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    Q.δ k (SSet.yonedaEquiv f) = SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ f) := by
  have h := NatTrans.naturality_apply f (SimplexCategory.δ k).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  change Q.map (SimplexCategory.δ k).op (f.app (op ⦋n + 1⦌) _) =
    f.app (op ⦋n⦌) ((SSet.stdSimplex.δ k).app (op ⦋n⦌) _)
  exact h.symm

lemma edgeIsEquivalence_of_edge_eq_s4 {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} (e₁ : SSet.Edge x₁ y₁) (e₂ : SSet.Edge x₂ y₂)
    (h : e₁.edge = e₂.edge) (he₂ : EdgeIsEquivalence e₂) : EdgeIsEquivalence e₁ := by
  have hx : x₁ = x₂ := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hy : y₁ = y₂ := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst hx; subst hy
  exact (SSet.Edge.ext h).symm ▸ he₂

/-- Extract an equivalence edge in `Y.obj` from a 2-isomorphism `e : f ≅ g` in `SSet.QCat`
evaluated at a vertex `x : X.obj _⦋0⦌`. -/
lemma twoIso_eval_equivEdge {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (e : f ≅ g) (x : X.obj _⦋0⦌) :
    ∃ α : Y.obj _⦋1⦌,
      Y.obj.δ (1 : Fin 2) α = f.hom.app (op ⦋0⦌) x ∧
      Y.obj.δ (0 : Fin 2) α = g.hom.app (op ⦋0⦌) x ∧
      EdgeIsEquivalence (SSet.Edge.mk' α) := by
  have : SSet.Quasicategory ((ihom X.obj).obj Y.obj) :=
    @quasicategory_ihom X.obj Y.obj Y.property
  obtain ⟨η, hη⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj ((ihom X.obj).obj Y.obj))
    (CategoryTheory.CatEnrichedOrdinary.Hom.base e.hom)
  let η' : SSet.Edge (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.ofTruncated η
  have hη_eq : EdgeIsEquivalence η' := by
    show IsIso (edgeHomotopyClass η')
    have h1 : edgeHomotopyClass η' = CategoryTheory.CatEnrichedOrdinary.Hom.base e.hom := hη
    rw [h1]
    refine ⟨⟨CategoryTheory.CatEnrichedOrdinary.Hom.base e.inv, ?_, ?_⟩⟩
    · exact congrArg CategoryTheory.CatEnrichedOrdinary.Hom.base e.hom_inv_id
    · exact congrArg CategoryTheory.CatEnrichedOrdinary.Hom.base e.inv_hom_id
  let ev : ((ihom X.obj).obj Y.obj) ⟶ Y.obj :=
    (MonoidalClosed.pre (stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.yonedaEquiv.symm x)).app Y.obj ≫
      (MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj Y.obj)).inv ≫
      (ihom.ev (𝟙_ SSet.{u})).app Y.obj
  let α : Y.obj _⦋1⦌ := ev.app (op ⦋1⦌) η'.edge
  have hev_eval : ∀ (h : X ⟶ Y),
      ev.app (op ⦋0⦌) (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' h.hom)) =
        h.hom.app (op ⦋0⦌) x := by
    intro h
    have h1 : SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj)
        (MonoidalClosed.curry' h.hom)) ≫ ev = SSet.yonedaEquiv.symm x ≫ h.hom := by
      dsimp only [ev]
      have hy : SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj)
          (MonoidalClosed.curry' h.hom)) =
          stdDelta0IsoUnit_s4.{u}.hom ≫ MonoidalClosed.curry' h.hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hy, Category.assoc, ← Category.assoc (MonoidalClosed.curry' h.hom)]
      have hmid : (MonoidalClosed.curry' h.hom ≫
          (MonoidalClosed.pre (stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.yonedaEquiv.symm x)).app Y.obj) ≫
          (MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj Y.obj)).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app Y.obj =
          stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.yonedaEquiv.symm x ≫ h.hom := by
        have hstep : (MonoidalClosed.curry' h.hom ≫
            (MonoidalClosed.pre (stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.yonedaEquiv.symm x)).app Y.obj) ≫
            (MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj Y.obj)).inv ≫
            (ihom.ev (𝟙_ SSet.{u})).app Y.obj =
            (MonoidalCategory.leftUnitor (𝟙_ SSet.{u})).inv ≫
            MonoidalClosed.uncurry (MonoidalClosed.curry' h.hom ≫
              (MonoidalClosed.pre (stdDelta0IsoUnit_s4.{u}.inv ≫
                SSet.yonedaEquiv.symm x)).app Y.obj) := by
          rw [MonoidalClosed.uncurry_eq]
          simp [Category.assoc]
        rw [hstep, MonoidalClosed.uncurry_pre_app]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
        simp
      rw [hmid, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at h2
    exact h2
  refine ⟨α, ?_, ?_, ?_⟩
  · have hnat := NatTrans.naturality_apply ev (SimplexCategory.δ (1 : Fin 2)).op η'.edge
    change Y.obj.map (SimplexCategory.δ (1 : Fin 2)).op (ev.app (op ⦋1⦌) η'.edge) = _
    rw [← hnat]
    change ev.app (op ⦋0⦌) (((ihom X.obj).obj Y.obj).δ (1 : Fin 2) η'.edge) = _
    rw [η'.src_eq]
    exact hev_eval f
  · have hnat := NatTrans.naturality_apply ev (SimplexCategory.δ (0 : Fin 2)).op η'.edge
    change Y.obj.map (SimplexCategory.δ (0 : Fin 2)).op (ev.app (op ⦋1⦌) η'.edge) = _
    rw [← hnat]
    change ev.app (op ⦋0⦌) (((ihom X.obj).obj Y.obj).δ (0 : Fin 2) η'.edge) = _
    rw [η'.tgt_eq]
    exact hev_eval g
  · exact edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' α)
      (η'.map ev) rfl (hη_eq.map ev)

/-- Helper: lift an equivalence edge along a `QCatIsofibration` starting at a given vertex. -/
lemma qcatIsofibration_lift_equivEdge {E B : SSet.{u}}
    [SSet.Quasicategory E] [SSet.Quasicategory B]
    {p : E ⟶ B} (hp : QCatIsofibration p)
    (v₀ : E _⦋0⦌) (eB : B _⦋1⦌) (heB : EdgeIsEquivalence (SSet.Edge.mk' eB))
    (hsrc : p.app (op ⦋0⦌) v₀ = B.δ (1 : Fin 2) eB) :
    ∃ α : E _⦋1⦌,
      E.δ (1 : Fin 2) α = v₀ ∧
      p.app (op ⦋1⦌) α = eB ∧
      EdgeIsEquivalence (SSet.Edge.mk' α) := by
  obtain ⟨JB, hJB_incl, hJB0, _⟩ :=
    equivalenceIntervalExtension_of_edgeIsEquivalence (SSet.Edge.mk' eB) heB
  have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p := hp.liftEquivInterval
  have hsq : CommSq (SSet.yonedaEquiv.symm v₀) equivalenceIntervalZeroInclusion.{u} p JB := by
    refine ⟨?_⟩
    rw [hJB0, ← hsrc]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let JE : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E := hsq.lift
  have hJE0 : equivalenceIntervalZeroInclusion.{u} ≫ JE = SSet.yonedaEquiv.symm v₀ := hsq.fac_left
  have hJEp : JE ≫ p = JB := hsq.fac_right
  let α : E _⦋1⦌ := SSet.yonedaEquiv (equivalenceIntervalInclusion.{u} ≫ JE)
  refine ⟨α, ?_, ?_, ?_⟩
  · have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u} =
        equivalenceIntervalZeroInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ rfl)
      fin_cases i; rfl
    rw [delta_yonedaEquiv_s4, ← Category.assoc, hδ1, hJE0, Equiv.apply_symm_apply]
  · have h1 := SSet.yonedaEquiv_comp (equivalenceIntervalInclusion.{u} ≫ JE) p
    rw [Category.assoc, hJEp, hJB_incl, Equiv.apply_symm_apply] at h1
    exact h1.symm
  · have hJeq : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})) :=
      equivalenceIntervalRestriction_isEquivalence (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u}))
    refine edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' α)
      ((SSet.Edge.mk' (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})).map JE) ?_ (hJeq.map JE)
    change α = JE.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u})
    rw [← SSet.yonedaEquiv_comp]

lemma stdSimplex_hom_eq_of_objEquiv {m n : SimplexCategory}
    {f g : (SSet.stdSimplex.{u}.obj m) ⟶ (SSet.stdSimplex.{u}.obj n)}
    (h : ∀ i : Fin (m.len + 1),
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom i =
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom i) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (h i)

/-- If `γ` is an equivalence edge in `Arr(Q) = (ihom Δ[1]).obj Q`, then its source arrow
`δ 1 γ` is an equivalence in `Q` iff its target arrow `δ 0 γ` is an equivalence in `Q`. -/
lemma arrowEquiv_tgt_iff_src {Q : SSet.{u}} [SSet.Quasicategory Q]
    (γ : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋1⦌)
    (hγ : EdgeIsEquivalence (SSet.Edge.mk' γ)) :
    EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 2) γ))))) ↔
    EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 2) γ))))) := by
  let F : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Q :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm γ)
  let σL : Q _⦋2⦌ := SSet.yonedaEquiv (DirectRoofCoCartesianLifts.prodDelta1LowerTriangle.{u} ≫ F)
  let σU : Q _⦋2⦌ := SSet.yonedaEquiv (DirectRoofCoCartesianLifts.prodDelta1UpperTriangle.{u} ≫ F)
  let w₀ := SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
    (((ihom (Δ[1] : SSet.{u})).obj Q).δ (1 : Fin 2) γ)))
  let w₁ := SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
    (((ihom (Δ[1] : SSet.{u})).obj Q).δ (0 : Fin 2) γ)))
  let e₀ := (internalHomEdgeEval₀ Q).app (op ⦋1⦌) γ
  let e₁ := (internalHomEdgeEval₁ Q).app (op ⦋1⦌) γ
  have he₀ : EdgeIsEquivalence (SSet.Edge.mk' e₀) :=
    edgeIsEquivalence_of_edge_eq_s4 _ ((SSet.Edge.mk' γ).map (internalHomEdgeEval₀ Q)) rfl
      (hγ.map (internalHomEdgeEval₀ Q))
  have he₁ : EdgeIsEquivalence (SSet.Edge.mk' e₁) :=
    edgeIsEquivalence_of_edge_eq_s4 _ ((SSet.Edge.mk' γ).map (internalHomEdgeEval₁ Q)) rfl
      (hγ.map (internalHomEdgeEval₁ Q))
  have hface_w : ∀ (k : Fin 2),
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ k) ≫ F) =
      SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q).δ k γ))) := by
    intro k
    apply congrArg SSet.yonedaEquiv
    have hδ : (SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj Q).δ k γ) =
        stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm γ := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply, unitHomEquiv_eq_yonedaEquiv, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, ← delta_yonedaEquiv_s4, Equiv.apply_symm_apply]
    rw [hδ]
    unfold MonoidalClosed.uncurry' F
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm γ))
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases k <;> fin_cases i <;> rfl
  have hface_e1 :
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (0 : Fin 2))
          (𝟙 (Δ[1] : SSet.{u})) ≫ F) = e₁ := by
    have he1_eq : e₁ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm γ ≫ internalHomEdgeEval₁ Q) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [he1_eq]
    apply congrArg SSet.yonedaEquiv
    dsimp only [F, internalHomEdgeEval₁, internalHomEvaluationAtVertex]
    rw [MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app Q)
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · simp [Category.assoc]
  have hface_e0 :
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (𝟙 (Δ[1] : SSet.{u})) ≫ F) = e₀ := by
    have he0_eq : e₀ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm γ ≫ internalHomEdgeEval₀ Q) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [he0_eq]
    apply congrArg SSet.yonedaEquiv
    dsimp only [F, internalHomEdgeEval₀, internalHomEvaluationAtVertex]
    rw [MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app Q)
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · simp [Category.assoc]
  have hσL2 : Q.δ (2 : Fin 3) σL = w₀ := by
    dsimp only [σL, w₀]
    rw [delta_yonedaEquiv_s4, ← Category.assoc, ← hface_w 1]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
  have hσL0 : Q.δ (0 : Fin 3) σL = e₁ := by
    dsimp only [σL]
    rw [delta_yonedaEquiv_s4, ← Category.assoc, ← hface_e1]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
  have hσU2 : Q.δ (2 : Fin 3) σU = e₀ := by
    dsimp only [σU]
    rw [delta_yonedaEquiv_s4, ← Category.assoc, ← hface_e0]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
  have hσU0 : Q.δ (0 : Fin 3) σU = w₁ := by
    dsimp only [σU, w₁]
    rw [delta_yonedaEquiv_s4, ← Category.assoc, ← hface_w 0]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
  have hσ_diag : Q.δ (1 : Fin 3) σL = Q.δ (1 : Fin 3) σU := by
    dsimp only [σL, σU]
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, ← Category.assoc, ← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
  -- Use 2-of-3 on `σL` and `σU` in `ho(Q)`.
  let x₀ := Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σL)
  let x₁L := Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σL)
  let x₂ := Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σL)
  have hL_10 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σL) = x₁L := by
    change Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σL) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σL)
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 3; apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i; rfl
  have hL_11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σL) = x₀ := by
    change Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σL) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σL)
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 3; apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i; rfl
  have hL_01 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σL) = x₂ := by
    change Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σL) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σL)
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 3
  let eL2 : SSet.Edge x₀ x₁L := SSet.Edge.mk (Q.δ (2 : Fin 3) σL) rfl rfl
  let eL0 : SSet.Edge x₁L x₂ := SSet.Edge.mk (Q.δ (0 : Fin 3) σL) hL_10 rfl
  let eL1 : SSet.Edge x₀ x₂ := SSet.Edge.mk (Q.δ (1 : Fin 3) σL) hL_11 hL_01
  let hcompL : SSet.Edge.CompStruct eL2 eL0 eL1 := ⟨σL, rfl, rfl, rfl⟩
  let x₀U := Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σU)
  let x₁U := Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σU)
  let x₂U := Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σU)
  have hU_10 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σU) = x₁U := by
    change Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σU) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σU)
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 3; apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i; rfl
  have hU_11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σU) = x₀U := by
    change Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σU) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σU)
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 3; apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i; rfl
  have hU_01 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σU) = x₂U := by
    change Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σU) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σU)
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, delta_yonedaEquiv_s4,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 3
  let eU2 : SSet.Edge x₀U x₁U := SSet.Edge.mk (Q.δ (2 : Fin 3) σU) rfl rfl
  let eU0 : SSet.Edge x₁U x₂U := SSet.Edge.mk (Q.δ (0 : Fin 3) σU) hU_10 rfl
  let eU1 : SSet.Edge x₀U x₂U := SSet.Edge.mk (Q.δ (1 : Fin 3) σU) hU_11 hU_01
  let hcompU : SSet.Edge.CompStruct eU2 eU0 eU1 := ⟨σU, rfl, rfl, rfl⟩
  have heqL : edgeHomotopyClass eL2 ≫ edgeHomotopyClass eL0 = edgeHomotopyClass eL1 :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcompL.toTruncated
  have heqU : edgeHomotopyClass eU2 ≫ edgeHomotopyClass eU0 = edgeHomotopyClass eU1 :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcompU.toTruncated
  have he₁' : IsIso (edgeHomotopyClass eL0) :=
    edgeIsEquivalence_of_edge_eq_s4 eL0 (SSet.Edge.mk' e₁) hσL0 he₁
  have he₀' : IsIso (edgeHomotopyClass eU2) :=
    edgeIsEquivalence_of_edge_eq_s4 eU2 (SSet.Edge.mk' e₀) hσU2 he₀
  constructor
  · intro hw₀
    have hw₀' : IsIso (edgeHomotopyClass eL2) :=
      edgeIsEquivalence_of_edge_eq_s4 eL2 (SSet.Edge.mk' w₀) hσL2 hw₀
    have hdL : EdgeIsEquivalence eL1 := by
      show IsIso (edgeHomotopyClass eL1); rw [← heqL]; infer_instance
    have hdU : IsIso (edgeHomotopyClass eU1) :=
      edgeIsEquivalence_of_edge_eq_s4 eU1 eL1 hσ_diag.symm hdL
    have hw₁' : EdgeIsEquivalence eU0 := by
      show IsIso (edgeHomotopyClass eU0)
      have hcomp_iso : IsIso (edgeHomotopyClass eU2 ≫ edgeHomotopyClass eU0) := by
        rw [heqU]; exact hdU
      exact IsIso.of_isIso_comp_left (edgeHomotopyClass eU2) (edgeHomotopyClass eU0)
    exact edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' w₁) eU0 hσU0.symm hw₁'
  · intro hw₁
    have hw₁' : IsIso (edgeHomotopyClass eU0) :=
      edgeIsEquivalence_of_edge_eq_s4 eU0 (SSet.Edge.mk' w₁) hσU0 hw₁
    have hdU : EdgeIsEquivalence eU1 := by
      show IsIso (edgeHomotopyClass eU1); rw [← heqU]; infer_instance
    have hdL : IsIso (edgeHomotopyClass eL1) :=
      edgeIsEquivalence_of_edge_eq_s4 eL1 eU1 hσ_diag hdU
    have hw₀' : EdgeIsEquivalence eL2 := by
      show IsIso (edgeHomotopyClass eL2)
      have hcomp_iso : IsIso (edgeHomotopyClass eL2 ≫ edgeHomotopyClass eL0) := by
        rw [heqL]; exact hdL
      exact IsIso.of_isIso_comp_right (edgeHomotopyClass eL2) (edgeHomotopyClass eL0)
    exact edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' w₀) eL2 hσL2.symm hw₀'



lemma internalHomVertexMap_diagramVertexOfMap (Q : SSet.QCat.{u}) (K : SSet.{u})
    (f : K ⟶ Q.obj) :
    internalHomVertexMap K Q.obj (diagramVertexOfMap Q K f) = f := by
  unfold internalHomVertexMap
  have h1 : (SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm (diagramVertexOfMap Q K f) =
      stdDelta0IsoUnit_s4.{u}.inv ≫
        MonoidalClosed.curry (SemiCartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫ f) := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply, unitHomEquiv_eq_yonedaEquiv, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
    rfl
  rw [h1]
  unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc]
  have h2 : (MonoidalCategory.rightUnitor K).inv ≫ (K ◁ stdDelta0IsoUnit_s4.{u}.inv) ≫
      SemiCartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) = 𝟙 K := by
    simp
  rw [← Category.assoc _ (SemiCartesianMonoidalCategory.fst K (Δ[0] : SSet.{u})),
    Category.assoc (MonoidalCategory.rightUnitor K).inv, h2, Category.id_comp]

lemma diagramVertexOfMap_internalHomVertexMap (Q : SSet.QCat.{u}) (K : SSet.{u})
    (v : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    diagramVertexOfMap Q K (internalHomVertexMap K Q.obj v) = v := by
  unfold diagramVertexOfMap internalHomVertexMap
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  have hv : SSet.yonedaEquiv.symm v = stdDelta0IsoUnit_s4.{u}.hom ≫
      (SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v :=
    yonedaEquiv_symm_eq_stdDelta0_comp_unitHomEquiv_symm v
  rw [hv, MonoidalClosed.uncurry_natural_left]
  unfold MonoidalClosed.uncurry'
  rw [← Category.assoc]
  apply congrArg (· ≫ MonoidalClosed.uncurry ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v))
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

lemma internalHomVertexMap_functorQCatRestriction (Q : SSet.QCat.{u}) {K' K : SSet.{u}}
    (j : K' ⟶ K) (v : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) :
    internalHomVertexMap K' Q.obj ((functorQCatRestriction j Q).hom.app (op ⦋0⦌) v) =
      j ≫ internalHomVertexMap K Q.obj v := by
  have h1 := functorQCatRestriction_diagramVertexOfMap Q j (internalHomVertexMap K Q.obj v)
  rw [diagramVertexOfMap_internalHomVertexMap] at h1
  rw [h1, internalHomVertexMap_diagramVertexOfMap]

/-- Generic construction of an `arrowDom`-coCartesian square `sq` in `Arr(Q)` extending a span
`(w, e)` with `δ 1 w = δ 1 e`, given a left adjoint `L ⊣ functorQCatRestriction pushoutCornerInclusion Q`
with invertible unit `eUnit`. Returns the span vertex `span`, the arrow edge `sq`, and the
equivalence edge `α` in `Fun(SquareShape, Q)` from `L(span)` to `sq`'s square diagram. -/
lemma leftOreSquare_of_leftAdjoint_unitIso
    (Q : SSet.QCat.{u})
    {L : functorQCat PushoutCornerShape.{u} Q (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) ⟶
      functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction pushoutCornerInclusion.{u} Q))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) ≅
      L ≫ functorQCatRestriction pushoutCornerInclusion.{u} Q)
    (w e : Q.obj _⦋1⦌)
    (hwe : Q.obj.δ (1 : Fin 2) w = Q.obj.δ (1 : Fin 2) e) :
    ∃ (span : (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj _⦋0⦌)
      (sq : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
      (α : (functorQCat SquareShape.{u} Q
        (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj _⦋1⦌),
      pushoutCornerLeftInclusion.{u} ≫ internalHomVertexMap PushoutCornerShape.{u} Q.obj span =
        SSet.yonedaEquiv.symm w ∧
      pushoutCornerRightInclusion.{u} ≫ internalHomVertexMap PushoutCornerShape.{u} Q.obj span =
        SSet.yonedaEquiv.symm e ∧
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) sq =
        arrowVertexOfEdge w ∧
      (internalHomEdgeEval₀ Q.obj).app (op ⦋1⦌) sq = e ∧
      EdgeIsEquivalence (SSet.Edge.mk' α) ∧
      (functorQCat SquareShape.{u} Q
        (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj.δ (1 : Fin 2) α =
        L.hom.app (op ⦋0⦌) span ∧
      (functorQCat SquareShape.{u} Q
        (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj.δ (0 : Fin 2) α =
        diagramVertexOfMap Q SquareShape.{u}
          (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)) ∧
      IsCoCartesianEdge (internalHomEdgeEval₀ Q.obj) sq := by
  have hgl : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm w =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [← delta_yonedaEquiv_s4, ← delta_yonedaEquiv_s4, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact hwe
  let spanMap : PushoutCornerShape.{u} ⟶ Q.obj :=
    pushoutCornerShape_isPushout.{u}.desc (SSet.yonedaEquiv.symm w) (SSet.yonedaEquiv.symm e) hgl
  let span : (functorQCat PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj _⦋0⦌ :=
    diagramVertexOfMap Q PushoutCornerShape.{u} spanMap
  have hspan_map : internalHomVertexMap PushoutCornerShape.{u} Q.obj span = spanMap :=
    internalHomVertexMap_diagramVertexOfMap Q PushoutCornerShape.{u} spanMap
  let v₀ := L.hom.app (op ⦋0⦌) span
  obtain ⟨eB, heB1, heB0, heBeq⟩ := twoIso_eval_equivEdge eUnit.symm span
  have hsrc : (functorQCatRestriction pushoutCornerInclusion.{u} Q).hom.app (op ⦋0⦌) v₀ =
      (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj.δ (1 : Fin 2) eB := by
    rw [heB1]; rfl
  obtain ⟨α, hα1, hαres, hαeq⟩ := qcatIsofibration_lift_equivEdge
    (qcatIsofibration_functorQCatRestriction pushoutCornerInclusion.{u} Q)
    v₀ eB heBeq hsrc
  let v₁ := (functorQCat SquareShape.{u} Q
    (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj.δ (0 : Fin 2) α
  let sq : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.curry
      (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.inv ≫
        internalHomVertexMap SquareShape.{u} Q.obj v₁))
  have hsq_map : DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq) =
      internalHomVertexMap SquareShape.{u} Q.obj v₁ := by
    dsimp only [sq]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  have hv₁_eq : diagramVertexOfMap Q SquareShape.{u}
      (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)) = v₁ := by
    rw [hsq_map]
    exact diagramVertexOfMap_internalHomVertexMap Q SquareShape.{u} v₁
  have hv₁_res : (functorQCatRestriction pushoutCornerInclusion.{u} Q).hom.app (op ⦋0⦌) v₁ =
      span := by
    have hnat := NatTrans.naturality_apply (functorQCatRestriction pushoutCornerInclusion.{u} Q).hom
      (SimplexCategory.δ (0 : Fin 2)).op α
    change (functorQCatRestriction pushoutCornerInclusion.{u} Q).hom.app (op ⦋0⦌)
      ((functorQCat SquareShape.{u} Q _).obj.map (SimplexCategory.δ (0 : Fin 2)).op α) = span
    rw [hnat, hαres]
    exact heB0
  have hres_map : pushoutCornerInclusion.{u} ≫
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq) = spanMap := by
    rw [hsq_map, ← internalHomVertexMap_functorQCatRestriction, hv₁_res, hspan_map]
  have hsq_src : ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) sq =
      arrowVertexOfEdge w := by
    apply (SSet.unitHomEquiv _).symm.injective
    apply MonoidalClosed.uncurry'_injective
    have hL : pushoutCornerLeftInclusion.{u} ≫ pushoutCornerInclusion.{u} ≫
        DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
      · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    have hw_eq : MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) sq)) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq) := by
      have hδ : (SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) sq) =
          stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm sq := by
        apply (SSet.unitHomEquiv _).injective
        rw [Equiv.apply_symm_apply, unitHomEquiv_eq_yonedaEquiv, ← Category.assoc,
          Iso.hom_inv_id, Category.id_comp, ← delta_yonedaEquiv_s4, Equiv.apply_symm_apply]
      rw [hδ]; unfold MonoidalClosed.uncurry'
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        ← Category.assoc, ← Category.assoc]
      apply congrArg (· ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))
      apply CartesianMonoidalCategory.hom_ext
      · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
      · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    rw [hw_eq, ← hL, Category.assoc, Category.assoc, hres_map]
    dsimp only [spanMap]
    rw [pushoutCornerShape_isPushout.{u}.inl_desc]
    unfold arrowVertexOfEdge
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  have hsq_eval₀ : (internalHomEdgeEval₀ Q.obj).app (op ⦋1⦌) sq = e := by
    have hR : pushoutCornerRightInclusion.{u} ≫ pushoutCornerInclusion.{u} ≫
        DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom =
        CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
      · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    have he_eq : (internalHomEdgeEval₀ Q.obj).app (op ⦋1⦌) sq =
        SSet.yonedaEquiv (CartesianMonoidalCategory.lift
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (𝟙 (Δ[1] : SSet.{u})) ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq)) := by
      have h1 : (internalHomEdgeEval₀ Q.obj).app (op ⦋1⦌) sq =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm sq ≫ internalHomEdgeEval₀ Q.obj) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h1]
      apply congrArg SSet.yonedaEquiv
      dsimp only [internalHomEdgeEval₀, internalHomEvaluationAtVertex]
      rw [MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      apply congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u})).app Q.obj)
      apply CartesianMonoidalCategory.hom_ext
      · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
      · simp [Category.assoc]
    rw [he_eq, ← hR, Category.assoc, Category.assoc, hres_map]
    dsimp only [spanMap]
    rw [pushoutCornerShape_isPushout.{u}.inr_desc, Equiv.apply_symm_apply]
  have hcoCart : IsCoCartesianEdge (internalHomEdgeEval₀ Q.obj) sq :=
    arrowDom_isCoCartesian_of_leftAdjoint_unitIso_equiv Q adj eUnit span sq α
      hαeq hα1 hv₁_eq.symm
  refine ⟨span, sq, α, ?_, ?_, hsq_src, hsq_eval₀, hαeq, hα1, hv₁_eq.symm, hcoCart⟩
  · rw [hspan_map]; exact pushoutCornerShape_isPushout.{u}.inl_desc _ _ _
  · rw [hspan_map]; exact pushoutCornerShape_isPushout.{u}.inr_desc _ _ _


lemma internalHomVertexMap_functorQCatPostcomp {A B : SSet.QCat.{u}} (K : SSet.{u})
    (f : A ⟶ B) (v : (functorQCat K A (canonicalFunctorQuasicategory K A)).obj _⦋0⦌) :
    internalHomVertexMap K B.obj ((functorQCatPostcomp K f).hom.app (op ⦋0⦌) v) =
      internalHomVertexMap K A.obj v ≫ f.hom := by
  have h1 : (functorQCatPostcomp K f).hom.app (op ⦋0⦌) (diagramVertexOfMap A K (internalHomVertexMap K A.obj v)) =
      diagramVertexOfMap B K (internalHomVertexMap K A.obj v ≫ f.hom) := by
    unfold diagramVertexOfMap functorQCatPostcomp
    rw [← SSet.yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry
      (MonoidalClosed.curry (SemiCartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫
        internalHomVertexMap K A.obj v) ≫ (ihom K).map f.hom) = _
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, Category.assoc]
  rw [diagramVertexOfMap_internalHomVertexMap] at h1
  rw [h1, internalHomVertexMap_diagramVertexOfMap]

lemma squareBottomHoriz_of_arrowEdge {Q : SSet.QCat.{u}}
    (sq : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    squareBottomHorizInclusion.{u} ≫
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq) =
      MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) sq)) := by
  have hbot : squareBottomHorizInclusion.{u} ≫
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
    · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
  rw [← Category.assoc, hbot]
  have hδ : (SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) sq) =
      stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm sq := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply, unitHomEquiv_eq_yonedaEquiv, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp, ← delta_yonedaEquiv_s4, Equiv.apply_symm_apply]
  rw [hδ]; unfold MonoidalClosed.uncurry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq))
  apply CartesianMonoidalCategory.hom_ext
  · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl
  · apply stdSimplex_hom_eq_of_objEquiv; intro i; fin_cases i <;> rfl


/-- Conjugate a left adjoint `L ⊣ functorQCatRestriction pushoutCornerInclusion Q` with invertible
unit `eUnit` by the swap/transpose automorphisms `(pushoutCornerSwapIso, squareTransposeIso)`. -/
noncomputable def transposePushoutAdjunction (Q : SSet.QCat.{u})
    {L : functorQCat PushoutCornerShape.{u} Q (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) ⟶
      functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)}
    (adj : Bicategory.Adjunction L (functorQCatRestriction pushoutCornerInclusion.{u} Q))
    (eUnit : 𝟙 (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) ≅
      L ≫ functorQCatRestriction pushoutCornerInclusion.{u} Q) :
    let rSwap := functorQCatRestrictionIso pushoutCornerSwapIso.{u} Q
    let rTransp := functorQCatRestrictionIso squareTransposeIso.{u} Q
    let L' := rSwap.hom ≫ L ≫ rTransp.hom
    Bicategory.Adjunction L' (functorQCatRestriction pushoutCornerInclusion.{u} Q) ×
      (𝟙 (functorQCat PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) ≅
        L' ≫ functorQCatRestriction pushoutCornerInclusion.{u} Q) := by
  let R := functorQCatRestriction pushoutCornerInclusion.{u} Q
  let rSwap := functorQCatRestrictionIso pushoutCornerSwapIso.{u} Q
  let rTransp := functorQCatRestrictionIso squareTransposeIso.{u} Q
  have hrSwap_self : rSwap.hom = rSwap.inv := rfl
  have hrTransp_self : rTransp.hom = rTransp.inv := rfl
  have hcomm : R ≫ rSwap.hom = rTransp.hom ≫ R := by
    dsimp only [R, rSwap, rTransp, functorQCatRestrictionIso]
    rw [functorQCatRestriction_comp_s4, functorQCatRestriction_comp_s4,
      pushoutCornerSwap_comp_inclusion]
  have hR_conj : (rTransp.inv ≫ R) ≫ rSwap.inv = R := by
    rw [Category.assoc, ← hrSwap_self, ← hrTransp_self, hcomm, ← Category.assoc,
      show rTransp.hom ≫ rTransp.hom = 𝟙 _ from rTransp.hom_inv_id, Category.id_comp]
  let adj' : Bicategory.Adjunction (rSwap.hom ≫ L ≫ rTransp.hom) R := by
    have h1 : Bicategory.Adjunction (rSwap.hom ≫ L ≫ rTransp.hom)
        ((rTransp.inv ≫ R) ≫ rSwap.inv) :=
      (qcatIsoAdjunction rSwap).comp (adj.comp (qcatIsoAdjunction rTransp))
    exact hR_conj ▸ h1
  let eUnit' : 𝟙 _ ≅ (rSwap.hom ≫ L ≫ rTransp.hom) ≫ R :=
    (eqToIso rSwap.hom_inv_id.symm) ≪≫
    (Bicategory.whiskerLeftIso rSwap.hom
      ((eqToIso (Category.id_comp rSwap.inv).symm) ≪≫
        Bicategory.whiskerRightIso eUnit rSwap.inv)) ≪≫
    (eqToIso (by
      rw [Category.assoc, Category.assoc, Category.assoc, ← hrSwap_self, hcomm]))
  exact ⟨adj', eUnit'⟩

/-- **Level-0 Under-Slice CoCartesian Lift Closure** (`directDG_hcoCart_under0_of_strict`):
from `DirectDGStrictCornerInputRelaxed`, every edge `e` in `directDGHomotopyCoherentNerveQCat`
lifts to a coCartesian edge of `underSliceLeftRoofRightEval` over the saturated marking. -/
theorem directDG_hcoCart_under0_of_strict
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    let p := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
    ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
      p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 1 e →
      ∃ u, p.app (op ⦋1⦌) u = e ∧
        (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 1 u = v ∧
        IsCoCartesianEdge p u := by
  intro p e v hv
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let _ := strict.hDirect.pushoutKanExtension
  let R := pushoutRestriction A (canonicalFunctorQuasicategory SquareShape.{1} A)
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)
  let L_po := Bicategory.leftAdjoint R
  let adj_po : Bicategory.Adjunction L_po R := Bicategory.Adjunction.ofIsRightAdjoint R
  let rSwap := functorQCatRestrictionIso pushoutCornerSwapIso.{1} A
  let rTransp := functorQCatRestrictionIso squareTransposeIso.{1} A
  let L_po' := rSwap.hom ≫ L_po ≫ rTransp.hom
  let ⟨adj', eUnit'⟩ := transposePushoutAdjunction A adj_po strict.eUnit
  refine DirectRoofCoCartesianLifts.underSliceLeftRoofRightEval_exists_coCartesian_lift_of_leftOre
    A (saturatedEdgeMarking ell) x ?_ e v hv
  intro w e' hw hwe
  obtain ⟨span, sq, α, hspanL, hspanR, hsq_src, hsq_eval₀, hαeq, hα1, hα0, hcoCart⟩ :=
    leftOreSquare_of_leftAdjoint_unitIso A adj' eUnit' w e' hwe
  refine ⟨sq, hsq_src, hsq_eval₀, ?_, hcoCart⟩
  let spanSwapped := rSwap.hom.hom.app (op ⦋0⦌) span
  have hspanSwapped_R :
      SSet.yonedaEquiv (pushoutCornerRightInclusion.{1} ≫
        internalHomVertexMap PushoutCornerShape.{1} A.obj spanSwapped) = w := by
    have h1 : internalHomVertexMap PushoutCornerShape.{1} A.obj spanSwapped =
        pushoutCornerSwapIso.{1}.hom ≫ internalHomVertexMap PushoutCornerShape.{1} A.obj span :=
      internalHomVertexMap_functorQCatRestriction A pushoutCornerSwapIso.{1}.hom span
    have hRswap : pushoutCornerRightInclusion.{1} ≫ pushoutCornerSwapIso.{1}.hom =
        pushoutCornerLeftInclusion.{1} := by
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
      fin_cases i <;> rfl
    rw [h1, ← Category.assoc, hRswap, hspanL, Equiv.apply_symm_apply]
  have hrv_inv : EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌)
      (SSet.yonedaEquiv (squareRightVertInclusion_s4.{1} ≫
        internalHomVertexMap SquareShape.{1} A.obj (L_po.hom.app (op ⦋0⦌) spanSwapped))))) := by
    have hsat := directDG_pushoutKanExtension_rightVert_inverts_of_saturated
      L_po adj_po strict.eUnit
      (DirectBridgeRelaxed.directDG_pushoutKanExtension_invertsMarkedEdges_relaxed strict)
      spanSwapped
    have hres := hsat (by
      convert hw using 1
      rw [← hspanSwapped_R]
      apply congrArg SSet.yonedaEquiv
      apply congrArg (· ≫ internalHomVertexMap PushoutCornerShape.{1} A.obj spanSwapped)
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
      fin_cases i <;> rfl)
    refine edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) ?_ hres
    change ell.hom.app (op ⦋1⦌) _ = ell.hom.app (op ⦋1⦌) _
    congr 1
  let botEval : functorQCat SquareShape.{1} A (canonicalFunctorQuasicategory SquareShape.{1} A) ⟶
      functorQCat (Δ[1] : SSet.{1}) L (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) L) :=
    functorQCatRestriction squareBottomHorizInclusion.{1} A ≫
      functorQCatPostcomp (Δ[1] : SSet.{1}) ell
  let γ : ((ihom (Δ[1] : SSet.{1})).obj L.obj) _⦋1⦌ := botEval.hom.app (op ⦋1⦌) α
  have hγ_eq : EdgeIsEquivalence (SSet.Edge.mk' γ) :=
    edgeIsEquivalence_of_edge_eq_s4 _ ((SSet.Edge.mk' α).map botEval.hom) rfl (hαeq.map botEval.hom)
  have hbot_vertex : ∀ (z : (functorQCat SquareShape.{1} A
      (canonicalFunctorQuasicategory SquareShape.{1} A)).obj _⦋0⦌),
      SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj (botEval.hom.app (op ⦋0⦌) z)) =
      ell.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (squareBottomHorizInclusion.{1} ≫
        internalHomVertexMap SquareShape.{1} A.obj z)) := by
    intro z
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
      ((functorQCatPostcomp (Δ[1] : SSet.{1}) ell).hom.app (op ⦋0⦌)
        ((functorQCatRestriction squareBottomHorizInclusion.{1} A).hom.app (op ⦋0⦌) z))) = _
    rw [internalHomVertexMap_functorQCatPostcomp, internalHomVertexMap_functorQCatRestriction,
      SSet.yonedaEquiv_comp]
  have hγ_src : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
      (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2) γ))) =
      ell.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (squareRightVertInclusion_s4.{1} ≫
        internalHomVertexMap SquareShape.{1} A.obj (L_po.hom.app (op ⦋0⦌) spanSwapped))) := by
    have hnat := NatTrans.naturality_apply botEval.hom (SimplexCategory.δ (1 : Fin 2)).op α
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
      ((functorQCat (Δ[1] : SSet.{1}) L _).obj.map (SimplexCategory.δ (1 : Fin 2)).op
        (botEval.hom.app (op ⦋0 + 1⦌) α))) = _
    rw [← hnat]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
      (botEval.hom.app (op ⦋0⦌) ((functorQCat SquareShape.{1} A _).obj.δ (1 : Fin 2) α))) = _
    rw [hα1, hbot_vertex]
    congr 2
    have htr : internalHomVertexMap SquareShape.{1} A.obj (L_po'.hom.app (op ⦋0⦌) span) =
        squareTransposeIso.{1}.hom ≫
          internalHomVertexMap SquareShape.{1} A.obj (L_po.hom.app (op ⦋0⦌) spanSwapped) :=
      internalHomVertexMap_functorQCatRestriction A squareTransposeIso.{1}.hom
        (L_po.hom.app (op ⦋0⦌) spanSwapped)
    rw [htr, ← Category.assoc, squareBottomHoriz_comp_transpose]
  have hγ_tgt : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
      (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2) γ))) =
      ell.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{1})).obj A.obj).δ (0 : Fin 2) sq)))) := by
    have hnat := NatTrans.naturality_apply botEval.hom (SimplexCategory.δ (0 : Fin 2)).op α
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
      ((functorQCat (Δ[1] : SSet.{1}) L _).obj.map (SimplexCategory.δ (0 : Fin 2)).op
        (botEval.hom.app (op ⦋0 + 1⦌) α))) = _
    rw [← hnat]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L.obj
      (botEval.hom.app (op ⦋0⦌) ((functorQCat SquareShape.{1} A _).obj.δ (0 : Fin 2) α))) = _
    rw [hα0, hbot_vertex, internalHomVertexMap_diagramVertexOfMap, squareBottomHoriz_of_arrowEdge]
  show EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) _))
  have hsrc_eq : EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2) γ))))) :=
    edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) hγ_src hrv_inv
  have htgt_eq := (arrowEquiv_tgt_iff_src γ hγ_eq).1 hsrc_eq
  exact edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) hγ_tgt.symm htgt_eq

end Section4B

section Section4C

open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem

attribute [local instance] SSet.QCat.bicategory
attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem isBicategoricalEquivalence_of_iso_s4c {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

/-! ## Section 4C: Level-0 Over-Slice Cartesian Lifts (`directDG_hCart_over0_of_strict`) -/


private noncomputable def ihomDelta1OpIso_s4 (Q : SSet.{u}) :
    SSet.opFunctor.{u}.obj ((ihom (Δ[1] : SSet.{u})).obj Q) ≅
      (ihom (Δ[1] : SSet.{u})).obj (SSet.opFunctor.{u}.obj Q) :=
  ihomOpIso (Δ[1] : SSet.{u}) Q ≪≫
    { hom := internalHomPrecomp (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv
        (SSet.opFunctor.{u}.obj Q)
      inv := internalHomPrecomp (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).hom
        (SSet.opFunctor.{u}.obj Q)
      hom_inv_id := by
        rw [internalHomPrecomp_comp, (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).hom_inv_id]
        unfold internalHomPrecomp
        rw [MonoidalClosed.pre_id]; rfl
      inv_hom_id := by
        rw [internalHomPrecomp_comp, (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv_hom_id]
        unfold internalHomPrecomp
        rw [MonoidalClosed.pre_id]; rfl }

private lemma comp_internalHomEvaluationAtVertex_s4 {X Y Z : SSet.{u}}
    (g : Z ⟶ (ihom X).obj Y) (v : X _⦋0⦌) :
    g ≫ internalHomEvaluationAtVertex X Y v =
      (MonoidalCategory.leftUnitor Z).inv ≫
        ((SSet.unitHomEquiv X).symm v ⊗ₘ 𝟙 Z) ≫ MonoidalClosed.uncurry g := by
  unfold internalHomEvaluationAtVertex
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1

private lemma internalHomPrecomp_comp_eval_s4 {A A' B : SSet.{u}}
    (f : A ⟶ A') (v : A _⦋0⦌) :
    internalHomPrecomp f B ≫ internalHomEvaluationAtVertex A B v =
      internalHomEvaluationAtVertex A' B (f.app (op ⦋0⦌) v) := by
  rw [comp_internalHomEvaluationAtVertex_s4]
  unfold internalHomPrecomp internalHomEvaluationAtVertex
  rw [MonoidalClosed.uncurry_pre]
  congr 1
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight]
  congr 1
  congr 1
  apply (SSet.unitHomEquiv A').injective
  rw [Equiv.apply_symm_apply]
  change (f.app (op ⦋0⦌)) (((SSet.unitHomEquiv A).symm v).app (op ⦋0⦌) PUnit.unit) =
    f.app (op ⦋0⦌) v
  congr 1
  exact (SSet.unitHomEquiv A).apply_symm_apply v

private lemma ihomOpHom_comp_eval_s4 {A B : SSet.{u}} (v : A _⦋0⦌) :
    ihomOpHom A B ≫ internalHomEvaluationAtVertex A.op B.op (SSet.opObjEquiv.symm v) =
      SSet.opFunctor.{u}.map (internalHomEvaluationAtVertex A B v) := by
  rw [comp_internalHomEvaluationAtVertex_s4]
  unfold ihomOpHom internalHomEvaluationAtVertex
  rw [MonoidalClosed.uncurry_curry]
  ext U s
  rfl

private lemma ihomDelta1OpIso_s4_hom_eval0 (Q : SSet.{u}) :
    (ihomDelta1OpIso_s4 Q).hom ≫ internalHomEdgeEval₀ (SSet.opFunctor.{u}.obj Q) =
      SSet.opFunctor.{u}.map (internalHomEdgeEval₁ Q) := by
  dsimp only [ihomDelta1OpIso_s4, Iso.trans_hom, ihomOpIso_hom, internalHomEdgeEval₀,
    internalHomEdgeEval₁]
  rw [Category.assoc, internalHomPrecomp_comp_eval_s4]
  have hv : (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋0⦌) stdSimplex1Vertex0 =
      SSet.opObjEquiv.symm stdSimplex1Vertex1 := by
    apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  rw [hv]
  exact ihomOpHom_comp_eval_s4 stdSimplex1Vertex1

private lemma ihomDelta1OpIso_s4_hom_eval1 (Q : SSet.{u}) :
    (ihomDelta1OpIso_s4 Q).hom ≫ internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj Q) =
      SSet.opFunctor.{u}.map (internalHomEdgeEval₀ Q) := by
  dsimp only [ihomDelta1OpIso_s4, Iso.trans_hom, ihomOpIso_hom, internalHomEdgeEval₀,
    internalHomEdgeEval₁]
  rw [Category.assoc, internalHomPrecomp_comp_eval_s4]
  have hv : (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋0⦌) stdSimplex1Vertex1 =
      SSet.opObjEquiv.symm stdSimplex1Vertex0 := by
    apply SSet.opObjEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  rw [hv]
  exact ihomOpHom_comp_eval_s4 stdSimplex1Vertex0

private noncomputable def pullbackMapIso_s4 {C : Type*} [Category C] [HasPullbacks C]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (hf : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (hg : g₁ ≫ eZ.hom = eY.hom ≫ g₂) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.map f₁ g₁ f₂ g₂ eX.hom eY.hom eZ.hom hf hg
  inv := pullback.map f₂ g₂ f₁ g₁ eX.inv eY.inv eZ.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc])
    (by rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, eX.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, eY.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, eX.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, eY.inv_hom_id, Category.comp_id, Category.id_comp]

private noncomputable def opQCatCommaIso {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    opQCat (qcatComma L) ≅ qcatCocomma (opQCatMap L) := by
  have h1 : SSet.opFunctor.{u}.obj (qcatComma L).obj ≅
      pullback (opQCatMap L).hom (SSet.opFunctor.{u}.map (qcatArrowDom B).hom) :=
    ((IsPullback.of_hasPullback L.hom (qcatArrowDom B).hom).map SSet.opFunctor.{u}).isoPullback
  have h2 : pullback (opQCatMap L).hom (SSet.opFunctor.{u}.map (qcatArrowDom B).hom) ≅
      pullback (opQCatMap L).hom (qcatArrowCod (opQCat B)).hom :=
    pullbackMapIso_s4 (Iso.refl _) (ihomDelta1OpIso_s4 B.obj) (Iso.refl _)
      (by simp)
      (by change SSet.opFunctor.map (internalHomEdgeEval₀ B.obj) = (ihomDelta1OpIso_s4 B.obj).hom ≫ internalHomEdgeEval₁ (SSet.opFunctor.obj B.obj); exact (ihomDelta1OpIso_s4_hom_eval1 B.obj).symm)
  have h3 : pullback (opQCatMap L).hom (qcatArrowCod (opQCat B)).hom ≅
      (qcatCocomma (opQCatMap L)).obj :=
    Limits.pullbackSymmetry (opQCatMap L).hom (qcatArrowCod (opQCat B)).hom
  exact ObjectProperty.isoMk _ (h1 ≪≫ h2 ≪≫ h3)

private lemma opQCatCommaIso_hom_fst {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    (opQCatCommaIso L).hom ≫ qcatCocommaSnd (opQCatMap L) = opQCatMap (qcatCommaFst L) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (((IsPullback.of_hasPullback L.hom (qcatArrowDom B).hom).map SSet.opFunctor.{u}).isoPullback.hom ≫
      (pullbackMapIso_s4 (Iso.refl _) (ihomDelta1OpIso_s4 B.obj) (Iso.refl _) _ _).hom ≫
      (Limits.pullbackSymmetry (opQCatMap L).hom (qcatArrowCod (opQCat B)).hom).hom) ≫
    pullback.snd (qcatArrowCod (opQCat B)).hom (opQCatMap L).hom =
    SSet.opFunctor.map (pullback.fst L.hom (qcatArrowDom B).hom)
  rw [Category.assoc, Category.assoc, Limits.pullbackSymmetry_hom_comp_snd]
  dsimp only [pullbackMapIso_s4]
  rw [Limits.pullback.lift_fst, Iso.refl_hom, Category.comp_id]
  exact ((IsPullback.of_hasPullback L.hom (qcatArrowDom B).hom).map
    SSet.opFunctor.{u}).isoPullback_hom_fst

private lemma opQCatCommaIso_hom_snd {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    (opQCatCommaIso L).hom ≫ qcatCocommaFst (opQCatMap L) = opQCatMap (qcatCommaSnd L) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (((IsPullback.of_hasPullback L.hom (qcatArrowDom B).hom).map SSet.opFunctor.{u}).isoPullback.hom ≫
      (pullbackMapIso_s4 (Iso.refl _) (ihomDelta1OpIso_s4 B.obj) (Iso.refl _) _ _).hom ≫
      (Limits.pullbackSymmetry (opQCatMap L).hom (qcatArrowCod (opQCat B)).hom).hom) ≫
    pullback.fst (qcatArrowCod (opQCat B)).hom (opQCatMap L).hom ≫ (qcatArrowDom (opQCat B)).hom =
    SSet.opFunctor.map (pullback.snd L.hom (qcatArrowDom B).hom ≫ (qcatArrowCod B).hom)
  rw [Category.assoc, Category.assoc, Limits.pullbackSymmetry_hom_comp_fst_assoc]
  dsimp only [pullbackMapIso_s4]
  rw [Limits.pullback.lift_snd_assoc]
  rw [show (qcatArrowDom (opQCat B)).hom = internalHomEdgeEval₀ (SSet.opFunctor.obj B.obj) from rfl,
    Category.assoc, ihomDelta1OpIso_s4_hom_eval0, ← Category.assoc,
    ((IsPullback.of_hasPullback L.hom (qcatArrowDom B).hom).map
      SSet.opFunctor.{u}).isoPullback_hom_snd,
    ← SSet.opFunctor.map_comp]
  rfl

private noncomputable def opQCatCocommaIso {A B : SSet.QCat.{u}} (R : B ⟶ A) :
    opQCat (qcatCocomma R) ≅ qcatComma (opQCatMap R) := by
  have h1 : SSet.opFunctor.{u}.obj (qcatCocomma R).obj ≅
      pullback (SSet.opFunctor.{u}.map (qcatArrowCod A).hom) (opQCatMap R).hom :=
    ((IsPullback.of_hasPullback (qcatArrowCod A).hom R.hom).map SSet.opFunctor.{u}).isoPullback
  have h2 : pullback (SSet.opFunctor.{u}.map (qcatArrowCod A).hom) (opQCatMap R).hom ≅
      pullback (qcatArrowDom (opQCat A)).hom (opQCatMap R).hom :=
    pullbackMapIso_s4 (ihomDelta1OpIso_s4 A.obj) (Iso.refl _) (Iso.refl _)
      (by change SSet.opFunctor.map (internalHomEdgeEval₁ A.obj) = (ihomDelta1OpIso_s4 A.obj).hom ≫ internalHomEdgeEval₀ (SSet.opFunctor.obj A.obj); exact (ihomDelta1OpIso_s4_hom_eval0 A.obj).symm)
      (by simp)
  have h3 : pullback (qcatArrowDom (opQCat A)).hom (opQCatMap R).hom ≅
      (qcatComma (opQCatMap R)).obj :=
    Limits.pullbackSymmetry (qcatArrowDom (opQCat A)).hom (opQCatMap R).hom
  exact ObjectProperty.isoMk _ (h1 ≪≫ h2 ≪≫ h3)

private lemma opQCatCocommaIso_hom_fst {A B : SSet.QCat.{u}} (R : B ⟶ A) :
    (opQCatCocommaIso R).hom ≫ qcatCommaSnd (opQCatMap R) = opQCatMap (qcatCocommaFst R) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (((IsPullback.of_hasPullback (qcatArrowCod A).hom R.hom).map SSet.opFunctor.{u}).isoPullback.hom ≫
      (pullbackMapIso_s4 (ihomDelta1OpIso_s4 A.obj) (Iso.refl _) (Iso.refl _) _ _).hom ≫
      (Limits.pullbackSymmetry (qcatArrowDom (opQCat A)).hom (opQCatMap R).hom).hom) ≫
    pullback.snd (opQCatMap R).hom (qcatArrowDom (opQCat A)).hom ≫ (qcatArrowCod (opQCat A)).hom =
    SSet.opFunctor.map (pullback.fst (qcatArrowCod A).hom R.hom ≫ (qcatArrowDom A).hom)
  rw [Category.assoc, Category.assoc, Limits.pullbackSymmetry_hom_comp_snd_assoc]
  dsimp only [pullbackMapIso_s4]
  rw [Limits.pullback.lift_fst_assoc]
  rw [show (qcatArrowCod (opQCat A)).hom = internalHomEdgeEval₁ (SSet.opFunctor.obj A.obj) from rfl,
    Category.assoc, ihomDelta1OpIso_s4_hom_eval1, ← Category.assoc,
    ((IsPullback.of_hasPullback (qcatArrowCod A).hom R.hom).map
      SSet.opFunctor.{u}).isoPullback_hom_fst,
    ← SSet.opFunctor.map_comp]
  rfl

private lemma opQCatCocommaIso_hom_snd {A B : SSet.QCat.{u}} (R : B ⟶ A) :
    (opQCatCocommaIso R).hom ≫ qcatCommaFst (opQCatMap R) = opQCatMap (qcatCocommaSnd R) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (((IsPullback.of_hasPullback (qcatArrowCod A).hom R.hom).map SSet.opFunctor.{u}).isoPullback.hom ≫
      (pullbackMapIso_s4 (ihomDelta1OpIso_s4 A.obj) (Iso.refl _) (Iso.refl _) _ _).hom ≫
      (Limits.pullbackSymmetry (qcatArrowDom (opQCat A)).hom (opQCatMap R).hom).hom) ≫
    pullback.fst (opQCatMap R).hom (qcatArrowDom (opQCat A)).hom =
    SSet.opFunctor.map (pullback.snd (qcatArrowCod A).hom R.hom)
  rw [Category.assoc, Category.assoc, Limits.pullbackSymmetry_hom_comp_fst]
  dsimp only [pullbackMapIso_s4]
  rw [Limits.pullback.lift_snd, Iso.refl_hom, Category.comp_id]
  exact ((IsPullback.of_hasPullback (qcatArrowCod A).hom R.hom).map
    SSet.opFunctor.{u}).isoPullback_hom_snd

private theorem opQCat_adjunction_nonempty {A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) :
    Nonempty (Bicategory.Adjunction (opQCatMap R) (opQCatMap L)) := by
  obtain ⟨Φ, hΦeq, hΦfst, hΦsnd⟩ := qcatAdjunction_to_commaCocommaEquiv adj
  have hOpΦ : IsBicategoricalEquivalence (opQCatMap Φ) :=
    isBicategoricalEquivalence_opQCatMap hΦeq
  let f : qcatCocomma (opQCatMap L) ⟶ qcatComma (opQCatMap R) :=
    (opQCatCommaIso L).inv ≫ opQCatMap Φ ≫ (opQCatCocommaIso R).hom
  have hf : IsBicategoricalEquivalence f :=
    IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_s4c (opQCatCommaIso L).symm)
      (IsBicategoricalEquivalence.comp hOpΦ
        (isBicategoricalEquivalence_of_iso_s4c (opQCatCocommaIso R)))
  obtain ⟨eqv_f, heqv_f⟩ := hf
  let e : qcatComma (opQCatMap R) ≌ qcatCocomma (opQCatMap L) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit eqv_f.counit.symm eqv_f.unit.symm
  have hf_fst : f ≫ qcatCommaFst (opQCatMap R) = qcatCocommaFst (opQCatMap L) := by
    dsimp only [f]
    rw [Category.assoc, Category.assoc, opQCatCocommaIso_hom_snd, ← opQCatMap_comp, hΦsnd,
      ← opQCatCommaIso_hom_snd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hf_snd : f ≫ qcatCommaSnd (opQCatMap R) = qcatCocommaSnd (opQCatMap L) := by
    dsimp only [f]
    rw [Category.assoc, Category.assoc, opQCatCocommaIso_hom_fst, ← opQCatMap_comp, hΦfst,
      ← opQCatCommaIso_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have he_hom : e.hom = eqv_f.inv := rfl
  let hFst : e.hom ≫ qcatCocommaFst (opQCatMap L) ≅ qcatCommaFst (opQCatMap R) :=
    (eqToIso (by rw [he_hom, ← hf_fst, ← heqv_f, ← Category.assoc])) ≪≫
      (Bicategory.whiskerRightIso eqv_f.counit (qcatCommaFst (opQCatMap R))) ≪≫
      Bicategory.leftUnitor (qcatCommaFst (opQCatMap R))
  let hSnd : e.hom ≫ qcatCocommaSnd (opQCatMap L) ≅ qcatCommaSnd (opQCatMap R) :=
    (eqToIso (by rw [he_hom, ← hf_snd, ← heqv_f, ← Category.assoc])) ≪≫
      (Bicategory.whiskerRightIso eqv_f.counit (qcatCommaSnd (opQCatMap R))) ≪≫
      Bicategory.leftUnitor (qcatCommaSnd (opQCatMap R))
  exact ⟨qcatAdjunction_commaCocommaEquiv (opQCatMap R) (opQCatMap L) e hFst hSnd⟩

private noncomputable def opQCat_adjunction {A B : SSet.QCat.{u}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) :
    Bicategory.Adjunction (opQCatMap R) (opQCatMap L) :=
  Classical.choice (opQCat_adjunction_nonempty adj)


private def baseSquareOpFunctor : BaseSquareIndexᵒᵖ ⥤ BaseSquareIndex where
  obj x := (1 - x.unop.2, 1 - x.unop.1)
  map {x y} f := homOfLE (by
    obtain ⟨⟨a, b⟩⟩ := x
    obtain ⟨⟨c, d⟩⟩ := y
    have hle : (c, d) ≤ (a, b) := leOfHom f.unop
    have h1 : c ≤ a := hle.1
    have h2 : d ≤ b := hle.2
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def baseSquareOpInvFunctor : BaseSquareIndex ⥤ BaseSquareIndexᵒᵖ where
  obj x := op (1 - x.2, 1 - x.1)
  map {x y} f := (homOfLE (by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    have hle : (a, b) ≤ (c, d) := leOfHom f
    have h1 : a ≤ c := hle.1
    have h2 : b ≤ d := hle.2
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def squareOpFunctor : SquareIndex.{u}ᵒᵖ ⥤ SquareIndex.{u} :=
  (ULift.downFunctor : SquareIndex.{u} ⥤ BaseSquareIndex).op ⋙
    baseSquareOpFunctor ⋙ (ULift.upFunctor : BaseSquareIndex ⥤ SquareIndex.{u})

private def squareOpInvFunctor : SquareIndex.{u} ⥤ SquareIndex.{u}ᵒᵖ :=
  (ULift.downFunctor : SquareIndex.{u} ⥤ BaseSquareIndex) ⋙
    baseSquareOpInvFunctor ⋙ (ULift.upFunctor : BaseSquareIndex ⥤ SquareIndex.{u}).op

private lemma squareOpFunctor_comp_inv :
    squareOpFunctor.{u} ⋙ squareOpInvFunctor.{u} = 𝟭 _ := by
  apply CategoryTheory.Functor.ext
  · intro x y f; apply Subsingleton.elim
  · intro ⟨⟨a, b⟩⟩; apply Opposite.unop_injective
    dsimp [squareOpFunctor, squareOpInvFunctor, baseSquareOpFunctor, baseSquareOpInvFunctor]
    fin_cases a <;> fin_cases b <;> rfl

private lemma squareOpInvFunctor_comp_hom :
    squareOpInvFunctor.{u} ⋙ squareOpFunctor.{u} = 𝟭 _ := by
  apply CategoryTheory.Functor.ext
  · intro x y f; apply Subsingleton.elim
  · intro ⟨a, b⟩
    dsimp [squareOpFunctor, squareOpInvFunctor, baseSquareOpFunctor, baseSquareOpInvFunctor]
    fin_cases a <;> fin_cases b <;> rfl

private def basePullbackToPushoutOpObj : Limits.WalkingCospanᵒᵖ → Limits.WalkingSpan
  | op .one => .zero
  | op .left => .left
  | op .right => .right

private def basePushoutToPullbackOpObj : Limits.WalkingSpan → Limits.WalkingCospanᵒᵖ
  | .zero => op .one
  | .left => op .left
  | .right => op .right

private lemma walkingSpan_hom_subsingleton_s4c {x y : Limits.WalkingSpan}
    (f g : x ⟶ y) : f = g := by
  change Limits.WidePushoutShape.Hom x y at f g
  cases f <;> cases g <;> rfl

private lemma walkingCospan_hom_subsingleton_s4c {x y : Limits.WalkingCospan}
    (f g : x ⟶ y) : f = g := by
  change Limits.WidePullbackShape.Hom x y at f g
  cases f <;> cases g <;> rfl

private lemma walkingCospan_op_hom_subsingleton {x y : Limits.WalkingCospanᵒᵖ}
    (f g : x ⟶ y) : f = g :=
  Quiver.Hom.unop_inj (walkingCospan_hom_subsingleton_s4c f.unop g.unop)

private def basePullbackToPushoutOpMap {x y : Limits.WalkingCospanᵒᵖ} (f : x ⟶ y) :
    basePullbackToPushoutOpObj x ⟶ basePullbackToPushoutOpObj y := by
  rcases x with ⟨_ | _ | _⟩ <;> rcases y with ⟨_ | _ | _⟩
  · exact 𝟙 _
  · exact Limits.WalkingSpan.Hom.fst
  · exact Limits.WalkingSpan.Hom.snd
  · exact False.elim (by have h : Limits.WidePullbackShape.Hom _ _ := f.unop; cases h)
  · exact 𝟙 _
  · exact False.elim (by have h : Limits.WidePullbackShape.Hom _ _ := f.unop; cases h)
  · exact False.elim (by have h : Limits.WidePullbackShape.Hom _ _ := f.unop; cases h)
  · exact False.elim (by have h : Limits.WidePullbackShape.Hom _ _ := f.unop; cases h)
  · exact 𝟙 _

private def basePushoutToPullbackOpMap {x y : Limits.WalkingSpan} (f : x ⟶ y) :
    basePushoutToPullbackOpObj x ⟶ basePushoutToPullbackOpObj y := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _
  · exact 𝟙 _
  · exact Limits.WalkingCospan.Hom.inl.op
  · exact Limits.WalkingCospan.Hom.inr.op
  · exact False.elim (by have h : Limits.WidePushoutShape.Hom _ _ := f; cases h)
  · exact 𝟙 _
  · exact False.elim (by have h : Limits.WidePushoutShape.Hom _ _ := f; cases h)
  · exact False.elim (by have h : Limits.WidePushoutShape.Hom _ _ := f; cases h)
  · exact False.elim (by have h : Limits.WidePushoutShape.Hom _ _ := f; cases h)
  · exact 𝟙 _

private def basePullbackToPushoutOpFunctor : Limits.WalkingCospanᵒᵖ ⥤ Limits.WalkingSpan where
  obj := basePullbackToPushoutOpObj
  map := basePullbackToPushoutOpMap
  map_id x := by rcases x with ⟨_ | _ | _⟩ <;> rfl
  map_comp {x y z} f g := by apply walkingSpan_hom_subsingleton_s4c

private def basePushoutToPullbackOpFunctor : Limits.WalkingSpan ⥤ Limits.WalkingCospanᵒᵖ where
  obj := basePushoutToPullbackOpObj
  map := basePushoutToPullbackOpMap
  map_id x := by rcases x with _ | _ | _ <;> rfl
  map_comp {x y z} f g := by apply walkingCospan_op_hom_subsingleton

private def pullbackToPushoutOpFunctor : PullbackCornerIndex.{u}ᵒᵖ ⥤ PushoutCornerIndex.{u} :=
  (ULift.downFunctor : PullbackCornerIndex.{u} ⥤ Limits.WalkingCospan).op ⋙
    basePullbackToPushoutOpFunctor ⋙
    (ULift.upFunctor : Limits.WalkingSpan ⥤ PushoutCornerIndex.{u})

private def pushoutToPullbackOpFunctor : PushoutCornerIndex.{u} ⥤ PullbackCornerIndex.{u}ᵒᵖ :=
  (ULift.downFunctor : PushoutCornerIndex.{u} ⥤ Limits.WalkingSpan) ⋙
    basePushoutToPullbackOpFunctor ⋙
    (ULift.upFunctor : Limits.WalkingCospan ⥤ PullbackCornerIndex.{u}).op

private lemma pullbackToPushoutOpFunctor_comp_inv :
    pullbackToPushoutOpFunctor.{u} ⋙ pushoutToPullbackOpFunctor.{u} = 𝟭 _ := by
  apply CategoryTheory.Functor.ext
  · intro x y f; apply walkingCospan_op_hom_subsingleton
  · intro ⟨⟨x⟩⟩; rcases x with _ | _ | _ <;> rfl

private lemma pushoutToPullbackOpFunctor_comp_hom :
    pushoutToPullbackOpFunctor.{u} ⋙ pullbackToPushoutOpFunctor.{u} = 𝟭 _ := by
  apply CategoryTheory.Functor.ext
  · intro x y f; exact pushoutCornerIndex_hom_subsingleton _ _
  · intro ⟨x⟩; rcases x with _ | _ | _ <;> rfl

private noncomputable def squareOpIso_s4 :
    SSet.opFunctor.{u}.obj SquareShape.{u} ≅ SquareShape.{u} :=
  nerveOpIso SquareIndex.{u} ≪≫
    { hom := CategoryTheory.nerveMap squareOpFunctor.{u}
      inv := CategoryTheory.nerveMap squareOpInvFunctor.{u}
      hom_inv_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} h ↦ by apply Subsingleton.elim)
        change (squareOpFunctor.{u} ⋙ squareOpInvFunctor.{u}).obj (x.obj i) = x.obj i
        rw [squareOpFunctor_comp_inv]; rfl
      inv_hom_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} h ↦ by apply Subsingleton.elim)
        change (squareOpInvFunctor.{u} ⋙ squareOpFunctor.{u}).obj (x.obj i) = x.obj i
        rw [squareOpInvFunctor_comp_hom]; rfl }

private noncomputable def pullbackCornerOpIso_s4 :
    SSet.opFunctor.{u}.obj PullbackCornerShape.{u} ≅ PushoutCornerShape.{u} :=
  nerveOpIso PullbackCornerIndex.{u} ≪≫
    { hom := CategoryTheory.nerveMap pullbackToPushoutOpFunctor.{u}
      inv := CategoryTheory.nerveMap pushoutToPullbackOpFunctor.{u}
      hom_inv_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} h ↦ by apply walkingCospan_op_hom_subsingleton)
        change (pullbackToPushoutOpFunctor.{u} ⋙ pushoutToPullbackOpFunctor.{u}).obj (x.obj i) = x.obj i
        rw [pullbackToPushoutOpFunctor_comp_inv]; rfl
      inv_hom_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} h ↦ by apply pushoutCornerIndex_hom_subsingleton)
        change (pushoutToPullbackOpFunctor.{u} ⋙ pullbackToPushoutOpFunctor.{u}).obj (x.obj i) = x.obj i
        rw [pushoutToPullbackOpFunctor_comp_hom]; rfl }

private lemma nerveOpIso_naturality_s4 {C D : Type u} [Category.{0} C] [Category.{0} D]
    [∀ a b : D, Subsingleton (a ⟶ b)] (F : C ⥤ D) :
    SSet.opFunctor.{u}.map (CategoryTheory.nerveMap F) ≫
        (nerveOpIso D).hom =
      (nerveOpIso C).hom ≫ CategoryTheory.nerveMap F.op := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun {i j} h ↦ by apply Subsingleton.elim)

private lemma pullbackCornerOpIso_comp_inclusion :
    pullbackCornerOpIso_s4.{u}.hom ≫ pushoutCornerInclusion.{u} =
      SSet.opFunctor.{u}.map pullbackCornerInclusion.{u} ≫ squareOpIso_s4.{u}.hom := by
  dsimp only [pullbackCornerOpIso_s4, squareOpIso_s4, Iso.trans_hom,
    pullbackCornerInclusion, pushoutCornerInclusion]
  rw [← Category.assoc, nerveOpIso_naturality_s4 pullbackCornerFunctor, Category.assoc,
    Category.assoc]
  congr 1
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} h ↦ by apply Subsingleton.elim)
  change pushoutCornerFunctor.obj (pullbackToPushoutOpFunctor.obj (x.obj i)) =
    squareOpFunctor.obj (pullbackCornerFunctor.op.obj (x.obj i))
  rcases h : x.obj i with ⟨⟨z⟩⟩
  rcases z with _ | _ | _ <;> rfl


private lemma ihomOpIso_natural_pre_s4 {K' K : SSet.{u}} (f : K' ⟶ K) (Q : SSet.{u}) :
    SSet.opFunctor.{u}.map ((MonoidalClosed.pre f).app Q) ≫ (ihomOpIso K' Q).hom =
      (ihomOpIso K Q).hom ≫
        (MonoidalClosed.pre (SSet.opFunctor.{u}.map f)).app (SSet.opFunctor.{u}.obj Q) := by
  apply MonoidalClosed.uncurry_injective
  dsimp only [ihomOpIso_hom, ihomOpHom]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    ← Category.assoc, ← Category.assoc]
  have h1 : (SSet.opFunctor.{u}.map f ▷ _) ≫ (tensorOpIso K ((ihom K).obj Q)).inv =
      (tensorOpIso K' ((ihom K).obj Q)).inv ≫ SSet.opFunctor.{u}.map (f ▷ ((ihom K).obj Q)) := by
    ext U p; rfl
  have h2 : (K'.op ◁ SSet.opFunctor.{u}.map ((MonoidalClosed.pre f).app Q)) ≫
      (tensorOpIso K' ((ihom K').obj Q)).inv =
      (tensorOpIso K' ((ihom K).obj Q)).inv ≫
        SSet.opFunctor.{u}.map (K' ◁ (MonoidalClosed.pre f).app Q) := by
    ext U p; rfl
  rw [h2, Category.assoc, ← SSet.opFunctor.map_comp]
  have hev : (K' ◁ (MonoidalClosed.pre f).app Q) ≫ (ihom.ev K').app Q =
      (f ▷ ((ihom K).obj Q)) ≫ (ihom.ev K).app Q := by
    simp
  rw [hev, SSet.opFunctor.map_comp, ← Category.assoc, ← h1, Category.assoc]
  rw [MonoidalCategory.whisker_exchange, Category.assoc]
  congr 1
  exact (MonoidalClosed.uncurry_curry ((tensorOpIso K ((ihom K).obj Q)).inv ≫
    SSet.opFunctor.{u}.map ((ihom.ev K).app Q))).symm

private noncomputable def opQCatFunctorQCatSqIso (Q : SSet.QCat.{u}) :
    opQCat (functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)) ≅
      functorQCat SquareShape.{u} (opQCat Q) (canonicalFunctorQuasicategory SquareShape.{u} (opQCat Q)) :=
  ObjectProperty.isoMk _
    (ihomOpIso SquareShape.{u} Q.obj ≪≫
      { hom := internalHomPrecomp squareOpIso_s4.{u}.inv (opQCat Q).obj
        inv := internalHomPrecomp squareOpIso_s4.{u}.hom (opQCat Q).obj
        hom_inv_id := by
          rw [internalHomPrecomp_comp, squareOpIso_s4.{u}.hom_inv_id]
          unfold internalHomPrecomp; rw [MonoidalClosed.pre_id]; rfl
        inv_hom_id := by
          rw [internalHomPrecomp_comp, squareOpIso_s4.{u}.inv_hom_id]
          unfold internalHomPrecomp; rw [MonoidalClosed.pre_id]; rfl })

private noncomputable def opQCatFunctorQCatPbIso (Q : SSet.QCat.{u}) :
    opQCat (functorQCat PullbackCornerShape.{u} Q
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)) ≅
      functorQCat PushoutCornerShape.{u} (opQCat Q)
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat Q)) :=
  ObjectProperty.isoMk _
    (ihomOpIso PullbackCornerShape.{u} Q.obj ≪≫
      { hom := internalHomPrecomp pullbackCornerOpIso_s4.{u}.inv (opQCat Q).obj
        inv := internalHomPrecomp pullbackCornerOpIso_s4.{u}.hom (opQCat Q).obj
        hom_inv_id := by
          rw [internalHomPrecomp_comp, pullbackCornerOpIso_s4.{u}.hom_inv_id]
          unfold internalHomPrecomp; rw [MonoidalClosed.pre_id]; rfl
        inv_hom_id := by
          rw [internalHomPrecomp_comp, pullbackCornerOpIso_s4.{u}.inv_hom_id]
          unfold internalHomPrecomp; rw [MonoidalClosed.pre_id]; rfl })

private lemma opQCatMap_pullbackRestriction_conj (Q : SSet.QCat.{u}) :
    (opQCatFunctorQCatSqIso Q).inv ≫
        opQCatMap (pullbackRestriction Q
          (canonicalFunctorQuasicategory SquareShape.{u} Q)
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)) ≫
        (opQCatFunctorQCatPbIso Q).hom =
      functorQCatRestriction pushoutCornerInclusion.{u} (opQCat Q) := by
  rw [Iso.inv_comp_eq]
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change SSet.opFunctor.{u}.map ((MonoidalClosed.pre pullbackCornerInclusion.{u}).app Q.obj) ≫
      (ihomOpIso PullbackCornerShape.{u} Q.obj).hom ≫
      internalHomPrecomp pullbackCornerOpIso_s4.{u}.inv (opQCat Q).obj =
    ((ihomOpIso SquareShape.{u} Q.obj).hom ≫
      internalHomPrecomp squareOpIso_s4.{u}.inv (opQCat Q).obj) ≫
      internalHomPrecomp pushoutCornerInclusion.{u} (opQCat Q).obj
  rw [← Category.assoc, ihomOpIso_natural_pre_s4 pullbackCornerInclusion.{u} Q.obj,
    Category.assoc, Category.assoc]
  congr 1
  change internalHomPrecomp (SSet.opFunctor.{u}.map pullbackCornerInclusion.{u}) (opQCat Q).obj ≫
      internalHomPrecomp pullbackCornerOpIso_s4.{u}.inv (opQCat Q).obj =
    internalHomPrecomp squareOpIso_s4.{u}.inv (opQCat Q).obj ≫
      internalHomPrecomp pushoutCornerInclusion.{u} (opQCat Q).obj
  rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, pullbackCornerOpIso_comp_inclusion, Category.assoc,
    squareOpIso_s4.{u}.hom_inv_id, Category.comp_id]

private noncomputable def conjugateAdjunction_s4 {X₀ X₁ Y₀ Y₁ : SSet.QCat.{u}}
    {L₀ : X₀ ⟶ Y₀} {R₀ : Y₀ ⟶ X₀} (adj : Bicategory.Adjunction L₀ R₀)
    (e₁ : X₁ ≅ X₀) (e₂ : Y₀ ≅ Y₁)
    (eUnit₀ : 𝟙 X₀ ≅ L₀ ≫ R₀)
    {R : Y₁ ⟶ X₁} (hR : e₂.inv ≫ R₀ ≫ e₁.inv = R) :
    Bicategory.Adjunction (e₁.hom ≫ L₀ ≫ e₂.hom) R ×
      (𝟙 X₁ ≅ (e₁.hom ≫ L₀ ≫ e₂.hom) ≫ R) := by
  have h1 : Bicategory.Adjunction (e₁.hom ≫ L₀ ≫ e₂.hom) ((e₂.inv ≫ R₀) ≫ e₁.inv) :=
    (qcatIsoAdjunction e₁).comp (adj.comp (qcatIsoAdjunction e₂))
  have hR' : (e₂.inv ≫ R₀) ≫ e₁.inv = R := by rw [Category.assoc, hR]
  let adj' : Bicategory.Adjunction (e₁.hom ≫ L₀ ≫ e₂.hom) R := hR' ▸ h1
  let eUnit' : 𝟙 X₁ ≅ (e₁.hom ≫ L₀ ≫ e₂.hom) ≫ R :=
    (eqToIso e₁.hom_inv_id.symm) ≪≫
    (Bicategory.whiskerLeftIso e₁.hom
      ((eqToIso (Category.id_comp e₁.inv).symm) ≪≫
        Bicategory.whiskerRightIso eUnit₀ e₁.inv)) ≪≫
    (eqToIso (by
      simp only [Category.assoc]
      rw [← hR, e₂.hom_inv_id_assoc]))
  exact ⟨adj', eUnit'⟩


private lemma isCartesianEdge_of_op_iso_left_s4 {E E' B : SSet.{u}} (q : E ⟶ B)
    (eIso : E.op ≅ E') (p' : E' ⟶ B.op)
    (hcomm : eIso.hom ≫ p' = SSet.opFunctor.map q)
    {u : E _⦋1⦌} (hu : IsCoCartesianEdge p' (eIso.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm u))) :
    IsCartesianEdge q u := by
  unfold IsCoCartesianEdge at hu
  have hpb : IsPullback q
      ((SSet.opFunctorCompOpFunctorIso.app E).inv ≫ SSet.opFunctor.map eIso.hom)
      (SSet.opFunctorCompOpFunctorIso.app B).inv
      (SSet.opFunctor.map p') := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Category.assoc, ← Functor.map_comp, hcomm]
    exact (SSet.opFunctorCompOpFunctorIso.inv.naturality q).symm
  have harg : ((SSet.opFunctorCompOpFunctorIso.app E).inv ≫
      SSet.opFunctor.map eIso.hom).app (op ⦋1⦌) u =
      SSet.opObjEquiv.symm (eIso.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm u)) := rfl
  exact IsCartesianEdge.of_pullback hpb (harg.symm ▸ hu)


private def squareTopHorizInclusion_s4 : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (C := SquareIndex.{u})
      (show (ULift.up ((0 : Fin 2), (0 : Fin 2)) : SquareIndex.{u}) ⟶
          ULift.up ((1 : Fin 2), (0 : Fin 2)) from
        homOfLE (show ((0 : Fin 2), (0 : Fin 2)) ≤ ((1 : Fin 2), (0 : Fin 2)) by decide)))

private lemma squareTopHoriz_comp_squareOpIso :
    SSet.opFunctor.{u}.map squareTopHorizInclusion_s4.{u} ≫ squareOpIso_s4.{u}.hom =
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).hom ≫ squareRightVertInclusion_s4.{u} := by
  rw [← Iso.inv_comp_eq]
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

private noncomputable def arrowEdgeOfTriangles_s4 (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌ :=
  SSet.yonedaEquiv
    (MonoidalClosed.curry
      (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.inv ≫
        squareDiagramOfTriangles σTop σBot h))

private lemma arrowVertexOfEdge_eq_diagramVertexOfMap_s4 {Q : SSet.QCat.{u}} (e : Q.obj _⦋1⦌) :
    arrowVertexOfEdge e =
      diagramVertexOfMap Q (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm e) := by
  unfold arrowVertexOfEdge diagramVertexOfMap
  rw [unitHomEquiv_eq_yonedaEquiv]
  congr 1

private lemma internalHomVertexMap_delta_s4 (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) (i : Fin 2) :
    internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i e) =
      (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).inv ≫
        ((Δ[1] : SSet.{u}) ◁ stdDelta0IsoUnit_s4.{u}.inv) ≫
        ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ i) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e) := by
  have h1 : SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e =
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i e) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)) = _
    rw [SSet.yonedaEquiv_symm_app]; rfl
  have h2 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm
      (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i e) =
      stdDelta0IsoUnit_s4.{u}.inv ≫ SSet.stdSimplex.δ i ≫
        SSet.yonedaEquiv.symm e := by
    rw [h1]
    have hy := yonedaEquiv_symm_eq_stdDelta0_comp_unitHomEquiv_symm
      (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ i e)
    rw [hy, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  unfold internalHomVertexMap MonoidalClosed.uncurry'
  rw [h2, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]

private lemma internalHomVertexMap_injective_s4 (Q : SSet.QCat.{u}) (K : SSet.{u}) :
    Function.Injective (internalHomVertexMap K Q.obj) := by
  intro a b h
  have h1 := congrArg (diagramVertexOfMap Q K) h
  simpa [diagramVertexOfMap_internalHomVertexMap] using h1

private lemma arrowEdgeOfTriangles_s4_src (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) (arrowEdgeOfTriangles_s4 Q σTop σBot h) =
      arrowVertexOfEdge (Q.obj.δ (2 : Fin 3) σTop) := by
  rw [arrowVertexOfEdge_eq_diagramVertexOfMap_s4]
  apply (internalHomVertexMap_injective_s4 Q (Δ[1] : SSet.{u}))
  rw [internalHomVertexMap_delta_s4, internalHomVertexMap_diagramVertexOfMap]
  unfold arrowEdgeOfTriangles_s4
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hpath : (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ stdDelta0IsoUnit_s4.{u}.inv) ≫
      ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.inv =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  erw [hpath]
  rw [Category.assoc,
    squareUpperTriangleInclusion_comp_squareDiagramOfTriangles]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv.symm σTop).app (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 2)) = _
  rw [SSet.yonedaEquiv_symm_app]; rfl

private lemma arrowEdgeOfTriangles_s4_tgt (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) (arrowEdgeOfTriangles_s4 Q σTop σBot h) =
      arrowVertexOfEdge (Q.obj.δ (0 : Fin 3) σBot) := by
  rw [arrowVertexOfEdge_eq_diagramVertexOfMap_s4]
  apply (internalHomVertexMap_injective_s4 Q (Δ[1] : SSet.{u}))
  rw [internalHomVertexMap_delta_s4, internalHomVertexMap_diagramVertexOfMap]
  unfold arrowEdgeOfTriangles_s4
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hpath : (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ stdDelta0IsoUnit_s4.{u}.inv) ≫
      ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.inv =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  erw [hpath]
  rw [Category.assoc,
    squareLowerTriangleInclusion_comp_squareDiagramOfTriangles]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv.symm σBot).app (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)) = _
  rw [SSet.yonedaEquiv_symm_app]; rfl

private lemma arrowEdgeOfTriangles_s4_ev0 (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex0).app (op ⦋1⦌)
        (arrowEdgeOfTriangles_s4 Q σTop σBot h) = Q.obj.δ (2 : Fin 3) σBot := by
  conv_lhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (arrowEdgeOfTriangles_s4 Q σTop σBot h)]
  rw [← SSet.yonedaEquiv_comp, comp_internalHomEvaluationAtVertex_s4]
  unfold arrowEdgeOfTriangles_s4
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hpath : (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv ≫
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.inv =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [← Category.assoc, ← Category.assoc]
  erw [hpath]
  rw [Category.assoc,
    squareLowerTriangleInclusion_comp_squareDiagramOfTriangles, SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv.symm σBot).app (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 2)) = _
  rw [SSet.yonedaEquiv_symm_app]; rfl

private lemma arrowEdgeOfTriangles_s4_ev1 (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌)
        (arrowEdgeOfTriangles_s4 Q σTop σBot h) = Q.obj.δ (0 : Fin 3) σTop := by
  conv_lhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (arrowEdgeOfTriangles_s4 Q σTop σBot h)]
  rw [← SSet.yonedaEquiv_comp, comp_internalHomEvaluationAtVertex_s4]
  unfold arrowEdgeOfTriangles_s4
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hpath : (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv ≫
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.inv =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  rw [← Category.assoc, ← Category.assoc]
  erw [hpath]
  rw [Category.assoc,
    squareUpperTriangleInclusion_comp_squareDiagramOfTriangles, SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv.symm σTop).app (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)) = _
  rw [SSet.yonedaEquiv_symm_app]; rfl

private lemma ihom_edgeIsEquivalence_of_pointwise_s4 {K : SSet.{u}} [SSet.Quasicategory K]
    {Q : SSet.QCat.{u}} {v₀ v₁ : (ihom K).obj Q.obj _⦋0⦌}
    (e : SSet.Edge v₀ v₁)
    (h : ∀ k : K _⦋0⦌, EdgeIsEquivalence (e.map (internalHomEvaluationAtVertex K Q.obj k))) :
    EdgeIsEquivalence e := by
  let KQ : SSet.QCat.{u} := ⟨K, inferInstance⟩
  let f : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₀))
  let g : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₁))
  have hf : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom) = v₀ := by
    change SSet.unitHomEquiv ((ihom K).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₀))) = v₀
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hg : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom) = v₁ := by
    change SSet.unitHomEquiv ((ihom K).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₁))) = v₁
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.mk e.edge (e.src_eq.trans hf.symm) (e.tgt_eq.trans hg.symm)
  have he' : EdgeIsEquivalence e' := (internalHomEdge_isEquivalence_iff_pointwise e').2 (fun k ↦ by
    refine edgeIsEquivalence_of_edge_eq_s4 _ (e.map (internalHomEvaluationAtVertex K Q.obj k)) ?_ (h k)
    exact SSet.Edge.castEndpoints_edge _ _ _)
  exact edgeIsEquivalence_of_edge_eq_s4 _ e' rfl he'

private lemma exists_edge_of_hoHom_s4 {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌} (f : homotopyObject x ⟶ homotopyObject y) :
    ∃ e : SSet.Edge x y, edgeHomotopyClass e = f := by
  obtain ⟨e₂, he₂⟩ := homotopyCategory_homMk_surjective_of_quasicategory f
  exact ⟨SSet.Edge.ofTruncated e₂, he₂⟩

private lemma exists_arrowEdgeOfHoSquare_s4 (Q : SSet.QCat.{u})
    {x₀₀ x₁₀ x₀₁ x₁₁ : Q.obj _⦋0⦌}
    (eTop : SSet.Edge x₀₀ x₁₀) (eBot : SSet.Edge x₀₁ x₁₁)
    (eLeft : SSet.Edge x₀₀ x₀₁) (eRight : SSet.Edge x₁₀ x₁₁)
    (hcomm : edgeHomotopyClass eTop ≫ edgeHomotopyClass eRight =
      edgeHomotopyClass eLeft ≫ edgeHomotopyClass eBot) :
    ∃ e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌,
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e = arrowVertexOfEdge eTop.edge ∧
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e = arrowVertexOfEdge eBot.edge ∧
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex0).app (op ⦋1⦌) e =
        eLeft.edge ∧
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) e =
        eRight.edge := by
  obtain ⟨eDiag, heDiag⟩ := exists_edge_of_hoHom_s4 (Q := Q.obj)
    (edgeHomotopyClass eTop ≫ edgeHomotopyClass eRight)
  have cTop : SSet.Edge.CompStruct eTop eRight eDiag :=
    compStructOfHomotopyCompEq eTop eRight eDiag heDiag.symm
  have cBot : SSet.Edge.CompStruct eLeft eBot eDiag :=
    compStructOfHomotopyCompEq eLeft eBot eDiag (hcomm.symm.trans heDiag.symm)
  have h1 : Q.obj.δ (1 : Fin 3) cTop.simplex = Q.obj.δ (1 : Fin 3) cBot.simplex :=
    cTop.d₁.trans cBot.d₁.symm
  refine ⟨arrowEdgeOfTriangles_s4 Q cTop.simplex cBot.simplex h1, ?_, ?_, ?_, ?_⟩
  · rw [arrowEdgeOfTriangles_s4_src, cTop.d₂]
  · rw [arrowEdgeOfTriangles_s4_tgt, cBot.d₀]
  · rw [arrowEdgeOfTriangles_s4_ev0, cBot.d₂]
  · rw [arrowEdgeOfTriangles_s4_ev1, cTop.d₀]

private def pullbackCornerLeftLeg_s4 (Q : SSet.QCat.{u})
    (v : (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).obj _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (pullbackCornerLeftInclusion.{u} ≫
    internalHomVertexMap PullbackCornerShape.{u} Q.obj v)

private def pullbackCornerRightLeg_s4 (Q : SSet.QCat.{u})
    (v : (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).obj _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (pullbackCornerRightInclusion.{u} ≫
    internalHomVertexMap PullbackCornerShape.{u} Q.obj v)

private def squareTopHorizEdge_s4 (Q : SSet.QCat.{u})
    (v : (functorQCat SquareShape.{u} Q
      (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj _⦋0⦌) : Q.obj _⦋1⦌ :=
  SSet.yonedaEquiv (squareTopHorizInclusion_s4.{u} ≫
    internalHomVertexMap SquareShape.{u} Q.obj v)

private lemma pullbackCornerVertex_eq_of_legs_s4 (Q : SSet.QCat.{u})
    {v₁ v₂ : (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).obj _⦋0⦌}
    (hL : pullbackCornerLeftLeg_s4 Q v₁ = pullbackCornerLeftLeg_s4 Q v₂)
    (hR : pullbackCornerRightLeg_s4 Q v₁ = pullbackCornerRightLeg_s4 Q v₂) :
    v₁ = v₂ := by
  rw [← diagramVertexOfMap_internalHomVertexMap Q PullbackCornerShape.{u} v₁,
      ← diagramVertexOfMap_internalHomVertexMap Q PullbackCornerShape.{u} v₂]
  congr 1
  apply pullbackCornerShape_isPushout.{u}.hom_ext
  · exact SSet.yonedaEquiv.injective hL
  · exact SSet.yonedaEquiv.injective hR

private noncomputable def transposeArrowEdge_s4 (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj :=
  MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e))

private lemma delta0_comp_transposeArrowEdge_s4 (Q : SSet.QCat.{u})
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ transposeArrowEdge_s4 Q e =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) e)) := by
  unfold arrowVertexOfEdge
  rw [unitHomEquiv_eq_yonedaEquiv, Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  unfold transposeArrowEdge_s4 MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e]
  rw [← SSet.yonedaEquiv_comp, comp_internalHomEvaluationAtVertex_s4, Equiv.symm_apply_apply]
  have hmap : ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫
      (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
      ((Δ[1] : SSet.{u}) ◁ stdDelta0IsoUnit_s4.{u}.hom) ≫
      (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).hom ≫
      (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv ≫
      ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.tensorHom_fst]
      have h0 : stdDelta0IsoUnit_s4.{u}.hom ≫
          (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 =
          SSet.stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        rw [← unitHomEquiv_eq_yonedaEquiv, Equiv.apply_symm_apply]
        apply ULift.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
      have hterm : SemiCartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
          stdDelta0IsoUnit_s4.{u}.hom =
          ((Δ[1] : SSet.{u}) ◁ stdDelta0IsoUnit_s4.{u}.hom) ≫
          (MonoidalCategory.rightUnitor (Δ[1] : SSet.{u})).hom ≫
          (MonoidalCategory.leftUnitor (Δ[1] : SSet.{u})).inv ≫
          SemiCartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
      rw [← h0, ← Category.assoc, hterm, Category.assoc, Category.assoc, Category.assoc]
    · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.leftUnitor_inv_snd, Category.comp_id]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      rfl
  rw [← Category.assoc ((Δ[1] : SSet.{u}) ◁ _), hmap]
  simp only [Category.assoc]

private noncomputable def pullbackCornerEdgeOfArrowEdges_s4 (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (heq : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eR) :
    ((ihom PullbackCornerShape.{u}).obj Q.obj) _⦋1⦌ :=
  let d : PullbackCornerShape.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj :=
    pullbackCornerShape_isPushout.{u}.desc
      (transposeArrowEdge_s4 Q eL)
      (transposeArrowEdge_s4 Q eR)
      (by rw [delta0_comp_transposeArrowEdge_s4, delta0_comp_transposeArrowEdge_s4, heq])
  SSet.yonedaEquiv
    (MonoidalClosed.curry ((β_ PullbackCornerShape.{u} (Δ[1] : SSet.{u})).hom ≫
      MonoidalClosed.uncurry d))

private lemma uncurry_comp_pre_s4 {K' K : SSet.{u}} (j : K' ⟶ K) (Q : SSet.{u})
    (f : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q) :
    MonoidalClosed.uncurry (f ≫ (MonoidalClosed.pre j).app Q) =
      (j ▷ (Δ[1] : SSet.{u})) ≫ MonoidalClosed.uncurry f := by
  rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalClosed.uncurry_eq ((MonoidalClosed.pre j).app Q), MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalClosed.uncurry_eq]

private lemma pullbackCornerEdgeOfArrowEdges_pre_left_s4 (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (heq : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eR) :
    ((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).app (op ⦋1⦌)
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq) = eL := by
  unfold pullbackCornerEdgeOfArrowEdges_s4
  rw [← SSet.yonedaEquiv_comp]
  conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv eL]
  apply congrArg SSet.yonedaEquiv
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_comp_pre_s4, MonoidalClosed.uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, pullbackCornerShape_isPushout.{u}.inl_desc]
  unfold transposeArrowEdge_s4
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc,
    SymmetricCategory.symmetry _ _, Category.id_comp]

private lemma pullbackCornerEdgeOfArrowEdges_pre_right_s4 (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (heq : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eR) :
    ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).app (op ⦋1⦌)
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq) = eR := by
  unfold pullbackCornerEdgeOfArrowEdges_s4
  rw [← SSet.yonedaEquiv_comp]
  conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv eR]
  apply congrArg SSet.yonedaEquiv
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_comp_pre_s4, MonoidalClosed.uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, pullbackCornerShape_isPushout.{u}.inr_desc]
  unfold transposeArrowEdge_s4
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc,
    SymmetricCategory.symmetry _ _, Category.id_comp]

private lemma pullbackCornerEdgeOfArrowEdges_legs_src_s4 (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (heq : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eR) :
    pullbackCornerLeftLeg_s4 Q (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
        (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) eL))) ∧
    pullbackCornerRightLeg_s4 Q (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
        (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) eR))) := by
  constructor
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (1 : Fin 2)).op)
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)
    change ((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2)
        (((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).app (op ⦋1⦌)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) at hnat
    rw [pullbackCornerEdgeOfArrowEdges_pre_left_s4] at hnat
    unfold pullbackCornerLeftLeg_s4
    rw [← internalHomVertexMap_functorQCatRestriction Q pullbackCornerLeftInclusion.{u}]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
      (((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌) _)) = _
    rw [hnat]; rfl
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (1 : Fin 2)).op)
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)
    change ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (1 : Fin 2)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2)
        (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).app (op ⦋1⦌)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) at hnat
    rw [pullbackCornerEdgeOfArrowEdges_pre_right_s4] at hnat
    unfold pullbackCornerRightLeg_s4
    rw [← internalHomVertexMap_functorQCatRestriction Q pullbackCornerRightInclusion.{u}]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
      (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌) _)) = _
    rw [hnat]; rfl

private lemma pullbackCornerEdgeOfArrowEdges_legs_tgt_s4 (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (heq : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eR) :
    pullbackCornerLeftLeg_s4 Q (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
        (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) eL))) ∧
    pullbackCornerRightLeg_s4 Q (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
        (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) eR))) := by
  constructor
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (0 : Fin 2)).op)
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)
    change ((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2)
        (((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).app (op ⦋1⦌)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) at hnat
    rw [pullbackCornerEdgeOfArrowEdges_pre_left_s4] at hnat
    unfold pullbackCornerLeftLeg_s4
    rw [← internalHomVertexMap_functorQCatRestriction Q pullbackCornerLeftInclusion.{u}]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
      (((MonoidalClosed.pre pullbackCornerLeftInclusion.{u}).app Q.obj).app (op ⦋0⦌) _)) = _
    rw [hnat]; rfl
  · have hnat := ConcreteCategory.congr_hom
      (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).naturality
        (SimplexCategory.δ (0 : Fin 2)).op)
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)
    change ((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌)
        (((ihom PullbackCornerShape.{u}).obj Q.obj).δ (0 : Fin 2)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) =
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2)
        (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).app (op ⦋1⦌)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) at hnat
    rw [pullbackCornerEdgeOfArrowEdges_pre_right_s4] at hnat
    unfold pullbackCornerRightLeg_s4
    rw [← internalHomVertexMap_functorQCatRestriction Q pullbackCornerRightInclusion.{u}]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
      (((MonoidalClosed.pre pullbackCornerRightInclusion.{u}).app Q.obj).app (op ⦋0⦌) _)) = _
    rw [hnat]; rfl

private lemma pullbackCornerEdgeOfArrowEdges_eval_s4 (Q : SSet.QCat.{u})
    (eL eR : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (heq : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eL =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eR)
    (k : PullbackCornerShape.{u} _⦋0⦌) :
    (internalHomEvaluationAtVertex PullbackCornerShape.{u} Q.obj k).app (op ⦋1⦌)
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq) =
    match (k.obj 0).down with
    | .one => (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex1).app (op ⦋1⦌) eL
    | .left => (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex0).app (op ⦋1⦌) eL
    | .right => (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj stdSimplex1Vertex0).app (op ⦋1⦌) eR := by
  have heval_pre : ∀ {j : (Δ[1] : SSet.{u}) ⟶ PullbackCornerShape.{u}} (v : (Δ[1] : SSet.{u}) _⦋0⦌),
      (internalHomEvaluationAtVertex PullbackCornerShape.{u} Q.obj
        (j.app (op ⦋0⦌) v)).app (op ⦋1⦌)
        (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq) =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj v).app (op ⦋1⦌)
        (((MonoidalClosed.pre j).app Q.obj).app (op ⦋1⦌)
          (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)) := by
    intro j v
    conv_lhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
      (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq)]
    conv_rhs =>
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
        (pullbackCornerEdgeOfArrowEdges_s4 Q eL eR heq),
        ← SSet.yonedaEquiv_comp,
        ← SSet.yonedaEquiv_comp]
    rw [← SSet.yonedaEquiv_comp,
      comp_internalHomEvaluationAtVertex_s4, comp_internalHomEvaluationAtVertex_s4,
      uncurry_comp_pre_s4]
    have hv : (SSet.unitHomEquiv PullbackCornerShape.{u}).symm (j.app (op ⦋0⦌) v) =
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm v ≫ j := by
      apply (SSet.unitHomEquiv PullbackCornerShape.{u}).injective
      rw [Equiv.apply_symm_apply]
      change _ = j.app (op ⦋0⦌) ((SSet.unitHomEquiv (Δ[1] : SSet.{u}))
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm v))
      rw [Equiv.apply_symm_apply]
    rw [hv, ← Category.assoc, ← Category.assoc]
    congr 2
  have hk_cases : (∃ (_ : (k.obj 0).down = .one), k = pullbackCornerLeftInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1) ∨
      (∃ (_ : (k.obj 0).down = .left), k = pullbackCornerLeftInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex0) ∨
      (∃ (_ : (k.obj 0).down = .right), k = pullbackCornerRightInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex0) := by
    cases hk : (k.obj 0).down with
    | none =>
        left; refine ⟨rfl, ?_⟩
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases i; exact ULift.ext hk
    | some p =>
        cases p with
        | left =>
            right; left; refine ⟨rfl, ?_⟩
            refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            fin_cases i; exact ULift.ext hk
        | right =>
            right; right; refine ⟨rfl, ?_⟩
            refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            fin_cases i; exact ULift.ext hk
  rcases hk_cases with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · simp only [h1]; rw [heval_pre, pullbackCornerEdgeOfArrowEdges_pre_left_s4]
  · simp only [h1]; rw [heval_pre, pullbackCornerEdgeOfArrowEdges_pre_left_s4]
  · simp only [h1]; rw [heval_pre, pullbackCornerEdgeOfArrowEdges_pre_right_s4]

private lemma squareTopHorizEdge_equiv_iff_of_squareEdge_s4 (Q : SSet.QCat.{u})
    (e_sq : ((ihom SquareShape.{u}).obj Q.obj) _⦋1⦌)
    (he_sq : EdgeIsEquivalence (SSet.Edge.mk' e_sq)) :
    EdgeIsEquivalence (SSet.Edge.mk' (squareTopHorizEdge_s4 Q
      (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq))) ↔
    EdgeIsEquivalence (SSet.Edge.mk' (squareTopHorizEdge_s4 Q
      (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq))) := by
  let resT : ((ihom SquareShape.{u}).obj Q.obj) ⟶ ((ihom (Δ[1] : SSet.{u})).obj Q.obj) :=
    (MonoidalClosed.pre squareTopHorizInclusion_s4.{u}).app Q.obj
  let e_arr : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌ := resT.app (op ⦋1⦌) e_sq
  have he_arr : EdgeIsEquivalence (SSet.Edge.mk' e_arr) :=
    edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' e_arr) ((SSet.Edge.mk' e_sq).map resT) rfl
      (he_sq.map resT)
  have hiff := arrowEquiv_tgt_iff_src e_arr he_arr
  have hsrc : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_arr))) =
      squareTopHorizEdge_s4 Q (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq) := by
    have hnat := ConcreteCategory.congr_hom
      (resT.naturality (SimplexCategory.δ (1 : Fin 2)).op) e_sq
    change resT.app (op ⦋0⦌) (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq) =
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_arr at hnat
    unfold squareTopHorizEdge_s4
    rw [← internalHomVertexMap_functorQCatRestriction Q squareTopHorizInclusion_s4.{u}]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
      (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e_arr)) =
      SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
        (resT.app (op ⦋0⦌) (((ihom SquareShape.{u}).obj Q.obj).δ (1 : Fin 2) e_sq)))
    rw [hnat]
  have htgt : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_arr))) =
      squareTopHorizEdge_s4 Q (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq) := by
    have hnat := ConcreteCategory.congr_hom
      (resT.naturality (SimplexCategory.δ (0 : Fin 2)).op) e_sq
    change resT.app (op ⦋0⦌) (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq) =
      ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_arr at hnat
    unfold squareTopHorizEdge_s4
    rw [← internalHomVertexMap_functorQCatRestriction Q squareTopHorizInclusion_s4.{u}]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
      (((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e_arr)) =
      SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj
        (resT.app (op ⦋0⦌) (((ihom SquareShape.{u}).obj Q.obj).δ (0 : Fin 2) e_sq)))
    rw [hnat]
  rw [hsrc, htgt] at hiff
  exact hiff

private lemma squareTopHorizEdge_postcomp_s4 {A B : SSet.QCat.{u}} (f : A ⟶ B)
    (v : (functorQCat SquareShape.{u} A (canonicalFunctorQuasicategory SquareShape.{u} A)).obj _⦋0⦌) :
    squareTopHorizEdge_s4 B ((functorQCatPostcomp SquareShape.{u} f).hom.app (op ⦋0⦌) v) =
      f.hom.app (op ⦋1⦌) (squareTopHorizEdge_s4 A v) := by
  unfold squareTopHorizEdge_s4
  rw [internalHomVertexMap_functorQCatPostcomp, ← Category.assoc, SSet.yonedaEquiv_comp]

private lemma yonedaEquiv_stdSimplexOpIso_inv_comp_op {Q : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ≫ SSet.opFunctor.map f) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv f) := by
  change SSet.opObjEquiv.symm (f.app (op ⦋1⦌) (SSet.opObjEquiv
    ((SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv.app (op ⦋1⦌) (ULift.up (𝟙 ⦋1⦌))))) =
    SSet.opObjEquiv.symm (f.app (op ⦋1⦌) (ULift.up (𝟙 ⦋1⦌)))
  congr 2
  apply ULift.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i <;> rfl

private lemma pullbackCornerRightInclusion_comp_pullbackCornerOpIso :
    pushoutCornerRightInclusion.{u} ≫ pullbackCornerOpIso_s4.{u}.inv =
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ≫
        SSet.opFunctor.map pullbackCornerRightInclusion.{u} := by
  rw [Iso.comp_inv_eq]
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

private lemma opQCatFunctorQCatPbIso_hom_rightLeg {Q : SSet.QCat.{u}}
    (cospan : (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).obj _⦋0⦌) :
    SSet.yonedaEquiv (pushoutCornerRightInclusion.{u} ≫
      internalHomVertexMap PushoutCornerShape.{u} (opQCat Q).obj
        ((opQCatFunctorQCatPbIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm cospan))) =
      SSet.opObjEquiv.symm (pullbackCornerRightLeg_s4 Q cospan) := by
  have h1 : internalHomVertexMap PushoutCornerShape.{u} (opQCat Q).obj
      ((opQCatFunctorQCatPbIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm cospan)) =
      pullbackCornerOpIso_s4.{u}.inv ≫
        SSet.opFunctor.map (internalHomVertexMap PullbackCornerShape.{u} Q.obj cospan) := by
    have hpre := internalHomVertexMap_functorQCatRestriction (opQCat Q)
      pullbackCornerOpIso_s4.{u}.inv
      ((ihomOpIso PullbackCornerShape.{u} Q.obj).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm cospan))
    change internalHomVertexMap PushoutCornerShape.{u} (opQCat Q).obj
        ((functorQCatRestriction pullbackCornerOpIso_s4.{u}.inv (opQCat Q)).hom.app (op ⦋0⦌)
          ((ihomOpIso PullbackCornerShape.{u} Q.obj).hom.app (op ⦋0⦌)
            (SSet.opObjEquiv.symm cospan))) = _
    rw [hpre]
    congr 1
  rw [h1, ← Category.assoc, pullbackCornerRightInclusion_comp_pullbackCornerOpIso,
    Category.assoc, ← Functor.map_comp]
  exact yonedaEquiv_stdSimplexOpIso_inv_comp_op _

private lemma opQCatFunctorQCatSqIso_hom_rightVert {Q : SSet.QCat.{u}}
    (sqV : (functorQCat SquareShape.{u} Q
      (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj _⦋0⦌) :
    SSet.yonedaEquiv (squareRightVertInclusion_s4.{u} ≫
      internalHomVertexMap SquareShape.{u} (opQCat Q).obj
        ((opQCatFunctorQCatSqIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm sqV))) =
      SSet.opObjEquiv.symm (squareTopHorizEdge_s4 Q sqV) := by
  have h2 : internalHomVertexMap SquareShape.{u} (opQCat Q).obj
      ((opQCatFunctorQCatSqIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm sqV)) =
      squareOpIso_s4.{u}.inv ≫
        SSet.opFunctor.map (internalHomVertexMap SquareShape.{u} Q.obj sqV) := by
    have hpre := internalHomVertexMap_functorQCatRestriction (opQCat Q)
      squareOpIso_s4.{u}.inv
      ((ihomOpIso SquareShape.{u} Q.obj).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm sqV))
    change internalHomVertexMap SquareShape.{u} (opQCat Q).obj
        ((functorQCatRestriction squareOpIso_s4.{u}.inv (opQCat Q)).hom.app (op ⦋0⦌)
          ((ihomOpIso SquareShape.{u} Q.obj).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm sqV))) = _
    rw [hpre]
    congr 1
  rw [h2, ← Category.assoc]
  have htop : squareRightVertInclusion_s4.{u} ≫ squareOpIso_s4.{u}.inv =
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ≫
        SSet.opFunctor.map squareTopHorizInclusion_s4.{u} := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, squareTopHoriz_comp_squareOpIso]
  rw [htop, Category.assoc, ← Functor.map_comp]
  exact yonedaEquiv_stdSimplexOpIso_inv_comp_op _

private lemma pullbackKanExtension_topHoriz_isEquivalence_of_cospanRightLeg_isEquivalence
    (Q : SSet.QCat.{u})
    {R_pb : functorQCat PullbackCornerShape.{u} Q (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q) ⟶
      functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)}
    (adj : Bicategory.Adjunction
      (functorQCatRestriction pullbackCornerInclusion.{u} Q) R_pb)
    (eCounit :
      letI : Category
          (functorQCat PullbackCornerShape.{u} Q (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q) ⟶
            functorQCat PullbackCornerShape.{u} Q (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)) :=
        SSet.QCat.bicategory.homCategory _ _
      R_pb ≫ functorQCatRestriction pullbackCornerInclusion.{u} Q ≅
        𝟙 (functorQCat PullbackCornerShape.{u} Q (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)))
    (cospan : (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).obj _⦋0⦌)
    (hcospanR : EdgeIsEquivalence (SSet.Edge.mk' (pullbackCornerRightLeg_s4 Q cospan))) :
    EdgeIsEquivalence (SSet.Edge.mk' (squareTopHorizEdge_s4 Q (R_pb.hom.app (op ⦋0⦌) cospan))) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let : Category
      (opQCat (functorQCat PullbackCornerShape.{u} Q
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)) ⟶
        opQCat (functorQCat PullbackCornerShape.{u} Q
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q))) :=
    SSet.QCat.bicategory.homCategory _ _
  let eUnit_op0 : 𝟙 (opQCat (functorQCat PullbackCornerShape.{u} Q
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q))) ≅
      opQCatMap R_pb ≫ opQCatMap (functorQCatRestriction pullbackCornerInclusion.{u} Q) :=
    (eqToIso (opQCatMap_id _)).symm ≪≫ (twoIsoOp eCounit).symm ≪≫
      eqToIso (opQCatMap_comp R_pb (functorQCatRestriction pullbackCornerInclusion.{u} Q))
  let ⟨adj_op, eUnit_op⟩ := conjugateAdjunction_s4 (opQCat_adjunction adj)
    (opQCatFunctorQCatPbIso Q).symm (opQCatFunctorQCatSqIso Q) eUnit_op0
    (opQCatMap_pullbackRestriction_conj Q)
  let L_op := (opQCatFunctorQCatPbIso Q).inv ≫ opQCatMap R_pb ≫ (opQCatFunctorQCatSqIso Q).hom
  let span_op := (opQCatFunctorQCatPbIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm cospan)
  have hres := pushoutKanExtension_rightVert_isEquivalence_of_spanRightLeg_isEquivalence
    (opQCat Q) L_op adj_op eUnit_op span_op (by
      refine edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _)
        (edgeOp (SSet.Edge.mk' (pullbackCornerRightLeg_s4 Q cospan))) ?_ hcospanR.op
      have hR_eq : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (C := PushoutCornerIndex.{u})
          (show (ULift.up WalkingSpan.zero : PushoutCornerIndex.{u}) ⟶ ULift.up WalkingSpan.right from
            WalkingSpan.Hom.snd)) = pushoutCornerRightInclusion.{u} := by
        apply SSet.yonedaEquiv.injective
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
        fin_cases i <;> rfl
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (C := PushoutCornerIndex.{u})
          (show (ULift.up WalkingSpan.zero : PushoutCornerIndex.{u}) ⟶ ULift.up WalkingSpan.right from
            WalkingSpan.Hom.snd)) ≫
        internalHomVertexMap PushoutCornerShape.{u} (opQCat Q).obj
          ((opQCatFunctorQCatPbIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm cospan))) =
        SSet.opObjEquiv.symm (pullbackCornerRightLeg_s4 Q cospan)
      rw [hR_eq]
      exact opQCatFunctorQCatPbIso_hom_rightLeg cospan)
  have hL_eq : L_op.hom.app (op ⦋0⦌) span_op =
      (opQCatFunctorQCatSqIso Q).hom.hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (R_pb.hom.app (op ⦋0⦌) cospan)) := by
    change (opQCatFunctorQCatSqIso Q).hom.hom.app (op ⦋0⦌)
        ((opQCatMap R_pb).hom.app (op ⦋0⦌)
          ((opQCatFunctorQCatPbIso Q).inv.hom.app (op ⦋0⦌)
            ((opQCatFunctorQCatPbIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm cospan)))) = _
    have hinv : (opQCatFunctorQCatPbIso Q).inv.hom.app (op ⦋0⦌)
        ((opQCatFunctorQCatPbIso Q).hom.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm cospan)) =
        SSet.opObjEquiv.symm cospan :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun g :
          opQCat (functorQCat PullbackCornerShape.{u} Q (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)) ⟶
          opQCat (functorQCat PullbackCornerShape.{u} Q (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)) ↦ g.hom)
          (opQCatFunctorQCatPbIso Q).hom_inv_id) (op ⦋0⦌)) _
    rw [hinv]
    rfl
  have hres' : EdgeIsEquivalence (SSet.Edge.mk' (SSet.opObjEquiv.symm
      (squareTopHorizEdge_s4 Q (R_pb.hom.app (op ⦋0⦌) cospan)))) := by
    refine edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) ?_ hres
    rw [← opQCatFunctorQCatSqIso_hom_rightVert, ← hL_eq]
    rfl
  have hres'' := (hres'.op).map (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom
  exact edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _)
    ((edgeOp (SSet.Edge.mk' (SSet.opObjEquiv.symm (squareTopHorizEdge_s4 Q (R_pb.hom.app (op ⦋0⦌) cospan))))).map
      (SSet.opFunctorCompOpFunctorIso.app Q.obj).hom)
    rfl hres''

private lemma arrowVertexOfEdge_eval_eq_s4 {Q : SSet.QCat.{u}} (e : Q.obj _⦋1⦌) :
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm (arrowVertexOfEdge e))) = e := by
  unfold arrowVertexOfEdge
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry', Equiv.apply_symm_apply]

private lemma edgeIsEquivalence_of_isIso_ho_s4 {Q : SSet.QCat.{u}} [SSet.Quasicategory Q.obj]
    {x y : Q.obj _⦋0⦌} (e : SSet.Edge x y) (h : IsIso (edgeHomotopyClass e)) :
    EdgeIsEquivalence e := h

private lemma edgeIsEquivalence_id_s4 {Q : SSet.QCat.{u}} [SSet.Quasicategory Q.obj]
    (x : Q.obj _⦋0⦌) :
    EdgeIsEquivalence (SSet.Edge.id x) := by
  show IsIso (edgeHomotopyClass (SSet.Edge.id x))
  rw [show edgeHomotopyClass (SSet.Edge.id x) = 𝟙 (homotopyObject x) from by
    change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id x).toTruncated = 𝟙 _
    rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]]
  infer_instance

private theorem directDG_pullbackKanExtension_topHoriz_inverts_of_saturated
    (R_pb : functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat))
    (adj : Bicategory.Adjunction
      (pullbackRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat))
      R_pb)
    (eCounit :
      letI : Category
          (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat) ⟶
            functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGHomotopyCoherentNerveQCat)) :=
        SSet.QCat.bicategory.homCategory _ _
      R_pb ≫
          pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat) ≅ 𝟙 _)
    (hPbInv : InvertsMarkedEdges
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (R_pb ≫ functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (cospan : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory PullbackCornerShape.{1}
        directDGHomotopyCoherentNerveQCat)).obj _⦋0⦌)
    (hw : (UnderSliceLeftRoofFactorization.saturatedEdgeMarking
        directDGCoherentNerveToLocalizedQCatMap).marked
      (pullbackCornerRightLeg_s4 directDGHomotopyCoherentNerveQCat cospan)) :
    EdgeIsEquivalence
      (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCat.app (op ⦋1⦌)
        (squareTopHorizEdge_s4 directDGHomotopyCoherentNerveQCat (R_pb.hom.app (op ⦋0⦌) cospan)))) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let α := pullbackCornerLeftLeg_s4 A cospan
  let w := pullbackCornerRightLeg_s4 A cospan
  have hαw_tgt : A.obj.δ (0 : Fin 2) α = A.obj.δ (0 : Fin 2) w := by
    unfold α w pullbackCornerLeftLeg_s4 pullbackCornerRightLeg_s4
    rw [delta_yonedaEquiv_s4, delta_yonedaEquiv_s4, ← Category.assoc, ← Category.assoc,
      pullbackCornerShape_isPushout.{1}.w]
  obtain ⟨m, hm, ⟨iso_wm⟩⟩ :=
    UnderSliceLeftRoofClosure.saturatedEdgeMarking_directDG_exists_marked_arrowIso w hw
  let x := A.obj.δ (1 : Fin 2) α
  let y := A.obj.δ (1 : Fin 2) w
  let z := A.obj.δ (0 : Fin 2) w
  let y' := A.obj.δ (1 : Fin 2) m
  let z' := A.obj.δ (0 : Fin 2) m
  let φ₀ : homotopyObject y ≅ homotopyObject y' := Arrow.leftFunc.mapIso iso_wm
  let φ₂ : homotopyObject z ≅ homotopyObject z' := Arrow.rightFunc.mapIso iso_wm
  have hcomm_wm : edgeHomotopyClass (SSet.Edge.mk' w) ≫ φ₂.hom =
      φ₀.hom ≫ edgeHomotopyClass (SSet.Edge.mk' m) := iso_wm.hom.w.symm
  obtain ⟨e_φ₀, he_φ₀⟩ := exists_edge_of_hoHom_s4 (Q := A.obj) φ₀.hom
  obtain ⟨e_φ₂, he_φ₂⟩ := exists_edge_of_hoHom_s4 (Q := A.obj) φ₂.hom
  let e_α : SSet.Edge x z := SSet.Edge.mk α rfl hαw_tgt
  obtain ⟨e_α', he_α'⟩ := exists_edge_of_hoHom_s4 (Q := A.obj) (edgeHomotopyClass e_α ≫ φ₂.hom)
  let e_idx : SSet.Edge x x := SSet.Edge.id x
  let e_idz' : SSet.Edge z' z' := SSet.Edge.id z'
  have hcomm_L : edgeHomotopyClass e_α ≫ edgeHomotopyClass e_φ₂ =
      edgeHomotopyClass e_idx ≫ edgeHomotopyClass e_α' := by
    rw [he_φ₂, he_α']
    have hid : edgeHomotopyClass e_idx = 𝟙 (homotopyObject x) := by
      change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id x).toTruncated = 𝟙 _
      rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rw [hid, Category.id_comp]
  have hcomm_R : edgeHomotopyClass (SSet.Edge.mk' w) ≫ edgeHomotopyClass e_φ₂ =
      edgeHomotopyClass e_φ₀ ≫ edgeHomotopyClass (SSet.Edge.mk' m) := by
    rw [he_φ₀, he_φ₂]; exact hcomm_wm
  obtain ⟨e_L, hL_src, hL_tgt, hL_ev0, hL_ev1⟩ :=
    exists_arrowEdgeOfHoSquare_s4 A e_α e_α' e_idx e_φ₂ hcomm_L
  obtain ⟨e_R, hR_src, hR_tgt, hR_ev0, hR_ev1⟩ :=
    exists_arrowEdgeOfHoSquare_s4 A (SSet.Edge.mk' w) (SSet.Edge.mk' m) e_φ₀ e_φ₂ hcomm_R
  let e_cospan := pullbackCornerEdgeOfArrowEdges_s4 A e_L e_R (hL_ev1.trans hR_ev1.symm)
  have he_cospan_src : ((ihom PullbackCornerShape.{1}).obj A.obj).δ (1 : Fin 2) e_cospan = cospan := by
    apply pullbackCornerVertex_eq_of_legs_s4 A
    · rw [(pullbackCornerEdgeOfArrowEdges_legs_src_s4 A e_L e_R _).1, hL_src, arrowVertexOfEdge_eval_eq_s4]
      rfl
    · rw [(pullbackCornerEdgeOfArrowEdges_legs_src_s4 A e_L e_R _).2, hR_src, arrowVertexOfEdge_eval_eq_s4]
      rfl
  let cospan' := ((ihom PullbackCornerShape.{1}).obj A.obj).δ (0 : Fin 2) e_cospan
  have hcospan'_L : pullbackCornerLeftLeg_s4 A cospan' = e_α'.edge := by
    rw [(pullbackCornerEdgeOfArrowEdges_legs_tgt_s4 A e_L e_R _).1, hL_tgt, arrowVertexOfEdge_eval_eq_s4]
  have hcospan'_R : pullbackCornerRightLeg_s4 A cospan' = m := by
    rw [(pullbackCornerEdgeOfArrowEdges_legs_tgt_s4 A e_L e_R _).2, hR_tgt, arrowVertexOfEdge_eval_eq_s4]
    rfl
  have he_cospan_eq : EdgeIsEquivalence (SSet.Edge.mk' e_cospan) := by
    apply ihom_edgeIsEquivalence_of_pointwise_s4
    intro k
    have hev := pullbackCornerEdgeOfArrowEdges_eval_s4 A e_L e_R (hL_ev1.trans hR_ev1.symm) k
    cases hk : (k.obj 0).down with
    | none =>
        rw [hk] at hev
        refine edgeIsEquivalence_of_edge_eq_s4 _ e_φ₂ (hev.trans hL_ev1) ?_
        apply edgeIsEquivalence_of_isIso_ho_s4; rw [he_φ₂]; infer_instance
    | some p =>
        cases p with
        | left =>
            rw [hk] at hev
            refine edgeIsEquivalence_of_edge_eq_s4 _ e_idx (hev.trans hL_ev0) ?_
            exact edgeIsEquivalence_id_s4 x
        | right =>
            rw [hk] at hev
            refine edgeIsEquivalence_of_edge_eq_s4 _ e_φ₀ (hev.trans hR_ev0) ?_
            apply edgeIsEquivalence_of_isIso_ho_s4; rw [he_φ₀]; infer_instance
  have hcomm_μL : edgeHomotopyClass e_α' ≫ edgeHomotopyClass e_idz' =
      edgeHomotopyClass e_idx ≫ edgeHomotopyClass e_α' := by
    have h1 : edgeHomotopyClass e_idz' = 𝟙 (homotopyObject z') := by
      change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id z').toTruncated = 𝟙 _
      rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    have h2 : edgeHomotopyClass e_idx = 𝟙 (homotopyObject x) := by
      change SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id x).toTruncated = 𝟙 _
      rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rw [h1, h2, Category.comp_id, Category.id_comp]
  have hcomm_μR : edgeHomotopyClass (SSet.Edge.mk' m) ≫ edgeHomotopyClass e_idz' =
      edgeHomotopyClass (SSet.Edge.mk' m) ≫ edgeHomotopyClass e_idz' := rfl
  obtain ⟨μ_L, hμL_src, hμL_tgt, hμL_ev0, hμL_ev1⟩ :=
    exists_arrowEdgeOfHoSquare_s4 A e_α' e_α' e_idx e_idz' hcomm_μL
  obtain ⟨μ_R, hμR_src, hμR_tgt, hμR_ev0, hμR_ev1⟩ :=
    exists_arrowEdgeOfHoSquare_s4 A (SSet.Edge.mk' m) e_idz' (SSet.Edge.mk' m) e_idz' hcomm_μR
  let μ := pullbackCornerEdgeOfArrowEdges_s4 A μ_L μ_R (hμL_ev1.trans hμR_ev1.symm)
  let cospan₀ := ((ihom PullbackCornerShape.{1}).obj A.obj).δ (0 : Fin 2) μ
  have hμ_src : ((ihom PullbackCornerShape.{1}).obj A.obj).δ (1 : Fin 2) μ = cospan' := by
    apply pullbackCornerVertex_eq_of_legs_s4 A
    · rw [(pullbackCornerEdgeOfArrowEdges_legs_src_s4 A μ_L μ_R _).1, hμL_src,
        arrowVertexOfEdge_eval_eq_s4, hcospan'_L]
    · rw [(pullbackCornerEdgeOfArrowEdges_legs_src_s4 A μ_L μ_R _).2, hμR_src,
        arrowVertexOfEdge_eval_eq_s4, hcospan'_R]
      rfl
  have hcospan₀_R : pullbackCornerRightLeg_s4 A cospan₀ = A.obj.σ (0 : Fin 1) z' := by
    rw [(pullbackCornerEdgeOfArrowEdges_legs_tgt_s4 A μ_L μ_R _).2, hμR_tgt,
      arrowVertexOfEdge_eval_eq_s4]
    rfl
  have hμ_marked : (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1}).marked μ := by
    intro k
    have hev := pullbackCornerEdgeOfArrowEdges_eval_s4 A μ_L μ_R (hμL_ev1.trans hμR_ev1.symm) k
    change directDGCoherentNerveEdgeMarking.marked
      ((internalHomEvaluationAtVertex PullbackCornerShape.{1} A.obj k).app (op ⦋1⦌) μ)
    cases hk : (k.obj 0).down with
    | none =>
        rw [hk] at hev; rw [hev, hμL_ev1]
        exact directDGCoherentNerveEdgeMarking.id_marked z'
    | some p =>
        cases p with
        | left =>
            rw [hk] at hev; rw [hev, hμL_ev0]
            exact directDGCoherentNerveEdgeMarking.id_marked x
        | right =>
            rw [hk] at hev; rw [hev, hμR_ev0]
            exact hm
  have hcospan₀_th : EdgeIsEquivalence
      (SSet.Edge.mk' (squareTopHorizEdge_s4 A (R_pb.hom.app (op ⦋0⦌) cospan₀))) :=
    pullbackKanExtension_topHoriz_isEquivalence_of_cospanRightLeg_isEquivalence A
      adj eCounit cospan₀
      (edgeIsEquivalence_of_edge_eq_s4 _ e_idz' hcospan₀_R (edgeIsEquivalence_id_s4 z'))
  let F := (R_pb ≫ functorQCatPostcomp SquareShape.{1} ell).hom
  have hF_μ : EdgeIsEquivalence (SSet.Edge.mk' (F.app (op ⦋1⦌) μ)) :=
    edgeIsEquivalence_of_edge_eq_s4 _ ((SSet.Edge.mk' μ).map F) rfl (hPbInv μ hμ_marked)
  have hF_e : EdgeIsEquivalence (SSet.Edge.mk' (F.app (op ⦋1⦌) e_cospan)) :=
    edgeIsEquivalence_of_edge_eq_s4 _ ((SSet.Edge.mk' e_cospan).map F) rfl (he_cospan_eq.map F)
  have hF_δ1 : ∀ e, ((ihom SquareShape.{1}).obj L.obj).δ (1 : Fin 2) (F.app (op ⦋1⦌) e) =
      (functorQCatPostcomp SquareShape.{1} ell).hom.app (op ⦋0⦌)
        (R_pb.hom.app (op ⦋0⦌) (((ihom PullbackCornerShape.{1}).obj A.obj).δ (1 : Fin 2) e)) := fun e ↦
    (ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ (1 : Fin 2)).op) e).symm
  have hF_δ0 : ∀ e, ((ihom SquareShape.{1}).obj L.obj).δ (0 : Fin 2) (F.app (op ⦋1⦌) e) =
      (functorQCatPostcomp SquareShape.{1} ell).hom.app (op ⦋0⦌)
        (R_pb.hom.app (op ⦋0⦌) (((ihom PullbackCornerShape.{1}).obj A.obj).δ (0 : Fin 2) e)) := fun e ↦
    (ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ (0 : Fin 2)).op) e).symm
  have hiff_μ := squareTopHorizEdge_equiv_iff_of_squareEdge_s4 L (F.app (op ⦋1⦌) μ) hF_μ
  rw [hF_δ1 μ, hF_δ0 μ, hμ_src, squareTopHorizEdge_postcomp_s4, squareTopHorizEdge_postcomp_s4] at hiff_μ
  have hiff_e := squareTopHorizEdge_equiv_iff_of_squareEdge_s4 L (F.app (op ⦋1⦌) e_cospan) hF_e
  rw [hF_δ1 e_cospan, hF_δ0 e_cospan, he_cospan_src,
    squareTopHorizEdge_postcomp_s4, squareTopHorizEdge_postcomp_s4] at hiff_e
  have hcospan₀_L' : EdgeIsEquivalence (SSet.Edge.mk'
      (ell.hom.app (op ⦋1⦌) (squareTopHorizEdge_s4 A (R_pb.hom.app (op ⦋0⦌) cospan₀)))) :=
    edgeIsEquivalence_of_edge_eq_s4 _
      ((SSet.Edge.mk' (squareTopHorizEdge_s4 A (R_pb.hom.app (op ⦋0⦌) cospan₀))).map ell.hom)
      rfl (hcospan₀_th.map ell.hom)
  exact hiff_e.2 (hiff_μ.2 hcospan₀_L')

private lemma ihomDelta1OpIso_s4_hom_arrowVertex {Q : SSet.QCat.{u}} (w : Q.obj _⦋1⦌) :
    (ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (arrowVertexOfEdge w)) =
      arrowVertexOfEdge (SSet.opObjEquiv.symm w) := by
  dsimp only [ihomDelta1OpIso_s4, Iso.trans_hom, ihomOpIso_hom]
  change (internalHomPrecomp (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv Q.obj.op).app (op ⦋0⦌)
      ((ihomOpHom (Δ[1] : SSet.{u}) Q.obj).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)
          (MonoidalClosed.curry' (SSet.yonedaEquiv.symm w))))) =
    arrowVertexOfEdge (SSet.opObjEquiv.symm w)
  rw [ihomOpHom_vertex (SSet.yonedaEquiv.symm w)]
  apply internalHomVertexMap_injective_s4 (opQCat Q) (Δ[1] : SSet.{u})
  have h1 : internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat Q).obj
      ((internalHomPrecomp (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv Q.obj.op).app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u}).op).obj Q.obj.op)
          (MonoidalClosed.curry' (SSet.opFunctor.map (SSet.yonedaEquiv.symm w))))) =
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ≫
        internalHomVertexMap (Δ[1] : SSet.{u}).op (opQCat Q).obj
          (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u}).op).obj Q.obj.op)
            (MonoidalClosed.curry' (SSet.opFunctor.map (SSet.yonedaEquiv.symm w)))) :=
    internalHomVertexMap_functorQCatRestriction (opQCat Q)
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv _
  rw [h1]
  have h2 : internalHomVertexMap (Δ[1] : SSet.{u}).op (opQCat Q).obj
      (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u}).op).obj Q.obj.op)
        (MonoidalClosed.curry' (SSet.opFunctor.map (SSet.yonedaEquiv.symm w)))) =
      SSet.opFunctor.map (SSet.yonedaEquiv.symm w) := by
    unfold internalHomVertexMap
    change MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm ((SSet.unitHomEquiv _)
      (MonoidalClosed.curry' (SSet.opFunctor.map (SSet.yonedaEquiv.symm w))))) = _
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  have h3 : internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat Q).obj
      (arrowVertexOfEdge (SSet.opObjEquiv.symm w)) =
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm w) := by
    unfold internalHomVertexMap arrowVertexOfEdge
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']; rfl
  rw [h2, h3]
  apply SSet.yonedaEquiv.injective
  refine (yonedaEquiv_stdSimplexOpIso_inv_comp_op _).trans ?_
  change SSet.opObjEquiv.symm (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w)) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm w) : (Δ[1] : SSet.{u}) ⟶ (opQCat Q).obj)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma arrowVertexOfEdge_op_eq_s4 {Q : SSet.QCat.{u}}
    (sq_op : ((ihom (Δ[1] : SSet.{u})).obj (opQCat Q).obj) _⦋1⦌)
    (w : Q.obj _⦋1⦌)
    (h : ((ihom (Δ[1] : SSet.{u})).obj (opQCat Q).obj).δ (1 : Fin 2) sq_op =
      arrowVertexOfEdge (SSet.opObjEquiv.symm w)) :
    ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2)
        (SSet.opObjEquiv ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋1⦌) sq_op)) =
      arrowVertexOfEdge w := by
  apply SSet.opObjEquiv.symm.injective
  have hinj : ∀ a b : (SSet.opFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj Q.obj)) _⦋0⦌,
      (ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋0⦌) a =
      (ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋0⦌) b → a = b := by
    intro a b hab
    have h1 := congrArg ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋0⦌)) hab
    have ha : (ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋0⦌)
        ((ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋0⦌) a) = a :=
      by rw [← ConcreteCategory.comp_apply, (ihomDelta1OpIso_s4 Q.obj).hom_inv_id_app (op ⦋0⦌), ConcreteCategory.id_apply]
    have hb : (ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋0⦌)
        ((ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋0⦌) b) = b :=
      by rw [← ConcreteCategory.comp_apply, (ihomDelta1OpIso_s4 Q.obj).hom_inv_id_app (op ⦋0⦌), ConcreteCategory.id_apply]
    exact ha.symm.trans (h1.trans hb)
  apply hinj
  rw [ihomDelta1OpIso_s4_hom_arrowVertex, ← h]
  have hnat := ConcreteCategory.congr_hom
    ((ihomDelta1OpIso_s4 Q.obj).inv.naturality (SimplexCategory.δ (1 : Fin 2)).op) sq_op
  have hinv : (ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋0⦌)
      ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat Q).obj).δ (1 : Fin 2) sq_op)) =
      ((ihom (Δ[1] : SSet.{u})).obj (opQCat Q).obj).δ (1 : Fin 2) sq_op :=
    by rw [← ConcreteCategory.comp_apply, (ihomDelta1OpIso_s4 Q.obj).inv_hom_id_app (op ⦋0⦌), ConcreteCategory.id_apply]
  rw [← hinv]
  congr 1
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
    ext i; fin_cases i; rfl
  change SSet.opObjEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj Q.obj).map
      (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.opObjEquiv ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋1⦌) sq_op))) =
    (ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋0⦌)
      (((ihom (Δ[1] : SSet.{u})).obj (opQCat Q).obj).δ (1 : Fin 2) sq_op)
  rw [← hrev]
  exact hnat.symm

private lemma cartesianLift_of_op_coCartesian_s4 (Q : SSet.QCat.{u})
    (sq_op : ((ihom (Δ[1] : SSet.{u})).obj (opQCat Q).obj) _⦋1⦌)
    (w e' : Q.obj _⦋1⦌)
    (hsq_src : ((ihom (Δ[1] : SSet.{u})).obj (opQCat Q).obj).δ (1 : Fin 2) sq_op =
      arrowVertexOfEdge (SSet.opObjEquiv.symm w))
    (hsq_eval0 : (internalHomEdgeEval₀ (opQCat Q).obj).app (op ⦋1⦌) sq_op =
      SSet.opObjEquiv.symm e')
    (hcoCart : IsCoCartesianEdge (internalHomEdgeEval₀ (opQCat Q).obj) sq_op) :
    let sq := SSet.opObjEquiv ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋1⦌) sq_op)
    ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) sq = arrowVertexOfEdge w ∧
      (internalHomEdgeEval₁ Q.obj).app (op ⦋1⦌) sq = e' ∧
      IsCartesianEdge (internalHomEdgeEval₁ Q.obj) sq := by
  intro sq
  refine ⟨arrowVertexOfEdge_op_eq_s4 sq_op w hsq_src, ?_, ?_⟩
  · apply SSet.opObjEquiv.symm.injective
    have hcomm := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ihomDelta1OpIso_s4_hom_eval0 Q.obj) (op ⦋1⦌))
      ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋1⦌) sq_op)
    have hinv : (ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋1⦌)
        ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋1⦌) sq_op) = sq_op :=
      by rw [← ConcreteCategory.comp_apply, (ihomDelta1OpIso_s4 Q.obj).inv_hom_id_app (op ⦋1⦌), ConcreteCategory.id_apply]
    change (internalHomEdgeEval₀ (opQCat Q).obj).app (op ⦋1⦌)
        ((ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋1⦌)
          ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋1⦌) sq_op)) =
      SSet.opObjEquiv.symm ((internalHomEdgeEval₁ Q.obj).app (op ⦋1⦌) sq) at hcomm
    rw [hinv, hsq_eval0] at hcomm
    exact hcomm.symm
  · refine isCartesianEdge_of_op_iso_left_s4 (internalHomEdgeEval₁ Q.obj)
      (ihomDelta1OpIso_s4 Q.obj) (internalHomEdgeEval₀ (opQCat Q).obj)
      (ihomDelta1OpIso_s4_hom_eval0 Q.obj) ?_
    have hinv : (ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm sq) = sq_op := by
      change (ihomDelta1OpIso_s4 Q.obj).hom.app (op ⦋1⦌)
        ((ihomDelta1OpIso_s4 Q.obj).inv.app (op ⦋1⦌) sq_op) = sq_op
      rw [← ConcreteCategory.comp_apply, (ihomDelta1OpIso_s4 Q.obj).inv_hom_id_app (op ⦋1⦌), ConcreteCategory.id_apply]
    rw [hinv]
    exact hcoCart

/-- **Level-0 Over-Slice Cartesian Lift Closure** (`directDG_hCart_over0_of_strict`):
from `DirectDGStrictCornerInputRelaxed`, every edge `e` in `directDGHomotopyCoherentNerveQCat`
lifts to a Cartesian edge of `overSliceRightRoofLeftEval` over the saturated marking. -/
private lemma ihomDelta1_yoneda_hom_s4 (A : SSet.QCat.{u})
    (v0 : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋0⦌) :
    SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat A).obj
      ((ihomDelta1OpIso_s4 A.obj).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v0))) =
    SSet.opObjEquiv.symm (SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj v0)) := by
  have h1 : internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat A).obj
      ((ihomDelta1OpIso_s4 A.obj).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v0)) =
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv ≫
        SSet.opFunctor.map (internalHomVertexMap (Δ[1] : SSet.{u}) A.obj v0) := by
    dsimp only [ihomDelta1OpIso_s4, Iso.trans_hom, ihomOpIso_hom]
    have hpre_v0 := internalHomVertexMap_functorQCatRestriction (opQCat A)
      (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv
      ((ihomOpHom (Δ[1] : SSet.{u}) A.obj).app (op ⦋0⦌) (SSet.opObjEquiv.symm v0))
    change internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat A).obj
        ((functorQCatRestriction (SSet.stdSimplex.opIso (SimplexCategory.mk 1)).inv (opQCat A)).hom.app (op ⦋0⦌)
          ((ihomOpHom (Δ[1] : SSet.{u}) A.obj).app (op ⦋0⦌) (SSet.opObjEquiv.symm v0))) = _
    rw [hpre_v0]
    congr 1
  rw [h1]
  exact yonedaEquiv_stdSimplexOpIso_inv_comp_op _

private lemma ihomDelta1_delta0_op_eq_s4 (A : SSet.QCat.{u})
    (sq_op : ((ihom (Δ[1] : SSet.{u})).obj (opQCat A).obj) _⦋1⦌) :
    let sq := SSet.opObjEquiv ((ihomDelta1OpIso_s4 A.obj).inv.app (op ⦋1⦌) sq_op)
    SSet.opObjEquiv (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
      (((ihom (Δ[1] : SSet.{u})).obj (opQCat A).obj).δ (0 : Fin 2) sq_op)))) =
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
      (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq))) := by
  intro sq
  have hnat := ConcreteCategory.congr_hom
    ((ihomDelta1OpIso_s4 A.obj).inv.naturality (SimplexCategory.δ (0 : Fin 2)).op) sq_op
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ (1 : Fin 2) := by
    ext i; fin_cases i; rfl
  have hsq_src_op : SSet.opObjEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq) =
      (ihomDelta1OpIso_s4 A.obj).inv.app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat A).obj).δ (0 : Fin 2) sq_op) := by
    change SSet.opObjEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).map
        (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.opObjEquiv ((ihomDelta1OpIso_s4 A.obj).inv.app (op ⦋1⦌) sq_op))) = _
    rw [← hrev]
    exact hnat.symm
  have hsq_src_op' : ((ihom (Δ[1] : SSet.{u})).obj (opQCat A).obj).δ (0 : Fin 2) sq_op =
      (ihomDelta1OpIso_s4 A.obj).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)) := by
    rw [hsq_src_op]
    symm
    rw [← ConcreteCategory.comp_apply, (ihomDelta1OpIso_s4 A.obj).inv_hom_id_app (op ⦋0⦌),
      ConcreteCategory.id_apply]
  apply SSet.opObjEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat A).obj
      (((ihom (Δ[1] : SSet.{u})).obj (opQCat A).obj).δ (0 : Fin 2) sq_op)) = _
  rw [hsq_src_op']
  exact ihomDelta1_yoneda_hom_s4 A _

private lemma hCart_gamma_src_s4
    (A L : SSet.QCat.{u}) (ell : A ⟶ L)
    (R_pb : functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶
      functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A))
    (span_op : (functorQCat PushoutCornerShape.{u} (opQCat A)
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat A))).obj _⦋0⦌)
    (cospan : (functorQCat PullbackCornerShape.{u} A
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋0⦌)
    (hcospan_def : SSet.opObjEquiv.symm cospan =
      (opQCatFunctorQCatPbIso A).inv.hom.app (op ⦋0⦌)
        ((functorQCatRestrictionIso pushoutCornerSwapIso.{u} (opQCat A)).hom.hom.app (op ⦋0⦌) span_op))
    (α_op : (functorQCat SquareShape.{u} (opQCat A)
      (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))).obj _⦋1⦌)
    (hα1 : (functorQCat SquareShape.{u} (opQCat A)
        (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))).obj.δ (1 : Fin 2) α_op =
      ((functorQCatRestrictionIso pushoutCornerSwapIso.{u} (opQCat A)).hom ≫
        ((opQCatFunctorQCatPbIso A).inv ≫ opQCatMap R_pb ≫ (opQCatFunctorQCatSqIso A).hom) ≫
        (functorQCatRestrictionIso squareTransposeIso.{u} (opQCat A)).hom).hom.app (op ⦋0⦌) span_op) :
    let botEval : functorQCat SquareShape.{u} (opQCat A)
          (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A)) ⟶
        functorQCat (Δ[1] : SSet.{u}) (opQCat L)
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) (opQCat L)) :=
      functorQCatRestriction squareBottomHorizInclusion.{u} (opQCat A) ≫
        functorQCatPostcomp (Δ[1] : SSet.{u}) (opQCatMap ell)
    let γ : ((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj) _⦋1⦌ := botEval.hom.app (op ⦋1⦌) α_op
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj).δ (1 : Fin 2) γ))) =
      SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌)
        (squareTopHorizEdge_s4 A (R_pb.hom.app (op ⦋0⦌) cospan))) := by
  intro botEval γ
  let rSwap := functorQCatRestrictionIso pushoutCornerSwapIso.{u} (opQCat A)
  let rTransp := functorQCatRestrictionIso squareTransposeIso.{u} (opQCat A)
  let L_op := (opQCatFunctorQCatPbIso A).inv ≫ opQCatMap R_pb ≫ (opQCatFunctorQCatSqIso A).hom
  let L' := rSwap.hom ≫ L_op ≫ rTransp.hom
  let spanSwapped := rSwap.hom.hom.app (op ⦋0⦌) span_op
  have hbot_vertex : ∀ (z : (functorQCat SquareShape.{u} (opQCat A)
      (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))).obj _⦋0⦌),
      SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
        (botEval.hom.app (op ⦋0⦌) z)) =
      (opQCatMap ell).hom.app (op ⦋1⦌) (SSet.yonedaEquiv (squareBottomHorizInclusion.{u} ≫
        internalHomVertexMap SquareShape.{u} (opQCat A).obj z)) := by
    intro z
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
      ((functorQCatPostcomp (Δ[1] : SSet.{u}) (opQCatMap ell)).hom.app (op ⦋0⦌)
        ((functorQCatRestriction squareBottomHorizInclusion.{u} (opQCat A)).hom.app (op ⦋0⦌) z))) = _
    rw [internalHomVertexMap_functorQCatPostcomp, internalHomVertexMap_functorQCatRestriction,
      SSet.yonedaEquiv_comp]
  have hnat := NatTrans.naturality_apply botEval.hom (SimplexCategory.δ (1 : Fin 2)).op α_op
  change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
    ((functorQCat (Δ[1] : SSet.{u}) (opQCat L) _).obj.map (SimplexCategory.δ (1 : Fin 2)).op
      (botEval.hom.app (op ⦋0 + 1⦌) α_op))) = _
  rw [← hnat]
  change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
    (botEval.hom.app (op ⦋0⦌) ((functorQCat SquareShape.{u} (opQCat A) _).obj.δ (1 : Fin 2) α_op))) = _
  rw [hα1, hbot_vertex]
  change SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌) (SSet.opObjEquiv (SSet.yonedaEquiv
      (squareBottomHorizInclusion.{u} ≫ internalHomVertexMap SquareShape.{u} (opQCat A).obj
        (L'.hom.app (op ⦋0⦌) span_op))))) = _
  congr 2
  have htr : internalHomVertexMap SquareShape.{u} (opQCat A).obj (L'.hom.app (op ⦋0⦌) span_op) =
      squareTransposeIso.{u}.hom ≫
        internalHomVertexMap SquareShape.{u} (opQCat A).obj (L_op.hom.app (op ⦋0⦌) spanSwapped) :=
    internalHomVertexMap_functorQCatRestriction (opQCat A) squareTransposeIso.{u}.hom
      (L_op.hom.app (op ⦋0⦌) spanSwapped)
  rw [htr, ← Category.assoc, squareBottomHoriz_comp_transpose]
  have hsqV : L_op.hom.app (op ⦋0⦌) spanSwapped =
      (opQCatFunctorQCatSqIso A).hom.hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (R_pb.hom.app (op ⦋0⦌) cospan)) := by
    change ((opQCatFunctorQCatSqIso A).hom.hom.app (op ⦋0⦌))
      ((opQCatMap R_pb).hom.app (op ⦋0⦌)
        ((opQCatFunctorQCatPbIso A).inv.hom.app (op ⦋0⦌) spanSwapped)) = _
    rw [← hcospan_def]
    rfl
  rw [hsqV]
  exact (congrArg SSet.opObjEquiv
    (opQCatFunctorQCatSqIso_hom_rightVert (R_pb.hom.app (op ⦋0⦌) cospan))).trans
    (Equiv.apply_symm_apply _ _)

private lemma hCart_gamma_tgt_s4
    (A L : SSet.QCat.{u}) (ell : A ⟶ L)
    (sq_op : ((ihom (Δ[1] : SSet.{u})).obj (opQCat A).obj) _⦋1⦌)
    (α_op : (functorQCat SquareShape.{u} (opQCat A)
      (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))).obj _⦋1⦌)
    (hα0 : (functorQCat SquareShape.{u} (opQCat A)
        (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))).obj.δ (0 : Fin 2) α_op =
      diagramVertexOfMap (opQCat A) SquareShape.{u}
        (DirectRoofCoCartesianLifts.squareShapeIsoDeltaOneProd.{u}.hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm sq_op))) :
    let botEval : functorQCat SquareShape.{u} (opQCat A)
          (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A)) ⟶
        functorQCat (Δ[1] : SSet.{u}) (opQCat L)
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) (opQCat L)) :=
      functorQCatRestriction squareBottomHorizInclusion.{u} (opQCat A) ≫
        functorQCatPostcomp (Δ[1] : SSet.{u}) (opQCatMap ell)
    let γ : ((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj) _⦋1⦌ := botEval.hom.app (op ⦋1⦌) α_op
    let sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ :=
      SSet.opObjEquiv ((ihomDelta1OpIso_s4 A.obj).inv.app (op ⦋1⦌) sq_op)
    SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj).δ (0 : Fin 2) γ))) =
      SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌)
        (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq))))) := by
  intro botEval γ sq
  have hbot_vertex : ∀ (z : (functorQCat SquareShape.{u} (opQCat A)
      (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))).obj _⦋0⦌),
      SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
        (botEval.hom.app (op ⦋0⦌) z)) =
      (opQCatMap ell).hom.app (op ⦋1⦌) (SSet.yonedaEquiv (squareBottomHorizInclusion.{u} ≫
        internalHomVertexMap SquareShape.{u} (opQCat A).obj z)) := by
    intro z
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
      ((functorQCatPostcomp (Δ[1] : SSet.{u}) (opQCatMap ell)).hom.app (op ⦋0⦌)
        ((functorQCatRestriction squareBottomHorizInclusion.{u} (opQCat A)).hom.app (op ⦋0⦌) z))) = _
    rw [internalHomVertexMap_functorQCatPostcomp, internalHomVertexMap_functorQCatRestriction,
      SSet.yonedaEquiv_comp]
  have hnat := NatTrans.naturality_apply botEval.hom (SimplexCategory.δ (0 : Fin 2)).op α_op
  change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
    ((functorQCat (Δ[1] : SSet.{u}) (opQCat L) _).obj.map (SimplexCategory.δ (0 : Fin 2)).op
      (botEval.hom.app (op ⦋0 + 1⦌) α_op))) = _
  rw [← hnat]
  change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) (opQCat L).obj
    (botEval.hom.app (op ⦋0⦌) ((functorQCat SquareShape.{u} (opQCat A) _).obj.δ (0 : Fin 2) α_op))) = _
  rw [hα0, hbot_vertex, internalHomVertexMap_diagramVertexOfMap, squareBottomHoriz_of_arrowEdge]
  change SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌) (SSet.opObjEquiv (SSet.yonedaEquiv
      (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat A).obj).δ (0 : Fin 2) sq_op)))))) = _
  congr 2
  exact ihomDelta1_delta0_op_eq_s4 A sq_op

private lemma opQCatFunctorQCatPbIso_hom_inv_app {Q : SSet.QCat.{u}}
    (x : (functorQCat PushoutCornerShape.{u} (opQCat Q)
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat Q))).obj _⦋0⦌) :
    (opQCatFunctorQCatPbIso Q).hom.hom.app (op ⦋0⦌)
      ((opQCatFunctorQCatPbIso Q).inv.hom.app (op ⦋0⦌) x) = x := by
  have h1 : (opQCatFunctorQCatPbIso Q).inv.hom ≫ (opQCatFunctorQCatPbIso Q).hom.hom =
      𝟙 ((functorQCat PushoutCornerShape.{u} (opQCat Q)
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat Q))).obj) :=
    congrArg (fun g ↦ g.hom) (opQCatFunctorQCatPbIso Q).inv_hom_id
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) x
  simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] using h2

private lemma hCart_cospan_R_s4
    (A : SSet.QCat.{u})
    (w : A.obj _⦋1⦌)
    (span_op : (functorQCat PushoutCornerShape.{u} (opQCat A)
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat A))).obj _⦋0⦌)
    (hspanL : pushoutCornerLeftInclusion.{u} ≫
      internalHomVertexMap PushoutCornerShape.{u} (opQCat A).obj span_op =
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm w)) :
    let spanSwapped := (functorQCatRestrictionIso pushoutCornerSwapIso.{u} (opQCat A)).hom.hom.app (op ⦋0⦌) span_op
    let cospan : (functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋0⦌ :=
      SSet.opObjEquiv ((opQCatFunctorQCatPbIso A).inv.hom.app (op ⦋0⦌) spanSwapped)
    pullbackCornerRightLeg_s4 A cospan = w := by
  intro spanSwapped cospan
  have hcospan_eq : SSet.opObjEquiv.symm cospan =
      (opQCatFunctorQCatPbIso A).inv.hom.app (op ⦋0⦌) spanSwapped :=
    Equiv.symm_apply_apply SSet.opObjEquiv _
  have hcospan_pb : (opQCatFunctorQCatPbIso A).hom.hom.app (op ⦋0⦌)
      ((opQCatFunctorQCatPbIso A).inv.hom.app (op ⦋0⦌) spanSwapped) = spanSwapped :=
    opQCatFunctorQCatPbIso_hom_inv_app spanSwapped
  have h1 : internalHomVertexMap PushoutCornerShape.{u} (opQCat A).obj spanSwapped =
      pushoutCornerSwapIso.{u}.hom ≫ internalHomVertexMap PushoutCornerShape.{u} (opQCat A).obj span_op :=
    internalHomVertexMap_functorQCatRestriction (opQCat A) pushoutCornerSwapIso.{u}.hom span_op
  have hRswap : pushoutCornerRightInclusion.{u} ≫ pushoutCornerSwapIso.{u}.hom =
      pushoutCornerLeftInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
    fin_cases i <;> rfl
  have hspanSwapped_R : SSet.yonedaEquiv (pushoutCornerRightInclusion.{u} ≫
      internalHomVertexMap PushoutCornerShape.{u} (opQCat A).obj spanSwapped) =
      SSet.opObjEquiv.symm w := by
    rw [h1, ← Category.assoc, hRswap, hspanL]
    exact Equiv.apply_symm_apply _ _
  apply SSet.opObjEquiv.symm.injective
  have h2 := (opQCatFunctorQCatPbIso_hom_rightLeg cospan).symm
  rw [h2, hcospan_eq, hcospan_pb, hspanSwapped_R]

private lemma hCart_finish_s4
    (A L : SSet.QCat.{u}) (ell : A ⟶ L)
    (e_top : A.obj _⦋1⦌)
    (hth_inv : EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) e_top)))
    (sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌)
    (γ : ((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj) _⦋1⦌)
    (hγ_eq : EdgeIsEquivalence (SSet.Edge.mk' γ))
    (hγ_src : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj).δ (1 : Fin 2) γ))) =
      SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌) e_top))
    (hγ_tgt : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj).δ (0 : Fin 2) γ))) =
      SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌)
        (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))))) :
    (saturatedEdgeMarking ell).marked
      (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))) := by
  show EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) _))
  have hsrc_eq : EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj).δ (1 : Fin 2) γ))))) :=
    edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _)
      (edgeOp (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) e_top))) hγ_src hth_inv.op
  have htgt_eq := (arrowEquiv_tgt_iff_src γ hγ_eq).1 hsrc_eq
  have he_op : EdgeIsEquivalence (SSet.Edge.mk' (SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌)
      (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq))))))) :=
    edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) hγ_tgt.symm htgt_eq
  exact edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _)
    ((edgeOp (SSet.Edge.mk' (SSet.opObjEquiv.symm (ell.hom.app (op ⦋1⦌) _)))).map
      (SSet.opFunctorCompOpFunctorIso.app L.obj).hom) rfl
    ((he_op.op).map (SSet.opFunctorCompOpFunctorIso.app L.obj).hom)

private lemma hCart_over0_step_s4
    (A L : SSet.QCat.{u}) (ell : A ⟶ L)
    (R_pb : functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶
      functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A))
    (hInvTop : ∀ (cospan : (functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋0⦌),
      (saturatedEdgeMarking ell).marked (pullbackCornerRightLeg_s4 A cospan) →
      EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌)
        (squareTopHorizEdge_s4 A (R_pb.hom.app (op ⦋0⦌) cospan)))))
    {L' : functorQCat PushoutCornerShape.{u} (opQCat A)
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat A)) ⟶
      functorQCat SquareShape.{u} (opQCat A)
        (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))}
    (adj' : Bicategory.Adjunction L' (functorQCatRestriction pushoutCornerInclusion.{u} (opQCat A)))
    (eUnit' :
      letI : Category
          (functorQCat PushoutCornerShape.{u} (opQCat A)
              (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat A)) ⟶
            functorQCat PushoutCornerShape.{u} (opQCat A)
              (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat A))) :=
        SSet.QCat.bicategory.homCategory _ _
      𝟙 (functorQCat PushoutCornerShape.{u} (opQCat A)
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} (opQCat A))) ≅
        L' ≫ functorQCatRestriction pushoutCornerInclusion.{u} (opQCat A))
    (hL' : L' = (functorQCatRestrictionIso pushoutCornerSwapIso.{u} (opQCat A)).hom ≫
      ((opQCatFunctorQCatPbIso A).inv ≫ opQCatMap R_pb ≫ (opQCatFunctorQCatSqIso A).hom) ≫
      (functorQCatRestrictionIso squareTransposeIso.{u} (opQCat A)).hom)
    (w e' : A.obj _⦋1⦌)
    (hw : (saturatedEdgeMarking ell).marked w)
    (hwe : A.obj.δ (0 : Fin 2) w = A.obj.δ (0 : Fin 2) e') :
    ∃ (sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌),
      ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) sq = arrowVertexOfEdge w ∧
      (internalHomEdgeEval₁ A.obj).app (op ⦋1⦌) sq = e' ∧
      (saturatedEdgeMarking ell).marked
        (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) sq)))) ∧
      IsCartesianEdge (internalHomEdgeEval₁ A.obj) sq := by
  let rSwap := functorQCatRestrictionIso pushoutCornerSwapIso.{u} (opQCat A)
  let w_op : (opQCat A).obj _⦋1⦌ := SSet.opObjEquiv.symm w
  let e'_op : (opQCat A).obj _⦋1⦌ := SSet.opObjEquiv.symm e'
  have hwe_op : (opQCat A).obj.δ (1 : Fin 2) w_op = (opQCat A).obj.δ (1 : Fin 2) e'_op := by
    have hδ : ∀ x : A.obj _⦋1⦌, (opQCat A).obj.δ (1 : Fin 2) (SSet.opObjEquiv.symm x) =
        SSet.opObjEquiv.symm (A.obj.δ (0 : Fin 2) x) := fun x ↦ by
      change SSet.opObjEquiv.symm (A.obj.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op x) =
        SSet.opObjEquiv.symm (A.obj.map (SimplexCategory.δ (0 : Fin 2)).op x)
      rw [show SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) from by
        ext i; fin_cases i; rfl]; rfl
    rw [hδ w, hδ e', hwe]
  obtain ⟨span_op, sq_op, α_op, hspanL, hspanR, hsq_src, hsq_eval0, hαeq, hα1, hα0, hcoCart⟩ :=
    leftOreSquare_of_leftAdjoint_unitIso (opQCat A) adj' eUnit' w_op e'_op hwe_op
  let sq : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ :=
    SSet.opObjEquiv ((ihomDelta1OpIso_s4 A.obj).inv.app (op ⦋1⦌) sq_op)
  obtain ⟨hsq_tgt, hsq_eval1, hCart⟩ :=
    cartesianLift_of_op_coCartesian_s4 A sq_op w e' hsq_src hsq_eval0 hcoCart
  refine ⟨sq, hsq_tgt, hsq_eval1, ?_, hCart⟩
  let spanSwapped := rSwap.hom.hom.app (op ⦋0⦌) span_op
  let cospan : (functorQCat PullbackCornerShape.{u} A
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋0⦌ :=
    SSet.opObjEquiv ((opQCatFunctorQCatPbIso A).inv.hom.app (op ⦋0⦌) spanSwapped)
  have hcospan_R : pullbackCornerRightLeg_s4 A cospan = w :=
    hCart_cospan_R_s4 A w span_op hspanL
  have hth_inv := hInvTop cospan (hcospan_R.symm ▸ hw)
  let botEval : functorQCat SquareShape.{u} (opQCat A)
        (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A)) ⟶
      functorQCat (Δ[1] : SSet.{u}) (opQCat L)
        (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) (opQCat L)) :=
    functorQCatRestriction squareBottomHorizInclusion.{u} (opQCat A) ≫
      functorQCatPostcomp (Δ[1] : SSet.{u}) (opQCatMap ell)
  let γ : ((ihom (Δ[1] : SSet.{u})).obj (opQCat L).obj) _⦋1⦌ := botEval.hom.app (op ⦋1⦌) α_op
  have hγ_eq : EdgeIsEquivalence (SSet.Edge.mk' γ) :=
    edgeIsEquivalence_of_edge_eq_s4 _ ((SSet.Edge.mk' α_op).map botEval.hom) rfl (hαeq.map botEval.hom)
  have hα1' : (functorQCat SquareShape.{u} (opQCat A)
      (canonicalFunctorQuasicategory SquareShape.{u} (opQCat A))).obj.δ (1 : Fin 2) α_op =
      ((functorQCatRestrictionIso pushoutCornerSwapIso.{u} (opQCat A)).hom ≫
        ((opQCatFunctorQCatPbIso A).inv ≫ opQCatMap R_pb ≫ (opQCatFunctorQCatSqIso A).hom) ≫
        (functorQCatRestrictionIso squareTransposeIso.{u} (opQCat A)).hom).hom.app (op ⦋0⦌) span_op := by
    rw [← hL']; exact hα1
  exact hCart_finish_s4 A L ell (squareTopHorizEdge_s4 A (R_pb.hom.app (op ⦋0⦌) cospan))
    hth_inv sq γ hγ_eq
    (hCart_gamma_src_s4 A L ell R_pb span_op cospan rfl α_op hα1')
    (hCart_gamma_tgt_s4 A L ell sq_op α_op hα0)

private lemma hCart_over0_of_pullbackKan_s4
    (A L : SSet.QCat.{u}) (ell : A ⟶ L)
    [Bicategory.IsLeftAdjoint (pullbackRestriction A
      (canonicalFunctorQuasicategory SquareShape.{u} A)
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A))]
    (R_pb : functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶
      functorQCat SquareShape.{u} A
        (canonicalFunctorQuasicategory SquareShape.{u} A))
    (adj_pb : Bicategory.Adjunction (pullbackRestriction A
      (canonicalFunctorQuasicategory SquareShape.{u} A)
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)) R_pb)
    (eCounit :
      letI : Category
          (functorQCat PullbackCornerShape.{u} A
              (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ⟶
            functorQCat PullbackCornerShape.{u} A
              (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)) :=
        SSet.QCat.bicategory.homCategory _ _
      R_pb ≫ pullbackRestriction A
        (canonicalFunctorQuasicategory SquareShape.{u} A)
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ≅
      𝟙 (functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)))
    (hInvTop : ∀ (cospan : (functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)).obj _⦋0⦌),
      (saturatedEdgeMarking ell).marked (pullbackCornerRightLeg_s4 A cospan) →
      EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌)
        (squareTopHorizEdge_s4 A (R_pb.hom.app (op ⦋0⦌) cospan)))))
    (x : A.obj _⦋0⦌) :
    let p := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
      p.app (op ⦋0⦌) v = A.obj.δ 0 e →
      ∃ u, p.app (op ⦋1⦌) u = e ∧
        (overSliceRightRoof A (saturatedEdgeMarking ell) x).δ 0 u = v ∧
        IsCartesianEdge p u := by
  intro p e v hv
  let : Category
      (opQCat (functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)) ⟶
        opQCat (functorQCat PullbackCornerShape.{u} A
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A))) :=
    SSet.QCat.bicategory.homCategory _ _
  let eUnit_op0 : 𝟙 (opQCat (functorQCat PullbackCornerShape.{u} A
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A))) ≅
      opQCatMap R_pb ≫ opQCatMap (pullbackRestriction A
        (canonicalFunctorQuasicategory SquareShape.{u} A)
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)) :=
    (eqToIso (opQCatMap_id _)).symm ≪≫ (twoIsoOp eCounit).symm ≪≫
      eqToIso (opQCatMap_comp R_pb (pullbackRestriction A
        (canonicalFunctorQuasicategory SquareShape.{u} A)
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} A)))
  let ⟨adj_op, eUnit_op⟩ := conjugateAdjunction_s4 (opQCat_adjunction adj_pb)
    (opQCatFunctorQCatPbIso A).symm (opQCatFunctorQCatSqIso A) eUnit_op0
    (opQCatMap_pullbackRestriction_conj A)
  let ⟨adj', eUnit'⟩ := transposePushoutAdjunction (opQCat A) adj_op eUnit_op
  exact DirectRoofCoCartesianLifts.overSliceRightRoofLeftEval_exists_cartesian_lift_of_rightOre
    A (saturatedEdgeMarking ell) x
    (fun w e' hw hwe ↦ hCart_over0_step_s4 A L ell R_pb hInvTop adj' eUnit' rfl w e' hw hwe)
    e v hv

/-- **Level-0 Over-Slice Cartesian Lift Closure** (`directDG_hCart_over0_of_strict`):
from `DirectDGStrictCornerInputRelaxed`, every edge `e` in `directDGHomotopyCoherentNerveQCat`
lifts to a Cartesian edge of `overSliceRightRoofLeftEval` over the saturated marking. -/
theorem directDG_hCart_over0_of_strict
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    let p := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
    ∀ (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
      p.app (op ⦋0⦌) v = directDGHomotopyCoherentNerveQCat.obj.δ 0 e →
      ∃ u, p.app (op ⦋1⦌) u = e ∧
        (overSliceRightRoof directDGHomotopyCoherentNerveQCat
          (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).δ 0 u = v ∧
        IsCartesianEdge p u := by
  let _ := strict.hDirect.pullbackKanExtension
  let R_pb := Bicategory.rightAdjoint (pullbackRestriction directDGHomotopyCoherentNerveQCat
    (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
    (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat))
  let adj_pb := Bicategory.Adjunction.ofIsLeftAdjoint (pullbackRestriction directDGHomotopyCoherentNerveQCat
    (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
    (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat))
  exact hCart_over0_of_pullbackKan_s4 directDGHomotopyCoherentNerveQCat
    directDGEquivalenceForcingQCat directDGCoherentNerveToLocalizedQCatMap
    R_pb adj_pb strict.eCounit
    (directDG_pullbackKanExtension_topHoriz_inverts_of_saturated R_pb adj_pb strict.eCounit
      (DirectBridgeRelaxed.directDG_pullbackKanExtension_invertsMarkedEdges_relaxed strict)) x
end Section4C

section Section4D

open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.IteratedVerticalHypotheses

attribute [local instance] SSet.QCat.bicategory
attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem isBicategoricalEquivalence_of_iso_s4d {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

/-! ## Section 4D: Level-1 Under-Slice CoCartesian Lift Closure (`directDG_hcoCart_under1_of_strict`) -/

private noncomputable def functorQCatPostcomp_s4d (K : SSet.{u}) {A B : SSet.QCat.{u}}
    (f : A ⟶ B) :
    functorQCat K A (canonicalFunctorQuasicategory K A) ⟶
      functorQCat K B (canonicalFunctorQuasicategory K B) :=
  ObjectProperty.homMk ((ihom K).map f.hom)

private noncomputable abbrev qcatArrowFunctor_s4d {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A) ⟶
      functorQCat (Δ[1] : SSet.{u}) B (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) B) :=
  functorQCatPostcomp_s4d (Δ[1] : SSet.{u}) f

private noncomputable def ihomSwapHom_s4d (K₁ K₂ : SSet.{u}) (Q : SSet.{u}) :
    (ihom K₁).obj ((ihom K₂).obj Q) ⟶ (ihom K₂).obj ((ihom K₁).obj Q) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj Q))).inv ≫
      ((β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj Q))) ≫
      (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj Q))).hom ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry
        (𝟙 ((ihom K₁).obj ((ihom K₂).obj Q))))))

private lemma ihomSwapHom_comp_s4d (K₁ K₂ : SSet.{u}) (Q : SSet.{u}) :
    ihomSwapHom_s4d K₁ K₂ Q ≫ ihomSwapHom_s4d K₂ K₁ Q =
      𝟙 ((ihom K₁).obj ((ihom K₂).obj Q)) := by
  let X := (ihom K₁).obj ((ihom K₂).obj Q)
  let Y := (ihom K₂).obj ((ihom K₁).obj Q)
  conv_lhs => rhs; unfold ihomSwapHom_s4d
  conv_rhs =>
    rw [← MonoidalClosed.curry_uncurry (𝟙 X),
      ← MonoidalClosed.curry_uncurry (MonoidalClosed.uncurry (𝟙 X))]
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  rw [MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_curry, MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_curry]
  have h1 : (K₂ ◁ (K₁ ◁ ihomSwapHom_s4d K₁ K₂ Q)) ≫ (α_ K₂ K₁ Y).inv =
      (α_ K₂ K₁ X).inv ≫ ((K₂ ⊗ K₁) ◁ ihomSwapHom_s4d K₁ K₂ Q) :=
    (associator_inv_naturality_right K₂ K₁ (ihomSwapHom_s4d K₁ K₂ Q)).symm
  have h2 : ((K₂ ⊗ K₁) ◁ ihomSwapHom_s4d K₁ K₂ Q) ≫ MonoidalCategory.whiskerRight (β_ K₂ K₁).hom Y =
      MonoidalCategory.whiskerRight (β_ K₂ K₁).hom X ≫ ((K₁ ⊗ K₂) ◁ ihomSwapHom_s4d K₁ K₂ Q) :=
    (MonoidalCategory.whisker_exchange (β_ K₂ K₁).hom (ihomSwapHom_s4d K₁ K₂ Q)).symm
  have h3 : ((K₁ ⊗ K₂) ◁ ihomSwapHom_s4d K₁ K₂ Q) ≫ (α_ K₁ K₂ Y).hom =
      (α_ K₁ K₂ X).hom ≫ (K₁ ◁ (K₂ ◁ ihomSwapHom_s4d K₁ K₂ Q)) :=
    (associator_naturality_right K₁ K₂ (ihomSwapHom_s4d K₁ K₂ Q)).symm
  have h4 : (K₁ ◁ (K₂ ◁ ihomSwapHom_s4d K₁ K₂ Q)) ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 Y)) =
      MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomSwapHom_s4d K₁ K₂ Q)) := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
      Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h1,
    Category.assoc _ ((K₂ ⊗ K₁) ◁ _), h2, ← Category.assoc,
    Category.assoc _ ((K₁ ⊗ K₂) ◁ _), h3]
  simp only [Category.assoc]
  rw [h4]
  dsimp only [ihomSwapHom_s4d]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have hba : MonoidalCategory.whiskerRight (β_ K₂ K₁).hom X ≫
      MonoidalCategory.whiskerRight (β_ K₁ K₂).hom X = 𝟙 ((K₂ ⊗ K₁) ⊗ X) := by
    rw [← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight]
  have ha1 : (α_ K₂ K₁ X).inv ≫ (α_ K₂ K₁ X).hom = 𝟙 _ := Iso.inv_hom_id _
  have ha2 : (α_ K₁ K₂ X).hom ≫ (α_ K₁ K₂ X).inv = 𝟙 _ := Iso.hom_inv_id _
  calc ((((α_ K₂ K₁ X).inv ≫ MonoidalCategory.whiskerRight (β_ K₂ K₁).hom X) ≫ (α_ K₁ K₂ X).hom) ≫
          (α_ K₁ K₂ X).inv ≫ MonoidalCategory.whiskerRight (β_ K₁ K₂).hom X ≫ (α_ K₂ K₁ X).hom ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)))
      = (((α_ K₂ K₁ X).inv ≫ MonoidalCategory.whiskerRight (β_ K₂ K₁).hom X) ≫
          ((α_ K₁ K₂ X).hom ≫ (α_ K₁ K₂ X).inv)) ≫
          MonoidalCategory.whiskerRight (β_ K₁ K₂).hom X ≫ (α_ K₂ K₁ X).hom ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) := by
        simp only [Category.assoc]
    _ = ((α_ K₂ K₁ X).inv ≫ (MonoidalCategory.whiskerRight (β_ K₂ K₁).hom X ≫
          MonoidalCategory.whiskerRight (β_ K₁ K₂).hom X)) ≫
          (α_ K₂ K₁ X).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) := by
        rw [ha2, Category.comp_id]; simp only [Category.assoc]
    _ = ((α_ K₂ K₁ X).inv ≫ (α_ K₂ K₁ X).hom) ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) := by
        rw [hba, Category.comp_id, Category.assoc]
    _ = _ := by rw [ha1, Category.id_comp]

private noncomputable def ihomSwapQCatIso_s4d (K₁ K₂ : SSet.{u}) (Q : SSet.QCat.{u}) :
    functorQCat K₁ (functorQCat K₂ Q (canonicalFunctorQuasicategory K₂ Q))
        (canonicalFunctorQuasicategory K₁ _) ≅
      functorQCat K₂ (functorQCat K₁ Q (canonicalFunctorQuasicategory K₁ Q))
        (canonicalFunctorQuasicategory K₂ _) where
  hom := ObjectProperty.homMk (ihomSwapHom_s4d K₁ K₂ Q.obj)
  inv := ObjectProperty.homMk (ihomSwapHom_s4d K₂ K₁ Q.obj)
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact ihomSwapHom_comp_s4d K₁ K₂ Q.obj
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact ihomSwapHom_comp_s4d K₂ K₁ Q.obj

private lemma ihomSwapHom_natural_precomp_s4d (K₁ : SSet.{u}) {K₂' K₂ : SSet.{u}}
    (i : K₂' ⟶ K₂) (Q : SSet.{u}) :
    (ihom K₁).map ((MonoidalClosed.pre i).app Q) ≫ ihomSwapHom_s4d K₁ K₂' Q =
      ihomSwapHom_s4d K₁ K₂ Q ≫ (MonoidalClosed.pre i).app ((ihom K₁).obj Q) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app]
  conv_lhs => rhs; unfold ihomSwapHom_s4d
  conv_rhs => rhs; unfold ihomSwapHom_s4d
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  rw [MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_curry]
  let X := (ihom K₁).obj ((ihom K₂).obj Q)
  let X' := (ihom K₁).obj ((ihom K₂').obj Q)
  let f := (ihom K₁).map ((MonoidalClosed.pre i).app Q)
  have hl : (K₁ ◁ (K₂' ◁ f)) ≫ (α_ K₁ K₂' X').inv =
      (α_ K₁ K₂' X).inv ≫ ((K₁ ⊗ K₂') ◁ f) :=
    (associator_inv_naturality_right K₁ K₂' f).symm
  have hl2 : ((K₁ ⊗ K₂') ◁ f) ≫ MonoidalCategory.whiskerRight (β_ K₁ K₂').hom X' =
      MonoidalCategory.whiskerRight (β_ K₁ K₂').hom X ≫ ((K₂' ⊗ K₁) ◁ f) :=
    (MonoidalCategory.whisker_exchange (β_ K₁ K₂').hom f).symm
  have hl3 : ((K₂' ⊗ K₁) ◁ f) ≫ (α_ K₂' K₁ X').hom =
      (α_ K₂' K₁ X).hom ≫ (K₂' ◁ (K₁ ◁ f)) :=
    (associator_naturality_right K₂' K₁ f).symm
  have hl4 : (K₂' ◁ (K₁ ◁ f)) ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X')) =
      (i ▷ (K₁ ⊗ X)) ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
      Category.comp_id]
    have hf_unc : MonoidalClosed.uncurry f = MonoidalClosed.uncurry (𝟙 X) ≫ (MonoidalClosed.pre i).app Q := by
      dsimp only [f]
      rw [← Category.id_comp ((ihom K₁).map _), MonoidalClosed.uncurry_natural_right]
    rw [hf_unc, MonoidalClosed.uncurry_pre_app]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hl,
    Category.assoc _ ((K₁ ⊗ K₂') ◁ _), hl2, ← Category.assoc,
    Category.assoc _ ((K₂' ⊗ K₁) ◁ _), hl3]
  simp only [Category.assoc]
  rw [hl4]
  have hr1 : (K₁ ◁ (i ▷ X)) ≫ (α_ K₁ K₂ X).inv =
      (α_ K₁ K₂' X).inv ≫ MonoidalCategory.whiskerRight (K₁ ◁ i) X :=
    (associator_inv_naturality_middle K₁ i X).symm
  have hr2 : MonoidalCategory.whiskerRight (K₁ ◁ i) X ≫ MonoidalCategory.whiskerRight (β_ K₁ K₂).hom X =
      MonoidalCategory.whiskerRight (β_ K₁ K₂').hom X ≫ MonoidalCategory.whiskerRight (i ▷ K₁) X := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, BraidedCategory.braiding_naturality_right]
  have hr3 : MonoidalCategory.whiskerRight (i ▷ K₁) X ≫ (α_ K₂ K₁ X).hom =
      (α_ K₂' K₁ X).hom ≫ (i ▷ (K₁ ⊗ X)) :=
    (associator_naturality_left i K₁ X).symm
  change (α_ K₁ K₂' X).inv ≫ MonoidalCategory.whiskerRight (β_ K₁ K₂').hom X ≫
      (α_ K₂' K₁ X).hom ≫ (i ▷ (K₁ ⊗ X)) ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) =
    (K₁ ◁ (i ▷ X)) ≫ (α_ K₁ K₂ X).inv ≫ MonoidalCategory.whiskerRight (β_ K₁ K₂).hom X ≫
      (α_ K₂ K₁ X).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X))
  rw [← Category.assoc (K₁ ◁ _), hr1, Category.assoc,
    ← Category.assoc (MonoidalCategory.whiskerRight (K₁ ◁ i) X), hr2, Category.assoc,
    ← Category.assoc (MonoidalCategory.whiskerRight (i ▷ K₁) X), hr3]
  simp only [Category.assoc]

private lemma ihomSwapQCatIso_comp_restriction_s4d (K₁ : SSet.{u}) {K₂' K₂ : SSet.{u}}
    (i : K₂' ⟶ K₂) (Q : SSet.QCat.{u}) :
    functorQCatPostcomp_s4d K₁ (functorQCatRestriction i Q) ≫ (ihomSwapQCatIso_s4d K₁ K₂' Q).hom =
      (ihomSwapQCatIso_s4d K₁ K₂ Q).hom ≫
        functorQCatRestriction i (functorQCat K₁ Q (canonicalFunctorQuasicategory K₁ Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact ihomSwapHom_natural_precomp_s4d K₁ i Q.obj

private lemma ihomSwapHom_comp_unitIso_hom_s4d (K : SSet.{u}) (B : SSet.{u}) :
    ihomSwapHom_s4d K (𝟙_ SSet.{u}) B ≫
        ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj ((ihom K).obj B))).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app ((ihom K).obj B)) =
      (ihom K).map ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B)).inv ≫
        (ihom.ev (𝟙_ SSet.{u})).app B) := by
  let X := (ihom K).obj ((ihom (𝟙_ SSet.{u})).obj B)
  have hL : ihomSwapHom_s4d K (𝟙_ SSet.{u}) B ≫
        ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj ((ihom K).obj B))).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app ((ihom K).obj B)) =
      (MonoidalCategory.leftUnitor X).inv ≫ MonoidalClosed.uncurry (ihomSwapHom_s4d K (𝟙_ SSet.{u}) B) := by
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      ← MonoidalClosed.uncurry_eq]
  rw [hL]
  dsimp only [ihomSwapHom_s4d]
  rw [MonoidalClosed.uncurry_curry]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hR : MonoidalClosed.uncurry
        ((ihom K).map ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B)).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app B)) =
      (ihom.ev K).app ((ihom (𝟙_ SSet.{u})).obj B) ≫
        (MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B)).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app B := by
    rw [← Category.id_comp ((ihom K).map _), MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_eq]
    simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id]
  rw [hR]
  have hunit : (K ◁ (MonoidalCategory.leftUnitor X).inv) ≫ (α_ K (𝟙_ SSet.{u}) X).inv ≫
      ((β_ K (𝟙_ SSet.{u})).hom ▷ X) ≫ (α_ (𝟙_ SSet.{u}) K X).hom =
      (MonoidalCategory.leftUnitor (K ⊗ X)).inv := by
    have hb : (β_ K (𝟙_ SSet.{u})).hom = (ρ_ K).hom ≫ (MonoidalCategory.leftUnitor K).inv := by
      simp
    rw [hb]
    monoidal
  have hev : MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) =
      (MonoidalCategory.leftUnitor (K ⊗ X)).hom ≫ (ihom.ev K).app ((ihom (𝟙_ SSet.{u})).obj B) ≫
        (MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj B)).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app B := by
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id]
    rw [← Category.assoc ((MonoidalCategory.leftUnitor _).hom),
      ← MonoidalCategory.leftUnitor_naturality, Category.assoc,
      ← Category.assoc ((MonoidalCategory.leftUnitor _).hom)]
    dsimp only [Functor.id_obj]
    rw [Iso.hom_inv_id, Category.id_comp]
  change ((K ◁ (MonoidalCategory.leftUnitor X).inv) ≫ (α_ K (𝟙_ SSet.{u}) X).inv ≫
      ((β_ K (𝟙_ SSet.{u})).hom ▷ X) ≫ (α_ (𝟙_ SSet.{u}) K X).hom) ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 X)) = _
  rw [hunit, hev, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private lemma ihomSwapHom_comp_arrowDom_s4d (K : SSet.{u}) (B : SSet.QCat.{u}) :
    ihomSwapHom_s4d K (Δ[1] : SSet.{u}) B.obj ≫
        (qcatArrowDom (functorQCat K B (canonicalFunctorQuasicategory K B))).hom =
      (functorQCatPostcomp_s4d K (qcatArrowDom B)).hom := by
  have h1 := ihomSwapHom_natural_precomp_s4d K EnrichedMappingCylinder.standardIntervalZero B.obj
  have h2 := ihomSwapHom_comp_unitIso_hom_s4d K B.obj
  dsimp only [qcatArrowDom, functorQCatPostcomp_s4d, functorQCatRestriction, functorQCatUnitIso]
  change ihomSwapHom_s4d K (Δ[1] : SSet.{u}) B.obj ≫
      ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app _ ≫
        ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app ((ihom K).obj B.obj))) =
    (ihom K).map ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj ≫
      ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj))
  rw [(ihom K).map_comp, ← Category.assoc, ← h1, Category.assoc, h2]

private lemma ihomSwapHom_comp_arrowCod_s4d (K : SSet.{u}) (B : SSet.QCat.{u}) :
    ihomSwapHom_s4d K (Δ[1] : SSet.{u}) B.obj ≫
        (qcatArrowCod (functorQCat K B (canonicalFunctorQuasicategory K B))).hom =
      (functorQCatPostcomp_s4d K (qcatArrowCod B)).hom := by
  have h1 := ihomSwapHom_natural_precomp_s4d K EnrichedMappingCylinder.standardIntervalOne B.obj
  have h2 := ihomSwapHom_comp_unitIso_hom_s4d K B.obj
  dsimp only [qcatArrowCod, functorQCatPostcomp_s4d, functorQCatRestriction, functorQCatUnitIso]
  change ihomSwapHom_s4d K (Δ[1] : SSet.{u}) B.obj ≫
      ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app _ ≫
        ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app ((ihom K).obj B.obj))) =
    (ihom K).map ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj ≫
      ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj))
  rw [(ihom K).map_comp, ← Category.assoc, ← h1, Category.assoc, h2]

private lemma internalHomEvaluationAtVertex_eq_pre_comp_unit_s4d
    (K Q : SSet.{u}) (k : K _⦋0⦌) :
    internalHomEvaluationAtVertex K Q k =
      (MonoidalClosed.pre ((SSet.unitHomEquiv K).symm k)).app Q ≫
        ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj Q)).inv ≫
          (ihom.ev (𝟙_ SSet.{u})).app Q) := by
  dsimp only [internalHomEvaluationAtVertex]
  rw [← Category.assoc ((MonoidalClosed.pre _).app Q),
    MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  congr 1

private lemma internalHomEvaluationAtVertex_natural_s4d (K : SSet.{u}) {X Y : SSet.{u}}
    (f : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map f ≫ internalHomEvaluationAtVertex K Y k =
      internalHomEvaluationAtVertex K X k ≫ f := by
  rw [internalHomEvaluationAtVertex_eq_pre_comp_unit_s4d K Y k,
    internalHomEvaluationAtVertex_eq_pre_comp_unit_s4d K X k,
    ← Category.assoc, (MonoidalClosed.pre ((SSet.unitHomEquiv K).symm k)).naturality f,
    Category.assoc, Category.assoc]
  congr 1

private lemma ihomSwapHom_comp_evalVertex_s4d (K₁ K₂ : SSet.{u}) (Q : SSet.{u})
    (k₁ : K₁ _⦋0⦌) :
    ihomSwapHom_s4d K₁ K₂ Q ≫
        (ihom K₂).map (internalHomEvaluationAtVertex K₁ Q k₁) =
      internalHomEvaluationAtVertex K₁ ((ihom K₂).obj Q) k₁ := by
  rw [internalHomEvaluationAtVertex_eq_pre_comp_unit_s4d K₁ Q k₁,
    internalHomEvaluationAtVertex_eq_pre_comp_unit_s4d K₁ ((ihom K₂).obj Q) k₁,
    (ihom K₂).map_comp]
  have h1 : ihomSwapHom_s4d K₁ K₂ Q ≫
      (ihom K₂).map ((MonoidalClosed.pre ((SSet.unitHomEquiv K₁).symm k₁)).app Q) =
      (MonoidalClosed.pre ((SSet.unitHomEquiv K₁).symm k₁)).app ((ihom K₂).obj Q) ≫
        ihomSwapHom_s4d (𝟙_ SSet.{u}) K₂ Q := by
    have hnat := ihomSwapHom_natural_precomp_s4d K₂ ((SSet.unitHomEquiv K₁).symm k₁) Q
    have hinv1 := ihomSwapHom_comp_s4d K₁ K₂ Q
    have hinv2 := ihomSwapHom_comp_s4d K₂ (𝟙_ SSet.{u}) Q
    calc ihomSwapHom_s4d K₁ K₂ Q ≫
          (ihom K₂).map ((MonoidalClosed.pre ((SSet.unitHomEquiv K₁).symm k₁)).app Q)
        = ihomSwapHom_s4d K₁ K₂ Q ≫
            ((ihom K₂).map ((MonoidalClosed.pre ((SSet.unitHomEquiv K₁).symm k₁)).app Q) ≫
              (ihomSwapHom_s4d K₂ (𝟙_ SSet.{u}) Q ≫ ihomSwapHom_s4d (𝟙_ SSet.{u}) K₂ Q)) := by
          rw [hinv2, Category.comp_id]
      _ = (ihomSwapHom_s4d K₁ K₂ Q ≫ ihomSwapHom_s4d K₂ K₁ Q) ≫
            (MonoidalClosed.pre ((SSet.unitHomEquiv K₁).symm k₁)).app ((ihom K₂).obj Q) ≫
            ihomSwapHom_s4d (𝟙_ SSet.{u}) K₂ Q := by
          rw [← Category.assoc ((ihom K₂).map _), hnat]; simp only [Category.assoc]
      _ = _ := by rw [hinv1, Category.id_comp]
  have h2 : ihomSwapHom_s4d (𝟙_ SSet.{u}) K₂ Q ≫
      (ihom K₂).map ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj Q)).inv ≫
        (ihom.ev (𝟙_ SSet.{u})).app Q) =
      (MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj ((ihom K₂).obj Q))).inv ≫
        (ihom.ev (𝟙_ SSet.{u})).app ((ihom K₂).obj Q) := by
    have hu := ihomSwapHom_comp_unitIso_hom_s4d K₂ Q
    have hinv := ihomSwapHom_comp_s4d (𝟙_ SSet.{u}) K₂ Q
    calc ihomSwapHom_s4d (𝟙_ SSet.{u}) K₂ Q ≫
          (ihom K₂).map ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj Q)).inv ≫
            (ihom.ev (𝟙_ SSet.{u})).app Q)
        = (ihomSwapHom_s4d (𝟙_ SSet.{u}) K₂ Q ≫ ihomSwapHom_s4d K₂ (𝟙_ SSet.{u}) Q) ≫
            ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj ((ihom K₂).obj Q))).inv ≫
              (ihom.ev (𝟙_ SSet.{u})).app ((ihom K₂).obj Q)) := by
          rw [Category.assoc, hu]
      _ = _ := by rw [hinv, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, h2]

private lemma qcatArrowFunctor_comp_arrowDom_s4d {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    (qcatArrowFunctor_s4d f).hom ≫ (qcatArrowDom B).hom =
      (qcatArrowDom A).hom ≫ f.hom := by
  change (ihom (Δ[1] : SSet.{u})).map f.hom ≫
      ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app B.obj ≫
        ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj)) =
    ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).app A.obj ≫
      ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app A.obj)) ≫ f.hom
  rw [← Category.assoc,
    (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalZero).naturality f.hom,
    Category.assoc, Category.assoc]
  congr 1

private lemma qcatArrowFunctor_comp_arrowCod_s4d {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    (qcatArrowFunctor_s4d f).hom ≫ (qcatArrowCod B).hom =
      (qcatArrowCod A).hom ≫ f.hom := by
  change (ihom (Δ[1] : SSet.{u})).map f.hom ≫
      ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app B.obj ≫
        ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app B.obj)) =
    ((MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).app A.obj ≫
      ((MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app A.obj)) ≫ f.hom
  rw [← Category.assoc,
    (MonoidalClosed.pre EnrichedMappingCylinder.standardIntervalOne).naturality f.hom,
    Category.assoc, Category.assoc]
  congr 1

private noncomputable def qcatCommaIsoOfConjs_s4d {C' C S' S : SSet.QCat.{u}}
    (eC : C' ≅ C) (eS : S' ≅ S) (L : C ⟶ S) :
    qcatComma (eC.hom ≫ L ≫ eS.inv) ≅ qcatComma L := by
  let L' := eC.hom ≫ L ≫ eS.inv
  let hom_sset : (qcatComma L').obj ⟶ (qcatComma L).obj :=
    pullback.lift
      (pullback.fst L'.hom (qcatArrowDom S').hom ≫ eC.hom.hom)
      (pullback.snd L'.hom (qcatArrowDom S').hom ≫ (qcatArrowFunctor_s4d eS.hom).hom)
      (by
        have hcond := pullback.condition (f := L'.hom) (g := (qcatArrowDom S').hom)
        have hdom := qcatArrowFunctor_comp_arrowDom_s4d eS.hom
        calc (pullback.fst L'.hom (qcatArrowDom S').hom ≫ eC.hom.hom) ≫ L.hom
            = pullback.fst L'.hom (qcatArrowDom S').hom ≫ (eC.hom.hom ≫ L.hom) := by
              rw [Category.assoc]
          _ = pullback.fst L'.hom (qcatArrowDom S').hom ≫ (L'.hom ≫ eS.hom.hom) := by
              congr 1
              change eC.hom.hom ≫ L.hom = (eC.hom.hom ≫ L.hom ≫ eS.inv.hom) ≫ eS.hom.hom
              rw [Category.assoc, Category.assoc,
                show eS.inv.hom ≫ eS.hom.hom = 𝟙 S.obj from congrArg InducedCategory.Hom.hom eS.inv_hom_id,
                Category.comp_id]
          _ = (pullback.fst L'.hom (qcatArrowDom S').hom ≫ L'.hom) ≫ eS.hom.hom := by
              rw [← Category.assoc]
          _ = (pullback.snd L'.hom (qcatArrowDom S').hom ≫ (qcatArrowDom S').hom) ≫ eS.hom.hom := by
              rw [hcond]
          _ = (pullback.snd L'.hom (qcatArrowDom S').hom ≫ (qcatArrowFunctor_s4d eS.hom).hom) ≫
                (qcatArrowDom S).hom := by
              rw [Category.assoc, Category.assoc, hdom])
  let inv_sset : (qcatComma L).obj ⟶ (qcatComma L').obj :=
    pullback.lift
      (pullback.fst L.hom (qcatArrowDom S).hom ≫ eC.inv.hom)
      (pullback.snd L.hom (qcatArrowDom S).hom ≫ (qcatArrowFunctor_s4d eS.inv).hom)
      (by
        have hcond := pullback.condition (f := L.hom) (g := (qcatArrowDom S).hom)
        have hdom := qcatArrowFunctor_comp_arrowDom_s4d eS.inv
        calc (pullback.fst L.hom (qcatArrowDom S).hom ≫ eC.inv.hom) ≫ L'.hom
            = pullback.fst L.hom (qcatArrowDom S).hom ≫ (L.hom ≫ eS.inv.hom) := by
              change (pullback.fst L.hom (qcatArrowDom S).hom ≫ eC.inv.hom) ≫
                  (eC.hom.hom ≫ L.hom ≫ eS.inv.hom) = _
              rw [Category.assoc _ eC.inv.hom, ← Category.assoc eC.inv.hom,
                show eC.inv.hom ≫ eC.hom.hom = 𝟙 C.obj from congrArg InducedCategory.Hom.hom eC.inv_hom_id,
                Category.id_comp]
          _ = (pullback.fst L.hom (qcatArrowDom S).hom ≫ L.hom) ≫ eS.inv.hom := by
              rw [← Category.assoc]
          _ = (pullback.snd L.hom (qcatArrowDom S).hom ≫ (qcatArrowDom S).hom) ≫ eS.inv.hom := by
              rw [hcond]
          _ = (pullback.snd L.hom (qcatArrowDom S).hom ≫ (qcatArrowFunctor_s4d eS.inv).hom) ≫
                (qcatArrowDom S').hom := by
              rw [Category.assoc, Category.assoc, hdom])
  refine ⟨ObjectProperty.homMk hom_sset, ObjectProperty.homMk inv_sset, ?_, ?_⟩
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (hom_sset ≫ inv_sset) ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        show eC.hom.hom ≫ eC.inv.hom = 𝟙 C'.obj from congrArg InducedCategory.Hom.hom eC.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · change (hom_sset ≫ inv_sset) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        show (qcatArrowFunctor_s4d eS.hom).hom ≫ (qcatArrowFunctor_s4d eS.inv).hom = 𝟙 _ from by
          change (ihom (Δ[1] : SSet.{u})).map eS.hom.hom ≫ (ihom (Δ[1] : SSet.{u})).map eS.inv.hom =
            𝟙 ((ihom (Δ[1] : SSet.{u})).obj S'.obj)
          rw [← (ihom (Δ[1] : SSet.{u})).map_comp,
            show eS.hom.hom ≫ eS.inv.hom = 𝟙 S'.obj from congrArg InducedCategory.Hom.hom eS.hom_inv_id,
            (ihom (Δ[1] : SSet.{u})).map_id],
        Category.comp_id, Category.id_comp]
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (inv_sset ≫ hom_sset) ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        show eC.inv.hom ≫ eC.hom.hom = 𝟙 C.obj from congrArg InducedCategory.Hom.hom eC.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · change (inv_sset ≫ hom_sset) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        show (qcatArrowFunctor_s4d eS.inv).hom ≫ (qcatArrowFunctor_s4d eS.hom).hom = 𝟙 _ from by
          change (ihom (Δ[1] : SSet.{u})).map eS.inv.hom ≫ (ihom (Δ[1] : SSet.{u})).map eS.hom.hom =
            𝟙 ((ihom (Δ[1] : SSet.{u})).obj S.obj)
          rw [← (ihom (Δ[1] : SSet.{u})).map_comp,
            show eS.inv.hom ≫ eS.hom.hom = 𝟙 S.obj from congrArg InducedCategory.Hom.hom eS.inv_hom_id,
            (ihom (Δ[1] : SSet.{u})).map_id],
        Category.comp_id, Category.id_comp]

private lemma qcatCommaIsoOfConjs_hom_snd_s4d {C' C S' S : SSet.QCat.{u}}
    (eC : C' ≅ C) (eS : S' ≅ S) (L : C ⟶ S) :
    (qcatCommaIsoOfConjs_s4d eC eS L).hom.hom ≫ (qcatCommaSnd L).hom =
      (qcatCommaSnd (eC.hom ≫ L ≫ eS.inv)).hom ≫ eS.hom.hom := by
  let L' := eC.hom ≫ L ≫ eS.inv
  change (qcatCommaIsoOfConjs_s4d eC eS L).hom.hom ≫
      (pullback.snd L.hom (qcatArrowDom S).hom ≫ (qcatArrowCod S).hom) =
    (pullback.snd L'.hom (qcatArrowDom S').hom ≫ (qcatArrowCod S').hom) ≫ eS.hom.hom
  have hfac : (qcatCommaIsoOfConjs_s4d eC eS L).hom.hom ≫ pullback.snd L.hom (qcatArrowDom S).hom =
      pullback.snd L'.hom (qcatArrowDom S').hom ≫ (qcatArrowFunctor_s4d eS.hom).hom :=
    pullback.lift_snd _ _ _
  calc (qcatCommaIsoOfConjs_s4d eC eS L).hom.hom ≫
        (pullback.snd L.hom (qcatArrowDom S).hom ≫ (qcatArrowCod S).hom)
      = ((qcatCommaIsoOfConjs_s4d eC eS L).hom.hom ≫ pullback.snd L.hom (qcatArrowDom S).hom) ≫
          (qcatArrowCod S).hom := by
        exact (Category.assoc _ _ _).symm
    _ = (pullback.snd L'.hom (qcatArrowDom S').hom ≫ (qcatArrowFunctor_s4d eS.hom).hom) ≫
          (qcatArrowCod S).hom := by
        rw [hfac]
    _ = pullback.snd L'.hom (qcatArrowDom S').hom ≫
          ((qcatArrowFunctor_s4d eS.hom).hom ≫ (qcatArrowCod S).hom) :=
        Category.assoc _ _ _
    _ = (pullback.snd L'.hom (qcatArrowDom S').hom ≫ (qcatArrowCod S').hom) ≫ eS.hom.hom := by
        rw [qcatArrowFunctor_comp_arrowCod_s4d eS.hom, ← Category.assoc]

private lemma isPullback_ihom_map_s4d (K : SSet.{u}) {X Y Z : SSet.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback ((ihom K).map (pullback.fst f g)) ((ihom K).map (pullback.snd f g))
      ((ihom K).map f) ((ihom K).map g) :=
  (IsPullback.of_hasPullback f g).map (ihom K)

private noncomputable def qcatCommaConjIso_s4d (K : SSet.{u}) {C S : SSet.QCat.{u}}
    (L : C ⟶ S) :
    qcatComma (functorQCatPostcomp_s4d K L) ≅
      functorQCat K (qcatComma L) (canonicalFunctorQuasicategory K (qcatComma L)) := by
  let FK := fun (Z : SSet.QCat.{u}) ↦ functorQCat K Z (canonicalFunctorQuasicategory K Z)
  let L_K := functorQCatPostcomp_s4d K L
  let hp := isPullback_ihom_map_s4d K L.hom (qcatArrowDom S).hom
  let hom_sset : (qcatComma L_K).obj ⟶ (FK (qcatComma L)).obj :=
    hp.lift
      (pullback.fst L_K.hom (qcatArrowDom (FK S)).hom)
      (pullback.snd L_K.hom (qcatArrowDom (FK S)).hom ≫
        (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom)
      (by
        have hcond := pullback.condition (f := L_K.hom) (g := (qcatArrowDom (FK S)).hom)
        have hdom := ihomSwapHom_comp_arrowDom_s4d K S
        calc pullback.fst L_K.hom (qcatArrowDom (FK S)).hom ≫ (ihom K).map L.hom
            = pullback.snd L_K.hom (qcatArrowDom (FK S)).hom ≫ (qcatArrowDom (FK S)).hom := hcond
          _ = pullback.snd L_K.hom (qcatArrowDom (FK S)).hom ≫
                (ihomSwapHom_s4d (Δ[1] : SSet.{u}) K S.obj ≫
                  (ihomSwapHom_s4d K (Δ[1] : SSet.{u}) S.obj ≫ (qcatArrowDom (FK S)).hom)) := by
              rw [← Category.assoc (ihomSwapHom_s4d _ _ _), ihomSwapHom_comp_s4d, Category.id_comp]
          _ = (pullback.snd L_K.hom (qcatArrowDom (FK S)).hom ≫
                ihomSwapHom_s4d (Δ[1] : SSet.{u}) K S.obj) ≫ (ihom K).map (qcatArrowDom S).hom := by
              rw [hdom, Category.assoc]; rfl)
  let inv_sset : (FK (qcatComma L)).obj ⟶ (qcatComma L_K).obj :=
    pullback.lift
      ((ihom K).map (pullback.fst L.hom (qcatArrowDom S).hom))
      ((ihom K).map (pullback.snd L.hom (qcatArrowDom S).hom) ≫
        (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).hom.hom)
      (by
        have hcond := congrArg (ihom K).map
          (pullback.condition (f := L.hom) (g := (qcatArrowDom S).hom))
        simp only [(ihom K).map_comp] at hcond
        change (ihom K).map (pullback.fst L.hom (qcatArrowDom S).hom) ≫ (ihom K).map L.hom =
          ((ihom K).map (pullback.snd L.hom (qcatArrowDom S).hom) ≫
            ihomSwapHom_s4d K (Δ[1] : SSet.{u}) S.obj) ≫ (qcatArrowDom (FK S)).hom
        rw [hcond, Category.assoc, ihomSwapHom_comp_arrowDom_s4d K S]
        rfl)
  refine ⟨ObjectProperty.homMk hom_sset, ObjectProperty.homMk inv_sset, ?_, ?_⟩
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (hom_sset ≫ inv_sset) ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact hp.lift_fst _ _ _
    · change (hom_sset ≫ inv_sset) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        hp.lift_snd _ _ _, Category.assoc,
        show (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom ≫
            (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).hom.hom = 𝟙 _ from
          congrArg InducedCategory.Hom.hom (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv_hom_id,
        Category.comp_id]
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hp.hom_ext
    · change (inv_sset ≫ hom_sset) ≫ (ihom K).map (pullback.fst L.hom (qcatArrowDom S).hom) =
          𝟙 _ ≫ (ihom K).map (pullback.fst L.hom (qcatArrowDom S).hom)
      rw [Category.assoc, hp.lift_fst _ _ _, pullback.lift_fst, Category.id_comp]
    · change (inv_sset ≫ hom_sset) ≫ (ihom K).map (pullback.snd L.hom (qcatArrowDom S).hom) =
          𝟙 _ ≫ (ihom K).map (pullback.snd L.hom (qcatArrowDom S).hom)
      rw [Category.assoc, hp.lift_snd _ _ _, ← Category.assoc, pullback.lift_snd,
        Category.assoc,
        show (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).hom.hom ≫
            (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom = 𝟙 _ from
          congrArg InducedCategory.Hom.hom (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).hom_inv_id]
      change (ihom K).map (pullback.snd L.hom (qcatArrowDom S).hom) ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]

private lemma qcatCommaConjIso_hom_fst_s4d (K : SSet.{u}) {C S : SSet.QCat.{u}} (L : C ⟶ S) :
    (qcatCommaConjIso_s4d K L).hom.hom ≫ (functorQCatPostcomp_s4d K (qcatCommaFst L)).hom =
      (qcatCommaFst (functorQCatPostcomp_s4d K L)).hom :=
  (isPullback_ihom_map_s4d K L.hom (qcatArrowDom S).hom).lift_fst _ _ _

private lemma qcatCommaConjIso_hom_snd_s4d (K : SSet.{u}) {C S : SSet.QCat.{u}} (L : C ⟶ S) :
    (qcatCommaConjIso_s4d K L).hom.hom ≫ (functorQCatPostcomp_s4d K (qcatCommaSnd L)).hom =
      (qcatCommaSnd (functorQCatPostcomp_s4d K L)).hom := by
  let FK_S := functorQCat K S (canonicalFunctorQuasicategory K S)
  let L_K := functorQCatPostcomp_s4d K L
  change (qcatCommaConjIso_s4d K L).hom.hom ≫
      (ihom K).map (pullback.snd L.hom (qcatArrowDom S).hom ≫ (qcatArrowCod S).hom) =
    pullback.snd L_K.hom (qcatArrowDom FK_S).hom ≫ (qcatArrowCod FK_S).hom
  rw [(ihom K).map_comp, ← Category.assoc]
  have hfac : (qcatCommaConjIso_s4d K L).hom.hom ≫ (ihom K).map (pullback.snd L.hom (qcatArrowDom S).hom) =
      pullback.snd L_K.hom (qcatArrowDom FK_S).hom ≫
        (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom :=
    (isPullback_ihom_map_s4d K L.hom (qcatArrowDom S).hom).lift_snd _ _ _
  rw [hfac, Category.assoc]
  congr 1
  have hcod := ihomSwapHom_comp_arrowCod_s4d K S
  calc (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom ≫ (ihom K).map (qcatArrowCod S).hom
      = (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom ≫
          ((ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).hom.hom ≫ (qcatArrowCod FK_S).hom) := by
        change _ = (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom ≫
          (ihomSwapHom_s4d K (Δ[1] : SSet.{u}) S.obj ≫ (qcatArrowCod FK_S).hom)
        rw [hcod]; rfl
    _ = (qcatArrowCod FK_S).hom := by
        rw [← Category.assoc,
          show (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv.hom ≫
              (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).hom.hom = 𝟙 _ from
            congrArg InducedCategory.Hom.hom (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) S).inv_hom_id,
          Category.id_comp]

private noncomputable def qcatCocommaConjIso_s4d (K : SSet.{u}) {B A : SSet.QCat.{u}}
    (R : B ⟶ A) :
    functorQCat K (qcatCocomma R) (canonicalFunctorQuasicategory K (qcatCocomma R)) ≅
      qcatCocomma (functorQCatPostcomp_s4d K R) := by
  let FK := fun (Z : SSet.QCat.{u}) ↦ functorQCat K Z (canonicalFunctorQuasicategory K Z)
  let R_K := functorQCatPostcomp_s4d K R
  let hp := isPullback_ihom_map_s4d K (qcatArrowCod A).hom R.hom
  let hom_sset : (FK (qcatCocomma R)).obj ⟶ (qcatCocomma R_K).obj :=
    pullback.lift
      ((ihom K).map (pullback.fst (qcatArrowCod A).hom R.hom) ≫
        (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).hom.hom)
      ((ihom K).map (pullback.snd (qcatArrowCod A).hom R.hom))
      (by
        have hcond := congrArg (ihom K).map
          (pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom))
        simp only [(ihom K).map_comp] at hcond
        change ((ihom K).map (pullback.fst (qcatArrowCod A).hom R.hom) ≫
            ihomSwapHom_s4d K (Δ[1] : SSet.{u}) A.obj) ≫ (qcatArrowCod (FK A)).hom =
          (ihom K).map (pullback.snd (qcatArrowCod A).hom R.hom) ≫ (ihom K).map R.hom
        rw [Category.assoc, ihomSwapHom_comp_arrowCod_s4d K A]
        exact hcond)
  let inv_sset : (qcatCocomma R_K).obj ⟶ (FK (qcatCocomma R)).obj :=
    hp.lift
      (pullback.fst (qcatArrowCod (FK A)).hom R_K.hom ≫
        (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).inv.hom)
      (pullback.snd (qcatArrowCod (FK A)).hom R_K.hom)
      (by
        have hcond := pullback.condition (f := (qcatArrowCod (FK A)).hom) (g := R_K.hom)
        have hcod := ihomSwapHom_comp_arrowCod_s4d K A
        calc (pullback.fst (qcatArrowCod (FK A)).hom R_K.hom ≫
              ihomSwapHom_s4d (Δ[1] : SSet.{u}) K A.obj) ≫ (ihom K).map (qcatArrowCod A).hom
            = pullback.fst (qcatArrowCod (FK A)).hom R_K.hom ≫
                (ihomSwapHom_s4d (Δ[1] : SSet.{u}) K A.obj ≫
                  (ihomSwapHom_s4d K (Δ[1] : SSet.{u}) A.obj ≫ (qcatArrowCod (FK A)).hom)) := by
              rw [Category.assoc, hcod]; rfl
          _ = pullback.fst (qcatArrowCod (FK A)).hom R_K.hom ≫ (qcatArrowCod (FK A)).hom := by
              rw [← Category.assoc (ihomSwapHom_s4d _ _ _), ihomSwapHom_comp_s4d, Category.id_comp]
          _ = pullback.snd (qcatArrowCod (FK A)).hom R_K.hom ≫ R_K.hom := hcond)
  refine ⟨ObjectProperty.homMk hom_sset, ObjectProperty.homMk inv_sset, ?_, ?_⟩
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hp.hom_ext
    · change (hom_sset ≫ inv_sset) ≫ (ihom K).map (pullback.fst (qcatArrowCod A).hom R.hom) =
          𝟙 _ ≫ (ihom K).map (pullback.fst (qcatArrowCod A).hom R.hom)
      rw [Category.assoc, hp.lift_fst _ _ _, ← Category.assoc, pullback.lift_fst,
        Category.assoc,
        show (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).hom.hom ≫
            (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).inv.hom = 𝟙 _ from
          congrArg InducedCategory.Hom.hom (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).hom_inv_id]
      change (ihom K).map (pullback.fst (qcatArrowCod A).hom R.hom) ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
    · change (hom_sset ≫ inv_sset) ≫ (ihom K).map (pullback.snd (qcatArrowCod A).hom R.hom) =
          𝟙 _ ≫ (ihom K).map (pullback.snd (qcatArrowCod A).hom R.hom)
      rw [Category.assoc, hp.lift_snd _ _ _, pullback.lift_snd, Category.id_comp]
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (inv_sset ≫ hom_sset) ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hp.lift_fst _ _ _,
        Category.assoc,
        show (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).inv.hom ≫
            (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).hom.hom = 𝟙 _ from
          congrArg InducedCategory.Hom.hom (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).inv_hom_id,
        Category.comp_id, Category.id_comp]
    · change (inv_sset ≫ hom_sset) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact hp.lift_snd _ _ _

private lemma qcatCocommaConjIso_hom_fst_s4d (K : SSet.{u}) {B A : SSet.QCat.{u}} (R : B ⟶ A) :
    (qcatCocommaConjIso_s4d K R).hom.hom ≫ (qcatCocommaFst (functorQCatPostcomp_s4d K R)).hom =
      (functorQCatPostcomp_s4d K (qcatCocommaFst R)).hom := by
  let FK_A := functorQCat K A (canonicalFunctorQuasicategory K A)
  let R_K := functorQCatPostcomp_s4d K R
  change (qcatCocommaConjIso_s4d K R).hom.hom ≫
      (pullback.fst (qcatArrowCod FK_A).hom R_K.hom ≫ (qcatArrowDom FK_A).hom) =
    (ihom K).map (pullback.fst (qcatArrowCod A).hom R.hom ≫ (qcatArrowDom A).hom)
  rw [← Category.assoc]
  have hfac : (qcatCocommaConjIso_s4d K R).hom.hom ≫
      pullback.fst (qcatArrowCod FK_A).hom R_K.hom =
      (ihom K).map (pullback.fst (qcatArrowCod A).hom R.hom) ≫
        (ihomSwapQCatIso_s4d K (Δ[1] : SSet.{u}) A).hom.hom :=
    pullback.lift_fst _ _ _
  rw [hfac, Category.assoc, (ihom K).map_comp]
  congr 1
  exact ihomSwapHom_comp_arrowDom_s4d K A

private lemma qcatCocommaConjIso_hom_snd_s4d (K : SSet.{u}) {B A : SSet.QCat.{u}} (R : B ⟶ A) :
    (qcatCocommaConjIso_s4d K R).hom.hom ≫ (qcatCocommaSnd (functorQCatPostcomp_s4d K R)).hom =
      (functorQCatPostcomp_s4d K (qcatCocommaSnd R)).hom :=
  pullback.lift_snd _ _ _

private noncomputable def qcatCocommaIsoOfConjs_s4d {B' B A' A : SSet.QCat.{u}}
    (eB : B' ≅ B) (eA : A' ≅ A) (R : B ⟶ A) :
    qcatCocomma (eB.hom ≫ R ≫ eA.inv) ≅ qcatCocomma R := by
  let R' := eB.hom ≫ R ≫ eA.inv
  let hom_sset : (qcatCocomma R').obj ⟶ (qcatCocomma R).obj :=
    pullback.lift
      (pullback.fst (qcatArrowCod A').hom R'.hom ≫ (qcatArrowFunctor_s4d eA.hom).hom)
      (pullback.snd (qcatArrowCod A').hom R'.hom ≫ eB.hom.hom)
      (by
        have hcond := pullback.condition (f := (qcatArrowCod A').hom) (g := R'.hom)
        have hcod := qcatArrowFunctor_comp_arrowCod_s4d eA.hom
        calc (pullback.fst (qcatArrowCod A').hom R'.hom ≫ (qcatArrowFunctor_s4d eA.hom).hom) ≫
              (qcatArrowCod A).hom
            = (pullback.fst (qcatArrowCod A').hom R'.hom ≫ (qcatArrowCod A').hom) ≫ eA.hom.hom := by
              rw [Category.assoc, hcod, ← Category.assoc]
          _ = (pullback.snd (qcatArrowCod A').hom R'.hom ≫ R'.hom) ≫ eA.hom.hom := by
              rw [hcond]
          _ = (pullback.snd (qcatArrowCod A').hom R'.hom ≫ eB.hom.hom) ≫ R.hom := by
              rw [Category.assoc, Category.assoc]
              congr 1
              change (eB.hom.hom ≫ R.hom ≫ eA.inv.hom) ≫ eA.hom.hom = eB.hom.hom ≫ R.hom
              rw [Category.assoc, Category.assoc,
                show eA.inv.hom ≫ eA.hom.hom = 𝟙 A.obj from congrArg InducedCategory.Hom.hom eA.inv_hom_id,
                Category.comp_id])
  let inv_sset : (qcatCocomma R).obj ⟶ (qcatCocomma R').obj :=
    pullback.lift
      (pullback.fst (qcatArrowCod A).hom R.hom ≫ (qcatArrowFunctor_s4d eA.inv).hom)
      (pullback.snd (qcatArrowCod A).hom R.hom ≫ eB.inv.hom)
      (by
        have hcond := pullback.condition (f := (qcatArrowCod A).hom) (g := R.hom)
        have hcod := qcatArrowFunctor_comp_arrowCod_s4d eA.inv
        calc (pullback.fst (qcatArrowCod A).hom R.hom ≫ (qcatArrowFunctor_s4d eA.inv).hom) ≫
              (qcatArrowCod A').hom
            = (pullback.fst (qcatArrowCod A).hom R.hom ≫ (qcatArrowCod A).hom) ≫ eA.inv.hom := by
              rw [Category.assoc, hcod, ← Category.assoc]
          _ = (pullback.snd (qcatArrowCod A).hom R.hom ≫ R.hom) ≫ eA.inv.hom := by
              rw [hcond]
          _ = (pullback.snd (qcatArrowCod A).hom R.hom ≫ eB.inv.hom) ≫ R'.hom := by
              change (pullback.snd (qcatArrowCod A).hom R.hom ≫ R.hom) ≫ eA.inv.hom =
                (pullback.snd (qcatArrowCod A).hom R.hom ≫ eB.inv.hom) ≫
                  (eB.hom.hom ≫ R.hom ≫ eA.inv.hom)
              rw [Category.assoc _ eB.inv.hom, ← Category.assoc eB.inv.hom,
                show eB.inv.hom ≫ eB.hom.hom = 𝟙 B.obj from congrArg InducedCategory.Hom.hom eB.inv_hom_id,
                Category.id_comp, Category.assoc])
  refine ⟨ObjectProperty.homMk hom_sset, ObjectProperty.homMk inv_sset, ?_, ?_⟩
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (hom_sset ≫ inv_sset) ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        show (qcatArrowFunctor_s4d eA.hom).hom ≫ (qcatArrowFunctor_s4d eA.inv).hom = 𝟙 _ from by
          change (ihom (Δ[1] : SSet.{u})).map eA.hom.hom ≫ (ihom (Δ[1] : SSet.{u})).map eA.inv.hom =
            𝟙 ((ihom (Δ[1] : SSet.{u})).obj A'.obj)
          rw [← (ihom (Δ[1] : SSet.{u})).map_comp,
            show eA.hom.hom ≫ eA.inv.hom = 𝟙 A'.obj from congrArg InducedCategory.Hom.hom eA.hom_inv_id,
            (ihom (Δ[1] : SSet.{u})).map_id],
        Category.comp_id, Category.id_comp]
    · change (hom_sset ≫ inv_sset) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        show eB.hom.hom ≫ eB.inv.hom = 𝟙 B'.obj from congrArg InducedCategory.Hom.hom eB.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (inv_sset ≫ hom_sset) ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        show (qcatArrowFunctor_s4d eA.inv).hom ≫ (qcatArrowFunctor_s4d eA.hom).hom = 𝟙 _ from by
          change (ihom (Δ[1] : SSet.{u})).map eA.inv.hom ≫ (ihom (Δ[1] : SSet.{u})).map eA.hom.hom =
            𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj)
          rw [← (ihom (Δ[1] : SSet.{u})).map_comp,
            show eA.inv.hom ≫ eA.hom.hom = 𝟙 A.obj from congrArg InducedCategory.Hom.hom eA.inv_hom_id,
            (ihom (Δ[1] : SSet.{u})).map_id],
        Category.comp_id, Category.id_comp]
    · change (inv_sset ≫ hom_sset) ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        show eB.inv.hom ≫ eB.hom.hom = 𝟙 B.obj from congrArg InducedCategory.Hom.hom eB.inv_hom_id,
        Category.comp_id, Category.id_comp]

private lemma qcatCocommaFst_eqToIso_s4d {B A : SSet.QCat.{u}} {X Y : B ⟶ A} (h : X = Y) :
    (eqToIso (congrArg qcatCocomma h)).hom.hom ≫ (qcatCocommaFst Y).hom =
      (qcatCocommaFst X).hom := by
  subst h; simp

private lemma qcatCocommaSnd_eqToIso_s4d {B A : SSet.QCat.{u}} {X Y : B ⟶ A} (h : X = Y) :
    (eqToIso (congrArg qcatCocomma h)).hom.hom ≫ (qcatCocommaSnd Y).hom =
      (qcatCocommaSnd X).hom := by
  subst h; simp

private noncomputable def pushoutLeftAdjointArrow_s4d
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed) :
    functorQCat PushoutCornerShape.{1} directDGArrowQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGArrowQCat) ⟶
      functorQCat SquareShape.{1} directDGArrowQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGArrowQCat) :=
  let _ := strict.hDirect.pushoutKanExtension
  let A := directDGHomotopyCoherentNerveQCat
  let K : SSet.{1} := Δ[1]
  let R := pushoutRestriction A (canonicalFunctorQuasicategory SquareShape.{1} A)
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)
  let L_po := Bicategory.leftAdjoint R
  let swapC := ihomSwapQCatIso_s4d K PushoutCornerShape.{1} A
  let swapS := ihomSwapQCatIso_s4d K SquareShape.{1} A
  swapC.inv ≫ functorQCatPostcomp_s4d K L_po ≫ swapS.hom

private theorem pushoutAdjunctionArrow_exists_s4d
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed) :
    let _ := strict.hDirect.pushoutKanExtension
    let A_arr := directDGArrowQCat
    let R_arr := pushoutRestriction A_arr (canonicalFunctorQuasicategory SquareShape.{1} A_arr)
      (canonicalFunctorQuasicategory PushoutCornerShape.{1} A_arr)
    let L_arr := pushoutLeftAdjointArrow_s4d strict
    Nonempty (Bicategory.Adjunction L_arr R_arr) ∧
      Nonempty (𝟙 (functorQCat PushoutCornerShape.{1} A_arr
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} A_arr)) ≅ L_arr ≫ R_arr) ∧
      (∀ k : (Δ[1] : SSet.{1}) _⦋0⦌,
        let evK : A_arr ⟶ directDGHomotopyCoherentNerveQCat :=
          ObjectProperty.homMk
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat.obj k)
        L_arr ≫ functorQCatPostcomp SquareShape.{1} evK =
          functorQCatPostcomp PushoutCornerShape.{1} evK ≫
            Bicategory.leftAdjoint
              (pushoutRestriction directDGHomotopyCoherentNerveQCat
                (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
                (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                  directDGHomotopyCoherentNerveQCat))) := by
  let _ := strict.hDirect.pushoutKanExtension
  let A := directDGHomotopyCoherentNerveQCat
  let A_arr := directDGArrowQCat
  let K : SSet.{1} := Δ[1]
  let R := pushoutRestriction A (canonicalFunctorQuasicategory SquareShape.{1} A)
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)
  let L_po := Bicategory.leftAdjoint R
  let adj_po : Bicategory.Adjunction L_po R := Bicategory.Adjunction.ofIsRightAdjoint R
  let R_arr := pushoutRestriction A_arr (canonicalFunctorQuasicategory SquareShape.{1} A_arr)
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} A_arr)
  let swapC := ihomSwapQCatIso_s4d K PushoutCornerShape.{1} A
  let swapS := ihomSwapQCatIso_s4d K SquareShape.{1} A
  let M : functorQCat K (functorQCat PushoutCornerShape.{1} A _) _ ⟶
      functorQCat K (functorQCat SquareShape.{1} A _) _ := functorQCatPostcomp_s4d K L_po
  let L_arr : functorQCat PushoutCornerShape.{1} A_arr
      (canonicalFunctorQuasicategory PushoutCornerShape.{1} A_arr) ⟶
      functorQCat SquareShape.{1} A_arr (canonicalFunctorQuasicategory SquareShape.{1} A_arr) :=
    swapC.inv ≫ M ≫ swapS.hom
  have hex : ∃ Φ : qcatComma L_po ⟶ qcatCocomma R,
      IsBicategoricalEquivalence Φ ∧
      Φ ≫ qcatCocommaFst R = qcatCommaFst L_po ∧
      Φ ≫ qcatCocommaSnd R = qcatCommaSnd L_po :=
    qcatAdjunction_to_commaCocommaEquiv adj_po
  let Φ := Classical.choose hex
  have hΦ_spec := Classical.choose_spec hex
  have hΦ_eq : IsBicategoricalEquivalence Φ := hΦ_spec.1
  have hΦ_fst : Φ ≫ qcatCocommaFst R = qcatCommaFst L_po := hΦ_spec.2.1
  have hΦ_snd : Φ ≫ qcatCocommaSnd R = qcatCommaSnd L_po := hΦ_spec.2.2
  have hR_eq : functorQCatPostcomp_s4d K R = swapS.hom ≫ R_arr ≫ swapC.inv := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have h1 : (functorQCatPostcomp_s4d K R).hom ≫ swapC.hom.hom = swapS.hom.hom ≫ R_arr.hom :=
      congrArg InducedCategory.Hom.hom
        (ihomSwapQCatIso_comp_restriction_s4d K pushoutCornerInclusion.{1} A)
    have hinv : swapC.hom.hom ≫ swapC.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom swapC.hom_inv_id
    change (functorQCatPostcomp_s4d K R).hom = (swapS.hom.hom ≫ R_arr.hom) ≫ swapC.inv.hom
    calc (functorQCatPostcomp_s4d K R).hom
        = ((functorQCatPostcomp_s4d K R).hom ≫ swapC.hom.hom) ≫ swapC.inv.hom := by
          rw [Category.assoc, hinv, Category.comp_id]
      _ = (swapS.hom.hom ≫ R_arr.hom) ≫ swapC.inv.hom := by
          rw [h1]
  let iso1 := qcatCommaIsoOfConjs_s4d swapC.symm swapS.symm M
  let iso2 := qcatCommaConjIso_s4d K L_po
  let Φ_K := functorQCatPostcomp_s4d K Φ
  let iso3 := qcatCocommaConjIso_s4d K R
  let iso4 := (eqToIso (congrArg qcatCocomma hR_eq)).trans
    (qcatCocommaIsoOfConjs_s4d swapS swapC R_arr)
  let Φ_arr : qcatComma L_arr ⟶ qcatCocomma R_arr :=
    iso1.hom ≫ iso2.hom ≫ Φ_K ≫ iso3.hom ≫ iso4.hom
  have hΦ_arr_eq : IsBicategoricalEquivalence Φ_arr := by
    refine IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_s4d iso1) ?_
    refine IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_s4d iso2) ?_
    refine IsBicategoricalEquivalence.comp
      (internalHomPostcomp_isBicategoricalEquivalence hΦ_eq K) ?_
    refine IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_s4d iso3) ?_
    exact isBicategoricalEquivalence_of_iso_s4d iso4
  have hΦ_arr_fst : Φ_arr ≫ qcatCocommaFst R_arr = qcatCommaFst L_arr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have h1 : iso1.hom.hom ≫ (qcatCommaFst M).hom = (qcatCommaFst L_arr).hom ≫ swapC.inv.hom :=
      pullback.lift_fst _ _ _
    have h2 : iso2.hom.hom ≫ (functorQCatPostcomp_s4d K (qcatCommaFst L_po)).hom =
        (qcatCommaFst M).hom :=
      qcatCommaConjIso_hom_fst_s4d K L_po
    have h3 : Φ_K.hom ≫ (functorQCatPostcomp_s4d K (qcatCocommaFst R)).hom =
        (functorQCatPostcomp_s4d K (qcatCommaFst L_po)).hom := by
      have hΦ_fst' : Φ.hom ≫ (qcatCocommaFst R).hom = (qcatCommaFst L_po).hom :=
        congrArg InducedCategory.Hom.hom hΦ_fst
      change (ihom K).map Φ.hom ≫ (ihom K).map (qcatCocommaFst R).hom =
        (ihom K).map (qcatCommaFst L_po).hom
      rw [← (ihom K).map_comp, hΦ_fst']
    have h4 : iso3.hom.hom ≫ (qcatCocommaFst (functorQCatPostcomp_s4d K R)).hom =
        (functorQCatPostcomp_s4d K (qcatCocommaFst R)).hom :=
      qcatCocommaConjIso_hom_fst_s4d K R
    have h5 : iso4.hom.hom ≫ (qcatCocommaFst R_arr).hom =
        (qcatCocommaFst (functorQCatPostcomp_s4d K R)).hom ≫ swapC.hom.hom := by
      dsimp only [iso4, Iso.trans_hom]

      have h5b : (qcatCocommaIsoOfConjs_s4d swapS swapC R_arr).hom.hom ≫ (qcatCocommaFst R_arr).hom =
          (qcatCocommaFst (swapS.hom ≫ R_arr ≫ swapC.inv)).hom ≫ swapC.hom.hom := by
        let R' := swapS.hom ≫ R_arr ≫ swapC.inv
        have hfac : (qcatCocommaIsoOfConjs_s4d swapS swapC R_arr).hom.hom ≫
            pullback.fst (qcatArrowCod _).hom R_arr.hom =
            pullback.fst (qcatArrowCod _).hom R'.hom ≫ (qcatArrowFunctor_s4d swapC.hom).hom :=
          pullback.lift_fst _ _ _
        calc (qcatCocommaIsoOfConjs_s4d swapS swapC R_arr).hom.hom ≫
              (pullback.fst (qcatArrowCod _).hom R_arr.hom ≫ (qcatArrowDom _).hom)
            = ((qcatCocommaIsoOfConjs_s4d swapS swapC R_arr).hom.hom ≫
                pullback.fst (qcatArrowCod _).hom R_arr.hom) ≫ (qcatArrowDom _).hom :=
              (Category.assoc _ _ _).symm
          _ = (pullback.fst (qcatArrowCod _).hom R'.hom ≫ (qcatArrowFunctor_s4d swapC.hom).hom) ≫
                (qcatArrowDom _).hom := by
              rw [hfac]
          _ = pullback.fst (qcatArrowCod _).hom R'.hom ≫
                ((qcatArrowFunctor_s4d swapC.hom).hom ≫ (qcatArrowDom _).hom) :=
              Category.assoc _ _ _
          _ = (pullback.fst (qcatArrowCod _).hom R'.hom ≫ (qcatArrowDom _).hom) ≫ swapC.hom.hom := by
              rw [qcatArrowFunctor_comp_arrowDom_s4d swapC.hom, ← Category.assoc]
      change ((eqToIso (congrArg qcatCocomma hR_eq)).hom.hom ≫
          (qcatCocommaIsoOfConjs_s4d swapS swapC R_arr).hom.hom) ≫ (qcatCocommaFst R_arr).hom = _
      rw [Category.assoc, h5b, ← Category.assoc, qcatCocommaFst_eqToIso_s4d hR_eq]
    calc (Φ_arr ≫ qcatCocommaFst R_arr).hom
        = iso1.hom.hom ≫ iso2.hom.hom ≫ Φ_K.hom ≫ iso3.hom.hom ≫
            (iso4.hom.hom ≫ (qcatCocommaFst R_arr).hom) := by
          change (iso1.hom.hom ≫ iso2.hom.hom ≫ Φ_K.hom ≫ iso3.hom.hom ≫ iso4.hom.hom) ≫
              (qcatCocommaFst R_arr).hom = _
          simp only [Category.assoc]
      _ = iso1.hom.hom ≫ iso2.hom.hom ≫ Φ_K.hom ≫
            (iso3.hom.hom ≫ (qcatCocommaFst (functorQCatPostcomp_s4d K R)).hom) ≫ swapC.hom.hom := by
          rw [h5]; simp only [Category.assoc]
      _ = iso1.hom.hom ≫ iso2.hom.hom ≫
            (Φ_K.hom ≫ (functorQCatPostcomp_s4d K (qcatCocommaFst R)).hom) ≫ swapC.hom.hom := by
          rw [h4]; simp only [Category.assoc]
      _ = iso1.hom.hom ≫
            (iso2.hom.hom ≫ (functorQCatPostcomp_s4d K (qcatCommaFst L_po)).hom) ≫ swapC.hom.hom := by
          rw [h3]; simp only [Category.assoc]
      _ = (iso1.hom.hom ≫ (qcatCommaFst M).hom) ≫ swapC.hom.hom := by
          rw [h2]; simp only [Category.assoc]
      _ = (qcatCommaFst L_arr).hom := by
          rw [h1, Category.assoc, show swapC.inv.hom ≫ swapC.hom.hom = 𝟙 _ from
            congrArg InducedCategory.Hom.hom swapC.inv_hom_id, Category.comp_id]
  have hΦ_arr_snd : Φ_arr ≫ qcatCocommaSnd R_arr = qcatCommaSnd L_arr := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have h1 : iso1.hom.hom ≫ (qcatCommaSnd M).hom = (qcatCommaSnd L_arr).hom ≫ swapS.inv.hom :=
      qcatCommaIsoOfConjs_hom_snd_s4d swapC.symm swapS.symm M
    have h2 : iso2.hom.hom ≫ (functorQCatPostcomp_s4d K (qcatCommaSnd L_po)).hom =
        (qcatCommaSnd M).hom :=
      qcatCommaConjIso_hom_snd_s4d K L_po
    have h3 : Φ_K.hom ≫ (functorQCatPostcomp_s4d K (qcatCocommaSnd R)).hom =
        (functorQCatPostcomp_s4d K (qcatCommaSnd L_po)).hom := by
      have hΦ_snd' : Φ.hom ≫ (qcatCocommaSnd R).hom = (qcatCommaSnd L_po).hom :=
        congrArg InducedCategory.Hom.hom hΦ_snd
      change (ihom K).map Φ.hom ≫ (ihom K).map (qcatCocommaSnd R).hom =
        (ihom K).map (qcatCommaSnd L_po).hom
      rw [← (ihom K).map_comp, hΦ_snd']
    have h4 : iso3.hom.hom ≫ (qcatCocommaSnd (functorQCatPostcomp_s4d K R)).hom =
        (functorQCatPostcomp_s4d K (qcatCocommaSnd R)).hom :=
      qcatCocommaConjIso_hom_snd_s4d K R
    have h5 : iso4.hom.hom ≫ (qcatCocommaSnd R_arr).hom =
        (qcatCocommaSnd (functorQCatPostcomp_s4d K R)).hom ≫ swapS.hom.hom := by
      dsimp only [iso4, Iso.trans_hom]

      have h5b : (qcatCocommaIsoOfConjs_s4d swapS swapC R_arr).hom.hom ≫ (qcatCocommaSnd R_arr).hom =
          (qcatCocommaSnd (swapS.hom ≫ R_arr ≫ swapC.inv)).hom ≫ swapS.hom.hom :=
        pullback.lift_snd _ _ _
      change ((eqToIso (congrArg qcatCocomma hR_eq)).hom.hom ≫
          (qcatCocommaIsoOfConjs_s4d swapS swapC R_arr).hom.hom) ≫ (qcatCocommaSnd R_arr).hom = _
      rw [Category.assoc, h5b, ← Category.assoc, qcatCocommaSnd_eqToIso_s4d hR_eq]
    calc (Φ_arr ≫ qcatCocommaSnd R_arr).hom
        = iso1.hom.hom ≫ iso2.hom.hom ≫ Φ_K.hom ≫ iso3.hom.hom ≫
            (iso4.hom.hom ≫ (qcatCocommaSnd R_arr).hom) := by
          change (iso1.hom.hom ≫ iso2.hom.hom ≫ Φ_K.hom ≫ iso3.hom.hom ≫ iso4.hom.hom) ≫
              (qcatCocommaSnd R_arr).hom = _
          simp only [Category.assoc]
      _ = iso1.hom.hom ≫ iso2.hom.hom ≫ Φ_K.hom ≫
            (iso3.hom.hom ≫ (qcatCocommaSnd (functorQCatPostcomp_s4d K R)).hom) ≫ swapS.hom.hom := by
          rw [h5]; simp only [Category.assoc]
      _ = iso1.hom.hom ≫ iso2.hom.hom ≫
            (Φ_K.hom ≫ (functorQCatPostcomp_s4d K (qcatCocommaSnd R)).hom) ≫ swapS.hom.hom := by
          rw [h4]; simp only [Category.assoc]
      _ = iso1.hom.hom ≫
            (iso2.hom.hom ≫ (functorQCatPostcomp_s4d K (qcatCommaSnd L_po)).hom) ≫ swapS.hom.hom := by
          rw [h3]; simp only [Category.assoc]
      _ = (iso1.hom.hom ≫ (qcatCommaSnd M).hom) ≫ swapS.hom.hom := by
          rw [h2]; simp only [Category.assoc]
      _ = (qcatCommaSnd L_arr).hom := by
          rw [h1, Category.assoc, show swapS.inv.hom ≫ swapS.hom.hom = 𝟙 _ from
            congrArg InducedCategory.Hom.hom swapS.inv_hom_id, Category.comp_id]
  let eqv_Φ := Classical.choose hΦ_arr_eq
  have heqv_Φ : eqv_Φ.hom = Φ_arr := Classical.choose_spec hΦ_arr_eq
  let hFst_arr : eqv_Φ.hom ≫ qcatCocommaFst R_arr ≅ qcatCommaFst L_arr :=
    eqToIso (by rw [heqv_Φ, hΦ_arr_fst])
  let hSnd_arr : eqv_Φ.hom ≫ qcatCocommaSnd R_arr ≅ qcatCommaSnd L_arr :=
    eqToIso (by rw [heqv_Φ, hΦ_arr_snd])
  let adj_arr : Bicategory.Adjunction L_arr R_arr :=
    qcatAdjunction_commaCocommaEquiv L_arr R_arr eqv_Φ hFst_arr hSnd_arr
  let C_po := functorQCat PushoutCornerShape.{1} A (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)
  let FK_Cpo := functorQCat K C_po (canonicalFunctorQuasicategory K C_po)
  let eUnit_K : functorQCatPostcomp_s4d K (𝟙 C_po) ≅ functorQCatPostcomp_s4d K (L_po ≫ R) :=
    internalHomPostcompTwoIso strict.eUnit K
  have hId_eq : functorQCatPostcomp_s4d K (𝟙 C_po) = 𝟙 FK_Cpo := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (ihom K).map_id _
  have hComp_eq : functorQCatPostcomp_s4d K (L_po ≫ R) =
      swapC.hom ≫ (L_arr ≫ R_arr) ≫ swapC.inv := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have hR1 : functorQCatPostcomp_s4d K R = swapS.hom ≫ R_arr ≫ swapC.inv := hR_eq
    change (ihom K).map (L_po.hom ≫ R.hom) =
      swapC.hom.hom ≫ ((swapC.inv.hom ≫ M.hom ≫ swapS.hom.hom) ≫ R_arr.hom) ≫ swapC.inv.hom
    rw [(ihom K).map_comp]
    change M.hom ≫ (functorQCatPostcomp_s4d K R).hom = _
    rw [congrArg InducedCategory.Hom.hom hR1]
    have hinvC : swapC.hom.hom ≫ swapC.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom swapC.hom_inv_id
    change M.hom ≫ (swapS.hom.hom ≫ R_arr.hom ≫ swapC.inv.hom) =
      swapC.hom.hom ≫ ((swapC.inv.hom ≫ M.hom ≫ swapS.hom.hom) ≫ R_arr.hom) ≫ swapC.inv.hom
    simp only [Category.assoc]
    rw [← Category.assoc swapC.hom.hom, hinvC, Category.id_comp]
  let eUnit_mid : 𝟙 FK_Cpo ≅ swapC.hom ≫ (L_arr ≫ R_arr) ≫ swapC.inv :=
    (eqToIso hId_eq.symm).trans (eUnit_K.trans (eqToIso hComp_eq))
  have hId_arr : 𝟙 (functorQCat PushoutCornerShape.{1} A_arr
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} A_arr)) =
      swapC.inv ≫ (𝟙 FK_Cpo ≫ swapC.hom) := by
    rw [Category.id_comp, swapC.inv_hom_id]
  have hComp_arr : swapC.inv ≫ ((swapC.hom ≫ (L_arr ≫ R_arr) ≫ swapC.inv) ≫ swapC.hom) =
      L_arr ≫ R_arr := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  let eUnit_arr : 𝟙 (functorQCat PushoutCornerShape.{1} A_arr
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} A_arr)) ≅ L_arr ≫ R_arr :=
    (eqToIso hId_arr).trans
      ((Bicategory.whiskerLeftIso swapC.inv
        (Bicategory.whiskerRightIso eUnit_mid swapC.hom)).trans
        (eqToIso hComp_arr))
  have hev_L : ∀ k : (Δ[1] : SSet.{1}) _⦋0⦌,
      let evK : A_arr ⟶ A := ObjectProperty.homMk (internalHomEvaluationAtVertex K A.obj k)
      L_arr ≫ functorQCatPostcomp SquareShape.{1} evK =
        functorQCatPostcomp PushoutCornerShape.{1} evK ≫ L_po := by
    intro k evK
    apply ObjectProperty.hom_ext SSet.Quasicategory
    have hswapS := ihomSwapHom_comp_evalVertex_s4d K SquareShape.{1} A.obj k
    have hswapC := ihomSwapHom_comp_evalVertex_s4d K PushoutCornerShape.{1} A.obj k
    have hnat_ev : (ihom K).map L_po.hom ≫ internalHomEvaluationAtVertex K ((ihom SquareShape.{1}).obj A.obj) k =
        internalHomEvaluationAtVertex K ((ihom PushoutCornerShape.{1}).obj A.obj) k ≫ L_po.hom :=
      internalHomEvaluationAtVertex_natural_s4d K L_po.hom k
    have hinvC : swapC.inv.hom ≫ swapC.hom.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom swapC.inv_hom_id
    change (swapC.inv.hom ≫ (ihom K).map L_po.hom ≫ ihomSwapHom_s4d K SquareShape.{1} A.obj) ≫
        (ihom SquareShape.{1}).map (internalHomEvaluationAtVertex K A.obj k) =
      (ihom PushoutCornerShape.{1}).map (internalHomEvaluationAtVertex K A.obj k) ≫ L_po.hom
    rw [Category.assoc, Category.assoc, hswapS, hnat_ev, ← hswapC,
      Category.assoc, ← Category.assoc swapC.inv.hom]
    change (swapC.inv.hom ≫ swapC.hom.hom) ≫ _ = _
    rw [hinvC, Category.id_comp]
  exact ⟨⟨adj_arr⟩, ⟨eUnit_arr⟩, hev_L⟩

/-- **Level-1 Under-Slice CoCartesian Lift Closure** (`directDG_hcoCart_under1_of_strict`):
from `DirectDGStrictCornerInputRelaxed`, every edge `e` in `directDGArrowQCat`
lifts to a coCartesian edge of `underSliceLeftRoofRightEval` over the saturated marking. -/
theorem directDG_hcoCart_under1_of_strict
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (x : directDGArrowQCat.obj _⦋0⦌) :
    let p := underSliceLeftRoofRightEval directDGArrowQCat
      (saturatedEdgeMarking directDGArrowPostcomp) x
    ∀ (e : directDGArrowQCat.obj _⦋1⦌) (v : _ _⦋0⦌),
      p.app (op ⦋0⦌) v = directDGArrowQCat.obj.δ 1 e →
      ∃ u, p.app (op ⦋1⦌) u = e ∧
        (underSliceLeftRoof directDGArrowQCat
          (saturatedEdgeMarking directDGArrowPostcomp) x).δ 1 u = v ∧
        IsCoCartesianEdge p u := by
  intro p e v hv
  let _ := strict.hDirect.pushoutKanExtension
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let A_arr := directDGArrowQCat
  let L_arr_qcat := directDGLocalizedArrowQCat
  let ell_arr := directDGArrowPostcomp
  let R := pushoutRestriction A (canonicalFunctorQuasicategory SquareShape.{1} A)
    (canonicalFunctorQuasicategory PushoutCornerShape.{1} A)
  let L_po := Bicategory.leftAdjoint R
  let adj_po : Bicategory.Adjunction L_po R := Bicategory.Adjunction.ofIsRightAdjoint R
  let L_arr := pushoutLeftAdjointArrow_s4d strict
  obtain ⟨⟨adj_arr⟩, ⟨eUnit_arr⟩, hev_L⟩ := pushoutAdjunctionArrow_exists_s4d strict
  let rSwap := functorQCatRestrictionIso pushoutCornerSwapIso.{1} A_arr
  let rTransp := functorQCatRestrictionIso squareTransposeIso.{1} A_arr
  let L_arr' := rSwap.hom ≫ L_arr ≫ rTransp.hom
  let ⟨adj', eUnit'⟩ := transposePushoutAdjunction A_arr adj_arr eUnit_arr
  refine DirectRoofCoCartesianLifts.underSliceLeftRoofRightEval_exists_coCartesian_lift_of_leftOre
    A_arr (saturatedEdgeMarking ell_arr) x ?_ e v hv
  intro w e' hw hwe
  obtain ⟨span, sq, α, hspanL, hspanR, hsq_src, hsq_eval₀, hαeq, hα1, hα0, hcoCart⟩ :=
    leftOreSquare_of_leftAdjoint_unitIso A_arr adj' eUnit' w e' hwe
  refine ⟨sq, hsq_src, hsq_eval₀, ?_, hcoCart⟩
  let spanSwapped := rSwap.hom.hom.app (op ⦋0⦌) span
  have hspanSwapped_R :
      SSet.yonedaEquiv (pushoutCornerRightInclusion.{1} ≫
        internalHomVertexMap PushoutCornerShape.{1} A_arr.obj spanSwapped) = w := by
    have h1 : internalHomVertexMap PushoutCornerShape.{1} A_arr.obj spanSwapped =
        pushoutCornerSwapIso.{1}.hom ≫ internalHomVertexMap PushoutCornerShape.{1} A_arr.obj span :=
      internalHomVertexMap_functorQCatRestriction A_arr pushoutCornerSwapIso.{1}.hom span
    have hRswap : pushoutCornerRightInclusion.{1} ≫ pushoutCornerSwapIso.{1}.hom =
        pushoutCornerLeftInclusion.{1} := by
      apply SSet.yonedaEquiv.injective
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
      fin_cases i <;> rfl
    rw [h1, ← Category.assoc, hRswap, hspanL, Equiv.apply_symm_apply]
  have hrv_inv : EdgeIsEquivalence (SSet.Edge.mk' (ell_arr.hom.app (op ⦋1⦌)
      (SSet.yonedaEquiv (squareRightVertInclusion_s4.{1} ≫
        internalHomVertexMap SquareShape.{1} A_arr.obj (L_arr.hom.app (op ⦋0⦌) spanSwapped))))) := by
    let rv_arr := SSet.yonedaEquiv (squareRightVertInclusion_s4.{1} ≫
      internalHomVertexMap SquareShape.{1} A_arr.obj (L_arr.hom.app (op ⦋0⦌) spanSwapped))
    have hmark : (saturatedEdgeMarking ell_arr).marked rv_arr := by
      rw [saturatedEdgeMarking_directDGArrowPostcomp_eq_pointwise, pointwiseEdgeMarking_marked_iff]
      intro k
      let evK_A : A_arr ⟶ A :=
        ObjectProperty.homMk (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj k)
      let evK_C : functorQCat PushoutCornerShape.{1} A_arr
            (canonicalFunctorQuasicategory PushoutCornerShape.{1} A_arr) ⟶
          functorQCat PushoutCornerShape.{1} A
            (canonicalFunctorQuasicategory PushoutCornerShape.{1} A) :=
        functorQCatPostcomp PushoutCornerShape.{1} evK_A
      let evK_S : functorQCat SquareShape.{1} A_arr
            (canonicalFunctorQuasicategory SquareShape.{1} A_arr) ⟶
          functorQCat SquareShape.{1} A
            (canonicalFunctorQuasicategory SquareShape.{1} A) :=
        functorQCatPostcomp SquareShape.{1} evK_A
      let span_k := evK_C.hom.app (op ⦋0⦌) spanSwapped
      have hw_k : (saturatedEdgeMarking ell).marked (evK_A.hom.app (op ⦋1⦌) w) := by
        have hw' := hw
        rw [saturatedEdgeMarking_directDGArrowPostcomp_eq_pointwise,
          pointwiseEdgeMarking_marked_iff] at hw'
        exact hw' k
      have hspan_k_R :
          SSet.yonedaEquiv (pushoutCornerRightInclusion.{1} ≫
            internalHomVertexMap PushoutCornerShape.{1} A.obj span_k) =
          evK_A.hom.app (op ⦋1⦌) w := by
        rw [← hspanSwapped_R, ← SSet.yonedaEquiv_comp, Category.assoc]
        congr 2
      have hrv_k :
          evK_A.hom.app (op ⦋1⦌) rv_arr =
          SSet.yonedaEquiv (squareRightVertInclusion_s4.{1} ≫
            internalHomVertexMap SquareShape.{1} A.obj (L_po.hom.app (op ⦋0⦌) span_k)) := by
        dsimp only [rv_arr]
        rw [← SSet.yonedaEquiv_comp, Category.assoc,
          ← internalHomVertexMap_functorQCatPostcomp SquareShape.{1} evK_A]
        congr 3
        have hcomm := congrArg (fun (F : functorQCat PushoutCornerShape.{1} A_arr _ ⟶ functorQCat SquareShape.{1} A _) ↦ F.hom.app (op ⦋0⦌) spanSwapped) (hev_L k)
        exact hcomm
      have hsat := directDG_pushoutKanExtension_rightVert_inverts_of_saturated
        L_po adj_po strict.eUnit
        (DirectBridgeRelaxed.directDG_pushoutKanExtension_invertsMarkedEdges_relaxed strict)
        span_k
      have hres := hsat (by
        convert hw_k using 1
        rw [← hspan_k_R]
        apply congrArg SSet.yonedaEquiv
        apply congrArg (· ≫ internalHomVertexMap PushoutCornerShape.{1} A.obj span_k)
        apply SSet.yonedaEquiv.injective
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ pushoutCornerIndex_hom_subsingleton _ _)
        fin_cases i <;> rfl)
      refine edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) ?_ hres
      change ell.hom.app (op ⦋1⦌) (evK_A.hom.app (op ⦋1⦌) rv_arr) = ell.hom.app (op ⦋1⦌) _
      rw [hrv_k]
      congr 1
    exact hmark
  let botEval : functorQCat SquareShape.{1} A_arr (canonicalFunctorQuasicategory SquareShape.{1} A_arr) ⟶
      functorQCat (Δ[1] : SSet.{1}) L_arr_qcat (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) L_arr_qcat) :=
    functorQCatRestriction squareBottomHorizInclusion.{1} A_arr ≫
      functorQCatPostcomp (Δ[1] : SSet.{1}) ell_arr
  have : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj L_arr_qcat.obj) :=
    canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) L_arr_qcat
  let γ : ((ihom (Δ[1] : SSet.{1})).obj L_arr_qcat.obj) _⦋1⦌ := botEval.hom.app (op ⦋1⦌) α
  have hγ_eq : EdgeIsEquivalence (SSet.Edge.mk' γ) :=
    edgeIsEquivalence_of_edge_eq_s4 _ ((SSet.Edge.mk' α).map botEval.hom) rfl (hαeq.map botEval.hom)
  have hbot_vertex : ∀ (z : (functorQCat SquareShape.{1} A_arr
      (canonicalFunctorQuasicategory SquareShape.{1} A_arr)).obj _⦋0⦌),
      SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L_arr_qcat.obj (botEval.hom.app (op ⦋0⦌) z)) =
      ell_arr.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (squareBottomHorizInclusion.{1} ≫
        internalHomVertexMap SquareShape.{1} A_arr.obj z)) := by
    intro z
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L_arr_qcat.obj
      ((functorQCatPostcomp (Δ[1] : SSet.{1}) ell_arr).hom.app (op ⦋0⦌)
        ((functorQCatRestriction squareBottomHorizInclusion.{1} A_arr).hom.app (op ⦋0⦌) z))) = _
    rw [internalHomVertexMap_functorQCatPostcomp, internalHomVertexMap_functorQCatRestriction,
      SSet.yonedaEquiv_comp]
  have hγ_src : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
      (((ihom (Δ[1] : SSet.{1})).obj L_arr_qcat.obj).δ (1 : Fin 2) γ))) =
      ell_arr.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (squareRightVertInclusion_s4.{1} ≫
        internalHomVertexMap SquareShape.{1} A_arr.obj (L_arr.hom.app (op ⦋0⦌) spanSwapped))) := by
    have hnat := NatTrans.naturality_apply botEval.hom (SimplexCategory.δ (1 : Fin 2)).op α
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L_arr_qcat.obj
      ((functorQCat (Δ[1] : SSet.{1}) L_arr_qcat _).obj.map (SimplexCategory.δ (1 : Fin 2)).op
        (botEval.hom.app (op ⦋0 + 1⦌) α))) = _
    rw [← hnat]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L_arr_qcat.obj
      (botEval.hom.app (op ⦋0⦌) ((functorQCat SquareShape.{1} A_arr _).obj.δ (1 : Fin 2) α))) = _
    rw [hα1, hbot_vertex]
    congr 2
    have htr : internalHomVertexMap SquareShape.{1} A_arr.obj (L_arr'.hom.app (op ⦋0⦌) span) =
        squareTransposeIso.{1}.hom ≫
          internalHomVertexMap SquareShape.{1} A_arr.obj (L_arr.hom.app (op ⦋0⦌) spanSwapped) :=
      internalHomVertexMap_functorQCatRestriction A_arr squareTransposeIso.{1}.hom
        (L_arr.hom.app (op ⦋0⦌) spanSwapped)
    rw [htr, ← Category.assoc, squareBottomHoriz_comp_transpose]
  have hγ_tgt : SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
      (((ihom (Δ[1] : SSet.{1})).obj L_arr_qcat.obj).δ (0 : Fin 2) γ))) =
      ell_arr.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{1})).obj A_arr.obj).δ (0 : Fin 2) sq)))) := by
    have hnat := NatTrans.naturality_apply botEval.hom (SimplexCategory.δ (0 : Fin 2)).op α
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L_arr_qcat.obj
      ((functorQCat (Δ[1] : SSet.{1}) L_arr_qcat _).obj.map (SimplexCategory.δ (0 : Fin 2)).op
        (botEval.hom.app (op ⦋0 + 1⦌) α))) = _
    rw [← hnat]
    change SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{1}) L_arr_qcat.obj
      (botEval.hom.app (op ⦋0⦌) ((functorQCat SquareShape.{1} A_arr _).obj.δ (0 : Fin 2) α))) = _
    rw [hα0, hbot_vertex, internalHomVertexMap_diagramVertexOfMap, squareBottomHoriz_of_arrowEdge]
  show EdgeIsEquivalence (SSet.Edge.mk' (ell_arr.hom.app (op ⦋1⦌) _))
  have hsrc_eq : EdgeIsEquivalence (SSet.Edge.mk'
      (SSet.yonedaEquiv (MonoidalClosed.uncurry' ((SSet.unitHomEquiv _).symm
        (((ihom (Δ[1] : SSet.{1})).obj L_arr_qcat.obj).δ (1 : Fin 2) γ))))) :=
    edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) hγ_src hrv_inv
  have htgt_eq := (arrowEquiv_tgt_iff_src γ hγ_eq).1 hsrc_eq
  exact edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) (SSet.Edge.mk' _) hγ_tgt.symm htgt_eq

end Section4D

section Section4E

open LeanLCAExactChallenge.Infinity.DirectRoofDescent
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofClosure
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.IteratedVerticalHypotheses

attribute [local instance] SSet.QCat.bicategory
attribute [local instance] baseSquareIndexCategory squareIndexCategory
  pullbackCornerIndexCategory pushoutCornerIndexCategory

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv

/-! ## Section 4E: Top-Level Stage 4 Theorems -/

private lemma saturatedEdgeMarking_eq_lrrpe_s4e {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell =
      LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell := by
  cases h1 : UnderSliceLeftRoofFactorization.saturatedEdgeMarking ell with
  | mk m1 i1 =>
  cases h2 : LeftRoofRightPullbackEquiv.saturatedEdgeMarking ell with
  | mk m2 i2 =>
  congr
  funext e
  have hm1 : m1 e ↔ EdgeIsEquivalence (SSet.Edge.mk' (ell.hom.app (op ⦋1⦌) e)) := by
    change (EdgeMarking.mk m1 i1).marked e ↔ _
    rw [← h1]
    rfl
  have hm2 : m2 e ↔ EdgeIsEquivalence ((SSet.Edge.mk' e).map ell.hom) := by
    change (EdgeMarking.mk m2 i2).marked e ↔ _
    rw [← h2]
    rfl
  exact propext (by
    rw [hm1, hm2]
    exact ⟨fun h ↦ edgeIsEquivalence_of_edge_eq_s4 ((SSet.Edge.mk' e).map ell.hom) (SSet.Edge.mk' _) rfl h,
      fun h ↦ edgeIsEquivalence_of_edge_eq_s4 (SSet.Edge.mk' _) ((SSet.Edge.mk' e).map ell.hom) rfl h⟩)

private lemma transport_underSlice_hcoCart_s4e {A : SSet.QCat.{u}} {W₁ W₂ : EdgeMarking A.obj}
    (hW : W₁ = W₂)
    (h : ∀ (x : A.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval A W₁ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (underSliceLeftRoof A W₁ x).δ 1 u = v ∧
          IsCoCartesianEdge p u) :
    ∀ (x : A.obj _⦋0⦌),
      let p := underSliceLeftRoofRightEval A W₂ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 1 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (underSliceLeftRoof A W₂ x).δ 1 u = v ∧
          IsCoCartesianEdge p u := by
  subst hW; exact h

private lemma transport_overSlice_hCart_s4e {A : SSet.QCat.{u}} {W₁ W₂ : EdgeMarking A.obj}
    (hW : W₁ = W₂)
    (h : ∀ (x : A.obj _⦋0⦌),
      let p := overSliceRightRoofLeftEval A W₁ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (overSliceRightRoof A W₁ x).δ 0 u = v ∧
          IsCartesianEdge p u) :
    ∀ (x : A.obj _⦋0⦌),
      let p := overSliceRightRoofLeftEval A W₂ x
      ∀ (e : A.obj _⦋1⦌) (v : _ _⦋0⦌),
        p.app (op ⦋0⦌) v = A.obj.δ 0 e →
        ∃ u, p.app (op ⦋1⦌) u = e ∧ (overSliceRightRoof A W₂ x).δ 0 u = v ∧
          IsCartesianEdge p u := by
  subst hW; exact h

/-- Main Stage 4 theorem taking `DirectDGStrictCornerInputRelaxed` and the 3 `hfib`
mapping-localization obligations. -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory_of_strict_and_hfib
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hfib_under₀ : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (underSliceLeftRoofRightEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
                  (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩))
    (hfib_over₀ : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      let p₁ := overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x
      let p₂ := pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceRightRoofLeftEval directDGEquivalenceForcingQCat
          (equivEdgeMarking directDGEquivalenceForcingQCat.obj)
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (overSliceRightRoofLeftEval_qcatIsofibration_saturated
            directDGCoherentNerveToLocalizedQCatMap x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (overSliceRightRoofLeftEval_qcatIsofibration directDGEquivalenceForcingQCat
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              LeftRoofRightPullbackEquiv.overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x)
            (by
              rw [Category.assoc]
              have hφ : LeftRoofRightPullbackEquiv.overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
                  (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
                  (saturatedEdgeMarking_inverts directDGCoherentNerveToLocalizedQCatMap) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩))
    (hfib_under₁ : ∀ (x b : directDGArrowQCat.obj _⦋0⦌),
      let p₁ := underSliceLeftRoofRightEval directDGArrowQCat
        (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x
      let p₂ := pullback.fst directDGArrowPostcomp.hom
        (underSliceLeftRoofRightEval directDGLocalizedArrowQCat
          (equivEdgeMarking directDGLocalizedArrowQCat.obj)
          (directDGArrowPostcomp.hom.app (op ⦋0⦌) x))
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₁
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated
            directDGArrowPostcomp x)).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex _ b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex _ b) p₂
          (qcatIsofibration_pullback_fst _ _
            (underSliceLeftRoofRightEval_qcatIsofibration directDGLocalizedArrowQCat
              (directDGArrowPostcomp.hom.app (op ⦋0⦌) x)))).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex _ b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex _ b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁)
          (underSliceLeftRoofMarking directDGArrowQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x))
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex _ b) p₁)
            (pullback.snd (endpointVertex _ b) p₁ ≫
              underSliceLeftRoofToRightPullback directDGArrowPostcomp
                (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp)
                (saturatedEdgeMarking_inverts directDGArrowPostcomp) x)
            (by
              rw [Category.assoc]
              have hφ : underSliceLeftRoofToRightPullback directDGArrowPostcomp
                  (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp)
                  (saturatedEdgeMarking_inverts directDGArrowPostcomp) x ≫ p₂ = p₁ :=
                pullback.lift_fst _ _ _
              rw [hφ, pullback.condition])) :
          (⟨pullback (endpointVertex _ b) p₁, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback (endpointVertex _ b) p₂, inferInstance⟩)) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  DirectArrowLocalizationClosure.metrizableLCABoundedDerivedInfinityCategory_of_minimal_leaves
    strict
    (transport_underSlice_hcoCart_s4e
      (saturatedEdgeMarking_eq_lrrpe_s4e directDGCoherentNerveToLocalizedQCatMap)
      (directDG_hcoCart_under0_of_strict strict))
    hfib_under₀
    (transport_overSlice_hCart_s4e
      (saturatedEdgeMarking_eq_lrrpe_s4e directDGCoherentNerveToLocalizedQCatMap)
      (directDG_hCart_over0_of_strict strict))
    hfib_over₀
    (transport_underSlice_hcoCart_s4e
      (saturatedEdgeMarking_eq_lrrpe_s4e directDGArrowPostcomp)
      (directDG_hcoCart_under1_of_strict strict))
    hfib_under₁

/-- Main Stage 4 theorem wiring `underSliceLeftRoof_hfib_of_smooth_and_overADescent` and
`overSliceRightRoof_hfib_of_proper_and_overADescent` into
`metrizableLCABoundedDerivedInfinityCategory_of_strict_and_hfib`, reducing the entire
bounded derived infinity-category construction to `DirectDGStrictCornerInputRelaxed`,
the three smoothness/properness hypotheses, and the three over-`A` descent equivalences. -/
noncomputable def metrizableLCABoundedDerivedInfinityCategory_of_strict_and_overADescent
    (strict : DirectBridgeRelaxed.DirectDGStrictCornerInputRelaxed)
    (hSmooth_under₀ : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (allEdges (pullback (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj b)
          (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (pullback.lift
          (pullback.fst (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
            (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
              (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) ≫
            overSliceBasepointHom directDGHomotopyCoherentNerveQCat.obj b)
          (pullback.snd (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
            (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
              (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hdA_under₀ : ∀ (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      have : SSet.Quasicategory
          (underSliceLeftRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x) :=
        quasicategory_of_leftFibration
          (underSliceLeftRoofOverAReplacementProj directDGCoherentNerveToLocalizedQCatMap x)
      have : LeftFibration
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback directDGCoherentNerveToLocalizedQCatMap.hom
            (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
        quasicategory_of_leftFibration
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (underSliceLeftRoofOverAToOverLPullback directDGCoherentNerveToLocalizedQCatMap x) :
          (⟨underSliceLeftRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x,
              inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
                (underSliceLeftRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x),
              inferInstance⟩))
    (hProper_over₀ : ∀ (x b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (allEdges (pullback (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj b)
          (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x)))
        (pullback.lift
          (pullback.fst (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
            (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
              (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) ≫
            edgeSourceFiberBasepointHom directDGHomotopyCoherentNerveQCat.obj b)
          (pullback.snd (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)
            (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
              (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x))
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hdA_over₀ : ∀ (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      have : SSet.Quasicategory
          (overSliceRightRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x) :=
        quasicategory_of_rightFibration
          (overSliceRightRoofOverAReplacementProj directDGCoherentNerveToLocalizedQCatMap x)
      have : RightFibration
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
        rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback directDGCoherentNerveToLocalizedQCatMap.hom
            (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x)) :=
        quasicategory_of_rightFibration
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (overSliceRightRoofOverAToOverLPullback directDGCoherentNerveToLocalizedQCatMap x) :
          (⟨overSliceRightRoofOverAReplacement directDGCoherentNerveToLocalizedQCatMap x,
              inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
                (overSliceRightRoofOverLReplacementProj directDGCoherentNerveToLocalizedQCatMap x),
              inferInstance⟩))
    (hSmooth_under₁ : ∀ (x b : directDGArrowQCat.obj _⦋0⦌),
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex directDGArrowQCat.obj b)
          (underSliceLeftRoofRightEval directDGArrowQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x)))
        (allEdges (pullback (overSliceEdgeSourceProjection directDGArrowQCat.obj b)
          (underSliceLeftRoofRightEval directDGArrowQCat
            (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x)))
        (pullback.lift
          (pullback.fst (endpointVertex directDGArrowQCat.obj b)
            (underSliceLeftRoofRightEval directDGArrowQCat
              (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x) ≫
            overSliceBasepointHom directDGArrowQCat.obj b)
          (pullback.snd (endpointVertex directDGArrowQCat.obj b)
            (underSliceLeftRoofRightEval directDGArrowQCat
              (LeftRoofRightPullbackEquiv.saturatedEdgeMarking directDGArrowPostcomp) x))
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hdA_under₁ : ∀ (x : directDGArrowQCat.obj _⦋0⦌),
      have : SSet.Quasicategory
          (underSliceLeftRoofOverAReplacement directDGArrowPostcomp x) :=
        quasicategory_of_leftFibration
          (underSliceLeftRoofOverAReplacementProj directDGArrowPostcomp x)
      have : LeftFibration
          (pullback.fst directDGArrowPostcomp.hom
            (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback directDGArrowPostcomp.hom
            (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x)) :=
        quasicategory_of_leftFibration
          (pullback.fst directDGArrowPostcomp.hom
            (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (underSliceLeftRoofOverAToOverLPullback directDGArrowPostcomp x) :
          (⟨underSliceLeftRoofOverAReplacement directDGArrowPostcomp x,
              inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback directDGArrowPostcomp.hom
                (underSliceLeftRoofOverLReplacementProj directDGArrowPostcomp x),
              inferInstance⟩)) :
    MetrizableLCABoundedDerivedInfinityCategory :=
  metrizableLCABoundedDerivedInfinityCategory_of_strict_and_hfib strict
    (fun x b ↦ underSliceLeftRoof_hfib_of_smooth_and_overADescent
      directDGCoherentNerveToLocalizedQCatMap x b (hSmooth_under₀ x b) (hdA_under₀ x))
    (fun x b ↦ overSliceRightRoof_hfib_of_proper_and_overADescent
      directDGCoherentNerveToLocalizedQCatMap x b (hProper_over₀ x b) (hdA_over₀ x))
    (fun x b ↦ underSliceLeftRoof_hfib_of_smooth_and_overADescent
      directDGArrowPostcomp x b (hSmooth_under₁ x b) (hdA_under₁ x))

end Section4E

end DirectRoofCoCartesianClosure
end Infinity
end LeanLCAExactChallenge
