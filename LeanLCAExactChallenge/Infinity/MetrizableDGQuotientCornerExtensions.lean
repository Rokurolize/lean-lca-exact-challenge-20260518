/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientSquareUniversal
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientBiproductQCat
import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceInternalHom
import LeanLCAExactChallenge.Infinity.StableEquivalenceTransfer
import LeanLCAExactChallenge.Infinity.StableSquareCalculusConstruction
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientPointed
import LeanLCAExactChallenge.Infinity.MetrizableDGMappingConeFunctor

/-!
# Corner-extension decompositions, homotopy adjunctions, and DG-quotient square calculus

This file advances Stage 4 Obligation B toward `StableCornerExtensionData correctedQuotientDGQCat`
and `StableSquareCalculus correctedQuotientDGQCat`:

1. **Simplicial pushout and functor-quasicategory pullback decompositions** of
   `PullbackCornerShape` and `PushoutCornerShape`, matching `squareShape_isPushout` and
   `functorQCatSquare_isPullback`, together with exact gluing constructors, exact formulas for
   `pullbackRestriction` and `pushoutRestriction` on `squareVertexOfTriangles`, and monomorphism
   proofs for `pullbackCornerInclusion` and `pushoutCornerInclusion`.
2. **Contravariant simplicial-homotopy adjunctions on functor quasicategories**: a general
   criterion turning a retract-with-homotopy `i : K ⟶ L`, `p : L ⟶ K` into a genuine
   `Bicategory.Adjunction` in `SSet.QCat` between `functorQCatRestriction p Q` and
   `functorQCatRestriction i Q`.  Instantiating this on `SquareShape` yields the canonical
   adjunctions `constantDiagram SquareShape Q ⊣ squareEval00 Q` and
   `squareEval11 Q ⊣ constantDiagram SquareShape Q`, from which any
   `StableCornerExtensionData Q` immediately produces `HasLimitsOfShape PullbackCornerShape Q`
   and `HasColimitsOfShape PushoutCornerShape Q`.  We also derive empty-shape limits and
   colimits from `PointedStructure Q`.
3. **Corrected DG-quotient corner-extension specializations**: empty-shape, square-shape,
   pushout-corner limit, and pullback-corner colimit adjunctions for `correctedQuotientDGQCat`,
   exact strict corner-restriction identities for `correctedQuotientDGCospanPullbackSquare` and
   `correctedQuotientDGSpanPushoutSquare`, and strict functoriality of `dgSpanPushoutObject`
   and `dgCospanPullbackObject` on strict morphisms of spans and cospans.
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

/-! ### Part 1: Simplicial pushout and pullback decompositions of the corner shapes -/

section CornerShapeDecomposition

local instance baseSquareIndexCategoryCorner : Category.{0} BaseSquareIndex :=
  Preorder.smallCategory BaseSquareIndex

local instance squareIndexCategoryCorner : Category.{0} SquareIndex.{u} :=
  CategoryTheory.uliftCategory BaseSquareIndex

local instance pullbackCornerIndexCategoryCorner : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance pushoutCornerIndexCategoryCorner : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- Nerve map from a `Category.{w}` category to a `Category.{0}` category. -/
private def cornerNerveMapSmall.{w} {C : Type w} [Category.{w} C]
    {D : Type w} [Category.{0} D] (F : C ⥤ D) :
    CategoryTheory.nerve C ⟶ CategoryTheory.nerve D where
  app _ := ↾fun φ ↦ φ ⋙ F
  naturality _ _ _ := by ext φ; rfl

/-- Center vertex functor `ULift (Fin 1) ⥤ PullbackCornerIndex` picking `WalkingCospan.one`. -/
def pullbackCornerCenterFunctor : ULift.{u, 0} (Fin 1) ⥤ PullbackCornerIndex.{u} where
  obj _ := ULift.up WalkingCospan.one
  map _ := 𝟙 _

/-- Center vertex functor `ULift (Fin 1) ⥤ PushoutCornerIndex` picking `WalkingSpan.zero`. -/
def pushoutCornerCenterFunctor : ULift.{u, 0} (Fin 1) ⥤ PushoutCornerIndex.{u} where
  obj _ := ULift.up WalkingSpan.zero
  map _ := 𝟙 _

/-- Inclusion of the terminal vertex into `PullbackCornerShape`. -/
def pullbackCornerCenterInclusion : (Δ[0] : SSet.{u}) ⟶ PullbackCornerShape.{u} :=
  (SSet.stdSimplex.isoNerve 0).hom ≫ cornerNerveMapSmall pullbackCornerCenterFunctor.{u}

/-- Inclusion of the initial vertex into `PushoutCornerShape`. -/
def pushoutCornerCenterInclusion : (Δ[0] : SSet.{u}) ⟶ PushoutCornerShape.{u} :=
  (SSet.stdSimplex.isoNerve 0).hom ≫ cornerNerveMapSmall pushoutCornerCenterFunctor.{u}

private instance walkingCospan_hom_subsingleton (x y : WalkingCospan) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro (f : WalkingCospan.Hom x y) (g : WalkingCospan.Hom x y)
  cases f <;> cases g <;> rfl

private instance walkingSpan_hom_subsingleton (x y : WalkingSpan) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro (f : WalkingSpan.Hom x y) (g : WalkingSpan.Hom x y)
  cases f <;> cases g <;> rfl

private instance pullbackCornerIndex_hom_subsingleton (x y : PullbackCornerIndex.{u}) :
    Subsingleton (x ⟶ y) :=
  walkingCospan_hom_subsingleton x.down y.down

private instance pushoutCornerIndex_hom_subsingleton (x y : PushoutCornerIndex.{u}) :
    Subsingleton (x ⟶ y) :=
  walkingSpan_hom_subsingleton x.down y.down

theorem pullbackCornerLeftInclusion_comp_delta_zero :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerLeftInclusion.{u} =
      pullbackCornerCenterInclusion.{u} := by
  ext m f a
  have h0 : (SSet.stdSimplex.objEquiv f).toOrderHom a = 0 := Fin.eq_zero _
  change ((pullbackCornerLeftFunctor.{u}).obj
    (ULift.up ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv f).toOrderHom a)))).down = WalkingCospan.one
  rw [h0]
  rfl

theorem pullbackCornerRightInclusion_comp_delta_zero :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerRightInclusion.{u} =
      pullbackCornerCenterInclusion.{u} := by
  ext m f a
  have h0 : (SSet.stdSimplex.objEquiv f).toOrderHom a = 0 := Fin.eq_zero _
  change ((pullbackCornerRightFunctor.{u}).obj
    (ULift.up ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv f).toOrderHom a)))).down = WalkingCospan.one
  rw [h0]
  rfl

theorem pushoutCornerLeftInclusion_comp_delta_one :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerLeftInclusion.{u} =
      pushoutCornerCenterInclusion.{u} := by
  ext m f a
  have h0 : (SSet.stdSimplex.objEquiv f).toOrderHom a = 0 := Fin.eq_zero _
  change ((pushoutCornerLeftFunctor.{u}).obj
    (ULift.up ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv f).toOrderHom a)))).down = WalkingSpan.zero
  rw [h0]
  rfl

theorem pushoutCornerRightInclusion_comp_delta_one :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerRightInclusion.{u} =
      pushoutCornerCenterInclusion.{u} := by
  ext m f a
  have h0 : (SSet.stdSimplex.objEquiv f).toOrderHom a = 0 := Fin.eq_zero _
  change ((pushoutCornerRightFunctor.{u}).obj
    (ULift.up ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
      ((SSet.stdSimplex.objEquiv f).toOrderHom a)))).down = WalkingSpan.zero
  rw [h0]
  rfl

private lemma walkingCospan_no_hom_left_right (f : WalkingCospan.Hom WalkingCospan.left WalkingCospan.right) :
    False := by
  cases f

private lemma walkingCospan_no_hom_right_left (f : WalkingCospan.Hom WalkingCospan.right WalkingCospan.left) :
    False := by
  cases f

private lemma walkingCospan_no_hom_one_left (f : WalkingCospan.Hom WalkingCospan.one WalkingCospan.left) :
    False := by
  cases f

private lemma walkingCospan_no_hom_one_right (f : WalkingCospan.Hom WalkingCospan.one WalkingCospan.right) :
    False := by
  cases f

private lemma walkingSpan_no_hom_left_right (f : WalkingSpan.Hom WalkingSpan.left WalkingSpan.right) :
    False := by
  cases f

private lemma walkingSpan_no_hom_right_left (f : WalkingSpan.Hom WalkingSpan.right WalkingSpan.left) :
    False := by
  cases f

private lemma walkingSpan_no_hom_left_zero (f : WalkingSpan.Hom WalkingSpan.left WalkingSpan.zero) :
    False := by
  cases f

private lemma walkingSpan_no_hom_right_zero (f : WalkingSpan.Hom WalkingSpan.right WalkingSpan.zero) :
    False := by
  cases f

private lemma pullbackCorner_not_both_legs {n : ℕ}
    (φ : ComposableArrows PullbackCornerIndex.{u} n) :
    ¬ ((∃ a : Fin (n + 1), (φ.obj a).down = WalkingCospan.left) ∧
       (∃ b : Fin (n + 1), (φ.obj b).down = WalkingCospan.right)) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases le_total a b with hab | hba
  · exact walkingCospan_no_hom_left_right (eqToHom ha.symm ≫ φ.map (homOfLE hab) ≫ eqToHom hb)
  · exact walkingCospan_no_hom_right_left (eqToHom hb.symm ≫ φ.map (homOfLE hba) ≫ eqToHom ha)

private lemma pushoutCorner_not_both_legs {n : ℕ}
    (φ : ComposableArrows PushoutCornerIndex.{u} n) :
    ¬ ((∃ a : Fin (n + 1), (φ.obj a).down = WalkingSpan.left) ∧
       (∃ b : Fin (n + 1), (φ.obj b).down = WalkingSpan.right)) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases le_total a b with hab | hba
  · exact walkingSpan_no_hom_left_right (eqToHom ha.symm ≫ φ.map (homOfLE hab) ≫ eqToHom hb)
  · exact walkingSpan_no_hom_right_left (eqToHom hb.symm ≫ φ.map (homOfLE hba) ≫ eqToHom ha)

private def cospanToLeftFin2 : WalkingCospan → Fin 2
  | none => 1
  | some WalkingPair.left => 0
  | some WalkingPair.right => 1

private def cospanToRightFin2 : WalkingCospan → Fin 2
  | none => 1
  | some WalkingPair.left => 1
  | some WalkingPair.right => 0

private def spanToLeftFin2 : WalkingSpan → Fin 2
  | none => 0
  | some WalkingPair.left => 1
  | some WalkingPair.right => 1

private def spanToRightFin2 : WalkingSpan → Fin 2
  | none => 0
  | some WalkingPair.left => 1
  | some WalkingPair.right => 1

private def pullbackCornerLeftSimplexOfNoRight {n : ℕ}
    (φ : ComposableArrows PullbackCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.right) :
    (Δ[1] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ cospanToLeftFin2 (φ.obj a).down, fun a b hab ↦ by
      dsimp only
      have f : (φ.obj a).down ⟶ (φ.obj b).down := φ.map (homOfLE hab)
      have ha := h a
      have hb := h b
      rcases hfa : (φ.obj a).down with _ | pa <;> rcases hfb : (φ.obj b).down with _ | pb
      · decide
      · cases pb
        · exact (walkingCospan_no_hom_one_left (eqToHom hfa.symm ≫ f ≫ eqToHom hfb)).elim
        · exact absurd hfb hb
      · cases pa
        · decide
        · exact absurd hfa ha
      · cases pa <;> cases pb
        · decide
        · exact absurd hfb hb
        · exact absurd hfa ha
        · exact absurd hfa ha⟩)

private def pullbackCornerRightSimplexOfNoLeft {n : ℕ}
    (φ : ComposableArrows PullbackCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.left) :
    (Δ[1] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ cospanToRightFin2 (φ.obj a).down, fun a b hab ↦ by
      dsimp only
      have f : (φ.obj a).down ⟶ (φ.obj b).down := φ.map (homOfLE hab)
      have ha := h a
      have hb := h b
      rcases hfa : (φ.obj a).down with _ | pa <;> rcases hfb : (φ.obj b).down with _ | pb
      · decide
      · cases pb
        · exact absurd hfb hb
        · exact (walkingCospan_no_hom_one_right (eqToHom hfa.symm ≫ f ≫ eqToHom hfb)).elim
      · cases pa
        · exact absurd hfa ha
        · decide
      · cases pa <;> cases pb
        · exact absurd hfa ha
        · exact absurd hfa ha
        · exact absurd hfb hb
        · decide⟩)

private def pushoutCornerLeftSimplexOfNoRight {n : ℕ}
    (φ : ComposableArrows PushoutCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.right) :
    (Δ[1] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ spanToLeftFin2 (φ.obj a).down, fun a b hab ↦ by
      dsimp only
      have f : (φ.obj a).down ⟶ (φ.obj b).down := φ.map (homOfLE hab)
      have ha := h a
      have hb := h b
      rcases hfa : (φ.obj a).down with _ | pa <;> rcases hfb : (φ.obj b).down with _ | pb
      · decide
      · cases pb
        · decide
        · exact absurd hfb hb
      · cases pa
        · exact (walkingSpan_no_hom_left_zero (eqToHom hfa.symm ≫ f ≫ eqToHom hfb)).elim
        · exact absurd hfa ha
      · cases pa <;> cases pb
        · decide
        · exact absurd hfb hb
        · exact absurd hfa ha
        · exact absurd hfa ha⟩)

private def pushoutCornerRightSimplexOfNoLeft {n : ℕ}
    (φ : ComposableArrows PushoutCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.left) :
    (Δ[1] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ spanToRightFin2 (φ.obj a).down, fun a b hab ↦ by
      dsimp only
      have f : (φ.obj a).down ⟶ (φ.obj b).down := φ.map (homOfLE hab)
      have ha := h a
      have hb := h b
      rcases hfa : (φ.obj a).down with _ | pa <;> rcases hfb : (φ.obj b).down with _ | pb
      · decide
      · cases pb
        · exact absurd hfb hb
        · decide
      · cases pa
        · exact absurd hfa ha
        · exact (walkingSpan_no_hom_right_zero (eqToHom hfa.symm ≫ f ≫ eqToHom hfb)).elim
      · cases pa <;> cases pb
        · exact absurd hfa ha
        · exact absurd hfa ha
        · exact absurd hfb hb
        · decide⟩)

private theorem pullbackCornerLeftInclusion_apply_of_noRight {n : ℕ}
    (φ : ComposableArrows PullbackCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.right) :
    pullbackCornerLeftInclusion.{u}.app (op ⦋n⦌)
      (pullbackCornerLeftSimplexOfNoRight φ h) = φ := by
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := h a
  change ((pullbackCornerLeftFunctor.{u}).obj
    (ULift.up (cospanToLeftFin2 (φ.obj a).down))).down = (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · rfl
    · exact absurd hfa ha

private theorem pullbackCornerRightInclusion_apply_of_noLeft {n : ℕ}
    (φ : ComposableArrows PullbackCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.left) :
    pullbackCornerRightInclusion.{u}.app (op ⦋n⦌)
      (pullbackCornerRightSimplexOfNoLeft φ h) = φ := by
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := h a
  change ((pullbackCornerRightFunctor.{u}).obj
    (ULift.up (cospanToRightFin2 (φ.obj a).down))).down = (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · exact absurd hfa ha
    · rfl

private theorem pushoutCornerLeftInclusion_apply_of_noRight {n : ℕ}
    (φ : ComposableArrows PushoutCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.right) :
    pushoutCornerLeftInclusion.{u}.app (op ⦋n⦌)
      (pushoutCornerLeftSimplexOfNoRight φ h) = φ := by
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := h a
  change ((pushoutCornerLeftFunctor.{u}).obj
    (ULift.up (spanToLeftFin2 (φ.obj a).down))).down = (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · rfl
    · exact absurd hfa ha

private theorem pushoutCornerRightInclusion_apply_of_noLeft {n : ℕ}
    (φ : ComposableArrows PushoutCornerIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.left) :
    pushoutCornerRightInclusion.{u}.app (op ⦋n⦌)
      (pushoutCornerRightSimplexOfNoLeft φ h) = φ := by
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := h a
  change ((pushoutCornerRightFunctor.{u}).obj
    (ULift.up (spanToRightFin2 (φ.obj a).down))).down = (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · exact absurd hfa ha
    · rfl

private theorem pullbackCornerLeftInclusion_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective (pullbackCornerLeftInclusion.{u}.app m) := by
  intro x y hxy
  apply SSet.stdSimplex.objEquiv.injective
  ext a
  have ha := congrArg
    (fun F : ComposableArrows PullbackCornerIndex.{u} m.unop.len ↦ (F.obj a).down) hxy
  change ((pullbackCornerLeftFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down =
    ((pullbackCornerLeftFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom a))).down at ha
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix at ha ⊢
  generalize (SSet.stdSimplex.objEquiv y).toOrderHom a = iy at ha ⊢
  fin_cases ix <;> fin_cases iy <;> first | rfl | (simp [pullbackCornerLeftFunctor] at ha)

private theorem pullbackCornerRightInclusion_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective (pullbackCornerRightInclusion.{u}.app m) := by
  intro x y hxy
  apply SSet.stdSimplex.objEquiv.injective
  ext a
  have ha := congrArg
    (fun F : ComposableArrows PullbackCornerIndex.{u} m.unop.len ↦ (F.obj a).down) hxy
  change ((pullbackCornerRightFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down =
    ((pullbackCornerRightFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom a))).down at ha
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix at ha ⊢
  generalize (SSet.stdSimplex.objEquiv y).toOrderHom a = iy at ha ⊢
  fin_cases ix <;> fin_cases iy <;> first | rfl | (simp [pullbackCornerRightFunctor] at ha)

private theorem pushoutCornerLeftInclusion_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective (pushoutCornerLeftInclusion.{u}.app m) := by
  intro x y hxy
  apply SSet.stdSimplex.objEquiv.injective
  ext a
  have ha := congrArg
    (fun F : ComposableArrows PushoutCornerIndex.{u} m.unop.len ↦ (F.obj a).down) hxy
  change ((pushoutCornerLeftFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down =
    ((pushoutCornerLeftFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom a))).down at ha
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix at ha ⊢
  generalize (SSet.stdSimplex.objEquiv y).toOrderHom a = iy at ha ⊢
  fin_cases ix <;> fin_cases iy <;> first | rfl | (simp [pushoutCornerLeftFunctor] at ha)

private theorem pushoutCornerRightInclusion_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective (pushoutCornerRightInclusion.{u}.app m) := by
  intro x y hxy
  apply SSet.stdSimplex.objEquiv.injective
  ext a
  have ha := congrArg
    (fun F : ComposableArrows PushoutCornerIndex.{u} m.unop.len ↦ (F.obj a).down) hxy
  change ((pushoutCornerRightFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down =
    ((pushoutCornerRightFunctor.{u}).obj
      (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom a))).down at ha
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix at ha ⊢
  generalize (SSet.stdSimplex.objEquiv y).toOrderHom a = iy at ha ⊢
  fin_cases ix <;> fin_cases iy <;> first | rfl | (simp [pushoutCornerRightFunctor] at ha)

private def stdSimplexZeroSimplex (n : ℕ) : (Δ[0] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩)

private theorem pullbackCornerLeftSimplex_eq_delta_zero {n : ℕ}
    (φ : ComposableArrows PullbackCornerIndex.{u} n)
    (hR : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.right)
    (hL : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.left) :
    (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋n⦌) (stdSimplexZeroSimplex n) =
      pullbackCornerLeftSimplexOfNoRight φ hR := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  have haR := hR a; have haL := hL a
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = cospanToLeftFin2 (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · exact absurd hfa haL
    · exact absurd hfa haR

private theorem pullbackCornerRightSimplex_eq_delta_zero {n : ℕ}
    (φ : ComposableArrows PullbackCornerIndex.{u} n)
    (hR : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.right)
    (hL : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingCospan.left) :
    (SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋n⦌) (stdSimplexZeroSimplex n) =
      pullbackCornerRightSimplexOfNoLeft φ hL := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  have haR := hR a; have haL := hL a
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = cospanToRightFin2 (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · exact absurd hfa haL
    · exact absurd hfa haR

private theorem pushoutCornerLeftSimplex_eq_delta_one {n : ℕ}
    (φ : ComposableArrows PushoutCornerIndex.{u} n)
    (hR : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.right)
    (hL : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.left) :
    (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) (stdSimplexZeroSimplex n) =
      pushoutCornerLeftSimplexOfNoRight φ hR := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  have haR := hR a; have haL := hL a
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = spanToLeftFin2 (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · exact absurd hfa haL
    · exact absurd hfa haR

private theorem pushoutCornerRightSimplex_eq_delta_one {n : ℕ}
    (φ : ComposableArrows PushoutCornerIndex.{u} n)
    (hR : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.right)
    (hL : ∀ a : Fin (n + 1), (φ.obj a).down ≠ WalkingSpan.left) :
    (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) (stdSimplexZeroSimplex n) =
      pushoutCornerRightSimplexOfNoLeft φ hL := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  have haR := hR a; have haL := hL a
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = spanToRightFin2 (φ.obj a).down
  rcases hfa : (φ.obj a).down with _ | pa
  · rfl
  · cases pa
    · exact absurd hfa haL
    · exact absurd hfa haR

private def pullbackCornerCoconeApp
    (s : PushoutCocone (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows PullbackCornerIndex.{u} m.unop.len) :
    s.pt.obj m := by
  classical
  exact
    if hR : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingCospan.right then
      s.inl.app m (pullbackCornerLeftSimplexOfNoRight φ hR)
    else
      s.inr.app m (pullbackCornerRightSimplexOfNoLeft φ (fun a ha ↦ by
        apply hR; intro b hb
        exact pullbackCorner_not_both_legs φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩))

private theorem pullbackCornerCoconeApp_of_noRight
    (s : PushoutCocone (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows PullbackCornerIndex.{u} m.unop.len)
    (hR : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingCospan.right) :
    pullbackCornerCoconeApp s m φ = s.inl.app m (pullbackCornerLeftSimplexOfNoRight φ hR) := by
  classical
  unfold pullbackCornerCoconeApp
  exact dite_eq_left_of_eq_true (eq_true hR)

private theorem pullbackCornerCoconeApp_of_not_noRight
    (s : PushoutCocone (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows PullbackCornerIndex.{u} m.unop.len)
    (hR : ¬ ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingCospan.right)
    (hL : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingCospan.left) :
    pullbackCornerCoconeApp s m φ = s.inr.app m (pullbackCornerRightSimplexOfNoLeft φ hL) := by
  classical
  unfold pullbackCornerCoconeApp
  simp only [hR, ↓reduceDIte]

private def pushoutCornerCoconeApp
    (s : PushoutCocone (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows PushoutCornerIndex.{u} m.unop.len) :
    s.pt.obj m := by
  classical
  exact
    if hR : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingSpan.right then
      s.inl.app m (pushoutCornerLeftSimplexOfNoRight φ hR)
    else
      s.inr.app m (pushoutCornerRightSimplexOfNoLeft φ (fun a ha ↦ by
        apply hR; intro b hb
        exact pushoutCorner_not_both_legs φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩))

private theorem pushoutCornerCoconeApp_of_noRight
    (s : PushoutCocone (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows PushoutCornerIndex.{u} m.unop.len)
    (hR : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingSpan.right) :
    pushoutCornerCoconeApp s m φ = s.inl.app m (pushoutCornerLeftSimplexOfNoRight φ hR) := by
  classical
  unfold pushoutCornerCoconeApp
  exact dite_eq_left_of_eq_true (eq_true hR)

private theorem pushoutCornerCoconeApp_of_not_noRight
    (s : PushoutCocone (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows PushoutCornerIndex.{u} m.unop.len)
    (hR : ¬ ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingSpan.right)
    (hL : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ WalkingSpan.left) :
    pushoutCornerCoconeApp s m φ = s.inr.app m (pushoutCornerRightSimplexOfNoLeft φ hL) := by
  classical
  unfold pushoutCornerCoconeApp
  simp only [hR, ↓reduceDIte]

/-- `PullbackCornerShape` is the pushout of two `Δ[1]` legs glued at their terminal vertex `δ₀`. -/
theorem pullbackCornerShape_isPushout :
    IsPushout
      (SSet.stdSimplex.δ (0 : Fin 2))
      (SSet.stdSimplex.δ (0 : Fin 2))
      pullbackCornerLeftInclusion.{u}
      pullbackCornerRightInclusion.{u} := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    (show SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerLeftInclusion.{u} =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ pullbackCornerRightInclusion.{u} by
      rw [pullbackCornerLeftInclusion_comp_delta_zero,
        pullbackCornerRightInclusion_comp_delta_zero])
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · refine
      { app := fun m ↦ ↾fun φ ↦ pullbackCornerCoconeApp s m φ
        naturality := fun m₁ m₂ θ ↦ by
          classical
          ext φ
          change pullbackCornerCoconeApp s m₂ ((PullbackCornerShape.{u}).map θ φ) =
            s.pt.map θ (pullbackCornerCoconeApp s m₁ φ)
          by_cases hR : ∀ a, (φ.obj a).down ≠ WalkingCospan.right
          · have hR' : ∀ a, (((PullbackCornerShape.{u}).map θ φ).obj a).down ≠
                WalkingCospan.right := fun a ↦ hR (θ.unop.toOrderHom a)
            rw [pullbackCornerCoconeApp_of_noRight s m₂ _ hR',
              pullbackCornerCoconeApp_of_noRight s m₁ _ hR]
            have hmap : pullbackCornerLeftSimplexOfNoRight ((PullbackCornerShape.{u}).map θ φ) hR' =
                (Δ[1] : SSet.{u}).map θ (pullbackCornerLeftSimplexOfNoRight φ hR) := by
              apply pullbackCornerLeftInclusion_app_injective m₂
              rw [pullbackCornerLeftInclusion_apply_of_noRight]
              have hnat := congrArg (fun f ↦ f (pullbackCornerLeftSimplexOfNoRight φ hR))
                (pullbackCornerLeftInclusion.{u}.naturality θ)
              change ((PullbackCornerShape.{u}).map θ)
                  (pullbackCornerLeftInclusion.{u}.app m₁ (pullbackCornerLeftSimplexOfNoRight φ hR)) =
                pullbackCornerLeftInclusion.{u}.app m₂
                  ((Δ[1] : SSet.{u}).map θ (pullbackCornerLeftSimplexOfNoRight φ hR)) at hnat
              rw [pullbackCornerLeftInclusion_apply_of_noRight] at hnat
              exact hnat
            rw [hmap]
            exact congrArg (fun f ↦ f (pullbackCornerLeftSimplexOfNoRight φ hR))
              (s.inl.naturality θ)
          · have hL : ∀ a, (φ.obj a).down ≠ WalkingCospan.left := fun a ha ↦ by
              apply hR; intro b hb
              exact pullbackCorner_not_both_legs φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            have hL' : ∀ a, (((PullbackCornerShape.{u}).map θ φ).obj a).down ≠
                WalkingCospan.left := fun a ↦ hL (θ.unop.toOrderHom a)
            have hmap : pullbackCornerRightSimplexOfNoLeft ((PullbackCornerShape.{u}).map θ φ) hL' =
                (Δ[1] : SSet.{u}).map θ (pullbackCornerRightSimplexOfNoLeft φ hL) := by
              apply pullbackCornerRightInclusion_app_injective m₂
              rw [pullbackCornerRightInclusion_apply_of_noLeft]
              have hnat := congrArg (fun f ↦ f (pullbackCornerRightSimplexOfNoLeft φ hL))
                (pullbackCornerRightInclusion.{u}.naturality θ)
              change ((PullbackCornerShape.{u}).map θ)
                  (pullbackCornerRightInclusion.{u}.app m₁ (pullbackCornerRightSimplexOfNoLeft φ hL)) =
                pullbackCornerRightInclusion.{u}.app m₂
                  ((Δ[1] : SSet.{u}).map θ (pullbackCornerRightSimplexOfNoLeft φ hL)) at hnat
              rw [pullbackCornerRightInclusion_apply_of_noLeft] at hnat
              exact hnat
            rw [pullbackCornerCoconeApp_of_not_noRight s m₁ _ hR hL]
            by_cases hR' : ∀ a, (((PullbackCornerShape.{u}).map θ φ).obj a).down ≠
                WalkingCospan.right
            · rw [pullbackCornerCoconeApp_of_noRight s m₂ _ hR']
              rw [← pullbackCornerLeftSimplex_eq_delta_zero _ hR' hL']
              have hcond := congrArg (fun f ↦ f (stdSimplexZeroSimplex m₂.unop.len))
                (congrArg (fun t ↦ t.app m₂) s.condition)
              change s.inl.app m₂ ((SSet.stdSimplex.δ (0 : Fin 2)).app m₂
                  (stdSimplexZeroSimplex m₂.unop.len)) =
                s.inr.app m₂ ((SSet.stdSimplex.δ (0 : Fin 2)).app m₂
                  (stdSimplexZeroSimplex m₂.unop.len)) at hcond
              rw [hcond, pullbackCornerRightSimplex_eq_delta_zero _ hR' hL', hmap]
              exact congrArg (fun f ↦ f (pullbackCornerRightSimplexOfNoLeft φ hL))
                (s.inr.naturality θ)
            · rw [pullbackCornerCoconeApp_of_not_noRight s m₂ _ hR' hL', hmap]
              exact congrArg (fun f ↦ f (pullbackCornerRightSimplexOfNoLeft φ hL))
                (s.inr.naturality θ) }
  · classical
    ext m x
    have hR : ∀ a : Fin (m.unop.len + 1),
        ((pullbackCornerLeftInclusion.{u}.app m x).obj a).down ≠ WalkingCospan.right := by
      intro a
      change ((pullbackCornerLeftFunctor.{u}).obj
        (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down ≠ WalkingCospan.right
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix
      fin_cases ix <;> simp [pullbackCornerLeftFunctor, WalkingCospan.left, WalkingCospan.right]
      intro h; cases h
    change pullbackCornerCoconeApp s m (pullbackCornerLeftInclusion.{u}.app m x) = s.inl.app m x
    rw [pullbackCornerCoconeApp_of_noRight s m _ hR]
    congr 1
    apply pullbackCornerLeftInclusion_app_injective m
    exact pullbackCornerLeftInclusion_apply_of_noRight _ hR
  · classical
    ext m x
    have hL : ∀ a : Fin (m.unop.len + 1),
        ((pullbackCornerRightInclusion.{u}.app m x).obj a).down ≠ WalkingCospan.left := by
      intro a
      change ((pullbackCornerRightFunctor.{u}).obj
        (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down ≠ WalkingCospan.left
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix
      fin_cases ix <;> simp [pullbackCornerRightFunctor, WalkingCospan.left, WalkingCospan.right]
      intro h; cases h
    change pullbackCornerCoconeApp s m (pullbackCornerRightInclusion.{u}.app m x) = s.inr.app m x
    by_cases hR : ∀ a : Fin (m.unop.len + 1),
        ((pullbackCornerRightInclusion.{u}.app m x).obj a).down ≠ WalkingCospan.right
    · rw [pullbackCornerCoconeApp_of_noRight s m _ hR]
      rw [← pullbackCornerLeftSimplex_eq_delta_zero _ hR hL]
      have hcond := congrArg (fun f ↦ f (stdSimplexZeroSimplex m.unop.len))
        (congrArg (fun t ↦ t.app m) s.condition)
      change s.inl.app m ((SSet.stdSimplex.δ (0 : Fin 2)).app m (stdSimplexZeroSimplex m.unop.len)) =
        s.inr.app m ((SSet.stdSimplex.δ (0 : Fin 2)).app m (stdSimplexZeroSimplex m.unop.len)) at hcond
      rw [hcond, pullbackCornerRightSimplex_eq_delta_zero _ hR hL]
      congr 1
      apply pullbackCornerRightInclusion_app_injective m
      exact pullbackCornerRightInclusion_apply_of_noLeft _ hL
    · rw [pullbackCornerCoconeApp_of_not_noRight s m _ hR hL]
      congr 1
      apply pullbackCornerRightInclusion_app_injective m
      exact pullbackCornerRightInclusion_apply_of_noLeft _ hL
  · classical
    ext k φ
    change m.app k φ = pullbackCornerCoconeApp s k φ
    by_cases hR : ∀ a : Fin (k.unop.len + 1), (φ.obj a).down ≠ WalkingCospan.right
    · rw [pullbackCornerCoconeApp_of_noRight s k _ hR]
      have h1 := congrArg (fun t ↦ t.app _ (pullbackCornerLeftSimplexOfNoRight φ hR)) hm₁
      change m.app _ (pullbackCornerLeftInclusion.{u}.app _
        (pullbackCornerLeftSimplexOfNoRight φ hR)) = _ at h1
      rw [pullbackCornerLeftInclusion_apply_of_noRight] at h1
      exact h1
    · have hL : ∀ a : Fin (k.unop.len + 1), (φ.obj a).down ≠ WalkingCospan.left := fun a ha ↦ by
        apply hR; intro b hb
        exact pullbackCorner_not_both_legs φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      rw [pullbackCornerCoconeApp_of_not_noRight s k _ hR hL]
      have h2 := congrArg (fun t ↦ t.app _ (pullbackCornerRightSimplexOfNoLeft φ hL)) hm₂
      change m.app _ (pullbackCornerRightInclusion.{u}.app _
        (pullbackCornerRightSimplexOfNoLeft φ hL)) = _ at h2
      rw [pullbackCornerRightInclusion_apply_of_noLeft] at h2
      exact h2

/-- `PushoutCornerShape` is the pushout of two `Δ[1]` legs glued at their initial vertex `δ₁`. -/
theorem pushoutCornerShape_isPushout :
    IsPushout
      (SSet.stdSimplex.δ (1 : Fin 2))
      (SSet.stdSimplex.δ (1 : Fin 2))
      pushoutCornerLeftInclusion.{u}
      pushoutCornerRightInclusion.{u} := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    (show SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerLeftInclusion.{u} =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ pushoutCornerRightInclusion.{u} by
      rw [pushoutCornerLeftInclusion_comp_delta_one,
        pushoutCornerRightInclusion_comp_delta_one])
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · refine
      { app := fun m ↦ ↾fun φ ↦ pushoutCornerCoconeApp s m φ
        naturality := fun m₁ m₂ θ ↦ by
          classical
          ext φ
          change pushoutCornerCoconeApp s m₂ ((PushoutCornerShape.{u}).map θ φ) =
            s.pt.map θ (pushoutCornerCoconeApp s m₁ φ)
          by_cases hR : ∀ a, (φ.obj a).down ≠ WalkingSpan.right
          · have hR' : ∀ a, (((PushoutCornerShape.{u}).map θ φ).obj a).down ≠
                WalkingSpan.right := fun a ↦ hR (θ.unop.toOrderHom a)
            rw [pushoutCornerCoconeApp_of_noRight s m₂ _ hR',
              pushoutCornerCoconeApp_of_noRight s m₁ _ hR]
            have hmap : pushoutCornerLeftSimplexOfNoRight ((PushoutCornerShape.{u}).map θ φ) hR' =
                (Δ[1] : SSet.{u}).map θ (pushoutCornerLeftSimplexOfNoRight φ hR) := by
              apply pushoutCornerLeftInclusion_app_injective m₂
              rw [pushoutCornerLeftInclusion_apply_of_noRight]
              have hnat := congrArg (fun f ↦ f (pushoutCornerLeftSimplexOfNoRight φ hR))
                (pushoutCornerLeftInclusion.{u}.naturality θ)
              change ((PushoutCornerShape.{u}).map θ)
                  (pushoutCornerLeftInclusion.{u}.app m₁ (pushoutCornerLeftSimplexOfNoRight φ hR)) =
                pushoutCornerLeftInclusion.{u}.app m₂
                  ((Δ[1] : SSet.{u}).map θ (pushoutCornerLeftSimplexOfNoRight φ hR)) at hnat
              rw [pushoutCornerLeftInclusion_apply_of_noRight] at hnat
              exact hnat
            rw [hmap]
            exact congrArg (fun f ↦ f (pushoutCornerLeftSimplexOfNoRight φ hR))
              (s.inl.naturality θ)
          · have hL : ∀ a, (φ.obj a).down ≠ WalkingSpan.left := fun a ha ↦ by
              apply hR; intro b hb
              exact pushoutCorner_not_both_legs φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            have hL' : ∀ a, (((PushoutCornerShape.{u}).map θ φ).obj a).down ≠
                WalkingSpan.left := fun a ↦ hL (θ.unop.toOrderHom a)
            have hmap : pushoutCornerRightSimplexOfNoLeft ((PushoutCornerShape.{u}).map θ φ) hL' =
                (Δ[1] : SSet.{u}).map θ (pushoutCornerRightSimplexOfNoLeft φ hL) := by
              apply pushoutCornerRightInclusion_app_injective m₂
              rw [pushoutCornerRightInclusion_apply_of_noLeft]
              have hnat := congrArg (fun f ↦ f (pushoutCornerRightSimplexOfNoLeft φ hL))
                (pushoutCornerRightInclusion.{u}.naturality θ)
              change ((PushoutCornerShape.{u}).map θ)
                  (pushoutCornerRightInclusion.{u}.app m₁ (pushoutCornerRightSimplexOfNoLeft φ hL)) =
                pushoutCornerRightInclusion.{u}.app m₂
                  ((Δ[1] : SSet.{u}).map θ (pushoutCornerRightSimplexOfNoLeft φ hL)) at hnat
              rw [pushoutCornerRightInclusion_apply_of_noLeft] at hnat
              exact hnat
            rw [pushoutCornerCoconeApp_of_not_noRight s m₁ _ hR hL]
            by_cases hR' : ∀ a, (((PushoutCornerShape.{u}).map θ φ).obj a).down ≠
                WalkingSpan.right
            · rw [pushoutCornerCoconeApp_of_noRight s m₂ _ hR']
              rw [← pushoutCornerLeftSimplex_eq_delta_one _ hR' hL']
              have hcond := congrArg (fun f ↦ f (stdSimplexZeroSimplex m₂.unop.len))
                (congrArg (fun t ↦ t.app m₂) s.condition)
              change s.inl.app m₂ ((SSet.stdSimplex.δ (1 : Fin 2)).app m₂
                  (stdSimplexZeroSimplex m₂.unop.len)) =
                s.inr.app m₂ ((SSet.stdSimplex.δ (1 : Fin 2)).app m₂
                  (stdSimplexZeroSimplex m₂.unop.len)) at hcond
              rw [hcond, pushoutCornerRightSimplex_eq_delta_one _ hR' hL', hmap]
              exact congrArg (fun f ↦ f (pushoutCornerRightSimplexOfNoLeft φ hL))
                (s.inr.naturality θ)
            · rw [pushoutCornerCoconeApp_of_not_noRight s m₂ _ hR' hL', hmap]
              exact congrArg (fun f ↦ f (pushoutCornerRightSimplexOfNoLeft φ hL))
                (s.inr.naturality θ) }
  · classical
    ext m x
    have hR : ∀ a : Fin (m.unop.len + 1),
        ((pushoutCornerLeftInclusion.{u}.app m x).obj a).down ≠ WalkingSpan.right := by
      intro a
      change ((pushoutCornerLeftFunctor.{u}).obj
        (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down ≠ WalkingSpan.right
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix
      fin_cases ix <;> simp [pushoutCornerLeftFunctor, WalkingSpan.left, WalkingSpan.right]
      intro h; cases h
    change pushoutCornerCoconeApp s m (pushoutCornerLeftInclusion.{u}.app m x) = s.inl.app m x
    rw [pushoutCornerCoconeApp_of_noRight s m _ hR]
    congr 1
    apply pushoutCornerLeftInclusion_app_injective m
    exact pushoutCornerLeftInclusion_apply_of_noRight _ hR
  · classical
    ext m x
    have hL : ∀ a : Fin (m.unop.len + 1),
        ((pushoutCornerRightInclusion.{u}.app m x).obj a).down ≠ WalkingSpan.left := by
      intro a
      change ((pushoutCornerRightFunctor.{u}).obj
        (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down ≠ WalkingSpan.left
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix
      fin_cases ix <;> simp [pushoutCornerRightFunctor, WalkingSpan.left, WalkingSpan.right]
      intro h; cases h
    change pushoutCornerCoconeApp s m (pushoutCornerRightInclusion.{u}.app m x) = s.inr.app m x
    by_cases hR : ∀ a : Fin (m.unop.len + 1),
        ((pushoutCornerRightInclusion.{u}.app m x).obj a).down ≠ WalkingSpan.right
    · rw [pushoutCornerCoconeApp_of_noRight s m _ hR]
      rw [← pushoutCornerLeftSimplex_eq_delta_one _ hR hL]
      have hcond := congrArg (fun f ↦ f (stdSimplexZeroSimplex m.unop.len))
        (congrArg (fun t ↦ t.app m) s.condition)
      change s.inl.app m ((SSet.stdSimplex.δ (1 : Fin 2)).app m (stdSimplexZeroSimplex m.unop.len)) =
        s.inr.app m ((SSet.stdSimplex.δ (1 : Fin 2)).app m (stdSimplexZeroSimplex m.unop.len)) at hcond
      rw [hcond, pushoutCornerRightSimplex_eq_delta_one _ hR hL]
      congr 1
      apply pushoutCornerRightInclusion_app_injective m
      exact pushoutCornerRightInclusion_apply_of_noLeft _ hL
    · rw [pushoutCornerCoconeApp_of_not_noRight s m _ hR hL]
      congr 1
      apply pushoutCornerRightInclusion_app_injective m
      exact pushoutCornerRightInclusion_apply_of_noLeft _ hL
  · classical
    ext k φ
    change m.app k φ = pushoutCornerCoconeApp s k φ
    by_cases hR : ∀ a : Fin (k.unop.len + 1), (φ.obj a).down ≠ WalkingSpan.right
    · rw [pushoutCornerCoconeApp_of_noRight s k _ hR]
      have h1 := congrArg (fun t ↦ t.app _ (pushoutCornerLeftSimplexOfNoRight φ hR)) hm₁
      change m.app _ (pushoutCornerLeftInclusion.{u}.app _
        (pushoutCornerLeftSimplexOfNoRight φ hR)) = _ at h1
      rw [pushoutCornerLeftInclusion_apply_of_noRight] at h1
      exact h1
    · have hL : ∀ a : Fin (k.unop.len + 1), (φ.obj a).down ≠ WalkingSpan.left := fun a ha ↦ by
        apply hR; intro b hb
        exact pushoutCorner_not_both_legs φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      rw [pushoutCornerCoconeApp_of_not_noRight s k _ hR hL]
      have h2 := congrArg (fun t ↦ t.app _ (pushoutCornerRightSimplexOfNoLeft φ hL)) hm₂
      change m.app _ (pushoutCornerRightInclusion.{u}.app _
        (pushoutCornerRightSimplexOfNoLeft φ hL)) = _ at h2
      rw [pushoutCornerRightInclusion_apply_of_noLeft] at h2
      exact h2

/-- Internal Hom turns `pullbackCornerShape_isPushout` into a strict pullback of functor
quasicategories. -/
theorem functorQCatPullbackCorner_isPullback (Q : SSet.QCat.{u}) :
    IsPullback
      (functorQCatRestriction pullbackCornerLeftInclusion.{u} Q)
      (functorQCatRestriction pullbackCornerRightInclusion.{u} Q)
      (functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q)
      (functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) Q) := by
  apply IsPullback.of_map_of_faithful (ObjectProperty.ι SSet.Quasicategory)
  exact ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pullbackCornerShape_isPushout.{u}.op).flip

/-- Internal Hom turns `pushoutCornerShape_isPushout` into a strict pullback of functor
quasicategories. -/
theorem functorQCatPushoutCorner_isPullback (Q : SSet.QCat.{u}) :
    IsPullback
      (functorQCatRestriction pushoutCornerLeftInclusion.{u} Q)
      (functorQCatRestriction pushoutCornerRightInclusion.{u} Q)
      (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q)
      (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) Q) := by
  apply IsPullback.of_map_of_faithful (ObjectProperty.ι SSet.Quasicategory)
  exact ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    pushoutCornerShape_isPushout.{u}.op).flip

private theorem cornerYonedaEquiv_delta_comp_symm {Q : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (σ : Q _⦋n + 1⦌) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ) = Q.δ i σ := by
  rw [SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv.symm σ).app (op ⦋n⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)) = Q.δ i σ
  rw [SSet.yonedaEquiv_symm_app]
  rfl

/-- Glue two `1`-simplices with matching target (`δ₀`) into a cospan diagram
`PullbackCornerShape ⟶ Q`. -/
def pullbackCornerDiagramOfEdges {Q : SSet.{u}}
    (eLeft eRight : Q _⦋1⦌) (h : Q.δ (0 : Fin 2) eLeft = Q.δ (0 : Fin 2) eRight) :
    PullbackCornerShape.{u} ⟶ Q :=
  pullbackCornerShape_isPushout.{u}.desc
    (SSet.yonedaEquiv.symm eLeft)
    (SSet.yonedaEquiv.symm eRight)
    (by
      apply SSet.yonedaEquiv.injective
      rw [cornerYonedaEquiv_delta_comp_symm, cornerYonedaEquiv_delta_comp_symm, h])

/-- Glue two `1`-simplices with matching source (`δ₁`) into a span diagram
`PushoutCornerShape ⟶ Q`. -/
def pushoutCornerDiagramOfEdges {Q : SSet.{u}}
    (eLeft eRight : Q _⦋1⦌) (h : Q.δ (1 : Fin 2) eLeft = Q.δ (1 : Fin 2) eRight) :
    PushoutCornerShape.{u} ⟶ Q :=
  pushoutCornerShape_isPushout.{u}.desc
    (SSet.yonedaEquiv.symm eLeft)
    (SSet.yonedaEquiv.symm eRight)
    (by
      apply SSet.yonedaEquiv.injective
      rw [cornerYonedaEquiv_delta_comp_symm, cornerYonedaEquiv_delta_comp_symm, h])

/-- Glue two `1`-simplices with matching target into a vertex of the cospan functor
quasicategory. -/
def pullbackCornerVertexOfEdges (Q : SSet.QCat.{u})
    (eLeft eRight : Q.obj _⦋1⦌)
    (h : Q.obj.δ (0 : Fin 2) eLeft = Q.obj.δ (0 : Fin 2) eRight) :
    (functorQCat PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q)).obj _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom PullbackCornerShape.{u}).obj Q.obj)
    (CategoryTheory.MonoidalClosed.curry' (pullbackCornerDiagramOfEdges eLeft eRight h))

/-- Glue two `1`-simplices with matching source into a vertex of the span functor
quasicategory. -/
def pushoutCornerVertexOfEdges (Q : SSet.QCat.{u})
    (eLeft eRight : Q.obj _⦋1⦌)
    (h : Q.obj.δ (1 : Fin 2) eLeft = Q.obj.δ (1 : Fin 2) eRight) :
    (functorQCat PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)).obj _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)
    (CategoryTheory.MonoidalClosed.curry' (pushoutCornerDiagramOfEdges eLeft eRight h))

/-- Recovering the underlying cospan diagram from `pullbackCornerVertexOfEdges`. -/
theorem functorQCatDiagramOfVertex_pullbackCornerVertexOfEdges (Q : SSet.QCat.{u})
    (eLeft eRight : Q.obj _⦋1⦌)
    (h : Q.obj.δ (0 : Fin 2) eLeft = Q.obj.δ (0 : Fin 2) eRight) :
    functorQCatDiagramOfVertex (K := PullbackCornerShape.{u}) Q
      (pullbackCornerVertexOfEdges Q eLeft eRight h) =
      pullbackCornerDiagramOfEdges eLeft eRight h := by
  unfold functorQCatDiagramOfVertex pullbackCornerVertexOfEdges
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

/-- Recovering the underlying span diagram from `pushoutCornerVertexOfEdges`. -/
theorem functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges (Q : SSet.QCat.{u})
    (eLeft eRight : Q.obj _⦋1⦌)
    (h : Q.obj.δ (1 : Fin 2) eLeft = Q.obj.δ (1 : Fin 2) eRight) :
    functorQCatDiagramOfVertex (K := PushoutCornerShape.{u}) Q
      (pushoutCornerVertexOfEdges Q eLeft eRight h) =
      pushoutCornerDiagramOfEdges eLeft eRight h := by
  unfold functorQCatDiagramOfVertex pushoutCornerVertexOfEdges
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']

/-- Exact formula for `pullbackRestriction` on a glued square vertex `squareVertexOfTriangles`. -/
theorem pullbackRestriction_squareVertexOfTriangles (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    mapVertex
        (pullbackRestriction Q
          (canonicalFunctorQuasicategory SquareShape.{u} Q)
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q))
        (squareVertexOfTriangles Q σTop σBot h) =
      pullbackCornerVertexOfEdges Q
        (Q.obj.δ (0 : Fin 3) σTop) (Q.obj.δ (0 : Fin 3) σBot)
        (by
          have h1 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σTop) =
              Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σTop) := by
            have := congrArg (fun f ↦ f σTop)
              (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) (le_refl 0))
            simpa using this.symm
          have h2 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σBot) =
              Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σBot) := by
            have := congrArg (fun f ↦ f σBot)
              (Q.obj.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 2)) (le_refl 0))
            simpa using this.symm
          rw [h1, h2, h]) := by
  apply (SSet.unitHomEquiv ((ihom PullbackCornerShape.{u}).obj Q.obj)).symm.injective
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (ρ_ PullbackCornerShape.{u}).inv).mp
  have hL :
      functorQCatDiagramOfVertex (K := PullbackCornerShape.{u}) Q
        (mapVertex (pullbackRestriction Q
          (canonicalFunctorQuasicategory SquareShape.{u} Q)
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q))
          (squareVertexOfTriangles Q σTop σBot h)) =
      pullbackCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h := by
    change functorQCatDiagramOfVertex (K := PullbackCornerShape.{u}) Q
      (mapVertex (functorQCatRestriction pullbackCornerInclusion.{u} Q)
        (squareVertexOfTriangles Q σTop σBot h)) = _
    rw [functorQCatDiagramOfVertex_mapVertex_restriction,
      functorQCatDiagramOfVertex_squareVertexOfTriangles]
  change functorQCatDiagramOfVertex (K := PullbackCornerShape.{u}) Q _ =
    functorQCatDiagramOfVertex (K := PullbackCornerShape.{u}) Q _
  rw [hL, functorQCatDiagramOfVertex_pullbackCornerVertexOfEdges]
  apply pullbackCornerShape_isPushout.{u}.hom_ext
  · unfold pullbackCornerDiagramOfEdges
    rw [pullbackCornerShape_isPushout.{u}.inl_desc]
    rw [pullbackCorner_left_of_squareDiagramOfTriangles]
  · unfold pullbackCornerDiagramOfEdges
    rw [pullbackCornerShape_isPushout.{u}.inr_desc]
    rw [pullbackCorner_right_of_squareDiagramOfTriangles]

/-- Exact formula for `pushoutRestriction` on a glued square vertex `squareVertexOfTriangles`. -/
theorem pushoutRestriction_squareVertexOfTriangles (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    mapVertex
        (pushoutRestriction Q
          (canonicalFunctorQuasicategory SquareShape.{u} Q)
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q))
        (squareVertexOfTriangles Q σTop σBot h) =
      pushoutCornerVertexOfEdges Q
        (Q.obj.δ (2 : Fin 3) σTop) (Q.obj.δ (2 : Fin 3) σBot)
        (by
          have h1 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σTop) =
              Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σTop) := by
            have := congrArg (fun f ↦ f σTop)
              (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) (le_refl 1))
            simpa using this
          have h2 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σBot) =
              Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σBot) := by
            have := congrArg (fun f ↦ f σBot)
              (Q.obj.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) (le_refl 1))
            simpa using this
          rw [h1, h2, h]) := by
  apply (SSet.unitHomEquiv ((ihom PushoutCornerShape.{u}).obj Q.obj)).symm.injective
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (ρ_ PushoutCornerShape.{u}).inv).mp
  have hL :
      functorQCatDiagramOfVertex (K := PushoutCornerShape.{u}) Q
        (mapVertex (pushoutRestriction Q
          (canonicalFunctorQuasicategory SquareShape.{u} Q)
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q))
          (squareVertexOfTriangles Q σTop σBot h)) =
      pushoutCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h := by
    change functorQCatDiagramOfVertex (K := PushoutCornerShape.{u}) Q
      (mapVertex (functorQCatRestriction pushoutCornerInclusion.{u} Q)
        (squareVertexOfTriangles Q σTop σBot h)) = _
    rw [functorQCatDiagramOfVertex_mapVertex_restriction,
      functorQCatDiagramOfVertex_squareVertexOfTriangles]
  change functorQCatDiagramOfVertex (K := PushoutCornerShape.{u}) Q _ =
    functorQCatDiagramOfVertex (K := PushoutCornerShape.{u}) Q _
  rw [hL, functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges]
  apply pushoutCornerShape_isPushout.{u}.hom_ext
  · unfold pushoutCornerDiagramOfEdges
    rw [pushoutCornerShape_isPushout.{u}.inl_desc]
    rw [pushoutCorner_left_of_squareDiagramOfTriangles]
  · unfold pushoutCornerDiagramOfEdges
    rw [pushoutCornerShape_isPushout.{u}.inr_desc]
    rw [pushoutCorner_right_of_squareDiagramOfTriangles]

/-- `pullbackCornerInclusion : PullbackCornerShape ⟶ SquareShape` is a monomorphism. -/
instance pullbackCornerInclusion_mono : Mono pullbackCornerInclusion.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  intro φ ψ h
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := congrArg (fun F : ComposableArrows SquareIndex.{u} m.unop.len ↦ (F.obj a).down) h
  change basePullbackCornerFunctor.obj (φ.obj a).down =
    basePullbackCornerFunctor.obj (ψ.obj a).down at ha
  rcases hφ : (φ.obj a).down with _ | pφ <;> rcases hψ : (ψ.obj a).down with _ | pψ
  · rfl
  · cases pψ <;> (rw [hφ, hψ] at ha; exact absurd ha (by decide))
  · cases pφ <;> (rw [hφ, hψ] at ha; exact absurd ha (by decide))
  · cases pφ <;> cases pψ <;> first | rfl | (rw [hφ, hψ] at ha; exact absurd ha (by decide))

/-- `pushoutCornerInclusion : PushoutCornerShape ⟶ SquareShape` is a monomorphism. -/
instance pushoutCornerInclusion_mono : Mono pushoutCornerInclusion.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  intro φ ψ h
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := congrArg (fun F : ComposableArrows SquareIndex.{u} m.unop.len ↦ (F.obj a).down) h
  change basePushoutCornerFunctor.obj (φ.obj a).down =
    basePushoutCornerFunctor.obj (ψ.obj a).down at ha
  rcases hφ : (φ.obj a).down with _ | pφ <;> rcases hψ : (ψ.obj a).down with _ | pψ
  · rfl
  · cases pψ <;> (rw [hφ, hψ] at ha; exact absurd ha (by decide))
  · cases pφ <;> (rw [hφ, hψ] at ha; exact absurd ha (by decide))
  · cases pφ <;> cases pψ <;> first | rfl | (rw [hφ, hψ] at ha; exact absurd ha (by decide))

end CornerShapeDecomposition

/-! ### Part 2: Contravariant simplicial-homotopy adjunctions on functor quasicategories -/

section SimplicialHomotopyAdjunctions

local instance qcatCornerHomCategory (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

private theorem qcatCorner_eqToHom_whiskerRight
    {A B D : SSet.QCat.{u}} {f g : A ⟶ B} (h : f = g) (R : B ⟶ D) :
    eqToHom h ▷ R = eqToHom (congrArg (fun k ↦ k ≫ R) h) := by
  subst h
  simp

private theorem qcatCorner_whiskerLeft_eqToHom
    {A B D : SSet.QCat.{u}} (L : A ⟶ B) {f g : B ⟶ D} (h : f = g) :
    L ◁ eqToHom h = eqToHom (congrArg (fun k ↦ L ≫ k) h) := by
  subst h
  simp

/-- The `1`-simplex in `(ihom A.obj).obj B.obj` representing a simplicial homotopy
`η : A.obj ⊗ Δ[1] ⟶ B.obj`. -/
private def qcatHomotopySimplex {A B : SSet.QCat.{u}}
    (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    ((ihom A.obj).obj B.obj) _⦋1⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry η)

/-- The vertex of `(ihom A.obj).obj B.obj` representing a map `f : A ⟶ B`. -/
private def qcatMapVertex {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    ((ihom A.obj).obj B.obj) _⦋0⦌ :=
  SSet.unitHomEquiv _ (MonoidalClosed.curry' f.hom)

private theorem qcatHomotopySimplex_delta_one {A B : SSet.QCat.{u}}
    (f : A ⟶ B) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom) :
    ((ihom A.obj).obj B.obj).δ 1 (qcatHomotopySimplex η) = qcatMapVertex f := by
  apply EnrichedMappingCylinder.internalHomVertexMap_injective
  exact h0

private theorem qcatHomotopySimplex_delta_zero {A B : SSet.QCat.{u}}
    (g : A ⟶ B) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom) :
    ((ihom A.obj).obj B.obj).δ 0 (qcatHomotopySimplex η) = qcatMapVertex g := by
  apply EnrichedMappingCylinder.internalHomVertexMap_injective
  exact h1

/-- The internal-Hom edge representing a simplicial homotopy `η : A.obj ⊗ Δ[1] ⟶ B.obj`. -/
private def qcatHomotopyEdge {A B : SSet.QCat.{u}}
    (f g : A ⟶ B) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom) :
    SSet.Edge (qcatMapVertex f) (qcatMapVertex g) :=
  SSet.Edge.mk (qcatHomotopySimplex η)
    (qcatHomotopySimplex_delta_one f η h0)
    (qcatHomotopySimplex_delta_zero g η h1)

/-- A simplicial homotopy `η : A.obj ⊗ Δ[1] ⟶ B.obj` from `f` to `g` determines a `2`-cell
`f ⟶ g` in `SSet.QCat`. -/
def qcatTwoCellOfHomotopy {A B : SSet.QCat.{u}}
    (f g : A ⟶ B) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj)
    (h0 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ η = f.hom)
    (h1 : (ρ_ A.obj).inv ≫ (A.obj ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ η = g.hom) :
    f ⟶ g :=
  CategoryTheory.CatEnrichedOrdinary.Hom.mk (edgeHomotopyClass (qcatHomotopyEdge f g η h0 h1))

private theorem qcatHomotopySimplex_const {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    qcatHomotopySimplex (CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom) =
      (SSet.Edge.id (qcatMapVertex f)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  rw [qcatHomotopySimplex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertex f)))
  have hσ : SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertex f)) =
      CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom := by
    have h1 : SSet.yonedaEquiv.symm (((ihom A.obj).obj B.obj).σ 0 (qcatMapVertex f)) =
        SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm (qcatMapVertex f) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv.symm (qcatMapVertex f)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1))) =
        ((ihom A.obj).obj B.obj).σ 0 (qcatMapVertex f)
      rw [SSet.yonedaEquiv_symm_app]
      rfl
    rw [h1]
    have h2 : SSet.yonedaEquiv.symm (qcatMapVertex f) =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change qcatMapVertex f =
        (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' f.hom).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      rfl
    rw [h2, ← Category.assoc]
    congr 1
  rw [hσ, MonoidalClosed.uncurry_natural_left]
  change CartesianMonoidalCategory.fst A.obj (Δ[1] : SSet.{u}) ≫ f.hom =
    (A.obj ◁ CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) ≫ (ρ_ A.obj).hom ≫ f.hom
  rw [← Category.assoc]
  congr 1

private theorem internalHomPrecomp_app_qcatHomotopySimplex
    {X A B : SSet.QCat.{u}} (L : X ⟶ A) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    (internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplex η) =
      qcatHomotopySimplex ((L.hom ▷ (Δ[1] : SSet.{u})) ≫ η) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm
      ((internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplex η)) =
      MonoidalClosed.curry η ≫ internalHomPrecomp L.hom B.obj := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [h1, qcatHomotopySimplex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_natural_left, internalHomPrecomp, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

private theorem ihomMap_app_qcatHomotopySimplex
    {A B Y : SSet.QCat.{u}} (R : B ⟶ Y) (η : A.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj) :
    ((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplex η) =
      qcatHomotopySimplex (η ≫ R.hom) := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have h1 : SSet.yonedaEquiv.symm
      (((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplex η)) =
      MonoidalClosed.curry η ≫ (ihom A.obj).map R.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [h1, qcatHomotopySimplex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]

private theorem castEndpoints_edge_eq
    {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) (e : SSet.Edge y₀ y₁) :
    (SSet.Edge.castEndpoints h₀ h₁ e).edge = e.edge := by
  subst h₀
  subst h₁
  rfl

private theorem qcat_base_eqToHom_heq
    {A B : SSet.QCat.{u}} {f g : A ⟶ B} (h : f = g) :
    HEq (CategoryTheory.CatEnrichedOrdinary.Hom.base (eqToHom h))
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertex f))) := by
  subst h
  simp only [eqToHom_refl]
  rw [CategoryTheory.CatEnrichedOrdinary.Hom.base_id]
  have hid : edgeHomotopyClass (SSet.Edge.id (qcatMapVertex f)) = 𝟙 _ := by
    dsimp only [edgeHomotopyClass]
    rw [SSet.Edge.toTruncated_id, SSet.Truncated.HomotopyCategory.homMk_id]
    rfl
  exact heq_of_eq hid.symm

/-- Left whiskering of a homotopy `2`-cell along `L` collapses to `eqToHom` when the
precomposed homotopy is constant. -/
private theorem qcatTwoCellOfHomotopy_whiskerLeft_eq_eqToHom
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
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertex (L ≫ f)))) := by
    refine (qcat_base_whiskerLeft_heq L (qcatTwoCellOfHomotopy f g η h0 h1)).trans ?_
    refine (edgeHomotopyClass_map_heq (qcatHomotopyEdge f g η h0 h1)
      (internalHomPrecomp L.hom B.obj)).trans ?_
    have hsrc : (internalHomPrecomp L.hom B.obj).app (op ⦋0⦌) (qcatMapVertex f) =
        qcatMapVertex (L ≫ f) := by
      apply EnrichedMappingCylinder.internalHomVertexMap_injective
      rfl
    have htgt : (internalHomPrecomp L.hom B.obj).app (op ⦋0⦌) (qcatMapVertex g) =
        qcatMapVertex (L ≫ f) := by
      rw [hfg]
      apply EnrichedMappingCylinder.internalHomVertexMap_injective
      rfl
    refine (edgeHomotopyClass_castEndpoints_heq hsrc.symm htgt.symm
      ((qcatHomotopyEdge f g η h0 h1).map (internalHomPrecomp L.hom B.obj))).symm.trans ?_
    have hedge : SSet.Edge.castEndpoints hsrc.symm htgt.symm
        ((qcatHomotopyEdge f g η h0 h1).map (internalHomPrecomp L.hom B.obj)) =
        SSet.Edge.id (qcatMapVertex (L ≫ f)) := by
      apply SSet.Edge.ext
      rw [castEndpoints_edge_eq]
      change (internalHomPrecomp L.hom B.obj).app (op ⦋1⦌) (qcatHomotopySimplex η) =
        (SSet.Edge.id (qcatMapVertex (L ≫ f))).edge
      rw [internalHomPrecomp_app_qcatHomotopySimplex, hconst, qcatHomotopySimplex_const]
    rw [hedge]
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  exact eq_of_heq (hheq.trans (qcat_base_eqToHom_heq hfg).symm)

/-- Right whiskering of a homotopy `2`-cell along `R` collapses to `eqToHom` when the
postcomposed homotopy is constant. -/
private theorem qcatTwoCellOfHomotopy_whiskerRight_eq_eqToHom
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
      (edgeHomotopyClass (SSet.Edge.id (qcatMapVertex (f ≫ R)))) := by
    refine (qcat_base_whiskerRight_heq (qcatTwoCellOfHomotopy f g η h0 h1) R).trans ?_
    refine (edgeHomotopyClass_map_heq (qcatHomotopyEdge f g η h0 h1)
      ((ihom A.obj).map R.hom)).trans ?_
    have hsrc : ((ihom A.obj).map R.hom).app (op ⦋0⦌) (qcatMapVertex f) =
        qcatMapVertex (f ≫ R) := by
      apply EnrichedMappingCylinder.internalHomVertexMap_injective
      rfl
    have htgt : ((ihom A.obj).map R.hom).app (op ⦋0⦌) (qcatMapVertex g) =
        qcatMapVertex (f ≫ R) := by
      rw [hfg]
      apply EnrichedMappingCylinder.internalHomVertexMap_injective
      rfl
    refine (edgeHomotopyClass_castEndpoints_heq hsrc.symm htgt.symm
      ((qcatHomotopyEdge f g η h0 h1).map ((ihom A.obj).map R.hom))).symm.trans ?_
    have hedge : SSet.Edge.castEndpoints hsrc.symm htgt.symm
        ((qcatHomotopyEdge f g η h0 h1).map ((ihom A.obj).map R.hom)) =
        SSet.Edge.id (qcatMapVertex (f ≫ R)) := by
      apply SSet.Edge.ext
      rw [castEndpoints_edge_eq]
      change ((ihom A.obj).map R.hom).app (op ⦋1⦌) (qcatHomotopySimplex η) =
        (SSet.Edge.id (qcatMapVertex (f ≫ R))).edge
      rw [ihomMap_app_qcatHomotopySimplex, hconst, qcatHomotopySimplex_const]
    rw [hedge]
  apply CategoryTheory.CatEnrichedOrdinary.Hom.ext
  exact eq_of_heq (hheq.trans (qcat_base_eqToHom_heq hfg).symm)

/-- Contravariant homotopy on `(ihom L).obj Q.obj` induced by a simplicial homotopy
`H : L ⊗ Δ[1] ⟶ L`. -/
def internalHomContravariantHomotopy {L : SSet.{u}} (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (Q : SSet.QCat.{u}) :
    ((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom L).obj Q.obj :=
  MonoidalClosed.curry
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
        (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
          CartesianMonoidalCategory.snd ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) ≫ H)
      (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
        CartesianMonoidalCategory.fst ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) ≫
      (ihom.ev L).app Q.obj)

private theorem internalHomContravariantHomotopy_at_endpoint {L : SSet.{u}}
    (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L) (Q : SSet.QCat.{u})
    (t : 𝟙_ SSet.{u} ⟶ (Δ[1] : SSet.{u})) (g : L ⟶ L)
    (hg : (ρ_ L).inv ≫ (L ◁ t) ≫ H = g) :
    (ρ_ ((ihom L).obj Q.obj)).inv ≫ (((ihom L).obj Q.obj) ◁ t) ≫
        internalHomContravariantHomotopy H Q =
      (MonoidalClosed.pre g).app Q.obj := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left]
  unfold internalHomContravariantHomotopy
  rw [MonoidalClosed.uncurry_curry]
  have hcomp :
      (L ◁ (ρ_ ((ihom L).obj Q.obj)).inv) ≫ (L ◁ ((ihom L).obj Q.obj ◁ t)) ≫
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
            (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.snd ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) ≫ H)
          (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
            CartesianMonoidalCategory.fst ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) =
      g ▷ ((ihom L).obj Q.obj) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst]
      have hmid :
          (L ◁ (ρ_ ((ihom L).obj Q.obj)).inv) ≫ (L ◁ ((ihom L).obj Q.obj ◁ t)) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
              (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
                CartesianMonoidalCategory.snd ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) =
          CartesianMonoidalCategory.fst L ((ihom L).obj Q.obj) ≫ (ρ_ L).inv ≫ (L ◁ t) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc]
      rw [← Category.assoc _ _ H, ← Category.assoc _ _ H, hmid, Category.assoc, Category.assoc, hg]
    · simp [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerRight_snd]
  rw [← Category.assoc _ _ ((ihom.ev L).app Q.obj), ← Category.assoc _ _ ((ihom.ev L).app Q.obj),
    hcomp]

private theorem internalHomContravariantHomotopy_precomp_const {K L : SSet.{u}}
    (p : L ⟶ K) (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L) (Q : SSet.QCat.{u})
    (hHp : H ≫ p = CartesianMonoidalCategory.fst L (Δ[1] : SSet.{u}) ≫ p) :
    (((MonoidalClosed.pre p).app Q.obj) ▷ (Δ[1] : SSet.{u})) ≫
        internalHomContravariantHomotopy H Q =
      CartesianMonoidalCategory.fst ((ihom K).obj Q.obj) (Δ[1] : SSet.{u}) ≫
        (MonoidalClosed.pre p).app Q.obj := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre]
  unfold internalHomContravariantHomotopy
  rw [MonoidalClosed.uncurry_curry]
  have hpre :
      (L ◁ (((MonoidalClosed.pre p).app Q.obj) ▷ (Δ[1] : SSet.{u}))) ≫
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
            (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.snd ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) ≫ H)
          (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
            CartesianMonoidalCategory.fst ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) ≫
        (ihom.ev L).app Q.obj =
      (L ◁ CartesianMonoidalCategory.fst ((ihom K).obj Q.obj) (Δ[1] : SSet.{u})) ≫
        (p ▷ ((ihom K).obj Q.obj)) ≫ (ihom.ev K).app Q.obj := by
    have hev : (L ◁ (MonoidalClosed.pre p).app Q.obj) ≫ (ihom.ev L).app Q.obj =
        (p ▷ (ihom K).obj Q.obj) ≫ (ihom.ev K).app Q.obj := by
      simp
    have hfac :
        (L ◁ (((MonoidalClosed.pre p).app Q.obj) ▷ (Δ[1] : SSet.{u}))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
              (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
                CartesianMonoidalCategory.snd ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) ≫ H)
            (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.fst ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst L (((ihom K).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
            (CartesianMonoidalCategory.snd L (((ihom K).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.snd ((ihom K).obj Q.obj) (Δ[1] : SSet.{u})) ≫ H)
          (CartesianMonoidalCategory.snd L (((ihom K).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
            CartesianMonoidalCategory.fst ((ihom K).obj Q.obj) (Δ[1] : SSet.{u})) ≫
          (L ◁ (MonoidalClosed.pre p).app Q.obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst]
        rw [← Category.assoc _ _ H]
        congr 1
      · simp [Category.assoc]
    rw [← Category.assoc, hfac, Category.assoc, hev, ← Category.assoc]
    have hfac2 :
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst L (((ihom K).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
            (CartesianMonoidalCategory.snd L (((ihom K).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.snd ((ihom K).obj Q.obj) (Δ[1] : SSet.{u})) ≫ H)
          (CartesianMonoidalCategory.snd L (((ihom K).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
            CartesianMonoidalCategory.fst ((ihom K).obj Q.obj) (Δ[1] : SSet.{u})) ≫
          (p ▷ ((ihom K).obj Q.obj)) =
        (L ◁ CartesianMonoidalCategory.fst ((ihom K).obj Q.obj) (Δ[1] : SSet.{u})) ≫
          (p ▷ ((ihom K).obj Q.obj)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
        rw [← Category.assoc _ (CartesianMonoidalCategory.fst L _),
          CartesianMonoidalCategory.lift_fst, Category.assoc, hHp,
          ← Category.assoc, CartesianMonoidalCategory.lift_fst]
        simp
      · simp [Category.assoc]
    rw [hfac2, Category.assoc]
  exact hpre

private theorem internalHomContravariantHomotopy_postcomp_const {K L : SSet.{u}}
    (i : K ⟶ L) (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L) (Q : SSet.QCat.{u})
    (hHi : (i ▷ (Δ[1] : SSet.{u})) ≫ H =
      CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) ≫ i) :
    internalHomContravariantHomotopy H Q ≫ (MonoidalClosed.pre i).app Q.obj =
      CartesianMonoidalCategory.fst ((ihom L).obj Q.obj) (Δ[1] : SSet.{u}) ≫
        (MonoidalClosed.pre i).app Q.obj := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre]
  have hev : (K ◁ internalHomContravariantHomotopy H Q) ≫
      (i ▷ (ihom L).obj Q.obj) ≫ (ihom.ev L).app Q.obj =
      (i ▷ (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u}))) ≫
        (L ◁ internalHomContravariantHomotopy H Q) ≫ (ihom.ev L).app Q.obj := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  rw [hev]
  unfold internalHomContravariantHomotopy
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    ← Category.assoc (i ▷ _), ← Category.assoc (K ◁ _)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst]
    have hl :
        (i ▷ (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u}))) ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
            (CartesianMonoidalCategory.snd L (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
              CartesianMonoidalCategory.snd ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst K (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})))
          (CartesianMonoidalCategory.snd K (((ihom L).obj Q.obj) ⊗ (Δ[1] : SSet.{u})) ≫
            CartesianMonoidalCategory.snd ((ihom L).obj Q.obj) (Δ[1] : SSet.{u})) ≫
          (i ▷ (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      · simp [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
    rw [← Category.assoc, hl, Category.assoc, hHi, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst]
    simp
  · simp [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_snd]

private theorem functorQCatRestriction_comp_strict {K L M : SSet.{u}}
    (f : K ⟶ L) (g : L ⟶ M) (Q : SSet.QCat.{u}) :
    functorQCatRestriction g Q ≫ functorQCatRestriction f Q =
      functorQCatRestriction (f ≫ g) Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (MonoidalClosed.pre g).app Q.obj ≫ (MonoidalClosed.pre f).app Q.obj =
    (MonoidalClosed.pre (f ≫ g)).app Q.obj
  apply MonoidalClosed.uncurry_injective
  simp [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]

private theorem functorQCatRestriction_id_strict (K : SSet.{u}) (Q : SSet.QCat.{u}) :
    functorQCatRestriction (𝟙 K) Q =
      𝟙 (functorQCat K Q (canonicalFunctorQuasicategory K Q)) := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change (MonoidalClosed.pre (𝟙 K)).app Q.obj = 𝟙 ((ihom K).obj Q.obj)
  apply MonoidalClosed.uncurry_injective
  simp

/-- General contravariant homotopy-retraction adjunction (`p* ⊣ i*`): given a retraction
`i ≫ p = 𝟙 K` and a simplicial homotopy `H : L ⊗ Δ[1] ⟶ L` from `p ≫ i` to `𝟙 L` fixing `i`
and projecting trivially under `p`, `functorQCatRestriction p Q` is left adjoint to
`functorQCatRestriction i Q` in `SSet.QCat`. -/
def functorQCatRestriction_adj_of_initialHomotopy {K L : SSet.{u}}
    (i : K ⟶ L) (p : L ⟶ K) (hip : i ≫ p = 𝟙 K)
    (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (h0 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ H = p ≫ i)
    (h1 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ H = 𝟙 L)
    (hHi : (i ▷ (Δ[1] : SSet.{u})) ≫ H =
      CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) ≫ i)
    (hHp : H ≫ p = CartesianMonoidalCategory.fst L (Δ[1] : SSet.{u}) ≫ p)
    (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction (functorQCatRestriction p Q) (functorQCatRestriction i Q) := by
  let F := functorQCatRestriction p Q
  let G := functorQCatRestriction i Q
  have hFG : F ≫ G = 𝟙 (functorQCat K Q (canonicalFunctorQuasicategory K Q)) := by
    dsimp only [F, G]
    rw [functorQCatRestriction_comp_strict, hip, functorQCatRestriction_id_strict]
  have hGF : (G ≫ F).hom = (MonoidalClosed.pre (p ≫ i)).app Q.obj := by
    dsimp only [F, G]
    exact congrArg (fun k : functorQCat L Q _ ⟶ functorQCat L Q _ ↦ k.hom)
      (functorQCatRestriction_comp_strict p i Q)
  have h0' : (ρ_ (functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj).inv ≫
      ((functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj ◁
        EnrichedMappingCylinder.standardIntervalZero) ≫
      internalHomContravariantHomotopy H Q = (G ≫ F).hom := by
    rw [hGF]
    exact internalHomContravariantHomotopy_at_endpoint H Q _ (p ≫ i) h0
  have h1' : (ρ_ (functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj).inv ≫
      ((functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj ◁
        EnrichedMappingCylinder.standardIntervalOne) ≫
      internalHomContravariantHomotopy H Q =
      (𝟙 ((ihom L).obj Q.obj)) := by
    change (ρ_ ((ihom L).obj Q.obj)).inv ≫
      (((ihom L).obj Q.obj) ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
      internalHomContravariantHomotopy H Q = 𝟙 ((ihom L).obj Q.obj)
    rw [internalHomContravariantHomotopy_at_endpoint H Q _ (𝟙 L) h1]
    exact congrArg (fun k : functorQCat L Q _ ⟶ functorQCat L Q _ ↦ k.hom)
      (functorQCatRestriction_id_strict L Q)
  let ε : G ≫ F ⟶ 𝟙 (functorQCat L Q (canonicalFunctorQuasicategory L Q)) :=
    qcatTwoCellOfHomotopy (G ≫ F) (𝟙 _) (internalHomContravariantHomotopy H Q) h0' h1'
  refine
    { unit := eqToHom hFG.symm
      counit := ε
      left_triangle := ?_
      right_triangle := ?_ }
  · have hF_eq : F ≫ (G ≫ F) = F ≫ 𝟙 _ := by
      rw [← Category.assoc, hFG, Category.id_comp, Category.comp_id]
    have hWL : F ◁ ε = eqToHom hF_eq := by
      refine qcatTwoCellOfHomotopy_whiskerLeft_eq_eqToHom F _ h0' h1' hF_eq ?_
      have hFgf : (F ≫ (G ≫ F)).hom = F.hom := by
        rw [hF_eq, Category.comp_id]
      rw [hFgf]
      exact internalHomContravariantHomotopy_precomp_const p H Q hHp
    dsimp only [Bicategory.leftZigzag]
    rw [bicategoricalComp, qcatCorner_eqToHom_whiskerRight, hWL]
    have hbic : (BicategoricalCoherence.iso (f := (F ≫ G) ≫ F) (g := F ≫ G ≫ F)).hom =
        eqToHom (Category.assoc F G F) := by
      change (α_ F G F).hom = eqToHom (Category.assoc F G F)
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F G F)
    rw [hbic]
    simp only [eqToHom_trans,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv]
  · have hG_eq : (G ≫ F) ≫ G = 𝟙 _ ≫ G := by
      rw [Category.assoc, hFG, Category.comp_id, Category.id_comp]
    have hWR : ε ▷ G = eqToHom hG_eq := by
      refine qcatTwoCellOfHomotopy_whiskerRight_eq_eqToHom G _ h0' h1' hG_eq ?_
      have hGgf : ((G ≫ F) ≫ G).hom = G.hom := by
        rw [hG_eq, Category.id_comp]
      rw [hGgf]
      exact internalHomContravariantHomotopy_postcomp_const i H Q hHi
    dsimp only [Bicategory.rightZigzag]
    rw [bicategoricalComp, qcatCorner_whiskerLeft_eqToHom, hWR]
    have hbic : (BicategoricalCoherence.iso (f := G ≫ F ≫ G) (g := (G ≫ F) ≫ G)).hom =
        eqToHom (Category.assoc G F G).symm := by
      change (α_ G F G).inv = eqToHom (Category.assoc G F G).symm
      exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G F G)
    rw [hbic]
    simp only [eqToHom_trans,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv]

/-- Dual contravariant homotopy-retraction adjunction (`i* ⊣ p*`): given a retraction
`i ≫ p = 𝟙 K` and a simplicial homotopy `H : L ⊗ Δ[1] ⟶ L` from `𝟙 L` to `p ≫ i` fixing `i`
and projecting trivially under `p`, `functorQCatRestriction i Q` is left adjoint to
`functorQCatRestriction p Q` in `SSet.QCat`. -/
def functorQCatRestriction_adj_of_terminalHomotopy {K L : SSet.{u}}
    (i : K ⟶ L) (p : L ⟶ K) (hip : i ≫ p = 𝟙 K)
    (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (h0 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ H = 𝟙 L)
    (h1 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ H = p ≫ i)
    (hHi : (i ▷ (Δ[1] : SSet.{u})) ≫ H =
      CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u}) ≫ i)
    (hHp : H ≫ p = CartesianMonoidalCategory.fst L (Δ[1] : SSet.{u}) ≫ p)
    (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction (functorQCatRestriction i Q) (functorQCatRestriction p Q) := by
  let F := functorQCatRestriction i Q
  let G := functorQCatRestriction p Q
  have hGF : G ≫ F = 𝟙 (functorQCat K Q (canonicalFunctorQuasicategory K Q)) := by
    dsimp only [F, G]
    rw [functorQCatRestriction_comp_strict, hip, functorQCatRestriction_id_strict]
  have hFG : (F ≫ G).hom = (MonoidalClosed.pre (p ≫ i)).app Q.obj := by
    dsimp only [F, G]
    exact congrArg (fun k : functorQCat L Q _ ⟶ functorQCat L Q _ ↦ k.hom)
      (functorQCatRestriction_comp_strict p i Q)
  have h0' : (ρ_ (functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj).inv ≫
      ((functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj ◁
        EnrichedMappingCylinder.standardIntervalZero) ≫
      internalHomContravariantHomotopy H Q =
      (𝟙 ((ihom L).obj Q.obj)) := by
    change (ρ_ ((ihom L).obj Q.obj)).inv ≫
      (((ihom L).obj Q.obj) ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
      internalHomContravariantHomotopy H Q = 𝟙 ((ihom L).obj Q.obj)
    rw [internalHomContravariantHomotopy_at_endpoint H Q _ (𝟙 L) h0]
    exact congrArg (fun k : functorQCat L Q _ ⟶ functorQCat L Q _ ↦ k.hom)
      (functorQCatRestriction_id_strict L Q)
  have h1' : (ρ_ (functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj).inv ≫
      ((functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj ◁
        EnrichedMappingCylinder.standardIntervalOne) ≫
      internalHomContravariantHomotopy H Q = (F ≫ G).hom := by
    rw [hFG]
    exact internalHomContravariantHomotopy_at_endpoint H Q _ (p ≫ i) h1
  let η : 𝟙 (functorQCat L Q (canonicalFunctorQuasicategory L Q)) ⟶ F ≫ G :=
    qcatTwoCellOfHomotopy (𝟙 _) (F ≫ G) (internalHomContravariantHomotopy H Q) h0' h1'
  refine
    { unit := η
      counit := eqToHom hGF
      left_triangle := ?_
      right_triangle := ?_ }
  · have hF_eq : 𝟙 _ ≫ F = (F ≫ G) ≫ F := by
      rw [Category.assoc, hGF, Category.comp_id, Category.id_comp]
    have hWR : η ▷ F = eqToHom hF_eq := by
      refine qcatTwoCellOfHomotopy_whiskerRight_eq_eqToHom F _ h0' h1' hF_eq ?_
      change internalHomContravariantHomotopy H Q ≫ F.hom =
        CartesianMonoidalCategory.fst ((ihom L).obj Q.obj) (Δ[1] : SSet.{u}) ≫
          (𝟙 ((ihom L).obj Q.obj) ≫ F.hom)
      rw [Category.id_comp]
      exact internalHomContravariantHomotopy_postcomp_const i H Q hHi
    dsimp only [Bicategory.leftZigzag]
    rw [bicategoricalComp, hWR, qcatCorner_whiskerLeft_eqToHom]
    have hbic : (BicategoricalCoherence.iso (f := (F ≫ G) ≫ F) (g := F ≫ G ≫ F)).hom =
        eqToHom (Category.assoc F G F) := by
      change (α_ F G F).hom = eqToHom (Category.assoc F G F)
      exact congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F G F)
    rw [hbic]
    simp only [eqToHom_trans,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv]
  · have hG_eq : G ≫ 𝟙 _ = G ≫ (F ≫ G) := by
      rw [← Category.assoc, hGF, Category.id_comp, Category.comp_id]
    have hWL : G ◁ η = eqToHom hG_eq := by
      refine qcatTwoCellOfHomotopy_whiskerLeft_eq_eqToHom G _ h0' h1' hG_eq ?_
      have hGid : (G ≫ 𝟙 _).hom = G.hom := by rw [Category.comp_id]
      rw [hGid]
      exact internalHomContravariantHomotopy_precomp_const p H Q hHp
    dsimp only [Bicategory.rightZigzag]
    rw [bicategoricalComp, hWL, qcatCorner_eqToHom_whiskerRight]
    have hbic : (BicategoricalCoherence.iso (f := G ≫ F ≫ G) (g := (G ≫ F) ≫ G)).hom =
        eqToHom (Category.assoc G F G).symm := by
      change (α_ G F G).inv = eqToHom (Category.assoc G F G).symm
      exact congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G F G)
    rw [hbic]
    simp only [eqToHom_trans,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv]

/-- The functor quasicategory from the unit simplicial set `𝟙_ SSet` is isomorphic to `Q`. -/
def functorQCatUnitIso (Q : SSet.QCat.{u}) :
    functorQCat (𝟙_ SSet.{u}) Q (canonicalFunctorQuasicategory (𝟙_ SSet.{u}) Q) ≅ Q where
  hom := ObjectProperty.homMk
    ((MonoidalCategory.leftUnitor ((ihom (𝟙_ SSet.{u})).obj Q.obj)).inv ≫
      (ihom.ev (𝟙_ SSet.{u})).app Q.obj)
  inv := constantDiagram (𝟙_ SSet.{u}) Q (canonicalFunctorQuasicategory (𝟙_ SSet.{u}) Q)
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    change ((𝟙_ SSet.{u}) ◁ ((MonoidalCategory.leftUnitor _).inv ≫
        (ihom.ev (𝟙_ SSet.{u})).app Q.obj)) ≫
        ((𝟙_ SSet.{u}) ◁ MonoidalClosed.curry (CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) Q.obj)) ≫
        (ihom.ev (𝟙_ SSet.{u})).app Q.obj = (ihom.ev (𝟙_ SSet.{u})).app Q.obj
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    change ((𝟙_ SSet.{u}) ◁ ((MonoidalCategory.leftUnitor _).inv ≫
        (ihom.ev (𝟙_ SSet.{u})).app Q.obj)) ≫
        (MonoidalCategory.leftUnitor Q.obj).hom = _
    rw [MonoidalCategory.leftUnitor_naturality, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change MonoidalClosed.curry (CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) Q.obj) ≫
        (MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app Q.obj = 𝟙 Q.obj
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    change (MonoidalCategory.leftUnitor Q.obj).inv ≫ (MonoidalCategory.leftUnitor Q.obj).hom = _
    exact Iso.inv_hom_id _

/-- `constantDiagram L Q` factors as `(functorQCatUnitIso Q).inv ≫ functorQCatRestriction (toUnit L) Q`. -/
theorem constantDiagram_eq_unitIso_comp_restriction (L : SSet.{u}) (Q : SSet.QCat.{u}) :
    constantDiagram L Q (canonicalFunctorQuasicategory L Q) =
      (functorQCatUnitIso Q).inv ≫
        functorQCatRestriction (CartesianMonoidalCategory.toUnit L) Q := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.snd L Q.obj)) =
    MonoidalClosed.uncurry
      (MonoidalClosed.curry (CartesianMonoidalCategory.snd (𝟙_ SSet.{u}) Q.obj) ≫
        (MonoidalClosed.pre (CartesianMonoidalCategory.toUnit L)).app Q.obj)
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, ← Category.assoc,
    MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.whiskerRight_snd]

/-- `constantDiagram` commutes strictly with `functorQCatRestriction`. -/
theorem constantDiagram_comp_restriction {K L : SSet.{u}} (f : K ⟶ L) (Q : SSet.QCat.{u}) :
    constantDiagram L Q (canonicalFunctorQuasicategory L Q) ≫ functorQCatRestriction f Q =
      constantDiagram K Q (canonicalFunctorQuasicategory K Q) := by
  rw [constantDiagram_eq_unitIso_comp_restriction,
    constantDiagram_eq_unitIso_comp_restriction,
    Category.assoc, functorQCatRestriction_comp_strict]
  congr 2

/-- Any simplicial set `L` with an initial vertex `i : 𝟙_ SSet ⟶ L` (admitting a homotopy
`H` from `toUnit L ≫ i` to `𝟙 L` fixing `i`) has `L`-shaped limits in every
quasicategory `Q`, computed by evaluation at `i`. -/
def constantDiagram_adj_eval_of_initialHomotopy {L : SSet.{u}}
    (i : (𝟙_ SSet.{u}) ⟶ L)
    (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (h0 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ H =
      CartesianMonoidalCategory.toUnit L ≫ i)
    (h1 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ H = 𝟙 L)
    (hHi : (i ▷ (Δ[1] : SSet.{u})) ≫ H =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫ i)
    (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction
      (constantDiagram L Q (canonicalFunctorQuasicategory L Q))
      (functorQCatRestriction i Q ≫ (functorQCatUnitIso Q).hom) := by
  have hBase := functorQCatRestriction_adj_of_initialHomotopy i (CartesianMonoidalCategory.toUnit L)
    (CartesianMonoidalCategory.toUnit_unique _ _) H h0 h1 hHi
    (CartesianMonoidalCategory.toUnit_unique _ _) Q
  have hIsoAdj := bicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (functorQCatUnitIso Q).symm)
  have hComp := hIsoAdj.comp hBase
  exact hComp.ofIsoLeft (eqToIso (constantDiagram_eq_unitIso_comp_restriction L Q))

/-- Dual: any simplicial set `L` with a terminal vertex `i : 𝟙_ SSet ⟶ L` (admitting a
homotopy `H` from `𝟙 L` to `toUnit L ≫ i` fixing `i`) has `L`-shaped colimits in
every quasicategory `Q`, computed by evaluation at `i`. -/
def eval_adj_constantDiagram_of_terminalHomotopy {L : SSet.{u}}
    (i : (𝟙_ SSet.{u}) ⟶ L)
    (H : L ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (h0 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalZero) ≫ H = 𝟙 L)
    (h1 : (ρ_ L).inv ≫ (L ◁ EnrichedMappingCylinder.standardIntervalOne) ≫ H =
      CartesianMonoidalCategory.toUnit L ≫ i)
    (hHi : (i ▷ (Δ[1] : SSet.{u})) ≫ H =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫ i)
    (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction
      (functorQCatRestriction i Q ≫ (functorQCatUnitIso Q).hom)
      (constantDiagram L Q (canonicalFunctorQuasicategory L Q)) := by
  have hBase := functorQCatRestriction_adj_of_terminalHomotopy i (CartesianMonoidalCategory.toUnit L)
    (CartesianMonoidalCategory.toUnit_unique _ _) H h0 h1 hHi
    (CartesianMonoidalCategory.toUnit_unique _ _) Q
  have hIsoAdj := bicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (functorQCatUnitIso Q))
  have hComp := hBase.comp hIsoAdj
  exact hComp.ofIsoRight (eqToIso (constantDiagram_eq_unitIso_comp_restriction L Q))

/-! ### Part 2b: Thin-nerve initial/terminal contractions, square evaluation, and corner limits -/

/-- Constant vertex map `𝟙_ SSet ⟶ nerve C` picking an object `c : C`. -/
private def thinNerveVertex {C : Type u} [Category.{0} C] (c : C) :
    (𝟙_ SSet.{u}) ⟶ CategoryTheory.nerve C where
  app m := ↾fun _ ↦ (CategoryTheory.Functor.const (Fin (m.unop.len + 1))).obj c
  naturality _ _ _ := by
    ext _
    rfl

/-- Contracting homotopy `(nerve C) ⊗ Δ[1] ⟶ nerve C` from a thin category's initial object `c₀`
to `𝟙 (nerve C)`. -/
private def thinNerveInitialHomotopy {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₀ : C) (toObj : ∀ x : C, c₀ ⟶ x) :
    CategoryTheory.nerve C ⊗ (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve C where
  app m := ↾fun p ↦
    { obj := fun a ↦
        if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then c₀ else p.1.obj a
      map := fun {a b} hab ↦ by
        have hle : a ≤ b := leOfHom hab
        have hmono := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle
        split_ifs with ha hb hb
        · exact 𝟙 c₀
        · exact toObj (p.1.obj b)
        · exfalso
          have ha1 : (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1 := by
            apply Fin.ext
            have hlt := ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).isLt
            have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≠ 0 :=
              fun hv ↦ ha (Fin.ext hv)
            change _ < 2 at hlt
            change _ = 1
            omega
          simp [ha1, hb] at hmono
        · exact p.1.map hab
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality m₁ m₂ θ := by
    ext p a
    rfl

private theorem thinNerveInitialHomotopy_zero {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₀ : C) (toObj : ∀ x : C, c₀ ⟶ x) :
    (ρ_ (CategoryTheory.nerve C)).inv ≫
        (CategoryTheory.nerve C ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
        thinNerveInitialHomotopy c₀ toObj =
      CartesianMonoidalCategory.toUnit (CategoryTheory.nerve C) ≫ thinNerveVertex c₀ := by
  ext m φ a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0
    then c₀ else φ.obj a) = c₀
  have hz : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0 := by
    rfl
  rw [hz]
  rfl

private theorem thinNerveInitialHomotopy_one {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₀ : C) (toObj : ∀ x : C, c₀ ⟶ x) :
    (ρ_ (CategoryTheory.nerve C)).inv ≫
        (CategoryTheory.nerve C ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
        thinNerveInitialHomotopy c₀ toObj =
      𝟙 (CategoryTheory.nerve C) := by
  ext m φ a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 0
    then c₀ else φ.obj a) = φ.obj a
  have ho : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 1 := by
    rfl
  rw [ho]
  rfl

private theorem thinNerveInitialHomotopy_vertex {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₀ : C) (toObj : ∀ x : C, c₀ ⟶ x) :
    (thinNerveVertex c₀ ▷ (Δ[1] : SSet.{u})) ≫ thinNerveInitialHomotopy c₀ toObj =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫ thinNerveVertex c₀ := by
  ext m p a
  change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then c₀ else c₀) = c₀
  simp

/-- Contracting homotopy `(nerve C) ⊗ Δ[1] ⟶ nerve C` from `𝟙 (nerve C)` to a thin category's
terminal object `c₁`. -/
private def thinNerveTerminalHomotopy {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₁ : C) (fromObj : ∀ x : C, x ⟶ c₁) :
    CategoryTheory.nerve C ⊗ (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve C where
  app m := ↾fun p ↦
    { obj := fun a ↦
        if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then p.1.obj a else c₁
      map := fun {a b} hab ↦ by
        have hle : a ≤ b := leOfHom hab
        have hmono := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle
        split_ifs with ha hb hb
        · exact p.1.map hab
        · exact fromObj (p.1.obj a)
        · exfalso
          have ha1 : (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1 := by
            apply Fin.ext
            have hlt := ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).isLt
            have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≠ 0 :=
              fun hv ↦ ha (Fin.ext hv)
            change _ < 2 at hlt
            change _ = 1
            omega
          simp [ha1, hb] at hmono
        · exact 𝟙 c₁
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality m₁ m₂ θ := by
    ext p a
    rfl

private theorem thinNerveTerminalHomotopy_zero {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₁ : C) (fromObj : ∀ x : C, x ⟶ c₁) :
    (ρ_ (CategoryTheory.nerve C)).inv ≫
        (CategoryTheory.nerve C ◁ EnrichedMappingCylinder.standardIntervalZero) ≫
        thinNerveTerminalHomotopy c₁ fromObj =
      𝟙 (CategoryTheory.nerve C) := by
  ext m φ a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0
    then φ.obj a else c₁) = φ.obj a
  have hz : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalZero.{u}).app m PUnit.unit)).toOrderHom a = 0 := by
    rfl
  rw [hz]
  rfl

private theorem thinNerveTerminalHomotopy_one {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₁ : C) (fromObj : ∀ x : C, x ⟶ c₁) :
    (ρ_ (CategoryTheory.nerve C)).inv ≫
        (CategoryTheory.nerve C ◁ EnrichedMappingCylinder.standardIntervalOne) ≫
        thinNerveTerminalHomotopy c₁ fromObj =
      CartesianMonoidalCategory.toUnit (CategoryTheory.nerve C) ≫ thinNerveVertex c₁ := by
  ext m φ a
  change (if (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 0
    then φ.obj a else c₁) = c₁
  have ho : (SSet.stdSimplex.objEquiv
      ((EnrichedMappingCylinder.standardIntervalOne.{u}).app m PUnit.unit)).toOrderHom a = 1 := by
    rfl
  rw [ho]
  rfl

private theorem thinNerveTerminalHomotopy_vertex {C : Type u} [Category.{0} C]
    [∀ x y : C, Subsingleton (x ⟶ y)] (c₁ : C) (fromObj : ∀ x : C, x ⟶ c₁) :
    (thinNerveVertex c₁ ▷ (Δ[1] : SSet.{u})) ≫ thinNerveTerminalHomotopy c₁ fromObj =
      CartesianMonoidalCategory.fst (𝟙_ SSet.{u}) (Δ[1] : SSet.{u}) ≫ thinNerveVertex c₁ := by
  ext m p a
  change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 0 then c₁ else c₁) = c₁
  simp

local instance baseSquareIndexCategoryAdj : Category.{0} BaseSquareIndex :=
  Preorder.smallCategory BaseSquareIndex

local instance squareIndexCategoryAdj : Category.{0} SquareIndex.{u} :=
  CategoryTheory.uliftCategory BaseSquareIndex

local instance pullbackCornerIndexCategoryAdj : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance pushoutCornerIndexCategoryAdj : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

private instance squareIndex_hom_subsingleton (x y : SquareIndex.{u}) :
    Subsingleton (x ⟶ y) := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  exact inferInstanceAs (Subsingleton (ULift (PLift (x ≤ y))))

private instance pullbackCornerIndex_hom_subsingleton_adj (x y : PullbackCornerIndex.{u}) :
    Subsingleton (x ⟶ y) := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  constructor
  intro (f : WalkingCospan.Hom x y) (g : WalkingCospan.Hom x y)
  cases f <;> cases g <;> rfl

private instance pushoutCornerIndex_hom_subsingleton_adj (x y : PushoutCornerIndex.{u}) :
    Subsingleton (x ⟶ y) := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  constructor
  intro (f : WalkingSpan.Hom x y) (g : WalkingSpan.Hom x y)
  cases f <;> cases g <;> rfl

/-- Evaluation of a square diagram at its initial vertex `(0, 0)`. -/
def squareEval00 (Q : SSet.QCat.{u}) :
    functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q) ⟶ Q :=
  functorQCatRestriction (thinNerveVertex (ULift.up.{u} ((0 : Fin 2), (0 : Fin 2)))) Q ≫
    (functorQCatUnitIso Q).hom

/-- Evaluation of a square diagram at its terminal vertex `(1, 1)`. -/
def squareEval11 (Q : SSet.QCat.{u}) :
    functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q) ⟶ Q :=
  functorQCatRestriction (thinNerveVertex (ULift.up.{u} ((1 : Fin 2), (1 : Fin 2)))) Q ≫
    (functorQCatUnitIso Q).hom

/-- Canonical adjunction `const_□ ⊣ ev_{(0,0)}` for every quasicategory `Q`. -/
def constantDiagramSquare_adj_eval00 (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction
      (constantDiagram SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q))
      (squareEval00 Q) :=
  constantDiagram_adj_eval_of_initialHomotopy
    (thinNerveVertex (ULift.up.{u} ((0 : Fin 2), (0 : Fin 2))))
    (thinNerveInitialHomotopy (ULift.up.{u} ((0 : Fin 2), (0 : Fin 2)))
      (fun x ↦ ULift.up (PLift.up ⟨Fin.zero_le x.down.1, Fin.zero_le x.down.2⟩)))
    (thinNerveInitialHomotopy_zero _ _)
    (thinNerveInitialHomotopy_one _ _)
    (thinNerveInitialHomotopy_vertex _ _)
    Q

/-- Canonical adjunction `ev_{(1,1)} ⊣ const_□` for every quasicategory `Q`. -/
def eval11_adj_constantDiagramSquare (Q : SSet.QCat.{u}) :
    Bicategory.Adjunction
      (squareEval11 Q)
      (constantDiagram SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)) :=
  eval_adj_constantDiagram_of_terminalHomotopy
    (thinNerveVertex (ULift.up.{u} ((1 : Fin 2), (1 : Fin 2))))
    (thinNerveTerminalHomotopy (ULift.up.{u} ((1 : Fin 2), (1 : Fin 2)))
      (fun x ↦ ULift.up (PLift.up ⟨Fin.le_last x.down.1, Fin.le_last x.down.2⟩)))
    (thinNerveTerminalHomotopy_zero _ _)
    (thinNerveTerminalHomotopy_one _ _)
    (thinNerveTerminalHomotopy_vertex _ _)
    Q

/-- Every quasicategory has `SquareShape`-shaped limits (computed by evaluation at `(0, 0)`). -/
theorem squareShape_hasLimits (Q : SSet.QCat.{u}) :
    HasLimitsOfShape SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q) :=
  Bicategory.IsLeftAdjoint.mk (constantDiagramSquare_adj_eval00 Q)

/-- Every quasicategory has `SquareShape`-shaped colimits (computed by evaluation at `(1, 1)`). -/
theorem squareShape_hasColimits (Q : SSet.QCat.{u}) :
    HasColimitsOfShape SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q) :=
  Bicategory.IsRightAdjoint.mk (eval11_adj_constantDiagramSquare Q)

/-- Every quasicategory has `PushoutCornerShape`-shaped limits (computed by evaluation at `zero`). -/
theorem pushoutCornerShape_hasLimits (Q : SSet.QCat.{u}) :
    HasLimitsOfShape PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) :=
  Bicategory.IsLeftAdjoint.mk <|
    constantDiagram_adj_eval_of_initialHomotopy
      (thinNerveVertex (ULift.up.{u} WalkingSpan.zero))
      (thinNerveInitialHomotopy (ULift.up.{u} WalkingSpan.zero)
        (fun x ↦ by
          rcases x with ⟨x⟩
          cases x with
          | none => exact 𝟙 _
          | some p =>
            cases p with
            | left => exact WalkingSpan.Hom.fst
            | right => exact WalkingSpan.Hom.snd))
      (thinNerveInitialHomotopy_zero _ _)
      (thinNerveInitialHomotopy_one _ _)
      (thinNerveInitialHomotopy_vertex _ _)
      Q

/-- Every quasicategory has `PullbackCornerShape`-shaped colimits (computed by evaluation at `one`). -/
theorem pullbackCornerShape_hasColimits (Q : SSet.QCat.{u}) :
    HasColimitsOfShape PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q) :=
  Bicategory.IsRightAdjoint.mk <|
    eval_adj_constantDiagram_of_terminalHomotopy
      (thinNerveVertex (ULift.up.{u} WalkingCospan.one))
      (thinNerveTerminalHomotopy (ULift.up.{u} WalkingCospan.one)
        (fun x ↦ by
          rcases x with ⟨x⟩
          cases x with
          | none => exact 𝟙 _
          | some p =>
            cases p with
            | left => exact WalkingCospan.Hom.inl
            | right => exact WalkingCospan.Hom.inr))
      (thinNerveTerminalHomotopy_zero _ _)
      (thinNerveTerminalHomotopy_one _ _)
      (thinNerveTerminalHomotopy_vertex _ _)
      Q

/-- Any `StableCornerExtensionData Q` immediately produces a pullback-limit adjunction
`const_{PullbackCorner} ⊣ pullbackExtension ≫ squareEval00`. -/
def StableCornerExtensionData.pullbackLimitAdjunction {Q : SSet.QCat.{u}}
    (h : StableCornerExtensionData Q) :
    Bicategory.Adjunction
      (constantDiagram PullbackCornerShape.{u} Q
        (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q))
      (h.pullbackExtension ≫ squareEval00 Q) := by
  have hComp := (constantDiagramSquare_adj_eval00 Q).comp h.pullbackAdjunction
  have heq : constantDiagram PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q) =
      constantDiagram SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q) ≫
        pullbackRestriction Q (canonicalFunctorQuasicategory SquareShape.{u} Q)
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q) :=
    (constantDiagram_comp_restriction pullbackCornerInclusion.{u} Q).symm
  exact hComp.ofIsoLeft (eqToIso heq)

/-- Any `StableCornerExtensionData Q` immediately produces a pushout-colimit adjunction
`pushoutExtension ≫ squareEval11 ⊣ const_{PushoutCorner}`. -/
def StableCornerExtensionData.pushoutColimitAdjunction {Q : SSet.QCat.{u}}
    (h : StableCornerExtensionData Q) :
    Bicategory.Adjunction
      (h.pushoutExtension ≫ squareEval11 Q)
      (constantDiagram PushoutCornerShape.{u} Q
        (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q)) := by
  have hComp := h.pushoutAdjunction.comp (eval11_adj_constantDiagramSquare Q)
  have heq : constantDiagram PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) =
      constantDiagram SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q) ≫
        pushoutRestriction Q (canonicalFunctorQuasicategory SquareShape.{u} Q)
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) :=
    (constantDiagram_comp_restriction pushoutCornerInclusion.{u} Q).symm
  exact hComp.ofIsoRight (eqToIso heq)

/-- Pullbacks exist in any quasicategory equipped with `StableCornerExtensionData Q`. -/
theorem StableCornerExtensionData.hasPullbacks {Q : SSet.QCat.{u}}
    (h : StableCornerExtensionData Q) :
    HasLimitsOfShape PullbackCornerShape.{u} Q
      (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q) :=
  Bicategory.IsLeftAdjoint.mk h.pullbackLimitAdjunction

/-- Pushouts exist in any quasicategory equipped with `StableCornerExtensionData Q`. -/
theorem StableCornerExtensionData.hasPushouts {Q : SSet.QCat.{u}}
    (h : StableCornerExtensionData Q) :
    HasColimitsOfShape PushoutCornerShape.{u} Q
      (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q) :=
  Bicategory.IsRightAdjoint.mk h.pushoutColimitAdjunction

/-- The functor quasicategory from the empty simplicial set `⊥_ SSet` is isomorphic to
`terminalQCat`. -/
def emptyFunctorQCatIsoTerminal (Q : SSet.QCat.{u}) :
    functorQCat (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q) ≅
      terminalQCat.{u} := by
  have hTerm : IsTerminal ((ihom (⊥_ SSet.{u})).obj Q.obj) := by
    refine IsTerminal.ofUniqueHom
      (fun X ↦ MonoidalClosed.curry (CartesianMonoidalCategory.fst (⊥_ SSet.{u}) X ≫
        initial.to Q.obj))
      (fun X f ↦ ?_)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    ext m p
    exact ((initial.to ((Functor.const SimplexCategoryᵒᵖ).obj (PEmpty : Type u))).app m p.1).elim
  refine
    { hom := toTerminalQCat _
      inv := ObjectProperty.homMk (hTerm.from terminalQCat.{u}.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact hTerm.hom_ext _ _
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact terminalIsTerminal.hom_ext _ _ }

/-- A pointed quasicategory has an empty-shape limit adjunction (computed by `zeroObject`). -/
def PointedStructure.emptyLimitAdjunction {Q : SSet.QCat.{u}} (h : PointedStructure Q) :
    Bicategory.Adjunction
      (constantDiagram (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q))
      ((emptyFunctorQCatIsoTerminal Q).hom ≫ h.zeroObject) := by
  have hIsoAdj := bicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (emptyFunctorQCatIsoTerminal Q).symm)
  have hComp := h.terminalAdjunction.comp hIsoAdj
  have heq : constantDiagram (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q) =
      toTerminalQCat Q ≫ (emptyFunctorQCatIsoTerminal Q).inv := by
    apply (cancel_mono (emptyFunctorQCatIsoTerminal Q).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact terminalIsTerminal.hom_ext _ _
  exact hComp.ofIsoLeft (eqToIso heq)

/-- A pointed quasicategory has an empty-shape colimit adjunction (computed by `zeroObject`). -/
def PointedStructure.emptyColimitAdjunction {Q : SSet.QCat.{u}} (h : PointedStructure Q) :
    Bicategory.Adjunction
      ((emptyFunctorQCatIsoTerminal Q).hom ≫ h.zeroObject)
      (constantDiagram (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q)) := by
  have hIsoAdj := bicategoricalEquivalenceAdjunction
    (bicategoricalEquivalenceOfIso (emptyFunctorQCatIsoTerminal Q))
  have hComp := hIsoAdj.comp h.initialAdjunction
  have heq : constantDiagram (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q) =
      toTerminalQCat Q ≫ (emptyFunctorQCatIsoTerminal Q).inv := by
    apply (cancel_mono (emptyFunctorQCatIsoTerminal Q).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact terminalIsTerminal.hom_ext _ _
  exact hComp.ofIsoRight (eqToIso heq)

/-- Every pointed quasicategory has empty-shape limits (terminal object). -/
theorem PointedStructure.hasEmptyLimits {Q : SSet.QCat.{u}} (h : PointedStructure Q) :
    HasLimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q) :=
  Bicategory.IsLeftAdjoint.mk h.emptyLimitAdjunction

/-- Every pointed quasicategory has empty-shape colimits (initial object). -/
theorem PointedStructure.hasEmptyColimits {Q : SSet.QCat.{u}} (h : PointedStructure Q) :
    HasColimitsOfShape (⊥_ SSet.{u}) Q (canonicalFunctorQuasicategory (⊥_ SSet.{u}) Q) :=
  Bicategory.IsRightAdjoint.mk h.emptyColimitAdjunction

end SimplicialHomotopyAdjunctions

/-!
## Part 3: Corrected DG-quotient corner-extension specializations and strict functoriality
-/

namespace MetrizableBoundedComplexes
namespace DrinfeldWord

open CoherentNerveHomotopyInverse

local instance complexCategory_hasBinaryBiproducts_cornerExt :
    Limits.HasBinaryBiproducts ComplexCategory :=
  Limits.HasBinaryBiproducts.of_hasBinaryProducts

/-- `correctedQuotientDGQCat` has empty-shape limits (from `correctedQuotientDGPointedStructure`). -/
theorem correctedQuotientDGQCat_hasEmptyLimits :
    HasLimitsOfShape (⊥_ SSet.{1}) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (⊥_ SSet.{1}) correctedQuotientDGQCat) :=
  correctedQuotientDGPointedStructure.hasEmptyLimits

/-- `correctedQuotientDGQCat` has empty-shape colimits (from `correctedQuotientDGPointedStructure`). -/
theorem correctedQuotientDGQCat_hasEmptyColimits :
    HasColimitsOfShape (⊥_ SSet.{1}) correctedQuotientDGQCat
      (canonicalFunctorQuasicategory (⊥_ SSet.{1}) correctedQuotientDGQCat) :=
  correctedQuotientDGPointedStructure.hasEmptyColimits

/-- `correctedQuotientDGQCat` has `SquareShape`-shaped limits. -/
theorem correctedQuotientDGQCat_hasSquareLimits :
    HasLimitsOfShape SquareShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat) :=
  squareShape_hasLimits correctedQuotientDGQCat

/-- `correctedQuotientDGQCat` has `SquareShape`-shaped colimits. -/
theorem correctedQuotientDGQCat_hasSquareColimits :
    HasColimitsOfShape SquareShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat) :=
  squareShape_hasColimits correctedQuotientDGQCat

/-- `correctedQuotientDGQCat` has `PushoutCornerShape`-shaped limits. -/
theorem correctedQuotientDGQCat_hasPushoutCornerLimits :
    HasLimitsOfShape PushoutCornerShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat) :=
  pushoutCornerShape_hasLimits correctedQuotientDGQCat

/-- `correctedQuotientDGQCat` has `PullbackCornerShape`-shaped colimits. -/
theorem correctedQuotientDGQCat_hasPullbackCornerColimits :
    HasColimitsOfShape PullbackCornerShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat) :=
  pullbackCornerShape_hasColimits correctedQuotientDGQCat

/-- The canonical cospan vertex in `functorQCat PullbackCornerShape correctedQuotientDGQCat _`
determined by a strict cospan `X --f→ Z ←g-- Y` in `ComplexCategory`. -/
noncomputable def correctedQuotientDGCospanCornerVertex
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (functorQCat PullbackCornerShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌ :=
  pullbackCornerVertexOfEdges correctedQuotientDGQCat
    (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
      (correctedQuotientDGMorphism f))
    (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
      (correctedQuotientDGMorphism g))
    (by
      have hL := congrArg (fun k ↦ SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ k))
        (correctedQuotientDGCospanPullbackSquare_pullback_left f g)
      have hR := congrArg (fun k ↦ SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ k))
        (correctedQuotientDGCospanPullbackSquare_pullback_right f g)
      rw [← Category.assoc, pullbackCornerLeftInclusion_comp_delta_zero] at hL
      rw [← Category.assoc, pullbackCornerRightInclusion_comp_delta_zero] at hR
      exact hL.symm.trans hR)

/-- Restricting `correctedQuotientDGCospanPullbackSquare f g` along `pullbackRestriction`
recovers `correctedQuotientDGCospanCornerVertex f g` strictly. -/
theorem correctedQuotientDGCospanPullbackSquare_pullbackRestriction
    {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    mapVertex
        (pullbackRestriction correctedQuotientDGQCat
          (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
        (correctedQuotientDGCospanPullbackSquare f g) =
      correctedQuotientDGCospanCornerVertex f g := by
  apply (SSet.unitHomEquiv
    ((ihom PullbackCornerShape.{1}).obj correctedQuotientDGQCat.obj)).symm.injective
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (ρ_ PullbackCornerShape.{1}).inv).mp
  change functorQCatDiagramOfVertex (K := PullbackCornerShape.{1}) correctedQuotientDGQCat _ =
    functorQCatDiagramOfVertex (K := PullbackCornerShape.{1}) correctedQuotientDGQCat
      (correctedQuotientDGCospanCornerVertex f g)
  rw [correctedQuotientDGCospanCornerVertex,
    functorQCatDiagramOfVertex_pullbackCornerVertexOfEdges]
  apply pullbackCornerShape_isPushout.{1}.hom_ext
  · rw [correctedQuotientDGCospanPullbackSquare_pullback_left]
    unfold pullbackCornerDiagramOfEdges
    exact (pullbackCornerShape_isPushout.{1}.inl_desc _ _ _).symm
  · rw [correctedQuotientDGCospanPullbackSquare_pullback_right]
    unfold pullbackCornerDiagramOfEdges
    exact (pullbackCornerShape_isPushout.{1}.inr_desc _ _ _).symm

/-- The canonical span vertex in `functorQCat PushoutCornerShape correctedQuotientDGQCat _`
determined by a strict span `Y ←f-- X --g→ Z` in `ComplexCategory`. -/
noncomputable def correctedQuotientDGSpanCornerVertex
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    (functorQCat PushoutCornerShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌ :=
  pushoutCornerVertexOfEdges correctedQuotientDGQCat
    (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
      (correctedQuotientDGMorphism f))
    (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
      (correctedQuotientDGMorphism g))
    (by
      have hL := congrArg (fun k ↦ SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ k))
        (correctedQuotientDGSpanPushoutSquare_pushout_left f g)
      have hR := congrArg (fun k ↦ SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ k))
        (correctedQuotientDGSpanPushoutSquare_pushout_right f g)
      rw [← Category.assoc, pushoutCornerLeftInclusion_comp_delta_one] at hL
      rw [← Category.assoc, pushoutCornerRightInclusion_comp_delta_one] at hR
      exact hL.symm.trans hR)

/-- Restricting `correctedQuotientDGSpanPushoutSquare f g` along `pushoutRestriction`
recovers `correctedQuotientDGSpanCornerVertex f g` strictly. -/
theorem correctedQuotientDGSpanPushoutSquare_pushoutRestriction
    {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    mapVertex
        (pushoutRestriction correctedQuotientDGQCat
          (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
        (correctedQuotientDGSpanPushoutSquare f g) =
      correctedQuotientDGSpanCornerVertex f g := by
  apply (SSet.unitHomEquiv
    ((ihom PushoutCornerShape.{1}).obj correctedQuotientDGQCat.obj)).symm.injective
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (ρ_ PushoutCornerShape.{1}).inv).mp
  change functorQCatDiagramOfVertex (K := PushoutCornerShape.{1}) correctedQuotientDGQCat _ =
    functorQCatDiagramOfVertex (K := PushoutCornerShape.{1}) correctedQuotientDGQCat
      (correctedQuotientDGSpanCornerVertex f g)
  rw [correctedQuotientDGSpanCornerVertex,
    functorQCatDiagramOfVertex_pushoutCornerVertexOfEdges]
  apply pushoutCornerShape_isPushout.{1}.hom_ext
  · rw [correctedQuotientDGSpanPushoutSquare_pushout_left]
    unfold pushoutCornerDiagramOfEdges
    exact (pushoutCornerShape_isPushout.{1}.inl_desc _ _ _).symm
  · rw [correctedQuotientDGSpanPushoutSquare_pushout_right]
    unfold pushoutCornerDiagramOfEdges
    exact (pushoutCornerShape_isPushout.{1}.inr_desc _ _ _).symm

/-! ### Strict functoriality of `dgSpanPushoutObject` and `dgCospanPullbackObject` -/

/-- The arrow morphism between span-pushout lift morphisms induced by a commutative morphism of
spans `(u, v, w)` in `ComplexCategory`. -/
noncomputable def dgSpanPushoutArrowMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g') :
    Arrow.mk (dgSpanPushoutMorphism f g) ⟶ Arrow.mk (dgSpanPushoutMorphism f' g') :=
  Arrow.homMk u (Limits.biprod.map v w) (by
    unfold dgSpanPushoutMorphism
    apply Limits.biprod.hom_ext
    · simp [hf]
    · simp [hg])

/-- Strict functorial action on span-pushout objects `dgSpanPushoutObject f g`. -/
noncomputable def dgSpanPushoutMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g') :
    dgSpanPushoutObject f g ⟶ dgSpanPushoutObject f' g' :=
  dgMappingConeMap (dgSpanPushoutArrowMap u v w hf hg)

theorem dgSpanPushoutMap_id {X Y Z : ComplexCategory} (f : X ⟶ Y) (g : X ⟶ Z) :
    dgSpanPushoutMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 (dgSpanPushoutObject f g) := by
  unfold dgSpanPushoutMap
  have hsq : dgSpanPushoutArrowMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 (Arrow.mk (dgSpanPushoutMorphism f g)) := by
    apply CommaMorphism.ext
    · rfl
    · apply Limits.biprod.hom_ext <;> simp [dgSpanPushoutArrowMap]
  rw [hsq]
  exact dgMappingConeFunctor.map_id (Arrow.mk (dgSpanPushoutMorphism f g))

theorem dgSpanPushoutMap_comp
    {X Y Z X' Y' Z' X'' Y'' Z'' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'} {f'' : X'' ⟶ Y''} {g'' : X'' ⟶ Z''}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (w' : Z' ⟶ Z'')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g')
    (hf' : f' ≫ v' = u' ≫ f'') (hg' : g' ≫ w' = u' ≫ g'') :
    dgSpanPushoutMap (u ≫ u') (v ≫ v') (w ≫ w')
      (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc])
      (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc]) =
    dgSpanPushoutMap u v w hf hg ≫ dgSpanPushoutMap u' v' w' hf' hg' := by
  unfold dgSpanPushoutMap
  have hsq : dgSpanPushoutArrowMap (u ≫ u') (v ≫ v') (w ≫ w')
        (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc])
        (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc]) =
      dgSpanPushoutArrowMap u v w hf hg ≫ dgSpanPushoutArrowMap u' v' w' hf' hg' := by
    apply CommaMorphism.ext
    · rfl
    · apply Limits.biprod.hom_ext <;> simp [dgSpanPushoutArrowMap]
  rw [hsq]
  exact dgMappingConeFunctor.map_comp _ _

theorem dgSpanPushoutInl_naturality
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g') :
    v ≫ dgSpanPushoutInl f' g' = dgSpanPushoutInl f g ≫ dgSpanPushoutMap u v w hf hg := by
  unfold dgSpanPushoutInl dgSpanPushoutMap
  have hnat := dgMappingConeInrNatTrans.naturality (dgSpanPushoutArrowMap u v w hf hg)
  change Limits.biprod.map v w ≫ dgMappingConeInr (dgSpanPushoutMorphism f' g') =
    dgMappingConeInr (dgSpanPushoutMorphism f g) ≫
      dgMappingConeMap (dgSpanPushoutArrowMap u v w hf hg) at hnat
  rw [← Category.assoc, ← Limits.biprod.inl_map v w, Category.assoc, hnat, ← Category.assoc]

theorem dgSpanPushoutInr_naturality
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g') :
    w ≫ dgSpanPushoutInr f' g' = dgSpanPushoutInr f g ≫ dgSpanPushoutMap u v w hf hg := by
  unfold dgSpanPushoutInr dgSpanPushoutMap
  have hnat := dgMappingConeInrNatTrans.naturality (dgSpanPushoutArrowMap u v w hf hg)
  change Limits.biprod.map v w ≫ dgMappingConeInr (dgSpanPushoutMorphism f' g') =
    dgMappingConeInr (dgSpanPushoutMorphism f g) ≫
      dgMappingConeMap (dgSpanPushoutArrowMap u v w hf hg) at hnat
  rw [← Category.assoc, ← Limits.biprod.inr_map v w, Category.assoc, hnat, ← Category.assoc]

/-- The arrow morphism between cospan-pullback desc morphisms induced by a commutative morphism of
cospans `(u, v, w)` in `ComplexCategory`. -/
noncomputable def dgCospanPullbackArrowMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ w = u ≫ f') (hg : g ≫ w = v ≫ g') :
    Arrow.mk (dgCospanPullbackMorphism f g) ⟶ Arrow.mk (dgCospanPullbackMorphism f' g') :=
  Arrow.homMk (Limits.biprod.map u v) w (by
    unfold dgCospanPullbackMorphism
    apply Limits.biprod.hom_ext'
    · simp [hf]
    · simp [hg])

/-- Strict functorial action on cospan-pullback objects `dgCospanPullbackObject f g`. -/
noncomputable def dgCospanPullbackMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ w = u ≫ f') (hg : g ≫ w = v ≫ g') :
    dgCospanPullbackObject f g ⟶ dgCospanPullbackObject f' g' :=
  ObjectProperty.homMk
    ((shiftFunctor (CochainComplex MetrizableLCA.{0} ℤ) (-1 : ℤ)).map
      (dgMappingConeMap (dgCospanPullbackArrowMap u v w hf hg)).hom)

theorem dgCospanPullbackMap_id {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    dgCospanPullbackMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 (dgCospanPullbackObject f g) := by
  apply ObjectProperty.hom_ext (boundedCochainComplex MetrizableLCA.{0})
  have hsq : dgCospanPullbackArrowMap (f := f) (g := g) (f' := f) (g' := g)
      (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 (Arrow.mk (dgCospanPullbackMorphism f g)) := by
    apply CommaMorphism.ext
    · apply Limits.biprod.hom_ext <;> simp [dgCospanPullbackArrowMap]
    · rfl
  change (shiftFunctor _ (-1 : ℤ)).map
      (dgMappingConeMap (dgCospanPullbackArrowMap _ _ _ _ _)).hom = 𝟙 _
  rw [hsq]
  have hid : dgMappingConeMap (𝟙 (Arrow.mk (dgCospanPullbackMorphism f g))) =
      𝟙 (dgMappingConeObject (dgCospanPullbackMorphism f g)) :=
    dgMappingConeFunctor.map_id _
  rw [hid]
  exact (shiftFunctor _ (-1 : ℤ)).map_id _

theorem dgCospanPullbackMap_comp
    {X Y Z X' Y' Z' X'' Y'' Z'' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (w' : Z' ⟶ Z'')
    (hf : f ≫ w = u ≫ f') (hg : g ≫ w = v ≫ g')
    (hf' : f' ≫ w' = u' ≫ f'') (hg' : g' ≫ w' = v' ≫ g'') :
    dgCospanPullbackMap (u ≫ u') (v ≫ v') (w ≫ w')
      (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc])
      (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc]) =
    dgCospanPullbackMap u v w hf hg ≫ dgCospanPullbackMap u' v' w' hf' hg' := by
  apply ObjectProperty.hom_ext (boundedCochainComplex MetrizableLCA.{0})
  have hsq : dgCospanPullbackArrowMap (u ≫ u') (v ≫ v') (w ≫ w')
        (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc])
        (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc]) =
      dgCospanPullbackArrowMap u v w hf hg ≫ dgCospanPullbackArrowMap u' v' w' hf' hg' := by
    apply CommaMorphism.ext
    · apply Limits.biprod.hom_ext <;> simp [dgCospanPullbackArrowMap]
    · rfl
  change (shiftFunctor _ (-1 : ℤ)).map
      (dgMappingConeMap (dgCospanPullbackArrowMap _ _ _ _ _)).hom =
    (shiftFunctor _ (-1 : ℤ)).map _ ≫ (shiftFunctor _ (-1 : ℤ)).map _
  rw [hsq]
  have hcomp : dgMappingConeMap
        (dgCospanPullbackArrowMap u v w hf hg ≫ dgCospanPullbackArrowMap u' v' w' hf' hg') =
      dgMappingConeMap (dgCospanPullbackArrowMap u v w hf hg) ≫
        dgMappingConeMap (dgCospanPullbackArrowMap u' v' w' hf' hg') :=
    dgMappingConeFunctor.map_comp _ _
  rw [hcomp]
  exact (shiftFunctor _ (-1 : ℤ)).map_comp _ _

/-- Packaging theorem: once `HasFiniteInfinityBicompleteness correctedQuotientDGQCat`,
`StableCornerExtensionData correctedQuotientDGQCat`, and `StableSquareRecognition` are supplied,
`StableSquareCalculus correctedQuotientDGQCat` follows immediately via
`correctedQuotientDGPointedStructure` and `StableSquareCalculus.ofCornerExtensions`. -/
noncomputable def correctedQuotientDG_stableSquareCalculus_of_cornerExtensions
    (finiteBicomplete : HasFiniteInfinityBicompleteness correctedQuotientDGQCat)
    (extensions : StableCornerExtensionData correctedQuotientDGQCat)
    (recognition : StableSquareRecognition extensions) :
    StableSquareCalculus correctedQuotientDGQCat :=
  StableSquareCalculus.ofCornerExtensions
    correctedQuotientDGPointedStructure finiteBicomplete extensions recognition

end DrinfeldWord
end MetrizableBoundedComplexes

end Infinity
end LeanLCAExactChallenge
