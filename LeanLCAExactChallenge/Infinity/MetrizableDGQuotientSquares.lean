/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.StableSquareCalculusConstruction
import LeanLCAExactChallenge.Infinity.StableFiniteShapeGluing
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientPointed
import LeanLCAExactChallenge.Infinity.MetrizableDGEnrichedShift
import LeanLCAExactChallenge.Infinity.MetrizableDGMappingConeFunctor
import LeanLCAExactChallenge.Infinity.MetrizableDGMappingConeFunctoriality
import LeanLCAExactChallenge.Infinity.MetrizableDGStableConstructions
import LeanLCAExactChallenge.Infinity.ScratchCorrectedWeakEquivalenceEdge

/-!
# Stable square diagrams in the corrected Drinfeld quotient quasicategory

This file advances Stage 4 Obligation B toward `StableSquareCalculus correctedQuotientDGQCat`:

1. **Simplicial pushout decompositions** of `SquareShape`, `PullbackCornerShape`, and
   `PushoutCornerShape`, yielding strict pullback decompositions of the corresponding
   functor quasicategories (`functorQCat SquareShape Q`, `functorQCat PullbackCornerShape Q`,
   `functorQCat PushoutCornerShape Q`) and exact formulas for `pullbackRestriction` and
   `pushoutRestriction` on glued squares.
2. **Explicit mapping-cone cofiber and shifted-cone squares** in `correctedQuotientDGQCat`,
   assembled from the coherent mapping-cone triangle (using the quotient nullhomotopy
   `quotientConeInl f`) and the zero-factorization triangle (compatible with
   `correctedQuotientDGPointedStructure`), together with their explicit corner restrictions
   and arrow-level naturality of the quotient cone coherence.
3. **Quotient-level enriched mapping-cone path-fiber pullback**: for every `f : K ⟶ L` and
   every target `T`, an explicit cochain isomorphism identifying
   `quotientCoefficientCochainComplex (dgMappingConeObject f) T` with the cochain path fiber
   of `f*`, transported through nonpositive Dold--Kan to a strict simplicial pullback in
   `CorrectedQuotientDGSimplicialCategory` (`correctedQuotientDGMappingConeEnrichedHom_isPullback`).
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
attribute [-instance] ULift.semiring

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Simplicial

universe u

section SimplicialSquareDecomposition

-- Use the preorder category on `BaseSquareIndex = Fin 2 × Fin 2` matching `Stable.lean`.
local instance baseSquareIndexCategory' : Category.{0} BaseSquareIndex :=
  Preorder.smallCategory BaseSquareIndex

local instance squareIndexCategory' : Category.{0} SquareIndex.{u} :=
  CategoryTheory.uliftCategory BaseSquareIndex

local instance pullbackCornerIndexCategory' : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance pushoutCornerIndexCategory' : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- Nerve map from a `Category.{w}` category to a `Category.{0}` category (both nerves in `SSet.{w}`). -/
private def nerveMapSmall.{w} {C : Type w} [Category.{w} C]
    {D : Type w} [Category.{0} D] (F : C ⥤ D) :
    CategoryTheory.nerve C ⟶ CategoryTheory.nerve D where
  app _ := ↾fun φ ↦ φ ⋙ F
  naturality _ _ _ := by ext φ; rfl

private theorem nerveMap_comp_nerveMapSmall.{w} {C : Type w} [Category.{w} C]
    {D : Type w} [Category.{w} D] {E : Type w} [Category.{0} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    CategoryTheory.nerveMap F ≫ nerveMapSmall G = nerveMapSmall (F ⋙ G) := by
  ext m φ
  rfl

private theorem nerveMapSmall_comp_nerveMap.{w} {C : Type w} [Category.{w} C]
    {D : Type w} [Category.{0} D] {E : Type w} [Category.{0} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    nerveMapSmall F ≫ CategoryTheory.nerveMap G = nerveMapSmall (F ⋙ G) := by
  ext m φ
  rfl

/-- Upper triangle functor `ULift (Fin 3) ⥤ SquareIndex` sending `0 ↦ (0,0)`, `1 ↦ (1,0)`, `2 ↦ (1,1)`. -/
def squareUpperTriangleFunctor : ULift.{u, 0} (Fin 3) ⥤ SquareIndex.{u} where
  obj i := ULift.up (match i.down with
    | ⟨0, _⟩ => ((0 : Fin 2), (0 : Fin 2))
    | ⟨1, _⟩ => ((1 : Fin 2), (0 : Fin 2))
    | ⟨2, _⟩ => ((1 : Fin 2), (1 : Fin 2)))
  map {i j} f := by
    have hij : i ≤ j := leOfHom f
    refine homOfLE ?_
    rcases i with ⟨i⟩; rcases j with ⟨j⟩
    have hij' : i ≤ j := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | exact ⟨by decide, by decide⟩

/-- Lower triangle functor `ULift (Fin 3) ⥤ SquareIndex` sending `0 ↦ (0,0)`, `1 ↦ (0,1)`, `2 ↦ (1,1)`. -/
def squareLowerTriangleFunctor : ULift.{u, 0} (Fin 3) ⥤ SquareIndex.{u} where
  obj i := ULift.up (match i.down with
    | ⟨0, _⟩ => ((0 : Fin 2), (0 : Fin 2))
    | ⟨1, _⟩ => ((0 : Fin 2), (1 : Fin 2))
    | ⟨2, _⟩ => ((1 : Fin 2), (1 : Fin 2)))
  map {i j} f := by
    have hij : i ≤ j := leOfHom f
    refine homOfLE ?_
    rcases i with ⟨i⟩; rcases j with ⟨j⟩
    have hij' : i ≤ j := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | exact ⟨by decide, by decide⟩

/-- Diagonal edge functor `ULift (Fin 2) ⥤ SquareIndex` sending `0 ↦ (0,0)`, `1 ↦ (1,1)`. -/
def squareDiagonalFunctor : ULift.{u, 0} (Fin 2) ⥤ SquareIndex.{u} where
  obj i := ULift.up (match i.down with
    | ⟨0, _⟩ => ((0 : Fin 2), (0 : Fin 2))
    | ⟨1, _⟩ => ((1 : Fin 2), (1 : Fin 2)))
  map {i j} f := by
    have hij : i ≤ j := leOfHom f
    refine homOfLE ?_
    rcases i with ⟨i⟩; rcases j with ⟨j⟩
    have hij' : i ≤ j := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | exact ⟨by decide, by decide⟩

/-- Inclusion of the upper `2`-simplex into `SquareShape`. -/
def squareUpperTriangleInclusion : (Δ[2] : SSet.{u}) ⟶ SquareShape.{u} :=
  (SSet.stdSimplex.isoNerve 2).hom ≫
    nerveMapSmall squareUpperTriangleFunctor.{u}

/-- Inclusion of the lower `2`-simplex into `SquareShape`. -/
def squareLowerTriangleInclusion : (Δ[2] : SSet.{u}) ⟶ SquareShape.{u} :=
  (SSet.stdSimplex.isoNerve 2).hom ≫
    nerveMapSmall squareLowerTriangleFunctor.{u}

/-- Inclusion of the diagonal `1`-simplex into `SquareShape`. -/
def squareDiagonalInclusion : (Δ[1] : SSet.{u}) ⟶ SquareShape.{u} :=
  (SSet.stdSimplex.isoNerve 1).hom ≫
    nerveMapSmall squareDiagonalFunctor.{u}

private def uliftDeltaFunctor {n : ℕ} (i : Fin (n + 2)) :
    ULift.{u, 0} (Fin (n + 1)) ⥤ ULift.{u, 0} (Fin (n + 2)) where
  obj x := ULift.up ((SimplexCategory.δ i).toOrderHom x.down)
  map {a b} f :=
    have h : a ≤ b := leOfHom f
    homOfLE ((SimplexCategory.δ i).toOrderHom.monotone h)

private theorem stdSimplex_delta_comp_isoNerve_hom {n : ℕ} (i : Fin (n + 2)) :
    SSet.stdSimplex.δ i ≫ (SSet.stdSimplex.isoNerve (n + 1)).hom =
      (SSet.stdSimplex.isoNerve n).hom ≫
        CategoryTheory.nerveMap (uliftDeltaFunctor.{u} i) := by
  ext m f
  rfl

theorem squareUpperTriangleInclusion_comp_delta_one :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ squareUpperTriangleInclusion.{u} =
      squareDiagonalInclusion.{u} := by
  unfold squareUpperTriangleInclusion squareDiagonalInclusion
  rw [← Category.assoc, stdSimplex_delta_comp_isoNerve_hom, Category.assoc]
  congr 1
  rw [nerveMap_comp_nerveMapSmall]
  congr 1
  refine CategoryTheory.Functor.ext (h_obj := fun x ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨x⟩ := x
  fin_cases x <;> rfl

theorem squareLowerTriangleInclusion_comp_delta_one :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ squareLowerTriangleInclusion.{u} =
      squareDiagonalInclusion.{u} := by
  unfold squareLowerTriangleInclusion squareDiagonalInclusion
  rw [← Category.assoc, stdSimplex_delta_comp_isoNerve_hom, Category.assoc]
  congr 1
  rw [nerveMap_comp_nerveMapSmall]
  congr 1
  refine CategoryTheory.Functor.ext (h_obj := fun x ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨x⟩ := x
  fin_cases x <;> rfl

private lemma baseSquare_not_both_corners {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n) :
    ¬ ((∃ a : Fin (n + 1), (φ.obj a).down = ((1 : Fin 2), (0 : Fin 2))) ∧
       (∃ b : Fin (n + 1), (φ.obj b).down = ((0 : Fin 2), (1 : Fin 2)))) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases le_total a b with hab | hba
  · have hle : (φ.obj a).down ≤ (φ.obj b).down := leOfHom (φ.map (homOfLE hab))
    rw [ha, hb] at hle
    exact absurd hle (by decide)
  · have hle : (φ.obj b).down ≤ (φ.obj a).down := leOfHom (φ.map (homOfLE hba))
    rw [ha, hb] at hle
    exact absurd hle (by decide)

private def baseSquareToUpperFin3 (p : BaseSquareIndex) : Fin 3 :=
  match p with
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨0, _⟩, ⟨1, _⟩) => 2
  | (⟨1, _⟩, ⟨1, _⟩) => 2

private def baseSquareToLowerFin3 (p : BaseSquareIndex) : Fin 3 :=
  match p with
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨1, _⟩) => 1
  | (⟨1, _⟩, ⟨0, _⟩) => 2
  | (⟨1, _⟩, ⟨1, _⟩) => 2

private def baseSquareToDiagFin2 (p : BaseSquareIndex) : Fin 2 :=
  match p with
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | _ => 1

private def squareUpperSimplexOfNo01 {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2))) :
    (Δ[2] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ baseSquareToUpperFin3 (φ.obj a).down, fun a b hab ↦ by
      dsimp only
      have hle : (φ.obj a).down ≤ (φ.obj b).down := leOfHom (φ.map (homOfLE hab))
      have ha := h a
      have hb := h b
      generalize (φ.obj a).down = pa at hle ha ⊢
      generalize (φ.obj b).down = pb at hle hb ⊢
      rcases pa with ⟨a1, a2⟩
      rcases pb with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        first | exact absurd rfl ha | exact absurd rfl hb | exact absurd hle (by decide) | decide⟩)

private def squareLowerSimplexOfNo10 {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2))) :
    (Δ[2] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ baseSquareToLowerFin3 (φ.obj a).down, fun a b hab ↦ by
      dsimp only
      have hle : (φ.obj a).down ≤ (φ.obj b).down := leOfHom (φ.map (homOfLE hab))
      have ha := h a
      have hb := h b
      generalize (φ.obj a).down = pa at hle ha ⊢
      generalize (φ.obj b).down = pb at hle hb ⊢
      rcases pa with ⟨a1, a2⟩
      rcases pb with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        first | exact absurd rfl ha | exact absurd rfl hb | exact absurd hle (by decide) | decide⟩)

private def squareDiagSimplexOfNeither {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n)
    (h01 : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2)))
    (h10 : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2))) :
    (Δ[1] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a ↦ baseSquareToDiagFin2 (φ.obj a).down, fun a b hab ↦ by
      dsimp only
      have hle : (φ.obj a).down ≤ (φ.obj b).down := leOfHom (φ.map (homOfLE hab))
      have ha01 := h01 a; have hb01 := h01 b
      have ha10 := h10 a; have hb10 := h10 b
      generalize (φ.obj a).down = pa at hle ha01 ha10 ⊢
      generalize (φ.obj b).down = pb at hle hb01 hb10 ⊢
      rcases pa with ⟨a1, a2⟩
      rcases pb with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        first
        | exact absurd rfl ha01 | exact absurd rfl hb01
        | exact absurd rfl ha10 | exact absurd rfl hb10
        | exact absurd hle (by decide) | decide⟩)

private theorem squareUpperTriangleInclusion_apply_of_no01 {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2))) :
    squareUpperTriangleInclusion.{u}.app (op ⦋n⦌) (squareUpperSimplexOfNo01 φ h) = φ := by
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := h a
  change ((squareUpperTriangleFunctor.{u}).obj (ULift.up (baseSquareToUpperFin3 (φ.obj a).down))).down =
    (φ.obj a).down
  generalize (φ.obj a).down = pa at ha ⊢
  rcases pa with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;> first | exact absurd rfl ha | rfl

private theorem squareLowerTriangleInclusion_apply_of_no10 {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n)
    (h : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2))) :
    squareLowerTriangleInclusion.{u}.app (op ⦋n⦌) (squareLowerSimplexOfNo10 φ h) = φ := by
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  have ha := h a
  change ((squareLowerTriangleFunctor.{u}).obj (ULift.up (baseSquareToLowerFin3 (φ.obj a).down))).down =
    (φ.obj a).down
  generalize (φ.obj a).down = pa at ha ⊢
  rcases pa with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;> first | exact absurd rfl ha | rfl

private theorem squareUpperTriangleInclusion_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective (squareUpperTriangleInclusion.{u}.app m) := by
  intro x y hxy
  apply SSet.stdSimplex.objEquiv.injective
  ext a
  have ha := congrArg (fun F : ComposableArrows SquareIndex.{u} m.unop.len ↦ (F.obj a).down) hxy
  change ((squareUpperTriangleFunctor.{u}).obj (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down =
    ((squareUpperTriangleFunctor.{u}).obj (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom a))).down at ha
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix at ha ⊢
  generalize (SSet.stdSimplex.objEquiv y).toOrderHom a = iy at ha ⊢
  fin_cases ix <;> fin_cases iy <;> first | rfl | exact absurd ha (by decide)

private theorem squareLowerTriangleInclusion_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective (squareLowerTriangleInclusion.{u}.app m) := by
  intro x y hxy
  apply SSet.stdSimplex.objEquiv.injective
  ext a
  have ha := congrArg (fun F : ComposableArrows SquareIndex.{u} m.unop.len ↦ (F.obj a).down) hxy
  change ((squareLowerTriangleFunctor.{u}).obj (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down =
    ((squareLowerTriangleFunctor.{u}).obj (ULift.up ((SSet.stdSimplex.objEquiv y).toOrderHom a))).down at ha
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = ix at ha ⊢
  generalize (SSet.stdSimplex.objEquiv y).toOrderHom a = iy at ha ⊢
  fin_cases ix <;> fin_cases iy <;> first | rfl | exact absurd ha (by decide)

private theorem squareUpperSimplexOfNo01_eq_delta_one {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n)
    (h01 : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2)))
    (h10 : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2))) :
    (SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋n⦌)
        (squareDiagSimplexOfNeither φ h01 h10) =
      squareUpperSimplexOfNo01 φ h01 := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  have ha01 := h01 a
  have ha10 := h10 a
  change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (baseSquareToDiagFin2 (φ.obj a).down) =
    baseSquareToUpperFin3 (φ.obj a).down
  generalize (φ.obj a).down = pa at ha01 ha10 ⊢
  rcases pa with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;>
    first | exact absurd rfl ha01 | exact absurd rfl ha10 | rfl

private theorem squareLowerSimplexOfNo10_eq_delta_one {n : ℕ}
    (φ : ComposableArrows SquareIndex.{u} n)
    (h01 : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2)))
    (h10 : ∀ a : Fin (n + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2))) :
    (SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋n⦌)
        (squareDiagSimplexOfNeither φ h01 h10) =
      squareLowerSimplexOfNo10 φ h10 := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  have ha01 := h01 a
  have ha10 := h10 a
  change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (baseSquareToDiagFin2 (φ.obj a).down) =
    baseSquareToLowerFin3 (φ.obj a).down
  generalize (φ.obj a).down = pa at ha01 ha10 ⊢
  rcases pa with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;>
    first | exact absurd rfl ha01 | exact absurd rfl ha10 | rfl

private def squareCoconeApp
    (s : PushoutCocone (SSet.stdSimplex.δ (1 : Fin 3)) (SSet.stdSimplex.δ (1 : Fin 3)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows SquareIndex.{u} m.unop.len) : s.pt.obj m := by
  classical
  exact
    if h01 : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2)) then
      s.inl.app m (squareUpperSimplexOfNo01 φ h01)
    else
      s.inr.app m (squareLowerSimplexOfNo10 φ (fun a ha ↦ by
        apply h01
        intro b hb
        exact baseSquare_not_both_corners φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩))

private theorem squareCoconeApp_of_no01
    (s : PushoutCocone (SSet.stdSimplex.δ (1 : Fin 3)) (SSet.stdSimplex.δ (1 : Fin 3)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows SquareIndex.{u} m.unop.len)
    (h01 : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2))) :
    squareCoconeApp s m φ = s.inl.app m (squareUpperSimplexOfNo01 φ h01) := by
  classical
  unfold squareCoconeApp
  split_ifs with h
  · rfl
  · exact absurd h01 h

private theorem squareCoconeApp_of_not_no01
    (s : PushoutCocone (SSet.stdSimplex.δ (1 : Fin 3)) (SSet.stdSimplex.δ (1 : Fin 3)))
    (m : SimplexCategoryᵒᵖ) (φ : ComposableArrows SquareIndex.{u} m.unop.len)
    (h01 : ¬ ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2)))
    (h10 : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2))) :
    squareCoconeApp s m φ = s.inr.app m (squareLowerSimplexOfNo10 φ h10) := by
  classical
  unfold squareCoconeApp
  split_ifs with h
  · exact absurd h h01
  · rfl

/-- `SquareShape` is the pushout of two standard `2`-simplices glued along their `δ₁` diagonal. -/
theorem squareShape_isPushout :
    IsPushout
      (SSet.stdSimplex.δ (1 : Fin 3))
      (SSet.stdSimplex.δ (1 : Fin 3))
      squareUpperTriangleInclusion.{u}
      squareLowerTriangleInclusion.{u} := by
  have hcomm : SSet.stdSimplex.δ (1 : Fin 3) ≫ squareUpperTriangleInclusion.{u} =
      SSet.stdSimplex.δ (1 : Fin 3) ≫ squareLowerTriangleInclusion.{u} :=
    squareUpperTriangleInclusion_comp_delta_one.trans
      squareLowerTriangleInclusion_comp_delta_one.symm
  refine IsPushout.of_isColimit' ⟨hcomm⟩ ?_
  refine PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s k hk₁ hk₂ ↦ ?_)
  · classical
    refine
      { app := fun m ↦ ↾fun φ ↦ squareCoconeApp s m φ
        naturality := fun m m' g ↦ by
          ext φ
          change squareCoconeApp s m' (SquareShape.{u}.map g φ) =
            s.pt.map g (squareCoconeApp s m φ)
          by_cases h01 : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2))
          · have h01' : ∀ a : Fin (m'.unop.len + 1),
                (((SquareShape.{u}.map g) φ).obj a).down ≠ ((0 : Fin 2), (1 : Fin 2)) :=
              fun a ↦ h01 (g.unop.toOrderHom a)
            rw [squareCoconeApp_of_no01 s m' _ h01', squareCoconeApp_of_no01 s m _ h01]
            have hnat := ConcreteCategory.congr_hom (s.inl.naturality g)
              (squareUpperSimplexOfNo01 φ h01)
            exact hnat
          · have h10 : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2)) := by
              intro a ha
              apply h01
              intro b hb
              exact baseSquare_not_both_corners φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            have h10' : ∀ a : Fin (m'.unop.len + 1),
                (((SquareShape.{u}.map g) φ).obj a).down ≠ ((1 : Fin 2), (0 : Fin 2)) :=
              fun a ↦ h10 (g.unop.toOrderHom a)
            rw [squareCoconeApp_of_not_no01 s m _ h01 h10]
            by_cases h01' : ∀ a : Fin (m'.unop.len + 1),
                (((SquareShape.{u}.map g) φ).obj a).down ≠ ((0 : Fin 2), (1 : Fin 2))
            · rw [squareCoconeApp_of_no01 s m' _ h01']
              rw [← squareUpperSimplexOfNo01_eq_delta_one _ h01' h10']
              have hcond := congrArg
                (fun (t : (Δ[1] : SSet.{u}) ⟶ s.pt) ↦
                  t.app m' (squareDiagSimplexOfNeither _ h01' h10'))
                s.condition
              simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hcond
              rw [hcond, squareLowerSimplexOfNo10_eq_delta_one _ h01' h10']
              have hnat := ConcreteCategory.congr_hom (s.inr.naturality g)
                (squareLowerSimplexOfNo10 φ h10)
              exact hnat
            · rw [squareCoconeApp_of_not_no01 s m' _ h01' h10']
              have hnat := ConcreteCategory.congr_hom (s.inr.naturality g)
                (squareLowerSimplexOfNo10 φ h10)
              exact hnat }
  · classical
    ext m x
    change squareCoconeApp s m (squareUpperTriangleInclusion.{u}.app m x) = s.inl.app m x
    have h01 : ∀ a : Fin (m.unop.len + 1),
        ((squareUpperTriangleInclusion.{u}.app m x).obj a).down ≠ ((0 : Fin 2), (1 : Fin 2)) := by
      intro a
      change ((squareUpperTriangleFunctor.{u}).obj (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down ≠ _
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = i
      fin_cases i <;> decide
    rw [squareCoconeApp_of_no01 s m _ h01]
    congr 1
    apply squareUpperTriangleInclusion_app_injective m
    exact squareUpperTriangleInclusion_apply_of_no01 _ h01
  · classical
    ext m x
    change squareCoconeApp s m (squareLowerTriangleInclusion.{u}.app m x) = s.inr.app m x
    have h10 : ∀ a : Fin (m.unop.len + 1),
        ((squareLowerTriangleInclusion.{u}.app m x).obj a).down ≠ ((1 : Fin 2), (0 : Fin 2)) := by
      intro a
      change ((squareLowerTriangleFunctor.{u}).obj (ULift.up ((SSet.stdSimplex.objEquiv x).toOrderHom a))).down ≠ _
      generalize (SSet.stdSimplex.objEquiv x).toOrderHom a = i
      fin_cases i <;> decide
    by_cases h01 : ∀ a : Fin (m.unop.len + 1),
        ((squareLowerTriangleInclusion.{u}.app m x).obj a).down ≠ ((0 : Fin 2), (1 : Fin 2))
    · rw [squareCoconeApp_of_no01 s m _ h01]
      rw [← squareUpperSimplexOfNo01_eq_delta_one _ h01 h10]
      have hcond := congrArg
        (fun (t : (Δ[1] : SSet.{u}) ⟶ s.pt) ↦
          t.app m (squareDiagSimplexOfNeither _ h01 h10))
        s.condition
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hcond
      rw [hcond, squareLowerSimplexOfNo10_eq_delta_one _ h01 h10]
      congr 1
      apply squareLowerTriangleInclusion_app_injective m
      exact squareLowerTriangleInclusion_apply_of_no10 _ h10
    · rw [squareCoconeApp_of_not_no01 s m _ h01 h10]
      congr 1
      apply squareLowerTriangleInclusion_app_injective m
      exact squareLowerTriangleInclusion_apply_of_no10 _ h10
  · classical
    ext m φ
    change k.app m φ = squareCoconeApp s m φ
    by_cases h01 : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((0 : Fin 2), (1 : Fin 2))
    · rw [squareCoconeApp_of_no01 s m φ h01]
      have h1 := congrArg
        (fun (t : (Δ[2] : SSet.{u}) ⟶ s.pt) ↦ t.app m (squareUpperSimplexOfNo01 φ h01)) hk₁
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
      rw [squareUpperTriangleInclusion_apply_of_no01] at h1
      exact h1
    · have h10 : ∀ a : Fin (m.unop.len + 1), (φ.obj a).down ≠ ((1 : Fin 2), (0 : Fin 2)) := by
        intro a ha
        apply h01
        intro b hb
        exact baseSquare_not_both_corners φ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      rw [squareCoconeApp_of_not_no01 s m φ h01 h10]
      have h2 := congrArg
        (fun (t : (Δ[2] : SSet.{u}) ⟶ s.pt) ↦ t.app m (squareLowerSimplexOfNo10 φ h10)) hk₂
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
      rw [squareLowerTriangleInclusion_apply_of_no10] at h2
      exact h2

/-- Internal Hom turns `squareShape_isPushout` into a strict pullback of functor quasicategories. -/
theorem functorQCatSquare_isPullback (Q : SSet.QCat.{u}) :
    IsPullback
      (functorQCatRestriction squareUpperTriangleInclusion.{u} Q)
      (functorQCatRestriction squareLowerTriangleInclusion.{u} Q)
      (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 3)) Q)
      (functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 3)) Q) := by
  apply IsPullback.of_map_of_faithful (ObjectProperty.ι SSet.Quasicategory)
  exact ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    squareShape_isPushout.{u}.op).flip

private theorem yonedaEquiv_delta_comp_symm {Q : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (σ : Q _⦋n + 1⦌) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ) = Q.δ i σ := by
  rw [SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv.symm σ).app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)) = Q.δ i σ
  rw [SSet.yonedaEquiv_symm_app]
  rfl

/-- Glue two `2`-simplices with matching `δ₁`-faces into a morphism `SquareShape ⟶ Q`. -/
def squareDiagramOfTriangles {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    SquareShape.{u} ⟶ Q :=
  squareShape_isPushout.{u}.desc
    (SSet.yonedaEquiv.symm σTop)
    (SSet.yonedaEquiv.symm σBot)
    (by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_symm, yonedaEquiv_delta_comp_symm, h])

@[simp]
theorem squareUpperTriangleInclusion_comp_squareDiagramOfTriangles {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    squareUpperTriangleInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h =
      SSet.yonedaEquiv.symm σTop :=
  squareShape_isPushout.{u}.inl_desc _ _ _

@[simp]
theorem squareLowerTriangleInclusion_comp_squareDiagramOfTriangles {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    squareLowerTriangleInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h =
      SSet.yonedaEquiv.symm σBot :=
  squareShape_isPushout.{u}.inr_desc _ _ _

/-- Glue two `2`-simplices with matching `δ₁`-faces into a vertex of the square functor
quasicategory. -/
def squareVertexOfTriangles (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    (functorQCat SquareShape.{u} Q (canonicalFunctorQuasicategory SquareShape.{u} Q)).obj _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom SquareShape.{u}).obj Q.obj)
    (CategoryTheory.MonoidalClosed.curry' (squareDiagramOfTriangles σTop σBot h))

/-- Left leg `ULift (Fin 2) ⥤ PullbackCornerIndex` sending `0 ↦ left`, `1 ↦ one`. -/
def pullbackCornerLeftFunctor : ULift.{u, 0} (Fin 2) ⥤ PullbackCornerIndex.{u} where
  obj i := ULift.up (match i.down with | ⟨0, _⟩ => WalkingCospan.left | ⟨1, _⟩ => WalkingCospan.one)
  map {i j} f :=
    match i, j, leOfHom f with
    | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 _
    | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => WalkingCospan.Hom.inl
    | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h => False.elim (by simp at h)
    | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 _
  map_id i := by rcases i with ⟨i⟩; fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases k with ⟨k⟩
    have hij' : i ≤ j := hij
    have hjk' : j ≤ k := hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact absurd hij' (by decide) | exact absurd hjk' (by decide)

/-- Right leg `ULift (Fin 2) ⥤ PullbackCornerIndex` sending `0 ↦ right`, `1 ↦ one`. -/
def pullbackCornerRightFunctor : ULift.{u, 0} (Fin 2) ⥤ PullbackCornerIndex.{u} where
  obj i := ULift.up (match i.down with | ⟨0, _⟩ => WalkingCospan.right | ⟨1, _⟩ => WalkingCospan.one)
  map {i j} f :=
    match i, j, leOfHom f with
    | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 _
    | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => WalkingCospan.Hom.inr
    | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h => False.elim (by simp at h)
    | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 _
  map_id i := by rcases i with ⟨i⟩; fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases k with ⟨k⟩
    have hij' : i ≤ j := hij
    have hjk' : j ≤ k := hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact absurd hij' (by decide) | exact absurd hjk' (by decide)

/-- Left leg `ULift (Fin 2) ⥤ PushoutCornerIndex` sending `0 ↦ zero`, `1 ↦ left`. -/
def pushoutCornerLeftFunctor : ULift.{u, 0} (Fin 2) ⥤ PushoutCornerIndex.{u} where
  obj i := ULift.up (match i.down with | ⟨0, _⟩ => WalkingSpan.zero | ⟨1, _⟩ => WalkingSpan.left)
  map {i j} f :=
    match i, j, leOfHom f with
    | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 _
    | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => WalkingSpan.Hom.fst
    | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h => False.elim (by simp at h)
    | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 _
  map_id i := by rcases i with ⟨i⟩; fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases k with ⟨k⟩
    have hij' : i ≤ j := hij
    have hjk' : j ≤ k := hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact absurd hij' (by decide) | exact absurd hjk' (by decide)

/-- Right leg `ULift (Fin 2) ⥤ PushoutCornerIndex` sending `0 ↦ zero`, `1 ↦ right`. -/
def pushoutCornerRightFunctor : ULift.{u, 0} (Fin 2) ⥤ PushoutCornerIndex.{u} where
  obj i := ULift.up (match i.down with | ⟨0, _⟩ => WalkingSpan.zero | ⟨1, _⟩ => WalkingSpan.right)
  map {i j} f :=
    match i, j, leOfHom f with
    | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 _
    | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => WalkingSpan.Hom.snd
    | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h => False.elim (by simp at h)
    | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 _
  map_id i := by rcases i with ⟨i⟩; fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases k with ⟨k⟩
    have hij' : i ≤ j := hij
    have hjk' : j ≤ k := hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact absurd hij' (by decide) | exact absurd hjk' (by decide)

/-- Inclusion of the left cospan edge into `PullbackCornerShape`. -/
def pullbackCornerLeftInclusion : (Δ[1] : SSet.{u}) ⟶ PullbackCornerShape.{u} :=
  (SSet.stdSimplex.isoNerve 1).hom ≫
    nerveMapSmall pullbackCornerLeftFunctor.{u}

/-- Inclusion of the right cospan edge into `PullbackCornerShape`. -/
def pullbackCornerRightInclusion : (Δ[1] : SSet.{u}) ⟶ PullbackCornerShape.{u} :=
  (SSet.stdSimplex.isoNerve 1).hom ≫
    nerveMapSmall pullbackCornerRightFunctor.{u}

/-- Inclusion of the left span edge into `PushoutCornerShape`. -/
def pushoutCornerLeftInclusion : (Δ[1] : SSet.{u}) ⟶ PushoutCornerShape.{u} :=
  (SSet.stdSimplex.isoNerve 1).hom ≫
    nerveMapSmall pushoutCornerLeftFunctor.{u}

/-- Inclusion of the right span edge into `PushoutCornerShape`. -/
def pushoutCornerRightInclusion : (Δ[1] : SSet.{u}) ⟶ PushoutCornerShape.{u} :=
  (SSet.stdSimplex.isoNerve 1).hom ≫
    nerveMapSmall pushoutCornerRightFunctor.{u}

theorem pullbackCornerLeftInclusion_comp_pullbackCornerInclusion :
    pullbackCornerLeftInclusion.{u} ≫ pullbackCornerInclusion.{u} =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
  unfold pullbackCornerLeftInclusion pullbackCornerInclusion squareUpperTriangleInclusion
  rw [← Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), stdSimplex_delta_comp_isoNerve_hom,
    Category.assoc, Category.assoc]
  congr 1
  rw [nerveMapSmall_comp_nerveMap, nerveMap_comp_nerveMapSmall]
  congr 1
  refine CategoryTheory.Functor.ext (h_obj := fun x ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨x⟩ := x
  fin_cases x <;> rfl

theorem pullbackCornerRightInclusion_comp_pullbackCornerInclusion :
    pullbackCornerRightInclusion.{u} ≫ pullbackCornerInclusion.{u} =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
  unfold pullbackCornerRightInclusion pullbackCornerInclusion squareLowerTriangleInclusion
  rw [← Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), stdSimplex_delta_comp_isoNerve_hom,
    Category.assoc, Category.assoc]
  congr 1
  rw [nerveMapSmall_comp_nerveMap, nerveMap_comp_nerveMapSmall]
  congr 1
  refine CategoryTheory.Functor.ext (h_obj := fun x ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨x⟩ := x
  fin_cases x <;> rfl

theorem pushoutCornerLeftInclusion_comp_pushoutCornerInclusion :
    pushoutCornerLeftInclusion.{u} ≫ pushoutCornerInclusion.{u} =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ squareUpperTriangleInclusion.{u} := by
  unfold pushoutCornerLeftInclusion pushoutCornerInclusion squareUpperTriangleInclusion
  rw [← Category.assoc (SSet.stdSimplex.δ (2 : Fin 3)), stdSimplex_delta_comp_isoNerve_hom,
    Category.assoc, Category.assoc]
  congr 1
  rw [nerveMapSmall_comp_nerveMap, nerveMap_comp_nerveMapSmall]
  congr 1
  refine CategoryTheory.Functor.ext (h_obj := fun x ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨x⟩ := x
  fin_cases x <;> rfl

theorem pushoutCornerRightInclusion_comp_pushoutCornerInclusion :
    pushoutCornerRightInclusion.{u} ≫ pushoutCornerInclusion.{u} =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ squareLowerTriangleInclusion.{u} := by
  unfold pushoutCornerRightInclusion pushoutCornerInclusion squareLowerTriangleInclusion
  rw [← Category.assoc (SSet.stdSimplex.δ (2 : Fin 3)), stdSimplex_delta_comp_isoNerve_hom,
    Category.assoc, Category.assoc]
  congr 1
  rw [nerveMapSmall_comp_nerveMap, nerveMap_comp_nerveMapSmall]
  congr 1
  refine CategoryTheory.Functor.ext (h_obj := fun x ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨x⟩ := x
  fin_cases x <;> rfl

/-- Restricting a glued square to its cospan legs yields the `δ₀`-faces of its two triangles. -/
theorem pullbackCorner_left_of_squareDiagramOfTriangles {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    pullbackCornerLeftInclusion.{u} ≫
        (pullbackCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h) =
      SSet.yonedaEquiv.symm (Q.δ (0 : Fin 3) σTop) := by
  rw [← Category.assoc, pullbackCornerLeftInclusion_comp_pullbackCornerInclusion,
    Category.assoc, squareUpperTriangleInclusion_comp_squareDiagramOfTriangles]
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_delta_comp_symm, Equiv.apply_symm_apply]

theorem pullbackCorner_right_of_squareDiagramOfTriangles {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    pullbackCornerRightInclusion.{u} ≫
        (pullbackCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h) =
      SSet.yonedaEquiv.symm (Q.δ (0 : Fin 3) σBot) := by
  rw [← Category.assoc, pullbackCornerRightInclusion_comp_pullbackCornerInclusion,
    Category.assoc, squareLowerTriangleInclusion_comp_squareDiagramOfTriangles]
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_delta_comp_symm, Equiv.apply_symm_apply]

/-- Restricting a glued square to its span legs yields the `δ₂`-faces of its two triangles. -/
theorem pushoutCorner_left_of_squareDiagramOfTriangles {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    pushoutCornerLeftInclusion.{u} ≫
        (pushoutCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h) =
      SSet.yonedaEquiv.symm (Q.δ (2 : Fin 3) σTop) := by
  rw [← Category.assoc, pushoutCornerLeftInclusion_comp_pushoutCornerInclusion,
    Category.assoc, squareUpperTriangleInclusion_comp_squareDiagramOfTriangles]
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_delta_comp_symm, Equiv.apply_symm_apply]

theorem pushoutCorner_right_of_squareDiagramOfTriangles {Q : SSet.{u}}
    (σTop σBot : Q _⦋2⦌) (h : Q.δ (1 : Fin 3) σTop = Q.δ (1 : Fin 3) σBot) :
    pushoutCornerRightInclusion.{u} ≫
        (pushoutCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h) =
      SSet.yonedaEquiv.symm (Q.δ (2 : Fin 3) σBot) := by
  rw [← Category.assoc, pushoutCornerRightInclusion_comp_pushoutCornerInclusion,
    Category.assoc, squareLowerTriangleInclusion_comp_squareDiagramOfTriangles]
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_delta_comp_symm, Equiv.apply_symm_apply]

/-- The diagram map underlying a vertex of `functorQCat K Q _`. -/
def functorQCatDiagramOfVertex {K : SSet.{u}} (Q : SSet.QCat.{u})
    (v : (functorQCat K Q (canonicalFunctorQuasicategory K Q)).obj _⦋0⦌) : K ⟶ Q.obj :=
  CategoryTheory.MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v)

@[simp]
theorem functorQCatDiagramOfVertex_squareVertexOfTriangles (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    functorQCatDiagramOfVertex Q (squareVertexOfTriangles Q σTop σBot h) =
      squareDiagramOfTriangles σTop σBot h := by
  unfold functorQCatDiagramOfVertex squareVertexOfTriangles
  simp

theorem functorQCatDiagramOfVertex_mapVertex_restriction {K L : SSet.{u}} (f : K ⟶ L)
    (Q : SSet.QCat.{u})
    (v : (functorQCat L Q (canonicalFunctorQuasicategory L Q)).obj _⦋0⦌) :
    functorQCatDiagramOfVertex Q (mapVertex (functorQCatRestriction f Q) v) =
      f ≫ functorQCatDiagramOfVertex Q v := by
  apply CategoryTheory.MonoidalClosed.curry'_injective
  change CategoryTheory.MonoidalClosed.curry'
      (CategoryTheory.MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm
          (((MonoidalClosed.pre f).app Q.obj).app (op ⦋0⦌) v))) =
    CategoryTheory.MonoidalClosed.curry' (f ≫ CategoryTheory.MonoidalClosed.uncurry'
      ((SSet.unitHomEquiv ((ihom L).obj Q.obj)).symm v))
  rw [CategoryTheory.MonoidalClosed.curry'_uncurry']
  have hnat : (SSet.unitHomEquiv ((ihom L).obj Q.obj)).symm v ≫
      (MonoidalClosed.pre f).app Q.obj =
    (SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm
      (((MonoidalClosed.pre f).app Q.obj).app (op ⦋0⦌) v) := by
    apply (SSet.unitHomEquiv ((ihom K).obj Q.obj)).injective
    simp [SSet.unitHomEquiv]
  rw [← hnat]
  apply CategoryTheory.MonoidalClosed.uncurry'_injective
  simp only [CategoryTheory.MonoidalClosed.uncurry',
    CategoryTheory.MonoidalClosed.uncurry_pre_app]
  rfl

/-- Restricting a glued square vertex via `pullbackRestriction` recovers the cospan diagram
`pullbackCornerInclusion ≫ squareDiagramOfTriangles`. -/
theorem functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles
    (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    functorQCatDiagramOfVertex Q
        (mapVertex
          (pullbackRestriction Q (canonicalFunctorQuasicategory SquareShape.{u} Q)
            (canonicalFunctorQuasicategory PullbackCornerShape.{u} Q))
          (squareVertexOfTriangles Q σTop σBot h)) =
      pullbackCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h := by
  simpa [pullbackRestriction, functorQCatRestriction] using
    functorQCatDiagramOfVertex_mapVertex_restriction pullbackCornerInclusion.{u} Q
      (squareVertexOfTriangles Q σTop σBot h)

/-- Restricting a glued square vertex via `pushoutRestriction` recovers the span diagram
`pushoutCornerInclusion ≫ squareDiagramOfTriangles`. -/
theorem functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles
    (Q : SSet.QCat.{u})
    (σTop σBot : Q.obj _⦋2⦌) (h : Q.obj.δ (1 : Fin 3) σTop = Q.obj.δ (1 : Fin 3) σBot) :
    functorQCatDiagramOfVertex Q
        (mapVertex
          (pushoutRestriction Q (canonicalFunctorQuasicategory SquareShape.{u} Q)
            (canonicalFunctorQuasicategory PushoutCornerShape.{u} Q))
          (squareVertexOfTriangles Q σTop σBot h)) =
      pushoutCornerInclusion.{u} ≫ squareDiagramOfTriangles σTop σBot h := by
  simpa [pushoutRestriction, functorQCatRestriction] using
    functorQCatDiagramOfVertex_mapVertex_restriction pushoutCornerInclusion.{u} Q
      (squareVertexOfTriangles Q σTop σBot h)

end SimplicialSquareDecomposition

namespace MetrizableBoundedComplexes
namespace DrinfeldWord

open CoherentNerveHomotopyInverse
open QuotientDoldKanMonoidal
open scoped ZeroObject

/-- The actual morphism in `CorrectedQuotientDGSimplicialCategory` represented by an ordinary
bounded-complex morphism `f : K ⟶ L`. -/
noncomputable def correctedQuotientDGMorphism {K L : ComplexCategory} (f : K ⟶ L) :
    correctedQuotientDGObject K ⟶ correctedQuotientDGObject L :=
  correctedQuotientDGMorphismOfClosed
    (quotientOriginalMorphismElement f)
    (quotientOriginalMorphismElement_closed f)

theorem quotientOriginalMorphismElement_zero (K L : ComplexCategory) :
    quotientOriginalMorphismElement (0 : K ⟶ L) = 0 := by
  unfold quotientOriginalMorphismElement
  change (originalHomInclusion K L 0).hom
    (ULift.up (CochainComplex.HomComplex.Cochain.ofHom
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map (0 : K ⟶ L)))) = 0
  rw [Functor.map_zero, CochainComplex.HomComplex.Cochain.ofHom_zero]
  exact quotientOriginalCochainElement_zero K L 0

theorem quotientOriginalMorphismElement_comp {K L M : ComplexCategory}
    (f : K ⟶ L) (g : L ⟶ M) :
    quotientCompose (quotientOriginalMorphismElement f)
        (quotientOriginalMorphismElement g) =
      quotientOriginalMorphismElement (f ≫ g) := by
  let fc : (dgHomZModuleCochainComplex K L).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom f.hom
  let gc : (dgHomZModuleCochainComplex L M).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom g.hom
  have hcomp := quotientOriginalCochainElement_comp K L M gc fc
  have hdeg : Int.add_comm (0 : ℤ) 0 = rfl := Subsingleton.elim _ _
  rw [hdeg, eqToHom_refl] at hcomp
  change quotientCompose (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement g) =
    quotientOriginalCochainElement
      ((dgCochainCompTensorReversed K L M rfl).hom (gc ⊗ₜ[ℤ] fc)) at hcomp
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  rw [hcomp]
  unfold quotientOriginalCochainElement quotientOriginalMorphismElement fc gc
  congr 2
  exact (CochainComplex.HomComplex.Cochain.ofHom_comp f.hom g.hom).symm

theorem correctedQuotientDGMorphism_comp {K L M : ComplexCategory}
    (f : K ⟶ L) (g : L ⟶ M) :
    correctedQuotientDGMorphism f ≫ correctedQuotientDGMorphism g =
      correctedQuotientDGMorphism (f ≫ g) := by
  unfold correctedQuotientDGMorphism
  rw [correctedQuotientDGMorphismOfClosed_comp]
  congr 1
  exact quotientOriginalMorphismElement_comp f g

/-- The enriched mapping-space path in `CorrectedQuotientDGSimplicialCategory` from the zero
morphism `0 : K ⟶ Cone(f)` to the composite `f ≫ dgMappingConeInr f`, realized via Dold--Kan
from the degree-minus-one quotient cone inclusion `quotientConeInl f`. -/
def correctedQuotientDGMappingConeNullhomotopyPath
    {K L : ComplexCategory} (f : K ⟶ L) :
    SSet.Edge
      (SimplicialCategory.homEquiv'
        (correctedQuotientDGObject K)
        (correctedQuotientDGObject (dgMappingConeObject f))
        (correctedQuotientDGMorphism (0 : K ⟶ dgMappingConeObject f)))
      ((SimplicialCategory.sHomComp
        (correctedQuotientDGObject K)
        (correctedQuotientDGObject L)
        (correctedQuotientDGObject (dgMappingConeObject f))).app (op ⦋0⦌)
          (SimplicialCategory.homEquiv'
            (correctedQuotientDGObject K) (correctedQuotientDGObject L)
            (correctedQuotientDGMorphism f),
           SimplicialCategory.homEquiv'
            (correctedQuotientDGObject L) (correctedQuotientDGObject (dgMappingConeObject f))
            (correctedQuotientDGMorphism (dgMappingConeInr f)))) := by
  have htarget :
      quotientOriginalMorphismElement (0 : K ⟶ dgMappingConeObject f) +
          quotientDGHomotopyBoundary K (dgMappingConeObject f) (quotientConeInl f) =
        quotientCompose (quotientOriginalMorphismElement f)
          (quotientOriginalMorphismElement (dgMappingConeInr f)) := by
    rw [quotientOriginalMorphismElement_zero, zero_add]
    unfold quotientDGHomotopyBoundary
    rw [quotientConeInl_d]
    have hcast := quotientGradedModule_cast_eq K (dgMappingConeObject f)
      (show (0 : ℤ) + 0 = -1 + 1 by omega) rfl
      (quotientCompose (quotientOriginalMorphismElement f) (quotientConeInr f))
    rw [hcast]
    rfl
  let e := quotientDGHomotopyEdgeTo K (dgMappingConeObject f)
    (quotientOriginalMorphismElement (0 : K ⟶ dgMappingConeObject f))
    (quotientCompose (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement (dgMappingConeInr f)))
    (quotientOriginalMorphismElement_closed (0 : K ⟶ dgMappingConeObject f))
    (quotientCompose_closed K L (dgMappingConeObject f)
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement (dgMappingConeInr f))
      (quotientOriginalMorphismElement_closed f)
      (quotientOriginalMorphismElement_closed (dgMappingConeInr f)))
    (quotientConeInl f)
    htarget
  refine SSet.Edge.castEndpoints ?_ ?_ e
  · exact correctedQuotientDGMorphismOfClosed_homEquiv K (dgMappingConeObject f)
      (quotientOriginalMorphismElement (0 : K ⟶ dgMappingConeObject f))
      (quotientOriginalMorphismElement_closed (0 : K ⟶ dgMappingConeObject f))
  · exact correctedQuotientDG_homEquiv_comp K L (dgMappingConeObject f)
      (quotientOriginalMorphismElement f)
      (quotientOriginalMorphismElement (dgMappingConeInr f))
      (quotientOriginalMorphismElement_closed f)
      (quotientOriginalMorphismElement_closed (dgMappingConeInr f))

/-- Upper coherent triangle data `K --f--> L --inr f--> Cone(f)` with long edge `0 : K ⟶ Cone(f)`
in `CorrectedQuotientDGSimplicialCategory`. -/
def correctedQuotientDGMappingConeUpperTriangleData
    {K L : ComplexCategory} (f : K ⟶ L) :
    TriangleData CorrectedQuotientDGSimplicialCategory where
  X₀ := correctedQuotientDGObject K
  X₁ := correctedQuotientDGObject L
  X₂ := correctedQuotientDGObject (dgMappingConeObject f)
  f₀₁ := correctedQuotientDGMorphism f
  f₁₂ := correctedQuotientDGMorphism (dgMappingConeInr f)
  f₀₂ := correctedQuotientDGMorphism (0 : K ⟶ dgMappingConeObject f)
  path := correctedQuotientDGMappingConeNullhomotopyPath f

/-- Lower coherent triangle data `K --0--> 0 --0--> M` with long edge `0 : K ⟶ M` in
`CorrectedQuotientDGSimplicialCategory`. -/
def correctedQuotientDGZeroFactorTriangleData (K M : ComplexCategory) :
    TriangleData CorrectedQuotientDGSimplicialCategory where
  X₀ := correctedQuotientDGObject K
  X₁ := correctedQuotientDGObject (0 : ComplexCategory)
  X₂ := correctedQuotientDGObject M
  f₀₁ := correctedQuotientDGMorphism (0 : K ⟶ 0)
  f₁₂ := correctedQuotientDGMorphism (0 : 0 ⟶ M)
  f₀₂ := correctedQuotientDGMorphism (0 : K ⟶ M)
  path := by
    refine SSet.Edge.castEndpoints rfl ?_ (SSet.Edge.id _)
    have h1 := correctedQuotientDG_homEquiv_comp K (0 : ComplexCategory) M
      (quotientOriginalMorphismElement (0 : K ⟶ 0))
      (quotientOriginalMorphismElement (0 : 0 ⟶ M))
      (quotientOriginalMorphismElement_closed (0 : K ⟶ 0))
      (quotientOriginalMorphismElement_closed (0 : 0 ⟶ M))
    have h2 := correctedQuotientDGMorphismOfClosed_homEquiv K M
      (quotientOriginalMorphismElement (0 : K ⟶ M))
      (quotientOriginalMorphismElement_closed (0 : K ⟶ M))
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    simpa using (quotientOriginalMorphismElement_comp (0 : K ⟶ 0) (0 : 0 ⟶ M))

/-- The upper coherent `2`-simplex of the mapping-cone square in `correctedQuotientDGQCat`. -/
def correctedQuotientDGMappingConeUpperSimplex {K L : ComplexCategory} (f : K ⟶ L) :
    correctedQuotientDGQCat.obj _⦋2⦌ :=
  TriangleData.coherentSimplex CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingConeUpperTriangleData f)

/-- The lower coherent `2`-simplex factoring `0 : K ⟶ M` through the zero object in
`correctedQuotientDGQCat`. -/
def correctedQuotientDGZeroFactorSimplex (K M : ComplexCategory) :
    correctedQuotientDGQCat.obj _⦋2⦌ :=
  TriangleData.coherentSimplex CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGZeroFactorTriangleData K M)

theorem correctedQuotientDGMappingConeUpperSimplex_delta_one
    {K L : ComplexCategory} (f : K ⟶ L) :
    correctedQuotientDGQCat.obj.δ (1 : Fin 3)
        (correctedQuotientDGMappingConeUpperSimplex f) =
      TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGMorphism (0 : K ⟶ dgMappingConeObject f)) :=
  TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingConeUpperTriangleData f)

theorem correctedQuotientDGZeroFactorSimplex_delta_one (K M : ComplexCategory) :
    correctedQuotientDGQCat.obj.δ (1 : Fin 3)
        (correctedQuotientDGZeroFactorSimplex K M) =
      TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGMorphism (0 : K ⟶ M)) :=
  TriangleData.coherentSimplex_delta_one CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGZeroFactorTriangleData K M)

/-- The explicit mapping-cone cofiber square diagram `SquareShape ⟶ correctedQuotientDGQCat.obj`
for any bounded-complex morphism `f : K ⟶ L`:
```
K --f--> L
|        |
0      inr f
v        v
0 --0--> Cone(f)
```
-/
def correctedQuotientDGMappingConeSquareDiagram {K L : ComplexCategory} (f : K ⟶ L) :
    SquareShape.{1} ⟶ correctedQuotientDGQCat.obj :=
  squareDiagramOfTriangles
    (correctedQuotientDGMappingConeUpperSimplex f)
    (correctedQuotientDGZeroFactorSimplex K (dgMappingConeObject f))
    ((correctedQuotientDGMappingConeUpperSimplex_delta_one f).trans
      (correctedQuotientDGZeroFactorSimplex_delta_one K (dgMappingConeObject f)).symm)

/-- The explicit mapping-cone cofiber square as a vertex of the square functor quasicategory
`functorQCat SquareShape correctedQuotientDGQCat _`. -/
def correctedQuotientDGMappingConeSquare {K L : ComplexCategory} (f : K ⟶ L) :
    (functorQCat SquareShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌ :=
  squareVertexOfTriangles correctedQuotientDGQCat
    (correctedQuotientDGMappingConeUpperSimplex f)
    (correctedQuotientDGZeroFactorSimplex K (dgMappingConeObject f))
    ((correctedQuotientDGMappingConeUpperSimplex_delta_one f).trans
      (correctedQuotientDGZeroFactorSimplex_delta_one K (dgMappingConeObject f)).symm)

/-- The left leg of the `pushoutRestriction` of `correctedQuotientDGMappingConeSquare f` is the
coherent edge of `f`. -/
theorem correctedQuotientDGMappingConeSquare_pushout_left {K L : ComplexCategory} (f : K ⟶ L) :
    pushoutCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingConeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism f)) := by
  rw [correctedQuotientDGMappingConeSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingConeUpperTriangleData f)

/-- The right leg of the `pushoutRestriction` of `correctedQuotientDGMappingConeSquare f` is the
coherent zero edge `K ⟶ 0`. -/
theorem correctedQuotientDGMappingConeSquare_pushout_right {K L : ComplexCategory} (f : K ⟶ L) :
    pushoutCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pushoutRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingConeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (0 : K ⟶ 0))) := by
  rw [correctedQuotientDGMappingConeSquare,
    functorQCatDiagramOfVertex_pushoutRestriction_squareVertexOfTriangles,
    pushoutCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_two CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGZeroFactorTriangleData K (dgMappingConeObject f))

/-- The left leg of the `pullbackRestriction` of `correctedQuotientDGMappingConeSquare f` is the
coherent edge of `dgMappingConeInr f`. -/
theorem correctedQuotientDGMappingConeSquare_pullback_left {K L : ComplexCategory} (f : K ⟶ L) :
    pullbackCornerLeftInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingConeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (dgMappingConeInr f))) := by
  rw [correctedQuotientDGMappingConeSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_left_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGMappingConeUpperTriangleData f)

/-- The right leg of the `pullbackRestriction` of `correctedQuotientDGMappingConeSquare f` is the
coherent zero edge `0 ⟶ Cone(f)`. -/
theorem correctedQuotientDGMappingConeSquare_pullback_right {K L : ComplexCategory} (f : K ⟶ L) :
    pullbackCornerRightInclusion.{1} ≫
        functorQCatDiagramOfVertex correctedQuotientDGQCat
          (mapVertex
            (pullbackRestriction correctedQuotientDGQCat
              (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat))
            (correctedQuotientDGMappingConeSquare f)) =
      SSet.yonedaEquiv.symm
        (TriangleData.coherentEdgeSimplex CorrectedQuotientDGSimplicialCategory
          (correctedQuotientDGMorphism (0 : 0 ⟶ dgMappingConeObject f))) := by
  rw [correctedQuotientDGMappingConeSquare,
    functorQCatDiagramOfVertex_pullbackRestriction_squareVertexOfTriangles,
    pullbackCorner_right_of_squareDiagramOfTriangles]
  congr 1
  exact TriangleData.coherentSimplex_delta_zero CorrectedQuotientDGSimplicialCategory
    (correctedQuotientDGZeroFactorTriangleData K (dgMappingConeObject f))

/-- The shifted mapping-cone square in `correctedQuotientDGQCat` obtained by postcomposing
`correctedQuotientDGMappingConeSquare f` with the enriched shift `a : ℤ` (in particular `a = -1`
gives the unshifted/fiber square and `a = 1` gives the shifted cofiber square). -/
def correctedQuotientDGShiftedMappingConeSquare (a : ℤ)
    {K L : ComplexCategory} (f : K ⟶ L) :
    (functorQCat SquareShape.{1} correctedQuotientDGQCat
      (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌ :=
  ((ihom SquareShape.{1}).map (correctedQuotientDGShiftNerveMap a)).app (op ⦋0⦌)
    (correctedQuotientDGMappingConeSquare f)

/-- Naturality of the quotient mapping-cone coherence `quotientConeInl` under a commutative square
`sq : f ⟶ g` in `Arrow ComplexCategory`. -/
theorem quotientConeInl_naturality {f g : Arrow ComplexCategory} (sq : f ⟶ g) :
    (eqToHom (congrArg (quotientGradedModule f.left (dgMappingConeObject g.hom))
      (show (-1 : ℤ) + 0 = -1 by omega))).hom
      (quotientCompose (quotientConeInl f.hom)
        (quotientOriginalMorphismElement (dgMappingConeMap sq))) =
    (eqToHom (congrArg (quotientGradedModule f.left (dgMappingConeObject g.hom))
      (show (0 : ℤ) + (-1) = -1 by omega))).hom
      (quotientCompose (quotientOriginalMorphismElement sq.left)
        (quotientConeInl g.hom)) := by
  have h1 := quotientOriginalCochainElement_comp f.left (dgMappingConeObject f.hom)
    (dgMappingConeObject g.hom)
    (CochainComplex.HomComplex.Cochain.ofHom
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map (dgMappingConeMap sq)))
    (dgMappingConeInl f.hom)
  have h2 := quotientOriginalCochainElement_comp f.left g.left (dgMappingConeObject g.hom)
    (dgMappingConeInl g.hom)
    (CochainComplex.HomComplex.Cochain.ofHom
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map sq.left))
  rw [dgCochainCompTensorReversed_tmul] at h1 h2
  have hnat := dgMappingConeInl_naturality sq
  have hL : (eqToHom (congrArg (quotientGradedModule f.left (dgMappingConeObject g.hom))
      (show (-1 : ℤ) + 0 = -1 by omega))).hom
      (quotientCompose (quotientConeInl f.hom)
        (quotientOriginalMorphismElement (dgMappingConeMap sq))) =
    quotientOriginalCochainElement
      ((dgMappingConeInl f.hom).comp
        (CochainComplex.HomComplex.Cochain.ofHom
          ((boundedCochainComplex MetrizableLCA.{0}).ι.map (dgMappingConeMap sq)))
        (add_zero (-1))) := by
    exact (quotientGradedModule_cast_eq f.left (dgMappingConeObject g.hom)
      (show (-1 : ℤ) + 0 = -1 by omega)
      (Int.add_comm (-1 : ℤ) 0)
      (quotientCompose (quotientConeInl f.hom)
        (quotientOriginalMorphismElement (dgMappingConeMap sq)))).trans h1
  have hR :=
    (quotientGradedModule_cast_eq f.left (dgMappingConeObject g.hom)
      (show (0 : ℤ) + (-1) = -1 by omega)
      (Int.add_comm (0 : ℤ) (-1))
      (quotientCompose (quotientOriginalMorphismElement sq.left)
        (quotientConeInl g.hom))).trans h2
  rw [hL, hR, hnat]

/-! ### Quotient-level enriched mapping-cone path-fiber pullback -/

/-- The cone inclusion followed by the second projection vanishes in the quotient. -/
theorem quotientConeInl_comp_snd {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCompose (quotientConeInl f) (quotientConeSnd f) = 0 := by
  let inlC : (dgHomZModuleCochainComplex K (dgMappingConeObject f)).X (-1) :=
    dgMappingConeInl f
  let sndC : (dgHomZModuleCochainComplex (dgMappingConeObject f) L).X 0 :=
    CochainComplex.mappingCone.snd
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)
  have hcomp := quotientOriginalCochainElement_comp
    K (dgMappingConeObject f) L sndC inlC
  have hdeg : Int.add_comm (-1 : ℤ) 0 = rfl := Subsingleton.elim _ _
  rw [hdeg, eqToHom_refl] at hcomp
  change quotientCompose (quotientConeInl f) (quotientConeSnd f) =
    quotientOriginalCochainElement
      ((dgCochainCompTensorReversed K (dgMappingConeObject f) L rfl).hom
        (sndC ⊗ₜ[ℤ] inlC)) at hcomp
  rw [dgCochainCompTensorReversed_tmul] at hcomp
  have hz : inlC.comp sndC (add_zero (-1)) = 0 :=
    CochainComplex.mappingCone.inl_snd
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)
  rw [hz] at hcomp
  exact hcomp.trans (quotientOriginalCochainElement_zero K L (-1))

/-- The quotient mapping-cone identity decomposes as `fst ≫ inl + snd ≫ inr`. -/
theorem quotientConeFst_comp_inl_add_snd_comp_inr {K L : ComplexCategory} (f : K ⟶ L) :
    (eqToHom (congrArg (quotientGradedModule (dgMappingConeObject f) (dgMappingConeObject f))
      (show (1 : ℤ) + (-1) = 0 by omega))).hom
      (quotientCompose (quotientConeFst f) (quotientConeInl f)) +
    (eqToHom (congrArg (quotientGradedModule (dgMappingConeObject f) (dgMappingConeObject f))
      (add_zero (0 : ℤ)))).hom
      (quotientCompose (quotientConeSnd f) (quotientConeInr f)) =
      quotientIdentityElement (dgMappingConeObject f) := by
  let C := dgMappingConeObject f
  let fstC : (dgHomZModuleCochainComplex C K).X 1 :=
    (CochainComplex.mappingCone.fst
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)).1
  let inlC : (dgHomZModuleCochainComplex K C).X (-1) := dgMappingConeInl f
  let sndC : (dgHomZModuleCochainComplex C L).X 0 :=
    CochainComplex.mappingCone.snd
      ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)
  let inrC : (dgHomZModuleCochainComplex L C).X 0 :=
    CochainComplex.HomComplex.Cochain.ofHom (dgMappingConeInr f).hom
  have h1 := quotientOriginalCochainElement_comp C K C inlC fstC
  rw [dgCochainCompTensorReversed_tmul] at h1
  have h1' : (eqToHom (congrArg (quotientGradedModule C C)
      (show (1 : ℤ) + (-1) = 0 by omega))).hom
      (quotientCompose (quotientConeFst f) (quotientConeInl f)) =
    quotientOriginalCochainElement (fstC.comp inlC (add_neg_cancel 1)) := by
    have hcast := quotientGradedModule_cast_eq C C
      (show (1 : ℤ) + (-1) = 0 by omega)
      (Int.add_comm (1 : ℤ) (-1))
      (quotientCompose (quotientConeFst f) (quotientConeInl f))
    exact hcast.trans h1
  have h2 := quotientOriginalCochainElement_comp C L C inrC sndC
  rw [dgCochainCompTensorReversed_tmul] at h2
  have h2' : (eqToHom (congrArg (quotientGradedModule C C) (add_zero (0 : ℤ)))).hom
      (quotientCompose (quotientConeSnd f) (quotientConeInr f)) =
      quotientOriginalCochainElement (sndC.comp inrC (add_zero 0)) := by
    exact (quotientGradedModule_cast_eq C C (add_zero (0 : ℤ)) (Int.add_comm (0 : ℤ) 0)
      (quotientCompose (quotientConeSnd f) (quotientConeInr f))).trans h2
  rw [h1', h2']
  have hinr : (dgMappingConeInr f).hom = CochainComplex.mappingCone.inr f.hom := by
    simpa using boundedInclusion_map_dgMappingConeInr f
  have hsum := CochainComplex.mappingCone.id
    ((boundedCochainComplex MetrizableLCA.{0}).ι.map f)
  have hadd :
      quotientOriginalCochainElement (fstC.comp inlC (add_neg_cancel 1)) +
        quotientOriginalCochainElement (sndC.comp inrC (add_zero 0)) =
      quotientOriginalCochainElement
        (fstC.comp inlC (add_neg_cancel 1) + sndC.comp inrC (add_zero 0)) := by
    unfold quotientOriginalCochainElement
    exact (map_add (originalHomInclusion C C 0).hom _ _).symm
  rw [hadd]
  change quotientOriginalCochainElement
      (fstC.comp inlC (add_neg_cancel 1) + sndC.comp inrC (add_zero 0)) =
    quotientOriginalCochainElement (identityCochain C)
  congr 1
  dsimp only [fstC, inlC, sndC, inrC, identityCochain, dgMappingConeInl]
  rw [hinr]
  exact hsum

private theorem quotientCompose_assoc_cast
    (W X Y Z : ComplexCategory) (p q r qr pq s : ℤ)
    (hqr : q + r = qr) (hpq : p + q = pq)
    (hs1 : p + qr = s) (hs2 : pq + r = s)
    (x : quotientGradedModule W X p)
    (y : quotientGradedModule X Y q)
    (z : quotientGradedModule Y Z r) :
    (eqToHom (congrArg (quotientGradedModule W Z) hs1)).hom
      (quotientCompositionMap W X Z p qr x
        ((eqToHom (congrArg (quotientGradedModule X Z) hqr)).hom
          (quotientCompositionMap X Y Z q r y z))) =
    (eqToHom (congrArg (quotientGradedModule W Z) hs2)).hom
      (quotientCompositionMap W Y Z pq r
        ((eqToHom (congrArg (quotientGradedModule W Y) hpq)).hom
          (quotientCompositionMap W X Y p q x y)) z) := by
  cases hqr
  cases hpq
  cases hs2
  have hassoc := quotientCompositionMap_assoc W X Y Z p q r x y z
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  rw [← hassoc]
  have h :
      (eqToHom (congrArg (quotientGradedModule W Z) hs1)).hom
        ((eqToHom (congrArg (quotientGradedModule W Z) (Int.add_assoc p q r))).hom
          (quotientCompositionMap W Y Z (p + q) r
            (quotientCompositionMap W X Y p q x y) z)) =
      (eqToHom (congrArg (quotientGradedModule W Z) (rfl : (p + q) + r = (p + q) + r))).hom
        (quotientCompositionMap W Y Z (p + q) r
          (quotientCompositionMap W X Y p q x y) z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans]
  rw [h, eqToHom_refl]
  rfl

/-- Precomposition on `quotientCoefficientCochainComplex` by a closed degree-zero quotient element. -/
def quotientPrecompositionMap
    (X Y T : ComplexCategory)
    (u : quotientGradedModule X Y 0)
    (hu : (quotientTotalDifferential X Y 0).hom u = 0) :
    quotientCoefficientCochainComplex Y T ⟶ quotientCoefficientCochainComplex X T where
  f n := ModuleCat.ofHom
    (quotientLinearMapChangeScalars
      ((eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add n))).hom.comp
        (quotientCompositionMap X Y T 0 n u)))
  comm' i j hij := by
    cases hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    let α0 : quotientGradedModule Y T i := α.down
    rw [quotientCoefficientCochainComplex_d_succ, quotientCoefficientCochainComplex_d_succ]
    apply ULift.down_injective
    symm
    change (eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add (i + 1)))).hom
        (quotientCompositionMap X Y T 0 (i + 1) u ((quotientTotalDifferential Y T i).hom α0)) =
      (quotientTotalDifferential X T i).hom
        ((eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add i))).hom
          (quotientCompositionMap X Y T 0 i u α0))
    have hleib := quotientCompositionMap_d X Y T 0 i u α0
    simp only [hu, LinearMap.zero_apply, map_zero, Units.smul_def,
      zsmul_zero, add_zero] at hleib
    have hd_eqToHom : ∀ (a b : ℤ) (hab : a = b),
        quotientTotalDifferential X T a ≫
          eqToHom (congrArg (quotientGradedModule X T) (congrArg (· + 1) hab)) =
        eqToHom (congrArg (quotientGradedModule X T) hab) ≫
          quotientTotalDifferential X T b := by
      intro a b hab
      subst hab
      simp
    have hcomm := congrArg (fun f ↦ f.hom (quotientCompositionMap X Y T 0 i u α0))
      (hd_eqToHom (0 + i) i (Int.zero_add i))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    have hcast :
        (eqToHom (congrArg (quotientGradedModule X T) (Int.zero_add (i + 1)))).hom
          (quotientCompositionMap X Y T 0 (i + 1) u ((quotientTotalDifferential Y T i).hom α0)) =
        (eqToHom (congrArg (quotientGradedModule X T)
          (show (0 + i) + 1 = i + 1 by omega))).hom
          ((eqToHom (congrArg (quotientGradedModule X T) (rightLeibnizDegreeEq 0 i))).hom
            (quotientCompositionMap X Y T 0 (i + 1) u ((quotientTotalDifferential Y T i).hom α0))) := by
      have htrans : ∀ (a b c : ℤ) (hab : a = b) (hbc : b = c) (x : quotientGradedModule X T a),
          (eqToHom (congrArg (quotientGradedModule X T) (hab.trans hbc))).hom x =
            (eqToHom (congrArg (quotientGradedModule X T) hbc)).hom
              ((eqToHom (congrArg (quotientGradedModule X T) hab)).hom x) := by
        intro a b c hab hbc x
        subst hab
        subst hbc
        rfl
      exact htrans _ _ _ (rightLeibnizDegreeEq 0 i) (show (0 + i) + 1 = i + 1 by omega) _
    rw [hcast, ← hleib]
    exact hcomm

/-- Precomposition on `quotientCoefficientCochainComplex` induced by a bounded-complex morphism. -/
def quotientDGPrecomposition
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex L T ⟶ quotientCoefficientCochainComplex K T :=
  quotientPrecompositionMap K L T
    (quotientOriginalMorphismElement f)
    (quotientOriginalMorphismElement_closed f)

theorem quotientDGPrecomposition_comp
    (T : ComplexCategory) {K L M : ComplexCategory} (f : K ⟶ L) (g : L ⟶ M) :
    quotientDGPrecomposition T g ≫ quotientDGPrecomposition T f =
      quotientDGPrecomposition T (f ≫ g) := by
  ext n α
  apply ULift.down_injective
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K L T 0 n (quotientOriginalMorphismElement f)
        ((eqToHom (congrArg (quotientGradedModule L T) (Int.zero_add n))).hom
          (quotientCompositionMap L M T 0 n (quotientOriginalMorphismElement g) α.down))) =
    (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K M T 0 n (quotientOriginalMorphismElement (f ≫ g)) α.down)
  rw [quotientCompose_assoc_cast K L M T 0 0 n n 0 n (Int.zero_add n) rfl
    (Int.zero_add n) (Int.zero_add n)]
  simp only [eqToHom_refl, ModuleCat.hom_id]
  change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
      (quotientCompositionMap K M T 0 n
        (quotientCompose (quotientOriginalMorphismElement f) (quotientOriginalMorphismElement g))
        α.down) = _
  rw [quotientOriginalMorphismElement_comp]

/-- Nullhomotopy of the composite precomposition `(inr f)* ≫ f*` on
`quotientCoefficientCochainComplex`, given at degree `n` by `(-1)^n • (inl f ≫ ·)`. -/
def quotientMappingConePrecompositionNullhomotopy
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    Homotopy
      (quotientDGPrecomposition T (dgMappingConeInr f) ≫ quotientDGPrecomposition T f)
      0 where
  hom n m :=
    if h : m = n - 1 then
      ModuleCat.ofHom
        (quotientLinearMapChangeScalars
          (n.negOnePow •
            ((eqToHom (congrArg (quotientGradedModule K T)
              (show (-1 : ℤ) + n = m by omega))).hom.comp
              (quotientCompositionMap K (dgMappingConeObject f) T (-1) n (quotientConeInl f)))))
    else 0
  zero n m hnm := by
    dsimp [ComplexShape.up] at hnm
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  comm n := by
    have hrel_prev : (ComplexShape.up ℤ).Rel (n - 1) n := by dsimp; omega
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by rfl),
      prevD_eq _ hrel_prev]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    let α0 : quotientGradedModule (dgMappingConeObject f) T n := α.down
    have hd_prev : ∀ (m k : ℤ) (hmk : m + 1 = k),
        (quotientCoefficientCochainComplex K T).d m k =
          (quotientCoefficientCochainComplex K T).d m (m + 1) ≫
            eqToHom (congrArg (quotientCoefficientCochainComplex K T).X hmk) := by
      intro m k hmk
      subst hmk
      simp
    have heqToHom_down : ∀ (a b : ℤ) (hab : a = b) (x : (quotientCoefficientCochainComplex K T).X a),
        ((eqToHom (congrArg (quotientCoefficientCochainComplex K T).X hab)).hom x).down =
          (eqToHom (congrArg (quotientGradedModule K T) hab)).hom x.down := by
      intro a b hab x
      subst hab
      rfl
    rw [quotientDGPrecomposition_comp, hd_prev (n - 1) n (by omega),
      quotientCoefficientCochainComplex_d_succ, quotientCoefficientCochainComplex_d_succ]
    apply ULift.down_injective
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      HomologicalComplex.zero_f_apply, add_zero]
    split_ifs with h1
    · rw [show ∀ (x y : (quotientCoefficientCochainComplex K T).X n), (x + y).down = x.down + y.down from
        fun _ _ ↦ rfl, heqToHom_down]
      change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
          (quotientCompositionMap K (dgMappingConeObject f) T 0 n
            (quotientOriginalMorphismElement (f ≫ dgMappingConeInr f)) α0) =
        (n + 1).negOnePow •
          (eqToHom (congrArg (quotientGradedModule K T) (show (-1 : ℤ) + (n + 1) = n by omega))).hom
            (quotientCompositionMap K (dgMappingConeObject f) T (-1) (n + 1)
              (quotientConeInl f) ((quotientTotalDifferential (dgMappingConeObject f) T n).hom α0)) +
        (eqToHom (congrArg (quotientGradedModule K T) (show (n - 1) + 1 = n by omega))).hom
          ((quotientTotalDifferential K T (n - 1)).hom
            (n.negOnePow •
              (eqToHom (congrArg (quotientGradedModule K T) (show (-1 : ℤ) + n = n - 1 by omega))).hom
                (quotientCompositionMap K (dgMappingConeObject f) T (-1) n
                  (quotientConeInl f) α0)))
      have hleib := quotientCompositionMap_d K (dgMappingConeObject f) T (-1) n
        (quotientConeInl f) α0
      have hd_eqToHom : ∀ (a b : ℤ) (hab : a = b),
          quotientTotalDifferential K T a ≫
            eqToHom (congrArg (quotientGradedModule K T) (congrArg (· + 1) hab)) =
          eqToHom (congrArg (quotientGradedModule K T) hab) ≫
            quotientTotalDifferential K T b := by
        intro a b hab
        subst hab
        simp
      have hcomm := congrArg (fun g ↦ g.hom
          (quotientCompositionMap K (dgMappingConeObject f) T (-1) n (quotientConeInl f) α0))
        (hd_eqToHom (-1 + n) (n - 1) (by omega))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
      simp only [Units.smul_def]
      rw [map_zsmul, ← hcomm, hleib, map_add, Units.smul_def, zsmul_add, map_zsmul,
        ← mul_zsmul, ← Units.val_mul]
      have hsq : ((n.negOnePow * n.negOnePow : ℤˣ) : ℤ) = 1 := by simp
      rw [hsq, one_zsmul]
      have hterm1 :
          ((n + 1).negOnePow : ℤ) •
            (eqToHom (congrArg (quotientGradedModule K T) (show (-1 : ℤ) + (n + 1) = n by omega))).hom
              (quotientCompositionMap K (dgMappingConeObject f) T (-1) (n + 1)
                (quotientConeInl f) ((quotientTotalDifferential (dgMappingConeObject f) T n).hom α0)) +
          (eqToHom (congrArg (quotientGradedModule K T) (show (n - 1) + 1 = n by omega))).hom
            ((n.negOnePow : ℤ) •
              (eqToHom (congrArg (quotientGradedModule K T) (show (-1 + n) + 1 = (n - 1) + 1 by omega))).hom
                ((eqToHom (congrArg (quotientGradedModule K T) (rightLeibnizDegreeEq (-1) n))).hom
                  (quotientCompositionMap K (dgMappingConeObject f) T (-1) (n + 1)
                    (quotientConeInl f) ((quotientTotalDifferential (dgMappingConeObject f) T n).hom α0)))) =
          0 := by
        rw [map_zsmul]
        have hcast2 :
            (eqToHom (congrArg (quotientGradedModule K T) (show (n - 1) + 1 = n by omega))).hom
              ((eqToHom (congrArg (quotientGradedModule K T) (show (-1 + n) + 1 = (n - 1) + 1 by omega))).hom
                ((eqToHom (congrArg (quotientGradedModule K T) (rightLeibnizDegreeEq (-1) n))).hom
                  (quotientCompositionMap K (dgMappingConeObject f) T (-1) (n + 1)
                    (quotientConeInl f) ((quotientTotalDifferential (dgMappingConeObject f) T n).hom α0)))) =
            (eqToHom (congrArg (quotientGradedModule K T) (show (-1 : ℤ) + (n + 1) = n by omega))).hom
              (quotientCompositionMap K (dgMappingConeObject f) T (-1) (n + 1)
                (quotientConeInl f) ((quotientTotalDifferential (dgMappingConeObject f) T n).hom α0)) := by
          have htrans : ∀ (a b c d : ℤ) (hab : a = b) (hbc : b = c) (hcd : c = d)
              (x : quotientGradedModule K T a),
              (eqToHom (congrArg (quotientGradedModule K T) hcd)).hom
                ((eqToHom (congrArg (quotientGradedModule K T) hbc)).hom
                  ((eqToHom (congrArg (quotientGradedModule K T) hab)).hom x)) =
                (eqToHom (congrArg (quotientGradedModule K T) ((hab.trans hbc).trans hcd))).hom x := by
            intro a b c d hab hbc hcd x
            subst hab; subst hbc; subst hcd; rfl
          exact htrans _ _ _ _ (rightLeibnizDegreeEq (-1) n)
            (show (-1 + n) + 1 = (n - 1) + 1 by omega)
            (show (n - 1) + 1 = n by omega) _
        rw [hcast2, Int.negOnePow_succ, Units.val_neg, neg_zsmul, neg_add_cancel]
      rw [map_add]
      rw [← add_assoc, hterm1]
      conv_rhs => rw [zero_add]
      rw [quotientConeInl_d]
      have hcomp := quotientOriginalMorphismElement_comp f (dgMappingConeInr f)
      rw [← hcomp]
      change (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add n))).hom
          (quotientCompositionMap K (dgMappingConeObject f) T 0 n
            (quotientCompositionMap K L (dgMappingConeObject f) 0 0
              (quotientOriginalMorphismElement f) (quotientConeInr f)) α0) =
        (eqToHom (congrArg (quotientGradedModule K T) (show (n - 1) + 1 = n by omega))).hom
          ((eqToHom (congrArg (quotientGradedModule K T) (show (-1 + n) + 1 = (n - 1) + 1 by omega))).hom
            ((eqToHom (congrArg (quotientGradedModule K T) (leftLeibnizDegreeEq (-1) n))).hom
              (quotientCompositionMap K (dgMappingConeObject f) T (-1 + 1) n
                ((eqToHom (congrArg (quotientGradedModule K (dgMappingConeObject f))
                  (show (0 : ℤ) + 0 = -1 + 1 by omega))).hom
                  (quotientCompositionMap K L (dgMappingConeObject f) 0 0
                    (quotientOriginalMorphismElement f) (quotientConeInr f))) α0)))
      have htrans : ∀ (a b c d : ℤ) (hab : a = b) (hbc : b = c) (hcd : c = d)
          (x : quotientGradedModule K T a),
          (eqToHom (congrArg (quotientGradedModule K T) hcd)).hom
            ((eqToHom (congrArg (quotientGradedModule K T) hbc)).hom
              ((eqToHom (congrArg (quotientGradedModule K T) hab)).hom x)) =
            (eqToHom (congrArg (quotientGradedModule K T) ((hab.trans hbc).trans hcd))).hom x := by
        intro a b c d hab hbc hcd x
        subst hab; subst hbc; subst hcd; rfl
      rw [htrans _ _ _ _ (leftLeibnizDegreeEq (-1) n)
        (show (-1 + n) + 1 = (n - 1) + 1 by omega)
        (show (n - 1) + 1 = n by omega)]
      have hcast_in :
          (eqToHom (congrArg (quotientGradedModule K (dgMappingConeObject f))
            (show (0 : ℤ) + 0 = -1 + 1 by omega))).hom
            (quotientCompositionMap K L (dgMappingConeObject f) 0 0
              (quotientOriginalMorphismElement f) (quotientConeInr f)) =
          quotientCompositionMap K L (dgMappingConeObject f) 0 0
            (quotientOriginalMorphismElement f) (quotientConeInr f) := by
        rfl
      rw [hcast_in]
      rfl
      · omega
    · exact absurd (show n = (n + 1) - 1 by omega) h1

/-- The cochain path object of `quotientCoefficientCochainComplex K T`. -/
abbrev quotientPrecompositionPathObject (T K : ComplexCategory) :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ :=
  (quotientCoefficientCochainComplex K T).pathObject

/-- The map `C(L, T) ⟶ C(K, T) × C(K, T)` given by `(f*, 0)`. -/
def quotientPrecompositionZeroEndpoints
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex L T ⟶
      quotientCoefficientCochainComplex K T ⨯ quotientCoefficientCochainComplex K T :=
  Limits.prod.lift (quotientDGPrecomposition T f) 0

/-- The endpoint evaluation map `Path(C(K, T)) ⟶ C(K, T) × C(K, T)`. -/
def quotientPrecompositionPathEndpoints (T K : ComplexCategory) :
    quotientPrecompositionPathObject T K ⟶
      quotientCoefficientCochainComplex K T ⨯ quotientCoefficientCochainComplex K T :=
  Limits.prod.lift
    (HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex K T))
    (HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex K T))

/-- The path-fiber pullback of `quotientDGPrecomposition T f` against `0`. -/
abbrev quotientPrecompositionPathFiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ :=
  Limits.pullback (quotientPrecompositionZeroEndpoints T f)
    (quotientPrecompositionPathEndpoints T K)

theorem quotientPrecompositionPathFiber_isPullback
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
        (quotientPrecompositionPathEndpoints T K))
      (Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
        (quotientPrecompositionPathEndpoints T K))
      (quotientPrecompositionZeroEndpoints T f)
      (quotientPrecompositionPathEndpoints T K) :=
  IsPullback.of_hasPullback _ _

/-- The path-object lift of the quotient mapping-cone nullhomotopy. -/
def quotientMappingConeHomToPathObject
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex (dgMappingConeObject f) T ⟶
      quotientPrecompositionPathObject T K :=
  HomologicalComplex.pathObject.lift
    (quotientDGPrecomposition T (dgMappingConeInr f) ≫ quotientDGPrecomposition T f)
    0
    (quotientMappingConePrecompositionNullhomotopy T f)

/-- The canonical comparison morphism from `quotientCoefficientCochainComplex (Cone f) T` to the
path-fiber pullback of `f*`. -/
def quotientMappingConeHomToPathFiber
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex (dgMappingConeObject f) T ⟶
      quotientPrecompositionPathFiber T f :=
  Limits.pullback.lift
    (quotientDGPrecomposition T (dgMappingConeInr f))
    (quotientMappingConeHomToPathObject T f)
    (by
      apply Limits.prod.hom_ext
      · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
          quotientMappingConeHomToPathObject]
      · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
          quotientMappingConeHomToPathObject])

/-- The homotopy coordinate projection from `C.pathObject.X n` to `C.X (n - 1)` for
`QuotientCoefficientRing`-module cochain complexes. -/
private def quotientPathObjectHomotopyCoordinate
    (C : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ) (n : ℤ) :
    C.pathObject.X n ⟶ C.X (n - 1) := by
  letI : DecidableRel (ComplexShape.up ℤ).symm.Rel :=
    (ComplexShape.up ℤ).decidableRelSymm
  exact (HomologicalComplex.cylinder.inlX C.op (n - 1) n (by simp)).unop

private theorem quotientPathObject_lift_homotopyCoordinate
    {A C : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ}
    (f g : A ⟶ C) (h : Homotopy f g) (n : ℤ) :
    (HomologicalComplex.pathObject.lift f g h).f n ≫
        quotientPathObjectHomotopyCoordinate C n =
      h.hom n (n - 1) := by
  let : DecidableRel (ComplexShape.up ℤ).symm.Rel :=
    (ComplexShape.up ℤ).decidableRelSymm
  apply Quiver.Hom.op_inj
  simp [HomologicalComplex.pathObject.lift, quotientPathObjectHomotopyCoordinate,
    HomologicalComplex.cylinder.inlX, HomologicalComplex.cylinder.desc,
    HomologicalComplex.homotopyCofiber.inlX_desc_f,
    Homotopy.trans, Homotopy.ofEq, Homotopy.equivSubZero]

private theorem quotientPathObject_X_hom_ext
    (C : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ) (n : ℤ)
    {A : ModuleCat.{1} QuotientCoefficientRing} {x y : A ⟶ C.pathObject.X n}
    (hc : x ≫ quotientPathObjectHomotopyCoordinate C n =
      y ≫ quotientPathObjectHomotopyCoordinate C n)
    (h₀ : x ≫ (HomologicalComplex.pathObject.π₀ C).f n =
      y ≫ (HomologicalComplex.pathObject.π₀ C).f n)
    (h₁ : x ≫ (HomologicalComplex.pathObject.π₁ C).f n =
      y ≫ (HomologicalComplex.pathObject.π₁ C).f n) :
    x = y := by
  let : DecidableRel (ComplexShape.up ℤ).symm.Rel :=
    (ComplexShape.up ℤ).decidableRelSymm
  apply Quiver.Hom.op_inj
  dsimp [HomologicalComplex.pathObject, quotientPathObjectHomotopyCoordinate] at *
  apply HomologicalComplex.homotopyCofiber.ext_from_X
  · exact congrArg Quiver.Hom.op hc
  · rw [← cancel_epi (HomologicalComplex.biprodXIso C.op C.op n).inv]
    apply Limits.biprod.hom_ext'
    · simp only [HomologicalComplex.inl_biprodXIso_inv_assoc]
      simpa [HomologicalComplex.pathObject.π₀,
          HomologicalComplex.cylinder.ι₀, HomologicalComplex.homotopyCofiber.inr,
          HomologicalComplex.pathObject, Category.assoc] using
        congrArg Quiver.Hom.op h₀
    · simp only [HomologicalComplex.inr_biprodXIso_inv_assoc]
      simpa [HomologicalComplex.pathObject.π₁,
          HomologicalComplex.cylinder.ι₁, HomologicalComplex.homotopyCofiber.inr,
          HomologicalComplex.pathObject, Category.assoc] using
        congrArg Quiver.Hom.op h₁

private def quotientModuleElementHom
    {M : ModuleCat.{1} QuotientCoefficientRing} (x : M) :
    ModuleCat.of QuotientCoefficientRing QuotientCoefficientRing ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton QuotientCoefficientRing M x)

private theorem quotientModuleElementHom_injective
    {M : ModuleCat.{1} QuotientCoefficientRing} {x y : M}
    (h : quotientModuleElementHom x = quotientModuleElementHom y) : x = y := by
  have h1 := congrArg (fun f ↦ f.hom (1 : QuotientCoefficientRing)) h
  simpa [quotientModuleElementHom] using h1

private theorem quotientModuleElementHom_comp
    {M N : ModuleCat.{1} QuotientCoefficientRing} (f : M ⟶ N) (x : M) :
    quotientModuleElementHom x ≫ f = quotientModuleElementHom (f.hom x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  simp [quotientModuleElementHom]

/-- Degreewise linear equivalence between `quotientCoefficientCochainComplex (Cone f) T` and the
path-fiber pullback of `f*`. -/
def quotientMappingConeHomToPathFiberLinearEquiv
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) (n : ℤ) :
    (quotientCoefficientCochainComplex (dgMappingConeObject f) T).X n ≃ₗ[QuotientCoefficientRing]
      (quotientPrecompositionPathFiber T f).X n where
  toFun α := ((quotientMappingConeHomToPathFiber T f).f n).hom α
  map_add' α β := ((quotientMappingConeHomToPathFiber T f).f n).hom.map_add α β
  map_smul' r α := ((quotientMappingConeHomToPathFiber T f).f n).hom.map_smul r α
  invFun x :=
    let β := ((Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
      (quotientPrecompositionPathEndpoints T K)).f n).hom x
    let h := n.negOnePow •
      (((Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
        (quotientPrecompositionPathEndpoints T K)).f n ≫
        quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom x)
    ULift.up
      ((eqToHom (congrArg (quotientGradedModule (dgMappingConeObject f) T)
        (show (1 : ℤ) + (n - 1) = n by omega))).hom
        (quotientCompose (quotientConeFst f) h.down) +
      (eqToHom (congrArg (quotientGradedModule (dgMappingConeObject f) T)
        (Int.zero_add n))).hom
        (quotientCompose (quotientConeSnd f) β.down))
  left_inv α := by
    apply ULift.down_injective
    let C := dgMappingConeObject f
    have hfst_eq :
        ((Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
          (quotientPrecompositionPathEndpoints T K)).f n).hom
            (((quotientMappingConeHomToPathFiber T f).f n).hom α) =
        ULift.up ((eqToHom (congrArg (quotientGradedModule L T) (Int.zero_add n))).hom
          (quotientCompose (quotientConeInr f) α.down)) := by
      have h := congrArg (fun z ↦ (z.f n).hom α)
        (Limits.pullback.lift_fst
          (f := quotientPrecompositionZeroEndpoints T f)
          (g := quotientPrecompositionPathEndpoints T K)
          (quotientDGPrecomposition T (dgMappingConeInr f))
          (quotientMappingConeHomToPathObject T f)
          (by
            apply Limits.prod.hom_ext
            · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                quotientMappingConeHomToPathObject]
            · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                quotientMappingConeHomToPathObject]))
      exact h
    have hsnd_eq :
        (((Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
          (quotientPrecompositionPathEndpoints T K)).f n ≫
          quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom
            (((quotientMappingConeHomToPathFiber T f).f n).hom α)) =
        ULift.up (n.negOnePow •
          (eqToHom (congrArg (quotientGradedModule K T)
            (show (-1 : ℤ) + n = n - 1 by omega))).hom
            (quotientCompose (quotientConeInl f) α.down)) := by
      have h := congrArg (fun z ↦ (z.f n ≫
          quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom α)
        (Limits.pullback.lift_snd
          (f := quotientPrecompositionZeroEndpoints T f)
          (g := quotientPrecompositionPathEndpoints T K)
          (quotientDGPrecomposition T (dgMappingConeInr f))
          (quotientMappingConeHomToPathObject T f)
          (by
            apply Limits.prod.hom_ext
            · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                quotientMappingConeHomToPathObject]
            · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                quotientMappingConeHomToPathObject]))
      change ((quotientMappingConeHomToPathFiber T f ≫
          Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
            (quotientPrecompositionPathEndpoints T K)).f n ≫
          quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom α = _
      unfold quotientMappingConeHomToPathFiber
      rw [h]
      unfold quotientMappingConeHomToPathObject
      rw [quotientPathObject_lift_homotopyCoordinate]
      unfold quotientMappingConePrecompositionNullhomotopy
      dsimp only
      split_ifs with h'
      · rfl
      · exact absurd rfl h'
    dsimp only
    rw [hfst_eq, hsnd_eq]
    have hsmul : (n.negOnePow • ULift.up (n.negOnePow •
        (eqToHom (congrArg (quotientGradedModule K T)
          (show (-1 : ℤ) + n = n - 1 by omega))).hom
          (quotientCompose (quotientConeInl f) α.down))).down =
        (eqToHom (congrArg (quotientGradedModule K T)
          (show (-1 : ℤ) + n = n - 1 by omega))).hom
          (quotientCompose (quotientConeInl f) α.down) := by
      simp only [Units.smul_def]
      change (n.negOnePow : ℤ) • ((n.negOnePow : ℤ) • _) = _
      rw [← mul_smul, ← Units.val_mul]
      simp
    rw [hsmul]
    have hterm1 := quotientCompose_assoc_cast C K C T 1 (-1) n (n - 1) 0 n
      (by omega) (by omega) (by omega) (Int.zero_add n)
      (quotientConeFst f) (quotientConeInl f) α.down
    have hterm2 := quotientCompose_assoc_cast C L C T 0 0 n n 0 n
      (Int.zero_add n) (add_zero (0 : ℤ)) (Int.zero_add n) (Int.zero_add n)
      (quotientConeSnd f) (quotientConeInr f) α.down
    change (eqToHom (congrArg (quotientGradedModule C T) (show (1 : ℤ) + (n - 1) = n by omega))).hom
        (quotientCompositionMap C K T 1 (n - 1) (quotientConeFst f)
          ((eqToHom (congrArg (quotientGradedModule K T)
            (show (-1 : ℤ) + n = n - 1 by omega))).hom
            (quotientCompositionMap K C T (-1) n (quotientConeInl f) α.down))) +
      (eqToHom (congrArg (quotientGradedModule C T) (Int.zero_add n))).hom
        (quotientCompositionMap C L T 0 n (quotientConeSnd f)
          ((eqToHom (congrArg (quotientGradedModule L T) (Int.zero_add n))).hom
            (quotientCompositionMap L C T 0 n (quotientConeInr f) α.down))) = α.down
    rw [hterm1, hterm2, ← map_add, ← LinearMap.add_apply, ← map_add]
    have hid := quotientConeFst_comp_inl_add_snd_comp_inr f
    change (eqToHom (congrArg (quotientGradedModule C C) (show (1 : ℤ) + (-1) = 0 by omega))).hom
        (quotientCompositionMap C K C 1 (-1) (quotientConeFst f) (quotientConeInl f)) +
      (eqToHom (congrArg (quotientGradedModule C C) (add_zero (0 : ℤ)))).hom
        (quotientCompositionMap C L C 0 0 (quotientConeSnd f) (quotientConeInr f)) =
        quotientIdentityElement C at hid
    rw [hid]
    exact quotientCompositionMap_left_unit C T n α.down
  right_inv x := by
    let C := dgMappingConeObject f
    let β := ((Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
      (quotientPrecompositionPathEndpoints T K)).f n).hom x
    let h := n.negOnePow •
      (((Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
        (quotientPrecompositionPathEndpoints T K)).f n ≫
        quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom x)
    let β0 : quotientGradedModule L T n := β.down
    let h0 : quotientGradedModule K T (n - 1) := h.down
    let z : (quotientCoefficientCochainComplex C T).X n :=
      ULift.up
        ((eqToHom (congrArg (quotientGradedModule C T) (show (1 : ℤ) + (n - 1) = n by omega))).hom
          (quotientCompose (quotientConeFst f) h0) +
        (eqToHom (congrArg (quotientGradedModule C T) (Int.zero_add n))).hom
          (quotientCompose (quotientConeSnd f) β0))
    change ((quotientMappingConeHomToPathFiber T f).f n).hom z = x
    apply quotientModuleElementHom_injective
    let hpb := (quotientPrecompositionPathFiber_isPullback T f).map
      (HomologicalComplex.eval (ModuleCat.{1} QuotientCoefficientRing) (ComplexShape.up ℤ) n)
    have hfst :
        ((Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
          (quotientPrecompositionPathEndpoints T K)).f n).hom
            (((quotientMappingConeHomToPathFiber T f).f n).hom z) = β := by
      have hf := congrArg (fun q ↦ (q.f n).hom z)
        (Limits.pullback.lift_fst
          (f := quotientPrecompositionZeroEndpoints T f)
          (g := quotientPrecompositionPathEndpoints T K)
          (quotientDGPrecomposition T (dgMappingConeInr f))
          (quotientMappingConeHomToPathObject T f)
          (by
            apply Limits.prod.hom_ext
            · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                quotientMappingConeHomToPathObject]
            · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                quotientMappingConeHomToPathObject]))
      change ((quotientMappingConeHomToPathFiber T f ≫
          Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
            (quotientPrecompositionPathEndpoints T K)).f n).hom z = β
      unfold quotientMappingConeHomToPathFiber
      rw [hf]
      apply ULift.down_injective
      change (eqToHom (congrArg (quotientGradedModule L T) (Int.zero_add n))).hom
          (quotientCompositionMap L C T 0 n (quotientConeInr f) z.down) = β0
      dsimp only [z]
      rw [(quotientCompositionMap L C T 0 n (quotientConeInr f)).map_add, map_add]
      dsimp only [quotientCompose]
      rw [quotientCompose_assoc_cast L C K T 0 1 (n - 1) n 1 n
          (by omega) rfl (Int.zero_add n) (by omega),
        quotientCompose_assoc_cast L C L T 0 0 n n 0 n
          (Int.zero_add n) rfl (Int.zero_add n) (Int.zero_add n)]
      simp only [eqToHom_refl, ModuleCat.hom_id]
      change (eqToHom (congrArg (quotientGradedModule L T) (show (1 : ℤ) + (n - 1) = n by omega))).hom
          (quotientCompositionMap L K T 1 (n - 1)
            (quotientCompositionMap L C K 0 1 (quotientConeInr f) (quotientConeFst f)) h0) +
        (eqToHom (congrArg (quotientGradedModule L T) (Int.zero_add n))).hom
          (quotientCompositionMap L L T 0 n
            (quotientCompositionMap L C L 0 0 (quotientConeInr f) (quotientConeSnd f)) β0) = β0
      have hzf : quotientCompositionMap L C K 0 1 (quotientConeInr f) (quotientConeFst f) = 0 :=
        quotientConeInr_comp_fst f
      have hzs : quotientCompositionMap L C L 0 0 (quotientConeInr f) (quotientConeSnd f) =
          quotientIdentityElement L := quotientConeInr_comp_snd f
      rw [hzf, LinearMap.map_zero, LinearMap.zero_apply, map_zero, zero_add, hzs]
      exact quotientCompositionMap_left_unit L T n β0
    apply hpb.hom_ext
    · simp only [quotientModuleElementHom_comp]
      exact congrArg quotientModuleElementHom hfst
    · simp only [quotientModuleElementHom_comp]
      apply quotientPathObject_X_hom_ext
      · rw [quotientModuleElementHom_comp, quotientModuleElementHom_comp]
        apply congrArg quotientModuleElementHom
        have hs := congrArg (fun q ↦ (q.f n ≫
            quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom z)
          (Limits.pullback.lift_snd
            (f := quotientPrecompositionZeroEndpoints T f)
            (g := quotientPrecompositionPathEndpoints T K)
            (quotientDGPrecomposition T (dgMappingConeInr f))
            (quotientMappingConeHomToPathObject T f)
            (by
              apply Limits.prod.hom_ext
              · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                  quotientMappingConeHomToPathObject]
              · simp [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
                  quotientMappingConeHomToPathObject]))
        change ((quotientMappingConeHomToPathFiber T f ≫
            Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
              (quotientPrecompositionPathEndpoints T K)).f n ≫
            quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom z = _
        unfold quotientMappingConeHomToPathFiber
        rw [hs]
        unfold quotientMappingConeHomToPathObject
        rw [quotientPathObject_lift_homotopyCoordinate]
        unfold quotientMappingConePrecompositionNullhomotopy
        dsimp only
        split_ifs with h'
        · apply ULift.down_injective
          let rhs0 : quotientGradedModule K T (n - 1) :=
            ((quotientPathObjectHomotopyCoordinate (quotientCoefficientCochainComplex K T) n).hom
              (((HomologicalComplex.eval (ModuleCat.{1} QuotientCoefficientRing) (ComplexShape.up ℤ) n).map
                (Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
                  (quotientPrecompositionPathEndpoints T K))).hom x)).down
          change n.negOnePow • (eqToHom (congrArg (quotientGradedModule K T)
              (show (-1 : ℤ) + n = n - 1 by omega))).hom
              (quotientCompositionMap K C T (-1) n (quotientConeInl f) z.down) = rhs0
          dsimp only [z]
          rw [(quotientCompositionMap K C T (-1) n (quotientConeInl f)).map_add, map_add,
            Units.smul_def, zsmul_add]
          dsimp only [quotientCompose]
          rw [quotientCompose_assoc_cast K C K T (-1) 1 (n - 1) n 0 (n - 1)
              (by omega) (by omega) (by omega) (Int.zero_add (n - 1)),
            quotientCompose_assoc_cast K C L T (-1) 0 n n (-1) (n - 1)
              (Int.zero_add n) rfl (by omega) (by omega)]
          simp only [eqToHom_refl, ModuleCat.hom_id]
          have hzs2 : quotientCompositionMap K C L (-1) 0 (quotientConeInl f) (quotientConeSnd f) = 0 :=
            quotientConeInl_comp_snd f
          have hzf2 :
              (eqToHom (congrArg (quotientGradedModule K K) (show (-1 : ℤ) + 1 = 0 by omega))).hom
                (quotientCompositionMap K C K (-1) 1 (quotientConeInl f) (quotientConeFst f)) =
              quotientIdentityElement K := by
            have h0 : (show (-1 : ℤ) + 1 = 0 by omega) = rfl := Subsingleton.elim _ _
            rw [h0, eqToHom_refl]
            exact quotientConeInl_comp_fst f
          change (n.negOnePow : ℤ) • (eqToHom (congrArg (quotientGradedModule K T) (Int.zero_add (n - 1)))).hom
              (quotientCompositionMap K K T 0 (n - 1)
                ((eqToHom (congrArg (quotientGradedModule K K) (show (-1 : ℤ) + 1 = 0 by omega))).hom
                  (quotientCompositionMap K C K (-1) 1 (quotientConeInl f) (quotientConeFst f)))
                h0) +
            (n.negOnePow : ℤ) • (eqToHom (congrArg (quotientGradedModule K T) (show (-1 : ℤ) + n = n - 1 by omega))).hom
              (quotientCompositionMap K L T (-1) n
                (quotientCompositionMap K C L (-1) 0 (quotientConeInl f) (quotientConeSnd f))
                β0) = rhs0
          rw [hzs2, LinearMap.map_zero, LinearMap.zero_apply, map_zero, zsmul_zero, add_zero, hzf2,
            quotientCompositionMap_left_unit K T (n - 1) h0]
          have hh0 : h0 = n.negOnePow • rhs0 := rfl
          rw [hh0]
          simp only [Units.smul_def]
          rw [← mul_zsmul, ← Units.val_mul]
          simp
        · exact absurd rfl h'
      · rw [quotientModuleElementHom_comp, quotientModuleElementHom_comp]
        apply congrArg quotientModuleElementHom
        have hcond :
            Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
                (quotientPrecompositionPathEndpoints T K) ≫
              quotientDGPrecomposition T f =
            Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
                (quotientPrecompositionPathEndpoints T K) ≫
              HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex K T) := by
          have h := congrArg (fun q ↦ q ≫ Limits.prod.fst)
            (Limits.pullback.condition (f := quotientPrecompositionZeroEndpoints T f)
              (g := quotientPrecompositionPathEndpoints T K))
          simpa [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
            Category.assoc] using h
        have hx := congrArg (fun q ↦ (q.f n).hom x) hcond.symm
        have hz := congrArg (fun q ↦ (q.f n).hom (((quotientMappingConeHomToPathFiber T f).f n).hom z))
          hcond.symm
        change ((Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
            (quotientPrecompositionPathEndpoints T K) ≫
          HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex K T)).f n).hom
            (((quotientMappingConeHomToPathFiber T f).f n).hom z) =
          ((Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
            (quotientPrecompositionPathEndpoints T K) ≫
          HomologicalComplex.pathObject.π₀ (quotientCoefficientCochainComplex K T)).f n).hom x
        rw [hz, hx]
        change ((quotientDGPrecomposition T f).f n).hom
            (((Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
              (quotientPrecompositionPathEndpoints T K)).f n).hom
                (((quotientMappingConeHomToPathFiber T f).f n).hom z)) =
          ((quotientDGPrecomposition T f).f n).hom β
        rw [hfst]
      · rw [quotientModuleElementHom_comp, quotientModuleElementHom_comp]
        apply congrArg quotientModuleElementHom
        have hcond :
            Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
                (quotientPrecompositionPathEndpoints T K) ≫
              HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex K T) = 0 := by
          have h := congrArg (fun q ↦ q ≫ Limits.prod.snd)
            (Limits.pullback.condition (f := quotientPrecompositionZeroEndpoints T f)
              (g := quotientPrecompositionPathEndpoints T K))
          simpa [quotientPrecompositionZeroEndpoints, quotientPrecompositionPathEndpoints,
            Category.assoc] using h.symm
        have hx := congrArg (fun q ↦ (q.f n).hom x) hcond
        have hz := congrArg (fun q ↦ (q.f n).hom (((quotientMappingConeHomToPathFiber T f).f n).hom z))
          hcond
        change ((Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
            (quotientPrecompositionPathEndpoints T K) ≫
          HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex K T)).f n).hom
            (((quotientMappingConeHomToPathFiber T f).f n).hom z) =
          ((Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
            (quotientPrecompositionPathEndpoints T K) ≫
          HomologicalComplex.pathObject.π₁ (quotientCoefficientCochainComplex K T)).f n).hom x
        rw [hz, hx]
        simp

noncomputable instance quotientMappingConeHomToPathFiber_isIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsIso (quotientMappingConeHomToPathFiber T f) := by
  have : ∀ n : ℤ, IsIso ((quotientMappingConeHomToPathFiber T f).f n) := fun n ↦ by
    let e := (quotientMappingConeHomToPathFiberLinearEquiv T f n).toModuleIso
    have he : e.hom = (quotientMappingConeHomToPathFiber T f).f n := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      simp [e, LinearEquiv.toModuleIso, quotientMappingConeHomToPathFiberLinearEquiv]
    rw [← he]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Cochain-level isomorphism identifying `quotientCoefficientCochainComplex (Cone f) T` with the
path-fiber pullback of `quotientDGPrecomposition T f`. -/
def quotientMappingConePathFiberIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    quotientCoefficientCochainComplex (dgMappingConeObject f) T ≅
      quotientPrecompositionPathFiber T f :=
  asIso (quotientMappingConeHomToPathFiber T f)

/-- The composite functor from `QuotientCoefficientRing`-cochain complexes to `SSet.{1}` via
nonpositive smart truncation, Dold--Kan, and the forgetful functor. -/
def quotientNonpositiveDoldKanSSetFunctor :
    CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ ⥤ SSet.{1} :=
  ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{1} QuotientCoefficientRing) ⋙
    quotientModuleDoldKanEquivalence.inverse ⋙
      quotientCoefficientSimplicialForget

noncomputable instance quotientCoefficientSimplicialForget_preservesLimits :
    PreservesLimits quotientCoefficientSimplicialForget :=
  preservesLimits_of_evaluation quotientCoefficientSimplicialForget (fun k ↦ by
    change PreservesLimits
      ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{1} QuotientCoefficientRing)).obj k ⋙
        forget (ModuleCat.{1} QuotientCoefficientRing))
    infer_instance)

private theorem quotient_cochainDegree_isPullback
    {P X Y Z : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (n : ℤ) :
    IsPullback (fst.f n) (snd.f n) (f.f n) (g.f n) :=
  h.map (HomologicalComplex.eval (ModuleCat.{1} QuotientCoefficientRing) (ComplexShape.up ℤ) n)

private theorem quotient_cyclesMap_isPullback
    {P X Y Z : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (n : ℤ) :
    IsPullback
      (HomologicalComplex.cyclesMap fst n)
      (HomologicalComplex.cyclesMap snd n)
      (HomologicalComplex.cyclesMap f n)
      (HomologicalComplex.cyclesMap g n) := by
  refine IsPullback.of_isLimit'
    ⟨by rw [← HomologicalComplex.cyclesMap_comp,
      ← HomologicalComplex.cyclesMap_comp, h.w]⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · refine P.liftCycles ((quotient_cochainDegree_isPullback h n).lift
      (s.fst ≫ X.iCycles n) (s.snd ≫ Y.iCycles n) (by
        have hc := congrArg (fun q ↦ q ≫ Z.iCycles n) s.condition
        simpa only [Category.assoc, HomologicalComplex.cyclesMap_i] using hc))
      (n + 1) (by simp) ?_
    apply (quotient_cochainDegree_isPullback h (n + 1)).hom_ext
    · rw [Category.assoc, ← fst.comm, ← Category.assoc,
        (quotient_cochainDegree_isPullback h n).lift_fst, Category.assoc,
        HomologicalComplex.iCycles_d, comp_zero, zero_comp]
    · rw [Category.assoc, ← snd.comm, ← Category.assoc,
        (quotient_cochainDegree_isPullback h n).lift_snd, Category.assoc,
        HomologicalComplex.iCycles_d, comp_zero, zero_comp]
  · rw [← cancel_mono (X.iCycles n)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, (quotient_cochainDegree_isPullback h n).lift_fst]
  · rw [← cancel_mono (Y.iCycles n)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, (quotient_cochainDegree_isPullback h n).lift_snd]
  · rw [← cancel_mono (P.iCycles n), HomologicalComplex.liftCycles_i]
    apply (quotient_cochainDegree_isPullback h n).hom_ext
    · rw [Category.assoc, ← HomologicalComplex.cyclesMap_i, ← Category.assoc, hm₁,
        (quotient_cochainDegree_isPullback h n).lift_fst]
    · rw [Category.assoc, ← HomologicalComplex.cyclesMap_i, ← Category.assoc, hm₂,
        (quotient_cochainDegree_isPullback h n).lift_snd]

private theorem quotient_truncLE'_map_isPullback
    {P X Y Z : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback
      (HomologicalComplex.truncLE'Map fst ComplexShape.embeddingDownNat)
      (HomologicalComplex.truncLE'Map snd ComplexShape.embeddingDownNat)
      (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat)
      (HomologicalComplex.truncLE'Map g ComplexShape.embeddingDownNat) := by
  refine IsPullback.of_isLimit'
    ⟨by rw [← HomologicalComplex.truncLE'Map_comp,
      ← HomologicalComplex.truncLE'Map_comp, h.w]⟩ ?_
  apply HomologicalComplex.isLimitOfEval
  intro i
  have hi : IsPullback
      ((HomologicalComplex.truncLE'Map fst ComplexShape.embeddingDownNat).f i)
      ((HomologicalComplex.truncLE'Map snd ComplexShape.embeddingDownNat).f i)
      ((HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat).f i)
      ((HomologicalComplex.truncLE'Map g ComplexShape.embeddingDownNat).f i) := by
    by_cases hb : ComplexShape.embeddingDownNat.BoundaryLE i
    · apply (quotient_cyclesMap_isPullback h
          (ComplexShape.embeddingDownNat.f i)).of_iso'
        (P.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb)
        (X.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb)
        (Y.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb)
        (Z.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb)
      · rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap fst
          ComplexShape.embeddingDownNat hb rfl]; simp
      · rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap snd
          ComplexShape.embeddingDownNat hb rfl]; simp
      · rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap f
          ComplexShape.embeddingDownNat hb rfl]; simp
      · rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap g
          ComplexShape.embeddingDownNat hb rfl]; simp
    · apply (quotient_cochainDegree_isPullback h
          (ComplexShape.embeddingDownNat.f i)).of_iso'
        (P.truncLE'XIso ComplexShape.embeddingDownNat rfl hb)
        (X.truncLE'XIso ComplexShape.embeddingDownNat rfl hb)
        (Y.truncLE'XIso ComplexShape.embeddingDownNat rfl hb)
        (Z.truncLE'XIso ComplexShape.embeddingDownNat rfl hb)
      · rw [HomologicalComplex.truncLE'Map_f_eq fst
          ComplexShape.embeddingDownNat hb rfl]; simp
      · rw [HomologicalComplex.truncLE'Map_f_eq snd
          ComplexShape.embeddingDownNat hb rfl]; simp
      · rw [HomologicalComplex.truncLE'Map_f_eq f
          ComplexShape.embeddingDownNat hb rfl]; simp
      · rw [HomologicalComplex.truncLE'Map_f_eq g
          ComplexShape.embeddingDownNat hb rfl]; simp
  let E := HomologicalComplex.eval (ModuleCat.{1} QuotientCoefficientRing)
    (ComplexShape.down ℕ) i
  refine (IsLimit.equivOfNatIsoOfIso
    (cospanCompIso E
      (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat)
      (HomologicalComplex.truncLE'Map g ComplexShape.embeddingDownNat)) _ _
      (WalkingCospan.ext ?_ ?_ ?_)).symm hi.isLimit
  · exact Iso.refl _
  · rfl
  · rfl

/-- Nonpositive smart truncation followed by Dold--Kan and forgetting module structure preserves
pullbacks of `QuotientCoefficientRing`-cochain complexes. -/
theorem quotientNonpositiveDoldKanSSet_map_isPullback
    {P X Y Z : CochainComplex (ModuleCat.{1} QuotientCoefficientRing) ℤ}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback
      (quotientNonpositiveDoldKanSSetFunctor.map fst)
      (quotientNonpositiveDoldKanSSetFunctor.map snd)
      (quotientNonpositiveDoldKanSSetFunctor.map f)
      (quotientNonpositiveDoldKanSSetFunctor.map g) := by
  exact ((quotient_truncLE'_map_isPullback h).map
    quotientModuleDoldKanEquivalence.inverse).map quotientCoefficientSimplicialForget

/-- The enriched mapping simplicial set out of a mapping cone in
`CorrectedQuotientDGSimplicialCategory` is isomorphic to the Dold--Kan-transported path fiber. -/
def correctedQuotientDGMappingConePathFiberEnrichedHomIso
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (correctedQuotientDGObject (dgMappingConeObject f) ⟶[SSet] correctedQuotientDGObject T) ≅
      quotientNonpositiveDoldKanSSetFunctor.obj (quotientPrecompositionPathFiber T f) :=
  quotientNonpositiveDoldKanSSetFunctor.mapIso (quotientMappingConePathFiberIso T f)

def correctedQuotientDGMappingConePathFiberFst
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (correctedQuotientDGObject (dgMappingConeObject f) ⟶[SSet] correctedQuotientDGObject T) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientCoefficientCochainComplex L T) :=
  (correctedQuotientDGMappingConePathFiberEnrichedHomIso T f).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.fst (quotientPrecompositionZeroEndpoints T f)
        (quotientPrecompositionPathEndpoints T K))

def correctedQuotientDGMappingConePathFiberSnd
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    (correctedQuotientDGObject (dgMappingConeObject f) ⟶[SSet] correctedQuotientDGObject T) ⟶
      quotientNonpositiveDoldKanSSetFunctor.obj
        (quotientPrecompositionPathObject T K) :=
  (correctedQuotientDGMappingConePathFiberEnrichedHomIso T f).hom ≫
    quotientNonpositiveDoldKanSSetFunctor.map
      (Limits.pullback.snd (quotientPrecompositionZeroEndpoints T f)
        (quotientPrecompositionPathEndpoints T K))

/-- **Enriched universal property of mapping-cone squares in `CorrectedQuotientDGSimplicialCategory`**:
for every bounded-complex morphism `f : K ⟶ L` and test object `T`, the enriched mapping simplicial
set `Map(Cone(f), T)` in the corrected Drinfeld quotient is the strict pullback of the Dold--Kan
transported cochain path-fiber diagram `(f*, 0) : Map(L, T) ⟶ Map(K, T) × Map(K, T)` along
`(π₀, π₁) : Path(Map(K, T)) ⟶ Map(K, T) × Map(K, T)`. -/
theorem correctedQuotientDGMappingConeEnrichedHom_isPullback
    (T : ComplexCategory) {K L : ComplexCategory} (f : K ⟶ L) :
    IsPullback
      (correctedQuotientDGMappingConePathFiberFst T f)
      (correctedQuotientDGMappingConePathFiberSnd T f)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionZeroEndpoints T f))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionPathEndpoints T K)) := by
  apply (quotientNonpositiveDoldKanSSet_map_isPullback
    (quotientPrecompositionPathFiber_isPullback T f)).of_iso'
    (correctedQuotientDGMappingConePathFiberEnrichedHomIso T f)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rfl
  · rfl
  · simp
  · simp

end DrinfeldWord
end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
