/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionHomotopy
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # The singular comparison of the right coherent resolution

The coordinate section gives a strict degreewise retraction of the generalized-singular
comparison.  In particular the comparison is a monomorphism before any Kan hypothesis is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory Opposite Simplicial

/-- Degreewise left inverse to the right-resolution singular comparison. -/
def rightResolutionSingularDegreeRetraction (K : SSet.{u}) (n : ℕ) :
    (generalizedSingular rightResolutionCosimplicial K).obj
        (op (SimplexCategory.mk n)) →
      K.obj (op (SimplexCategory.mk n)) :=
  fun q => SSet.yonedaEquiv (rightResolutionSection.{u} n ≫ q)

@[simp]
theorem rightResolutionSingularDegreeRetraction_comparison
    (K : SSet.{u}) (n : ℕ) (x : K.obj (op (SimplexCategory.mk n))) :
    rightResolutionSingularDegreeRetraction K n
        ((rightResolutionSingularComparison K).app _ x) = x := by
  unfold rightResolutionSingularDegreeRetraction
  rw [rightResolutionSingularComparison_app]
  change SSet.yonedaEquiv
      (rightResolutionSection.{u} n ≫
        rightResolutionCoordinate.{u} n ≫ SSet.yonedaEquiv.symm x) = x
  rw [← Category.assoc, rightResolutionSection_coordinate, Category.id_comp]
  exact SSet.yonedaEquiv.apply_symm_apply x

/-- Each degree of the singular comparison is injective. -/
theorem rightResolutionSingularComparison_app_injective
    (K : SSet.{u}) (n : ℕ) :
    Function.Injective
      ((rightResolutionSingularComparison K).app (op (SimplexCategory.mk n))) := by
  intro x y h
  have h' := congrArg (rightResolutionSingularDegreeRetraction K n) h
  simpa only [rightResolutionSingularDegreeRetraction_comparison] using h'

/-- The right-resolution singular comparison is a simplicial monomorphism. -/
noncomputable instance rightResolutionSingularComparison_mono (K : SSet.{u}) :
    Mono (rightResolutionSingularComparison K) := by
  letI (U : SimplexCategoryᵒᵖ) :
      Mono ((rightResolutionSingularComparison K).app U) := by
    rw [CategoryTheory.mono_iff_injective]
    rcases U with ⟨⟨n⟩⟩
    exact rightResolutionSingularComparison_app_injective K n
  exact NatTrans.mono_of_mono_app (rightResolutionSingularComparison K)

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
