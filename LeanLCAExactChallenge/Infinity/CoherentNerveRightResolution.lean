/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveExtractionRetract
import LeanLCAExactChallenge.Infinity.CoherentNerveRightMappingComparison
import LeanLCAExactChallenge.Infinity.GeneralizedSingular

/-! # The right coherent-nerve resolution

The `n`th right resolution is the pushout obtained from the full thick path space by
collapsing every factorisation through a source vertex to its suffix.  Maps from this
pushout to an enriched Hom object are exactly the compatible path maps occurring in a
coherent right cone.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory Simplicial

/-- A source vertex of the extraction prism. -/
def rightResolutionSourceVertex (n : ℕ) (k : Fin (n + 1)) :
    CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n) :=
  CategoryTheory.SimplicialThickening.mk (ULift.up k.castSucc)

/-- The full path space from the initial to the final prism vertex. -/
abbrev rightResolutionFull (n : ℕ) : SSet.{u} :=
  CategoryTheory.nerve
    (extractionFirst.{u} n ⟶ extractionLast.{u} n)

/-- The suffix path space beginning at one source vertex. -/
abbrev rightResolutionSuffix (n : ℕ) (k : Fin (n + 1)) : SSet.{u} :=
  CategoryTheory.nerve
    (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)

/-- The factorisation space through one source vertex. -/
abbrev rightResolutionFactor (n : ℕ) (k : Fin (n + 1)) : SSet.{u} :=
  CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ⊗
    rightResolutionSuffix.{u} n k

/-- Compose a prefix and suffix to obtain a full extraction path. -/
def rightResolutionFactorComposition (n : ℕ) :
    (∐ fun k : Fin (n + 1) ↦ rightResolutionFactor.{u} n k) ⟶
      rightResolutionFull.{u} n :=
  Sigma.desc fun k ↦ CategoryTheory.eComp SSet
    (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
      (extractionLast.{u} n)

/-- Forget the prefix of a factorised path and retain its suffix. -/
def rightResolutionFactorProjection (n : ℕ) :
    (∐ fun k : Fin (n + 1) ↦ rightResolutionFactor.{u} n k) ⟶
      (∐ fun k : Fin (n + 1) ↦ rightResolutionSuffix.{u} n k) :=
  Sigma.desc fun k ↦
    SemiCartesianMonoidalCategory.snd
        (CategoryTheory.nerve
          (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
        (rightResolutionSuffix.{u} n k) ≫
      Sigma.ι (rightResolutionSuffix.{u} n) k

/-- The `n`th right coherent-nerve resolution. -/
def rightResolutionObject (n : ℕ) : SSet.{u} :=
  pushout (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)

/-- The full path coordinate map to the standard simplex. -/
def rightResolutionFullCoordinate (n : ℕ) :
    rightResolutionFull.{u} n ⟶ (Δ[n] : SSet.{u}) :=
  rightConeCoordinateSimplexMap
    (n := n) (i := extractionFirst.{u} n) (j := extractionLast.{u} n) rfl

/-- The coordinate map on a suffix beginning at one source vertex. -/
def rightResolutionSuffixCoordinate (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionSuffix.{u} n k ⟶ (Δ[n] : SSet.{u}) :=
    rightConeCoordinateSimplexMap
    (n := n) (i := rightResolutionSourceVertex.{u} n k)
      (j := extractionLast.{u} n) (by
        change finalStepOrderHom n k.castSucc = 0
        simp [finalStepOrderHom, Nat.ne_of_lt k.isLt])

/-- The coordinate maps respect the factorisation relation defining the resolution. -/
theorem rightResolutionCoordinate_condition (n : ℕ) :
    rightResolutionFactorComposition.{u} n ≫
        rightResolutionFullCoordinate.{u} n =
      rightResolutionFactorProjection.{u} n ≫
        Sigma.desc (rightResolutionSuffixCoordinate.{u} n) := by
  apply Sigma.hom_ext
  intro k
  unfold rightResolutionFactorComposition rightResolutionFactorProjection
  rw [← Category.assoc, Sigma.ι_desc]
  rw [← Category.assoc, Sigma.ι_desc]
  rw [Category.assoc, Sigma.ι_desc]
  exact rightConeCoordinateSimplexMap_comp_of_middle_zero
    (n := n) (i := extractionFirst.{u} n)
      (j := rightResolutionSourceVertex.{u} n k)
      (k := extractionLast.{u} n) rfl (by
        change finalStepOrderHom n k.castSucc = 0
        simp [finalStepOrderHom, Nat.ne_of_lt k.isLt])

/-- The canonical coordinate map from the right resolution to the standard simplex. -/
def rightResolutionCoordinate (n : ℕ) :
    rightResolutionObject.{u} n ⟶ (Δ[n] : SSet.{u}) :=
  pushout.desc (rightResolutionFullCoordinate.{u} n)
    (Sigma.desc (rightResolutionSuffixCoordinate.{u} n))
      (rightResolutionCoordinate_condition.{u} n)

@[reassoc]
theorem rightResolution_inl_coordinate (n : ℕ) :
    pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) ≫
      rightResolutionCoordinate.{u} n =
    rightResolutionFullCoordinate.{u} n := by
  exact pushout.inl_desc _ _ _

@[reassoc]
theorem rightResolution_inr_coordinate (n : ℕ) :
    pushout.inr (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) ≫
      rightResolutionCoordinate.{u} n =
    Sigma.desc (rightResolutionSuffixCoordinate.{u} n) := by
  exact pushout.inr_desc _ _ _

/-- The canonical simplex of the resolution obtained from increasing extraction paths. -/
def rightResolutionSection (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ rightResolutionObject.{u} n :=
  (SSet.stdSimplex.isoNerve n).hom ≫
    CategoryTheory.nerveMap (extractionPathFunctor.{u} n) ≫
      pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)

/-- The standard simplex is a strict retract of the right resolution. -/
theorem rightResolutionSection_coordinate (n : ℕ) :
    rightResolutionSection.{u} n ≫ rightResolutionCoordinate.{u} n =
      𝟙 (Δ[n] : SSet.{u}) := by
  unfold rightResolutionSection
  have hcomp := congrArg
    (fun q ↦ ((SSet.stdSimplex.isoNerve.{u} n).hom ≫
      CategoryTheory.nerveMap (extractionPathFunctor.{u} n)) ≫ q)
    (rightResolution_inl_coordinate.{u} n)
  calc
    _ = ((SSet.stdSimplex.isoNerve.{u} n).hom ≫
          CategoryTheory.nerveMap (extractionPathFunctor.{u} n)) ≫
        rightResolutionFullCoordinate.{u} n := by
      exact hcomp
    _ = 𝟙 (Δ[n] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change (rightResolutionFullCoordinate n).app _
          ((CategoryTheory.nerveMap (extractionPathFunctor n)).app _
            ((SSet.stdSimplex.isoNerve n).hom.app _ (identitySimplex n))) =
        identitySimplex n
      exact lastZeroSimplexMap_extraction n

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
