/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionEquivalence
import LeanLCAExactChallenge.Infinity.NerveNatTransHomotopy
import LeanLCAExactChallenge.Infinity.ExplicitNerveNatTransHomotopy

/-! # Objectwise homotopies of the right coherent-nerve resolution

The full path space retracts by the last-zero closure, and every suffix inherits the same
homotopy after adjoining its canonical prefix.  These are the component homotopies used to
contract the resolution to its standard-simplex coordinate section.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory Simplicial

/-- The full-path coordinate is the nerve of last-zero selection followed by the standard
simplex/nerve identification. -/
theorem rightResolutionFullCoordinate_eq_coordinateFunctor (n : ℕ) :
    rightResolutionFullCoordinate.{u} n =
      CategoryTheory.nerveMap (extractionCoordinateFunctor.{u} n) ≫
        (SSet.stdSimplex.isoNerve n).inv := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro a
  simp only [rightResolutionFullCoordinate, rightConeCoordinateSimplexMap,
    lastZeroSimplexMap, NatTrans.comp_app]
  change (rightConeProjection n).toOrderHom
      ((lastZeroFunctor (rightConeIntervalSimplex n)
        (extractionFirst n) (extractionLast n) rfl).obj (x.obj a)).down =
    ((extractionCoordinateFunctor n).obj (x.obj a)).down
  let L := (lastZeroFunctor (rightConeIntervalSimplex n)
    (extractionFirst n) (extractionLast n) rfl).obj (x.obj a)
  have hLzero : intervalValue (rightConeIntervalSimplex n) L = 0 := by
    exact (lastZero_mem (rightConeIntervalSimplex n) rfl (x.obj a)).2
  have hLlast : L.down ≠ Fin.last (n + 1) := by
    intro h
    change (if L.down.val = n + 1 then 1 else 0) = 0 at hLzero
    simp [h] at hLzero
  change (Fin.last n).predAbove L.down =
    (extractionLastZeroCoordinate n (x.obj a))
  rw [Fin.predAbove_last_of_ne_last hLlast]
  apply Fin.ext
  rfl

/-- The last-zero closure on the full path space is the coordinate followed by the canonical
section after passage to the resolution. -/
theorem rightResolutionFullClosureMap_eq (n : ℕ) :
    CategoryTheory.nerveMap
        (extractionCoordinateFunctor.{u} n ⋙ extractionPathFunctor.{u} n) ≫
      pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) =
    rightResolutionFullCoordinate.{u} n ≫ rightResolutionSection.{u} n := by
  rw [rightResolutionFullCoordinate_eq_coordinateFunctor]
  unfold rightResolutionSection
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change (CategoryTheory.nerveMap (extractionCoordinateFunctor.{u} n) ≫
      CategoryTheory.nerveMap (extractionPathFunctor.{u} n)) ≫
        pushout.inl (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) = _
  rfl

/-- The full path summand contracts to coordinate followed by the canonical section. -/
noncomputable def rightResolutionFullClosureHomotopy (n : ℕ) :
    SSet.Homotopy
      (pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n))
      (rightResolutionFullCoordinate.{u} n ≫ rightResolutionSection.{u} n) := by
  let H := explicitNerveNatTransHomotopy (extractionPathClosureNatTrans.{u} n)
  refine
    { h := H.h ≫ pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · change SSet.ι₀ ≫ (H.h ≫ _) = _
    rw [← Category.assoc, H.h₀]
    change (𝟙 (rightResolutionFull.{u} n)) ≫
      pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) = _
    rw [Category.id_comp]
    rfl
  · change SSet.ι₁ ≫ (H.h ≫ _) = _
    rw [← Category.assoc, H.h₁]
    exact rightResolutionFullClosureMap_eq n
  · ext U x
    exact x.1.2.elim

/-- The pushout relation evaluated after an arbitrary map out of the right resolution. -/
theorem rightResolutionPrepend_comp_map
    {n : ℕ} {K : SSet.{u}}
    (q : rightResolutionObject.{u} n ⟶ K)
    (k : Fin (n + 1)) :
    prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k) ≫
        pushout.inl (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) ≫ q =
      Sigma.ι (rightResolutionSuffix.{u} n) k ≫
        pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) ≫ q := by
  let iFactor := Sigma.ι (rightResolutionFactor.{u} n) k
  let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
  have hcondition :
      rightResolutionFactorComposition.{u} n ≫
          pushout.inl (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) =
        rightResolutionFactorProjection.{u} n ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) :=
    pushout.condition
  have hcomponent := congrArg
    (fun r => rightResolutionCanonicalFactorMap.{u} n k ≫ iFactor ≫ r ≫ q)
    hcondition
  have hcomp :
      iFactor ≫ rightResolutionFactorComposition.{u} n =
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) := by
    unfold iFactor rightResolutionFactorComposition
    rw [Sigma.ι_desc]
  have hsnd :
      iFactor ≫ rightResolutionFactorProjection.{u} n =
        SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
          (rightResolutionSuffix.{u} n k) ≫ iSuffix := by
    unfold iFactor iSuffix rightResolutionFactorProjection
    rw [Sigma.ι_desc]
  let factorMap := rightResolutionCanonicalFactorMap.{u} n k
  let compMap := CategoryTheory.eComp SSet
    (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
      (extractionLast.{u} n)
  let sndMap := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
    (rightResolutionSuffix.{u} n k)
  let inlN := pushout.inl (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let inrN := pushout.inr (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  have hcompFactor : factorMap ≫ compMap =
      prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k) :=
    rightResolutionCanonicalFactorMap_comp n k
  have hsndFactor : factorMap ≫ sndMap =
      𝟙 (rightResolutionSuffix.{u} n k) :=
    rightResolutionCanonicalFactorMap_snd n k
  calc
    prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k) ≫ inlN ≫ q =
      (factorMap ≫ compMap) ≫ inlN ≫ q := by rw [hcompFactor]
    _ = (factorMap ≫ iFactor ≫ rightResolutionFactorComposition.{u} n) ≫
        inlN ≫ q := by rw [hcomp]
    _ = (factorMap ≫ iFactor ≫ rightResolutionFactorProjection.{u} n) ≫
        inrN ≫ q := by
      simpa only [factorMap, inlN, inrN, Category.assoc] using hcomponent
    _ = (factorMap ≫ sndMap ≫ iSuffix) ≫ inrN ≫ q := by rw [hsnd]
    _ = iSuffix ≫ inrN ≫ q := by
      have hfinal := congrArg (fun r => r ≫ iSuffix ≫ inrN ≫ q) hsndFactor
      simpa only [Category.assoc, Category.id_comp] using hfinal

/-- Prepending a canonical prefix does not change the right-resolution coordinate. -/
theorem rightResolutionPrepend_fullCoordinate
    (n : ℕ) (k : Fin (n + 1)) :
    prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k) ≫
        rightResolutionFullCoordinate.{u} n =
      rightResolutionSuffixCoordinate.{u} n k := by
  have h := rightResolutionPrepend_comp_map
    (rightResolutionCoordinate.{u} n) k
  simpa only [Category.assoc, rightResolution_inl_coordinate,
    rightResolution_inr_coordinate, Sigma.ι_desc] using h

/-- Each suffix summand inherits the full-path last-zero contraction. -/
noncomputable def rightResolutionSuffixClosureHomotopy (n : ℕ) (k : Fin (n + 1)) :
    SSet.Homotopy
      (Sigma.ι (rightResolutionSuffix.{u} n) k ≫
        pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n))
      (rightResolutionSuffixCoordinate.{u} n k ≫ rightResolutionSection.{u} n) := by
  let H := rightResolutionFullClosureHomotopy.{u} n
  let p : rightResolutionSuffix.{u} n k ⟶ rightResolutionFull.{u} n :=
    prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k)
  refine
    { h := p ▷ (Δ[1] : SSet.{u}) ≫ H.h
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, H.h₀]
    change p ≫ pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) =
      Sigma.ι (rightResolutionSuffix.{u} n) k ≫
        pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n)
    have h := rightResolutionPrepend_comp_map
      (𝟙 (rightResolutionObject.{u} n)) k
    unfold rightResolutionObject at h
    simpa only [p, Category.comp_id] using h
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, H.h₁]
    rw [← Category.assoc, rightResolutionPrepend_fullCoordinate]
    rfl
  · ext U x
    exact x.1.2.elim

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
