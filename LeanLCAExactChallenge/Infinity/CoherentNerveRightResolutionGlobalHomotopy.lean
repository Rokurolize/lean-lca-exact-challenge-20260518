/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionFactorClosure
import LeanLCAExactChallenge.Infinity.SimplicialHomotopyInternalHom
import LeanLCAExactChallenge.Infinity.EndpointMappingSpaceEdges

/-! # Global contraction of the right coherent-nerve resolution

The categorical full-path and suffix contractions agree on every factorisation piece.
They therefore glue across the pushout defining the right resolution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory MonoidalClosed Simplicial

/-- The defining pushout relation restricted to one factor component. -/
theorem rightResolutionFactor_component_condition
    (n : ℕ) (k : Fin (n + 1)) :
    CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) ≫
        pushout.inl (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) =
      SemiCartesianMonoidalCategory.snd
            (CategoryTheory.nerve
              (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
            (rightResolutionSuffix.{u} n k) ≫
        Sigma.ι (rightResolutionSuffix.{u} n) k ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) := by
  let iFactor := Sigma.ι (rightResolutionFactor.{u} n) k
  have hcondition := congrArg (fun q ↦ iFactor ≫ q)
    (pushout.condition
      (f := rightResolutionFactorComposition.{u} n)
      (g := rightResolutionFactorProjection.{u} n))
  have hcomp :
      iFactor ≫ rightResolutionFactorComposition.{u} n =
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) := by
    unfold iFactor rightResolutionFactorComposition
    rw [Sigma.ι_desc]
  have hproj :
      iFactor ≫ rightResolutionFactorProjection.{u} n =
        SemiCartesianMonoidalCategory.snd
            (CategoryTheory.nerve
              (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
            (rightResolutionSuffix.{u} n k) ≫
          Sigma.ι (rightResolutionSuffix.{u} n) k := by
    unfold iFactor rightResolutionFactorProjection
    rw [Sigma.ι_desc]
  calc
    _ = (iFactor ≫ rightResolutionFactorComposition.{u} n) ≫
        pushout.inl (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) := by rw [hcomp]
    _ = (iFactor ≫ rightResolutionFactorProjection.{u} n) ≫
        pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) := by
      simpa only [Category.assoc] using hcondition
    _ = _ := by rw [hproj, Category.assoc]

/-- The categorical suffix cylinder agrees, after inclusion in the pushout, with the
suffix cylinder inherited from the full-path contraction. -/
theorem rightResolutionExplicitSuffixClosure_h_eq
    (n : ℕ) (k : Fin (n + 1)) :
    (explicitNerveNatTransHomotopy
          (rightResolutionSuffixClosureNatTrans.{u} n k)).h ≫
        Sigma.ι (rightResolutionSuffix.{u} n) k ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) =
      (rightResolutionSuffixClosureHomotopy.{u} n k).h := by
  let factorMap := rightResolutionCanonicalFactorMap.{u} n k
  let factorH := rightResolutionFactorClosureHomotopy.{u} n k
  let compMap := CategoryTheory.eComp SSet
    (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
      (extractionLast.{u} n)
  let sndMap := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
    (rightResolutionSuffix.{u} n k)
  let suffixH := explicitNerveNatTransHomotopy
    (rightResolutionSuffixClosureNatTrans.{u} n k)
  let fullH := explicitNerveNatTransHomotopy
    (extractionPathClosureNatTrans.{u} n)
  let p : rightResolutionSuffix.{u} n k ⟶ rightResolutionFull.{u} n :=
    prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k)
  let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
  let inlN := pushout.inl (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let inrN := pushout.inr (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  have hpush := congrArg
    (fun q ↦ (factorMap ▷ (Δ[1] : SSet.{u})) ≫ factorH.h ≫ q)
    (rightResolutionFactor_component_condition.{u} n k)
  have hcomp : factorMap ≫ compMap = p :=
    rightResolutionCanonicalFactorMap_comp n k
  have hsnd : factorMap ≫ sndMap = 𝟙 (rightResolutionSuffix.{u} n k) :=
    rightResolutionCanonicalFactorMap_snd n k
  have hleft :
      (factorMap ▷ (Δ[1] : SSet.{u})) ≫ factorH.h ≫ compMap ≫ inlN =
        (p ▷ (Δ[1] : SSet.{u})) ≫ fullH.h ≫ inlN := by
    have hc := congrArg
      (fun q ↦ (factorMap ▷ (Δ[1] : SSet.{u})) ≫ q ≫ inlN)
      (rightResolutionFactorClosureHomotopy_comp_h.{u} n k)
    calc
      _ = (factorMap ▷ (Δ[1] : SSet.{u})) ≫
          ((compMap ▷ (Δ[1] : SSet.{u})) ≫ fullH.h) ≫ inlN := by
        simpa only [factorH, compMap, fullH, Category.assoc] using hc
      _ = ((factorMap ≫ compMap) ▷ (Δ[1] : SSet.{u})) ≫
          fullH.h ≫ inlN := by
        simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
      _ = _ := by rw [hcomp]
  have hright :
      (factorMap ▷ (Δ[1] : SSet.{u})) ≫ factorH.h ≫ sndMap ≫ iSuffix ≫ inrN =
        suffixH.h ≫ iSuffix ≫ inrN := by
    have hc := congrArg
      (fun q ↦ (factorMap ▷ (Δ[1] : SSet.{u})) ≫ q ≫ iSuffix ≫ inrN)
      (rightResolutionFactorClosureHomotopy_snd_h.{u} n k)
    calc
      _ = (factorMap ▷ (Δ[1] : SSet.{u})) ≫
          ((sndMap ▷ (Δ[1] : SSet.{u})) ≫ suffixH.h) ≫
            iSuffix ≫ inrN := by
        simpa only [factorH, sndMap, suffixH, Category.assoc] using hc
      _ = ((factorMap ≫ sndMap) ▷ (Δ[1] : SSet.{u})) ≫
          suffixH.h ≫ iSuffix ≫ inrN := by
        simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
      _ = _ := by
        rw [hsnd, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hmiddle :
      (p ▷ (Δ[1] : SSet.{u})) ≫ fullH.h ≫ inlN =
        suffixH.h ≫ iSuffix ≫ inrN := by
    have hpush' :
        (factorMap ▷ (Δ[1] : SSet.{u})) ≫ factorH.h ≫ compMap ≫ inlN =
          (factorMap ▷ (Δ[1] : SSet.{u})) ≫ factorH.h ≫ sndMap ≫
            iSuffix ≫ inrN := by
      simpa only [compMap, sndMap, iSuffix, inlN, inrN, Category.assoc] using hpush
    exact hleft.symm.trans (hpush'.trans hright)
  exact hmiddle.symm

/-- The full and suffix contractions agree on a factorisation component. -/
theorem rightResolutionFactorClosureBoundary_h
    (n : ℕ) (k : Fin (n + 1)) :
    (CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) ▷ (Δ[1] : SSet.{u})) ≫
        (rightResolutionFullClosureHomotopy.{u} n).h =
      (SemiCartesianMonoidalCategory.snd
            (CategoryTheory.nerve
              (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
            (rightResolutionSuffix.{u} n k) ▷ (Δ[1] : SSet.{u})) ≫
        (rightResolutionSuffixClosureHomotopy.{u} n k).h := by
  let factorH := rightResolutionFactorClosureHomotopy.{u} n k
  let compMap := CategoryTheory.eComp SSet
    (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
      (extractionLast.{u} n)
  let sndMap := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
    (rightResolutionSuffix.{u} n k)
  let fullH := explicitNerveNatTransHomotopy
    (extractionPathClosureNatTrans.{u} n)
  let suffixH := explicitNerveNatTransHomotopy
    (rightResolutionSuffixClosureNatTrans.{u} n k)
  let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
  let inlN := pushout.inl (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let inrN := pushout.inr (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  have hpush := congrArg (fun q ↦ factorH.h ≫ q)
    (rightResolutionFactor_component_condition.{u} n k)
  have hpush' :
      factorH.h ≫ compMap ≫ inlN =
        factorH.h ≫ sndMap ≫ iSuffix ≫ inrN := by
    simpa only [compMap, sndMap, iSuffix, inlN, inrN, Category.assoc] using hpush
  have hfullDef :
      (rightResolutionFullClosureHomotopy.{u} n).h = fullH.h ≫ inlN := rfl
  have hfull :
      (compMap ▷ (Δ[1] : SSet.{u})) ≫
          (rightResolutionFullClosureHomotopy.{u} n).h =
        factorH.h ≫ compMap ≫ inlN := by
    have hc := congrArg (fun q ↦ q ≫ inlN)
      (rightResolutionFactorClosureHomotopy_comp_h.{u} n k)
    rw [hfullDef]
    simpa only [factorH, compMap, fullH, Category.assoc] using hc.symm
  have hsuffix :
      factorH.h ≫ sndMap ≫ iSuffix ≫ inrN =
        (sndMap ▷ (Δ[1] : SSet.{u})) ≫
          suffixH.h ≫ iSuffix ≫ inrN := by
    have hc := congrArg (fun q ↦ q ≫ iSuffix ≫ inrN)
      (rightResolutionFactorClosureHomotopy_snd_h.{u} n k)
    simpa only [factorH, sndMap, suffixH, Category.assoc] using hc
  have hsuffixDef :
      (sndMap ▷ (Δ[1] : SSet.{u})) ≫
          suffixH.h ≫ iSuffix ≫ inrN =
        (sndMap ▷ (Δ[1] : SSet.{u})) ≫
          (rightResolutionSuffixClosureHomotopy.{u} n k).h := by
    have hc := congrArg (fun q ↦ (sndMap ▷ (Δ[1] : SSet.{u})) ≫ q)
      (rightResolutionExplicitSuffixClosure_h_eq.{u} n k)
    simpa only [suffixH, iSuffix, inrN, Category.assoc] using hc
  calc
    _ = factorH.h ≫ compMap ≫ inlN := hfull
    _ = factorH.h ≫ sndMap ≫ iSuffix ≫ inrN := hpush'
    _ = (sndMap ▷ (Δ[1] : SSet.{u})) ≫
        suffixH.h ≫ iSuffix ≫ inrN := hsuffix
    _ = (sndMap ▷ (Δ[1] : SSet.{u})) ≫
        (rightResolutionSuffixClosureHomotopy.{u} n k).h := hsuffixDef

/-- The full-path contraction, curried in its interval variable. -/
def rightResolutionFullClosureCurry (n : ℕ) :
    rightResolutionFull.{u} n ⟶
      (ihom (Δ[1] : SSet.{u})).obj (rightResolutionObject.{u} n) :=
  transposeInternalHom
    (MonoidalClosed.curry (rightResolutionFullClosureHomotopy.{u} n).h)

/-- A suffix contraction, curried in its interval variable. -/
def rightResolutionSuffixClosureCurry (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionSuffix.{u} n k ⟶
      (ihom (Δ[1] : SSet.{u})).obj (rightResolutionObject.{u} n) :=
  transposeInternalHom
    (MonoidalClosed.curry (rightResolutionSuffixClosureHomotopy.{u} n k).h)

/-- The coproduct of the curried suffix contractions. -/
def rightResolutionSuffixClosureCoproductCurry (n : ℕ) :
    (∐ fun k : Fin (n + 1) ↦ rightResolutionSuffix.{u} n k) ⟶
      (ihom (Δ[1] : SSet.{u})).obj (rightResolutionObject.{u} n) :=
  Sigma.desc (rightResolutionSuffixClosureCurry.{u} n)

/-- The curried full and suffix contractions satisfy the pushout compatibility. -/
theorem rightResolutionClosureCurry_condition (n : ℕ) :
    rightResolutionFactorComposition.{u} n ≫
        rightResolutionFullClosureCurry.{u} n =
      rightResolutionFactorProjection.{u} n ≫
        rightResolutionSuffixClosureCoproductCurry.{u} n := by
  apply Sigma.hom_ext
  intro k
  let iFactor := Sigma.ι (rightResolutionFactor.{u} n) k
  let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
  let compMap := CategoryTheory.eComp SSet
    (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
      (extractionLast.{u} n)
  let sndMap := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
    (rightResolutionSuffix.{u} n k)
  have hcomp :
      iFactor ≫ rightResolutionFactorComposition.{u} n = compMap := by
    unfold iFactor compMap rightResolutionFactorComposition
    rw [Sigma.ι_desc]
  have hproj :
      iFactor ≫ rightResolutionFactorProjection.{u} n =
        sndMap ≫ iSuffix := by
    unfold iFactor iSuffix sndMap rightResolutionFactorProjection
    rw [Sigma.ι_desc]
  rw [← Category.assoc, hcomp, ← Category.assoc, hproj]
  unfold rightResolutionSuffixClosureCoproductCurry
  rw [Category.assoc, Sigma.ι_desc]
  apply transposeInternalHom_injective
  unfold rightResolutionFullClosureCurry rightResolutionSuffixClosureCurry
  rw [transposeInternalHom_comp, transposeInternalHom_comp,
    transposeInternalHom_transpose, transposeInternalHom_transpose]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  exact rightResolutionFactorClosureBoundary_h.{u} n k

/-- Undo a transposed internal-Hom map, keeping the parameter as the right tensor factor. -/
def uncurryTransposedInternalHom {A B Q : SSet.{u}}
    (f : B ⟶ (ihom A).obj Q) : B ⊗ A ⟶ Q :=
  MonoidalClosed.uncurry (transposeInternalHom f)

theorem uncurryTransposedInternalHom_pre
    {A B C Q : SSet.{u}} (i : C ⟶ B)
    (f : B ⟶ (ihom A).obj Q) :
    (i ▷ A) ≫ uncurryTransposedInternalHom f =
      uncurryTransposedInternalHom (i ≫ f) := by
  unfold uncurryTransposedInternalHom
  rw [transposeInternalHom_comp, MonoidalClosed.uncurry_pre_app]

theorem uncurryTransposedInternalHom_transpose_curry
    {A B Q : SSet.{u}} (h : B ⊗ A ⟶ Q) :
    uncurryTransposedInternalHom
        (transposeInternalHom (MonoidalClosed.curry h)) = h := by
  unfold uncurryTransposedInternalHom
  rw [transposeInternalHom_transpose, MonoidalClosed.uncurry_curry]

/-- The curried global contraction obtained from the pushout universal property. -/
def rightResolutionClosureCurry (n : ℕ) :
    rightResolutionObject.{u} n ⟶
      (ihom (Δ[1] : SSet.{u})).obj (rightResolutionObject.{u} n) :=
  pushout.desc (rightResolutionFullClosureCurry.{u} n)
    (rightResolutionSuffixClosureCoproductCurry.{u} n)
      (rightResolutionClosureCurry_condition.{u} n)

/-- The global cylinder map of the right-resolution contraction. -/
def rightResolutionClosureHomotopyMap (n : ℕ) :
    rightResolutionObject.{u} n ⊗ (Δ[1] : SSet.{u}) ⟶
      rightResolutionObject.{u} n :=
  uncurryTransposedInternalHom (rightResolutionClosureCurry.{u} n)

/-- Restricting the global cylinder to the full-path summand recovers its contraction. -/
theorem rightResolutionClosureHomotopyMap_inl (n : ℕ) :
    (pushout.inl (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) ▷ (Δ[1] : SSet.{u})) ≫
        rightResolutionClosureHomotopyMap.{u} n =
      (rightResolutionFullClosureHomotopy.{u} n).h := by
  unfold rightResolutionClosureHomotopyMap
  rw [uncurryTransposedInternalHom_pre]
  unfold rightResolutionClosureCurry
  rw [pushout.inl_desc]
  exact uncurryTransposedInternalHom_transpose_curry _

/-- Restricting the global cylinder to the suffix coproduct recovers every suffix
contraction. -/
theorem rightResolutionClosureHomotopyMap_inr (n : ℕ) :
    (pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) ▷ (Δ[1] : SSet.{u})) ≫
        rightResolutionClosureHomotopyMap.{u} n =
      uncurryTransposedInternalHom
        (rightResolutionSuffixClosureCoproductCurry.{u} n) := by
  unfold rightResolutionClosureHomotopyMap
  rw [uncurryTransposedInternalHom_pre]
  unfold rightResolutionClosureCurry
  rw [pushout.inr_desc]

/-- Restricting the global cylinder to one suffix summand recovers that contraction. -/
theorem rightResolutionClosureHomotopyMap_suffix
    (n : ℕ) (k : Fin (n + 1)) :
    ((Sigma.ι (rightResolutionSuffix.{u} n) k ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n)) ▷
        (Δ[1] : SSet.{u})) ≫ rightResolutionClosureHomotopyMap.{u} n =
      (rightResolutionSuffixClosureHomotopy.{u} n k).h := by
  let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
  let inrN := pushout.inr (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  calc
    _ = (iSuffix ▷ (Δ[1] : SSet.{u})) ≫
        (inrN ▷ (Δ[1] : SSet.{u})) ≫
          rightResolutionClosureHomotopyMap.{u} n := by
      rw [MonoidalCategory.comp_whiskerRight]
      simp only [Category.assoc]
      rfl
    _ = (iSuffix ▷ (Δ[1] : SSet.{u})) ≫
        uncurryTransposedInternalHom
          (rightResolutionSuffixClosureCoproductCurry.{u} n) := by
      rw [rightResolutionClosureHomotopyMap_inr]
    _ = uncurryTransposedInternalHom
        (iSuffix ≫ rightResolutionSuffixClosureCoproductCurry.{u} n) :=
      uncurryTransposedInternalHom_pre _ _
    _ = uncurryTransposedInternalHom
        (rightResolutionSuffixClosureCurry.{u} n k) := by
      unfold iSuffix rightResolutionSuffixClosureCoproductCurry
      rw [Sigma.ι_desc]
    _ = _ := by
      unfold rightResolutionSuffixClosureCurry
      exact uncurryTransposedInternalHom_transpose_curry _

/-- The right resolution simplicially deformation-retracts onto its standard-simplex
coordinate section. -/
def rightResolutionClosureHomotopy (n : ℕ) :
    SSet.Homotopy (𝟙 (rightResolutionObject.{u} n))
      (rightResolutionCoordinate.{u} n ≫ rightResolutionSection.{u} n) where
  h := rightResolutionClosureHomotopyMap.{u} n
  h₀ := by
    apply pushout.hom_ext
    · let inlN := pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)
      change inlN ≫ SSet.ι₀ ≫ rightResolutionClosureHomotopyMap.{u} n = inlN
      calc
        inlN ≫ SSet.ι₀ ≫ rightResolutionClosureHomotopyMap.{u} n =
            SSet.ι₀ ≫ (inlN ▷ (Δ[1] : SSet.{u})) ≫
              rightResolutionClosureHomotopyMap.{u} n := by
          rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc]
        _ = SSet.ι₀ ≫ (rightResolutionFullClosureHomotopy.{u} n).h := by
          rw [rightResolutionClosureHomotopyMap_inl]
        _ = inlN := (rightResolutionFullClosureHomotopy.{u} n).h₀
    · apply Sigma.hom_ext
      intro k
      let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
      let inrN := pushout.inr (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)
      change iSuffix ≫ inrN ≫ SSet.ι₀ ≫
        rightResolutionClosureHomotopyMap.{u} n = iSuffix ≫ inrN
      calc
        iSuffix ≫ inrN ≫ SSet.ι₀ ≫
              rightResolutionClosureHomotopyMap.{u} n =
            SSet.ι₀ ≫ ((iSuffix ≫ inrN) ▷ (Δ[1] : SSet.{u})) ≫
              rightResolutionClosureHomotopyMap.{u} n := by
          rw [← Category.assoc, ← Category.assoc, ← SSet.ι₀_comp,
            Category.assoc]
        _ = SSet.ι₀ ≫ (rightResolutionSuffixClosureHomotopy.{u} n k).h := by
          rw [rightResolutionClosureHomotopyMap_suffix]
        _ = iSuffix ≫ inrN :=
          (rightResolutionSuffixClosureHomotopy.{u} n k).h₀
  h₁ := by
    apply pushout.hom_ext
    · let inlN := pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)
      change inlN ≫ SSet.ι₁ ≫ rightResolutionClosureHomotopyMap.{u} n =
        inlN ≫ rightResolutionCoordinate.{u} n ≫ rightResolutionSection.{u} n
      calc
        inlN ≫ SSet.ι₁ ≫ rightResolutionClosureHomotopyMap.{u} n =
            SSet.ι₁ ≫ (inlN ▷ (Δ[1] : SSet.{u})) ≫
              rightResolutionClosureHomotopyMap.{u} n := by
          rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc]
        _ = SSet.ι₁ ≫ (rightResolutionFullClosureHomotopy.{u} n).h := by
          rw [rightResolutionClosureHomotopyMap_inl]
        _ = rightResolutionFullCoordinate.{u} n ≫
            rightResolutionSection.{u} n :=
          (rightResolutionFullClosureHomotopy.{u} n).h₁
        _ = inlN ≫ rightResolutionCoordinate.{u} n ≫
            rightResolutionSection.{u} n := by
          have hc := congrArg (fun q ↦ q ≫ rightResolutionSection.{u} n)
            (rightResolution_inl_coordinate.{u} n)
          simpa only [inlN, Category.assoc] using hc.symm
    · apply Sigma.hom_ext
      intro k
      let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
      let inrN := pushout.inr (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)
      change iSuffix ≫ inrN ≫ SSet.ι₁ ≫
          rightResolutionClosureHomotopyMap.{u} n =
        iSuffix ≫ inrN ≫ rightResolutionCoordinate.{u} n ≫
          rightResolutionSection.{u} n
      calc
        iSuffix ≫ inrN ≫ SSet.ι₁ ≫
              rightResolutionClosureHomotopyMap.{u} n =
            SSet.ι₁ ≫ ((iSuffix ≫ inrN) ▷ (Δ[1] : SSet.{u})) ≫
              rightResolutionClosureHomotopyMap.{u} n := by
          rw [← Category.assoc, ← Category.assoc, ← SSet.ι₁_comp,
            Category.assoc]
        _ = SSet.ι₁ ≫ (rightResolutionSuffixClosureHomotopy.{u} n k).h := by
          rw [rightResolutionClosureHomotopyMap_suffix]
        _ = rightResolutionSuffixCoordinate.{u} n k ≫
            rightResolutionSection.{u} n :=
          (rightResolutionSuffixClosureHomotopy.{u} n k).h₁
        _ = iSuffix ≫ inrN ≫ rightResolutionCoordinate.{u} n ≫
            rightResolutionSection.{u} n := by
          have hc := congrArg (fun q ↦ iSuffix ≫ q)
            (rightResolution_inr_coordinate.{u} n)
          have hc' :
              iSuffix ≫ inrN ≫ rightResolutionCoordinate.{u} n =
                rightResolutionSuffixCoordinate.{u} n k := by
            simpa only [iSuffix, inrN, Category.assoc, Sigma.ι_desc] using hc
          have hs := congrArg (fun q ↦ q ≫ rightResolutionSection.{u} n) hc'
          simpa only [Category.assoc] using hs.symm
  rel := by
    ext U x
    exact x.1.2.elim

/-- The global contraction is constant on the canonical standard-simplex section. -/
theorem rightResolutionClosureHomotopyMap_section (n : ℕ) :
    (rightResolutionSection.{u} n ▷ (Δ[1] : SSet.{u})) ≫
        rightResolutionClosureHomotopyMap.{u} n =
      CartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        rightResolutionSection.{u} n := by
  let a := (SSet.stdSimplex.isoNerve.{u} n).hom
  let b := CategoryTheory.nerveMap (extractionPathFunctor.{u} n)
  let c := pushout.inl (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let alpha := extractionPathClosureNatTrans.{u} n
  let H := explicitNerveNatTransHomotopy alpha
  letI (X Y : extractionFirst.{u} n ⟶ extractionLast.{u} n) :
      Subsingleton (X ⟶ Y) :=
    CoherentNervePathFiltration.Path.thickPathHomSubsingleton X Y
  have hPre :
      (b ▷ (Δ[1] : SSet.{u})) ≫ H.h =
        CartesianMonoidalCategory.fst
            (CategoryTheory.nerve (CoherentOrdinal.{u} n)) (Δ[1] : SSet.{u}) ≫ b := by
    change (CategoryTheory.nerveMap (extractionPathFunctor.{u} n) ▷
          (Δ[1] : SSet.{u})) ≫
        explicitNerveNatTransHomotopyMap alpha =
      CartesianMonoidalCategory.fst
          (CategoryTheory.nerve (CoherentOrdinal.{u} n)) (Δ[1] : SSet.{u}) ≫
        CategoryTheory.nerveMap (extractionPathFunctor.{u} n)
    rw [explicitNerveNatTransHomotopyMap_precomp_of_subsingleton]
    convert explicitNerveNatTransHomotopyMap_id
      (extractionPathFunctor.{u} n) using 1
    ext U x i
    rename_i q
    dsimp [explicitNerveNatTransHomotopyMap, natTransCylinderFunctor,
      natTransComposableArrowFunctor, liftedIntervalToFinTwo,
      CategoryTheory.nerveMap,
      CoherentNervePathFiltration.Path.nerveTypeProductIsoExplicit]
    simp only [CategoryTheory.Functor.mapComposableArrows_obj_obj,
      CategoryTheory.Functor.prod'_obj, CategoryTheory.Functor.uncurry_obj_obj,
      CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.whiskeringLeft_obj_obj]
    dsimp [liftedIntervalToFinTwo, natTransComposableArrowFunctor]
    let A : CoherentOrdinal.{u} n :=
      (((𝟙 (CategoryTheory.nerve (CoherentOrdinal.{u} n))) ⊗ₘ
          (SSet.stdSimplex.isoNerve.{u} 1).hom).app U x).1.obj i
    let t : Fin 2 := ULift.orderIso
      ((((𝟙 (CategoryTheory.nerve (CoherentOrdinal.{u} n))) ⊗ₘ
          (SSet.stdSimplex.isoNerve.{u} 1).hom).app U x).2.obj i)
    change _ ∈
        ((ComposableArrows.mk₁
          ((Functor.whiskerLeft (extractionPathFunctor.{u} n) alpha).app A)).obj t).I ↔
      _ ∈
        ((ComposableArrows.mk₁
          (𝟙 ((extractionPathFunctor.{u} n).obj A))).obj t).I
    refine Fin.cases ?_ (fun j ↦ ?_) t
    · rfl
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      change _ ∈
          ((extractionPathFunctor.{u} n).obj
            ((extractionCoordinateFunctor.{u} n).obj
              ((extractionPathFunctor.{u} n).obj A))).I ↔
        _ ∈ ((extractionPathFunctor.{u} n).obj A).I
      have hObj := congrArg
        (fun F : CoherentOrdinal.{u} n ⥤ CoherentOrdinal.{u} n ↦ F.obj A)
        (extractionPathFunctor_comp_coordinateFunctor.{u} n)
      exact Iff.of_eq (by
        simpa only [CategoryTheory.Functor.comp_obj,
          CategoryTheory.Functor.id_obj] using congrArg
            (fun B : CoherentOrdinal.{u} n ↦
              q ∈ ((extractionPathFunctor.{u} n).obj B).I) hObj)
  unfold rightResolutionSection
  change ((a ≫ b ≫ c) ▷ (Δ[1] : SSet.{u})) ≫
      rightResolutionClosureHomotopyMap.{u} n =
    CartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
      a ≫ b ≫ c
  calc
    ((a ≫ b ≫ c) ▷ (Δ[1] : SSet.{u})) ≫
        rightResolutionClosureHomotopyMap.{u} n =
      (a ▷ (Δ[1] : SSet.{u})) ≫ (b ▷ (Δ[1] : SSet.{u})) ≫
        (c ▷ (Δ[1] : SSet.{u})) ≫ rightResolutionClosureHomotopyMap.{u} n := by
          rw [MonoidalCategory.comp_whiskerRight,
            MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
    _ = (a ▷ (Δ[1] : SSet.{u})) ≫
        (b ▷ (Δ[1] : SSet.{u})) ≫ H.h ≫ c := by
      rw [rightResolutionClosureHomotopyMap_inl]
      rfl
    _ = (a ▷ (Δ[1] : SSet.{u})) ≫
        CartesianMonoidalCategory.fst
            (CategoryTheory.nerve (CoherentOrdinal.{u} n)) (Δ[1] : SSet.{u}) ≫
          b ≫ c := by
      simpa only [Category.assoc] using congrArg
        (fun f ↦ (a ▷ (Δ[1] : SSet.{u})) ≫ f ≫ c) hPre
    _ = CartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        a ≫ b ≫ c := by
      rw [← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst]
      simp only [Category.assoc]

/-- Explicit simplicial homotopy-equivalence data for the resolution coordinate. -/
def rightResolutionCoordinateHomotopyEquivalenceData (n : ℕ) :
    SimplicialHomotopyEquivalenceData (rightResolutionCoordinate.{u} n) where
  inverse := rightResolutionSection.{u} n
  unit := rightResolutionClosureHomotopy.{u} n
  counit := SSet.RelativeMorphism.Homotopy.ofEq
    (congrArg
      (SSet.RelativeMorphism.botEquiv
        (X := (Δ[n] : SSet.{u})) (Y := (Δ[n] : SSet.{u}))).symm
      (rightResolutionSection_coordinate.{u} n))

/-- In every cosimplicial degree, restriction along the right-resolution coordinate is an
adjoint equivalence of functor quasicategories with a Kan target. -/
noncomputable def rightResolutionCoordinatePrecompBicategoricalEquivalence
    (n : ℕ) (Q : SSet.{u}) [SSet.KanComplex Q] :
    Bicategory.Equivalence
      (internalHomQCat (Δ[n] : SSet.{u}) Q inferInstance)
      (internalHomQCat (rightResolutionObject.{u} n) Q inferInstance) :=
  internalHomPrecompBicategoricalEquivalenceOfSimplicialHomotopyEquivalence
    (rightResolutionCoordinate.{u} n)
    (rightResolutionCoordinateHomotopyEquivalenceData.{u} n)

/-- In every cosimplicial degree, restriction along the right-resolution coordinate is a
bicategorical equivalence of functor quasicategories with a Kan target. -/
theorem rightResolutionCoordinatePrecomp_isBicategoricalEquivalence
    (n : ℕ) (Q : SSet.{u}) [SSet.KanComplex Q] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp (rightResolutionCoordinate.{u} n) Q) :
          internalHomQCat (Δ[n] : SSet.{u}) Q inferInstance ⟶
            internalHomQCat (rightResolutionObject.{u} n) Q inferInstance) :=
  internalHomPrecomp_isBicategoricalEquivalence_of_simplicialHomotopyEquivalence
    (rightResolutionCoordinate.{u} n)
    (rightResolutionCoordinateHomotopyEquivalenceData.{u} n)

/-- On vertices, the degreewise functor-complex equivalence is exactly the component of the
right-resolution singular comparison. -/
theorem rightResolutionCoordinatePrecomp_vertex
    (K : SSet.{u}) (n : ℕ)
    (x : K.obj (op (SimplexCategory.mk n))) :
    internalHomVertexMap (rightResolutionObject.{u} n) K
        ((internalHomPrecomp (rightResolutionCoordinate.{u} n) K).app _
          (SSet.unitHomEquiv ((ihom (Δ[n] : SSet.{u})).obj K)
            (MonoidalClosed.curry' (SSet.yonedaEquiv.symm x)))) =
      (rightResolutionSingularComparison K).app
        (op (SimplexCategory.mk n)) x := by
  rw [internalHomVertexMap_precomp,
    rightResolutionSingularComparison_app]
  change rightResolutionCoordinate.{u} n ≫
      internalHomVertexMap (Δ[n] : SSet.{u}) K
        (SSet.unitHomEquiv ((ihom (Δ[n] : SSet.{u})).obj K)
          (MonoidalClosed.curry' (SSet.yonedaEquiv.symm x))) =
    rightResolutionCoordinate.{u} n ≫ SSet.yonedaEquiv.symm x
  congr 1

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
