/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightMappingResolution

/-! # Reconstructing coherent simplices from the right resolution

A map from the right coherent-nerve resolution into one enriched Hom object determines the
object row and all enriched path maps of a coherent simplex.  The pushout relation on the
resolution supplies exactly the source-to-final composition law needed for the enriched-functor
axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory Simplicial

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

/-- The source index represented by a zero-side vertex of the final-step interval. -/
def rightResolutionSourceIndexOfZero {n : ℕ}
    (i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0) : Fin (n + 1) :=
  i.as.down.castPred (by
    intro h
    change (if i.as.down.val = n + 1 then 1 else 0) = 0 at hi
    simp [h] at hi)

/-- A zero-side vertex is exactly the source vertex determined by its source index. -/
theorem rightResolutionSourceVertex_eq_of_zero {n : ℕ}
    (i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0) :
    rightResolutionSourceVertex.{u} n (rightResolutionSourceIndexOfZero i hi) = i := by
  cases i with
  | mk a =>
      apply congrArg CategoryTheory.SimplicialThickening.mk
      apply ULift.ext
      apply Fin.ext
      rfl

/-- A nonzero-side vertex of the final-step interval is the final vertex. -/
theorem rightResolutionFinalVertex_eq_of_nonzero {n : ℕ}
    (i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as ≠ 0) :
    extractionLast.{u} n = i := by
  cases i with
  | mk a =>
      apply congrArg CategoryTheory.SimplicialThickening.mk
      apply ULift.ext
      apply Fin.ext
      change n + 1 = a.down.val
      by_contra h
      apply hi
      change (if a.down.val = n + 1 then 1 else 0) = 0
      simp [Ne.symm h]

/-- The object row of a coherent simplex reconstructed from the right resolution. -/
abbrev rightResolutionCoherentObject {n : ℕ} (X Y : C)
    (i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) : C :=
  coherentArrowObject C X Y (rightConeIntervalSimplex n) i

/-- Evaluate a map out of the right resolution on one suffix summand. -/
def rightResolutionSuffixEvaluation {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (k : Fin (n + 1)) :
    rightResolutionSuffix.{u} n k ⟶ (X ⟶[SSet] Y) :=
  Sigma.ι (rightResolutionSuffix.{u} n) k ≫
    pushout.inr (rightResolutionFactorComposition.{u} n)
      (rightResolutionFactorProjection.{u} n) ≫ q

/-- Evaluate a map out of the resolution on the full-path summand. -/
def rightResolutionFullEvaluation {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    rightResolutionFull.{u} n ⟶ (X ⟶[SSet] Y) :=
  pushout.inl (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n) ≫ q

/-- Pair a suffix with the canonical prefix ending at its source. -/
def rightResolutionCanonicalFactorMap (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionSuffix.{u} n k ⟶ rightResolutionFactor.{u} n k :=
  CartesianMonoidalCategory.lift
    (SSet.const (X := rightResolutionSuffix.{u} n k)
      (CategoryTheory.nerveEquiv.symm
        (rightResolutionCanonicalPrefix.{u} n k)))
    (𝟙 _)

/-- Composing a canonical prefix with a suffix is the corresponding full path. -/
theorem rightResolutionCanonicalFactorMap_comp (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionCanonicalFactorMap.{u} n k ≫
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) =
      prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k) := by
  ext U x
  rfl

/-- Projecting a canonical-prefix factor recovers its suffix. -/
theorem rightResolutionCanonicalFactorMap_snd (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionCanonicalFactorMap.{u} n k ≫
        SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
          (rightResolutionSuffix.{u} n k) =
      𝟙 (rightResolutionSuffix.{u} n k) := by
  unfold rightResolutionCanonicalFactorMap
  exact CartesianMonoidalCategory.lift_snd _ _

/-- Evaluation after the canonical prefix agrees with evaluation on the suffix summand. -/
theorem rightResolutionPrependEvaluation_eq_suffixEvaluation
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (k : Fin (n + 1)) :
    prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k) ≫
        rightResolutionFullEvaluation C q =
      rightResolutionSuffixEvaluation C q k := by
  change pushout (rightResolutionFactorComposition.{u} n)
      (rightResolutionFactorProjection.{u} n) ⟶ (X ⟶[SSet] Y) at q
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
  unfold rightResolutionFullEvaluation rightResolutionSuffixEvaluation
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

/-- Evaluate from one source vertex to the final vertex. -/
def rightResolutionSourceToLastEvaluation {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (k : Fin (n + 1)) :
    rightResolutionSuffix.{u} n k ⟶ (X ⟶[SSet] Y) :=
  prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n k) ≫
    rightResolutionFullEvaluation C q

/-- The pushout relation evaluated at one source index. -/
theorem rightResolutionEvaluation_condition
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (k : Fin (n + 1)) :
    CategoryTheory.eComp SSet
        (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
          (extractionLast.{u} n) ≫
      rightResolutionFullEvaluation C q =
    SemiCartesianMonoidalCategory.snd
        (CategoryTheory.nerve
          (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
        (rightResolutionSuffix.{u} n k) ≫
      rightResolutionSuffixEvaluation C q k := by
  change pushout (rightResolutionFactorComposition.{u} n)
      (rightResolutionFactorProjection.{u} n) ⟶ (X ⟶[SSet] Y) at q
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
  have hcomponent := congrArg (fun r => iFactor ≫ r ≫ q) hcondition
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
  let inlN := pushout.inl (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let inrN := pushout.inr (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let compMap := CategoryTheory.eComp SSet
    (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
      (extractionLast.{u} n)
  let sndMap := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
    (rightResolutionSuffix.{u} n k)
  unfold rightResolutionFullEvaluation rightResolutionSuffixEvaluation
  calc
    compMap ≫ inlN ≫ q =
      (iFactor ≫ rightResolutionFactorComposition.{u} n) ≫ inlN ≫ q := by
        rw [hcomp]
    _ = (iFactor ≫ rightResolutionFactorProjection.{u} n) ≫ inrN ≫ q := by
      simpa only [inlN, inrN, Category.assoc] using hcomponent
    _ = (sndMap ≫ iSuffix) ≫ inrN ≫ q := by rw [hsnd]
    _ = sndMap ≫ (iSuffix ≫ inrN ≫ q) := by simp only [Category.assoc]

/-- Prepending a canonical prefix commutes with composition of paths. -/
theorem prependCanonicalPrefix_comp
    {n : ℕ} (a b : Fin (n + 1)) :
    CategoryTheory.eComp SSet
        (rightResolutionSourceVertex.{u} n a)
        (rightResolutionSourceVertex.{u} n b)
        (extractionLast.{u} n) ≫
      prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n a) =
    (prependFixedPathMap
        (rightResolutionCanonicalPrefix.{u} n a) ⊗ₘ
      𝟙 (rightResolutionSuffix.{u} n b)) ≫
      CategoryTheory.eComp SSet
        (extractionFirst.{u} n)
        (rightResolutionSourceVertex.{u} n b)
        (extractionLast.{u} n) := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply CategoryTheory.Functor.ext
    (h_obj := fun t => by
      apply CategoryTheory.SimplicialThickening.Path.ext
      change (rightResolutionCanonicalPrefix.{u} n a).I ∪
          ((x.1.obj t).I ∪ (x.2.obj t).I) =
        ((rightResolutionCanonicalPrefix.{u} n a).I ∪ (x.1.obj t).I) ∪
          (x.2.obj t).I
      exact (Set.union_assoc _ _ _).symm)
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

/-- Source-to-final evaluations satisfy the required left-composition law. -/
theorem rightResolutionSourceToLastEvaluation_comp
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (a b : Fin (n + 1)) :
    CategoryTheory.eComp SSet
        (rightResolutionSourceVertex.{u} n a)
        (rightResolutionSourceVertex.{u} n b)
        (extractionLast.{u} n) ≫
      rightResolutionSourceToLastEvaluation C q a =
    SemiCartesianMonoidalCategory.snd
        (CategoryTheory.nerve
          (rightResolutionSourceVertex.{u} n a ⟶
            rightResolutionSourceVertex.{u} n b))
        (rightResolutionSuffix.{u} n b) ≫
      rightResolutionSourceToLastEvaluation C q b := by
  unfold rightResolutionSourceToLastEvaluation
  calc
    CategoryTheory.eComp SSet
          (rightResolutionSourceVertex.{u} n a)
          (rightResolutionSourceVertex.{u} n b)
          (extractionLast.{u} n) ≫
        (prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n a) ≫
          rightResolutionFullEvaluation C q) =
      (CategoryTheory.eComp SSet
          (rightResolutionSourceVertex.{u} n a)
          (rightResolutionSourceVertex.{u} n b)
          (extractionLast.{u} n) ≫
        prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n a)) ≫
          rightResolutionFullEvaluation C q := by rw [Category.assoc]
    _ = ((prependFixedPathMap
          (rightResolutionCanonicalPrefix.{u} n a) ⊗ₘ
        𝟙 (rightResolutionSuffix.{u} n b)) ≫
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n)
          (rightResolutionSourceVertex.{u} n b)
          (extractionLast.{u} n)) ≫
        rightResolutionFullEvaluation C q := by rw [prependCanonicalPrefix_comp]
    _ = (prependFixedPathMap
          (rightResolutionCanonicalPrefix.{u} n a) ⊗ₘ
        𝟙 (rightResolutionSuffix.{u} n b)) ≫
      (CategoryTheory.eComp SSet
          (extractionFirst.{u} n)
          (rightResolutionSourceVertex.{u} n b)
          (extractionLast.{u} n) ≫
        rightResolutionFullEvaluation C q) := Category.assoc _ _ _
    _ = (prependFixedPathMap
          (rightResolutionCanonicalPrefix.{u} n a) ⊗ₘ
        𝟙 (rightResolutionSuffix.{u} n b)) ≫
      (SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n b))
          (rightResolutionSuffix.{u} n b) ≫
        rightResolutionSuffixEvaluation C q b) := by
      rw [rightResolutionEvaluation_condition C q b]
    _ = SemiCartesianMonoidalCategory.snd
        (CategoryTheory.nerve
          (rightResolutionSourceVertex.{u} n a ⟶
            rightResolutionSourceVertex.{u} n b))
        (rightResolutionSuffix.{u} n b) ≫
      rightResolutionSuffixEvaluation C q b := by
      let preAB : CategoryTheory.nerve
          (rightResolutionSourceVertex.{u} n a ⟶
            rightResolutionSourceVertex.{u} n b) ⟶
          CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n b) :=
        prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n a)
      have ht := CartesianMonoidalCategory.tensorHom_snd
        preAB (𝟙 (rightResolutionSuffix.{u} n b))
      have ht' := congrArg
        (fun r => r ≫ rightResolutionSuffixEvaluation C q b) ht
      simpa only [preAB, Category.assoc, Category.id_comp] using ht'
    _ = SemiCartesianMonoidalCategory.snd
        (CategoryTheory.nerve
          (rightResolutionSourceVertex.{u} n a ⟶
            rightResolutionSourceVertex.{u} n b))
        (rightResolutionSuffix.{u} n b) ≫
      rightResolutionSourceToLastEvaluation C q b := by
      have h := congrArg
        (fun r => SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (rightResolutionSourceVertex.{u} n a ⟶
              rightResolutionSourceVertex.{u} n b))
          (rightResolutionSuffix.{u} n b) ≫ r)
        (rightResolutionPrependEvaluation_eq_suffixEvaluation C q b).symm
      simpa only [rightResolutionSourceToLastEvaluation] using h

/-- The source-to-final map attached to a zero/nonzero pair of vertices. -/
noncomputable def rightResolutionCoherentLeftRightMap
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0)
    (hj : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0) :
    CategoryTheory.nerve (i ⟶ j) ⟶
      (rightResolutionCoherentObject C X Y i ⟶[SSet]
        rightResolutionCoherentObject C X Y j) :=
  let k := rightResolutionSourceIndexOfZero i hi
  let hiEq : i = rightResolutionSourceVertex.{u} n k :=
    (rightResolutionSourceVertex_eq_of_zero i hi).symm
  let hjEq : j = extractionLast.{u} n :=
    (rightResolutionFinalVertex_eq_of_nonzero j hj).symm
  let pathEq := congrArg₂
    (fun a b : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n) =>
      CategoryTheory.nerve (a ⟶ b)) hiEq hjEq
  (eqToHom pathEq ≫ rightResolutionSourceToLastEvaluation C q k) ≫
    eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
      (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) i hi)
      (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) j hj))

/-- The enriched map carried by a map out of the right resolution. -/
noncomputable def rightResolutionCoherentMap {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) :
    CategoryTheory.nerve (i ⟶ j) ⟶
      (rightResolutionCoherentObject C X Y i ⟶[SSet]
        rightResolutionCoherentObject C X Y j) := by
  classical
  by_cases hi : intervalValue (rightConeIntervalSimplex n) i.as = 0
  · by_cases hj : intervalValue (rightConeIntervalSimplex n) j.as = 0
    · exact
        (SemiCartesianMonoidalCategory.toUnit
            (CategoryTheory.nerve (i ⟶ j)) ≫ eId SSet X) ≫
          eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
            (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) i hi)
            (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) j hj))
    · exact rightResolutionCoherentLeftRightMap C q i j hi hj
  · by_cases hj : intervalValue (rightConeIntervalSimplex n) j.as = 0
    · have hnot : ¬ i.as ≤ j.as := by
        intro hij
        have hm := intervalValue_mono (rightConeIntervalSimplex n) hij
        rw [Fin.eq_one_of_ne_zero _ hi, hj] at hm
        omega
      exact
        CoherentNervePathFiltration.Path.mapFromNerveThickPathOfNotLE hnot
            (Y ⟶[SSet] X) ≫
          eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
            (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) i hi)
            (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) j hj))
    · exact
        (SemiCartesianMonoidalCategory.toUnit
            (CategoryTheory.nerve (i ⟶ j)) ≫ eId SSet Y) ≫
          eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
            (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) i hi)
            (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) j hj))

theorem rightResolutionCoherentLeftRightMap_exact
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (a : Fin (n + 1))
    (hi : intervalValue (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex.{u} n a).as = 0)
    (hj : intervalValue (rightConeIntervalSimplex n)
      (extractionLast.{u} n).as ≠ 0) :
    rightResolutionCoherentLeftRightMap C q
        (rightResolutionSourceVertex n a) (extractionLast n) hi hj =
      rightResolutionSourceToLastEvaluation C q a ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
          (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n)
            (rightResolutionSourceVertex n a) hi)
          (coherentArrowRightEq C X Y (rightConeIntervalSimplex n)
            (extractionLast n) hj)) := by
  unfold rightResolutionCoherentLeftRightMap rightResolutionSourceIndexOfZero
  simp only [rightResolutionSourceVertex]
  congr 1

theorem rightResolutionCoherentMap_left_left
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0)
    (hj : intervalValue (rightConeIntervalSimplex n) j.as = 0) :
    rightResolutionCoherentMap C q i j =
      (SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet X) ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
          (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) i hi)
          (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) j hj)) := by
  unfold rightResolutionCoherentMap
  rw [dif_pos hi, dif_pos hj]

theorem rightResolutionCoherentMap_left_right
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0)
    (hj : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0) :
    rightResolutionCoherentMap C q i j =
      rightResolutionCoherentLeftRightMap C q i j hi hj := by
  unfold rightResolutionCoherentMap
  rw [dif_pos hi, dif_neg hj]

theorem rightResolutionCoherentMap_right_left
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as ≠ 0)
    (hj : intervalValue (rightConeIntervalSimplex n) j.as = 0) :
    rightResolutionCoherentMap C q i j =
      CoherentNervePathFiltration.Path.mapFromNerveThickPathOfNotLE (by
        intro hij
        have hm := intervalValue_mono (rightConeIntervalSimplex n) hij
        rw [Fin.eq_one_of_ne_zero _ hi, hj] at hm
        omega)
          (Y ⟶[SSet] X) ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
          (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) i hi)
          (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) j hj)) := by
  unfold rightResolutionCoherentMap
  rw [dif_neg hi, dif_pos hj]

theorem rightResolutionCoherentMap_right_right
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as ≠ 0)
    (hj : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0) :
    rightResolutionCoherentMap C q i j =
      (SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet Y) ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
          (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) i hi)
          (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) j hj)) := by
  unfold rightResolutionCoherentMap
  rw [dif_neg hi, dif_neg hj]

theorem rightResolutionCoherentMap_self
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) :
    rightResolutionCoherentMap C q i i =
      SemiCartesianMonoidalCategory.toUnit _ ≫
        eId SSet (rightResolutionCoherentObject C X Y i) := by
  classical
  by_cases hi : intervalValue (rightConeIntervalSimplex n) i.as = 0
  · rw [rightResolutionCoherentMap_left_left C q i i hi hi]
    simp [rightResolutionCoherentObject, coherentArrowObject, hi]
  · rw [rightResolutionCoherentMap_right_right C q i i hi hi]
    simp [rightResolutionCoherentObject, coherentArrowObject, hi]

theorem rightResolutionCoherentMap_id
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) :
    eId SSet i ≫ rightResolutionCoherentMap C q i i =
      eId SSet (rightResolutionCoherentObject C X Y i) := by
  rw [rightResolutionCoherentMap_self]
  rw [← Category.assoc]
  have he : eId SSet i ≫
      SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (i ⟶ i)) =
    𝟙 (𝟙_ SSet) := SemiCartesianMonoidalCategory.toUnit_unique _ _
  rw [he, Category.id_comp]

theorem rightResolutionCoherentMap_comp_zero_zero_one
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j k : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0)
    (hj : intervalValue (rightConeIntervalSimplex n) j.as = 0)
    (hk : intervalValue (rightConeIntervalSimplex n) k.as ≠ 0) :
    CategoryTheory.eComp SSet i j k ≫ rightResolutionCoherentMap C q i k =
      (rightResolutionCoherentMap C q i j ⊗ₘ
        rightResolutionCoherentMap C q j k) ≫
      CategoryTheory.eComp SSet
        (rightResolutionCoherentObject C X Y i)
        (rightResolutionCoherentObject C X Y j)
        (rightResolutionCoherentObject C X Y k) := by
  let a := rightResolutionSourceIndexOfZero i hi
  let b := rightResolutionSourceIndexOfZero j hj
  have ei : rightResolutionSourceVertex.{u} n a = i :=
    rightResolutionSourceVertex_eq_of_zero i hi
  have ej : rightResolutionSourceVertex.{u} n b = j :=
    rightResolutionSourceVertex_eq_of_zero j hj
  have ek : extractionLast.{u} n = k :=
    rightResolutionFinalVertex_eq_of_nonzero k hk
  rw [← ei, ← ej, ← ek]
  let hia : intervalValue (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex.{u} n a).as = 0 :=
    rightResolutionSourceVertex_interval_zero n a
  let hjb : intervalValue (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex.{u} n b).as = 0 :=
    rightResolutionSourceVertex_interval_zero n b
  let hkl : intervalValue (rightConeIntervalSimplex n)
      (extractionLast.{u} n).as ≠ 0 := by
    change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
    simp [finalStepOrderHom]
  rw [rightResolutionCoherentMap_left_right C q _ _ hia hkl,
    rightResolutionCoherentMap_left_left C q _ _ hia hjb,
    rightResolutionCoherentMap_left_right C q _ _ hjb hkl]
  rw [rightResolutionCoherentLeftRightMap_exact C q a hia hkl,
    rightResolutionCoherentLeftRightMap_exact C q b hjb hkl]
  let ha := coherentArrowLeftEq C X Y (rightConeIntervalSimplex n)
    (rightResolutionSourceVertex n a) hia
  let hb := coherentArrowLeftEq C X Y (rightConeIntervalSimplex n)
    (rightResolutionSourceVertex n b) hjb
  let hc := coherentArrowRightEq C X Y (rightConeIntervalSimplex n)
    (extractionLast n) hkl
  let eAB := congrArg₂ (fun A B : C => A ⟶[SSet] B) ha hb
  let eBC := congrArg₂ (fun A B : C => A ⟶[SSet] B) hb hc
  let eAC := congrArg₂ (fun A B : C => A ⟶[SSet] B) ha hc
  let A := CategoryTheory.nerve
    (rightResolutionSourceVertex.{u} n a ⟶ rightResolutionSourceVertex.{u} n b)
  let B := rightResolutionSuffix.{u} n b
  let evalB := rightResolutionSourceToLastEvaluation C q b
  let unitMap := SemiCartesianMonoidalCategory.toUnit A ≫ eId SSet X
  let sndAB := SemiCartesianMonoidalCategory.snd A B
  have hsource := rightResolutionSourceToLastEvaluation_comp C q a b
  have hunit := parameterizedLeftUnit C A B X Y evalB
  have htransport :=
    CoherentNervePathFiltration.eComp_eqToHom_of_obj_eq ha hb hc
  calc
    CategoryTheory.eComp SSet
          (rightResolutionSourceVertex.{u} n a)
          (rightResolutionSourceVertex.{u} n b)
          (extractionLast.{u} n) ≫
        (rightResolutionSourceToLastEvaluation C q a ≫ eqToHom eAC) =
      (sndAB ≫ evalB) ≫ eqToHom eAC := by
        rw [← Category.assoc, hsource]
    _ = ((unitMap ⊗ₘ evalB) ≫ CategoryTheory.eComp SSet X X Y) ≫
        eqToHom eAC := by rw [hunit]
    _ = (unitMap ⊗ₘ evalB) ≫
        (CategoryTheory.eComp SSet X X Y ≫ eqToHom eAC) :=
      Category.assoc _ _ _
    _ = (unitMap ⊗ₘ evalB) ≫
        ((eqToHom eAB ⊗ₘ eqToHom eBC) ≫
          CategoryTheory.eComp SSet
            (rightResolutionCoherentObject C X Y (rightResolutionSourceVertex n a))
            (rightResolutionCoherentObject C X Y (rightResolutionSourceVertex n b))
            (rightResolutionCoherentObject C X Y (extractionLast n))) := by
      rw [htransport]
    _ = ((unitMap ⊗ₘ evalB) ≫ (eqToHom eAB ⊗ₘ eqToHom eBC)) ≫
        CategoryTheory.eComp SSet
          (rightResolutionCoherentObject C X Y (rightResolutionSourceVertex n a))
          (rightResolutionCoherentObject C X Y (rightResolutionSourceVertex n b))
          (rightResolutionCoherentObject C X Y (extractionLast n)) :=
      (Category.assoc _ _ _).symm
    _ = ((unitMap ≫ eqToHom eAB) ⊗ₘ (evalB ≫ eqToHom eBC)) ≫
        CategoryTheory.eComp SSet
          (rightResolutionCoherentObject C X Y (rightResolutionSourceVertex n a))
          (rightResolutionCoherentObject C X Y (rightResolutionSourceVertex n b))
          (rightResolutionCoherentObject C X Y (extractionLast n)) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
    _ = _ := by
      rfl

theorem rightResolutionCoherentMap_comp_zero_zero_zero
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j k : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : intervalValue (rightConeIntervalSimplex n) i.as = 0)
    (hj : intervalValue (rightConeIntervalSimplex n) j.as = 0)
    (hk : intervalValue (rightConeIntervalSimplex n) k.as = 0) :
    CategoryTheory.eComp SSet i j k ≫ rightResolutionCoherentMap C q i k =
      (rightResolutionCoherentMap C q i j ⊗ₘ
        rightResolutionCoherentMap C q j k) ≫
      CategoryTheory.eComp SSet
        (rightResolutionCoherentObject C X Y i)
        (rightResolutionCoherentObject C X Y j)
        (rightResolutionCoherentObject C X Y k) := by
  rw [rightResolutionCoherentMap_left_left C q i k hi hk,
    rightResolutionCoherentMap_left_left C q i j hi hj,
    rightResolutionCoherentMap_left_left C q j k hj hk]
  let ha := coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) i hi
  let hb := coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) j hj
  let hc := coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) k hk
  let eAC := congrArg₂ (fun A B : C => A ⟶[SSet] B) ha hc
  simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
  rw [← CoherentNervePathFiltration.eComp_eqToHom_of_obj_eq ha hb hc]
  have hconst := constantCoherentMap_comp C X i j k
  have hout := congrArg (fun r => r ≫ eqToHom eAC) hconst
  convert hout using 1 <;> rfl

theorem rightResolutionCoherentMap_comp
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j k : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) :
    CategoryTheory.eComp SSet i j k ≫ rightResolutionCoherentMap C q i k =
      (rightResolutionCoherentMap C q i j ⊗ₘ
        rightResolutionCoherentMap C q j k) ≫
      CategoryTheory.eComp SSet
        (rightResolutionCoherentObject C X Y i)
        (rightResolutionCoherentObject C X Y j)
        (rightResolutionCoherentObject C X Y k) := by
  classical
  by_cases hi : intervalValue (rightConeIntervalSimplex.{u} n) i.as = 0
  · by_cases hj : intervalValue (rightConeIntervalSimplex.{u} n) j.as = 0
    · by_cases hk : intervalValue (rightConeIntervalSimplex.{u} n) k.as = 0
      · exact rightResolutionCoherentMap_comp_zero_zero_zero C q i j k hi hj hk
      · exact rightResolutionCoherentMap_comp_zero_zero_one C q i j k hi hj hk
    · by_cases hk : intervalValue (rightConeIntervalSimplex.{u} n) k.as = 0
      · ext U x
        have hnot : ¬ j.as ≤ k.as := by
          intro hjk
          have hm := intervalValue_mono (rightConeIntervalSimplex.{u} n) hjk
          rw [Fin.eq_one_of_ne_zero _ hj, hk] at hm
          omega
        exact (hnot (CategoryTheory.SimplicialThickening.Path.le (x.2.obj 0))).elim
      · have ej : extractionLast.{u} n = j :=
          rightResolutionFinalVertex_eq_of_nonzero j hj
        have ek : extractionLast.{u} n = k :=
          rightResolutionFinalVertex_eq_of_nonzero k hk
        have hjk : j = k := ej.symm.trans ek
        rw [← hjk]
        exact CoherentNervePathFiltration.map_comp_of_self_right C
          (rightResolutionCoherentObject C X Y) i j
          (rightResolutionCoherentMap C q i j)
          (rightResolutionCoherentMap C q j j)
          (rightResolutionCoherentMap_id C q j)
  · by_cases hj : intervalValue (rightConeIntervalSimplex.{u} n) j.as = 0
    · have hnot : ¬ i.as ≤ j.as := by
        intro hij
        have hm := intervalValue_mono (rightConeIntervalSimplex.{u} n) hij
        rw [Fin.eq_one_of_ne_zero _ hi, hj] at hm
        omega
      ext U x
      exact (hnot (CategoryTheory.SimplicialThickening.Path.le (x.1.obj 0))).elim
    · by_cases hk : intervalValue (rightConeIntervalSimplex.{u} n) k.as = 0
      · ext U x
        have hnot : ¬ j.as ≤ k.as := by
          intro hjk
          have hm := intervalValue_mono (rightConeIntervalSimplex.{u} n) hjk
          rw [Fin.eq_one_of_ne_zero _ hj, hk] at hm
          omega
        exact (hnot (CategoryTheory.SimplicialThickening.Path.le (x.2.obj 0))).elim
      · have ei : extractionLast.{u} n = i :=
          rightResolutionFinalVertex_eq_of_nonzero i hi
        have ej : extractionLast.{u} n = j :=
          rightResolutionFinalVertex_eq_of_nonzero j hj
        have hij : i = j := ei.symm.trans ej
        rw [← hij]
        exact CoherentNervePathFiltration.map_comp_of_self_left C
          (rightResolutionCoherentObject C X Y) i k
          (rightResolutionCoherentMap C q i i)
          (rightResolutionCoherentMap C q i k)
          (rightResolutionCoherentMap_id C q i)

/-- A map out of the right resolution determines a coherent `(n+1)`-simplex. -/
noncomputable def rightResolutionCoherentSimplex
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    CategoryTheory.EnrichedFunctor SSet
      (CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) C where
  obj := rightResolutionCoherentObject C X Y
  map := rightResolutionCoherentMap C q
  map_id := rightResolutionCoherentMap_id C q
  map_comp := rightResolutionCoherentMap_comp C q

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
