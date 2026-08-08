/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolution
import LeanLCAExactChallenge.Infinity.CoherentNerveLatchingCompatibility

/-! # Cosimplicial structure on the right coherent-nerve resolution

The right resolution is presented as a pushout of full path spaces and suffix path spaces.
A simplex-category morphism sends every path to its image under final-vertex extension.  When
its initial vertex moves, the pushout relation identifies the raw suffix image with the
corresponding normalized full path.  This yields a strict cosimplicial structure.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory Simplicial

lemma finalAdjoinOrderHom_sourceVertex
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (m + 1)) :
    (finalAdjoinHom f).toOrderHom.uliftMap
        (rightResolutionSourceVertex.{u} m k).as =
      (rightResolutionSourceVertex.{u} n (f.toOrderHom k)).as := by
  apply ULift.ext
  apply Fin.ext
  simp [rightResolutionSourceVertex, finalAdjoinHom, finalAdjoinOrderHom]

lemma finalAdjoinOrderHom_last
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (finalAdjoinHom f).toOrderHom.uliftMap (extractionLast.{u} m).as =
      (extractionLast.{u} n).as := by
  apply ULift.ext
  apply Fin.ext
  simp [extractionLast, finalAdjoinHom, finalAdjoinOrderHom]

lemma finalAdjoinOrderHom_first
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (finalAdjoinHom f).toOrderHom.uliftMap (extractionFirst.{u} m).as =
      (rightResolutionSourceVertex.{u} n (f.toOrderHom 0)).as := by
  simpa [extractionFirst, rightResolutionSourceVertex] using
    finalAdjoinOrderHom_sourceVertex f (0 : Fin (m + 1))

def rightResolutionPathFunctor
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} m)}
    (i' j' : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : (finalAdjoinHom f).toOrderHom.uliftMap i.as = i'.as)
    (hj : (finalAdjoinHom f).toOrderHom.uliftMap j.as = j'.as) :
    (i ⟶ j) ⥤ (i' ⟶ j') where
  obj P :=
    { I := (finalAdjoinHom f).toOrderHom.uliftMap '' P.I
      left := by
        rw [← hi]
        exact Set.mem_image_of_mem _ P.left
      right := by
        rw [← hj]
        exact Set.mem_image_of_mem _ P.right
      left_le x hx := by
        rcases hx with ⟨y, hy, rfl⟩
        rw [← hi]
        exact (finalAdjoinHom f).toOrderHom.uliftMap.monotone (P.left_le y hy)
      le_right x hx := by
        rcases hx with ⟨y, hy, rfl⟩
        rw [← hj]
        exact (finalAdjoinHom f).toOrderHom.uliftMap.monotone (P.le_right y hy) }
  map h := ⟨⟨⟨Set.image_mono h.1.1.1⟩⟩⟩

noncomputable def rightResolutionPathMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} m)}
    (i' j' : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : (finalAdjoinHom f).toOrderHom.uliftMap i.as = i'.as)
    (hj : (finalAdjoinHom f).toOrderHom.uliftMap j.as = j'.as) :
    CategoryTheory.nerve (i ⟶ j) ⟶ CategoryTheory.nerve (i' ⟶ j') :=
  CategoryTheory.nerveMap (rightResolutionPathFunctor f i' j' hi hj)


noncomputable def prependFixedPathMap
    {J : Type u} [LinearOrder J] {a b c : J}
    (P : CoherentNervePathFiltration.Path.ThickPath a b) :
    CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath b c) ⟶
      CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath a c) :=
  CartesianMonoidalCategory.lift
      (SSet.const (X := CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath b c))
        (CategoryTheory.nerveEquiv.symm P))
      (𝟙 _) ≫
    CategoryTheory.eComp SSet
      (CategoryTheory.SimplicialThickening.mk a)
      (CategoryTheory.SimplicialThickening.mk b)
      (CategoryTheory.SimplicialThickening.mk c)

noncomputable def rightResolutionCanonicalPrefix (n : ℕ) (k : Fin (n + 1)) :
    extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k :=
  CoherentNervePathFiltration.Chain.PathChain.fullPath
    (extractionFirst.{u} n).as
    (rightResolutionSourceVertex.{u} n k).as (by
      change (0 : Fin (n + 2)) ≤ k.castSucc
      exact Fin.zero_le _)

noncomputable def rightResolutionFullPathMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFull.{u} m ⟶
      rightResolutionSuffix.{u} n (f.toOrderHom 0) :=
  rightResolutionPathMap f
    (rightResolutionSourceVertex.{u} n (f.toOrderHom 0))
    (extractionLast.{u} n)
    (finalAdjoinOrderHom_first f)
    (finalAdjoinOrderHom_last f)

noncomputable def rightResolutionSuffixPathMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (m + 1)) :
    rightResolutionSuffix.{u} m k ⟶
      rightResolutionSuffix.{u} n (f.toOrderHom k) :=
  rightResolutionPathMap f
    (rightResolutionSourceVertex.{u} n (f.toOrderHom k))
    (extractionLast.{u} n)
    (finalAdjoinOrderHom_sourceVertex f k)
    (finalAdjoinOrderHom_last f)

noncomputable def rightResolutionPrefixPathMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (m + 1)) :
    CategoryTheory.nerve
        (extractionFirst.{u} m ⟶ rightResolutionSourceVertex.{u} m k) ⟶
      CategoryTheory.nerve
        (extractionFirst.{u} n ⟶
          rightResolutionSourceVertex.{u} n (f.toOrderHom k)) :=
  rightResolutionPathMap f
      (rightResolutionSourceVertex.{u} n (f.toOrderHom 0))
      (rightResolutionSourceVertex.{u} n (f.toOrderHom k))
      (finalAdjoinOrderHom_first f)
      (finalAdjoinOrderHom_sourceVertex f k) ≫
    prependFixedPathMap
      (rightResolutionCanonicalPrefix.{u} n (f.toOrderHom 0))

noncomputable def rightResolutionFactorMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (m + 1)) :
    rightResolutionFactor.{u} m k ⟶
      rightResolutionFactor.{u} n (f.toOrderHom k) :=
  rightResolutionPrefixPathMap f k ⊗ₘ
    rightResolutionSuffixPathMap f k


noncomputable def rightResolutionFullNormalizedMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFull.{u} m ⟶ rightResolutionFull.{u} n :=
  rightResolutionFullPathMap f ≫
    prependFixedPathMap
      (rightResolutionCanonicalPrefix.{u} n (f.toOrderHom 0))


theorem rightResolutionFactorComposition_map
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (m + 1)) :
    CategoryTheory.eComp SSet
        (extractionFirst.{u} m) (rightResolutionSourceVertex.{u} m k)
          (extractionLast.{u} m) ≫
        rightResolutionFullNormalizedMap f =
      rightResolutionFactorMap f k ≫
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n)
          (rightResolutionSourceVertex.{u} n (f.toOrderHom k))
          (extractionLast.{u} n) := by
  ext U x
  apply CategoryTheory.Functor.ext
    (h_obj := fun a => by
      apply CategoryTheory.SimplicialThickening.Path.ext
      let F := (finalAdjoinHom f).toOrderHom.uliftMap
      let R := rightResolutionCanonicalPrefix.{u} n (f.toOrderHom 0)
      let P := x.1.obj a
      let Q := x.2.obj a
      change R.I ∪ F '' (P.I ∪ Q.I) = (R.I ∪ F '' P.I) ∪ F '' Q.I
      rw [Set.image_union, Set.union_assoc])
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)



/-- Pair the canonical prefix with the raw image of a full path. -/
noncomputable def rightResolutionFullFactorMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFull.{u} m ⟶
      rightResolutionFactor.{u} n (f.toOrderHom 0) :=
  CartesianMonoidalCategory.lift
    (SSet.const (X := rightResolutionFull.{u} m)
      (CategoryTheory.nerveEquiv.symm
        (rightResolutionCanonicalPrefix.{u} n (f.toOrderHom 0))))
    (rightResolutionFullPathMap f)

/-- Composing the paired prefix and raw image is the normalized full-path image. -/
theorem rightResolutionFullFactorMap_comp
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFullFactorMap f ≫
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n)
          (rightResolutionSourceVertex.{u} n (f.toOrderHom 0))
          (extractionLast.{u} n) =
      rightResolutionFullNormalizedMap f := by
  unfold rightResolutionFullFactorMap rightResolutionFullNormalizedMap
    prependFixedPathMap
  ext U x
  rfl

/-- The suffix projection of the paired full path is its raw image. -/
theorem rightResolutionFullFactorMap_snd
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFullFactorMap f ≫
        SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶
              rightResolutionSourceVertex.{u} n (f.toOrderHom 0)))
          (rightResolutionSuffix.{u} n (f.toOrderHom 0)) =
      rightResolutionFullPathMap f := by
  unfold rightResolutionFullFactorMap
  exact CartesianMonoidalCategory.lift_snd _ _

/-- The normalized full-path image and raw suffix image define the same point of the target
pushout. -/
theorem rightResolutionFullPath_relation
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFullNormalizedMap f ≫
        pushout.inl (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n) =
      rightResolutionFullPathMap f ≫
        Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom 0) ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) := by
  let iFactor := Sigma.ι (rightResolutionFactor.{u} n) (f.toOrderHom 0)
  let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom 0)
  have hcondition :
      rightResolutionFactorComposition.{u} n ≫
          pushout.inl (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) =
        rightResolutionFactorProjection.{u} n ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) :=
    pushout.condition
  have hcomponent := congrArg
    (fun q ↦ rightResolutionFullFactorMap f ≫ iFactor ≫ q) hcondition
  have hcomp :
      iFactor ≫ rightResolutionFactorComposition.{u} n =
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n)
          (rightResolutionSourceVertex.{u} n (f.toOrderHom 0))
          (extractionLast.{u} n) := by
    unfold iFactor rightResolutionFactorComposition
    rw [Sigma.ι_desc]
  have hproj :
      iFactor ≫ rightResolutionFactorProjection.{u} n =
        SemiCartesianMonoidalCategory.snd
            (CategoryTheory.nerve
              (extractionFirst.{u} n ⟶
                rightResolutionSourceVertex.{u} n (f.toOrderHom 0)))
            (rightResolutionSuffix.{u} n (f.toOrderHom 0)) ≫ iSuffix := by
    unfold iFactor iSuffix rightResolutionFactorProjection
    rw [Sigma.ι_desc]
  let inlN := pushout.inl
    (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let inrN := pushout.inr
    (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let comp0 := CategoryTheory.eComp SSet
    (extractionFirst.{u} n)
    (rightResolutionSourceVertex.{u} n (f.toOrderHom 0))
    (extractionLast.{u} n)
  let snd0 := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n (f.toOrderHom 0)))
    (rightResolutionSuffix.{u} n (f.toOrderHom 0))
  have hcomponent' :
      (rightResolutionFullFactorMap f ≫ comp0) ≫ inlN =
        (rightResolutionFullFactorMap f ≫ snd0 ≫ iSuffix) ≫ inrN := by
    calc
      _ = (rightResolutionFullFactorMap f ≫
          iFactor ≫ rightResolutionFactorComposition.{u} n) ≫ inlN := by
        have h := congrArg
          (fun q ↦ (rightResolutionFullFactorMap f ≫ q) ≫ inlN) hcomp.symm
        simpa only [comp0, Category.assoc] using h
      _ = (rightResolutionFullFactorMap f ≫
          iFactor ≫ rightResolutionFactorProjection.{u} n) ≫ inrN := by
        simpa only [inlN, inrN, Category.assoc] using hcomponent
      _ = (rightResolutionFullFactorMap f ≫ snd0 ≫ iSuffix) ≫ inrN := by
        have h := congrArg
          (fun q ↦ (rightResolutionFullFactorMap f ≫ q) ≫ inrN) hproj
        simpa only [snd0, Category.assoc] using h
  have hleft := congrArg (fun q ↦ q ≫ inlN)
    (rightResolutionFullFactorMap_comp f)
  have hright := congrArg (fun q ↦ q ≫ iSuffix ≫ inrN)
    (rightResolutionFullFactorMap_snd f)
  have hleft' :
      rightResolutionFullNormalizedMap f ≫ inlN =
        (rightResolutionFullFactorMap f ≫ comp0) ≫ inlN := by
    simpa only [Category.assoc] using hleft.symm
  have hright' :
      (rightResolutionFullFactorMap f ≫ snd0 ≫ iSuffix) ≫ inrN =
        rightResolutionFullPathMap f ≫ iSuffix ≫ inrN := by
    simpa only [Category.assoc] using hright
  exact hleft'.trans (hcomponent'.trans hright')

/-- The full-path component of the actual resolution map lands directly in the suffix indexed by
its image of the initial vertex. -/
noncomputable def rightResolutionFullToObject
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFull.{u} m ⟶
      pushout (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) :=
  rightResolutionFullPathMap f ≫
    Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom 0) ≫
      pushout.inr (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)

/-- The suffix components of the actual resolution map. -/
noncomputable def rightResolutionSuffixesToObject
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (∐ fun k : Fin (m + 1) ↦ rightResolutionSuffix.{u} m k) ⟶
      pushout (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) :=
  Sigma.desc fun k ↦
    rightResolutionSuffixPathMap f k ≫
      Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom k) ≫
        pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n)

/-- The raw full-path and suffix components respect the source pushout relation. -/
theorem rightResolutionPushoutCondition_map
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFactorComposition.{u} m ≫
        rightResolutionFullToObject f =
      rightResolutionFactorProjection.{u} m ≫
        rightResolutionSuffixesToObject f := by
  apply Sigma.hom_ext
  intro k
  unfold rightResolutionFactorComposition rightResolutionFactorProjection
    rightResolutionFullToObject rightResolutionSuffixesToObject
  conv_lhs => rw [← Category.assoc, Sigma.ι_desc]
  conv_rhs => rw [← Category.assoc, Sigma.ι_desc]
  conv_rhs => rw [Category.assoc, Sigma.ι_desc]
  have hrelation := congrArg
    (fun q ↦ CategoryTheory.eComp SSet
      (extractionFirst.{u} m) (rightResolutionSourceVertex.{u} m k)
      (extractionLast.{u} m) ≫ q)
    (rightResolutionFullPath_relation f).symm
  have hfull := congrArg
    (fun q ↦ q ≫ pushout.inl
      (rightResolutionFactorComposition.{u} n)
      (rightResolutionFactorProjection.{u} n))
    (rightResolutionFactorComposition_map f k)
  have hcondition :
      rightResolutionFactorComposition.{u} n ≫
          pushout.inl (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) =
        rightResolutionFactorProjection.{u} n ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) :=
    pushout.condition
  have hcomponent := congrArg
    (fun q ↦ rightResolutionFactorMap f k ≫
      Sigma.ι (rightResolutionFactor.{u} n) (f.toOrderHom k) ≫ q)
    hcondition
  have htargetComposition :
      Sigma.ι (rightResolutionFactor.{u} n) (f.toOrderHom k) ≫
          rightResolutionFactorComposition.{u} n =
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n)
          (rightResolutionSourceVertex.{u} n (f.toOrderHom k))
          (extractionLast.{u} n) := by
    unfold rightResolutionFactorComposition
    rw [Sigma.ι_desc]
  have htargetProjection :
      Sigma.ι (rightResolutionFactor.{u} n) (f.toOrderHom k) ≫
          rightResolutionFactorProjection.{u} n =
        SemiCartesianMonoidalCategory.snd
            (CategoryTheory.nerve
              (extractionFirst.{u} n ⟶
                rightResolutionSourceVertex.{u} n (f.toOrderHom k)))
            (rightResolutionSuffix.{u} n (f.toOrderHom k)) ≫
          Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom k) := by
    unfold rightResolutionFactorProjection
    rw [Sigma.ι_desc]
  have hfactorSnd :
      rightResolutionFactorMap f k ≫
          SemiCartesianMonoidalCategory.snd
            (CategoryTheory.nerve
              (extractionFirst.{u} n ⟶
                rightResolutionSourceVertex.{u} n (f.toOrderHom k)))
            (rightResolutionSuffix.{u} n (f.toOrderHom k)) =
        SemiCartesianMonoidalCategory.snd
            (CategoryTheory.nerve
              (extractionFirst.{u} m ⟶ rightResolutionSourceVertex.{u} m k))
            (rightResolutionSuffix.{u} m k) ≫
          rightResolutionSuffixPathMap f k := by
    unfold rightResolutionFactorMap
    exact CartesianMonoidalCategory.tensorHom_snd _ _
  let inlN := pushout.inl
    (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let inrN := pushout.inr
    (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  let iFactor := Sigma.ι (rightResolutionFactor.{u} n) (f.toOrderHom k)
  let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom k)
  let compN := CategoryTheory.eComp SSet
    (extractionFirst.{u} n)
    (rightResolutionSourceVertex.{u} n (f.toOrderHom k))
    (extractionLast.{u} n)
  let sndN := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n (f.toOrderHom k)))
    (rightResolutionSuffix.{u} n (f.toOrderHom k))
  let sndM := SemiCartesianMonoidalCategory.snd
    (CategoryTheory.nerve
      (extractionFirst.{u} m ⟶ rightResolutionSourceVertex.{u} m k))
    (rightResolutionSuffix.{u} m k)
  have hcompStep := congrArg
    (fun q ↦ (rightResolutionFactorMap f k ≫ q) ≫ inlN)
    htargetComposition.symm
  have hprojStep := congrArg
    (fun q ↦ (rightResolutionFactorMap f k ≫ q) ≫ inrN)
    htargetProjection
  have hsndStep := congrArg
    (fun q ↦ q ≫ iSuffix ≫ inrN) hfactorSnd
  have hbridge :
      (rightResolutionFactorMap f k ≫ compN) ≫ inlN =
        (sndM ≫ rightResolutionSuffixPathMap f k) ≫ iSuffix ≫ inrN := by
    calc
      _ = (rightResolutionFactorMap f k ≫
          iFactor ≫ rightResolutionFactorComposition.{u} n) ≫ inlN := by
        simpa only [inlN, iFactor, compN, Category.assoc] using hcompStep
      _ = (rightResolutionFactorMap f k ≫
          iFactor ≫ rightResolutionFactorProjection.{u} n) ≫ inrN := by
        simpa only [inlN, inrN, iFactor, Category.assoc] using hcomponent
      _ = (rightResolutionFactorMap f k ≫ sndN ≫ iSuffix) ≫ inrN := by
        simpa only [inrN, iFactor, iSuffix, sndN, Category.assoc] using hprojStep
      _ = (sndM ≫ rightResolutionSuffixPathMap f k) ≫ iSuffix ≫ inrN := by
        simpa only [inrN, iSuffix, sndN, sndM, Category.assoc] using hsndStep
  exact hrelation.trans (hfull.trans hbridge)

/-- The map on the underlying pushouts induced by a simplex-category morphism. -/
noncomputable def rightResolutionPushoutMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    pushout (rightResolutionFactorComposition.{u} m)
        (rightResolutionFactorProjection.{u} m) ⟶
      pushout (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) :=
  pushout.desc (rightResolutionFullToObject f)
    (rightResolutionSuffixesToObject f)
    (rightResolutionPushoutCondition_map f)

/-- The map on right resolutions induced by a simplex-category morphism. -/
noncomputable def rightResolutionMap
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionObject.{u} m ⟶ rightResolutionObject.{u} n :=
  rightResolutionPushoutMap f


@[simp]
theorem finalAdjoinHom_id (n : ℕ) :
    finalAdjoinHom (𝟙 (SimplexCategory.mk n)) =
      𝟙 (SimplexCategory.mk (n + 1)) := by
  apply SimplexCategory.Hom.ext
  ext i
  by_cases hi : i = Fin.last (n + 1)
  · subst i
    simp [finalAdjoinHom, finalAdjoinOrderHom]
  · simp [finalAdjoinHom, finalAdjoinOrderHom, hi,
      Fin.predAbove_last_of_ne_last hi]

@[simp]
theorem rightResolutionSuffixPathMap_id (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionSuffixPathMap (𝟙 (SimplexCategory.mk n)) k =
      𝟙 (rightResolutionSuffix.{u} n k) := by
  have hindex :
      SimplexCategory.Hom.toOrderHom (𝟙 (SimplexCategory.mk n)) k = k := rfl
  cases hindex
  unfold rightResolutionSuffixPathMap rightResolutionPathMap
  ext U x
  apply CategoryTheory.Functor.ext
    (h_obj := fun a => by
      dsimp [rightResolutionPathFunctor]
      apply CategoryTheory.SimplicialThickening.Path.ext
      let F := (SimplexCategory.Hom.toOrderHom
        (finalAdjoinHom (𝟙 (SimplexCategory.mk n)))).uliftMap
      change F '' (x.obj a).I = (x.obj a).I
      ext v
      have hFpoint (w : ExtractionOrdinal.{u} n) : F w = w := by
        exact congrArg
          (fun q : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk (n + 1) =>
            q.toOrderHom.uliftMap w)
          (finalAdjoinHom_id n)
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa only [hFpoint] using hw
      · intro hv
        exact ⟨v, hv, hFpoint v⟩)
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

@[simp]
theorem rightResolutionFullNormalizedMap_id (n : ℕ) :
    rightResolutionFullNormalizedMap
        (𝟙 (SimplexCategory.mk n)) =
      𝟙 (rightResolutionFull.{u} n) := by
  have hindex :
      SimplexCategory.Hom.toOrderHom (𝟙 (SimplexCategory.mk n))
        (0 : Fin (n + 1)) = 0 := rfl
  cases hindex
  unfold rightResolutionFullNormalizedMap rightResolutionFullPathMap
    rightResolutionPathMap
  ext U x
  apply CategoryTheory.Functor.ext
    (h_obj := fun a => by
      dsimp [rightResolutionPathFunctor, prependFixedPathMap]
      apply CategoryTheory.SimplicialThickening.Path.ext
      let P := x.obj a
      let F := (SimplexCategory.Hom.toOrderHom
        (finalAdjoinHom (𝟙 (SimplexCategory.mk n)))).uliftMap
      change (rightResolutionCanonicalPrefix.{u} n 0).I ∪ F '' P.I = P.I
      ext v
      have hFpoint (w : ExtractionOrdinal.{u} n) : F w = w := by
        exact congrArg
          (fun q : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk (n + 1) =>
            q.toOrderHom.uliftMap w)
          (finalAdjoinHom_id n)
      constructor
      · rintro (hv | hv)
        · change v ∈ Set.Icc (extractionFirst.{u} n).as
              (rightResolutionSourceVertex.{u} n 0).as at hv
          rcases hv with ⟨_, hv0⟩
          have hvEq : v = (extractionFirst.{u} n).as := by
            apply ULift.ext
            apply Fin.ext
            change v.down.val = 0
            change v.down.val ≤ 0 at hv0
            omega
          exact hvEq ▸ P.left
        · rcases hv with ⟨w, hw, rfl⟩
          simpa only [hFpoint] using hw
      · intro hv
        exact Or.inr ⟨v, hv, hFpoint v⟩)
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)


@[simp]
theorem finalAdjoinHom_comp
    {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    finalAdjoinHom (f ≫ g) = finalAdjoinHom f ≫ finalAdjoinHom g := by
  apply SimplexCategory.Hom.ext
  ext i
  by_cases hi : i = Fin.last (l + 1)
  · subst i
    simp [finalAdjoinHom, finalAdjoinOrderHom]
  · simp [finalAdjoinHom, finalAdjoinOrderHom, hi,
      Fin.predAbove_last_of_ne_last hi]

/-- Suffix path maps compose strictly. -/
theorem rightResolutionSuffixPathMap_comp
    {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (l + 1)) :
    rightResolutionSuffixPathMap.{u} f k ≫
        rightResolutionSuffixPathMap.{u} g (f.toOrderHom k) =
      rightResolutionSuffixPathMap.{u} (f ≫ g) k := by
  ext U x
  apply CategoryTheory.Functor.ext
    (h_obj := fun a => by
      dsimp [rightResolutionSuffixPathMap, rightResolutionPathMap,
        rightResolutionPathFunctor]
      apply CategoryTheory.SimplicialThickening.Path.ext
      let F : ExtractionOrdinal.{u} l →o ExtractionOrdinal.{u} m :=
        (finalAdjoinHom f).toOrderHom.uliftMap
      let G : ExtractionOrdinal.{u} m →o ExtractionOrdinal.{u} n :=
        (finalAdjoinHom g).toOrderHom.uliftMap
      let H : ExtractionOrdinal.{u} l →o ExtractionOrdinal.{u} n :=
        (finalAdjoinHom (f ≫ g)).toOrderHom.uliftMap
      change G '' (F '' (x.obj a).I) = H '' (x.obj a).I
      have hpoint (v : ExtractionOrdinal.{u} l) : G (F v) = H v := by
        exact congrArg
          (fun q : SimplexCategory.mk (l + 1) ⟶ SimplexCategory.mk (n + 1) =>
            q.toOrderHom.uliftMap v)
          (finalAdjoinHom_comp f g).symm
      ext v
      constructor
      · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, (hpoint q).symm⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨F q, ⟨q, hq, rfl⟩, hpoint q⟩)
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

/-- A full-path image followed by a suffix map is the full-path image of the composite. -/
theorem rightResolutionFullPathMap_comp
    {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFullPathMap.{u} f ≫
        rightResolutionSuffixPathMap.{u} g (f.toOrderHom 0) =
      rightResolutionFullPathMap.{u} (f ≫ g) := by
  ext U x
  apply CategoryTheory.Functor.ext
    (h_obj := fun a => by
      dsimp [rightResolutionFullPathMap, rightResolutionSuffixPathMap,
        rightResolutionPathMap, rightResolutionPathFunctor]
      apply CategoryTheory.SimplicialThickening.Path.ext
      let F : ExtractionOrdinal.{u} l →o ExtractionOrdinal.{u} m :=
        (finalAdjoinHom f).toOrderHom.uliftMap
      let G : ExtractionOrdinal.{u} m →o ExtractionOrdinal.{u} n :=
        (finalAdjoinHom g).toOrderHom.uliftMap
      let H : ExtractionOrdinal.{u} l →o ExtractionOrdinal.{u} n :=
        (finalAdjoinHom (f ≫ g)).toOrderHom.uliftMap
      change G '' (F '' (x.obj a).I) = H '' (x.obj a).I
      have hpoint (v : ExtractionOrdinal.{u} l) : G (F v) = H v := by
        exact congrArg
          (fun q : SimplexCategory.mk (l + 1) ⟶ SimplexCategory.mk (n + 1) =>
            q.toOrderHom.uliftMap v)
          (finalAdjoinHom_comp f g).symm
      ext v
      constructor
      · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, (hpoint q).symm⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨F q, ⟨q, hq, rfl⟩, hpoint q⟩)
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)


@[reassoc]
theorem rightResolutionPushoutMap_inl
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    pushout.inl (rightResolutionFactorComposition.{u} m)
        (rightResolutionFactorProjection.{u} m) ≫
      rightResolutionPushoutMap f = rightResolutionFullToObject f := by
  unfold rightResolutionPushoutMap
  exact pushout.inl_desc _ _ _

@[reassoc]
theorem rightResolutionPushoutMap_inr
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    pushout.inr (rightResolutionFactorComposition.{u} m)
        (rightResolutionFactorProjection.{u} m) ≫
      rightResolutionPushoutMap f = rightResolutionSuffixesToObject f := by
  unfold rightResolutionPushoutMap
  exact pushout.inr_desc _ _ _

@[reassoc]
theorem rightResolutionSuffixesToObject_component
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (m + 1)) :
    Sigma.ι (rightResolutionSuffix.{u} m) k ≫
        rightResolutionSuffixesToObject f =
      rightResolutionSuffixPathMap f k ≫
        Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom k) ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) := by
  unfold rightResolutionSuffixesToObject
  rw [Sigma.ι_desc]

/-- The full-path component is functorial under postcomposition by a pushout map. -/
theorem rightResolutionFullToObject_comp
    {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFullToObject.{u} f ≫ rightResolutionPushoutMap.{u} g =
      rightResolutionFullToObject.{u} (f ≫ g) := by
  let iM := Sigma.ι (rightResolutionSuffix.{u} m) (f.toOrderHom 0)
  let iN := Sigma.ι (rightResolutionSuffix.{u} n) (g.toOrderHom (f.toOrderHom 0))
  let inrM := pushout.inr
    (rightResolutionFactorComposition.{u} m)
    (rightResolutionFactorProjection.{u} m)
  let inrN := pushout.inr
    (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  have hinr := rightResolutionPushoutMap_inr g
  have hcomponent := rightResolutionSuffixesToObject_component
    g (f.toOrderHom 0)
  have hpath := rightResolutionFullPathMap_comp f g
  unfold rightResolutionFullToObject
  calc
    (rightResolutionFullPathMap f ≫ iM ≫ inrM) ≫
        rightResolutionPushoutMap g =
      rightResolutionFullPathMap f ≫ iM ≫
        (inrM ≫ rightResolutionPushoutMap g) := by simp only [Category.assoc]
    _ = rightResolutionFullPathMap f ≫ iM ≫
        rightResolutionSuffixesToObject g := by rw [hinr]
    _ = rightResolutionFullPathMap f ≫
        (rightResolutionSuffixPathMap g (f.toOrderHom 0) ≫ iN ≫ inrN) := by
      rw [hcomponent]
    _ = (rightResolutionFullPathMap f ≫
          rightResolutionSuffixPathMap g (f.toOrderHom 0)) ≫ iN ≫ inrN := by
      simp only [Category.assoc]
    _ = rightResolutionFullPathMap (f ≫ g) ≫ iN ≫ inrN := by rw [hpath]
    _ = rightResolutionFullPathMap (f ≫ g) ≫
        Sigma.ι (rightResolutionSuffix.{u} n) ((f ≫ g).toOrderHom 0) ≫ inrN := by
      rfl

/-- The suffix coproduct component is functorial under postcomposition by a pushout map. -/
theorem rightResolutionSuffixesToObject_comp
    {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionSuffixesToObject.{u} f ≫ rightResolutionPushoutMap.{u} g =
      rightResolutionSuffixesToObject.{u} (f ≫ g) := by
  apply Sigma.hom_ext
  intro k
  let iL := Sigma.ι (rightResolutionSuffix.{u} l) k
  let iM := Sigma.ι (rightResolutionSuffix.{u} m) (f.toOrderHom k)
  let iN := Sigma.ι (rightResolutionSuffix.{u} n) (g.toOrderHom (f.toOrderHom k))
  let inrM := pushout.inr
    (rightResolutionFactorComposition.{u} m)
    (rightResolutionFactorProjection.{u} m)
  let inrN := pushout.inr
    (rightResolutionFactorComposition.{u} n)
    (rightResolutionFactorProjection.{u} n)
  have hf := rightResolutionSuffixesToObject_component f k
  have hg := rightResolutionSuffixesToObject_component
    g (f.toOrderHom k)
  have hfg := rightResolutionSuffixesToObject_component (f ≫ g) k
  have hinr := rightResolutionPushoutMap_inr g
  have hpath := rightResolutionSuffixPathMap_comp f g k
  calc
    iL ≫ (rightResolutionSuffixesToObject f ≫ rightResolutionPushoutMap g) =
      (iL ≫ rightResolutionSuffixesToObject f) ≫ rightResolutionPushoutMap g := by
        rw [Category.assoc]
    _ = (rightResolutionSuffixPathMap f k ≫ iM ≫ inrM) ≫
        rightResolutionPushoutMap g := by rw [hf]
    _ = rightResolutionSuffixPathMap f k ≫ iM ≫
        (inrM ≫ rightResolutionPushoutMap g) := by simp only [Category.assoc]
    _ = rightResolutionSuffixPathMap f k ≫ iM ≫
        rightResolutionSuffixesToObject g := by rw [hinr]
    _ = rightResolutionSuffixPathMap f k ≫
        (rightResolutionSuffixPathMap g (f.toOrderHom k) ≫ iN ≫ inrN) := by
      rw [hg]
    _ = (rightResolutionSuffixPathMap f k ≫
          rightResolutionSuffixPathMap g (f.toOrderHom k)) ≫ iN ≫ inrN := by
      simp only [Category.assoc]
    _ = rightResolutionSuffixPathMap (f ≫ g) k ≫ iN ≫ inrN := by rw [hpath]
    _ = iL ≫ rightResolutionSuffixesToObject (f ≫ g) := by
      rw [hfg]
      rfl

/-- Pushout resolution maps compose strictly. -/
theorem rightResolutionPushoutMap_comp
    {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionPushoutMap.{u} f ≫ rightResolutionPushoutMap.{u} g =
      rightResolutionPushoutMap.{u} (f ≫ g) := by
  apply pushout.hom_ext
  · conv_lhs => rw [← Category.assoc, rightResolutionPushoutMap_inl]
    rw [rightResolutionPushoutMap_inl]
    exact rightResolutionFullToObject_comp f g
  · conv_lhs => rw [← Category.assoc, rightResolutionPushoutMap_inr]
    rw [rightResolutionPushoutMap_inr]
    exact rightResolutionSuffixesToObject_comp f g

@[simp]
theorem rightResolutionPushoutMap_id (n : ℕ) :
    rightResolutionPushoutMap (𝟙 (SimplexCategory.mk n)) =
      𝟙 (pushout (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n)) := by
  apply pushout.hom_ext
  · rw [rightResolutionPushoutMap_inl, Category.comp_id]
    unfold rightResolutionFullToObject
    have hrel := rightResolutionFullPath_relation
      (𝟙 (SimplexCategory.mk n))
    rw [rightResolutionFullNormalizedMap_id] at hrel
    simp only [Category.id_comp] at hrel ⊢
    exact hrel.symm
  · rw [rightResolutionPushoutMap_inr, Category.comp_id]
    unfold rightResolutionSuffixesToObject
    apply Sigma.hom_ext
    intro k
    rw [Sigma.ι_desc]
    let inrN := pushout.inr
      (rightResolutionFactorComposition.{u} n)
      (rightResolutionFactorProjection.{u} n)
    let iSuffix := Sigma.ι (rightResolutionSuffix.{u} n) k
    have h := congrArg (fun q ↦ q ≫ iSuffix ≫ inrN)
      (rightResolutionSuffixPathMap_id n k)
    have h' :
        rightResolutionSuffixPathMap (𝟙 (SimplexCategory.mk n)) k ≫
            iSuffix ≫ inrN = iSuffix ≫ inrN := by
      simpa only [Category.id_comp] using h
    convert h' using 1 ; rfl

/-- Public resolution maps compose strictly. -/
theorem rightResolutionMap_comp
    {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionMap.{u} f ≫ rightResolutionMap.{u} g =
      rightResolutionMap.{u} (f ≫ g) := by
  unfold rightResolutionMap rightResolutionObject
  exact rightResolutionPushoutMap_comp f g

@[simp]
theorem rightResolutionMap_id (n : ℕ) :
    rightResolutionMap (𝟙 (SimplexCategory.mk n)) =
      𝟙 (rightResolutionObject.{u} n) := by
  unfold rightResolutionMap rightResolutionObject
  exact rightResolutionPushoutMap_id n

lemma rightResolutionSourceVertex_interval_zero
    (n : ℕ) (k : Fin (n + 1)) :
    intervalValue (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex.{u} n k).as = 0 := by
  change finalStepOrderHom n k.castSucc = 0
  simp [finalStepOrderHom, Nat.ne_of_lt k.isLt]

lemma simplicialThickening_eq_of_as_eq
    {J : Type u} [LinearOrder J]
    {i j : CategoryTheory.SimplicialThickening J} (h : i.as = j.as) : i = j := by
  cases i
  cases j
  cases h
  rfl

lemma rightConeCoordinateSimplexMap_heq_of_endpoint_eq
    {n : ℕ}
    {i j i' j' : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)}
    (hi : i.as = i'.as) (hj : j.as = j'.as)
    (hzero : intervalValue (rightConeIntervalSimplex n) i.as = 0)
    (hzero' : intervalValue (rightConeIntervalSimplex n) i'.as = 0) :
    HEq
      (rightConeCoordinateSimplexMap (n := n) (i := i) (j := j) hzero)
      (rightConeCoordinateSimplexMap (n := n) (i := i') (j := j') hzero') := by
  have hi' : i = i' := simplicialThickening_eq_of_as_eq hi
  have hj' : j = j' := simplicialThickening_eq_of_as_eq hj
  subst i'
  subst j'
  have hz : hzero = hzero' := Subsingleton.elim _ _
  cases hz
  rfl

lemma rightResolutionPathMap_heq_canonical
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} m)}
    (i' j' : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : (finalAdjoinHom f).toOrderHom.uliftMap i.as = i'.as)
    (hj : (finalAdjoinHom f).toOrderHom.uliftMap j.as = j'.as) :
    HEq
      (rightResolutionPathMap f i' j' hi hj)
      (CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (finalAdjoinHom f).toOrderHom.uliftMap i j)) := by
  apply CoherentNervePathFiltration.nerveMap_heq_of_pathFunctor_obj_heq
    hi.symm hj.symm
  intro P
  apply CoherentNervePathFiltration.path_heq_of_endpoint_eq hi.symm hj.symm
  rfl

lemma rightResolutionPathMap_coordinate
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} m)}
    (i' j' : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : (finalAdjoinHom f).toOrderHom.uliftMap i.as = i'.as)
    (hj : (finalAdjoinHom f).toOrderHom.uliftMap j.as = j'.as)
    (hzero : intervalValue (rightConeIntervalSimplex m) i.as = 0)
    (hzero' : intervalValue (rightConeIntervalSimplex n) i'.as = 0) :
    rightResolutionPathMap f i' j' hi hj ≫
        rightConeCoordinateSimplexMap (n := n) (i := i') (j := j') hzero' =
      rightConeCoordinateSimplexMap (n := m) (i := i) (j := j) hzero ≫
        SSet.stdSimplex.map f := by
  let Fi := (CategoryTheory.SimplicialThickening.functor
    (finalAdjoinHom f).toOrderHom.uliftMap).obj i
  let Fj := (CategoryTheory.SimplicialThickening.functor
    (finalAdjoinHom f).toOrderHom.uliftMap).obj j
  have hzeroImage : intervalValue (rightConeIntervalSimplex n) Fi.as = 0 := by
    change intervalValue (rightConeIntervalSimplex n)
      ((finalAdjoinHom f).toOrderHom.uliftMap i.as) = 0
    rw [hi]
    exact hzero'
  have hmap : HEq
      (rightResolutionPathMap f i' j' hi hj)
      (CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (finalAdjoinHom f).toOrderHom.uliftMap i j)) :=
    rightResolutionPathMap_heq_canonical f i' j' hi hj
  have hcoord : HEq
      (rightConeCoordinateSimplexMap (n := n) (i := i') (j := j') hzero')
      (rightConeCoordinateSimplexMap (n := n) (i := Fi) (j := Fj) hzeroImage) := by
    apply rightConeCoordinateSimplexMap_heq_of_endpoint_eq
    · exact hi.symm
    · exact hj.symm
  have hcomp : HEq
      (rightResolutionPathMap f i' j' hi hj ≫
        rightConeCoordinateSimplexMap (n := n) (i := i') (j := j') hzero')
      (CategoryTheory.nerveMap
          (CategoryTheory.SimplicialThickening.functorMap
            (finalAdjoinHom f).toOrderHom.uliftMap i j) ≫
        rightConeCoordinateSimplexMap (n := n) (i := Fi) (j := Fj) hzeroImage) := by
    apply CategoryTheory.heq_comp rfl
      (CoherentNervePathFiltration.nerve_thickPath_eq_of_endpoint_eq hi.symm hj.symm)
      rfl hmap hcoord
  exact eq_of_heq <| hcomp.trans <| heq_of_eq <|
    rightConeCoordinateSimplexMap_map f hzero hzeroImage


theorem rightResolutionSuffixPathMap_coordinate
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (k : Fin (m + 1)) :
    rightResolutionSuffixPathMap.{u} f k ≫
        rightResolutionSuffixCoordinate.{u} n (f.toOrderHom k) =
      rightResolutionSuffixCoordinate.{u} m k ≫ SSet.stdSimplex.map f := by
  exact rightResolutionPathMap_coordinate f
    (rightResolutionSourceVertex n (f.toOrderHom k))
    (extractionLast n)
    (finalAdjoinOrderHom_sourceVertex f k)
    (finalAdjoinOrderHom_last f)
    (rightResolutionSourceVertex_interval_zero m k)
    (rightResolutionSourceVertex_interval_zero n (f.toOrderHom k))


theorem rightResolutionFullPathMap_coordinate
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFullPathMap.{u} f ≫ rightResolutionSuffixCoordinate.{u} n (f.toOrderHom 0) =
      rightResolutionFullCoordinate.{u} m ≫ SSet.stdSimplex.map f := by
  exact rightResolutionPathMap_coordinate f
    (rightResolutionSourceVertex n (f.toOrderHom 0))
    (extractionLast n)
    (finalAdjoinOrderHom_first f)
    (finalAdjoinOrderHom_last f)
    rfl
    (rightResolutionSourceVertex_interval_zero n (f.toOrderHom 0))

theorem rightResolutionFullToObject_coordinate
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionFullToObject.{u} f ≫ rightResolutionCoordinate.{u} n =
      rightResolutionFullCoordinate.{u} m ≫ SSet.stdSimplex.map f := by
  let iN := Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom 0)
  have hsigma :
      iN ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} n) =
        rightResolutionSuffixCoordinate.{u} n (f.toOrderHom 0) := by
    unfold iN
    rw [Sigma.ι_desc]
  unfold rightResolutionFullToObject
  calc
    (rightResolutionFullPathMap f ≫ iN ≫
        pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n)) ≫
        rightResolutionCoordinate n =
      (rightResolutionFullPathMap f ≫ iN) ≫
        Sigma.desc (rightResolutionSuffixCoordinate.{u} n) := by
          simp only [Category.assoc, rightResolution_inr_coordinate]
    _ = rightResolutionFullPathMap f ≫
        (iN ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} n)) :=
      Category.assoc _ _ _
    _ = rightResolutionFullPathMap f ≫
        rightResolutionSuffixCoordinate n (f.toOrderHom 0) := by rw [hsigma]
    _ = _ := rightResolutionFullPathMap_coordinate f

theorem rightResolutionSuffixesToObject_coordinate
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionSuffixesToObject.{u} f ≫ rightResolutionCoordinate.{u} n =
      Sigma.desc (rightResolutionSuffixCoordinate.{u} m) ≫ SSet.stdSimplex.map f := by
  apply Sigma.hom_ext
  intro k
  let iM := Sigma.ι (rightResolutionSuffix.{u} m) k
  let iN := Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom k)
  have hsigmaM :
      iM ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} m) =
        rightResolutionSuffixCoordinate.{u} m k := by
    unfold iM
    rw [Sigma.ι_desc]
  have hsigmaN :
      iN ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} n) =
        rightResolutionSuffixCoordinate.{u} n (f.toOrderHom k) := by
    unfold iN
    rw [Sigma.ι_desc]
  have hcomponent := rightResolutionSuffixesToObject_component f k
  calc
    iM ≫ (rightResolutionSuffixesToObject f ≫ rightResolutionCoordinate n) =
      (iM ≫ rightResolutionSuffixesToObject f) ≫ rightResolutionCoordinate n := by
        rw [Category.assoc]
    _ = (rightResolutionSuffixPathMap f k ≫ iN ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n)) ≫
        rightResolutionCoordinate n := by rw [hcomponent]
    _ = (rightResolutionSuffixPathMap f k ≫ iN) ≫
        Sigma.desc (rightResolutionSuffixCoordinate.{u} n) := by
      simp only [Category.assoc, rightResolution_inr_coordinate]
    _ = rightResolutionSuffixPathMap f k ≫
        (iN ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} n)) :=
      Category.assoc _ _ _
    _ = rightResolutionSuffixPathMap f k ≫
        rightResolutionSuffixCoordinate n (f.toOrderHom k) := by rw [hsigmaN]
    _ = rightResolutionSuffixCoordinate m k ≫ SSet.stdSimplex.map f :=
      rightResolutionSuffixPathMap_coordinate f k
    _ = (iM ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} m)) ≫
        SSet.stdSimplex.map f := by rw [hsigmaM]
    _ = iM ≫ (Sigma.desc (rightResolutionSuffixCoordinate.{u} m) ≫
        SSet.stdSimplex.map f) := Category.assoc _ _ _

theorem rightResolutionPushoutMap_coordinate
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionPushoutMap.{u} f ≫ rightResolutionCoordinate.{u} n =
      rightResolutionCoordinate.{u} m ≫ SSet.stdSimplex.map f := by
  apply pushout.hom_ext
  · conv_lhs => rw [← Category.assoc, rightResolutionPushoutMap_inl]
    conv_rhs => rw [← Category.assoc, rightResolution_inl_coordinate]
    exact rightResolutionFullToObject_coordinate f
  · conv_lhs => rw [← Category.assoc, rightResolutionPushoutMap_inr]
    conv_rhs => rw [← Category.assoc, rightResolution_inr_coordinate]
    exact rightResolutionSuffixesToObject_coordinate f

theorem rightResolutionMap_coordinate
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    rightResolutionMap.{u} f ≫ rightResolutionCoordinate.{u} n =
      rightResolutionCoordinate.{u} m ≫ SSet.stdSimplex.map f := by
  unfold rightResolutionMap rightResolutionObject
  exact rightResolutionPushoutMap_coordinate f

noncomputable def rightResolutionCosimplicial : CosimplicialObject SSet.{u} where
  obj n := rightResolutionObject.{u} n.len
  map f := rightResolutionMap f
  map_id n := rightResolutionMap_id n.len
  map_comp f g := (rightResolutionMap_comp f g).symm

noncomputable def rightResolutionCoordinateNatTrans :
    rightResolutionCosimplicial.{u} ⟶ SSet.stdSimplex.{u} where
  app n := rightResolutionCoordinate n.len
  naturality {m n} f := by
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    exact rightResolutionMap_coordinate f

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
