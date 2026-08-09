/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionSingular
import LeanLCAExactChallenge.Infinity.ExplicitNerveNatTransHomotopy

/-! # Categorical closure of right-resolution factor paths

The factor piece of the right resolution consists of a prefix path together with a suffix path.
The prefix closes to the full source interval, while the suffix closes through its last zero
vertex.  Composing these closures is exactly the full last-zero closure.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory Opposite Simplicial
open scoped MonoidalCategory Simplicial

/-- Canonical suffix through a selected zero vertex. -/
def rightResolutionCanonicalSuffixAt (n : ℕ) (k : Fin (n + 1))
    (a : ExtractionOrdinal.{u} n)
    (hka : (rightResolutionSourceVertex.{u} n k).as ≤ a) :
    rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n where
  I := {r | (rightResolutionSourceVertex.{u} n k).as ≤ r ∧
    (r ≤ a ∨ r = (extractionLast.{u} n).as)}
  left := ⟨le_rfl, Or.inl hka⟩
  right := ⟨by exact Fin.le_last _, Or.inr rfl⟩
  left_le _ hr := hr.1
  le_right _ _ := Fin.le_last _

/-- Canonical suffix attached to an arbitrary suffix path. -/
def rightResolutionSuffixClosurePath (n : ℕ) (k : Fin (n + 1))
    (P : rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n) :
    rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n :=
  rightResolutionCanonicalSuffixAt n k
    (lastZero.{u, u} (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex_interval_zero n k) P)
    (P.left_le _ (lastZero_mem.{u, u} (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex_interval_zero n k) P).1)

/-- Every nonfinal extraction vertex lies on the zero side. -/
theorem rightConeIntervalValue_eq_zero_of_ne_last {n : ℕ}
    (r : ExtractionOrdinal.{u} n)
    (hr : r ≠ (extractionLast.{u} n).as) :
    intervalValue (rightConeIntervalSimplex n) r = 0 := by
  change (if r.down.val = n + 1 then 1 else 0) = 0
  have hval : r.down.val ≠ n + 1 := by
    intro h
    apply hr
    apply ULift.ext
    apply Fin.ext
    exact h
  simp [hval]

/-- Every suffix path includes into its canonical last-zero closure. -/
theorem rightResolutionSuffixPath_le_closure (n : ℕ) (k : Fin (n + 1))
    (P : rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n) :
    P.I ⊆ (rightResolutionSuffixClosurePath n k P).I := by
  intro r hr
  constructor
  · exact P.left_le r hr
  · by_cases hrfinal : r = (extractionLast.{u} n).as
    · exact Or.inr hrfinal
    · exact Or.inl (by
        apply Finset.le_max'
        simp only [zeroVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr, rightConeIntervalValue_eq_zero_of_ne_last r hrfinal⟩)

/-- Functorial suffix closure. -/
def rightResolutionSuffixClosureFunctor (n : ℕ) (k : Fin (n + 1)) :
    (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n) ⥤
      (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n) where
  obj := rightResolutionSuffixClosurePath n k
  map {P Q} f := by
    refine ⟨⟨⟨?_⟩⟩⟩
    intro r hr
    rcases hr with ⟨hkr, hr | hr⟩
    · exact ⟨hkr, Or.inl (hr.trans
        (lastZero_mono.{u, u} (rightConeIntervalSimplex n)
          (rightResolutionSourceVertex_interval_zero n k) f))⟩
    · exact ⟨hkr, Or.inr hr⟩

/-- Natural inclusion from a suffix path to its closure. -/
def rightResolutionSuffixClosureNatTrans (n : ℕ) (k : Fin (n + 1)) :
    𝟭 (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n) ⟶
      rightResolutionSuffixClosureFunctor.{u} n k where
  app P := ⟨⟨⟨rightResolutionSuffixPath_le_closure n k P⟩⟩⟩
  naturality _ _ _ :=
    (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _

/-- Constant closure of a prefix path to the full source interval. -/
def rightResolutionPrefixClosureFunctor (n : ℕ) (k : Fin (n + 1)) :
    (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ⥤
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) where
  obj _ := rightResolutionCanonicalPrefix.{u} n k
  map _ := 𝟙 _

/-- Every prefix path includes into the full canonical prefix. -/
theorem rightResolutionPrefixPath_le_canonical (n : ℕ) (k : Fin (n + 1))
    (P : extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) :
    P.I ⊆ (rightResolutionCanonicalPrefix.{u} n k).I := by
  intro r hr
  change (extractionFirst.{u} n).as ≤ r ∧
    r ≤ (rightResolutionSourceVertex.{u} n k).as
  exact ⟨P.left_le r hr, P.le_right r hr⟩

/-- Natural inclusion of each prefix into the full canonical prefix. -/
def rightResolutionPrefixClosureNatTrans (n : ℕ) (k : Fin (n + 1)) :
    𝟭 (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ⟶
      rightResolutionPrefixClosureFunctor.{u} n k where
  app P := ⟨⟨⟨rightResolutionPrefixPath_le_canonical n k P⟩⟩⟩
  naturality _ _ _ :=
    (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _

/-- Product closure on the factor category. -/
def rightResolutionFactorClosureFunctor (n : ℕ) (k : Fin (n + 1)) :
    ((extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ×
      (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)) ⥤
    ((extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ×
      (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)) :=
  (rightResolutionPrefixClosureFunctor.{u} n k).prod
    (rightResolutionSuffixClosureFunctor.{u} n k)

/-- Product natural transformation from a factor to its canonical closure. -/
def rightResolutionFactorClosureNatTrans (n : ℕ) (k : Fin (n + 1)) :
    𝟭 ((extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ×
      (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)) ⟶
      rightResolutionFactorClosureFunctor.{u} n k where
  app P := ⟨(rightResolutionPrefixClosureNatTrans.{u} n k).app P.1,
    (rightResolutionSuffixClosureNatTrans.{u} n k).app P.2⟩
  naturality _ _ _ := by
    apply Prod.ext
    · exact (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
    · exact (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _

/-- Closing a factor and composing its two paths gives the canonical full extraction path
selected by the last zero of the original composite. -/
theorem rightResolutionFactorClosure_comp_obj
    (n : ℕ) (k : Fin (n + 1))
    (P : (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ×
      (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)) :
    (CategoryTheory.SimplicialThickening.compFunctor
        (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
          (extractionLast.{u} n)).obj
      ((rightResolutionFactorClosureFunctor.{u} n k).obj P) =
    (extractionPathFunctor.{u} n).obj
      ((extractionCoordinateFunctor.{u} n).obj (P.1 ≫ P.2)) := by
  apply CategoryTheory.SimplicialThickening.Path.ext
  dsimp [rightResolutionFactorClosureFunctor, rightResolutionPrefixClosureFunctor,
    rightResolutionSuffixClosureFunctor, rightResolutionCanonicalPrefix,
    CoherentNervePathFiltration.Chain.PathChain.fullPath,
    rightResolutionSuffixClosurePath, rightResolutionCanonicalSuffixAt,
    extractionPathFunctor, extractionCoordinateFunctor, extractionPath]
  let L := lastZero.{u, u} (rightConeIntervalSimplex n)
    (rightResolutionSourceVertex_interval_zero n k) P.2
  have hlast : lastZero.{u, u} (rightConeIntervalSimplex n) rfl (P.1 ≫ P.2) = L :=
    lastZero_comp_of_middle_zero (rightConeIntervalSimplex n) rfl
      (rightResolutionSourceVertex_interval_zero n k) P.1 P.2
  have hcoord : ULift.up ((extractionLastZeroCoordinate n (P.1 ≫ P.2)).castSucc) = L := by
    apply ULift.ext
    apply Fin.ext
    change (extractionLastZeroCoordinate n (P.1 ≫ P.2)).val = L.down.val
    change (lastZero.{u, u} (rightConeIntervalSimplex n) rfl (P.1 ≫ P.2)).down.val = _
    rw [hlast]
  ext r
  simp only [Set.mem_setOf_eq]
  have hLcoord :
      (lastZero.{u, u} (rightConeIntervalSimplex n)
        (rightResolutionSourceVertex_interval_zero n k) P.2).down =
        (extractionLastZeroCoordinate n (P.1 ≫ P.2)).castSucc :=
    congrArg ULift.down hcoord.symm
  have hsourceL : (rightResolutionSourceVertex.{u} n k).as ≤
      lastZero.{u, u} (rightConeIntervalSimplex n)
        (rightResolutionSourceVertex_interval_zero n k) P.2 :=
    P.2.left_le _ (lastZero_mem.{u, u} (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex_interval_zero n k) P.2).1
  constructor
  · rintro (hr | hr)
    · left
      rw [← hLcoord]
      exact hr.2.trans hsourceL
    · rcases hr with ⟨_, hr | hr⟩
      · left
        rw [← hLcoord]
        exact hr
      · right
        exact congrArg ULift.down hr
  · rintro (hr | hr)
    · have hrL : r ≤ lastZero.{u, u} (rightConeIntervalSimplex n)
          (rightResolutionSourceVertex_interval_zero n k) P.2 := by
        change r.down ≤ _
        rw [hLcoord]
        exact hr
      by_cases hrs : r ≤ (rightResolutionSourceVertex.{u} n k).as
      · exact Or.inl ⟨by exact Fin.zero_le _, hrs⟩
      · exact Or.inr ⟨le_of_not_ge hrs, Or.inl hrL⟩
    · right
      have hrLast : r = (extractionLast.{u} n).as := by
        apply ULift.ext
        apply Fin.ext
        exact congrArg Fin.val hr
      refine ⟨?_, Or.inr hrLast⟩
      rw [hrLast]
      exact Fin.le_last _

/-- Factor closure followed by path composition is the full last-zero closure of path
composition. -/
theorem rightResolutionFactorClosure_compFunctor
    (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionFactorClosureFunctor.{u} n k ⋙
        CategoryTheory.SimplicialThickening.compFunctor
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) =
      CategoryTheory.SimplicialThickening.compFunctor
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) ⋙
        extractionCoordinateFunctor.{u} n ⋙ extractionPathFunctor.{u} n := by
  exact CategoryTheory.Functor.ext
    (h_obj := fun P => by
      simpa using rightResolutionFactorClosure_comp_obj.{u} n k P)
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

/-- The explicit product comparison followed by enriched path composition is the nerve of
the ordinary path-composition functor. -/
theorem rightResolutionFactorProductIso_hom_comp
    (n : ℕ) (k : Fin (n + 1)) :
    (CoherentNervePathFiltration.Path.nerveTypeProductIsoExplicit
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)
      (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)).hom ≫
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) =
      CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.compFunctor
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n)) := by
  ext U x
  rfl

/-- The explicit product comparison followed by the second projection is the nerve of the
ordinary product projection. -/
theorem rightResolutionFactorProductIso_hom_snd
    (n : ℕ) (k : Fin (n + 1)) :
    (CoherentNervePathFiltration.Path.nerveTypeProductIsoExplicit
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)
      (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)).hom ≫
        SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
          (rightResolutionSuffix.{u} n k) =
      CategoryTheory.nerveMap
        (CategoryTheory.Prod.snd
          (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)
          (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)) := by
  ext U x
  rfl

/-- Factor closure commutes with forgetting the prefix. -/
theorem rightResolutionFactorClosure_sndFunctor
    (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionFactorClosureFunctor.{u} n k ⋙
        CategoryTheory.Prod.snd
          (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)
          (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n) =
      CategoryTheory.Prod.snd
          (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)
          (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n) ⋙
        rightResolutionSuffixClosureFunctor.{u} n k := by
  rfl

/-- The categorical factor closure as an endomorphism of the factor simplicial set. -/
noncomputable def rightResolutionFactorClosureMap (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionFactor.{u} n k ⟶ rightResolutionFactor.{u} n k :=
  let e := CoherentNervePathFiltration.Path.nerveTypeProductIsoExplicit
    (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)
    (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)
  e.inv ≫ CategoryTheory.nerveMap (rightResolutionFactorClosureFunctor.{u} n k) ≫ e.hom

/-- Every factor simplex is simplicially homotopic to its canonical closure. -/
noncomputable def rightResolutionFactorClosureHomotopy (n : ℕ) (k : Fin (n + 1)) :
    SSet.Homotopy (𝟙 (rightResolutionFactor.{u} n k))
      (rightResolutionFactorClosureMap.{u} n k) := by
  let e := CoherentNervePathFiltration.Path.nerveTypeProductIsoExplicit
    (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)
    (rightResolutionSourceVertex.{u} n k ⟶ extractionLast.{u} n)
  let H := simplicialHomotopyPostcomp
    (simplicialHomotopyPrecomp
      (explicitNerveNatTransHomotopy
        (rightResolutionFactorClosureNatTrans.{u} n k)) e.inv)
    e.hom
  refine
    { h := H.h
      h₀ := ?_
      h₁ := ?_
      rel := H.rel }
  · change SSet.ι₀ ≫ H.h = 𝟙 (rightResolutionFactor.{u} n k)
    rw [H.h₀]
    rfl
  · change SSet.ι₁ ≫ H.h = rightResolutionFactorClosureMap.{u} n k
    rw [H.h₁]
    rfl

/-- On a factor component, the factor closure homotopy becomes the full-path closure
homotopy after path composition. -/
theorem rightResolutionFactorClosureHomotopy_comp_h
    (n : ℕ) (k : Fin (n + 1)) :
    (rightResolutionFactorClosureHomotopy.{u} n k).h ≫
        CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) =
      (CategoryTheory.eComp SSet
          (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
            (extractionLast.{u} n) ▷ (Δ[1] : SSet.{u})) ≫
        (explicitNerveNatTransHomotopy
          (extractionPathClosureNatTrans.{u} n)).h := by
  ext U x
  apply CategoryTheory.Functor.ext
    (h_obj := fun i ↦ by
      let P := (x.1.1.obj i, x.1.2.obj i)
      change
        (CategoryTheory.SimplicialThickening.compFunctor
            (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
              (extractionLast.{u} n)).obj
            ((ComposableArrows.mk₁
              ((rightResolutionFactorClosureNatTrans.{u} n k).app P)).obj
                (SSet.stdSimplex.objEquiv x.2 i)) =
          (ComposableArrows.mk₁
            ((extractionPathClosureNatTrans.{u} n).app
              ((CategoryTheory.SimplicialThickening.compFunctor
                (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
                  (extractionLast.{u} n)).obj P))).obj
            (SSet.stdSimplex.objEquiv x.2 i)
      generalize SSet.stdSimplex.objEquiv x.2 i = t
      fin_cases t
      · rfl
      · exact rightResolutionFactorClosure_comp_obj.{u} n k
          P)
    (h_map := fun _ _ _ ↦
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

/-- On a factor component, the factor closure homotopy becomes the suffix closure homotopy
after forgetting the prefix. -/
theorem rightResolutionFactorClosureHomotopy_snd_h
    (n : ℕ) (k : Fin (n + 1)) :
    (rightResolutionFactorClosureHomotopy.{u} n k).h ≫
        SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
          (rightResolutionSuffix.{u} n k) =
      (SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
          (rightResolutionSuffix.{u} n k) ▷ (Δ[1] : SSet.{u})) ≫
        (explicitNerveNatTransHomotopy
          (rightResolutionSuffixClosureNatTrans.{u} n k)).h := by
  ext U x
  apply CategoryTheory.Functor.ext
    (h_obj := fun i ↦ by
      let P := (x.1.1.obj i, x.1.2.obj i)
      change
        ((ComposableArrows.mk₁
          ((rightResolutionFactorClosureNatTrans.{u} n k).app P)).obj
            (SSet.stdSimplex.objEquiv x.2 i)).2 =
          (ComposableArrows.mk₁
            ((rightResolutionSuffixClosureNatTrans.{u} n k).app P.2)).obj
              (SSet.stdSimplex.objEquiv x.2 i)
      generalize SSet.stdSimplex.objEquiv x.2 i = t
      fin_cases t <;> rfl)
    (h_map := fun _ _ _ ↦
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
