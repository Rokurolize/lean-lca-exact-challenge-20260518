/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
import LeanLCAExactChallenge.Infinity.EnrichedNaturalTransformationHomotopy

/-!
# Functoriality of the coherent-nerve mapping comparison

The coherent arrow attached to an enriched Hom simplex commutes with enriched functors. This
gives the naturality square for the comparison with the fixed-endpoint fiber.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory Opposite Simplicial
open scoped MonoidalCategory Simplicial

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  [CategoryTheory.SimplicialCategory C]
  [CategoryTheory.SimplicialCategory D]

private theorem enrichedFunctor_ext_heq
    {A B : Type u} [Category.{u} A] [Category.{u} B]
    [CategoryTheory.SimplicialCategory A]
    [CategoryTheory.SimplicialCategory B]
    {G H : CategoryTheory.EnrichedFunctor SSet A B}
    (hobj : ∀ X, G.obj X = H.obj X)
    (hmap : ∀ X Y, HEq (G.map X Y) (H.map X Y)) : G = H := by
  apply CategoryTheory.EnrichedFunctor.ext SSet hobj
  intro X Y
  apply eq_of_heq
  exact (CategoryTheory.comp_eqToHom_heq _ _).trans (hmap X Y)

private theorem transported_enrichedMap_heq
    (F : CategoryTheory.EnrichedFunctor SSet C D)
    {K : SSet.{u}} {A B A' B' : C}
    (f : K ⟶ (A ⟶[SSet] B)) (hA : A = A') (hB : B = B') :
    HEq ((f ≫ eqToHom
      (congrArg₂ (fun P Q : C ↦ P ⟶[SSet] Q) hA hB)) ≫ F.map A' B')
      (f ≫ F.map A B) := by
  subst A'
  subst B'
  simp

/-- Postcomposition sends a coherent arrow simplex to the coherent arrow simplex of the
mapped enriched Hom simplex. -/
theorem coherentArrowSimplex_postcomp
    (F : CategoryTheory.EnrichedFunctor SSet C D)
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (s : (Δ[1] : SSet.{u}).obj (op (SimplexCategory.mk n))) :
    CategoryTheory.EnrichedFunctor.comp SSet (coherentArrowSimplex C h s) F =
      coherentArrowSimplex D ((F.map X Y).app _ h) s := by
  let hobj : ∀ i,
      (CategoryTheory.EnrichedFunctor.comp SSet
        (coherentArrowSimplex C h s) F).obj i =
        (coherentArrowSimplex D ((F.map X Y).app _ h) s).obj i := by
    intro i
    by_cases hi : intervalValue s i.as = 0
    · simp [CategoryTheory.EnrichedFunctor.comp, coherentArrowSimplex,
        coherentArrowObject, hi]
    · simp [CategoryTheory.EnrichedFunctor.comp, coherentArrowSimplex,
        coherentArrowObject, hi]
  apply enrichedFunctor_ext_heq hobj
  intro i j
  change (coherentArrowMap C h s i j ≫ F.map _ _) ≍
    coherentArrowMap D ((F.map X Y).app _ h) s i j
  by_cases hi : intervalValue s i.as = 0
  · by_cases hj : intervalValue s j.as = 0
    · rw [coherentArrowMap_left_left C h s i j hi hj,
          coherentArrowMap_left_left D ((F.map X Y).app _ h) s i j hi hj]
      let f := SemiCartesianMonoidalCategory.toUnit
        (CategoryTheory.nerve (i ⟶ j)) ≫ eId SSet X
      have hs := transported_enrichedMap_heq F f
        (coherentArrowLeftEq C X Y s i hi)
        (coherentArrowLeftEq C X Y s j hj)
      have hm : f ≫ F.map X X =
          SemiCartesianMonoidalCategory.toUnit
            (CategoryTheory.nerve (i ⟶ j)) ≫ eId SSet (F.obj X) := by
        dsimp only [f]
        rw [Category.assoc, F.map_id]
      exact hs.trans <| (heq_of_eq hm).trans <|
        (CategoryTheory.comp_eqToHom_heq _ _).symm
    · rw [coherentArrowMap_left_right C h s i j hi hj,
          coherentArrowMap_left_right D ((F.map X Y).app _ h) s i j hi hj]
      let f := lastZeroSimplexMap s i j hi ≫ SSet.yonedaEquiv.symm h
      have hs := transported_enrichedMap_heq F f
        (coherentArrowLeftEq C X Y s i hi)
        (coherentArrowRightEq C X Y s j hj)
      have hm : f ≫ F.map X Y =
          lastZeroSimplexMap s i j hi ≫
            SSet.yonedaEquiv.symm ((F.map X Y).app _ h) := by
        dsimp only [f]
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      exact hs.trans <| (heq_of_eq hm).trans <|
        (CategoryTheory.comp_eqToHom_heq _ _).symm
  · by_cases hj : intervalValue s j.as = 0
    · rw [coherentArrowMap_right_left C h s i j hi hj,
          coherentArrowMap_right_left D ((F.map X Y).app _ h) s i j hi hj]
      let hnot : ¬ i.as ≤ j.as := by
        intro hij
        have hm := intervalValue_mono s hij
        rw [Fin.eq_one_of_ne_zero _ hi, hj] at hm
        omega
      let f := CoherentNervePathFiltration.Path.mapFromNerveThickPathOfNotLE
        hnot (Y ⟶[SSet] X)
      have hs := transported_enrichedMap_heq F f
        (coherentArrowRightEq C X Y s i hi)
        (coherentArrowLeftEq C X Y s j hj)
      have hm : f ≫ F.map Y X =
          CoherentNervePathFiltration.Path.mapFromNerveThickPathOfNotLE
            hnot (F.obj Y ⟶[SSet] F.obj X) := by
        ext U x
        exact (hnot (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
      exact hs.trans <| (heq_of_eq hm).trans <|
        (CategoryTheory.comp_eqToHom_heq _ _).symm
    · rw [coherentArrowMap_right_right C h s i j hi hj,
          coherentArrowMap_right_right D ((F.map X Y).app _ h) s i j hi hj]
      let f := SemiCartesianMonoidalCategory.toUnit
        (CategoryTheory.nerve (i ⟶ j)) ≫ eId SSet Y
      have hs := transported_enrichedMap_heq F f
        (coherentArrowRightEq C X Y s i hi)
        (coherentArrowRightEq C X Y s j hj)
      have hm : f ≫ F.map Y Y =
          SemiCartesianMonoidalCategory.toUnit
            (CategoryTheory.nerve (i ⟶ j)) ≫ eId SSet (F.obj Y) := by
        dsimp only [f]
        rw [Category.assoc, F.map_id]
      exact hs.trans <| (heq_of_eq hm).trans <|
        (CategoryTheory.comp_eqToHom_heq _ _).symm

/-- The universal coherent arrow cylinder is natural under enriched functors. -/
theorem coherentArrowCylinderMap_naturality
    (F : CategoryTheory.EnrichedFunctor SSet C D) (X Y : C) :
    ((F.map X Y) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ coherentArrowCylinderMap D =
      coherentArrowCylinderMap C ≫ simplicialNerveMap F := by
  ext U hs
  rcases U with ⟨⟨n⟩⟩
  exact (coherentArrowSimplex_postcomp F hs.1 hs.2).symm

/-- The internal-Hom form of the coherent arrow comparison is natural under enriched
functors. -/
theorem coherentArrowInternalHomMap_naturality
    (F : CategoryTheory.EnrichedFunctor SSet C D) (X Y : C) :
    F.map X Y ≫ coherentArrowInternalHomMap D =
      coherentArrowInternalHomMap C ≫
        (CategoryTheory.ihom (Δ[1] : SSet.{u})).map (simplicialNerveMap F) := by
  apply CategoryTheory.MonoidalClosed.uncurry_injective
  rw [CategoryTheory.MonoidalClosed.uncurry_natural_left]
  unfold coherentArrowInternalHomMap
  rw [CategoryTheory.MonoidalClosed.uncurry_curry]
  rw [CategoryTheory.MonoidalClosed.uncurry_natural_left]
  rw [CategoryTheory.MonoidalClosed.uncurry_ihom_map]
  slice_rhs 1 2 =>
    rw [CategoryTheory.MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  rw [CategoryTheory.BraidedCategory.braiding_naturality_right_assoc]
  simpa only [Category.assoc, CategoryTheory.MonoidalCategory.tensorHom_id] using congrArg
    (fun q ↦ (β_ (Δ[1] : SSet.{u}) (X ⟶[SSet] Y)).hom ≫ q)
    (coherentArrowCylinderMap_naturality F X Y)

/-- The coherent-nerve map induced by an enriched functor sends each canonical vertex to the
canonical vertex of the image object. -/
theorem simplicialNerveMap_coherentNerveVertex
    (F : CategoryTheory.EnrichedFunctor SSet C D) (X : C) :
    (simplicialNerveMap F).app (op (SimplexCategory.mk 0))
        (coherentNerveVertex C X) =
      coherentNerveVertex D (F.obj X) := by
  exact CoherentNerveHomotopyInverse.TriangleData.coherentNerveMap_vertex C F X

/-- The map on fixed-endpoint coherent-nerve fibers induced by an enriched functor. -/
noncomputable def coherentArrowEndpointFiberPostcomp
    (F : CategoryTheory.EnrichedFunctor SSet C D) (X Y : C) :
    endpointFiber (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y) ⟶
      endpointFiber (CategoryTheory.SimplicialNerve D)
        (coherentNerveVertex D (F.obj X)) (coherentNerveVertex D (F.obj Y)) :=
  CategoryTheory.Limits.pullback.lift
    (CategoryTheory.Limits.pullback.fst
      (endpointPoint (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y))
      (endpointEvaluation (CategoryTheory.SimplicialNerve C)))
    (CategoryTheory.Limits.pullback.snd
      (endpointPoint (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y))
      (endpointEvaluation (CategoryTheory.SimplicialNerve C)) ≫
        (CategoryTheory.ihom (Δ[1] : SSet.{u})).map (simplicialNerveMap F))
    (by
      rw [← simplicialNerveMap_coherentNerveVertex F X,
        ← simplicialNerveMap_coherentNerveVertex F Y]
      rw [← endpointPoint_naturality (simplicialNerveMap F)]
      rw [← Category.assoc, CategoryTheory.Limits.pullback.condition]
      rw [Category.assoc, endpointEvaluation_naturality]
      rw [Category.assoc])

@[reassoc]
theorem coherentArrowEndpointFiberPostcomp_fst
    (F : CategoryTheory.EnrichedFunctor SSet C D) (X Y : C) :
    coherentArrowEndpointFiberPostcomp F X Y ≫
        CategoryTheory.Limits.pullback.fst
          (endpointPoint (CategoryTheory.SimplicialNerve D)
            (coherentNerveVertex D (F.obj X)) (coherentNerveVertex D (F.obj Y)))
          (endpointEvaluation (CategoryTheory.SimplicialNerve D)) =
      CategoryTheory.Limits.pullback.fst
        (endpointPoint (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y))
        (endpointEvaluation (CategoryTheory.SimplicialNerve C)) := by
  exact CategoryTheory.Limits.pullback.lift_fst _ _ _

@[reassoc]
theorem coherentArrowEndpointFiberPostcomp_snd
    (F : CategoryTheory.EnrichedFunctor SSet C D) (X Y : C) :
    coherentArrowEndpointFiberPostcomp F X Y ≫
        CategoryTheory.Limits.pullback.snd
          (endpointPoint (CategoryTheory.SimplicialNerve D)
            (coherentNerveVertex D (F.obj X)) (coherentNerveVertex D (F.obj Y)))
          (endpointEvaluation (CategoryTheory.SimplicialNerve D)) =
      CategoryTheory.Limits.pullback.snd
        (endpointPoint (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y))
        (endpointEvaluation (CategoryTheory.SimplicialNerve C)) ≫
          (CategoryTheory.ihom (Δ[1] : SSet.{u})).map (simplicialNerveMap F) := by
  exact CategoryTheory.Limits.pullback.lift_snd _ _ _

/-- The enriched-Hom comparison square with the canonical fixed-endpoint fiber maps
commutes. -/
theorem coherentArrowEndpointFiberMap_naturality
    (F : CategoryTheory.EnrichedFunctor SSet C D) (X Y : C) :
    coherentArrowEndpointFiberMap C ≫
        coherentArrowEndpointFiberPostcomp F X Y =
      F.map X Y ≫ coherentArrowEndpointFiberMap D := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · rw [Category.assoc, coherentArrowEndpointFiberPostcomp_fst,
      coherentArrowEndpointFiberMap_fst]
    rw [Category.assoc, coherentArrowEndpointFiberMap_fst]
    exact SemiCartesianMonoidalCategory.toUnit_unique _ _
  · rw [Category.assoc, coherentArrowEndpointFiberPostcomp_snd,
      Category.assoc]
    slice_lhs 1 2 => rw [coherentArrowEndpointFiberMap_snd]
    slice_rhs 2 3 => rw [coherentArrowEndpointFiberMap_snd]
    exact (coherentArrowInternalHomMap_naturality F X Y).symm

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
