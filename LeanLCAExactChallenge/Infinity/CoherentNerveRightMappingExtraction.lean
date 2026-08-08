/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightMappingComparison

/-! # Reconstructing coherent simplices from right-slice simplices

A simplex of an over-slice is equivalently a cone in the opposite simplicial set.  This file
normalizes that cone to a simplex one dimension higher and proves that the construction recovers
the coherent right cone attached to an enriched-Hom simplex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped CategoryTheory.MonoidalCategory.DayConvolution
  MonoidalCategory.ExternalProduct MonoidalCategory Prod

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

/-- Regard an over-slice simplex as the represented simplex of the opposite under-slice. -/
noncomputable def overSliceSimplexUnderMap
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    (Δ[n] : SSet.{u}) ⟶ underSlice Q.op (SSet.opObjEquiv.symm y) :=
  SSet.yonedaEquiv.symm (SSet.opObjEquiv z)

/-- The join cone represented by an over-slice simplex. -/
noncomputable def overSliceSimplexJoinMap
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶ Q.op :=
  forgetAugmentation.map
    (((relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
      (emptyAugmentation.{u}.obj Q.op) (Δ[n] : SSet.{u})
      (emptyAugmentation.{u}.map
        (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm y))))
      (overSliceSimplexUnderMap z)).1)

/-- Normalize the join cone of an over-slice `n`-simplex to an `(n+1)`-simplex. -/
noncomputable def overSliceSimplexCoherentSimplex
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    Q.obj (op (SimplexCategory.mk (n + 1))) :=
  SSet.opObjEquiv
    (SSet.yonedaEquiv
      ((rightConeUnderStdSimplexIso n).inv ≫ overSliceSimplexJoinMap z))

/-- The represented opposite under-slice simplex is natural in its simplicial degree. -/
theorem overSliceSimplexUnderMap_map
    {Q : SSet.{u}} {y : Q _⦋0⦌} {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    overSliceSimplexUnderMap ((overSlice Q y).map f.op z) =
      SSet.stdSimplex.map (SimplexCategory.rev.map f) ≫
        overSliceSimplexUnderMap z := by
  unfold overSliceSimplexUnderMap
  rw [SSet.op_map]
  change SSet.yonedaEquiv.symm
      (((underSlice Q.op (SSet.opObjEquiv.symm y)).map
        (SimplexCategory.rev.map f).op) (SSet.opObjEquiv z)) = _
  exact (SSet.yonedaEquiv_symm_naturality_left
    (SimplexCategory.rev.map f) (SSet.opObjEquiv z)).symm

/-- The join cone reconstructed from an over-slice simplex is simplicially natural. -/
theorem overSliceSimplexJoinMap_map
    {Q : SSet.{u}} {y : Q _⦋0⦌} {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    overSliceSimplexJoinMap ((overSlice Q y).map f.op z) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.rev.map f)) ≫
        overSliceSimplexJoinMap z := by
  unfold overSliceSimplexJoinMap
  rw [overSliceSimplexUnderMap_map]
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj Q.op
  let a := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm y))
  let g : (Δ[m] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) :=
    SSet.stdSimplex.map (SimplexCategory.rev.map f)
  have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
    F G a g (overSliceSimplexUnderMap z)
  have h := congrArg forgetAugmentation.{u}.map hpre
  simp only [Functor.map_comp] at h
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft F).map (emptyAugmentation.{u}.map g)) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) g := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]
    rfl
  rw [hT] at h
  exact h

/-- Normalized coherent-simplex reconstruction commutes with every face and degeneracy. -/
theorem overSliceSimplexCoherentSimplex_map
    {Q : SSet.{u}} {y : Q _⦋0⦌} {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    overSliceSimplexCoherentSimplex ((overSlice Q y).map f.op z) =
      Q.map (finalAdjoinHom f).op (overSliceSimplexCoherentSimplex z) := by
  unfold overSliceSimplexCoherentSimplex
  rw [overSliceSimplexJoinMap_map]
  have hiso := rightConeUnderStdSimplexIso_map (f := f.op)
  have hiso' :
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.rev.map f)) ≫
          (rightConeUnderStdSimplexIso n).hom =
        (rightConeUnderStdSimplexIso m).hom ≫
          SSet.stdSimplex.map
            (SimplexCategory.rev.map (finalAdjoinHom f)) := by
    simpa only [Quiver.Hom.unop_op] using hiso
  have hpre :
      (rightConeUnderStdSimplexIso m).inv ≫
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.rev.map f)) =
        SSet.stdSimplex.map
            (SimplexCategory.rev.map (finalAdjoinHom f)) ≫
          (rightConeUnderStdSimplexIso n).inv := by
    apply (cancel_mono (rightConeUnderStdSimplexIso n).hom).1
    calc
      ((rightConeUnderStdSimplexIso m).inv ≫
          simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.rev.map f))) ≫
          (rightConeUnderStdSimplexIso n).hom =
        (rightConeUnderStdSimplexIso m).inv ≫
          (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.rev.map f)) ≫
              (rightConeUnderStdSimplexIso n).hom) := Category.assoc _ _ _
      _ = (rightConeUnderStdSimplexIso m).inv ≫
          ((rightConeUnderStdSimplexIso m).hom ≫
            SSet.stdSimplex.map
              (SimplexCategory.rev.map (finalAdjoinHom f))) :=
        congrArg (fun k ↦ (rightConeUnderStdSimplexIso m).inv ≫ k) hiso'
      _ = SSet.stdSimplex.map
          (SimplexCategory.rev.map (finalAdjoinHom f)) := by simp
      _ = (SSet.stdSimplex.map
            (SimplexCategory.rev.map (finalAdjoinHom f)) ≫
          (rightConeUnderStdSimplexIso n).inv) ≫
            (rightConeUnderStdSimplexIso n).hom := by simp
  rw [← Category.assoc, hpre, Category.assoc]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  let a := (rightConeUnderStdSimplexIso n).inv ≫ overSliceSimplexJoinMap z
  let q := SSet.yonedaEquiv a
  have ha : a = SSet.yonedaEquiv.symm q := by
    exact (Equiv.symm_apply_apply _ a).symm
  change SSet.opObjEquiv
      (a.app (op (SimplexCategory.mk (m + 1)))
        (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.rev.map (finalAdjoinHom f)))) =
    Q.map (finalAdjoinHom f).op (SSet.opObjEquiv q)
  rw [ha, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  rw [SSet.op_map]
  simp only [Quiver.Hom.unop_op, SimplexCategory.rev_map_rev_map]
  exact Equiv.apply_symm_apply _ _

/-- Reconstructing the represented under-slice simplex of a coherent right cone is strict. -/
theorem overSliceSimplexUnderMap_forward {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    overSliceSimplexUnderMap
        (coherentArrowRightConeOverSliceSimplex C h) =
      coherentArrowRightConeUnderSliceMap C h := by
  unfold overSliceSimplexUnderMap coherentArrowRightConeOverSliceSimplex
  change SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (coherentArrowRightConeUnderSliceMap C h)) = _
  exact Equiv.symm_apply_apply _ _

/-- Reconstructing the join cone of a coherent right cone is strict. -/
theorem overSliceSimplexJoinMap_forward {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    overSliceSimplexJoinMap
        (coherentArrowRightConeOverSliceSimplex C h) =
      coherentArrowRightConeUnderSliceJoinMap C h := by
  unfold overSliceSimplexJoinMap
  rw [overSliceSimplexUnderMap_forward]
  unfold coherentArrowRightConeUnderSliceMap
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op
  let a := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let φ := fixedBaseDayConvolutionMapOfJoin
    (coherentArrowRightConeUnderSliceJoinMap C h)
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
    (coherentArrowRightConeUnderSliceJoinMap_left C h)
  change forgetAugmentation.map
      (((relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a)
        ((relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a).symm φ)).1) = _
  rw [Equiv.apply_symm_apply]
  exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _

/-- Normalizing the reconstructed cone recovers the coherent right-cone simplex. -/
theorem overSliceSimplexCoherentSimplex_forward {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    overSliceSimplexCoherentSimplex
        (coherentArrowRightConeOverSliceSimplex C h) =
      coherentArrowRightConeSimplex C h := by
  unfold overSliceSimplexCoherentSimplex
  rw [overSliceSimplexJoinMap_forward]
  unfold coherentArrowRightConeUnderSliceJoinMap
  rw [Iso.inv_hom_id_assoc]
  rw [Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
