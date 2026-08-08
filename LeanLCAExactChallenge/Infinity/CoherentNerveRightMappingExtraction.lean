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

/-- A fixed augmented-degree value determines the left restriction of the underlying join map. -/
theorem simplicialJoinLeftInclusion_forgetAugmentation_of_star
    {X K Q : SSet.{u}}
    (τ : let F := emptyAugmentation.{u}.obj X
      let E := emptyAugmentation.{u}.obj K
      let G := emptyAugmentation.{u}.obj Q
      letI := augmentedDayConvolution F E
      CategoryTheory.MonoidalCategory.DayConvolution.convolution F E ⟶ G)
    (a : X ⟶ Q)
    (hstar : let F := emptyAugmentation.{u}.obj X
      let E := emptyAugmentation.{u}.obj K
      let G := emptyAugmentation.{u}.obj Q
      letI := augmentedDayConvolution F E
      ((augmentedDayHomEquiv F E G τ).app
        (Opposite.op WithInitial.star)) (emptyAugmentationStarPoint K) =
        dayInternalHomStarOfMap (emptyAugmentation.map a)) :
    let F := emptyAugmentation.{u}.obj X
    let E := emptyAugmentation.{u}.obj K
    letI := augmentedDayConvolution F E
    simplicialJoinLeftInclusion X K ≫ forgetAugmentation.{u}.map τ = a := by
  dsimp only at hstar ⊢
  apply NatTrans.ext
  funext U
  rcases U with ⟨j⟩
  apply ConcreteCategory.hom_ext
  intro x
  let F := emptyAugmentation.{u}.obj X
  let E := emptyAugmentation.{u}.obj K
  let G := emptyAugmentation.{u}.obj Q
  letI := augmentedDayConvolution F E
  have h := congrArg
    (fun t : (augmentedDayInternalHom F G).obj
        (Opposite.op WithInitial.star) ↦
      t.1 (Opposite.op (WithInitial.of j))) hstar
  let ℓFE := augmentedDayInternalHomStructure F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F E)
  let ℓG := augmentedDayInternalHomStructure F G
  change ConcreteCategory.hom
    ((ℓFE.coev_app.app (Opposite.op WithInitial.star) ≫
      (ℓFE.map τ ℓG).app (Opposite.op WithInitial.star)) ≫
        ℓG.π (Opposite.op WithInitial.star) (Opposite.op (WithInitial.of j)))
      (emptyAugmentationStarPoint K) = _ at h
  rw [Category.assoc, ℓFE.map_app_comp_π] at h
  rw [← Category.assoc, ℓFE.coev_app_π] at h
  let unitMap :=
    (CategoryTheory.MonoidalCategory.DayConvolution.unit F E).app
      (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star)
  let targetMap := τ.app
    (Opposite.op (WithInitial.of j) ⊗ Opposite.op WithInitial.star)
  have hcurry := MonoidalClosed.curry_natural_right unitMap targetMap
  have hcurryApp := ConcreteCategory.congr_hom hcurry
    (emptyAugmentationStarPoint K)
  change ConcreteCategory.hom
    (MonoidalClosed.curry unitMap ≫
      (ihom ((F, E).1.obj
        (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star).1)).map
          targetMap)
      (emptyAugmentationStarPoint K) = _ at h
  rw [← hcurryApp] at h
  letI : Unique (E.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal K)
  have hp : emptyAugmentationStarPoint K =
      (default : E.obj (Opposite.op WithInitial.star)) := Subsingleton.elim _ _
  rw [hp] at h
  change (simplicialJoinLeftInclusion X K).app (Opposite.op j) ≫
      (forgetAugmentation.{u}.map τ).app (Opposite.op j) =
    (dayInternalHomStarOfMap (emptyAugmentation.map a)).1
      (Opposite.op (WithInitial.of j)) at h
  have hx := ConcreteCategory.congr_hom h x
  exact hx.trans (dayInternalHomStarOfMap_emptyAugmentation_apply a j x)

/-- The reconstructed cone has the prescribed left-factor restriction. -/
theorem overSliceSimplexJoinMap_left
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        overSliceSimplexJoinMap z =
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm y) := by
  unfold overSliceSimplexJoinMap
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let E := emptyAugmentation.{u}.obj (Δ[n] : SSet.{u})
  let G := emptyAugmentation.{u}.obj Q.op
  let a := SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm y)
  let φ := (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u})
    (emptyAugmentation.map a)) (overSliceSimplexUnderMap z)
  exact simplicialJoinLeftInclusion_forgetAugmentation_of_star φ.1 a φ.2

/-- The opposite zero vertex of the reconstructed cone is its fixed base. -/
theorem overSliceSimplexCoherentSimplex_op_zero
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    Q.op.map
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) 0).op
        (SSet.opObjEquiv.symm (overSliceSimplexCoherentSimplex z)) =
      SSet.opObjEquiv.symm y := by
  unfold overSliceSimplexCoherentSimplex
  change Q.op.map
      (SimplexCategory.const (SimplexCategory.mk 0)
        (SimplexCategory.mk (n + 1)) 0).op
      (SSet.yonedaEquiv
        ((rightConeUnderStdSimplexIso n).inv ≫
          overSliceSimplexJoinMap z)) = _
  let v0 := SimplexCategory.const (SimplexCategory.mk 0)
    (SimplexCategory.mk (n + 1)) 0
  let b := (rightConeUnderStdSimplexIso n).inv ≫ overSliceSimplexJoinMap z
  have hnat := SSet.yonedaEquiv_symm_naturality_left v0 (SSet.yonedaEquiv b)
  rw [Equiv.symm_apply_apply] at hnat
  have hmap := congrArg SSet.yonedaEquiv hnat
  rw [Equiv.apply_symm_apply] at hmap
  change Q.op.map v0.op (SSet.yonedaEquiv b) = _
  rw [← hmap]
  have hvertex := simplicialJoinLeftInclusion_rightConeUnderStdSimplexIso n
  have hpre :
      SSet.stdSimplex.map
          (SimplexCategory.const (SimplexCategory.mk 0)
            (SimplexCategory.mk (n + 1)) 0) ≫
        (rightConeUnderStdSimplexIso n).inv =
      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) := by
    have h := congrArg
      (fun k ↦ k ≫ (rightConeUnderStdSimplexIso n).inv) hvertex.symm
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  dsimp only [b, v0]
  rw [← Category.assoc, hpre, overSliceSimplexJoinMap_left]
  exact Equiv.apply_symm_apply _ _

/-- The final vertex of the normalized coherent simplex is the prescribed over-slice vertex. -/
theorem overSliceSimplexCoherentSimplex_final_vertex
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    Q.map
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) (Fin.last (n + 1))).op
        (overSliceSimplexCoherentSimplex z) = y := by
  let v0 := SimplexCategory.const (SimplexCategory.mk 0)
    (SimplexCategory.mk (n + 1)) 0
  have h := overSliceSimplexCoherentSimplex_op_zero z
  change Q.op.map v0.op
      (SSet.opObjEquiv.symm (overSliceSimplexCoherentSimplex z)) =
    SSet.opObjEquiv.symm y at h
  rw [SSet.op_map] at h
  have h' := congrArg SSet.opObjEquiv h
  simp only [Equiv.apply_symm_apply] at h'
  have hrev : SimplexCategory.rev.map v0 =
      SimplexCategory.const (SimplexCategory.mk 0)
        (SimplexCategory.mk (n + 1)) (Fin.last (n + 1)) := by
    apply SimplexCategory.Hom.ext
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  change Q.map (SimplexCategory.rev.map v0).op
      (overSliceSimplexCoherentSimplex z) = y at h'
  rw [hrev] at h'
  exact h'

/-- The reconstructed cone restricts on its right factor to the over-slice projection. -/
theorem overSliceSimplexJoinMap_right
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        overSliceSimplexJoinMap z =
      overSliceSimplexUnderMap z ≫
        underSliceProjection Q.op (SSet.opObjEquiv.symm y) := by
  unfold overSliceSimplexJoinMap
  exact (underSliceProjection_comp_eq_fixedBaseCone
    Q.op (SSet.opObjEquiv.symm y) (Δ[n] : SSet.{u})
      (overSliceSimplexUnderMap z)).symm

/-- Deleting the opposite zero vertex gives the underlying under-slice projection simplex. -/
theorem overSliceSimplexCoherentSimplex_op_initial_face
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    Q.op.map (SimplexCategory.δ (0 : Fin (n + 2))).op
        (SSet.opObjEquiv.symm (overSliceSimplexCoherentSimplex z)) =
      (underSliceProjection Q.op (SSet.opObjEquiv.symm y)).app
        (op (SimplexCategory.mk n)) (SSet.opObjEquiv z) := by
  unfold overSliceSimplexCoherentSimplex
  change Q.op.map (SimplexCategory.δ (0 : Fin (n + 2))).op
      (SSet.yonedaEquiv
        ((rightConeUnderStdSimplexIso n).inv ≫
          overSliceSimplexJoinMap z)) = _
  let d0 := SimplexCategory.δ (0 : Fin (n + 2))
  let b := (rightConeUnderStdSimplexIso n).inv ≫ overSliceSimplexJoinMap z
  have hnat := SSet.yonedaEquiv_symm_naturality_left d0 (SSet.yonedaEquiv b)
  rw [Equiv.symm_apply_apply] at hnat
  have hmap := congrArg SSet.yonedaEquiv hnat
  rw [Equiv.apply_symm_apply] at hmap
  change Q.op.map d0.op (SSet.yonedaEquiv b) = _
  rw [← hmap]
  have hvertex := simplicialJoinRightInclusion_rightConeUnderStdSimplexIso n
  have hpre :
      SSet.stdSimplex.map d0 ≫ (rightConeUnderStdSimplexIso n).inv =
        simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) := by
    have h := congrArg
      (fun k ↦ k ≫ (rightConeUnderStdSimplexIso n).inv) hvertex.symm
    simpa only [d0, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  dsimp only [b]
  rw [← Category.assoc, hpre, overSliceSimplexJoinMap_right]
  rw [SSet.yonedaEquiv_comp]
  unfold overSliceSimplexUnderMap
  rw [Equiv.apply_symm_apply]

/-- Deleting the final vertex of the normalized simplex gives the over-slice projection. -/
theorem overSliceSimplexCoherentSimplex_initial_face
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ}
    (z : (overSlice Q y).obj (op (SimplexCategory.mk n))) :
    Q.map (SimplexCategory.δ (Fin.last (n + 1))).op
        (overSliceSimplexCoherentSimplex z) =
      (overSliceProjection Q y).app (op (SimplexCategory.mk n)) z := by
  have h := overSliceSimplexCoherentSimplex_op_initial_face z
  rw [SSet.op_map] at h
  have h' := congrArg SSet.opObjEquiv h
  simp only [Equiv.apply_symm_apply] at h'
  have hδ :
      SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2))) =
        SimplexCategory.δ (Fin.last (n + 1)) := by
    calc
      _ = SimplexCategory.δ (Fin.rev (0 : Fin (n + 2))) :=
        SimplexCategory.rev_map_δ (0 : Fin (n + 2))
      _ = _ := by
        congr
  change Q.map
      (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2)))).op
      (overSliceSimplexCoherentSimplex z) =
    SSet.opObjEquiv
      ((underSliceProjection Q.op (SSet.opObjEquiv.symm y)).app
        (op (SimplexCategory.mk n)) (SSet.opObjEquiv z)) at h'
  rw [hδ] at h'
  unfold overSliceProjection
  change Q.map (SimplexCategory.δ (Fin.last (n + 1))).op
      (overSliceSimplexCoherentSimplex z) =
    SSet.opObjEquiv
      ((underSliceProjection Q.op (SSet.opObjEquiv.symm y)).app
        (op (SimplexCategory.mk n)) (SSet.opObjEquiv z))
  exact h'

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

/-- Normalize the over-slice component of a right mapping-space simplex. -/
noncomputable def rightMappingSpaceCoherentSimplex
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).obj
      (op (SimplexCategory.mk (n + 1))) :=
  overSliceSimplexCoherentSimplex
    ((rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).app _ z)

/-- The last object of a normalized right mapping-space simplex is its prescribed target. -/
theorem rightMappingSpaceCoherentSimplex_last
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (rightMappingSpaceCoherentSimplex C z).obj (extractionLast n) = Y := by
  let z' := (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app _ z
  have h := overSliceSimplexCoherentSimplex_final_vertex z'
  have hobj := congrArg
    (fun s ↦ s.obj
      (CategoryTheory.SimplicialThickening.mk (ULift.up 0))) h
  exact hobj

/-- Deleting the final vertex of a normalized right mapping-space simplex gives the
constant source simplex selected by the pullback condition. -/
theorem rightMappingSpaceCoherentSimplex_initial_face
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op
        (rightMappingSpaceCoherentSimplex C z) =
      (endpointVertex (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X)).app (op (SimplexCategory.mk n))
          ((rightMappingSpaceToPoint (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
              (op (SimplexCategory.mk n)) z) := by
  let Q := CategoryTheory.SimplicialNerve C
  let x := coherentNerveVertex C X
  let y := coherentNerveVertex C Y
  let z' := (rightMappingSpaceToOverSlice Q x y).app _ z
  have hface := overSliceSimplexCoherentSimplex_initial_face z'
  have hcondMap := rightMappingSpace_condition Q x y
  have hcondApp := NatTrans.congr_app hcondMap (op (SimplexCategory.mk n))
  have hcond := ConcreteCategory.congr_hom hcondApp z
  exact hface.trans hcond

/-- The first object of a normalized right mapping-space simplex is its prescribed source. -/
theorem rightMappingSpaceCoherentSimplex_first
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (rightMappingSpaceCoherentSimplex C z).obj (extractionFirst n) = X := by
  have h := rightMappingSpaceCoherentSimplex_initial_face C z
  have hobj := congrArg
    (fun s ↦ s.obj
      (CategoryTheory.SimplicialThickening.mk (ULift.up 0))) h
  exact hobj

/-- Normalizing a coherent right-cone comparison recovers its coherent cone simplex. -/
theorem rightMappingSpaceCoherentSimplex_forward
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    rightMappingSpaceCoherentSimplex C
        ((coherentArrowRightMappingSpaceMap C).app _ h) =
      coherentArrowRightConeSimplex C h := by
  unfold rightMappingSpaceCoherentSimplex
  have hmap := coherentArrowRightMappingSpaceMap_fst
    (C := C) (X := X) (Y := Y)
  have happ := NatTrans.congr_app hmap (op (SimplexCategory.mk n))
  have hz := ConcreteCategory.congr_hom happ h
  change (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).app _
        ((coherentArrowRightMappingSpaceMap C).app _ h) =
      (coherentArrowRightConeOverSliceMap C).app _ h at hz
  rw [hz]
  exact overSliceSimplexCoherentSimplex_forward C h

/-- Normalization of right mapping-space simplices is natural in the simplicial degree. -/
theorem rightMappingSpaceCoherentSimplex_map
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightMappingSpaceCoherentSimplex C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) =
      (CategoryTheory.SimplicialNerve C).map (finalAdjoinHom f).op
        (rightMappingSpaceCoherentSimplex C z) := by
  unfold rightMappingSpaceCoherentSimplex
  let p := rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)
  have hp := p.naturality_apply f.op z
  change overSliceSimplexCoherentSimplex (p.app _
      ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)) = _
  rw [hp]
  exact overSliceSimplexCoherentSimplex_map f (p.app _ z)

private lemma rightMappingExtraction_eqToHom_app_heq
    {A B : SSet.{u}} (e : A = B) (U : SimplexCategoryᵒᵖ) (x : A.obj U) :
    HEq ((eqToHom e).app U x) x := by
  cases e
  rfl

/-- Extract the canonical first-to-last path from a right mapping-space simplex. -/
noncomputable def rightMappingSpaceRawCoherentExtraction
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)) :=
  (eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
    (rightMappingSpaceCoherentSimplex_first C z)
    (rightMappingSpaceCoherentSimplex_last C z))).app _
      (((rightMappingSpaceCoherentSimplex C z).map
        (extractionFirst n) (extractionLast n)).app _
          (extractionPathSimplex n))

/-- Dimensionwise path extraction is a strict left inverse to the right mapping comparison. -/
theorem rightMappingSpaceRawCoherentExtraction_forward
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    rightMappingSpaceRawCoherentExtraction C
        ((coherentArrowRightMappingSpaceMap C).app _ h) = h := by
  let z := (coherentArrowRightMappingSpaceMap C).app
    (op (SimplexCategory.mk n)) h
  change rightMappingSpaceRawCoherentExtraction C z = h
  unfold rightMappingSpaceRawCoherentExtraction
  apply eq_of_heq
  refine HEq.trans (rightMappingExtraction_eqToHom_app_heq _ _ _) ?_
  rw [rightMappingSpaceCoherentSimplex_forward]
  exact rightConeExtraction_heq C h

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
