/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionReconstruction

/-! # Right-resolution reconstruction of right mapping simplices

The coherent simplex reconstructed from a map out of the right resolution has the required
constant source face and fixed target vertex.  It therefore determines a simplex of the right
mapping space.  Evaluating that simplex on the resolution recovers the original map exactly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory Simplicial

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

@[simp]
theorem rightResolutionCoherentSimplex_obj
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) :
    (rightResolutionCoherentSimplex C q).obj i =
      rightResolutionCoherentObject C X Y i := rfl

@[simp]
theorem rightResolutionCoherentSimplex_map
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n)) :
    (rightResolutionCoherentSimplex C q).map i j =
      rightResolutionCoherentMap C q i j := rfl

theorem rightResolutionCoherentSimplex_initial_face_eq
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op
        (rightResolutionCoherentSimplex C q) =
      (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op
        (coherentArrowRightConeSimplex C h) := by
  let G := CategoryTheory.SimplicialThickening.functor
    (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap
  change G.comp (E := C) SSet (rightResolutionCoherentSimplex C q) =
    G.comp (E := C) SSet (coherentArrowRightConeSimplex C h)
  refine CategoryTheory.EnrichedFunctor.ext SSet (fun i => rfl) ?_
  intro i j
  have hi : intervalValue (rightConeIntervalSimplex.{u} n) (G.obj i).as = 0 := by
    change finalStepOrderHom n
      ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i.as.down) = 0
    simp [finalStepOrderHom, SimplexCategory.δ]
    omega
  have hj : intervalValue (rightConeIntervalSimplex.{u} n) (G.obj j).as = 0 := by
    change finalStepOrderHom n
      ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom j.as.down) = 0
    simp [finalStepOrderHom, SimplexCategory.δ]
    omega
  change CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap i j) ≫
      rightResolutionCoherentMap C q (G.obj i) (G.obj j) =
    CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap i j) ≫
      coherentArrowMap C
        ((X ⟶[SSet] Y).map (rightConeProjection n).op h)
        (rightConeIntervalSimplex n) (G.obj i) (G.obj j)
  rw [rightResolutionCoherentMap_left_left C q (G.obj i) (G.obj j) hi hj]
  rw [coherentArrowMap_left_left C _ _ (G.obj i) (G.obj j) hi hj]

theorem rightResolutionCoherentSimplex_initial_face
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op
        (rightResolutionCoherentSimplex C q) =
      (SSet.const (X := (Δ[0] : SSet.{u}))
        (coherentNerveVertex C X)).app
        (op (SimplexCategory.mk n)) (zeroSimplex n) :=
  (rightResolutionCoherentSimplex_initial_face_eq C q h).trans
    (coherentArrowRightConeSimplex_initial_face C h)

theorem rightResolutionCoherentSimplex_final_vertex_eq
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) (Fin.last (n + 1))).op
        (rightResolutionCoherentSimplex C q) =
      (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) (Fin.last (n + 1))).op
        (coherentArrowRightConeSimplex C h) := by
  let f := SimplexCategory.const (SimplexCategory.mk 0)
    (SimplexCategory.mk (n + 1)) (Fin.last (n + 1))
  let G := CategoryTheory.SimplicialThickening.functor f.toOrderHom.uliftMap
  change G.comp (E := C) SSet (rightResolutionCoherentSimplex C q) =
    G.comp (E := C) SSet (coherentArrowRightConeSimplex C h)
  refine CategoryTheory.EnrichedFunctor.ext SSet (fun i => rfl) ?_
  intro i j
  have hi : intervalValue (rightConeIntervalSimplex.{u} n) (G.obj i).as ≠ 0 := by
    change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
    simp [finalStepOrderHom]
  have hj : intervalValue (rightConeIntervalSimplex.{u} n) (G.obj j).as ≠ 0 := by
    change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
    simp [finalStepOrderHom]
  change CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          f.toOrderHom.uliftMap i j) ≫
      rightResolutionCoherentMap C q (G.obj i) (G.obj j) =
    CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          f.toOrderHom.uliftMap i j) ≫
      coherentArrowMap C
        ((X ⟶[SSet] Y).map (rightConeProjection n).op h)
        (rightConeIntervalSimplex n) (G.obj i) (G.obj j)
  rw [rightResolutionCoherentMap_right_right C q (G.obj i) (G.obj j) hi hj]
  rw [coherentArrowMap_right_right C _ _ (G.obj i) (G.obj j) hi hj]

theorem rightResolutionCoherentSimplex_final_vertex
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) (Fin.last (n + 1))).op
        (rightResolutionCoherentSimplex C q) =
      coherentNerveVertex C Y :=
  (rightResolutionCoherentSimplex_final_vertex_eq C q h).trans
    (coherentArrowRightConeSimplex_final_vertex C h)

/-- The Hom simplex read from the canonical section of the resolution. -/
def rightResolutionSectionHomSimplex
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)) :=
  SSet.yonedaEquiv (rightResolutionSection.{u} n ≫ q)

/-- The reconstructed coherent simplex as a fixed-base cone in the opposite coherent nerve. -/
def rightResolutionUnderSliceJoinMap
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      (CategoryTheory.SimplicialNerve C).op :=
  (rightConeUnderStdSimplexIso n).hom ≫
    SSet.yonedaEquiv.symm
      (SSet.opObjEquiv.symm (rightResolutionCoherentSimplex C q))

theorem rightResolutionUnderSliceJoinMap_left
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        rightResolutionUnderSliceJoinMap C q =
      SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y) := by
  unfold rightResolutionUnderSliceJoinMap
  rw [← Category.assoc,
    simplicialJoinLeftInclusion_rightConeUnderStdSimplexIso]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm,
    Equiv.apply_symm_apply]
  rw [SSet.op_map]
  have hconst :
      SimplexCategory.rev.map
          ((SimplexCategory.const (SimplexCategory.mk 0)
            (SimplexCategory.mk (n + 1)) 0).op.unop) =
        SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) (Fin.last (n + 1)) := by
    apply SimplexCategory.Hom.ext
    ext i
    rfl
  rw [hconst]
  exact congrArg SSet.opObjEquiv.symm
    (rightResolutionCoherentSimplex_final_vertex C q
      (rightResolutionSectionHomSimplex C q))

/-- The reconstructed degreewise map to the opposite under-slice. -/
def rightResolutionUnderSliceMap
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (Δ[n] : SSet.{u}) ⟶
      underSlice (CategoryTheory.SimplicialNerve C).op
        (coherentNerveOppositeVertex C Y) := by
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj
    (CategoryTheory.SimplicialNerve C).op
  let a := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let φ := fixedBaseDayConvolutionMapOfJoin
    (rightResolutionUnderSliceJoinMap C q)
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
    (rightResolutionUnderSliceJoinMap_left C q)
  exact (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a).symm φ

theorem rightResolutionUnderSliceMap_cone
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    rightResolutionUnderSliceMap C q ≫
        underSliceProjection (CategoryTheory.SimplicialNerve C).op
          (coherentNerveOppositeVertex C Y) =
      simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        rightResolutionUnderSliceJoinMap C q := by
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj
    (CategoryTheory.SimplicialNerve C).op
  let a := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let φ := fixedBaseDayConvolutionMapOfJoin
    (rightResolutionUnderSliceJoinMap C q)
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
    (rightResolutionUnderSliceJoinMap_left C q)
  rw [underSliceProjection_comp_eq_fixedBaseCone]
  dsimp only [rightResolutionUnderSliceMap]
  rw [Equiv.apply_symm_apply]
  dsimp only [φ, fixedBaseDayConvolutionMapOfJoin]
  change simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
      forgetAugmentation.map
        (augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})
          (CategoryTheory.SimplicialNerve C).op
          (rightResolutionUnderSliceJoinMap C q)) = _
  rw [forgetAugmentation_augmentedJoinMapOfUnderlying]

/-- The over-slice simplex reconstructed from a resolution map. -/
def rightResolutionOverSliceSimplex
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (overSlice (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C Y)).obj (op (SimplexCategory.mk n)) :=
  SSet.opObjEquiv.symm
    (SSet.yonedaEquiv (rightResolutionUnderSliceMap C q))

theorem rightResolutionOverSliceProjection_apply
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (overSliceProjection (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n))
        (rightResolutionOverSliceSimplex C q) =
      (SSet.const (X := (Δ[0] : SSet.{u}))
        (coherentNerveVertex C X)).app
        (op (SimplexCategory.mk n)) (zeroSimplex n) := by
  unfold overSliceProjection rightResolutionOverSliceSimplex
  change (ConcreteCategory.hom
      (((SSet.opFunctorCompOpFunctorIso.app
        (CategoryTheory.SimplicialNerve C)).hom.app
          (op (SimplexCategory.mk n)))))
      (SSet.opObjEquiv.symm
        ((ConcreteCategory.hom
          ((underSliceProjection (CategoryTheory.SimplicialNerve C).op
            (coherentNerveOppositeVertex C Y)).app
              (op (SimplexCategory.mk n))))
          (SSet.yonedaEquiv
            (rightResolutionUnderSliceMap C q)))) = _
  have hc := congrArg (fun k ↦
      k.app (op (SimplexCategory.mk n)) (identitySimplex n))
    (rightResolutionUnderSliceMap_cone C q)
  change (ConcreteCategory.hom
      ((underSliceProjection (CategoryTheory.SimplicialNerve C).op
        (coherentNerveOppositeVertex C Y)).app
        (op (SimplexCategory.mk n))))
      (SSet.yonedaEquiv
        (rightResolutionUnderSliceMap C q)) =
      (ConcreteCategory.hom
        ((simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
          rightResolutionUnderSliceJoinMap C q).app
          (op (SimplexCategory.mk n))) (identitySimplex n)) at hc
  rw [hc]
  unfold rightResolutionUnderSliceJoinMap
  rw [← Category.assoc,
    simplicialJoinRightInclusion_rightConeUnderStdSimplexIso]
  rw [SSet.yonedaEquiv_symm_naturality_left]
  have hid : identitySimplex n =
      SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) := rfl
  rw [hid, SSet.yonedaEquiv_symm_app_id]
  rw [SSet.op_map]
  have hδ :
      SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2))) =
        SimplexCategory.δ (Fin.last (n + 1)) := by
    simpa using (SimplexCategory.rev_map_δ (n := n)
      (0 : Fin (n + 2)))
  change ((CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2)))).op
      (rightResolutionCoherentSimplex C q)) = _
  rw [hδ]
  exact rightResolutionCoherentSimplex_initial_face C q
    (rightResolutionSectionHomSimplex C q)

/-- The represented over-slice map of a reconstructed resolution simplex. -/
def rightResolutionOverSliceMap
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (Δ[n] : SSet.{u}) ⟶
      overSlice (CategoryTheory.SimplicialNerve C) (coherentNerveVertex C Y) :=
  SSet.yonedaEquiv.symm (rightResolutionOverSliceSimplex C q)

/-- The unique represented map from `Δ[n]` to the point. -/
def rightResolutionPointMap (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (zeroSimplex n)

theorem rightResolutionMappingPullback_condition
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    rightResolutionOverSliceMap C q ≫
        overSliceProjection (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C Y) =
      rightResolutionPointMap.{u} n ≫
        endpointVertex (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  unfold rightResolutionOverSliceMap rightResolutionPointMap
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact rightResolutionOverSliceProjection_apply C q

/-- The map from the standard simplex into the right mapping-space pullback reconstructed from
one map out of the right resolution. -/
def rightResolutionRightMappingMap
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (Δ[n] : SSet.{u}) ⟶
      rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y) :=
  pullback.lift (rightResolutionOverSliceMap C q)
    (rightResolutionPointMap n) (rightResolutionMappingPullback_condition C q)

/-- The right mapping-space simplex reconstructed from a map out of the right resolution. -/
def rightResolutionRightMappingSimplex
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)) :=
  SSet.yonedaEquiv (rightResolutionRightMappingMap C q)

theorem rightResolutionOverSliceSimplex_under_forward
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    overSliceSimplexUnderMap (rightResolutionOverSliceSimplex C q) =
      rightResolutionUnderSliceMap C q := by
  unfold overSliceSimplexUnderMap rightResolutionOverSliceSimplex
  change SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (rightResolutionUnderSliceMap C q)) = _
  exact Equiv.symm_apply_apply _ _

theorem rightResolutionOverSliceSimplex_join_forward
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    overSliceSimplexJoinMap (rightResolutionOverSliceSimplex C q) =
      rightResolutionUnderSliceJoinMap C q := by
  unfold overSliceSimplexJoinMap
  rw [rightResolutionOverSliceSimplex_under_forward C q]
  unfold rightResolutionUnderSliceMap
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op
  let a := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let φ := fixedBaseDayConvolutionMapOfJoin
    (rightResolutionUnderSliceJoinMap C q)
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
    (rightResolutionUnderSliceJoinMap_left C q)
  change forgetAugmentation.map
      (((relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a)
        ((relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a).symm φ)).1) = _
  rw [Equiv.apply_symm_apply]
  exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _

theorem rightResolutionOverSliceSimplex_coherent_forward
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    overSliceSimplexCoherentSimplex (rightResolutionOverSliceSimplex C q) =
      rightResolutionCoherentSimplex C q := by
  unfold overSliceSimplexCoherentSimplex
  rw [rightResolutionOverSliceSimplex_join_forward C q]
  unfold rightResolutionUnderSliceJoinMap
  rw [Iso.inv_hom_id_assoc]
  rw [Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

theorem rightResolutionRightMappingSimplex_overSlice
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
        (op (SimplexCategory.mk n)) (rightResolutionRightMappingSimplex C q) =
      rightResolutionOverSliceSimplex C q := by
  unfold rightResolutionRightMappingSimplex
  rw [← SSet.yonedaEquiv_comp]
  unfold rightResolutionRightMappingMap rightMappingSpaceToOverSlice
  rw [pullback.lift_fst]
  exact Equiv.apply_symm_apply _ _

theorem rightResolutionRightMappingSimplex_coherent_forward
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    rightMappingSpaceCoherentSimplex C (rightResolutionRightMappingSimplex C q) =
      rightResolutionCoherentSimplex C q := by
  unfold rightMappingSpaceCoherentSimplex
  rw [rightResolutionRightMappingSimplex_overSlice C q]
  exact rightResolutionOverSliceSimplex_coherent_forward C q

@[simp]
theorem rightResolutionCanonicalPrefix_zero (n : ℕ) :
    rightResolutionCanonicalPrefix.{u} n 0 = 𝟙 (extractionFirst.{u} n) := by
  apply CategoryTheory.SimplicialThickening.Path.ext
  ext y
  constructor
  · intro hy
    change y ∈ Set.Icc (extractionFirst.{u} n).as
      (rightResolutionSourceVertex.{u} n 0).as at hy
    have hzero : rightResolutionSourceVertex.{u} n 0 = extractionFirst.{u} n := rfl
    rw [hzero] at hy
    have h := le_antisymm hy.2 hy.1
    simpa [CategoryTheory.SimplicialThickening.id_I] using h
  · intro hy
    change y ∈ ({(extractionFirst.{u} n).as} : Set _) at hy
    have hy' : y = (extractionFirst.{u} n).as := by simpa using hy
    subst y
    exact ⟨le_rfl, le_rfl⟩

@[simp]
theorem prependFixedPathMap_zero (n : ℕ) :
    prependFixedPathMap (rightResolutionCanonicalPrefix.{u} n 0) =
      𝟙 (rightResolutionFull.{u} n) := by
  ext U x a v
  change v ∈ (rightResolutionCanonicalPrefix.{u} n 0).I ∪ (x.obj a).I ↔
    v ∈ (x.obj a).I
  rw [rightResolutionCanonicalPrefix_zero]
  simp only [CategoryTheory.SimplicialThickening.id_I, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | hv)
    · exact (x.obj a).left
    · exact hv
  · exact Or.inr

@[simp]
theorem rightResolutionSourceToLastEvaluation_zero
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    rightResolutionSourceToLastEvaluation C q 0 =
      rightResolutionFullEvaluation C q := by
  unfold rightResolutionSourceToLastEvaluation
  have h := congrArg (fun r => r ≫ rightResolutionFullEvaluation C q)
    (prependFixedPathMap_zero.{u} n)
  exact h.trans (Category.id_comp _)

theorem rightResolutionCoherentSimplex_source_object
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (k : Fin (n + 1)) :
    (rightResolutionCoherentSimplex C q).obj (rightResolutionSourceVertex n k) = X := by
  change coherentArrowObject C X Y (rightConeIntervalSimplex n)
    (rightResolutionSourceVertex n k) = X
  exact coherentArrowObject_eq_left C X Y _ _
    (rightResolutionSourceVertex_interval_zero n k)

theorem rightResolutionCoherentSimplex_first_object
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (rightResolutionCoherentSimplex C q).obj (extractionFirst n) = X := by
  change coherentArrowObject C X Y (rightConeIntervalSimplex n)
    (extractionFirst n) = X
  exact coherentArrowObject_eq_left C X Y _ (extractionFirst.{u} n) rfl

theorem rightResolutionCoherentSimplex_last_object
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (rightResolutionCoherentSimplex C q).obj (extractionLast n) = Y := by
  change coherentArrowObject C X Y (rightConeIntervalSimplex n)
    (extractionLast n) = Y
  apply coherentArrowObject_eq_right C X Y
  change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
  simp [finalStepOrderHom]

theorem rightResolutionCoherentSimplex_suffix_evaluation
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (k : Fin (n + 1)) :
    (rightResolutionCoherentSimplex C q).map
        (rightResolutionSourceVertex n k) (extractionLast n) ≫
      eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (rightResolutionCoherentSimplex_source_object C q k)
        (rightResolutionCoherentSimplex_last_object C q)) =
      rightResolutionSourceToLastEvaluation C q k := by
  let hi := rightResolutionSourceVertex_interval_zero n k
  let hj : intervalValue (rightConeIntervalSimplex.{u} n)
      (extractionLast.{u} n).as ≠ 0 := by
    change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
    simp [finalStepOrderHom]
  rw [rightResolutionCoherentSimplex_map]
  rw [rightResolutionCoherentMap_left_right C q _ _ hi hj]
  rw [rightResolutionCoherentLeftRightMap_exact C q k hi hj]
  simp

theorem rightResolutionCoherentSimplex_full_evaluation
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    (rightResolutionCoherentSimplex C q).map
        (extractionFirst n) (extractionLast n) ≫
      eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (rightResolutionCoherentSimplex_first_object C q)
        (rightResolutionCoherentSimplex_last_object C q)) =
      rightResolutionFullEvaluation C q := by
  have hsource := rightResolutionCoherentSimplex_suffix_evaluation C q (0 : Fin (n + 1))
  change (rightResolutionCoherentSimplex C q).map
      (extractionFirst n) (extractionLast n) ≫ eqToHom _ = _
  rw [rightResolutionSourceToLastEvaluation_zero] at hsource
  convert hsource using 1 <;> rfl

/-- The full-path component reconstructed from a resolution map is its original full evaluation. -/
theorem rightResolutionRightMappingSimplex_full_map
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    rightMappingSpaceResolutionFullMap C
        (rightResolutionRightMappingSimplex C q) =
      rightResolutionFullEvaluation C q := by
  let z := rightResolutionRightMappingSimplex C q
  let sigma := rightMappingSpaceCoherentSimplex C z
  let rho := rightResolutionCoherentSimplex C q
  let eSigma := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightMappingSpaceCoherentSimplex_first C z)
    (rightMappingSpaceCoherentSimplex_last C z)
  let eRho := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightResolutionCoherentSimplex_first_object C q)
    (rightResolutionCoherentSimplex_last_object C q)
  have hsigma : sigma = rho := rightResolutionRightMappingSimplex_coherent_forward C q
  have hmap : HEq (sigma.map (extractionFirst n) (extractionLast n))
      (rho.map (extractionFirst n) (extractionLast n)) :=
    enrichedFunctor_map_heq_of_functor_eq hsigma _ _
  have htransportSigma : HEq
      (sigma.map (extractionFirst n) (extractionLast n) ≫ eqToHom eSigma)
      (sigma.map (extractionFirst n) (extractionLast n)) :=
    CategoryTheory.comp_eqToHom_heq _ _
  have htransportRho : HEq
      (rho.map (extractionFirst n) (extractionLast n))
      (rho.map (extractionFirst n) (extractionLast n) ≫ eqToHom eRho) :=
    (CategoryTheory.comp_eqToHom_heq _ _).symm
  unfold rightMappingSpaceResolutionFullMap
  exact eq_of_heq <| htransportSigma.trans <| hmap.trans <|
    htransportRho.trans <| heq_of_eq <|
      rightResolutionCoherentSimplex_full_evaluation C q

/-- The suffix component reconstructed from a resolution map is its original suffix evaluation. -/
theorem rightResolutionRightMappingSimplex_suffix_map
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y))
    (k : Fin (n + 1)) :
    rightMappingSpaceResolutionSuffixMap C
        (rightResolutionRightMappingSimplex C q) k =
      rightResolutionSuffixEvaluation C q k := by
  let z := rightResolutionRightMappingSimplex C q
  let sigma := rightMappingSpaceCoherentSimplex C z
  let rho := rightResolutionCoherentSimplex C q
  let eSigma := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightMappingSpaceCoherentSimplex_source_object C z k)
    (rightMappingSpaceCoherentSimplex_last C z)
  let eRho := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightResolutionCoherentSimplex_source_object C q k)
    (rightResolutionCoherentSimplex_last_object C q)
  have hsigma : sigma = rho := rightResolutionRightMappingSimplex_coherent_forward C q
  have hmap : HEq
      (sigma.map (rightResolutionSourceVertex n k) (extractionLast n))
      (rho.map (rightResolutionSourceVertex n k) (extractionLast n)) :=
    enrichedFunctor_map_heq_of_functor_eq hsigma _ _
  have htransportSigma : HEq
      (sigma.map (rightResolutionSourceVertex n k) (extractionLast n) ≫ eqToHom eSigma)
      (sigma.map (rightResolutionSourceVertex n k) (extractionLast n)) :=
    CategoryTheory.comp_eqToHom_heq _ _
  have htransportRho : HEq
      (rho.map (rightResolutionSourceVertex n k) (extractionLast n))
      (rho.map (rightResolutionSourceVertex n k) (extractionLast n) ≫ eqToHom eRho) :=
    (CategoryTheory.comp_eqToHom_heq _ _).symm
  unfold rightMappingSpaceResolutionSuffixMap
  exact eq_of_heq <| htransportSigma.trans <| hmap.trans <|
    htransportRho.trans <| heq_of_eq <|
      (rightResolutionCoherentSimplex_suffix_evaluation C q k).trans
        (rightResolutionPrependEvaluation_eq_suffixEvaluation C q k)

/-- Reconstructing a right mapping simplex from a resolution map and evaluating it again is
strictly the original resolution map. -/
theorem rightResolutionRightMappingSimplex_resolutionMap
    {n : ℕ} {X Y : C}
    (q : rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y)) :
    rightMappingSpaceResolutionMap C (rightResolutionRightMappingSimplex C q) = q := by
  apply pushout.hom_ext
  · rw [rightMappingSpaceResolutionMap_inl]
    exact rightResolutionRightMappingSimplex_full_map C q
  · rw [rightMappingSpaceResolutionMap_inr]
    apply Sigma.hom_ext
    intro k
    rw [Sigma.ι_desc]
    exact rightResolutionRightMappingSimplex_suffix_map C q k

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
