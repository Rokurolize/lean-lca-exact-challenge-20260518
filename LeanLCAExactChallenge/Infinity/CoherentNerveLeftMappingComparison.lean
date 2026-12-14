/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
import LeanLCAExactChallenge.Infinity.RightMappingSpaces

/-! # Coherent enriched-Hom cones

An enriched-Hom simplex determines a coherent left cone in the homotopy coherent nerve. The
cone point is the selected source object and the right factor is the constant target diagram.
These endpoint identities are the fixed-base input for comparing enriched Hom objects with
representable left mapping spaces.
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

/-- The interval simplex which is zero only at the initial vertex. -/
def initialStepOrderHom (n : ℕ) : Fin (n + 2) →o Fin 2 where
  toFun i := if i.val = 0 then 0 else 1
  monotone' := by
    intro a b hab
    by_cases hb : b.val = 0
    · have ha : a.val = 0 := by omega
      simp [ha, hb]
    · simp only [hb, ite_false]
      exact Fin.le_last _

/-- The coherent cone simplex associated to one enriched Hom simplex. -/
def coherentArrowLeftConeSimplex {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).obj
      (op (SimplexCategory.mk (n + 1))) :=
  coherentArrowSimplex C
    ((X ⟶[SSet] Y).map (SimplexCategory.σ (0 : Fin (n + 1))).op h)
    (SSet.stdSimplex.objMk (initialStepOrderHom n))

/-- The left cone on `Δ[n]`, normalized to the standard `(n+1)`-simplex. -/
def leftConeStdSimplexIso (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≅
      (Δ[n + 1] : SSet.{u}) :=
  simplicialJoinStdSimplexIsoNat 0 n ≪≫
    SSet.stdSimplex.mapIso
      (eqToIso (congrArg SimplexCategory.mk (by omega : 0 + n + 1 = n + 1)))

/-- The right-factor inclusion of the normalized left cone is the zeroth coface. -/
theorem simplicialJoinRightInclusion_leftConeStdSimplexIso (n : ℕ) :
    simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        (leftConeStdSimplexIso n).hom =
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) := by
  unfold leftConeStdSimplexIso
  rw [Iso.trans_hom, ← Category.assoc, rightCone_rightInclusion_stdSimplex]
  change SSet.stdSimplex.map (standardJoinRightOperator 0 n) ≫
      SSet.stdSimplex.map (eqToHom
        (congrArg SimplexCategory.mk (by omega : 0 + n + 1 = n + 1))) = _
  rw [← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  ext i
  simp [standardJoinRightOperator, SimplexCategory.δ]
  omega

/-- The cone point in the normalized left cone. -/
def leftConeVertex (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) :=
  simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})

@[reassoc]
theorem leftConeVertex_comp_leftConeStdSimplexIso (n : ℕ) :
    leftConeVertex n ≫ (leftConeStdSimplexIso n).hom =
      SSet.stdSimplex.map
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) 0) := by
  unfold leftConeVertex leftConeStdSimplexIso
  rw [Iso.trans_hom, ← Category.assoc,
    simplicialJoinLeftInclusion_stdSimplex]
  change SSet.stdSimplex.map (standardJoinLeftOperator 0 n) ≫
      SSet.stdSimplex.map (eqToHom
        (congrArg SimplexCategory.mk (by omega : 0 + n + 1 = n + 1))) = _
  rw [← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp [standardJoinLeftOperator]

/-- The coherent cone map associated to one enriched Hom simplex. -/
def coherentArrowLeftConeMap {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      CategoryTheory.SimplicialNerve C :=
  (leftConeStdSimplexIso n).hom ≫
    SSet.yonedaEquiv.symm (coherentArrowLeftConeSimplex C h)

/-- The right factor of the coherent cone is the constant target diagram. -/
theorem simplicialJoinRightInclusion_coherentArrowLeftConeMap {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        coherentArrowLeftConeMap C h =
      SSet.const (coherentNerveVertex C Y) := by
  unfold coherentArrowLeftConeMap
  rw [← Category.assoc, simplicialJoinRightInclusion_leftConeStdSimplexIso]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  change (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.δ (0 : Fin (n + 2))).op
      (coherentArrowLeftConeSimplex C h) =
    (SSet.const (coherentNerveVertex C Y)).app
      (op (SimplexCategory.mk n)) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  let h' := (X ⟶[SSet] Y).map
    (SimplexCategory.σ (0 : Fin (n + 1))).op h
  let s : (Δ[1] : SSet.{u}).obj (op (SimplexCategory.mk (n + 1))) :=
    SSet.stdSimplex.objMk (initialStepOrderHom n)
  let hs : ((X ⟶[SSet] Y) ⊗ (Δ[1] : SSet.{u})).obj
      (op (SimplexCategory.mk (n + 1))) := (h', s)
  have hn := (coherentArrowCylinderMap C (X := X) (Y := Y)).naturality_apply
    (SimplexCategory.δ (0 : Fin (n + 2))).op hs
  change coherentArrowSimplex C
      ((X ⟶[SSet] Y).map (SimplexCategory.δ (0 : Fin (n + 2))).op h')
      ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin (n + 2))).op s) =
    (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.δ (0 : Fin (n + 2))).op
      (coherentArrowLeftConeSimplex C h) at hn
  rw [← hn]
  have hs : (Δ[1] : SSet.{u}).map
      (SimplexCategory.δ (0 : Fin (n + 2))).op s = intervalOneSimplex n := by
    apply SSet.stdSimplex.ext
    intro i
    change initialStepOrderHom n ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i) = 1
    simp [initialStepOrderHom, SimplexCategory.δ]
  rw [hs]
  exact (coherentArrowSimplex_intervalOne C _).symm


/-- The cone point of the coherent cone is the selected source object. -/
theorem leftConeVertex_coherentArrowLeftConeMap {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    leftConeVertex n ≫ coherentArrowLeftConeMap C h =
      SSet.yonedaEquiv.symm (coherentNerveVertex C X) := by
  unfold coherentArrowLeftConeMap
  rw [← Category.assoc, leftConeVertex_comp_leftConeStdSimplexIso]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, Equiv.apply_symm_apply]
  change (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.const (SimplexCategory.mk 0)
        (SimplexCategory.mk (n + 1)) 0).op
      (coherentArrowLeftConeSimplex C h) = coherentNerveVertex C X
  let h' := (X ⟶[SSet] Y).map
    (SimplexCategory.σ (0 : Fin (n + 1))).op h
  let s : (Δ[1] : SSet.{u}).obj (op (SimplexCategory.mk (n + 1))) :=
    SSet.stdSimplex.objMk (initialStepOrderHom n)
  let f := SimplexCategory.const (SimplexCategory.mk 0)
    (SimplexCategory.mk (n + 1)) 0
  let hs : ((X ⟶[SSet] Y) ⊗ (Δ[1] : SSet.{u})).obj
      (op (SimplexCategory.mk (n + 1))) := (h', s)
  have hn := (coherentArrowCylinderMap C (X := X) (Y := Y)).naturality_apply f.op hs
  change coherentArrowSimplex C ((X ⟶[SSet] Y).map f.op h')
      ((Δ[1] : SSet.{u}).map f.op s) =
    (CategoryTheory.SimplicialNerve C).map f.op
      (coherentArrowLeftConeSimplex C h) at hn
  rw [← hn]
  have hs0 : (Δ[1] : SSet.{u}).map f.op s = intervalZeroSimplex 0 := by
    apply SSet.stdSimplex.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  rw [hs0]
  have hz := (coherentArrowSimplex_intervalZero C
    ((X ⟶[SSet] Y).map f.op h')).symm
  have hc : (SSet.const (coherentNerveVertex C X)).app
      (op (SimplexCategory.mk 0)) (zeroSimplex 0) = coherentNerveVertex C X := by
    change SSet.yonedaEquiv (SSet.const (coherentNerveVertex C X)) =
      coherentNerveVertex C X
    exact SSet.yonedaEquiv_const _
  exact hz.trans hc

/-! ## All-dimensional left mapping-space comparison

For an initial-step left cone, the unique zero vertex is `0`, so the `lastZero`
coordinate is constant. Instead, the minimum nonzero vertex (`leftConeFirstOne`)
is antitone under path inclusion and composes compatibly with left and right
identities. Reversing this coordinate into `Fin (n + 1)` yields a covariant
simplicial comparison from `(X ⟶[SSet] Y).op` into
`leftMappingSpace (CategoryTheory.SimplicialNerve C) x y`, which is a
monomorphism in every dimension.
-/

/-- Extend an ordinal map by fixing the new initial vertex `0`. -/
def initialAdjoinOrderHom {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    Fin (m + 2) →o Fin (n + 2) where
  toFun i := Fin.cases 0 (fun j ↦ (f.toOrderHom j).succ) i
  monotone' := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      exact Fin.zero_le _
    | succ a =>
      cases b using Fin.cases with
      | zero =>
        exact (Fin.succ_ne_zero a (le_antisymm hab (Fin.zero_le _))).elim
      | succ b =>
        simp only [Fin.cases_succ, Fin.succ_le_succ_iff]
        exact f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)

/-- The corresponding morphism of the simplex category. -/
def initialAdjoinHom {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk (n + 1) :=
  SimplexCategory.mkHom (initialAdjoinOrderHom f)

theorem initialAdjoinOrderHom_eq_zero_iff {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (i : Fin (m + 2)) :
    initialAdjoinOrderHom f i = 0 ↔ i = 0 := by
  cases i using Fin.cases with
  | zero => simp [initialAdjoinOrderHom]
  | succ j => simp [initialAdjoinOrderHom, Fin.succ_ne_zero]

/-- The nonzero vertices contained in a thick path of a left cone. -/
def leftConeOneVertices {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (P : i ⟶ j) : Finset (CoherentOrdinal.{u} (n + 1)) := by
  classical
  exact Finset.univ.filter fun k ↦ k ∈ P.I ∧ k.down ≠ 0

theorem leftConeOneVertices_nonempty {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) (P : i ⟶ j) :
    (leftConeOneVertices P).Nonempty := by
  classical
  refine ⟨j.as, ?_⟩
  simp [leftConeOneVertices, P.right, hj]

/-- The first nonzero vertex of a thick path in a left cone. -/
def leftConeFirstOne {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) (P : i ⟶ j) : CoherentOrdinal.{u} (n + 1) :=
  (leftConeOneVertices P).min' (leftConeOneVertices_nonempty hj P)

theorem leftConeFirstOne_mem {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) (P : i ⟶ j) :
    leftConeFirstOne hj P ∈ P.I ∧ (leftConeFirstOne hj P).down ≠ 0 := by
  classical
  have h := Finset.min'_mem (leftConeOneVertices P)
    (leftConeOneVertices_nonempty hj P)
  simpa only [leftConeFirstOne, leftConeOneVertices, Finset.mem_filter,
    Finset.mem_univ, true_and] using h

theorem leftConeFirstOne_antitone {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) {P Q : i ⟶ j} (f : P ⟶ Q) :
    leftConeFirstOne hj Q ≤ leftConeFirstOne hj P := by
  classical
  apply Finset.min'_le
  simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨f.1.1.1 (leftConeFirstOne_mem hj P).1, (leftConeFirstOne_mem hj P).2⟩

theorem leftConeFirstOne_comp_of_middle_zero {n : ℕ}
    {i j k : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down = 0) (hk : k.as.down ≠ 0)
    (P : i ⟶ j) (Q : j ⟶ k) :
    leftConeFirstOne hk (P ≫ Q) = leftConeFirstOne hk Q := by
  classical
  apply le_antisymm
  · apply Finset.min'_le
    simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inr (leftConeFirstOne_mem hk Q).1, (leftConeFirstOne_mem hk Q).2⟩
  · apply Finset.le_min'
    intro l hl
    have hl' : l ∈ (P ≫ Q).I ∧ l.down ≠ 0 := by
      simpa only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ,
        true_and] using hl
    rcases hl'.1 with hlP | hlQ
    · have hle : l.down ≤ j.as.down := P.le_right l hlP
      rw [hj] at hle
      exact (hl'.2 (le_antisymm hle (Fin.zero_le _))).elim
    · exact Finset.min'_le (leftConeOneVertices Q) l (by
        simp [leftConeOneVertices, hlQ, hl'.2])

theorem leftConeFirstOne_comp_of_middle_right {n : ℕ}
    {i j k : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) (hk : k.as.down ≠ 0)
    (P : i ⟶ j) (Q : j ⟶ k) :
    leftConeFirstOne hk (P ≫ Q) = leftConeFirstOne hj P := by
  classical
  apply le_antisymm
  · apply Finset.min'_le
    simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inl (leftConeFirstOne_mem hj P).1, (leftConeFirstOne_mem hj P).2⟩
  · apply Finset.le_min'
    intro l hl
    have hl' : l ∈ (P ≫ Q).I ∧ l.down ≠ 0 := by
      simpa only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ,
        true_and] using hl
    rcases hl'.1 with hlP | hlQ
    · exact Finset.min'_le (leftConeOneVertices P) l (by
        simp [leftConeOneVertices, hlP, hl'.2])
    · exact (Finset.min'_le (leftConeOneVertices P) j.as (by
        simp [leftConeOneVertices, P.right, hj])).trans (Q.left_le l hlQ)

theorem leftConeFirstOne_map {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (m + 1))}
    (hj : j.as.down ≠ 0)
    (hj' : ((CategoryTheory.SimplicialThickening.functor
      (initialAdjoinHom f).toOrderHom.uliftMap).obj j).as.down ≠ 0)
    (P : i ⟶ j) :
    leftConeFirstOne hj'
        ((CategoryTheory.SimplicialThickening.functorMap
          (initialAdjoinHom f).toOrderHom.uliftMap i j).obj P) =
      (initialAdjoinHom f).toOrderHom.uliftMap (leftConeFirstOne hj P) := by
  classical
  let phi := (initialAdjoinHom f).toOrderHom.uliftMap
  let P' := (CategoryTheory.SimplicialThickening.functorMap phi i j).obj P
  change leftConeFirstOne hj' P' = phi (leftConeFirstOne hj P)
  apply le_antisymm
  · apply Finset.min'_le
    simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨leftConeFirstOne hj P, (leftConeFirstOne_mem hj P).1, rfl⟩, ?_⟩
    intro hzero
    exact (leftConeFirstOne_mem hj P).2
      ((initialAdjoinOrderHom_eq_zero_iff f (leftConeFirstOne hj P).down).mp hzero)
  · apply Finset.le_min'
    intro z hz
    have hz' : z ∈ P'.I ∧ z.down ≠ 0 := by
      simpa only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ,
        true_and] using hz
    rcases hz'.1 with ⟨l, hl, rfl⟩
    have hlne : l.down ≠ 0 := by
      intro h0
      apply hz'.2
      exact (initialAdjoinOrderHom_eq_zero_iff f l.down).mpr h0
    apply phi.monotone
    apply Finset.min'_le
    simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hl, hlne⟩

/-- The reversed coordinate in `Δ[n]` selected by the first nonzero vertex of a path. -/
def leftConeCoordinate {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) (P : i ⟶ j) : CoherentOrdinal.{u} n :=
  ULift.up (((leftConeFirstOne hj P).down.pred (leftConeFirstOne_mem hj P).2).rev)

theorem leftConeCoordinate_mono {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) {P Q : i ⟶ j} (f : P ⟶ Q) :
    leftConeCoordinate hj P ≤ leftConeCoordinate hj Q := by
  change ((leftConeFirstOne hj P).down.pred _).rev ≤
    ((leftConeFirstOne hj Q).down.pred _).rev
  rw [Fin.rev_le_rev]
  have hle : (leftConeFirstOne hj Q).down ≤ (leftConeFirstOne hj P).down :=
    leftConeFirstOne_antitone hj f
  exact (Fin.pred_le_pred_iff).mpr hle

/-- Functorially select the reversed first-nonzero coordinate along inclusions of paths. -/
def leftConeCoordinateFunctor {n : ℕ}
    (i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hj : j.as.down ≠ 0) : (i ⟶ j) ⥤ CoherentOrdinal.{u} n where
  obj P := leftConeCoordinate hj P
  map f := homOfLE (leftConeCoordinate_mono hj f)

/-- A thick path in a left cone maps to `Δ[n]` by its reversed first nonzero vertex. -/
def leftConeCoordinateSimplexMap {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) :
    CategoryTheory.nerve (i ⟶ j) ⟶ (Δ[n] : SSet.{u}) :=
  CategoryTheory.nerveMap (leftConeCoordinateFunctor i j hj) ≫
    (SSet.stdSimplex.isoNerve n).inv

@[simp]
theorem leftConeCoordinateSimplexMap_app_apply {n : ℕ}
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) (U : SimplexCategoryᵒᵖ)
    (x : (CategoryTheory.nerve (i ⟶ j)).obj U)
    (a : Fin (U.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv ((leftConeCoordinateSimplexMap hj).app U x)).toOrderHom a =
      (leftConeCoordinate hj (x.obj a)).down := by
  rfl

theorem leftConeCoordinateSimplexMap_comp_of_middle_zero {n : ℕ}
    {i j k : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down = 0) (hk : k.as.down ≠ 0) :
    CategoryTheory.eComp SSet i j k ≫ leftConeCoordinateSimplexMap hk =
      SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve (i ⟶ j)) (CategoryTheory.nerve (j ⟶ k)) ≫
        leftConeCoordinateSimplexMap hk := by
  apply (cancel_mono (SSet.stdSimplex.isoNerve n).hom).1
  simp only [leftConeCoordinateSimplexMap, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  ext U x a
  have h := leftConeFirstOne_comp_of_middle_zero hj hk (x.1.obj a) (x.2.obj a)
  change ((leftConeCoordinate hk (x.1.obj a ≫ x.2.obj a)).down).val =
    ((leftConeCoordinate hk (x.2.obj a)).down).val
  dsimp [leftConeCoordinate]
  simp only [h]

theorem leftConeCoordinateSimplexMap_comp_of_middle_right {n : ℕ}
    {i j k : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))}
    (hj : j.as.down ≠ 0) (hk : k.as.down ≠ 0) :
    CategoryTheory.eComp SSet i j k ≫ leftConeCoordinateSimplexMap hk =
      SemiCartesianMonoidalCategory.fst
          (CategoryTheory.nerve (i ⟶ j)) (CategoryTheory.nerve (j ⟶ k)) ≫
        leftConeCoordinateSimplexMap hj := by
  apply (cancel_mono (SSet.stdSimplex.isoNerve n).hom).1
  simp only [leftConeCoordinateSimplexMap, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  ext U x a
  have h := leftConeFirstOne_comp_of_middle_right hj hk (x.1.obj a) (x.2.obj a)
  change ((leftConeCoordinate hk (x.1.obj a ≫ x.2.obj a)).down).val =
    ((leftConeCoordinate hj (x.1.obj a)).down).val
  dsimp [leftConeCoordinate]
  simp only [h]

theorem leftConeCoordinateSimplexMap_map {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (m + 1))}
    (hj : j.as.down ≠ 0)
    (hj' : ((CategoryTheory.SimplicialThickening.functor
      (initialAdjoinHom f).toOrderHom.uliftMap).obj j).as.down ≠ 0) :
    CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (initialAdjoinHom f).toOrderHom.uliftMap i j) ≫
      leftConeCoordinateSimplexMap (n := n)
        (i := (CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj i)
        (j := (CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj j) hj' =
      leftConeCoordinateSimplexMap (n := m) hj ≫
        SSet.stdSimplex.map (SimplexCategory.rev.map f) := by
  ext U x
  apply SSet.stdSimplex.ext
  intro a
  change (leftConeCoordinate hj'
      ((CategoryTheory.SimplicialThickening.functorMap
        (initialAdjoinHom f).toOrderHom.uliftMap i j).obj (x.obj a))).down =
    (SimplexCategory.rev.map f).toOrderHom
      (leftConeCoordinate hj (x.obj a)).down
  dsimp [leftConeCoordinate]
  have hmap := leftConeFirstOne_map f hj hj' (x.obj a)
  have hne := (leftConeFirstOne_mem hj (x.obj a)).2
  set k : Fin (m + 1) := (leftConeFirstOne hj (x.obj a)).down.pred hne
  have hk : (leftConeFirstOne hj (x.obj a)).down = k.succ :=
    (Fin.succ_pred _ hne).symm
  have hdown :
      (leftConeFirstOne hj'
        ((CategoryTheory.SimplicialThickening.functorMap
          (initialAdjoinHom f).toOrderHom.uliftMap i j).obj (x.obj a))).down =
        (f.toOrderHom k).succ := by
    rw [hmap]
    change initialAdjoinOrderHom f (leftConeFirstOne hj (x.obj a)).down =
      (f.toOrderHom k).succ
    rw [hk]
    simp [initialAdjoinOrderHom]
  simp only [hdown, Fin.pred_succ]
  rw [Fin.rev_rev]

/-- The object selected by a vertex of a left cone. -/
abbrev leftConeObject {n : ℕ} (X Y : C)
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))) : C :=
  if i.as.down = 0 then X else Y

omit [Category.{u} C] [CategoryTheory.SimplicialCategory C] in
@[simp]
theorem leftConeObject_eq_left {n : ℕ} (X Y : C)
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down = 0) :
    leftConeObject C X Y i = X := by
  simp [leftConeObject, hi]

omit [Category.{u} C] [CategoryTheory.SimplicialCategory C] in
@[simp]
theorem leftConeObject_eq_right {n : ℕ} (X Y : C)
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down ≠ 0) :
    leftConeObject C X Y i = Y := by
  simp [leftConeObject, hi]

omit [Category.{u} C] [CategoryTheory.SimplicialCategory C] in
/-- Object transport from the source endpoint into a left-cone vertex. -/
theorem leftConeLeftEq {n : ℕ} (X Y : C)
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down = 0) :
    X = leftConeObject C X Y i :=
  (leftConeObject_eq_left C X Y i hi).symm

omit [Category.{u} C] [CategoryTheory.SimplicialCategory C] in
/-- Object transport from the target endpoint into a left-cone vertex. -/
theorem leftConeRightEq {n : ℕ} (X Y : C)
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down ≠ 0) :
    Y = leftConeObject C X Y i :=
  (leftConeObject_eq_right C X Y i hi).symm

/-- The enriched Hom map of the all-dimensional coherent left cone. -/
def leftConeMap {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))) :
    CategoryTheory.nerve (i ⟶ j) ⟶
      (leftConeObject C X Y i ⟶[SSet] leftConeObject C X Y j) := by
  classical
  by_cases hi : i.as.down = 0
  · by_cases hj : j.as.down = 0
    · exact
        (SemiCartesianMonoidalCategory.toUnit
            (CategoryTheory.nerve (i ⟶ j)) ≫ CategoryTheory.eId SSet X) ≫
          eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
            (leftConeLeftEq C X Y i hi)
            (leftConeLeftEq C X Y j hj))
    · exact
        (leftConeCoordinateSimplexMap hj ≫ SSet.yonedaEquiv.symm h) ≫
          eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
            (leftConeLeftEq C X Y i hi)
            (leftConeRightEq C X Y j hj))
  · by_cases hj : j.as.down = 0
    · have hnot : ¬ i.as ≤ j.as := by
        intro hij
        have hij' : i.as.down ≤ 0 := hj ▸ hij
        exact hi (le_antisymm hij' (Fin.zero_le _))
      exact
        CoherentNervePathFiltration.Path.mapFromNerveThickPathOfNotLE hnot
            (Y ⟶[SSet] X) ≫
          eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
            (leftConeRightEq C X Y i hi)
            (leftConeLeftEq C X Y j hj))
    · exact
        (SemiCartesianMonoidalCategory.toUnit
            (CategoryTheory.nerve (i ⟶ j)) ≫ CategoryTheory.eId SSet Y) ≫
          eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
            (leftConeRightEq C X Y i hi)
            (leftConeRightEq C X Y j hj))

theorem leftConeMap_left_left {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down = 0) (hj : j.as.down = 0) :
    leftConeMap C h i j =
      (SemiCartesianMonoidalCategory.toUnit _ ≫ CategoryTheory.eId SSet X) ≫
        eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (leftConeLeftEq C X Y i hi)
          (leftConeLeftEq C X Y j hj)) := by
  unfold leftConeMap
  simp only [hi, hj, dite_true]

theorem leftConeMap_left_right {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down = 0) (hj : j.as.down ≠ 0) :
    leftConeMap C h i j =
      (leftConeCoordinateSimplexMap hj ≫ SSet.yonedaEquiv.symm h) ≫
        eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (leftConeLeftEq C X Y i hi)
          (leftConeRightEq C X Y j hj)) := by
  unfold leftConeMap
  simp only [hi, hj, dite_true, dite_false]

theorem leftConeMap_right_left {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down ≠ 0) (hj : j.as.down = 0) :
    leftConeMap C h i j =
      CoherentNervePathFiltration.Path.mapFromNerveThickPathOfNotLE
          (fun hij ↦ hi (le_antisymm (hj ▸ hij) (Fin.zero_le _)))
          (Y ⟶[SSet] X) ≫
        eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (leftConeRightEq C X Y i hi)
          (leftConeLeftEq C X Y j hj)) := by
  unfold leftConeMap
  simp only [hi, hj, dite_true, dite_false]

theorem leftConeMap_right_right {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i j : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1)))
    (hi : i.as.down ≠ 0) (hj : j.as.down ≠ 0) :
    leftConeMap C h i j =
      (SemiCartesianMonoidalCategory.toUnit _ ≫ CategoryTheory.eId SSet Y) ≫
        eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (leftConeRightEq C X Y i hi)
          (leftConeRightEq C X Y j hj)) := by
  unfold leftConeMap
  simp only [hi, hj, dite_false]

theorem leftConeMap_self {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))) :
    leftConeMap C h i i =
      SemiCartesianMonoidalCategory.toUnit _ ≫
        CategoryTheory.eId SSet (leftConeObject C X Y i) := by
  classical
  by_cases hi : i.as.down = 0
  · unfold leftConeMap
    simp only [hi, dite_true]
    simp [leftConeObject, hi]
  · unfold leftConeMap
    simp only [hi, dite_false]
    simp [leftConeObject, hi]

theorem leftConeMap_id {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))) :
    CategoryTheory.eId SSet i ≫ leftConeMap C h i i =
      CategoryTheory.eId SSet (leftConeObject C X Y i) := by
  rw [leftConeMap_self, ← Category.assoc]
  have he : CategoryTheory.eId SSet i ≫
      SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (i ⟶ i)) =
    𝟙 (𝟙_ SSet) := SemiCartesianMonoidalCategory.toUnit_unique _ _
  rw [he, Category.id_comp]

theorem leftConeMap_comp {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (i j k : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (n + 1))) :
    CategoryTheory.eComp SSet i j k ≫ leftConeMap C h i k =
      (leftConeMap C h i j ⊗ₘ leftConeMap C h j k) ≫
        CategoryTheory.eComp SSet
          (leftConeObject C X Y i)
          (leftConeObject C X Y j)
          (leftConeObject C X Y k) := by
  classical
  by_cases hi : i.as.down = 0
  · by_cases hj : j.as.down = 0
    · by_cases hk : k.as.down = 0
      · rw [leftConeMap_left_left C h i k hi hk,
          leftConeMap_left_left C h i j hi hj,
          leftConeMap_left_left C h j k hj hk]
        simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
        rw [← LeanLCAExactChallenge.Infinity.CoherentNervePathFiltration.eComp_eqToHom_of_obj_eq
          (leftConeLeftEq C X Y i hi)
          (leftConeLeftEq C X Y j hj)
          (leftConeLeftEq C X Y k hk)]
        have hconst :
            CategoryTheory.eComp SSet i j k ≫
                (SemiCartesianMonoidalCategory.toUnit
                  (CategoryTheory.nerve (i ⟶ k)) ≫ CategoryTheory.eId SSet X) =
              ((SemiCartesianMonoidalCategory.toUnit
                    (CategoryTheory.nerve (i ⟶ j)) ≫ CategoryTheory.eId SSet X) ⊗ₘ
                  (SemiCartesianMonoidalCategory.toUnit
                    (CategoryTheory.nerve (j ⟶ k)) ≫ CategoryTheory.eId SSet X)) ≫
                CategoryTheory.eComp SSet X X X :=
          constantCoherentMap_comp C X i j k
        slice_lhs 1 3 => rw [hconst]
        simp only [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
      · rw [leftConeMap_left_right C h i k hi hk,
          leftConeMap_left_left C h i j hi hj,
          leftConeMap_left_right C h j k hj hk]
        simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
        rw [← LeanLCAExactChallenge.Infinity.CoherentNervePathFiltration.eComp_eqToHom_of_obj_eq
          (leftConeLeftEq C X Y i hi)
          (leftConeLeftEq C X Y j hj)
          (leftConeRightEq C X Y k hk)]
        slice_lhs 1 2 => rw [leftConeCoordinateSimplexMap_comp_of_middle_zero hj hk]
        slice_rhs 1 2 => rw [MonoidalCategory.tensorHom_comp_tensorHom]
        slice_rhs 1 2 => rw [parameterizedLeftUnit C
          (CategoryTheory.nerve (i ⟶ j)) (CategoryTheory.nerve (j ⟶ k)) X Y
          (leftConeCoordinateSimplexMap hk ≫ SSet.yonedaEquiv.symm h)]
        simp only [Category.assoc]
    · by_cases hk : k.as.down = 0
      · ext U x
        have hnot : ¬ j.as ≤ k.as := fun hjk ↦
          hj (le_antisymm (hk ▸ hjk) (Fin.zero_le _))
        exact (false_of_composable_right_decrease.{u}
          (n := n + 1) (i := i) (j := j) (k := k) hnot x).elim
      · rw [leftConeMap_left_right C h i k hi hk,
          leftConeMap_left_right C h i j hi hj,
          leftConeMap_right_right C h j k hj hk]
        simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
        rw [← LeanLCAExactChallenge.Infinity.CoherentNervePathFiltration.eComp_eqToHom_of_obj_eq
          (leftConeLeftEq C X Y i hi)
          (leftConeRightEq C X Y j hj)
          (leftConeRightEq C X Y k hk)]
        slice_lhs 1 2 => rw [leftConeCoordinateSimplexMap_comp_of_middle_right hj hk]
        slice_rhs 1 2 => rw [MonoidalCategory.tensorHom_comp_tensorHom]
        slice_rhs 1 2 => rw [parameterizedRightUnit C
          (CategoryTheory.nerve (i ⟶ j)) (CategoryTheory.nerve (j ⟶ k)) X Y
          (leftConeCoordinateSimplexMap hj ≫ SSet.yonedaEquiv.symm h)]
        simp only [Category.assoc]
  · by_cases hj : j.as.down = 0
    · ext U x
      have hnot : ¬ i.as ≤ j.as := fun hij ↦
        hi (le_antisymm (hj ▸ hij) (Fin.zero_le _))
      exact (false_of_composable_left_decrease.{u}
        (n := n + 1) (i := i) (j := j) (k := k) hnot x).elim
    · by_cases hk : k.as.down = 0
      · ext U x
        have hnot : ¬ j.as ≤ k.as := fun hjk ↦
          hj (le_antisymm (hk ▸ hjk) (Fin.zero_le _))
        exact (false_of_composable_right_decrease.{u}
          (n := n + 1) (i := i) (j := j) (k := k) hnot x).elim
      · rw [leftConeMap_right_right C h i k hi hk,
          leftConeMap_right_right C h i j hi hj,
          leftConeMap_right_right C h j k hj hk]
        simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
        rw [← LeanLCAExactChallenge.Infinity.CoherentNervePathFiltration.eComp_eqToHom_of_obj_eq
          (leftConeRightEq C X Y i hi)
          (leftConeRightEq C X Y j hj)
          (leftConeRightEq C X Y k hk)]
        have hconst :
            CategoryTheory.eComp SSet i j k ≫
                (SemiCartesianMonoidalCategory.toUnit
                  (CategoryTheory.nerve (i ⟶ k)) ≫ CategoryTheory.eId SSet Y) =
              ((SemiCartesianMonoidalCategory.toUnit
                    (CategoryTheory.nerve (i ⟶ j)) ≫ CategoryTheory.eId SSet Y) ⊗ₘ
                  (SemiCartesianMonoidalCategory.toUnit
                    (CategoryTheory.nerve (j ⟶ k)) ≫ CategoryTheory.eId SSet Y)) ≫
                CategoryTheory.eComp SSet Y Y Y :=
          constantCoherentMap_comp C Y i j k
        slice_lhs 1 3 => rw [hconst]
        simp only [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]

/-- The all-dimensional coherent left-cone simplex associated to an enriched Hom simplex. -/
def coherentLeftConeSimplex {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).obj
      (op (SimplexCategory.mk (n + 1))) where
  obj i := leftConeObject C X Y i
  map i j := leftConeMap C h i j
  map_id i := leftConeMap_id C h i
  map_comp i j k := leftConeMap_comp C h i j k

omit [Category.{u} C] [CategoryTheory.SimplicialCategory C] in
theorem leftConeObject_map {m n : ℕ} (X Y : C)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} (m + 1))) :
    leftConeObject C X Y
        ((CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj i) =
      leftConeObject C X Y i := by
  change (if initialAdjoinOrderHom f i.as.down = 0 then X else Y) =
    (if i.as.down = 0 then X else Y)
  simp only [initialAdjoinOrderHom_eq_zero_iff]

theorem coherentLeftConeSimplex_map {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialThickening.functor
        (initialAdjoinHom f).toOrderHom.uliftMap).comp
          (E := C) SSet (coherentLeftConeSimplex C h) =
      coherentLeftConeSimplex C
        ((X ⟶[SSet] Y).map (SimplexCategory.rev.map f).op h) := by
  classical
  apply CategoryTheory.EnrichedFunctor.ext SSet
    (fun i ↦ leftConeObject_map C X Y f i)
  intro i j
  change (CategoryTheory.nerveMap
        (CategoryTheory.SimplicialThickening.functorMap
          (initialAdjoinHom f).toOrderHom.uliftMap i j) ≫
      leftConeMap C h
        ((CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj i)
        ((CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj j)) ≫
      eqToHom _ =
    leftConeMap C ((X ⟶[SSet] Y).map (SimplexCategory.rev.map f).op h) i j
  by_cases hi : i.as.down = 0
  · have hi' : ((CategoryTheory.SimplicialThickening.functor
        (initialAdjoinHom f).toOrderHom.uliftMap).obj i).as.down = 0 :=
      (initialAdjoinOrderHom_eq_zero_iff f i.as.down).mpr hi
    by_cases hj : j.as.down = 0
    · have hj' : ((CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj j).as.down = 0 :=
        (initialAdjoinOrderHom_eq_zero_iff f j.as.down).mpr hj
      rw [leftConeMap_left_left C _ _ _ hi' hj',
        leftConeMap_left_left C _ _ _ hi hj]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (CategoryTheory.nerveMap _)]
      congr 1
    · have hj' : ((CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj j).as.down ≠ 0 := by
        intro h0
        exact hj ((initialAdjoinOrderHom_eq_zero_iff f j.as.down).mp h0)
      rw [leftConeMap_left_right C _ _ _ hi' hj',
        leftConeMap_left_right C _ _ _ hi hj]
      simp only [Category.assoc, eqToHom_trans]
      have hcoord := leftConeCoordinateSimplexMap_map f (i := i) hj hj'
      have hyon :
          SSet.yonedaEquiv.symm
              ((X ⟶[SSet] Y).map (SimplexCategory.rev.map f).op h) =
            SSet.stdSimplex.map (SimplexCategory.rev.map f) ≫
              SSet.yonedaEquiv.symm h :=
        coherentHom_yoneda_map C (SimplexCategory.rev.map f).op h
      rw [← Category.assoc (CategoryTheory.nerveMap _), hcoord, Category.assoc]
      have hstep := congrArg (fun k ↦ leftConeCoordinateSimplexMap (i := i) hj ≫ k ≫
        eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (leftConeLeftEq C X Y i hi) (leftConeRightEq C X Y j hj))) hyon.symm
      exact (by simp only [Category.assoc] :
        leftConeCoordinateSimplexMap (i := i) hj ≫
          SSet.stdSimplex.map (SimplexCategory.rev.map f) ≫
          SSet.yonedaEquiv.symm h ≫ eqToHom _ =
        leftConeCoordinateSimplexMap (i := i) hj ≫
          (SSet.stdSimplex.map (SimplexCategory.rev.map f) ≫
          SSet.yonedaEquiv.symm h) ≫ eqToHom _).trans hstep
  · have hi' : ((CategoryTheory.SimplicialThickening.functor
        (initialAdjoinHom f).toOrderHom.uliftMap).obj i).as.down ≠ 0 := by
      intro h0
      exact hi ((initialAdjoinOrderHom_eq_zero_iff f i.as.down).mp h0)
    by_cases hj : j.as.down = 0
    · have hnot : ¬ i.as ≤ j.as := fun hij ↦
        hi (le_antisymm (hj ▸ hij) (Fin.zero_le _))
      ext U x
      exact (hnot (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
    · have hj' : ((CategoryTheory.SimplicialThickening.functor
          (initialAdjoinHom f).toOrderHom.uliftMap).obj j).as.down ≠ 0 := by
        intro h0
        exact hj ((initialAdjoinOrderHom_eq_zero_iff f j.as.down).mp h0)
      rw [leftConeMap_right_right C _ _ _ hi' hj',
        leftConeMap_right_right C _ _ _ hi hj]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (CategoryTheory.nerveMap _)]
      congr 1

/-- The initial vertex of the all-dimensional left cone is the source object `X`. -/
theorem coherentLeftConeSimplex_initial_vertex {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) 0).op
        (coherentLeftConeSimplex C h) =
      coherentNerveVertex C X := by
  let h₀ : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk 0)) :=
    (X ⟶[SSet] Y).map
      (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) 0).op h
  have hconst : coherentNerveVertex C X =
      coherentArrowSimplex C h₀ (intervalZeroSimplex 0) := by
    have hc : (SSet.const (X := (Δ[0] : SSet.{u}))
        (coherentNerveVertex C X)).app
          (op (SimplexCategory.mk 0)) (zeroSimplex 0) =
        coherentNerveVertex C X := by
      change SSet.yonedaEquiv
        (SSet.const (X := (Δ[0] : SSet.{u}))
          (coherentNerveVertex C X)) = coherentNerveVertex C X
      exact SSet.yonedaEquiv_const _
    exact hc.symm.trans (coherentArrowSimplex_intervalZero C h₀)
  rw [hconst]
  change (CategoryTheory.SimplicialThickening.functor
      (SimplexCategory.const (SimplexCategory.mk 0)
        (SimplexCategory.mk (n + 1)) 0).toOrderHom.uliftMap).comp
        (E := C) SSet (coherentLeftConeSimplex C h) =
    coherentArrowSimplex C h₀ (intervalZeroSimplex 0)
  apply CategoryTheory.EnrichedFunctor.ext SSet (fun i ↦ by
    exact (leftConeObject_eq_left C X Y
      ((CategoryTheory.SimplicialThickening.functor
        (SimplexCategory.const (SimplexCategory.mk 0)
          (SimplexCategory.mk (n + 1)) 0).toOrderHom.uliftMap).obj i) rfl).trans
      (coherentArrowObject_eq_left C X Y (intervalZeroSimplex 0) i rfl).symm)
  intro i j
  change (CategoryTheory.nerveMap _ ≫ leftConeMap C h _ _) ≫ eqToHom _ =
    coherentArrowMap C h₀ (intervalZeroSimplex 0) i j
  rw [leftConeMap_left_left C h _ _ rfl rfl,
    coherentArrowMap_left_left C h₀ (intervalZeroSimplex 0) i j rfl rfl]
  simp only [Category.assoc, eqToHom_trans]
  rw [← Category.assoc (CategoryTheory.nerveMap _)]
  congr 1

/-- Deleting the initial vertex of the all-dimensional left cone yields the constant
diagram at `Y`. -/
theorem coherentLeftConeSimplex_zero_face {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (0 : Fin (n + 2))).op
        (coherentLeftConeSimplex C h) =
      (SSet.const (X := (Δ[0] : SSet.{u}))
        (coherentNerveVertex C Y)).app
        (op (SimplexCategory.mk n)) (zeroSimplex n) := by
  rw [coherentArrowSimplex_intervalOne C h]
  have hne : ∀ i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} n),
      (CategoryTheory.SimplicialThickening.mk
        ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap i.as)).as.down ≠ 0 := by
    intro i
    change i.as.down.succ ≠ 0
    exact Fin.succ_ne_zero _
  have hne1 : ∀ i : CategoryTheory.SimplicialThickening (CoherentOrdinal.{u} n),
      intervalValue (intervalOneSimplex n) i.as ≠ 0 := by
    intro i
    change (1 : Fin 2) ≠ 0
    decide
  change (CategoryTheory.SimplicialThickening.functor
      (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap).comp
        (E := C) SSet (coherentLeftConeSimplex C h) =
    coherentArrowSimplex C h (intervalOneSimplex n)
  apply CategoryTheory.EnrichedFunctor.ext SSet (fun i ↦ by
    exact (leftConeObject_eq_right C X Y _ (hne i)).trans
      (coherentArrowObject_eq_right C X Y (intervalOneSimplex n) i (hne1 i)).symm)
  intro i j
  change (CategoryTheory.nerveMap _ ≫ leftConeMap C h _ _) ≫ eqToHom _ =
    coherentArrowMap C h (intervalOneSimplex n) i j
  rw [leftConeMap_right_right C h _ _ (hne i) (hne j),
    coherentArrowMap_right_right C h (intervalOneSimplex n) i j (hne1 i) (hne1 j)]
  simp only [Category.assoc, eqToHom_trans]
  rw [← Category.assoc (CategoryTheory.nerveMap _)]
  congr 1

/-- Naturality of the normalized left cone isomorphism with respect to simplex morphisms. -/
theorem leftConeStdSimplexIso_map {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.map f) ≫
        (leftConeStdSimplexIso n).hom =
      (leftConeStdSimplexIso m).hom ≫
        SSet.stdSimplex.map (initialAdjoinHom f) := by
  unfold leftConeStdSimplexIso simplicialJoinStdSimplexIsoNat
    simplicialJoinStdSimplexIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc]
  have hid : SSet.stdSimplex.map
        (SimplexCategory.Hom.mk OrderHom.id :
          SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0) =
      SSet.stdSimplex.map (𝟙 (SimplexCategory.mk 0)) := by
    congr 1
  rw [← SSet.stdSimplex.map_id, hid, ← Category.assoc]
  have hraw :
      simplicialJoinMap
          (SSet.stdSimplex.map (𝟙 (SimplexCategory.mk 0)))
          (SSet.stdSimplex.map f) ≫
        (simplicialJoinStdSimplexIsoRaw (SimplexCategory.mk 0)
          (SimplexCategory.mk n)).hom =
      (simplicialJoinStdSimplexIsoRaw (SimplexCategory.mk 0)
          (SimplexCategory.mk m)).hom ≫
        forgetAugmentation.map
          (CategoryTheory.uliftYoneda.map
            (AugmentedSimplexCategory.inclusion.map (𝟙 (SimplexCategory.mk 0)) ⊗ₘ
              AugmentedSimplexCategory.inclusion.map f)) := by
    convert (simplicialJoinStdSimplexIsoRaw_naturality
      (𝟙 (SimplexCategory.mk 0)) f) using 1
  have hinc :
      AugmentedSimplexCategory.inclusion.map
          (AugmentedSimplexCategory.tensorHomOf
            (𝟙 (SimplexCategory.mk 0)) f) =
        AugmentedSimplexCategory.inclusion.map (𝟙 (SimplexCategory.mk 0)) ⊗ₘ
          AugmentedSimplexCategory.inclusion.map f := rfl
  rw [← hinc] at hraw
  rw [hraw]
  simp only [Category.assoc]
  have hnat := forgetAugmentationULiftYonedaInclusionIso_naturality.{u}
    (f := AugmentedSimplexCategory.tensorHomOf (𝟙 (SimplexCategory.mk 0)) f)
  have hfinal :
      SSet.stdSimplex.map
          (AugmentedSimplexCategory.tensorHomOf (𝟙 (SimplexCategory.mk 0)) f) ≫
        (SSet.stdSimplex.mapIso
          (eqToIso (congrArg SimplexCategory.mk
            (by omega : 0 + n + 1 = n + 1)))).hom =
      (SSet.stdSimplex.mapIso
          (eqToIso (congrArg SimplexCategory.mk
            (by omega : 0 + m + 1 = m + 1)))).hom ≫
        SSet.stdSimplex.map (initialAdjoinHom f) := by
    change SSet.stdSimplex.map
          (AugmentedSimplexCategory.tensorHomOf (𝟙 (SimplexCategory.mk 0)) f) ≫
        SSet.stdSimplex.map
          (eqToHom (congrArg SimplexCategory.mk
            (by omega : 0 + n + 1 = n + 1))) =
      SSet.stdSimplex.map
          (eqToHom (congrArg SimplexCategory.mk
            (by omega : 0 + m + 1 = m + 1))) ≫
        SSet.stdSimplex.map (initialAdjoinHom f)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply SimplexCategory.Hom.ext
    ext i
    let k : Fin ((SimplexCategory.mk 0).len + 1 +
        ((SimplexCategory.mk m).len + 1)) :=
      i.cast (by simp; omega)
    have hik : i = k.cast (by simp; omega) := rfl
    rw [hik]
    dsimp [AugmentedSimplexCategory.tensorHomOf]
    simp only [OrderHom.comp_coe,
      SimplexCategory.eqToHom_toOrderHom, SimplexCategory.len_mk,
      OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding]
    simp [Function.comp_def]
    cases k using Fin.addCases with
    | left k =>
      have hk : k = 0 := Fin.eq_zero k
      subst k
      conv_lhs =>
        change (Fin.addCases _ _
          (Fin.castAdd (m + 1) (0 : Fin 1)) : Fin _)
        rw [Fin.addCases_left]
      have h0 :
          (Fin.castAdd (m + 1) (0 : Fin 1)).cast (by omega : 1 + (m + 1) = m + 1 + 1) = 0 := by
        apply Fin.ext
        simp
      change 0 = (initialAdjoinOrderHom f
        ((Fin.castAdd (m + 1) (0 : Fin 1)).cast (by omega : 1 + (m + 1) = m + 1 + 1))).val
      rw [h0]
      simp [initialAdjoinOrderHom]
    | right k =>
      change Fin (m + 1) at k
      conv_lhs =>
        change (Fin.addCases _ _
          (Fin.natAdd 1 k) : Fin _)
        rw [Fin.addCases_right]
      have hcast :
          (Fin.natAdd 1 k).cast (by omega : 1 + (m + 1) = m + 1 + 1) = k.succ := by
        apply Fin.ext
        simp [Fin.val_succ]
      change 1 + (f.toOrderHom k).val =
        (initialAdjoinOrderHom f
          ((Fin.natAdd 1 k).cast (by omega : 1 + (m + 1) = m + 1 + 1))).val
      rw [hcast]
      simp [initialAdjoinOrderHom]
      omega
  have hpost := congrArg (fun k ↦
      (simplicialJoinStdSimplexIsoRaw (SimplexCategory.mk 0)
        (SimplexCategory.mk m)).hom ≫ k ≫
        (SSet.stdSimplex.mapIso
          (eqToIso (congrArg SimplexCategory.mk
            (by omega : 0 + n + 1 = n + 1)))).hom) hnat
  simp only [Category.assoc] at hpost
  rw [hfinal] at hpost
  simpa only [Category.assoc] using hpost

/-- The all-dimensional left cone viewed as a join map into `SimplicialNerve C`. -/
def coherentLeftConeJoinMap {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      CategoryTheory.SimplicialNerve C :=
  (leftConeStdSimplexIso n).hom ≫
    SSet.yonedaEquiv.symm (coherentLeftConeSimplex C h)

theorem coherentLeftConeJoinMap_left {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        coherentLeftConeJoinMap C h =
      SSet.yonedaEquiv.symm (coherentNerveVertex C X) := by
  unfold coherentLeftConeJoinMap
  rw [← Category.assoc]
  change (leftConeVertex n ≫ (leftConeStdSimplexIso n).hom) ≫ _ = _
  rw [leftConeVertex_comp_leftConeStdSimplexIso]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, Equiv.apply_symm_apply]
  exact coherentLeftConeSimplex_initial_vertex C h

theorem coherentLeftConeJoinMap_map {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    coherentLeftConeJoinMap C
        ((X ⟶[SSet] Y).map (SimplexCategory.rev.map f).op h) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.map f) ≫
        coherentLeftConeJoinMap C h := by
  unfold coherentLeftConeJoinMap
  rw [← Category.assoc, leftConeStdSimplexIso_map, Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (coherentLeftConeSimplex_map C f h).symm

/-- The degreewise under-slice map carried by an all-dimensional left cone. -/
def coherentLeftConeUnderSliceMap {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (Δ[n] : SSet.{u}) ⟶
      underSlice (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) := by
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C)
  let a := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
  let φ := fixedBaseDayConvolutionMapOfJoin
    (coherentLeftConeJoinMap C h)
    (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
    (coherentLeftConeJoinMap_left C h)
  exact (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a).symm φ

theorem coherentLeftConeUnderSliceMap_cone {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    coherentLeftConeUnderSliceMap C h ≫
        underSliceProjection (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) =
      simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        coherentLeftConeJoinMap C h := by
  rw [underSliceProjection_comp_eq_fixedBaseCone]
  dsimp only [coherentLeftConeUnderSliceMap]
  rw [Equiv.apply_symm_apply]
  dsimp only [fixedBaseDayConvolutionMapOfJoin]
  change simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
      forgetAugmentation.map
        (augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})
          (CategoryTheory.SimplicialNerve C)
          (coherentLeftConeJoinMap C h)) = _
  rw [forgetAugmentation_augmentedJoinMapOfUnderlying]

theorem leftCone_augmentedJoinMapOfUnderlying_precomp
    {K K' L L' Q : SSet.{u}} (f : K' ⟶ K) (g : L' ⟶ L)
    (ψ : simplicialJoin K L ⟶ Q) :
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj K') (emptyAugmentation.{u}.obj L')
    augmentedJoinMapOfUnderlying K' L' Q (simplicialJoinMap f g ≫ ψ) =
      CategoryTheory.MonoidalCategory.DayConvolution.map
          (emptyAugmentation.{u}.map f) (emptyAugmentation.{u}.map g) ≫
        augmentedJoinMapOfUnderlying K L Q ψ := by
  let _ := augmentedDayConvolution
    (emptyAugmentation.{u}.obj K) (emptyAugmentation.{u}.obj L)
  let _ := augmentedDayConvolution
    (emptyAugmentation.{u}.obj K') (emptyAugmentation.{u}.obj L')
  apply augmentedMapToEmptyAugmentation_ext
  rw [Functor.map_comp,
    forgetAugmentation_augmentedJoinMapOfUnderlying,
    forgetAugmentation_augmentedJoinMapOfUnderlying]
  rfl

/-- The under-slice simplex carried by an all-dimensional left cone. -/
def coherentLeftConeUnderSliceSimplex {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (underSlice (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X)).obj (op (SimplexCategory.mk n)) :=
  SSet.yonedaEquiv (coherentLeftConeUnderSliceMap C h)

noncomputable def coherentArrowLeftConePointMap {X Y : C} :
    (X ⟶[SSet] Y).op ⟶ (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀.from (X ⟶[SSet] Y).op

theorem coherentLeftConeUnderSliceProjection_apply {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (underSliceProjection (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X)).app (op (SimplexCategory.mk n))
        (coherentLeftConeUnderSliceSimplex C h) =
      (SSet.const (X := (Δ[0] : SSet.{u}))
        (coherentNerveVertex C Y)).app
        (op (SimplexCategory.mk n)) (zeroSimplex n) := by
  unfold coherentLeftConeUnderSliceSimplex
  have hc := congrArg (fun k ↦
      k.app (op (SimplexCategory.mk n)) (identitySimplex n))
    (coherentLeftConeUnderSliceMap_cone C h)
  change (ConcreteCategory.hom
      ((underSliceProjection (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X)).app (op (SimplexCategory.mk n))))
      (SSet.yonedaEquiv (coherentLeftConeUnderSliceMap C h)) =
      (ConcreteCategory.hom
        ((simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
          coherentLeftConeJoinMap C h).app
          (op (SimplexCategory.mk n))) (identitySimplex n)) at hc
  rw [hc]
  unfold coherentLeftConeJoinMap
  rw [← Category.assoc, simplicialJoinRightInclusion_leftConeStdSimplexIso,
    SSet.yonedaEquiv_symm_naturality_left]
  have hid : identitySimplex n =
      SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) := rfl
  rw [hid, SSet.yonedaEquiv_symm_app_id]
  exact coherentLeftConeSimplex_zero_face C h

/-- The degreewise left-cone construction is simplicially natural on `(X ⟶[SSet] Y).op`. -/
def coherentArrowLeftConeUnderSliceMap {X Y : C} :
    (X ⟶[SSet] Y).op ⟶
      underSlice (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) where
  app U := by
    rcases U with ⟨⟨n⟩⟩
    exact ↾fun h ↦ coherentLeftConeUnderSliceSimplex C (SSet.opObjEquiv h)
  naturality U V f := by
    rcases U with ⟨⟨n⟩⟩
    rcases V with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro h
    change coherentLeftConeUnderSliceSimplex C
        (SSet.opObjEquiv (((X ⟶[SSet] Y).op).map f h)) =
      (underSlice (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X)).map f
        (coherentLeftConeUnderSliceSimplex C (SSet.opObjEquiv h))
    rw [SSet.op_map]
    erw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    unfold coherentLeftConeUnderSliceSimplex
    simp only [Equiv.symm_apply_apply]
    have hf : f = f.unop.op := rfl
    rw [hf, ← SSet.yonedaEquiv_symm_naturality_left]
    simp only [Equiv.symm_apply_apply]
    let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
    let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C)
    let a := emptyAugmentation.{u}.map
      (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
    let g : (Δ[m] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) :=
      SSet.stdSimplex.map f.unop
    let _ := augmentedDayConvolution F
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    let _ := augmentedDayConvolution F
      (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u}))
    apply (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[m] : SSet.{u}) a).injective
    dsimp only [coherentLeftConeUnderSliceMap]
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F G a g
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C))
        (Δ[n] : SSet.{u}) a).symm
        (fixedBaseDayConvolutionMapOfJoin
          (coherentLeftConeJoinMap C (SSet.opObjEquiv h))
          (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
          (coherentLeftConeJoinMap_left C (SSet.opObjEquiv h))))
    rw [hpre, Equiv.apply_symm_apply]
    dsimp only [fixedBaseDayConvolutionMapOfJoin, FixedBaseDayConvolutionMap,
      augmentedDayTensorLeft]
    simp only [id_eq]
    change augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u})
        (CategoryTheory.SimplicialNerve C)
        (coherentLeftConeJoinMap C
          ((X ⟶[SSet] Y).map (SimplexCategory.rev.map f.unop).op (SSet.opObjEquiv h))) =
      CategoryTheory.MonoidalCategory.DayConvolution.map
          (𝟙 F) (emptyAugmentation.map g) ≫
        augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})
          (CategoryTheory.SimplicialNerve C)
          (coherentLeftConeJoinMap C (SSet.opObjEquiv h))
    rw [← emptyAugmentation.map_id,
      ← leftCone_augmentedJoinMapOfUnderlying_precomp
        (𝟙 (Δ[0] : SSet.{u})) g (coherentLeftConeJoinMap C (SSet.opObjEquiv h))]
    exact congrArg
      (augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u})
        (CategoryTheory.SimplicialNerve C))
      (coherentLeftConeJoinMap_map C f.unop (SSet.opObjEquiv h))

theorem coherentArrowLeftConeUnderSliceProjection_map {X Y : C} :
    coherentArrowLeftConeUnderSliceMap (C := C) (X := X) (Y := Y) ≫
        underSliceProjection (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) =
      coherentArrowLeftConePointMap (C := C) (X := X) (Y := Y) ≫
        endpointVertex (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C Y) := by
  apply NatTrans.ext
  funext U
  rcases U with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro h
  change (underSliceProjection (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X)).app (op (SimplexCategory.mk n))
      (coherentLeftConeUnderSliceSimplex C (SSet.opObjEquiv h)) = _
  rw [coherentLeftConeUnderSliceProjection_apply]
  change (SSet.const (coherentNerveVertex C Y)).app
      (op (SimplexCategory.mk n)) (zeroSimplex n) =
    (SSet.const (coherentNerveVertex C Y)).app
      (op (SimplexCategory.mk n))
      ((coherentArrowLeftConePointMap C).app
        (op (SimplexCategory.mk n)) h)
  apply congrArg
    (fun z : (Δ[0] : SSet.{u}).obj (op (SimplexCategory.mk n)) ↦
      (SSet.const (coherentNerveVertex C Y)).app
        (op (SimplexCategory.mk n)) z)
  exact Subsingleton.elim _ _

/-- The all-dimensional simplicial comparison from `(X ⟶[SSet] Y).op` into the
representable left mapping space of `CategoryTheory.SimplicialNerve C`. -/
noncomputable def coherentArrowLeftMappingSpaceMap {X Y : C} :
    (X ⟶[SSet] Y).op ⟶
      leftMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y) :=
  CategoryTheory.Limits.pullback.lift
    (coherentArrowLeftConeUnderSliceMap C)
    (coherentArrowLeftConePointMap C)
    (coherentArrowLeftConeUnderSliceProjection_map C)

@[reassoc (attr := simp)]
theorem coherentArrowLeftMappingSpaceMap_fst {X Y : C} :
    coherentArrowLeftMappingSpaceMap C ≫
        leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y) =
      coherentArrowLeftConeUnderSliceMap C :=
  CategoryTheory.Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem coherentArrowLeftMappingSpaceMap_snd {X Y : C} :
    coherentArrowLeftMappingSpaceMap C ≫
        leftMappingSpaceToPoint (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y) =
      coherentArrowLeftConePointMap C :=
  CategoryTheory.Limits.pullback.lift_snd _ _ _

/-- The increasing path whose first nonzero vertex is `a.rev.succ`. -/
def leftExtractionPath {n : ℕ} (a : Fin (n + 1)) :
    CoherentNervePathFiltration.Path.ThickPath
      (ULift.up (0 : Fin (n + 2)))
      (ULift.up (Fin.last (n + 1))) where
  I := {k | k.down = 0 ∨ a.rev.succ ≤ k.down}
  left := Or.inl rfl
  right := Or.inr (Fin.le_last _)
  left_le _ _ := Fin.zero_le _
  le_right _ _ := Fin.le_last _

/-- The canonical increasing chain of left-extraction paths. -/
def leftExtractionPathChain (n : ℕ) :
    CoherentNervePathFiltration.Chain.PathChain n
      (ULift.up (0 : Fin (n + 2)))
      (ULift.up (Fin.last (n + 1))) where
  path := leftExtractionPath
  monotone' := by
    intro a b hab k hk
    rcases hk with hk | hk
    · exact Or.inl hk
    · refine Or.inr (le_trans ?_ hk)
      exact Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr hab)

/-- The path-poset simplex used for left-cone extraction. -/
noncomputable def leftExtractionPathSimplex (n : ℕ) :
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ extractionLast.{u} n)).obj
        (op (SimplexCategory.mk n)) :=
  (leftExtractionPathChain n).toNerveSimplex

private theorem fin_last_succ_ne_zero (n : ℕ) :
    Fin.last (n + 1) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

theorem leftConeFirstOne_leftExtractionPath {n : ℕ} (a : Fin (n + 1)) :
    leftConeFirstOne (i := extractionFirst.{u} n) (j := extractionLast.{u} n)
        (fin_last_succ_ne_zero n) (leftExtractionPath a) =
      ULift.up a.rev.succ := by
  classical
  apply le_antisymm
  · apply Finset.min'_le
    simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inr le_rfl, Fin.succ_ne_zero _⟩
  · apply Finset.le_min'
    intro l hl
    have hl' : l ∈ (leftExtractionPath a).I ∧ l.down ≠ 0 := by
      simpa only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ,
        true_and] using hl
    rcases hl'.1 with h0 | hle
    · exact (hl'.2 h0).elim
    · exact hle

theorem leftConeCoordinateSimplexMap_extraction (n : ℕ) :
    (leftConeCoordinateSimplexMap (n := n)
      (i := extractionFirst.{u} n) (j := extractionLast.{u} n)
      (fin_last_succ_ne_zero n)).app (op (SimplexCategory.mk n))
        (leftExtractionPathSimplex n) =
      identitySimplex n := by
  apply SSet.stdSimplex.ext
  intro a
  change (leftConeCoordinate (i := extractionFirst.{u} n)
      (j := extractionLast.{u} n) (fin_last_succ_ne_zero n)
      (leftExtractionPath a)).down = a
  dsimp [leftConeCoordinate]
  have hval :
      (leftConeFirstOne (i := extractionFirst.{u} n) (j := extractionLast.{u} n)
        (fin_last_succ_ne_zero n) (leftExtractionPath a)).down.val =
      a.rev.succ.val :=
    congrArg (fun z : CoherentOrdinal.{u} (n + 1) ↦ z.down.val)
      (leftConeFirstOne_leftExtractionPath a)
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_pred]
  rw [hval]
  simp only [Fin.val_succ, Fin.val_rev]
  omega

private lemma leftConeExtraction_eqToHom_app_heq
    {A B : SSet.{u}} (e : A = B) (U : SimplexCategoryᵒᵖ) (x : A.obj U) :
    HEq ((eqToHom e).app U x) x := by
  cases e
  rfl

/-- Evaluating the first-to-last enriched path of a left-cone simplex recovers its
Hom simplex up to endpoint object transport. -/
theorem leftConeExtraction_heq {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    HEq (((coherentLeftConeSimplex C h).map
      (extractionFirst.{u} n) (extractionLast.{u} n)).app _
        (leftExtractionPathSimplex n)) h := by
  change HEq
    ((leftConeMap C h (extractionFirst.{u} n) (extractionLast.{u} n)).app _
      (leftExtractionPathSimplex n)) h
  have hzero : (extractionFirst.{u} n).as.down = 0 := rfl
  have hone : (extractionLast.{u} n).as.down ≠ 0 := fin_last_succ_ne_zero n
  rw [leftConeMap_left_right C h _ _ hzero hone]
  simp only [Category.assoc, NatTrans.comp_app, comp_apply]
  rw [leftConeCoordinateSimplexMap_extraction n]
  have hid : identitySimplex n = SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) := rfl
  rw [hid, SSet.yonedaEquiv_symm_app_id]
  exact leftConeExtraction_eqToHom_app_heq _ _ h

/-- The all-dimensional coherent left-cone simplex is degreewise injective. -/
theorem coherentLeftConeSimplex_injective {n : ℕ} {X Y : C}
    {h₁ h₂ : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))}
    (hab : coherentLeftConeSimplex C h₁ = coherentLeftConeSimplex C h₂) :
    h₁ = h₂ := by
  have h₁e := leftConeExtraction_heq C h₁
  have h₂e := leftConeExtraction_heq C h₂
  rw [← hab] at h₂e
  exact eq_of_heq (h₁e.symm.trans h₂e)

/-- The all-dimensional left mapping-space comparison is a simplicial monomorphism. -/
noncomputable instance coherentArrowLeftMappingSpaceMap_mono {X Y : C} :
    Mono (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro a b hab
  rcases U with ⟨⟨n⟩⟩
  have hslice := congrArg
    ((leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
        (op (SimplexCategory.mk n))) hab
  have hslice' :
      coherentLeftConeUnderSliceSimplex C (SSet.opObjEquiv a) =
        coherentLeftConeUnderSliceSimplex C (SSet.opObjEquiv b) := by
    have hmap :
        ((coherentArrowLeftMappingSpaceMap C ≫
          leftMappingSpaceToUnderSlice (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
          (op (SimplexCategory.mk n))) =
          (coherentArrowLeftConeUnderSliceMap C).app
            (op (SimplexCategory.mk n)) := NatTrans.congr_app
      (coherentArrowLeftMappingSpaceMap_fst (C := C) (X := X) (Y := Y))
      (op (SimplexCategory.mk n))
    have hmapa := congrArg
      (fun k : ((X ⟶[SSet] Y).op).obj
            (op (SimplexCategory.mk n)) ⟶
          (underSlice (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X)).obj
            (op (SimplexCategory.mk n)) ↦
        (ConcreteCategory.hom k) a) hmap
    have hmapb := congrArg
      (fun k : ((X ⟶[SSet] Y).op).obj
            (op (SimplexCategory.mk n)) ⟶
          (underSlice (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X)).obj
            (op (SimplexCategory.mk n)) ↦
        (ConcreteCategory.hom k) b) hmap
    exact hmapa.symm.trans (hslice.trans hmapb)
  have hunder : coherentLeftConeUnderSliceMap C (SSet.opObjEquiv a) =
      coherentLeftConeUnderSliceMap C (SSet.opObjEquiv b) :=
    SSet.yonedaEquiv.injective hslice'
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C)
  let a₀ := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
  let e := relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a₀
  have hphi :
      fixedBaseDayConvolutionMapOfJoin
          (coherentLeftConeJoinMap C (SSet.opObjEquiv a))
          (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
          (coherentLeftConeJoinMap_left C (SSet.opObjEquiv a)) =
        fixedBaseDayConvolutionMapOfJoin
          (coherentLeftConeJoinMap C (SSet.opObjEquiv b))
          (SSet.yonedaEquiv.symm (coherentNerveVertex C X))
          (coherentLeftConeJoinMap_left C (SSet.opObjEquiv b)) := by
    apply e.symm.injective
    simpa only [coherentLeftConeUnderSliceMap, e,
      Equiv.apply_symm_apply] using hunder
  have hjoin : coherentLeftConeJoinMap C (SSet.opObjEquiv a) =
      coherentLeftConeJoinMap C (SSet.opObjEquiv b) := by
    have hfirst := congrArg (fun φ ↦ forgetAugmentation.{u}.map φ.1) hphi
    dsimp [fixedBaseDayConvolutionMapOfJoin] at hfirst
    change forgetAugmentation.{u}.map
        (augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})
          (CategoryTheory.SimplicialNerve C)
          (coherentLeftConeJoinMap C (SSet.opObjEquiv a))) =
      forgetAugmentation.{u}.map
        (augmentedJoinMapOfUnderlying (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})
          (CategoryTheory.SimplicialNerve C)
          (coherentLeftConeJoinMap C (SSet.opObjEquiv b))) at hfirst
    rw [forgetAugmentation_augmentedJoinMapOfUnderlying,
      forgetAugmentation_augmentedJoinMapOfUnderlying] at hfirst
    exact hfirst
  have hraw :
      SSet.yonedaEquiv.symm (coherentLeftConeSimplex C (SSet.opObjEquiv a)) =
        SSet.yonedaEquiv.symm (coherentLeftConeSimplex C (SSet.opObjEquiv b)) := by
    apply (cancel_epi (leftConeStdSimplexIso n).hom).1
    simpa only [coherentLeftConeJoinMap] using hjoin
  have hcone : coherentLeftConeSimplex C (SSet.opObjEquiv a) =
      coherentLeftConeSimplex C (SSet.opObjEquiv b) :=
    SSet.yonedaEquiv.symm.injective hraw
  exact SSet.opObjEquiv.injective (coherentLeftConeSimplex_injective C hcone)

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
