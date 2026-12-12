/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Monoidal.DayConvolution
import Mathlib.CategoryTheory.Monoidal.DayConvolution.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The join of simplicial sets

This file constructs the simplicial join as Day convolution for ordinal sum on
the augmented simplex category.  Ordinary simplicial sets are first extended
by the empty `(-1)`-simplices and the convolution is then restricted back to
the ordinary simplex category.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity


open CategoryTheory Limits
open scoped CategoryTheory.MonoidalCategory.DayConvolution MonoidalCategory.ExternalProduct
  MonoidalCategory Simplicial Prod

abbrev AugmentedSSet : Type (u + 1) :=
  (AugmentedSimplexCategoryᵒᵖ ⥤ Type u)

/-- The linear-order multispan indexing a nonempty family of objects is
connected: every pair of right vertices is joined through their pair object,
and every left object maps to either endpoint. -/
theorem walkingMultispanOfLinearOrder_isConnected
    (ι : Type u) [LinearOrder ι] [Nonempty ι] :
    CategoryTheory.IsConnected
      (Limits.WalkingMultispan (Limits.MultispanShape.ofLinearOrder ι)) := by
  let rightZigzag (i j : ι) : CategoryTheory.Zigzag
      (Limits.WalkingMultispan.right
        (J := Limits.MultispanShape.ofLinearOrder ι) i)
      (Limits.WalkingMultispan.right
        (J := Limits.MultispanShape.ofLinearOrder ι) j) := by
    by_cases h : i = j
    · subst j
      exact CategoryTheory.Zigzag.refl _
    · rcases lt_or_gt_of_ne h with hij | hji
      · let p : (Limits.MultispanShape.ofLinearOrder ι).L :=
          ⟨(i, j), hij⟩
        exact CategoryTheory.Zigzag.of_inv_hom
          (Limits.WalkingMultispan.Hom.fst
            (J := Limits.MultispanShape.ofLinearOrder ι) p)
          (Limits.WalkingMultispan.Hom.snd
            (J := Limits.MultispanShape.ofLinearOrder ι) p)
      · let p : (Limits.MultispanShape.ofLinearOrder ι).L :=
          ⟨(j, i), hji⟩
        exact CategoryTheory.Zigzag.of_inv_hom
          (Limits.WalkingMultispan.Hom.snd
            (J := Limits.MultispanShape.ofLinearOrder ι) p)
          (Limits.WalkingMultispan.Hom.fst
            (J := Limits.MultispanShape.ofLinearOrder ι) p)
  let ⟨i₀⟩ := (inferInstance : Nonempty ι)
  letI : Nonempty
      (Limits.WalkingMultispan (Limits.MultispanShape.ofLinearOrder ι)) :=
    ⟨Limits.WalkingMultispan.right
      (J := Limits.MultispanShape.ofLinearOrder ι) i₀⟩
  apply CategoryTheory.zigzag_isConnected
  intro x y
  rcases x with a | i <;> rcases y with b | j
  · exact (CategoryTheory.Zigzag.of_hom
      (Limits.WalkingMultispan.Hom.fst a)).trans
        ((rightZigzag a.1.1 b.1.1).trans
          (CategoryTheory.Zigzag.of_hom
            (Limits.WalkingMultispan.Hom.fst b)).symm)
  · exact (CategoryTheory.Zigzag.of_hom
      (Limits.WalkingMultispan.Hom.fst a)).trans
        (rightZigzag a.1.1 j)
  · exact (rightZigzag i b.1.1).trans
      (CategoryTheory.Zigzag.of_hom
        (Limits.WalkingMultispan.Hom.fst b)).symm
  · exact rightZigzag i j

/-- The linearized multicoequalizer index of a positive-dimensional horn is
connected. -/
theorem hornMulticoequalizerIndex_isConnected {n : ℕ}
    (i : Fin (n + 1)) (hn : 0 < n) :
    CategoryTheory.IsConnected
      (Limits.WalkingMultispan
        (Limits.MultispanShape.ofLinearOrder ({i}ᶜ : Set (Fin (n + 1))))) := by
  letI : Nontrivial (Fin (n + 1)) :=
    Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  letI : Nonempty ({i}ᶜ : Set (Fin (n + 1))) :=
    ⟨⟨j, by simpa⟩⟩
  exact walkingMultispanOfLinearOrder_isConnected _

/-- At augmented degree, the horn multicoequalizer becomes the constant
singleton cocone, which is colimiting by connectedness. -/
noncomputable def hornIndexPUnitIsColimit {n : ℕ}
    (i : Fin (n + 1)) (hn : 0 < n) :
    Limits.IsColimit
      (Limits.Types.pUnitCocone.{u}
        (Limits.WalkingMultispan
          (Limits.MultispanShape.ofLinearOrder ({i}ᶜ : Set (Fin (n + 1)))))) := by
  letI : CategoryTheory.IsConnected
      (Limits.WalkingMultispan
        (Limits.MultispanShape.ofLinearOrder ({i}ᶜ : Set (Fin (n + 1))))) :=
    hornMulticoequalizerIndex_isConnected i hn
  exact Limits.Types.isColimitPUnitCocone _

/-- Equip a simplicial set with its canonical augmentation to the terminal
set.  This is the augmentation used by the ordinary simplicial join. -/
def terminalAugmentedSSet : SSet.{u} ⥤ SSet.Augmented.{u} where
  obj X :=
    { left := X
      right := Limits.terminal (Type u)
      hom :=
        { app := fun _ ↦ Limits.terminal.from _
          naturality := by intros; apply Limits.terminal.hom_ext } }
  map f :=
    { left := f
      right := 𝟙 _
      w := by
        apply NatTrans.ext
        funext n
        apply Limits.terminal.hom_ext }
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

/-- The canonical singleton augmentation, expressed as a presheaf on the
augmented simplex category. -/
def singletonAugmentation : SSet.{u} ⥤ AugmentedSSet.{u} :=
  terminalAugmentedSSet ⋙
    AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse

/-- A strict normal form of singleton augmentation.  Ordinary degrees are
literally those of `X`, while augmented degree is the chosen terminal type. -/
def strictSingletonAugmentation : SSet.{u} ⥤ AugmentedSSet.{u} where
  obj X :=
    (WithInitial.opEquiv SimplexCategory).functor ⋙
      WithTerminal.liftToTerminal X (Limits.terminalIsTerminal (C := Type u))
  map {X Y} f := Functor.whiskerLeft (WithInitial.opEquiv SimplexCategory).functor
    { app := fun j ↦ match j with
        | .of _ => f.app _
        | .star => 𝟙 _
      naturality := by
        rintro (j | _) (k | _) g
        · exact f.naturality g
        · apply Limits.terminal.hom_ext
        · exact g.elim
        · apply Limits.terminal.hom_ext }
  map_id X := by
    apply NatTrans.ext
    funext j
    rcases j with ⟨(j | _)⟩ <;> rfl
  map_comp {X Y Z} f g := by
    apply NatTrans.ext
    funext j
    rcases j with ⟨(j | _)⟩ <;> rfl

/-- The strict and comma-equivalence presentations of singleton augmentation
are canonically isomorphic. -/
def strictSingletonAugmentationIso :
    strictSingletonAugmentation.{u} ≅ singletonAugmentation.{u} :=
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  NatIso.ofComponents (fun X ↦ E.unitIso.app (strictSingletonAugmentation.obj X))
    (fun f ↦ E.unitIso.hom.naturality (strictSingletonAugmentation.map f))

/-- Evaluation of strict singleton augmentation at an ordinary degree. -/
def strictSingletonAugmentationEvalOfIso (j : SimplexCategory) :
    strictSingletonAugmentation.{u} ⋙
        (evaluation AugmentedSimplexCategoryᵒᵖ (Type u)).obj
          (Opposite.op (WithInitial.of j)) ≅
      (evaluation SimplexCategoryᵒᵖ (Type u)).obj (Opposite.op j) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Evaluation of strict singleton augmentation at augmented degree is the
constant singleton functor. -/
def strictSingletonAugmentationEvalStarIso :
    strictSingletonAugmentation.{u} ⋙
      (evaluation AugmentedSimplexCategoryᵒᵖ (Type u)).obj
          (Opposite.op WithInitial.star) ≅
      (Functor.const SSet.{u}).obj PUnit.{u + 1} :=
  NatIso.ofComponents
    (fun _ ↦ (Limits.terminalIsTerminal (C := Type u)).uniqueUpToIso
      Limits.Types.isTerminalPUnit)
    (fun _ ↦ by apply Limits.Types.isTerminalPUnit.hom_ext)

/-- The horn multicofork after strict singleton augmentation. -/
noncomputable def strictSingletonAugmentationHornCocone {n : ℕ}
    (i : Fin (n + 1)) :
    Cocone
      (((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
        (SSet.Subcomplex.toSSetFunctor)).multispan ⋙ strictSingletonAugmentation.{u}) :=
  strictSingletonAugmentation.{u}.mapCocone
    ((SSet.horn.multicoequalizerDiagram i).multicofork.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor)

/-- Strict singleton augmentation preserves the horn multicoequalizer. -/
noncomputable def strictSingletonAugmentationHornIsColimit {n : ℕ}
    (i : Fin (n + 1)) (hn : 0 < n) :
    IsColimit (strictSingletonAugmentationHornCocone.{u} i) := by
  apply evaluationJointlyReflectsColimits
  rintro ⟨(j | _)⟩
  · let c := (SSet.horn.multicoequalizerDiagram i).multicofork.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor
    let e := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (Opposite.op j)
    have hc : IsColimit (e.mapCocone c) :=
      isColimitOfPreserves e (SSet.horn.isColimit.{u} i)
    exact IsColimit.ofIsoColimit
      (IsColimit.mapCoconeEquiv
        (strictSingletonAugmentationEvalOfIso.{u} j).symm hc)
      (Functor.mapCoconeMapCocone c).symm
  · let c := (SSet.horn.multicoequalizerDiagram i).multicofork.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor
    letI : CategoryTheory.IsConnected
        (Limits.WalkingMultispan
          (Limits.MultispanShape.ofLinearOrder ({i}ᶜ : Set (Fin (n + 1))))) :=
      hornMulticoequalizerIndex_isConnected i hn
    have hc : IsColimit
        (((Functor.const SSet.{u}).obj PUnit.{u + 1}).mapCocone c) := by
      refine
        { desc := fun s ↦ s.ι.app Classical.ofNonempty
          fac := fun s j ↦ ?_
          uniq := fun s m h ↦ ?_ }
      · ext ⟨⟩
        refine constant_of_preserves_morphisms (α := s.pt)
          (fun k ↦ s.ι.app k PUnit.unit) ?_ Classical.ofNonempty j
        intro X Y f
        exact ConcreteCategory.congr_hom (s.ι.naturality f).symm PUnit.unit
      · ext ⟨⟩
        have hh := h Classical.ofNonempty
        change m = s.ι.app Classical.ofNonempty at hh
        exact ConcreteCategory.congr_hom hh PUnit.unit
    exact IsColimit.ofIsoColimit
      (IsColimit.mapCoconeEquiv strictSingletonAugmentationEvalStarIso.symm hc)
      (Functor.mapCoconeMapCocone c).symm

/-- The horn multicofork after canonical singleton augmentation. -/
noncomputable def singletonAugmentationHornCocone {n : ℕ}
    (i : Fin (n + 1)) :
    Cocone
      (((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
        (SSet.Subcomplex.toSSetFunctor)).multispan ⋙ singletonAugmentation.{u}) :=
  singletonAugmentation.{u}.mapCocone
    ((SSet.horn.multicoequalizerDiagram i).multicofork.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor)

/-- Canonical singleton augmentation preserves positive-dimensional horn
multicoequalizers. -/
noncomputable def singletonAugmentationHornIsColimit {n : ℕ}
    (i : Fin (n + 1)) (hn : 0 < n) :
    IsColimit (singletonAugmentationHornCocone.{u} i) :=
  IsColimit.mapCoconeEquiv strictSingletonAugmentationIso
    (strictSingletonAugmentationHornIsColimit.{u} i hn)

/-- Diagnostic left Kan extension along the inclusion of ordinary degrees.
Its augmented degree records a colimit of the simplicial set and it is not the
augmentation used for the ordinary join. -/
def componentAugmentation : SSet.{u} ⥤ AugmentedSSet.{u} :=
  AugmentedSimplexCategory.inclusion.op.lan

/-- The canonical singleton augmentation used for the ordinary join. -/
abbrev emptyAugmentation : SSet.{u} ⥤ AugmentedSSet.{u} :=
  singletonAugmentation

/-- Restriction of an augmented simplicial set to ordinary simplicial degrees. -/
def forgetAugmentation : AugmentedSSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ (Type u)).obj
    AugmentedSimplexCategory.inclusion.op

/-- Forgetting the canonical singleton augmentation recovers the original
simplicial set. -/
def forgetSingletonAugmentationIso :
    singletonAugmentation.{u} ⋙ forgetAugmentation.{u} ≅ 𝟭 SSet.{u} :=
  Iso.refl _

/-- The number of source vertices which a simplex of an ordinal sum sends to
the left summand.  Monotonicity makes these vertices an initial segment. -/
def ordinalSumCut {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B) : ℕ :=
  (Finset.univ.filter (fun j : Fin (U.len + 1) ↦
    (q.toOrderHom j).val < A.len + 1)).card

lemma ordinalSumCut_le {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B) :
    ordinalSumCut q ≤ U.len + 1 := by
  simpa [ordinalSumCut] using Finset.card_filter_le
    (Finset.univ : Finset (Fin (U.len + 1)))
    (fun j : Fin (U.len + 1) ↦ (q.toOrderHom j).val < A.len + 1)

/-- A vertex lies before the cut exactly when its image lies in the left
summand. -/
lemma lt_ordinalSumCut_iff {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B) (j : Fin (U.len + 1)) :
    j.val < ordinalSumCut q ↔ (q.toOrderHom j).val < A.len + 1 := by
  exact Tuple.lt_card_lt_iff_apply_lt_of_monotone q.toOrderHom.monotone

/-- Tensor maps preserve the left/right summand of every vertex. -/
private lemma tensorHomOf_toOrderHom_val
    {A B A' B' : SimplexCategory} (f : A ⟶ A') (g : B ⟶ B')
    (j : Fin (A.len + B.len + 2)) :
    ((AugmentedSimplexCategory.tensorHomOf f g).toOrderHom j).val =
      (Fin.addCases (motive := fun _ ↦ Fin ((A'.len + 1) + (B'.len + 1)))
        (fun i : Fin (A.len + 1) ↦ Fin.castAdd (B'.len + 1) (f.toOrderHom i))
        (fun i : Fin (B.len + 1) ↦ Fin.natAdd (A'.len + 1) (g.toOrderHom i))
        (j.cast (Nat.succ_add A.len (B.len + 1)).symm)).val := by
  unfold AugmentedSimplexCategory.tensorHomOf
  simp [SimplexCategory.eqToHom_toOrderHom]
  rfl

lemma tensorHomOf_apply_lt_iff
    {A B A' B' : SimplexCategory} (f : A ⟶ A') (g : B ⟶ B')
    (j : Fin (A.len + B.len + 2)) :
    ((AugmentedSimplexCategory.tensorHomOf f g).toOrderHom j).val < A'.len + 1 ↔
      j.val < A.len + 1 := by
  rw [tensorHomOf_toOrderHom_val]
  let k : Fin ((A.len + 1) + (B.len + 1)) :=
    j.cast (Nat.succ_add A.len (B.len + 1)).symm
  have hj : j = k.cast (Nat.succ_add A.len (B.len + 1)) := rfl
  change (Fin.addCases (motive := fun _ ↦ Fin ((A'.len + 1) + (B'.len + 1)))
    (fun i : Fin (A.len + 1) ↦ Fin.castAdd (B'.len + 1) (f.toOrderHom i))
    (fun i : Fin (B.len + 1) ↦ Fin.natAdd (A'.len + 1) (g.toOrderHom i)) k).val < A'.len + 1 ↔
    k.val < A.len + 1
  cases k using Fin.addCases with
  | left k =>
      simp
      exact ⟨fun _ => Fin.is_le _, fun _ => Fin.is_le _⟩
  | right k =>
      simp
      omega

/-- Consequently the cut is invariant under morphisms induced by ordinal-sum
maps.  This is the component invariant in the pointwise Day-convolution
indexing category. -/
lemma ordinalSumCut_comp_tensorHomOf
    {U A B A' B' : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B)
    (f : A ⟶ A') (g : B ⟶ B') :
    ordinalSumCut (q ≫ AugmentedSimplexCategory.tensorHomOf f g) = ordinalSumCut q := by
  unfold ordinalSumCut
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change
    ((AugmentedSimplexCategory.tensorHomOf f g).toOrderHom (q.toOrderHom j)).val <
        A'.len + 1 ↔
      (q.toOrderHom j).val < A.len + 1
  exact tensorHomOf_apply_lt_iff f g (q.toOrderHom j)

/-- Restriction of an ordinal-sum simplex to its nonempty left block. -/
def ordinalSumCutLeft {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B)
    (hc : 0 < ordinalSumCut q) :
    SimplexCategory.mk (ordinalSumCut q - 1) ⟶ A :=
  SimplexCategory.mkHom
    { toFun := fun j ↦ by
        have hj : j.val < ordinalSumCut q := by
          have hj' := j.isLt
          change j.val < ordinalSumCut q - 1 + 1 at hj'
          omega
        have hjU : j.val < U.len + 1 := lt_of_lt_of_le hj (ordinalSumCut_le q)
        exact ⟨(q.toOrderHom ⟨j.val, hjU⟩).val, by
          rw [← lt_ordinalSumCut_iff q ⟨j.val, hjU⟩]
          exact hj⟩
      monotone' := by
        intro j k hjk
        exact q.toOrderHom.monotone hjk }

/-- Restriction of an ordinal-sum simplex to its nonempty right block. -/
def ordinalSumCutRight {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B)
    (hc : ordinalSumCut q < U.len + 1) :
    SimplexCategory.mk (U.len - ordinalSumCut q) ⟶ B :=
  SimplexCategory.mkHom
    { toFun := fun j ↦ by
        have hj := j.isLt
        change j.val < U.len - ordinalSumCut q + 1 at hj
        exact ⟨(q.toOrderHom
            ⟨ordinalSumCut q + j.val, by omega⟩).val - (A.len + 1), by
          have hq := (q.toOrderHom
            ⟨ordinalSumCut q + j.val, by omega⟩).isLt
          have hq' :
              (q.toOrderHom ⟨ordinalSumCut q + j.val, by omega⟩).val <
                A.len + B.len + 2 := by
            change (q.toOrderHom
              ⟨ordinalSumCut q + j.val, by omega⟩).val < A.len + B.len + 2 at hq
            exact hq
          omega⟩
      monotone' := by
        intro j k hjk
        have hj := j.isLt
        have hk := k.isLt
        change j.val < U.len - ordinalSumCut q + 1 at hj
        change k.val < U.len - ordinalSumCut q + 1 at hk
        have hjk' : j.val ≤ k.val := hjk
        have hq := q.toOrderHom.monotone
          (show (⟨ordinalSumCut q + j.val, by omega⟩ : Fin (U.len + 1)) ≤
            ⟨ordinalSumCut q + k.val, by omega⟩ from Nat.add_le_add_left hjk' _)
        exact Nat.sub_le_sub_right hq (A.len + 1) }

lemma ordinalSumCutLeft_apply {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B)
    (hc : 0 < ordinalSumCut q)
    (j : Fin ((SimplexCategory.mk (ordinalSumCut q - 1)).len + 1)) :
    (ordinalSumCutLeft q hc).toOrderHom j =
      ⟨(q.toOrderHom ⟨j.val, by
        have hj := j.isLt
        change j.val < ordinalSumCut q - 1 + 1 at hj
        exact lt_of_lt_of_le (by omega) (ordinalSumCut_le q)⟩).val, by
        have hj : j.val < ordinalSumCut q := by
          have hj' := j.isLt
          change j.val < ordinalSumCut q - 1 + 1 at hj'
          omega
        rw [← lt_ordinalSumCut_iff q ⟨j.val, lt_of_lt_of_le hj (ordinalSumCut_le q)⟩]
        exact hj⟩ := by
  apply Fin.ext
  rfl

lemma ordinalSumCutRight_apply {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B)
    (hc : ordinalSumCut q < U.len + 1)
    (j : Fin ((SimplexCategory.mk (U.len - ordinalSumCut q)).len + 1)) :
    ((ordinalSumCutRight q hc).toOrderHom j).val =
      (q.toOrderHom ⟨ordinalSumCut q + j.val, by
        have hj := j.isLt
        change j.val < U.len - ordinalSumCut q + 1 at hj
        omega⟩).val - (A.len + 1) := by
  rfl

/-- The augmented finite ordinal having exactly `k` vertices. -/
def augmentedSimplexOfCard : ℕ → AugmentedSimplexCategory
  | 0 => WithInitial.star
  | k + 1 => WithInitial.of (SimplexCategory.mk k)

/-- The two cut blocks concatenate back to the original source ordinal. -/
lemma ordinalSumCut_tensorObj_eq {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B) :
    AugmentedSimplexCategory.tensorObj
        (augmentedSimplexOfCard (ordinalSumCut q))
        (augmentedSimplexOfCard (U.len + 1 - ordinalSumCut q)) =
      WithInitial.of U := by
  have hc := ordinalSumCut_le q
  by_cases h0 : ordinalSumCut q = 0
  · rw [h0]
    simp [augmentedSimplexOfCard, AugmentedSimplexCategory.tensorObj]
  by_cases htop : ordinalSumCut q = U.len + 1
  · rw [htop]
    simp [augmentedSimplexOfCard, AugmentedSimplexCategory.tensorObj]
  obtain ⟨c, hcEq⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hcEq]
  have hr : 0 < U.len + 1 - (c + 1) := by omega
  obtain ⟨r, hrEq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [hrEq]
  simp only [augmentedSimplexOfCard, AugmentedSimplexCategory.tensorObj]
  congr 2
  apply SimplexCategory.ext
  simp only []
  omega

/-- The canonical ordinal-sum decomposition map determined by the cut. -/
def ordinalSumCutDecomposition {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B) :
    WithInitial.of U ⟶
      AugmentedSimplexCategory.tensorObj
        (augmentedSimplexOfCard (ordinalSumCut q))
        (augmentedSimplexOfCard (U.len + 1 - ordinalSumCut q)) :=
  eqToHom (ordinalSumCut_tensorObj_eq q).symm

/-- The left projection from the canonical cut block to the original left
ordinal, including the empty-block case. -/
def ordinalSumCutLeftAugmented {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B) :
    augmentedSimplexOfCard (ordinalSumCut q) ⟶ WithInitial.of A :=
  match hc : ordinalSumCut q with
  | 0 => WithInitial.starInitial.to _
  | c + 1 => AugmentedSimplexCategory.inclusion.map
      (eqToHom (by
          apply SimplexCategory.ext
          simp only []
          omega) ≫
        ordinalSumCutLeft q (by omega))

/-- The right projection from the canonical cut block to the original right
ordinal, including the empty-block case. -/
def ordinalSumCutRightAugmented {U A B : SimplexCategory}
    (q : U ⟶ AugmentedSimplexCategory.tensorObjOf A B) :
    augmentedSimplexOfCard (U.len + 1 - ordinalSumCut q) ⟶ WithInitial.of B :=
  match hr : U.len + 1 - ordinalSumCut q with
  | 0 => WithInitial.starInitial.to _
  | r + 1 => AugmentedSimplexCategory.inclusion.map
      (eqToHom (by
          apply SimplexCategory.ext
          have hc := ordinalSumCut_le q
          simp only []
          omega) ≫
        ordinalSumCutRight q (by
          have hc := ordinalSumCut_le q
          omega))

/-- The distinguished object in the pointwise Kan-extension category computing
Day convolution in augmented degree `-1`. -/
def tensorCostructuredStar :
    CostructuredArrow
      (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ)
      (Opposite.op WithInitial.star) :=
  CostructuredArrow.mk (Y :=
    (Opposite.op WithInitial.star, Opposite.op WithInitial.star)) (𝟙 _)

/-- The pair `(star, star)` is terminal in the category computing the
augmented-degree value of Day convolution. -/
def tensorCostructuredStarIsTerminal : Limits.IsTerminal tensorCostructuredStar := by
  apply Limits.IsTerminal.ofUniqueHom
    (fun s ↦ CostructuredArrow.homMk
        ((WithInitial.starInitial.to s.left.1.unop).op ×ₘ
          (WithInitial.starInitial.to s.left.2.unop).op) (by
            apply Quiver.Hom.unop_inj
            apply WithInitial.starInitial.hom_ext))
  intro s f
  apply CostructuredArrow.hom_ext
  ext
  · apply WithInitial.starInitial.hom_ext
  · apply WithInitial.starInitial.hom_ext

/-- The augmented-degree value of the canonical singleton augmentation is a
terminal set. -/
def emptyAugmentationStarIsTerminal (X : SSet.{u}) :
    Limits.IsTerminal
      ((emptyAugmentation.{u}.obj X).obj (Opposite.op WithInitial.star)) := by
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let e : E.functor.obj (E.inverse.obj (terminalAugmentedSSet.obj X)) ≅
      terminalAugmentedSSet.obj X := E.counitIso.app _
  exact Limits.IsTerminal.ofIso Limits.terminalIsTerminal
    (SimplicialObject.Augmented.point.mapIso e).symm

/-- The chosen Day convolution on augmented simplicial sets. -/
@[implicit_reducible]
def augmentedDayConvolution (X Y : AugmentedSSet.{u}) :
    CategoryTheory.MonoidalCategory.DayConvolution X Y where
  convolution :=
    (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ).leftKanExtension
      (X ⊠ Y)
  unit :=
    (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ).leftKanExtensionUnit
      (X ⊠ Y)
  isPointwiseLeftKanExtensionUnit :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _

/-- Day convolution of two singleton-augmented simplicial sets again has a
terminal augmented-degree value. -/
def augmentedDayConvolutionStarIsTerminal (X Y : SSet.{u}) :
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y)
    Limits.IsTerminal
      ((CategoryTheory.MonoidalCategory.DayConvolution.convolution
        (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y)).obj
          (Opposite.op WithInitial.star)) := by
  let F := emptyAugmentation.{u}.obj X
  let G := emptyAugmentation.{u}.obj Y
  letI := augmentedDayConvolution F G
  let T := CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ
  let D := CostructuredArrow.proj T (Opposite.op WithInitial.star) ⋙ (F ⊠ G)
  let e₁ := T.leftKanExtensionObjIsoColimit (F ⊠ G)
    (Opposite.op WithInitial.star)
  let e₂ : Limits.colimit D ≅ D.obj tensorCostructuredStar :=
    Limits.IsColimit.coconePointUniqueUpToIso (Limits.colimit.isColimit D)
      (Limits.colimitOfDiagramTerminal tensorCostructuredStarIsTerminal D)
  let uF : Unique (F.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal X)
  let uG : Unique (G.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal Y)
  let uprod : Unique (F.obj (Opposite.op WithInitial.star) ×
      G.obj (Opposite.op WithInitial.star)) :=
    { default := (uF.default, uG.default)
      uniq := fun p ↦ Prod.ext (uF.uniq p.1) (uG.uniq p.2) }
  let hprod : Limits.IsTerminal (D.obj tensorCostructuredStar) := by
    change Limits.IsTerminal
      (F.obj (Opposite.op WithInitial.star) ×
        G.obj (Opposite.op WithInitial.star))
    exact (Limits.Types.isTerminalEquivUnique _).symm uprod
  exact Limits.IsTerminal.ofIso hprod (e₁ ≪≫ e₂).symm

/-- The join of two simplicial sets. -/
def simplicialJoin (X Y : SSet.{u}) : SSet.{u} :=
  letI := augmentedDayConvolution.{u}
    (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y)
  forgetAugmentation.{u}.obj
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y))

/-- The augmented Day convolution of singleton augmentations is the singleton
augmentation of its ordinary restriction. -/
def convolutionSingletonAugmentationIso (X Y : SSet.{u}) :
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y)
    emptyAugmentation.{u}.obj (simplicialJoin X Y) ≅
      CategoryTheory.MonoidalCategory.DayConvolution.convolution
        (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y) := by
  let F := emptyAugmentation.{u}.obj X
  let G := emptyAugmentation.{u}.obj Y
  letI := augmentedDayConvolution F G
  let H := CategoryTheory.MonoidalCategory.DayConvolution.convolution F G
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let hH := augmentedDayConvolutionStarIsTerminal X Y
  let uH : Unique (H.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) hH
  let e : terminalAugmentedSSet.obj (simplicialJoin X Y) ≅ E.functor.obj H :=
    Comma.isoMk (Iso.refl _) (Limits.terminalIsTerminal.uniqueUpToIso hH) (by
      apply NatTrans.ext
      funext j
      apply ConcreteCategory.hom_ext
      intro x
      change (_ : H.obj (Opposite.op WithInitial.star)) = _
      exact (uH.uniq _).trans (uH.uniq _).symm)
  exact E.inverse.mapIso e ≪≫ (E.unitIso.app H).symm

scoped infixr:70 " ⋆ˢ " => simplicialJoin

/-- Functoriality of the simplicial join in both variables. -/
def simplicialJoinMap {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') : X ⋆ˢ Y ⟶ X' ⋆ˢ Y' := by
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Y)
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj X') (emptyAugmentation.{u}.obj Y')
  exact Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op
    (CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map f) (emptyAugmentation.{u}.map g))

/-- Include the right factor into a simplicial join. -/
def simplicialJoinRightInclusion (X Y : SSet.{u}) : Y ⟶ simplicialJoin X Y := by
  let F := emptyAugmentation.{u}.obj X
  let G := emptyAugmentation.{u}.obj Y
  letI := augmentedDayConvolution F G
  letI : Unique (F.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal X)
  refine
    { app := fun U ↦ by
        change G.obj (AugmentedSimplexCategory.inclusion.op.obj U) ⟶
          (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).obj
            (AugmentedSimplexCategory.inclusion.op.obj U)
        exact ConcreteCategory.ofHom (TypeCat.Fun.mk (fun y ↦
          let y' : G.obj (AugmentedSimplexCategory.inclusion.op.obj U) := y
          let input : (F ⊠ G).obj (Opposite.op WithInitial.star,
              AugmentedSimplexCategory.inclusion.op.obj U) := by
            change F.obj (Opposite.op WithInitial.star) ×
              G.obj (AugmentedSimplexCategory.inclusion.op.obj U)
            exact (default, y')
          (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
            (Opposite.op WithInitial.star,
              AugmentedSimplexCategory.inclusion.op.obj U) input))
      naturality := ?_ }
  intro U V f
  apply ConcreteCategory.hom_ext
  intro y
  let fg : (Opposite.op WithInitial.star,
      AugmentedSimplexCategory.inclusion.op.obj U) ⟶
      (Opposite.op WithInitial.star,
        AugmentedSimplexCategory.inclusion.op.obj V) :=
    𝟙 (Opposite.op (WithInitial.star : AugmentedSimplexCategory)) ×ₘ
      AugmentedSimplexCategory.inclusion.op.map f
  have h := (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).naturality fg
  let input : (F ⊠ G).obj (Opposite.op WithInitial.star,
      AugmentedSimplexCategory.inclusion.op.obj U) := by
    change F.obj (Opposite.op WithInitial.star) ×
      G.obj (AugmentedSimplexCategory.inclusion.op.obj U)
    exact (default, y)
  exact ConcreteCategory.congr_hom h input

/-- Include the left factor into a simplicial join. -/
def simplicialJoinLeftInclusion (X Y : SSet.{u}) : X ⟶ simplicialJoin X Y := by
  let F := emptyAugmentation.{u}.obj X
  let G := emptyAugmentation.{u}.obj Y
  letI := augmentedDayConvolution F G
  letI : Unique (G.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Y)
  refine
    { app := fun U ↦ by
        change F.obj (AugmentedSimplexCategory.inclusion.op.obj U) ⟶
          (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G).obj
            (AugmentedSimplexCategory.inclusion.op.obj U)
        exact ConcreteCategory.ofHom (TypeCat.Fun.mk (fun x ↦
          let x' : F.obj (AugmentedSimplexCategory.inclusion.op.obj U) := x
          let input : (F ⊠ G).obj (AugmentedSimplexCategory.inclusion.op.obj U,
              Opposite.op WithInitial.star) := by
            change F.obj (AugmentedSimplexCategory.inclusion.op.obj U) ×
              G.obj (Opposite.op WithInitial.star)
            exact (x', default)
          (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
            (AugmentedSimplexCategory.inclusion.op.obj U,
              Opposite.op WithInitial.star) input))
      naturality := ?_ }
  intro U V f
  apply ConcreteCategory.hom_ext
  intro x
  let fg : (AugmentedSimplexCategory.inclusion.op.obj U,
      Opposite.op WithInitial.star) ⟶
      (AugmentedSimplexCategory.inclusion.op.obj V,
        Opposite.op WithInitial.star) :=
    AugmentedSimplexCategory.inclusion.op.map f ×ₘ
      𝟙 (Opposite.op (WithInitial.star : AugmentedSimplexCategory))
  have h := (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).naturality fg
  let input : (F ⊠ G).obj (AugmentedSimplexCategory.inclusion.op.obj U,
      Opposite.op WithInitial.star) := by
    change F.obj (AugmentedSimplexCategory.inclusion.op.obj U) ×
      G.obj (Opposite.op WithInitial.star)
    exact (x, default)
  exact ConcreteCategory.congr_hom h input

/-- The ordinal embedding of the right block in a representable join. -/
def standardJoinRightOperator (m n : ℕ) :=
  SimplexCategory.mkHom
    ({ toFun := fun i : Fin (n + 1) ↦ ⟨m + 1 + i.val, by omega⟩
       monotone' := by
        intro i j hij
        simpa only [Fin.le_def] using Nat.add_le_add_left hij (m + 1) } :
      Fin (n + 1) →o Fin (m + n + 2))

/-- The ordinal embedding of the left block in a representable join. -/
def standardJoinLeftOperator (m n : ℕ) :=
  SimplexCategory.mkHom
    ({ toFun := fun i : Fin (m + 1) ↦ ⟨i.val, by omega⟩
       monotone' := by
        intro i j hij
        simpa only [Fin.le_def] using hij } :
      Fin (m + 1) →o Fin (m + n + 2))

/-- Extending a standard simplex to augmented degree is the augmented
representable at the same finite ordinal. -/
def emptyAugmentationStdSimplexIso (n : SimplexCategory) :
    emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n) ≅
      (CategoryTheory.uliftYoneda.{u}.obj
        (AugmentedSimplexCategory.inclusion.obj n) : AugmentedSSet.{u}) :=
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let R := E.functor.obj (CategoryTheory.uliftYoneda.{u}.obj
    (AugmentedSimplexCategory.inclusion.obj n))
  letI : Unique R.right :=
    { default := ULift.up (WithInitial.starInitial.to _)
      uniq := by
        intro x
        rcases x with ⟨x⟩
        apply ULift.ext
        apply WithInitial.starInitial.hom_ext }
  let hR : Limits.IsTerminal R.right :=
    (Limits.Types.isTerminalEquivUnique R.right).symm inferInstance
  let e : terminalAugmentedSSet.obj (SSet.stdSimplex.obj n) ≅
      R :=
    Comma.isoMk (Iso.refl _)
      (Limits.terminalIsTerminal.uniqueUpToIso hR) (by
        apply NatTrans.ext
        funext j
        apply ConcreteCategory.hom_ext
        intro x
        change (_ : R.right) = _
        exact (this.uniq _).trans (this.uniq _).symm)
  E.inverse.mapIso e ≪≫ (E.unitIso.app _).symm

set_option backward.isDefEq.respectTransparency false in
lemma emptyAugmentationStdSimplexIso_naturality
    {m n : SimplexCategory} (f : m ⟶ n) :
    emptyAugmentation.{u}.map (SSet.stdSimplex.map f) ≫
        (emptyAugmentationStdSimplexIso.{u} n).hom =
      (emptyAugmentationStdSimplexIso.{u} m).hom ≫
        CategoryTheory.uliftYoneda.{u}.map
          (AugmentedSimplexCategory.inclusion.map f) := by
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  apply E.functor.map_injective
  apply CommaMorphism.ext
  · rfl
  · apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    apply WithInitial.starInitial.hom_ext

/-- The product representable, written on the product of opposite categories
used by the Day convolution API. -/
@[reducible]
def productULiftYoneda (x y : AugmentedSimplexCategory) :
    AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ ⥤ Type u where
  obj z := ULift ((z.1.unop ⟶ x) × (z.2.unop ⟶ y))
  map {X Y} f := ConcreteCategory.ofHom (TypeCat.Fun.mk fun p :
      ULift.{u} ((X.1.unop ⟶ x) × (X.2.unop ⟶ y)) ↦
    (ULift.up (f.1.unop ≫ p.down.1, f.2.unop ≫ p.down.2) :
      ULift.{u} ((Y.1.unop ⟶ x) × (Y.2.unop ⟶ y))))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨⟨a, b⟩⟩
    ext <;> simp
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨⟨a, b⟩⟩
    ext <;> simp [Category.assoc]

/-- The external product of two representables is the product representable. -/
def externalProductULiftYonedaIso (x y : AugmentedSimplexCategory) :
    (CategoryTheory.uliftYoneda.{u}.obj x ⊠
      CategoryTheory.uliftYoneda.{u}.obj y) ≅ productULiftYoneda.{u} x y :=
  NatIso.ofComponents (fun z ↦ Equiv.toIso
    { toFun := fun p ↦ ULift.up (p.1.down, p.2.down)
      invFun := fun p ↦ (ULift.up p.down.1, ULift.up p.down.2)
      left_inv := by rintro ⟨⟨a⟩, ⟨b⟩⟩; rfl
      right_inv := by rintro ⟨⟨a, b⟩⟩; rfl }) (by
        intro z z' f
        rw [CategoryTheory.MonoidalCategory.externalProductBifunctor_obj_map]
        ext ⟨⟨a⟩, ⟨b⟩⟩ <;> rfl)

/-- The canonical multiplication map from the external product of two
representables to the representable at their ordinal sum. -/
def representableConvolutionUnit (x y : AugmentedSimplexCategory) :
    (CategoryTheory.uliftYoneda.{u}.obj x ⊠
      CategoryTheory.uliftYoneda.{u}.obj y) ⟶
      CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ ⋙
        CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y) where
  app z := ConcreteCategory.ofHom (TypeCat.Fun.mk fun p ↦
    (ULift.up (p.1.down ⊗ₘ p.2.down) :
      ULift.{u} (z.1.unop ⊗ z.2.unop ⟶ x ⊗ y)))
  naturality {z z'} f := by
    rw [CategoryTheory.MonoidalCategory.externalProductBifunctor_obj_map]
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨⟨a⟩, ⟨b⟩⟩
    apply ULift.ext
    change (f.1.unop ≫ a) ⊗ₘ (f.2.unop ≫ b) =
      (f.1 ⊗ₘ f.2).unop ≫ (a ⊗ₘ b)
    simp

/-- The same representable multiplication, obtained by precomposing the
Yoneda left-Kan-extension unit with the product/opposite equivalence. -/
def representableConvolutionUnitViaLan (x y : AugmentedSimplexCategory) :
    (CategoryTheory.prodOpEquiv (C := AugmentedSimplexCategory)
      (D := AugmentedSimplexCategory)).inverse ⋙
      CategoryTheory.uliftYoneda.{u}.obj (x, y) ⟶
      ((CategoryTheory.prodOpEquiv (C := AugmentedSimplexCategory)
        (D := AugmentedSimplexCategory)).inverse ⋙
        (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategory).op) ⋙
          CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y) :=
  Functor.whiskerLeft
      (CategoryTheory.prodOpEquiv (C := AugmentedSimplexCategory)
        (D := AugmentedSimplexCategory)).inverse
      (CategoryTheory.uliftYonedaMap.{u}
        (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategory) (x, y)) ≫
    (Functor.associator _ _ _).inv

theorem representableConvolutionUnitViaLan_isLeftKanExtension
    (x y : AugmentedSimplexCategory) :
    (CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y)).IsLeftKanExtension
      (representableConvolutionUnitViaLan.{u} x y) := by
  exact (Functor.isLeftKanExtension_iff_precomp
    (G := (CategoryTheory.prodOpEquiv (C := AugmentedSimplexCategory)
      (D := AugmentedSimplexCategory)).inverse)
    (α := CategoryTheory.uliftYonedaMap.{u}
      (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategory) (x, y))).mp
        (by infer_instance)

/-- The explicit product representable agrees with restriction of the
representable on the product category along `prodOpEquiv.inverse`. -/
def productULiftYonedaIsoViaProdOp (x y : AugmentedSimplexCategory) :
    productULiftYoneda.{u} x y ≅
      (CategoryTheory.prodOpEquiv (C := AugmentedSimplexCategory)
        (D := AugmentedSimplexCategory)).inverse ⋙
          CategoryTheory.uliftYoneda.{u}.obj (x, y) :=
  Iso.refl _

/-- Tensoring in the opposite augmented simplex category is ordinal sum
precomposed by the product/opposite equivalence. -/
def tensorOppositeIso :
    (CategoryTheory.prodOpEquiv (C := AugmentedSimplexCategory)
      (D := AugmentedSimplexCategory)).inverse ⋙
        (CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategory).op ≅
      CategoryTheory.MonoidalCategory.tensor AugmentedSimplexCategoryᵒᵖ :=
  Iso.refl _

/-- The canonical representable multiplication is a left Kan extension along
ordinal sum on the opposite augmented simplex category. -/
theorem representableConvolutionUnit_isLeftKanExtension
    (x y : AugmentedSimplexCategory) :
    (CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y)).IsLeftKanExtension
      (representableConvolutionUnit.{u} x y) := by
  let e :
      ((CategoryTheory.prodOpEquiv (C := AugmentedSimplexCategory)
        (D := AugmentedSimplexCategory)).inverse ⋙
          CategoryTheory.uliftYoneda.{u}.obj (x, y)) ≅
        (CategoryTheory.uliftYoneda.{u}.obj x ⊠
          CategoryTheory.uliftYoneda.{u}.obj y) :=
    (productULiftYonedaIsoViaProdOp.{u} x y).symm ≪≫
      (externalProductULiftYonedaIso.{u} x y).symm
  apply (Functor.isLeftKanExtension_iff_of_iso₂
    (representableConvolutionUnitViaLan.{u} x y)
    (representableConvolutionUnit.{u} x y) e (Iso.refl _) ?_).mp
  · exact representableConvolutionUnitViaLan_isLeftKanExtension.{u} x y
  · ext z p
    rcases p with ⟨p⟩
    apply ULift.ext
    rfl

/-- Day convolution of augmented representables is represented by ordinal sum. -/
@[implicit_reducible]
def representableDayConvolution (x y : AugmentedSimplexCategory) :
    CategoryTheory.MonoidalCategory.DayConvolution
      (CategoryTheory.uliftYoneda.{u}.obj x)
      (CategoryTheory.uliftYoneda.{u}.obj y) where
  convolution := CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y)
  unit := representableConvolutionUnit.{u} x y
  isPointwiseLeftKanExtensionUnit := by
    letI : (CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y)).IsLeftKanExtension
        (representableConvolutionUnit.{u} x y) :=
      representableConvolutionUnit_isLeftKanExtension.{u} x y
    exact Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On representables, the morphism induced by Day convolution is the
representable morphism induced by tensoring the indexing arrows. -/
theorem representableDayConvolution_map
    {x x' y y' : AugmentedSimplexCategory}
    (f : x ⟶ x') (g : y ⟶ y') :
    letI := representableDayConvolution.{u} x y
    letI := representableDayConvolution.{u} x' y'
    CategoryTheory.MonoidalCategory.DayConvolution.map
        (CategoryTheory.uliftYoneda.{u}.map f)
        (CategoryTheory.uliftYoneda.{u}.map g) =
      CategoryTheory.uliftYoneda.{u}.map (f ⊗ₘ g) := by
  letI := representableDayConvolution.{u} x y
  letI := representableDayConvolution.{u} x' y'
  letI : (CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y)).IsLeftKanExtension
      (representableConvolutionUnit.{u} x y) :=
    representableConvolutionUnit_isLeftKanExtension.{u} x y
  apply Functor.hom_ext_of_isLeftKanExtension _
    (representableConvolutionUnit.{u} x y)
  unfold CategoryTheory.MonoidalCategory.DayConvolution.map
  change representableConvolutionUnit.{u} x y ≫
      Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor _)
        (Functor.descOfIsLeftKanExtension
          (CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y))
          (representableConvolutionUnit.{u} x y)
          (CategoryTheory.uliftYoneda.{u}.obj (x' ⊗ y'))
          ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
              (CategoryTheory.uliftYoneda.{u}.map f ×ₘ
                CategoryTheory.uliftYoneda.{u}.map g) ≫
            representableConvolutionUnit.{u} x' y')) = _
  rw [Functor.descOfIsLeftKanExtension_fac]
  ext z p
  rcases p with ⟨p, q⟩
  apply ULift.ext
  simp only [representableConvolutionUnit, NatTrans.comp_app]
  change (CategoryTheory.MonoidalCategory.tensor _).map
      ((p.down ×ₘ q.down) ≫ (f ×ₘ g)) =
    (CategoryTheory.MonoidalCategory.tensor _).map (p.down ×ₘ q.down) ≫
      (CategoryTheory.MonoidalCategory.tensor _).map (f ×ₘ g)
  rw [Functor.map_comp]

theorem representableConvolutionUnit_naturality
    {x x' y y' : AugmentedSimplexCategory}
    (f : x ⟶ x') (g : y ⟶ y') :
    (CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
        (CategoryTheory.uliftYoneda.{u}.map f ×ₘ
          CategoryTheory.uliftYoneda.{u}.map g) ≫
      representableConvolutionUnit.{u} x' y' =
    representableConvolutionUnit.{u} x y ≫
      Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor _)
        (CategoryTheory.uliftYoneda.{u}.map (f ⊗ₘ g)) := by
  ext z p
  rcases p with ⟨p, q⟩
  apply ULift.ext
  simp only [representableConvolutionUnit, NatTrans.comp_app]
  change (CategoryTheory.MonoidalCategory.tensor _).map
      ((p.down ×ₘ q.down) ≫ (f ×ₘ g)) =
    (CategoryTheory.MonoidalCategory.tensor _).map (p.down ×ₘ q.down) ≫
      (CategoryTheory.MonoidalCategory.tensor _).map (f ×ₘ g)
  rw [Functor.map_comp]

/-- The chosen left-Kan Day convolution agrees with the representable at
ordinal sum whenever both inputs are representable. -/
def augmentedDayConvolutionRepresentablesIso (x y : AugmentedSimplexCategory) :
    letI := augmentedDayConvolution
      (CategoryTheory.uliftYoneda.{u}.obj x)
      (CategoryTheory.uliftYoneda.{u}.obj y)
    CategoryTheory.MonoidalCategory.DayConvolution.convolution
        (CategoryTheory.uliftYoneda.{u}.obj x)
        (CategoryTheory.uliftYoneda.{u}.obj y) ≅
      CategoryTheory.uliftYoneda.{u}.obj (x ⊗ y) :=
  let h := augmentedDayConvolution
    (CategoryTheory.uliftYoneda.{u}.obj x)
    (CategoryTheory.uliftYoneda.{u}.obj y)
  let h' := representableDayConvolution.{u} x y
  h.uniqueUpToIso h'

/-- Transport a Day convolution structure backwards along isomorphisms of its
two input functors. -/
@[implicit_reducible]
def dayConvolutionOfInputIsos
    {F F' G G' : AugmentedSSet.{u}} (eF : F ≅ F') (eG : G ≅ G')
    (h : CategoryTheory.MonoidalCategory.DayConvolution F' G') :
    CategoryTheory.MonoidalCategory.DayConvolution F G where
  convolution := h.convolution
  unit :=
    (CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
        (eF.hom ×ₘ eG.hom) ≫ h.unit
  isPointwiseLeftKanExtensionUnit := by
    let e := (CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).mapIso
      (eF.prod eG)
    have hlan : h.convolution.IsLeftKanExtension h.unit :=
      h.isPointwiseLeftKanExtensionUnit.isLeftKanExtension
    have hlan' : h.convolution.IsLeftKanExtension
        (e.hom ≫ h.unit) := by
      exact (Functor.isLeftKanExtension_iff_of_iso₂ h.unit (e.hom ≫ h.unit)
        e.symm (Iso.refl _) (by simp)).mp hlan
    letI : h.convolution.IsLeftKanExtension
        ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
          (eF.hom ×ₘ eG.hom) ≫ h.unit) := hlan'
    exact Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _

/-- A representable model for the Day convolution of two augmented standard
simplices. -/
@[implicit_reducible]
def standardSimplexDayConvolution (m n : SimplexCategory) :=
  dayConvolutionOfInputIsos
    (emptyAugmentationStdSimplexIso.{u} m)
    (emptyAugmentationStdSimplexIso.{u} n)
    (representableDayConvolution.{u}
      (AugmentedSimplexCategory.inclusion.obj m)
      (AugmentedSimplexCategory.inclusion.obj n))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem standardSimplexDayConvolution_map
    {m m' n n' : SimplexCategory} (f : m ⟶ m') (g : n ⟶ n') :
    letI := standardSimplexDayConvolution.{u} m n
    letI := standardSimplexDayConvolution.{u} m' n'
    CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.{u}.map (SSet.stdSimplex.map f))
        (emptyAugmentation.{u}.map (SSet.stdSimplex.map g)) =
      CategoryTheory.uliftYoneda.{u}.map
        (AugmentedSimplexCategory.inclusion.map f ⊗ₘ
          AugmentedSimplexCategory.inclusion.map g) := by
  letI := standardSimplexDayConvolution.{u} m n
  letI := standardSimplexDayConvolution.{u} m' n'
  apply Functor.hom_ext_of_isLeftKanExtension _
    (CategoryTheory.MonoidalCategory.DayConvolution.unit
      (emptyAugmentation.obj (SSet.stdSimplex.obj m))
      (emptyAugmentation.obj (SSet.stdSimplex.obj n)))
  unfold CategoryTheory.MonoidalCategory.DayConvolution.map
  rw [Functor.descOfIsLeftKanExtension_fac]
  change
    (CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
        (emptyAugmentation.map (SSet.stdSimplex.map f) ×ₘ
          emptyAugmentation.map (SSet.stdSimplex.map g)) ≫
      ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
          ((emptyAugmentationStdSimplexIso.{u} m').hom ×ₘ
            (emptyAugmentationStdSimplexIso.{u} n').hom) ≫
        representableConvolutionUnit _ _) =
    ((CategoryTheory.MonoidalCategory.externalProductBifunctor _ _ _).map
        ((emptyAugmentationStdSimplexIso.{u} m).hom ×ₘ
          (emptyAugmentationStdSimplexIso.{u} n).hom) ≫
      representableConvolutionUnit _ _) ≫
      Functor.whiskerLeft (CategoryTheory.MonoidalCategory.tensor _)
        (CategoryTheory.uliftYoneda.{u}.map
          (AugmentedSimplexCategory.inclusion.map f ⊗ₘ
            AugmentedSimplexCategory.inclusion.map g))
  have hfg :
      (emptyAugmentation.map (SSet.stdSimplex.map f) ×ₘ
          emptyAugmentation.map (SSet.stdSimplex.map g)) ≫
        ((emptyAugmentationStdSimplexIso.{u} m').hom ×ₘ
          (emptyAugmentationStdSimplexIso.{u} n').hom) =
      ((emptyAugmentationStdSimplexIso.{u} m).hom ×ₘ
          (emptyAugmentationStdSimplexIso.{u} n).hom) ≫
        (CategoryTheory.uliftYoneda.{u}.map
            (AugmentedSimplexCategory.inclusion.map f) ×ₘ
          CategoryTheory.uliftYoneda.{u}.map
            (AugmentedSimplexCategory.inclusion.map g)) := by
    ext <;> simp [emptyAugmentationStdSimplexIso_naturality]
  rw [← Category.assoc, ← Functor.map_comp, hfg, Functor.map_comp,
    Category.assoc, representableConvolutionUnit_naturality]
  simp only [Category.assoc]

/-- The chosen convolution of augmented standard simplices is the augmented
representable at their ordinal sum. -/
def augmentedDayConvolutionStdSimplexIso (m n : SimplexCategory) :
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj m))
      (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n))
    CategoryTheory.MonoidalCategory.DayConvolution.convolution
        (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj m))
        (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n)) ≅
      CategoryTheory.uliftYoneda.{u}.obj
        (AugmentedSimplexCategory.inclusion.obj m ⊗
          AugmentedSimplexCategory.inclusion.obj n) :=
  let h := augmentedDayConvolution
    (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj m))
    (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n))
  let h' := standardSimplexDayConvolution.{u} m n
  h.uniqueUpToIso h'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem augmentedDayConvolutionStdSimplexIso_naturality
    {m m' n n' : SimplexCategory} (f : m ⟶ m') (g : n ⟶ n') :
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj m))
      (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n))
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj m'))
      (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n'))
    CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.{u}.map (SSet.stdSimplex.map f))
        (emptyAugmentation.{u}.map (SSet.stdSimplex.map g)) ≫
      (augmentedDayConvolutionStdSimplexIso.{u} m' n').hom =
    (augmentedDayConvolutionStdSimplexIso.{u} m n).hom ≫
      CategoryTheory.uliftYoneda.{u}.map
        (AugmentedSimplexCategory.inclusion.map f ⊗ₘ
          AugmentedSimplexCategory.inclusion.map g) := by
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj m))
    (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n))
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj m'))
    (emptyAugmentation.{u}.obj (SSet.stdSimplex.obj n'))
  apply Functor.hom_ext_of_isLeftKanExtension _
    (CategoryTheory.MonoidalCategory.DayConvolution.unit
      (emptyAugmentation.obj (SSet.stdSimplex.obj m))
      (emptyAugmentation.obj (SSet.stdSimplex.obj n)))
  unfold CategoryTheory.MonoidalCategory.DayConvolution.map
  rw [Functor.whiskerLeft_comp, ← Category.assoc,
    Functor.descOfIsLeftKanExtension_fac]
  simp only [augmentedDayConvolutionStdSimplexIso]
  slice_lhs 2 3 =>
    rw [CategoryTheory.MonoidalCategory.DayConvolution.unit_uniqueUpToIso_hom]
  rw [Functor.whiskerLeft_comp]
  slice_rhs 1 2 =>
    rw [CategoryTheory.MonoidalCategory.DayConvolution.unit_uniqueUpToIso_hom]
  rw [← standardSimplexDayConvolution_map f g]
  unfold CategoryTheory.MonoidalCategory.DayConvolution.map
  symm
  apply Functor.descOfIsLeftKanExtension_fac

/-- Restricting the preceding augmented isomorphism gives the representable
calculation for the ordinary simplicial join. -/
def simplicialJoinStdSimplexIsoRaw (m n : SimplexCategory) :
    simplicialJoin (SSet.stdSimplex.obj m) (SSet.stdSimplex.obj n) ≅
      forgetAugmentation.{u}.obj
        (CategoryTheory.uliftYoneda.{u}.obj
          (AugmentedSimplexCategory.inclusion.obj m ⊗
            AugmentedSimplexCategory.inclusion.obj n)) :=
  forgetAugmentation.{u}.mapIso (augmentedDayConvolutionStdSimplexIso.{u} m n)

theorem simplicialJoinStdSimplexIsoRaw_naturality
    {m m' n n' : SimplexCategory} (f : m ⟶ m') (g : n ⟶ n') :
    simplicialJoinMap (SSet.stdSimplex.map f) (SSet.stdSimplex.map g) ≫
        (simplicialJoinStdSimplexIsoRaw.{u} m' n').hom =
      (simplicialJoinStdSimplexIsoRaw.{u} m n).hom ≫
        forgetAugmentation.{u}.map
          (CategoryTheory.uliftYoneda.{u}.map
            (AugmentedSimplexCategory.inclusion.map f ⊗ₘ
              AugmentedSimplexCategory.inclusion.map g)) := by
  convert congrArg (fun k ↦ forgetAugmentation.{u}.map k)
      (augmentedDayConvolutionStdSimplexIso_naturality.{u} f g) using 1 <;>
    rfl

/-- Naturality for a right-block coface, the form used in the join-horn
filtration. -/
theorem simplicialJoinStdSimplexIsoRaw_naturality_rightCoface
    (m n : ℕ) (j : Fin (n + 2)) :
    simplicialJoinMap (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
        (simplicialJoinStdSimplexIsoRaw.{u}
          (SimplexCategory.mk m) (SimplexCategory.mk (n + 1))).hom =
      (simplicialJoinStdSimplexIsoRaw.{u}
          (SimplexCategory.mk m) (SimplexCategory.mk n)).hom ≫
        forgetAugmentation.{u}.map
          (CategoryTheory.uliftYoneda.{u}.map
            (AugmentedSimplexCategory.inclusion.map (𝟙 _) ⊗ₘ
              AugmentedSimplexCategory.inclusion.map
                (SimplexCategory.δ j))) := by
  simpa using simplicialJoinStdSimplexIsoRaw_naturality.{u}
    (𝟙 (SimplexCategory.mk m)) (SimplexCategory.δ j)

lemma augmentedInclusion_tensor_rightCoface (m n : ℕ) (j : Fin (n + 2)) :
    AugmentedSimplexCategory.inclusion.map (𝟙 (SimplexCategory.mk m)) ⊗ₘ
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ j) =
      AugmentedSimplexCategory.inclusion.map
        (SimplexCategory.δ
          (⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3))) := by
  change AugmentedSimplexCategory.tensorHomOf (𝟙 (SimplexCategory.mk m))
      (SimplexCategory.δ j) = _
  apply SimplexCategory.Hom.ext
  ext k
  change Fin (m + n + 2) at k
  by_cases hk : k.val < m + 1
  · have hkm : k.val ≤ m := by omega
    have hlt : k.castSucc <
        (⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)) := by
      apply Fin.mk_lt_mk.mpr
      omega
    rw [tensorHomOf_toOrderHom_val]
    change _ =
      ((⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)).succAbove k).val
    simp [Fin.addCases, Fin.succAbove, hkm, hlt]
  · let b : Fin (n + 1) := ⟨k.val - (m + 1), by omega⟩
    have hkm : ¬ k.val ≤ m := by omega
    have hbval : b.castSucc.val = k.val - (m + 1) := rfl
    have hkval : k.castSucc.val = k.val := rfl
    have hcastval : (Fin.cast (by omega) k :
        Fin ((m + 1) + (n + 1))).val = k.val := rfl
    let kc : Fin ((n + 1) + (m + 1)) := Fin.cast (by omega) k
    have hkc : kc.val = k.val := rfl
    have hkcast : m + 1 ≤ kc.val := by
      simpa [kc] using (Nat.le_of_not_gt hk)
    have hsubFin :
        (Fin.subNat (m + 1) kc hkcast : Fin (n + 1)) = b := by
      apply Fin.ext
      change kc.val - (m + 1) = k.val - (m + 1)
      rw [hkc]
    dsimp [kc] at hsubFin
    by_cases hb : b.castSucc < j
    · have hb' : k.val - (m + 1) < j.val := by
        exact Fin.mk_lt_mk.mp hb
      have hlt : k.castSucc <
          (⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)) := by
        apply Fin.mk_lt_mk.mpr
        omega
      rw [tensorHomOf_toOrderHom_val]
      change _ =
        ((⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)).succAbove k).val
      have hδb : ((SimplexCategory.δ j).toOrderHom b).val = b.val := by
        change (j.succAbove b).val = b.val
        rw [Fin.succAbove_of_castSucc_lt j b hb]
        rfl
      rw [Fin.succAbove_of_castSucc_lt _ k hlt]
      simp [Fin.addCases, hk, hsubFin, hδb, b]
      omega
    · have hb' : ¬ k.val - (m + 1) < j.val := by
        simpa [b, Fin.lt_def] using hb
      have hlt : ¬ k.castSucc <
          (⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)) := by
        simp only [Fin.lt_def]
        omega
      rw [tensorHomOf_toOrderHom_val]
      change _ =
        ((⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)).succAbove k).val
      have hδb : ((SimplexCategory.δ j).toOrderHom b).val = b.val + 1 := by
        change (j.succAbove b).val = b.val + 1
        rw [Fin.succAbove_of_le_castSucc j b (not_lt.mp hb)]
        rfl
      rw [Fin.succAbove_of_le_castSucc _ k (not_lt.mp hlt)]
      simp [Fin.addCases, hk, hsubFin, hδb, b]
      omega

/-- Restriction of an augmented representable at an ordinary simplex is the
ordinary standard simplex. -/
def forgetAugmentationULiftYonedaInclusionIso (n : SimplexCategory) :
    forgetAugmentation.{u}.obj
        (CategoryTheory.uliftYoneda.{u}.obj
          (AugmentedSimplexCategory.inclusion.obj n)) ≅
      SSet.stdSimplex.obj n :=
  Iso.refl _

lemma forgetAugmentationULiftYonedaInclusionIso_naturality
    {m n : SimplexCategory} (f : m ⟶ n) :
    forgetAugmentation.{u}.map
          (CategoryTheory.uliftYoneda.{u}.map
            (AugmentedSimplexCategory.inclusion.map f)) ≫
        (forgetAugmentationULiftYonedaInclusionIso.{u} n).hom =
      (forgetAugmentationULiftYonedaInclusionIso.{u} m).hom ≫
        SSet.stdSimplex.map f := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rcases x with ⟨x⟩
  rfl

/-- Join of standard simplices is the standard simplex on ordinal sum. -/
def simplicialJoinStdSimplexIso (m n : SimplexCategory) :
    simplicialJoin (SSet.stdSimplex.obj m) (SSet.stdSimplex.obj n) ≅
      SSet.stdSimplex.obj (AugmentedSimplexCategory.tensorObjOf m n) :=
  simplicialJoinStdSimplexIsoRaw.{u} m n ≪≫
    forgetAugmentationULiftYonedaInclusionIso.{u}
      (AugmentedSimplexCategory.tensorObjOf m n)

/-- Numerical form of `simplicialJoinStdSimplexIso`. -/
def simplicialJoinStdSimplexIsoNat (m n : ℕ) :
    simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ≅ Δ[m + n + 1] :=
  simplicialJoinStdSimplexIso.{u} (SimplexCategory.mk m) (SimplexCategory.mk n)

theorem simplicialJoinStdSimplexIsoNat_naturality_rightCoface
    (m n : ℕ) (j : Fin (n + 2)) :
    simplicialJoinMap (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
        (simplicialJoinStdSimplexIsoNat m (n + 1)).hom =
      (simplicialJoinStdSimplexIsoNat m n).hom ≫
        SSet.stdSimplex.map
          (SimplexCategory.δ
            (⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3))) := by
  unfold simplicialJoinStdSimplexIsoNat simplicialJoinStdSimplexIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    simplicialJoinStdSimplexIsoRaw_naturality_rightCoface]
  rw [augmentedInclusion_tensor_rightCoface]
  simp only [Category.assoc]
  apply (cancel_epi (simplicialJoinStdSimplexIsoRaw.{u}
    (SimplexCategory.mk m) (SimplexCategory.mk n)).hom).2
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rcases x with ⟨x⟩
  rfl

lemma stdSimplex_range_map_delta {n : ℕ} (j : Fin (n + 2)) :
    SSet.Subcomplex.range (SSet.stdSimplex.map (SimplexCategory.δ j) :
      (Δ[n] : SSet.{u}) ⟶ Δ[n + 1]) = SSet.stdSimplex.face {j}ᶜ := by
  rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv_map,
    ← SSet.stdSimplex.face_singleton_compl]

lemma representableJoin_rightCoface_range (m n : ℕ) (j : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinMap (𝟙 (Δ[m] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
          (simplicialJoinStdSimplexIsoNat m (n + 1)).hom) =
      SSet.stdSimplex.face
        ({(⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3))}ᶜ) := by
  rw [simplicialJoinStdSimplexIsoNat_naturality_rightCoface]
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top,
    SSet.Subcomplex.image_top, stdSimplex_range_map_delta]

lemma subcomplex_range_eq_of_precomp_iso {X Y Z : SSet.{u}}
    (e : X ⟶ Y) [IsIso e] (f : Y ⟶ Z) (g : X ⟶ Z) (h : e ≫ f = g) :
    SSet.Subcomplex.range f = SSet.Subcomplex.range g := by
  calc
    SSet.Subcomplex.range f = (⊤ : Y.Subcomplex).image f := by
      rw [SSet.Subcomplex.image_top]
    _ = (SSet.Subcomplex.range e).image f := by
      rw [SSet.Subcomplex.range_eq_top]
    _ = SSet.Subcomplex.range (e ≫ f) :=
      (SSet.Subcomplex.range_comp e f).symm
    _ = SSet.Subcomplex.range g := congrArg SSet.Subcomplex.range h

/-- A monomorphism of simplicial sets is canonically isomorphic to its range
through the range factorization. -/
noncomputable def simplicialSetIsoRangeOfMono {X Y : SSet.{u}}
    (f : X ⟶ Y) [Mono f] : X ≅ (SSet.Subcomplex.range f : SSet.{u}) := by
  let tr := SSet.Subcomplex.toRange f
  letI : Mono tr := mono_of_mono_fac (SSet.Subcomplex.toRange_ι f)
  letI : Epi tr := by
    rw [NatTrans.epi_iff_epi_app]
    intro U
    rw [epi_iff_surjective]
    rintro ⟨y, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  exact asIso tr

lemma toRange_naturality_of_comp {A B X : SSet.{u}}
    (u : A ⟶ B) (g : B ⟶ X) :
    u ≫ SSet.Subcomplex.toRange g =
      SSet.Subcomplex.toRange (u ≫ g) ≫
        SSet.Subcomplex.homOfLE (by
          rw [SSet.Subcomplex.range_comp]
          exact SSet.Subcomplex.image_le_range _ _) := by
  apply (cancel_mono (SSet.Subcomplex.range g).ι).mp
  simp only [Category.assoc, SSet.Subcomplex.toRange_ι,
    SSet.Subcomplex.homOfLE_ι]

lemma isColimit_range_desc_component {J : Type*} [Category J]
    {D : J ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (t : Cocone D) (j : J) :
    SSet.Subcomplex.range (c.ι.app j ≫ hc.desc t) =
      SSet.Subcomplex.range (t.ι.app j) := by
  exact congrArg SSet.Subcomplex.range (hc.fac t j)

lemma isColimit_desc_extend_self {J : Type*} [Category J]
    {D : J ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    {X : SSet.{u}} (f : c.pt ⟶ X) : hc.desc (c.extend f) = f := by
  apply hc.hom_ext
  intro j
  rw [hc.fac]
  rfl

/-! ## The paired simplices in the representable join-horn filtration -/

/-- Vertices in the first block selected by `T`. -/
def joinFirstVertices (m n : ℕ) (T : Finset (Fin (m + 1))) :
    Finset (Fin (m + n + 2)) :=
  T.map (Fin.castLEEmb (by omega))

/-- The complete second block of vertices. -/
def joinSecondVertices (m n : ℕ) : Finset (Fin (m + n + 2)) :=
  Finset.univ.map
    ⟨fun j : Fin (n + 1) ↦ ⟨m + 1 + j, by omega⟩, by
      intro a b h
      apply Fin.ext
      simpa using congrArg Fin.val h⟩

/-- Vertex set of the upper simplex in the pair indexed by `T`. -/
def joinSigmaOneVertices (m n : ℕ) (T : Finset (Fin (m + 1))) :
    Finset (Fin (m + n + 2)) :=
  joinFirstVertices m n T ∪ joinSecondVertices m n

/-- The shifted copy of the distinguished horn vertex. -/
def joinShiftedVertex (m n : ℕ) (i : Fin (n + 1)) : Fin (m + n + 2) :=
  ⟨m + 1 + i, by omega⟩

/-- Vertex set of the missing face paired with the upper simplex. -/
def joinSigmaZeroVertices (m n : ℕ) (i : Fin (n + 1))
    (T : Finset (Fin (m + 1))) : Finset (Fin (m + n + 2)) :=
  (joinSigmaOneVertices m n T).erase (joinShiftedVertex m n i)

lemma disjoint_joinFirstVertices_joinSecondVertices
    (m n : ℕ) (T : Finset (Fin (m + 1))) :
    Disjoint (joinFirstVertices m n T) (joinSecondVertices m n) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [joinFirstVertices, Finset.mem_map] at hx₁
  simp only [joinSecondVertices, Finset.mem_map, Finset.mem_univ, true_and] at hx₂
  obtain ⟨a, _, rfl⟩ := hx₁
  obtain ⟨b, hb⟩ := hx₂
  have := congrArg Fin.val hb
  simp at this
  omega

@[simp] lemma card_joinFirstVertices
    (m n : ℕ) (T : Finset (Fin (m + 1))) :
    (joinFirstVertices m n T).card = T.card := by
  simp [joinFirstVertices]

@[simp] lemma card_joinSecondVertices (m n : ℕ) :
    (joinSecondVertices m n).card = n + 1 := by
  simp [joinSecondVertices]

@[simp] lemma card_joinSigmaOneVertices
    (m n : ℕ) (T : Finset (Fin (m + 1))) :
    (joinSigmaOneVertices m n T).card = T.card + (n + 1) := by
  rw [joinSigmaOneVertices, Finset.card_union_of_disjoint
    (disjoint_joinFirstVertices_joinSecondVertices m n T)]
  simp

lemma joinShiftedVertex_mem_joinSigmaOneVertices
    (m n : ℕ) (i : Fin (n + 1)) (T : Finset (Fin (m + 1))) :
    joinShiftedVertex m n i ∈ joinSigmaOneVertices m n T := by
  simp [joinSigmaOneVertices, joinSecondVertices, joinShiftedVertex]

@[simp] lemma card_joinSigmaZeroVertices
    (m n : ℕ) (i : Fin (n + 1)) (T : Finset (Fin (m + 1))) :
    (joinSigmaZeroVertices m n i T).card = T.card + n := by
  rw [joinSigmaZeroVertices, Finset.card_erase_of_mem
    (joinShiftedVertex_mem_joinSigmaOneVertices m n i T),
    card_joinSigmaOneVertices]
  omega

/-- Ordered embedding classifying the upper simplex of the pair. -/
def joinSigmaOne (m n : ℕ) (T : Finset (Fin (m + 1))) :
    Fin (T.card + n + 1) ↪o Fin (m + n + 2) :=
  (joinSigmaOneVertices m n T).orderEmbOfFin (by
    rw [card_joinSigmaOneVertices]
    omega)

def explicitJoinSigmaOneFun (m n : ℕ) (T : Finset (Fin (m + 1)))
    (k : Fin (T.card + n + 1)) : Fin (m + n + 2) :=
  if h : k.val < T.card then
    Fin.castLE (by omega) (T.orderEmbOfFin rfl ⟨k.val, h⟩)
  else ⟨m + 1 + (k.val - T.card), by omega⟩

lemma explicitJoinSigmaOneFun_strictMono (m n : ℕ)
    (T : Finset (Fin (m + 1))) :
    StrictMono (explicitJoinSigmaOneFun m n T) := by
  intro a b hab
  simp only [Fin.lt_def] at hab ⊢
  simp only [explicitJoinSigmaOneFun]
  split_ifs with ha hb
  · exact (T.orderEmbOfFin rfl).strictMono hab
  · have hx : (T.orderEmbOfFin rfl ⟨a.val, ha⟩).val < m + 1 :=
      (T.orderEmbOfFin rfl ⟨a.val, ha⟩).isLt
    change (T.orderEmbOfFin rfl ⟨a.val, ha⟩).val <
      m + 1 + (b.val - T.card)
    omega
  · omega
  · change m + 1 + (a.val - T.card) < m + 1 + (b.val - T.card)
    omega

def explicitJoinSigmaOne (m n : ℕ) (T : Finset (Fin (m + 1))) :
    Fin (T.card + n + 1) ↪o Fin (m + n + 2) where
  toFun := explicitJoinSigmaOneFun m n T
  inj' := (explicitJoinSigmaOneFun_strictMono m n T).injective
  map_rel_iff' := (explicitJoinSigmaOneFun_strictMono m n T).le_iff_le

lemma explicitJoinSigmaOne_mem (m n : ℕ) (T : Finset (Fin (m + 1)))
    (k : Fin (T.card + n + 1)) :
    explicitJoinSigmaOne m n T k ∈ joinSigmaOneVertices m n T := by
  change explicitJoinSigmaOneFun m n T k ∈ joinSigmaOneVertices m n T
  simp only [explicitJoinSigmaOneFun]
  split_ifs with h
  · apply Finset.mem_union_left
    simp [joinFirstVertices]
  · apply Finset.mem_union_right
    simp only [joinSecondVertices, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨⟨k.val - T.card, by omega⟩, ?_⟩
    apply Fin.ext
    simp

lemma joinSigmaOne_eq_explicitJoinSigmaOne (m n : ℕ)
    (T : Finset (Fin (m + 1))) :
    joinSigmaOne m n T = explicitJoinSigmaOne m n T := by
  symm
  apply Finset.orderEmbOfFin_unique'
  exact explicitJoinSigmaOne_mem m n T

lemma joinSigmaOne_nth_second (m n : ℕ) (T : Finset (Fin (m + 1)))
    (i : Fin (n + 1)) :
    joinSigmaOne m n T ⟨T.card + i.val, by omega⟩ =
      joinShiftedVertex m n i := by
  rw [joinSigmaOne_eq_explicitJoinSigmaOne]
  simp [explicitJoinSigmaOne, explicitJoinSigmaOneFun, joinShiftedVertex]

/-- Ordered embedding classifying the missing distinguished face. -/
def joinSigmaZero (m n : ℕ) (i : Fin (n + 1))
    (T : Finset (Fin (m + 1))) :
    Fin (T.card + n) ↪o Fin (m + n + 2) :=
  (joinSigmaZeroVertices m n i T).orderEmbOfFin
    (card_joinSigmaZeroVertices m n i T)

/-- The upper simplex, regarded as a simplex of the ambient standard simplex. -/
def joinSigmaOneSimplex (m n : ℕ) (T : Finset (Fin (m + 1))) :
    (Δ[m + n + 1] : SSet.{u}) _⦋T.card + n⦌ :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.mkHom (joinSigmaOne m n T))

lemma joinSigmaOneFace_eq_ofSimplex (m n : ℕ)
    (T : Finset (Fin (m + 1))) :
    SSet.stdSimplex.face.{u} (joinSigmaOneVertices m n T) =
      SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T) := by
  rw [SSet.stdSimplex.face_eq_ofSimplex.{u}
    (joinSigmaOneVertices m n T) (T.card + n)
    ((joinSigmaOneVertices m n T).orderIsoOfFin (by
      rw [card_joinSigmaOneVertices]
      omega))]
  congr 1

/-- Local index of the distinguished second-block vertex in `σ₁(T)`. -/
def joinSigmaOneDistinguishedIndex {m : ℕ} (n : ℕ) (T : Finset (Fin (m + 1)))
    (i : Fin (n + 1)) : Fin (T.card + n + 1) :=
  ⟨T.card + i.val, by omega⟩

lemma joinSigmaOneDistinguishedIndex_pos {m n : ℕ}
    (T : Finset (Fin (m + 1))) (i : Fin (n + 1)) (hi : 0 < i) :
    0 < joinSigmaOneDistinguishedIndex n T i := by
  apply Fin.mk_lt_mk.mpr
  change 0 < T.card + i.val
  have := Fin.mk_lt_mk.mp hi
  omega

lemma joinSigmaOneDistinguishedIndex_lt_last {m n : ℕ}
    (T : Finset (Fin (m + 1))) (i : Fin (n + 1))
    (hi : i < Fin.last n) :
    joinSigmaOneDistinguishedIndex n T i < Fin.last (T.card + n) := by
  apply Fin.mk_lt_mk.mpr
  exact Nat.add_lt_add_left (Fin.mk_lt_mk.mp hi) _

/-- The face carried by `σ₁(T)` is representable. -/
def joinSigmaOneFaceIso (m n : ℕ) (T : Finset (Fin (m + 1))) :
    (Δ[T.card + n] : SSet.{u}) ≅
      SSet.stdSimplex.face (joinSigmaOneVertices m n T) :=
  SSet.stdSimplex.isoOfRepresentableBy
    (SSet.stdSimplex.faceRepresentableBy
      (joinSigmaOneVertices m n T) (T.card + n)
      ((joinSigmaOneVertices m n T).orderIsoOfFin (by
        rw [card_joinSigmaOneVertices]
        omega)))

/-- The distinguished horn transported into the ambient join simplex. -/
def joinSigmaOneHornMap (m n : ℕ) (T : Finset (Fin (m + 1)))
    (i : Fin (n + 1)) :
    (Λ[T.card + n, joinSigmaOneDistinguishedIndex n T i] : SSet.{u}) ⟶
      (Δ[m + n + 1] : SSet.{u}) :=
  (SSet.horn (T.card + n) (joinSigmaOneDistinguishedIndex n T i)).ι ≫
    (joinSigmaOneFaceIso m n T).hom ≫
    (SSet.stdSimplex.face (joinSigmaOneVertices m n T)).ι

def joinSigmaOneHornRange (m n : ℕ) (T : Finset (Fin (m + 1)))
    (i : Fin (n + 1)) :
    (Δ[m + n + 1] : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.range (joinSigmaOneHornMap m n T i)

noncomputable def joinSigmaOneHornIsoRange (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i : Fin (n + 1)) :
    (Λ[T.card + n, joinSigmaOneDistinguishedIndex n T i] : SSet.{u}) ≅
      (joinSigmaOneHornRange m n T i : SSet.{u}) := by
  letI : Mono (joinSigmaOneHornMap m n T i) := by
    dsimp [joinSigmaOneHornMap]
    infer_instance
  let tr : (Λ[T.card + n, joinSigmaOneDistinguishedIndex n T i] : SSet.{u}) ⟶
      (joinSigmaOneHornRange m n T i : SSet.{u}) :=
    SSet.Subcomplex.toRange (joinSigmaOneHornMap m n T i)
  letI : Mono tr :=
    mono_of_mono_fac (SSet.Subcomplex.toRange_ι (joinSigmaOneHornMap m n T i))
  letI : Epi tr := by
    rw [NatTrans.epi_iff_epi_app]
    intro U
    rw [epi_iff_surjective]
    rintro ⟨y, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  letI : IsIso tr :=
    isIso_of_mono_of_epi _
  exact asIso tr

lemma joinSigmaOneHornRange_eq_image (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i : Fin (n + 1)) :
    joinSigmaOneHornRange m n T i =
      (SSet.horn (T.card + n) (joinSigmaOneDistinguishedIndex n T i)).image
        ((joinSigmaOneFaceIso m n T).hom ≫
          (SSet.stdSimplex.face (joinSigmaOneVertices m n T)).ι) := by
  rw [joinSigmaOneHornRange, joinSigmaOneHornMap,
    SSet.Subcomplex.range_comp]
  congr 1
  exact Subfunctor.range_ι _

lemma joinSigmaOneHornRange_le_face (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i : Fin (n + 1)) :
    joinSigmaOneHornRange m n T i ≤
      SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T) := by
  rw [← joinSigmaOneFace_eq_ofSimplex]
  rw [joinSigmaOneHornRange, joinSigmaOneHornMap,
    SSet.Subcomplex.range_comp]
  rw [SSet.Subcomplex.image_comp]
  simpa using SSet.Subcomplex.image_le_range
    ((SSet.Subcomplex.range
      (SSet.horn (T.card + n) (joinSigmaOneDistinguishedIndex n T i)).ι).image
        (joinSigmaOneFaceIso m n T).hom)
    (SSet.stdSimplex.face (joinSigmaOneVertices m n T)).ι

def joinSigmaOneHornRangeToFace (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i : Fin (n + 1)) :
    (joinSigmaOneHornRange m n T i : SSet.{u}) ⟶
      (SSet.stdSimplex.face (joinSigmaOneVertices m n T) : SSet.{u}) :=
  SSet.Subcomplex.homOfLE (by
    rw [joinSigmaOneFace_eq_ofSimplex]
    exact joinSigmaOneHornRange_le_face m n T i)

noncomputable def joinSigmaOneHornArrowIso (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i : Fin (n + 1)) :
    Arrow.mk (SSet.horn (T.card + n)
      (joinSigmaOneDistinguishedIndex n T i)).ι ≅
      Arrow.mk (joinSigmaOneHornRangeToFace m n T i) := by
  refine Arrow.isoMk (joinSigmaOneHornIsoRange m n T i)
    (joinSigmaOneFaceIso m n T) ?_
  apply (cancel_mono
    (SSet.stdSimplex.face (joinSigmaOneVertices m n T)).ι).1
  change (SSet.Subcomplex.toRange (joinSigmaOneHornMap m n T i) ≫
      joinSigmaOneHornRangeToFace m n T i) ≫
      (SSet.stdSimplex.face (joinSigmaOneVertices m n T)).ι = _
  calc
    _ = SSet.Subcomplex.toRange (joinSigmaOneHornMap m n T i) ≫
        (joinSigmaOneHornRange m n T i).ι := by
      dsimp [joinSigmaOneHornRangeToFace]
      rw [Category.assoc]
      congr 1
    _ = joinSigmaOneHornMap m n T i :=
      SSet.Subcomplex.toRange_ι _
    _ = _ := rfl

lemma joinSigmaOneHornRangeToFace_innerAnodyne
    (m n : ℕ) (T : Finset (Fin (m + 1))) (i : Fin (n + 1))
    (h0 : 0 < i) (hn : i < Fin.last n) :
    SSet.innerAnodyneExtensions (joinSigmaOneHornRangeToFace m n T i) := by
  apply (SSet.innerAnodyneExtensions.arrow_mk_iso_iff
    (joinSigmaOneHornArrowIso m n T i)).1
  exact SSet.innerAnodyneExtensions.horn_ι
    (joinSigmaOneDistinguishedIndex_pos T i h0)
    (joinSigmaOneDistinguishedIndex_lt_last T i hn)

private lemma innerAnodyne_homOfLE_transport_target
    {X : SSet.{u}} {A B C : X.Subcomplex} (e : B = C) (h : A ≤ B)
    (hh : SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE h)) :
    SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE (e ▸ h)) := by
  subst C
  exact hh

lemma joinSigmaOneHornRangeToOfSimplex_innerAnodyne
    (m n : ℕ) (T : Finset (Fin (m + 1))) (i : Fin (n + 1))
    (h0 : 0 < i) (hn : i < Fin.last n) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE
        (joinSigmaOneHornRange_le_face.{u} m n T i)) := by
  let F := SSet.stdSimplex.face.{u} (joinSigmaOneVertices m n T)
  let G := SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex.{u} m n T)
  have hFG : F = G := joinSigmaOneFace_eq_ofSimplex.{u} m n T
  have hF : joinSigmaOneHornRange m n T i ≤ F := by
    dsimp [F]
    rw [joinSigmaOneFace_eq_ofSimplex]
    exact joinSigmaOneHornRange_le_face.{u} m n T i
  have hh : SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE hF) := by
    exact joinSigmaOneHornRangeToFace_innerAnodyne m n T i h0 hn
  exact innerAnodyne_homOfLE_transport_target hFG hF hh

def joinSigmaOneFirstIndex {m : ℕ} (n : ℕ) (T : Finset (Fin (m + 1)))
    (t : Fin (m + 1)) (ht : t ∈ T) : Fin (T.card + n + 1) :=
  Fin.castLE (by omega) ((T.orderIsoOfFin rfl).symm ⟨t, ht⟩)

lemma joinSigmaOne_nth_first (m n : ℕ) (T : Finset (Fin (m + 1)))
    (t : Fin (m + 1)) (ht : t ∈ T) :
    joinSigmaOne m n T (joinSigmaOneFirstIndex n T t ht) =
      Fin.castLE (by omega) t := by
  rw [joinSigmaOne_eq_explicitJoinSigmaOne]
  apply Fin.ext
  change (explicitJoinSigmaOneFun m n T (joinSigmaOneFirstIndex n T t ht)).val = t.val
  simp only [explicitJoinSigmaOneFun, joinSigmaOneFirstIndex, Fin.val_castLE]
  rw [dif_pos]
  · change ↑((T.orderIsoOfFin rfl) ((T.orderIsoOfFin rfl).symm ⟨t, ht⟩)) = t.val
    rw [OrderIso.apply_symm_apply]
  · exact ((T.orderIsoOfFin rfl).symm ⟨t, ht⟩).isLt

lemma joinSigmaOne_index_eq_first_of_lt_card {m n : ℕ}
    (T : Finset (Fin (m + 1))) (k : Fin (T.card + n + 1))
    (hk : k.val < T.card) :
    ∃ (t : Fin (m + 1)) (ht : t ∈ T),
      k = joinSigmaOneFirstIndex n T t ht := by
  let a : Fin T.card := ⟨k.val, hk⟩
  let ta : T := T.orderIsoOfFin rfl a
  refine ⟨ta.1, ta.2, ?_⟩
  apply Fin.ext
  change k.val = ((T.orderIsoOfFin rfl).symm ta).val
  rw [show (T.orderIsoOfFin rfl).symm ta = a by
    exact (T.orderIsoOfFin rfl).symm_apply_apply a]

lemma joinSigmaOne_index_eq_right_of_card_le {m n : ℕ}
    (T : Finset (Fin (m + 1))) (k : Fin (T.card + n + 1))
    (hk : T.card ≤ k.val) :
    ∃ j : Fin (n + 1), k = joinSigmaOneDistinguishedIndex n T j := by
  let j : Fin (n + 1) := ⟨k.val - T.card, by omega⟩
  refine ⟨j, ?_⟩
  apply Fin.ext
  simp [j, joinSigmaOneDistinguishedIndex]
  omega

lemma joinSigmaOneFaceIso_coface_range (m n : ℕ)
    (T : Finset (Fin (m + 1))) (k₀ : Fin (T.card + n + 2)) :
    SSet.Subcomplex.range
        (SSet.stdSimplex.map (SimplexCategory.δ k₀) ≫
          (joinSigmaOneFaceIso m (n + 1) T).hom ≫
          (SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T)).ι) =
      SSet.stdSimplex.face
        ((joinSigmaOneVertices m (n + 1) T).erase
          (joinSigmaOne m (n + 1) T k₀)) := by
  rw [SSet.Subcomplex.range_eq_ofSimplex]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  symm
  rw [SSet.stdSimplex.face_eq_ofSimplex
    ((joinSigmaOneVertices m (n + 1) T).erase
      (joinSigmaOne m (n + 1) T k₀)) (T.card + n)
    (((joinSigmaOneVertices m (n + 1) T).erase
      (joinSigmaOne m (n + 1) T k₀)).orderIsoOfFin (by
        rw [Finset.card_erase_of_mem]
        · rw [card_joinSigmaOneVertices]
          omega
        · exact Finset.orderEmbOfFin_mem _ _ _))]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext k
  simp only [Equiv.apply_symm_apply, SimplexCategory.Hom.toOrderHom_mk,
    OrderHom.comp_coe, OrderHom.Subtype.val_coe, OrderEmbedding.toOrderHom_coe,
    OrderIso.coe_toOrderEmbedding, Function.comp_apply, Finset.coe_orderIsoOfFin_apply,
    NatTrans.comp_app, Subfunctor.ι_app, comp_apply, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, SSet.stdSimplex.objEquiv_toOrderHom_apply]
  let q : Fin (T.card + n + 1) ↪o Fin (m + (n + 1) + 2) :=
    (Fin.succAboveOrderEmb k₀).trans (joinSigmaOne m (n + 1) T)
  have hq : q =
      ((joinSigmaOneVertices m (n + 1) T).erase
        (joinSigmaOne m (n + 1) T k₀)).orderEmbOfFin (by
          rw [Finset.card_erase_of_mem]
          · rw [card_joinSigmaOneVertices]
            omega
          · exact Finset.orderEmbOfFin_mem _ _ _) := by
    apply Finset.orderEmbOfFin_unique'
    intro a
    apply Finset.mem_erase.mpr
    constructor
    · intro ha
      exact Fin.succAbove_ne k₀ a ((joinSigmaOne m (n + 1) T).injective ha)
    · exact Finset.orderEmbOfFin_mem _ (by
        rw [card_joinSigmaOneVertices]
        omega) _
  exact congrArg Fin.val (congrArg (fun e ↦ e k) hq.symm)

lemma joinSigmaOneFaceIso_leftCoface_range (m n : ℕ)
    (T : Finset (Fin (m + 1))) (t : Fin (m + 1)) (ht : t ∈ T) :
    SSet.Subcomplex.range
        (SSet.stdSimplex.map
            (SimplexCategory.δ (joinSigmaOneFirstIndex (n + 1) T t ht)) ≫
          (joinSigmaOneFaceIso m (n + 1) T).hom ≫
          (SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T)).ι) =
      SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) (T.erase t)) := by
  rw [joinSigmaOneFaceIso_coface_range, joinSigmaOne_nth_first]
  congr 1
  ext x
  have hdis := disjoint_joinFirstVertices_joinSecondVertices m (n + 1) T
  have htfirst : Fin.castLE (by omega) t ∈ joinFirstVertices m (n + 1) T := by
    simp [joinFirstVertices, ht]
  have htnotsecond : Fin.castLE (by omega) t ∉ joinSecondVertices m (n + 1) :=
    Finset.disjoint_left.mp hdis htfirst
  simp [joinSigmaOneVertices, joinFirstVertices] at *
  aesop

lemma joinSigmaOneFaceIso_rightCoface_range (m n : ℕ)
    (T : Finset (Fin (m + 1))) (j : Fin (n + 2)) :
    SSet.Subcomplex.range
        (SSet.stdSimplex.map
            (SimplexCategory.δ (joinSigmaOneDistinguishedIndex (n + 1) T j)) ≫
          (joinSigmaOneFaceIso m (n + 1) T).hom ≫
          (SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T)).ι) =
      SSet.stdSimplex.face
        ((joinSigmaOneVertices m (n + 1) T).erase
          (joinShiftedVertex m (n + 1) j)) := by
  rw [SSet.Subcomplex.range_eq_ofSimplex]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  symm
  rw [SSet.stdSimplex.face_eq_ofSimplex
    ((joinSigmaOneVertices m (n + 1) T).erase
      (joinShiftedVertex m (n + 1) j)) (T.card + n)
    (((joinSigmaOneVertices m (n + 1) T).erase
      (joinShiftedVertex m (n + 1) j)).orderIsoOfFin (by
        rw [Finset.card_erase_of_mem]
        · rw [card_joinSigmaOneVertices]
          omega
        · simp [joinSigmaOneVertices, joinSecondVertices, joinShiftedVertex]))]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext k
  simp only [Equiv.apply_symm_apply, SimplexCategory.Hom.toOrderHom_mk,
    OrderHom.comp_coe, OrderHom.Subtype.val_coe, OrderEmbedding.toOrderHom_coe,
    OrderIso.coe_toOrderEmbedding, Function.comp_apply, Finset.coe_orderIsoOfFin_apply,
    Nat.add_eq, NatTrans.comp_app, Subfunctor.ι_app, comp_apply, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, SSet.stdSimplex.objEquiv_toOrderHom_apply]
  let idx := joinSigmaOneDistinguishedIndex (n + 1) T j
  let q : Fin (T.card + n + 1) ↪o Fin (m + (n + 1) + 2) :=
    (Fin.succAboveOrderEmb idx).trans
      ((joinSigmaOneVertices m (n + 1) T).orderEmbOfFin (by
        rw [card_joinSigmaOneVertices]
        omega))
  have hq : q =
      ((joinSigmaOneVertices m (n + 1) T).erase
        (joinShiftedVertex m (n + 1) j)).orderEmbOfFin (by
          rw [Finset.card_erase_of_mem]
          · rw [card_joinSigmaOneVertices]
            omega
          · simp [joinSigmaOneVertices, joinSecondVertices, joinShiftedVertex]) := by
    apply Finset.orderEmbOfFin_unique'
    intro a
    apply Finset.mem_erase.mpr
    constructor
    · intro ha
      have hfull := joinSigmaOne_nth_second m (n + 1) T j
      have heq : Fin.succAbove idx a = idx :=
        ((joinSigmaOneVertices m (n + 1) T).orderEmbOfFin (by
          rw [card_joinSigmaOneVertices]
          omega)).injective (ha.trans hfull.symm)
      exact Fin.succAbove_ne idx a heq
    · exact Finset.orderEmbOfFin_mem _ (by
        rw [card_joinSigmaOneVertices]
        omega) _
  have hk := congrArg (fun e ↦ e k) hq.symm
  exact congrArg Fin.val hk

lemma joinSigmaOneHornRange_eq_iSup_erasedFaces (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i : Fin (n + 2)) :
    joinSigmaOneHornRange m (n + 1) T i =
      ⨆ (k : ({joinSigmaOneDistinguishedIndex (n + 1) T i}ᶜ :
          Set (Fin (T.card + n + 2)))),
        SSet.stdSimplex.face
          ((joinSigmaOneVertices m (n + 1) T).erase
            (joinSigmaOne m (n + 1) T k.1)) := by
  rw [joinSigmaOneHornRange_eq_image, SSet.horn_eq_iSup,
    SSet.Subcomplex.image_iSup]
  congr 1
  funext k
  rw [← stdSimplex_range_map_delta k.1, ← SSet.Subcomplex.range_comp]
  exact joinSigmaOneFaceIso_coface_range m n T k.1

lemma joinSigmaOne_leftFace_le_hornRange (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i : Fin (n + 2))
    (t : Fin (m + 1)) (ht : t ∈ T) :
    SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) (T.erase t)) ≤
      joinSigmaOneHornRange m (n + 1) T i := by
  rw [joinSigmaOneHornRange_eq_iSup_erasedFaces]
  let k₀ := joinSigmaOneFirstIndex (n + 1) T t ht
  have hk : k₀ ≠ joinSigmaOneDistinguishedIndex (n + 1) T i := by
    intro h
    have := congrArg Fin.val h
    simp [k₀, joinSigmaOneFirstIndex, joinSigmaOneDistinguishedIndex] at this
    omega
  refine le_iSup_of_le (⟨k₀, by simpa⟩ :
    ({joinSigmaOneDistinguishedIndex (n + 1) T i}ᶜ :
      Set (Fin (T.card + n + 2)))) ?_
  rw [joinSigmaOne_nth_first]
  apply (SSet.stdSimplex.face_le_face_iff _ _).mpr
  intro x hx
  have hdis := disjoint_joinFirstVertices_joinSecondVertices m (n + 1) T
  have htfirst : Fin.castLE (by omega) t ∈ joinFirstVertices m (n + 1) T := by
    simp [joinFirstVertices, ht]
  have htnotsecond : Fin.castLE (by omega) t ∉ joinSecondVertices m (n + 1) :=
    Finset.disjoint_left.mp hdis htfirst
  simp [joinSigmaOneVertices, joinFirstVertices] at *
  aesop

lemma joinSigmaOne_rightFace_le_hornRange (m n : ℕ)
    (T : Finset (Fin (m + 1))) (i j : Fin (n + 2)) (hji : j ≠ i) :
    SSet.stdSimplex.face
        ((joinSigmaOneVertices m (n + 1) T).erase
          (joinShiftedVertex m (n + 1) j)) ≤
      joinSigmaOneHornRange m (n + 1) T i := by
  rw [joinSigmaOneHornRange_eq_iSup_erasedFaces]
  let k₀ := joinSigmaOneDistinguishedIndex (n + 1) T j
  have hk : k₀ ≠ joinSigmaOneDistinguishedIndex (n + 1) T i := by
    intro h
    apply hji
    apply Fin.ext
    have := congrArg Fin.val h
    simp [k₀, joinSigmaOneDistinguishedIndex] at this
    omega
  refine le_iSup_of_le (⟨k₀, by simpa⟩ :
    ({joinSigmaOneDistinguishedIndex (n + 1) T i}ᶜ :
      Set (Fin (T.card + n + 2)))) ?_
  change SSet.stdSimplex.face
      ((joinSigmaOneVertices m (n + 1) T).erase
        (joinShiftedVertex m (n + 1) j)) ≤
    SSet.stdSimplex.face
      ((joinSigmaOneVertices m (n + 1) T).erase
        (joinSigmaOne m (n + 1) T k₀))
  have hv : joinSigmaOne m (n + 1) T k₀ = joinShiftedVertex m (n + 1) j := by
    simpa [k₀, joinSigmaOneDistinguishedIndex] using
      joinSigmaOne_nth_second m (n + 1) T j
  rw [hv]

/-- Join of a representable with the specified horn, as a map to the ambient
representable join simplex. -/
def representableJoinHornMap (m n : ℕ) (i : Fin (n + 1)) :
    simplicialJoin (Δ[m] : SSet.{u}) Λ[n, i] ⟶ Δ[m + n + 1] :=
  simplicialJoinMap (X := (Δ[m] : SSet.{u})) (X' := Δ[m])
      (Y := Λ[n, i]) (Y' := Δ[n]) (𝟙 _) (SSet.horn n i).ι ≫
    (simplicialJoinStdSimplexIsoNat m n).hom

/-- The initial term of the paired-simplex filtration. -/
def representableJoinHornInitial (m n : ℕ) (i : Fin (n + 1)) :
    (Δ[m + n + 1] : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.range (representableJoinHornMap m n i)

/-- Cardinal filtration obtained by adjoining all paired upper simplices with
at most `r` selected first-block vertices. -/
def representableJoinHornStage (m n : ℕ) (i : Fin (n + 1)) (r : ℕ) :
    (Δ[m + n + 1] : SSet.{u}).Subcomplex :=
  representableJoinHornInitial m n i ⊔
    ⨆ (T : Finset (Fin (m + 1))), ⨆ (_ : T.card ≤ r),
      SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T)

lemma representableJoinHornStage_monotone (m n : ℕ) (i : Fin (n + 1)) :
    Monotone (representableJoinHornStage m n i) := by
  intro r s hrs
  rw [representableJoinHornStage, representableJoinHornStage]
  apply sup_le_sup_left
  apply iSup_mono
  intro T
  apply iSup_mono'
  intro hT
  exact ⟨le_trans hT hrs, le_rfl⟩

lemma representableJoinHornStage_zero_le (m n : ℕ) (i : Fin (n + 1)) :
    representableJoinHornInitial m n i ≤ representableJoinHornStage m n i 0 := by
  exact le_sup_left

lemma joinSigmaOne_of_card_le_stage (m n : ℕ) (i : Fin (n + 1))
    (r : ℕ) (T : Finset (Fin (m + 1))) (hT : T.card ≤ r) :
    SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T) ≤
      representableJoinHornStage m n i r := by
  rw [representableJoinHornStage]
  exact le_sup_of_le_right (le_iSup_of_le T (le_iSup_of_le hT le_rfl))

lemma joinSigmaOneVertices_univ (m n : ℕ) :
    joinSigmaOneVertices m n (Finset.univ : Finset (Fin (m + 1))) =
      Finset.univ := by
  ext x
  simp only [joinSigmaOneVertices, Finset.mem_union, joinFirstVertices,
    joinSecondVertices, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro _
    simp
  · intro _
    by_cases hx : x.val < m + 1
    · left
      exact ⟨⟨x.val, hx⟩, by ext; simp⟩
    · right
      refine ⟨⟨x.val - (m + 1), by omega⟩, ?_⟩
      ext
      simp
      omega

/-- The cardinal filtration is exhaustive after all first-block vertices have
been admitted. -/
lemma representableJoinHornStage_eq_top (m n : ℕ) (i : Fin (n + 1)) :
    representableJoinHornStage m n i (m + 1) = ⊤ := by
  apply top_unique
  have h := joinSigmaOne_of_card_le_stage m n i (m + 1)
    (Finset.univ : Finset (Fin (m + 1))) (by simp)
  rw [← joinSigmaOneFace_eq_ofSimplex] at h
  simpa [joinSigmaOneVertices_univ] using h

/-- The lattice square which adjoins one paired upper simplex to a filtration
term.  Its upper-left corner is the actual intersection, so this statement is
independent of the later horn identification. -/
lemma representableJoinHornStage_adjoin_bicartSq
    (m n r : ℕ) (i : Fin (n + 1)) (T : Finset (Fin (m + 1))) :
    SSet.Subcomplex.BicartSq
      (representableJoinHornStage m n i r ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T))
      (representableJoinHornStage m n i r)
      (SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T))
      (representableJoinHornStage m n i r ⊔
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T)) where
  sup_eq := rfl
  inf_eq := rfl

/-- Adjoining a paired upper simplex is an actual pushout along its
intersection with the preceding filtration term. -/
lemma representableJoinHornStage_adjoin_isPushout
    (m n r : ℕ) (i : Fin (n + 1)) (T : Finset (Fin (m + 1))) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left :
        representableJoinHornStage m n i r ⊓
          SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T) ≤
            representableJoinHornStage m n i r))
      (SSet.Subcomplex.homOfLE (inf_le_right :
        representableJoinHornStage m n i r ⊓
          SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T) ≤
            SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m n T)))
      (SSet.Subcomplex.homOfLE le_sup_left)
      (SSet.Subcomplex.homOfLE le_sup_right) :=
  (representableJoinHornStage_adjoin_bicartSq m n r i T).isPushout

/-- The chosen internal hom for Day convolution on augmented simplicial sets,
obtained by taking the explicit Type-valued end pointwise. -/
def augmentedDayInternalHom (F G : AugmentedSSet.{u}) : AugmentedSSet.{u} :=
  (CategoryTheory.MonoidalCategory.dayConvolutionInternalHomDiagramFunctor F).obj G ⋙
    Limits.chosenEndFunctor (J := AugmentedSimplexCategoryᵒᵖ) (C := Type u)

/-- The chosen pointwise end has the universal structure required of the Day
convolution internal hom. -/
def augmentedDayInternalHomStructure (F G : AugmentedSSet.{u}) :
    CategoryTheory.MonoidalCategory.DayConvolutionInternalHom F G
      (augmentedDayInternalHom F G) where
  π c j := Limits.chosenEnd.π
    ((CategoryTheory.MonoidalCategory.dayConvolutionInternalHomDiagramFunctor F).obj G |>.obj c) j
  hπ c _ _ f := Limits.chosenEnd.condition _ f
  isLimitWedge c := Limits.ChosenEndsOfShape.isEnd _
  map_comp_π f j := by
    change Limits.chosenEnd.map
        ((CategoryTheory.MonoidalCategory.dayConvolutionInternalHomDiagramFunctor F).obj G |>.map
          f) ≫
          Limits.chosenEnd.π _ j = _
    rw [Limits.chosenEnd.map_π]
    rfl

theorem dayConvolutionMap_comp
    {F F' F'' G G' G'' : AugmentedSSet.{u}}
    [CategoryTheory.MonoidalCategory.DayConvolution F G]
    [CategoryTheory.MonoidalCategory.DayConvolution F' G']
    [CategoryTheory.MonoidalCategory.DayConvolution F'' G'']
    (f : F ⟶ F') (f' : F' ⟶ F'') (g : G ⟶ G') (g' : G' ⟶ G'') :
    CategoryTheory.MonoidalCategory.DayConvolution.map f g ≫
        CategoryTheory.MonoidalCategory.DayConvolution.map f' g' =
      CategoryTheory.MonoidalCategory.DayConvolution.map (f ≫ f') (g ≫ g') := by
  apply Functor.hom_ext_of_isLeftKanExtension _
    (CategoryTheory.MonoidalCategory.DayConvolution.unit F G)
  unfold CategoryTheory.MonoidalCategory.DayConvolution.map
  rw [Functor.whiskerLeft_comp, ← Category.assoc]
  rw [Functor.descOfIsLeftKanExtension_fac]
  rw [Category.assoc, Functor.descOfIsLeftKanExtension_fac]
  rw [Functor.descOfIsLeftKanExtension_fac]
  rw [← Category.assoc]
  rw [← Functor.map_comp]
  congr 2

@[simp]
theorem dayConvolutionMap_id
    (F G : AugmentedSSet.{u})
    [CategoryTheory.MonoidalCategory.DayConvolution F G] :
    CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F) (𝟙 G) = 𝟙 _ := by
  apply Functor.hom_ext_of_isLeftKanExtension _
    (CategoryTheory.MonoidalCategory.DayConvolution.unit F G)
  unfold CategoryTheory.MonoidalCategory.DayConvolution.map
  rw [Functor.descOfIsLeftKanExtension_fac]
  have h : (𝟙 F ×ₘ 𝟙 G) = 𝟙 (F, G) := by ext <;> simp
  rw [h]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.whiskerLeft_id', Category.comp_id]

/-- The augmented representable at the initial augmented simplex. -/
abbrev augmentedYonedaStar : AugmentedSSet.{u} :=
  CategoryTheory.uliftYoneda.{u}.obj
    (WithInitial.star : AugmentedSimplexCategory)

/-- The identity point at the monoidal unit of the opposite augmented simplex category. -/
def augmentedYonedaStarCan :
    𝟙_ (Type u) ⟶ augmentedYonedaStar.{u}.obj
      (𝟙_ AugmentedSimplexCategoryᵒᵖ) :=
  ↾fun _ ↦ ULift.up (𝟙 (WithInitial.star : AugmentedSimplexCategory))

/-- The identity point as the unit natural transformation for the augmented Yoneda presheaf. -/
def augmentedYonedaStarCanNat :
    Functor.fromPUnit.{0} (𝟙_ (Type u)) ⟶
      Functor.fromPUnit.{0} (𝟙_ AugmentedSimplexCategoryᵒᵖ) ⋙
        augmentedYonedaStar.{u} where
  app _ := augmentedYonedaStarCan.{u}

/-- The augmented Yoneda presheaf at the initial simplex is the pointwise Day unit. -/
@[implicit_reducible]
def augmentedYonedaStarIsLeftKanExtension :
    augmentedYonedaStar.{u}.IsLeftKanExtension
      augmentedYonedaStarCanNat.{u} := by
  refine { nonempty_isUniversal := ⟨?_⟩ }
  refine Limits.IsInitial.ofUniqueHom
    (X := Functor.LeftExtension.mk
      augmentedYonedaStar.{u} augmentedYonedaStarCanNat.{u})
    (fun s ↦ StructuredArrow.homMk
      (CategoryTheory.uliftYonedaEquiv.symm
        (s.hom.app default PUnit.unit)) ?_) ?_
  · apply NatTrans.ext
    funext j
    rcases j with ⟨j⟩
    rcases j with ⟨⟩
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with ⟨⟩
    change s.right.map (𝟙 (Opposite.op
      (WithInitial.star : AugmentedSimplexCategory)))
        (s.hom.app default PUnit.unit) = s.hom.app default PUnit.unit
    simp
  · intro s f
    apply StructuredArrow.hom_ext
    apply CategoryTheory.uliftYonedaEquiv.injective
    change CategoryTheory.uliftYonedaEquiv f.right =
      CategoryTheory.uliftYonedaEquiv
        (CategoryTheory.uliftYonedaEquiv.symm
          (s.hom.app default PUnit.unit))
    rw [CategoryTheory.uliftYonedaEquiv_apply, Equiv.apply_symm_apply]
    have hf := ConcreteCategory.congr_hom
      (NatTrans.congr_app f.w default) PUnit.unit
    change f.right.app (Opposite.op
      (WithInitial.star : AugmentedSimplexCategory))
        (ULift.up (𝟙 (WithInitial.star : AugmentedSimplexCategory))) =
      s.hom.app default PUnit.unit at hf
    exact hf

/-- The augmented Yoneda presheaf at the initial simplex is a Day-convolution unit. -/
@[implicit_reducible]
def augmentedYonedaStarDayConvolutionUnit :
    CategoryTheory.MonoidalCategory.DayConvolutionUnit
      augmentedYonedaStar.{u} where
  can := augmentedYonedaStarCan.{u}
  isPointwiseLeftKanExtensionCan := by
    letI : augmentedYonedaStar.{u}.IsLeftKanExtension
        augmentedYonedaStarCanNat.{u} :=
      augmentedYonedaStarIsLeftKanExtension.{u}
    exact Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
      augmentedYonedaStar.{u} augmentedYonedaStarCanNat.{u}

/-- Forgetting the augmented Yoneda presheaf at the initial simplex gives an initial simplicial
set. -/
def augmentedYonedaStarDropIsInitial :
    Limits.IsInitial
      (forgetAugmentation.{u}.obj augmentedYonedaStar.{u}) := by
  refine Limits.IsInitial.ofUniqueHom
    (X := forgetAugmentation.{u}.obj augmentedYonedaStar.{u})
    (fun Y ↦
      { app := fun U ↦ ↾fun x ↦ by
          rcases x with ⟨x⟩
          exact (WithInitial.false_of_to_star x).elim
        naturality := by
          intro U V f
          apply ConcreteCategory.hom_ext
          intro x
          rcases x with ⟨x⟩
          exact (WithInitial.false_of_to_star x).elim }) ?_
  intro Y f
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rcases x with ⟨x⟩
  exact (WithInitial.false_of_to_star x).elim

/-- Singleton augmentation sends every initial simplicial set to the augmented Yoneda unit. -/
def emptyAugmentationInitialIso
    (X : SSet.{u}) (hX : Limits.IsInitial X) :
    emptyAugmentation.{u}.obj X ≅ augmentedYonedaStar.{u} := by
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let R := E.functor.obj augmentedYonedaStar.{u}
  have hRleft : Limits.IsInitial R.left :=
    augmentedYonedaStarDropIsInitial.{u}
  have hRright : Limits.IsTerminal R.right := by
    change Limits.IsTerminal
      (ULift ((WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.star))
    exact (Limits.Types.isTerminalEquivUnique _).symm inferInstance
  let e : terminalAugmentedSSet.obj X ≅ R :=
    Comma.isoMk (hX.uniqueUpToIso hRleft)
      (Limits.terminalIsTerminal.uniqueUpToIso hRright) (by
        apply NatTrans.ext
        funext j
        exact hRright.hom_ext _ _)
  exact E.inverse.mapIso e ≪≫ (E.unitIso.app _).symm

/-- The singleton augmentation of the boundary of the point is the augmented Day unit. -/
def emptyAugmentationBoundaryZeroIso :
    emptyAugmentation.{u}.obj (SSet.boundary 0 : SSet.{u}) ≅
      augmentedYonedaStar.{u} := by
  apply emptyAugmentationInitialIso
  rw [SSet.boundary_zero]
  exact SSet.Subcomplex.isInitialBot

/-- Day convolution carries isomorphisms in both inputs to an isomorphism. -/
def augmentedDayConvolutionMapIso
    {F F' G G' : AugmentedSSet.{u}}
    [CategoryTheory.MonoidalCategory.DayConvolution F G]
    [CategoryTheory.MonoidalCategory.DayConvolution F' G']
    (eF : F ≅ F') (eG : G ≅ G') :
    CategoryTheory.MonoidalCategory.DayConvolution.convolution F G ≅
      CategoryTheory.MonoidalCategory.DayConvolution.convolution F' G' where
  hom := CategoryTheory.MonoidalCategory.DayConvolution.map eF.hom eG.hom
  inv := CategoryTheory.MonoidalCategory.DayConvolution.map eF.inv eG.inv
  hom_inv_id := by
    rw [dayConvolutionMap_comp, eF.hom_inv_id, eG.hom_inv_id,
      dayConvolutionMap_id]
  inv_hom_id := by
    rw [dayConvolutionMap_comp, eF.inv_hom_id, eG.inv_hom_id,
      dayConvolutionMap_id]

/-- A Day-convolution unit structure transports backward across an isomorphism. -/
@[implicit_reducible]
def dayConvolutionUnitOfIso
    {F U : AugmentedSSet.{u}} (e : F ≅ U)
    (hU : CategoryTheory.MonoidalCategory.DayConvolutionUnit U) :
    CategoryTheory.MonoidalCategory.DayConvolutionUnit F := by
  letI : CategoryTheory.MonoidalCategory.DayConvolutionUnit U := hU
  refine
    { can := CategoryTheory.MonoidalCategory.DayConvolutionUnit.can ≫
        e.inv.app (𝟙_ AugmentedSimplexCategoryᵒᵖ)
      isPointwiseLeftKanExtensionCan := ?_ }
  exact Functor.LeftExtension.isPointwiseLeftKanExtensionEquivOfIso
    (StructuredArrow.isoMk e.symm)
    CategoryTheory.MonoidalCategory.DayConvolutionUnit.isPointwiseLeftKanExtensionCan

/-- Joining an initial simplicial set on the left acts as the identity. -/
def simplicialJoinInitialIso
    (X : SSet.{u}) (hX : Limits.IsInitial X) (Y : SSet.{u}) :
    simplicialJoin X Y ≅ Y := by
  let F := emptyAugmentation.{u}.obj X
  let U := augmentedYonedaStar.{u}
  let G := emptyAugmentation.{u}.obj Y
  letI := augmentedDayConvolution F G
  let hU : CategoryTheory.MonoidalCategory.DayConvolutionUnit U :=
    augmentedYonedaStarDayConvolutionUnit.{u}
  let eF : F ≅ U := emptyAugmentationInitialIso X hX
  letI : CategoryTheory.MonoidalCategory.DayConvolutionUnit F :=
    dayConvolutionUnitOfIso eF hU
  let eUnit : CategoryTheory.MonoidalCategory.DayConvolution.convolution F G ≅ G :=
    CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitor F G
  exact forgetAugmentation.{u}.mapIso eUnit ≪≫
    forgetSingletonAugmentationIso.{u}.app Y

/-- The inclusion of the right factor is natural in the left join variable. -/
theorem simplicialJoinRightInclusion_naturality_left
    {X X' Y : SSet.{u}} (f : X ⟶ X') :
    simplicialJoinRightInclusion X Y ≫
        simplicialJoinMap f (𝟙 Y) =
      simplicialJoinRightInclusion X' Y := by
  apply NatTrans.ext
  funext U
  let F := emptyAugmentation.{u}.obj X
  let F' := emptyAugmentation.{u}.obj X'
  let G := emptyAugmentation.{u}.obj Y
  letI := augmentedDayConvolution F G
  letI := augmentedDayConvolution F' G
  letI : Unique (F.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal X)
  letI : Unique (F'.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal X')
  let s : G.obj (AugmentedSimplexCategory.inclusion.op.obj U) ⟶
      (F ⊠ G).obj (Opposite.op WithInitial.star,
        AugmentedSimplexCategory.inclusion.op.obj U) :=
    ConcreteCategory.ofHom (TypeCat.Fun.mk (fun y ↦ (default, y)))
  let s' : G.obj (AugmentedSimplexCategory.inclusion.op.obj U) ⟶
      (F' ⊠ G).obj (Opposite.op WithInitial.star,
        AugmentedSimplexCategory.inclusion.op.obj U) :=
    ConcreteCategory.ofHom (TypeCat.Fun.mk (fun y ↦ (default, y)))
  change s ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (Opposite.op WithInitial.star,
          AugmentedSimplexCategory.inclusion.op.obj U) ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.map f) (emptyAugmentation.map (𝟙 Y))).app _ =
    s' ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F' G).app
        (Opposite.op WithInitial.star,
          AugmentedSimplexCategory.inclusion.op.obj U)
  rw [emptyAugmentation.map_id]
  change s ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (Opposite.op WithInitial.star,
          AugmentedSimplexCategory.inclusion.op.obj U) ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.map f) (𝟙 G)).app _ =
    s' ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F' G).app
        (Opposite.op WithInitial.star,
          AugmentedSimplexCategory.inclusion.op.obj U)
  have hmap :=
    CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app
      (F := F) (G := G) (F' := F') (G' := G)
      (emptyAugmentation.map f) (𝟙 G)
      (Opposite.op WithInitial.star)
      (AugmentedSimplexCategory.inclusion.op.obj U)
  let t :=
    (emptyAugmentation.map f).app (Opposite.op WithInitial.star) ⊗ₘ
      NatTrans.app (𝟙 G) (AugmentedSimplexCategory.inclusion.op.obj U)
  have hpref : s ≫ t = s' := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Prod.ext
    · apply Subsingleton.elim
    · rfl
  calc
    _ = s ≫
        ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
          (Opposite.op WithInitial.star,
            AugmentedSimplexCategory.inclusion.op.obj U) ≫
          (CategoryTheory.MonoidalCategory.DayConvolution.map
            (emptyAugmentation.map f) (𝟙 G)).app _) :=
      Category.assoc _ _ _
    _ = s ≫
        (t ≫
          (CategoryTheory.MonoidalCategory.DayConvolution.unit F' G).app
            (Opposite.op WithInitial.star,
              AugmentedSimplexCategory.inclusion.op.obj U)) :=
      congrArg (fun q ↦ s ≫ q) hmap
    _ = (s ≫ t) ≫
        (CategoryTheory.MonoidalCategory.DayConvolution.unit F' G).app
          (Opposite.op WithInitial.star,
            AugmentedSimplexCategory.inclusion.op.obj U) :=
      (Category.assoc _ _ _).symm
    _ = _ := by
      rw [hpref]

/-- Under the standard representable join isomorphism, the right-factor inclusion is the
right-block ordinal embedding. -/
theorem simplicialJoinRightInclusion_stdSimplex (m n : ℕ) :
    simplicialJoinRightInclusion (Δ[m] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        (simplicialJoinStdSimplexIsoNat m n).hom =
      SSet.stdSimplex.map (standardJoinRightOperator m n) := by
  let F := emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (Δ[n] : SSet.{u})
  let h := augmentedDayConvolution F G
  let h' : CategoryTheory.MonoidalCategory.DayConvolution F G :=
    standardSimplexDayConvolution.{u}
      (SimplexCategory.mk m) (SimplexCategory.mk n)
  letI : Unique (F.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal (Δ[m] : SSet.{u}))
  let p : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ :=
    (Opposite.op WithInitial.star,
      AugmentedSimplexCategory.inclusion.op.obj
        (Opposite.op (SimplexCategory.mk n)))
  let y : G.obj (AugmentedSimplexCategory.inclusion.op.obj
      (Opposite.op (SimplexCategory.mk n))) :=
    SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  let input : (F ⊠ G).obj
      (Opposite.op WithInitial.star,
        AugmentedSimplexCategory.inclusion.op.obj
          (Opposite.op (SimplexCategory.mk n))) := by
    change F.obj (Opposite.op WithInitial.star) ×
      G.obj (AugmentedSimplexCategory.inclusion.op.obj
        (Opposite.op (SimplexCategory.mk n)))
    exact (default, y)
  let chosenValue := by
    exact ConcreteCategory.hom
      ((@CategoryTheory.MonoidalCategory.DayConvolution.unit
        _ _ _ _ _ _ F G h).app p) input
  let stdValue := by
    exact ConcreteCategory.hom
      ((@CategoryTheory.MonoidalCategory.DayConvolution.unit
        _ _ _ _ _ _ F G h').app p) input
  let isoValue := ConcreteCategory.hom
    ((h.uniqueUpToIso h').hom.app
      ((CategoryTheory.MonoidalCategory.tensor
        AugmentedSimplexCategoryᵒᵖ).obj p)) chosenValue
  have hvUnique : isoValue = stdValue := by
    let hu :=
      CategoryTheory.MonoidalCategory.DayConvolution.unit_uniqueUpToIso_hom h h'
    have hu0 := congrArg (fun τ ↦ τ.app p) hu
    have hu1 := ConcreteCategory.congr_hom hu0 input
    exact hu1
  have hvStd : stdValue =
      SSet.yonedaEquiv
        (SSet.stdSimplex.map (standardJoinRightOperator m n)) := by
    dsimp [stdValue, h', standardSimplexDayConvolution,
      dayConvolutionOfInputIsos, input, y, F, G]
    rw [SSet.yonedaEquiv_map]
    apply ULift.ext
    change ((default : ULift.{u} (WithInitial.star ⟶
      AugmentedSimplexCategory.inclusion.obj
        (SimplexCategory.mk m))).down ⊗ₘ
        AugmentedSimplexCategory.inclusion.map
          (𝟙 (SimplexCategory.mk n))) = _
    have hrhs :
        (SSet.stdSimplex.objEquiv.{u}.symm
          (standardJoinRightOperator m n)).down =
        standardJoinRightOperator m n := rfl
    rw [hrhs]
    apply SimplexCategory.Hom.ext
    ext j
    have ht :
        (default : ULift.{u} (WithInitial.star ⟶
          AugmentedSimplexCategory.inclusion.obj
            (SimplexCategory.mk m))).down ⊗ₘ
            AugmentedSimplexCategory.inclusion.map
              (𝟙 (SimplexCategory.mk n)) =
          AugmentedSimplexCategory.inr'
            (SimplexCategory.mk m) (SimplexCategory.mk n) := by
      rfl
    rw [ht, AugmentedSimplexCategory.inr'_eval]
    rfl
  apply SSet.yonedaEquiv.injective
  dsimp [simplicialJoinRightInclusion, simplicialJoinStdSimplexIsoNat,
    simplicialJoinStdSimplexIso, simplicialJoinStdSimplexIsoRaw]
  rw [SSet.yonedaEquiv_comp]
  change isoValue = SSet.yonedaEquiv
    (SSet.stdSimplex.map (standardJoinRightOperator m n))
  exact hvUnique.trans hvStd

/-- Under the standard representable join isomorphism, the left-factor inclusion is the
left-block ordinal embedding. -/
theorem simplicialJoinLeftInclusion_stdSimplex (m n : ℕ) :
    simplicialJoinLeftInclusion (Δ[m] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        (simplicialJoinStdSimplexIsoNat m n).hom =
      SSet.stdSimplex.map (standardJoinLeftOperator m n) := by
  let F := emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (Δ[n] : SSet.{u})
  let h := augmentedDayConvolution F G
  let h' : CategoryTheory.MonoidalCategory.DayConvolution F G :=
    standardSimplexDayConvolution.{u}
      (SimplexCategory.mk m) (SimplexCategory.mk n)
  letI : Unique (G.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal (Δ[n] : SSet.{u}))
  let p : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ :=
    (AugmentedSimplexCategory.inclusion.op.obj
      (Opposite.op (SimplexCategory.mk m)), Opposite.op WithInitial.star)
  let x : F.obj (AugmentedSimplexCategory.inclusion.op.obj
      (Opposite.op (SimplexCategory.mk m))) :=
    SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))
  let input : (F ⊠ G).obj
      (AugmentedSimplexCategory.inclusion.op.obj
          (Opposite.op (SimplexCategory.mk m)),
        Opposite.op WithInitial.star) := by
    change F.obj (AugmentedSimplexCategory.inclusion.op.obj
        (Opposite.op (SimplexCategory.mk m))) ×
      G.obj (Opposite.op WithInitial.star)
    exact (x, default)
  let chosenValue := by
    exact ConcreteCategory.hom
      ((@CategoryTheory.MonoidalCategory.DayConvolution.unit
        _ _ _ _ _ _ F G h).app p) input
  let stdValue := by
    exact ConcreteCategory.hom
      ((@CategoryTheory.MonoidalCategory.DayConvolution.unit
        _ _ _ _ _ _ F G h').app p) input
  let isoValue := ConcreteCategory.hom
    ((h.uniqueUpToIso h').hom.app
      ((CategoryTheory.MonoidalCategory.tensor
        AugmentedSimplexCategoryᵒᵖ).obj p)) chosenValue
  have hvUnique : isoValue = stdValue := by
    let hu :=
      CategoryTheory.MonoidalCategory.DayConvolution.unit_uniqueUpToIso_hom h h'
    have hu0 := congrArg (fun τ ↦ τ.app p) hu
    have hu1 := ConcreteCategory.congr_hom hu0 input
    exact hu1
  have hvStd : stdValue =
      SSet.yonedaEquiv
        (SSet.stdSimplex.map (standardJoinLeftOperator m n)) := by
    dsimp [stdValue, h', standardSimplexDayConvolution,
      dayConvolutionOfInputIsos, input, x, F, G]
    rw [SSet.yonedaEquiv_map]
    apply ULift.ext
    change (AugmentedSimplexCategory.inclusion.map
        (𝟙 (SimplexCategory.mk m)) ⊗ₘ
        (default : ULift.{u} (WithInitial.star ⟶
          AugmentedSimplexCategory.inclusion.obj
            (SimplexCategory.mk n))).down) = _
    have hrhs :
        (SSet.stdSimplex.objEquiv.{u}.symm
          (standardJoinLeftOperator m n)).down =
        standardJoinLeftOperator m n := rfl
    rw [hrhs]
    apply SimplexCategory.Hom.ext
    ext j
    have ht :
        AugmentedSimplexCategory.inclusion.map
              (𝟙 (SimplexCategory.mk m)) ⊗ₘ
            (default : ULift.{u} (WithInitial.star ⟶
              AugmentedSimplexCategory.inclusion.obj
                (SimplexCategory.mk n))).down =
          AugmentedSimplexCategory.inl'
            (SimplexCategory.mk m) (SimplexCategory.mk n) := by
      rfl
    rw [ht, AugmentedSimplexCategory.inl'_eval]
    rfl
  apply SSet.yonedaEquiv.injective
  dsimp [simplicialJoinLeftInclusion, simplicialJoinStdSimplexIsoNat,
    simplicialJoinStdSimplexIso, simplicialJoinStdSimplexIsoRaw]
  rw [SSet.yonedaEquiv_comp]
  change isoValue = SSet.yonedaEquiv
    (SSet.stdSimplex.map (standardJoinLeftOperator m n))
  exact hvUnique.trans hvStd

lemma augmentedOp_leftUnitor_inclusion_inv (j : SimplexCategoryᵒᵖ) :
    (λ_ (AugmentedSimplexCategory.inclusion.op.obj j)).inv = 𝟙 _ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The right-factor inclusion is the inverse of the unit isomorphism when the left factor is
initial. -/
lemma simplicialJoinRightInclusion_initial_iso_hom
    (X : SSet.{u}) (hX : Limits.IsInitial X) (Y : SSet.{u}) :
    simplicialJoinRightInclusion X Y ≫
      (simplicialJoinInitialIso X hX Y).hom = 𝟙 Y := by
  let F := emptyAugmentation.{u}.obj X
  let U := augmentedYonedaStar.{u}
  let G := emptyAugmentation.{u}.obj Y
  letI := augmentedDayConvolution F G
  let hU : CategoryTheory.MonoidalCategory.DayConvolutionUnit U :=
    augmentedYonedaStarDayConvolutionUnit.{u}
  let eF : F ≅ U := emptyAugmentationInitialIso X hX
  letI : CategoryTheory.MonoidalCategory.DayConvolutionUnit F :=
    dayConvolutionUnitOfIso eF hU
  let eUnit : CategoryTheory.MonoidalCategory.DayConvolution.convolution F G ≅ G :=
    CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitor F G
  let uF : Unique (F.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _)
      (emptyAugmentationStarIsTerminal X)
  change simplicialJoinRightInclusion X Y ≫
    (forgetAugmentation.{u}.mapIso eUnit).hom = 𝟙 Y
  apply NatTrans.ext
  funext j
  apply ConcreteCategory.hom_ext
  intro y
  have h :=
    CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitor_hom_unit_app
      F G (AugmentedSimplexCategory.inclusion.op.obj j)
  let input : (𝟙_ (Type u)) ⊗
      G.obj (AugmentedSimplexCategory.inclusion.op.obj j) := by
    change PUnit × G.obj (AugmentedSimplexCategory.inclusion.op.obj j)
    exact (PUnit.unit, y)
  have hy := ConcreteCategory.congr_hom h input
  simp only [input, F, G, MonoidalCategoryStruct.tensorObj,
    MonoidalCategoryStruct.tensorUnit, CategoryTheory.monoidalCategoryOp,
    AugmentedSimplexCategory.tensorObj, AugmentedSimplexCategory.tensorUnit,
    augmentedOp_leftUnitor_inclusion_inv, CategoryTheory.whiskerRight_apply,
    comp_apply] at hy
  simp only [Opposite.op_unop, id_eq, CategoryTheory.Functor.map_id, id_apply,
    leftUnitor_hom_apply] at hy
  change ((CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitor F G).hom.app
      (AugmentedSimplexCategory.inclusion.op.obj j))
      ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (Opposite.op WithInitial.star,
          AugmentedSimplexCategory.inclusion.op.obj j) (uF.default, y)) = y
  rw [← uF.uniq (ConcreteCategory.hom
    (CategoryTheory.MonoidalCategory.DayConvolutionUnit.can (F := F)) PUnit.unit)]
  exact hy

/-- The right-factor inclusion is an isomorphism when the left join factor is initial. -/
lemma simplicialJoinRightInclusion_initial_isIso
    (X : SSet.{u}) (hX : Limits.IsInitial X) (Y : SSet.{u}) :
    IsIso (simplicialJoinRightInclusion X Y) := by
  let e := simplicialJoinInitialIso X hX Y
  have h : simplicialJoinRightInclusion X Y = e.inv := by
    apply (cancel_mono e.hom).mp
    rw [simplicialJoinRightInclusion_initial_iso_hom, Iso.inv_hom_id]
  rw [h]
  infer_instance

/-- The join of the boundary of the point with any simplicial set is that simplicial set. -/
def simplicialJoinBoundaryZeroIso (Y : SSet.{u}) :
    simplicialJoin (SSet.boundary 0 : SSet.{u}) Y ≅ Y := by
  apply simplicialJoinInitialIso
  rw [SSet.boundary_zero]
  exact SSet.Subcomplex.isInitialBot

/-- The ordinary simplicial join as an actual bifunctor.  Its object formula
is the restriction of the chosen augmented Day convolution. -/
def ordinaryJoinBifunctor : SSet.{u} × SSet.{u} ⥤ SSet.{u} where
  obj X := simplicialJoin X.1 X.2
  map f := simplicialJoinMap f.1 f.2
  map_id X := by
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj X.1) (emptyAugmentation.{u}.obj X.2)
    apply NatTrans.ext
    funext U
    change (CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map (𝟙 X.1))
      (emptyAugmentation.{u}.map (𝟙 X.2))).app _ = _
    rw [emptyAugmentation.map_id, emptyAugmentation.map_id,
      dayConvolutionMap_id]
    rfl
  map_comp {X Y Z} f g := by
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj X.1) (emptyAugmentation.{u}.obj X.2)
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj Y.1) (emptyAugmentation.{u}.obj Y.2)
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj Z.1) (emptyAugmentation.{u}.obj Z.2)
    apply NatTrans.ext
    funext U
    change (CategoryTheory.MonoidalCategory.DayConvolution.map
      (emptyAugmentation.{u}.map (f.1 ≫ g.1))
      (emptyAugmentation.{u}.map (f.2 ≫ g.2))).app _ = _
    rw [emptyAugmentation.map_comp, emptyAugmentation.map_comp,
      ← dayConvolutionMap_comp]
    rfl

/-- The bifunctor object is the previously defined simplicial join. -/
def ordinaryJoinBifunctorObjIso (X Y : SSet.{u}) :
    ordinaryJoinBifunctor.{u}.obj (X, Y) ≅ simplicialJoin X Y :=
  Iso.refl _

lemma ordinaryJoinBifunctor_map_isIso {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso (ordinaryJoinBifunctor.{u}.map
      ((f, g) : (X, Y) ⟶ (X', Y'))) := by
  let fg : (X, Y) ⟶ (X', Y') := (f, g)
  letI : IsIso fg := by
    apply IsIso.mk
    refine ⟨(inv f, inv g), ?_, ?_⟩ <;> ext <;> simp [fg]
  change IsIso (ordinaryJoinBifunctor.{u}.map fg)
  infer_instance

/-- Joining on the left carries the standard face isomorphism to an
isomorphism of ordinary joins. -/
noncomputable def ordinaryJoinFaceIso (m n : ℕ) (j : Fin (n + 2)) :
    ordinaryJoinBifunctor.{u}.obj ((Δ[m] : SSet.{u}), Δ[n]) ≅
      ordinaryJoinBifunctor.{u}.obj
        ((Δ[m] : SSet.{u}), (SSet.stdSimplex.face {j}ᶜ : SSet.{u})) := by
  let e := SSet.stdSimplex.faceSingletonComplIso.{u} j
  let h : ((Δ[m] : SSet.{u}), (Δ[n] : SSet.{u})) ⟶
      ((Δ[m] : SSet.{u}), (SSet.stdSimplex.face {j}ᶜ : SSet.{u})) :=
    (𝟙 _, e.hom)
  letI : IsIso h := by
    apply IsIso.mk
    refine ⟨(𝟙 _, e.inv), ?_, ?_⟩ <;> ext <;> simp [h, e]
  exact asIso (ordinaryJoinBifunctor.{u}.map h)

/-- A right face of a representable join, transported from the standard
right coface through the functorial face isomorphism. -/
noncomputable def ordinaryJoinTransportedRightLeg
    (m n : ℕ) (j : Fin (n + 2)) :
    ordinaryJoinBifunctor.{u}.obj
          ((Δ[m] : SSet.{u}), (SSet.stdSimplex.face {j}ᶜ : SSet.{u})) ⟶
      (Δ[m + (n + 1) + 1] : SSet.{u}) :=
  (ordinaryJoinFaceIso.{u} m n j).inv ≫
    ordinaryJoinBifunctor.{u}.map
      ((𝟙 (Δ[m] : SSet.{u}),
        SSet.stdSimplex.map (SimplexCategory.δ j)) :
        ((Δ[m] : SSet.{u}), (Δ[n] : SSet.{u})) ⟶
          ((Δ[m] : SSet.{u}), (Δ[n + 1] : SSet.{u}))) ≫
    (simplicialJoinStdSimplexIsoNat m (n + 1)).hom

instance ordinaryJoinTransportedRightLeg_mono
    (m n : ℕ) (j : Fin (n + 2)) :
    Mono (ordinaryJoinTransportedRightLeg.{u} m n j) := by
  let q := ordinaryJoinBifunctor.{u}.map
      ((𝟙 (Δ[m] : SSet.{u}),
        SSet.stdSimplex.map (SimplexCategory.δ j)) :
        ((Δ[m] : SSet.{u}), (Δ[n] : SSet.{u})) ⟶
          ((Δ[m] : SSet.{u}), (Δ[n + 1] : SSet.{u}))) ≫
      (simplicialJoinStdSimplexIsoNat m (n + 1)).hom
  haveI : Mono q := by
    dsimp [q, ordinaryJoinBifunctor]
    rw [simplicialJoinStdSimplexIsoNat_naturality_rightCoface]
    haveI : Mono (SSet.stdSimplex.map
        (SimplexCategory.δ
          (⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)))) := by
      change Mono (SSet.stdSimplex.δ
        (⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)))
      infer_instance
    infer_instance
  unfold ordinaryJoinTransportedRightLeg
  infer_instance

lemma ordinaryJoinTransportedRightLeg_range
    (m n : ℕ) (j : Fin (n + 2)) :
    SSet.Subcomplex.range (ordinaryJoinTransportedRightLeg.{u} m n j) =
      SSet.stdSimplex.face
        ({(⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3))}ᶜ) := by
  rw [ordinaryJoinTransportedRightLeg, SSet.Subcomplex.range_comp,
    SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top]
  exact representableJoin_rightCoface_range.{u} m n j

/-- Two transported right faces meet in the transported codimension-two
face obtained by deleting both shifted right-block vertices. -/
lemma ordinaryJoinTransportedRightLeg_ranges_inf
    (m n : ℕ) (j k : Fin (n + 2)) :
    SSet.Subcomplex.range (ordinaryJoinTransportedRightLeg.{u} m n j) ⊓
        SSet.Subcomplex.range (ordinaryJoinTransportedRightLeg.{u} m n k) =
      SSet.stdSimplex.face
        ({(⟨m + 1 + j.val, by omega⟩ : Fin (m + n + 3)),
          (⟨m + 1 + k.val, by omega⟩ : Fin (m + n + 3))}ᶜ) := by
  rw [ordinaryJoinTransportedRightLeg_range,
    ordinaryJoinTransportedRightLeg_range, SSet.stdSimplex.face_inter_face]
  congr 1
  ext x
  simp

theorem dayInternalHomMap_comp
    {F G G' G'' H H' H'' : AugmentedSSet.{u}}
    (ℓ : CategoryTheory.MonoidalCategory.DayConvolutionInternalHom F G H)
    (ℓ' : CategoryTheory.MonoidalCategory.DayConvolutionInternalHom F G' H')
    (ℓ'' : CategoryTheory.MonoidalCategory.DayConvolutionInternalHom F G'' H'')
    (f : G ⟶ G') (g : G' ⟶ G'') :
    ℓ.map (f ≫ g) ℓ'' = ℓ.map f ℓ' ≫ ℓ'.map g ℓ'' := by
  apply NatTrans.ext
  funext c
  apply Wedge.IsLimit.hom_ext (ℓ''.isLimitWedge c)
  rintro (j | j)
  · change (ℓ.map (f ≫ g) ℓ'').app c ≫
      ℓ''.π c (Opposite.op (WithInitial.of j)) =
        (ℓ.map f ℓ').app c ≫ (ℓ'.map g ℓ'').app c ≫
          ℓ''.π c (Opposite.op (WithInitial.of j))
    rw [ℓ.map_app_comp_π, NatTrans.comp_app,
      ℓ'.map_app_comp_π, ← Category.assoc, ℓ.map_app_comp_π]
    simp
  · change (ℓ.map (f ≫ g) ℓ'').app c ≫
      ℓ''.π c (Opposite.op WithInitial.star) =
        (ℓ.map f ℓ').app c ≫ (ℓ'.map g ℓ'').app c ≫
          ℓ''.π c (Opposite.op WithInitial.star)
    rw [ℓ.map_app_comp_π, NatTrans.comp_app,
      ℓ'.map_app_comp_π, ← Category.assoc, ℓ.map_app_comp_π]
    simp

/-- Day convolution by a fixed augmented simplicial set, as a functor in the
right variable. -/
def augmentedDayTensorLeft (F : AugmentedSSet.{u}) :
    AugmentedSSet.{u} ⥤ AugmentedSSet.{u} where
  obj K :=
    letI := augmentedDayConvolution F K
    CategoryTheory.MonoidalCategory.DayConvolution.convolution F K
  map {K K'} f := by
    letI := augmentedDayConvolution F K
    letI := augmentedDayConvolution F K'
    exact CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F) f
  map_id K := by
    letI := augmentedDayConvolution F K
    exact dayConvolutionMap_id F K
  map_comp {K K' K''} f g := by
    letI := augmentedDayConvolution F K
    letI := augmentedDayConvolution F K'
    letI := augmentedDayConvolution F K''
    exact (dayConvolutionMap_comp (𝟙 F) (𝟙 F) f g).symm

/-- If the left map is the identity, a join map is the restriction of the
map of the single fixed left-convolution functor.  This form keeps all
intermediate Day-convolution instances coherent across long composites. -/
lemma simplicialJoinMap_id_eq_augmentedDayTensorLeft_map
    {Y Y' : SSet.{u}} (X : SSet.{u}) (f : Y ⟶ Y') :
    simplicialJoinMap (𝟙 X) f =
      forgetAugmentation.{u}.map
        ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj X)).map
          (emptyAugmentation.{u}.map f)) := by
  unfold simplicialJoinMap augmentedDayTensorLeft
  rw [emptyAugmentation.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chosen Day internal hom, functorial in its target. -/
def augmentedDayInternalHomFunctor (F : AugmentedSSet.{u}) :
    AugmentedSSet.{u} ⥤ AugmentedSSet.{u} where
  obj G := augmentedDayInternalHom F G
  map {G G'} f :=
    (augmentedDayInternalHomStructure F G).map f
      (augmentedDayInternalHomStructure F G')
  map_id G := by
    apply NatTrans.ext
    funext c
    apply Wedge.IsLimit.hom_ext
      ((augmentedDayInternalHomStructure F G).isLimitWedge c)
    rintro (j | j)
    · change ((augmentedDayInternalHomStructure F G).map (𝟙 G)
          (augmentedDayInternalHomStructure F G)).app c ≫
          (augmentedDayInternalHomStructure F G).π c
            (Opposite.op (WithInitial.of j)) = _
      rw [(augmentedDayInternalHomStructure F G).map_app_comp_π]
      simp
    · change ((augmentedDayInternalHomStructure F G).map (𝟙 G)
          (augmentedDayInternalHomStructure F G)).app c ≫
          (augmentedDayInternalHomStructure F G).π c
            (Opposite.op WithInitial.star) = _
      rw [(augmentedDayInternalHomStructure F G).map_app_comp_π]
      simp
  map_comp f g :=
    dayInternalHomMap_comp
      (augmentedDayInternalHomStructure F _)
      (augmentedDayInternalHomStructure F _)
      (augmentedDayInternalHomStructure F _) f g
/-- The tensor-hom correspondence for augmented Day convolution. -/
def augmentedDayHomEquiv (F K G : AugmentedSSet.{u}) :
    letI := augmentedDayConvolution F K
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K ⟶ G) ≃
      (K ⟶ augmentedDayInternalHom F G) := by
  letI hFK := augmentedDayConvolution F K
  letI hFH := augmentedDayConvolution F (augmentedDayInternalHom F G)
  let ℓG := augmentedDayInternalHomStructure F G
  let ℓFK := augmentedDayInternalHomStructure F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K)
  letI hFHK := augmentedDayConvolution F (augmentedDayInternalHom F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K))
  let ℓFH := augmentedDayInternalHomStructure F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F
      (augmentedDayInternalHom F G))
  exact
    { toFun := fun φ ↦ ℓFK.coev_app ≫ ℓFK.map φ ℓG
      invFun := fun ψ ↦
        CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F) ψ ≫ ℓG.ev_app
      left_inv := by
        intro φ
        change CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F)
          (ℓFK.coev_app ≫ ℓFK.map φ ℓG) ≫ ℓG.ev_app = φ
        have hm := dayConvolutionMap_comp (𝟙 F) (𝟙 F)
          ℓFK.coev_app (ℓFK.map φ ℓG)
        simp only [Category.comp_id] at hm
        rw [← hm, Category.assoc, ℓFK.ev_naturality_app ℓG φ]
        rw [← Category.assoc,
          CategoryTheory.MonoidalCategory.DayConvolutionInternalHom.left_triangle_components]
        simp
      right_inv := by
        intro ψ
        change ℓFK.coev_app ≫
          ℓFK.map
            (CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F) ψ ≫
              ℓG.ev_app) ℓG = ψ
        rw [dayInternalHomMap_comp ℓFK ℓFH ℓG]
        rw [← Category.assoc, ← ℓFK.coev_naturality_app ψ ℓFH]
        rw [Category.assoc]
        rw [CategoryTheory.MonoidalCategory.DayConvolutionInternalHom.right_triangle_components]
        simp }

set_option backward.isDefEq.respectTransparency false in
/-- Convolution by `F` is left adjoint to the chosen Day internal hom. -/
def augmentedDayAdjunction (F : AugmentedSSet.{u}) :
    augmentedDayTensorLeft F ⊣ augmentedDayInternalHomFunctor F :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun K G ↦ augmentedDayHomEquiv F K G
      homEquiv_naturality_left_symm := by
        intro K' K G f g
        letI := augmentedDayConvolution F K'
        letI := augmentedDayConvolution F K
        letI := augmentedDayConvolution F
          ((augmentedDayInternalHomFunctor F).obj G)
        letI := augmentedDayConvolution F (augmentedDayInternalHom F G)
        change CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F)
            (f ≫ g) ≫ (augmentedDayInternalHomStructure F G).ev_app =
          CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F) f ≫
            (CategoryTheory.MonoidalCategory.DayConvolution.map (𝟙 F) g ≫
              (augmentedDayInternalHomStructure F G).ev_app)
        rw [← Category.assoc, dayConvolutionMap_comp]
        simp
      homEquiv_naturality_right := by
        intro K G G' f g
        letI := augmentedDayConvolution F K
        letI := augmentedDayConvolution F
          (augmentedDayInternalHom F
            (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K))
        let f' : CategoryTheory.MonoidalCategory.DayConvolution.convolution F K ⟶ G := f
        change (augmentedDayInternalHomStructure F
            (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K)).coev_app ≫
              (augmentedDayInternalHomStructure F
                (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K)).map (f' ≫ g)
                (augmentedDayInternalHomStructure F G') =
          ((augmentedDayInternalHomStructure F
              (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K)).coev_app ≫
            (augmentedDayInternalHomStructure F
              (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K)).map f'
              (augmentedDayInternalHomStructure F G)) ≫
            (augmentedDayInternalHomStructure F G).map g
              (augmentedDayInternalHomStructure F G')
        rw [dayInternalHomMap_comp
          (augmentedDayInternalHomStructure F
            (CategoryTheory.MonoidalCategory.DayConvolution.convolution F K))
          (augmentedDayInternalHomStructure F G)
          (augmentedDayInternalHomStructure F G')]
        simp only [Category.assoc] }

/-- Naturality of the augmented Day tensor-hom transpose under
precomposition in the right tensor variable. -/
lemma augmentedDayHomEquiv_precomp
    (F K K' G : AugmentedSSet.{u}) (f : K' ⟶ K)
    (φ : (augmentedDayTensorLeft F).obj K ⟶ G) :
    augmentedDayHomEquiv F K' G ((augmentedDayTensorLeft F).map f ≫ φ) =
      f ≫ augmentedDayHomEquiv F K G φ :=
  (augmentedDayAdjunction F).homEquiv_naturality_left f φ

noncomputable instance augmentedDayTensorLeft_preservesColimits
    (F : AugmentedSSet.{u}) : PreservesColimits (augmentedDayTensorLeft F) :=
  (augmentedDayAdjunction F).leftAdjoint_preservesColimits

/-- The horn multicofork after singleton augmentation and convolution on the
left by an augmented standard simplex. -/
noncomputable def augmentedRepresentableJoinHornCocone (m : ℕ) {n : ℕ}
    (i : Fin (n + 1)) :
    Cocone
      ((((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
          SSet.Subcomplex.toSSetFunctor).multispan ⋙ singletonAugmentation.{u}) ⋙
        augmentedDayTensorLeft
          (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))) :=
  (augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))).mapCocone
    (singletonAugmentationHornCocone.{u} i)

/-- Convolution on the left by an augmented standard simplex preserves the
positive-dimensional horn multicofork. -/
noncomputable def augmentedRepresentableJoinHornIsColimit (m : ℕ) {n : ℕ}
    (i : Fin (n + 1)) (hn : 0 < n) :
    IsColimit (augmentedRepresentableJoinHornCocone.{u} m i) := by
  let F := emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})
  letI : PreservesColimitsOfSize.{0, 0} (augmentedDayTensorLeft F) :=
    (augmentedDayAdjunction F).leftAdjoint_preservesColimits
  exact isColimitOfPreserves (augmentedDayTensorLeft F)
    (singletonAugmentationHornIsColimit.{u} i hn)

/-- The ordinary simplicial cocone underlying the convolved horn
multicofork. -/
noncomputable def representableJoinHornCocone (m : ℕ) {n : ℕ}
    (i : Fin (n + 1)) :
    Cocone
      (((((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
            SSet.Subcomplex.toSSetFunctor).multispan ⋙ singletonAugmentation.{u}) ⋙
          augmentedDayTensorLeft
            (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))) ⋙
        forgetAugmentation.{u}) :=
  forgetAugmentation.{u}.mapCocone
    (augmentedRepresentableJoinHornCocone.{u} m i)

/-- The ordinary convolved horn multicofork is colimiting. -/
noncomputable def representableJoinHornIsColimit (m : ℕ) {n : ℕ}
    (i : Fin (n + 1)) (hn : 0 < n) :
    IsColimit (representableJoinHornCocone.{u} m i) := by
  apply evaluationJointlyReflectsColimits
  intro j
  let e := (evaluation AugmentedSimplexCategoryᵒᵖ (Type u)).obj
    (AugmentedSimplexCategory.inclusion.op.obj j)
  exact IsColimit.ofIsoColimit
    (isColimitOfPreserves e
      (augmentedRepresentableJoinHornIsColimit.{u} m i hn))
    (Functor.mapCoconeMapCocone _)

lemma representableJoinHornCocone_right_comp (m n : ℕ)
    (i : Fin (n + 2)) (j : ({i}ᶜ : Set (Fin (n + 2)))) :
    (representableJoinHornCocone.{u} m i).ι.app
          (.right j) ≫ representableJoinHornMap m (n + 1) i =
      ordinaryJoinTransportedRightLeg.{u} m n j.1 := by
  rw [representableJoinHornMap, ordinaryJoinTransportedRightLeg]
  rw [← Category.assoc]
  change (_ ≫ _) ≫ (simplicialJoinStdSimplexIsoNat m (n + 1)).hom =
    (_ ≫ _) ≫ (simplicialJoinStdSimplexIsoNat m (n + 1)).hom
  apply (cancel_mono (simplicialJoinStdSimplexIsoNat m (n + 1)).hom).mpr
  have hji : j.1 ≠ i := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using j.2
  let e := SSet.stdSimplex.faceSingletonComplIso.{u} j.1
  let h : ((Δ[m] : SSet.{u}), (Δ[n] : SSet.{u})) ⟶
      ((Δ[m] : SSet.{u}), (SSet.stdSimplex.face {j.1}ᶜ : SSet.{u})) :=
    (𝟙 _, e.hom)
  letI : IsIso h := by
    apply IsIso.mk
    refine ⟨(𝟙 _, e.inv), ?_, ?_⟩ <;> ext <;> simp [h, e]
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj (SSet.stdSimplex.face {j.1}ᶜ : SSet.{u}))
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj (Λ[n + 1, i] : SSet.{u}))
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u}))
  letI := augmentedDayConvolution
    (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    (emptyAugmentation.{u}.obj (Δ[n + 1] : SSet.{u}))
  have hface :
      (((SSet.horn.multicoequalizerDiagram i).multicofork.toLinearOrder.map
          SSet.Subcomplex.toSSetFunctor).ι.app (.right j)) =
        SSet.horn.faceι i j.1 hji := by
    rfl
  simp only [representableJoinHornCocone, augmentedRepresentableJoinHornCocone,
    singletonAugmentationHornCocone, Functor.mapCocone_ι_app]
  rw [hface]
  rw [← SSet.horn.faceSingletonComplIso_inv_ι i j.1 hji]
  unfold ordinaryJoinFaceIso
  change _ = inv (ordinaryJoinBifunctor.{u}.map h) ≫ _
  rw [← ordinaryJoinBifunctor.map_inv]
  have hinv : inv h = (𝟙 _, e.inv) := by
    rw [← cancel_mono h]
    ext <;> simp [h, e]
  rw [hinv]
  simp only [ordinaryJoinBifunctor, simplicialJoinMap]
  change Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op
        (CategoryTheory.MonoidalCategory.DayConvolution.map
          (𝟙 (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u})))
          (emptyAugmentation.{u}.map
            ((SSet.stdSimplex.faceSingletonComplIso j.1).inv ≫
              SSet.horn.ι i j.1 hji))) ≫ _ = _
  rw [emptyAugmentation.map_comp]
  change Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op (_ ≫ _) =
    Functor.whiskerLeft AugmentedSimplexCategory.inclusion.op (_ ≫ _)
  congr 1
  rw [dayConvolutionMap_comp, dayConvolutionMap_comp]
  simp only [emptyAugmentation.map_id, Category.id_comp]
  rw [← emptyAugmentation.map_comp, ← emptyAugmentation.map_comp]
  rw [Category.assoc, SSet.horn.ι_ι]
  rw [← emptyAugmentation.map_comp]
  rfl

/-- The initial representable join-horn subcomplex is the union of the ranges
of the convolved codimension-one face pieces. -/
lemma representableJoinHornInitial_eq_iSup_multicoforkRanges
    (m n : ℕ) (i : Fin (n + 1)) (hn : 0 < n) :
    representableJoinHornInitial m n i =
      ⨆ j, SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app j ≫
          representableJoinHornMap m n i) := by
  exact SSet.range_eq_iSup_of_isColimit
    (representableJoinHornIsColimit.{u} m i hn)
    (representableJoinHornMap m n i)

lemma representableJoinHornCocone_right_comp_range (m n : ℕ)
    (i : Fin (n + 2)) (j : ({i}ᶜ : Set (Fin (n + 2)))) :
    SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app (.right j) ≫
          representableJoinHornMap m (n + 1) i) =
      SSet.stdSimplex.face
        ({(⟨m + 1 + j.1.val, by omega⟩ : Fin (m + (n + 1) + 2))}ᶜ) := by
  rw [representableJoinHornCocone_right_comp]
  exact ordinaryJoinTransportedRightLeg_range m n j.1

lemma representableJoinHornCocone_right_comp_ranges_inf
    (m n : ℕ) (i : Fin (n + 2))
    (j k : ({i}ᶜ : Set (Fin (n + 2)))) :
    SSet.Subcomplex.range
          ((representableJoinHornCocone.{u} m i).ι.app (.right j) ≫
            representableJoinHornMap m (n + 1) i) ⊓
        SSet.Subcomplex.range
          ((representableJoinHornCocone.{u} m i).ι.app (.right k) ≫
            representableJoinHornMap m (n + 1) i) =
      SSet.stdSimplex.face
        ({(⟨m + 1 + j.1.val, by omega⟩ : Fin (m + n + 3)),
          (⟨m + 1 + k.1.val, by omega⟩ : Fin (m + n + 3))}ᶜ) := by
  rw [representableJoinHornCocone_right_comp_range,
    representableJoinHornCocone_right_comp_range]
  rw [← ordinaryJoinTransportedRightLeg_range m n j.1,
    ← ordinaryJoinTransportedRightLeg_range m n k.1]
  exact ordinaryJoinTransportedRightLeg_ranges_inf m n j.1 k.1

set_option backward.isDefEq.respectTransparency false in
/-- A left object of the convolved horn multicofork maps onto exactly the
intersection of its two transported right faces. -/
lemma representableJoinHornCocone_left_comp_range
    (m n : ℕ) (i : Fin (n + 3))
    (a : (Limits.MultispanShape.ofLinearOrder
      ({i}ᶜ : Set (Fin (n + 3)))).L) :
    SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
          representableJoinHornMap m (n + 2) i) =
      SSet.stdSimplex.face
        ({(⟨m + 1 + a.1.1.1.val, by omega⟩ : Fin (m + n + 4)),
          (⟨m + 1 + a.1.2.1.val, by omega⟩ : Fin (m + n + 4))}ᶜ) := by
  let j := a.1.1
  let k := a.1.2
  have hjk : j.1 < k.1 := a.2
  let e := ordinaryJoinBifunctor.{u}.map
    ((𝟙 (Δ[m] : SSet.{u}), (SSet.stdSimplex.facePairComplIso.{u}
      j.1 k.1 hjk).hom) :
      ((Δ[m] : SSet.{u}), (Δ[n] : SSet.{u})) ⟶
        ((Δ[m] : SSet.{u}),
          (SSet.stdSimplex.face {j.1, k.1}ᶜ : SSet.{u})))
  have heq : e ≫ (representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
        representableJoinHornMap m (n + 2) i =
      (simplicialJoinStdSimplexIsoNat m n).hom ≫
        SSet.stdSimplex.map (SimplexCategory.δ
          (⟨m + 1 + (k.1.pred (Fin.ne_zero_of_lt hjk)).val, by omega⟩ :
            Fin (m + n + 3))) ≫
        SSet.stdSimplex.map (SimplexCategory.δ
          (⟨m + 1 + j.1.val, by omega⟩ : Fin (m + n + 4))) := by
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
      (emptyAugmentation.{u}.obj
        (SSet.stdSimplex.face {j.1, k.1}ᶜ : SSet.{u}))
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
      (emptyAugmentation.{u}.obj (Λ[n + 2, i] : SSet.{u}))
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
      (emptyAugmentation.{u}.obj (Δ[n] : SSet.{u}))
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
      (emptyAugmentation.{u}.obj (Δ[n + 1] : SSet.{u}))
    letI := augmentedDayConvolution
      (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
      (emptyAugmentation.{u}.obj (Δ[n + 2] : SSet.{u}))
    conv_rhs => rw [← Category.assoc]
    rw [← simplicialJoinStdSimplexIsoNat_naturality_rightCoface.{u}
      m n (k.1.pred (Fin.ne_zero_of_lt hjk))]
    rw [Category.assoc,
      ← simplicialJoinStdSimplexIsoNat_naturality_rightCoface.{u}
        m (n + 1) j.1]
    rw [representableJoinHornMap, ← Category.assoc]
    change ((e ≫ (representableJoinHornCocone.{u} m i).ι.app (.left a)) ≫
        simplicialJoinMap (𝟙 (Δ[m] : SSet.{u})) (SSet.horn (n + 2) i).ι) ≫
          (simplicialJoinStdSimplexIsoNat m (n + 2)).hom =
      (simplicialJoinMap (𝟙 (Δ[m] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.δ
            (k.1.pred (Fin.ne_zero_of_lt hjk)))) ≫
        simplicialJoinMap (𝟙 (Δ[m] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.δ j.1))) ≫
            (simplicialJoinStdSimplexIsoNat m (n + 2)).hom
    apply (cancel_mono (simplicialJoinStdSimplexIsoNat m (n + 2)).hom).mpr
    simp only [e, ordinaryJoinBifunctor, representableJoinHornCocone,
      augmentedRepresentableJoinHornCocone, singletonAugmentationHornCocone,
      Functor.mapCocone_ι_app]
    let l := (((SSet.horn.multicoequalizerDiagram i).multicofork.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor).ι.app (.left a))
    have hface : l ≫ (SSet.horn (n + 2) i).ι =
        (SSet.stdSimplex.face {j.1, k.1}ᶜ).ι := by
      rfl
    let F := augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))
    have hF : F.map (emptyAugmentation.{u}.map l) ≫
          F.map (emptyAugmentation.{u}.map (SSet.horn (n + 2) i).ι) =
        F.map (emptyAugmentation.{u}.map
          (SSet.stdSimplex.face {j.1, k.1}ᶜ).ι) := by
      rw [← F.map_comp, ← emptyAugmentation.map_comp, hface]
    have hforget := congrArg forgetAugmentation.{u}.map hF
    simp only [forgetAugmentation.map_comp] at hforget
    dsimp [F, l] at hforget
    simp_rw [simplicialJoinMap_id_eq_augmentedDayTensorLeft_map]
    slice_lhs 2 3 => rw [hforget]
    rw [← forgetAugmentation.map_comp, ← forgetAugmentation.map_comp]
    congr 1
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    rw [← emptyAugmentation.map_comp, ← emptyAugmentation.map_comp]
    congr 1
    exact SSet.stdSimplex.facePairComplIso_hom_ι' j.1 k.1 hjk
  let J := (⟨m + 1 + j.1.val, by omega⟩ : Fin (m + n + 4))
  let K := (⟨m + 1 + k.1.val, by omega⟩ : Fin (m + n + 4))
  have hJK : J < K := by simpa [J, K, Fin.lt_def] using hjk
  let kp := k.1.pred (Fin.ne_zero_of_lt hjk)
  let KP := K.pred (Fin.ne_zero_of_lt hJK)
  have hKP : (⟨m + 1 + kp.val, by omega⟩ : Fin (m + n + 3)) = KP := by
    apply Fin.ext
    simp [kp, KP, K]
    omega
  rw [hKP] at heq
  have heIso : IsIso e := by
    dsimp [e]
    apply ordinaryJoinBifunctor_map_isIso
  calc
    SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
          representableJoinHornMap m (n + 2) i) =
      SSet.Subcomplex.range
        ((simplicialJoinStdSimplexIsoNat m n).hom ≫
          SSet.stdSimplex.map (SimplexCategory.δ KP) ≫
          SSet.stdSimplex.map (SimplexCategory.δ J)) :=
        subcomplex_range_eq_of_precomp_iso e _ _ heq
    _ = SSet.Subcomplex.range
        (SSet.stdSimplex.map (SimplexCategory.δ KP) ≫
          SSet.stdSimplex.map (SimplexCategory.δ J)) := by
      symm
      apply subcomplex_range_eq_of_precomp_iso
        (simplicialJoinStdSimplexIsoNat m n).hom
      rfl
    _ = SSet.Subcomplex.range
        ((SSet.stdSimplex.facePairComplIso.{u} J K hJK).hom ≫
          (SSet.stdSimplex.face {J, K}ᶜ).ι) := by
      congr 1
      exact (SSet.stdSimplex.facePairComplIso_hom_ι' J K hJK).symm
    _ = SSet.stdSimplex.face {J, K}ᶜ := by
      rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top,
        SSet.Subcomplex.image_top]
      ext U x
      simp [SSet.Subcomplex.range]
    _ = SSet.stdSimplex.face
        ({(⟨m + 1 + a.1.1.1.val, by omega⟩ : Fin (m + n + 4)),
          (⟨m + 1 + a.1.2.1.val, by omega⟩ : Fin (m + n + 4))}ᶜ) := by
      rfl

/-- Every left leg of the convolved horn multicofork remains a monomorphism
after mapping to the ambient representable join simplex. -/
lemma representableJoinHornCocone_left_comp_mono
    (m n : ℕ) (i : Fin (n + 3))
    (a : (Limits.MultispanShape.ofLinearOrder
      ({i}ᶜ : Set (Fin (n + 3)))).L) :
    Mono ((representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
      representableJoinHornMap m (n + 2) i) := by
  let f := (representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
    representableJoinHornMap m (n + 2) i
  let tr := SSet.Subcomplex.toRange f
  let j := a.1.1
  let k := a.1.2
  have hjk : j.1 < k.1 := a.2
  let e := ordinaryJoinBifunctor.{u}.map
    ((𝟙 (Δ[m] : SSet.{u}), (SSet.stdSimplex.facePairComplIso.{u}
      j.1 k.1 hjk).hom) :
      ((Δ[m] : SSet.{u}), (Δ[n] : SSet.{u})) ⟶
        ((Δ[m] : SSet.{u}),
          (SSet.stdSimplex.face {j.1, k.1}ᶜ : SSet.{u})))
  letI : IsIso e := by
    dsimp [e]
    apply ordinaryJoinBifunctor_map_isIso
  let J := (⟨m + 1 + j.1.val, by omega⟩ : Fin (m + n + 4))
  let K := (⟨m + 1 + k.1.val, by omega⟩ : Fin (m + n + 4))
  have hJK : J < K := by simpa [J, K, Fin.lt_def] using hjk
  have hr : SSet.Subcomplex.range f = SSet.stdSimplex.face {J, K}ᶜ := by
    exact representableJoinHornCocone_left_comp_range m n i a
  let E := (asIso e).symm ≪≫ simplicialJoinStdSimplexIsoNat m n ≪≫
    SSet.stdSimplex.facePairComplIso J K hJK ≪≫
      SSet.Subcomplex.toSSetFunctor.mapIso (eqToIso hr.symm)
  haveI : Mono tr := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    rw [mono_iff_injective]
    letI : Finite ((SSet.Subcomplex.toSSetFunctor.obj
        (SSet.Subcomplex.range f)).obj U) :=
      Finite.of_injective ((SSet.Subcomplex.range f).ι.app U)
        ((mono_iff_injective _).mp inferInstance)
    letI : Finite ((ordinaryJoinBifunctor.{u}.obj
        ((Δ[m] : SSet.{u}), (SSet.stdSimplex.face {j.1, k.1}ᶜ : SSet.{u}))).obj U) :=
      Finite.of_injective (E.app U).toEquiv (E.app U).toEquiv.injective
    apply (Finite.injective_iff_surjective_of_equiv ((E.app U).toEquiv)).2
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  change Mono f
  change Mono (tr ≫ (SSet.Subcomplex.range f).ι)
  infer_instance

lemma representableJoinHornCocone_left_comp_range_eq_inf
    (m n : ℕ) (i : Fin (n + 3))
    (a : (Limits.MultispanShape.ofLinearOrder
      ({i}ᶜ : Set (Fin (n + 3)))).L) :
    SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
          representableJoinHornMap m (n + 2) i) =
      SSet.Subcomplex.range
          ((representableJoinHornCocone.{u} m i).ι.app
              (.right ((Limits.MultispanShape.ofLinearOrder
                ({i}ᶜ : Set (Fin (n + 3)))).fst a)) ≫
            representableJoinHornMap m (n + 2) i) ⊓
        SSet.Subcomplex.range
          ((representableJoinHornCocone.{u} m i).ι.app
              (.right ((Limits.MultispanShape.ofLinearOrder
                ({i}ᶜ : Set (Fin (n + 3)))).snd a)) ≫
            representableJoinHornMap m (n + 2) i) := by
  rw [representableJoinHornCocone_left_comp_range,
    representableJoinHornCocone_right_comp_ranges_inf]
  rfl

lemma representableJoinHornInitial_eq_iSup_rightRanges
    (m n : ℕ) (i : Fin (n + 2)) :
    representableJoinHornInitial m (n + 1) i =
      ⨆ (j : ({i}ᶜ : Set (Fin (n + 2)))), SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app (.right j) ≫
          representableJoinHornMap m (n + 1) i) := by
  rw [representableJoinHornInitial_eq_iSup_multicoforkRanges m (n + 1) i (by omega)]
  apply le_antisymm
  · apply iSup_le
    rintro (a | j)
    · refine le_iSup_of_le
        ((Limits.MultispanShape.ofLinearOrder
          ({i}ᶜ : Set (Fin (n + 2)))).fst a) ?_
      let f := Limits.WalkingMultispan.Hom.fst
        (J := Limits.MultispanShape.ofLinearOrder ({i}ᶜ : Set (Fin (n + 2)))) a
      have hnat := (representableJoinHornCocone.{u} m i).ι.naturality f
      have hleg :
          ((((((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
                SSet.Subcomplex.toSSetFunctor).multispan ⋙ singletonAugmentation.{u}) ⋙
              augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))) ⋙
            forgetAugmentation.{u}).map f) ≫
            (representableJoinHornCocone.{u} m i).ι.app
              (.right ((Limits.MultispanShape.ofLinearOrder
                ({i}ᶜ : Set (Fin (n + 2)))).fst a)) =
          (representableJoinHornCocone.{u} m i).ι.app (.left a) := by
        exact hnat.trans (Category.comp_id _)
      rw [← hleg]
      calc
        SSet.Subcomplex.range
            (((((((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
                    SSet.Subcomplex.toSSetFunctor).multispan ⋙ singletonAugmentation.{u}) ⋙
                  augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))) ⋙
                forgetAugmentation.{u}).map f ≫
              (representableJoinHornCocone.{u} m i).ι.app (.right
                ((Limits.MultispanShape.ofLinearOrder
                  ({i}ᶜ : Set (Fin (n + 2)))).fst a))) ≫
            representableJoinHornMap m (n + 1) i) =
          SSet.Subcomplex.range
            (((((((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
                    SSet.Subcomplex.toSSetFunctor).multispan ⋙ singletonAugmentation.{u}) ⋙
                  augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))) ⋙
                forgetAugmentation.{u}).map f) ≫
              ((representableJoinHornCocone.{u} m i).ι.app (.right
                  ((Limits.MultispanShape.ofLinearOrder
                    ({i}ᶜ : Set (Fin (n + 2)))).fst a)) ≫
                representableJoinHornMap m (n + 1) i)) := by rw [Category.assoc]
        _ ≤ _ := by
          rw [SSet.Subcomplex.range_comp]
          apply SSet.Subcomplex.image_le_range
    · exact le_iSup (fun k ↦ SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app (.right k) ≫
          representableJoinHornMap m (n + 1) i)) j
  · apply iSup_le
    intro j
    exact le_iSup (fun k ↦ SSet.Subcomplex.range
      ((representableJoinHornCocone.{u} m i).ι.app k ≫
        representableJoinHornMap m (n + 1) i)) (.right j)

/-- The range of the representable join-horn map is the multicoequalizer of
the ranges of its right-face legs along their pairwise intersections. -/
noncomputable def representableJoinHornRangeMulticoequalizerDiagram
    (m n : ℕ) (i : Fin (n + 2)) :
    SSet.Subcomplex.MulticoequalizerDiagram
      (representableJoinHornInitial.{u} m (n + 1) i)
      (fun j : ({i}ᶜ : Set (Fin (n + 2))) ↦ SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app (.right j) ≫
          representableJoinHornMap m (n + 1) i))
      (fun j k ↦ SSet.Subcomplex.range
          ((representableJoinHornCocone.{u} m i).ι.app (.right j) ≫
            representableJoinHornMap m (n + 1) i) ⊓
        SSet.Subcomplex.range
          ((representableJoinHornCocone.{u} m i).ι.app (.right k) ≫
            representableJoinHornMap m (n + 1) i)) where
  iSup_eq := (representableJoinHornInitial_eq_iSup_rightRanges m n i).symm
  eq_inf _ _ := rfl

/-- The canonical multicoequalizer cocone of the right-face ranges and their
pairwise intersections is colimiting. -/
noncomputable def representableJoinHornRangeIsColimit
    (m n : ℕ) (i : Fin (n + 2)) :
    IsColimit
      ((representableJoinHornRangeMulticoequalizerDiagram.{u} m n i).multicofork.toLinearOrder.map
        SSet.Subcomplex.toSSetFunctor) :=
  (representableJoinHornRangeMulticoequalizerDiagram.{u} m n i).isColimit'

abbrev representableJoinHornSourceDiagram (m : ℕ) {n : ℕ} (i : Fin (n + 1)) :=
  (((((SSet.horn.multicoequalizerDiagram i).multispanIndex.toLinearOrder.map
      SSet.Subcomplex.toSSetFunctor).multispan ⋙ singletonAugmentation.{u}) ⋙
    augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[m] : SSet.{u}))) ⋙
    forgetAugmentation.{u})

abbrev representableJoinHornRangeDiagram (m n : ℕ) (i : Fin (n + 2)) :=
  (((representableJoinHornRangeMulticoequalizerDiagram.{u} m n i).multispanIndex.toLinearOrder.map
    SSet.Subcomplex.toSSetFunctor).multispan)

noncomputable def representableJoinHornDiagramComponentIso
    (m n : ℕ) (i : Fin (n + 3))
    (j : Limits.WalkingMultispan
      (Limits.MultispanShape.ofLinearOrder ({i}ᶜ : Set (Fin (n + 3))))) :
    (representableJoinHornSourceDiagram.{u} m i).obj j ≅
      (representableJoinHornRangeDiagram.{u} m (n + 1) i).obj j := by
  rcases j with a | j
  · let f := (representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
      representableJoinHornMap m (n + 2) i
    letI : Mono f := representableJoinHornCocone_left_comp_mono m n i a
    exact simplicialSetIsoRangeOfMono f ≪≫
      SSet.Subcomplex.toSSetFunctor.mapIso
        (eqToIso (representableJoinHornCocone_left_comp_range_eq_inf m n i a))
  · let f := (representableJoinHornCocone.{u} m i).ι.app (.right j) ≫
      representableJoinHornMap m (n + 2) i
    letI : Mono f := by
      dsimp [f]
      rw [representableJoinHornCocone_right_comp]
      exact ordinaryJoinTransportedRightLeg_mono m (n + 1) j.1
    exact simplicialSetIsoRangeOfMono f

set_option maxHeartbeats 2000000 in
-- This finite combinatorial normalization exceeds the default elaboration budget.
set_option backward.isDefEq.respectTransparency false in
noncomputable def representableJoinHornDiagramIso
    (m n : ℕ) (i : Fin (n + 3)) :
    representableJoinHornSourceDiagram.{u} m i ≅
      representableJoinHornRangeDiagram.{u} m (n + 1) i :=
  Limits.WalkingMultispan.functorExt
    (fun a ↦ representableJoinHornDiagramComponentIso m n i (.left a))
    (fun j ↦ representableJoinHornDiagramComponentIso m n i (.right j))
    (by
      intro a
      dsimp [representableJoinHornDiagramComponentIso,
        representableJoinHornSourceDiagram, representableJoinHornRangeDiagram]
      dsimp [simplicialSetIsoRangeOfMono]
      apply (cancel_mono (SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app
            (.right ((Limits.MultispanShape.ofLinearOrder
              ({i}ᶜ : Set (Fin (n + 3)))).fst a)) ≫
          representableJoinHornMap m (n + 2) i)).ι).mp
      simp only [Category.assoc, SSet.Subcomplex.toRange_ι]
      change ((representableJoinHornSourceDiagram.{u} m i).map
          (Limits.WalkingMultispan.Hom.fst a) ≫
          (representableJoinHornCocone.{u} m i).ι.app
            (.right ((Limits.MultispanShape.ofLinearOrder
              ({i}ᶜ : Set (Fin (n + 3)))).fst a))) ≫
            representableJoinHornMap m (n + 2) i =
        (representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
          representableJoinHornMap m (n + 2) i
      have hnat := (representableJoinHornCocone.{u} m i).ι.naturality
        (Limits.WalkingMultispan.Hom.fst a)
      have hleg : (representableJoinHornSourceDiagram.{u} m i).map
            (Limits.WalkingMultispan.Hom.fst a) ≫
          (representableJoinHornCocone.{u} m i).ι.app
            (.right ((Limits.MultispanShape.ofLinearOrder
              ({i}ᶜ : Set (Fin (n + 3)))).fst a)) =
          (representableJoinHornCocone.{u} m i).ι.app (.left a) :=
        hnat.trans (Category.comp_id _)
      exact congrArg (fun q ↦ q ≫ representableJoinHornMap m (n + 2) i) hleg)
    (by
      intro a
      dsimp [representableJoinHornDiagramComponentIso,
        representableJoinHornSourceDiagram, representableJoinHornRangeDiagram]
      dsimp [simplicialSetIsoRangeOfMono]
      apply (cancel_mono (SSet.Subcomplex.range
        ((representableJoinHornCocone.{u} m i).ι.app
            (.right ((Limits.MultispanShape.ofLinearOrder
              ({i}ᶜ : Set (Fin (n + 3)))).snd a)) ≫
          representableJoinHornMap m (n + 2) i)).ι).mp
      simp only [Category.assoc, SSet.Subcomplex.toRange_ι]
      change ((representableJoinHornSourceDiagram.{u} m i).map
          (Limits.WalkingMultispan.Hom.snd a) ≫
          (representableJoinHornCocone.{u} m i).ι.app
            (.right ((Limits.MultispanShape.ofLinearOrder
              ({i}ᶜ : Set (Fin (n + 3)))).snd a))) ≫
            representableJoinHornMap m (n + 2) i =
        (representableJoinHornCocone.{u} m i).ι.app (.left a) ≫
          representableJoinHornMap m (n + 2) i
      have hnat := (representableJoinHornCocone.{u} m i).ι.naturality
        (Limits.WalkingMultispan.Hom.snd a)
      have hleg : (representableJoinHornSourceDiagram.{u} m i).map
            (Limits.WalkingMultispan.Hom.snd a) ≫
          (representableJoinHornCocone.{u} m i).ι.app
            (.right ((Limits.MultispanShape.ofLinearOrder
              ({i}ᶜ : Set (Fin (n + 3)))).snd a)) =
          (representableJoinHornCocone.{u} m i).ι.app (.left a) :=
        hnat.trans (Category.comp_id _)
      exact congrArg (fun q ↦ q ≫ representableJoinHornMap m (n + 2) i) hleg)

noncomputable def representableJoinHornRangeCocone
    (m n : ℕ) (i : Fin (n + 3)) :=
  (representableJoinHornRangeMulticoequalizerDiagram.{u} m (n + 1) i).multicofork.toLinearOrder.map
    SSet.Subcomplex.toSSetFunctor

noncomputable def representableJoinHornRangeCoconePrecompose
    (m n : ℕ) (i : Fin (n + 3)) :
    Cocone (representableJoinHornSourceDiagram.{u} m i) :=
  (Cocone.precompose (representableJoinHornDiagramIso m n i).hom).obj
    (representableJoinHornRangeCocone m n i)

noncomputable def representableJoinHornRangeCoconePrecomposeIsColimit
    (m n : ℕ) (i : Fin (n + 3)) :
    IsColimit (representableJoinHornRangeCoconePrecompose.{u} m n i) :=
  (IsColimit.precomposeHomEquiv (representableJoinHornDiagramIso m n i)
      (representableJoinHornRangeCocone m n i)).symm
    (representableJoinHornRangeIsColimit.{u} m (n + 1) i)

noncomputable def representableJoinHornPointIso
    (m n : ℕ) (i : Fin (n + 3)) :
    (representableJoinHornCocone.{u} m i).pt ≅
      (representableJoinHornRangeCoconePrecompose.{u} m n i).pt :=
  (representableJoinHornIsColimit.{u} m i (by omega)).coconePointUniqueUpToIso
    (representableJoinHornRangeCoconePrecomposeIsColimit m n i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
-- This finite combinatorial normalization exceeds the default elaboration budget.
lemma representableJoinHornPointIso_hom
    (m n : ℕ) (i : Fin (n + 3)) :
    (representableJoinHornPointIso.{u} m n i).hom =
      SSet.Subcomplex.toRange (representableJoinHornMap m (n + 2) i) := by
  apply (representableJoinHornIsColimit.{u} m i (by omega)).hom_ext
  intro j
  dsimp only [representableJoinHornPointIso]
  rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
  rcases j with a | j
  · dsimp [representableJoinHornRangeCoconePrecompose,
      representableJoinHornRangeCocone, representableJoinHornDiagramIso,
      representableJoinHornDiagramComponentIso, representableJoinHornRangeDiagram,
      representableJoinHornSourceDiagram]
    dsimp [simplicialSetIsoRangeOfMono]
    apply (cancel_mono (representableJoinHornInitial m (n + 2) i).ι).mp
    rfl
  · dsimp [representableJoinHornRangeCoconePrecompose,
      representableJoinHornRangeCocone, representableJoinHornDiagramIso,
      representableJoinHornDiagramComponentIso, representableJoinHornRangeDiagram,
      representableJoinHornSourceDiagram]
    dsimp [simplicialSetIsoRangeOfMono]
    apply (cancel_mono (representableJoinHornInitial m (n + 2) i).ι).mp
    rfl

noncomputable instance representableJoinHornMap_mono
    (m n : ℕ) (i : Fin (n + 3)) :
    Mono (representableJoinHornMap.{u} m (n + 2) i) := by
  letI : IsIso
      (SSet.Subcomplex.toRange (representableJoinHornMap.{u} m (n + 2) i)) := by
    rw [← representableJoinHornPointIso_hom m n i]
    infer_instance
  rw [← SSet.Subcomplex.toRange_ι
    (f := representableJoinHornMap.{u} m (n + 2) i)]
  infer_instance

lemma representableJoinHornInitial_eq_iSup_shiftedRightFaces
    (m n : ℕ) (i : Fin (n + 2)) :
    representableJoinHornInitial m (n + 1) i =
      ⨆ (j : ({i}ᶜ : Set (Fin (n + 2)))), SSet.stdSimplex.face
        ({(⟨m + 1 + j.1.val, by omega⟩ : Fin (m + (n + 1) + 2))}ᶜ) := by
  rw [representableJoinHornInitial_eq_iSup_rightRanges]
  congr 1
  funext j
  exact representableJoinHornCocone_right_comp_range m n i j

lemma finset_compl_singleton_inf_eq_erase {N : ℕ}
    (S : Finset (Fin N)) (v : Fin N) :
    ({v}ᶜ : Finset (Fin N)) ⊓ S = S.erase v := by
  ext x
  simp

lemma subcomplex_iSup_inf_eq {X : SSet.{u}} {ι : Type*}
    (f : ι → X.Subcomplex) (A : X.Subcomplex) :
    (⨆ i, f i) ⊓ A = ⨆ i, f i ⊓ A := by
  ext U x
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  aesop

lemma representableJoinHornInitial_inf_joinSigmaOneFace_le_hornRange
    (m n : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1))) :
    representableJoinHornInitial m (n + 1) i ⊓
        SSet.stdSimplex.face.{u} (joinSigmaOneVertices m (n + 1) T) ≤
      joinSigmaOneHornRange m (n + 1) T i := by
  let f : ({i}ᶜ : Set (Fin (n + 2))) →
      (Δ[m + (n + 1) + 1] : SSet.{u}).Subcomplex := fun j ↦
    SSet.stdSimplex.face.{u}
      ({(⟨m + 1 + j.1.val, by omega⟩ : Fin (m + (n + 1) + 2))}ᶜ)
  rw [representableJoinHornInitial_eq_iSup_shiftedRightFaces]
  change (⨆ j, f j) ⊓
      SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T) ≤ _
  calc
    _ = ⨆ j, f j ⊓ SSet.stdSimplex.face
        (joinSigmaOneVertices m (n + 1) T) :=
      subcomplex_iSup_inf_eq f
        (SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T))
    _ ≤ _ := by
      apply iSup_le
      intro j
      change SSet.stdSimplex.face
          ({(⟨m + 1 + j.1.val, by omega⟩ : Fin (m + (n + 1) + 2))}ᶜ) ⊓
        SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T) ≤ _
      rw [SSet.stdSimplex.face_inter_face]
      rw [finset_compl_singleton_inf_eq_erase]
      exact joinSigmaOne_rightFace_le_hornRange m n T i j.1 (by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using j.2)

lemma joinSigmaOneFace_inf_smallerFace_le_hornRange
    (m n r : ℕ) (i : Fin (n + 2)) (T U : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) (hU : U.card ≤ r) :
    SSet.stdSimplex.face.{u} (joinSigmaOneVertices m (n + 1) U) ⊓
        SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T) ≤
      joinSigmaOneHornRange m (n + 1) T i := by
  have hnsub : ¬ T ⊆ U := by
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨t, htT, htU⟩ := Finset.not_subset.mp hnsub
  rw [SSet.stdSimplex.face_inter_face]
  apply (joinSigmaOne_leftFace_le_hornRange m n T i t htT).trans'
  apply (SSet.stdSimplex.face_le_face_iff _ _).mpr
  intro x hx
  simp [joinSigmaOneVertices, joinFirstVertices] at hx ⊢
  aesop

lemma joinSigmaOneFace_inf_sameCardFace_le_hornRange
    (m n r : ℕ) (i : Fin (n + 2)) (T U : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) (hU : U.card = r + 1) (hne : U ≠ T) :
    SSet.stdSimplex.face.{u} (joinSigmaOneVertices m (n + 1) U) ⊓
        SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T) ≤
      joinSigmaOneHornRange m (n + 1) T i := by
  have hnsub : ¬ T ⊆ U := by
    intro hsub
    have hEq : T = U := Finset.eq_of_subset_of_card_le hsub (by
      rw [hT, hU])
    exact hne hEq.symm
  obtain ⟨t, htT, htU⟩ := Finset.not_subset.mp hnsub
  rw [SSet.stdSimplex.face_inter_face]
  apply (joinSigmaOne_leftFace_le_hornRange m n T i t htT).trans'
  apply (SSet.stdSimplex.face_le_face_iff _ _).mpr
  intro x hx
  simp [joinSigmaOneVertices, joinFirstVertices] at hx ⊢
  aesop

lemma joinSigmaOneOfSimplex_inf_sameCardOfSimplex_le_hornRange
    (m n r : ℕ) (i : Fin (n + 2)) (T U : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) (hU : U.card = r + 1) (hne : U ≠ T) :
    SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) U) ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) ≤
      joinSigmaOneHornRange m (n + 1) T i := by
  rw [← joinSigmaOneFace_eq_ofSimplex, ← joinSigmaOneFace_eq_ofSimplex]
  exact joinSigmaOneFace_inf_sameCardFace_le_hornRange
    m n r i T U hT hU hne

lemma representableJoinHornStage_inf_joinSigmaOne_le_hornRange
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) :
    representableJoinHornStage m (n + 1) i r ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) ≤
      joinSigmaOneHornRange m (n + 1) T i := by
  rw [← joinSigmaOneFace_eq_ofSimplex]
  rw [representableJoinHornStage]
  have hdis : (representableJoinHornInitial m (n + 1) i ⊔
        ⨆ (U : Finset (Fin (m + 1))), ⨆ (_ : U.card ≤ r),
          SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) U)) ⊓
        SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T) =
      (representableJoinHornInitial m (n + 1) i ⊓
        SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T)) ⊔
      ((⨆ (U : Finset (Fin (m + 1))), ⨆ (_ : U.card ≤ r),
          SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) U)) ⊓
        SSet.stdSimplex.face (joinSigmaOneVertices m (n + 1) T)) := by
    ext V x
    change (_ ∨ _) ∧ _ ↔ (_ ∧ _) ∨ (_ ∧ _)
    tauto
  rw [hdis]
  apply sup_le
  · exact representableJoinHornInitial_inf_joinSigmaOneFace_le_hornRange m n i T
  · rw [subcomplex_iSup_inf_eq]
    apply iSup_le
    intro U V x hx
    have hxU' := hx.1
    have hxT := hx.2
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hxU'
    obtain ⟨hU, hxU⟩ := hxU'
    have hxUface : x ∈ (SSet.stdSimplex.face
        (joinSigmaOneVertices m (n + 1) U)).obj V := by
      rw [joinSigmaOneFace_eq_ofSimplex]
      exact hxU
    exact joinSigmaOneFace_inf_smallerFace_le_hornRange
      m n r i T U hT hU V ⟨hxUface, hxT⟩

lemma joinSigmaOne_leftErasedFace_le_stage_inf
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) (t : Fin (m + 1)) (ht : t ∈ T) :
    SSet.stdSimplex.face.{u}
        (joinSigmaOneVertices m (n + 1) (T.erase t)) ≤
      representableJoinHornStage m (n + 1) i r ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) := by
  apply le_inf
  · rw [joinSigmaOneFace_eq_ofSimplex]
    apply joinSigmaOne_of_card_le_stage
    rw [Finset.card_erase_of_mem ht, hT]
    omega
  · rw [← joinSigmaOneFace_eq_ofSimplex]
    apply (SSet.stdSimplex.face_le_face_iff _ _).mpr
    intro x hx
    simp [joinSigmaOneVertices, joinFirstVertices] at hx ⊢
    aesop

lemma joinSigmaOne_rightErasedFace_le_initial
    (m n : ℕ) (i j : Fin (n + 2)) (hji : j ≠ i)
    (T : Finset (Fin (m + 1))) :
    SSet.stdSimplex.face.{u}
        ((joinSigmaOneVertices m (n + 1) T).erase
          (joinShiftedVertex m (n + 1) j)) ≤
      representableJoinHornInitial m (n + 1) i := by
  rw [representableJoinHornInitial_eq_iSup_shiftedRightFaces]
  refine le_trans ((SSet.stdSimplex.face_le_face_iff _ _).mpr ?_)
    (le_iSup (fun k : ({i}ᶜ : Set (Fin (n + 2))) ↦
      SSet.stdSimplex.face
        ({(⟨m + 1 + k.1.val, by omega⟩ : Fin (m + (n + 1) + 2))}ᶜ))
      ⟨j, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff]⟩)
  intro x hx
  simp only [Finset.mem_compl, Finset.mem_singleton]
  intro h
  exact (Finset.mem_erase.mp hx).1 (by
    simpa [joinShiftedVertex] using h)

lemma joinSigmaOne_rightErasedFace_le_stage_inf
    (m n r : ℕ) (i j : Fin (n + 2)) (hji : j ≠ i)
    (T : Finset (Fin (m + 1))) :
    SSet.stdSimplex.face.{u}
        ((joinSigmaOneVertices m (n + 1) T).erase
          (joinShiftedVertex m (n + 1) j)) ≤
      representableJoinHornStage m (n + 1) i r ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) := by
  apply le_inf
  · exact (joinSigmaOne_rightErasedFace_le_initial m n i j hji T).trans
      le_sup_left
  · rw [← joinSigmaOneFace_eq_ofSimplex]
    apply (SSet.stdSimplex.face_le_face_iff _ _).mpr
    intro x hx
    exact Finset.mem_of_mem_erase hx

lemma joinSigmaOneHornRange_le_stage_inf
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) :
    joinSigmaOneHornRange m (n + 1) T i ≤
      representableJoinHornStage m (n + 1) i r ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) := by
  rw [joinSigmaOneHornRange_eq_iSup_erasedFaces]
  apply iSup_le
  rintro ⟨k, hk⟩
  by_cases hleft : k.val < T.card
  · obtain ⟨t, ht, hkt⟩ := joinSigmaOne_index_eq_first_of_lt_card
      (m := m) (n := n + 1) T k hleft
    subst k
    rw [joinSigmaOne_nth_first]
    have hr := joinSigmaOneFaceIso_leftCoface_range m n T t ht
    rw [joinSigmaOneFaceIso_coface_range, joinSigmaOne_nth_first] at hr
    rw [hr]
    exact joinSigmaOne_leftErasedFace_le_stage_inf m n r i T hT t ht
  · obtain ⟨j, hkj⟩ := joinSigmaOne_index_eq_right_of_card_le
      (m := m) (n := n + 1) T k
      (Nat.le_of_not_gt hleft)
    subst k
    have hji : j ≠ i := by
      intro h
      subst j
      exact hk rfl
    have hv : joinSigmaOne m (n + 1) T
        (joinSigmaOneDistinguishedIndex (n + 1) T j) =
        joinShiftedVertex m (n + 1) j := by
      simpa [joinSigmaOneDistinguishedIndex] using
        joinSigmaOne_nth_second m (n + 1) T j
    rw [hv]
    exact joinSigmaOne_rightErasedFace_le_stage_inf m n r i j hji T

lemma emptyJoinSigmaOneHornRange_le_initial
    (m n : ℕ) (i : Fin (n + 2)) :
    joinSigmaOneHornRange m (n + 1) ∅ i ≤
      representableJoinHornInitial m (n + 1) i := by
  rw [joinSigmaOneHornRange_eq_iSup_erasedFaces]
  apply iSup_le
  rintro ⟨k, hk⟩
  have hcard : (∅ : Finset (Fin (m + 1))).card ≤ k.val := by simp
  obtain ⟨j, hkj⟩ := joinSigmaOne_index_eq_right_of_card_le
    (m := m) (n := n + 1) (∅ : Finset (Fin (m + 1))) k hcard
  subst k
  have hji : j ≠ i := by
    intro h
    subst j
    exact hk rfl
  have hv : joinSigmaOne m (n + 1) (∅ : Finset (Fin (m + 1)))
      (joinSigmaOneDistinguishedIndex (n + 1) ∅ j) =
      joinShiftedVertex m (n + 1) j := by
    simpa [joinSigmaOneDistinguishedIndex] using
      joinSigmaOne_nth_second m (n + 1)
        (∅ : Finset (Fin (m + 1))) j
  rw [hv]
  exact joinSigmaOne_rightErasedFace_le_initial m n i j hji ∅

lemma initial_inf_emptyJoinCell_eq_hornRange
    (m n : ℕ) (i : Fin (n + 2)) :
    representableJoinHornInitial m (n + 1) i ⊓
        SSet.Subcomplex.ofSimplex
          (joinSigmaOneSimplex m (n + 1) (∅ : Finset (Fin (m + 1)))) =
      joinSigmaOneHornRange m (n + 1) ∅ i := by
  apply le_antisymm
  · rw [← joinSigmaOneFace_eq_ofSimplex]
    exact representableJoinHornInitial_inf_joinSigmaOneFace_le_hornRange
      m n i ∅
  · apply le_inf
    · exact emptyJoinSigmaOneHornRange_le_initial m n i
    · exact joinSigmaOneHornRange_le_face m (n + 1) ∅ i

lemma representableJoinHornStage_zero_eq
    (m n : ℕ) (i : Fin (n + 2)) :
    representableJoinHornStage m (n + 1) i 0 =
      representableJoinHornInitial m (n + 1) i ⊔
        SSet.Subcomplex.ofSimplex
          (joinSigmaOneSimplex m (n + 1) (∅ : Finset (Fin (m + 1)))) := by
  rw [representableJoinHornStage]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro T
    apply iSup_le
    intro hT
    have : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    subst T
    exact le_rfl
  · exact le_iSup_of_le (∅ : Finset (Fin (m + 1)))
      (le_iSup_of_le (by simp) le_rfl)

lemma representableJoinHornStage_inf_joinSigmaOne_eq_hornRange
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) :
    representableJoinHornStage m (n + 1) i r ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) =
      joinSigmaOneHornRange m (n + 1) T i :=
  le_antisymm
    (representableJoinHornStage_inf_joinSigmaOne_le_hornRange m n r i T hT)
    (joinSigmaOneHornRange_le_stage_inf m n r i T hT)

/-- Adjoin a finite list of upper join cells.  The tail is attached first;
this orientation makes the induction step a single pushout attachment. -/
def adjoinJoinCellList (m n : ℕ)
    (A : (Δ[m + (n + 1) + 1] : SSet.{u}).Subcomplex) :
    List (Finset (Fin (m + 1))) →
      (Δ[m + (n + 1) + 1] : SSet.{u}).Subcomplex
  | [] => A
  | T :: ts => adjoinJoinCellList m n A ts ⊔
      SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T)

lemma le_adjoinJoinCellList (m n : ℕ)
    (A : (Δ[m + (n + 1) + 1] : SSet.{u}).Subcomplex)
    (ts : List (Finset (Fin (m + 1)))) :
    A ≤ adjoinJoinCellList m n A ts := by
  induction ts with
  | nil => exact le_rfl
  | cons T ts ih => exact ih.trans le_sup_left

lemma adjoinJoinCellList_inf_newCell_eq_hornRange
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (ts : List (Finset (Fin (m + 1))))
    (hT : T.card = r + 1) (hcards : ∀ U ∈ ts, U.card = r + 1)
    (hnot : T ∉ ts) :
    adjoinJoinCellList m n (representableJoinHornStage m (n + 1) i r) ts ⊓
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) =
      joinSigmaOneHornRange m (n + 1) T i := by
  induction ts with
  | nil =>
      exact representableJoinHornStage_inf_joinSigmaOne_eq_hornRange
        m n r i T hT
  | cons U ts ih =>
      have hUT : U ≠ T := by
        intro h
        apply hnot
        simp [h]
      have hU : U.card = r + 1 := hcards U (by simp)
      have ih' := ih (fun V hV => hcards V (by simp [hV])) (by
        intro h
        exact hnot (by simp [h]))
      apply le_antisymm
      · rw [adjoinJoinCellList]
        intro V x hx
        rcases hx.1 with hxTail | hxU
        · have hxInf : x ∈
              (adjoinJoinCellList m n
                  (representableJoinHornStage m (n + 1) i r) ts ⊓
                SSet.Subcomplex.ofSimplex
                  (joinSigmaOneSimplex m (n + 1) T)).obj V :=
              ⟨hxTail, hx.2⟩
          rw [ih'] at hxInf
          exact hxInf
        · exact joinSigmaOneOfSimplex_inf_sameCardOfSimplex_le_hornRange
            m n r i T U hT hU hUT V ⟨hxU, hx.2⟩
      · apply le_inf
        · exact (joinSigmaOneHornRange_le_stage_inf m n r i T hT).trans
            (inf_le_left.trans (le_adjoinJoinCellList m n
              (representableJoinHornStage m (n + 1) i r) (U :: ts)))
        · exact (joinSigmaOneHornRange_le_stage_inf m n r i T hT).trans
            inf_le_right

lemma adjoinJoinCellList_cons_innerAnodyne
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (ts : List (Finset (Fin (m + 1))))
    (hT : T.card = r + 1) (hcards : ∀ U ∈ ts, U.card = r + 1)
    (hnot : T ∉ ts) (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (le_sup_left :
        adjoinJoinCellList m n
            (representableJoinHornStage m (n + 1) i r) ts ≤
          adjoinJoinCellList m n
            (representableJoinHornStage m (n + 1) i r) (T :: ts))) := by
  let sq : SSet.Subcomplex.BicartSq
      (joinSigmaOneHornRange m (n + 1) T i)
      (adjoinJoinCellList m n
        (representableJoinHornStage m (n + 1) i r) ts)
      (SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T))
      (adjoinJoinCellList m n
        (representableJoinHornStage m (n + 1) i r) (T :: ts)) := {
    sup_eq := rfl
    inf_eq := adjoinJoinCellList_inf_newCell_eq_hornRange
      m n r i T ts hT hcards hnot }
  have hf : SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE sq.le₁₃) := by
    exact joinSigmaOneHornRangeToOfSimplex_innerAnodyne
      m (n + 1) T i h0 hn
  rw [SSet.innerAnodyneExtensions_eq_llp_rlp] at hf ⊢
  intro E B p hp
  letI : HasLiftingProperty (SSet.Subcomplex.homOfLE sq.le₁₃) p :=
    hf p hp
  exact sq.isPushout.hasLiftingProperty p

lemma adjoinJoinCellList_innerAnodyne
    (m n r : ℕ) (i : Fin (n + 2))
    (ts : List (Finset (Fin (m + 1)))) (hnd : ts.Nodup)
    (hcards : ∀ T ∈ ts, T.card = r + 1)
    (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (le_adjoinJoinCellList m n
        (representableJoinHornStage m (n + 1) i r) ts)) := by
  induction ts with
  | nil =>
      simpa only [adjoinJoinCellList, SSet.Subcomplex.homOfLE_refl] using
        SSet.innerAnodyneExtensions.id_mem
          (representableJoinHornStage m (n + 1) i r : SSet)
  | cons T ts ih =>
      have hndTail : ts.Nodup := hnd.tail
      have hcardsTail : ∀ U ∈ ts, U.card = r + 1 := by
        intro U hU
        exact hcards U (by simp [hU])
      have hTail := ih hndTail hcardsTail
      have hStep := adjoinJoinCellList_cons_innerAnodyne
        m n r i T ts (hcards T (by simp)) hcardsTail
          (List.nodup_cons.mp hnd).1 h0 hn
      have hComp := SSet.innerAnodyneExtensions.comp_mem _ _ hTail hStep
      rw [SSet.Subcomplex.homOfLE_comp] at hComp
      change SSet.innerAnodyneExtensions
        (SSet.Subcomplex.homOfLE
          ((le_adjoinJoinCellList m n
            (representableJoinHornStage m (n + 1) i r) ts).trans le_sup_left))
      exact hComp

/-- The duplicate-free list of all first-block subsets of cardinality `r+1`. -/
def joinCellsAtCard (m r : ℕ) : List (Finset (Fin (m + 1))) :=
  (Finset.univ.filter (fun T : Finset (Fin (m + 1)) ↦ T.card = r + 1)).toList

@[simp] lemma mem_joinCellsAtCard_iff (m r : ℕ)
    (T : Finset (Fin (m + 1))) :
    T ∈ joinCellsAtCard m r ↔ T.card = r + 1 := by
  simp [joinCellsAtCard]

lemma joinCellsAtCard_nodup (m r : ℕ) : (joinCellsAtCard m r).Nodup := by
  exact Finset.nodup_toList _

lemma joinCell_le_adjoinJoinCellList_of_mem
    (m n : ℕ) (A : (Δ[m + (n + 1) + 1] : SSet.{u}).Subcomplex)
    (T : Finset (Fin (m + 1))) (ts : List (Finset (Fin (m + 1))))
    (hT : T ∈ ts) :
    SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T) ≤
      adjoinJoinCellList m n A ts := by
  induction ts with
  | nil => simp at hT
  | cons U ts ih =>
      simp only [List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact le_sup_right
      · exact (ih hT).trans le_sup_left

lemma adjoinJoinCellList_le_nextStage
    (m n r : ℕ) (i : Fin (n + 2))
    (ts : List (Finset (Fin (m + 1))))
    (hcards : ∀ T ∈ ts, T.card = r + 1) :
    adjoinJoinCellList m n (representableJoinHornStage m (n + 1) i r) ts ≤
      representableJoinHornStage m (n + 1) i (r + 1) := by
  induction ts with
  | nil => exact representableJoinHornStage_monotone m (n + 1) i (by omega)
  | cons T ts ih =>
      apply sup_le (ih (fun U hU => hcards U (by simp [hU])))
      apply joinSigmaOne_of_card_le_stage
      have hT := hcards T (by simp)
      omega

lemma adjoinJoinCellsAtCard_le_nextStage
    (m n r : ℕ) (i : Fin (n + 2)) :
    adjoinJoinCellList m n (representableJoinHornStage m (n + 1) i r)
        (joinCellsAtCard m r) ≤
      representableJoinHornStage m (n + 1) i (r + 1) :=
  adjoinJoinCellList_le_nextStage m n r i (joinCellsAtCard m r)
    (fun T hT => (mem_joinCellsAtCard_iff m r T).1 hT)

lemma nextStage_le_adjoinJoinCellsAtCard
    (m n r : ℕ) (i : Fin (n + 2)) :
    representableJoinHornStage m (n + 1) i (r + 1) ≤
      adjoinJoinCellList m n (representableJoinHornStage m (n + 1) i r)
        (joinCellsAtCard m r) := by
  rw [representableJoinHornStage]
  apply sup_le
  · exact le_trans le_sup_left (le_adjoinJoinCellList m n
      (representableJoinHornStage m (n + 1) i r) (joinCellsAtCard m r))
  · apply iSup_le
    intro T
    apply iSup_le
    intro hcard
    by_cases hle : T.card ≤ r
    · exact (joinSigmaOne_of_card_le_stage m (n + 1) i r T hle).trans
        (le_adjoinJoinCellList m n
          (representableJoinHornStage m (n + 1) i r) (joinCellsAtCard m r))
    · have heq : T.card = r + 1 := by omega
      exact joinCell_le_adjoinJoinCellList_of_mem m n
        (representableJoinHornStage m (n + 1) i r) T
        (joinCellsAtCard m r) ((mem_joinCellsAtCard_iff m r T).2 heq)

lemma adjoinJoinCellsAtCard_eq_nextStage
    (m n r : ℕ) (i : Fin (n + 2)) :
    adjoinJoinCellList m n (representableJoinHornStage m (n + 1) i r)
        (joinCellsAtCard m r) =
      representableJoinHornStage m (n + 1) i (r + 1) :=
  le_antisymm (adjoinJoinCellsAtCard_le_nextStage m n r i)
    (nextStage_le_adjoinJoinCellsAtCard m n r i)

lemma representableJoinHornStage_succ_innerAnodyne
    (m n r : ℕ) (i : Fin (n + 2))
    (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_monotone m (n + 1) i (by omega : r ≤ r + 1))) := by
  have hlist := adjoinJoinCellList_innerAnodyne m n r i
    (joinCellsAtCard m r) (joinCellsAtCard_nodup m r)
    (fun T hT => (mem_joinCellsAtCard_iff m r T).1 hT) h0 hn
  exact innerAnodyne_homOfLE_transport_target
    (adjoinJoinCellsAtCard_eq_nextStage m n r i)
    (le_adjoinJoinCellList m n
      (representableJoinHornStage m (n + 1) i r) (joinCellsAtCard m r)) hlist

lemma representableJoinHornInitial_to_stage_zero_innerAnodyne
    (m n : ℕ) (i : Fin (n + 2))
    (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_zero_le m (n + 1) i)) := by
  let cell := SSet.Subcomplex.ofSimplex
    (joinSigmaOneSimplex m (n + 1) (∅ : Finset (Fin (m + 1))))
  let sq : SSet.Subcomplex.BicartSq
      (joinSigmaOneHornRange m (n + 1) ∅ i)
      (representableJoinHornInitial m (n + 1) i) cell
      (representableJoinHornInitial m (n + 1) i ⊔ cell) := {
    sup_eq := rfl
    inf_eq := initial_inf_emptyJoinCell_eq_hornRange m n i }
  have hf : SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE sq.le₁₃) := by
    exact joinSigmaOneHornRangeToOfSimplex_innerAnodyne
      m (n + 1) ∅ i h0 hn
  have hpush : SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE sq.le₂₄) := by
    rw [SSet.innerAnodyneExtensions_eq_llp_rlp] at hf ⊢
    intro E B p hp
    letI : HasLiftingProperty (SSet.Subcomplex.homOfLE sq.le₁₃) p :=
      hf p hp
    exact sq.isPushout.hasLiftingProperty p
  exact innerAnodyne_homOfLE_transport_target
    (representableJoinHornStage_zero_eq m n i).symm sq.le₂₄ hpush

lemma representableJoinHornInitial_to_stage_innerAnodyne
    (m n r : ℕ) (i : Fin (n + 2))
    (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (le_trans
        (representableJoinHornStage_zero_le m (n + 1) i)
        (representableJoinHornStage_monotone m (n + 1) i
          (Nat.zero_le r)))) := by
  induction r with
  | zero =>
      simpa only using
        representableJoinHornInitial_to_stage_zero_innerAnodyne
          m n i h0 hn
  | succ r ih =>
      have hs := representableJoinHornStage_succ_innerAnodyne
        m n r i h0 hn
      have hc := SSet.innerAnodyneExtensions.comp_mem _ _ ih hs
      rw [SSet.Subcomplex.homOfLE_comp] at hc
      exact hc

lemma representableJoinHornInitial_to_top_innerAnodyne
    (m n : ℕ) (i : Fin (n + 2))
    (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE
        (show representableJoinHornInitial m (n + 1) i ≤ ⊤ from le_top)) := by
  have hstage := representableJoinHornInitial_to_stage_innerAnodyne
    m n (m + 1) i h0 hn
  exact innerAnodyne_homOfLE_transport_target
    (representableJoinHornStage_eq_top m (n + 1) i)
    (le_trans (representableJoinHornStage_zero_le m (n + 1) i)
      (representableJoinHornStage_monotone m (n + 1) i
        (Nat.zero_le (m + 1)))) hstage

lemma representableJoinHornInitial_ι_innerAnodyne
    (m n : ℕ) (i : Fin (n + 2))
    (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (representableJoinHornInitial.{u} m (n + 1) i).ι := by
  have htop := representableJoinHornInitial_to_top_innerAnodyne
    m n i h0 hn
  have hcomp := SSet.innerAnodyneExtensions.comp_mem _ _ htop
    (SSet.innerAnodyneExtensions.of_isIso
      (SSet.Subcomplex.topIso (Δ[m + (n + 1) + 1] : SSet.{u})).hom)
  rw [SSet.Subcomplex.topIso_hom, SSet.Subcomplex.homOfLE_ι] at hcomp
  exact hcomp

lemma representableJoinHornMap_innerAnodyne_of_mono
    (m n : ℕ) (i : Fin (n + 2))
    (h0 : 0 < i) (hn : i < Fin.last (n + 1))
    [Mono (representableJoinHornMap.{u} m (n + 1) i)] :
    SSet.innerAnodyneExtensions
      (representableJoinHornMap.{u} m (n + 1) i) := by
  have hRange := representableJoinHornInitial_ι_innerAnodyne
    m n i h0 hn
  have hToRange := SSet.innerAnodyneExtensions.of_isIso
    (SSet.Subcomplex.toRange (representableJoinHornMap.{u} m (n + 1) i))
  have hcomp := SSet.innerAnodyneExtensions.comp_mem _ _ hToRange hRange
  change SSet.innerAnodyneExtensions
    (SSet.Subcomplex.toRange (representableJoinHornMap.{u} m (n + 1) i) ≫
      (SSet.Subcomplex.range
        (representableJoinHornMap.{u} m (n + 1) i)).ι) at hcomp
  rw [SSet.Subcomplex.toRange_ι] at hcomp
  exact hcomp

lemma representableJoinHornMap_innerAnodyne
    (m n : ℕ) (i : Fin (n + 3))
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) :
    SSet.innerAnodyneExtensions
      (representableJoinHornMap.{u} m (n + 2) i) :=
  representableJoinHornMap_innerAnodyne_of_mono m (n + 1) i h0 hn

/-- Every map from a representable joined with an inner horn to a
quasicategory extends over the joined simplex.  This is the all-dimensional
special-left-horn filler supplied by the join theorem. -/
lemma exists_representableJoinHornMap_extension
    (m n : ℕ) (i : Fin (n + 3))
    (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (Q : SSet.{u}) [SSet.Quasicategory Q]
    (f : simplicialJoin (Δ[m] : SSet.{u}) Λ[n + 2, i] ⟶ Q) :
    ∃ g : (Δ[m + (n + 2) + 1] : SSet.{u}) ⟶ Q,
      representableJoinHornMap m (n + 2) i ≫ g = f := by
  let t : IsTerminal (⊤_ SSet.{u}) := Limits.terminalIsTerminal
  let sq : CommSq f (representableJoinHornMap m (n + 2) i)
      (t.from Q) (t.from (Δ[m + (n + 2) + 1] : SSet.{u})) :=
    ⟨t.hom_ext _ _⟩
  have hq : SSet.InnerFibration (t.from Q) :=
    (SSet.quasicategory_iff_of_isTerminal (t.from Q) t).mp inferInstance
  have hlift : HasLiftingProperty (representableJoinHornMap m (n + 2) i)
      (t.from Q) :=
    representableJoinHornMap_innerAnodyne m n i h0 hn _ hq.mem
  letI : HasLiftingProperty (representableJoinHornMap m (n + 2) i)
      (t.from Q) := hlift
  exact ⟨sq.lift, sq.fac_left⟩

lemma representableJoinHornStage_adjoin_hornRange_bicartSq
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) :
    SSet.Subcomplex.BicartSq
      (joinSigmaOneHornRange m (n + 1) T i)
      (representableJoinHornStage m (n + 1) i r)
      (SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T))
      (representableJoinHornStage m (n + 1) i r ⊔
        SSet.Subcomplex.ofSimplex (joinSigmaOneSimplex m (n + 1) T)) where
  sup_eq := rfl
  inf_eq := representableJoinHornStage_inf_joinSigmaOne_eq_hornRange
    m n r i T hT

lemma representableJoinHornStage_adjoin_hornRange_isPushout
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) :
    IsPushout
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_adjoin_hornRange_bicartSq m n r i T hT).le₁₂)
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_adjoin_hornRange_bicartSq m n r i T hT).le₁₃)
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_adjoin_hornRange_bicartSq m n r i T hT).le₂₄)
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_adjoin_hornRange_bicartSq m n r i T hT).le₃₄) :=
  (representableJoinHornStage_adjoin_hornRange_bicartSq m n r i T hT).isPushout

lemma representableJoinHornStage_adjoin_innerAnodyne
    (m n r : ℕ) (i : Fin (n + 2)) (T : Finset (Fin (m + 1)))
    (hT : T.card = r + 1) (h0 : 0 < i) (hn : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_adjoin_hornRange_bicartSq
          m n r i T hT).le₂₄) := by
  have hf : SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_adjoin_hornRange_bicartSq
          m n r i T hT).le₁₃) := by
    exact joinSigmaOneHornRangeToOfSimplex_innerAnodyne
      m (n + 1) T i h0 hn
  rw [SSet.innerAnodyneExtensions_eq_llp_rlp] at hf ⊢
  intro E B p hp
  letI : HasLiftingProperty
      (SSet.Subcomplex.homOfLE
        (representableJoinHornStage_adjoin_hornRange_bicartSq
          m n r i T hT).le₁₃) p := hf p hp
  exact (representableJoinHornStage_adjoin_hornRange_isPushout
    m n r i T hT).hasLiftingProperty p

/-- The ordinary simplicial slice underlying the augmented Day internal hom. -/
def simplicialSlice (X Q : SSet.{u}) : SSet.{u} :=
  forgetAugmentation.{u}.obj
    (augmentedDayInternalHom (emptyAugmentation.{u}.obj X)
      (emptyAugmentation.{u}.obj Q))

/-- The relative join-slice over a fixed augmented-degree point.  The point
records the base map which would be lost by merely forgetting augmentation. -/
def dayInternalHomAugmentedObject (F G : AugmentedSSet.{u}) :
    SSet.Augmented.{u} :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj
    (augmentedDayInternalHom F G)

def dayInternalHomConstantPoint (F G : AugmentedSSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star)) :
    (SimplicialObject.const (Type u)).obj (Limits.terminal (Type u)) ⟶
      (SimplicialObject.const (Type u)).obj
        (dayInternalHomAugmentedObject F G).right :=
  (SimplicialObject.const (Type u)).map
    (ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v)))

def relativeDaySlice (F G : AugmentedSSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star)) :
    SSet.{u} :=
  Limits.pullback (dayInternalHomAugmentedObject F G).hom
    (dayInternalHomConstantPoint F G v)

/-- The relative slice includes into the underlying absolute Day internal hom. -/
def relativeDaySlice.ι (F G : AugmentedSSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star)) :
    relativeDaySlice F G v ⟶ forgetAugmentation.{u}.obj (augmentedDayInternalHom F G) :=
  Limits.pullback.fst _ _

/-- The structure map of the relative slice to the constant singleton. -/
def relativeDaySlice.toPoint (F G : AugmentedSSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star)) :
    relativeDaySlice F G v ⟶
      (SimplicialObject.const (Type u)).obj (Limits.terminal (Type u)) :=
  Limits.pullback.snd _ _

/-- Once the augmentation of the absolute internal hom is an inner fibration,
the relative slice is a quasicategory by base-change stability. -/
theorem relativeDaySlice_quasicategory_of_innerFibration
    (F G : AugmentedSSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star))
    [SSet.InnerFibration (dayInternalHomAugmentedObject F G).hom] :
    SSet.Quasicategory (relativeDaySlice F G v) := by
  haveI : SSet.InnerFibration (relativeDaySlice.toPoint F G v) := by
    rw [SSet.innerFibration_iff]
    exact SSet.innerFibrations.pullback_snd _ _ SSet.InnerFibration.mem
  have hT : Limits.IsTerminal
      ((SimplicialObject.const (Type u)).obj (Limits.terminal (Type u))) := by
    let t : ∀ K : SSet.{u}, K ⟶
        (SimplicialObject.const (Type u)).obj (Limits.terminal (Type u)) :=
      fun K ↦
        { app := fun _ ↦ Limits.terminal.from _
          naturality := by intros; apply Limits.terminal.hom_ext }
    apply Limits.IsTerminal.ofUniqueHom t
    intro K f
    apply NatTrans.ext
    funext n
    apply Limits.terminal.hom_ext
  exact (SSet.quasicategory_iff_of_isTerminal
    (relativeDaySlice.toPoint F G v) hT).2 inferInstance

/-- A map of augmented simplicial sets determines the distinguished
augmented-degree point of its Day internal hom. -/
def dayInternalHomStarOfMap {F G : AugmentedSSet.{u}} (a : F ⟶ G) :
    (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star) := by
  change (augmentedDayInternalHom F G).obj
    (𝟙_ AugmentedSimplexCategoryᵒᵖ)
  change Limits.Types.end_
    (((CategoryTheory.MonoidalCategory.dayConvolutionInternalHomDiagramFunctor F).obj G).obj
      (𝟙_ AugmentedSimplexCategoryᵒᵖ))
  refine ⟨?_, ?_⟩
  · intro j
    change (ihom (F.obj j)).obj (G.obj (j ⊗ 𝟙_ AugmentedSimplexCategoryᵒᵖ))
    exact MonoidalClosed.curry
      ((ρ_ (F.obj j)).hom ≫ a.app j ≫ G.map (ρ_ j).inv) PUnit.unit
  intro i j f
  dsimp
  change (ihom (F.obj i)).map (G.map (f ▷ 𝟙_ AugmentedSimplexCategoryᵒᵖ)) _ =
    (MonoidalClosed.pre (F.map f)).app (G.obj (j ⊗ 𝟙_ AugmentedSimplexCategoryᵒᵖ)) _
  rw [← comp_apply, ← comp_apply]
  apply ConcreteCategory.congr_hom
  rw [← MonoidalClosed.curry_natural_right,
    MonoidalClosed.curry_pre_app]
  congr 1
  simp only [Category.assoc, ← G.map_comp]
  rw [← a.naturality]
  simp

/-- On ordinary simplicial degrees, the augmented-degree point induced by a simplicial map
evaluates to the original map. -/
theorem dayInternalHomStarOfMap_emptyAugmentation_apply
    {X Q : SSet.{u}} (a : X ⟶ Q) (j : SimplexCategory)
    (x : X.obj (Opposite.op j)) :
    ConcreteCategory.hom
        ((dayInternalHomStarOfMap (emptyAugmentation.map a)).1
          (Opposite.op (WithInitial.of j))) x =
      ConcreteCategory.hom (a.app (Opposite.op j)) x := by
  dsimp [dayInternalHomStarOfMap]
  change ConcreteCategory.hom
    ((emptyAugmentation.obj Q).map
      (ρ_ (Opposite.op (WithInitial.of j))).inv)
    (ConcreteCategory.hom
      ((emptyAugmentation.map a).app (Opposite.op (WithInitial.of j)))
      (ConcreteCategory.hom
        (ρ_ ((emptyAugmentation.obj X).obj
          (Opposite.op (WithInitial.of j)))).hom
        (x, PUnit.unit))) = _
  have hρ : (ρ_ (Opposite.op (WithInitial.of j))).inv = 𝟙 _ := rfl
  have hG : (emptyAugmentation.obj Q).map
      (ρ_ (Opposite.op (WithInitial.of j))).inv = 𝟙 _ := by
    rw [hρ]
    exact (emptyAugmentation.obj Q).map_id _
  let y₀ := ConcreteCategory.hom
    ((emptyAugmentation.map a).app (Opposite.op (WithInitial.of j)))
    (ConcreteCategory.hom
      (ρ_ ((emptyAugmentation.obj X).obj
        (Opposite.op (WithInitial.of j)))).hom
      (x, PUnit.unit))
  have hGapp := ConcreteCategory.congr_hom hG y₀
  have hx : ConcreteCategory.hom
      (ρ_ ((emptyAugmentation.obj X).obj
        (Opposite.op (WithInitial.of j)))).hom
      (x, PUnit.unit) = x := by
    exact CategoryTheory.rightUnitor_hom_apply
  have ha : ConcreteCategory.hom
      ((emptyAugmentation.map a).app (Opposite.op (WithInitial.of j))) x =
      ConcreteCategory.hom (a.app (Opposite.op j)) x := by
    rfl
  have hy : y₀ = ConcreteCategory.hom
      ((emptyAugmentation.map a).app (Opposite.op (WithInitial.of j))) x := by
    dsimp only [y₀]
    rw [hx]
  exact hGapp.trans (hy.trans ha)

/-- The relative Day slice whose base point is induced by a specified map. -/
abbrev relativeDaySliceOverMap (F G : AugmentedSSet.{u}) (a : F ⟶ G) :
    SSet.{u} :=
  relativeDaySlice F G (dayInternalHomStarOfMap a)

/-- The unique map from a simplicial set to the constant simplicial singleton. -/
def toConstantTerminal (K : SSet.{u}) :
    K ⟶ (SimplicialObject.const (Type u)).obj (Limits.terminal (Type u)) where
  app _ := Limits.terminal.from _
  naturality := by intros; apply Limits.terminal.hom_ext

set_option backward.isDefEq.respectTransparency false in
/-- Maps into the relative Day slice are precisely maps into the absolute
internal hom whose augmentation is constantly the prescribed base point. -/
def relativeDaySliceHomEquiv (F G : AugmentedSSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star))
    (K : SSet.{u}) :
    (K ⟶ relativeDaySlice F G v) ≃
      { ψ : K ⟶ forgetAugmentation.{u}.obj (augmentedDayInternalHom F G) //
        ψ ≫ (dayInternalHomAugmentedObject F G).hom =
          toConstantTerminal K ≫ dayInternalHomConstantPoint F G v } := by
  exact
    { toFun := fun h ↦ ⟨h ≫ Limits.pullback.fst
          (dayInternalHomAugmentedObject F G).hom
          (dayInternalHomConstantPoint F G v), by
          dsimp
          change (h ≫ Limits.pullback.fst
            (dayInternalHomAugmentedObject F G).hom
            (dayInternalHomConstantPoint F G v)) ≫
              (dayInternalHomAugmentedObject F G).hom = _
          rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
          congr 1
          apply NatTrans.ext
          funext n
          apply Limits.terminal.hom_ext⟩
      invFun := fun ψ ↦ Limits.pullback.lift ψ.1 (toConstantTerminal K) ψ.2
      left_inv := by
        intro h
        change Limits.pullback.lift
          (h ≫ Limits.pullback.fst
            (dayInternalHomAugmentedObject F G).hom
            (dayInternalHomConstantPoint F G v)) (toConstantTerminal K) _ = h
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst]
        · rw [Limits.pullback.lift_snd]
          apply NatTrans.ext
          funext n
          apply Limits.terminal.hom_ext
      right_inv := by
        intro ψ
        apply Subtype.ext
        change Limits.pullback.lift ψ.1 (toConstantTerminal K) _ ≫
          Limits.pullback.fst (dayInternalHomAugmentedObject F G).hom
            (dayInternalHomConstantPoint F G v) = ψ.1
        rw [Limits.pullback.lift_fst] }

/-- Fixed-base form of `relativeDaySliceHomEquiv`. -/
def relativeDaySliceOverMapHomEquiv (F G : AugmentedSSet.{u})
    (a : F ⟶ G) (K : SSet.{u}) :
    (K ⟶ relativeDaySliceOverMap F G a) ≃
      { ψ : K ⟶ forgetAugmentation.{u}.obj (augmentedDayInternalHom F G) //
        ψ ≫ (dayInternalHomAugmentedObject F G).hom =
          toConstantTerminal K ≫
            dayInternalHomConstantPoint F G (dayInternalHomStarOfMap a) } :=
  relativeDaySliceHomEquiv F G (dayInternalHomStarOfMap a) K

/-- Reassemble an augmented map from its ordinary part and its fixed value in
augmented degree.  The compatibility hypothesis is exactly the comma-square
condition for augmented simplicial objects. -/
def augmentedMapOfFixedUnderlying (K : SSet.{u}) (H : AugmentedSSet.{u})
    (v : H.obj (Opposite.op WithInitial.star))
    (ψ : K ⟶ forgetAugmentation.{u}.obj H)
    (hψ : ψ ≫
        (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj H).hom =
      toConstantTerminal K ≫
        (SimplicialObject.const (Type u)).map
          (ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v)))) :
    emptyAugmentation.{u}.obj K ⟶ H := by
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let m : terminalAugmentedSSet.obj K ⟶ E.functor.obj H :=
    { left := ψ
      right := ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v))
      w := hψ }
  exact E.fullyFaithfulFunctor.preimage m

@[simp]
theorem forgetAugmentation_augmentedMapOfFixedUnderlying
    (K : SSet.{u}) (H : AugmentedSSet.{u})
    (v : H.obj (Opposite.op WithInitial.star))
    (ψ : K ⟶ forgetAugmentation.{u}.obj H)
    (hψ : ψ ≫
        (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj H).hom =
      toConstantTerminal K ≫
        (SimplicialObject.const (Type u)).map
          (ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v)))) :
    forgetAugmentation.{u}.map
      (augmentedMapOfFixedUnderlying K H v ψ hψ) = ψ := by
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let m : terminalAugmentedSSet.obj K ⟶ E.functor.obj H :=
    { left := ψ
      right := ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v))
      w := hψ }
  have hm : E.functor.map (augmentedMapOfFixedUnderlying K H v ψ hψ) = m := by
    simp [augmentedMapOfFixedUnderlying, m]
  exact congrArg CommaMorphism.left hm

/-- A canonical inhabitant of the augmented degree of a singleton-augmented
simplicial set. -/
def emptyAugmentationStarPoint (K : SSet.{u}) :
    (emptyAugmentation.{u}.obj K).obj (Opposite.op WithInitial.star) :=
  Limits.terminal.from (ULift.{u} PUnit) (ULift.up PUnit.unit)

@[simp]
theorem augmentedMapOfFixedUnderlying_star
    (K : SSet.{u}) (H : AugmentedSSet.{u})
    (v : H.obj (Opposite.op WithInitial.star))
    (ψ : K ⟶ forgetAugmentation.{u}.obj H)
    (hψ : ψ ≫
        (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj H).hom =
      toConstantTerminal K ≫
        (SimplicialObject.const (Type u)).map
          (ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v)))) :
    (augmentedMapOfFixedUnderlying K H v ψ hψ).app
      (Opposite.op WithInitial.star) (emptyAugmentationStarPoint K) = v := by
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let m : terminalAugmentedSSet.obj K ⟶ E.functor.obj H :=
    { left := ψ
      right := ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v))
      w := hψ }
  have hm : E.functor.map (augmentedMapOfFixedUnderlying K H v ψ hψ) = m := by
    simp [augmentedMapOfFixedUnderlying, m]
  have hr := congrArg CommaMorphism.right hm
  exact ConcreteCategory.congr_hom hr (emptyAugmentationStarPoint K)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of an augmented map turns a prescribed augmented-degree value
into the pullback compatibility equation on ordinary degrees. -/
theorem fixedUnderlyingConditionOfAugmentedMap
    (K : SSet.{u}) (H : AugmentedSSet.{u})
    (v : H.obj (Opposite.op WithInitial.star))
    (τ : emptyAugmentation.{u}.obj K ⟶ H)
    (hv : τ.app (Opposite.op WithInitial.star) (emptyAugmentationStarPoint K) = v) :
    forgetAugmentation.{u}.map τ ≫
        (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj H).hom =
      toConstantTerminal K ≫
        (SimplicialObject.const (Type u)).map
          (ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v))) := by
  let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
  let m := E.functor.map τ
  have hr : m.right = ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v)) := by
    apply ConcreteCategory.hom_ext
    intro x
    have hx : x = emptyAugmentationStarPoint K := by
      let fx : (E.functor.obj (emptyAugmentation.obj K)).right ⟶
          (E.functor.obj (emptyAugmentation.obj K)).right :=
        ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ x))
      let ft : (E.functor.obj (emptyAugmentation.obj K)).right ⟶
          (E.functor.obj (emptyAugmentation.obj K)).right :=
        ConcreteCategory.ofHom
          (TypeCat.Fun.mk (fun _ ↦ emptyAugmentationStarPoint K))
      exact ConcreteCategory.congr_hom (Limits.terminal.hom_ext fx ft) x
    rw [hx]
    exact hv
  change m.left ≫ (E.functor.obj H).hom =
    (E.functor.obj (emptyAugmentation.obj K)).hom ≫
      (SimplicialObject.const (Type u)).map
        (ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ v)))
  rw [← hr]
  exact m.w

/-- Day-convolution maps whose transpose has a prescribed augmented-degree
value.  Unlike an equation only on ordinary degrees, this definition remains
correct for the empty simplicial set. -/
def FixedBaseDayConvolutionMap (F G : AugmentedSSet.{u}) (K : SSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star)) :
    Type u := by
  letI := augmentedDayConvolution F (emptyAugmentation.{u}.obj K)
  exact { φ : CategoryTheory.MonoidalCategory.DayConvolution.convolution F
      (emptyAugmentation.{u}.obj K) ⟶ G //
    ((augmentedDayHomEquiv F (emptyAugmentation.{u}.obj K) G φ).app
      (Opposite.op WithInitial.star))
        (emptyAugmentationStarPoint K) = v }

/-- Fixed-base convolution maps associated to a specified base map. -/
abbrev FixedBaseDayConvolutionMapOver (F G : AugmentedSSet.{u})
    (K : SSet.{u}) (a : F ⟶ G) : Type u :=
  FixedBaseDayConvolutionMap F G K (dayInternalHomStarOfMap a)

set_option backward.isDefEq.respectTransparency false in
/-- Fixed-base tensor-hom correspondence: maps to the relative slice are the
Day-convolution maps whose transpose has the prescribed augmented value. -/
def relativeDaySliceFixedBaseEquiv (F G : AugmentedSSet.{u}) (K : SSet.{u})
    (v : (augmentedDayInternalHom F G).obj (Opposite.op WithInitial.star)) :
    (K ⟶ relativeDaySlice F G v) ≃ FixedBaseDayConvolutionMap F G K v := by
  letI := augmentedDayConvolution F (emptyAugmentation.{u}.obj K)
  let H := augmentedDayInternalHom F G
  let e := relativeDaySliceHomEquiv F G v K
  let c := augmentedDayHomEquiv F (emptyAugmentation.{u}.obj K) G
  exact
    { toFun := fun h ↦ by
        let ψ := e h
        let τ := augmentedMapOfFixedUnderlying K H v ψ.1 ψ.2
        refine ⟨c.symm τ, ?_⟩
        rw [c.apply_symm_apply]
        exact augmentedMapOfFixedUnderlying_star K H v ψ.1 ψ.2
      invFun := fun φ ↦ by
        let τ := c φ.1
        exact e.symm ⟨forgetAugmentation.map τ,
          fixedUnderlyingConditionOfAugmentedMap K H v τ φ.2⟩
      left_inv := by
        intro h
        apply e.injective
        dsimp only
        simp only [Equiv.apply_symm_apply]
        let ψ := e h
        apply Subtype.ext
        exact forgetAugmentation_augmentedMapOfFixedUnderlying K H v ψ.1 ψ.2
      right_inv := by
        intro φ
        apply Subtype.ext
        apply c.injective
        dsimp only
        simp only [Equiv.apply_symm_apply]
        let τ := c φ.1
        let hτ := fixedUnderlyingConditionOfAugmentedMap K H v τ φ.2
        change augmentedMapOfFixedUnderlying K H v
          (forgetAugmentation.map τ) hτ = τ
        let E := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := Type u)
        apply E.functor.map_injective
        apply CommaMorphism.ext
        · exact forgetAugmentation_augmentedMapOfFixedUnderlying K H v
            (forgetAugmentation.map τ) hτ
        · apply ConcreteCategory.hom_ext
          intro x
          have hx : x = emptyAugmentationStarPoint K := by
            let fx : (E.functor.obj (emptyAugmentation.obj K)).right ⟶
                (E.functor.obj (emptyAugmentation.obj K)).right :=
              ConcreteCategory.ofHom (TypeCat.Fun.mk (fun _ ↦ x))
            let ft : (E.functor.obj (emptyAugmentation.obj K)).right ⟶
                (E.functor.obj (emptyAugmentation.obj K)).right :=
              ConcreteCategory.ofHom
                (TypeCat.Fun.mk (fun _ ↦ emptyAugmentationStarPoint K))
            exact ConcreteCategory.congr_hom (Limits.terminal.hom_ext fx ft) x
          rw [hx]
          exact augmentedMapOfFixedUnderlying_star K H v
            (forgetAugmentation.map τ) hτ |>.trans φ.2.symm }

/-- Fixed-base tensor-hom correspondence at the point induced by `a`. -/
def relativeDaySliceOverMapFixedBaseEquiv (F G : AugmentedSSet.{u})
    (K : SSet.{u}) (a : F ⟶ G) :
    (K ⟶ relativeDaySliceOverMap F G a) ≃
      FixedBaseDayConvolutionMapOver F G K a :=
  relativeDaySliceFixedBaseEquiv F G K (dayInternalHomStarOfMap a)

noncomputable def terminalAugmentedSSetFullyFaithful :
    terminalAugmentedSSet.{u}.FullyFaithful where
  preimage f := f.left
  map_preimage f := by
    apply CommaMorphism.ext
    · rfl
    · apply Limits.terminal.hom_ext
  preimage_map f := rfl

noncomputable def emptyAugmentationFullyFaithful :
    emptyAugmentation.{u}.FullyFaithful :=
  terminalAugmentedSSetFullyFaithful.{u}.comp
    AugmentedSimplexCategory.equivAugmentedSimplicialObject.fullyFaithfulInverse

noncomputable instance emptyAugmentation_full : emptyAugmentation.{u}.Full :=
  emptyAugmentationFullyFaithful.{u}.full

noncomputable instance emptyAugmentation_faithful : emptyAugmentation.{u}.Faithful :=
  emptyAugmentationFullyFaithful.{u}.faithful


end Infinity
end LeanLCAExactChallenge
