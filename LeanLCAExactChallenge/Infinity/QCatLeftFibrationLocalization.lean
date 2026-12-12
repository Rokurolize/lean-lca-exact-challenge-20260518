/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.QCatMonoPushoutLimitGluing
import LeanLCAExactChallenge.Infinity.EquivalenceForcingProductDecomposition
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality
import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceInternalHom
import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceTwoOfThree
import LeanLCAExactChallenge.Infinity.InternalHomPointwiseEquivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGChainHomotopyLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRelativePrecomp
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeRecognitionWire

/-! # Left-fibration pullback invariance of quasicategory localizations (Cisinski 7.1.11 / 7.6.10)

This file develops the left-fibration pullback invariance of quasicategory localizations:
1. **Section 1**: Proves `leftAnodyneExtensions equivalenceIntervalZeroInclusion` via the
   alternating-simplex cellular filtration of `nerve EquivalenceInterval` by left horns
   `Λ[n + 1, 0] ↪ Δ[n + 1]`, and deduces `qcatIsofibration_of_leftFibration`.
2. **Section 2**: Proves product and full-subcomplex closure of `QCatIsofibration` and
   `IsBicategoricalEquivalence`, defines `pullbackEdgeMarkingAlong`, and proves
   `invertsMarkedEdges_pullback_of_leftFibration`.
3. **Section 3 (Part C1)**: Proves that pulling back `Δ[1] ↪ nerve EquivalenceInterval` and the
   equivalence-forcing pushout `nerve C ⟶ equivalenceForcingPresentation R` along any
   `LeftFibration` induces a bicategorical equivalence on relative functor quasicategories.
4. **Section 4 (Part C2)**: Develops the dependent-product adjunction `pStarProd p Q ⟶ B` for
   base change of inner anodyne maps along a `LeftFibration`.
5. **Section 5 (Part C3)**: Combines Parts C1 and C2 to export
   `leftFibration_pullback_mappingLocalization`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: `Δ[0] ↪ nerve EquivalenceInterval` is left anodyne and `LeftFibration → QCatIsofibration` -/

section LeftFibrationIsIsofibration

private instance equivIntervalDecidableEq : DecidableEq EquivalenceInterval.{u} := fun a b ↦ by
  cases a <;> cases b
  · exact isTrue rfl
  · exact isFalse (by intro h; cases h)
  · exact isFalse (by intro h; cases h)
  · exact isTrue rfl

/-- The alternating object of `EquivalenceInterval` starting at `0` for even indices
and `1` for odd indices. -/
def altObjZero (k : ℕ) : EquivalenceInterval.{u} :=
  if k % 2 = 0 then equivalenceIntervalZero.{u} else equivalenceIntervalOne.{u}

private lemma altObjZero_succ_ne (k : ℕ) :
    altObjZero.{u} (k + 1) ≠ altObjZero.{u} k := by
  unfold altObjZero
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1, equivalenceIntervalZero, equivalenceIntervalOne]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, equivalenceIntervalZero, equivalenceIntervalOne]

private lemma equivInterval_eq_or_eq (a : EquivalenceInterval.{u}) :
    a = equivalenceIntervalZero.{u} ∨ a = equivalenceIntervalOne.{u} := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma equivInterval_ne_imp_eq_altObjZero_succ {a b : EquivalenceInterval.{u}} {k : ℕ}
    (ha : a = altObjZero.{u} k) (hne : a ≠ b) : b = altObjZero.{u} (k + 1) := by
  rcases equivInterval_eq_or_eq b with rfl | rfl <;>
  · unfold altObjZero at ha ⊢
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp_all [equivalenceIntervalZero, equivalenceIntervalOne]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp_all [equivalenceIntervalZero, equivalenceIntervalOne]

/-- The nondegenerate `n`-simplex `(0, 1, 0, 1, ...)` of `nerve EquivalenceInterval`
starting at `equivalenceIntervalZero`. -/
def altSimplexZero (n : ℕ) :
    (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌ :=
  ComposableArrows.mkOfObjOfMapSucc (fun i : Fin (n + 1) ↦ altObjZero.{u} i.val)
    (fun _ ↦ PUnit.unit)

/-- Number of consecutive transitions strictly before index `j` in a simplex of
`nerve EquivalenceInterval`. -/
def switchPrefix {n : ℕ} (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌)
    (j : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val < j.val ∧ x.obj i.castSucc ≠ x.obj i.succ)).card

/-- Total number of consecutive transitions in a simplex of `nerve EquivalenceInterval`. -/
def equivIntervalSwitches {n : ℕ}
    (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ x.obj i.castSucc ≠ x.obj i.succ)).card

private lemma switchPrefix_zero {n : ℕ}
    (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌) :
    switchPrefix x 0 = 0 := by
  simp [switchPrefix]

private lemma switchPrefix_last {n : ℕ}
    (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌) :
    switchPrefix x (Fin.last n) = equivIntervalSwitches x := by
  unfold switchPrefix equivIntervalSwitches
  congr 1; ext i; simp

private lemma switchPrefix_succ {n : ℕ}
    (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌) (j : Fin n) :
    switchPrefix x j.succ =
      switchPrefix x j.castSucc + if x.obj j.castSucc ≠ x.obj j.succ then 1 else 0 := by
  unfold switchPrefix
  have hdisj :
      Finset.univ.filter (fun i : Fin n ↦ i.val < j.succ.val ∧ x.obj i.castSucc ≠ x.obj i.succ) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < j.castSucc.val ∧ x.obj i.castSucc ≠ x.obj i.succ) ∪
          (if x.obj j.castSucc ≠ x.obj j.succ then {j} else ∅) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.val_succ,
      Fin.val_castSucc]
    by_cases hne : x.obj j.castSucc ≠ x.obj j.succ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
      simp only [Finset.mem_singleton]
      constructor
      · intro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inl ⟨h, hi⟩
        · exact Or.inr (Fin.ext h)
      · rintro (⟨h, hi⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt h, hi⟩
        · exact ⟨Nat.lt_succ_self _, hne⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp only [Finset.notMem_empty, or_false]
      constructor
      · intro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact ⟨h, hi⟩
        · exfalso; exact hne (by simpa [Fin.ext h] using hi)
      · intro ⟨h, hi⟩
        exact ⟨Nat.lt_succ_of_lt h, hi⟩
  rw [hdisj]
  by_cases hne : x.obj j.castSucc ≠ x.obj j.succ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h), ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
    rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right]
      simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; simp

private lemma switchPrefix_mono {n : ℕ}
    (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌) :
    Monotone (switchPrefix x) := by
  intro a b hab
  unfold switchPrefix
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 hab, hi.2⟩

private lemma switchPrefix_obj_eq {n : ℕ}
    (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌) (j : Fin (n + 1)) :
    x.obj j = altObjZero.{u}
      (switchPrefix x j + if x.obj 0 = equivalenceIntervalZero.{u} then 0 else 1) := by
  induction j using Fin.induction with
  | zero =>
    rw [switchPrefix_zero, zero_add]
    rcases equivInterval_eq_or_eq (x.obj 0) with h0 | h0
    · simp [h0, altObjZero]
    · have hne : x.obj 0 ≠ equivalenceIntervalZero.{u} := by
        rw [h0]; intro h; cases h
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), h0]
      simp [altObjZero]
  | succ i ih =>
    rw [switchPrefix_succ]
    by_cases hne : x.obj i.castSucc ≠ x.obj i.succ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
      have hring : switchPrefix x i.castSucc + 1 +
          (if x.obj 0 = equivalenceIntervalZero.{u} then 0 else 1) =
          (switchPrefix x i.castSucc +
            if x.obj 0 = equivalenceIntervalZero.{u} then 0 else 1) + 1 := by omega
      rw [hring]
      exact equivInterval_ne_imp_eq_altObjZero_succ ih hne
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
      push Not at hne
      exact hne.symm.trans ih

private lemma exists_switch_between {n : ℕ}
    (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋n⦌)
    {a b : Fin (n + 1)} (hab : a ≤ b) (hne : x.obj a ≠ x.obj b) :
    ∃ i : Fin n, a.val ≤ i.val ∧ i.val < b.val ∧ x.obj i.castSucc ≠ x.obj i.succ := by
  induction b using Fin.induction with
  | zero =>
    have ha0 : a = 0 := Fin.le_zero_iff.mp hab
    subst ha0; exact absurd rfl hne
  | succ j ih =>
    by_cases hja : a = j.succ
    · subst hja; exact absurd rfl hne
    · have hale : a ≤ j.castSucc := by
        change a.val ≤ j.val
        have hlt : a.val < j.val + 1 := lt_of_le_of_ne hab (fun h ↦ hja (Fin.ext h))
        omega
      by_cases hstep : x.obj j.castSucc ≠ x.obj j.succ
      · exact ⟨j, hale, Nat.lt_succ_self _, hstep⟩
      · push Not at hstep
        obtain ⟨i, h1, h2, h3⟩ := ih hale (by rwa [hstep])
        exact ⟨i, h1, Nat.lt_succ_of_lt h2, h3⟩

private lemma equivIntervalSwitches_map_le {U V : SimplexCategoryᵒᵖ}
    (α : U ⟶ V) (x : (CategoryTheory.nerve EquivalenceInterval.{u}).obj U) :
    equivIntervalSwitches ((CategoryTheory.nerve EquivalenceInterval.{u}).map α x) +
      (if x.obj 0 ≠ x.obj (α.unop.toOrderHom 0) then 1 else 0) ≤
      equivIntervalSwitches x := by
  classical
  let y := (CategoryTheory.nerve EquivalenceInterval.{u}).map α x
  let S_y := Finset.univ.filter (fun j : Fin V.unop.len ↦ y.obj j.castSucc ≠ y.obj j.succ)
  let S_x := Finset.univ.filter (fun i : Fin U.unop.len ↦ x.obj i.castSucc ≠ x.obj i.succ)
  let S_ge := S_x.filter (fun i ↦ (α.unop.toOrderHom 0).val ≤ i.val)
  let S_lt := S_x.filter (fun i ↦ i.val < (α.unop.toOrderHom 0).val)
  have hpart : S_ge.card + S_lt.card = S_x.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [S_ge, S_lt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : (α.unop.toOrderHom 0).val ≤ i.val
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, Nat.lt_of_not_ge hle⟩
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S_ge, S_lt, Finset.mem_filter] at h1 h2
      omega
  have hge : S_y.card ≤ S_ge.card := by
    have hex : ∀ j ∈ S_y, ∃ i ∈ S_ge,
        (α.unop.toOrderHom j.castSucc).val ≤ i.val ∧
        i.val < (α.unop.toOrderHom j.succ).val := by
      intro j hj
      simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle : α.unop.toOrderHom j.castSucc ≤ α.unop.toOrderHom j.succ :=
        α.unop.toOrderHom.monotone (Fin.castSucc_le_succ j)
      obtain ⟨i, h1, h2, h3⟩ := exists_switch_between x hle hj
      refine ⟨i, ?_, h1, h2⟩
      simp only [S_ge, S_x, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h3, le_trans (α.unop.toOrderHom.monotone (Fin.zero_le _)) h1⟩
    choose f hf_mem hf_ge hf_lt using hex
    by_cases hU : U.unop.len = 0
    · have hSy0 : S_y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have := (f j hj).isLt
        omega
      simp [hSy0]
    · refine Finset.card_le_card_of_injOn
        (fun j ↦ if hj : j ∈ S_y then f j hj else ⟨0, by omega⟩)
        (fun j hj ↦ by
          have hj' : j ∈ S_y := Finset.mem_coe.mp hj
          simp only [hj', dite_true, Finset.mem_coe]
          exact hf_mem j hj') ?_
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ S_y := Finset.mem_coe.mp hj₁
      have hj₂' : j₂ ∈ S_y := Finset.mem_coe.mp hj₂
      simp only [hj₁', hj₂', dite_true] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hf_lt j₁ hj₁
        have h2 := hf_ge j₂ hj₂
        have h3 : (α.unop.toOrderHom j₁.succ).val ≤ (α.unop.toOrderHom j₂.castSucc).val :=
          α.unop.toOrderHom.monotone (show j₁.succ ≤ j₂.castSucc from hlt)
        rw [heq] at h1
        omega
      · have h1 := hf_lt j₂ hj₂
        have h2 := hf_ge j₁ hj₁
        have h3 : (α.unop.toOrderHom j₂.succ).val ≤ (α.unop.toOrderHom j₁.castSucc).val :=
          α.unop.toOrderHom.monotone (show j₂.succ ≤ j₁.castSucc from hgt)
        rw [← heq] at h1
        omega
  have hlt_card : (if x.obj 0 ≠ x.obj (α.unop.toOrderHom 0) then 1 else 0) ≤ S_lt.card := by
    by_cases hne : x.obj 0 ≠ x.obj (α.unop.toOrderHom 0)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
      obtain ⟨i, _, h2, h3⟩ := exists_switch_between x (Fin.zero_le _) hne
      refine Finset.one_le_card.mpr ⟨i, ?_⟩
      simp only [S_lt, S_x, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h3, h2⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; exact Nat.zero_le _
  change S_y.card + (if x.obj 0 ≠ x.obj (α.unop.toOrderHom 0) then 1 else 0) ≤ S_x.card
  omega

/-- The cellular filtration `J_k ⊆ nerve EquivalenceInterval`: a simplex `x` belongs to `J_k`
iff either it has strictly fewer than `k` transitions, or it has at most `k` transitions and
starts at `equivalenceIntervalZero`. -/
def equivIntervalFiltration (k : ℕ) :
    (CategoryTheory.nerve EquivalenceInterval.{u}).Subcomplex where
  obj U := { x | equivIntervalSwitches x < k ∨
    (equivIntervalSwitches x ≤ k ∧ x.obj 0 = equivalenceIntervalZero.{u}) }
  map {U V} α x hx := by
    have hle := equivIntervalSwitches_map_le α x
    rcases hx with hlt | ⟨hle_k, hx0⟩
    · left; omega
    · by_cases h0 : x.obj 0 = x.obj (α.unop.toOrderHom 0)
      · right
        refine ⟨by omega, ?_⟩
        change x.obj (α.unop.toOrderHom 0) = equivalenceIntervalZero.{u}
        rw [← h0, hx0]
      · left
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hle
        omega

private lemma equivIntervalFiltration_mono {k l : ℕ} (hkl : k ≤ l) :
    equivIntervalFiltration.{u} k ≤ equivIntervalFiltration.{u} l := by
  intro U x hx
  rcases hx with hlt | ⟨hle, h0⟩
  · exact Or.inl (lt_of_lt_of_le hlt hkl)
  · exact Or.inr ⟨le_trans hle hkl, h0⟩

/-- `J_0` is isomorphic to `Δ[0]` under `equivalenceIntervalZeroInclusion`. -/
private def equivIntervalFiltrationZeroIso :
    (Δ[0] : SSet.{u}) ≅ (equivIntervalFiltration.{u} 0 : SSet.{u}) where
  hom := SSet.Subcomplex.lift equivalenceIntervalZeroInclusion.{u} (by
    rintro U _ ⟨s, rfl⟩
    right
    refine ⟨?_, ?_⟩
    · apply Nat.le_zero.mpr
      unfold equivIntervalSwitches
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; push Not; rfl
    · rfl)
  inv := SSet.stdSimplex.isTerminalObj₀.from _
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply (cancel_mono (equivIntervalFiltration.{u} 0).ι).1
    rw [Category.id_comp, Category.assoc, SSet.Subcomplex.lift_ι]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    rcases x with ⟨x, hx⟩
    have hsw : equivIntervalSwitches x = 0 := by
      rcases hx with hlt | ⟨hle, _⟩ <;> omega
    have hx0 : x.obj 0 = equivalenceIntervalZero.{u} := by
      rcases hx with hlt | ⟨_, h0⟩
      · omega
      · exact h0
    apply ComposableArrows.ext
    · intro i _; rfl
    · intro i
      have hpre : switchPrefix x i = 0 := by
        have hle : switchPrefix x i ≤ equivIntervalSwitches x := by
          rw [← switchPrefix_last]; exact switchPrefix_mono x (Fin.le_last i)
        omega
      have hi' := switchPrefix_obj_eq x i
      rw [hpre, hx0] at hi'
      simp only [↓reduceIte, add_zero] at hi'
      exact hi'.symm

/-- The attaching map `Δ[k + 1] ⟶ J_{k + 1}` represented by `altSimplexZero (k + 1)`. -/
private def altSimplexZeroMap (k : ℕ) :
    (Δ[k + 1] : SSet.{u}) ⟶ (equivIntervalFiltration.{u} (k + 1) : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.yonedaEquiv.symm (altSimplexZero.{u} (k + 1))) (by
    rintro U _ ⟨s, rfl⟩
    change equivIntervalSwitches
      ((CategoryTheory.nerve EquivalenceInterval.{u}).map (SSet.stdSimplex.objEquiv s).op
        (altSimplexZero.{u} (k + 1))) < k + 1 ∨
      (equivIntervalSwitches
        ((CategoryTheory.nerve EquivalenceInterval.{u}).map (SSet.stdSimplex.objEquiv s).op
          (altSimplexZero.{u} (k + 1))) ≤ k + 1 ∧
        ((CategoryTheory.nerve EquivalenceInterval.{u}).map (SSet.stdSimplex.objEquiv s).op
          (altSimplexZero.{u} (k + 1))).obj 0 = equivalenceIntervalZero.{u})
    have hle := equivIntervalSwitches_map_le (SSet.stdSimplex.objEquiv s).op
      (altSimplexZero.{u} (k + 1))
    dsimp only [Opposite.unop_op] at hle
    have hsw : equivIntervalSwitches (altSimplexZero.{u} (k + 1)) ≤ k + 1 := by
      unfold equivIntervalSwitches
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    by_cases h0 : (altSimplexZero.{u} (k + 1)).obj 0 =
        (altSimplexZero.{u} (k + 1)).obj ((SSet.stdSimplex.objEquiv s).toOrderHom 0)
    · right
      refine ⟨by omega, ?_⟩
      change (altSimplexZero.{u} (k + 1)).obj ((SSet.stdSimplex.objEquiv s).toOrderHom 0) = _
      rw [← h0]; rfl
    · left
      have h0' : (altSimplexZero.{u} (k + 1)).obj 0 ≠
          (altSimplexZero.{u} (k + 1)).obj ((SSet.stdSimplex.objEquiv s).op.unop.toOrderHom 0) := h0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0' h)] at hle
      omega)

/-- The horn restriction `Λ[k + 1, 0] ⟶ J_k` of `altSimplexZeroMap k`. -/
private def altSimplexZeroHornMap (k : ℕ) :
    (SSet.horn.{u} (k + 1) (0 : Fin (k + 2)) : SSet.{u}) ⟶
      (equivIntervalFiltration.{u} k : SSet.{u}) :=
  SSet.Subcomplex.lift ((SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).ι ≫
      SSet.yonedaEquiv.symm (altSimplexZero.{u} (k + 1))) (by
    rintro U _ ⟨⟨s, hs⟩, rfl⟩
    let φ := (SSet.stdSimplex.objEquiv s).toOrderHom
    let y := (CategoryTheory.nerve EquivalenceInterval.{u}).map (SSet.stdSimplex.objEquiv s).op
      (altSimplexZero.{u} (k + 1))
    change equivIntervalSwitches y < k ∨
      (equivIntervalSwitches y ≤ k ∧ y.obj 0 = equivalenceIntervalZero.{u})
    rw [SSet.mem_horn_iff] at hs
    have hex_r : ∃ r : Fin (k + 2), r ≠ 0 ∧ r ∉ Set.range φ := by
      by_contra hall
      push Not at hall
      apply hs
      ext r
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      by_cases hr0 : r = 0
      · exact Or.inr hr0
      · exact Or.inl (hall r hr0)
    obtain ⟨r, hr0, hr_not⟩ := hex_r
    have hcard_le : equivIntervalSwitches y + 1 ≤ (Finset.univ.image φ).card := by
      let Sy := Finset.univ.filter (fun i : Fin U.unop.len ↦ y.obj i.castSucc ≠ y.obj i.succ)
      have hinj : Set.InjOn (fun i : Fin U.unop.len ↦ φ i.succ) (Sy : Set (Fin U.unop.len)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : φ i₂.castSucc < φ i₂.succ := lt_of_le_of_ne
            (φ.monotone (Fin.castSucc_le_succ i₂))
            (fun h ↦ hi₂ (congrArg (altSimplexZero.{u} (k + 1)).obj h))
          have h2 : φ i₁.succ ≤ φ i₂.castSucc := φ.monotone hlt
          rw [heq] at h2
          exact not_lt_of_ge h2 h1
        · have h1 : φ i₁.castSucc < φ i₁.succ := lt_of_le_of_ne
            (φ.monotone (Fin.castSucc_le_succ i₁))
            (fun h ↦ hi₁ (congrArg (altSimplexZero.{u} (k + 1)).obj h))
          have h2 : φ i₂.succ ≤ φ i₁.castSucc := φ.monotone hgt
          rw [← heq] at h2
          exact not_lt_of_ge h2 h1
      have hnot0 : φ 0 ∉ Sy.image (fun i : Fin U.unop.len ↦ φ i.succ) := by
        rw [Finset.mem_image]
        rintro ⟨i, hi, heq⟩
        simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h1 : φ 0 ≤ φ i.castSucc := φ.monotone (Fin.zero_le _)
        have h2 : φ i.castSucc < φ i.succ := lt_of_le_of_ne
          (φ.monotone (Fin.castSucc_le_succ i))
          (fun h ↦ hi (congrArg (altSimplexZero.{u} (k + 1)).obj h))
        rw [heq] at h2
        exact not_lt_of_ge h1 h2
      have hsub : insert (φ 0) (Sy.image (fun i : Fin U.unop.len ↦ φ i.succ)) ⊆
          Finset.univ.image φ := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_image] at hv
        rcases hv with rfl | ⟨i, _, rfl⟩
        · exact Finset.mem_image_of_mem φ (Finset.mem_univ 0)
        · exact Finset.mem_image_of_mem φ (Finset.mem_univ i.succ)
      calc equivIntervalSwitches y + 1 = Sy.card + 1 := rfl
        _ = (Sy.image (fun i : Fin U.unop.len ↦ φ i.succ)).card + 1 := by
          rw [Finset.card_image_of_injOn hinj]
        _ = (insert (φ 0) (Sy.image (fun i : Fin U.unop.len ↦ φ i.succ))).card := by
          rw [Finset.card_insert_of_notMem hnot0]
        _ ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    have hr_not_img : r ∉ Finset.univ.image φ := by
      rw [Finset.mem_image]; rintro ⟨a, _, ha⟩; exact hr_not ⟨a, ha⟩
    by_cases hφ0 : φ 0 = 0
    · right
      have himg_le : (Finset.univ.image φ).card ≤ k + 1 := by
        have hsub : Finset.univ.image φ ⊆ Finset.univ.erase r := by
          intro v hv; exact Finset.mem_erase.mpr ⟨fun h ↦ hr_not_img (h ▸ hv), Finset.mem_univ v⟩
        calc (Finset.univ.image φ).card ≤ (Finset.univ.erase r).card := Finset.card_le_card hsub
          _ = k + 1 := by simp [Finset.card_erase_of_mem]
      refine ⟨by omega, ?_⟩
      change (altSimplexZero.{u} (k + 1)).obj (φ 0) = equivalenceIntervalZero.{u}
      rw [hφ0]; rfl
    · left
      have h0_not_img : (0 : Fin (k + 2)) ∉ Finset.univ.image φ := by
        rw [Finset.mem_image]; rintro ⟨a, _, ha⟩
        have hle : φ 0 ≤ φ a := φ.monotone (Fin.zero_le a)
        rw [ha] at hle
        exact hφ0 (Fin.le_zero_iff.mp hle)
      have himg_le : (Finset.univ.image φ).card ≤ k := by
        have hsub : Finset.univ.image φ ⊆ (Finset.univ.erase r).erase 0 := by
          intro v hv
          refine Finset.mem_erase.mpr ⟨fun h ↦ h0_not_img (h ▸ hv), ?_⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ hr_not_img (h ▸ hv), Finset.mem_univ v⟩
        calc (Finset.univ.image φ).card ≤ ((Finset.univ.erase r).erase 0).card :=
            Finset.card_le_card hsub
          _ = k := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr0.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ r)]
            simp
      omega)

/-- Any simplex `t : Δ[k + 1]` outside `Λ[k + 1, 0]` has step size at most 1, so its order map
is uniquely recovered from `switchPrefix` of its image under `altSimplexZeroMap k`, and that image
lies outside `J_k`. -/
private lemma altSimplexZero_notMem_horn_characterization (k : ℕ) {V : SimplexCategoryᵒᵖ}
    (t : (Δ[k + 1] : SSet.{u}).obj V)
    (ht : t ∉ (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).obj V) :
    let y := ((altSimplexZeroMap.{u} k).app V t).val
    (∀ j : Fin (V.unop.len + 1),
      ((SSet.stdSimplex.objEquiv t).toOrderHom j).val =
        switchPrefix y j + if y.obj 0 = equivalenceIntervalZero.{u} then 0 else 1) ∧
    y ∉ (equivIntervalFiltration.{u} k).obj V := by
  intro y
  let ψ := (SSet.stdSimplex.objEquiv t).toOrderHom
  rw [SSet.mem_horn_iff, not_not] at ht
  have hsurj : ∀ r : Fin (k + 2), r ≠ 0 → r ∈ Set.range ψ := by
    intro r hr0
    have h := ht.symm ▸ Set.mem_univ r
    rcases h with h | h
    · exact h
    · exact absurd h hr0
  have hψ0 : ψ 0 = 0 ∨ ψ 0 = 1 := by
    by_cases h0 : (0 : Fin (k + 2)) ∈ Set.range ψ
    · rcases h0 with ⟨a, ha⟩
      left; exact Fin.le_zero_iff.mp (ha ▸ ψ.monotone (Fin.zero_le a))
    · right
      let oneFin : Fin (k + 2) := ⟨1, by omega⟩
      obtain ⟨a, ha⟩ := hsurj oneFin (by intro h; have := congrArg Fin.val h; simp [oneFin] at this)
      have hle : ψ 0 ≤ oneFin := ha ▸ ψ.monotone (Fin.zero_le a)
      have hne0 : ψ 0 ≠ 0 := fun h ↦ h0 ⟨0, h⟩
      apply Fin.ext; change (ψ 0).val = 1
      have h1 : (ψ 0).val ≤ 1 := hle
      have h2 : (ψ 0).val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      omega
  have hψ0_eq : (ψ 0).val = if y.obj 0 = equivalenceIntervalZero.{u} then 0 else 1 := by
    rcases hψ0 with h0 | h1
    · have hy0 : y.obj 0 = equivalenceIntervalZero.{u} := by
        change (altSimplexZero.{u} (k + 1)).obj (ψ 0) = _; rw [h0]; rfl
      simp [h0, hy0]
    · have hy0 : y.obj 0 ≠ equivalenceIntervalZero.{u} := by
        change (altSimplexZero.{u} (k + 1)).obj (ψ 0) ≠ _
        rw [h1]
        intro h; cases h
      simp [h1, hy0]
  have hstep : ∀ j : Fin V.unop.len,
      (ψ j.succ).val = (ψ j.castSucc).val ∨ (ψ j.succ).val = (ψ j.castSucc).val + 1 := by
    intro j
    have hle : (ψ j.castSucc).val ≤ (ψ j.succ).val := ψ.monotone (Fin.castSucc_le_succ j)
    by_contra h
    push Not at h
    have hgt : (ψ j.castSucc).val + 1 < (ψ j.succ).val := by omega
    let mid : Fin (k + 2) := ⟨(ψ j.castSucc).val + 1, by
      have hlt := (ψ j.succ).isLt; dsimp at hlt; omega⟩
    obtain ⟨a, ha⟩ := hsurj mid (by intro hm; have := congrArg Fin.val hm; simp [mid] at this)
    by_cases haj : a ≤ j.castSucc
    · have h1 := ψ.monotone haj
      rw [ha] at h1
      change (ψ j.castSucc).val + 1 ≤ (ψ j.castSucc).val at h1
      omega
    · have hja : j.succ ≤ a := by
        change j.val + 1 ≤ a.val
        have : ¬ a.val ≤ j.val := haj
        omega
      have h1 := ψ.monotone hja
      rw [ha] at h1
      change (ψ j.succ).val ≤ (ψ j.castSucc).val + 1 at h1
      omega
  have hformula : ∀ j : Fin (V.unop.len + 1),
      (ψ j).val = switchPrefix y j + if y.obj 0 = equivalenceIntervalZero.{u} then 0 else 1 := by
    intro j
    induction j using Fin.induction with
    | zero => rw [switchPrefix_zero, zero_add]; exact hψ0_eq
    | succ i ih =>
      rw [switchPrefix_succ]
      rcases hstep i with heq | hsucc
      · have hyeq : y.obj i.castSucc = y.obj i.succ := by
          change (altSimplexZero.{u} (k + 1)).obj (ψ i.castSucc) =
            (altSimplexZero.{u} (k + 1)).obj (ψ i.succ)
          rw [Fin.ext heq]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd hyeq h), add_zero]
        exact heq.trans ih
      · have hyne : y.obj i.castSucc ≠ y.obj i.succ := by
          change altObjZero.{u} (ψ i.castSucc).val ≠ altObjZero.{u} (ψ i.succ).val
          rw [hsucc]
          exact (altObjZero_succ_ne _).symm
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyne h)]
        omega
  refine ⟨hformula, ?_⟩
  have hlast : (ψ (Fin.last V.unop.len)).val = k + 1 := by
    obtain ⟨a, ha⟩ := hsurj (Fin.last (k + 1)) (by intro h; have := congrArg Fin.val h; simp at this)
    have hge : k + 1 ≤ (ψ (Fin.last V.unop.len)).val := by
      have h1 := ψ.monotone (Fin.le_last a)
      rw [ha] at h1; exact h1
    have hle : (ψ (Fin.last V.unop.len)).val ≤ k + 1 := Nat.lt_succ_iff.mp (ψ _).isLt
    omega
  have hsw := hformula (Fin.last V.unop.len)
  rw [hlast, switchPrefix_last] at hsw
  intro hmem
  rcases hmem with hlt | ⟨hle, hy0⟩
  · split_ifs at hsw <;> omega
  · simp [hy0] at hsw; omega

/-- Each step `J_k ↪ J_{k + 1}` is a pushout of the left horn `Λ[k + 1, 0] ↪ Δ[k + 1]`. -/
private lemma equivIntervalFiltration_step_isPushout (k : ℕ) :
    IsPushout
      (altSimplexZeroHornMap.{u} k)
      (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).ι
      (SSet.Subcomplex.homOfLE (equivIntervalFiltration_mono.{u} (Nat.le_succ k)))
      (altSimplexZeroMap.{u} k) := by
  classical
  have hcomm : altSimplexZeroHornMap.{u} k ≫
      SSet.Subcomplex.homOfLE (equivIntervalFiltration_mono.{u} (Nat.le_succ k)) =
      (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).ι ≫ altSimplexZeroMap.{u} k := by
    apply (cancel_mono (equivIntervalFiltration.{u} (k + 1)).ι).1
    simp [altSimplexZeroHornMap, altSimplexZeroMap]
  have hmem_rep : ∀ (W : SimplexCategoryᵒᵖ)
      (y : (equivIntervalFiltration.{u} (k + 1) : SSet.{u}).obj W)
      (hbound : ∀ j : Fin (W.unop.len + 1),
        switchPrefix y.val j + (if y.val.obj 0 = equivalenceIntervalZero.{u} then 0 else 1) < k + 2),
      let φ : W.unop ⟶ ⦋k + 1⦌ := SimplexCategory.Hom.mk
        ⟨fun j ↦ ⟨switchPrefix y.val j + (if y.val.obj 0 = equivalenceIntervalZero.{u} then 0 else 1),
          hbound j⟩, fun a b hab ↦
          Nat.add_le_add_right (switchPrefix_mono y.val hab) _⟩
      (altSimplexZeroMap.{u} k).app W (SSet.stdSimplex.objEquiv.symm φ) = y := by
    intro W y hbound φ
    apply Subtype.ext
    change (CategoryTheory.nerve EquivalenceInterval.{u}).map φ.op (altSimplexZero.{u} (k + 1)) = y.val
    apply ComposableArrows.ext
    · intro i _; rfl
    · intro j; exact (switchPrefix_obj_eq y.val j).symm
  have hbound_of_mem : ∀ (W : SimplexCategoryᵒᵖ)
      (y : (equivIntervalFiltration.{u} (k + 1) : SSet.{u}).obj W)
      (j : Fin (W.unop.len + 1)),
      switchPrefix y.val j + (if y.val.obj 0 = equivalenceIntervalZero.{u} then 0 else 1) < k + 2 := by
    intro W y j
    have hle : switchPrefix y.val j ≤ equivIntervalSwitches y.val := by
      rw [← switchPrefix_last]; exact switchPrefix_mono y.val (Fin.le_last j)
    rcases y.property with hlt | ⟨hlek, h0⟩
    · split_ifs <;> omega
    · simp [h0]; omega
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_))
  · refine
      { app := fun U ↦ TypeCat.ofHom fun x ↦
          if hx : x.val ∈ (equivIntervalFiltration.{u} k).obj U then
            s.inl.app U ⟨x.val, hx⟩
          else
            let φ : U.unop ⟶ ⦋k + 1⦌ := SimplexCategory.Hom.mk
              ⟨fun j ↦ ⟨switchPrefix x.val j +
                (if x.val.obj 0 = equivalenceIntervalZero.{u} then 0 else 1),
                hbound_of_mem U x j⟩, fun a b hab ↦
                Nat.add_le_add_right (switchPrefix_mono x.val hab) _⟩
            s.inr.app U (SSet.stdSimplex.objEquiv.symm φ)
        naturality := fun U V α ↦ by
          apply ConcreteCategory.hom_ext; intro x
          change (if hx : ((equivIntervalFiltration.{u} (k + 1) : SSet.{u}).map α x).val ∈
              (equivIntervalFiltration.{u} k).obj V then _ else _) =
            s.pt.map α (if hx : x.val ∈ (equivIntervalFiltration.{u} k).obj U then _ else _)
          by_cases hxU : x.val ∈ (equivIntervalFiltration.{u} k).obj U
          · have hxV : ((equivIntervalFiltration.{u} (k + 1) : SSet.{u}).map α x).val ∈
                (equivIntervalFiltration.{u} k).obj V :=
              (equivIntervalFiltration.{u} k).map α hxU
            simp only [hxU, hxV, ↓reduceDIte]
            exact ConcreteCategory.congr_hom (s.inl.naturality α) ⟨x.val, hxU⟩
          · simp only [hxU, ↓reduceDIte]
            let φU : U.unop ⟶ ⦋k + 1⦌ := SimplexCategory.Hom.mk
              ⟨fun j ↦ ⟨switchPrefix x.val j +
                (if x.val.obj 0 = equivalenceIntervalZero.{u} then 0 else 1),
                hbound_of_mem U x j⟩, fun a b hab ↦
                Nat.add_le_add_right (switchPrefix_mono x.val hab) _⟩
            let sU : (Δ[k + 1] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm φU
            have hnat_inr := ConcreteCategory.congr_hom (s.inr.naturality α) sU
            change s.inr.app V ((Δ[k + 1] : SSet.{u}).map α sU) =
              s.pt.map α (s.inr.app U sU) at hnat_inr
            have hmap_x : (altSimplexZeroMap.{u} k).app V ((Δ[k + 1] : SSet.{u}).map α sU) =
                (equivIntervalFiltration.{u} (k + 1) : SSet.{u}).map α x := by
              have hnat := ConcreteCategory.congr_hom ((altSimplexZeroMap.{u} k).naturality α) sU
              change (altSimplexZeroMap.{u} k).app V ((Δ[k + 1] : SSet.{u}).map α sU) =
                (equivIntervalFiltration.{u} (k + 1) : SSet.{u}).map α
                  ((altSimplexZeroMap.{u} k).app U sU) at hnat
              rw [hnat]
              exact congrArg ((equivIntervalFiltration.{u} (k + 1) : SSet.{u}).map α)
                (hmem_rep U x (hbound_of_mem U x))
            by_cases hxV : ((equivIntervalFiltration.{u} (k + 1) : SSet.{u}).map α x).val ∈
                (equivIntervalFiltration.{u} k).obj V
            · simp only [hxV, ↓reduceDIte]
              change s.inl.app V ⟨((equivIntervalFiltration.{u} (k + 1) : SSet.{u}).map α x).val, hxV⟩ =
                s.pt.map α (s.inr.app U sU)
              rw [← hnat_inr]
              have hhorn : (Δ[k + 1] : SSet.{u}).map α sU ∈
                  (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).obj V := by
                by_contra hnot
                have hchar := (altSimplexZero_notMem_horn_characterization k _ hnot).2
                rw [hmap_x] at hchar
                exact hchar hxV
              have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition V)
                ⟨(Δ[k + 1] : SSet.{u}).map α sU, hhorn⟩
              change s.inl.app V _ = s.inr.app V ((Δ[k + 1] : SSet.{u}).map α sU) at hcond
              rw [← hcond]
              congr 1; apply Subtype.ext
              exact (congrArg Subtype.val hmap_x).symm
            · simp only [hxV, ↓reduceDIte]
              change _ = s.pt.map α (s.inr.app U sU)
              rw [← hnat_inr]
              dsimp only
              congr 1
              have hnot : (Δ[k + 1] : SSet.{u}).map α sU ∉
                  (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).obj V := by
                intro hhorn
                have h1 : ((altSimplexZeroMap.{u} k).app V ((Δ[k + 1] : SSet.{u}).map α sU)).val ∈
                    (equivIntervalFiltration.{u} k).obj V :=
                  ((altSimplexZeroHornMap.{u} k).app V ⟨_, hhorn⟩).property
                rw [hmap_x] at h1
                exact hxV h1
              have hform := (altSimplexZero_notMem_horn_characterization k _ hnot).1
              apply SSet.stdSimplex.ext
              intro j
              apply Fin.ext
              have hj := hform j
              rw [hmap_x] at hj
              exact hj.symm }
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if hx : x.val ∈ (equivIntervalFiltration.{u} k).obj U then _ else _) = s.inl.app U x
    simp only [x.property, ↓reduceDIte]
    rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
    change (if hx : ((altSimplexZeroMap.{u} k).app U t).val ∈ (equivIntervalFiltration.{u} k).obj U
      then _ else _) = s.inr.app U t
    by_cases hx : ((altSimplexZeroMap.{u} k).app U t).val ∈ (equivIntervalFiltration.{u} k).obj U
    · simp only [hx, dite_true]
      have hhorn : t ∈ (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).obj U := by
        by_contra hnot
        exact (altSimplexZero_notMem_horn_characterization k t hnot).2 hx
      have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) ⟨t, hhorn⟩
      exact hcond
    · simp only [hx, dite_false]
      have hnot : t ∉ (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).obj U := by
        intro hhorn
        exact hx ((altSimplexZeroHornMap.{u} k).app U ⟨t, hhorn⟩).property
      have hform := (altSimplexZero_notMem_horn_characterization k t hnot).1
      congr 1
      apply SSet.stdSimplex.ext; intro j; apply Fin.ext
      exact (hform j).symm
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    by_cases hx : x.val ∈ (equivIntervalFiltration.{u} k).obj U
    · change m.app U x = if hx' : x.val ∈ (equivIntervalFiltration.{u} k).obj U then _ else _
      simp only [hx, dite_true]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 U) ⟨x.val, hx⟩
    · change m.app U x = if hx' : x.val ∈ (equivIntervalFiltration.{u} k).obj U then _ else _
      simp only [hx, dite_false]
      let φ : U.unop ⟶ ⦋k + 1⦌ := SimplexCategory.Hom.mk
        ⟨fun j ↦ ⟨switchPrefix x.val j +
          (if x.val.obj 0 = equivalenceIntervalZero.{u} then 0 else 1),
          hbound_of_mem U x j⟩, fun a b hab ↦
          Nat.add_le_add_right (switchPrefix_mono x.val hab) _⟩
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hm2 U)
        (SSet.stdSimplex.objEquiv.symm φ)
      change m.app U ((altSimplexZeroMap.{u} k).app U (SSet.stdSimplex.objEquiv.symm φ)) = _ at h2
      rw [hmem_rep U x (hbound_of_mem U x)] at h2
      exact h2

/-- The inclusion `Δ[0] ↪ nerve EquivalenceInterval` of vertex `0` is left anodyne. -/
theorem leftAnodyneExtensions_equivalenceIntervalZeroInclusion :
    leftAnodyneExtensions equivalenceIntervalZeroInclusion.{u} := by
  -- Build the `ℕ`-indexed transfinite composition `J_0 ↪ J_1 ↪ ... ⟶ J`.
  let F : ℕ ⥤ SSet.{u} :=
    { obj := fun k ↦ (equivIntervalFiltration.{u} k : SSet.{u})
      map := fun {k l} h ↦ SSet.Subcomplex.homOfLE (equivIntervalFiltration_mono.{u} (leOfHom h))
      map_id := fun k ↦ by apply (cancel_mono (equivIntervalFiltration.{u} k).ι).1; simp
      map_comp := fun f g ↦ by apply (cancel_mono (equivIntervalFiltration.{u} _).ι).1; simp }
  let c : Cocone F :=
    { pt := CategoryTheory.nerve EquivalenceInterval.{u}
      ι :=
        { app := fun k ↦ (equivIntervalFiltration.{u} k).ι
          naturality := fun k l h ↦ by simp [F] } }
  have hc : IsColimit c := by
    refine
      { desc := fun s ↦
          { app := fun U ↦ TypeCat.ofHom fun x ↦
              (s.ι.app (U.unop.len + 1)).app U ⟨x, Or.inl (by
                unfold equivIntervalSwitches
                exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)))⟩
            naturality := fun U V α ↦ by
              apply ConcreteCategory.hom_ext; intro x
              change (s.ι.app (V.unop.len + 1)).app V
                  ⟨(CategoryTheory.nerve EquivalenceInterval.{u}).map α x, _⟩ =
                s.pt.map α ((s.ι.app (U.unop.len + 1)).app U ⟨x, _⟩)
              let m := max (U.unop.len + 1) (V.unop.len + 1)
              have hU : U.unop.len + 1 ≤ m := le_max_left _ _
              have hV : V.unop.len + 1 ≤ m := le_max_right _ _
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w (homOfLE hV)) V)
                ⟨(CategoryTheory.nerve EquivalenceInterval.{u}).map α x, Or.inl (by
                  unfold equivIntervalSwitches
                  exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)))⟩
              have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w (homOfLE hU)) U)
                ⟨x, Or.inl (by
                  unfold equivIntervalSwitches
                  exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)))⟩
              change (s.ι.app m).app V _ = (s.ι.app (V.unop.len + 1)).app V _ at h1
              change (s.ι.app m).app U _ = (s.ι.app (U.unop.len + 1)).app U _ at h2
              rw [← h1, ← h2]
              exact ConcreteCategory.congr_hom ((s.ι.app m).naturality α)
                ⟨x, Or.inl (lt_of_lt_of_le (by
                  unfold equivIntervalSwitches
                  exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))) hU)⟩ }
        fac := fun s k ↦ by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          let m := max k (U.unop.len + 1)
          have hk : k ≤ m := le_max_left _ _
          have hU : U.unop.len + 1 ≤ m := le_max_right _ _
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w (homOfLE hk)) U) x
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w (homOfLE hU)) U)
            ⟨x.val, Or.inl (by
              unfold equivIntervalSwitches
              exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)))⟩
          exact h2.symm.trans h1
        uniq := fun s g hg ↦ by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hg (U.unop.len + 1)) U)
            ⟨x, Or.inl (by
              unfold equivIntervalSwitches
              exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)))⟩
          exact h }
  have hcomp : leftAnodyneExtensions (equivIntervalFiltration.{u} 0).ι := by
    refine transfiniteCompositionsOfShape_le _ _ _ ⟨{
      F := F
      isoBot := Iso.refl _
      incl := c.ι
      isColimit := hc
      fac := Category.id_comp _
    }, fun k _ ↦ ?_⟩
    have hpo := equivIntervalFiltration_step_isPushout.{u} k
    have hhorn : leftAnodyneExtensions (SSet.horn.{u} (k + 1) (0 : Fin (k + 2))).ι :=
      horn_ι_mem_leftAnodyneExtensions (by simp [Fin.lt_def])
    exact leftAnodyneExtensions.of_isPushout hpo hhorn
  have heq : equivalenceIntervalZeroInclusion.{u} =
      equivIntervalFiltrationZeroIso.{u}.hom ≫ (equivIntervalFiltration.{u} 0).ι := by
    simp [equivIntervalFiltrationZeroIso]
  rw [heq]
  exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _) hcomp

/-- Every `LeftFibration` is a `QCatIsofibration`. -/
theorem qcatIsofibration_of_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] :
    QCatIsofibration p where
  innerFibration := inferInstance
  liftEquivInterval :=
    leftAnodyneExtensions_hasLiftingProperty leftAnodyneExtensions_equivalenceIntervalZeroInclusion

end LeftFibrationIsIsofibration

/-! ## Section 2: Closure properties, full subcomplex restrictions, and pulled-back markings -/

section ClosureAndPullbackMarkings

/-- Every equivalence edge in a quasicategory extends along `Δ[1] ↪ nerve EquivalenceInterval`. -/
lemma exists_equivIntervalMap_of_edgeIsEquivalence
    {Z : SSet.{u}} [SSet.Quasicategory Z] {x y : Z _⦋0⦌}
    (e : SSet.Edge x y) (he : EdgeIsEquivalence e) :
    ∃ γ : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Z,
      equivalenceIntervalInclusion.{u} ≫ γ = SSet.yonedaEquiv.symm e.edge := by
  let p := equivalenceIntervalRestrictionToEquivalenceEdges Z
  have hp : (monomorphisms SSet.{u}).rlp p :=
    intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers Z
      (hasAllSpecialLeftHornFillers_direct Z)
  let v0 : ((ihom (Δ[1] : SSet.{u})).obj Z) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Z)
      (MonoidalClosed.curry' (SSet.yonedaEquiv.symm e.edge))
  have hv0_mem : v0 ∈ (equivalenceEdgeInternalHom Z).obj (op ⦋0⦌) := by
    intro i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    have hmap : ((ihom (Δ[1] : SSet.{u})).obj Z).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v0 = v0 := by
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext j; fin_cases j; rfl
      simp [hid]
    rw [hmap]
    have hvm : internalHomVertexMap (Δ[1] : SSet.{u}) Z v0 = SSet.yonedaEquiv.symm e.edge := by
      unfold internalHomVertexMap v0
      rw [Equiv.symm_apply_apply]
      exact MonoidalClosed.uncurry'_curry' _
    rw [hvm, Equiv.apply_symm_apply]
    have hedge : SSet.Edge.mk' e.edge = SSet.Edge.castEndpoints e.src_eq e.tgt_eq e :=
      by ext; simp [SSet.Edge.castEndpoints_edge]
    rw [hedge]
    exact EdgeIsEquivalence.castEndpoints he e.src_eq e.tgt_eq
  let v : (Δ[0] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Z : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨v0, hv0_mem⟩
  let bot0 : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  let b0 : (bot0 : SSet.{u}) ⟶
      (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Z :=
    { app := fun U ↦ TypeCat.ofHom fun a ↦ False.elim a.property
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro a; exact False.elim a.property }
  let sq : CommSq b0 bot0.ι p v :=
    ⟨by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro a
      exact False.elim a.property⟩
  have : HasLiftingProperty bot0.ι p := hp _ inferInstance
  let w : (Δ[0] : SSet.{u}) ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Z :=
    sq.lift
  let γ : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Z :=
    internalHomVertexMap (CategoryTheory.nerve EquivalenceInterval.{u}) Z (SSet.yonedaEquiv w)
  refine ⟨γ, ?_⟩
  have hcomp : w ≫ internalHomPrecomp equivalenceIntervalInclusion.{u} Z =
      v ≫ (equivalenceEdgeInternalHom Z).ι := by
    rw [← equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion Z,
      ← Category.assoc, sq.fac_right]
  have h0 := congrArg SSet.yonedaEquiv hcomp
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h0
  have hvm1 : internalHomVertexMap (Δ[1] : SSet.{u}) Z
      ((internalHomPrecomp equivalenceIntervalInclusion.{u} Z).app (op ⦋0⦌) (SSet.yonedaEquiv w)) =
      equivalenceIntervalInclusion.{u} ≫ γ := by
    exact internalHomVertexMap_precomp equivalenceIntervalInclusion.{u} (SSet.yonedaEquiv w)
  have hvm2 : internalHomVertexMap (Δ[1] : SSet.{u}) Z
      ((equivalenceEdgeInternalHom Z).ι.app (op ⦋0⦌) ⟨v0, hv0_mem⟩) =
      SSet.yonedaEquiv.symm e.edge := by
    change internalHomVertexMap (Δ[1] : SSet.{u}) Z v0 = _
    unfold internalHomVertexMap v0
    rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' _
  rw [← hvm1, h0, hvm2]

/-- Any arbitrary product of quasicategories is a quasicategory. -/
lemma quasicategory_pi {J : Type*} (A : J → SSet.{u})
    [∀ j, SSet.Quasicategory (A j)] [HasProduct A] :
    SSet.Quasicategory (∏ᶜ A) where
  hornFilling' n i σ h0 hn := by
    have hcomp : ∀ j : J, ∃ τ : (Δ[n + 2] : SSet.{u}) ⟶ A j,
        σ ≫ Limits.Pi.π A j = (SSet.horn (n + 2) i).ι ≫ τ :=
      fun j ↦ (inferInstance : SSet.Quasicategory (A j)).hornFilling'
        (σ ≫ Limits.Pi.π A j) h0 hn
    choose τ hτ using hcomp
    refine ⟨Limits.Pi.lift τ, ?_⟩
    apply Limits.Pi.hom_ext; intro j
    rw [Category.assoc, Limits.limit.lift_π]
    dsimp only [Limits.Fan.mk_π_app]
    exact hτ j

/-- Arbitrary products of `QCatIsofibration`s are `QCatIsofibration`s. -/
theorem qcatIsofibration_piMap {J : Type*} {A B : J → SSet.{u}}
    [HasProduct A] [HasProduct B]
    (f : (j : J) → A j ⟶ B j) (hf : ∀ j, QCatIsofibration (f j)) :
    QCatIsofibration (Limits.Pi.map f) where
  innerFibration := by
    have : ∀ j, SSet.InnerFibration (f j) := fun j ↦ (hf j).innerFibration
    constructor
    intro K L i hi
    have (j : J) : HasLiftingProperty i (f j) :=
      (hf j).innerFibration.1 i hi
    infer_instance
  liftEquivInterval := by
    have (j : J) : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (f j) :=
      (hf j).liftEquivInterval
    infer_instance

private lemma uncurry_yonedaEquiv_symm_unitHomEquiv_curry'
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f))) =
      CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ f := by
  let e : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (CartesianMonoidalCategory.isTerminalTensorUnit)
  have he : SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom X).obj Y) (MonoidalClosed.curry' f)) =
      e.hom ≫ MonoidalClosed.curry' f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h1 : SSet.yonedaEquiv (e.hom ≫ MonoidalClosed.curry' f) =
        (MonoidalClosed.curry' f).app (op ⦋0⦌) (SSet.yonedaEquiv e.hom) :=
      SSet.yonedaEquiv_comp _ _
    rw [h1]
    rfl
  rw [he, MonoidalClosed.uncurry_natural_left]
  have hcur : MonoidalClosed.uncurry (MonoidalClosed.curry' f) = (ρ_ X).hom ≫ f := by
    unfold MonoidalClosed.curry'
    rw [MonoidalClosed.uncurry_curry]
  rw [hcur]
  have hfst : (X ◁ e.hom) ≫ (ρ_ X).hom = CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) := by
    ext U ⟨x, d⟩
    rfl
  rw [← Category.assoc, hfst]

/-- Helper: construct a `2`-isomorphism in `SSet.QCat` from a `nerve EquivalenceInterval`-homotopy
between two maps `f, g : X ⟶ Y`. -/
noncomputable def twoIsoOfEquivIntervalHomotopy
    {X Y : SSet.QCat.{u}} {f g : X ⟶ Y}
    (H : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom X.obj).obj Y.obj)
    (h0 : equivalenceIntervalZeroInclusion.{u} ≫ H =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom)))
    (h1 : equivalenceIntervalOneInclusion.{u} ≫ H =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom))) :
    letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
    f ≅ g := by
  letI : SSet.Quasicategory Y.obj := Y.property
  letI : SSet.Quasicategory ((ihom X.obj).obj Y.obj) := quasicategory_ihom
  let fwd := CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}
  have hfwd : EdgeIsEquivalence fwd := edgeIsEquivalence_nerve_of_isIso equivalenceIntervalForward.{u}
  have hsrc : H.app (op ⦋0⦌) (SSet.yonedaEquiv equivalenceIntervalZeroInclusion.{u}) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f.hom) := by
    have h := congrArg SSet.yonedaEquiv h0
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  have htgt : H.app (op ⦋0⦌) (SSet.yonedaEquiv equivalenceIntervalOneInclusion.{u}) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' g.hom) := by
    have h := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  let e := SSet.Edge.castEndpoints hsrc.symm htgt.symm (fwd.map H)
  have he : EdgeIsEquivalence e := EdgeIsEquivalence.castEndpoints (hfwd.map H) hsrc.symm htgt.symm
  exact twoIsoOfInternalHomEquivalenceEdge e he

/-- Arbitrary products of bicategorical equivalences in `SSet.QCat` are bicategorical
equivalences. -/
theorem isBicategoricalEquivalence_piMap {J : Type*} {A B : J → SSet.QCat.{u}}
    [HasProduct fun j ↦ (A j).obj] [HasProduct fun j ↦ (B j).obj]
    (f : (j : J) → A j ⟶ B j) (hf : ∀ j, IsBicategoricalEquivalence (f j)) :
    letI : ∀ j, SSet.Quasicategory (A j).obj := fun j ↦ (A j).property
    letI : ∀ j, SSet.Quasicategory (B j).obj := fun j ↦ (B j).property
    letI : SSet.Quasicategory (∏ᶜ fun j ↦ (A j).obj) := quasicategory_pi _
    letI : SSet.Quasicategory (∏ᶜ fun j ↦ (B j).obj) := quasicategory_pi _
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (Limits.Pi.map fun j ↦ (f j).hom) :
        (⟨∏ᶜ fun j ↦ (A j).obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨∏ᶜ fun j ↦ (B j).obj, inferInstance⟩) := by
  have : ∀ j, SSet.Quasicategory (A j).obj := fun j ↦ (A j).property
  have : ∀ j, SSet.Quasicategory (B j).obj := fun j ↦ (B j).property
  have : SSet.Quasicategory (∏ᶜ fun j ↦ (A j).obj) := quasicategory_pi _
  have : SSet.Quasicategory (∏ᶜ fun j ↦ (B j).obj) := quasicategory_pi _
  let (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  choose e he using hf
  let PA : SSet.QCat.{u} := ⟨∏ᶜ fun j ↦ (A j).obj, inferInstance⟩
  let PB : SSet.QCat.{u} := ⟨∏ᶜ fun j ↦ (B j).obj, inferInstance⟩
  let fHom : PA ⟶ PB := ObjectProperty.homMk (Limits.Pi.map fun j ↦ (e j).hom.hom)
  let fInv : PB ⟶ PA := ObjectProperty.homMk (Limits.Pi.map fun j ↦ (e j).inv.hom)
  let Jobj := CategoryTheory.nerve EquivalenceInterval.{u}
  have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u} =
      equivalenceIntervalZeroInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext
    · intro i _; rfl
    · intro i; fin_cases i; rfl
  have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ equivalenceIntervalInclusion.{u} =
      equivalenceIntervalOneInclusion.{u} := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext
    · intro i _; rfl
    · intro i; fin_cases i; rfl
  -- Helper to assemble a `J`-homotopy on a product from componentwise `2`-isos.
  have mkPiIso : ∀ {X : J → SSet.QCat.{u}} [HasProduct fun j ↦ (X j).obj]
      (g₁ g₂ : (j : J) → X j ⟶ X j)
      (_ : ∀ j, g₁ j ≅ g₂ j),
      letI : ∀ j, SSet.Quasicategory (X j).obj := fun j ↦ (X j).property
      letI : SSet.Quasicategory (∏ᶜ fun j ↦ (X j).obj) := quasicategory_pi _
      let PX : SSet.QCat.{u} := ⟨∏ᶜ fun j ↦ (X j).obj, inferInstance⟩
      (ObjectProperty.homMk (Limits.Pi.map fun j ↦ (g₁ j).hom) : PX ⟶ PX) ≅
        ObjectProperty.homMk (Limits.Pi.map fun j ↦ (g₂ j).hom) := by
    intro X _ g₁ g₂ α
    letI : ∀ j, SSet.Quasicategory (X j).obj := fun j ↦ (X j).property
    letI : SSet.Quasicategory (∏ᶜ fun j ↦ (X j).obj) := quasicategory_pi _
    let PX : SSet.QCat.{u} := ⟨∏ᶜ fun j ↦ (X j).obj, inferInstance⟩
    have hex : ∀ j, ∃ γ : Jobj ⟶ (ihom (X j).obj).obj (X j).obj,
        equivalenceIntervalInclusion.{u} ≫ γ =
          SSet.yonedaEquiv.symm (internalHomEdgeOfTwoIso (α j)).edge :=
      fun j ↦ exists_equivIntervalMap_of_edgeIsEquivalence
        (internalHomEdgeOfTwoIso (α j))
        (internalHomEdgeOfTwoIso_isEquivalence (α j))
    choose γ hγ using hex
    let H_uncurry : PX.obj ⊗ Jobj ⟶ PX.obj :=
      Limits.Pi.lift fun j ↦
        (Limits.Pi.π (fun j ↦ (X j).obj) j ▷ Jobj) ≫ MonoidalClosed.uncurry (γ j)
    let H : Jobj ⟶ (ihom PX.obj).obj PX.obj := MonoidalClosed.curry H_uncurry
    refine twoIsoOfEquivIntervalHomotopy H ?_ ?_
    · apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        uncurry_yonedaEquiv_symm_unitHomEquiv_curry']
      apply Limits.Pi.hom_ext; intro j
      have h0j : equivalenceIntervalZeroInclusion.{u} ≫ γ j =
          SSet.yonedaEquiv.symm
            (SSet.unitHomEquiv ((ihom (X j).obj).obj (X j).obj)
              (MonoidalClosed.curry' (g₁ j).hom)) := by
        have h := congrArg (SSet.stdSimplex.δ (1 : Fin 2) ≫ ·) (hγ j)
        rw [← Category.assoc, hδ1] at h; rw [h]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (internalHomEdgeOfTwoIso (α j)).src_eq
      have h0j_u := congrArg MonoidalClosed.uncurry h0j
      rw [MonoidalClosed.uncurry_natural_left,
        uncurry_yonedaEquiv_symm_unitHomEquiv_curry'] at h0j_u
      dsimp only [H_uncurry]
      rw [Category.assoc, Limits.limit.lift_π]
      dsimp only [Limits.Fan.mk_π_app]
      rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, h0j_u,
        ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      change (CartesianMonoidalCategory.fst PX.obj (Δ[0] : SSet.{u}) ≫
        Limits.Pi.π (fun k ↦ (X k).obj) j) ≫ (g₁ j).hom =
        (CartesianMonoidalCategory.fst PX.obj (Δ[0] : SSet.{u}) ≫
        Limits.Pi.map fun k ↦ (g₁ k).hom) ≫ Limits.Pi.π (fun k ↦ (X k).obj) j
      rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
    · apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        uncurry_yonedaEquiv_symm_unitHomEquiv_curry']
      apply Limits.Pi.hom_ext; intro j
      have h1j : equivalenceIntervalOneInclusion.{u} ≫ γ j =
          SSet.yonedaEquiv.symm
            (SSet.unitHomEquiv ((ihom (X j).obj).obj (X j).obj)
              (MonoidalClosed.curry' (g₂ j).hom)) := by
        have h := congrArg (SSet.stdSimplex.δ (0 : Fin 2) ≫ ·) (hγ j)
        rw [← Category.assoc, hδ0] at h; rw [h]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (internalHomEdgeOfTwoIso (α j)).tgt_eq
      have h1j_u := congrArg MonoidalClosed.uncurry h1j
      rw [MonoidalClosed.uncurry_natural_left,
        uncurry_yonedaEquiv_symm_unitHomEquiv_curry'] at h1j_u
      dsimp only [H_uncurry]
      rw [Category.assoc, Limits.limit.lift_π]
      dsimp only [Limits.Fan.mk_π_app]
      rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, h1j_u,
        ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      change (CartesianMonoidalCategory.fst PX.obj (Δ[0] : SSet.{u}) ≫
        Limits.Pi.π (fun k ↦ (X k).obj) j) ≫ (g₂ j).hom =
        (CartesianMonoidalCategory.fst PX.obj (Δ[0] : SSet.{u}) ≫
        Limits.Pi.map fun k ↦ (g₂ k).hom) ≫ Limits.Pi.π (fun k ↦ (X k).obj) j
      rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
  have hunit_eq₁ : (𝟙 PA : PA ⟶ PA) =
      ObjectProperty.homMk (Limits.Pi.map fun j ↦ (𝟙 (A j) : A j ⟶ A j).hom) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; apply Limits.Pi.hom_ext; intro j
    change 𝟙 _ ≫ Limits.Pi.π _ j = Limits.Pi.map _ ≫ Limits.Pi.π _ j
    simp
  have hunit_eq₂ : (fHom ≫ fInv : PA ⟶ PA) =
      ObjectProperty.homMk (Limits.Pi.map fun j ↦ ((e j).hom ≫ (e j).inv).hom) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; apply Limits.Pi.hom_ext; intro j
    change (Limits.Pi.map _ ≫ Limits.Pi.map _) ≫ Limits.Pi.π _ j = Limits.Pi.map _ ≫ Limits.Pi.π _ j
    simp
  have hcounit_eq₁ : (fInv ≫ fHom : PB ⟶ PB) =
      ObjectProperty.homMk (Limits.Pi.map fun j ↦ ((e j).inv ≫ (e j).hom).hom) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; apply Limits.Pi.hom_ext; intro j
    change (Limits.Pi.map _ ≫ Limits.Pi.map _) ≫ Limits.Pi.π _ j = Limits.Pi.map _ ≫ Limits.Pi.π _ j
    simp
  have hcounit_eq₂ : (𝟙 PB : PB ⟶ PB) =
      ObjectProperty.homMk (Limits.Pi.map fun j ↦ (𝟙 (B j) : B j ⟶ B j).hom) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; apply Limits.Pi.hom_ext; intro j
    change 𝟙 _ ≫ Limits.Pi.π _ j = Limits.Pi.map _ ≫ Limits.Pi.π _ j
    simp
  let uIso : (𝟙 PA : PA ⟶ PA) ≅ fHom ≫ fInv :=
    eqToIso hunit_eq₁ ≪≫ mkPiIso (fun j ↦ 𝟙 (A j)) (fun j ↦ (e j).hom ≫ (e j).inv)
      (fun j ↦ (e j).unit) ≪≫ eqToIso hunit_eq₂.symm
  let cIso : (fInv ≫ fHom : PB ⟶ PB) ≅ 𝟙 PB :=
    eqToIso hcounit_eq₁ ≪≫ mkPiIso (fun j ↦ (e j).inv ≫ (e j).hom) (fun j ↦ 𝟙 (B j))
      (fun j ↦ (e j).counit) ≪≫ eqToIso hcounit_eq₂.symm
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit uIso cIso, ?_⟩
  apply ObjectProperty.hom_ext SSet.Quasicategory; apply Limits.Pi.hom_ext; intro j
  change fHom.hom ≫ Limits.Pi.π (fun k ↦ (B k).obj) j =
    (Limits.Pi.map fun k ↦ (f k).hom) ≫ Limits.Pi.π (fun k ↦ (B k).obj) j
  simp [fHom, he j]

/-- Restricting a `QCatIsofibration` to full subcomplexes on matching vertex predicates
preserves `QCatIsofibration`. -/
theorem qcatIsofibration_fullSubcomplex_restriction
    {A B : SSet.{u}} {f : A ⟶ B} (hf : QCatIsofibration f)
    (P : A _⦋0⦌ → Prop) (P' : B _⦋0⦌ → Prop)
    (hP : ∀ x : A _⦋0⦌, P x ↔ P' (f.app (op ⦋0⦌) x)) :
    QCatIsofibration
      (SSet.Subcomplex.lift ((fullSubcomplexOnVertices A P).ι ≫ f) (by
        rintro U _ ⟨x, rfl⟩ i
        change P' (B.map (SimplexCategory.const ⦋0⦌ U.unop i).op (f.app U x.val))
        rw [← NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ U.unop i).op x.val]
        exact (hP _).mp (x.property i)) :
        (fullSubcomplexOnVertices A P : SSet.{u}) ⟶ (fullSubcomplexOnVertices B P' : SSet.{u})) := by
  let fP : (fullSubcomplexOnVertices A P : SSet.{u}) ⟶ (fullSubcomplexOnVertices B P' : SSet.{u}) :=
    SSet.Subcomplex.lift ((fullSubcomplexOnVertices A P).ι ≫ f) (by
      rintro U _ ⟨x, rfl⟩ i
      change P' (B.map (SimplexCategory.const ⦋0⦌ U.unop i).op (f.app U x.val))
      rw [← NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ U.unop i).op x.val]
      exact (hP _).mp (x.property i))
  have lift_of_hlp : ∀ {K L : SSet.{u}} (i : K ⟶ L) [HasLiftingProperty i f],
      HasLiftingProperty i fP := by
    intro K L i _
    constructor
    intro u v sq
    let sqA : CommSq (u ≫ (fullSubcomplexOnVertices A P).ι) i f
        (v ≫ (fullSubcomplexOnVertices B P').ι) :=
      ⟨by
        have hlift : fP ≫ (fullSubcomplexOnVertices B P').ι = (fullSubcomplexOnVertices A P).ι ≫ f :=
          SSet.Subcomplex.lift_ι _ _
        rw [Category.assoc, ← hlift, ← Category.assoc, sq.w, Category.assoc]⟩
    let wA : L ⟶ A := sqA.lift
    have hwA : ∀ (U : SimplexCategoryᵒᵖ) (x : L.obj U) (j : Fin (U.unop.len + 1)),
        P (A.map (SimplexCategory.const ⦋0⦌ U.unop j).op (wA.app U x)) := by
      intro U x j
      rw [hP, NatTrans.naturality_apply f]
      have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app sqA.fac_right U) x
      change f.app U (wA.app U x) = (v.app U x).val at hfac
      rw [hfac]
      exact (v.app U x).property j
    let w : L ⟶ (fullSubcomplexOnVertices A P : SSet.{u}) :=
      SSet.Subcomplex.lift wA (by rintro U _ ⟨x, rfl⟩ j; exact hwA U x j)
    refine ⟨⟨w, ?_, ?_⟩⟩
    · apply (cancel_mono (fullSubcomplexOnVertices A P).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]; exact sqA.fac_left
    · apply (cancel_mono (fullSubcomplexOnVertices B P').ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι]
      exact sqA.fac_right
  exact
    { innerFibration := ⟨fun K L i hi ↦ by
        have : HasLiftingProperty i f := hf.innerFibration.1 i hi
        exact lift_of_hlp i⟩
      liftEquivInterval := by
        have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} f := hf.liftEquivInterval
        exact lift_of_hlp equivalenceIntervalZeroInclusion.{u} }

/-- The pulled-back edge marking along a map `p : E ⟶ B`: an edge of `E` is marked iff its
image in `B` is marked in `W`. -/
def pullbackEdgeMarkingAlong {E B : SSet.{u}} (p : E ⟶ B) (W : EdgeMarking B) : EdgeMarking E where
  marked e := W.marked (p.app (op ⦋1⦌) e)
  id_marked x := by
    change W.marked (p.app (op ⦋1⦌) (E.map (SimplexCategory.σ (0 : Fin 1)).op x))
    rw [NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op x]
    exact W.id_marked (p.app (op ⦋0⦌) x)

/-- Pulling back a `W`-inverting map `u : X ⟶ L` (into a quasicategory `L`) along a
`LeftFibration p : E ⟶ L` yields a map `snd : E_X ⟶ E` inverting `pullbackEdgeMarkingAlong fst W`. -/
theorem invertsMarkedEdges_pullback_of_leftFibration
    {E_X X E L : SSet.{u}} [SSet.Quasicategory L]
    {fst : E_X ⟶ X} {snd : E_X ⟶ E} {u : X ⟶ L} {p : E ⟶ L}
    [LeftFibration p] (hpb : IsPullback fst snd u p)
    (W : EdgeMarking X) (hu : InvertsMarkedEdges W u) :
    InvertsMarkedEdges (pullbackEdgeMarkingAlong fst W) snd := by
  intro e he
  let ed := SSet.Edge.mk' e
  have h0 : u.app (op ⦋0⦌) (X.map (SimplexCategory.δ (1 : Fin 2)).op (fst.app (op ⦋1⦌) e)) =
      p.app (op ⦋0⦌) (snd.app (op ⦋0⦌) (E_X.map (SimplexCategory.δ (1 : Fin 2)).op e)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌))
      (E_X.map (SimplexCategory.δ (1 : Fin 2)).op e)
    change u.app (op ⦋0⦌) (fst.app (op ⦋0⦌) _) = p.app (op ⦋0⦌) (snd.app (op ⦋0⦌) _) at h
    rw [← h, NatTrans.naturality_apply fst (SimplexCategory.δ (1 : Fin 2)).op e]
  have h1 : u.app (op ⦋0⦌) (X.map (SimplexCategory.δ (0 : Fin 2)).op (fst.app (op ⦋1⦌) e)) =
      p.app (op ⦋0⦌) (snd.app (op ⦋0⦌) (E_X.map (SimplexCategory.δ (0 : Fin 2)).op e)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌))
      (E_X.map (SimplexCategory.δ (0 : Fin 2)).op e)
    change u.app (op ⦋0⦌) (fst.app (op ⦋0⦌) _) = p.app (op ⦋0⦌) (snd.app (op ⦋0⦌) _) at h
    rw [← h, NatTrans.naturality_apply fst (SimplexCategory.δ (0 : Fin 2)).op e]
  have hmap : SSet.Edge.castEndpoints h0 h1 ((ed.map snd).map p) =
      (SSet.Edge.mk' (fst.app (op ⦋1⦌) e)).map u := by
    have hw := hpb.w
    ext
    simp only [SSet.Edge.castEndpoints_edge]
    change p.app (op ⦋1⦌) (snd.app (op ⦋1⦌) e) = u.app (op ⦋1⦌) (fst.app (op ⦋1⦌) e)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋1⦌)) e).symm
  have hu_eq : EdgeIsEquivalence ((SSet.Edge.mk' (fst.app (op ⦋1⦌) e)).map u) :=
    hu (fst.app (op ⦋1⦌) e) he
  apply LeftFibration.edgeIsEquivalence_of_map p (ed.map snd)
  have hcast : EdgeIsEquivalence (SSet.Edge.castEndpoints h0 h1 ((ed.map snd).map p)) := by
    rw [hmap]; exact hu_eq
  have hback : SSet.Edge.castEndpoints h0.symm h1.symm
      (SSet.Edge.castEndpoints h0 h1 ((ed.map snd).map p)) = (ed.map snd).map p := by
    ext; simp [SSet.Edge.castEndpoints_edge]
  rw [← hback]
  exact EdgeIsEquivalence.castEndpoints hcast h0.symm h1.symm

end ClosureAndPullbackMarkings

/-! ## Section 3 (Part C1): Left-fibration pullback of `Δ[1] ↪ J` and equivalence-forcing pushouts -/

section SingleIntervalLeftFibration

/-- Left whiskering a left anodyne extension by any simplicial set yields a left anodyne
extension. -/
lemma leftAnodyneExtensions_whiskerLeft (A : SSet.{u}) {X Y : SSet.{u}} {j : X ⟶ Y}
    (hj : leftAnodyneExtensions j) :
    leftAnodyneExtensions (A ◁ j) := by
  let botA : A.Subcomplex := ⊥
  let z : (botA : SSet.{u}) ⊗ Y ⟶ A ⊗ X :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ False.elim p.1.property
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro p; exact False.elim p.1.property }
  have hpo : IsPushout (((curriedTensor SSet.{u}).map botA.ι).app X)
      (((curriedTensor SSet.{u}).obj (botA : SSet.{u})).map j) (𝟙 (A ⊗ X)) z := by
    refine ⟨⟨by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      exact False.elim p.1.property⟩, ⟨?_⟩⟩
    refine PushoutCocone.IsColimit.mk _ (fun s ↦ s.inl) (fun s ↦ by simp) (fun s ↦ by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      exact False.elim p.1.property) (fun s m hm _ ↦ by
      simpa using hm)
  let sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj botA.ι j :=
    { pt := A ⊗ X
      inl := 𝟙 (A ⊗ X)
      inr := z
      isPushout := hpo
      ι := A ◁ j
      inl_ι := by simp
      inr_ι := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
        exact False.elim p.1.property
    }
  exact leftAnodyneExtensions_pushoutObjObjι sq₁₂ hj

/-- Every edge of `nerve EquivalenceInterval` is an equivalence edge. -/
lemma edgeIsEquivalence_nerve_equivInterval
    {x y : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌}
    (e : SSet.Edge x y) :
    EdgeIsEquivalence e := by
  let a : EquivalenceInterval.{u} := x.obj 0
  let b : EquivalenceInterval.{u} := y.obj 0
  let f : a ⟶ b := PUnit.unit
  have : IsIso f := ⟨⟨PUnit.unit, rfl, rfl⟩⟩
  have h0 : x = CategoryTheory.nerveEquiv.symm a := by
    apply ComposableArrows.ext
    · intro i _; rfl
    · intro i; fin_cases i; rfl
  have h1 : y = CategoryTheory.nerveEquiv.symm b := by
    apply ComposableArrows.ext
    · intro i _; rfl
    · intro i; fin_cases i; rfl
  have he : e = SSet.Edge.castEndpoints h0 h1 (CategoryTheory.nerve.edgeMk f) := by
    ext
    apply ComposableArrows.ext
    · intro i _; rfl
    · intro i
      fin_cases i
      · simp only [SSet.Edge.castEndpoints_edge]
        exact congrArg (fun v : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌ ↦ v.obj 0) e.src_eq
      · simp only [SSet.Edge.castEndpoints_edge]
        exact congrArg (fun v : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌ ↦ v.obj 0) e.tgt_eq
  rw [he]
  exact EdgeIsEquivalence.castEndpoints (edgeIsEquivalence_nerve_of_isIso f) h0 h1

/-- The vertex inclusion `Δ[0] ↪ nerve EquivalenceInterval` is a bicategorical equivalence
in `SSet.QCat`. -/
theorem equivalenceIntervalZeroInclusion_isBicategoricalEquivalence :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk equivalenceIntervalZeroInclusion.{u} :
        (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩) := by
  let D0 : SSet.QCat.{u} := ⟨(Δ[0] : SSet.{u}), inferInstance⟩
  let JQ : SSet.QCat.{u} := ⟨CategoryTheory.nerve EquivalenceInterval.{u}, inferInstance⟩
  let (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
  let i0 : D0 ⟶ JQ := ObjectProperty.homMk equivalenceIntervalZeroInclusion.{u}
  let pi : JQ ⟶ D0 := ObjectProperty.homMk (SSet.stdSimplex.isTerminalObj₀.from JQ.obj)
  have hcomp0 : i0 ≫ pi = 𝟙 D0 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Build a `J`-homotopy from `pi ≫ i0` to `𝟙 JQ`.
  let H_uncurry : JQ.obj ⊗ JQ.obj ⟶ JQ.obj :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        { obj := fun k ↦
            match p.2.obj k with
            | .zero => .zero
            | .one => p.1.obj k
          map := fun _ ↦ PUnit.unit }
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply ComposableArrows.ext
        · intro k _; rfl
        · intro k; rfl }
  let H : JQ.obj ⟶ (ihom JQ.obj).obj JQ.obj := MonoidalClosed.curry H_uncurry
  have h0 : equivalenceIntervalZeroInclusion.{u} ≫ H =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom JQ.obj).obj JQ.obj) (MonoidalClosed.curry' (pi ≫ i0).hom)) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry']
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    apply ComposableArrows.ext
    · intro k _; rfl
    · intro k; rfl
  have h1 : equivalenceIntervalOneInclusion.{u} ≫ H =
      SSet.yonedaEquiv.symm
        (SSet.unitHomEquiv ((ihom JQ.obj).obj JQ.obj) (MonoidalClosed.curry' (𝟙 JQ : JQ ⟶ JQ).hom)) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry']
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    apply ComposableArrows.ext
    · intro k _; rfl
    · intro k; rfl
  let uIso : (𝟙 D0 : D0 ⟶ D0) ≅ i0 ≫ pi := eqToIso hcomp0.symm
  let cIso : (pi ≫ i0 : JQ ⟶ JQ) ≅ 𝟙 JQ := twoIsoOfEquivIntervalHomotopy H h0 h1
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit uIso cIso, rfl⟩

/-- The maximal edge marking on a simplicial set, in which every `1`-simplex is marked. -/
def allEdges (X : SSet.{u}) : EdgeMarking X where
  marked _ := True
  id_marked _ := trivial

/-- In the total space of a `LeftFibration` over `nerve EquivalenceInterval`, every edge is an
equivalence edge. -/
lemma edgeIsEquivalence_of_leftFibration_over_equivInterval
    {E : SSet.{u}} (q : E ⟶ CategoryTheory.nerve EquivalenceInterval.{u}) [LeftFibration q]
    {x y : E _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e :=
  LeftFibration.edgeIsEquivalence_of_map q e (edgeIsEquivalence_nerve_equivInterval (e.map q))

/-- Every map out of the total space of a `LeftFibration` over `nerve EquivalenceInterval`
inverts all edges (and hence its restriction along any map `j : E₁ ⟶ E` inverts all edges
of `E₁`). -/
lemma invertsMarkedEdges_allEdges_of_leftFibration_over_equivInterval
    {E₁ E Q : SSet.{u}} (q : E ⟶ CategoryTheory.nerve EquivalenceInterval.{u}) [LeftFibration q]
    (j : E₁ ⟶ E) (g : E ⟶ Q) :
    InvertsMarkedEdges (allEdges E₁) (j ≫ g) := by
  intro e _
  have he : EdgeIsEquivalence ((SSet.Edge.mk' e).map j) :=
    edgeIsEquivalence_of_leftFibration_over_equivInterval q _
  have hcomp : (SSet.Edge.mk' e).map (j ≫ g) = ((SSet.Edge.mk' e).map j).map g := by
    ext; rfl
  rw [hcomp]
  exact he.map g

/-- Canonical restriction map from `Fun(E_J, Q)` to `Fun_all(E_1, Q)` for a `LeftFibration`
`q : E_J ⟶ nerve EquivalenceInterval` pulled back along `Δ[1] ↪ nerve EquivalenceInterval`. -/
noncomputable def singleIntervalLeftFibrationComparison
    {E_1 E_J : SSet.{u}} (q : E_J ⟶ CategoryTheory.nerve EquivalenceInterval.{u})
    [LeftFibration q] (j₁ : E_1 ⟶ E_J) (Q : SSet.QCat.{u}) :
    (ihom E_J).obj Q.obj ⟶ (relativeInternalHom (allEdges E_1) Q.obj : SSet.{u}) :=
  SSet.Subcomplex.lift (internalHomPrecomp j₁ Q.obj) (by
    rintro U _ ⟨s, rfl⟩ i
    rw [← NatTrans.naturality_apply (internalHomPrecomp j₁ Q.obj)
      (SimplexCategory.const ⦋0⦌ U.unop i).op s]
    rw [internalHomVertexMap_precomp]
    exact invertsMarkedEdges_allEdges_of_leftFibration_over_equivInterval q j₁ _)

/-- For a `LeftFibration q : E_J ⟶ J` and its pullback `j₁ : E_1 ⟶ E_J` along
`Δ[1] ↪ J`, the comparison map `Fun(E_J, Q) ⟶ Fun_all(E_1, Q)` is a `QCatIsofibration`. -/
theorem singleInterval_leftFibration_comparison_qcatIsofibration
    {E_1 E_J : SSet.{u}} {q₁ : E_1 ⟶ (Δ[1] : SSet.{u})} {j₁ : E_1 ⟶ E_J}
    {q : E_J ⟶ CategoryTheory.nerve EquivalenceInterval.{u}} [LeftFibration q]
    (hpb1 : IsPullback q₁ j₁ equivalenceIntervalInclusion.{u} q)
    (Q : SSet.QCat.{u}) :
    QCatIsofibration (singleIntervalLeftFibrationComparison q j₁ Q) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : Mono equivalenceIntervalInclusion.{u} := by
    have : ∀ U, Mono (equivalenceIntervalInclusion.{u}.app U) := by
      intro U
      rw [CategoryTheory.mono_iff_injective]
      intro a b hab
      have h0 : ∀ k : Fin (U.unop.len + 1), a.down.toOrderHom k = b.down.toOrderHom k := by
        intro k
        have hk := congrArg (fun c : (CategoryTheory.nerve EquivalenceInterval.{u}).obj U ↦ c.obj k) hab
        change (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge.obj
            (a.down.toOrderHom k) =
          (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge.obj
            (b.down.toOrderHom k) at hk
        rcases Fin.eq_zero_or_eq_succ (a.down.toOrderHom k) with ha | ⟨a', ha⟩
        · rcases Fin.eq_zero_or_eq_succ (b.down.toOrderHom k) with hb | ⟨b', hb⟩
          · rw [ha, hb]
          · have hb1 : b.down.toOrderHom k = 1 := by rw [hb]; fin_cases b'; rfl
            rw [ha, hb1] at hk; cases hk
        · have ha1 : a.down.toOrderHom k = 1 := by rw [ha]; fin_cases a'; rfl
          rcases Fin.eq_zero_or_eq_succ (b.down.toOrderHom k) with hb | ⟨b', hb⟩
          · rw [ha1, hb] at hk; cases hk
          · have hb1 : b.down.toOrderHom k = 1 := by rw [hb]; fin_cases b'; rfl
            rw [ha1, hb1]
      exact ULift.ext (SimplexCategory.Hom.ext a.down b.down (OrderHom.ext _ _ (funext h0)))
    exact NatTrans.mono_of_mono_app equivalenceIntervalInclusion.{u}
  have : Mono j₁ := ⟨fun {Z} g₁ g₂ hg ↦
    hpb1.hom_ext
      ((cancel_mono equivalenceIntervalInclusion.{u}).1 (by
        rw [Category.assoc, Category.assoc, hpb1.w, ← Category.assoc, ← Category.assoc, hg]))
      hg⟩
  have hf : QCatIsofibration (internalHomPrecomp j₁ Q.obj) :=
    qcatIsofibration_functorQCatRestriction j₁ Q
  have lift_of_hlp : ∀ {K L : SSet.{u}} (i : K ⟶ L)
      [HasLiftingProperty i (internalHomPrecomp j₁ Q.obj)],
      HasLiftingProperty i (singleIntervalLeftFibrationComparison q j₁ Q) := by
    intro K L i _
    constructor
    intro u v sq
    have hlift : singleIntervalLeftFibrationComparison q j₁ Q ≫
        (relativeInternalHom (allEdges E_1) Q.obj).ι = internalHomPrecomp j₁ Q.obj :=
      SSet.Subcomplex.lift_ι _ _
    let sqA : CommSq u i (internalHomPrecomp j₁ Q.obj)
        (v ≫ (relativeInternalHom (allEdges E_1) Q.obj).ι) :=
      ⟨by rw [← hlift, ← Category.assoc, sq.w, Category.assoc]⟩
    refine ⟨⟨sqA.lift, sqA.fac_left, ?_⟩⟩
    apply (cancel_mono (relativeInternalHom (allEdges E_1) Q.obj).ι).1
    rw [Category.assoc, hlift]
    exact sqA.fac_right
  exact
    { innerFibration := ⟨fun K L i hi ↦ by
        have : HasLiftingProperty i (internalHomPrecomp j₁ Q.obj) := hf.innerFibration.1 i hi
        exact lift_of_hlp i⟩
      liftEquivInterval := by
        have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (internalHomPrecomp j₁ Q.obj) :=
          hf.liftEquivInterval
        exact lift_of_hlp equivalenceIntervalZeroInclusion.{u} }

/-- Canonical currying isomorphism `(ihom (A ⊗ B)).obj C ≅ (ihom B).obj ((ihom A).obj C)`
in `SSet`. -/
noncomputable def internalHomTensorIso (A B C : SSet.{u}) :
    (ihom (A ⊗ B)).obj C ≅ (ihom B).obj ((ihom A).obj C) where
  hom :=
    MonoidalClosed.curry
      (MonoidalClosed.curry
        ((α_ A B ((ihom (A ⊗ B)).obj C)).inv ≫ (ihom.ev (A ⊗ B)).app C))
  inv :=
    MonoidalClosed.curry
      ((α_ A B ((ihom B).obj ((ihom A).obj C))).hom ≫
        (A ◁ (ihom.ev B).app ((ihom A).obj C)) ≫ (ihom.ev A).app C)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : ((A ⊗ B) ◁ MonoidalClosed.curry
        (MonoidalClosed.curry ((α_ A B ((ihom (A ⊗ B)).obj C)).inv ≫ (ihom.ev (A ⊗ B)).app C))) ≫
        (α_ A B _).hom =
        (α_ A B _).hom ≫ (A ◁ (B ◁ MonoidalClosed.curry
          (MonoidalClosed.curry ((α_ A B ((ihom (A ⊗ B)).obj C)).inv ≫ (ihom.ev (A ⊗ B)).app C)))) :=
      associator_naturality_right A B _
    dsimp only [Functor.id_obj] at h1
    rw [h1, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.uncurry_eq]
    rw [← Category.assoc]
    have h1 : (A ◁ (B ◁ MonoidalClosed.curry
        ((α_ A B ((ihom B).obj ((ihom A).obj C))).hom ≫
          (A ◁ (ihom.ev B).app ((ihom A).obj C)) ≫ (ihom.ev A).app C))) ≫
        (α_ A B _).inv =
        (α_ A B _).inv ≫ ((A ⊗ B) ◁ MonoidalClosed.curry
          ((α_ A B ((ihom B).obj ((ihom A).obj C))).hom ≫
            (A ◁ (ihom.ev B).app ((ihom A).obj C)) ≫ (ihom.ev A).app C)) :=
      associator_inv_naturality_right A B _
    dsimp only [Functor.id_obj] at h1
    rw [h1, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      Iso.inv_hom_id_assoc]

/-- Naturality of `internalHomTensorIso` in the second factor `B`. -/
lemma internalHomTensorIso_natural_right {A B B' C : SSet.{u}} (f : B ⟶ B') :
    internalHomPrecomp (A ◁ f) C ≫ (internalHomTensorIso A B C).hom =
      (internalHomTensorIso A B' C).hom ≫ internalHomPrecomp f ((ihom A).obj C) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  have hpreL : MonoidalClosed.uncurry (internalHomPrecomp (A ◁ f) C) =
      ((A ◁ f) ▷ ((ihom (A ⊗ B')).obj C)) ≫ (ihom.ev (A ⊗ B')).app C :=
    MonoidalClosed.uncurry_pre (A ◁ f) C
  have hpreR : MonoidalClosed.uncurry (internalHomPrecomp f ((ihom A).obj C)) =
      (f ▷ ((ihom B').obj ((ihom A).obj C))) ≫ (ihom.ev B').app ((ihom A).obj C) :=
    MonoidalClosed.uncurry_pre f ((ihom A).obj C)
  dsimp only [internalHomTensorIso]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, hpreR]
  rw [← Category.assoc]
  have h1 : (A ◁ (B ◁ internalHomPrecomp (A ◁ f) C)) ≫ (α_ A B _).inv =
      (α_ A B _).inv ≫ ((A ⊗ B) ◁ internalHomPrecomp (A ◁ f) C) :=
    associator_inv_naturality_right A B _
  rw [h1, Category.assoc, ← MonoidalClosed.uncurry_eq, hpreL]
  rw [MonoidalClosed.uncurry_eq, ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hev : (A ◁ (B' ◁ (internalHomTensorIso A B' C).hom ≫ (ihom.ev B').app ((ihom A).obj C))) ≫
      (ihom.ev A).app C = (α_ A B' _).inv ≫ (ihom.ev (A ⊗ B')).app C := by
    have h2 : MonoidalClosed.uncurry (internalHomTensorIso A B' C).hom =
        MonoidalClosed.curry ((α_ A B' ((ihom (A ⊗ B')).obj C)).inv ≫ (ihom.ev (A ⊗ B')).app C) := by
      dsimp only [internalHomTensorIso]; exact MonoidalClosed.uncurry_curry _
    have h3 := congrArg MonoidalClosed.uncurry h2
    rw [MonoidalClosed.uncurry_curry] at h3
    simpa [MonoidalClosed.uncurry_eq] using h3
  change (α_ A B ((ihom (A ⊗ B')).obj C)).inv ≫ ((A ◁ f) ▷ ((ihom (A ⊗ B')).obj C)) ≫
      (ihom.ev (A ⊗ B')).app C =
    (A ◁ (f ▷ ((ihom (A ⊗ B')).obj C))) ≫
      (A ◁ (B' ◁ (internalHomTensorIso A B' C).hom ≫ (ihom.ev B').app ((ihom A).obj C))) ≫
      (ihom.ev A).app C
  rw [hev, ← Category.assoc, ← Category.assoc, associator_inv_naturality_middle]

/-- On a product `E_0 ⊗ J` where `E_0 ⟶ Δ[0]` is a `LeftFibration`, the restriction
`Fun(E_0 ⊗ J, Q) ⟶ Fun_all(E_0 ⊗ Δ[1], Q)` is a bicategorical equivalence. -/
theorem product_singleInterval_comparison_isBicategoricalEquivalence
    {E_0 : SSet.{u}} (q₀ : E_0 ⟶ (Δ[0] : SSet.{u})) [LeftFibration q₀]
    (Q : SSet.QCat.{u}) :
    have : SSet.InnerFibration q₀ := (qcatIsofibration_of_leftFibration q₀).innerFibration
    have : SSet.Quasicategory E_0 := SSet.quasicategory_of_innerFibration q₀
    have : SSet.Quasicategory Q.obj := Q.property
    have hpb_prod : IsPullback (CartesianMonoidalCategory.snd E_0 (CategoryTheory.nerve EquivalenceInterval.{u}))
        (CartesianMonoidalCategory.fst E_0 (CategoryTheory.nerve EquivalenceInterval.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from (CategoryTheory.nerve EquivalenceInterval.{u})) q₀ := by
      refine ⟨⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ⟨?_⟩⟩
      refine PullbackCone.IsLimit.mk _ (fun s ↦ CartesianMonoidalCategory.lift s.snd s.fst)
        (fun s ↦ by simp) (fun s ↦ by simp) (fun s m hm1 hm2 ↦ ?_)
      apply CartesianMonoidalCategory.hom_ext
      · simpa using hm2
      · simpa using hm1
    have : LeftFibration (CartesianMonoidalCategory.snd E_0 (CategoryTheory.nerve EquivalenceInterval.{u})) :=
      leftFibration_of_isPullback hpb_prod
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (singleIntervalLeftFibrationComparison
          (CartesianMonoidalCategory.snd E_0 (CategoryTheory.nerve EquivalenceInterval.{u}))
          (E_0 ◁ equivalenceIntervalInclusion.{u}) Q) :
        internalHomQCat (E_0 ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) Q.obj inferInstance ⟶
          relativeInternalHomQCat (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))))) := by
  have : SSet.InnerFibration q₀ := (qcatIsofibration_of_leftFibration q₀).innerFibration
  have : SSet.Quasicategory E_0 := SSet.quasicategory_of_innerFibration q₀
  have : SSet.Quasicategory Q.obj := Q.property
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  have hpb_prod : IsPullback (CartesianMonoidalCategory.snd E_0 J)
      (CartesianMonoidalCategory.fst E_0 J)
      (SSet.stdSimplex.isTerminalObj₀.from J) q₀ := by
    refine ⟨⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _ (fun s ↦ CartesianMonoidalCategory.lift s.snd s.fst)
      (fun s ↦ by simp) (fun s ↦ by simp) (fun s m hm1 hm2 ↦ ?_)
    apply CartesianMonoidalCategory.hom_ext
    · simpa using hm2
    · simpa using hm1
  have : LeftFibration (CartesianMonoidalCategory.snd E_0 J) := leftFibration_of_isPullback hpb_prod
  let Z := (ihom E_0).obj Q.obj
  have : SSet.Quasicategory Z := quasicategory_ihom
  -- Under `internalHomTensorIso E_0 Δ[1] Q.obj`, `allEdges (E_0 ⊗ Δ[1])`-inverting vertices
  -- match `equivalenceEdgeInternalHom Z`.
  have hiff : ∀ v : ((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj) _⦋0⦌,
      InvertsMarkedEdges (allEdges (E_0 ⊗ (Δ[1] : SSet.{u})))
        (internalHomVertexMap (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj v) ↔
      EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Z
          ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app (op ⦋0⦌) v)))) := by
    intro v
    let f : E_0 ⊗ (Δ[1] : SSet.{u}) ⟶ Q.obj :=
      internalHomVertexMap (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj v
    let v' : ((ihom (Δ[1] : SSet.{u})).obj Z) _⦋0⦌ :=
      (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app (op ⦋0⦌) v
    let eMap : (Δ[1] : SSet.{u}) ⟶ Z := internalHomVertexMap (Δ[1] : SSet.{u}) Z v'
    have huncurry_eMap : MonoidalClosed.uncurry eMap = f := by
      change MonoidalClosed.uncurry (internalHomVertexMap (Δ[1] : SSet.{u}) Z
        ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app (op ⦋0⦌) v)) =
        internalHomVertexMap (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj v
      unfold internalHomVertexMap
      have hv' : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Z)).symm
          ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app (op ⦋0⦌) v) =
          (SSet.unitHomEquiv ((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj)).symm v ≫
            (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom := by
        apply (SSet.unitHomEquiv _).injective
        rw [Equiv.apply_symm_apply]
        change ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app (op ⦋0⦌)) v =
          ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app (op ⦋0⦌))
            (SSet.unitHomEquiv ((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj)
              ((SSet.unitHomEquiv ((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj)).symm v))
        rw [Equiv.apply_symm_apply]
      rw [hv']
      unfold MonoidalClosed.uncurry'
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left]
      dsimp only [internalHomTensorIso]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      have hρ : (E_0 ◁ (ρ_ (Δ[1] : SSet.{u})).inv) ≫ (α_ E_0 (Δ[1] : SSet.{u}) (𝟙_ SSet.{u})).inv =
          (ρ_ (E_0 ⊗ (Δ[1] : SSet.{u}))).inv := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl
      have h1 : ((E_0 ◁ (ρ_ (Δ[1] : SSet.{u})).inv) ≫
          (E_0 ◁ ((Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv _).symm v))) ≫
          (α_ E_0 (Δ[1] : SSet.{u}) _).inv =
          (ρ_ (E_0 ⊗ (Δ[1] : SSet.{u}))).inv ≫
            ((E_0 ⊗ (Δ[1] : SSet.{u})) ◁ (SSet.unitHomEquiv _).symm v) := by
        rw [Category.assoc, associator_inv_naturality_right, ← Category.assoc, hρ]
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, ← MonoidalClosed.uncurry_eq]
    constructor
    · intro hf
      -- Use `internalHomEdge_isEquivalence_iff_pointwise`.
      let ed := SSet.Edge.mk' (SSet.yonedaEquiv eMap)
      let g0 : (⟨E_0, inferInstance⟩ : SSet.QCat.{u}) ⟶ Q :=
        ObjectProperty.homMk (internalHomVertexMap E_0 Q.obj (SimplicialObject.δ Z 1 (SSet.yonedaEquiv eMap)))
      let g1 : (⟨E_0, inferInstance⟩ : SSet.QCat.{u}) ⟶ Q :=
        ObjectProperty.homMk (internalHomVertexMap E_0 Q.obj (SimplicialObject.δ Z 0 (SSet.yonedaEquiv eMap)))
      have hsrc : SimplicialObject.δ Z 1 (SSet.yonedaEquiv eMap) =
          SSet.unitHomEquiv Z (MonoidalClosed.curry' g0.hom) := by
        change _ = SSet.unitHomEquiv Z (MonoidalClosed.curry' (internalHomVertexMap E_0 Q.obj _))
        unfold internalHomVertexMap
        rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
      have htgt : SimplicialObject.δ Z 0 (SSet.yonedaEquiv eMap) =
          SSet.unitHomEquiv Z (MonoidalClosed.curry' g1.hom) := by
        change _ = SSet.unitHomEquiv Z (MonoidalClosed.curry' (internalHomVertexMap E_0 Q.obj _))
        unfold internalHomVertexMap
        rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
      let ed' := SSet.Edge.castEndpoints hsrc.symm htgt.symm ed
      have hed' : EdgeIsEquivalence ed' := by
        rw [internalHomEdge_isEquivalence_iff_pointwise (K := ⟨E_0, inferInstance⟩) (Q := Q) ed']
        intro x
        -- The edge `internalHomEdgeApp ed' x` has underlying 1-simplex
        -- `f.app (op ⦋1⦌) (E_0.map (σ 0).op x, 𝟙 ⦋1⦌)`.
        let e_prod : (E_0 ⊗ (Δ[1] : SSet.{u})) _⦋1⦌ :=
          (E_0.map (SimplexCategory.σ (0 : Fin 1)).op x, ULift.up (𝟙 ⦋1⦌))
        have hfe : EdgeIsEquivalence ((SSet.Edge.mk' e_prod).map f) := hf e_prod trivial
        have heq_edge : (internalHomEdgeApp ed' x).edge = ((SSet.Edge.mk' e_prod).map f).edge := by
          have h1 : (internalHomEdgeApp ed' x).edge =
              (internalHomEvaluationAtVertex E_0 Q.obj x).app (op ⦋1⦌)
                (SSet.yonedaEquiv eMap) := by
            dsimp only [internalHomEdgeApp, ed', ed]
            rw [SSet.Edge.castEndpoints_edge]
            change (internalHomEvaluationAtVertex E_0 Q.obj x).app (op ⦋1⦌)
              (SSet.Edge.castEndpoints _ _ (SSet.Edge.mk' (SSet.yonedaEquiv eMap))).edge = _
            rw [SSet.Edge.castEndpoints_edge]
            rfl
          rw [h1]
          have hev_map : (SSet.yonedaEquiv.symm (SSet.yonedaEquiv eMap)) ≫
              internalHomEvaluationAtVertex E_0 Q.obj x =
              SSet.yonedaEquiv.symm e_prod ≫ f := by
            rw [Equiv.symm_apply_apply, ← huncurry_eMap]
            unfold internalHomEvaluationAtVertex
            rw [MonoidalClosed.uncurry_eq]
            simp only [← Category.assoc]
            congr 1
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply]
            apply Prod.ext
            · change (E_0.unitHomEquiv.symm x).app (op ⦋1⦌) PUnit.unit =
                E_0.map (SimplexCategory.σ (0 : Fin 1)).op x
              have hnat := NatTrans.naturality_apply (E_0.unitHomEquiv.symm x)
                (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
              exact hnat.trans (by
                change E_0.map (SimplexCategory.σ (0 : Fin 1)).op
                  (SSet.unitHomEquiv E_0 (E_0.unitHomEquiv.symm x)) = _
                rw [Equiv.apply_symm_apply])
            · rfl
          have h2 := congrArg SSet.yonedaEquiv hev_map
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply] at h2
          exact h2
        have hsrc_eq : (internalHomEdgeApp ed' x).src_eq = (internalHomEdgeApp ed' x).src_eq := rfl
        have hs : mapVertex g0 x =
            f.app (op ⦋0⦌) ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 1 e_prod) := by
          rw [← (internalHomEdgeApp ed' x).src_eq, heq_edge]
          exact ((SSet.Edge.mk' e_prod).map f).src_eq
        have ht : mapVertex g1 x =
            f.app (op ⦋0⦌) ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 0 e_prod) := by
          rw [← (internalHomEdgeApp ed' x).tgt_eq, heq_edge]
          exact ((SSet.Edge.mk' e_prod).map f).tgt_eq
        have hcast : internalHomEdgeApp ed' x =
            SSet.Edge.castEndpoints hs ht ((SSet.Edge.mk' e_prod).map f) := by
          ext; simp [SSet.Edge.castEndpoints_edge, heq_edge]
        rw [hcast]
        exact EdgeIsEquivalence.castEndpoints hfe hs ht
      have hback : ed = SSet.Edge.castEndpoints hsrc htgt ed' := by
        ext; simp [SSet.Edge.castEndpoints_edge, ed']
      change EdgeIsEquivalence ed
      rw [hback]
      exact EdgeIsEquivalence.castEndpoints hed' hsrc htgt
    · intro he
      obtain ⟨γ, hγ⟩ := exists_equivIntervalMap_of_edgeIsEquivalence _ he
      have hγ_eq : equivalenceIntervalInclusion.{u} ≫ γ = eMap := by
        rw [hγ]
        exact Equiv.symm_apply_apply SSet.yonedaEquiv eMap
      have hf_eq : (E_0 ◁ equivalenceIntervalInclusion.{u}) ≫ MonoidalClosed.uncurry γ = f := by
        rw [← MonoidalClosed.uncurry_natural_left, hγ_eq, huncurry_eMap]
      change InvertsMarkedEdges (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) f
      rw [← hf_eq]
      exact invertsMarkedEdges_allEdges_of_leftFibration_over_equivInterval
        (CartesianMonoidalCategory.snd E_0 J) (E_0 ◁ equivalenceIntervalInclusion.{u})
        (MonoidalClosed.uncurry γ)
  -- Package the currying iso on the relative subcomplex and apply 2-out-of-3 / conjugation.
  let isoTop : (ihom (E_0 ⊗ J)).obj Q.obj ≅ (ihom J).obj Z := internalHomTensorIso E_0 J Q.obj
  let isoBot : (relativeInternalHom (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj : SSet.{u}) ≅
      (equivalenceEdgeInternalHom Z : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift
        ((relativeInternalHom (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj).ι ≫
          (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom) (by
          rintro U _ ⟨s, rfl⟩ i
          change EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Z
            (((ihom (Δ[1] : SSet.{u})).obj Z).map (SimplexCategory.const ⦋0⦌ U.unop i).op
              ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app U s.val)))))
          rw [← NatTrans.naturality_apply (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom]
          exact (hiff _).mp (s.property i))
      inv := SSet.Subcomplex.lift
        ((equivalenceEdgeInternalHom Z).ι ≫
          (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).inv) (by
          rintro U _ ⟨s, rfl⟩ i
          change InvertsMarkedEdges (allEdges (E_0 ⊗ (Δ[1] : SSet.{u})))
            (internalHomVertexMap (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj
              (((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
                ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).inv.app U s.val)))
          rw [← NatTrans.naturality_apply (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).inv]
          rw [hiff]
          have hinv : (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).hom.app (op ⦋0⦌)
              ((internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).inv.app (op ⦋0⦌)
                (((ihom (Δ[1] : SSet.{u})).obj Z).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val)) =
              ((ihom (Δ[1] : SSet.{u})).obj Z).map (SimplexCategory.const ⦋0⦌ U.unop i).op s.val := by
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (internalHomTensorIso E_0 (Δ[1] : SSet.{u}) Q.obj).inv_hom_id (op ⦋0⦌)) _
          rw [hinv]
          exact s.property i)
      hom_inv_id := by
        apply (cancel_mono (relativeInternalHom (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (equivalenceEdgeInternalHom Z).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  have hsq : singleIntervalLeftFibrationComparison (CartesianMonoidalCategory.snd E_0 J)
        (E_0 ◁ equivalenceIntervalInclusion.{u}) Q ≫ isoBot.hom =
      isoTop.hom ≫ equivalenceIntervalRestrictionToEquivalenceEdges Z := by
    apply (cancel_mono (equivalenceEdgeInternalHom Z).ι).1
    have hlift1 : singleIntervalLeftFibrationComparison (CartesianMonoidalCategory.snd E_0 J)
        (E_0 ◁ equivalenceIntervalInclusion.{u}) Q ≫
        (relativeInternalHom (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj).ι =
        internalHomPrecomp (E_0 ◁ equivalenceIntervalInclusion.{u}) Q.obj :=
      SSet.Subcomplex.lift_ι _ _
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, hlift1,
      Category.assoc, equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion]
    exact internalHomTensorIso_natural_right equivalenceIntervalInclusion.{u}
  have hrlp : (monomorphisms SSet.{u}).rlp (equivalenceIntervalRestrictionToEquivalenceEdges Z) :=
    intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers Z
      (hasAllSpecialLeftHornFillers_direct Z)
  have hrlp_comp : (monomorphisms SSet.{u}).rlp
      (singleIntervalLeftFibrationComparison (CartesianMonoidalCategory.snd E_0 J)
        (E_0 ◁ equivalenceIntervalInclusion.{u}) Q) := by
    have heq : singleIntervalLeftFibrationComparison (CartesianMonoidalCategory.snd E_0 J)
        (E_0 ◁ equivalenceIntervalInclusion.{u}) Q =
        isoTop.hom ≫ equivalenceIntervalRestrictionToEquivalenceEdges Z ≫ isoBot.inv := by
      rw [← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq]
    intro K L i hi
    have : HasLiftingProperty i (equivalenceIntervalRestrictionToEquivalenceEdges Z) := hrlp i hi
    constructor
    intro u v sq
    let sq' : CommSq (u ≫ isoTop.hom) i (equivalenceIntervalRestrictionToEquivalenceEdges Z)
        (v ≫ isoBot.hom) :=
      ⟨by
        have hw := congrArg (· ≫ isoBot.hom) sq.w
        simpa [Category.assoc] using hw⟩
    refine ⟨⟨sq'.lift ≫ isoTop.inv, ?_, ?_⟩⟩
    · rw [← Category.assoc, sq'.fac_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, sq'.fac_right,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact monoRLP_isBicategoricalEquivalence
    (ObjectProperty.homMk
      (singleIntervalLeftFibrationComparison (CartesianMonoidalCategory.snd E_0 J)
        (E_0 ◁ equivalenceIntervalInclusion.{u}) Q) :
      internalHomQCat (E_0 ⊗ J) Q.obj inferInstance ⟶
        relativeInternalHomQCat (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory (allEdges (E_0 ⊗ (Δ[1] : SSet.{u})))))
    hrlp_comp

/-- For any `LeftFibration q : E_J ⟶ nerve EquivalenceInterval` and its pullback
`j₁ : E_1 ⟶ E_J` along `Δ[1] ↪ nerve EquivalenceInterval`, the comparison map
`Fun(E_J, Q) ⟶ Fun_all(E_1, Q)` is a bicategorical equivalence. -/
private lemma stdSimplex_quasicategory (d : ℕ) : SSet.Quasicategory (Δ[d] : SSet.{u}) := by
  apply SSet.quasicategory_of_filler
  intro n i σ h0 hn
  have h0ne : i ≠ 0 := ne_of_gt h0
  have hnne : i ≠ Fin.last (n + 2) := ne_of_lt hn
  have hmem_pt : ∀ a : Fin (n + 3),
      SSet.stdSimplex.const (n + 2) a (op ⦋0⦌) ∈ (SSet.horn.{u} (n + 2) i).obj (op ⦋0⦌) := by
    intro a
    rw [SSet.mem_horn_iff_notMem_range]
    by_cases ha : a = 0
    · refine ⟨Fin.last (n + 2), hnne.symm, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : a = Fin.last (n + 2) := by simpa [SSet.stdSimplex.const] using hx
      rw [ha] at hx'
      have : (0 : ℕ) = n + 2 := congrArg Fin.val hx'
      omega
    · refine ⟨0, h0ne.symm, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : a = 0 := by simpa [SSet.stdSimplex.const] using hx
      exact ha hx'
  let v : Fin (n + 3) → Fin (d + 1) := fun a ↦
    (SSet.stdSimplex.objEquiv
      (σ.app (op ⦋0⦌) ⟨SSet.stdSimplex.const (n + 2) a (op ⦋0⦌), hmem_pt a⟩)).toOrderHom 0
  have hpair : ∀ (a b : Fin (n + 3)), a ≤ b →
      (∃ j : Fin (n + 3), j ≠ i ∧ j ≠ a ∧ j ≠ b) → v a ≤ v b := by
    intro a b hab ⟨j, hji, hja, hjb⟩
    let e : (Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
      SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨![a, b], by
          intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all⟩)
    have he : e ∈ (SSet.horn.{u} (n + 2) i).obj (op ⦋1⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j, hji, ?_⟩
      rintro ⟨x, hx⟩
      have hx' : (![a, b] : Fin 2 → Fin (n + 3)) x = j := by
        exact hx
      fin_cases x
      · exact hja hx'.symm
      · exact hjb hx'.symm
    let ye := (SSet.stdSimplex.objEquiv (σ.app (op ⦋1⦌) ⟨e, he⟩)).toOrderHom
    have h0_eq : ye 0 = v a := by
      have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        (⟨e, he⟩ : (SSet.horn.{u} (n + 2) i : SSet.{u}) _⦋1⦌)
      have hsub : ((SSet.horn.{u} (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ⟨e, he⟩ = ⟨SSet.stdSimplex.const (n + 2) a (op ⦋0⦌), hmem_pt a⟩ := by
        apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
        ext k; fin_cases k; rfl
      rw [hsub] at hnat
      have h2 := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) hnat
      exact h2.symm
    have h1_eq : ye 1 = v b := by
      have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        (⟨e, he⟩ : (SSet.horn.{u} (n + 2) i : SSet.{u}) _⦋1⦌)
      have hsub : ((SSet.horn.{u} (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          ⟨e, he⟩ = ⟨SSet.stdSimplex.const (n + 2) b (op ⦋0⦌), hmem_pt b⟩ := by
        apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
        ext k; fin_cases k; rfl
      rw [hsub] at hnat
      have h2 := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) hnat
      exact h2.symm
    rw [← h0_eq, ← h1_eq]
    exact ye.monotone (by decide : (0 : Fin 2) ≤ 1)
  have hv_mono : Monotone v := by
    intro a b hab
    by_cases h0a : a ≠ 0 ∧ b ≠ 0
    · exact hpair a b hab ⟨0, h0ne.symm, h0a.1.symm, h0a.2.symm⟩
    · by_cases hnb : a ≠ Fin.last (n + 2) ∧ b ≠ Fin.last (n + 2)
      · exact hpair a b hab ⟨Fin.last (n + 2), hnne.symm, hnb.1.symm, hnb.2.symm⟩
      · have ha0 : a = 0 := by
          by_contra h
          have hb0 : b = 0 := by tauto
          subst hb0; exact h (Fin.le_zero_iff.mp hab)
        have hbn : b = Fin.last (n + 2) := by
          by_contra h
          have han : a = Fin.last (n + 2) := by tauto
          rw [ha0] at han
          have : (0 : ℕ) = n + 2 := congrArg Fin.val han
          omega
        subst ha0; subst hbn
        have h1 : v 0 ≤ v i :=
          hpair 0 i (Fin.zero_le i)
            ⟨Fin.last (n + 2), hnne.symm, by intro h; have := congrArg Fin.val h; omega, hnne.symm⟩
        have h2 : v i ≤ v (Fin.last (n + 2)) :=
          hpair i (Fin.last (n + 2)) (Fin.le_last i)
            ⟨0, h0ne.symm, h0ne.symm, by intro h; have := congrArg Fin.val h; omega⟩
        exact le_trans h1 h2
  refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨v, hv_mono⟩), ?_⟩
  intro j hj
  apply SSet.stdSimplex.objEquiv.injective
  ext k
  let a : Fin (n + 3) := j.succAbove k
  have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op
    (SSet.horn.face i j hj)
  have hpt : ((SSet.horn.{u} (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op)
      (SSet.horn.face i j hj) = ⟨SSet.stdSimplex.const (n + 2) a (op ⦋0⦌), hmem_pt a⟩ := by
    apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
    ext z; fin_cases z; exact Fin.val_eq_of_eq (by rfl)
  have h2 := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) (hpt ▸ hnat)
  exact congrArg Fin.val h2

private lemma isBicategoricalEquivalence_of_iso {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let (A B : SSet.QCat.{u}) : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

theorem singleInterval_leftFibration_comparison_isBicategoricalEquivalence
    {E_1 E_J : SSet.{u}} {q₁ : E_1 ⟶ (Δ[1] : SSet.{u})} {j₁ : E_1 ⟶ E_J}
    {q : E_J ⟶ CategoryTheory.nerve EquivalenceInterval.{u}} [LeftFibration q]
    (hpb1 : IsPullback q₁ j₁ equivalenceIntervalInclusion.{u} q)
    (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (singleIntervalLeftFibrationComparison q j₁ Q) :
        internalHomQCat E_J Q.obj inferInstance ⟶
          relativeInternalHomQCat (allEdges E_1) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory (allEdges E_1))) := by
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := stdSimplex_quasicategory 1
  have : SSet.Quasicategory Q.obj := Q.property
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  have hq_iso : QCatIsofibration q := qcatIsofibration_of_leftFibration q
  have : SSet.InnerFibration q := hq_iso.innerFibration
  have : SSet.Quasicategory E_J := SSet.quasicategory_of_innerFibration q
  have : LeftFibration q₁ := leftFibration_of_isPullback hpb1
  have : SSet.InnerFibration q₁ := (qcatIsofibration_of_leftFibration q₁).innerFibration
  have : SSet.Quasicategory E_1 := SSet.quasicategory_of_innerFibration q₁
  -- Pull back `q` to the fiber `E_0` over `0 ∈ J`.
  let E_0 := pullback equivalenceIntervalZeroInclusion.{u} q
  let q₀ : E_0 ⟶ (Δ[0] : SSet.{u}) := pullback.fst equivalenceIntervalZeroInclusion.{u} q
  let j₀ : E_0 ⟶ E_J := pullback.snd equivalenceIntervalZeroInclusion.{u} q
  have hpb0 : IsPullback q₀ j₀ equivalenceIntervalZeroInclusion.{u} q :=
    IsPullback.of_hasPullback equivalenceIntervalZeroInclusion.{u} q
  have : LeftFibration q₀ := leftFibration_of_isPullback hpb0
  have : SSet.InnerFibration q₀ := (qcatIsofibration_of_leftFibration q₀).innerFibration
  have : SSet.Quasicategory E_0 := SSet.quasicategory_of_innerFibration q₀
  -- Product pullback squares for `E_0 ⊗ Δ[0]`, `E_0 ⊗ Δ[1]`, `E_0 ⊗ J`.
  have hpb_prodJ : IsPullback (CartesianMonoidalCategory.snd E_0 J)
      (CartesianMonoidalCategory.fst E_0 J) (SSet.stdSimplex.isTerminalObj₀.from J) q₀ := by
    refine ⟨⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _ (fun s ↦ CartesianMonoidalCategory.lift s.snd s.fst)
      (fun s ↦ by simp) (fun s ↦ by simp) (fun s m hm1 hm2 ↦ ?_)
    apply CartesianMonoidalCategory.hom_ext
    · simpa using hm2
    · simpa using hm1
  have : LeftFibration (CartesianMonoidalCategory.snd E_0 J) :=
    leftFibration_of_isPullback hpb_prodJ
  have hsndJ_iso : QCatIsofibration (CartesianMonoidalCategory.snd E_0 J) :=
    qcatIsofibration_of_leftFibration (CartesianMonoidalCategory.snd E_0 J)
  have : SSet.InnerFibration (CartesianMonoidalCategory.snd E_0 J) := hsndJ_iso.innerFibration
  have : SSet.Quasicategory (E_0 ⊗ J) :=
    SSet.quasicategory_of_innerFibration (CartesianMonoidalCategory.snd E_0 J)
  have hpb_prod0 : IsPullback (CartesianMonoidalCategory.snd E_0 (Δ[0] : SSet.{u}))
      (E_0 ◁ equivalenceIntervalZeroInclusion.{u})
      equivalenceIntervalZeroInclusion.{u} (CartesianMonoidalCategory.snd E_0 J) := by
    refine ⟨⟨by rw [CartesianMonoidalCategory.whiskerLeft_snd]⟩, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _
      (fun s ↦ CartesianMonoidalCategory.lift (s.snd ≫ CartesianMonoidalCategory.fst E_0 J) s.fst)
      (fun s ↦ by simp) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [J]; simp
      · dsimp only [J]; simp [s.condition]; rfl
    · apply CartesianMonoidalCategory.hom_ext
      · have h := congrArg (· ≫ CartesianMonoidalCategory.fst E_0 J) hm2
        rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] at h
        simpa using h
      · simpa using hm1
  have : LeftFibration (CartesianMonoidalCategory.snd E_0 (Δ[0] : SSet.{u})) :=
    leftFibration_of_isPullback hpb_prod0
  have : SSet.InnerFibration (CartesianMonoidalCategory.snd E_0 (Δ[0] : SSet.{u})) :=
    (qcatIsofibration_of_leftFibration _).innerFibration
  have : SSet.Quasicategory (E_0 ⊗ (Δ[0] : SSet.{u})) :=
    SSet.quasicategory_of_innerFibration (CartesianMonoidalCategory.snd E_0 (Δ[0] : SSet.{u}))
  have hpb_prod1 : IsPullback (CartesianMonoidalCategory.snd E_0 (Δ[1] : SSet.{u}))
      (E_0 ◁ equivalenceIntervalInclusion.{u})
      equivalenceIntervalInclusion.{u} (CartesianMonoidalCategory.snd E_0 J) := by
    refine ⟨⟨by rw [CartesianMonoidalCategory.whiskerLeft_snd]⟩, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk _
      (fun s ↦ CartesianMonoidalCategory.lift (s.snd ≫ CartesianMonoidalCategory.fst E_0 J) s.fst)
      (fun s ↦ by simp) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [J]; simp
      · dsimp only [J]; simp [s.condition]; rfl
    · apply CartesianMonoidalCategory.hom_ext
      · have h := congrArg (· ≫ CartesianMonoidalCategory.fst E_0 J) hm2
        rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] at h
        simpa using h
      · simpa using hm1
  have : LeftFibration (CartesianMonoidalCategory.snd E_0 (Δ[1] : SSet.{u})) :=
    leftFibration_of_isPullback hpb_prod1
  have : SSet.InnerFibration (CartesianMonoidalCategory.snd E_0 (Δ[1] : SSet.{u})) :=
    (qcatIsofibration_of_leftFibration _).innerFibration
  have : SSet.Quasicategory (E_0 ⊗ (Δ[1] : SSet.{u})) :=
    SSet.quasicategory_of_innerFibration (CartesianMonoidalCategory.snd E_0 (Δ[1] : SSet.{u}))
  -- Trivialize `q : E_J ⟶ J` by lifting the left-anodyne map `E_0 ◁ i₀`.
  have hLA : leftAnodyneExtensions (E_0 ◁ equivalenceIntervalZeroInclusion.{u}) :=
    leftAnodyneExtensions_whiskerLeft E_0 leftAnodyneExtensions_equivalenceIntervalZeroInclusion
  have : HasLiftingProperty (E_0 ◁ equivalenceIntervalZeroInclusion.{u}) q :=
    leftAnodyneExtensions_hasLiftingProperty hLA
  have hsq : CommSq (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u}) ≫ j₀)
      (E_0 ◁ equivalenceIntervalZeroInclusion.{u}) q (CartesianMonoidalCategory.snd E_0 J) := by
    constructor
    rw [Category.assoc, ← hpb0.w, ← Category.assoc]
    have hterm : CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u}) ≫ q₀ =
        CartesianMonoidalCategory.snd E_0 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm]
    exact (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm
  let Φ : E_0 ⊗ J ⟶ E_J := hsq.lift
  have hΦ_0 : (E_0 ◁ equivalenceIntervalZeroInclusion.{u}) ≫ Φ =
      CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u}) ≫ j₀ := hsq.fac_left
  have hΦ_q : Φ ≫ q = CartesianMonoidalCategory.snd E_0 J := hsq.fac_right
  -- Both `j₀` and `E_0 ◁ i₀` are bicategorical equivalences (pullbacks of `i₀` along isofibrations).
  have hi0_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk equivalenceIntervalZeroInclusion.{u} :
        (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨J, inferInstance⟩) :=
    equivalenceIntervalZeroInclusion_isBicategoricalEquivalence
  have hpb_idJ : IsPullback q (𝟙 E_J) (𝟙 J) q :=
    IsPullback.of_vert_isIso (CommSq.mk (by dsimp only [J]; simp))
  have hj0_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk j₀ : (⟨E_0, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_J, inferInstance⟩) := by
    have h1 := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpb0 hpb_idJ hq_iso equivalenceIntervalZeroInclusion.{u} (Category.comp_id _) hi0_eq
    have hlift : hpb_idJ.lift (q₀ ≫ equivalenceIntervalZeroInclusion.{u}) j₀
        (by rw [Category.assoc, Category.comp_id, hpb0.w]) = j₀ := by
      apply hpb_idJ.hom_ext
      · rw [hpb_idJ.lift_fst, hpb0.w]
      · rw [hpb_idJ.lift_snd, Category.comp_id]
    have heq : (ObjectProperty.homMk
        (hpb_idJ.lift (q₀ ≫ equivalenceIntervalZeroInclusion.{u}) j₀
          (by rw [Category.assoc, Category.comp_id, hpb0.w])) :
        (⟨E_0, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_J, inferInstance⟩) =
      ObjectProperty.homMk j₀ := by
      apply ObjectProperty.hom_ext SSet.Quasicategory; exact hlift
    exact Eq.mp (congrArg IsBicategoricalEquivalence heq) h1
  have hpb_idProdJ : IsPullback (CartesianMonoidalCategory.snd E_0 J) (𝟙 (E_0 ⊗ J)) (𝟙 J)
      (CartesianMonoidalCategory.snd E_0 J) :=
    IsPullback.of_vert_isIso (CommSq.mk (by simp))
  have hwhisker0_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk
          ((E_0 ◁ equivalenceIntervalZeroInclusion.{u}) : E_0 ⊗ (Δ[0] : SSet.{u}) ⟶ E_0 ⊗ J) :
        (⟨E_0 ⊗ (Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_0 ⊗ J, inferInstance⟩) := by
    have h1 := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpb_prod0 hpb_idProdJ hsndJ_iso equivalenceIntervalZeroInclusion.{u} (Category.comp_id _) hi0_eq
    have hlift : hpb_idProdJ.lift
        (CartesianMonoidalCategory.snd E_0 (Δ[0] : SSet.{u}) ≫ equivalenceIntervalZeroInclusion.{u})
        (E_0 ◁ equivalenceIntervalZeroInclusion.{u})
        (by rw [Category.assoc, Category.comp_id, hpb_prod0.w]) =
        E_0 ◁ equivalenceIntervalZeroInclusion.{u} := by
      apply hpb_idProdJ.hom_ext
      · rw [hpb_idProdJ.lift_fst, hpb_prod0.w]
      · rw [hpb_idProdJ.lift_snd, Category.comp_id]
    have heq : (ObjectProperty.homMk
        (hpb_idProdJ.lift
          (CartesianMonoidalCategory.snd E_0 (Δ[0] : SSet.{u}) ≫ equivalenceIntervalZeroInclusion.{u})
          (E_0 ◁ equivalenceIntervalZeroInclusion.{u})
          (by rw [Category.assoc, Category.comp_id, hpb_prod0.w])) :
        (⟨E_0 ⊗ (Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_0 ⊗ J, inferInstance⟩) =
      ObjectProperty.homMk
        ((E_0 ◁ equivalenceIntervalZeroInclusion.{u}) : E_0 ⊗ (Δ[0] : SSet.{u}) ⟶ E_0 ⊗ J) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory; exact hlift
    exact Eq.mp (congrArg IsBicategoricalEquivalence heq) h1
  -- `fst E_0 Δ[0] : E_0 ⊗ Δ[0] ⟶ E_0` is an isomorphism, hence a bicategorical equivalence.
  have hfst0_iso : IsIso (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u})) :=
    ⟨⟨CartesianMonoidalCategory.lift (𝟙 E_0) q₀, by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by simp⟩⟩
  have hfst0_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u})) :
        (⟨E_0 ⊗ (Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_0, inferInstance⟩) := by
    let iso : (⟨E_0 ⊗ (Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨E_0, inferInstance⟩ :=
      { hom := ObjectProperty.homMk (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u}))
        inv := ObjectProperty.homMk (inv (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u})))
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          exact IsIso.hom_inv_id (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u}))
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          exact IsIso.inv_hom_id (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u})) }
    exact isBicategoricalEquivalence_of_iso iso
  -- By 2-of-3, `Φ : E_0 ⊗ J ⟶ E_J` is a bicategorical equivalence.
  have hΦ_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk Φ : (⟨E_0 ⊗ J, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_J, inferInstance⟩) := by
    apply IsBicategoricalEquivalence.of_comp_left
      (f := (ObjectProperty.homMk (E_0 ◁ equivalenceIntervalZeroInclusion.{u}) :
        (⟨E_0 ⊗ (Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_0 ⊗ J, inferInstance⟩))
    · exact hwhisker0_eq
    · have hcomp :
          ((ObjectProperty.homMk (E_0 ◁ equivalenceIntervalZeroInclusion.{u}) :
              (⟨E_0 ⊗ (Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_0 ⊗ J, inferInstance⟩) ≫
            (ObjectProperty.homMk Φ :
              (⟨E_0 ⊗ J, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_J, inferInstance⟩)) =
          ((ObjectProperty.homMk (CartesianMonoidalCategory.fst E_0 (Δ[0] : SSet.{u})) :
              (⟨E_0 ⊗ (Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_0, inferInstance⟩) ≫
            (ObjectProperty.homMk j₀ :
              (⟨E_0, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_J, inferInstance⟩)) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory; exact hΦ_0
      rw [hcomp]
      exact hfst0_eq.comp hj0_eq
  -- Restrict `Φ` over `Δ[1] ↪ J` to get `Φ₁ : E_0 ⊗ Δ[1] ⟶ E_1`, a bicategorical equivalence.
  let Φ₁ : E_0 ⊗ (Δ[1] : SSet.{u}) ⟶ E_1 :=
    hpb1.lift (CartesianMonoidalCategory.snd E_0 (Δ[1] : SSet.{u}))
      ((E_0 ◁ equivalenceIntervalInclusion.{u}) ≫ Φ)
      (by rw [Category.assoc, hΦ_q, ← hpb_prod1.w])
  have hΦ₁_j₁ : Φ₁ ≫ j₁ = (E_0 ◁ equivalenceIntervalInclusion.{u}) ≫ Φ := hpb1.lift_snd _ _ _
  have hΦ₁_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk Φ₁ :
        (⟨E_0 ⊗ (Δ[1] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_1, inferInstance⟩) :=
    isBicategoricalEquivalence_pullback_right_of_isofibration
      hpb_prod1 hpb1 hsndJ_iso hq_iso Φ hΦ_q hΦ_eq
  -- Apply `ihom(-, Q)` and compare via `product_singleInterval_comparison_isBicategoricalEquivalence`.
  have hpreΦ : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp Φ Q.obj) :
        internalHomQCat E_J Q.obj inferInstance ⟶
          internalHomQCat (E_0 ⊗ J) Q.obj inferInstance) :=
    internalHomPrecomp_isBicategoricalEquivalence hΦ_eq Q
  have hpreΦ₁ : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp Φ₁ Q.obj) :
        internalHomQCat E_1 Q.obj inferInstance ⟶
          internalHomQCat (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj inferInstance) :=
    internalHomPrecomp_isBicategoricalEquivalence hΦ₁_eq Q
  -- Show `InvertsMarkedEdges (allEdges E_1)` matches the pullback of `allEdges (E_0 ⊗ Δ[1])` along `Φ₁`.
  have hpred_eq :
      (fun v : ((ihom E_1).obj Q.obj) _⦋0⦌ ↦
        InvertsMarkedEdges (allEdges E_1) (internalHomVertexMap E_1 Q.obj v)) =
      (fun v : ((ihom E_1).obj Q.obj) _⦋0⦌ ↦
        InvertsMarkedEdges (allEdges (E_0 ⊗ (Δ[1] : SSet.{u})))
          (internalHomVertexMap (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj
            ((internalHomPrecomp Φ₁ Q.obj).app (op ⦋0⦌) v))) := by
    funext v
    apply propext
    rw [internalHomVertexMap_precomp]
    constructor
    · intro hv e _
      let e' := Φ₁.app (op ⦋1⦌) e
      have he' : EdgeIsEquivalence ((SSet.Edge.mk' e').map (internalHomVertexMap E_1 Q.obj v)) :=
        hv e' trivial
      have hs : (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
            ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 1 e) =
          (internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌) (E_1.δ 1 e') := by
        change (internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
            (Φ₁.app (op ⦋0⦌) ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 1 e)) = _
        congr 1
        exact SSet.δ_naturality_apply Φ₁ 1 e
      have ht : (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
            ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 0 e) =
          (internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌) (E_1.δ 0 e') := by
        change (internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
            (Φ₁.app (op ⦋0⦌) ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 0 e)) = _
        congr 1
        exact SSet.δ_naturality_apply Φ₁ 0 e
      have hcast : (SSet.Edge.mk' e).map (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v) =
          SSet.Edge.castEndpoints hs ht
            ((SSet.Edge.mk' e').map (internalHomVertexMap E_1 Q.obj v)) := by
        ext; simp [SSet.Edge.castEndpoints_edge, e']
      rw [hcast]
      exact he'.castEndpoints hs ht
    · intro hv
      obtain ⟨eΦ, heΦ⟩ := hΦ₁_eq
      let ePre := internalHomPrecompBicategoricalEquivalence eΦ Q
      have hePre_hom : ePre.hom.hom = internalHomPrecomp Φ₁ Q.obj := by
        change internalHomPrecomp eΦ.hom.hom Q.obj = internalHomPrecomp Φ₁ Q.obj
        rw [heΦ]; rfl
      let ec := internalHomEdgeOfTwoIso ePre.unit
      have hec : EdgeIsEquivalence ec := internalHomEdgeOfTwoIso_isEquivalence ePre.unit
      have hec_v : EdgeIsEquivalence (internalHomEdgeApp ec v) :=
        internalHomEdgeApp_isEquivalence ec hec v
      have hv' : InvertsMarkedEdges (allEdges E_1)
          (internalHomVertexMap E_1 Q.obj ((ePre.hom ≫ ePre.inv).hom.app (op ⦋0⦌) v)) := by
        have hcomp_v : internalHomVertexMap E_1 Q.obj ((ePre.hom ≫ ePre.inv).hom.app (op ⦋0⦌) v) =
            eΦ.inv.hom ≫ Φ₁ ≫ internalHomVertexMap E_1 Q.obj v := by
          have h1 : (ePre.hom ≫ ePre.inv).hom =
              internalHomPrecomp Φ₁ Q.obj ≫ internalHomPrecomp eΦ.inv.hom Q.obj := by
            change ePre.hom.hom ≫ ePre.inv.hom = _
            rw [hePre_hom]; rfl
          rw [h1]
          change internalHomVertexMap E_1 Q.obj
            ((internalHomPrecomp eΦ.inv.hom Q.obj).app (op ⦋0⦌)
              ((internalHomPrecomp Φ₁ Q.obj).app (op ⦋0⦌) v)) = _
          rw [internalHomVertexMap_precomp, internalHomVertexMap_precomp]
        rw [hcomp_v]
        intro e _
        let e' := eΦ.inv.hom.app (op ⦋1⦌) e
        have he' : EdgeIsEquivalence
            ((SSet.Edge.mk' e').map (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v)) := hv e' trivial
        have hs : (eΦ.inv.hom ≫ Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌) (E_1.δ 1 e) =
            (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
              ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 1 e') := by
          change (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
              (eΦ.inv.hom.app (op ⦋0⦌) (E_1.δ 1 e)) = _
          congr 1
          exact SSet.δ_naturality_apply eΦ.inv.hom 1 e
        have ht : (eΦ.inv.hom ≫ Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌) (E_1.δ 0 e) =
            (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
              ((E_0 ⊗ (Δ[1] : SSet.{u})).δ 0 e') := by
          change (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v).app (op ⦋0⦌)
              (eΦ.inv.hom.app (op ⦋0⦌) (E_1.δ 0 e)) = _
          congr 1
          exact SSet.δ_naturality_apply eΦ.inv.hom 0 e
        have hcast : (SSet.Edge.mk' e).map (eΦ.inv.hom ≫ Φ₁ ≫ internalHomVertexMap E_1 Q.obj v) =
            SSet.Edge.castEndpoints hs ht
              ((SSet.Edge.mk' e').map (Φ₁ ≫ internalHomVertexMap E_1 Q.obj v)) := by
          ext; simp [SSet.Edge.castEndpoints_edge, e']
        rw [hcast]
        exact he'.castEndpoints hs ht
      exact (invertsMarkedEdges_isReplete (allEdges E_1) Q (internalHomEdgeApp ec v) hec_v).2 hv'
  let P1 : ((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj) _⦋0⦌ → Prop :=
    fun v ↦ InvertsMarkedEdges (allEdges (E_0 ⊗ (Δ[1] : SSet.{u})))
      (internalHomVertexMap (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj v)
  have hres_eq := fullSubcomplexOnVertices_isBicategoricalEquivalence_of_replete
    (ObjectProperty.homMk (internalHomPrecomp Φ₁ Q.obj) :
      internalHomQCat E_1 Q.obj inferInstance ⟶
        internalHomQCat (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj inferInstance)
    hpreΦ₁ P1 (invertsMarkedEdges_isReplete (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q)
  -- Cast the domain of `hres_eq` from `P1 ∘ precomp Φ₁` to `allEdges E_1`.
  let resΦ₁ :
      relativeInternalHomQCat (allEdges E_1) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory (allEdges E_1)) ⟶
        relativeInternalHomQCat (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory (allEdges (E_0 ⊗ (Δ[1] : SSet.{u})))) :=
    ObjectProperty.homMk
      (SSet.Subcomplex.lift
        ((relativeInternalHom (allEdges E_1) Q.obj).ι ≫ internalHomPrecomp Φ₁ Q.obj) (by
          rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
          change P1 (((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj).map
            (SimplexCategory.const ⦋0⦌ U.unop i).op ((internalHomPrecomp Φ₁ Q.obj).app U s))
          rw [← NatTrans.naturality_apply]
          exact (congrFun hpred_eq _).mp (hs i)))
  have hresΦ₁_eq : IsBicategoricalEquivalence resΦ₁ := by
    let isoDom : relativeInternalHomQCat (allEdges E_1) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory (allEdges E_1)) ≅
        fullSubcomplexOnVerticesQCat (internalHomQCat E_1 Q.obj inferInstance)
          (fun x ↦ P1 ((internalHomPrecomp Φ₁ Q.obj).app (op ⦋0⦌) x)) :=
      { hom := ObjectProperty.homMk
          (SSet.Subcomplex.lift (relativeInternalHom (allEdges E_1) Q.obj).ι (by
            rintro U _ ⟨⟨s, hs⟩, rfl⟩ i; exact (congrFun hpred_eq _).mp (hs i)))
        inv := ObjectProperty.homMk
          (SSet.Subcomplex.lift (fullSubcomplexOnVertices ((ihom E_1).obj Q.obj) _).ι (by
            rintro U _ ⟨⟨s, hs⟩, rfl⟩ i; exact (congrFun hpred_eq _).mpr (hs i)))
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply (cancel_mono (relativeInternalHom (allEdges E_1) Q.obj).ι).1
          dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
            ObjectProperty.homMk_hom, internalHomQCat]
          rw [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, Category.id_comp]
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          apply (cancel_mono (fullSubcomplexOnVertices ((ihom E_1).obj Q.obj) _).ι).1
          dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
            ObjectProperty.homMk_hom, internalHomQCat]
          rw [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, Category.id_comp] }
    have hfac : resΦ₁ = isoDom.hom ≫
        (ObjectProperty.homMk
          (SSet.Subcomplex.lift ((fullSubcomplexOnVertices ((ihom E_1).obj Q.obj) _).ι ≫
            internalHomPrecomp Φ₁ Q.obj) (by
              rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
              change P1 (((ihom (E_0 ⊗ (Δ[1] : SSet.{u}))).obj Q.obj).map
                (SimplexCategory.const ⦋0⦌ U.unop i).op ((internalHomPrecomp Φ₁ Q.obj).app U s))
              rw [← NatTrans.naturality_apply]
              exact hs i)) :
          fullSubcomplexOnVerticesQCat (internalHomQCat E_1 Q.obj inferInstance)
              (fun x ↦ P1 ((internalHomPrecomp Φ₁ Q.obj).app (op ⦋0⦌) x)) ⟶
            fullSubcomplexOnVerticesQCat (internalHomQCat (E_0 ⊗ (Δ[1] : SSet.{u})) Q.obj inferInstance) P1) := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply (cancel_mono (relativeInternalHom (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj).ι).1
      dsimp only [resΦ₁, isoDom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        internalHomQCat, relativeInternalHom]
      rw [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι,
        ← Category.assoc, SSet.Subcomplex.lift_ι]
    rw [hfac]
    exact (isBicategoricalEquivalence_of_iso isoDom).comp hres_eq
  have hprod_eq := product_singleInterval_comparison_isBicategoricalEquivalence q₀ Q
  -- Close by 2-out-of-3 on the commutative square.
  apply IsBicategoricalEquivalence.of_comp_right (g := resΦ₁) hresΦ₁_eq
  have hsq_comp :
      ((ObjectProperty.homMk (singleIntervalLeftFibrationComparison q j₁ Q) :
          internalHomQCat E_J Q.obj inferInstance ⟶
            relativeInternalHomQCat (allEdges E_1) Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory (allEdges E_1))) ≫ resΦ₁) =
      ((ObjectProperty.homMk (internalHomPrecomp Φ Q.obj) :
          internalHomQCat E_J Q.obj inferInstance ⟶
            internalHomQCat (E_0 ⊗ J) Q.obj inferInstance) ≫
        (ObjectProperty.homMk
          (singleIntervalLeftFibrationComparison (CartesianMonoidalCategory.snd E_0 J)
            (E_0 ◁ equivalenceIntervalInclusion.{u}) Q) :
          internalHomQCat (E_0 ⊗ J) Q.obj inferInstance ⟶
            relativeInternalHomQCat (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory
                (allEdges (E_0 ⊗ (Δ[1] : SSet.{u})))))) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (allEdges (E_0 ⊗ (Δ[1] : SSet.{u}))) Q.obj).ι).1
    dsimp only [resΦ₁, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc]
    dsimp only [singleIntervalLeftFibrationComparison]
    rw [SSet.Subcomplex.lift_ι, Category.assoc, SSet.Subcomplex.lift_ι]
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hΦ₁_j₁]
  rw [hsq_comp]
  exact hpreΦ.comp hprod_eq

end SingleIntervalLeftFibration

/-! ### Section 3b.2 & 4a: Dependent product `pStarProd p Q ⟶ B` and pullback of colimits -/

section DependentProduct

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Simplicial

/-- Helper: pullback map induced by a simplex operator `α : U ⟶ V` (i.e. `α.unop : V.unop ⟶ U.unop`). -/
private def pullbackYonedaMap {E B : SSet.{u}} (p : E ⟶ B) {U V : SimplexCategoryᵒᵖ}
    (α : U ⟶ V) (b : B.obj U) :
    pullback (SSet.yonedaEquiv.symm (B.map α b)) p ⟶ pullback (SSet.yonedaEquiv.symm b) p :=
  pullback.lift
    (pullback.fst (SSet.yonedaEquiv.symm (B.map α b)) p ≫ SSet.stdSimplex.map α.unop)
    (pullback.snd (SSet.yonedaEquiv.symm (B.map α b)) p)
    (by
      rw [Category.assoc]
      have hcomp : SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm b =
          SSet.yonedaEquiv.symm (B.map α b) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change ((SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm b).app V)
          (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) = B.map α b
        simp only [NatTrans.comp_app, types_comp_apply]
        have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm b) α
          (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
        have hstd : (SSet.stdSimplex.obj U.unop).map α
            (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
            (SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) := by
          apply SSet.stdSimplex.objEquiv.injective
          ext k; rfl
        rw [← hstd, hnat]
        exact congrArg (B.map α) (Equiv.apply_symm_apply SSet.yonedaEquiv b)
      rw [hcomp, pullback.condition])

private lemma pullback_eqToHom_fst {A B C : SSet.{u}} {f₁ f₂ : A ⟶ C} (h : f₁ = f₂) (g : B ⟶ C) :
    eqToHom (congrArg (fun f ↦ pullback f g) h) ≫ pullback.fst f₂ g = pullback.fst f₁ g := by
  cases h; simp

private lemma pullback_eqToHom_snd {A B C : SSet.{u}} {f₁ f₂ : A ⟶ C} (h : f₁ = f₂) (g : B ⟶ C) :
    eqToHom (congrArg (fun f ↦ pullback f g) h) ≫ pullback.snd f₂ g = pullback.snd f₁ g := by
  cases h; simp

private lemma pullback_hom_heq {A B C Q : SSet.{u}} {f₁ f₂ : A ⟶ C} (h : f₁ = f₂) (g : B ⟶ C)
    {φ₁ : pullback f₁ g ⟶ Q} {φ₂ : pullback f₂ g ⟶ Q}
    (hφ : φ₁ = eqToHom (congrArg (fun f ↦ pullback f g) h) ≫ φ₂) :
    HEq φ₁ φ₂ := by
  cases h; simpa using hφ

private lemma pullbackYonedaMap_id {E B : SSet.{u}} (p : E ⟶ B) (U : SimplexCategoryᵒᵖ)
    (b : B.obj U) :
    pullbackYonedaMap p (𝟙 U) b =
      eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) (by simp)) := by
  apply pullback.hom_ext
  · rw [pullback_eqToHom_fst (congrArg SSet.yonedaEquiv.symm (by simp : B.map (𝟙 U) b = b))]
    simp [pullbackYonedaMap]
  · rw [pullback_eqToHom_snd (congrArg SSet.yonedaEquiv.symm (by simp : B.map (𝟙 U) b = b))]
    simp [pullbackYonedaMap]

private lemma pullbackYonedaMap_comp {E B : SSet.{u}} (p : E ⟶ B)
    {U V W : SimplexCategoryᵒᵖ} (α : U ⟶ V) (β : V ⟶ W) (b : B.obj U) :
    pullbackYonedaMap p (α ≫ β) b =
      eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) (by simp)) ≫
        pullbackYonedaMap p β (B.map α b) ≫ pullbackYonedaMap p α b := by
  apply pullback.hom_ext
  · simp only [pullbackYonedaMap, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, ← Category.assoc (eqToHom _),
      ← Category.assoc (eqToHom _),
      pullback_eqToHom_fst (congrArg SSet.yonedaEquiv.symm (by simp : B.map (α ≫ β) b = B.map β (B.map α b)))]
    simp [unop_comp, SSet.stdSimplex.map_comp, Category.assoc]
  · simp only [pullbackYonedaMap, Category.assoc, pullback.lift_snd]
    rw [pullback_eqToHom_snd (congrArg SSet.yonedaEquiv.symm (by simp : B.map (α ≫ β) b = B.map β (B.map α b)))]

/-- The dependent product `p_* (p^* Q) ⟶ B` in `SSet`: an `n`-simplex over `b : Δ[n] ⟶ B`
is a map `Δ[n] ×_B E ⟶ Q`. -/
def pStarProd {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) : SSet.{u} where
  obj U := Σ (b : B.obj U), pullback (SSet.yonedaEquiv.symm b) p ⟶ Q
  map α := TypeCat.ofHom fun x ↦ ⟨B.map α x.1, pullbackYonedaMap p α x.1 ≫ x.2⟩
  map_id U := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, φ⟩
    change (⟨B.map (𝟙 U) b, pullbackYonedaMap p (𝟙 U) b ≫ φ⟩ :
      Σ (b : B.obj U), pullback (SSet.yonedaEquiv.symm b) p ⟶ Q) = ⟨b, φ⟩
    refine Sigma.ext (by simp) ?_
    refine pullback_hom_heq (congrArg SSet.yonedaEquiv.symm (by simp : B.map (𝟙 U) b = b)) p ?_
    rw [pullbackYonedaMap_id]
  map_comp α β := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, φ⟩
    change (⟨B.map (α ≫ β) b, pullbackYonedaMap p (α ≫ β) b ≫ φ⟩ :
      Σ (b : B.obj _), pullback (SSet.yonedaEquiv.symm b) p ⟶ Q) =
      ⟨B.map β (B.map α b), pullbackYonedaMap p β (B.map α b) ≫ pullbackYonedaMap p α b ≫ φ⟩
    refine Sigma.ext (by simp) ?_
    refine pullback_hom_heq
      (congrArg SSet.yonedaEquiv.symm (by simp : B.map (α ≫ β) b = B.map β (B.map α b))) p ?_
    rw [pullbackYonedaMap_comp, Category.assoc, Category.assoc]

/-- The canonical projection `pStarProd p Q ⟶ B`. -/
def pStarProdProj {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) :
    pStarProd p Q ⟶ B where
  app _ := TypeCat.ofHom fun x ↦ x.1
  naturality _ _ _ := rfl

private def pStarProdToFun {E B X : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (f : X ⟶ B)
    (g : { g : X ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = f }) : pullback f p ⟶ Q where
  app U := TypeCat.ofHom fun z ↦
    let x := (pullback.fst f p).app U z
    let e := (pullback.snd f p).app U z
    let gx : Σ (b : B.obj U), pullback (SSet.yonedaEquiv.symm b) p ⟶ Q := g.1.app U x
    have hb : gx.1 = p.app U e := by
      have h1 : gx.1 = f.app U x := congrFun (congrArg (fun t ↦ t.app U) g.2) x
      have h2 : f.app U x = p.app U e :=
        congrFun (congrArg (fun t ↦ t.app U) (pullback.condition (f := f) (g := p))) z
      exact h1.trans h2
    let s : SSet.stdSimplex.obj U.unop ⟶ pullback (SSet.yonedaEquiv.symm gx.1) p :=
      pullback.lift (𝟙 (SSet.stdSimplex.obj U.unop)) (SSet.yonedaEquiv.symm e) (by
        rw [Category.id_comp, hb]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    (s ≫ gx.2).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
  naturality U V α := by
    ext z
    dsimp only [TypeCat.ofHom_apply, types_comp_apply]
    let x := (pullback.fst f p).app U z
    let e := (pullback.snd f p).app U z
    let gx : Σ (b : B.obj U), pullback (SSet.yonedaEquiv.symm b) p ⟶ Q := g.1.app U x
    let x' := (pullback.fst f p).app V ((pullback f p).map α z)
    let e' := (pullback.snd f p).app V ((pullback f p).map α z)
    have hx' : x' = X.map α x := NatTrans.naturality_apply (pullback.fst f p) α z
    have he' : e' = E.map α e := NatTrans.naturality_apply (pullback.snd f p) α z
    have hg_nat : g.1.app V x' = (pStarProd p Q).map α gx := by
      rw [hx']
      exact NatTrans.naturality_apply g.1 α x
    have hstd_id : (SSet.stdSimplex.obj U.unop).map α
        (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
        (SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) := by
      apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
    have hwV : 𝟙 (SSet.stdSimplex.obj V.unop) ≫
        SSet.yonedaEquiv.symm (g.1.app V x').1 = SSet.yonedaEquiv.symm e' ≫ p := by
      have hb' : (g.1.app V x').1 = p.app V e' := by
        have h1 : (g.1.app V x').1 = f.app V x' := congrFun (congrArg (fun t ↦ t.app V) g.2) x'
        have h2 : f.app V x' = p.app V e' :=
          congrFun (congrArg (fun t ↦ t.app V) (pullback.condition (f := f) (g := p)))
            ((pullback f p).map α z)
        exact h1.trans h2
      rw [Category.id_comp, hb']
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hwU : 𝟙 (SSet.stdSimplex.obj U.unop) ≫
        SSet.yonedaEquiv.symm gx.1 = SSet.yonedaEquiv.symm e ≫ p := by
      have hb : gx.1 = p.app U e := by
        have h1 : gx.1 = f.app U x := congrFun (congrArg (fun t ↦ t.app U) g.2) x
        have h2 : f.app U x = p.app U e :=
          congrFun (congrArg (fun t ↦ t.app U) (pullback.condition (f := f) (g := p))) z
        exact h1.trans h2
      rw [Category.id_comp, hb]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hlhs :
        (pullback.lift (𝟙 (SSet.stdSimplex.obj V.unop)) (SSet.yonedaEquiv.symm e') hwV ≫
          (g.1.app V x').2) =
        SSet.stdSimplex.map α.unop ≫
          (pullback.lift (𝟙 (SSet.stdSimplex.obj U.unop)) (SSet.yonedaEquiv.symm e) hwU ≫
            gx.2) := by
      have hgx' : g.1.app V x' = ⟨B.map α gx.1, pullbackYonedaMap p α gx.1 ≫ gx.2⟩ := hg_nat
      revert hwV
      rw [hgx']
      intro hwV
      dsimp only
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · simp [pullbackYonedaMap]
      · simp only [pullbackYonedaMap, Category.assoc, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, he']
        have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm e) α
          (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
        change E.map α e = ((SSet.yonedaEquiv.symm e).app V)
          ((SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)))
        rw [← hstd_id, hnat]
        exact congrArg (E.map α) (Equiv.apply_symm_apply SSet.yonedaEquiv e).symm
    have hrhs := NatTrans.naturality_apply
      (pullback.lift (𝟙 (SSet.stdSimplex.obj U.unop)) (SSet.yonedaEquiv.symm e) hwU ≫ gx.2)
      α (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
    have hval := congrFun (congrArg (fun t ↦ t.app V) hlhs)
      (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop))
    change ((pullback.lift (𝟙 (SSet.stdSimplex.obj V.unop)) (SSet.yonedaEquiv.symm e') hwV ≫
        (g.1.app V x').2).app V) (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) =
      Q.map α (((pullback.lift (𝟙 (SSet.stdSimplex.obj U.unop)) (SSet.yonedaEquiv.symm e) hwU ≫
        gx.2).app U) (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
    dsimp only [NatTrans.comp_app, types_comp_apply] at hval hrhs ⊢
    rw [hval, ← hstd_id, hrhs]

private def pStarProdInvFun {E B X : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (f : X ⟶ B)
    (ψ : pullback f p ⟶ Q) :
    { g : X ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = f } :=
  ⟨{ app := fun U ↦ TypeCat.ofHom fun x ↦
      ⟨f.app U x,
        pullback.lift
          (pullback.fst (SSet.yonedaEquiv.symm (f.app U x)) p ≫ SSet.yonedaEquiv.symm x)
          (pullback.snd (SSet.yonedaEquiv.symm (f.app U x)) p)
          (by
            rw [Category.assoc]
            have hfx : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app U x) := by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rw [hfx, pullback.condition]) ≫ ψ⟩
     naturality := fun U V α ↦ by
      ext x
      dsimp only [TypeCat.ofHom_apply, types_comp_apply, pStarProd]
      have hfn : f.app V (X.map α x) = B.map α (f.app U x) :=
        NatTrans.naturality_apply f α x
      refine Sigma.ext (show f.app V (X.map α x) = B.map α (f.app U x) from hfn) ?_
      refine pullback_hom_heq (congrArg SSet.yonedaEquiv.symm hfn) p ?_
      change pullback.lift _ _ _ ≫ ψ =
        eqToHom _ ≫ pullbackYonedaMap p α (f.app U x) ≫ pullback.lift _ _ _ ≫ ψ
      rw [← Category.assoc (pullbackYonedaMap _ _ _), ← Category.assoc (eqToHom _)]
      congr 1
      apply pullback.hom_ext
      · simp only [pullbackYonedaMap, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, ← Category.assoc (eqToHom _),
          ← Category.assoc (eqToHom _),
          pullback_eqToHom_fst (congrArg SSet.yonedaEquiv.symm hfn)]
        rw [Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        have hstd_id : (SSet.stdSimplex.obj U.unop).map α
            (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
            (SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) := by
          apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
        have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm x) α
          (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
        change X.map α x = ((SSet.yonedaEquiv.symm x).app V)
          ((SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)))
        rw [← hstd_id, hnat]
        exact congrArg (X.map α) (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm
      · simp only [pullbackYonedaMap, Category.assoc, pullback.lift_snd]
        rw [pullback_eqToHom_snd (congrArg SSet.yonedaEquiv.symm hfn)]
        rfl },
    by ext U x; rfl⟩

/-- Universal property of `pStarProd p Q ⟶ B`: morphisms `X ⟶ pStarProd p Q` over `f : X ⟶ B`
correspond bijectively to morphisms `pullback f p ⟶ Q`. -/
def pStarProdEquiv {E B X : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (f : X ⟶ B) :
    { g : X ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = f } ≃ (pullback f p ⟶ Q) where
  toFun := pStarProdToFun p Q f
  invFun := pStarProdInvFun p Q f
  left_inv := by
    rintro ⟨g, hg⟩
    apply Subtype.ext
    ext U x
    dsimp only [pStarProdInvFun, TypeCat.ofHom_apply]
    have hgx1 : ((g.app U x : Σ b : B.obj U, pullback (SSet.yonedaEquiv.symm b) p ⟶ Q)).1 =
        f.app U x := congrFun (congrArg (fun t ↦ t.app U) hg) x
    refine Sigma.ext hgx1.symm ?_
    refine pullback_hom_heq (congrArg SSet.yonedaEquiv.symm hgx1.symm) p ?_
    ext V y
    have hfx_cond : (pullback.fst (SSet.yonedaEquiv.symm (f.app U x)) p ≫ SSet.yonedaEquiv.symm x) ≫ f =
        pullback.snd (SSet.yonedaEquiv.symm (f.app U x)) p ≫ p := by
      rw [Category.assoc]
      have hfx : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app U x) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hfx, pullback.condition]
    let liftX : pullback (SSet.yonedaEquiv.symm (f.app U x)) p ⟶ pullback f p :=
      pullback.lift
        (pullback.fst (SSet.yonedaEquiv.symm (f.app U x)) p ≫ SSet.yonedaEquiv.symm x)
        (pullback.snd (SSet.yonedaEquiv.symm (f.app U x)) p) hfx_cond
    let gx : Σ b : B.obj U, pullback (SSet.yonedaEquiv.symm b) p ⟶ Q := g.app U x
    change (liftX ≫ pStarProdToFun p Q f ⟨g, hg⟩).app V y =
      (eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) hgx1.symm) ≫ gx.2).app V y
    let α : U ⟶ V := (SSet.stdSimplex.objEquiv ((pullback.fst _ p).app V y)).op
    have hy_fst : (pullback.fst (SSet.yonedaEquiv.symm (f.app U x)) p).app V y =
        (SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) := by
      apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
    have hy_x : (pullback.fst f p).app V (liftX.app V y) = X.map α x := by
      have hfst := congrFun (congrArg (fun t ↦ t.app V) (pullback.lift_fst
        (pullback.fst (SSet.yonedaEquiv.symm (f.app U x)) p ≫ SSet.yonedaEquiv.symm x)
        (pullback.snd (SSet.yonedaEquiv.symm (f.app U x)) p) hfx_cond)) y
      dsimp only [NatTrans.comp_app, types_comp_apply] at hfst ⊢
      rw [hfst, hy_fst]
      have hstd_id : (SSet.stdSimplex.obj U.unop).map α
          (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
          (SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) := by
        apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
      have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm x) α
        (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
      rw [← hstd_id, hnat]
      exact congrArg (X.map α) (Equiv.apply_symm_apply SSet.yonedaEquiv x)
    have hy_e : (pullback.snd f p).app V (liftX.app V y) =
        (pullback.snd (SSet.yonedaEquiv.symm (f.app U x)) p).app V y := by
      exact congrFun (congrArg (fun t ↦ t.app V) (pullback.lift_snd
        (pullback.fst (SSet.yonedaEquiv.symm (f.app U x)) p ≫ SSet.yonedaEquiv.symm x)
        (pullback.snd (SSet.yonedaEquiv.symm (f.app U x)) p) hfx_cond)) y
    have hg_nat : g.app V (X.map α x) = (pStarProd p Q).map α (g.app U x) :=
      NatTrans.naturality_apply g α x
    have hpt :
        (pullback.lift (𝟙 (SSet.stdSimplex.obj V.unop))
          (SSet.yonedaEquiv.symm ((pullback.snd (SSet.yonedaEquiv.symm (f.app U x)) p).app V y))
          (by
            rw [Category.id_comp]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have hc := congrFun (congrArg (fun t ↦ t.app V)
              (pullback.condition (f := SSet.yonedaEquiv.symm (f.app U x)) (g := p))) y
            dsimp only [NatTrans.comp_app, types_comp_apply] at hc
            rw [← hc, hy_fst]
            have hstd_id : (SSet.stdSimplex.obj U.unop).map α
                (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
                (SSet.stdSimplex.map α.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) := by
              apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
            have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm (f.app U x)) α
              (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
            rw [← hstd_id, hnat]
            have happ : ((SSet.yonedaEquiv.symm (f.app U x)).app U)
                (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = f.app U x :=
              Equiv.apply_symm_apply SSet.yonedaEquiv (f.app U x)
            rw [happ, hgx1]) ≫
          pullbackYonedaMap p α gx.1) =
        SSet.yonedaEquiv.symm y ≫ eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) hgx1.symm) := by
      apply pullback.hom_ext
      · simp only [pullbackYonedaMap, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, pullback.lift_fst, Category.id_comp]
        rw [pullback_eqToHom_fst (congrArg SSet.yonedaEquiv.symm hgx1.symm)]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hy_fst.symm
      · simp only [pullbackYonedaMap, Category.assoc, pullback.lift_snd]
        rw [pullback_eqToHom_snd (congrArg SSet.yonedaEquiv.symm hgx1.symm)]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl
    have hw_lift : 𝟙 (SSet.stdSimplex.obj V.unop) ≫
        SSet.yonedaEquiv.symm ((g.app V ((pullback.fst f p).app V (liftX.app V y)) :
          Σ b : B.obj V, pullback (SSet.yonedaEquiv.symm b) p ⟶ Q)).1 =
        SSet.yonedaEquiv.symm ((pullback.snd f p).app V (liftX.app V y)) ≫ p := by
      have hb1 : ((g.app V ((pullback.fst f p).app V (liftX.app V y)) :
          Σ b : B.obj V, pullback (SSet.yonedaEquiv.symm b) p ⟶ Q)).1 =
          p.app V ((pullback.snd f p).app V (liftX.app V y)) := by
        have h1 := congrFun (congrArg (fun t ↦ t.app V) hg) ((pullback.fst f p).app V (liftX.app V y))
        have h2 := congrFun (congrArg (fun t ↦ t.app V) (pullback.condition (f := f) (g := p))) (liftX.app V y)
        exact h1.trans h2
      rw [Category.id_comp, hb1]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hlhs :
        ((pullback.lift (𝟙 (SSet.stdSimplex.obj V.unop))
          (SSet.yonedaEquiv.symm ((pullback.snd f p).app V (liftX.app V y))) hw_lift ≫
          ((g.app V ((pullback.fst f p).app V (liftX.app V y)) :
              Σ b : B.obj V, pullback (SSet.yonedaEquiv.symm b) p ⟶ Q)).2).app V)
          (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) =
        ((SSet.yonedaEquiv.symm y ≫
          eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) hgx1.symm) ≫
          gx.2).app V)
          (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) := by
      have hcast :
          (pullback.lift (𝟙 (SSet.stdSimplex.obj V.unop))
            (SSet.yonedaEquiv.symm ((pullback.snd f p).app V (liftX.app V y))) hw_lift ≫
            ((g.app V ((pullback.fst f p).app V (liftX.app V y)) :
                Σ b : B.obj V, pullback (SSet.yonedaEquiv.symm b) p ⟶ Q)).2) =
          SSet.yonedaEquiv.symm y ≫
            eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) hgx1.symm) ≫ gx.2 := by
        revert hw_lift
        rw [hy_x, hy_e, hg_nat]
        intro hw_lift
        change pullback.lift _ _ hw_lift ≫ pullbackYonedaMap p α gx.1 ≫ gx.2 = _
        rw [← Category.assoc]
        erw [hpt]
        rw [Category.assoc]
      exact congrFun (congrArg (fun t ↦ t.app V) hcast)
        (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop))
    change ((pullback.lift (𝟙 (SSet.stdSimplex.obj V.unop))
          (SSet.yonedaEquiv.symm ((pullback.snd f p).app V (liftX.app V y))) hw_lift ≫
          ((g.app V ((pullback.fst f p).app V (liftX.app V y)) :
              Σ b : B.obj V, pullback (SSet.yonedaEquiv.symm b) p ⟶ Q)).2).app V)
          (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) = _
    refine hlhs.trans ?_
    have hy_app : ((SSet.yonedaEquiv.symm y).app V) (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) = y :=
      Equiv.apply_symm_apply SSet.yonedaEquiv y
    dsimp only [NatTrans.comp_app, types_comp_apply]
    rw [hy_app]
    rfl
  right_inv := by
    intro ψ
    ext U z
    have hw1 : 𝟙 (SSet.stdSimplex.obj U.unop) ≫
        SSet.yonedaEquiv.symm (f.app U ((pullback.fst f p).app U z)) =
        SSet.yonedaEquiv.symm ((pullback.snd f p).app U z) ≫ p := by
      have hc := congrFun (congrArg (fun t ↦ t.app U) (pullback.condition (f := f) (g := p))) z
      dsimp only [NatTrans.comp_app, types_comp_apply] at hc
      rw [Category.id_comp, hc]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hw2 : (pullback.fst (SSet.yonedaEquiv.symm (f.app U ((pullback.fst f p).app U z))) p ≫
          SSet.yonedaEquiv.symm ((pullback.fst f p).app U z)) ≫ f =
        pullback.snd (SSet.yonedaEquiv.symm (f.app U ((pullback.fst f p).app U z))) p ≫ p := by
      rw [Category.assoc]
      have hfx : SSet.yonedaEquiv.symm ((pullback.fst f p).app U z) ≫ f =
          SSet.yonedaEquiv.symm (f.app U ((pullback.fst f p).app U z)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hfx, pullback.condition]
    have hcomp :
        pullback.lift (𝟙 (SSet.stdSimplex.obj U.unop))
          (SSet.yonedaEquiv.symm ((pullback.snd f p).app U z)) hw1 ≫
        pullback.lift
          (pullback.fst _ p ≫ SSet.yonedaEquiv.symm ((pullback.fst f p).app U z))
          (pullback.snd _ p) hw2 = SSet.yonedaEquiv.symm z := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, pullback.lift_fst, Category.id_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · simp only [Category.assoc, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hval := congrArg (fun t ↦ (t ≫ ψ).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) hcomp
    rw [Category.assoc] at hval
    have hz_app : ((SSet.yonedaEquiv.symm z).app U) (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = z :=
      Equiv.apply_symm_apply SSet.yonedaEquiv z
    dsimp only [NatTrans.comp_app, types_comp_apply] at hval
    rw [hz_app] at hval
    exact hval

lemma pStarProdEquiv_natural {E B X Y : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u})
    {fX : X ⟶ B} {fY : Y ⟶ B} (u : X ⟶ Y) (hu : u ≫ fY = fX)
    (g : { g : Y ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = fY }) :
    pStarProdEquiv p Q fX ⟨u ≫ g.1, by rw [Category.assoc, g.2, hu]⟩ =
      pullback.lift (pullback.fst fX p ≫ u) (pullback.snd fX p)
        (by rw [Category.assoc, hu, pullback.condition]) ≫
      pStarProdEquiv p Q fY g := by
  apply (pStarProdEquiv p Q fX).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  ext U x
  have hcomp_eq :
      (pStarProdEquiv p Q fX).symm
        (pullback.lift (pullback.fst fX p ≫ u) (pullback.snd fX p)
          (by rw [Category.assoc, hu, pullback.condition]) ≫ pStarProdEquiv p Q fY g) =
      ⟨u ≫ ((pStarProdEquiv p Q fY).symm (pStarProdEquiv p Q fY g)).1, by
        rw [Category.assoc, ((pStarProdEquiv p Q fY).symm _).2, hu]⟩ := by
    apply Subtype.ext
    ext V v
    have hfv : fX.app V v = fY.app V (u.app V v) := by
      rw [← hu]; rfl
    refine Sigma.ext (show fX.app V v = fY.app V (u.app V v) from hfv) ?_
    refine pullback_hom_heq (congrArg SSet.yonedaEquiv.symm hfv) p ?_
    change pullback.lift _ _ _ ≫ pullback.lift _ _ _ ≫ pStarProdEquiv p Q fY g =
      eqToHom _ ≫ pullback.lift _ _ _ ≫ pStarProdEquiv p Q fY g
    rw [← Category.assoc (pullback.lift _ _ _), ← Category.assoc (eqToHom _)]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, ← Category.assoc (eqToHom _),
        Category.assoc]
      erw [pullback_eqToHom_fst (congrArg SSet.yonedaEquiv.symm hfv)]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · simp only [Category.assoc, pullback.lift_snd]
      erw [pullback_eqToHom_snd (congrArg SSet.yonedaEquiv.symm hfv)]
  have h2 := congrFun (congrArg (fun t ↦ t.1.app U) hcomp_eq) x
  change _ = (u ≫ ((pStarProdEquiv p Q fY).symm ((pStarProdEquiv p Q fY) g)).1).app U x at h2
  rw [Equiv.symm_apply_apply] at h2
  exact h2.symm

/-- Helper cocone factorization for `isPushout_pullback`. -/
private def isPushout_pullback_descOver {E B C A D P : SSet.{u}} (p : E ⟶ B)
    {i₁ : C ⟶ A} {i₂ : C ⟶ D} {inl : A ⟶ P} {inr : D ⟶ P}
    (hpo : IsPushout i₁ i₂ inl inr) (fP : P ⟶ B)
    (s : PushoutCocone
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₁) (pullback.snd _ p)
        (by rw [Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₂) (pullback.snd _ p)
        (by rw [Category.assoc, ← Category.assoc i₂, ← hpo.w, Category.assoc, pullback.condition]))) :
    { g : P ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = fP } :=
  let gA := (pStarProdEquiv p s.pt (inl ≫ fP)).symm s.inl
  let gD := (pStarProdEquiv p s.pt (inr ≫ fP)).symm s.inr
  have hcomm : i₁ ≫ gA.1 = i₂ ≫ gD.1 := by
    have h1 : (⟨i₁ ≫ gA.1, by rw [Category.assoc, gA.2]⟩ :
        { g : C ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = i₁ ≫ inl ≫ fP }) =
        ⟨i₂ ≫ gD.1, by
          rw [Category.assoc, gD.2, ← Category.assoc i₂, ← hpo.w, Category.assoc]⟩ := by
      apply (pStarProdEquiv p s.pt (i₁ ≫ inl ≫ fP)).injective
      rw [pStarProdEquiv_natural p s.pt i₁ rfl gA,
        pStarProdEquiv_natural p s.pt i₂ (by rw [← Category.assoc, ← hpo.w, Category.assoc]) gD,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact s.condition
    exact congrArg Subtype.val h1
  ⟨hpo.desc gA.1 gD.1 hcomm, by
    apply hpo.hom_ext
    · rw [← Category.assoc, hpo.inl_desc, gA.2]
    · rw [← Category.assoc, hpo.inr_desc, gD.2]⟩

private lemma isPushout_pullback_descOver_inl {E B C A D P : SSet.{u}} (p : E ⟶ B)
    {i₁ : C ⟶ A} {i₂ : C ⟶ D} {inl : A ⟶ P} {inr : D ⟶ P}
    (hpo : IsPushout i₁ i₂ inl inr) (fP : P ⟶ B)
    (s : PushoutCocone
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₁) (pullback.snd _ p)
        (by rw [Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₂) (pullback.snd _ p)
        (by rw [Category.assoc, ← Category.assoc i₂, ← hpo.w, Category.assoc, pullback.condition]))) :
    inl ≫ (isPushout_pullback_descOver p hpo fP s).1 =
      ((pStarProdEquiv p s.pt (inl ≫ fP)).symm s.inl).1 :=
  hpo.inl_desc _ _ _

private lemma isPushout_pullback_descOver_inr {E B C A D P : SSet.{u}} (p : E ⟶ B)
    {i₁ : C ⟶ A} {i₂ : C ⟶ D} {inl : A ⟶ P} {inr : D ⟶ P}
    (hpo : IsPushout i₁ i₂ inl inr) (fP : P ⟶ B)
    (s : PushoutCocone
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₁) (pullback.snd _ p)
        (by rw [Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₂) (pullback.snd _ p)
        (by rw [Category.assoc, ← Category.assoc i₂, ← hpo.w, Category.assoc, pullback.condition]))) :
    inr ≫ (isPushout_pullback_descOver p hpo fP s).1 =
      ((pStarProdEquiv p s.pt (inr ≫ fP)).symm s.inr).1 :=
  hpo.inr_desc _ _ _

/-- Pulling back a pushout square in `SSet` along any morphism `p : E ⟶ B` yields a pushout square. -/
lemma isPushout_pullback {E B C A D P : SSet.{u}} (p : E ⟶ B)
    {i₁ : C ⟶ A} {i₂ : C ⟶ D} {inl : A ⟶ P} {inr : D ⟶ P}
    (hpo : IsPushout i₁ i₂ inl inr) (fP : P ⟶ B) :
    IsPushout
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₁) (pullback.snd _ p)
        (by rw [Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst (i₁ ≫ inl ≫ fP) p ≫ i₂) (pullback.snd _ p)
        (by rw [Category.assoc, ← Category.assoc i₂, ← hpo.w, Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst (inl ≫ fP) p ≫ inl) (pullback.snd _ p)
        (by rw [Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst (inr ≫ fP) p ≫ inr) (pullback.snd _ p)
        (by rw [Category.assoc, pullback.condition])) := by
  refine ⟨⟨by apply pullback.hom_ext <;> simp [Category.assoc, hpo.w]⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ pStarProdEquiv p s.pt fP (isPushout_pullback_descOver p hpo fP s))
    (fun s ↦ by
      rw [← pStarProdEquiv_natural p s.pt inl rfl (isPushout_pullback_descOver p hpo fP s)]
      have hsub : (⟨inl ≫ (isPushout_pullback_descOver p hpo fP s).1,
          by rw [Category.assoc, (isPushout_pullback_descOver p hpo fP s).2]⟩ :
          { g : A ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = inl ≫ fP }) =
          (pStarProdEquiv p s.pt (inl ≫ fP)).symm s.inl := by
        apply Subtype.ext; exact isPushout_pullback_descOver_inl p hpo fP s
      rw [hsub, Equiv.apply_symm_apply])
    (fun s ↦ by
      rw [← pStarProdEquiv_natural p s.pt inr rfl (isPushout_pullback_descOver p hpo fP s)]
      have hsub : (⟨inr ≫ (isPushout_pullback_descOver p hpo fP s).1,
          by rw [Category.assoc, (isPushout_pullback_descOver p hpo fP s).2]⟩ :
          { g : D ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = inr ≫ fP }) =
          (pStarProdEquiv p s.pt (inr ≫ fP)).symm s.inr := by
        apply Subtype.ext; exact isPushout_pullback_descOver_inr p hpo fP s
      rw [hsub, Equiv.apply_symm_apply])
    (fun s m hm1 hm2 ↦ by
      apply (pStarProdEquiv p s.pt fP).symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      apply hpo.hom_ext
      · refine Eq.trans ?_ (isPushout_pullback_descOver_inl p hpo fP s).symm
        let gm := (pStarProdEquiv p s.pt fP).symm m
        have h1 : (⟨inl ≫ gm.1, by rw [Category.assoc, gm.2]⟩ :
            { g : A ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = inl ≫ fP }) =
            (pStarProdEquiv p s.pt (inl ≫ fP)).symm s.inl := by
          apply (pStarProdEquiv p s.pt (inl ≫ fP)).injective
          rw [pStarProdEquiv_natural p s.pt inl rfl gm]
          dsimp only [gm]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hm1
        exact congrArg Subtype.val h1
      · refine Eq.trans ?_ (isPushout_pullback_descOver_inr p hpo fP s).symm
        let gm := (pStarProdEquiv p s.pt fP).symm m
        have h2 : (⟨inr ≫ gm.1, by rw [Category.assoc, gm.2]⟩ :
            { g : D ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = inr ≫ fP }) =
            (pStarProdEquiv p s.pt (inr ≫ fP)).symm s.inr := by
          apply (pStarProdEquiv p s.pt (inr ≫ fP)).injective
          rw [pStarProdEquiv_natural p s.pt inr rfl gm]
          dsimp only [gm]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hm2
        exact congrArg Subtype.val h2)

/-- Pulling back a coproduct in `SSet` along any morphism `p : E ⟶ B` yields a coproduct. -/
def isColimit_pullback_cofan {J : Type*} {E B : SSet.{u}} (p : E ⟶ B)
    (A : J → SSet.{u}) [HasCoproduct A] (f : ∐ A ⟶ B) :
    IsColimit (Cofan.mk (pullback f p) (fun j ↦
      pullback.lift (pullback.fst (Sigma.ι A j ≫ f) p ≫ Sigma.ι A j) (pullback.snd _ p)
        (by rw [Category.assoc, pullback.condition]))) := by
  let descOver :
      ∀ (s : Cofan (fun j ↦ pullback (Sigma.ι A j ≫ f) p)),
        { g : ∐ A ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = f } := fun s ↦
    ⟨Sigma.desc (fun j ↦ ((pStarProdEquiv p s.pt (Sigma.ι A j ≫ f)).symm (s.inj j)).1), by
      apply Sigma.hom_ext
      intro j
      rw [← Category.assoc, Sigma.ι_comp_desc,
        ((pStarProdEquiv p s.pt (Sigma.ι A j ≫ f)).symm (s.inj j)).2]⟩
  refine Cofan.IsColimit.mk _
    (fun s ↦ pStarProdEquiv p s.pt f (descOver s))
    (fun s j ↦ by
      change pullback.lift (pullback.fst (Sigma.ι A j ≫ f) p ≫ Sigma.ι A j) (pullback.snd _ p) _ ≫
        pStarProdEquiv p s.pt f (descOver s) = s.inj j
      rw [← pStarProdEquiv_natural p s.pt (Sigma.ι A j) rfl (descOver s)]
      have hsub : (⟨Sigma.ι A j ≫ (descOver s).1, by rw [Category.assoc, (descOver s).2]⟩ :
          { g : A j ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = Sigma.ι A j ≫ f }) =
          (pStarProdEquiv p s.pt (Sigma.ι A j ≫ f)).symm (s.inj j) := by
        apply Subtype.ext; exact Sigma.ι_comp_desc _ j
      rw [hsub, Equiv.apply_symm_apply])
    (fun s m hm ↦ by
      apply (pStarProdEquiv p s.pt f).symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      apply Sigma.hom_ext
      intro j
      rw [Sigma.ι_comp_desc]
      let gm := (pStarProdEquiv p s.pt f).symm m
      have h1 : (⟨Sigma.ι A j ≫ gm.1, by rw [Category.assoc, gm.2]⟩ :
          { g : A j ⟶ pStarProd p s.pt // g ≫ pStarProdProj p s.pt = Sigma.ι A j ≫ f }) =
          (pStarProdEquiv p s.pt (Sigma.ι A j ≫ f)).symm (s.inj j) := by
        apply (pStarProdEquiv p s.pt (Sigma.ι A j ≫ f)).injective
        rw [pStarProdEquiv_natural p s.pt (Sigma.ι A j) rfl gm]
        dsimp only [gm]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hm j
      exact congrArg Subtype.val h1)

end DependentProduct

/-! ## Section 3b.2: Gluing across the equivalence-forcing pushout -/

section EquivalenceForcingPushoutGluing

/-- The identity morphism on a quasicategory is a `QCatIsofibration`. -/
private lemma qcatIsofibration_id (C : SSet.{u}) [SSet.Quasicategory C] :
    QCatIsofibration (𝟙 C) where
  innerFibration := ⟨fun {n} {i} _ _ ↦ ⟨fun {f g} sq ↦ ⟨⟨{
    l := g
    fac_left := by simpa using sq.w.symm
    fac_right := by simp
  }⟩⟩⟩⟩
  liftEquivInterval := ⟨fun {f g} sq ↦ ⟨⟨{
    l := g
    fac_left := by simpa using sq.w.symm
    fac_right := by simp
  }⟩⟩⟩

/-- Pullback of a `QCatIsofibration` that is also a bicategorical equivalence is a bicategorical
equivalence. -/
theorem isBicategoricalEquivalence_fst_of_isPullback_isofibration
    {P A E C : SSet.{u}}
    [SSet.Quasicategory A] [SSet.Quasicategory E] [SSet.Quasicategory C]
    {fst : P ⟶ A} {snd : P ⟶ E} {g : A ⟶ C} {p : E ⟶ C}
    (hpb : IsPullback fst snd g p)
    (hp : QCatIsofibration p)
    (hp_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk p : (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨C, inferInstance⟩)) :
    have : SSet.InnerFibration fst := (qcatIsofibration_of_isPullback hpb hp).innerFibration
    have : SSet.Quasicategory P := SSet.quasicategory_of_innerFibration fst
    IsBicategoricalEquivalence
      (ObjectProperty.homMk fst : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A, inferInstance⟩) := by
  have : SSet.InnerFibration fst := (qcatIsofibration_of_isPullback hpb hp).innerFibration
  have : SSet.Quasicategory P := SSet.quasicategory_of_innerFibration fst
  have hpb2 : IsPullback (𝟙 A) g g (𝟙 C) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hres := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpb hpb2 hp (qcatIsofibration_id C) p (by simp) hp_eq
  have hlift : hpb2.lift fst (snd ≫ p) (by rw [Category.assoc, Category.comp_id, hpb.w]) = fst := by
    simpa using hpb2.lift_fst fst (snd ≫ p) (by rw [Category.assoc, Category.comp_id, hpb.w])
  simpa only [hlift] using hres

/-- Every edge of `Δ[1]` maps under `weakArrowSimplex R a` to an edge in
`relativeNerveEdgeMarking R`. -/
private lemma weakArrowSimplex_maps_allEdges_to_relativeNerveEdgeMarking
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    (a : WeakEquivalenceArrow C R) (g : (Δ[1] : SSet.{max u v}) _⦋1⦌) :
    (relativeNerveEdgeMarking R).marked
      ((R.weakArrowSimplex a).app (op ⦋1⦌) g) := by
  -- A 1-simplex `g` of `Δ[1]` is an order-preserving map `⦋1⦌ ⟶ ⦋1⦌`.
  have hg_eq : g = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv g) :=
    (SSet.stdSimplex.objEquiv.symm_apply_apply g).symm
  let α : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv g
  have h01 : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
  have hcases : (α.toOrderHom 0 = 0 ∧ α.toOrderHom 1 = 0) ∨
      (α.toOrderHom 0 = 1 ∧ α.toOrderHom 1 = 1) ∨
      (α.toOrderHom 0 = 0 ∧ α.toOrderHom 1 = 1) := by
    generalize ha0 : α.toOrderHom 0 = a0
    generalize ha1 : α.toOrderHom 1 = a1
    rw [ha0, ha1] at h01
    fin_cases a0 <;> fin_cases a1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd h01 (by decide)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · -- Constant 0: degenerate edge
    have hα : α = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    have hg_deg : g = (Δ[1] : SSet.{max u v}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
      rw [hg_eq]
      change SSet.stdSimplex.objEquiv.symm α = _
      rw [hα]
      rfl
    rw [hg_deg, NatTrans.naturality_apply]
    have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; fin_cases i <;> rfl
    rw [hconst]
    exact (relativeNerveEdgeMarking R).id_marked _
  · -- Constant 1: degenerate edge
    have hα : α = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    have hg_deg : g = (Δ[1] : SSet.{max u v}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) := by
      rw [hg_eq]
      change SSet.stdSimplex.objEquiv.symm α = _
      rw [hα]
      rfl
    rw [hg_deg, NatTrans.naturality_apply]
    have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; fin_cases i <;> rfl
    rw [hconst]
    exact (relativeNerveEdgeMarking R).id_marked _
  · -- Identity 0 → 1: the weak equivalence `a.hom`
    have hα : α = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    have hg_id : g = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      rw [hg_eq]; exact congrArg SSet.stdSimplex.objEquiv.symm hα
    rw [hg_id]
    have heval : (R.weakArrowSimplex a).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        (CategoryTheory.nerve.edgeMk a.hom).edge := by
      exact SSet.yonedaEquiv.apply_symm_apply (CategoryTheory.nerve.edgeMk a.hom).edge
    rw [heval]
    exact ⟨a.source, a.target, a.hom, a.weak, rfl⟩

/-- Two edges with equal underlying 1-simplices share `EdgeIsEquivalence`. -/
private lemma edgeIsEquivalence_of_edge_eq' {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    {e₁ : SSet.Edge x₀ x₁} {e₂ : SSet.Edge y₀ y₁}
    (h : e₁.edge = e₂.edge) (he₁ : EdgeIsEquivalence e₁) :
    EdgeIsEquivalence e₂ := by
  have h0 : y₀ = x₀ := by rw [← e₂.src_eq, ← e₁.src_eq, h]
  have h1 : y₁ = x₁ := by rw [← e₂.tgt_eq, ← e₁.tgt_eq, h]
  have he : e₂ = SSet.Edge.castEndpoints h0 h1 e₁ := by ext; simp [h]
  rw [he]
  exact EdgeIsEquivalence.castEndpoints he₁ h0 h1

/-- Mapping a colimit cofan into an internal hom yields a limit fan. -/
private lemma uncurry_comp_internalHomPrecomp {A B X Q : SSet.{u}}
    (f : X ⟶ (ihom B).obj Q) (g : A ⟶ B) :
    MonoidalClosed.uncurry (f ≫ internalHomPrecomp g Q) =
      (g ▷ X) ≫ MonoidalClosed.uncurry f := by
  rw [MonoidalClosed.uncurry_natural_left, internalHomPrecomp, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]

private def isLimit_internalHom_fan {J : Type*} {A : J → SSet.{u}} {X Q : SSet.{u}}
    {inj : ∀ j, A j ⟶ X} (hc : IsColimit (Cofan.mk X inj)) :
    IsLimit (Fan.mk ((ihom X).obj Q) (fun j ↦ internalHomPrecomp (inj j) Q)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ MonoidalClosed.curry (
    let t : Cofan A := Cofan.mk ((ihom s.pt).obj Q)
      (fun j ↦ MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)))
    (β_ X s.pt).hom ≫ MonoidalClosed.uncurry (hc.desc t))) ?_ ?_
  · intro s j
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (_ ≫ internalHomPrecomp (inj j) Q) = _
    rw [uncurry_comp_internalHomPrecomp, MonoidalClosed.uncurry_curry]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left]
    have hfac : inj j ≫ hc.desc (Cofan.mk ((ihom s.pt).obj Q)
        (fun j ↦ MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)))) =
        MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)) :=
      hc.fac _ ⟨j⟩
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_left, hfac]
    simp [MonoidalClosed.uncurry_curry]
  · intro s m hm
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    apply (cancel_epi (β_ s.pt X).hom).1
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    apply MonoidalClosed.curry_injective
    apply hc.hom_ext
    intro ⟨j⟩
    rw [MonoidalClosed.curry_uncurry, hc.fac]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change (s.pt ◁ inj j) ≫ (β_ s.pt X).hom ≫ MonoidalClosed.uncurry m =
      MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ s.pt (A j)).hom ≫ MonoidalClosed.uncurry (s.proj j)))
    rw [MonoidalClosed.uncurry_curry, BraidedCategory.braiding_naturality_right_assoc]
    have hmj := congrArg MonoidalClosed.uncurry (hm j)
    change MonoidalClosed.uncurry (m ≫ internalHomPrecomp (inj j) Q) = _ at hmj
    rw [uncurry_comp_internalHomPrecomp] at hmj
    rw [hmj]

/-- Pulling back `toEquivalenceForcingPresentation R` along a `LeftFibration p` yields a map
`pullback.snd R.toEquivalenceForcingPresentation p` that inverts the pulled-back marking
`pullbackEdgeMarkingAlong (pullback.fst R.toEquivalenceForcingPresentation p) (relativeNerveEdgeMarking R)`. -/
theorem invertsMarkedEdges_pullback_equivalenceForcingPresentation
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E_pres : SSet.{max u v}}
    (p : E_pres ⟶ R.equivalenceForcingPresentation) [LeftFibration p] :
    InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (pullback.fst R.toEquivalenceForcingPresentation p)
        (relativeNerveEdgeMarking R))
      (pullback.snd R.toEquivalenceForcingPresentation p) := by
  intro e he
  rcases he with ⟨X, Y, f, hf, he_eq⟩
  let a : WeakEquivalenceArrow C R := ⟨X, Y, f, hf⟩
  let iC := R.toEquivalenceForcingPresentation
  let iJ := pushout.inr R.weakIntervalsToNerve R.weakIntervalsToEquivalences
  let fJ : CategoryTheory.nerve EquivalenceInterval.{max u v} ⟶
      R.equivalenceForcingPresentation := Sigma.ι R.weakEquivalenceFamily a ≫ iJ
  let E_J := pullback fJ p
  let qJ : E_J ⟶ CategoryTheory.nerve EquivalenceInterval.{max u v} := pullback.fst fJ p
  have : LeftFibration qJ := leftFibration_of_isPullback (IsPullback.of_hasPullback fJ p)
  have hsq : equivalenceIntervalInclusion.{max u v} ≫ fJ = R.weakArrowSimplex a ≫ iC := by
    dsimp only [fJ, iJ, iC]
    have h1 : Sigma.ι R.weakIntervalFamily a ≫ R.weakIntervalsToEquivalences =
        equivalenceIntervalInclusion.{max u v} ≫ Sigma.ι R.weakEquivalenceFamily a :=
      Sigma.ι_comp_desc (fun a ↦ equivalenceIntervalInclusion.{max u v} ≫
        Sigma.ι R.weakEquivalenceFamily a) a
    have h2 : Sigma.ι R.weakIntervalFamily a ≫ R.weakIntervalsToNerve = R.weakArrowSimplex a :=
      Sigma.ι_comp_desc (fun a ↦ R.weakArrowSimplex a) a
    rw [← Category.assoc, ← h1, Category.assoc, ← pushout.condition, ← Category.assoc, h2]
    rfl
  have hcomm_e : equivalenceIntervalInclusion.{max u v} ≫ fJ =
      (SSet.yonedaEquiv.symm e ≫ pullback.snd iC p) ≫ p := by
    rw [hsq, Category.assoc, ← pullback.condition, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
    change (CategoryTheory.nerve.edgeMk a.hom).edge = (pullback.fst iC p).app (op ⦋1⦌) e
    exact he_eq.symm
  let eJ_map : (Δ[1] : SSet.{max u v}) ⟶ E_J :=
    pullback.lift equivalenceIntervalInclusion.{max u v}
      (SSet.yonedaEquiv.symm e ≫ pullback.snd iC p) hcomm_e
  let eJ : E_J _⦋1⦌ := SSet.yonedaEquiv eJ_map
  have heJ_eq : EdgeIsEquivalence (SSet.Edge.mk' eJ) :=
    edgeIsEquivalence_of_leftFibration_over_equivInterval qJ (SSet.Edge.mk' eJ)
  have hmapped : ((SSet.Edge.mk' eJ).map (pullback.snd fJ p)).edge =
      ((SSet.Edge.mk' e).map (pullback.snd iC p)).edge := by
    change (pullback.snd fJ p).app (op ⦋1⦌) (SSet.yonedaEquiv eJ_map) =
      (pullback.snd iC p).app (op ⦋1⦌) e
    rw [← SSet.yonedaEquiv_comp]
    simp only [eJ_map, pullback.lift_snd]
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
  exact edgeIsEquivalence_of_edge_eq' hmapped (heJ_eq.map (pullback.snd fJ p))

/-- Pulling back the equivalence-forcing pushout `nerve C ⟶ equivalenceForcingPresentation R`
along any `LeftFibration p : E_pres ⟶ equivalenceForcingPresentation R` induces a bicategorical
equivalence from `Fun(E_pres, Q)` to `Fun_W(E_C, Q)`, where `W` is the pulled-back marking
`pullbackEdgeMarkingAlong p_C (relativeNerveEdgeMarking R)`. -/
theorem equivalenceForcingPresentation_leftFibration_pullback_isBicategoricalEquivalence
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E_pres : SSet.{max u v}}
    (p : E_pres ⟶ R.equivalenceForcingPresentation) [LeftFibration p]
    (Q : SSet.QCat.{max u v}) :
    have : SSet.Quasicategory Q.obj := Q.property
    let p_C := pullback.fst R.toEquivalenceForcingPresentation p
    let pull_C := pullback.snd R.toEquivalenceForcingPresentation p
    let W_C := pullbackEdgeMarkingAlong p_C (relativeNerveEdgeMarking R)
    have hinv : InvertsMarkedEdges W_C pull_C :=
      invertsMarkedEdges_pullback_equivalenceForcingPresentation R p
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecompToRelative W_C pull_C Q.obj hinv) :
        internalHomQCat E_pres Q.obj inferInstance ⟶
          relativeInternalHomQCat W_C Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W_C)) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let iC : CategoryTheory.nerve C ⟶ R.equivalenceForcingPresentation :=
    R.toEquivalenceForcingPresentation
  let iJ : (∐ R.weakEquivalenceFamily) ⟶ R.equivalenceForcingPresentation :=
    pushout.inr R.weakIntervalsToNerve R.weakIntervalsToEquivalences
  let i1 : (∐ R.weakIntervalFamily) ⟶ R.equivalenceForcingPresentation :=
    R.weakIntervalsToNerve ≫ iC
  let E_C := pullback iC p
  let p_C : E_C ⟶ CategoryTheory.nerve C := pullback.fst iC p
  let pull_C : E_C ⟶ E_pres := pullback.snd iC p
  let W_C := pullbackEdgeMarkingAlong p_C (relativeNerveEdgeMarking R)
  have hinv : InvertsMarkedEdges W_C pull_C :=
    invertsMarkedEdges_pullback_equivalenceForcingPresentation R p
  let comp : (ihom E_pres).obj Q.obj ⟶ (relativeInternalHom W_C Q.obj : SSet.{max u v}) :=
    internalHomPrecompToRelative W_C pull_C Q.obj hinv
  -- Per-arrow pullbacks `E_J a` and `E_1 a`.
  let fJ : WeakEquivalenceArrow C R →
      (CategoryTheory.nerve EquivalenceInterval.{max u v} ⟶ R.equivalenceForcingPresentation) :=
    fun a ↦ Sigma.ι R.weakEquivalenceFamily a ≫ iJ
  let f1 : WeakEquivalenceArrow C R → ((Δ[1] : SSet.{max u v}) ⟶ R.equivalenceForcingPresentation) :=
    fun a ↦ Sigma.ι R.weakIntervalFamily a ≫ i1
  have hf1_eq_C : ∀ a, f1 a = R.weakArrowSimplex a ≫ iC := fun a ↦ by
    dsimp only [f1, i1]
    rw [← Category.assoc]
    congr 1
    exact Sigma.ι_comp_desc (fun a ↦ R.weakArrowSimplex a) a
  have hf1_eq_J : ∀ a, f1 a = equivalenceIntervalInclusion.{max u v} ≫ fJ a := fun a ↦ by
    dsimp only [f1, i1, fJ, iJ]
    have hpo_w : R.weakIntervalsToNerve ≫ iC = R.weakIntervalsToEquivalences ≫ iJ :=
      pushout.condition
    have h1 : Sigma.ι R.weakIntervalFamily a ≫ R.weakIntervalsToEquivalences =
        equivalenceIntervalInclusion.{max u v} ≫ Sigma.ι R.weakEquivalenceFamily a :=
      Sigma.ι_comp_desc (fun a ↦ equivalenceIntervalInclusion.{max u v} ≫
        Sigma.ι R.weakEquivalenceFamily a) a
    rw [hpo_w, ← Category.assoc, h1, Category.assoc]
  let E_J : WeakEquivalenceArrow C R → SSet.{max u v} := fun a ↦ pullback (fJ a) p
  let qJ : ∀ a, E_J a ⟶ CategoryTheory.nerve EquivalenceInterval.{max u v} :=
    fun a ↦ pullback.fst (fJ a) p
  have hqJ_lf : ∀ a, LeftFibration (qJ a) := fun a ↦
    leftFibration_of_isPullback (IsPullback.of_hasPullback (fJ a) p)
  let E_1 : WeakEquivalenceArrow C R → SSet.{max u v} := fun a ↦ pullback (f1 a) p
  let q1 : ∀ a, E_1 a ⟶ (Δ[1] : SSet.{max u v}) := fun a ↦ pullback.fst (f1 a) p
  let j1 : ∀ a, E_1 a ⟶ E_J a := fun a ↦
    pullback.lift (q1 a ≫ equivalenceIntervalInclusion.{max u v}) (pullback.snd (f1 a) p)
      (by rw [Category.assoc, ← hf1_eq_J a, pullback.condition])
  let w1 : ∀ a, E_1 a ⟶ E_C := fun a ↦
    pullback.lift (q1 a ≫ R.weakArrowSimplex a) (pullback.snd (f1 a) p)
      (by rw [Category.assoc, ← hf1_eq_C a, pullback.condition])
  have hpb_j1 : ∀ a, IsPullback (q1 a) (j1 a) equivalenceIntervalInclusion.{max u v} (qJ a) :=
    fun a ↦ by
      have hcomm : q1 a ≫ equivalenceIntervalInclusion.{max u v} = j1 a ≫ qJ a := by
        simp [j1, qJ]
      refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm ?_ ?_ ?_ ?_⟩⟩
      · intro s
        exact pullback.lift s.fst (s.snd ≫ pullback.snd (fJ a) p) (by
          rw [hf1_eq_J a, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
            ← Category.assoc])
      · intro s; simp [q1]
      · intro s
        apply pullback.hom_ext
        · simp [j1, q1, qJ, s.condition]
        · simp [j1]
      · intro s m hm1 hm2
        apply pullback.hom_ext
        · simpa [q1] using hm1
        · have h := congrArg (fun k ↦ k ≫ pullback.snd (fJ a) p) hm2
          simpa [j1] using h
  have hpb_w1 : ∀ a, IsPullback (q1 a) (w1 a) (R.weakArrowSimplex a) p_C := fun a ↦ by
    have hcomm : q1 a ≫ R.weakArrowSimplex a = w1 a ≫ p_C := by simp [w1, p_C]
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm ?_ ?_ ?_ ?_⟩⟩
    · intro s
      exact pullback.lift s.fst (s.snd ≫ pull_C) (by
        rw [hf1_eq_C a, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
          ← Category.assoc])
    · intro s; simp [q1]
    · intro s
      apply pullback.hom_ext
      · simp [w1, q1, p_C, s.condition]
      · simp [w1, pull_C]
    · intro s m hm1 hm2
      apply pullback.hom_ext
      · simpa [q1] using hm1
      · have h := congrArg (fun k ↦ k ≫ pull_C) hm2
        simpa [w1, pull_C] using h
  -- Step 1: Pullback of the equivalence-forcing pushout along `p` is a pushout.
  have hpo_base := IsPushout.of_hasPushout R.weakIntervalsToNerve R.weakIntervalsToEquivalences
  have hpo_pull := isPushout_pullback p hpo_base (𝟙 R.equivalenceForcingPresentation)
  -- Identify `pullback (𝟙 _) p ≅ E_pres` and `pullback (f ≫ 𝟙 _) p ≅ pullback f p`.
  let isoTop : pullback (𝟙 R.equivalenceForcingPresentation) p ≅ E_pres :=
    { hom := pullback.snd (𝟙 _) p
      inv := pullback.lift p (𝟙 E_pres) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
          simpa using (pullback.condition (f := 𝟙 R.equivalenceForcingPresentation) (g := p)).symm
        · simp
      inv_hom_id := by simp }
  let isoC : pullback (iC ≫ 𝟙 R.equivalenceForcingPresentation) p ≅ E_C :=
    { hom := pullback.lift (pullback.fst _ p) (pullback.snd _ p) (by
        simpa only [Category.comp_id] using
          (pullback.condition (f := iC ≫ 𝟙 R.equivalenceForcingPresentation) (g := p)))
      inv := pullback.lift (pullback.fst _ p) (pullback.snd _ p) (by simpa using pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let E_J_tot := pullback iJ p
  let E_1_tot := pullback i1 p
  let isoJ : pullback (iJ ≫ 𝟙 R.equivalenceForcingPresentation) p ≅ E_J_tot :=
    { hom := pullback.lift (pullback.fst _ p) (pullback.snd _ p) (by
        simpa only [Category.comp_id] using
          (pullback.condition (f := iJ ≫ 𝟙 R.equivalenceForcingPresentation) (g := p)))
      inv := pullback.lift (pullback.fst _ p) (pullback.snd _ p) (by simpa using pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let iso1 : pullback (R.weakIntervalsToNerve ≫ iC ≫ 𝟙 R.equivalenceForcingPresentation) p ≅ E_1_tot :=
    { hom := pullback.lift (pullback.fst _ p) (pullback.snd _ p) (by
        simpa only [Category.comp_id, i1] using
          (pullback.condition (f := R.weakIntervalsToNerve ≫ iC ≫ 𝟙 R.equivalenceForcingPresentation)
            (g := p)))
      inv := pullback.lift (pullback.fst _ p) (pullback.snd _ p) (by simpa [i1] using pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let j1_tot : E_1_tot ⟶ E_J_tot :=
    pullback.lift (pullback.fst i1 p ≫ R.weakIntervalsToEquivalences) (pullback.snd i1 p)
      (by rw [Category.assoc, ← pushout.condition]; exact pullback.condition)
  let w1_tot : E_1_tot ⟶ E_C :=
    pullback.lift (pullback.fst i1 p ≫ R.weakIntervalsToNerve) (pullback.snd i1 p)
      (by rw [Category.assoc]; exact pullback.condition)
  let pull_J : E_J_tot ⟶ E_pres := pullback.snd iJ p
  have hpo_E : IsPushout w1_tot j1_tot pull_C pull_J := by
    refine IsPushout.of_iso hpo_pull iso1 isoC isoJ isoTop ?_ ?_ ?_ ?_
    · apply pullback.hom_ext
      · dsimp only [iso1, isoC, w1_tot, iC, RelativeCategoryData.toEquivalenceForcingPresentation]
        simp
      · dsimp only [iso1, isoC, w1_tot, iC, RelativeCategoryData.toEquivalenceForcingPresentation]
        simp
    · apply pullback.hom_ext
      · dsimp only [iso1, isoJ, j1_tot, iC, iJ, RelativeCategoryData.toEquivalenceForcingPresentation]
        simp
      · dsimp only [iso1, isoJ, j1_tot, iC, iJ, RelativeCategoryData.toEquivalenceForcingPresentation]
        simp
    · dsimp only [isoC, isoTop, pull_C, iC, RelativeCategoryData.toEquivalenceForcingPresentation]
      simp
    · dsimp only [isoJ, isoTop, pull_J, iJ]
      simp
  -- Step 2: Apply `ihom (-, Q.obj)` to get a pullback square of internal homs.
  have hpb_hom_raw : IsPullback
      (internalHomPrecomp pull_J Q.obj)
      (internalHomPrecomp pull_C Q.obj)
      (internalHomPrecomp j1_tot Q.obj)
      (internalHomPrecomp w1_tot Q.obj) := by
    have hm := hpo_E.op.map (MonoidalClosed.internalHom.flip.obj Q.obj)
    simpa [internalHomPrecomp, MonoidalClosed.internalHom, Functor.flip] using hm
  -- Step 3: Identify `Fun(E_1_tot, Q) ≅ ∏_a Fun(E_1 a, Q)` and `Fun(E_J_tot, Q) ≅ ∏_a Fun(E_J a, Q)`.
  let hcof1 := isColimit_pullback_cofan p R.weakIntervalFamily i1
  let hcofJ := isColimit_pullback_cofan p R.weakEquivalenceFamily iJ
  let inj1 : ∀ a, E_1 a ⟶ E_1_tot := fun a ↦
    pullback.lift (q1 a ≫ Sigma.ι R.weakIntervalFamily a) (pullback.snd (f1 a) p)
      (by rw [Category.assoc]; exact pullback.condition)
  let injJ : ∀ a, E_J a ⟶ E_J_tot := fun a ↦
    pullback.lift (qJ a ≫ Sigma.ι R.weakEquivalenceFamily a) (pullback.snd (fJ a) p)
      (by rw [Category.assoc]; exact pullback.condition)
  let hlim1 : IsLimit (Fan.mk ((ihom E_1_tot).obj Q.obj)
      (fun a ↦ internalHomPrecomp (inj1 a) Q.obj)) := by
    exact isLimit_internalHom_fan hcof1
  let hlimJ : IsLimit (Fan.mk ((ihom E_J_tot).obj Q.obj)
      (fun a ↦ internalHomPrecomp (injJ a) Q.obj)) := by
    exact isLimit_internalHom_fan hcofJ
  let isoHom1 : (ihom E_1_tot).obj Q.obj ≅ ∏ᶜ fun a ↦ (ihom (E_1 a)).obj Q.obj :=
    IsLimit.conePointUniqueUpToIso hlim1 (limit.isLimit _)
  let isoHomJ : (ihom E_J_tot).obj Q.obj ≅ ∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj :=
    IsLimit.conePointUniqueUpToIso hlimJ (limit.isLimit _)
  have hisoHom1_π : ∀ a, isoHom1.hom ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a =
      internalHomPrecomp (inj1 a) Q.obj := fun a ↦
    IsLimit.conePointUniqueUpToIso_hom_comp hlim1 (limit.isLimit _) ⟨a⟩
  have hisoHomJ_π : ∀ a, isoHomJ.hom ≫ Limits.Pi.π (fun a ↦ (ihom (E_J a)).obj Q.obj) a =
      internalHomPrecomp (injJ a) Q.obj := fun a ↦
    IsLimit.conePointUniqueUpToIso_hom_comp hlimJ (limit.isLimit _) ⟨a⟩
  have hj1_comm : ∀ a, inj1 a ≫ j1_tot = j1 a ≫ injJ a := fun a ↦ by
    apply pullback.hom_ext
    · simp only [inj1, j1_tot, j1, injJ, qJ, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      have h1 := Sigma.ι_comp_desc (fun a ↦ equivalenceIntervalInclusion.{max u v} ≫
        Sigma.ι R.weakEquivalenceFamily a) a
      congr 1
    · simp [inj1, j1_tot, j1, injJ]
  have hw1_comm : ∀ a, inj1 a ≫ w1_tot = w1 a := fun a ↦ by
    apply pullback.hom_ext
    · dsimp only [inj1, w1_tot, w1]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        Category.assoc]
      congr 1
      exact Sigma.ι_comp_desc (fun a ↦ R.weakArrowSimplex a) a
    · simp [inj1, w1_tot, w1]
  have hprod_j1 : isoHomJ.hom ≫ Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj) =
      internalHomPrecomp j1_tot Q.obj ≫ isoHom1.hom := by
    apply Limits.Pi.hom_ext
    intro a
    rw [Category.assoc, Limits.Pi.map_π, Category.assoc, hisoHom1_π,
      ← Category.assoc, hisoHomJ_π, internalHomPrecomp_comp, internalHomPrecomp_comp,
      hj1_comm a]
  have hprod_w1 : internalHomPrecomp w1_tot Q.obj ≫ isoHom1.hom =
      Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj) := by
    apply Limits.Pi.hom_ext
    intro a
    rw [Category.assoc, hisoHom1_π, Limits.Pi.lift_comp_π, internalHomPrecomp_comp, hw1_comm a]
  -- Paste `hpb_hom_raw` with the product isomorphism square.
  have hiso_sq : IsPullback isoHomJ.hom (internalHomPrecomp j1_tot Q.obj)
      (Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj)) isoHom1.hom :=
    IsPullback.of_horiz_isIso ⟨hprod_j1⟩
  have hpb_prod : IsPullback
      (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom)
      (internalHomPrecomp pull_C Q.obj)
      (Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj))
      (Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj)) := by
    simpa only [hprod_w1] using hpb_hom_raw.paste_horiz hiso_sq
  -- Step 4: Identify `relativeInternalHom W_C Q.obj` as the pullback of
  -- `∏_a relativeInternalHom (allEdges (E_1 a)) Q.obj` along `Pi.lift (precomp (w1 a))`.
  have hw1_mem : ∀ (a : WeakEquivalenceArrow C R) {U : SimplexCategoryᵒᵖ}
      (s : (relativeInternalHom W_C Q.obj : SSet.{max u v}).obj U),
      (((relativeInternalHom W_C Q.obj).ι ≫ internalHomPrecomp (w1 a) Q.obj).app U s) ∈
        (relativeInternalHom (allEdges (E_1 a)) Q.obj).obj U := by
    intro a U ⟨s, hs⟩ i e _
    have he_marked : W_C.marked ((w1 a).app (op ⦋1⦌) e) := by
      change (relativeNerveEdgeMarking R).marked
        (p_C.app (op ⦋1⦌) ((w1 a).app (op ⦋1⦌) e))
      have hcomp : p_C.app (op ⦋1⦌) ((w1 a).app (op ⦋1⦌) e) =
          (R.weakArrowSimplex a).app (op ⦋1⦌) ((q1 a).app (op ⦋1⦌) e) := by
        exact congrArg (fun k ↦ k.app (op ⦋1⦌) e) (hpb_w1 a).w.symm
      rw [hcomp]
      exact weakArrowSimplex_maps_allEdges_to_relativeNerveEdgeMarking R a ((q1 a).app (op ⦋1⦌) e)
    have hinv_e := hs i ((w1 a).app (op ⦋1⦌) e) he_marked
    have hmap_eq : ((SSet.Edge.mk' ((w1 a).app (op ⦋1⦌) e)).map (internalHomVertexMap E_C Q.obj
          (((ihom E_C).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op s))).edge =
        ((SSet.Edge.mk' e).map (internalHomVertexMap (E_1 a) Q.obj
          (((ihom (E_1 a)).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((internalHomPrecomp (w1 a) Q.obj).app U s)))).edge := by
      rw [← NatTrans.naturality_apply (internalHomPrecomp (w1 a) Q.obj)
        (SimplexCategory.const ⦋0⦌ U.unop i).op s,
        internalHomVertexMap_precomp (w1 a)]
      rfl
    exact edgeIsEquivalence_of_edge_eq' hmap_eq hinv_e
  let evalW : (relativeInternalHom W_C Q.obj : SSet.{max u v}) ⟶
      ∏ᶜ fun a ↦ (relativeInternalHom (allEdges (E_1 a)) Q.obj : SSet.{max u v}) :=
    Limits.Pi.lift fun a ↦ SSet.Subcomplex.lift
      ((relativeInternalHom W_C Q.obj).ι ≫ internalHomPrecomp (w1 a) Q.obj)
      (by rintro U _ ⟨s, rfl⟩; exact hw1_mem a s)
  let inclAll : (∏ᶜ fun a ↦ (relativeInternalHom (allEdges (E_1 a)) Q.obj : SSet.{max u v})) ⟶
      (∏ᶜ fun a ↦ (ihom (E_1 a)).obj Q.obj) :=
    Limits.Pi.map fun a ↦ (relativeInternalHom (allEdges (E_1 a)) Q.obj).ι
  have hevalW_comm : evalW ≫ inclAll =
      (relativeInternalHom W_C Q.obj).ι ≫
        Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj) := by
    apply Limits.Pi.hom_ext
    intro a
    simp [evalW, inclAll]
  have hpb_rel : IsPullback evalW (relativeInternalHom W_C Q.obj).ι inclAll
      (Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj)) := by
    refine ⟨⟨hevalW_comm⟩, ⟨PullbackCone.IsLimit.mk hevalW_comm ?_ ?_ ?_ ?_⟩⟩
    · intro s
      refine SSet.Subcomplex.lift s.snd ?_
      rintro U _ ⟨x, rfl⟩
      intro i e he
      -- `he : (relativeNerveEdgeMarking R).marked (p_C.app (op ⦋1⦌) e)`
      rcases he with ⟨X, Y, f, hf, he_eq⟩
      let a : WeakEquivalenceArrow C R := ⟨X, Y, f, hf⟩
      -- Lift `e` to an edge `e₁` of `E_1 a` along `hpb_w1 a`.
      have hcomm_e : (𝟙 (Δ[1] : SSet.{max u v})) ≫ R.weakArrowSimplex a =
          SSet.yonedaEquiv.symm e ≫ p_C := by
        rw [Category.id_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
        change (CategoryTheory.nerve.edgeMk a.hom).edge = p_C.app (op ⦋1⦌) e
        exact he_eq.symm
      let e₁_map : (Δ[1] : SSet.{max u v}) ⟶ E_1 a :=
        (hpb_w1 a).lift (𝟙 _) (SSet.yonedaEquiv.symm e) hcomm_e
      let e₁ : (E_1 a) _⦋1⦌ := SSet.yonedaEquiv e₁_map
      have he₁_w1 : (w1 a).app (op ⦋1⦌) e₁ = e := by
        have h := congrArg SSet.yonedaEquiv ((hpb_w1 a).lift_snd (𝟙 _) (SSet.yonedaEquiv.symm e) hcomm_e)
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply] at h
        exact h
      -- Use the fact that `(internalHomPrecomp (w1 a) Q.obj).app U (s.snd.app U x)` lies in
      -- `relativeInternalHom (allEdges (E_1 a)) Q.obj`.
      let y := (Limits.Pi.π (fun a ↦ (relativeInternalHom (allEdges (E_1 a)) Q.obj : SSet.{max u v}))
        a).app U (s.fst.app U x)
      have hc := congrArg (fun k ↦ k.app U x)
        (congrArg (fun k ↦ k ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a) s.condition)
      have hy : y.1 = (internalHomPrecomp (w1 a) Q.obj).app U (s.snd.app U x) := by
        simp only [Category.assoc, inclAll, Limits.Pi.map_π, Limits.Pi.lift_comp_π,
          NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
        exact hc
      have hy_mem := y.2
      rw [hy] at hy_mem
      have hinv_e₁ := hy_mem i e₁ trivial
      have hmap_eq : ((SSet.Edge.mk' e₁).map (internalHomVertexMap (E_1 a) Q.obj
          (((ihom (E_1 a)).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
            ((internalHomPrecomp (w1 a) Q.obj).app U (s.snd.app U x))))).edge =
          ((SSet.Edge.mk' e).map (internalHomVertexMap E_C Q.obj
            (((ihom E_C).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op
              (s.snd.app U x)))).edge := by
        rw [← NatTrans.naturality_apply (internalHomPrecomp (w1 a) Q.obj)
          (SimplexCategory.const ⦋0⦌ U.unop i).op (s.snd.app U x),
          internalHomVertexMap_precomp (w1 a)]
        change ((internalHomVertexMap E_C Q.obj _).app (op ⦋1⦌)) ((w1 a).app (op ⦋1⦌) e₁) = _
        rw [he₁_w1]
        rfl
      exact edgeIsEquivalence_of_edge_eq' hmap_eq hinv_e₁
    · intro s
      apply Limits.Pi.hom_ext
      intro a
      apply (cancel_mono (relativeInternalHom (allEdges (E_1 a)) Q.obj).ι).1
      have hc := congrArg (fun k ↦ k ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a) s.condition
      simp only [Category.assoc, evalW, inclAll,
        SSet.Subcomplex.lift_ι, Limits.Pi.map_π,
        Limits.Pi.lift_comp_π] at hc ⊢
      exact hc.symm
    · intro s
      exact SSet.Subcomplex.lift_ι _ _
    · intro s m _ hm
      apply (cancel_mono (relativeInternalHom W_C Q.obj).ι).1
      rw [hm, SSet.Subcomplex.lift_ι]
  -- Step 5: Obtain the pullback square with `comp` on the right and `Pi.map singleInterval...` on the bottom.
  let piComp : (∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj) ⟶
      (∏ᶜ fun a ↦ (relativeInternalHom (allEdges (E_1 a)) Q.obj : SSet.{max u v})) :=
    Limits.Pi.map fun a ↦ singleIntervalLeftFibrationComparison (qJ a) (j1 a) Q
  have hpiComp_incl : piComp ≫ inclAll =
      Limits.Pi.map (fun a ↦ internalHomPrecomp (j1 a) Q.obj) := by
    apply Limits.Pi.hom_ext
    intro a
    simp [piComp, inclAll, singleIntervalLeftFibrationComparison]
  have hcomp_incl : comp ≫ (relativeInternalHom W_C Q.obj).ι =
      internalHomPrecomp pull_C Q.obj :=
    internalHomPrecompToRelative_comp_inclusion W_C pull_C Q.obj hinv
  have hcomposite : IsPullback
      (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom)
      (comp ≫ (relativeInternalHom W_C Q.obj).ι)
      (piComp ≫ inclAll)
      (Limits.Pi.lift (fun a ↦ internalHomPrecomp (w1 a) Q.obj)) := by
    simpa only [hcomp_incl, hpiComp_incl] using hpb_prod
  have hdesired : (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom) ≫ piComp = comp ≫ evalW := by
    apply Limits.Pi.hom_ext
    intro a
    apply (cancel_mono (relativeInternalHom (allEdges (E_1 a)) Q.obj).ι).1
    have hc := congrArg (fun k ↦ k ≫ Limits.Pi.π (fun a ↦ (ihom (E_1 a)).obj Q.obj) a) hcomposite.w
    simpa only [Category.assoc, inclAll, Limits.Pi.map_π, evalW,
      Limits.Pi.lift_comp_π_assoc, SSet.Subcomplex.lift_ι, Limits.Pi.lift_comp_π] using hc
  have hpb_final : IsPullback
      (internalHomPrecomp pull_J Q.obj ≫ isoHomJ.hom)
      comp
      piComp
      evalW :=
    hcomposite.of_bot hdesired hpb_rel
  -- Step 6: `piComp` is a `QCatIsofibration` and `IsBicategoricalEquivalence`, so `comp` is too.
  have : ∀ a, SSet.Quasicategory ((ihom (E_J a)).obj Q.obj) := fun _ ↦ inferInstance
  have : ∀ a, SSet.Quasicategory
      (relativeInternalHom (allEdges (E_1 a)) Q.obj : SSet.{max u v}) := fun a ↦
    relativeInternalHom_quasicategory_of_quasicategory (allEdges (E_1 a))
  have : SSet.Quasicategory (∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj) := quasicategory_pi _
  have : SSet.Quasicategory
      (∏ᶜ fun a ↦ (relativeInternalHom (allEdges (E_1 a)) Q.obj : SSet.{max u v})) :=
    quasicategory_pi _
  have : SSet.Quasicategory (relativeInternalHom W_C Q.obj : SSet.{max u v}) :=
    relativeInternalHom_quasicategory_of_quasicategory W_C
  have hpi_iso : QCatIsofibration piComp :=
    qcatIsofibration_piMap _ (fun a ↦
      singleInterval_leftFibration_comparison_qcatIsofibration (hpb_j1 a) Q)
  have hpi_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk piComp :
        (⟨∏ᶜ fun a ↦ (ihom (E_J a)).obj Q.obj, inferInstance⟩ : SSet.QCat.{max u v}) ⟶
        ⟨∏ᶜ fun a ↦ (relativeInternalHom (allEdges (E_1 a)) Q.obj : SSet.{max u v}), inferInstance⟩) :=
    isBicategoricalEquivalence_piMap _ (fun a ↦
      singleInterval_leftFibration_comparison_isBicategoricalEquivalence (hpb_j1 a) Q)
  exact isBicategoricalEquivalence_fst_of_isPullback_isofibration hpb_final.flip hpi_iso hpi_eq

end EquivalenceForcingPushoutGluing

/-! ## Section 4 (Part C2): Dependent-product lifting adjunction & inner-anodyne base change -/

section InnerAnodyneBaseChange

/-- Canonical isomorphism `E ⊗ L ≅ pullback (CartesianMonoidalCategory.fst B L) p` for
`p : E ⟶ B`. -/
private def tensorPullbackFstIso {E B L : SSet.{u}} (p : E ⟶ B) :
    E ⊗ L ≅ pullback (CartesianMonoidalCategory.fst B L) p where
  hom := pullback.lift (p ▷ L) (CartesianMonoidalCategory.fst E L) (by simp)
  inv := CartesianMonoidalCategory.lift (pullback.snd _ p)
    (pullback.fst _ p ≫ CartesianMonoidalCategory.snd B L)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [pullback.condition]
      · simp
    · simp

/-- Canonical isomorphism `pullback i p ⊗ L ≅ pullback (CartesianMonoidalCategory.fst A L ≫ i) p`. -/
private def pullbackTensorFstIso {E B A L : SSet.{u}} (p : E ⟶ B) (i : A ⟶ B) :
    pullback i p ⊗ L ≅ pullback (CartesianMonoidalCategory.fst A L ≫ i) p where
  hom := pullback.lift (pullback.fst i p ▷ L)
    (CartesianMonoidalCategory.fst (pullback i p) L ≫ pullback.snd i p)
    (by simp [Category.assoc, pullback.condition])
  inv := CartesianMonoidalCategory.lift
    (pullback.lift (pullback.fst _ p ≫ CartesianMonoidalCategory.fst A L) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition))
    (pullback.fst _ p ≫ CartesianMonoidalCategory.snd A L)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp

/-- Lifting adjunction for the dependent product `pStarProdProj p Q : pStarProd p Q ⟶ B`:
if `i □ j` has the left lifting property against `pStarProdProj p Q`, then `j` has the left
lifting property against `internalHomPrecomp (pullback.snd i p) Q`. -/
theorem hasLiftingProperty_internalHomPrecomp_pullback_of_pushoutProduct
    {E B A K L Q : SSet.{u}} (p : E ⟶ B) (i : A ⟶ B) (j : K ⟶ L)
    (hlift : HasLiftingProperty (Arrow.mk i □ Arrow.mk j).hom (pStarProdProj p Q)) :
    HasLiftingProperty j (internalHomPrecomp (pullback.snd i p) Q) := by
  constructor
  intro u v sq
  let sqPP := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hι_eq : sqPP.ι = (Arrow.mk i □ Arrow.mk j).hom := rfl
  -- Build the two maps into `pStarProd p Q` over `B ⊗ K` and `A ⊗ L`.
  let πBK : B ⊗ K ⟶ B := CartesianMonoidalCategory.fst B K
  let πBL : B ⊗ L ⟶ B := CartesianMonoidalCategory.fst B L
  let πAL : A ⊗ L ⟶ B := CartesianMonoidalCategory.fst A L ≫ i
  let πAK : A ⊗ K ⟶ B := CartesianMonoidalCategory.fst A K ≫ i
  let uOver : { g : B ⊗ K ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = πBK } :=
    (pStarProdEquiv p Q πBK).symm ((tensorPullbackFstIso (L := K) p).inv ≫ MonoidalClosed.uncurry u)
  let vOver : { g : A ⊗ L ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = πAL } :=
    (pStarProdEquiv p Q πAL).symm ((pullbackTensorFstIso (L := L) p i).inv ≫ MonoidalClosed.uncurry v)
  -- Verify `(i ▷ K) ≫ uOver.1 = (A ◁ j) ≫ vOver.1` using `pStarProdEquiv_natural` and `sq.w`.
  have hcompat : (i ▷ K) ≫ uOver.1 = (A ◁ j) ≫ vOver.1 := by
    have h1 : (i ▷ K) ≫ πBK = πAK := by simp [πBK, πAK]
    have h2 : (A ◁ j) ≫ πAL = πAK := by simp [πAL, πAK]
    let lhs : { g : A ⊗ K ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = πAK } :=
      ⟨(i ▷ K) ≫ uOver.1, by rw [Category.assoc, uOver.2, h1]⟩
    let rhs : { g : A ⊗ K ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = πAK } :=
      ⟨(A ◁ j) ≫ vOver.1, by rw [Category.assoc, vOver.2, h2]⟩
    suffices hsub : lhs = rhs from congrArg Subtype.val hsub
    apply (pStarProdEquiv p Q πAK).injective
    rw [pStarProdEquiv_natural p Q (i ▷ K) h1 uOver,
      pStarProdEquiv_natural p Q (A ◁ j) h2 vOver]
    dsimp only [uOver, vOver]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hsq_un := congrArg MonoidalClosed.uncurry sq.w
    rw [uncurry_comp_internalHomPrecomp, MonoidalClosed.uncurry_natural_left] at hsq_un
    have hpull1 : pullback.lift (pullback.fst πAK p ≫ (i ▷ K)) (pullback.snd πAK p)
        (by rw [Category.assoc, h1]; exact pullback.condition) ≫
        (tensorPullbackFstIso (L := K) p).inv =
        (pullbackTensorFstIso (L := K) p i).inv ≫ (pullback.snd i p ▷ K) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [tensorPullbackFstIso, pullbackTensorFstIso, πAK]
    have hpull2 : pullback.lift (pullback.fst πAK p ≫ (A ◁ j)) (pullback.snd πAK p)
        (by rw [Category.assoc, h2]; exact pullback.condition) ≫
        (pullbackTensorFstIso (L := L) p i).inv =
        (pullbackTensorFstIso (L := K) p i).inv ≫ (pullback i p ◁ j) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply pullback.hom_ext <;> simp [pullbackTensorFstIso, πAK]
      · simp [pullbackTensorFstIso, πAK]
    rw [← Category.assoc, hpull1, Category.assoc,
      ← Category.assoc _ (pullbackTensorFstIso (L := L) p i).inv, hpull2, Category.assoc, hsq_un]
  -- Descend to the pushout `sqPP.X₀` and lift along `sqPP.ι`.
  let w := sqPP.isPushout.desc uOver.1 vOver.1 hcompat
  have hw_proj : w ≫ pStarProdProj p Q = sqPP.ι ≫ πBL := by
    apply sqPP.isPushout.hom_ext
    · rw [← Category.assoc, sqPP.isPushout.inl_desc, uOver.2,
        ← Category.assoc, sqPP.inl_ι]
      simp [πBK, πBL]
    · rw [← Category.assoc, sqPP.isPushout.inr_desc, vOver.2,
        ← Category.assoc, sqPP.inr_ι]
      simp [πAL, πBL]
  have hsq_pp : CommSq w (Arrow.mk i □ Arrow.mk j).hom (pStarProdProj p Q) πBL := ⟨hw_proj⟩
  let L' : B ⊗ L ⟶ pStarProd p Q := hsq_pp.lift
  have hL'_left : sqPP.ι ≫ L' = w := hsq_pp.fac_left
  have hL'_right : L' ≫ pStarProdProj p Q = πBL := hsq_pp.fac_right
  -- Convert `L'` back to `ℓ : L ⟶ (ihom E).obj Q`.
  let ℓ : L ⟶ (ihom E).obj Q :=
    MonoidalClosed.curry ((tensorPullbackFstIso (L := L) p).hom ≫
      pStarProdEquiv p Q πBL ⟨L', hL'_right⟩)
  refine ⟨⟨{
    l := ℓ
    fac_left := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have hBK_L : (B ◁ j) ≫ L' = uOver.1 := by
        change ((curriedTensor SSet).obj B).map j ≫ L' = uOver.1
        rw [← sqPP.inl_ι, Category.assoc, hL'_left, sqPP.isPushout.inl_desc]
      have hBK_eq : (⟨(B ◁ j) ≫ L', by rw [Category.assoc, hL'_right]; simp [πBL, πBK]⟩ :
          { g : B ⊗ K ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = πBK }) = uOver :=
        Subtype.ext hBK_L
      have hBK_proj : (B ◁ j) ≫ πBL = πBK := by simp [πBL, πBK]
      have hnat := pStarProdEquiv_natural p Q (B ◁ j) hBK_proj ⟨L', hL'_right⟩
      rw [hBK_eq] at hnat
      dsimp only [uOver] at hnat
      rw [Equiv.apply_symm_apply] at hnat
      have hpull : (tensorPullbackFstIso (L := K) p).hom ≫
          pullback.lift (pullback.fst πBK p ≫ (B ◁ j)) (pullback.snd πBK p)
            (by rw [Category.assoc]; simp [πBK, pullback.condition]) =
          (E ◁ j) ≫ (tensorPullbackFstIso (L := L) p).hom := by
        apply pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp [tensorPullbackFstIso, πBK]
        · simp [tensorPullbackFstIso, πBK]
      have h2 := congrArg ((tensorPullbackFstIso (L := K) p).hom ≫ ·) hnat
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, hpull, Category.assoc] at h2
      exact h2.symm
    fac_right := by
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_comp_internalHomPrecomp, MonoidalClosed.uncurry_curry]
      have hAL_L : (i ▷ L) ≫ L' = vOver.1 := by
        change ((curriedTensor SSet).map i).app L ≫ L' = vOver.1
        rw [← sqPP.inr_ι, Category.assoc, hL'_left, sqPP.isPushout.inr_desc]
      have hAL_eq : (⟨(i ▷ L) ≫ L', by rw [Category.assoc, hL'_right]; simp [πBL, πAL]⟩ :
          { g : A ⊗ L ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = πAL }) = vOver :=
        Subtype.ext hAL_L
      have hAL_proj : (i ▷ L) ≫ πBL = πAL := by simp [πBL, πAL]
      have hnat := pStarProdEquiv_natural p Q (i ▷ L) hAL_proj ⟨L', hL'_right⟩
      rw [hAL_eq] at hnat
      dsimp only [vOver] at hnat
      rw [Equiv.apply_symm_apply] at hnat
      have hpull : (pullbackTensorFstIso (L := L) p i).hom ≫
          pullback.lift (pullback.fst πAL p ≫ (i ▷ L)) (pullback.snd πAL p)
            (by rw [Category.assoc]; simp [πAL, pullback.condition]) =
          (pullback.snd i p ▷ L) ≫ (tensorPullbackFstIso (L := L) p).hom := by
        apply pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · simp [tensorPullbackFstIso, pullbackTensorFstIso, πAL, pullback.condition]
          · simp [tensorPullbackFstIso, pullbackTensorFstIso, πAL]
        · simp [tensorPullbackFstIso, pullbackTensorFstIso, πAL]
      have h2 := congrArg ((pullbackTensorFstIso (L := L) p i).hom ≫ ·) hnat
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, hpull, Category.assoc] at h2
      exact h2.symm
  }⟩⟩

/-- If `pStarProdProj p Q.obj` is an inner fibration, then pulling back any inner anodyne map
`i : A ⟶ B` along `p : E ⟶ B` induces a bicategorical equivalence on `Fun(-, Q)`. -/
theorem innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence_of_innerFibration
    {E B A : SSet.{u}} (p : E ⟶ B) {i : A ⟶ B}
    (hi : SSet.innerAnodyneExtensions i) (Q : SSet.QCat.{u})
    (hpstar : SSet.InnerFibration (pStarProdProj p Q.obj)) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd i p) Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶
          internalHomQCat (pullback i p) Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  apply monoRLP_isBicategoricalEquivalence
  intro K L j hj
  have hj_mono : Mono j := (monomorphisms.iff j).1 hj
  have hbox : SSet.innerAnodyneExtensions (Arrow.mk i □ Arrow.mk j).hom :=
    innerAnodyneCartesianPushoutProduct i j hi hj_mono
  have hlift : HasLiftingProperty (Arrow.mk i □ Arrow.mk j).hom (pStarProdProj p Q.obj) :=
    hbox _ hpstar.mem
  exact hasLiftingProperty_internalHomPrecomp_pullback_of_pushoutProduct p i j hlift

/-- Any `QCatIsofibration` that is also a bicategorical equivalence is surjective on vertices. -/
theorem surjective_vertices_of_qcatIsofibration_of_isBicategoricalEquivalence
    {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (f : X ⟶ Y) (hf_iso : QCatIsofibration f)
    (hf_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk f : (⟨X, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Y, inferInstance⟩)) :
    Function.Surjective (f.app (op ⦋0⦌)) := by
  intro y
  let e_eq := hf_eq.choose
  have he_eq : e_eq.hom = ObjectProperty.homMk f := hf_eq.choose_spec
  let x₀ : X _⦋0⦌ := e_eq.inv.hom.app (op ⦋0⦌) y
  let ε := internalHomEdgeOfTwoIso e_eq.counit
  have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e_eq.counit
  let eY : SSet.Edge (f.app (op ⦋0⦌) x₀) y :=
    SSet.Edge.castEndpoints
      (by
        change f.app (op ⦋0⦌) x₀ = (e_eq.inv ≫ e_eq.hom).hom.app (op ⦋0⦌) y
        rw [he_eq]; rfl)
      rfl
      (internalHomEdgeApp ε y)
  have heY : EdgeIsEquivalence eY :=
    (internalHomEdgeApp_isEquivalence ε hε y).castEndpoints _ _
  obtain ⟨φ, hφ_incl, hφ_0, hφ_1⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence eY heY
  have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} f := hf_iso.liftEquivInterval
  have hsq : CommSq (SSet.yonedaEquiv.symm x₀) equivalenceIntervalZeroInclusion.{u} f φ := by
    constructor
    rw [hφ_0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
  let ψ : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ X := hsq.lift
  refine ⟨SSet.yonedaEquiv (equivalenceIntervalOneInclusion.{u} ≫ ψ), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hsq.fac_right, hφ_1,
    SSet.yonedaEquiv.apply_symm_apply]

/-- Reduction of `SSet.InnerFibration (pStarProdProj p Q.obj)` to showing that pulling back any
inner horn `Λ[n, k] ↪ Δ[n]` along any `LeftFibration q : E' ⟶ Δ[n]` induces a bicategorical
equivalence on `Fun(-, Q)`. -/
theorem pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (Q : SSet.QCat.{u})
    (hhorn : ∀ (n : ℕ) (k : Fin (n + 1)) (_ : 0 < k) (_ : k < Fin.last n)
      {E' : SSet.{u}} (q : E' ⟶ (Δ[n] : SSet.{u})) [LeftFibration q],
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn n k).ι q) Q.obj) :
          internalHomQCat E' Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn n k).ι q) Q.obj inferInstance)) :
    SSet.InnerFibration (pStarProdProj p Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  refine ⟨fun {X Y} m hm ↦ ?_⟩
  cases hm with
  | @intro n k hk0 hkn =>
  constructor
  intro f g sq
  let E' := pullback g p
  let q : E' ⟶ (Δ[n + 2] : SSet.{u}) := pullback.fst g p
  have : LeftFibration q := leftFibration_of_isPullback (IsPullback.of_hasPullback g p)
  have : Mono (pullback.snd (SSet.horn (n + 2) k).ι q) := inferInstance
  -- Identify `pullback ((SSet.horn (n + 2) k).ι ≫ g) p ≅ pullback (SSet.horn (n + 2) k).ι q`.
  let isoPB : pullback ((SSet.horn (n + 2) k).ι ≫ g) p ≅ pullback (SSet.horn (n + 2) k).ι q :=
    { hom := pullback.lift (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ (SSet.horn (n + 2) k).ι) (pullback.snd _ p)
          (by rw [Category.assoc]; exact pullback.condition))
        (by simp [q])
      inv := pullback.lift (pullback.fst _ q) (pullback.snd _ q ≫ pullback.snd g p)
        (by rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [q, pullback.condition]
          · simp [q] }
  let fHat : pullback (SSet.horn (n + 2) k).ι q ⟶ Q.obj :=
    isoPB.inv ≫ pStarProdEquiv p Q.obj ((SSet.horn (n + 2) k).ι ≫ g) ⟨f, sq.w⟩
  -- `internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj` is a `QCatIsofibration`
  -- and a bicategorical equivalence, hence surjective on vertices.
  have hf_iso : QCatIsofibration (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    qcatIsofibration_functorQCatRestriction (pullback.snd (SSet.horn (n + 2) k).ι q) Q
  have hf_eq := hhorn (n + 2) k hk0 hkn q
  have hsurj := surjective_vertices_of_qcatIsofibration_of_isBicategoricalEquivalence
    (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) hf_iso hf_eq
  obtain ⟨v, hv⟩ := hsurj (SSet.unitHomEquiv _ (MonoidalClosed.curry' fHat))
  let lHat : E' ⟶ Q.obj := internalHomVertexMap E' Q.obj v
  have hlHat_ext : pullback.snd (SSet.horn (n + 2) k).ι q ≫ lHat = fHat := by
    rw [← internalHomVertexMap_precomp (pullback.snd (SSet.horn (n + 2) k).ι q) v]
    change internalHomVertexMap _ Q.obj
      ((internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj).app (op ⦋0⦌) v) = fHat
    rw [hv, internalHomVertexMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  let lOver := (pStarProdEquiv p Q.obj g).symm lHat
  refine ⟨⟨{
    l := lOver.1
    fac_left := by
      have hsub : (⟨(SSet.horn (n + 2) k).ι ≫ lOver.1,
          by rw [Category.assoc, lOver.2]⟩ :
          { h : (Λ[n + 2, k] : SSet.{u}) ⟶ pStarProd p Q.obj //
            h ≫ pStarProdProj p Q.obj = (SSet.horn (n + 2) k).ι ≫ g }) = ⟨f, sq.w⟩ := by
        apply (pStarProdEquiv p Q.obj ((SSet.horn (n + 2) k).ι ≫ g)).injective
        rw [pStarProdEquiv_natural p Q.obj (SSet.horn (n + 2) k).ι rfl lOver]
        dsimp only [lOver]
        rw [Equiv.apply_symm_apply]
        have hcomp : pullback.lift (pullback.fst _ p ≫ (SSet.horn (n + 2) k).ι) (pullback.snd _ p)
            (by rw [Category.assoc]; exact pullback.condition) =
            isoPB.hom ≫ pullback.snd (SSet.horn (n + 2) k).ι q := by
          apply pullback.hom_ext <;> simp [isoPB]
        rw [hcomp, Category.assoc, hlHat_ext]
        simp [fHat]
      exact congrArg Subtype.val hsub
    fac_right := lOver.2
  }⟩⟩

end InnerAnodyneBaseChange

section FiberwiseLeftFibrationEquivalence

open CategoryTheory.MorphismProperty

private lemma endpointVertex_comp_eq {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    endpointVertex X x ≫ f = endpointVertex Y (f.app (op ⦋0⦌) x) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  change f.app U (X.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x) =
    Y.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (f.app (op ⦋0⦌) x)
  exact NatTrans.naturality_apply f (SimplexCategory.const U.unop ⦋0⦌ 0).op x

private lemma internalHomEdgeEval₀_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₀ Y =
      internalHomEdgeEval₀ X ≫ f := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro g
  let v0 : (Δ[1] : SSet.{u}).obj U :=
    (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0
  have hnat := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj X ⟶ Y ↦
      φ.app U (v0, g))
    ((ihom.ev (Δ[1] : SSet.{u})).naturality f)
  exact hnat

private lemma internalHomEdgeEval₁_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ internalHomEdgeEval₁ Y =
      internalHomEdgeEval₁ X ≫ f := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro g
  let v1 : (Δ[1] : SSet.{u}).obj U :=
    (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1
  have hnat := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj X ⟶ Y ↦
      φ.app U (v1, g))
    ((ihom.ev (Δ[1] : SSet.{u})).naturality f)
  exact hnat

private lemma horn10_ι_app_eq (U : SimplexCategoryᵒᵖ)
    (z : (Λ[1, (0 : Fin 2)] : SSet.{u}).obj U) :
    (SSet.horn.{u} 1 (0 : Fin 2)).ι.app U z =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
  apply SSet.stdSimplex.ext; intro i
  have hz := (SSet.mem_horn_iff_notMem_range z.1 (0 : Fin 2)).1 z.2
  rcases hz with ⟨j, hjne, hjnot⟩
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  have hne : (SSet.stdSimplex.objEquiv z.1).toOrderHom i ≠ 1 := fun heq ↦ hjnot ⟨i, heq⟩
  have hlt : ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).val < 2 :=
    ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).isLt
  have hne' : ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).val ≠ 1 := fun hv ↦
    hne (Fin.ext hv)
  have hval : ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).val = 0 := by omega
  exact Fin.ext hval

private def edgeSourceFiberMap {E B : SSet.{u}} (p : E ⟶ B) (x : E _⦋0⦌) :
    edgeSourceFiber E x ⟶ edgeSourceFiber B (p.app (op ⦋0⦌) x) :=
  pullback.lift
    (pullback.fst (endpointVertex E x) (internalHomEdgeEval₀ E))
    (edgeSourceFiberToHom E x ≫ (ihom (Δ[1] : SSet.{u})).map p)
    (by
      rw [Category.assoc, internalHomEdgeEval₀_naturality, ← Category.assoc]
      change pullback.fst (endpointVertex E x) (internalHomEdgeEval₀ E) ≫
          endpointVertex B (p.app (op ⦋0⦌) x) =
        (pullback.snd (endpointVertex E x) (internalHomEdgeEval₀ E) ≫
          internalHomEdgeEval₀ E) ≫ p
      rw [← pullback.condition, Category.assoc, endpointVertex_comp_eq])

private lemma edgeSourceFiberMap_comp_target {E B : SSet.{u}} (p : E ⟶ B) (x : E _⦋0⦌) :
    edgeSourceFiberMap p x ≫ edgeSourceFiberTarget B (p.app (op ⦋0⦌) x) =
      edgeSourceFiberTarget E x ≫ p := by
  dsimp only [edgeSourceFiberMap, edgeSourceFiberTarget, edgeSourceFiberToHom]
  rw [pullback.lift_snd_assoc, Category.assoc, internalHomEdgeEval₁_naturality, Category.assoc]

private lemma edgeSourceFiberMap_mem_monomorphisms_rlp
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (x : E _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (edgeSourceFiberMap p x) := by
  intro K L j hj
  have : Mono j := (monomorphisms.iff j).1 hj
  constructor
  intro u v sq
  let sqPP := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (SSet.horn.{u} 1 (0 : Fin 2)).ι j
  let uHat : (Δ[1] : SSet.{u}) ⊗ K ⟶ E :=
    MonoidalClosed.uncurry (u ≫ edgeSourceFiberToHom E x)
  let vHat : (Δ[1] : SSet.{u}) ⊗ L ⟶ B :=
    MonoidalClosed.uncurry (v ≫ edgeSourceFiberToHom B (p.app (op ⦋0⦌) x))
  let cL : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ L ⟶ E :=
    toDeltaZero _ ≫ endpointVertex E x
  have hcompat : ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ K) ≫ uHat =
      ((Λ[1, (0 : Fin 2)] : SSet.{u}) ◁ j) ≫ cL := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change ((ihom.ev (Δ[1] : SSet.{u})).app E).app U
        ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U z.1,
          (edgeSourceFiberToHom E x).app U (u.app U z.2)) =
      (endpointVertex E x).app U
        ((toDeltaZero ((Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ L)).app U (z.1, j.app U z.2))
    rw [horn10_ι_app_eq]
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (pullback.condition (f := endpointVertex E x) (g := internalHomEdgeEval₀ E)) U)
      (u.app U z.2)
    have hpt : (pullback.fst (endpointVertex E x) (internalHomEdgeEval₀ E)).app U (u.app U z.2) =
        (toDeltaZero ((Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ L)).app U (z.1, j.app U z.2) := by
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [← hpt]
    exact hcond.symm
  let w : sqPP.pt ⟶ E := sqPP.isPushout.desc uHat cL hcompat
  have hw_comm : w ≫ p = sqPP.ι ≫ vHat := by
    apply sqPP.isPushout.hom_ext
    · rw [← Category.assoc, sqPP.isPushout.inl_desc, ← Category.assoc, sqPP.inl_ι]
      change uHat ≫ p = ((Δ[1] : SSet.{u}) ◁ j) ≫ vHat
      dsimp only [uHat, vHat]
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left]
      congr 1
      have hsq := congrArg (· ≫ edgeSourceFiberToHom B (p.app (op ⦋0⦌) x)) sq.w
      dsimp only [edgeSourceFiberMap, edgeSourceFiberToHom] at hsq
      rw [Category.assoc, pullback.lift_snd] at hsq
      dsimp only [edgeSourceFiberToHom]
      simpa only [Category.assoc] using hsq
    · rw [← Category.assoc, sqPP.isPushout.inr_desc, ← Category.assoc, sqPP.inr_ι]
      change cL ≫ p = ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ L) ≫ vHat
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change p.app U ((endpointVertex E x).app U ((toDeltaZero _).app U z)) =
        ((ihom.ev (Δ[1] : SSet.{u})).app B).app U
          ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U z.1,
            (edgeSourceFiberToHom B (p.app (op ⦋0⦌) x)).app U (v.app U z.2))
      rw [horn10_ι_app_eq]
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (pullback.condition (f := endpointVertex B (p.app (op ⦋0⦌) x))
            (g := internalHomEdgeEval₀ B)) U)
        (v.app U z.2)
      have hpt : (toDeltaZero _).app U z =
          (pullback.fst (endpointVertex B (p.app (op ⦋0⦌) x))
            (internalHomEdgeEval₀ B)).app U (v.app U z.2) := by
        apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [hpt]
      have hev := ConcreteCategory.congr_hom
        (NatTrans.congr_app (endpointVertex_comp_eq p x) U)
        ((pullback.fst (endpointVertex B (p.app (op ⦋0⦌) x))
          (internalHomEdgeEval₀ B)).app U (v.app U z.2))
      exact hev.trans hcond
  have hAnod : leftAnodyneExtensions sqPP.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sqPP
      (horn_ι_mem_leftAnodyneExtensions (by decide : (0 : Fin 2) < Fin.last 1))
  have : HasLiftingProperty sqPP.ι p := leftAnodyneExtensions_hasLiftingProperty hAnod
  have hsq : CommSq w sqPP.ι p vHat := ⟨hw_comm⟩
  let L' : (Δ[1] : SSet.{u}) ⊗ L ⟶ E := hsq.lift
  have hL'_u : ((Δ[1] : SSet.{u}) ◁ j) ≫ L' = uHat := by
    change ((curriedTensor SSet.{u}).obj (Δ[1] : SSet.{u})).map j ≫ L' = uHat
    rw [← sqPP.inl_ι, Category.assoc, hsq.fac_left, sqPP.isPushout.inl_desc]
  have hL'_c : ((SSet.horn.{u} 1 (0 : Fin 2)).ι ▷ L) ≫ L' = cL := by
    change ((curriedTensor SSet.{u}).map (SSet.horn.{u} 1 (0 : Fin 2)).ι).app L ≫ L' = cL
    rw [← sqPP.inr_ι, Category.assoc, hsq.fac_left, sqPP.isPushout.inr_desc]
  have hL'_p : L' ≫ p = vHat := hsq.fac_right
  have hcondL : toDeltaZero L ≫ endpointVertex E x =
      MonoidalClosed.curry L' ≫ internalHomEdgeEval₀ E := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    let z0 : (Λ[1, (0 : Fin 2)] : SSet.{u}).obj U :=
      ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, by
        apply (SSet.mem_horn_iff_notMem_range _ (0 : Fin 2)).2
        refine ⟨1, by decide, ?_⟩
        rintro ⟨i, hi⟩
        change (0 : Fin 2) = 1 at hi
        exact absurd (congrArg Fin.val hi) (by decide)⟩
    have hz := congrArg (fun φ : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ L ⟶ E ↦ φ.app U (z0, y)) hL'_c
    have hL'_ev : L'.app U ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U z0, y) =
        (MonoidalClosed.curry L' ≫ internalHomEdgeEval₀ E).app U y := by
      have hcu := congrArg
        (fun φ : (Δ[1] : SSet.{u}) ⊗ L ⟶ E ↦ φ.app U ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U z0, y))
        (MonoidalClosed.uncurry_curry L')
      rw [horn10_ι_app_eq] at hcu ⊢
      exact hcu.symm
    have hpt : (toDeltaZero L).app U y =
        (toDeltaZero ((Λ[1, (0 : Fin 2)] : SSet.{u}) ⊗ L)).app U (z0, y) := by
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [← hL'_ev]
    change (endpointVertex E x).app U ((toDeltaZero L).app U y) = _
    rw [hpt]
    exact hz.symm
  let l : L ⟶ edgeSourceFiber E x :=
    pullback.lift (toDeltaZero L) (MonoidalClosed.curry L') hcondL
  refine ⟨⟨{
    l := l
    fac_left := by
      apply pullback.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
        apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · dsimp only [l]
        rw [Category.assoc, pullback.lift_snd]
        change j ≫ MonoidalClosed.curry L' = u ≫ edgeSourceFiberToHom E x
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        exact hL'_u
    fac_right := by
      apply pullback.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
        apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · dsimp only [l, edgeSourceFiberMap, edgeSourceFiberToHom]
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
        exact hL'_p
  }⟩⟩

private def endpointFiberIsoEdgeSourceFiberPullback (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    endpointFiber Q x y ≅ pullback (edgeSourceFiberTarget Q x) (endpointVertex Q y) where
  hom :=
    pullback.lift
      (pullback.lift (toDeltaZero (endpointFiber Q x y))
        (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)) (by
          have hcond := congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
            (pullback.condition (f := endpointPoint Q x y) (g := endpointEvaluation Q))
          simp only [Category.assoc, endpointPoint, endpointEvaluation,
            CartesianMonoidalCategory.lift_fst] at hcond
          have hu := congrArg MonoidalClosed.uncurry hcond
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
          unfold MonoidalClosed.curry' at hu
          rw [MonoidalClosed.uncurry_curry] at hu
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
          have hpt := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, e)) hu
          have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
              (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
            apply SSet.stdSimplex.ext; intro i; rfl
          refine hpt.trans ?_
          change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
              ((SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U),
                (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)).app U e) = _
          rw [h1]; rfl))
      (toDeltaZero (endpointFiber Q x y))
      (by
        dsimp only [edgeSourceFiberTarget, edgeSourceFiberToHom]
        rw [← Category.assoc, pullback.lift_snd]
        have hcond := congrArg (· ≫ CartesianMonoidalCategory.snd _ _)
          (pullback.condition (f := endpointPoint Q x y) (g := endpointEvaluation Q))
        simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_snd] at hcond
        have hu := congrArg MonoidalClosed.uncurry hcond
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hu
        unfold MonoidalClosed.curry' at hu
        rw [MonoidalClosed.uncurry_curry] at hu
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
        have hpt := congrArg (fun φ ↦ φ.app U (SSet.stdSimplex.const 0 0 U, e)) hu
        have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U) =
            (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
          apply SSet.stdSimplex.ext; intro i; rfl
        refine (Eq.trans ?_ hpt.symm)
        change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
            ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1,
              (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)).app U e) =
          ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
            ((SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.const 0 0 U),
              (pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)).app U e)
        rw [h1])
  inv :=
    pullback.lift
      (CartesianMonoidalCategory.toUnit _)
      (pullback.fst (edgeSourceFiberTarget Q x) (endpointVertex Q y) ≫ edgeSourceFiberToHom Q x)
      (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, endpointPoint, endpointEvaluation,
            CartesianMonoidalCategory.lift_fst]
          apply MonoidalClosed.uncurry_injective
          rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
          unfold MonoidalClosed.curry'
          rw [MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          have h1 : (SSet.stdSimplex.δ (1 : Fin 2)).app U z.1 =
              (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
            apply SSet.stdSimplex.ext; intro i
            change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0
            generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
          change (endpointVertex Q x).app U z.1 =
            ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
              ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1,
                (edgeSourceFiberToHom Q x).app U
                  ((pullback.fst (edgeSourceFiberTarget Q x) (endpointVertex Q y)).app U z.2))
          rw [h1]
          have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app
              (pullback.condition (f := endpointVertex Q x) (g := internalHomEdgeEval₀ Q)) U)
            ((pullback.fst (edgeSourceFiberTarget Q x) (endpointVertex Q y)).app U z.2)
          have hz1 : z.1 = (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₀ Q)).app U
              ((pullback.fst (edgeSourceFiberTarget Q x) (endpointVertex Q y)).app U z.2) := by
            apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          rw [hz1]; exact hcond
        · simp only [Category.assoc, endpointPoint, endpointEvaluation,
            CartesianMonoidalCategory.lift_snd]
          apply MonoidalClosed.uncurry_injective
          rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
          unfold MonoidalClosed.curry'
          rw [MonoidalClosed.uncurry_curry]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
          have h1 : (SSet.stdSimplex.δ (0 : Fin 2)).app U z.1 =
              (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
            apply SSet.stdSimplex.ext; intro i
            change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 1
            generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
          change (endpointVertex Q y).app U z.1 =
            ((ihom.ev (Δ[1] : SSet.{u})).app Q).app U
              ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1,
                (edgeSourceFiberToHom Q x).app U
                  ((pullback.fst (edgeSourceFiberTarget Q x) (endpointVertex Q y)).app U z.2))
          rw [h1]
          have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app
              (pullback.condition (f := edgeSourceFiberTarget Q x) (g := endpointVertex Q y)) U)
            z.2
          have hz1 : z.1 = (pullback.snd (edgeSourceFiberTarget Q x) (endpointVertex Q y)).app U
              z.2 := by
            apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          rw [hz1]; exact hcond.symm)
  hom_inv_id := by
    apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · simp [edgeSourceFiberToHom]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
        apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · simp [edgeSourceFiberToHom]
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma isPullback_of_square_pullback_local {C : Type*} [Category C] [HasPullbacks C]
    {U V E B T : C} (f : U ⟶ V) (pU : U ⟶ E) (pV : V ⟶ B) (pE : E ⟶ B) (t : T ⟶ B)
    (hsq : f ≫ pV = pU ≫ pE) :
    let Z := pullback pU (pullback.fst pE t)
    let M := pullback pV t
    let toM : Z ⟶ M :=
      pullback.lift (pullback.fst pU (pullback.fst pE t) ≫ f)
        (pullback.snd pU (pullback.fst pE t) ≫ pullback.snd pE t)
        (by rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc,
          pullback.condition, Category.assoc])
    IsPullback (pullback.fst pU (pullback.fst pE t)) toM f (pullback.fst pV t) := by
  intro Z M toM
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (pullback.fst pU (pullback.fst pE t)) toM (pullback.lift_fst _ _ _).symm)
    fun s ↦ ?_)
  have hE : (s.fst ≫ pU) ≫ pE = (s.snd ≫ pullback.snd pV t) ≫ t := by
    rw [Category.assoc, ← hsq, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
      Category.assoc]
  let sE : s.pt ⟶ pullback pE t :=
    pullback.lift (s.fst ≫ pU) (s.snd ≫ pullback.snd pV t) hE
  refine ⟨pullback.lift s.fst sE (by rw [pullback.lift_fst]), ?_, ?_, ?_⟩
  · exact pullback.lift_fst _ _ _
  · change pullback.lift s.fst sE _ ≫ toM = s.snd
    apply pullback.hom_ext
    · dsimp only [toM]
      simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, pullback.lift_fst, s.condition]
    · dsimp only [toM]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  · intro m hm1 hm2
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app] at m hm1 hm2 ⊢
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; exact hm1
    · rw [pullback.lift_snd]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, ← pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ pU) hm1
      · rw [pullback.lift_snd]
        have h2 := congrArg (· ≫ pullback.snd pV t) hm2
        dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app, toM] at h2
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc] at h2
        exact h2

private lemma isPullback_of_fiber_pullback_local {C : Type*} [Category C] [HasPullbacks C]
    {U E B T P : C} (pU : U ⟶ E) (pE : E ⟶ B) (t : T ⟶ B) (y : P ⟶ E) (yT : P ⟶ T)
    (hy : y ≫ pE = yT ≫ t) :
    let Eb := pullback pE t
    let Z := pullback pU (pullback.fst pE t)
    let yPt : P ⟶ Eb := pullback.lift y yT hy
    let toZ : pullback pU y ⟶ Z :=
      pullback.lift (pullback.fst pU y) (pullback.snd pU y ≫ yPt) (by
        rw [Category.assoc, pullback.lift_fst, pullback.condition])
    IsPullback (pullback.snd pU y) toZ yPt (pullback.snd pU (pullback.fst pE t)) := by
  intro Eb Z yPt toZ
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (pullback.snd pU y) toZ (pullback.lift_snd _ _ _).symm)
    fun s ↦ ?_)
  have hcond : (s.snd ≫ pullback.fst pU (pullback.fst pE t)) ≫ pU = s.fst ≫ y := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← s.condition, Category.assoc]
    exact congrArg (s.fst ≫ ·) (pullback.lift_fst y yT hy)
  let l : s.pt ⟶ pullback pU y := pullback.lift (s.snd ≫ pullback.fst pU (pullback.fst pE t)) s.fst hcond
  refine ⟨l, ?_, ?_, ?_⟩
  · exact pullback.lift_snd _ _ _
  · change l ≫ toZ = s.snd
    apply pullback.hom_ext
    · dsimp only [l, toZ]; simp only [Category.assoc, pullback.lift_fst]
    · dsimp only [l, toZ]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, s.condition]
  · intro m hm1 hm2
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app] at m hm1 hm2 ⊢
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have h := congrArg (· ≫ pullback.fst pU (pullback.fst pE t)) hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app, toZ] at h
      rw [Category.assoc, pullback.lift_fst] at h
      exact h
    · rw [pullback.lift_snd]; exact hm1

private lemma eqToHom_comp_edgeSourceFiberTarget {Q : SSet.{u}} {x y : Q _⦋0⦌} (h : x = y) :
    eqToHom (by rw [h] : edgeSourceFiber Q x = edgeSourceFiber Q y) ≫ edgeSourceFiberTarget Q y =
      edgeSourceFiberTarget Q x := by
  subst h; simp

private lemma edgeSourceFiberMap_comp_eqToHom_rlp {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p]
    (x : E _⦋0⦌) {b : B _⦋0⦌} (hb : p.app (op ⦋0⦌) x = b) :
    (monomorphisms SSet.{u}).rlp
      (edgeSourceFiberMap p x ≫
        eqToHom (by rw [hb] : edgeSourceFiber B (p.app (op ⦋0⦌) x) = edgeSourceFiber B b)) := by
  subst hb
  simpa only [eqToHom_refl, Category.comp_id] using edgeSourceFiberMap_mem_monomorphisms_rlp p x

private lemma edgeSourceFiberMap_comp_eq {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z}
    (hfg : f ≫ g = p) (x : X _⦋0⦌) :
    edgeSourceFiberMap f x ≫ edgeSourceFiberMap g (f.app (op ⦋0⦌) x) ≫
        eqToHom (by rw [← hfg]; rfl : edgeSourceFiber Z (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) =
          edgeSourceFiber Z (p.app (op ⦋0⦌) x)) =
      edgeSourceFiberMap p x := by
  subst hfg
  simp only [eqToHom_refl, Category.comp_id]
  apply pullback.hom_ext
  · simp [edgeSourceFiberMap]
  · simp [edgeSourceFiberMap, edgeSourceFiberToHom]

open HomotopicalAlgebra SSet.modelCategoryQuillen in
private lemma kanComplex_stdSimplex0_local : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

set_option maxHeartbeats 400000 in
/-- **Fiberwise equivalence criterion for left fibrations**: a map `f : E ⟶ E'` of
`LeftFibration`s over a quasicategory `B` is a bicategorical equivalence whenever the induced map
on fibers over every vertex `b : B.obj _⦋0⦌` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_fiberwise_leftFibration_local
    {E E' B : SSet.QCat.{u}} (p : E ⟶ B) (q : E' ⟶ B)
    [LeftFibration p.hom] [LeftFibration q.hom]
    (f : E ⟶ E') (hfq : f.hom ≫ q.hom = p.hom)
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
      have : LeftFibration (pullback.snd p.hom (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback p.hom (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd q.hom (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback q.hom (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback p.hom (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd p.hom (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback q.hom (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd q.hom (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p.hom (endpointVertex B.obj b) ≫ f.hom)
            (pullback.snd p.hom (endpointVertex B.obj b))
            (by rw [Category.assoc, hfq, pullback.condition])) :
          (⟨pullback p.hom (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q.hom (endpointVertex B.obj b), inferInstance⟩)) :
    IsBicategoricalEquivalence f := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory E'.obj := E'.property
  have : SSet.Quasicategory B.obj := B.property
  apply endpointFiberRecognition f
  · -- Essential surjectivity on `hoFunctor`
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨e', rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective y
    let b : B.obj _⦋0⦌ := q.hom.app (op ⦋0⦌) e'
    have : LeftFibration (pullback.snd p.hom (endpointVertex B.obj b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback p.hom (endpointVertex B.obj b)).flip
    have : LeftFibration (pullback.snd q.hom (endpointVertex B.obj b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback q.hom (endpointVertex B.obj b)).flip
    have : SSet.KanComplex (pullback p.hom (endpointVertex B.obj b)) :=
      kanComplex_of_leftFibration (pullback.snd p.hom (endpointVertex B.obj b))
    have : SSet.KanComplex (pullback q.hom (endpointVertex B.obj b)) :=
      kanComplex_of_leftFibration (pullback.snd q.hom (endpointVertex B.obj b))
    let fFibHom : pullback p.hom (endpointVertex B.obj b) ⟶
        pullback q.hom (endpointVertex B.obj b) :=
      pullback.lift (pullback.fst p.hom (endpointVertex B.obj b) ≫ f.hom)
        (pullback.snd p.hom (endpointVertex B.obj b))
        (by rw [Category.assoc, hfq, pullback.condition])
    have hfFib : IsBicategoricalEquivalence
        (ObjectProperty.homMk fFibHom :
          (⟨pullback p.hom (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q.hom (endpointVertex B.obj b), inferInstance⟩) := hfib b
    let e_eq := hfFib.choose
    have he_eq : e_eq.hom = ObjectProperty.homMk fFibHom := hfFib.choose_spec
    let ε := internalHomEdgeOfTwoIso e_eq.counit
    have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e_eq.counit
    let yPt : (Δ[0] : SSet.{u}) ⟶ pullback q.hom (endpointVertex B.obj b) :=
      pullback.lift (SSet.yonedaEquiv.symm e') (𝟙 (Δ[0] : SSet.{u})) (by
        rw [Category.id_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change b = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b
        have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [h]; simp)
    let yFib : (pullback q.hom (endpointVertex B.obj b)) _⦋0⦌ := SSet.yonedaEquiv yPt
    let uFib := e_eq.inv.hom.app (op ⦋0⦌) yFib
    let e : E.obj _⦋0⦌ := (pullback.fst p.hom (endpointVertex B.obj b)).app (op ⦋0⦌) uFib
    have hsrc : (pullback.fst q.hom (endpointVertex B.obj b)).app (op ⦋0⦌)
        ((e_eq.inv ≫ e_eq.hom).hom.app (op ⦋0⦌) yFib) = f.hom.app (op ⦋0⦌) e := by
      rw [he_eq]
      change (fFibHom ≫ pullback.fst q.hom (endpointVertex B.obj b)).app (op ⦋0⦌) uFib = _
      rw [pullback.lift_fst]; rfl
    have htgt : (pullback.fst q.hom (endpointVertex B.obj b)).app (op ⦋0⦌) yFib = e' := by
      have h : yPt ≫ pullback.fst q.hom (endpointVertex B.obj b) = SSet.yonedaEquiv.symm e' :=
        pullback.lift_fst _ _ _
      have h' := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_comp] at h'
      exact h'.trans (Equiv.apply_symm_apply SSet.yonedaEquiv e')
    let hedge : SSet.Edge (f.hom.app (op ⦋0⦌) e) e' :=
      SSet.Edge.castEndpoints hsrc.symm htgt.symm
        ((internalHomEdgeApp ε yFib).map (pullback.fst q.hom (endpointVertex B.obj b)))
    have hEq : EdgeIsEquivalence hedge :=
      ((internalHomEdgeApp_isEquivalence ε hε yFib).map _).castEndpoints hsrc.symm htgt.symm
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk hedge.toTruncated) := hEq
    exact ⟨SSet.Truncated.HomotopyCategory.mk e,
      ⟨asIso (SSet.Truncated.HomotopyCategory.homMk hedge.toTruncated)⟩⟩
  · -- Equivalence on every `endpointFiber`
    intro x y
    let x' : E'.obj _⦋0⦌ := f.hom.app (op ⦋0⦌) x
    let y' : E'.obj _⦋0⦌ := f.hom.app (op ⦋0⦌) y
    let b₀ : B.obj _⦋0⦌ := p.hom.app (op ⦋0⦌) x
    let b₁ : B.obj _⦋0⦌ := p.hom.app (op ⦋0⦌) y
    have hb₀ : q.hom.app (op ⦋0⦌) x' = b₀ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfq (op ⦋0⦌)) x
    have hb₁ : q.hom.app (op ⦋0⦌) y' = b₁ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfq (op ⦋0⦌)) y
    let Eb := pullback p.hom (endpointVertex B.obj b₁)
    let E'b := pullback q.hom (endpointVertex B.obj b₁)
    have : LeftFibration (pullback.snd p.hom (endpointVertex B.obj b₁)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback p.hom (endpointVertex B.obj b₁)).flip
    have : LeftFibration (pullback.snd q.hom (endpointVertex B.obj b₁)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback q.hom (endpointVertex B.obj b₁)).flip
    have : SSet.KanComplex Eb :=
      kanComplex_of_leftFibration (pullback.snd p.hom (endpointVertex B.obj b₁))
    have : SSet.KanComplex E'b :=
      kanComplex_of_leftFibration (pullback.snd q.hom (endpointVertex B.obj b₁))
    let fFibHom : Eb ⟶ E'b :=
      pullback.lift (pullback.fst p.hom (endpointVertex B.obj b₁) ≫ f.hom)
        (pullback.snd p.hom (endpointVertex B.obj b₁))
        (by rw [Category.assoc, hfq, pullback.condition])
    have hfFib : IsBicategoricalEquivalence
        (ObjectProperty.homMk fFibHom :
          (⟨Eb, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E'b, inferInstance⟩) := hfib b₁
    let Z := pullback (edgeSourceFiberTarget E.obj x) (pullback.fst p.hom (endpointVertex B.obj b₁))
    let Z' := pullback (edgeSourceFiberTarget E'.obj x')
      (pullback.fst q.hom (endpointVertex B.obj b₁))
    have : LeftFibration (pullback.snd (edgeSourceFiberTarget E.obj x)
        (pullback.fst p.hom (endpointVertex B.obj b₁))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : LeftFibration (pullback.snd (edgeSourceFiberTarget E'.obj x')
        (pullback.fst q.hom (endpointVertex B.obj b₁))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex Z :=
      kanComplex_of_leftFibration (pullback.snd (edgeSourceFiberTarget E.obj x)
        (pullback.fst p.hom (endpointVertex B.obj b₁)))
    have : SSet.KanComplex Z' :=
      kanComplex_of_leftFibration (pullback.snd (edgeSourceFiberTarget E'.obj x')
        (pullback.fst q.hom (endpointVertex B.obj b₁)))
    let fZ : Z ⟶ Z' :=
      pullback.lift
        (pullback.fst _ _ ≫ edgeSourceFiberMap f.hom x)
        (pullback.snd _ _ ≫ fFibHom)
        (by
          rw [Category.assoc, edgeSourceFiberMap_comp_target, Category.assoc,
            pullback.lift_fst, ← Category.assoc, pullback.condition, Category.assoc])
    let MB := pullback (edgeSourceFiberTarget B.obj b₀) (endpointVertex B.obj b₁)
    have : LeftFibration (pullback.snd (edgeSourceFiberTarget B.obj b₀) (endpointVertex B.obj b₁)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex MB :=
      kanComplex_of_leftFibration (pullback.snd (edgeSourceFiberTarget B.obj b₀)
        (endpointVertex B.obj b₁))
    have hsqB : edgeSourceFiberMap p.hom x ≫ edgeSourceFiberTarget B.obj b₀ =
        edgeSourceFiberTarget E.obj x ≫ p.hom := edgeSourceFiberMap_comp_target p.hom x
    have hsqB' : (edgeSourceFiberMap q.hom x' ≫ eqToHom (by rw [hb₀])) ≫
        edgeSourceFiberTarget B.obj b₀ = edgeSourceFiberTarget E'.obj x' ≫ q.hom := by
      rw [Category.assoc, eqToHom_comp_edgeSourceFiberTarget hb₀, edgeSourceFiberMap_comp_target]
    have hpbZ := isPullback_of_square_pullback_local (edgeSourceFiberMap p.hom x)
      (edgeSourceFiberTarget E.obj x) (edgeSourceFiberTarget B.obj b₀) p.hom
      (endpointVertex B.obj b₁) hsqB
    have hpbZ' := isPullback_of_square_pullback_local
      (edgeSourceFiberMap q.hom x' ≫ eqToHom (by rw [hb₀]))
      (edgeSourceFiberTarget E'.obj x') (edgeSourceFiberTarget B.obj b₀) q.hom
      (endpointVertex B.obj b₁) hsqB'
    let toMB : Z ⟶ MB :=
      pullback.lift
        (pullback.fst _ _ ≫ edgeSourceFiberMap p.hom x)
        (pullback.snd _ _ ≫ pullback.snd p.hom (endpointVertex B.obj b₁))
        (by rw [Category.assoc, hsqB, ← Category.assoc, pullback.condition, Category.assoc,
          pullback.condition, Category.assoc])
    let toMB' : Z' ⟶ MB :=
      pullback.lift
        (pullback.fst _ _ ≫ edgeSourceFiberMap q.hom x' ≫ eqToHom (by rw [hb₀]))
        (pullback.snd _ _ ≫ pullback.snd q.hom (endpointVertex B.obj b₁))
        (by rw [Category.assoc, hsqB', ← Category.assoc, pullback.condition, Category.assoc,
          pullback.condition, Category.assoc])
    have htoMB_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk toMB :
          (⟨Z, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨MB, inferInstance⟩) :=
      monoRLP_isBicategoricalEquivalence _
        ((monomorphisms SSet.{u}).rlp_isStableUnderBaseChange.of_isPullback hpbZ
          (edgeSourceFiberMap_mem_monomorphisms_rlp p.hom x))
    have htoMB'_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk toMB' :
          (⟨Z', inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨MB, inferInstance⟩) :=
      monoRLP_isBicategoricalEquivalence _
        ((monomorphisms SSet.{u}).rlp_isStableUnderBaseChange.of_isPullback hpbZ'
          (edgeSourceFiberMap_comp_eqToHom_rlp q.hom x' hb₀))
    have hfZ_tri : fZ ≫ toMB' = toMB := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, pullback.lift_fst]
        congr 1
        exact edgeSourceFiberMap_comp_eq hfq x
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have hfZ_eq : IsBicategoricalEquivalence
        (ObjectProperty.homMk fZ :
          (⟨Z, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Z', inferInstance⟩) :=
      IsBicategoricalEquivalence.of_comp_right htoMB'_eq (by
        have hcomp :
            (ObjectProperty.homMk fZ :
              (⟨Z, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Z', inferInstance⟩) ≫
            (ObjectProperty.homMk toMB' :
              (⟨Z', inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨MB, inferInstance⟩) =
            ObjectProperty.homMk toMB := by
          ext1; exact hfZ_tri
        rw [hcomp]; exact htoMB_eq)
    let yPt : (Δ[0] : SSet.{u}) ⟶ Eb :=
      pullback.lift (endpointVertex E.obj y) (𝟙 (Δ[0] : SSet.{u})) (by
        rw [Category.id_comp, endpointVertex_comp_eq])
    let y'Pt : (Δ[0] : SSet.{u}) ⟶ E'b :=
      pullback.lift (endpointVertex E'.obj y') (𝟙 (Δ[0] : SSet.{u})) (by
        rw [Category.id_comp, endpointVertex_comp_eq, hb₁])
    have hy_comm : yPt ≫ fFibHom = y'Pt := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          pullback.lift_fst, endpointVertex_comp_eq]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
    have hpbM := isPullback_of_fiber_pullback_local (edgeSourceFiberTarget E.obj x) p.hom
      (endpointVertex B.obj b₁) (endpointVertex E.obj y) (𝟙 (Δ[0] : SSet.{u}))
      (by rw [Category.id_comp, endpointVertex_comp_eq])
    have hpbM' := isPullback_of_fiber_pullback_local (edgeSourceFiberTarget E'.obj x') q.hom
      (endpointVertex B.obj b₁) (endpointVertex E'.obj y') (𝟙 (Δ[0] : SSet.{u}))
      (by rw [Category.id_comp, endpointVertex_comp_eq, hb₁])
    let ME := pullback (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y)
    let ME' := pullback (edgeSourceFiberTarget E'.obj x') (endpointVertex E'.obj y')
    have : LeftFibration (pullback.snd (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : LeftFibration (pullback.snd (edgeSourceFiberTarget E'.obj x') (endpointVertex E'.obj y')) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
    have : SSet.KanComplex ME :=
      kanComplex_of_leftFibration (pullback.snd (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y))
    have : SSet.KanComplex ME' :=
      kanComplex_of_leftFibration (pullback.snd (edgeSourceFiberTarget E'.obj x') (endpointVertex E'.obj y'))
    let toZ : ME ⟶ Z :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ yPt) (by
        rw [Category.assoc, pullback.lift_fst, pullback.condition])
    let toZ' : ME' ⟶ Z' :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ y'Pt) (by
        rw [Category.assoc, pullback.lift_fst, pullback.condition])
    have hres := isBicategoricalEquivalence_pullback_of_leftFibrations
      hpbM hpbM' (𝟙 (Δ[0] : SSet.{u})) fZ fFibHom
      (hy_comm.trans (Category.id_comp y'Pt).symm)
      (by rw [pullback.lift_snd])
      ⟨{ hom := 𝟙 _, inv := 𝟙 _,
         unit := (Bicategory.leftUnitor (𝟙 _)).symm,
         counit := Bicategory.leftUnitor (𝟙 _) }, rfl⟩
      hfZ_eq hfFib
    -- Transport across `endpointFiberIsoEdgeSourceFiberPullback`.
    let isoE := endpointFiberIsoEdgeSourceFiberPullback E.obj x y
    let isoE' := endpointFiberIsoEdgeSourceFiberPullback E'.obj x' y'
    have hE_qcat : IsBicategoricalEquivalence
        (ObjectProperty.homMk isoE.hom :
          (⟨endpointFiber E.obj x y, endpointFiber_quasicategory E x y⟩ : SSet.QCat.{u}) ⟶
            ⟨ME, inferInstance⟩) := by
      exact ⟨{
        hom := ObjectProperty.homMk isoE.hom
        inv := ObjectProperty.homMk isoE.inv
        unit := eqToIso (by ext1; exact isoE.hom_inv_id.symm)
        counit := eqToIso (by ext1; exact isoE.inv_hom_id) }, rfl⟩
    have hE'_qcat : IsBicategoricalEquivalence
        (ObjectProperty.homMk isoE'.inv :
          (⟨ME', inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨endpointFiber E'.obj x' y', endpointFiber_quasicategory E' x' y'⟩) := by
      exact ⟨{
        hom := ObjectProperty.homMk isoE'.inv
        inv := ObjectProperty.homMk isoE'.hom
        unit := eqToIso (by ext1; exact isoE'.inv_hom_id.symm)
        counit := eqToIso (by ext1; exact isoE'.hom_inv_id) }, rfl⟩
    have hfac :
        (ObjectProperty.homMk isoE.hom :
          (⟨endpointFiber E.obj x y, endpointFiber_quasicategory E x y⟩ : SSet.QCat.{u}) ⟶
            ⟨ME, inferInstance⟩) ≫
        (ObjectProperty.homMk
          (hpbM'.lift (pullback.snd _ _ ≫ 𝟙 (Δ[0] : SSet.{u})) (toZ ≫ fZ)
            (by
              rw [Category.comp_id, Category.assoc]
              dsimp only [toZ, fZ]
              rw [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, hy_comm])) :
          (⟨ME, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨ME', inferInstance⟩) ≫
        (ObjectProperty.homMk isoE'.inv :
          (⟨ME', inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨endpointFiber E'.obj x' y', endpointFiber_quasicategory E' x' y'⟩) =
        endpointFiberQCatMap f x y (endpointFiber_quasicategory E x y)
          (endpointFiber_quasicategory E' x' y') := by
      ext1
      apply pullback.hom_ext
      · exact Subsingleton.elim _ _
      · dsimp only [isoE, isoE', endpointFiberIsoEdgeSourceFiberPullback, endpointFiberQCatMap,
          endpointFiberMap]
        simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
        simp only [Category.assoc, pullback.lift_snd]
        have h1 : hpbM'.lift (pullback.snd _ _ ≫ 𝟙 (Δ[0] : SSet.{u})) (toZ ≫ fZ)
            (by
              rw [Category.comp_id, Category.assoc]
              dsimp only [toZ, fZ]
              rw [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, hy_comm]) ≫
            pullback.fst (edgeSourceFiberTarget E'.obj x') (endpointVertex E'.obj y') =
            pullback.fst (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y) ≫
              edgeSourceFiberMap f.hom x := by
          have hL : hpbM'.lift (pullback.snd (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y) ≫ 𝟙 (Δ[0] : SSet.{u})) (toZ ≫ fZ)
              (by
                rw [Category.comp_id, Category.assoc]
                dsimp only [toZ, fZ]
                rw [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, hy_comm]) ≫ toZ' =
              toZ ≫ fZ :=
            hpbM'.lift_snd _ _ _
          have hL' := congrArg (· ≫ pullback.fst (edgeSourceFiberTarget E'.obj x')
            (pullback.fst q.hom (endpointVertex B.obj b₁))) hL
          have hLHS : (hpbM'.lift (pullback.snd (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y) ≫ 𝟙 (Δ[0] : SSet.{u})) (toZ ≫ fZ)
              (by
                rw [Category.comp_id, Category.assoc]
                dsimp only [toZ, fZ]
                rw [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, hy_comm]) ≫ toZ') ≫
              pullback.fst (edgeSourceFiberTarget E'.obj x')
                (pullback.fst q.hom (endpointVertex B.obj b₁)) =
              hpbM'.lift (pullback.snd (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y) ≫ 𝟙 (Δ[0] : SSet.{u})) (toZ ≫ fZ)
                (by
                  rw [Category.comp_id, Category.assoc]
                  dsimp only [toZ, fZ]
                  rw [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, hy_comm]) ≫
                pullback.fst (edgeSourceFiberTarget E'.obj x') (endpointVertex E'.obj y') := by
            simp only [Category.assoc, toZ', pullback.lift_fst]
          have hRHS : (toZ ≫ fZ) ≫ pullback.fst (edgeSourceFiberTarget E'.obj x')
              (pullback.fst q.hom (endpointVertex B.obj b₁)) =
              pullback.fst (edgeSourceFiberTarget E.obj x) (endpointVertex E.obj y) ≫
                edgeSourceFiberMap f.hom x := by
            rw [Category.assoc]; dsimp only [fZ]; rw [pullback.lift_fst]
            rw [← Category.assoc]; dsimp only [toZ]; rw [pullback.lift_fst]
          exact hLHS.symm.trans (hL'.trans hRHS)
        rw [← Category.assoc _ _ (edgeSourceFiberToHom E'.obj x'), h1]
        simp only [Category.assoc, edgeSourceFiberMap, edgeSourceFiberToHom,
          pullback.map, pullback.lift_fst_assoc]
        rw [pullback.lift_snd, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
    rw [← hfac]
    exact IsBicategoricalEquivalence.comp hE_qcat (IsBicategoricalEquivalence.comp hres hE'_qcat)

end FiberwiseLeftFibrationEquivalence

section StrictSectionModel

open CategoryTheory.MorphismProperty

/-- The monotone inclusion `⦋n - i⦌ ⟶ ⦋n⦌` sending `t ↦ i + t`. -/
private def upperFaceMap (n : ℕ) (i : Fin (n + 1)) : ⦋n - i.1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun t ↦ ⟨i.1 + t.1, by
        dsimp only [SimplexCategory.len_mk]
        have ht : t.1 < n - i.1 + 1 := t.2
        have hi : i.1 < n + 1 := i.2
        omega⟩,
      fun _ _ h ↦ Nat.add_le_add_left h _⟩

/-- The monotone transition `⦋n - j⦌ ⟶ ⦋n - i⦌` for `i ≤ j`, sending `t ↦ (j - i) + t`. -/
private def upperFaceTransition {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    ⦋n - j.1⦌ ⟶ ⦋n - i.1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun t ↦ ⟨(j.1 - i.1) + t.1, by
        dsimp only [SimplexCategory.len_mk]
        have ht : t.1 < n - j.1 + 1 := t.2
        have hij : i.1 ≤ j.1 := h
        have hj : j.1 < n + 1 := j.2
        omega⟩,
      fun _ _ h' ↦ Nat.add_le_add_left h' _⟩

private lemma upperFaceTransition_comp_upperFaceMap {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    upperFaceTransition h ≫ upperFaceMap n i = upperFaceMap n j := by
  ext t
  change i.1 + ((j.1 - i.1) + t.1) = j.1 + t.1
  have hij : i.1 ≤ j.1 := h
  omega

private lemma upperFaceTransition_refl {n : ℕ} (i : Fin (n + 1)) :
    upperFaceTransition (le_refl i) = 𝟙 ⦋n - i.1⦌ := by
  ext t
  change (i.1 - i.1) + t.1 = t.1
  omega

private lemma upperFaceTransition_comp {n : ℕ} {i j k : Fin (n + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ k) :
    upperFaceTransition h₂ ≫ upperFaceTransition h₁ = upperFaceTransition (h₁.trans h₂) := by
  ext t
  change (j.1 - i.1) + ((k.1 - j.1) + t.1) = (k.1 - i.1) + t.1
  have h1 : i.1 ≤ j.1 := h₁
  have h2 : j.1 ≤ k.1 := h₂
  omega

private abbrev upperFaceIncl (n : ℕ) (i : Fin (n + 1)) : (Δ[n - i.1] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (upperFaceMap n i)

private abbrev upperFaceTransitionIncl {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    (Δ[n - j.1] : SSet.{u}) ⟶ Δ[n - i.1] :=
  SSet.stdSimplex.map (upperFaceTransition h)

private lemma mono_upperFaceTransitionIncl {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    Mono (upperFaceTransitionIncl.{u} h) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y hxy
  apply SSet.stdSimplex.ext; intro t
  have ht := congrArg (fun z : (Δ[n - i.1] : SSet.{u}).obj U ↦
      ((SSet.stdSimplex.objEquiv z).toOrderHom t).1) hxy
  change (j.1 - i.1) + ((SSet.stdSimplex.objEquiv x).toOrderHom t).1 =
    (j.1 - i.1) + ((SSet.stdSimplex.objEquiv y).toOrderHom t).1 at ht
  exact Fin.ext (Nat.add_left_cancel ht)

/-- The vertex `0` inclusion `Δ[0] ⟶ Δ[m]`. -/
private abbrev vertexZeroIncl (m : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)

/-- For every `m : ℕ`, `vertexZeroIncl m : Δ[0] ⟶ Δ[m]` is in `leftAnodyneExtensions`,
being a retract of `Δ[m] ◁ Λ[1, 0].ι : Δ[m] ⊗ Λ[1, 0] ⟶ Δ[m] ⊗ Δ[1]`. -/
private lemma leftAnodyneExtensions_vertexZeroIncl (m : ℕ) :
    leftAnodyneExtensions (vertexZeroIncl.{u} m) := by
  have hLA : leftAnodyneExtensions ((Δ[m] : SSet.{u}) ◁ (SSet.horn.{u} 1 (0 : Fin 2)).ι) :=
    leftAnodyneExtensions_whiskerLeft (Δ[m] : SSet.{u})
      (horn_ι_mem_leftAnodyneExtensions (by decide : (0 : Fin 2) < Fin.last 1))
  let horn0 : (Δ[0] : SSet.{u}) ⟶ (Λ[1, (0 : Fin 2)] : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (by
      rintro U _ ⟨x, rfl⟩
      apply (SSet.mem_horn_iff_notMem_range _ (0 : Fin 2)).2
      refine ⟨1, by decide, ?_⟩
      rintro ⟨i, hi⟩
      change (0 : Fin 2) = 1 at hi
      exact absurd (congrArg Fin.val hi) (by decide))
  let i_left : (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Λ[1, (0 : Fin 2)] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (vertexZeroIncl m) horn0
  let r_left : (Δ[m] : SSet.{u}) ⊗ (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
    toDeltaZero _
  let stepMap : ⦋m⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ if t.1 = 0 then 0 else 1, fun a b hab ↦ by
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_refl _
        · exact Fin.zero_le _
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · exact le_refl _⟩
  let i_right : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u})) (SSet.stdSimplex.map stepMap)
  let r_right : (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun t ↦ if ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).1 = 0 then 0
              else (SSet.stdSimplex.objEquiv p.1).toOrderHom t,
            fun a b hab ↦ by
              dsimp only
              split_ifs with h1 h2 h2
              · exact le_refl _
              · exact Fin.zero_le _
              · exfalso
                have hle : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).1 ≤
                    ((SSet.stdSimplex.objEquiv p.2).toOrderHom b).1 :=
                  (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
                omega
              · exact (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab⟩)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply SSet.stdSimplex.ext; intro t
        rfl }
  have hret : RetractArrow (vertexZeroIncl.{u} m)
      ((Δ[m] : SSet.{u}) ◁ (SSet.horn.{u} 1 (0 : Fin 2)).ι) :=
    { i := Arrow.homMk i_left i_right (by
        apply CartesianMonoidalCategory.hom_ext
        · simp [i_left, i_right]
        · dsimp only [Arrow.mk_hom]
          simp only [i_left, i_right, Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_snd_assoc]
          rw [show horn0 ≫ (SSet.horn.{u} 1 (0 : Fin 2)).ι =
              SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) from
            SSet.Subcomplex.lift_ι _ _]
          rw [← SSet.stdSimplex.map_comp]
          congr 1)
      r := Arrow.homMk r_left r_right (by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
        apply SSet.stdSimplex.ext; intro t
        have h0 : ((SSet.stdSimplex.objEquiv
            ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U p.2)).toOrderHom t).1 = 0 := by
          rw [horn10_ι_app_eq]; rfl
        change (0 : Fin (m + 1)) = (if ((SSet.stdSimplex.objEquiv
            ((SSet.horn.{u} 1 (0 : Fin 2)).ι.app U p.2)).toOrderHom t).1 = 0 then (0 : Fin (m + 1))
            else (SSet.stdSimplex.objEquiv p.1).toOrderHom t)
        rw [h0]; rfl)
      retract := by
        apply Arrow.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          apply SSet.stdSimplex.ext; intro t
          change (if (if ((SSet.stdSimplex.objEquiv x).toOrderHom t).1 = 0 then (0 : Fin 2) else 1).1 = 0
              then (0 : Fin (m + 1)) else (SSet.stdSimplex.objEquiv x).toOrderHom t) =
            (SSet.stdSimplex.objEquiv x).toOrderHom t
          by_cases h0 : ((SSet.stdSimplex.objEquiv x).toOrderHom t).1 = 0
          · simp only [h0, ↓reduceIte]; exact (Fin.ext h0).symm
          · simp only [h0, ↓reduceIte]; rfl }
  exact MorphismProperty.of_retract hret hLA

/-- The simplicial set `sectionFiber q i := Map_{/Δ[n]}(Δ[{i, ..., n}], E)` of sections of
`q : E ⟶ Δ[n]` over the upper face `Δ[{i, ..., n}]`. -/
private def sectionFiber {n : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u}))
    (i : Fin (n + 1)) : SSet.{u} where
  obj U :=
    { s : (Δ[n - i.1] : SSet.{u}) ⊗ (Δ[U.unop.len] : SSet.{u}) ⟶ E //
        s ≫ q = SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i }
  map φ := TypeCat.ofHom fun s ↦
    ⟨((Δ[n - i.1] : SSet.{u}) ◁ SSet.stdSimplex.map φ.unop) ≫ s.1, by
      rw [Category.assoc, s.2, CartesianMonoidalCategory.whiskerLeft_fst_assoc]⟩
  map_id U := by
    apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
    simp
  map_comp φ ψ := by
    apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
    simp [Category.assoc]

/-- Strict covariant transition `sectionFiber q i ⟶ sectionFiber q j` for `i ≤ j`. -/
private def sectionFiberMap {n : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u}))
    {i j : Fin (n + 1)} (h : i ≤ j) : sectionFiber q i ⟶ sectionFiber q j where
  app U := TypeCat.ofHom fun s ↦
    ⟨(upperFaceTransitionIncl h ▷ (Δ[U.unop.len] : SSet.{u})) ≫ s.1, by
      rw [Category.assoc, s.2, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        ← SSet.stdSimplex.map_comp, upperFaceTransition_comp_upperFaceMap]⟩
  naturality U V φ := by
    apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
    change (upperFaceTransitionIncl h ▷ _) ≫ ((_ ◁ SSet.stdSimplex.map φ.unop) ≫ s.1) =
      (_ ◁ SSet.stdSimplex.map φ.unop) ≫ ((upperFaceTransitionIncl h ▷ _) ≫ s.1)
    rw [← Category.assoc, ← Category.assoc, MonoidalCategory.whisker_exchange]

private lemma sectionFiberMap_refl {n : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u}))
    (i : Fin (n + 1)) : sectionFiberMap q (le_refl i) = 𝟙 (sectionFiber q i) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
  have hid : upperFaceTransitionIncl.{u} (le_refl i) = 𝟙 (Δ[n - i.1] : SSet.{u}) := by
    simp [upperFaceTransitionIncl, upperFaceTransition_refl]
  change (upperFaceTransitionIncl (le_refl i) ▷ _) ≫ s.1 = s.1
  rw [hid, MonoidalCategory.id_whiskerRight, Category.id_comp]

private lemma sectionFiberMap_comp {n : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u}))
    {i j k : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    sectionFiberMap q h₁ ≫ sectionFiberMap q h₂ = sectionFiberMap q (h₁.trans h₂) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
  change (upperFaceTransitionIncl h₂ ▷ _) ≫ ((upperFaceTransitionIncl h₁ ▷ _) ≫ s.1) =
    (upperFaceTransitionIncl (h₁.trans h₂) ▷ _) ≫ s.1
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← SSet.stdSimplex.map_comp,
    upperFaceTransition_comp]

/-- Adjunction equivalence `(K ⟶ sectionFiber q i) ≃ { s : Δ[n - i] ⊗ K ⟶ E // ... }`. -/
private def sectionFiberHomEquiv {n : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u}))
    (i : Fin (n + 1)) (K : SSet.{u}) :
    (K ⟶ sectionFiber q i) ≃
      { s : (Δ[n - i.1] : SSet.{u}) ⊗ K ⟶ E //
          s ≫ q = SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i } where
  toFun f :=
    ⟨{ app := fun U ↦ TypeCat.ofHom fun p ↦
          (f.app U p.2).1.app U (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
       naturality := fun U V φ ↦ by
         apply ConcreteCategory.hom_ext; intro p
         have hnat := congrArg (fun (s : (sectionFiber q i).obj V) ↦
             s.1.app V ((Δ[n - i.1] : SSet.{u}).map φ p.1,
               SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)))
           (ConcreteCategory.congr_hom (f.naturality φ) p.2)
         have hnat' := congrArg
           (fun g : ((Δ[n - i.1] : SSet.{u}) ⊗ Δ[U.unop.len]).obj U ⟶ E.obj V ↦
             g (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
           ((f.app U p.2).1.naturality φ)
         have hmap : (SSet.stdSimplex.map φ.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) =
             (Δ[U.unop.len] : SSet.{u}).map φ (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) := by
           apply SSet.stdSimplex.ext; intro t; rfl
         change (f.app V (K.map φ p.2)).1.app V
             ((Δ[n - i.1] : SSet.{u}).map φ p.1, SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) =
           E.map φ ((f.app U p.2).1.app U (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
         refine hnat.trans ?_
         change (f.app U p.2).1.app V ((Δ[n - i.1] : SSet.{u}).map φ p.1,
             (SSet.stdSimplex.map φ.unop).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop))) = _
         rw [hmap]
         exact hnat' },
      by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
        exact congrArg
          (fun g : ((Δ[n - i.1] : SSet.{u}) ⊗ Δ[U.unop.len]).obj U ⟶ (Δ[n] : SSet.{u}).obj U ↦
            g (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
          (NatTrans.congr_app (f.app U p.2).2 U)⟩
  invFun s :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        ⟨((Δ[n - i.1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x) ≫ s.1, by
          rw [Category.assoc, s.2, CartesianMonoidalCategory.whiskerLeft_fst_assoc]⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
        change ((Δ[n - i.1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (K.map φ x)) ≫ s.1 =
          ((Δ[n - i.1] : SSet.{u}) ◁ SSet.stdSimplex.map φ.unop) ≫
            (((Δ[n - i.1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x) ≫ s.1)
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        congr 2
        symm; apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change K.map (φ.unop ≫ 𝟙 U.unop).op x = K.map φ x
        simp }
  left_inv f := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro p
    let ψ : V.unop ⟶ U.unop := SSet.stdSimplex.objEquiv p.2
    have hnat := congrArg (fun (s : (sectionFiber q i).obj V) ↦
        s.1.app V (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)))
      (ConcreteCategory.congr_hom (f.naturality ψ.op) x)
    have hEq : (SSet.yonedaEquiv.symm x).app V p.2 = K.map ψ.op x := rfl
    have hmap : (SSet.stdSimplex.map ψ).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) = p.2 := by
      apply SSet.stdSimplex.ext; intro t; rfl
    change (f.app V ((SSet.yonedaEquiv.symm x).app V p.2)).1.app V
        (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 V.unop)) = (f.app U x).1.app V p
    rw [hEq]
    refine hnat.trans ?_
    change (f.app U x).1.app V (p.1,
        (SSet.stdSimplex.map ψ).app V (SSet.stdSimplex.objEquiv.symm (𝟙 V.unop))) = _
    rw [hmap]; rfl
  right_inv s := by
    apply Subtype.ext
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change s.1.app U (p.1, (SSet.yonedaEquiv.symm p.2).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) =
      s.1.app U p
    have hx : (SSet.yonedaEquiv.symm p.2).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = p.2 :=
      Equiv.apply_symm_apply SSet.yonedaEquiv p.2
    rw [hx]; rfl

private lemma sectionFiberHomEquiv_natural_left {n : ℕ} {E : SSet.{u}}
    (q : E ⟶ (Δ[n] : SSet.{u})) (i : Fin (n + 1)) {K L : SSet.{u}} (j : K ⟶ L)
    (f : L ⟶ sectionFiber q i) :
    (sectionFiberHomEquiv q i K (j ≫ f)).1 =
      ((Δ[n - i.1] : SSet.{u}) ◁ j) ≫ (sectionFiberHomEquiv q i L f).1 := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl

private lemma sectionFiberHomEquiv_natural_map {n : ℕ} {E : SSet.{u}}
    (q : E ⟶ (Δ[n] : SSet.{u})) {i j : Fin (n + 1)} (h : i ≤ j) {K : SSet.{u}}
    (f : K ⟶ sectionFiber q i) :
    (sectionFiberHomEquiv q j K (f ≫ sectionFiberMap q h)).1 =
      (upperFaceTransitionIncl h ▷ K) ≫ (sectionFiberHomEquiv q i K f).1 := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl

/-- For `i ≤ j`, `sectionFiberMap q h : sectionFiber q i ⟶ sectionFiber q j` is a
`LeftFibration`. -/
private lemma sectionFiberMap_leftFibration {n : ℕ} {E : SSet.{u}}
    (q : E ⟶ (Δ[n] : SSet.{u})) [LeftFibration q] {i j : Fin (n + 1)} (h : i ≤ j) :
    LeftFibration (sectionFiberMap q h) := by
  refine ⟨fun {K L} m hm ↦ ?_⟩
  have hmLA : leftAnodyneExtensions m := leftHornInclusions_le_leftAnodyneExtensions m hm
  have : Mono (upperFaceTransitionIncl.{u} h) := mono_upperFaceTransitionIncl h
  constructor
  intro u v sq
  let sqPP := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (upperFaceTransitionIncl.{u} h) m
  let uHat := sectionFiberHomEquiv q i K u
  let vHat := sectionFiberHomEquiv q j L v
  have hcompat : (upperFaceTransitionIncl h ▷ K) ≫ uHat.1 =
      ((Δ[n - j.1] : SSet.{u}) ◁ m) ≫ vHat.1 := by
    rw [← sectionFiberHomEquiv_natural_map, ← sectionFiberHomEquiv_natural_left, sq.w]
  let w : sqPP.pt ⟶ E := sqPP.isPushout.desc uHat.1 vHat.1 hcompat
  have hw_q : w ≫ q = sqPP.ι ≫ (SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i) := by
    apply sqPP.isPushout.hom_ext
    · rw [← Category.assoc, sqPP.isPushout.inl_desc, uHat.2, ← Category.assoc, sqPP.inl_ι]
      change SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i =
        ((Δ[n - i.1] : SSet.{u}) ◁ m) ≫ SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [← Category.assoc, sqPP.isPushout.inr_desc, vHat.2, ← Category.assoc, sqPP.inr_ι]
      change SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n j =
        (upperFaceTransitionIncl h ▷ L) ≫ SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ← SSet.stdSimplex.map_comp,
        upperFaceTransition_comp_upperFaceMap]
  have hAnod : leftAnodyneExtensions sqPP.ι :=
    leftAnodyneExtensions_pushoutObjObjι sqPP hmLA
  have : HasLiftingProperty sqPP.ι q := leftAnodyneExtensions_hasLiftingProperty hAnod
  have hsq : CommSq w sqPP.ι q (SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i) := ⟨hw_q⟩
  let l : L ⟶ sectionFiber q i :=
    (sectionFiberHomEquiv q i L).symm ⟨hsq.lift, hsq.fac_right⟩
  refine ⟨⟨{
    l := l
    fac_left := by
      apply (sectionFiberHomEquiv q i K).injective
      apply Subtype.ext
      rw [sectionFiberHomEquiv_natural_left]
      dsimp only [l]; rw [Equiv.apply_symm_apply]
      change ((curriedTensor SSet.{u}).obj (Δ[n - i.1] : SSet.{u})).map m ≫ hsq.lift = uHat.1
      rw [← sqPP.inl_ι, Category.assoc, hsq.fac_left, sqPP.isPushout.inl_desc]
    fac_right := by
      apply (sectionFiberHomEquiv q j L).injective
      apply Subtype.ext
      rw [sectionFiberHomEquiv_natural_map]
      dsimp only [l]; rw [Equiv.apply_symm_apply]
      change ((curriedTensor SSet.{u}).map (upperFaceTransitionIncl h)).app L ≫ hsq.lift = vHat.1
      rw [← sqPP.inr_ι, Category.assoc, hsq.fac_left, sqPP.isPushout.inr_desc]
  }⟩⟩

/-- Each `sectionFiber q i ⟶ Δ[0]` is a `LeftFibration` (hence `sectionFiber q i` is a
Kan complex). -/
private lemma sectionFiber_toDeltaZero_leftFibration {n : ℕ} {E : SSet.{u}}
    (q : E ⟶ (Δ[n] : SSet.{u})) [LeftFibration q] (i : Fin (n + 1)) :
    LeftFibration (toDeltaZero (sectionFiber q i)) := by
  refine ⟨fun {K L} m hm ↦ ?_⟩
  have hmLA : leftAnodyneExtensions m := leftHornInclusions_le_leftAnodyneExtensions m hm
  have hLA : leftAnodyneExtensions ((Δ[n - i.1] : SSet.{u}) ◁ m) :=
    leftAnodyneExtensions_whiskerLeft (Δ[n - i.1] : SSet.{u}) hmLA
  have : HasLiftingProperty ((Δ[n - i.1] : SSet.{u}) ◁ m) q :=
    leftAnodyneExtensions_hasLiftingProperty hLA
  constructor
  intro u v _
  let uHat := sectionFiberHomEquiv q i K u
  have hsq : CommSq uHat.1 ((Δ[n - i.1] : SSet.{u}) ◁ m) q
      (SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i) := by
    constructor
    rw [uHat.2, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  let l : L ⟶ sectionFiber q i :=
    (sectionFiberHomEquiv q i L).symm ⟨hsq.lift, hsq.fac_right⟩
  refine ⟨⟨{
    l := l
    fac_left := by
      apply (sectionFiberHomEquiv q i K).injective
      apply Subtype.ext
      rw [sectionFiberHomEquiv_natural_left]
      dsimp only [l]; rw [Equiv.apply_symm_apply]
      exact hsq.fac_left
    fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  }⟩⟩

/-- Evaluation of a section over `Δ[{i, ..., n}]` at its initial vertex `i`, landing in the
fiber `pullback q (endpointVertex Δ[n] i)`. -/
private def sectionFiberEval {n : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u}))
    (i : Fin (n + 1)) :
    sectionFiber q i ⟶ pullback q (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)) :=
  pullback.lift
    ((CartesianMonoidalCategory.lift (toDeltaZero (sectionFiber q i) ≫ vertexZeroIncl (n - i.1))
        (𝟙 (sectionFiber q i))) ≫
      (sectionFiberHomEquiv q i (sectionFiber q i) (𝟙 (sectionFiber q i))).1)
    (toDeltaZero (sectionFiber q i))
    (by
      rw [Category.assoc, (sectionFiberHomEquiv q i (sectionFiber q i) (𝟙 _)).2,
        CartesianMonoidalCategory.lift_fst_assoc, Category.assoc]
      congr 1)

/-- `sectionFiberEval q i` has the RLP against all monomorphisms (a trivial fibration). -/
private lemma sectionFiberEval_mem_monomorphisms_rlp {n : ℕ} {E : SSet.{u}}
    (q : E ⟶ (Δ[n] : SSet.{u})) [LeftFibration q] (i : Fin (n + 1)) :
    (monomorphisms SSet.{u}).rlp (sectionFiberEval q i) := by
  intro K L j hj
  have : Mono j := (monomorphisms.iff j).1 hj
  constructor
  intro u v sq
  let sqPP := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (vertexZeroIncl.{u} (n - i.1)) j
  let uHat := sectionFiberHomEquiv q i K u
  let vHat : (Δ[0] : SSet.{u}) ⊗ L ⟶ E :=
    SemiCartesianMonoidalCategory.snd _ _ ≫
      v ≫ pullback.fst q (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))
  have hcompat : (vertexZeroIncl.{u} (n - i.1) ▷ K) ≫ uHat.1 =
      ((Δ[0] : SSet.{u}) ◁ j) ≫ vHat := by
    have hsq := congrArg (· ≫ pullback.fst q
        (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))) sq.w
    dsimp only [sectionFiberEval] at hsq
    rw [Category.assoc, pullback.lift_fst] at hsq
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hsq U) p.2
    have hp1 : p.1 = (toDeltaZero (sectionFiber q i)).app U (u.app U p.2) := by
      apply SSet.stdSimplex.ext; intro t; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    change (u.app U p.2).1.app U ((vertexZeroIncl (n - i.1)).app U p.1,
        SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
      (pullback.fst q _).app U (v.app U (j.app U p.2))
    rw [hp1]
    exact hpt
  let w : sqPP.pt ⟶ E := sqPP.isPushout.desc uHat.1 vHat hcompat
  have hw_q : w ≫ q = sqPP.ι ≫ (SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i) := by
    apply sqPP.isPushout.hom_ext
    · rw [← Category.assoc, sqPP.isPushout.inl_desc, uHat.2, ← Category.assoc, sqPP.inl_ι]
      change SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i =
        ((Δ[n - i.1] : SSet.{u}) ◁ j) ≫ SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [← Category.assoc, sqPP.isPushout.inr_desc, ← Category.assoc, sqPP.inr_ι]
      change vHat ≫ q =
        (vertexZeroIncl (n - i.1) ▷ L) ≫ SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i
      dsimp only [vHat]
      rw [Category.assoc, Category.assoc, pullback.condition,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      apply SSet.stdSimplex.ext; intro t
      change i = ⟨i.1 + 0, _⟩
      exact Fin.ext (Nat.add_zero i.1).symm
  have hAnod : leftAnodyneExtensions sqPP.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sqPP (leftAnodyneExtensions_vertexZeroIncl (n - i.1))
  have : HasLiftingProperty sqPP.ι q := leftAnodyneExtensions_hasLiftingProperty hAnod
  have hsq : CommSq w sqPP.ι q (SemiCartesianMonoidalCategory.fst _ _ ≫ upperFaceIncl n i) := ⟨hw_q⟩
  let l : L ⟶ sectionFiber q i :=
    (sectionFiberHomEquiv q i L).symm ⟨hsq.lift, hsq.fac_right⟩
  refine ⟨⟨{
    l := l
    fac_left := by
      apply (sectionFiberHomEquiv q i K).injective
      apply Subtype.ext
      rw [sectionFiberHomEquiv_natural_left]
      dsimp only [l]; rw [Equiv.apply_symm_apply]
      change ((curriedTensor SSet.{u}).obj (Δ[n - i.1] : SSet.{u})).map j ≫ hsq.lift = uHat.1
      rw [← sqPP.inl_ι, Category.assoc, hsq.fac_left, sqPP.isPushout.inl_desc]
    fac_right := by
      apply pullback.hom_ext
      · dsimp only [sectionFiberEval]
        rw [Category.assoc, pullback.lift_fst]
        have hright : (vertexZeroIncl.{u} (n - i.1) ▷ L) ≫ hsq.lift = vHat := by
          change ((curriedTensor SSet.{u}).map (vertexZeroIncl.{u} (n - i.1))).app L ≫ hsq.lift = vHat
          rw [← sqPP.inr_ι, Category.assoc, hsq.fac_left, sqPP.isPushout.inr_desc]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
        have hpt := congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ L ⟶ E ↦
            φ.app U ((toDeltaZero L).app U y, y)) hright
        have hl0 : (toDeltaZero (sectionFiber q i)).app U (l.app U y) = (toDeltaZero L).app U y := by
          apply SSet.stdSimplex.ext; intro t; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change (l.app U y).1.app U ((vertexZeroIncl (n - i.1)).app U
            ((toDeltaZero (sectionFiber q i)).app U (l.app U y)),
            SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
          (pullback.fst q _).app U (v.app U y)
        rw [hl0]
        have hy : (SSet.yonedaEquiv.symm y).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) = y :=
          Equiv.apply_symm_apply SSet.yonedaEquiv y
        have hl1 : (l.app U y).1.app U ((vertexZeroIncl (n - i.1)).app U ((toDeltaZero L).app U y),
            SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
            hsq.lift.app U ((vertexZeroIncl (n - i.1)).app U ((toDeltaZero L).app U y), y) := by
          change hsq.lift.app U ((vertexZeroIncl (n - i.1)).app U ((toDeltaZero L).app U y),
              (SSet.yonedaEquiv.symm y).app U (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) = _
          rw [hy]
        rw [hl1]
        exact hpt
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  }⟩⟩

/-- The initial vertex `α(0) : Fin (n + 1)` of a simplex `α ∈ Δ[n](U)`. -/
private abbrev simplexFirstVertex {n : ℕ} {U : SimplexCategoryᵒᵖ}
    (α : (Δ[n] : SSet.{u}).obj U) : Fin (n + 1) :=
  (SSet.stdSimplex.objEquiv α).toOrderHom 0

private lemma simplexFirstVertex_map_le {n : ℕ} {U V : SimplexCategoryᵒᵖ}
    (φ : U ⟶ V) (α : (Δ[n] : SSet.{u}).obj U) :
    simplexFirstVertex α ≤ simplexFirstVertex ((Δ[n] : SSet.{u}).map φ α) :=
  (SSet.stdSimplex.objEquiv α).toOrderHom.monotone (Fin.zero_le _)

/-- Whiskering an inner anodyne extension on the right by any simplicial set `X` stays inner
anodyne. -/
private lemma innerAnodyneExtensions_whiskerRight {A B : SSet.{u}} (i : A ⟶ B)
    (hi : SSet.innerAnodyneExtensions i) (X : SSet.{u}) :
    SSet.innerAnodyneExtensions (i ▷ X) := by
  let j : (⊥ : SSet.Subcomplex X).toSSet ⟶ X := (⊥ : SSet.Subcomplex X).ι
  have hbox : SSet.innerAnodyneExtensions (Arrow.mk i □ Arrow.mk j).hom :=
    innerAnodyneCartesianPushoutProduct i j hi inferInstance
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hsq_eq : sq.ι = (Arrow.mk i □ Arrow.mk j).hom := rfl
  have hiso : IsIso sq.inr := by
    let inv : sq.pt ⟶ A ⊗ X :=
      sq.isPushout.desc
        { app := fun U ↦ TypeCat.ofHom fun p ↦ p.2.2.elim
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro p; exact p.2.2.elim }
        (𝟙 (A ⊗ X))
        (by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          exact p.2.2.elim)
    refine ⟨⟨inv, sq.isPushout.inr_desc _ _ _, ?_⟩⟩
    apply sq.isPushout.hom_ext
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      exact p.2.2.elim
    · rw [← Category.assoc, sq.isPushout.inr_desc]
      simp
  let e : Arrow.mk (i ▷ X) ≅ Arrow.mk sq.ι :=
    Arrow.isoMk (asIso sq.inr) (Iso.refl (B ⊗ X)) (by
      change sq.inr ≫ sq.ι = (i ▷ X) ≫ 𝟙 (B ⊗ X)
      rw [Category.comp_id]
      exact sq.inr_ι)
  exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).2 (hsq_eq ▸ hbox)

/-- The subcomplex `(Δ[n] ⊗ Λ[d, r']) ∪ Γ(α₀)(Δ[d])` of `Δ[n] ⊗ Δ[d]`. -/
private def graphUnionHornSubcomplex (n d : ℕ) (r' : Fin (d + 1)) (α₀ : ⦋d⦌ ⟶ ⦋n⦌) :
    SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ (Δ[d] : SSet.{u})) where
  obj U :=
    { x : ((Δ[n] : SSet.{u}) ⊗ (Δ[d] : SSet.{u})).obj U |
      x.2 ∈ (SSet.horn.{u} d r').obj U ∨
      ∀ t : Fin (U.unop.len + 1),
        (SSet.stdSimplex.objEquiv x.1).toOrderHom t =
          α₀.toOrderHom ((SSet.stdSimplex.objEquiv x.2).toOrderHom t) }
  map {U V} φ x hx := by
    rcases hx with hx | hx
    · exact Or.inl ((SSet.horn.{u} d r').map φ hx)
    · exact Or.inr (fun t ↦ hx (φ.unop.toOrderHom t))

private lemma isPushout_subcomplex_of_monic_cover
    {X Y : SSet.{u}} {A B : SSet.Subcomplex X} (hle : A ≤ B)
    (K : SSet.Subcomplex Y) (tMap : Y ⟶ X)
    (htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {y₁ y₂ : Y.obj U}, tMap.app U y₁ = tMap.app U y₂ → y₁ = y₂)
    (htMap_mem_B : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U), tMap.app U y ∈ B.obj U)
    (htMap_mem_A_iff : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U),
      tMap.app U y ∈ A.obj U ↔ y ∈ K.obj U)
    (hsurj : ∀ {U : SimplexCategoryᵒᵖ} (x : B.obj U),
      x.1 ∉ A.obj U → ∃ y : Y.obj U, tMap.app U y = x.1) :
    IsPushout
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 } : (K : SSet.{u}) ⟶ (A : SSet.{u}))
      K.ι
      (SSet.Subcomplex.homOfLE hle)
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y } : Y ⟶ (B : SSet.{u})) := by
  classical
  let f_top : (K : SSet.{u}) ⟶ (A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 }
  let f_bot : Y ⟶ (B : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y }
  have hsq : f_top ≫ SSet.Subcomplex.homOfLE hle = K.ι ≫ f_bot := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; rfl
  refine IsPushout.of_isColimit
    (Limits.PushoutCocone.isColimitAux'
      (Limits.PushoutCocone.mk (SSet.Subcomplex.homOfLE hle) f_bot hsq) fun sc ↦ ?_)
  let desc : (B : SSet.{u}) ⟶ sc.pt :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        if hx : x.1 ∈ A.obj U then
          sc.inl.app U ⟨x.1, hx⟩
        else
          sc.inr.app U (Classical.choose (hsurj x hx))
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        change (if hx' : X.map φ x.1 ∈ A.obj V then sc.inl.app V ⟨X.map φ x.1, hx'⟩
          else sc.inr.app V (Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx'))) =
          sc.pt.map φ (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
            else sc.inr.app U (Classical.choose (hsurj x hx)))
        by_cases hx : x.1 ∈ A.obj U
        · have hx' : X.map φ x.1 ∈ A.obj V := A.map φ hx
          simp only [hx, hx', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (sc.inl.naturality φ) ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          let y := Classical.choose (hsurj x hx)
          have hy : tMap.app U y = x.1 := Classical.choose_spec (hsurj x hx)
          have hy_map : tMap.app V (Y.map φ y) = X.map φ x.1 := by
            rw [← hy]; exact ConcreteCategory.congr_hom (tMap.naturality φ) y
          by_cases hx' : X.map φ x.1 ∈ A.obj V
          · simp only [hx', ↓reduceDIte]
            have hK : Y.map φ y ∈ K.obj V := (htMap_mem_A_iff _).1 (hy_map.symm ▸ hx')
            have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition V)
              ⟨Y.map φ y, hK⟩
            have hnat_r := ConcreteCategory.congr_hom (sc.inr.naturality φ) y
            refine Eq.trans ?_ hnat_r
            refine Eq.trans ?_ hcond
            apply congrArg (sc.inl.app V); apply Subtype.ext; exact hy_map.symm
          · simp only [hx', ↓reduceDIte]
            have hy' : Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx') = Y.map φ y :=
              htMap_inj ((Classical.choose_spec (hsurj _ hx')).trans hy_map.symm)
            rw [hy']
            exact ConcreteCategory.congr_hom (sc.inr.naturality φ) y }
  refine ⟨desc, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩ else _) = sc.inl.app U x
    simp only [x.2, ↓reduceDIte]; rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    change (if hx : tMap.app U y ∈ A.obj U then _ else _) = sc.inr.app U y
    by_cases hx : tMap.app U y ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      have hK : y ∈ K.obj U := (htMap_mem_A_iff y).1 hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition U) ⟨y, hK⟩
    · simp only [hx, ↓reduceDIte]
      have hy' : Classical.choose (hsurj (f_bot.app U y) hx) = y :=
        htMap_inj (Classical.choose_spec (hsurj (f_bot.app U y) hx))
      rw [hy']
  · intro g hg1 hg2
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change g.app U x = if hx : x.1 ∈ A.obj U then _ else _
    by_cases hx : x.1 ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg1 U) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      have hEq : f_bot.app U (Classical.choose (hsurj x hx)) = x :=
        Subtype.ext (Classical.choose_spec (hsurj x hx))
      exact (congrArg (g.app U) hEq.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg2 U) (Classical.choose (hsurj x hx)))

/-- For `r' < Fin.last d` and any `α₀ : ⦋d⦌ ⟶ ⦋n⦌`, the inclusion
`(Δ[n] ⊗ Λ[d, r']) ∪ Γ(α₀)(Δ[d]) ↪ Δ[n] ⊗ Δ[d]` lies in `leftAnodyneExtensions`. -/
private lemma graphUnionHornSubcomplex_ι_mem_leftAnodyneExtensions
    (n d : ℕ) (r' : Fin (d + 1)) (hr' : r' < Fin.last d) (α₀ : ⦋d⦌ ⟶ ⦋n⦌) :
    leftAnodyneExtensions (graphUnionHornSubcomplex.{u} n d r' α₀).ι := by
  classical
  let X : SSet.{u} := (Δ[n] : SSet.{u}) ⊗ (Δ[d] : SSet.{u})
  let V := Fin (n + 1) × Fin (d + 1)
  let img : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → Finset V := fun {U} x ↦
    Finset.univ.image (fun t : Fin (U.unop.len + 1) ↦
      ((SSet.stdSimplex.objEquiv x.1).toOrderHom t,
       (SSet.stdSimplex.objEquiv x.2).toOrderHom t))
  have himg_mono : ∀ {U V' : SimplexCategoryᵒᵖ} (φ : U ⟶ V') (x : X.obj U),
      img (X.map φ x) ⊆ img x := by
    intro U V' φ x p hp
    rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
    exact Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩
  let isChain : Finset V → Prop := fun S ↦
    ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p
  have himg_chain : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U), isChain (img x) := by
    intro U x p hp q hq
    rcases Finset.mem_image.1 hp with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.1 hq with ⟨t₂, _, rfl⟩
    rcases le_total t₁ t₂ with h | h
    · exact Or.inl ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
        (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
    · exact Or.inr ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
        (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
  let inC : Finset V → Prop := fun S ↦
    (∃ j : Fin (d + 1), j ≠ r' ∧ j ∉ S.image Prod.snd) ∨
    (∀ p ∈ S, p.1 = α₀.toOrderHom p.2)
  have hinC_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → inC S₂ → inC S₁ := by
    intro S₁ S₂ hsub h
    rcases h with ⟨j, hj, hnot⟩ | h
    · exact Or.inl ⟨j, hj, fun hj1 ↦ hnot (Finset.image_subset_image hsub hj1)⟩
    · exact Or.inr (fun p hp ↦ h p (hsub hp))
  have hmem_graphUnion : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U),
      x ∈ (graphUnionHornSubcomplex.{u} n d r' α₀).obj U ↔ inC (img x) := by
    intro U x
    constructor
    · rintro (h | h)
      · obtain ⟨j, hj, hnot⟩ := (SSet.mem_horn_iff_notMem_range x.2 r').1 h
        refine Or.inl ⟨j, hj, fun hj' ↦ ?_⟩
        rcases Finset.mem_image.1 hj' with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact hnot ⟨t, rfl⟩
      · refine Or.inr (fun p hp ↦ ?_)
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact h t
    · rintro (⟨j, hj, hnot⟩ | h)
      · refine Or.inl ((SSet.mem_horn_iff_notMem_range x.2 r').2 ⟨j, hj, ?_⟩)
        rintro ⟨t, ht⟩
        apply hnot
        exact Finset.mem_image.2
          ⟨((SSet.stdSimplex.objEquiv x.1).toOrderHom t,
            (SSet.stdSimplex.objEquiv x.2).toOrderHom t),
           Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩, ht⟩
      · refine Or.inr (fun t ↦ h _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
  let belowS : Finset V → Finset (Fin (n + 1)) := fun S ↦ (S.filter (fun p ↦ p.2 < r')).image Prod.fst
  let aboveS : Finset V → Finset (Fin (n + 1)) := fun S ↦ (S.filter (fun p ↦ r' < p.2)).image Prod.fst
  let L_val : Finset V → Fin (n + 1) := fun S ↦
    if h : (belowS S).Nonempty then (belowS S).max' h else 0
  let R_val : Finset V → Fin (n + 1) := fun S ↦
    if h : (aboveS S).Nonempty then (aboveS S).min' h else Fin.last n
  let c_val : Finset V → Fin (n + 1) := fun S ↦
    max (L_val S) (min (R_val S) (α₀.toOrderHom r'))
  let c_pt : Finset V → V := fun S ↦ (c_val S, r')
  let dist : Finset V → ℕ := fun S ↦ Int.natAbs ((c_val S : ℤ) - (α₀.toOrderHom r' : ℤ))
  let numKey : Finset V → ℕ := fun S ↦ S.card * (n + 2) + dist S
  have hdist_lt : ∀ (S : Finset V), dist S < n + 2 := by
    intro S; dsimp only [dist]; omega
  have habove_ne : ∀ {S : Finset V}, ¬ inC S → (aboveS S).Nonempty := by
    intro S hnot
    have hlast : Fin.last d ∈ S.image Prod.snd := by
      by_contra h
      exact hnot (Or.inl ⟨Fin.last d, (ne_of_lt hr').symm, h⟩)
    rcases Finset.mem_image.1 hlast with ⟨p, hp, hp2⟩
    exact ⟨p.1, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hp2.symm ▸ hr'⟩, rfl⟩⟩
  have hL_le_R : ∀ {S : Finset V}, isChain S → ¬ inC S → L_val S ≤ R_val S := by
    intro S hch hnot
    have ha : (aboveS S).Nonempty := habove_ne hnot
    dsimp only [L_val, R_val]
    simp only [ha, ↓reduceDIte]
    split_ifs with hb
    · rcases Finset.mem_image.1 (Finset.max'_mem (belowS S) hb) with ⟨p, hp, hp1⟩
      rcases Finset.mem_image.1 (Finset.min'_mem (aboveS S) ha) with ⟨q, hq, hq1⟩
      rcases Finset.mem_filter.1 hp with ⟨hpS, hp2⟩
      rcases Finset.mem_filter.1 hq with ⟨hqS, hq2⟩
      rw [← hp1, ← hq1]
      rcases hch p hpS q hqS with h | h
      · exact h.1
      · exact absurd (lt_trans hp2 hq2) (not_lt_of_ge h.2)
    · exact Fin.zero_le _
  have hc_bounds : ∀ {S : Finset V}, isChain S → ¬ inC S →
      L_val S ≤ c_val S ∧ c_val S ≤ R_val S := by
    intro S hch hnot
    have hLR := hL_le_R hch hnot
    exact ⟨le_max_left _ _, max_le hLR (min_le_left _ _)⟩
  have hinsert_chain : ∀ {S : Finset V}, isChain S → ¬ inC S → isChain (insert (c_pt S) S) := by
    intro S hch hnot p hp q hq
    have ⟨hLc, hcR⟩ := hc_bounds hch hnot
    have ha : (aboveS S).Nonempty := habove_ne hnot
    have hcmp : ∀ x ∈ S, c_pt S ≤ x ∨ x ≤ c_pt S := by
      intro x hx
      rcases lt_trichotomy x.2 r' with hlt | heq | hgt
      · refine Or.inr ⟨?_, le_of_lt hlt⟩
        have hx_mem : x.1 ∈ belowS S :=
          Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hlt⟩, rfl⟩
        have hne : (belowS S).Nonempty := ⟨x.1, hx_mem⟩
        have hle : x.1 ≤ L_val S := by
          dsimp only [L_val]; simp only [hne, ↓reduceDIte]; exact Finset.le_max' _ _ hx_mem
        exact le_trans hle hLc
      · rcases le_total (c_val S) x.1 with h | h
        · exact Or.inl ⟨h, le_of_eq heq.symm⟩
        · exact Or.inr ⟨h, le_of_eq heq⟩
      · refine Or.inl ⟨?_, le_of_lt hgt⟩
        have hx_mem : x.1 ∈ aboveS S :=
          Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hgt⟩, rfl⟩
        have hle : R_val S ≤ x.1 := by
          dsimp only [R_val]; simp only [ha, ↓reduceDIte]; exact Finset.min'_le _ _ hx_mem
        exact le_trans hcR hle
    rcases Finset.mem_insert.1 hp with rfl | hpS <;>
    rcases Finset.mem_insert.1 hq with rfl | hqS
    · exact Or.inl le_rfl
    · exact hcmp q hqS
    · exact (hcmp p hpS).symm
    · exact hch p hpS q hqS
  have hbelow_insert_c : ∀ (S : Finset V) (a : Fin (n + 1)),
      belowS (insert (a, r') S) = belowS S := by
    intro S a; ext x; simp only [belowS, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨p, ⟨rfl | hpS, hlt⟩, rfl⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨p, ⟨hpS, hlt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hlt⟩, rfl⟩; exact ⟨p, ⟨Or.inr hpS, hlt⟩, rfl⟩
  have habove_insert_c : ∀ (S : Finset V) (a : Fin (n + 1)),
      aboveS (insert (a, r') S) = aboveS S := by
    intro S a; ext x; simp only [aboveS, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨p, ⟨rfl | hpS, hgt⟩, rfl⟩
      · exact absurd hgt (lt_irrefl _)
      · exact ⟨p, ⟨hpS, hgt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hgt⟩, rfl⟩; exact ⟨p, ⟨Or.inr hpS, hgt⟩, rfl⟩
  have hbelow_erase_c : ∀ (S : Finset V) (a : Fin (n + 1)),
      belowS (S.erase (a, r')) = belowS S := by
    intro S a; ext x; simp only [belowS, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨⟨_, hpS⟩, hlt⟩, rfl⟩; exact ⟨p, ⟨hpS, hlt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hlt⟩, rfl⟩
      exact ⟨p, ⟨⟨fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt, hpS⟩, hlt⟩, rfl⟩
  have habove_erase_c : ∀ (S : Finset V) (a : Fin (n + 1)),
      aboveS (S.erase (a, r')) = aboveS S := by
    intro S a; ext x; simp only [aboveS, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨⟨_, hpS⟩, hgt⟩, rfl⟩; exact ⟨p, ⟨hpS, hgt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hgt⟩, rfl⟩
      exact ⟨p, ⟨⟨fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt, hpS⟩, hgt⟩, rfl⟩
  have hc_insert : ∀ (S : Finset V), c_val (insert (c_pt S) S) = c_val S := fun S ↦ by
    dsimp only [c_val, L_val, R_val, c_pt]
    rw [hbelow_insert_c, habove_insert_c]
  have hc_erase : ∀ (S : Finset V), c_val (S.erase (c_pt S)) = c_val S := fun S ↦ by
    dsimp only [c_val, L_val, R_val, c_pt]
    rw [hbelow_erase_c, habove_erase_c]
  have herase_not_inC : ∀ {S : Finset V}, ¬ inC S → c_pt S ∈ S → ¬ inC (S.erase (c_pt S)) := by
    intro S hnot hc_in hC
    rcases hC with ⟨j, hj, hnotj⟩ | hall
    · apply hnot; refine Or.inl ⟨j, hj, fun hj' ↦ hnotj ?_⟩
      rcases Finset.mem_image.1 hj' with ⟨p, hp, rfl⟩
      refine Finset.mem_image.2 ⟨p, Finset.mem_erase.2 ⟨?_, hp⟩, rfl⟩
      intro h; rw [h] at hj; exact hj rfl
    · apply hnot; refine Or.inr (fun p hp ↦ ?_)
      by_cases hpeq : p = c_pt S
      · subst hpeq
        have hL_le_t : L_val (S.erase (c_pt S)) ≤ α₀.toOrderHom r' := by
          dsimp only [L_val]
          split_ifs with hb
          · rcases Finset.mem_image.1 (Finset.max'_mem _ hb) with ⟨q, hq, hq1⟩
            rcases Finset.mem_filter.1 hq with ⟨hqE, hq2⟩
            rw [← hq1, hall q hqE]
            exact α₀.toOrderHom.monotone (le_of_lt hq2)
          · exact Fin.zero_le _
        have ht_le_R : α₀.toOrderHom r' ≤ R_val (S.erase (c_pt S)) := by
          have ha : (aboveS (S.erase (c_pt S))).Nonempty := by
            rw [habove_erase_c]; exact habove_ne hnot
          dsimp only [R_val]; simp only [ha, ↓reduceDIte]
          rcases Finset.mem_image.1 (Finset.min'_mem _ ha) with ⟨q, hq, hq1⟩
          rcases Finset.mem_filter.1 hq with ⟨hqE, hq2⟩
          rw [← hq1, hall q hqE]
          exact α₀.toOrderHom.monotone (le_of_lt hq2)
        have hceq : c_val S = α₀.toOrderHom r' := by
          rw [← hc_erase S]; dsimp only [c_val]
          rw [min_eq_right ht_le_R, max_eq_right hL_le_t]
        exact hceq
      · exact hall p (Finset.mem_erase.2 ⟨hpeq, hp⟩)
  have hdist_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → isChain S₂ → ¬ inC S₁ →
      dist S₁ ≤ dist S₂ ∧ (c_val S₁ ≠ c_val S₂ → dist S₁ < dist S₂) := by
    intro S₁ S₂ hsub hch2 hnot1
    have hnot2 : ¬ inC S₂ := fun h ↦ hnot1 (hinC_sub hsub h)
    have hL : L_val S₁ ≤ L_val S₂ := by
      dsimp only [L_val]
      split_ifs with hb1 hb2
      · exact Finset.max'_le _ _ _ (fun x hx ↦
          Finset.le_max' _ _ (Finset.image_subset_image (Finset.filter_subset_filter _ hsub) hx))
      · exact absurd (hb1.mono (Finset.image_subset_image (Finset.filter_subset_filter _ hsub))) hb2
      · exact Fin.zero_le _
      · exact le_rfl
    have hR : R_val S₂ ≤ R_val S₁ := by
      have ha1 : (aboveS S₁).Nonempty := habove_ne hnot1
      have ha2 : (aboveS S₂).Nonempty := habove_ne hnot2
      dsimp only [R_val]; simp only [ha1, ha2, ↓reduceDIte]
      exact Finset.le_min' _ _ _ (fun x hx ↦
        Finset.min'_le _ _ (Finset.image_subset_image (Finset.filter_subset_filter _ hsub) hx))
    have hLR2 : L_val S₂ ≤ R_val S₂ := hL_le_R hch2 hnot2
    dsimp only [dist, c_val]
    have hL' : (L_val S₁ : ℤ) ≤ (L_val S₂ : ℤ) := Int.ofNat_le.2 hL
    have hR' : (R_val S₂ : ℤ) ≤ (R_val S₁ : ℤ) := Int.ofNat_le.2 hR
    have hLR2' : (L_val S₂ : ℤ) ≤ (R_val S₂ : ℤ) := Int.ofNat_le.2 hLR2
    have hfin : ∀ (a b : Fin (n + 1)), a ≠ b → (a : ℤ) ≠ (b : ℤ) := by
      intro a b hab h; exact hab (Fin.ext (Int.ofNat.inj h))
    have hc_int : ∀ (a b c : Fin (n + 1)),
        ((max a (min b c) : Fin (n + 1)) : ℤ) = max (a : ℤ) (min (b : ℤ) (c : ℤ)) := by
      intro a b c
      by_cases hbc : b ≤ c
      · have hbc' : (b : ℤ) ≤ (c : ℤ) := Int.ofNat_le.2 hbc
        rw [min_eq_left hbc, min_eq_left hbc']
        by_cases hab : a ≤ b
        · have hab' : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.2 hab
          rw [max_eq_right hab, max_eq_right hab']
        · have hab' : (b : ℤ) ≤ (a : ℤ) := Int.ofNat_le.2 (le_of_not_ge hab)
          rw [max_eq_left (le_of_not_ge hab), max_eq_left hab']
      · have hbc' : (c : ℤ) ≤ (b : ℤ) := Int.ofNat_le.2 (le_of_not_ge hbc)
        rw [min_eq_right (le_of_not_ge hbc), min_eq_right hbc']
        by_cases hac : a ≤ c
        · have hac' : (a : ℤ) ≤ (c : ℤ) := Int.ofNat_le.2 hac
          rw [max_eq_right hac, max_eq_right hac']
        · have hac' : (c : ℤ) ≤ (a : ℤ) := Int.ofNat_le.2 (le_of_not_ge hac)
          rw [max_eq_left (le_of_not_ge hac), max_eq_left hac']
    rw [hc_int, hc_int]
    constructor
    · omega
    · intro hne
      have hne' := hfin _ _ hne
      rw [hc_int, hc_int] at hne'
      omega
  let topOf : Finset V → Finset V := fun S ↦
    if c_pt S ∈ S then S else insert (c_pt S) S
  let TopChains : Finset (Finset V) :=
    Finset.univ.filter (fun T ↦ isChain T ∧ ¬ inC T ∧ c_pt T ∈ T)
  have htopOf_mem : ∀ {S : Finset V}, isChain S → ¬ inC S → topOf S ∈ TopChains := by
    intro S hch hnot
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only [topOf]; split_ifs with h
      · exact hch
      · exact hinsert_chain hch hnot
    · dsimp only [topOf]; split_ifs with h
      · exact hnot
      · exact fun hC ↦ hnot (hinC_sub (Finset.subset_insert _ _) hC)
    · dsimp only [topOf]; split_ifs with h
      · exact h
      · dsimp only [c_pt]; rw [hc_insert S]; exact Finset.mem_insert_self _ _
  have htopOf_sub_key : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → isChain S₂ → ¬ inC S₁ →
      topOf S₁ = topOf S₂ ∨ numKey (topOf S₁) < numKey (topOf S₂) := by
    intro S₁ S₂ hsub hch2 hnot1
    have hnot2 : ¬ inC S₂ := fun h ↦ hnot1 (hinC_sub hsub h)
    by_cases hEq : S₁ = S₂
    · exact Or.inl (by rw [hEq])
    · have hcard_lt : S₁.card < S₂.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hEq⟩)
      have hdist_top : ∀ (S : Finset V), dist (topOf S) = dist S := fun S ↦ by
        dsimp only [topOf, dist]; split_ifs <;> simp [hc_insert]
      have hcard_top2 : S₂.card ≤ (topOf S₂).card := by
        dsimp only [topOf]; split_ifs
        · exact le_rfl
        · exact Finset.card_le_card (Finset.subset_insert _ _)
      by_cases hc1 : c_pt S₁ ∈ S₁
      · right
        have hcard1 : (topOf S₁).card = S₁.card := by simp [topOf, hc1]
        have hlt : (topOf S₁).card < (topOf S₂).card := lt_of_lt_of_le (hcard1 ▸ hcard_lt) hcard_top2
        dsimp only [numKey]
        have h1 := hdist_lt (topOf S₁)
        have hmul : (topOf S₁).card * (n + 2) + (n + 2) ≤ (topOf S₂).card * (n + 2) := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 2) hlt
        omega
      · have hcard1 : (topOf S₁).card = S₁.card + 1 := by
          dsimp only [topOf]; simp only [hc1, ↓reduceIte]; exact Finset.card_insert_of_notMem hc1
        by_cases hlt : (topOf S₁).card < (topOf S₂).card
        · right
          dsimp only [numKey]
          have h1 := hdist_lt (topOf S₁)
          have hmul : (topOf S₁).card * (n + 2) + (n + 2) ≤ (topOf S₂).card * (n + 2) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 2) hlt
          omega
        · have hcard_eq : (topOf S₁).card = (topOf S₂).card := by omega
          have hc2 : c_pt S₂ ∈ S₂ := by
            by_contra hnotc2
            have hcard2 : (topOf S₂).card = S₂.card + 1 := by
              dsimp only [topOf]; simp only [hnotc2, ↓reduceIte]
              exact Finset.card_insert_of_notMem hnotc2
            omega
          have htop2 : topOf S₂ = S₂ := by simp [topOf, hc2]
          have hcard_s : S₁.card + 1 = S₂.card := by omega
          have hdiff_card : (S₂ \ S₁).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hdiff_card
          have hxS2 : x ∈ S₂ := (Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)).1
          have hS1_eq : S₁ = S₂.erase x := by
            ext y; constructor
            · intro hy
              refine Finset.mem_erase.2 ⟨fun hyx ↦ ?_, hsub hy⟩
              have : y ∈ S₂ \ S₁ := by rw [hyx, hx]; exact Finset.mem_singleton_self x
              exact (Finset.mem_sdiff.1 this).2 hy
            · intro hy
              rcases Finset.mem_erase.1 hy with ⟨hyx, hy2⟩
              by_contra hy1
              have : y ∈ S₂ \ S₁ := Finset.mem_sdiff.2 ⟨hy2, hy1⟩
              rw [hx] at this
              exact hyx (Finset.mem_singleton.1 this)
          by_cases hx_c : x = c_pt S₂
          · left
            rw [hx_c] at hS1_eq
            have hc_eq : c_pt S₁ = c_pt S₂ := by
              dsimp only [c_pt]; rw [hS1_eq, hc_erase]
            rw [htop2]; dsimp only [topOf]; simp only [hc1, ↓reduceIte]
            rw [hc_eq, hS1_eq, Finset.insert_erase hc2]
          · right
            have hc2_in_S1 : c_pt S₂ ∈ S₁ := by
              rw [hS1_eq]; exact Finset.mem_erase.2 ⟨Ne.symm hx_c, hc2⟩
            have hne_c : c_val S₁ ≠ c_val S₂ := by
              intro h; apply hc1
              have : c_pt S₁ = c_pt S₂ := by dsimp only [c_pt]; rw [h]
              rw [this]; exact hc2_in_S1
            have hd_lt : dist S₁ < dist S₂ := (hdist_sub hsub hch2 hnot1).2 hne_c
            dsimp only [numKey]
            rw [hcard_eq, hdist_top S₁, hdist_top S₂]
            omega
  let isDownClosed : Finset (Finset V) → Prop := fun M ↦
    M ⊆ TopChains ∧ ∀ T₁ ∈ TopChains, ∀ T₂ ∈ M, numKey T₁ < numKey T₂ → T₁ ∈ M
  let subOf : ∀ (M : Finset (Finset V)), isDownClosed M → SSet.Subcomplex X := fun M hM ↦
    { obj := fun U ↦ { x : X.obj U | inC (img x) ∨ topOf (img x) ∈ M }
      map := fun {U V'} φ x hx ↦ by
        by_cases hC' : inC (img (X.map φ x))
        · exact Or.inl hC'
        · right
          have hsub : img (X.map φ x) ⊆ img x := himg_mono φ x
          have hnotC : ¬ inC (img x) := fun h ↦ hC' (hinC_sub hsub h)
          have htopM : topOf (img x) ∈ M := hx.resolve_left hnotC
          rcases htopOf_sub_key hsub (himg_chain x) hC' with hEq | hlt
          · rw [hEq]; exact htopM
          · exact hM.2 _ (htopOf_mem (himg_chain _) hC') _ htopM hlt }
  have hTop_dc : isDownClosed TopChains := ⟨Finset.Subset.refl _, fun T₁ hT₁ _ _ _ ↦ hT₁⟩
  have hEmpty_dc : isDownClosed ∅ := ⟨Finset.empty_subset _, fun _ _ _ h _ ↦ absurd h (Finset.notMem_empty _)⟩
  have hstep : ∀ (k : ℕ) (M : Finset (Finset V)) (hM : isDownClosed M),
      (TopChains \ M).card = k →
      leftAnodyneExtensions
        (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          fun U x hx ↦ hx.imp_right (fun h ↦ hM.1 h))) := by
    intro k
    induction k with
    | zero =>
      intro M hM hcard
      have hM_eq : M = TopChains := by
        apply Finset.Subset.antisymm hM.1
        intro T hT
        by_contra hnot
        have hne : (TopChains \ M).Nonempty := ⟨T, Finset.mem_sdiff.2 ⟨hT, hnot⟩⟩
        have hpos : 0 < (TopChains \ M).card := Finset.card_pos.2 hne
        omega
      have hsub_eq : subOf M hM = subOf TopChains hTop_dc := by
        ext U x; simp [subOf, hM_eq]
      have : IsIso (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          fun U x hx ↦ hx.imp_right (fun h ↦ hM.1 h))) := by
        refine ⟨⟨SSet.Subcomplex.homOfLE (le_of_eq hsub_eq.symm), ?_, ?_⟩⟩ <;>
          · first
            | (apply (cancel_mono (subOf M hM).ι).1; simp)
            | (apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp)
      exact leftAnodyneExtensions.of_isIso _
    | succ k ih =>
      intro M hM hcard
      have hne : (TopChains \ M).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨T, hT_diff, hT_min⟩ := Finset.exists_min_image (TopChains \ M) numKey hne
      rcases Finset.mem_sdiff.1 hT_diff with ⟨hT_top, hT_notM⟩
      rcases Finset.mem_filter.1 hT_top with ⟨_, hT_ch, hT_notC, hT_c⟩
      let M' : Finset (Finset V) := insert T M
      have hM'_dc : isDownClosed M' := by
        refine ⟨Finset.insert_subset hT_top hM.1, fun T₁ hT₁ T₂ hT₂ hlt ↦ ?_⟩
        rcases Finset.mem_insert.1 hT₂ with rfl | hT₂M
        · refine Finset.mem_insert_of_mem ?_
          by_contra hnotM
          have hge := hT_min T₁ (Finset.mem_sdiff.2 ⟨hT₁, hnotM⟩)
          omega
        · exact Finset.mem_insert_of_mem (hM.2 T₁ hT₁ T₂ hT₂M hlt)
      have hM'_card : (TopChains \ M').card = k := by
        have hEq : TopChains \ M' = (TopChains \ M).erase T := by
          ext S; simp [M', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem hT_diff, hcard]
        simp
      have hle1 : subOf M hM ≤ subOf M' hM'_dc :=
        fun U x hx ↦ hx.imp_right (fun h ↦ Finset.mem_insert_of_mem h)
      have hle2 : subOf M' hM'_dc ≤ subOf TopChains hTop_dc :=
        fun U x hx ↦ hx.imp_right (fun h ↦ hM'_dc.1 h)
      have hcomp_eq : SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          le_trans hle1 hle2) =
          SSet.Subcomplex.homOfLE hle1 ≫ SSet.Subcomplex.homOfLE hle2 := by
        apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp
      rw [hcomp_eq]
      refine leftAnodyneExtensions.comp_mem _ _ ?_ (ih M' hM'_dc hM'_card)
      -- Show `SSet.Subcomplex.homOfLE hle1` is a pushout of a left horn `Λ[m, s].ι`.
      obtain ⟨a_hi, ha_hi⟩ := habove_ne hT_notC
      rcases Finset.mem_image.1 ha_hi with ⟨p_hi, hp_hi, _⟩
      rcases Finset.mem_filter.1 hp_hi with ⟨hp_hi_T, hp_hi_gt⟩
      have hT_card_ge2 : 2 ≤ T.card := by
        have hne_pt : c_pt T ≠ p_hi := by
          intro h; have := congrArg Prod.snd h; exact ne_of_lt hp_hi_gt this
        exact Finset.one_lt_card.2 ⟨c_pt T, hT_c, p_hi, hp_hi_T, hne_pt⟩
      let m : ℕ := T.card - 1
      have hm_eq : m + 1 = T.card := Nat.sub_add_cancel (by omega)
      let Tlex : Finset (Fin (n + 1) ×ₗ Fin (d + 1)) := T.image toLex
      have hTlex_card : Tlex.card = m + 1 := by
        rw [Finset.card_image_of_injective _ toLex.injective, hm_eq]
      let enumLex : Fin (m + 1) ↪o Fin (n + 1) ×ₗ Fin (d + 1) := Tlex.orderEmbOfFin hTlex_card
      let enumV : Fin (m + 1) → V := fun i ↦ ofLex (enumLex i)
      have henumV_mem : ∀ i : Fin (m + 1), enumV i ∈ T := by
        intro i
        have hmem : enumLex i ∈ Tlex := Tlex.orderEmbOfFin_mem hTlex_card i
        rcases Finset.mem_image.1 hmem with ⟨p, hp, hp_eq⟩
        have : enumV i = p := by dsimp only [enumV]; rw [← hp_eq]; rfl
        rw [this]; exact hp
      have henumV_surj : ∀ p ∈ T, ∃ i : Fin (m + 1), enumV i = p := by
        intro p hp
        have hmem : toLex p ∈ Tlex := Finset.mem_image.2 ⟨p, hp, rfl⟩
        have hmem' : toLex p ∈ Set.range enumLex := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        rcases hmem' with ⟨i, hi⟩
        exact ⟨i, by dsimp only [enumV]; rw [hi]; rfl⟩
      have henumV_mono : ∀ {i j : Fin (m + 1)}, i ≤ j → enumV i ≤ enumV j := by
        intro i j hij
        have hlex : enumLex i ≤ enumLex j := enumLex.monotone hij
        rcases hT_ch (enumV i) (henumV_mem i) (enumV j) (henumV_mem j) with h | h
        · exact h
        · have hle_lex : enumLex j ≤ enumLex i := by
            rcases eq_or_lt_of_le h.1 with h1 | h1
            · exact Prod.Lex.le_iff.2 (Or.inr ⟨h1, h.2⟩)
            · exact Prod.Lex.le_iff.2 (Or.inl h1)
          have heq : i = j := enumLex.injective (le_antisymm hlex hle_lex)
          rw [heq]
      have henumV_inj : Function.Injective enumV := by
        intro i j h
        exact enumLex.injective (by apply ofLex.injective; exact h)
      obtain ⟨s, hs_eq⟩ := henumV_surj (c_pt T) hT_c
      obtain ⟨i_hi, hi_hi_eq⟩ := henumV_surj p_hi hp_hi_T
      have hs_lt_last : s < Fin.last m := by
        have hlt : s < i_hi := by
          by_contra hge
          have hle : enumV i_hi ≤ enumV s := henumV_mono (le_of_not_gt hge)
          rw [hi_hi_eq, hs_eq] at hle
          exact not_lt_of_ge hle.2 hp_hi_gt
        exact lt_of_lt_of_le hlt (Fin.le_last i_hi)
      let t1 : ⦋m⦌ ⟶ ⦋n⦌ :=
        SimplexCategory.Hom.mk ⟨fun i ↦ (enumV i).1, fun _ _ h ↦ (henumV_mono h).1⟩
      let t2 : ⦋m⦌ ⟶ ⦋d⦌ :=
        SimplexCategory.Hom.mk ⟨fun i ↦ (enumV i).2, fun _ _ h ↦ (henumV_mono h).2⟩
      let tMap : (Δ[m] : SSet.{u}) ⟶ X :=
        { app := fun U ↦ TypeCat.ofHom fun σ ↦
            (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv σ ≫ t1),
             SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv σ ≫ t2))
          naturality := fun U V' φ ↦ by
            apply ConcreteCategory.hom_ext; intro σ
            apply Prod.ext <;> (apply SSet.stdSimplex.ext; intro t; rfl) }
      have htMap_img : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m] : SSet.{u}).obj U),
          img (tMap.app U σ) = Finset.univ.image (fun t ↦ enumV ((SSet.stdSimplex.objEquiv σ).toOrderHom t)) := by
        intro U σ; ext p; simp [img, tMap, t1, t2]
      have htMap_sub_T : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m] : SSet.{u}).obj U),
          img (tMap.app U σ) ⊆ T := by
        intro U σ p hp
        rw [htMap_img σ] at hp
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact henumV_mem _
      have htMap_mem_M' : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M' hM'_dc).obj U := by
        intro U σ
        by_cases hC : inC (img (tMap.app U σ))
        · exact Or.inl hC
        · right
          have hT_topOf : topOf T = T := by simp [topOf, hT_c]
          rcases htopOf_sub_key (htMap_sub_T σ) hT_ch hC with hEq | hlt
          · rw [hEq, hT_topOf]; exact Finset.mem_insert_self T M
          · rw [hT_topOf] at hlt
            exact hM'_dc.2 _ (htopOf_mem (himg_chain _) hC) T (Finset.mem_insert_self T M) hlt
      have htMap_mem_M_iff : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M hM).obj U ↔ σ ∈ (SSet.horn.{u} m s).obj U := by
        intro U σ
        constructor
        · intro hmem
          by_contra hnotH
          have hrange : ∀ j : Fin (m + 1), j ≠ s → j ∈ Set.range (SSet.stdSimplex.objEquiv σ).toOrderHom := by
            intro j hj
            by_contra hnot
            exact hnotH ((SSet.mem_horn_iff_notMem_range σ s).2 ⟨j, hj, hnot⟩)
          have hsub_erase : T.erase (c_pt T) ⊆ img (tMap.app U σ) := by
            intro p hp
            rcases Finset.mem_erase.1 hp with ⟨hpne, hpT⟩
            obtain ⟨j, rfl⟩ := henumV_surj p hpT
            have hjs : j ≠ s := fun h ↦ hpne (by rw [h, hs_eq])
            obtain ⟨t, ht⟩ := hrange j hjs
            rw [htMap_img σ]
            exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, by rw [ht]⟩
          have hnotC_s : ¬ inC (img (tMap.app U σ)) := fun hC ↦
            herase_not_inC hT_notC hT_c (hinC_sub hsub_erase hC)
          have htop_eq : topOf (img (tMap.app U σ)) = T := by
            by_cases hc_in : c_pt T ∈ img (tMap.app U σ)
            · have hEq : img (tMap.app U σ) = T :=
                Finset.Subset.antisymm (htMap_sub_T σ) (fun p hp ↦ by
                  by_cases hpc : p = c_pt T
                  · rw [hpc]; exact hc_in
                  · exact hsub_erase (Finset.mem_erase.2 ⟨hpc, hp⟩))
              rw [hEq]; simp [topOf, hT_c]
            · have hEq : img (tMap.app U σ) = T.erase (c_pt T) :=
                Finset.Subset.antisymm
                  (fun p hp ↦ Finset.mem_erase.2 ⟨fun h ↦ hc_in (h ▸ hp), htMap_sub_T σ hp⟩)
                  hsub_erase
              rw [hEq]; dsimp only [topOf]
              have hcp : c_pt (T.erase (c_pt T)) = c_pt T := by
                dsimp only [c_pt]; rw [hc_erase]
              rw [hcp]
              simp only [Finset.notMem_erase, ↓reduceIte, Finset.insert_erase hT_c]
          rcases hmem with hC | hM_mem
          · exact hnotC_s hC
          · rw [htop_eq] at hM_mem; exact hT_notM hM_mem
        · intro hH
          by_cases hC : inC (img (tMap.app U σ))
          · exact Or.inl hC
          · right
            obtain ⟨j, hjs, hnotj⟩ := (SSet.mem_horn_iff_notMem_range σ s).1 hH
            have hsub_er : img (tMap.app U σ) ⊆ T.erase (enumV j) := by
              intro p hp
              rw [htMap_img σ] at hp
              rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
              exact Finset.mem_erase.2 ⟨fun h ↦ hnotj ⟨t, henumV_inj h⟩, henumV_mem _⟩
            have hT_topOf : topOf T = T := by simp [topOf, hT_c]
            have hne_top : topOf (img (tMap.app U σ)) ≠ T := by
              intro hEq
              have hj_in_top : enumV j ∈ topOf (img (tMap.app U σ)) := hEq ▸ henumV_mem j
              dsimp only [topOf] at hj_in_top
              split_ifs at hj_in_top with hc_in
              · exact (Finset.mem_erase.1 (hsub_er hj_in_top)).1 rfl
              · rcases Finset.mem_insert.1 hj_in_top with hjeq | hj_in
                · have hc_eq : c_pt (img (tMap.app U σ)) = c_pt T := by
                    have : c_val (img (tMap.app U σ)) = c_val (topOf (img (tMap.app U σ))) := by
                      dsimp only [topOf]; simp only [hc_in, ↓reduceIte]; exact (hc_insert _).symm
                    dsimp only [c_pt]; rw [this, hEq]
                  rw [hc_eq, ← hs_eq] at hjeq
                  exact hjs (henumV_inj hjeq)
                · exact (Finset.mem_erase.1 (hsub_er hj_in)).1 rfl
            rcases htopOf_sub_key (htMap_sub_T σ) hT_ch hC with hEq | hlt
            · exact absurd (hEq.trans hT_topOf) hne_top
            · rw [hT_topOf] at hlt
              by_contra hnotM
              have hge := hT_min _ (Finset.mem_sdiff.2 ⟨htopOf_mem (himg_chain _) hC, hnotM⟩)
              omega
      have htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {σ₁ σ₂ : (Δ[m] : SSet.{u}).obj U},
          tMap.app U σ₁ = tMap.app U σ₂ → σ₁ = σ₂ := by
        intro U σ₁ σ₂ h
        apply SSet.stdSimplex.ext; intro t
        apply henumV_inj
        exact Prod.ext
          (congrArg (fun (p : X.obj U) ↦ (SSet.stdSimplex.objEquiv p.1).toOrderHom t) h)
          (congrArg (fun (p : X.obj U) ↦ (SSet.stdSimplex.objEquiv p.2).toOrderHom t) h)
      have hinv_ex : ∀ {U : SimplexCategoryᵒᵖ} (x : (subOf M' hM'_dc : SSet.{u}).obj U),
          x.1 ∉ (subOf M hM).obj U → ∃ σ : (Δ[m] : SSet.{u}).obj U, tMap.app U σ = x.1 := by
        intro U x hnotM
        have hnotC : ¬ inC (img x.1) := fun h ↦ hnotM (Or.inl h)
        have htop_eq : topOf (img x.1) = T := by
          rcases x.2 with hC | hM'
          · exact absurd hC hnotC
          · rcases Finset.mem_insert.1 hM' with hEq | hM_mem
            · exact hEq
            · exact absurd (Or.inr hM_mem) hnotM
        have hsubT : img x.1 ⊆ T := by
          rw [← htop_eq]; dsimp only [topOf]; split_ifs
          · exact Finset.Subset.refl _
          · exact Finset.subset_insert _ _
        let idx : Fin (U.unop.len + 1) → Fin (m + 1) := fun t ↦
          Classical.choose (henumV_surj
            ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t,
             (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t)
            (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_spec : ∀ t, enumV (idx t) =
            ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t,
             (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t) := fun t ↦
          Classical.choose_spec (henumV_surj _ (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_mono : Monotone idx := by
          intro t₁ t₂ ht
          by_contra hgt
          have hle : enumV (idx t₂) ≤ enumV (idx t₁) := henumV_mono (le_of_not_ge hgt)
          have hge : enumV (idx t₁) ≤ enumV (idx t₂) := by
            rw [hidx_spec t₁, hidx_spec t₂]
            exact ⟨(SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone ht,
                   (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone ht⟩
          have heq : idx t₁ = idx t₂ := henumV_inj (le_antisymm hge hle)
          exact hgt (le_of_eq heq)
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨idx, hidx_mono⟩), ?_⟩
        apply Prod.ext
        · apply SSet.stdSimplex.ext; intro t; exact congrArg Prod.fst (hidx_spec t)
        · apply SSet.stdSimplex.ext; intro t; exact congrArg Prod.snd (hidx_spec t)
      have hpo := isPushout_subcomplex_of_monic_cover hle1 (SSet.horn.{u} m s) tMap
        htMap_inj htMap_mem_M' htMap_mem_M_iff hinv_ex
      exact leftAnodyneExtensions.of_isPushout hpo (horn_ι_mem_leftAnodyneExtensions hs_lt_last)
  have hEmpty_eq : subOf ∅ hEmpty_dc = graphUnionHornSubcomplex.{u} n d r' α₀ := by
    ext U x; simp [subOf, hmem_graphUnion]
  have hTop_eq : subOf TopChains hTop_dc = ⊤ := by
    ext U x; constructor
    · intro _; trivial
    · intro _
      by_cases hC : inC (img x)
      · exact Or.inl hC
      · exact Or.inr (htopOf_mem (himg_chain x) hC)
  have hLA := hstep TopChains.card ∅ hEmpty_dc (by simp)
  let e : Arrow.mk (graphUnionHornSubcomplex.{u} n d r' α₀).ι ≅
      Arrow.mk (SSet.Subcomplex.homOfLE (show subOf ∅ hEmpty_dc ≤ subOf TopChains hTop_dc from
        fun U x hx ↦ hx.imp_right (fun h ↦ hEmpty_dc.1 h))) :=
    Arrow.isoMk
      { hom := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq.symm)
        inv := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq)
        hom_inv_id := by apply (cancel_mono (graphUnionHornSubcomplex.{u} n d r' α₀).ι).1; simp
        inv_hom_id := by apply (cancel_mono (subOf ∅ hEmpty_dc).ι).1; simp }
      { hom := { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x, by rw [hTop_eq]; trivial⟩
                 naturality := fun _ _ _ ↦ rfl }
        inv := (subOf TopChains hTop_dc).ι
        hom_inv_id := rfl
        inv_hom_id := by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl }
      (by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff e).2 hLA

/-- Relative nerve subcomplex `relSub A ⊆ Δ[n] ⊗ X` for a monotone chain of subcomplexes
`A : Fin (n + 1) → SSet.Subcomplex X`. A simplex `(α, x)` belongs to `relSub A` iff every face
whose `Δ[n]`-component lands in `{0, ..., i}` has its `X`-component in `A i`. -/
private def relSub {n : ℕ} {X : SSet.{u}} (A : Fin (n + 1) → SSet.Subcomplex X) :
    SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ X) where
  obj U :=
    { p : ((Δ[n] : SSet.{u}) ⊗ X).obj U |
      ∀ (i : Fin (n + 1)) {V : SimplexCategoryᵒᵖ} (φ : U ⟶ V),
        (∀ t : Fin (V.unop.len + 1),
          (SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map φ p.1)).toOrderHom t ≤ i) →
        X.map φ p.2 ∈ (A i).obj V }
  map {U V} φ p hp := by
    intro i W ψ hψ
    have hcomp : X.map ψ (X.map φ p.2) = X.map (φ ≫ ψ) p.2 := by
      simp
    change X.map ψ (X.map φ p.2) ∈ (A i).obj W
    rw [hcomp]
    refine hp i (φ ≫ ψ) (fun t ↦ ?_)
    have h1 : (Δ[n] : SSet.{u}).map (φ ≫ ψ) p.1 =
        (Δ[n] : SSet.{u}).map ψ ((Δ[n] : SSet.{u}).map φ p.1) := by
      simp
    rw [h1]
    exact hψ t

/-- The projection `relSub A ⟶ Δ[n]`. -/
private abbrev relSubProj {n : ℕ} {X : SSet.{u}} (A : Fin (n + 1) → SSet.Subcomplex X) :
    (relSub A : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) :=
  (relSub A).ι ≫ SemiCartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) X

/-- If `A : Fin (n + 1) → SSet.Subcomplex X` is monotone and every `A i` is a Kan complex,
then `relSubProj A : relSub A ⟶ Δ[n]` is a `LeftFibration`. -/
private lemma relSubProj_leftFibration {n : ℕ} {X : SSet.{u}}
    (A : Fin (n + 1) → SSet.Subcomplex X) (hA_mono : Monotone A)
    (hKan : ∀ i : Fin (n + 1), SSet.KanComplex (A i : SSet.{u})) :
    LeftFibration (relSubProj A) := by
  refine ⟨fun {K L} m hm ↦ ?_⟩
  cases hm with
  | @intro d r hr =>
  constructor
  intro u v sq
  let α : ⦋d + 1⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv v)
  have hv : v = SSet.stdSimplex.map α := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext; intro t; rfl
  let iTop : Fin (n + 1) := α.toOrderHom (Fin.last (d + 1))
  have hu_in_top : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Λ[d + 1, r] : SSet.{u}).obj U),
      (u.app U σ).1.2 ∈ (A iTop).obj U := by
    intro U σ
    have hq := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U) σ
    have h1 : (u.app U σ).1.1 = v.app U σ.1 := hq
    have hmem := (u.app U σ).2 iTop (𝟙 U) (fun t ↦ by
      have hid : (Δ[n] : SSet.{u}).map (𝟙 U) (u.app U σ).1.1 = (u.app U σ).1.1 := by simp
      rw [hid, h1, hv]
      exact α.toOrderHom.monotone (Fin.le_last _))
    have hidX : X.map (𝟙 U) (u.app U σ).1.2 = (u.app U σ).1.2 := by simp
    rwa [hidX] at hmem
  let uTop : (Λ[d + 1, r] : SSet.{u}) ⟶ (A iTop : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun σ ↦ ⟨(u.app U σ).1.2, hu_in_top σ⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext
        exact congrArg (fun p : (relSub A).obj V ↦ p.1.2)
          (ConcreteCategory.congr_hom (u.naturality φ) σ) }
  have := hKan iTop
  obtain ⟨lTop, hlTop⟩ := SSet.KanComplex.hornFilling (S := (A iTop : SSet.{u})) (n := d) (i := r) uTop
  have hl_mem : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[d + 1] : SSet.{u}).obj U),
      (v.app U σ, (lTop.app U σ).1) ∈ (relSub A).obj U := by
    intro U σ i V φ hφ
    by_cases hi : iTop ≤ i
    · exact hA_mono hi V ((A iTop).map φ (lTop.app U σ).2)
    · have hlt : i < iTop := lt_of_not_ge hi
      let τ : (Δ[d + 1] : SSet.{u}).obj V := (Δ[d + 1] : SSet.{u}).map φ σ
      have hτ_horn : τ ∈ (SSet.horn.{u} (d + 1) r).obj V := by
        apply (SSet.mem_horn_iff_notMem_range τ r).2
        refine ⟨Fin.last (d + 1), ne_of_gt hr, ?_⟩
        rintro ⟨t, ht⟩
        have hle := hφ t
        have hmap : (Δ[n] : SSet.{u}).map φ (v.app U σ) = v.app V τ :=
          (ConcreteCategory.congr_hom (v.naturality φ) σ).symm
        rw [hmap, hv] at hle
        change α.toOrderHom ((SSet.stdSimplex.objEquiv τ).toOrderHom t) ≤ i at hle
        have hlast : (SSet.stdSimplex.objEquiv τ).toOrderHom t = Fin.last (d + 1) := ht
        rw [hlast] at hle
        exact not_lt_of_ge hle hlt
      have hnat_l : X.map φ (lTop.app U σ).1 = (lTop.app V τ).1 :=
        by
          have h := ConcreteCategory.congr_hom (lTop.naturality φ).symm σ
          simp only [types_comp_apply] at h
          exact congrArg Subtype.val h
      have hfac := congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app hlTop.symm V) ⟨τ, hτ_horn⟩)
      rw [hnat_l, show (lTop.app V τ).1 = (u.app V ⟨τ, hτ_horn⟩).1.2 from hfac]
      have hq := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w V) ⟨τ, hτ_horn⟩
      have h1 : (u.app V ⟨τ, hτ_horn⟩).1.1 = (Δ[n] : SSet.{u}).map φ (v.app U σ) := by
        change ((u ≫ relSubProj A).app V) ⟨τ, hτ_horn⟩ = _
        rw [hq]; exact ConcreteCategory.congr_hom (v.naturality φ) σ
      have hmem := (u.app V ⟨τ, hτ_horn⟩).2 i (𝟙 V) (fun t ↦ by
        have hid : (Δ[n] : SSet.{u}).map (𝟙 V) (u.app V ⟨τ, hτ_horn⟩).1.1 =
            (u.app V ⟨τ, hτ_horn⟩).1.1 := by simp
        rw [hid, h1]; exact hφ t)
      have hidX : X.map (𝟙 V) (u.app V ⟨τ, hτ_horn⟩).1.2 = (u.app V ⟨τ, hτ_horn⟩).1.2 := by simp
      rwa [hidX] at hmem
  let l : (Δ[d + 1] : SSet.{u}) ⟶ (relSub A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun σ ↦ ⟨(v.app U σ, (lTop.app U σ).1), hl_mem σ⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext; apply Prod.ext
        · exact ConcreteCategory.congr_hom (v.naturality φ) σ
        · exact congrArg Subtype.val (ConcreteCategory.congr_hom (lTop.naturality φ) σ) }
  refine ⟨⟨{
    l := l
    fac_left := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
      apply Subtype.ext; apply Prod.ext
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U) σ).symm
      · exact congrArg Subtype.val
          (ConcreteCategory.congr_hom (NatTrans.congr_app hlTop.symm U) σ)
    fac_right := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ; rfl
  }⟩⟩

/-- The fiber of `relSubProj A : relSub A ⟶ Δ[n]` over vertex `i` is isomorphic to `A i`. -/
private def relSubFiberIso {n : ℕ} {X : SSet.{u}}
    (A : Fin (n + 1) → SSet.Subcomplex X) (hA_mono : Monotone A) (i : Fin (n + 1)) :
    pullback (relSubProj A)
      (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)) ≅
      (A i : SSet.{u}) :=
  let fst := pullback.fst (relSubProj A)
    (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))
  let homMap : pullback (relSubProj A)
      (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)) ⟶
      (A i : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ⟨(fst.app U p).1.2, by
          have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := relSubProj A)
              (g := endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))) U) p
          have hmem := (fst.app U p).2 i (𝟙 U) (fun t ↦ by
            have hid : (Δ[n] : SSet.{u}).map (𝟙 U) (fst.app U p).1.1 = (fst.app U p).1.1 := by simp
            rw [hid]
            change (SSet.stdSimplex.objEquiv ((fst ≫ relSubProj A).app U p)).toOrderHom t ≤ i
            rw [hcond]; exact le_rfl)
          have hidX : X.map (𝟙 U) (fst.app U p).1.2 = (fst.app U p).1.2 := by simp
          rwa [hidX] at hmem⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        exact congrArg (fun q : (relSub A).obj V ↦ q.1.2)
          (ConcreteCategory.congr_hom (fst.naturality φ) p) }
  let inv1 : (A i : SSet.{u}) ⟶ (relSub A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋n⦌ i), x.1), by
          intro j V φ hφ
          have hij : i ≤ j := hφ 0
          exact hA_mono hij V ((A i).map φ x.2)⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; apply Prod.ext
        · apply SSet.stdSimplex.ext; intro t; rfl
        · rfl }
  let hinv_cond : inv1 ≫ relSubProj A =
      toDeltaZero (A i : SSet.{u}) ≫
        endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.ext; intro t; rfl
  { hom := homMap
    inv := pullback.lift inv1 (toDeltaZero (A i : SSet.{u})) hinv_cond
    hom_inv_id := by
      apply pullback.hom_ext
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
        simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
        apply Subtype.ext; apply Prod.ext
        · have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := relSubProj A)
              (g := endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))) U) p
          change SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋n⦌ i) =
            (fst ≫ relSubProj A).app U p
          rw [hcond]; apply SSet.stdSimplex.ext; intro t; rfl
        · rfl
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    inv_hom_id := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.lift_fst inv1 (toDeltaZero (A i : SSet.{u})) hinv_cond) U) x
      exact congrArg (fun q : (relSub A).obj U ↦ q.1.2) h }

/-- Subcomplex of `relSub G` (for `G : Fin (n + 1) → SSet.Subcomplex Δ[m]`) consisting of
simplices `(α, β)` with `α ∈ Λ[n, k]` or `β ∈ ∂Δ[m]`. -/
private def relSubBoundaryOrHorn {n m : ℕ} (G : Fin (n + 1) → SSet.Subcomplex (Δ[m] : SSet.{u}))
    (k : Fin (n + 1)) :
    SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) where
  obj U :=
    { p : ((Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})).obj U |
      p ∈ (relSub G).obj U ∧
      (p.1 ∈ (SSet.horn.{u} n k).obj U ∨ p.2 ∈ (SSet.boundary.{u} m).obj U) }
  map {_U _V} φ _p hp :=
    ⟨(relSub G).map φ hp.1,
      hp.2.imp (fun h ↦ (SSet.horn.{u} n k).map φ h) (fun h ↦ (SSet.boundary.{u} m).map φ h)⟩

/-- For `0 < k < Fin.last n` and any family `G : Fin (n + 1) → SSet.Subcomplex Δ[m]`,
the inclusion `relSubBoundaryOrHorn G k ≤ relSub G` is in `SSet.innerAnodyneExtensions`. -/
private lemma relSub_stdSimplex_horn_mem_innerAnodyneExtensions
    {n m : ℕ} (k : Fin (n + 1)) (hk0 : 0 < k) (hkn : k < Fin.last n)
    (G : Fin (n + 1) → SSet.Subcomplex (Δ[m] : SSet.{u})) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} G k ≤ relSub G from
        fun _ _ hp ↦ hp.1)) := by
  classical
  let X : SSet.{u} := (Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})
  let V := Fin (n + 1) × Fin (m + 1)
  let img : ∀ {U : SimplexCategoryᵒᵖ}, X.obj U → Finset V := fun {U} x ↦
    Finset.univ.image (fun t : Fin (U.unop.len + 1) ↦
      ((SSet.stdSimplex.objEquiv x.1).toOrderHom t,
       (SSet.stdSimplex.objEquiv x.2).toOrderHom t))
  have himg_mono : ∀ {U V' : SimplexCategoryᵒᵖ} (φ : U ⟶ V') (x : X.obj U),
      img (X.map φ x) ⊆ img x := by
    intro U V' φ x p hp
    rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
    exact Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩
  let isChain : Finset V → Prop := fun S ↦ ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p
  have himg_chain : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U), isChain (img x) := by
    intro U x p hp q hq
    rcases Finset.mem_image.1 hp with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.1 hq with ⟨t₂, _, rfl⟩
    rcases le_total t₁ t₂ with h | h
    · exact Or.inl ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
                    (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
    · exact Or.inr ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
                    (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
  let inG : Fin (n + 1) → Finset (Fin (m + 1)) → Prop := fun i F ↦
    ∀ {U : SimplexCategoryᵒᵖ} (β : (Δ[m] : SSet.{u}).obj U),
      Finset.univ.image (fun t ↦ (SSet.stdSimplex.objEquiv β).toOrderHom t) ⊆ F →
      β ∈ (G i).obj U
  let inRel : Finset V → Prop := fun S ↦
    ∀ i : Fin (n + 1), inG i ((S.filter (fun p ↦ p.1 ≤ i)).image Prod.snd)
  have hinRel_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → inRel S₂ → inRel S₁ := by
    intro S₁ S₂ hsub h2 i U β hβ
    exact h2 i β (hβ.trans (Finset.image_subset_image (Finset.filter_subset_filter _ hsub)))
  have hmem_relSub : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U),
      x ∈ (relSub G).obj U ↔ inRel (img x) := by
    intro U x; constructor
    · intro hx i W β hβ
      have hex : ∀ t : Fin (W.unop.len + 1),
          ∃ s : Fin (U.unop.len + 1),
            (SSet.stdSimplex.objEquiv x.1).toOrderHom s ≤ i ∧
            (SSet.stdSimplex.objEquiv x.2).toOrderHom s =
              (SSet.stdSimplex.objEquiv β).toOrderHom t := by
        intro t
        have hm := hβ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
        rcases Finset.mem_image.1 hm with ⟨p, hp, hp2⟩
        rcases Finset.mem_filter.1 hp with ⟨hp_img, hp1⟩
        rcases Finset.mem_image.1 hp_img with ⟨s, _, rfl⟩
        exact ⟨s, hp1, hp2⟩
      let idxSet : Fin (W.unop.len + 1) → Finset (Fin (U.unop.len + 1)) := fun t ↦
        Finset.univ.filter (fun s ↦
          (SSet.stdSimplex.objEquiv x.1).toOrderHom s ≤ i ∧
          (SSet.stdSimplex.objEquiv x.2).toOrderHom s =
            (SSet.stdSimplex.objEquiv β).toOrderHom t)
      have hne : ∀ t, (idxSet t).Nonempty := fun t ↦ by
        obtain ⟨s, hs1, hs2⟩ := hex t
        exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1, hs2⟩⟩
      let φFun : Fin (W.unop.len + 1) → Fin (U.unop.len + 1) := fun t ↦ (idxSet t).min' (hne t)
      have hφ_spec : ∀ t,
          (SSet.stdSimplex.objEquiv x.1).toOrderHom (φFun t) ≤ i ∧
          (SSet.stdSimplex.objEquiv x.2).toOrderHom (φFun t) =
            (SSet.stdSimplex.objEquiv β).toOrderHom t := fun t ↦
        (Finset.mem_filter.1 (Finset.min'_mem _ (hne t))).2
      have hφ_mono : Monotone φFun := by
        intro t₁ t₂ ht
        by_cases heq : (SSet.stdSimplex.objEquiv β).toOrderHom t₁ =
            (SSet.stdSimplex.objEquiv β).toOrderHom t₂
        · have hset : idxSet t₁ = idxSet t₂ := by
            ext s; simp only [idxSet, Finset.mem_filter, heq]
          exact le_of_eq (by dsimp only [φFun]; congr 1)
        · have hlt : (SSet.stdSimplex.objEquiv β).toOrderHom t₁ <
              (SSet.stdSimplex.objEquiv β).toOrderHom t₂ :=
            lt_of_le_of_ne ((SSet.stdSimplex.objEquiv β).toOrderHom.monotone ht) heq
          by_contra hgt
          have hle := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (le_of_not_ge hgt)
          rw [(hφ_spec t₂).2, (hφ_spec t₁).2] at hle
          exact not_lt_of_ge hle hlt
      let φ : W.unop ⟶ U.unop := SimplexCategory.Hom.mk ⟨φFun, hφ_mono⟩
      have hβ_eq : (Δ[m] : SSet.{u}).map φ.op x.2 = β := by
        apply SSet.stdSimplex.ext; intro t; exact (hφ_spec t).2
      rw [← hβ_eq]
      exact hx i φ.op (fun t ↦ (hφ_spec t).1)
    · intro hRel i W φ hφ
      refine hRel i ((Δ[m] : SSet.{u}).map φ x.2) (fun v hv ↦ ?_)
      rcases Finset.mem_image.1 hv with ⟨t, _, rfl⟩
      refine Finset.mem_image.2 ⟨((SSet.stdSimplex.objEquiv x.1).toOrderHom (φ.unop.toOrderHom t),
        (SSet.stdSimplex.objEquiv x.2).toOrderHom (φ.unop.toOrderHom t)), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨φ.unop.toOrderHom t, Finset.mem_univ _, rfl⟩, hφ t⟩
  let inC : Finset V → Prop := fun S ↦
    (∃ j : Fin (n + 1), j ≠ k ∧ j ∉ S.image Prod.fst) ∨
    (∃ v : Fin (m + 1), v ∉ S.image Prod.snd)
  have hinC_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → inC S₂ → inC S₁ := by
    intro S₁ S₂ hsub h
    rcases h with ⟨j, hj, hnot⟩ | ⟨v, hnot⟩
    · exact Or.inl ⟨j, hj, fun hm ↦ hnot (Finset.image_subset_image hsub hm)⟩
    · exact Or.inr ⟨v, fun hm ↦ hnot (Finset.image_subset_image hsub hm)⟩
  have hmem_C : ∀ {U : SimplexCategoryᵒᵖ} (x : X.obj U),
      (x.1 ∈ (SSet.horn.{u} n k).obj U ∨ x.2 ∈ (SSet.boundary.{u} m).obj U) ↔ inC (img x) := by
    intro U x; constructor
    · rintro (hx | hx)
      · obtain ⟨j, hj, hnot⟩ := (SSet.mem_horn_iff_notMem_range x.1 k).1 hx
        refine Or.inl ⟨j, hj, fun hm ↦ hnot ?_⟩
        rcases Finset.mem_image.1 hm with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact ⟨t, rfl⟩
      · obtain ⟨v, hnot⟩ := (SSet.mem_boundary_iff_notMem_range x.2).1 hx
        refine Or.inr ⟨v, fun hm ↦ hnot ?_⟩
        rcases Finset.mem_image.1 hm with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact ⟨t, rfl⟩
    · rintro (⟨j, hj, hnot⟩ | ⟨v, hnot⟩)
      · refine Or.inl ((SSet.mem_horn_iff_notMem_range x.1 k).2 ⟨j, hj, ?_⟩)
        rintro ⟨t, ht⟩; apply hnot
        exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩, ht⟩
      · refine Or.inr ((SSet.mem_boundary_iff_notMem_range x.2).2 ⟨v, ?_⟩)
        rintro ⟨t, ht⟩; apply hnot
        exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩, ht⟩
  let belowS : Finset V → Finset (Fin (m + 1)) := fun S ↦ (S.filter (fun p ↦ p.1 < k)).image Prod.snd
  let aboveS : Finset V → Finset (Fin (m + 1)) := fun S ↦ (S.filter (fun p ↦ k < p.1)).image Prod.snd
  let c_val : Finset V → Fin (m + 1) := fun S ↦
    if h : (belowS S).Nonempty then (belowS S).max' h else 0
  let c_pt : Finset V → V := fun S ↦ (k, c_val S)
  let numKey : Finset V → ℕ := fun S ↦ S.card * (m + 2) + (c_val S).1
  have hbelow_ne : ∀ {S : Finset V}, ¬ inC S → (belowS S).Nonempty := by
    intro S hnot
    have h0_in : (0 : Fin (n + 1)) ∈ S.image Prod.fst := by
      by_contra h; exact hnot (Or.inl ⟨0, ne_of_lt hk0, h⟩)
    rcases Finset.mem_image.1 h0_in with ⟨p, hpS, hp1⟩
    exact ⟨p.2, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpS, hp1.symm ▸ hk0⟩, rfl⟩⟩
  have habove_ne : ∀ {S : Finset V}, ¬ inC S → (aboveS S).Nonempty := by
    intro S hnot
    have hlast_in : Fin.last n ∈ S.image Prod.fst := by
      by_contra h; exact hnot (Or.inl ⟨Fin.last n, ne_of_gt hkn, h⟩)
    rcases Finset.mem_image.1 hlast_in with ⟨p, hpS, hp1⟩
    exact ⟨p.2, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpS, hp1.symm ▸ hkn⟩, rfl⟩⟩
  have hinsert_chain : ∀ {S : Finset V}, isChain S → ¬ inC S → isChain (insert (c_pt S) S) := by
    intro S hch hnot p hp q hq
    have hb : (belowS S).Nonempty := hbelow_ne hnot
    have hcmp : ∀ x ∈ S, c_pt S ≤ x ∨ x ≤ c_pt S := by
      intro x hxS
      rcases lt_trichotomy x.1 k with hlt | heq | hgt
      · right
        refine ⟨le_of_lt hlt, ?_⟩
        have hx_mem : x.2 ∈ belowS S :=
          Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hxS, hlt⟩, rfl⟩
        dsimp only [c_pt, c_val]; simp only [hb, ↓reduceDIte]
        exact Finset.le_max' _ _ hx_mem
      · rcases le_total (c_val S) x.2 with h | h
        · exact Or.inl ⟨le_of_eq heq.symm, h⟩
        · exact Or.inr ⟨le_of_eq heq, h⟩
      · left
        refine ⟨le_of_lt hgt, ?_⟩
        dsimp only [c_pt, c_val]; simp only [hb, ↓reduceDIte]
        rcases Finset.mem_image.1 (Finset.max'_mem _ hb) with ⟨p₀, hp₀, hp₀2⟩
        rcases Finset.mem_filter.1 hp₀ with ⟨hp₀S, hp₀1⟩
        rw [← hp₀2]
        rcases hch p₀ hp₀S x hxS with hle | hle
        · exact hle.2
        · exact absurd (lt_trans hp₀1 hgt) (not_lt_of_ge hle.1)
    rcases Finset.mem_insert.1 hp with rfl | hpS <;>
    rcases Finset.mem_insert.1 hq with rfl | hqS
    · exact Or.inl le_rfl
    · exact hcmp q hqS
    · exact (hcmp p hpS).symm
    · exact hch p hpS q hqS
  have hinsert_rel : ∀ {S : Finset V}, inRel S → ¬ inC S → inRel (insert (c_pt S) S) := by
    intro S hRel hnot i U β hβ
    refine hRel i β (hβ.trans ?_)
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hp_ins, hp1⟩
    rcases Finset.mem_insert.1 hp_ins with rfl | hpS
    · have hb : (belowS S).Nonempty := hbelow_ne hnot
      have hc_mem : c_val S ∈ belowS S := by
        dsimp only [c_val]; simp only [hb, ↓reduceDIte]; exact Finset.max'_mem _ hb
      rcases Finset.mem_image.1 hc_mem with ⟨p₀, hp₀, hp₀2⟩
      rcases Finset.mem_filter.1 hp₀ with ⟨hp₀S, hp₀1⟩
      refine Finset.mem_image.2 ⟨p₀, Finset.mem_filter.2 ⟨hp₀S, le_trans (le_of_lt hp₀1) hp1⟩, hp₀2⟩
    · exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpS, hp1⟩, rfl⟩
  have hbelow_insert_c : ∀ (S : Finset V) (a : Fin (m + 1)),
      belowS (insert (k, a) S) = belowS S := by
    intro S a; ext x; simp only [belowS, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨p, ⟨rfl | hpS, hlt⟩, rfl⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨p, ⟨hpS, hlt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hlt⟩, rfl⟩; exact ⟨p, ⟨Or.inr hpS, hlt⟩, rfl⟩
  have hbelow_erase_c : ∀ (S : Finset V) (a : Fin (m + 1)),
      belowS (S.erase (k, a)) = belowS S := by
    intro S a; ext x; simp only [belowS, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨⟨_, hpS⟩, hlt⟩, rfl⟩; exact ⟨p, ⟨hpS, hlt⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hlt⟩, rfl⟩
      exact ⟨p, ⟨⟨fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt, hpS⟩, hlt⟩, rfl⟩
  have hc_insert : ∀ (S : Finset V), c_val (insert (c_pt S) S) = c_val S := fun S ↦ by
    dsimp only [c_val, c_pt]; rw [hbelow_insert_c]
  have hc_erase : ∀ (S : Finset V), c_val (S.erase (c_pt S)) = c_val S := fun S ↦ by
    dsimp only [c_val, c_pt]; rw [hbelow_erase_c]
  have herase_not_inC : ∀ {S : Finset V}, ¬ inC S → c_pt S ∈ S → ¬ inC (S.erase (c_pt S)) := by
    intro S hnot hc_in hC
    rcases hC with ⟨j, hj, hnotj⟩ | ⟨v, hnotv⟩
    · apply hnot; refine Or.inl ⟨j, hj, fun hj' ↦ hnotj ?_⟩
      rcases Finset.mem_image.1 hj' with ⟨p, hp, rfl⟩
      refine Finset.mem_image.2 ⟨p, Finset.mem_erase.2 ⟨?_, hp⟩, rfl⟩
      intro h; rw [h] at hj; exact hj rfl
    · apply hnot; refine Or.inr ⟨v, fun hv' ↦ hnotv ?_⟩
      rcases Finset.mem_image.1 hv' with ⟨p, hp, rfl⟩
      by_cases hpeq : p = c_pt S
      · subst hpeq
        have hb : (belowS S).Nonempty := hbelow_ne hnot
        have hc_mem : c_val S ∈ belowS S := by
          dsimp only [c_val]; simp only [hb, ↓reduceDIte]; exact Finset.max'_mem _ hb
        rcases Finset.mem_image.1 hc_mem with ⟨p₀, hp₀, hp₀2⟩
        rcases Finset.mem_filter.1 hp₀ with ⟨hp₀S, hp₀1⟩
        refine Finset.mem_image.2 ⟨p₀, Finset.mem_erase.2 ⟨fun h ↦ by rw [h] at hp₀1; exact lt_irrefl _ hp₀1, hp₀S⟩, hp₀2⟩
      · exact Finset.mem_image.2 ⟨p, Finset.mem_erase.2 ⟨hpeq, hp⟩, rfl⟩
  have hc_sub : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → ¬ inC S₁ → c_val S₁ ≤ c_val S₂ := by
    intro S₁ S₂ hsub hnot1
    have hb1 : (belowS S₁).Nonempty := hbelow_ne hnot1
    have hb2 : (belowS S₂).Nonempty :=
      hb1.mono (Finset.image_subset_image (Finset.filter_subset_filter _ hsub))
    dsimp only [c_val]; simp only [hb1, hb2, ↓reduceDIte]
    exact Finset.max'_le _ _ _ (fun x hx ↦
      Finset.le_max' _ _ (Finset.image_subset_image (Finset.filter_subset_filter _ hsub) hx))
  let topOf : Finset V → Finset V := fun S ↦
    if c_pt S ∈ S then S else insert (c_pt S) S
  let TopChains : Finset (Finset V) :=
    Finset.univ.filter (fun T ↦ isChain T ∧ inRel T ∧ ¬ inC T ∧ c_pt T ∈ T)
  have htopOf_mem : ∀ {S : Finset V}, isChain S → inRel S → ¬ inC S → topOf S ∈ TopChains := by
    intro S hch hRel hnot
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · dsimp only [topOf]; split_ifs with h
      · exact hch
      · exact hinsert_chain hch hnot
    · dsimp only [topOf]; split_ifs with h
      · exact hRel
      · exact hinsert_rel hRel hnot
    · dsimp only [topOf]; split_ifs with h
      · exact hnot
      · exact fun hC ↦ hnot (hinC_sub (Finset.subset_insert _ _) hC)
    · dsimp only [topOf]; split_ifs with h
      · exact h
      · dsimp only [c_pt]; rw [hc_insert S]; exact Finset.mem_insert_self _ _
  have htopOf_sub_key : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → ¬ inC S₁ →
      topOf S₁ = topOf S₂ ∨ numKey (topOf S₁) < numKey (topOf S₂) := by
    intro S₁ S₂ hsub hnot1
    by_cases hEq : S₁ = S₂
    · exact Or.inl (by rw [hEq])
    · have hcard_lt : S₁.card < S₂.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hEq⟩)
      have hc_top : ∀ (S : Finset V), c_val (topOf S) = c_val S := fun S ↦ by
        dsimp only [topOf]; split_ifs <;> simp [hc_insert]
      have hcard_top2 : S₂.card ≤ (topOf S₂).card := by
        dsimp only [topOf]; split_ifs
        · exact le_rfl
        · exact Finset.card_le_card (Finset.subset_insert _ _)
      by_cases hc1 : c_pt S₁ ∈ S₁
      · right
        have hcard1 : (topOf S₁).card = S₁.card := by simp [topOf, hc1]
        have hlt : (topOf S₁).card < (topOf S₂).card := lt_of_lt_of_le (hcard1 ▸ hcard_lt) hcard_top2
        dsimp only [numKey]
        have h1 : (c_val (topOf S₁)).1 < m + 2 := Nat.lt_trans (c_val _).2 (Nat.lt_succ_self _)
        have hmul : (topOf S₁).card * (m + 2) + (m + 2) ≤ (topOf S₂).card * (m + 2) := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 2) hlt
        omega
      · have hcard1 : (topOf S₁).card = S₁.card + 1 := by
          dsimp only [topOf]; simp only [hc1, ↓reduceIte]; exact Finset.card_insert_of_notMem hc1
        by_cases hlt : (topOf S₁).card < (topOf S₂).card
        · right
          dsimp only [numKey]
          have h1 : (c_val (topOf S₁)).1 < m + 2 := Nat.lt_trans (c_val _).2 (Nat.lt_succ_self _)
          have hmul : (topOf S₁).card * (m + 2) + (m + 2) ≤ (topOf S₂).card * (m + 2) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 2) hlt
          omega
        · have hcard_eq : (topOf S₁).card = (topOf S₂).card := by omega
          have hc2 : c_pt S₂ ∈ S₂ := by
            by_contra hnotc2
            have hcard2 : (topOf S₂).card = S₂.card + 1 := by
              dsimp only [topOf]; simp only [hnotc2, ↓reduceIte]
              exact Finset.card_insert_of_notMem hnotc2
            omega
          have htop2 : topOf S₂ = S₂ := by simp [topOf, hc2]
          have hcard_s : S₁.card + 1 = S₂.card := by omega
          have hdiff_card : (S₂ \ S₁).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hdiff_card
          have hxS2 : x ∈ S₂ := (Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)).1
          have hS1_eq : S₁ = S₂.erase x := by
            ext y; constructor
            · intro hy
              refine Finset.mem_erase.2 ⟨fun hyx ↦ ?_, hsub hy⟩
              have : y ∈ S₂ \ S₁ := by rw [hyx, hx]; exact Finset.mem_singleton_self x
              exact (Finset.mem_sdiff.1 this).2 hy
            · intro hy
              rcases Finset.mem_erase.1 hy with ⟨hyx, hy2⟩
              by_contra hy1
              have : y ∈ S₂ \ S₁ := Finset.mem_sdiff.2 ⟨hy2, hy1⟩
              rw [hx] at this
              exact hyx (Finset.mem_singleton.1 this)
          by_cases hx_c : x = c_pt S₂
          · left
            rw [hx_c] at hS1_eq
            have hc_eq : c_pt S₁ = c_pt S₂ := by
              dsimp only [c_pt]; rw [hS1_eq, hc_erase]
            rw [htop2]; dsimp only [topOf]; simp only [hc1, ↓reduceIte]
            rw [hc_eq, hS1_eq, Finset.insert_erase hc2]
          · right
            have hc2_in_S1 : c_pt S₂ ∈ S₁ := by
              rw [hS1_eq]; exact Finset.mem_erase.2 ⟨Ne.symm hx_c, hc2⟩
            have hne_c : c_val S₁ ≠ c_val S₂ := by
              intro h; apply hc1
              have : c_pt S₁ = c_pt S₂ := by dsimp only [c_pt]; rw [h]
              rw [this]; exact hc2_in_S1
            have hc_lt : (c_val S₁).1 < (c_val S₂).1 :=
              lt_of_le_of_ne (hc_sub hsub hnot1) (fun h ↦ hne_c (Fin.ext h))
            dsimp only [numKey]
            rw [hcard_eq, hc_top S₁, hc_top S₂]
            omega
  let isDownClosed : Finset (Finset V) → Prop := fun M ↦
    M ⊆ TopChains ∧ ∀ T₁ ∈ TopChains, ∀ T₂ ∈ M, numKey T₁ < numKey T₂ → T₁ ∈ M
  let subOf : ∀ (M : Finset (Finset V)), isDownClosed M → SSet.Subcomplex X := fun M hM ↦
    { obj := fun U ↦ { x : X.obj U | inRel (img x) ∧ (inC (img x) ∨ topOf (img x) ∈ M) }
      map := fun {U V'} φ x hx ↦ by
        have hsub : img (X.map φ x) ⊆ img x := himg_mono φ x
        refine ⟨hinRel_sub hsub hx.1, ?_⟩
        by_cases hC' : inC (img (X.map φ x))
        · exact Or.inl hC'
        · right
          have hnotC : ¬ inC (img x) := fun h ↦ hC' (hinC_sub hsub h)
          have htopM : topOf (img x) ∈ M := hx.2.resolve_left hnotC
          rcases htopOf_sub_key hsub hC' with hEq | hlt
          · rw [hEq]; exact htopM
          · exact hM.2 _ (htopOf_mem (himg_chain _) (hinRel_sub hsub hx.1) hC') _ htopM hlt }
  have hTop_dc : isDownClosed TopChains := ⟨Finset.Subset.refl _, fun T₁ hT₁ _ _ _ ↦ hT₁⟩
  have hEmpty_dc : isDownClosed ∅ := ⟨Finset.empty_subset _, fun _ _ _ h _ ↦ absurd h (Finset.notMem_empty _)⟩
  have hstep : ∀ (k' : ℕ) (M : Finset (Finset V)) (hM : isDownClosed M),
      (TopChains \ M).card = k' →
      SSet.innerAnodyneExtensions
        (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hM.1 h)⟩)) := by
    intro k'
    induction k' with
    | zero =>
      intro M hM hcard
      have hM_eq : M = TopChains := by
        apply Finset.Subset.antisymm hM.1
        intro T hT
        by_contra hnot
        have hne : (TopChains \ M).Nonempty := ⟨T, Finset.mem_sdiff.2 ⟨hT, hnot⟩⟩
        have hpos : 0 < (TopChains \ M).card := Finset.card_pos.2 hne
        omega
      have hsub_eq : subOf M hM = subOf TopChains hTop_dc := by
        ext U x; simp [subOf, hM_eq]
      have : IsIso (SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hM.1 h)⟩)) := by
        refine ⟨⟨SSet.Subcomplex.homOfLE (le_of_eq hsub_eq.symm), ?_, ?_⟩⟩ <;>
          · first
            | (apply (cancel_mono (subOf M hM).ι).1; simp)
            | (apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp)
      exact MorphismProperty.of_isIso SSet.innerAnodyneExtensions _
    | succ k' ih =>
      intro M hM hcard
      have hne : (TopChains \ M).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨T, hT_diff, hT_min⟩ := Finset.exists_min_image (TopChains \ M) numKey hne
      rcases Finset.mem_sdiff.1 hT_diff with ⟨hT_top, hT_notM⟩
      rcases Finset.mem_filter.1 hT_top with ⟨_, hT_ch, hT_rel, hT_notC, hT_c⟩
      let M' : Finset (Finset V) := insert T M
      have hM'_dc : isDownClosed M' := by
        refine ⟨Finset.insert_subset hT_top hM.1, fun T₁ hT₁ T₂ hT₂ hlt ↦ ?_⟩
        rcases Finset.mem_insert.1 hT₂ with rfl | hT₂M
        · refine Finset.mem_insert_of_mem ?_
          by_contra hnotM
          have hge := hT_min T₁ (Finset.mem_sdiff.2 ⟨hT₁, hnotM⟩)
          omega
        · exact Finset.mem_insert_of_mem (hM.2 T₁ hT₁ T₂ hT₂M hlt)
      have hM'_card : (TopChains \ M').card = k' := by
        have hEq : TopChains \ M' = (TopChains \ M).erase T := by
          ext S; simp [M', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem hT_diff, hcard]
        simp
      have hle1 : subOf M hM ≤ subOf M' hM'_dc :=
        fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ Finset.mem_insert_of_mem h)⟩
      have hle2 : subOf M' hM'_dc ≤ subOf TopChains hTop_dc :=
        fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hM'_dc.1 h)⟩
      have hcomp_eq : SSet.Subcomplex.homOfLE (show subOf M hM ≤ subOf TopChains hTop_dc from
          le_trans hle1 hle2) =
          SSet.Subcomplex.homOfLE hle1 ≫ SSet.Subcomplex.homOfLE hle2 := by
        apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp
      rw [hcomp_eq]
      refine SSet.innerAnodyneExtensions.comp_mem _ _ ?_ (ih M' hM'_dc hM'_card)
      obtain ⟨a_lo, ha_lo⟩ := hbelow_ne hT_notC
      rcases Finset.mem_image.1 ha_lo with ⟨p_lo, hp_lo, _⟩
      rcases Finset.mem_filter.1 hp_lo with ⟨hp_lo_T, hp_lo_lt⟩
      obtain ⟨a_hi, ha_hi⟩ := habove_ne hT_notC
      rcases Finset.mem_image.1 ha_hi with ⟨p_hi, hp_hi, _⟩
      rcases Finset.mem_filter.1 hp_hi with ⟨hp_hi_T, hp_hi_gt⟩
      have hT_card_ge2 : 2 ≤ T.card := by
        have hne_pt : c_pt T ≠ p_hi := by
          intro h; have := congrArg Prod.fst h; exact ne_of_lt hp_hi_gt this
        exact Finset.one_lt_card.2 ⟨c_pt T, hT_c, p_hi, hp_hi_T, hne_pt⟩
      let m' : ℕ := T.card - 1
      have hm_eq : m' + 1 = T.card := Nat.sub_add_cancel (by omega)
      let Tlex : Finset (Fin (n + 1) ×ₗ Fin (m + 1)) := T.image toLex
      have hTlex_card : Tlex.card = m' + 1 := by
        rw [Finset.card_image_of_injective _ toLex.injective, hm_eq]
      let enumLex : Fin (m' + 1) ↪o Fin (n + 1) ×ₗ Fin (m + 1) := Tlex.orderEmbOfFin hTlex_card
      let enumV : Fin (m' + 1) → V := fun i ↦ ofLex (enumLex i)
      have henumV_mem : ∀ i : Fin (m' + 1), enumV i ∈ T := by
        intro i
        have hmem : enumLex i ∈ Tlex := Tlex.orderEmbOfFin_mem hTlex_card i
        rcases Finset.mem_image.1 hmem with ⟨p, hp, hp_eq⟩
        have : enumV i = p := by dsimp only [enumV]; rw [← hp_eq]; rfl
        rw [this]; exact hp
      have henumV_surj : ∀ p ∈ T, ∃ i : Fin (m' + 1), enumV i = p := by
        intro p hp
        have hmem : toLex p ∈ Tlex := Finset.mem_image.2 ⟨p, hp, rfl⟩
        have hmem' : toLex p ∈ Set.range enumLex := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        rcases hmem' with ⟨i, hi⟩
        exact ⟨i, by dsimp only [enumV]; rw [hi]; rfl⟩
      have henumV_mono : ∀ {i j : Fin (m' + 1)}, i ≤ j → enumV i ≤ enumV j := by
        intro i j hij
        have hlex : enumLex i ≤ enumLex j := enumLex.monotone hij
        rcases hT_ch (enumV i) (henumV_mem i) (enumV j) (henumV_mem j) with h | h
        · exact h
        · have hle_lex : enumLex j ≤ enumLex i := by
            rcases eq_or_lt_of_le h.1 with h1 | h1
            · exact Prod.Lex.le_iff.2 (Or.inr ⟨h1, h.2⟩)
            · exact Prod.Lex.le_iff.2 (Or.inl h1)
          have heq : i = j := enumLex.injective (le_antisymm hlex hle_lex)
          rw [heq]
      have henumV_inj : Function.Injective enumV := by
        intro i j h
        exact enumLex.injective (by apply ofLex.injective; exact h)
      obtain ⟨s, hs_eq⟩ := henumV_surj (c_pt T) hT_c
      obtain ⟨i_lo, hi_lo_eq⟩ := henumV_surj p_lo hp_lo_T
      obtain ⟨i_hi, hi_hi_eq⟩ := henumV_surj p_hi hp_hi_T
      have hs_gt_zero : 0 < s := by
        have hlt : i_lo < s := by
          by_contra hge
          have hle : enumV s ≤ enumV i_lo := henumV_mono (le_of_not_gt hge)
          rw [hs_eq, hi_lo_eq] at hle
          exact not_lt_of_ge hle.1 hp_lo_lt
        exact lt_of_le_of_lt (Fin.zero_le i_lo) hlt
      have hs_lt_last : s < Fin.last m' := by
        have hlt : s < i_hi := by
          by_contra hge
          have hle : enumV i_hi ≤ enumV s := henumV_mono (le_of_not_gt hge)
          rw [hs_eq, hi_hi_eq] at hle
          exact not_lt_of_ge hle.1 hp_hi_gt
        exact lt_of_lt_of_le hlt (Fin.le_last i_hi)
      let t1 : ⦋m'⦌ ⟶ ⦋n⦌ :=
        SimplexCategory.Hom.mk ⟨fun i ↦ (enumV i).1, fun _ _ h ↦ (henumV_mono h).1⟩
      let t2 : ⦋m'⦌ ⟶ ⦋m⦌ :=
        SimplexCategory.Hom.mk ⟨fun i ↦ (enumV i).2, fun _ _ h ↦ (henumV_mono h).2⟩
      let tMap : (Δ[m'] : SSet.{u}) ⟶ X :=
        CartesianMonoidalCategory.lift (SSet.stdSimplex.map t1) (SSet.stdSimplex.map t2)
      have htMap_img : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          img (tMap.app U σ) = Finset.univ.image (fun t ↦ enumV ((SSet.stdSimplex.objEquiv σ).toOrderHom t)) := by
        intro U σ
        have h1 : (tMap.app U σ).1 = (SSet.stdSimplex.map t1).app U σ := rfl
        have h2 : (tMap.app U σ).2 = (SSet.stdSimplex.map t2).app U σ := rfl
        ext p; simp only [img, Finset.mem_image, Finset.mem_univ, true_and, h1, h2]; rfl
      have htMap_sub_T : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          img (tMap.app U σ) ⊆ T := by
        intro U σ p hp
        rw [htMap_img σ] at hp
        rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
        exact henumV_mem _
      have htMap_mem_M' : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M' hM'_dc).obj U := by
        intro U σ
        refine ⟨hinRel_sub (htMap_sub_T σ) hT_rel, ?_⟩
        by_cases hC : inC (img (tMap.app U σ))
        · exact Or.inl hC
        · right
          rcases htopOf_sub_key (htMap_sub_T σ) hC with hEq | hlt
          · have hT_topOf : topOf T = T := by simp [topOf, hT_c]
            rw [hEq, hT_topOf]; exact Finset.mem_insert_self T M
          · have hT_topOf : topOf T = T := by simp [topOf, hT_c]
            rw [hT_topOf] at hlt
            exact hM'_dc.2 _ (htopOf_mem (himg_chain _) (hinRel_sub (htMap_sub_T σ) hT_rel) hC) T
              (Finset.mem_insert_self T M) hlt
      have htMap_mem_M_iff : ∀ {U : SimplexCategoryᵒᵖ} (σ : (Δ[m'] : SSet.{u}).obj U),
          tMap.app U σ ∈ (subOf M hM).obj U ↔ σ ∈ (SSet.horn.{u} m' s).obj U := by
        intro U σ; constructor
        · intro hmem
          by_contra hnotH
          have hsurj : ∀ j : Fin (m' + 1), j ≠ s → j ∈ Set.range (SSet.stdSimplex.objEquiv σ).toOrderHom := by
            intro j hj
            by_contra hnotj
            exact hnotH ((SSet.mem_horn_iff_notMem_range σ s).2 ⟨j, hj, hnotj⟩)
          have herase_sub : T.erase (c_pt T) ⊆ img (tMap.app U σ) := by
            intro p hp
            rcases Finset.mem_erase.1 hp with ⟨hne, hpT⟩
            obtain ⟨j, rfl⟩ := henumV_surj p hpT
            have hjs : j ≠ s := fun h ↦ hne (by rw [h, hs_eq])
            obtain ⟨t, ht⟩ := hsurj j hjs
            rw [htMap_img σ]
            exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, by rw [ht]⟩
          have hnotC_s : ¬ inC (img (tMap.app U σ)) :=
            fun hC ↦ herase_not_inC hT_notC hT_c (hinC_sub herase_sub hC)
          have htop_eq : topOf (img (tMap.app U σ)) = T := by
            by_cases hs_in : c_pt T ∈ img (tMap.app U σ)
            · have hEqT : img (tMap.app U σ) = T := by
                apply Finset.Subset.antisymm (htMap_sub_T σ)
                intro p hp
                by_cases hpc : p = c_pt T
                · exact hpc ▸ hs_in
                · exact herase_sub (Finset.mem_erase.2 ⟨hpc, hp⟩)
              rw [hEqT]; simp [topOf, hT_c]
            · have hEqE : img (tMap.app U σ) = T.erase (c_pt T) := by
                apply Finset.Subset.antisymm _ herase_sub
                intro p hp
                exact Finset.mem_erase.2 ⟨fun h ↦ hs_in (h ▸ hp), htMap_sub_T σ hp⟩
              rw [hEqE]
              have hc_eq : c_pt (T.erase (c_pt T)) = c_pt T := by
                dsimp only [c_pt]; rw [hc_erase]
              dsimp only [topOf]; rw [hc_eq]
              simp only [Finset.notMem_erase, ↓reduceIte, Finset.insert_erase hT_c]
          rcases hmem.2 with hC | hM_mem
          · exact hnotC_s hC
          · rw [htop_eq] at hM_mem; exact hT_notM hM_mem
        · intro hH
          refine ⟨hinRel_sub (htMap_sub_T σ) hT_rel, ?_⟩
          by_cases hC : inC (img (tMap.app U σ))
          · exact Or.inl hC
          · right
            obtain ⟨j, hjs, hnotj⟩ := (SSet.mem_horn_iff_notMem_range σ s).1 hH
            have hsub_er : img (tMap.app U σ) ⊆ T.erase (enumV j) := by
              intro p hp
              rw [htMap_img σ] at hp
              rcases Finset.mem_image.1 hp with ⟨t, _, rfl⟩
              exact Finset.mem_erase.2 ⟨fun h ↦ hnotj ⟨t, henumV_inj h⟩, henumV_mem _⟩
            have hT_topOf : topOf T = T := by simp [topOf, hT_c]
            have hne_top : topOf (img (tMap.app U σ)) ≠ T := by
              intro hEq
              have hj_in_top : enumV j ∈ topOf (img (tMap.app U σ)) := hEq ▸ henumV_mem j
              dsimp only [topOf] at hj_in_top
              split_ifs at hj_in_top with hc_in
              · exact (Finset.mem_erase.1 (hsub_er hj_in_top)).1 rfl
              · rcases Finset.mem_insert.1 hj_in_top with hjeq | hj_in
                · have hc_eq : c_pt (img (tMap.app U σ)) = c_pt T := by
                    have : c_val (img (tMap.app U σ)) = c_val (topOf (img (tMap.app U σ))) := by
                      dsimp only [topOf]; simp only [hc_in, ↓reduceIte]; exact (hc_insert _).symm
                    dsimp only [c_pt]; rw [this, hEq]
                  rw [hc_eq, ← hs_eq] at hjeq
                  exact hjs (henumV_inj hjeq)
                · exact (Finset.mem_erase.1 (hsub_er hj_in)).1 rfl
            rcases htopOf_sub_key (htMap_sub_T σ) hC with hEq | hlt
            · exact absurd (hEq.trans hT_topOf) hne_top
            · rw [hT_topOf] at hlt
              by_contra hnotM
              have hge := hT_min _
                (Finset.mem_sdiff.2 ⟨htopOf_mem (himg_chain _) (hinRel_sub (htMap_sub_T σ) hT_rel) hC, hnotM⟩)
              omega
      have htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {σ₁ σ₂ : (Δ[m'] : SSet.{u}).obj U},
          tMap.app U σ₁ = tMap.app U σ₂ → σ₁ = σ₂ := by
        intro U σ₁ σ₂ h
        apply SSet.stdSimplex.ext; intro t
        apply henumV_inj
        exact Prod.ext
          (congrArg (fun (p : X.obj U) ↦ (SSet.stdSimplex.objEquiv p.1).toOrderHom t) h)
          (congrArg (fun (p : X.obj U) ↦ (SSet.stdSimplex.objEquiv p.2).toOrderHom t) h)
      have hinv_ex : ∀ {U : SimplexCategoryᵒᵖ} (x : (subOf M' hM'_dc : SSet.{u}).obj U),
          x.1 ∉ (subOf M hM).obj U → ∃ σ : (Δ[m'] : SSet.{u}).obj U, tMap.app U σ = x.1 := by
        intro U x hnotM
        have hnotC : ¬ inC (img x.1) := fun h ↦ hnotM ⟨x.2.1, Or.inl h⟩
        have htop_eq : topOf (img x.1) = T := by
          rcases x.2.2 with hC | hM'
          · exact absurd hC hnotC
          · rcases Finset.mem_insert.1 hM' with hEq | hM_mem
            · exact hEq
            · exact absurd ⟨x.2.1, Or.inr hM_mem⟩ hnotM
        have hsubT : img x.1 ⊆ T := by
          rw [← htop_eq]; dsimp only [topOf]; split_ifs
          · exact Finset.Subset.refl _
          · exact Finset.subset_insert _ _
        let idx : Fin (U.unop.len + 1) → Fin (m' + 1) := fun t ↦
          Classical.choose (henumV_surj
            ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t,
             (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t)
            (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_spec : ∀ t, enumV (idx t) =
            ((SSet.stdSimplex.objEquiv x.1.1).toOrderHom t,
             (SSet.stdSimplex.objEquiv x.1.2).toOrderHom t) := fun t ↦
          Classical.choose_spec (henumV_surj _ (hsubT (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)))
        have hidx_mono : Monotone idx := by
          intro t₁ t₂ ht
          by_contra hgt
          have hle : enumV (idx t₂) ≤ enumV (idx t₁) := henumV_mono (le_of_not_ge hgt)
          have hge : enumV (idx t₁) ≤ enumV (idx t₂) := by
            rw [hidx_spec t₁, hidx_spec t₂]
            exact ⟨(SSet.stdSimplex.objEquiv x.1.1).toOrderHom.monotone ht,
                   (SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone ht⟩
          have heq : idx t₁ = idx t₂ := henumV_inj (le_antisymm hge hle)
          exact hgt (le_of_eq heq)
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨idx, hidx_mono⟩), ?_⟩
        apply Prod.ext
        · apply SSet.stdSimplex.ext; intro t; exact congrArg Prod.fst (hidx_spec t)
        · apply SSet.stdSimplex.ext; intro t; exact congrArg Prod.snd (hidx_spec t)
      have hpo := isPushout_subcomplex_of_monic_cover hle1 (SSet.horn.{u} m' s) tMap
        htMap_inj htMap_mem_M' htMap_mem_M_iff hinv_ex
      exact SSet.innerAnodyneExtensions.of_isPushout hpo
        (SSet.innerAnodyneExtensions.horn_ι hs_gt_zero hs_lt_last)
  have hEmpty_eq : subOf ∅ hEmpty_dc = relSubBoundaryOrHorn.{u} G k := by
    ext U x; simp [subOf, relSubBoundaryOrHorn, hmem_relSub, hmem_C]; rfl
  have hTop_eq : subOf TopChains hTop_dc = relSub G := by
    ext U x; constructor
    · intro hx; exact (hmem_relSub x).2 hx.1
    · intro hx
      have hRel := (hmem_relSub x).1 hx
      refine ⟨hRel, ?_⟩
      by_cases hC : inC (img x)
      · exact Or.inl hC
      · exact Or.inr (htopOf_mem (himg_chain x) hRel hC)
  have hLA := hstep TopChains.card ∅ hEmpty_dc (by simp)
  let e : Arrow.mk (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} G k ≤ relSub G from
        fun _ _ hp ↦ hp.1)) ≅
      Arrow.mk (SSet.Subcomplex.homOfLE (show subOf ∅ hEmpty_dc ≤ subOf TopChains hTop_dc from
        fun U x hx ↦ ⟨hx.1, hx.2.imp_right (fun h ↦ hEmpty_dc.1 h)⟩)) :=
    Arrow.isoMk
      { hom := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq.symm)
        inv := SSet.Subcomplex.homOfLE (le_of_eq hEmpty_eq)
        hom_inv_id := by apply (cancel_mono (relSubBoundaryOrHorn.{u} G k).ι).1; simp
        inv_hom_id := by apply (cancel_mono (subOf ∅ hEmpty_dc).ι).1; simp }
      { hom := SSet.Subcomplex.homOfLE (le_of_eq hTop_eq.symm)
        inv := SSet.Subcomplex.homOfLE (le_of_eq hTop_eq)
        hom_inv_id := by apply (cancel_mono (relSub G).ι).1; simp
        inv_hom_id := by apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp }
      (by apply (cancel_mono (subOf TopChains hTop_dc).ι).1; simp)
  exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).2 hLA

/-- Subcomplex of `relSub A` consisting of simplices `(α, x)` with `α ∈ Λ[n, k]`. -/
private def relSubHorn {n : ℕ} {X : SSet.{u}} (A : Fin (n + 1) → SSet.Subcomplex X)
    (k : Fin (n + 1)) :
    SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ X) where
  obj U :=
    { p : ((Δ[n] : SSet.{u}) ⊗ X).obj U |
      p ∈ (relSub A).obj U ∧ p.1 ∈ (SSet.horn.{u} n k).obj U }
  map {_U _V} φ _p hp := ⟨(relSub A).map φ hp.1, (SSet.horn.{u} n k).map φ hp.2⟩

/-- Any morphism in `SimplexCategory` factors as an epimorphism followed by a morphism
from a simplex of dimension at most the codomain dimension (and strictly smaller if not epi). -/
private lemma simplex_epi_factor {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) :
    ∃ (c : ℕ) (_ : c ≤ b) (e : ⦋a⦌ ⟶ ⦋c⦌) (_ : Epi e) (m : ⦋c⦌ ⟶ ⦋b⦌),
      f = e ≫ m ∧ (¬ Epi f → c < b) := by
  classical
  let S : Finset (Fin (b + 1)) := Finset.univ.image f.toOrderHom
  have hSne : S.Nonempty := ⟨f.toOrderHom 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  let c : ℕ := S.card - 1
  have hc : S.card = c + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hSne)).symm
  have hc_le : c ≤ b := by
    have hle : S.card ≤ b + 1 := by
      simpa using (Finset.card_le_univ S)
    omega
  let emb : Fin (c + 1) ↪o Fin (b + 1) := S.orderEmbOfFin hc
  have hemb_mem : ∀ i, emb i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hc i
  have hex : ∀ t : Fin (a + 1), ∃ i : Fin (c + 1), emb i = f.toOrderHom t := fun t ↦ by
    have ht : f.toOrderHom t ∈ S := Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩
    have hr : f.toOrderHom t ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin S hc]; exact ht
    exact hr
  let eFun : Fin (a + 1) → Fin (c + 1) := fun t ↦ (hex t).choose
  have heFun_spec : ∀ t, emb (eFun t) = f.toOrderHom t := fun t ↦ (hex t).choose_spec
  have heFun_mono : Monotone eFun := fun t₁ t₂ ht ↦
    emb.le_iff_le.1 (by rw [heFun_spec t₁, heFun_spec t₂]; exact f.toOrderHom.monotone ht)
  let e : ⦋a⦌ ⟶ ⦋c⦌ := SimplexCategory.Hom.mk ⟨eFun, heFun_mono⟩
  have he_surj : Function.Surjective e.toOrderHom := fun i ↦ by
    rcases Finset.mem_image.1 (hemb_mem i) with ⟨t, _, ht⟩
    exact ⟨t, emb.injective (by change emb (eFun t) = emb i; rw [heFun_spec t, ht])⟩
  have he_epi : Epi e := SimplexCategory.epi_iff_surjective.2 he_surj
  let m : ⦋c⦌ ⟶ ⦋b⦌ := SimplexCategory.Hom.mk emb.toOrderHom
  refine ⟨c, hc_le, e, he_epi, m, ?_, ?_⟩
  · ext t; exact congrArg Fin.val (heFun_spec t).symm
  · intro hne
    rw [SimplexCategory.epi_iff_surjective] at hne
    unfold Function.Surjective at hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hjS : j ∉ S := by
      intro hm; rcases Finset.mem_image.1 hm with ⟨t, _, ht⟩; exact hj t ht
    have hsub : S ⊆ Finset.univ.erase j := fun x hx ↦
      Finset.mem_erase.2 ⟨fun h ↦ hjS (h ▸ hx), Finset.mem_univ _⟩
    have hcard : S.card ≤ b := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h1
      dsimp only [SimplexCategory.len_mk] at h1
      omega
    omega

/-- For `0 < k < Fin.last n` and any `X : SSet.{u}` and `A : Fin (n + 1) → SSet.Subcomplex X`,
the inclusion `relSubHorn A k ≤ relSub A` is in `SSet.innerAnodyneExtensions`. -/
private lemma relSub_horn_mem_innerAnodyneExtensions
    {n : ℕ} {X : SSet.{u}} (k : Fin (n + 1)) (hk0 : 0 < k) (hkn : k < Fin.last n)
    (A : Fin (n + 1) → SSet.Subcomplex X) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (show relSubHorn.{u} A k ≤ relSub A from
        fun _ _ hp ↦ hp.1)) := by
  classical
  intro Y Z p hp
  constructor
  intro u v sq
  -- Skeletal filtration of `relSub A` by the dimension of the `X`-coordinate.
  let skSub : ℕ → SSet.Subcomplex ((Δ[n] : SSet.{u}) ⊗ X) := fun m ↦
    { obj := fun U ↦
        { q : ((Δ[n] : SSet.{u}) ⊗ X).obj U |
          q ∈ (relSub A).obj U ∧
          (q.1 ∈ (SSet.horn.{u} n k).obj U ∨
            ∃ (d : ℕ) (_ : d < m) (f : U.unop ⟶ ⦋d⦌) (y : X _⦋d⦌),
              q.2 = X.map f.op y) }
      map := fun {_U _V} φ _q hq ↦
        ⟨(relSub A).map φ hq.1,
          hq.2.imp (fun h ↦ (SSet.horn.{u} n k).map φ h) (by
            rintro ⟨d, hd, f, y, hy⟩
            refine ⟨d, hd, φ.unop ≫ f, y, ?_⟩
            change X.map φ _q.2 = _
            rw [hy]
            simp)⟩ }
  have hsk_mono : ∀ m, skSub m ≤ skSub (m + 1) := fun m _ _ hq ↦
    ⟨hq.1, hq.2.imp id (fun ⟨d, hd, f, y, hy⟩ ↦ ⟨d, Nat.lt_succ_of_lt hd, f, y, hy⟩)⟩
  have hsk_le : ∀ m, skSub m ≤ relSub A := fun _ _ _ hq ↦ hq.1
  have hsk_zero : skSub 0 = relSubHorn.{u} A k := by
    ext U q; simp [skSub, relSubHorn]
  -- A simplex `x : X _⦋a⦌` that factors through some `d < m` has non-degenerate dimension `< m`.
  have hnondeg_lt : ∀ {a m : ℕ} (x : X _⦋a⦌),
      (∃ (d : ℕ) (_ : d < m) (f : ⦋a⦌ ⟶ ⦋d⦌) (y : X _⦋d⦌), x = X.map f.op y) →
      ∀ {d' : ℕ} (f' : ⦋a⦌ ⟶ ⦋d'⦌) [Epi f'] (y' : X.nonDegenerate d'),
        x = X.map f'.op y'.1 → d' < m := by
    rintro a m x ⟨d, hd, f, y, rfl⟩ d' f' hf' y' hy'
    obtain ⟨c, hc_le, e, he_epi, m_f, rfl, _⟩ := simplex_epi_factor f
    have : Epi e := he_epi
    obtain ⟨d'', g, hg_epi, z, hz⟩ := X.exists_nonDegenerate (X.map m_f.op y)
    have : Epi g := hg_epi
    have hle_c : d'' ≤ c := by
      have hsurj := SimplexCategory.epi_iff_surjective.1 hg_epi
      have hcard := Fintype.card_le_of_surjective g.toOrderHom hsurj
      simp only [Fintype.card_fin] at hcard; omega
    have hx_eq : X.map (e ≫ m_f).op y = X.map (e ≫ g).op z.1 := by
      have h1 : X.map (e ≫ m_f).op y = X.map e.op (X.map m_f.op y) := by simp
      have h2 : X.map (e ≫ g).op z.1 = X.map e.op (X.map g.op z.1) := by simp
      rw [h1, hz, h2]
    have heq : d' = d'' :=
      X.unique_nonDegenerate_dim (X.map (e ≫ m_f).op y) f' y' hy' (e ≫ g) z hx_eq
    omega
  -- Construct compatible lifts `L m : skSub m ⟶ Y` by recursion on `m`.
  let LiftAt (m : ℕ) :=
    { L : (skSub m : SSet.{u}) ⟶ Y //
      L ≫ p = SSet.Subcomplex.homOfLE (hsk_le m) ≫ v ∧
      SSet.Subcomplex.homOfLE (show relSubHorn.{u} A k ≤ skSub m from
        fun _ _ hq ↦ ⟨hq.1, Or.inl hq.2⟩) ≫ L = u }
  let baseLift : LiftAt 0 :=
    let L0 : (skSub 0 : SSet.{u}) ⟶ Y :=
      SSet.Subcomplex.homOfLE (show skSub 0 ≤ relSubHorn.{u} A k from le_of_eq hsk_zero) ≫ u
    ⟨L0, by rw [Category.assoc, sq.w]; rfl, by rw [← Category.assoc]; exact Category.id_comp u⟩
  let extendStep : ∀ (m : ℕ) (ih : LiftAt m),
      { ih' : LiftAt (m + 1) //
        ∀ {U : SimplexCategoryᵒᵖ} (q : (skSub m).obj U),
          ih'.1.app U ⟨q.1, hsk_mono m U q.2⟩ = ih.1.app U q } := fun m ih ↦ by
        obtain ⟨Lm, hLm_v, hLm_u⟩ := ih
        -- For each non-degenerate `m`-simplex `y` of `X`, pull back `A` along `σ_y : Δ[m] ⟶ X`
        -- and lift `relSubBoundaryOrHorn G_y k ↪ relSub G_y` against `p`.
        let σy : X.nonDegenerate m → ((Δ[m] : SSet.{u}) ⟶ X) :=
          fun y ↦ SSet.yonedaEquiv.symm y.1
        let Gy : X.nonDegenerate m → Fin (n + 1) → SSet.Subcomplex (Δ[m] : SSet.{u}) :=
          fun y i ↦
            { obj := fun U ↦ { β : (Δ[m] : SSet.{u}).obj U | (σy y).app U β ∈ (A i).obj U }
              map := fun {_U _V} φ β hβ ↦ by
                change (σy y).app _V ((Δ[m] : SSet.{u}).map φ β) ∈ (A i).obj _V
                have hnat : (σy y).app _V ((Δ[m] : SSet.{u}).map φ β) =
                    X.map φ ((σy y).app _U β) := by
                  simp
                rw [hnat]; exact (A i).map φ hβ }
        have hιy_mem : ∀ (y : X.nonDegenerate m) {U : SimplexCategoryᵒᵖ}
            (q : (relSub (Gy y)).obj U),
            (q.1.1, (σy y).app U q.1.2) ∈ (skSub (m + 1)).obj U := by
          intro y U q
          refine ⟨?_, Or.inr ⟨m, Nat.lt_succ_self m, SSet.stdSimplex.objEquiv q.1.2, y.1, ?_⟩⟩
          · intro i V φ hφ
            have hq := q.2 i φ hφ
            change X.map φ ((σy y).app U q.1.2) ∈ (A i).obj V
            have hnat : (σy y).app V ((Δ[m] : SSet.{u}).map φ q.1.2) =
                X.map φ ((σy y).app U q.1.2) := by
              simp
            rw [← hnat]; exact hq
          · change ((SSet.yonedaEquiv.symm y.1).app U q.1.2) = _
            rfl
        have hιy_bd : ∀ (y : X.nonDegenerate m) {U : SimplexCategoryᵒᵖ}
            (q : (relSubBoundaryOrHorn.{u} (Gy y) k).obj U),
            (q.1.1, (σy y).app U q.1.2) ∈ (skSub m).obj U := by
          intro y U q
          refine ⟨(hιy_mem y ⟨q.1, q.2.1⟩).1, ?_⟩
          rcases q.2.2 with h1 | h2
          · exact Or.inl h1
          · right
            obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range q.1.2).1 h2
            have hne : ¬ Epi (SSet.stdSimplex.objEquiv q.1.2) := by
              rw [SimplexCategory.epi_iff_surjective]
              intro hsurj; obtain ⟨t, ht⟩ := hsurj j; exact hj ⟨t, ht⟩
            obtain ⟨c, _, e, _, g, hfac, hc_lt⟩ :=
              simplex_epi_factor (SSet.stdSimplex.objEquiv q.1.2)
            refine ⟨c, hc_lt hne, e, X.map g.op y.1, ?_⟩
            change X.map (SSet.stdSimplex.objEquiv q.1.2).op y.1 = _
            rw [hfac]
            simp
        let Ly : ∀ (y : X.nonDegenerate m),
            { L : (relSub (Gy y) : SSet.{u}) ⟶ Y //
              SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} (Gy y) k ≤ relSub (Gy y) from
                fun _ _ h ↦ h.1) ≫ L =
                ({ app := fun U ↦ TypeCat.ofHom fun q ↦ ⟨(q.1.1, (σy y).app U q.1.2), hιy_bd y q⟩
                   naturality := fun U V φ ↦ by
                     apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                     · rfl
                     · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 } :
                  (relSubBoundaryOrHorn.{u} (Gy y) k : SSet.{u}) ⟶ (skSub m : SSet.{u})) ≫ Lm ∧
              L ≫ p =
                ({ app := fun U ↦ TypeCat.ofHom fun q ↦
                     ⟨(q.1.1, (σy y).app U q.1.2), (hιy_mem y q).1⟩
                   naturality := fun U V φ ↦ by
                     apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                     · rfl
                     · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 } :
                  (relSub (Gy y) : SSet.{u}) ⟶ (relSub A : SSet.{u})) ≫ v } := fun y ↦ by
          have hIA := relSub_stdSimplex_horn_mem_innerAnodyneExtensions k hk0 hkn (Gy y)
          haveI : HasLiftingProperty
              (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} (Gy y) k ≤ relSub (Gy y) from
                fun _ _ h ↦ h.1)) p := hIA p hp
          let topMap : (relSubBoundaryOrHorn.{u} (Gy y) k : SSet.{u}) ⟶ (skSub m : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun q ↦ ⟨(q.1.1, (σy y).app U q.1.2), hιy_bd y q⟩
              naturality := fun U V φ ↦ by
                apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                · rfl
                · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 }
          let botMap : (relSub (Gy y) : SSet.{u}) ⟶ (relSub A : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun q ↦
                ⟨(q.1.1, (σy y).app U q.1.2), (hιy_mem y q).1⟩
              naturality := fun U V φ ↦ by
                apply ConcreteCategory.hom_ext; intro q; apply Subtype.ext; apply Prod.ext
                · rfl
                · exact ConcreteCategory.congr_hom ((σy y).naturality φ) q.1.2 }
          have hsqy : CommSq (topMap ≫ Lm)
              (SSet.Subcomplex.homOfLE (show relSubBoundaryOrHorn.{u} (Gy y) k ≤ relSub (Gy y) from
                fun _ _ h ↦ h.1)) p (botMap ≫ v) := by
            constructor
            rw [Category.assoc, hLm_v, ← Category.assoc, ← Category.assoc]
            congr 1
          exact ⟨hsqy.lift, hsqy.fac_left, hsqy.fac_right⟩
        -- Every simplex in `skSub (m + 1) \ skSub m` has non-degenerate dimension exactly `m`.
        have hdim_eq : ∀ {U : SimplexCategoryᵒᵖ} (q : (skSub (m + 1)).obj U),
            q.1 ∉ (skSub m).obj U →
            ∃ (f : U.unop ⟶ ⦋m⦌) (_ : Epi f) (y : X.nonDegenerate m),
              q.1.2 = X.map f.op y.1 := by
          intro U q hnot
          obtain ⟨d', f', hf', y', hy'⟩ := X.exists_nonDegenerate q.1.2
          have : Epi f' := hf'
          have hd'_lt : d' < m + 1 := by
            rcases q.2.2 with h1 | h2
            · exact absurd ⟨q.2.1, Or.inl h1⟩ hnot
            · exact hnondeg_lt q.1.2 h2 f' y' hy'
          have hd'_not_lt : ¬ d' < m := fun hlt ↦
            hnot ⟨q.2.1, Or.inr ⟨d', hlt, f', y'.1, hy'⟩⟩
          have hd'_eq : d' = m := by omega
          subst hd'_eq
          exact ⟨f', hf', y', hy'⟩
        have hmem_Gy : ∀ {U : SimplexCategoryᵒᵖ} (q : (skSub (m + 1)).obj U)
            (f : U.unop ⟶ ⦋m⦌) (y : X.nonDegenerate m),
            q.1.2 = X.map f.op y.1 →
            (q.1.1, SSet.stdSimplex.objEquiv.symm f) ∈ (relSub (Gy y)).obj U := by
          intro U q f y hy i V φ hφ
          have hq := q.2.1 i φ hφ
          change (σy y).app V ((Δ[m] : SSet.{u}).map φ (SSet.stdSimplex.objEquiv.symm f)) ∈ (A i).obj V
          have hnat : (σy y).app V ((Δ[m] : SSet.{u}).map φ (SSet.stdSimplex.objEquiv.symm f)) =
              X.map φ ((σy y).app U (SSet.stdSimplex.objEquiv.symm f)) := by
            simp
          rw [hnat]
          have hσf : (σy y).app U (SSet.stdSimplex.objEquiv.symm f) = q.1.2 := by
            rw [hy]; rfl
          rw [hσf]; exact hq
        let Lm1_app : ∀ (U : SimplexCategoryᵒᵖ), (skSub (m + 1)).obj U → Y.obj U := fun U q ↦
          if hq : q.1 ∈ (skSub m).obj U then
            Lm.app U ⟨q.1, hq⟩
          else
            let h := hdim_eq q hq
            let f := h.choose
            let y := h.choose_spec.choose_spec.choose
            let hy := h.choose_spec.choose_spec.choose_spec
            (Ly y).1.app U ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩
        let Lm1 : (skSub (m + 1) : SSet.{u}) ⟶ Y :=
          { app := fun U ↦ TypeCat.ofHom (Lm1_app U)
            naturality := fun U V φ ↦ by
              apply ConcreteCategory.hom_ext; intro q
              apply Eq.symm
              let q' : (skSub (m + 1)).obj V := (skSub (m + 1) : SSet.{u}).map φ q
              change Y.map φ (Lm1_app U q) = Lm1_app V q'
              dsimp only [Lm1_app]
              by_cases hq : q.1 ∈ (skSub m).obj U
              · have hq' : q'.1 ∈ (skSub m).obj V :=
                  (skSub m).map φ hq
                rw [dite_eq_left hq, dite_eq_left hq']
                have hnat := ConcreteCategory.congr_hom (Lm.naturality φ) ⟨q.1, hq⟩
                simp only [types_comp_apply] at hnat
                exact hnat.symm
              · rw [dite_eq_right hq]
                let h := hdim_eq q hq
                let f := h.choose
                have hf_epi : Epi f := h.choose_spec.choose
                let y := h.choose_spec.choose_spec.choose
                have hy : q.1.2 = X.map f.op y.1 := h.choose_spec.choose_spec.choose_spec
                have hnat_Ly : Y.map φ ((Ly y).1.app U
                    ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩) =
                    (Ly y).1.app V ((relSub (Gy y) : SSet.{u}).map φ
                      ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩) := by
                  simpa using (ConcreteCategory.congr_hom ((Ly y).1.naturality φ)
                    ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩).symm
                rw [hnat_Ly]
                have hmap_f : ((Δ[m] : SSet.{u}).map φ (SSet.stdSimplex.objEquiv.symm f)) =
                    SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f) := by
                  apply SSet.stdSimplex.ext; intro t; rfl
                have hq'2 : q'.1.2 = X.map (φ.unop ≫ f).op y.1 := by
                  change X.map φ q.1.2 = _
                  rw [hy]
                  simp
                by_cases hq' : q'.1 ∈ (skSub m).obj V
                · rw [dite_eq_left hq']
                  have hbd : (q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)) ∈
                      (relSubBoundaryOrHorn.{u} (Gy y) k).obj V := by
                    refine ⟨hmem_Gy q' (φ.unop ≫ f) y hq'2, ?_⟩
                    rcases hq'.2 with h1 | h2
                    · exact Or.inl h1
                    · right
                      have hne : ¬ Epi (φ.unop ≫ f) := fun he ↦ by
                        have : Epi (φ.unop ≫ f) := he
                        exact lt_irrefl m (hnondeg_lt q'.1.2 h2 (φ.unop ≫ f) y hq'2)
                      rw [SimplexCategory.epi_iff_surjective] at hne
                      unfold Function.Surjective at hne
                      push Not at hne
                      obtain ⟨j, hj⟩ := hne
                      exact (SSet.mem_boundary_iff_notMem_range _).2
                        ⟨j, fun ⟨t, ht⟩ ↦ hj t ht⟩
                  have hfac := ConcreteCategory.congr_hom
                    (NatTrans.congr_app (Ly y).2.1 V)
                    ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)), hbd⟩
                  have heq_arg : (relSub (Gy y) : SSet.{u}).map φ
                      ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩ =
                      ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)), hbd.1⟩ := by
                    apply Subtype.ext; apply Prod.ext
                    · rfl
                    · exact hmap_f
                  rw [heq_arg]
                  have hq'_eq : (⟨(q'.1.1, (σy y).app V (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f))),
                      hιy_bd y ⟨_, hbd⟩⟩ : (skSub m).obj V) = ⟨q'.1, hq'⟩ := by
                    apply Subtype.ext; apply Prod.ext
                    · rfl
                    · exact hq'2.symm
                  exact hfac.trans (congrArg (Lm.app V) hq'_eq)
                · rw [dite_eq_right hq']
                  let h' := hdim_eq q' hq'
                  let f' := h'.choose
                  have hf'_epi : Epi f' := h'.choose_spec.choose
                  let y' := h'.choose_spec.choose_spec.choose
                  have hy' : q'.1.2 = X.map f'.op y'.1 := h'.choose_spec.choose_spec.choose_spec
                  have hφf_epi : Epi (φ.unop ≫ f) := by
                    by_contra hne
                    obtain ⟨c, _, e, _, g, hfac, hc_lt⟩ := simplex_epi_factor (φ.unop ≫ f)
                    apply hq'
                    refine ⟨q'.2.1, Or.inr ⟨c, hc_lt hne, e, X.map g.op y.1, ?_⟩⟩
                    rw [hq'2, hfac]
                    simp
                  have : Epi (φ.unop ≫ f) := hφf_epi
                  have : Epi f' := hf'_epi
                  have hy_eq : y = y' :=
                    X.unique_nonDegenerate_simplex q'.1.2 (φ.unop ≫ f) y hq'2 f' y' hy'
                  have hf_eq : φ.unop ≫ f = f' :=
                    X.unique_nonDegenerate_map q'.1.2 (φ.unop ≫ f) y hq'2 f' y' hy'
                  have heq_arg : (relSub (Gy y) : SSet.{u}).map φ
                      ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩ =
                      ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f)),
                        hmem_Gy q' (φ.unop ≫ f) y hq'2⟩ := by
                    apply Subtype.ext; apply Prod.ext
                    · rfl
                    · exact hmap_f
                  rw [heq_arg]
                  have hLy_eq : ∀ (y₁ y₂ : X.nonDegenerate m) (_ : y₁ = y₂)
                      (f₁ f₂ : V.unop ⟶ ⦋m⦌) (_ : f₁ = f₂)
                      (h₁ : q'.1.2 = X.map f₁.op y₁.1) (h₂ : q'.1.2 = X.map f₂.op y₂.1),
                      (Ly y₁).1.app V ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm f₁), hmem_Gy q' f₁ y₁ h₁⟩ =
                        (Ly y₂).1.app V ⟨(q'.1.1, SSet.stdSimplex.objEquiv.symm f₂), hmem_Gy q' f₂ y₂ h₂⟩ := by
                    rintro y₁ _ rfl f₁ _ rfl _ _; rfl
                  exact hLy_eq y y' hy_eq (φ.unop ≫ f) f' hf_eq hq'2 hy' }
        refine ⟨⟨Lm1, ?_, ?_⟩, ?_⟩
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
          change p.app U (Lm1_app U q) = v.app U ⟨q.1, q.2.1⟩
          dsimp only [Lm1_app]
          by_cases hq : q.1 ∈ (skSub m).obj U
          · simp only [hq, ↓reduceDIte]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app hLm_v U) ⟨q.1, hq⟩
          · simp only [hq, ↓reduceDIte]
            let h := hdim_eq q hq
            let f := h.choose
            let y := h.choose_spec.choose_spec.choose
            have hy : q.1.2 = X.map f.op y.1 := h.choose_spec.choose_spec.choose_spec
            have hfac := ConcreteCategory.congr_hom
              (NatTrans.congr_app (Ly y).2.2 U)
              ⟨(q.1.1, SSet.stdSimplex.objEquiv.symm f), hmem_Gy q f y hy⟩
            have hq_eq : (⟨(q.1.1, (σy y).app U (SSet.stdSimplex.objEquiv.symm f)),
                (hιy_mem y ⟨_, hmem_Gy q f y hy⟩).1⟩ : (relSub A).obj U) = ⟨q.1, q.2.1⟩ := by
              apply Subtype.ext; apply Prod.ext
              · rfl
              · exact hy.symm
            exact hfac.trans (congrArg (v.app U) hq_eq)
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
          have hq : q.1 ∈ (skSub m).obj U := ⟨q.2.1, Or.inl q.2.2⟩
          change Lm1_app U ⟨q.1, hsk_mono m U hq⟩ = _
          dsimp only [Lm1_app]
          simp only [hq, ↓reduceDIte]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hLm_u U) q
        · intro U q
          change Lm1_app U ⟨q.1, hsk_mono m U q.2⟩ = _
          dsimp only [Lm1_app]
          simp only [q.2, ↓reduceDIte]
  let tower : ∀ m : ℕ, LiftAt m := Nat.rec baseLift (fun m ih ↦ (extendStep m ih).1)
  have hsk_le_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → skSub m₁ ≤ skSub m₂ := by
    intro m₁ m₂ hle U q hq
    exact ⟨hq.1, hq.2.imp id (fun ⟨d, hd, f, y, hy⟩ ↦ ⟨d, lt_of_lt_of_le hd hle, f, y, hy⟩)⟩
  have htower_compat : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {U : SimplexCategoryᵒᵖ}
      (q : (skSub m₁).obj U),
      (tower m₂).1.app U ⟨q.1, hsk_le_le hle U q.2⟩ = (tower m₁).1.app U q := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro U q; rfl
    | @step m₂ hle ih =>
      intro U q
      exact ((extendStep m₂ (tower m₂)).2 ⟨q.1, hsk_le_le hle U q.2⟩).trans (ih q)
  have hmem_self : ∀ {U : SimplexCategoryᵒᵖ} (q : (relSub A).obj U),
      q.1 ∈ (skSub (U.unop.len + 1)).obj U := fun {U} q ↦
    ⟨q.2, Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, q.1.2, by simp⟩⟩
  let L : (relSub A : SSet.{u}) ⟶ Y :=
    { app := fun U ↦ TypeCat.ofHom fun q ↦
        (tower (U.unop.len + 1)).1.app U ⟨q.1, hmem_self q⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro q
        let M := max (U.unop.len + 1) (V.unop.len + 1)
        have hU : U.unop.len + 1 ≤ M := le_max_left _ _
        have hV : V.unop.len + 1 ≤ M := le_max_right _ _
        have h1 : (tower (U.unop.len + 1)).1.app U ⟨q.1, hmem_self q⟩ =
            (tower M).1.app U ⟨q.1, hsk_le_le hU U (hmem_self q)⟩ :=
          (htower_compat hU ⟨q.1, hmem_self q⟩).symm
        have h2 : (tower (V.unop.len + 1)).1.app V
              ⟨((relSub A : SSet.{u}).map φ q).1, hmem_self ((relSub A : SSet.{u}).map φ q)⟩ =
            (tower M).1.app V ⟨((relSub A : SSet.{u}).map φ q).1,
              hsk_le_le hV V (hmem_self ((relSub A : SSet.{u}).map φ q))⟩ :=
          (htower_compat hV ⟨((relSub A : SSet.{u}).map φ q).1,
            hmem_self ((relSub A : SSet.{u}).map φ q)⟩).symm
        apply Eq.symm
        change Y.map φ ((tower (U.unop.len + 1)).1.app U ⟨q.1, hmem_self q⟩) =
          (tower (V.unop.len + 1)).1.app V
            ⟨((relSub A : SSet.{u}).map φ q).1, hmem_self ((relSub A : SSet.{u}).map φ q)⟩
        rw [h1, h2]
        exact (ConcreteCategory.congr_hom ((tower M).1.naturality φ)
          ⟨q.1, hsk_le_le hU U (hmem_self q)⟩).symm }
  refine ⟨⟨{
    l := L
    fac_left := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower (U.unop.len + 1)).2.2 U) q
    fac_right := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro q
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower (U.unop.len + 1)).2.1 U)
        ⟨q.1, hmem_self q⟩
  }⟩⟩

open SSet.modelCategoryQuillen in
/-- Every anodyne extension in `SSet` is a monomorphism. -/
private lemma mono_of_anodyneExtensions {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.anodyneExtensions f) : Mono f := by
  have hle : SSet.anodyneExtensions.{u} ≤ MorphismProperty.monomorphisms SSet.{u} := by
    rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
    have : (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderCobaseChange := by
      change (MorphismProperty.monomorphisms (SimplexCategoryᵒᵖ ⥤ Type u)).IsStableUnderCobaseChange
      rw [← MorphismProperty.functorCategory_monomorphisms]
      infer_instance
    have : (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderTransfiniteCompositionOfShape ℕ := by
      change (MorphismProperty.monomorphisms (SimplexCategoryᵒᵖ ⥤ Type u)).IsStableUnderTransfiniteCompositionOfShape ℕ
      infer_instance
    refine MorphismProperty.retracts_le_iff.2 ?_
    have hbase : (MorphismProperty.coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ≤
        MorphismProperty.monomorphisms SSet.{u} :=
      MorphismProperty.pushouts_le_iff.2
        (MorphismProperty.coproducts_le_iff.2 SSet.modelCategoryQuillen.J_le_monomorphisms)
    exact (MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ hbase).trans
      (MorphismProperty.transfiniteCompositionsOfShape_le _ ℕ)
  exact (MorphismProperty.monomorphisms.iff _).1 (hle _ hf)

open SSet.modelCategoryQuillen in
/-- Functorial Kan fibrant replacement of a simplicial set `Y`: returns a Kan complex `Z`
and an anodyne (hence monic) morphism `i : Y ⟶ Z`. -/
private lemma exists_kanReplacement (Y : SSet.{u}) :
    ∃ (Z : SSet.{u}) (i : Y ⟶ Z),
      SSet.anodyneExtensions i ∧ Mono i ∧ SSet.KanComplex Z := by
  let fac := MorphismProperty.factorizationData
    SSet.modelCategoryQuillen.J.rlp.llp SSet.modelCategoryQuillen.J.rlp
    (Limits.terminal.from Y)
  have hi : SSet.anodyneExtensions fac.i := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]; exact fac.hi
  have hmono : Mono fac.i := mono_of_anodyneExtensions hi
  have hkan : SSet.KanComplex fac.Z :=
    (HomotopicalAlgebra.isFibrant_iff fac.Z).2
      ⟨by
        rw [SSet.modelCategoryQuillen.fibrations_eq,
          Limits.terminalIsTerminal.hom_ext (Limits.terminal.from fac.Z) fac.p]
        exact fac.hp⟩
  exact ⟨fac.Z, fac.i, hi, hmono, hkan⟩

/-- Every edge in a Kan complex is an equivalence edge. -/
private lemma edgeIsEquivalence_of_kanComplex {X : SSet.{u}} [SSet.KanComplex X]
    {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    EdgeIsEquivalence e := by
  have hLF : LeftFibration (toDeltaZero X) := by
    refine ⟨fun {K L} m hm ↦ ?_⟩
    cases hm with
    | @intro d r _ =>
    constructor
    intro u v _
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (S := X) (n := d) (i := r) u
    exact ⟨⟨{
      l := l
      fac_left := hl.symm
      fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
  apply LeftFibration.edgeIsEquivalence_of_map (toDeltaZero X) e
  have hsub0 : ∀ a b : (Δ[0] : SSet.{u}) _⦋0⦌, a = b := fun a b ↦ by
    apply SSet.stdSimplex.ext; intro t; exact Fin.ext (by omega)
  have hsub1 : ∀ a b : (Δ[0] : SSet.{u}) _⦋1⦌, a = b := fun a b ↦ by
    apply SSet.stdSimplex.ext; intro t; exact Fin.ext (by omega)
  have heq : e.map (toDeltaZero X) =
      SSet.Edge.castEndpoints (hsub0 _ _) (hsub0 _ _)
        (SSet.Edge.id ((toDeltaZero X).app (op ⦋0⦌) x)) := by
    apply SSet.Edge.ext; exact hsub1 _ _
  rw [heq]
  exact EdgeIsEquivalence.castEndpoints (edgeIsEquivalence_id _) _ _

open SSet.modelCategoryQuillen in
/-- A `Δ[1]`-homotopy `H : X ⊗ Δ[1] ⟶ Y` into a Kan complex `Y` induces a `2`-isomorphism
`a ≅ b` in `SSet.QCat`. -/
private noncomputable def twoIsoOfKanHomotopy
    {X Y : SSet.QCat.{u}} [SSet.KanComplex Y.obj] {a b : X ⟶ Y}
    (H : X.obj ⊗ (Δ[1] : SSet.{u}) ⟶ Y.obj)
    (h0 : CartesianMonoidalCategory.lift (𝟙 X.obj)
      (toDeltaZero X.obj ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ H = a.hom)
    (h1 : CartesianMonoidalCategory.lift (𝟙 X.obj)
      (toDeltaZero X.obj ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H = b.hom) :
    letI : Category (X ⟶ Y) := SSet.QCat.bicategory.homCategory X Y
    a ≅ b := by
  haveI : SSet.Quasicategory Y.obj := Y.property
  haveI : HomotopicalAlgebra.Fibration (Limits.terminal.from Y.obj) :=
    (HomotopicalAlgebra.isFibrant_iff Y.obj).1 inferInstance
  haveI : HomotopicalAlgebra.Fibration ((ihom X.obj).map (Limits.terminal.from Y.obj)) :=
    inferInstance
  have hKanIH : SSet.KanComplex ((ihom X.obj).obj Y.obj) := by
    refine (HomotopicalAlgebra.isFibrant_iff ((ihom X.obj).obj Y.obj)).2 ?_
    have hter : IsTerminal ((ihom X.obj).obj (⊤_ SSet.{u})) :=
      Limits.IsTerminal.ofUniqueHom
        (fun Z ↦ (Limits.isLimitOfPreserves (ihom X.obj) Limits.terminalIsTerminal).lift
          (Limits.Cone.mk Z ⟨fun j ↦ j.as.elim, fun j ↦ j.as.elim⟩))
        (fun Z m ↦ (Limits.isLimitOfPreserves (ihom X.obj) Limits.terminalIsTerminal).uniq
          (Limits.Cone.mk Z ⟨fun j ↦ j.as.elim, fun j ↦ j.as.elim⟩) m (fun j ↦ j.as.elim))
    have hEq : Limits.terminal.from ((ihom X.obj).obj Y.obj) =
        (ihom X.obj).map (Limits.terminal.from Y.obj) ≫
          (hter.uniqueUpToIso Limits.terminalIsTerminal).hom :=
      Limits.terminalIsTerminal.hom_ext _ _
    rw [hEq]
    exact inferInstance
  let H' : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj :=
    MonoidalClosed.curry H
  let e0 :=
    (SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).map H'
  have hsrc : H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' a.hom) := by
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hL : SSet.yonedaEquiv.symm
        (H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ H' := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry']
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h0U := ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) p.1
    have hp2 : p.2 = (toDeltaZero X.obj).app U p.1 := by
      apply SSet.stdSimplex.ext; intro t; exact Fin.ext (by omega)
    change H.app U (p.1, (SSet.stdSimplex.δ (1 : Fin 2)).app U p.2) = a.hom.app U p.1
    rw [hp2]; exact h0U
  have htgt : H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' b.hom) := by
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    have hL : SSet.yonedaEquiv.symm
        (H'.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ H' := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (H'.app (op ⦋0⦌)) (by apply SSet.stdSimplex.ext; intro _; rfl)
    rw [hL, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_yonedaEquiv_symm_unitHomEquiv_curry']
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h1U := ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) p.1
    have hp2 : p.2 = (toDeltaZero X.obj).app U p.1 := by
      apply SSet.stdSimplex.ext; intro t; exact Fin.ext (by omega)
    change H.app U (p.1, (SSet.stdSimplex.δ (0 : Fin 2)).app U p.2) = b.hom.app U p.1
    rw [hp2]; exact h1U
  let e := SSet.Edge.castEndpoints hsrc.symm htgt.symm e0
  have he : EdgeIsEquivalence e :=
    EdgeIsEquivalence.castEndpoints (edgeIsEquivalence_of_kanComplex e0) hsrc.symm htgt.symm
  exact twoIsoOfInternalHomEquivalenceEdge e he

/-- A simplicial homotopy equivalence between Kan complexes is a bicategorical equivalence
in `SSet.QCat`. -/
private lemma isBicategoricalEquivalence_of_kanComplex_homotopyEquiv
    {K L : SSet.QCat.{u}} [SSet.KanComplex K.obj] [SSet.KanComplex L.obj]
    (f : K.obj ⟶ L.obj) (g : L.obj ⟶ K.obj)
    (H₁ : K.obj ⊗ (Δ[1] : SSet.{u}) ⟶ K.obj)
    (h₁0 : CartesianMonoidalCategory.lift (𝟙 K.obj)
      (toDeltaZero K.obj ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ H₁ = 𝟙 K.obj)
    (h₁1 : CartesianMonoidalCategory.lift (𝟙 K.obj)
      (toDeltaZero K.obj ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H₁ = f ≫ g)
    (H₂ : L.obj ⊗ (Δ[1] : SSet.{u}) ⟶ L.obj)
    (h₂0 : CartesianMonoidalCategory.lift (𝟙 L.obj)
      (toDeltaZero L.obj ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ H₂ = 𝟙 L.obj)
    (h₂1 : CartesianMonoidalCategory.lift (𝟙 L.obj)
      (toDeltaZero L.obj ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H₂ = g ≫ f) :
    IsBicategoricalEquivalence (ObjectProperty.homMk f : K ⟶ L) := by
  let fQ : K ⟶ L := ObjectProperty.homMk f
  let gQ : L ⟶ K := ObjectProperty.homMk g
  let uIso : (𝟙 K : K ⟶ K) ≅ fQ ≫ gQ :=
    twoIsoOfKanHomotopy H₁ h₁0 h₁1
  let cIso : (gQ ≫ fQ : L ⟶ L) ≅ 𝟙 L :=
    (twoIsoOfKanHomotopy H₂ h₂0 h₂1).symm
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit uIso cIso, rfl⟩

set_option maxHeartbeats 400000 in
open SSet.modelCategoryQuillen in
/-- For any `LeftFibration q : E ⟶ Δ[n]`, there exists a simplicial set `X`, a monotone family
of Kan subcomplexes `A : Fin (n + 1) → SSet.Subcomplex X`, and a morphism `η : E ⟶ relSub A`
over `Δ[n]` that induces a bicategorical equivalence on the fiber over every vertex `i` of `Δ[n]`. -/
private lemma exists_relSub_fiberwiseEquiv_of_leftFibration
    {n : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u})) [LeftFibration q] :
    ∃ (X : SSet.{u}) (A : Fin (n + 1) → SSet.Subcomplex X)
      (hA_mono : Monotone A) (hA_kan : ∀ i, SSet.KanComplex (A i : SSet.{u}))
      (η : E ⟶ (relSub A : SSet.{u})) (hηq : η ≫ relSubProj A = q),
      ∀ i : Fin (n + 1),
        have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
        have : LeftFibration (relSubProj A) := relSubProj_leftFibration A hA_mono hA_kan
        have : LeftFibration (pullback.snd q
            (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))) :=
          leftFibration_of_isPullback
            (IsPullback.of_hasPullback q
              (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))).flip
        have : LeftFibration (pullback.snd (relSubProj A)
            (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))) :=
          leftFibration_of_isPullback
            (IsPullback.of_hasPullback (relSubProj A)
              (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))).flip
        have : SSet.KanComplex (pullback q
            (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))) :=
          kanComplex_of_leftFibration
            (pullback.snd q (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)))
        have : SSet.KanComplex (pullback (relSubProj A)
            (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i))) :=
          kanComplex_of_leftFibration
            (pullback.snd (relSubProj A) (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift
              (pullback.fst q (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ η)
              (pullback.snd q (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)))
              (by rw [Category.assoc, hηq]; exact pullback.condition)) :
            (⟨pullback q (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨pullback (relSubProj A) (endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)),
                inferInstance⟩) := by
  -- Step 1: Define the filtration `subLe k := { e ∈ E | ∀ t, (q e)(t) ≤ k }`.
  let subLe : ℕ → SSet.Subcomplex E := fun k ↦
    { obj := fun U ↦
        { e : E.obj U |
          ∀ t : Fin (U.unop.len + 1),
            ((SSet.stdSimplex.objEquiv (q.app U e)).toOrderHom t).1 ≤ k }
      map := fun {U V} φ e he t ↦ by
        have hnat : q.app V (E.map φ e) = (Δ[n] : SSet.{u}).map φ (q.app U e) := by
          simp
        change ((SSet.stdSimplex.objEquiv (q.app V (E.map φ e))).toOrderHom t).1 ≤ k
        rw [hnat]
        exact he (φ.unop.toOrderHom t) }
  have hsubLe_mono : ∀ k, subLe k ≤ subLe (k + 1) := fun k _ _ he t ↦
    Nat.le_succ_of_le (he t)
  have hsubLe_top : subLe n = ⊤ := by
    ext U e
    refine ⟨fun _ ↦ trivial, fun _ t ↦
      Nat.lt_succ_iff.1 ((SSet.stdSimplex.objEquiv (q.app U e)).toOrderHom t).2⟩
  -- Step 2: Inductively build Kan complexes `F k`, anodyne maps `η k : subLe k ⟶ F k`,
  -- and monic transition maps `t k : F k ⟶ F (k + 1)`.
  let Stage (k : ℕ) :=
    Σ' (F : SSet.{u}) (ηk : (subLe k : SSet.{u}) ⟶ F),
      SSet.anodyneExtensions ηk ∧ Mono ηk ∧ SSet.KanComplex F
  let baseStage : Stage 0 :=
    let h := exists_kanReplacement (subLe 0 : SSet.{u})
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩
  let nextStage : ∀ (k : ℕ) (s : Stage k),
      Σ' (s' : Stage (k + 1)) (t : s.1 ⟶ s'.1),
        Mono t ∧ SSet.Subcomplex.homOfLE (hsubLe_mono k) ≫ s'.2.1 = s.2.1 ≫ t := fun k s ↦ by
    obtain ⟨Fk, ηk, hηk_anod, hηk_mono, hFk_kan⟩ := s
    let incl : (subLe k : SSet.{u}) ⟶ (subLe (k + 1) : SSet.{u}) :=
      SSet.Subcomplex.homOfLE (hsubLe_mono k)
    let P := pushout ηk incl
    have hpo : IsPushout ηk incl (pushout.inl ηk incl) (pushout.inr ηk incl) :=
      IsPushout.of_hasPushout ηk incl
    have hstab : (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderCobaseChange := by
      change (MorphismProperty.monomorphisms (SimplexCategoryᵒᵖ ⥤ Type u)).IsStableUnderCobaseChange
      rw [← MorphismProperty.functorCategory_monomorphisms]
      infer_instance
    have hinl_mono : Mono (pushout.inl ηk incl) :=
      (MorphismProperty.monomorphisms.iff _).1
        ((MorphismProperty.monomorphisms SSet.{u}).of_isPushout hpo
          ((MorphismProperty.monomorphisms.iff _).2 inferInstance))
    have hinr_anod : SSet.anodyneExtensions (pushout.inr ηk incl) :=
      SSet.anodyneExtensions.of_isPushout hpo.flip hηk_anod
    let rep := exists_kanReplacement P
    let F' := rep.choose
    let ζ : P ⟶ F' := rep.choose_spec.choose
    have hζ_anod : SSet.anodyneExtensions ζ := rep.choose_spec.choose_spec.1
    have hζ_mono : Mono ζ := rep.choose_spec.choose_spec.2.1
    have hF'_kan : SSet.KanComplex F' := rep.choose_spec.choose_spec.2.2
    let t : Fk ⟶ F' := pushout.inl ηk incl ≫ ζ
    let η' : (subLe (k + 1) : SSet.{u}) ⟶ F' := pushout.inr ηk incl ≫ ζ
    have ht_mono : Mono t := mono_comp (pushout.inl ηk incl) ζ
    have hη'_anod : SSet.anodyneExtensions η' :=
      SSet.anodyneExtensions.comp_mem _ _ hinr_anod hζ_anod
    have hη'_mono : Mono η' := mono_of_anodyneExtensions hη'_anod
    have hcomm : incl ≫ η' = ηk ≫ t := by
      dsimp only [η', t]; rw [← Category.assoc, ← Category.assoc, pushout.condition]
    exact ⟨⟨F', η', hη'_anod, hη'_mono, hF'_kan⟩, t, ht_mono, hcomm⟩
  let stages : ∀ k : ℕ, Stage k := Nat.rec baseStage (fun k s ↦ (nextStage k s).1)
  let transMap : ∀ k : ℕ, (stages k).1 ⟶ (stages (k + 1)).1 :=
    fun k ↦ (nextStage k (stages k)).2.1
  have htrans_mono : ∀ k, Mono (transMap k) := fun k ↦ (nextStage k (stages k)).2.2.1
  have htrans_comm : ∀ k,
      SSet.Subcomplex.homOfLE (hsubLe_mono k) ≫ (stages (k + 1)).2.1 =
        (stages k).2.1 ≫ transMap k :=
    fun k ↦ (nextStage k (stages k)).2.2.2
  -- Compose transition maps `stages k ⟶ stages m` for `k ≤ m`.
  have hsubLe_le : ∀ {k m : ℕ}, k ≤ m → subLe k ≤ subLe m := fun hle _ _ he t ↦
    le_trans (he t) hle
  let compTransAdd : ∀ (k d : ℕ),
      Σ' (φ : (stages k).1 ⟶ (stages (k + d)).1),
        Mono φ ∧ SSet.Subcomplex.homOfLE (hsubLe_le (Nat.le_add_right k d)) ≫ (stages (k + d)).2.1 =
          (stages k).2.1 ≫ φ := fun k d ↦
    Nat.rec
      ⟨𝟙 _, inferInstance, by rw [Category.comp_id]; exact Category.id_comp _⟩
      (fun d ih ↦
        haveI : Mono ih.1 := ih.2.1
        haveI : Mono (transMap (k + d)) := htrans_mono (k + d)
        ⟨ih.1 ≫ transMap (k + d), mono_comp ih.1 (transMap (k + d)), by
          change SSet.Subcomplex.homOfLE (hsubLe_le (Nat.le_add_right k (d + 1))) ≫
            (stages (k + d + 1)).2.1 = _
          have hfactor : SSet.Subcomplex.homOfLE (hsubLe_le (Nat.le_add_right k (d + 1))) =
              SSet.Subcomplex.homOfLE (hsubLe_le (Nat.le_add_right k d)) ≫
                SSet.Subcomplex.homOfLE (hsubLe_mono (k + d)) := rfl
          rw [hfactor, Category.assoc, htrans_comm (k + d), ← Category.assoc]
          exact (congrArg (· ≫ transMap (k + d)) ih.2.2).trans (Category.assoc _ _ _)⟩)
      d
  let compTrans : ∀ {k m : ℕ} (hle : k ≤ m),
      Σ' (φ : (stages k).1 ⟶ (stages m).1),
        Mono φ ∧ SSet.Subcomplex.homOfLE (hsubLe_le hle) ≫ (stages m).2.1 =
          (stages k).2.1 ≫ φ := by
    intro k m hle
    have heq : k + (m - k) = m := Nat.add_sub_of_le hle
    let e : (stages (k + (m - k))).1 ≅ (stages m).1 :=
      eqToIso (congrArg (fun x ↦ (stages x).1) heq)
    haveI : Mono (compTransAdd k (m - k)).1 := (compTransAdd k (m - k)).2.1
    refine ⟨(compTransAdd k (m - k)).1 ≫ e.hom, mono_comp _ _, ?_⟩
    have hcomm := (compTransAdd k (m - k)).2.2
    generalize hd : m - k = d at heq e hcomm ⊢
    subst heq
    change SSet.Subcomplex.homOfLE (hsubLe_le (Nat.le_add_right k d)) ≫ (stages (k + d)).2.1 =
      (stages k).2.1 ≫ ((compTransAdd k d).1 ≫ 𝟙 _)
    rw [Category.comp_id]
    exact hcomm
  -- Step 3: Set `X := (stages n).1` and `A i := range (compTrans i ≤ n)`.
  let X : SSet.{u} := (stages n).1
  let emb : ∀ i : Fin (n + 1), (stages i.1).1 ⟶ X :=
    fun i ↦ (compTrans (Nat.lt_succ_iff.1 i.2)).1
  have hemb_mono : ∀ i : Fin (n + 1), Mono (emb i) :=
    fun i ↦ (compTrans (Nat.lt_succ_iff.1 i.2)).2.1
  have hemb_comm : ∀ i : Fin (n + 1),
      SSet.Subcomplex.homOfLE (hsubLe_le (Nat.lt_succ_iff.1 i.2)) ≫ (stages n).2.1 =
        (stages i.1).2.1 ≫ emb i :=
    fun i ↦ (compTrans (Nat.lt_succ_iff.1 i.2)).2.2
  let A : Fin (n + 1) → SSet.Subcomplex X := fun i ↦ SSet.Subcomplex.range (emb i)
  have heq_trans : ∀ {x y : ℕ} (h : x = y),
      eqToHom (congrArg (fun z ↦ (stages z).1) h) ≫ transMap y =
        transMap x ≫ eqToHom (congrArg (fun z ↦ (stages z).1) (congrArg (· + 1) h)) := by
    rintro x _ rfl; simp
  have hcompAdd : ∀ (a d₁ d₂ : ℕ),
      (compTransAdd a d₁).1 ≫ (compTransAdd (a + d₁) d₂).1 =
        (compTransAdd a (d₁ + d₂)).1 ≫
          eqToHom (congrArg (fun x ↦ (stages x).1) (Nat.add_assoc a d₁ d₂).symm) := by
    intro a d₁ d₂
    induction d₂ with
    | zero => simp [compTransAdd]
    | succ d₂ ih =>
      change (compTransAdd a d₁).1 ≫ ((compTransAdd (a + d₁) d₂).1 ≫ transMap ((a + d₁) + d₂)) =
        ((compTransAdd a (d₁ + d₂)).1 ≫ transMap (a + (d₁ + d₂))) ≫ _
      rw [← Category.assoc, ih, Category.assoc]
      exact congrArg ((compTransAdd a (d₁ + d₂)).1 ≫ ·) (heq_trans (Nat.add_assoc a d₁ d₂).symm)
  have heq_add : ∀ {k d₁ d₂ : ℕ} (h : d₁ = d₂),
      (compTransAdd k d₁).1 ≫ eqToHom (congrArg (fun x ↦ (stages (k + x)).1) h) =
        (compTransAdd k d₂).1 := by
    rintro k d₁ _ rfl; simp
  have hcomp_eqToHom : ∀ {k m : ℕ} (hle : k ≤ m) (d : ℕ) (hd : k + d = m),
      (compTrans hle).1 = (compTransAdd k d).1 ≫ eqToHom (congrArg (fun x ↦ (stages x).1) hd) := by
    intro k m hle d hd
    subst hd
    dsimp only [compTrans]
    simpa using heq_add (k := k) (Nat.add_sub_cancel_left k d)
  have hA_mono : Monotone A := by
    intro i j hij U x hx
    rcases hx with ⟨y, rfl⟩
    let ψ := (compTrans (show i.1 ≤ j.1 from hij)).1
    have hcomp : ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c),
        (compTrans hab).1 ≫ (compTrans hbc).1 = (compTrans (le_trans hab hbc)).1 := by
      intro a b c hab hbc
      obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hab
      obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hbc
      rw [hcomp_eqToHom hab d₁ rfl, hcomp_eqToHom hbc d₂ rfl,
        hcomp_eqToHom (le_trans hab hbc) (d₁ + d₂) (Nat.add_assoc a d₁ d₂).symm]
      simp [hcompAdd]
    have hfac : emb i = ψ ≫ emb j := (hcomp (show i.1 ≤ j.1 from hij) (Nat.lt_succ_iff.1 j.2)).symm
    refine ⟨ψ.app U y, ?_⟩
    change ((ψ ≫ emb j).app U) y = (emb i).app U y
    rw [← hfac]
  let hA_iso : ∀ i : Fin (n + 1), (stages i.1).1 ≅ (A i : SSet.{u}) := fun i ↦ by
    classical
    haveI : Mono (emb i) := hemb_mono i
    have hinj : ∀ U, Function.Injective ((emb i).app U) := fun U ↦
      (mono_iff_injective ((emb i).app U)).1 inferInstance
    exact
      { hom :=
          { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨(emb i).app U x, ⟨x, rfl⟩⟩
            naturality := fun U V φ ↦ by
              apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
              exact ConcreteCategory.congr_hom ((emb i).naturality φ) x }
        inv :=
          { app := fun U ↦ TypeCat.ofHom fun y ↦ y.2.choose
            naturality := fun U V φ ↦ by
              apply ConcreteCategory.hom_ext; intro y
              apply hinj V
              have h1 := y.2.choose_spec
              have h2 := ((A i).map φ y.2).choose_spec
              have hnat : (emb i).app V ((stages i.1).1.map φ y.2.choose) =
                  X.map φ ((emb i).app U y.2.choose) := by
                simp
              change (emb i).app V (((A i).map φ y.2).choose) =
                (emb i).app V ((stages i.1).1.map φ y.2.choose)
              rw [h2, hnat, h1] }
        hom_inv_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          apply hinj U
          exact (⟨x, rfl⟩ : (emb i).app U x ∈ (A i).obj U).choose_spec
        inv_hom_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
          apply Subtype.ext
          exact y.2.choose_spec }
  have hA_kan : ∀ i : Fin (n + 1), SSet.KanComplex (A i : SSet.{u}) := fun i ↦ by
    have : SSet.KanComplex (stages i.1).1 := (stages i.1).2.2.2.2
    refine (HomotopicalAlgebra.isFibrant_iff (A i : SSet.{u})).2 ⟨?_⟩
    have hEq : Limits.terminal.from (A i : SSet.{u}) =
        (hA_iso i).inv ≫ Limits.terminal.from (stages i.1).1 :=
      Limits.terminalIsTerminal.hom_ext _ _
    rw [hEq]
    have : HomotopicalAlgebra.Fibration (Limits.terminal.from (stages i.1).1) :=
      (HomotopicalAlgebra.isFibrant_iff (stages i.1).1).1 inferInstance
    have : IsIso (hA_iso i).inv := Iso.isIso_inv (hA_iso i)
    exact MorphismProperty.RespectsIso.precomp _ (hA_iso i).inv _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  -- Define `η : E ⟶ relSub A` via `q` and `η_n : E ≅ subLe n ⟶ X`.
  let toTop : E ⟶ (subLe n : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun e ↦ ⟨e, by rw [hsubLe_top]; trivial⟩
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
  let ηX : E ⟶ X := toTop ≫ (stages n).2.1
  have hη_mem : ∀ {U : SimplexCategoryᵒᵖ} (e : E.obj U),
      (q.app U e, ηX.app U e) ∈ (relSub A).obj U := by
    intro U e i V φ hφ
    have he' : E.map φ e ∈ (subLe i.1).obj V := fun t ↦ by
      have hnat : q.app V (E.map φ e) = (Δ[n] : SSet.{u}).map φ (q.app U e) := by
        simp
      change ((SSet.stdSimplex.objEquiv (q.app V (E.map φ e))).toOrderHom t).1 ≤ i.1
      rw [hnat]; exact hφ t
    have hnatX : X.map φ (ηX.app U e) = ηX.app V (E.map φ e) := by
      simp
    rw [hnatX]
    have hcomm := ConcreteCategory.congr_hom (NatTrans.congr_app (hemb_comm i) V) ⟨E.map φ e, he'⟩
    refine ⟨(stages i.1).2.1.app V ⟨E.map φ e, he'⟩, ?_⟩
    exact hcomm.symm
  let η : E ⟶ (relSub A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun e ↦ ⟨(q.app U e, ηX.app U e), hη_mem e⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro e; apply Subtype.ext; apply Prod.ext
        · exact ConcreteCategory.congr_hom (q.naturality φ) e
        · exact ConcreteCategory.congr_hom (ηX.naturality φ) e }
  have hηq : η ≫ relSubProj A = q := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e; rfl
  refine ⟨X, A, hA_mono, hA_kan, η, hηq, ?_⟩
  -- Step 4: Prove fiberwise bicategorical equivalence over every vertex `i : Fin (n + 1)`.
  intro i
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  have : LeftFibration (relSubProj A) := relSubProj_leftFibration A hA_mono hA_kan
  let vtx := endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)
  let Ei := pullback q vtx
  let Ri := pullback (relSubProj A) vtx
  have : LeftFibration (pullback.snd q vtx) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback q vtx).flip
  have : LeftFibration (pullback.snd (relSubProj A) vtx) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (relSubProj A) vtx).flip
  have : SSet.KanComplex Ei := kanComplex_of_leftFibration (pullback.snd q vtx)
  have : SSet.KanComplex Ri := kanComplex_of_leftFibration (pullback.snd (relSubProj A) vtx)
  have : SSet.KanComplex (stages i.1).1 := (stages i.1).2.2.2.2
  have : SSet.KanComplex (A i : SSet.{u}) := hA_kan i
  -- Build the deformation retraction `L_le : subLe i.1 ⊗ Δ[1] ⟶ subLe i.1` onto `Ei`.
  let Ele : SSet.{u} := (subLe i.1 : SSet.{u})
  let incl : Ei ⟶ Ele :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ⟨(pullback.fst q vtx).app U p, fun t ↦ by
          have hcond := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := q) (g := vtx)) U) p
          change ((SSet.stdSimplex.objEquiv ((pullback.fst q vtx ≫ q).app U p)).toOrderHom t).1 ≤ i.1
          rw [hcond]; exact le_rfl⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((pullback.fst q vtx).naturality φ) p }
  let Hbase : Ele ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun t ↦
              if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
                (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t
              else i,
            fun t₁ t₂ ht ↦ by
              have hδ := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone ht
              by_cases h1 : (SSet.stdSimplex.objEquiv p.2).toOrderHom t₁ = 0
              · simp only [h1, ↓reduceIte]
                by_cases h2 : (SSet.stdSimplex.objEquiv p.2).toOrderHom t₂ = 0
                · simp only [h2, ↓reduceIte]
                  exact (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom.monotone ht
                · simp only [h2, ↓reduceIte]
                  exact Fin.le_iff_val_le_val.2 (p.1.2 t₁)
              · have h2 : (SSet.stdSimplex.objEquiv p.2).toOrderHom t₂ ≠ 0 := fun h0 ↦ by
                  rw [h0] at hδ; exact h1 (Fin.le_zero_iff.1 hδ)
                simp only [h1, h2, ↓reduceIte, le_rfl]⟩)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        apply SSet.stdSimplex.ext; intro t
        have hnat : q.app V (E.map φ p.1.1) = (Δ[n] : SSet.{u}).map φ (q.app U p.1.1) := by
          simp
        change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom (φ.unop.toOrderHom t) = 0 then
            (SSet.stdSimplex.objEquiv (q.app V (E.map φ p.1.1))).toOrderHom t else i) =
          (if (SSet.stdSimplex.objEquiv p.2).toOrderHom (φ.unop.toOrderHom t) = 0 then
            (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom (φ.unop.toOrderHom t) else i)
        rw [hnat]; rfl }
  -- Lift `Hbase` along `Ele ◁ δ 1 : Ele ⊗ Δ[0] ⟶ Ele ⊗ Δ[1]` (left-anodyne!) against `LeftFibration q`.
  have hδ1_la : leftAnodyneExtensions (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    -- `δ 1 : Δ[0] ⟶ Δ[1]` is isomorphic in `Arrow SSet` to `Λ[1, 0].ι`.
    have hhorn : leftAnodyneExtensions (SSet.horn.{u} 1 (0 : Fin 2)).ι :=
      horn_ι_mem_leftAnodyneExtensions (by simp)
    let iso0 : (Δ[0] : SSet.{u}) ≅ (SSet.horn.{u} 1 (0 : Fin 2) : SSet.{u}) :=
      { hom :=
          { app := fun U ↦ TypeCat.ofHom fun _ ↦
              ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0),
                (SSet.mem_horn_iff_notMem_range _ 0).2 ⟨1, by decide, fun ⟨t, ht⟩ ↦ by
                  change (0 : Fin 2) = 1 at ht; exact absurd ht (by decide)⟩⟩
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
              apply SSet.stdSimplex.ext; intro _; rfl }
        inv := toDeltaZero _
        hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
          apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
          obtain ⟨j, hj0, hnot⟩ := (SSet.mem_horn_iff_notMem_range σ.1 0).1 σ.2
          have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hj1
          have hne : (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ 1 := fun h ↦ hnot ⟨t, h⟩
          have hlt : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 < 2 :=
            ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2
          have hne1 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 1 :=
            fun h ↦ hne (Fin.ext h)
          dsimp only [SimplexCategory.len_mk] at hlt
          apply Fin.ext
          change (0 : ℕ) = ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1
          omega }
    have hfac : iso0.hom ≫ (SSet.horn.{u} 1 (0 : Fin 2)).ι = SSet.stdSimplex.δ (1 : Fin 2) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply SSet.stdSimplex.ext; intro t
      have hxt : (SSet.stdSimplex.objEquiv x).toOrderHom t = 0 := Fin.eq_zero _
      apply Fin.ext
      change (0 : Fin 2).1 = (Fin.succAbove (1 : Fin 2) ((SSet.stdSimplex.objEquiv x).toOrderHom t)).1
      rw [hxt]; rfl
    rw [← hfac]
    have : IsIso iso0.hom := Iso.isIso_hom iso0
    exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _) hhorn
  have hwhisk_la : leftAnodyneExtensions (Ele ◁ SSet.stdSimplex.δ (1 : Fin 2)) :=
    leftAnodyneExtensions_whiskerLeft Ele hδ1_la
  have : HasLiftingProperty (Ele ◁ SSet.stdSimplex.δ (1 : Fin 2)) q :=
    leftAnodyneExtensions_hasLiftingProperty hwhisk_la
  have hsqL : CommSq (SemiCartesianMonoidalCategory.fst Ele (Δ[0] : SSet.{u}) ≫ (subLe i.1).ι)
      (Ele ◁ SSet.stdSimplex.δ (1 : Fin 2)) q Hbase := by
    constructor
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.ext; intro t
    have hp2 : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 := Fin.eq_zero _
    have hδ0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2)).toOrderHom t = 0 := by
      apply Fin.ext
      change (Fin.succAbove (1 : Fin 2) ((SSet.stdSimplex.objEquiv p.2).toOrderHom t)).1 = 0
      rw [hp2]; rfl
    change (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t =
      if (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U p.2)).toOrderHom t = 0
      then (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t else i
    rw [hδ0, ite_eq_left rfl]
  let Lraw : Ele ⊗ (Δ[1] : SSet.{u}) ⟶ E := hsqL.lift
  have hLraw_le : ∀ {U : SimplexCategoryᵒᵖ} (p : (Ele ⊗ (Δ[1] : SSet.{u})).obj U),
      Lraw.app U p ∈ (subLe i.1).obj U := fun {U} p t ↦ by
    have hqL := ConcreteCategory.congr_hom (NatTrans.congr_app hsqL.fac_right U) p
    change ((SSet.stdSimplex.objEquiv ((Lraw ≫ q).app U p)).toOrderHom t).1 ≤ i.1
    have hH : (SSet.stdSimplex.objEquiv (Hbase.app U p)).toOrderHom t =
        if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
          (SSet.stdSimplex.objEquiv (q.app U p.1.1)).toOrderHom t else i := rfl
    rw [hqL, hH]
    split_ifs
    · exact p.1.2 t
    · exact le_rfl
  let Lle : Ele ⊗ (Δ[1] : SSet.{u}) ⟶ Ele :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨Lraw.app U p, hLraw_le p⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        exact ConcreteCategory.congr_hom (Lraw.naturality φ) p }
  have hLle0 : CartesianMonoidalCategory.lift (𝟙 Ele)
      (toDeltaZero Ele ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ Lle = 𝟙 Ele := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hsqL.fac_left U)
      ((e, (toDeltaZero Ele).app U e) : (Ele ⊗ (Δ[0] : SSet.{u})).obj U)
    exact h
  -- The `t = 1` endpoint of `Lle` lands in `Ei`, giving `r : Ele ⟶ Ei`.
  let rRaw : Ele ⟶ E :=
    CartesianMonoidalCategory.lift (𝟙 Ele)
      (toDeltaZero Ele ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ Lraw
  have hr_q : rRaw ≫ q = toDeltaZero Ele ≫ vtx := by
    rw [Category.assoc, hsqL.fac_right]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
    apply SSet.stdSimplex.ext; intro t
    change (if (1 : Fin 2) = 0 then
      (SSet.stdSimplex.objEquiv (q.app U e.1)).toOrderHom t else i) = i
    rfl
  let r : Ele ⟶ Ei := pullback.lift rRaw (toDeltaZero Ele) hr_q
  have hLle1 : CartesianMonoidalCategory.lift (𝟙 Ele)
      (toDeltaZero Ele ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ Lle = r ≫ incl := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro e
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst rRaw (toDeltaZero Ele) hr_q) U) e
    exact h.symm
  -- Restricting `Lle` to `Ei ⊗ Δ[1]` lands in `Ei`, giving `Lfib : Ei ⊗ Δ[1] ⟶ Ei`.
  have hLfib_q : ((incl ▷ (Δ[1] : SSet.{u})) ≫ Lraw) ≫ q = toDeltaZero (Ei ⊗ (Δ[1] : SSet.{u})) ≫ vtx := by
    rw [Category.assoc, hsqL.fac_right]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.ext; intro t
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := q) (g := vtx)) U) p.1
    change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
        (SSet.stdSimplex.objEquiv ((pullback.fst q vtx ≫ q).app U p.1)).toOrderHom t else i) = i
    rw [hcond]
    split_ifs <;> rfl
  let Lfib : Ei ⊗ (Δ[1] : SSet.{u}) ⟶ Ei :=
    pullback.lift ((incl ▷ (Δ[1] : SSet.{u})) ≫ Lraw) (toDeltaZero _) hLfib_q
  have hLfib0 : CartesianMonoidalCategory.lift (𝟙 Ei)
      (toDeltaZero Ei ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ Lfib = 𝟙 Ei := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hsqL.fac_left U)
        ((incl.app U p, (toDeltaZero Ei).app U p) : (Ele ⊗ (Δ[0] : SSet.{u})).obj U)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hLfib1 : CartesianMonoidalCategory.lift (𝟙 Ei)
      (toDeltaZero Ei ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ Lfib = incl ≫ r := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      have hz : (toDeltaZero Ei).app U p = (toDeltaZero Ele).app U (incl.app U p) := by
        apply SSet.stdSimplex.ext; intro _; exact Fin.ext (by omega)
      change Lraw.app U (incl.app U p, (SSet.stdSimplex.δ (0 : Fin 2)).app U ((toDeltaZero Ei).app U p)) =
        Lraw.app U (incl.app U p, (SSet.stdSimplex.δ (0 : Fin 2)).app U ((toDeltaZero Ele).app U (incl.app U p)))
      rw [hz]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Extend `r : Ele ⟶ Ei` along the anodyne map `ηi : Ele ⟶ Fi` into the Kan complex `Ei`.
  let Fi : SSet.{u} := (stages i.1).1
  let ηi : Ele ⟶ Fi := (stages i.1).2.1
  have hηi_anod : SSet.anodyneExtensions ηi := (stages i.1).2.2.1
  have : HomotopicalAlgebra.Fibration (Limits.terminal.from Ei) :=
    (HomotopicalAlgebra.isFibrant_iff Ei).1 inferInstance
  have : HasLiftingProperty ηi (Limits.terminal.from Ei) :=
    hηi_anod (Limits.terminal.from Ei) ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hsqR : CommSq r ηi (Limits.terminal.from Ei) (Limits.terminal.from Fi) :=
    ⟨Limits.terminalIsTerminal.hom_ext _ _⟩
  let r' : Fi ⟶ Ei := hsqR.lift
  have hr'_fac : ηi ≫ r' = r := hsqR.fac_left
  -- Lift `Lle ≫ ηi` on `Ele ⊗ Δ[1]` and `(𝟙 Fi, r' ≫ incl ≫ ηi)` on `Fi ⊗ ∂Δ[1]`
  -- along the anodyne pushout-product `(ηi ◻ ∂Δ[1].ι)` against the Kan complex `Fi`.
  let sqPP := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
    ηi (SSet.boundary.{u} 1).ι
  have hPP_anod : SSet.anodyneExtensions sqPP.ι :=
    SSet.anodyneExtensions_pushoutObjObjι' sqPP hηi_anod
  -- Build the boundary map `bdMap : Fi ⊗ ∂Δ[1] ⟶ Fi` sending `0 ↦ 𝟙 Fi` and `1 ↦ r' ≫ incl ≫ ηi`.
  have hbd_const : ∀ {U : SimplexCategoryᵒᵖ} (σ : (SSet.boundary.{u} 1).obj U),
      (∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t = 0) ∨
      (∀ t, (SSet.stdSimplex.objEquiv σ.1).toOrderHom t = 1) := by
    intro U σ
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range σ.1).1 σ.2
    fin_cases j
    · right; intro t
      have hlt : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 < 2 :=
        ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2
      have hne : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 0 :=
        fun h ↦ hj ⟨t, Fin.ext h⟩
      dsimp only [SimplexCategory.len_mk] at hlt
      apply Fin.ext
      change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = 1
      omega
    · left; intro t
      have hlt : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 < 2 :=
        ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2
      have hne : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ 1 :=
        fun h ↦ hj ⟨t, Fin.ext h⟩
      dsimp only [SimplexCategory.len_mk] at hlt
      apply Fin.ext
      change ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 = 0
      omega
  let bdMap : Fi ⊗ (SSet.boundary.{u} 1 : SSet.{u}) ⟶ Fi :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        if (SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0 = 0 then p.1
        else (r' ≫ incl ≫ ηi).app U p.1
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        rcases hbd_const p.2 with h0 | h1
        · have hU : (SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0 = 0 := h0 0
          have hV : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.2.1)).toOrderHom 0 = 0 :=
            h0 (φ.unop.toOrderHom 0)
          change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.2.1)).toOrderHom 0 = 0
            then Fi.map φ p.1 else _) = Fi.map φ (if _ then p.1 else _)
          simp only [hU, hV, ↓reduceIte]
        · have hU : (SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0 ≠ 0 := by rw [h1 0]; decide
          have hV : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.2.1)).toOrderHom 0 ≠ 0 := by
            change (SSet.stdSimplex.objEquiv p.2.1).toOrderHom (φ.unop.toOrderHom 0) ≠ 0
            rw [h1 _]; decide
          change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.2.1)).toOrderHom 0 = 0
            then _ else (r' ≫ incl ≫ ηi).app V (Fi.map φ p.1)) =
            Fi.map φ (if _ then _ else (r' ≫ incl ≫ ηi).app U p.1)
          simp only [hU, hV, ↓reduceIte]
          exact ConcreteCategory.congr_hom ((r' ≫ incl ≫ ηi).naturality φ) p.1 }
  have hbd_compat : (Ele ◁ (SSet.boundary.{u} 1).ι) ≫ (Lle ≫ ηi) =
      (ηi ▷ (SSet.boundary.{u} 1 : SSet.{u})) ≫ bdMap := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    rcases hbd_const p.2 with h0 | h1
    · have hσ : p.2.1 = (SSet.stdSimplex.δ (1 : Fin 2)).app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        apply SSet.stdSimplex.ext; intro t; exact h0 t
      have hU0 : (SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0 = 0 := h0 0
      change ηi.app U (Lle.app U (p.1, p.2.1)) =
        if (SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0 = 0 then ηi.app U p.1 else _
      simp only [hU0, ↓reduceIte]
      rw [hσ]
      have hL0 := ConcreteCategory.congr_hom (NatTrans.congr_app hLle0 U) p.1
      exact congrArg (ηi.app U) hL0
    · have hσ : p.2.1 = (SSet.stdSimplex.δ (0 : Fin 2)).app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) := by
        apply SSet.stdSimplex.ext; intro t; exact h1 t
      have hU1 : (SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0 ≠ 0 := by rw [h1 0]; decide
      change ηi.app U (Lle.app U (p.1, p.2.1)) =
        if (SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0 = 0 then _ else (r' ≫ incl ≫ ηi).app U (ηi.app U p.1)
      simp only [hU1, ↓reduceIte]
      rw [hσ]
      have hL1 := ConcreteCategory.congr_hom (NatTrans.congr_app hLle1 U) p.1
      have hr' := ConcreteCategory.congr_hom (NatTrans.congr_app hr'_fac U) p.1
      change ηi.app U (Lle.app U (p.1, _)) = ηi.app U (incl.app U ((ηi ≫ r').app U p.1))
      rw [hr']; exact congrArg (ηi.app U) hL1
  let topPP : sqPP.pt ⟶ Fi := sqPP.isPushout.desc bdMap (Lle ≫ ηi) hbd_compat.symm
  have : HomotopicalAlgebra.Fibration (Limits.terminal.from Fi) :=
    (HomotopicalAlgebra.isFibrant_iff Fi).1 inferInstance
  have : HasLiftingProperty sqPP.ι (Limits.terminal.from Fi) :=
    hPP_anod (Limits.terminal.from Fi) ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hsqHF : CommSq topPP sqPP.ι (Limits.terminal.from Fi) (Limits.terminal.from (Fi ⊗ (Δ[1] : SSet.{u}))) :=
    ⟨Limits.terminalIsTerminal.hom_ext _ _⟩
  let HF : Fi ⊗ (Δ[1] : SSet.{u}) ⟶ Fi := hsqHF.lift
  have hHF_bd : (Fi ◁ (SSet.boundary.{u} 1).ι) ≫ HF = bdMap := by
    have h1 : sqPP.inl ≫ sqPP.ι = Fi ◁ (SSet.boundary.{u} 1).ι := sqPP.inl_ι
    rw [← h1, Category.assoc, hsqHF.fac_left]
    exact sqPP.isPushout.inl_desc _ _ _
  have hHF0 : CartesianMonoidalCategory.lift (𝟙 Fi)
      (toDeltaZero Fi ≫ SSet.stdSimplex.δ (1 : Fin 2)) ≫ HF = 𝟙 Fi := by
    let δ1bd : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun x ↦
          ⟨(SSet.stdSimplex.δ (1 : Fin 2)).app U x,
            (SSet.mem_boundary_iff_notMem_range _).2 ⟨1, fun ⟨t, ht⟩ ↦ by
              have hxt : (SSet.stdSimplex.objEquiv x).toOrderHom t = 0 := Fin.eq_zero _
              have h0 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (1 : Fin 2)).app U x)).toOrderHom t = 0 := by
                apply Fin.ext
                change (Fin.succAbove (1 : Fin 2) ((SSet.stdSimplex.objEquiv x).toOrderHom t)).1 = 0
                rw [hxt]; rfl
              exact absurd (h0.symm.trans ht) (by decide)⟩⟩
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
          apply SSet.stdSimplex.ext; intro _; rfl }
    have hfac : δ1bd ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (1 : Fin 2) := rfl
    have hlift : CartesianMonoidalCategory.lift (𝟙 Fi)
        (toDeltaZero Fi ≫ SSet.stdSimplex.δ (1 : Fin 2)) =
        CartesianMonoidalCategory.lift (𝟙 Fi) (toDeltaZero Fi ≫ δ1bd) ≫
          (Fi ◁ (SSet.boundary.{u} 1).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [← hfac]
    rw [hlift, Category.assoc, hHF_bd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if (0 : Fin 2) = 0 then x else (r' ≫ incl ≫ ηi).app U x) = x; rfl
  have hHF1 : CartesianMonoidalCategory.lift (𝟙 Fi)
      (toDeltaZero Fi ≫ SSet.stdSimplex.δ (0 : Fin 2)) ≫ HF = r' ≫ (incl ≫ ηi) := by
    let δ0bd : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun x ↦
          ⟨(SSet.stdSimplex.δ (0 : Fin 2)).app U x,
            (SSet.mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨t, ht⟩ ↦ by
              have hxt : (SSet.stdSimplex.objEquiv x).toOrderHom t = 0 := Fin.eq_zero _
              have h1 : (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.δ (0 : Fin 2)).app U x)).toOrderHom t = 1 := by
                apply Fin.ext
                change (Fin.succAbove (0 : Fin 2) ((SSet.stdSimplex.objEquiv x).toOrderHom t)).1 = 1
                rw [hxt]; rfl
              exact absurd (h1.symm.trans ht) (by decide)⟩⟩
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext
          apply SSet.stdSimplex.ext; intro _; rfl }
    have hfac : δ0bd ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (0 : Fin 2) := rfl
    have hlift : CartesianMonoidalCategory.lift (𝟙 Fi)
        (toDeltaZero Fi ≫ SSet.stdSimplex.δ (0 : Fin 2)) =
        CartesianMonoidalCategory.lift (𝟙 Fi) (toDeltaZero Fi ≫ δ0bd) ≫
          (Fi ◁ (SSet.boundary.{u} 1).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [← hfac]
    rw [hlift, Category.assoc, hHF_bd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if (1 : Fin 2) = 0 then x else (r' ≫ incl ≫ ηi).app U x) = (r' ≫ incl ≫ ηi).app U x
    rfl
  -- Therefore `incl ≫ ηi : Ei ⟶ Fi` is a bicategorical equivalence!
  have hf_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (incl ≫ ηi) :
        (⟨Ei, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Fi, inferInstance⟩) :=
    isBicategoricalEquivalence_of_kanComplex_homotopyEquiv
      (K := ⟨Ei, inferInstance⟩) (L := ⟨Fi, inferInstance⟩) (incl ≫ ηi) r'
      Lfib hLfib0 (by rw [hLfib1, ← hr'_fac, Category.assoc])
      HF hHF0 hHF1
  -- Finally identify `Ei ⟶ Ri` with `Ei --(incl ≫ ηi)--> Fi ≅ A i ≅ Ri`.
  let isoF_R : Fi ≅ Ri := (hA_iso i) ≪≫ (relSubFiberIso A hA_mono i).symm
  have hfib_eq : pullback.lift (pullback.fst q vtx ≫ η) (pullback.snd q vtx)
      (by rw [Category.assoc, hηq]; exact pullback.condition) =
      (incl ≫ ηi) ≫ isoF_R.hom := by
    apply pullback.hom_ext
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      simp only [pullback.lift_fst]
      apply Subtype.ext; apply Prod.ext
      · have hcond := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := q) (g := vtx)) U) p
        -- Both first coordinates equal `vtx` (constant `i`).
        change q.app U ((pullback.fst q vtx).app U p) = _
        change ((pullback.fst q vtx ≫ q).app U p) = _
        rw [hcond]
        have h1 : ((((incl ≫ ηi) ≫ isoF_R.hom) ≫ pullback.fst (relSubProj A) vtx).app U p).1.1 =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋n⦌ i) := by
          have hc := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := relSubProj A) (g := vtx)) U)
            (((incl ≫ ηi) ≫ isoF_R.hom).app U p)
          change (relSubProj A).app U ((pullback.fst (relSubProj A) vtx).app U (((incl ≫ ηi) ≫ isoF_R.hom).app U p)) = _
          change ((pullback.fst (relSubProj A) vtx ≫ relSubProj A).app U (((incl ≫ ηi) ≫ isoF_R.hom).app U p)) = _
          rw [hc]; apply SSet.stdSimplex.ext; intro _; rfl
        exact (by apply SSet.stdSimplex.ext; intro _; rfl : _ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋n⦌ i)).trans h1.symm
      · have hcomm := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hemb_comm i) U) (incl.app U p)
        have hR : ((((incl ≫ ηi) ≫ isoF_R.hom) ≫ pullback.fst (relSubProj A) vtx).app U p).1.2 =
            (emb i).app U (ηi.app U (incl.app U p)) := by
          have hfib_hom := ConcreteCategory.congr_hom
            (NatTrans.congr_app ((relSubFiberIso A hA_mono i).inv_hom_id) U)
            ((hA_iso i).hom.app U ((incl ≫ ηi).app U p))
          exact congrArg Subtype.val hfib_hom
        exact hcomm.trans hR.symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let isoF_RQ : (⟨Fi, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨Ri, inferInstance⟩ :=
    { hom := ObjectProperty.homMk isoF_R.hom
      inv := ObjectProperty.homMk isoF_R.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoF_R.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoF_R.inv_hom_id }
  have hiso_eq : IsBicategoricalEquivalence isoF_RQ.hom :=
    isBicategoricalEquivalence_of_iso isoF_RQ
  have hcomp_eq : ObjectProperty.homMk
      (pullback.lift (pullback.fst q vtx ≫ η) (pullback.snd q vtx)
        (by rw [Category.assoc, hηq]; exact pullback.condition)) =
      (ObjectProperty.homMk (incl ≫ ηi) : (⟨Ei, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Fi, inferInstance⟩) ≫
        isoF_RQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact hfib_eq
  dsimp only
  rw [hcomp_eq]
  exact IsBicategoricalEquivalence.comp hf_eq hiso_eq

end StrictSectionModel

section SimplexFaceGluing

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

/-- Any inner anodyne morphism `i : A ⟶ B` induces a bicategorical equivalence
`Fun(B, Q) ⟶ Fun(A, Q)` for every quasicategory `Q`. -/
private lemma innerAnodyne_internalHomPrecomp_isBicategoricalEquivalence
    {A B : SSet.{u}} {i : A ⟶ B} (hi : SSet.innerAnodyneExtensions i) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp i Q.obj) :
        internalHomQCat B Q.obj inferInstance ⟶
          internalHomQCat A Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  apply monoRLP_isBicategoricalEquivalence
  intro K L j hj
  have hj_mono : Mono j := (MorphismProperty.monomorphisms.iff j).1 hj
  have hbox : SSet.innerAnodyneExtensions (Arrow.mk i □ Arrow.mk j).hom :=
    innerAnodyneCartesianPushoutProduct i j hi hj_mono
  have hterm : SSet.InnerFibration (Limits.terminal.from Q.obj) := by
    refine ⟨fun {X Y} m hm ↦ ?_⟩
    cases hm with
    | @intro n k hk0 hkn =>
    constructor
    intro u _ _
    obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling hk0 hkn u
    exact ⟨⟨{
      l := l
      fac_left := hl.symm
      fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩
  have hlift : HasLiftingProperty (Arrow.mk i □ Arrow.mk j).hom (Limits.terminal.from Q.obj) :=
    hbox _ hterm.mem
  constructor
  intro u v sq
  -- Transpose `sq` to a lifting problem for `(Arrow.mk i □ Arrow.mk j).hom` against `Q.obj ⟶ ⊤`.
  let sqPP := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i j
  have hcompat : (A ◁ j) ≫ (MonoidalClosed.uncurry v) = (i ▷ K) ≫ (MonoidalClosed.uncurry u) := by
    apply MonoidalClosed.curry_injective
    rw [MonoidalClosed.curry_natural_left]
    have hw := sq.w
    change u ≫ internalHomPrecomp i Q.obj = j ≫ v at hw
    have h1 : MonoidalClosed.curry ((i ▷ K) ≫ MonoidalClosed.uncurry u) =
        u ≫ internalHomPrecomp i Q.obj := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, uncurry_comp_internalHomPrecomp]
    rw [h1, hw, MonoidalClosed.curry_uncurry]
  let top :=
    sqPP.isPushout.desc (MonoidalClosed.uncurry u) (MonoidalClosed.uncurry v) hcompat.symm
  have hsq : CommSq top (Arrow.mk i □ Arrow.mk j).hom (Limits.terminal.from Q.obj)
      (Limits.terminal.from (B ⊗ L)) :=
    ⟨Limits.terminalIsTerminal.hom_ext _ _⟩
  let lRaw : B ⊗ L ⟶ Q.obj := hsq.lift
  let l : L ⟶ (ihom B).obj Q.obj := MonoidalClosed.curry lRaw
  refine ⟨⟨{
    l := l
    fac_left := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have h1 : sqPP.inl ≫ (Arrow.mk i □ Arrow.mk j).hom = B ◁ j := sqPP.inl_ι
      rw [← h1, Category.assoc, hsq.fac_left]
      exact sqPP.isPushout.inl_desc _ _ _
    fac_right := by
      apply MonoidalClosed.uncurry_injective
      have h1 : MonoidalClosed.uncurry (l ≫ internalHomPrecomp i Q.obj) = (i ▷ L) ≫ lRaw := by
        rw [uncurry_comp_internalHomPrecomp, MonoidalClosed.uncurry_curry]
      change MonoidalClosed.uncurry (l ≫ internalHomPrecomp i Q.obj) = MonoidalClosed.uncurry v
      rw [h1]
      have h2 : sqPP.inr ≫ (Arrow.mk i □ Arrow.mk j).hom = i ▷ L := sqPP.inr_ι
      rw [← h2, Category.assoc, hsq.fac_left]
      exact sqPP.isPushout.inr_desc _ _ _ }⟩⟩

/-- The subcomplex of `Δ[n]` given by the union of the faces `δ_j(Δ[n-1])` for `j ∈ S`,
equivalently all simplices whose image misses at least one vertex `j ∈ S`. -/
private def faceUnionSubcomplex (n : ℕ) (S : Finset (Fin (n + 1))) :
    SSet.Subcomplex (Δ[n] : SSet.{u}) where
  obj U := { σ : (Δ[n] : SSet.{u}).obj U |
    ∃ j ∈ S, ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv σ).toOrderHom t ≠ j }
  map {U V} φ σ hσ := by
    rcases hσ with ⟨j, hjS, hmiss⟩
    exact ⟨j, hjS, fun t ↦ hmiss (φ.unop.toOrderHom t)⟩

/-- Any two subcomplexes `A, B ≤ X` form a pushout square `(A ⊓ B, A, B, A ⊔ B)` in `SSet`. -/
private lemma isPushout_subcomplex_sup {X : SSet.{u}} (A B : SSet.Subcomplex X) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) := by
  classical
  refine ⟨⟨rfl⟩, ⟨PushoutCocone.isColimitAux' _ fun s ↦ ?_⟩⟩
  let descApp : ∀ (U : SimplexCategoryᵒᵖ), ((A ⊔ B : SSet.Subcomplex X).obj U) → s.pt.obj U :=
    fun U x ↦
      if hx : x.1 ∈ A.obj U then s.inl.app U ⟨x.1, hx⟩
      else s.inr.app U ⟨x.1, x.2.resolve_left hx⟩
  let desc : (A ⊔ B : SSet.Subcomplex X).toSSet ⟶ s.pt :=
    { app := fun U ↦ TypeCat.ofHom (descApp U)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply Eq.symm
        change s.pt.map φ (descApp U x) = descApp V (((A ⊔ B : SSet.Subcomplex X).toSSet).map φ x)
        let x' : (A ⊔ B : SSet.Subcomplex X).obj V := ((A ⊔ B : SSet.Subcomplex X).toSSet).map φ x
        change s.pt.map φ (descApp U x) = descApp V x'
        dsimp only [descApp]
        by_cases hxA : x.1 ∈ A.obj U
        · have hxA' : x'.1 ∈ A.obj V := A.map φ hxA
          rw [dite_eq_left hxA, dite_eq_left hxA']
          exact (ConcreteCategory.congr_hom (s.inl.naturality φ) ⟨x.1, hxA⟩).symm
        · have hxB : x.1 ∈ B.obj U := x.2.resolve_left hxA
          have hxB' : x'.1 ∈ B.obj V := B.map φ hxB
          rw [dite_eq_right hxA]
          by_cases hxA' : x'.1 ∈ A.obj V
          · rw [dite_eq_left hxA']
            have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition V)
              ⟨x'.1, ⟨hxA', hxB'⟩⟩
            exact (ConcreteCategory.congr_hom (s.inr.naturality φ) ⟨x.1, hxB⟩).symm.trans hcond.symm
          · rw [dite_eq_right hxA']
            exact (ConcreteCategory.congr_hom (s.inr.naturality φ) ⟨x.1, hxB⟩).symm }
  refine ⟨desc, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change descApp U ⟨x.1, Or.inl x.2⟩ = s.inl.app U x
    dsimp only [descApp]; rw [dite_eq_left x.2]; rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change descApp U ⟨x.1, Or.inr x.2⟩ = s.inr.app U x
    dsimp only [descApp]
    by_cases hxA : x.1 ∈ A.obj U
    · rw [dite_eq_left hxA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition U) ⟨x.1, ⟨hxA, x.2⟩⟩
    · rw [dite_eq_right hxA]; rfl
  · intro m hm1 hm2
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change m.app U x = descApp U x
    dsimp only [descApp]
    by_cases hxA : x.1 ∈ A.obj U
    · rw [dite_eq_left hxA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 U) ⟨x.1, hxA⟩
    · rw [dite_eq_right hxA]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm2 U) ⟨x.1, x.2.resolve_left hxA⟩

/-- Precomposing `ihom` with the identity morphism is the identity. -/
private lemma internalHomPrecomp_id_local (X Q : SSet.{u}) :
    internalHomPrecomp (𝟙 X) Q = 𝟙 ((ihom X).obj Q) := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.id_comp (internalHomPrecomp (𝟙 X) Q), uncurry_comp_internalHomPrecomp]
  simp

/-- If `f : X ⟶ Y` is an isomorphism of simplicial sets, then `internalHomPrecomp f Q.obj` is a
bicategorical equivalence. -/
private lemma isBicategoricalEquivalence_internalHomPrecomp_of_isIso
    {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp f Q.obj) :
        internalHomQCat Y Q.obj inferInstance ⟶
          internalHomQCat X Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let eQ : internalHomQCat Y Q.obj inferInstance ≅ internalHomQCat X Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp f Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp (inv f) Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp f Q.obj ≫ internalHomPrecomp (inv f) Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, IsIso.inv_hom_id, internalHomPrecomp_id_local]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp (inv f) Q.obj ≫ internalHomPrecomp f Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp, IsIso.hom_inv_id, internalHomPrecomp_id_local] }
  exact isBicategoricalEquivalence_of_iso eQ

/-- Identifying the `j`-th face subcomplex `faceUnionSubcomplex (m + 1) {j}` with `Δ[m]`
via the face map `δ j : Δ[m] ⟶ Δ[m + 1]`. -/
private def faceUnionSingletonIso (m : ℕ) (j : Fin (m + 2)) :
    (Δ[m] : SSet.{u}) ≅ (faceUnionSubcomplex.{u} (m + 1) {j} : SSet.{u}) where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun τ ↦
        ⟨(SSet.stdSimplex.δ j).app U τ,
          ⟨j, Finset.mem_singleton_self j, fun t ↦ Fin.succAbove_ne j _⟩⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ j).naturality φ) τ }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun σ ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun t ↦
              let v := ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1
              ⟨if v < j.1 then v else v - 1, by
                have hne : (SSet.stdSimplex.objEquiv σ.1).toOrderHom t ≠ j := by
                  rcases σ.2 with ⟨j', hj', hmiss⟩
                  rw [Finset.mem_singleton] at hj'; subst hj'; exact hmiss t
                have hne' : v ≠ j.1 := fun h ↦ hne (Fin.ext h)
                have hlt := ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2
                dsimp only [SimplexCategory.len_mk] at hlt ⊢
                split_ifs <;> omega⟩,
            fun t₁ t₂ ht ↦ by
              have hmono := (SSet.stdSimplex.objEquiv σ.1).toOrderHom.monotone ht
              have hle : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t₁).1 ≤
                  ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t₂).1 := hmono
              have hne1 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t₁).1 ≠ j.1 := by
                rcases σ.2 with ⟨j', hj', hmiss⟩
                rw [Finset.mem_singleton] at hj'; subst hj'
                exact fun h ↦ hmiss t₁ (Fin.ext h)
              have hne2 : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t₂).1 ≠ j.1 := by
                rcases σ.2 with ⟨j', hj', hmiss⟩
                rw [Finset.mem_singleton] at hj'; subst hj'
                exact fun h ↦ hmiss t₂ (Fin.ext h)
              apply Fin.mk_le_mk.2
              dsimp only
              split_ifs <;> omega⟩)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        apply SSet.stdSimplex.ext; intro t
        apply Fin.ext; rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ
    apply SSet.stdSimplex.ext; intro t
    apply Fin.ext
    change (if (Fin.succAbove j ((SSet.stdSimplex.objEquiv τ).toOrderHom t)).1 < j.1
      then (Fin.succAbove j ((SSet.stdSimplex.objEquiv τ).toOrderHom t)).1
      else (Fin.succAbove j ((SSet.stdSimplex.objEquiv τ).toOrderHom t)).1 - 1) =
      ((SSet.stdSimplex.objEquiv τ).toOrderHom t).1
    by_cases hlt : ((SSet.stdSimplex.objEquiv τ).toOrderHom t).castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have h1 : ((SSet.stdSimplex.objEquiv τ).toOrderHom t).1 < j.1 := hlt
      simp only [Fin.val_castSucc]
      rw [ite_eq_left h1]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]
      have h1 : ¬ (((SSet.stdSimplex.objEquiv τ).toOrderHom t).1 + 1 < j.1) := by
        have h2 : j.1 ≤ ((SSet.stdSimplex.objEquiv τ).toOrderHom t).1 := le_of_not_gt hlt
        omega
      change (if ((SSet.stdSimplex.objEquiv τ).toOrderHom t).1 + 1 < j.1 then _ else
        ((SSet.stdSimplex.objEquiv τ).toOrderHom t).1 + 1 - 1) = _
      rw [ite_eq_right h1]; omega
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
    apply Subtype.ext; apply SSet.stdSimplex.ext; intro t
    have hne : ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1 ≠ j.1 := by
      rcases σ.2 with ⟨j', hj', hmiss⟩
      rw [Finset.mem_singleton] at hj'; subst hj'
      exact fun h ↦ hmiss t (Fin.ext h)
    let v := ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).1
    have hvlt : (if v < j.1 then v else v - 1) < m + 1 := by
      have h1 := ((SSet.stdSimplex.objEquiv σ.1).toOrderHom t).2
      dsimp only [SimplexCategory.len_mk] at h1
      split_ifs <;> omega
    apply Fin.ext
    change (Fin.succAbove j ⟨if v < j.1 then v else v - 1, hvlt⟩).1 = v
    by_cases hlt : v < j.1
    · have hc : (⟨if v < j.1 then v else v - 1, hvlt⟩ : Fin (m + 1)).castSucc < j := by
        change (if v < j.1 then v else v - 1) < j.1
        rw [ite_eq_left hlt]; exact hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hc]
      change (if v < j.1 then v else v - 1) = v
      rw [ite_eq_left hlt]
    · have hc : j ≤ (⟨if v < j.1 then v else v - 1, hvlt⟩ : Fin (m + 1)).castSucc := by
        change j.1 ≤ (if v < j.1 then v else v - 1)
        rw [ite_eq_right hlt]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hc]
      change (if v < j.1 then v else v - 1) + 1 = v
      rw [ite_eq_right hlt]; omega

private lemma faceUnionSingletonIso_hom_ι (m : ℕ) (j : Fin (m + 2)) :
    (faceUnionSingletonIso.{u} m j).hom ≫ (faceUnionSubcomplex.{u} (m + 1) {j}).ι =
      SSet.stdSimplex.δ j := rfl

private lemma faceUnionSingletonIso_inv_δ (m : ℕ) (j : Fin (m + 2))
    (U : SimplexCategoryᵒᵖ) (x : (faceUnionSubcomplex.{u} (m + 1) {j}).obj U) :
    (SSet.stdSimplex.δ j).app U ((faceUnionSingletonIso.{u} m j).inv.app U x) = x.1 := by
  have h : (faceUnionSingletonIso.{u} m j).inv ≫ SSet.stdSimplex.δ j =
      (faceUnionSubcomplex.{u} (m + 1) {j}).ι := by
    calc (faceUnionSingletonIso.{u} m j).inv ≫ SSet.stdSimplex.δ j
        = (faceUnionSingletonIso.{u} m j).inv ≫
            (faceUnionSingletonIso.{u} m j).hom ≫ (faceUnionSubcomplex.{u} (m + 1) {j}).ι := rfl
      _ = ((faceUnionSingletonIso.{u} m j).inv ≫ (faceUnionSingletonIso.{u} m j).hom) ≫
            (faceUnionSubcomplex.{u} (m + 1) {j}).ι := (Category.assoc _ _ _).symm
      _ = (faceUnionSubcomplex.{u} (m + 1) {j}).ι := by rw [Iso.inv_hom_id, Category.id_comp]
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h U) x
  simp only [NatTrans.comp_app, types_comp_apply] at h1
  exact h1

private lemma faceUnionSingletonIso_hom_val (m : ℕ) (j : Fin (m + 2))
    (U : SimplexCategoryᵒᵖ) (τ : (Δ[m] : SSet.{u}).obj U) :
    ((faceUnionSingletonIso.{u} m j).hom.app U τ).1 = (SSet.stdSimplex.δ j).app U τ :=
  rfl

private lemma mem_faceUnionInter_iff (m : ℕ) (j : Fin (m + 2))
    (S' : Finset (Fin (m + 2))) (hj : j ∉ S')
    {U : SimplexCategoryᵒᵖ} (τ : (Δ[m] : SSet.{u}).obj U) :
    τ ∈ (faceUnionSubcomplex.{u} m (Finset.univ.filter fun r ↦ j.succAbove r ∈ S')).obj U ↔
      (SSet.stdSimplex.δ j).app U τ ∈
        (faceUnionSubcomplex.{u} (m + 1) {j} ⊓ faceUnionSubcomplex.{u} (m + 1) S').obj U := by
  constructor
  · rintro ⟨r, hrS'', hmiss⟩
    have hrS' : j.succAbove r ∈ S' := (Finset.mem_filter.1 hrS'').2
    refine ⟨⟨j, Finset.mem_singleton_self j, fun t ↦ Fin.succAbove_ne j _⟩,
      ⟨j.succAbove r, hrS', fun t h ↦ ?_⟩⟩
    exact hmiss t (Fin.succAbove_right_injective h)
  · rintro ⟨_, j', hj'S', hmiss⟩
    have hj'ne : j' ≠ j := fun h ↦ hj (h ▸ hj'S')
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj'ne
    refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hj'S'⟩, fun t h ↦ ?_⟩
    exact hmiss t (congrArg j.succAbove h)

/-- Identifying the intersection of the `j`-th face with `faceUnionSubcomplex (m + 1) S'`
as a face union in `Δ[m]` along `δ j`. -/
private def faceUnionInterIso (m : ℕ) (j : Fin (m + 2))
    (S' : Finset (Fin (m + 2))) (hj : j ∉ S') :
    (faceUnionSubcomplex.{u} m (Finset.univ.filter fun r ↦ j.succAbove r ∈ S') : SSet.{u}) ≅
      ((faceUnionSubcomplex.{u} (m + 1) {j} ⊓ faceUnionSubcomplex.{u} (m + 1) S' :
        SSet.Subcomplex (Δ[m + 1] : SSet.{u})) : SSet.{u}) where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun τ ↦
        ⟨(SSet.stdSimplex.δ j).app U τ.1, (mem_faceUnionInter_iff m j S' hj τ.1).1 τ.2⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro τ; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ j).naturality φ) τ.1 }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun σ ↦
        ⟨(faceUnionSingletonIso.{u} m j).inv.app U ⟨σ.1, σ.2.1⟩,
          (mem_faceUnionInter_iff m j S' hj _).2 (by rw [faceUnionSingletonIso_inv_δ]; exact σ.2)⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext
        exact NatTrans.naturality_apply (faceUnionSingletonIso.{u} m j).inv φ ⟨σ.1, σ.2.1⟩ }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro τ
    apply Subtype.ext
    have h1 : (⟨(SSet.stdSimplex.δ j).app U τ.1,
        ((mem_faceUnionInter_iff m j S' hj τ.1).1 τ.2).1⟩ :
        (faceUnionSubcomplex.{u} (m + 1) {j}).obj U) =
        (faceUnionSingletonIso.{u} m j).hom.app U τ.1 :=
      Subtype.ext (faceUnionSingletonIso_hom_val m j U τ.1).symm
    change (faceUnionSingletonIso.{u} m j).inv.app U
      ⟨(SSet.stdSimplex.δ j).app U τ.1, ((mem_faceUnionInter_iff m j S' hj τ.1).1 τ.2).1⟩ = τ.1
    rw [h1]
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (faceUnionSingletonIso.{u} m j).hom_inv_id U) τ.1
    simpa only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] using h2
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
    apply Subtype.ext
    exact faceUnionSingletonIso_inv_δ m j U ⟨σ.1, σ.2.1⟩

private lemma faceUnionInterIso_hom_ι (m : ℕ) (j : Fin (m + 2))
    (S' : Finset (Fin (m + 2))) (hj : j ∉ S') :
    (faceUnionInterIso.{u} m j S' hj).hom ≫
      (faceUnionSubcomplex.{u} (m + 1) {j} ⊓ faceUnionSubcomplex.{u} (m + 1) S').ι =
      (faceUnionSubcomplex.{u} m (Finset.univ.filter fun r ↦ j.succAbove r ∈ S')).ι ≫
        SSet.stdSimplex.δ j := rfl

private def pullbackIsoOfEq {A B C : SSet.{u}} {f f' : A ⟶ B} (h : f = f') (g : C ⟶ B) :
    pullback f g ≅ pullback f' g where
  hom := pullback.lift (pullback.fst f g) (pullback.snd f g) (by rw [← h]; exact pullback.condition)
  inv := pullback.lift (pullback.fst f' g) (pullback.snd f' g) (by rw [h]; exact pullback.condition)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

set_option maxHeartbeats 800000 in
/-- **Simplex face gluing**: if `η : E₁ ⟶ E₂` is a map of left fibrations over `Δ[n]` that
induces a bicategorical equivalence on every vertex fiber, then for every `S : Finset (Fin (n + 1))`
and every quasicategory `Q`, pulling back `η` along `faceUnionSubcomplex n S ↪ Δ[n]` induces a
bicategorical equivalence on `Fun(-, Q)`. -/
private lemma fiberwise_leftFibration_faceUnion_internalHom_isBicategoricalEquivalence
    (n : ℕ) :
    ∀ (S : Finset (Fin (n + 1)))
      {E₁ E₂ : SSet.{u}} (q₁ : E₁ ⟶ (Δ[n] : SSet.{u})) (q₂ : E₂ ⟶ (Δ[n] : SSet.{u}))
      [LeftFibration q₁] [LeftFibration q₂]
      (η : E₁ ⟶ E₂) (hη : η ≫ q₂ = q₁)
      (_hfib : ∀ i : Fin (n + 1),
        let vtx := endpointVertex (Δ[n] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm i)
        have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
        have : LeftFibration (pullback.snd q₁ vtx) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₁ vtx).flip
        have : LeftFibration (pullback.snd q₂ vtx) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₂ vtx).flip
        have : SSet.KanComplex (pullback q₁ vtx) :=
          kanComplex_of_leftFibration (pullback.snd q₁ vtx)
        have : SSet.KanComplex (pullback q₂ vtx) :=
          kanComplex_of_leftFibration (pullback.snd q₂ vtx)
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift (pullback.fst q₁ vtx ≫ η) (pullback.snd q₁ vtx)
              (by rw [Category.assoc, hη]; exact pullback.condition)) :
            (⟨pullback q₁ vtx, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback q₂ vtx, inferInstance⟩))
      (Q : SSet.QCat.{u}),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.lift (pullback.fst (faceUnionSubcomplex.{u} n S).ι q₁)
              (pullback.snd (faceUnionSubcomplex.{u} n S).ι q₁ ≫ η)
              (by rw [Category.assoc, hη]; exact pullback.condition))
            Q.obj) :
          internalHomQCat (pullback (faceUnionSubcomplex.{u} n S).ι q₂) Q.obj inferInstance ⟶
            internalHomQCat (pullback (faceUnionSubcomplex.{u} n S).ι q₁) Q.obj inferInstance) := by
  induction n with
  | zero =>
    intro S E₁ E₂ q₁ q₂ _ _ η hη _ Q
    have : SSet.Quasicategory Q.obj := Q.property
    -- `faceUnionSubcomplex 0 S` is empty, so both pullbacks are empty and `η_S` is an iso.
    have hempty : ∀ (U : SimplexCategoryᵒᵖ), ((faceUnionSubcomplex.{u} 0 S).obj U) → False := by
      intro U ⟨σ, j, _, hmiss⟩
      exact hmiss 0 (by apply Fin.ext; have h1 := ((SSet.stdSimplex.objEquiv σ).toOrderHom 0).2; have h2 := j.2; dsimp only [SimplexCategory.len_mk] at h1; omega)
    let ηS := pullback.lift (pullback.fst (faceUnionSubcomplex.{u} 0 S).ι q₁)
      (pullback.snd (faceUnionSubcomplex.{u} 0 S).ι q₁ ≫ η)
      (by rw [Category.assoc, hη]; exact pullback.condition)
    have : IsIso ηS :=
      ⟨{ app := fun U ↦ TypeCat.ofHom fun p ↦ False.elim (hempty U ((pullback.fst _ q₂).app U p))
         naturality := fun U _ _ ↦ by
           apply ConcreteCategory.hom_ext; intro p
           exact False.elim (hempty U ((pullback.fst _ q₂).app U p)) },
       by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          exact False.elim (hempty U ((pullback.fst _ q₁).app U p)),
       by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          exact False.elim (hempty U ((pullback.fst _ q₂).app U p))⟩
    exact isBicategoricalEquivalence_internalHomPrecomp_of_isIso ηS Q
  | succ m ihn =>
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro E₁ E₂ q₁ q₂ _ _ η hη _ Q
      have : SSet.Quasicategory Q.obj := Q.property
      have hempty : ∀ (U : SimplexCategoryᵒᵖ), ((faceUnionSubcomplex.{u} (m + 1) ∅).obj U) → False := by
        intro U ⟨_, j, hj, _⟩; exact Finset.notMem_empty j hj
      let ηS := pullback.lift (pullback.fst (faceUnionSubcomplex.{u} (m + 1) ∅).ι q₁)
        (pullback.snd (faceUnionSubcomplex.{u} (m + 1) ∅).ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      have : IsIso ηS :=
        ⟨{ app := fun U ↦ TypeCat.ofHom fun p ↦ False.elim (hempty U ((pullback.fst _ q₂).app U p))
           naturality := fun U _ _ ↦ by
             apply ConcreteCategory.hom_ext; intro p
             exact False.elim (hempty U ((pullback.fst _ q₂).app U p)) },
         by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
            exact False.elim (hempty U ((pullback.fst _ q₁).app U p)),
         by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
            exact False.elim (hempty U ((pullback.fst _ q₂).app U p))⟩
      exact isBicategoricalEquivalence_internalHomPrecomp_of_isIso ηS Q
    | @insert j S' hj ihS =>
      intro E₁ E₂ q₁ q₂ _ _ η hη hfib Q
      have : SSet.Quasicategory Q.obj := Q.property
      let F : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := faceUnionSubcomplex (m + 1) {j}
      let U' : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := faceUnionSubcomplex (m + 1) S'
      let US : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := faceUnionSubcomplex (m + 1) (insert j S')
      let I : SSet.Subcomplex (Δ[m + 1] : SSet.{u}) := F ⊓ U'
      have hsup : F ⊔ U' = US := by
        ext U σ
        constructor
        · rintro (⟨j', hj', hmiss⟩ | ⟨j', hj', hmiss⟩)
          · rw [Finset.mem_singleton] at hj'; rw [hj'] at hmiss
            exact ⟨j, Finset.mem_insert_self j S', hmiss⟩
          · exact ⟨j', Finset.mem_insert_of_mem hj', hmiss⟩
        · rintro ⟨j', hj', hmiss⟩
          rcases Finset.mem_insert.1 hj' with hj'eq | hj''
          · rw [hj'eq] at hmiss
            exact Or.inl ⟨j, Finset.mem_singleton_self j, hmiss⟩
          · exact Or.inr ⟨j', hj'', hmiss⟩
      let isoSup : (F ⊔ U' : SSet.Subcomplex (Δ[m + 1] : SSet.{u})).toSSet ≅ (US : SSet.{u}) :=
        { hom :=
            { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x.1, hsup ▸ x.2⟩
              naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl }
          inv :=
            { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x.1, hsup.symm ▸ x.2⟩
              naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl }
          hom_inv_id := by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl
          inv_hom_id := by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl }
      have hpo_sup : IsPushout
          (SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))
          (SSet.Subcomplex.homOfLE (inf_le_right : I ≤ U'))
          (SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US))
          (SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U' ≤ US)) := by
        exact IsPushout.of_iso (isPushout_subcomplex_sup F U')
          (Iso.refl _) (Iso.refl _) (Iso.refl _) isoSup
          (by simp) (by simp)
          (by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl)
          (by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; rfl)
      -- Identify `F ≅ Δ[m]` via `δ j : Δ[m] ⟶ Δ[m + 1]`.
      let δj : (Δ[m] : SSet.{u}) ⟶ (Δ[m + 1] : SSet.{u}) := SSet.stdSimplex.δ j
      let isoF : (Δ[m] : SSet.{u}) ≅ (F : SSet.{u}) := faceUnionSingletonIso.{u} m j
      have hisoF_ι : isoF.hom ≫ F.ι = δj := faceUnionSingletonIso_hom_ι m j
      -- Pull back `q₁, q₂, η` along `δj : Δ[m] ⟶ Δ[m + 1]`.
      let E₁F := pullback δj q₁
      let E₂F := pullback δj q₂
      let q₁F : E₁F ⟶ (Δ[m] : SSet.{u}) := pullback.fst δj q₁
      let q₂F : E₂F ⟶ (Δ[m] : SSet.{u}) := pullback.fst δj q₂
      have : LeftFibration q₁F := leftFibration_of_isPullback (IsPullback.of_hasPullback δj q₁)
      have : LeftFibration q₂F := leftFibration_of_isPullback (IsPullback.of_hasPullback δj q₂)
      let ηF : E₁F ⟶ E₂F :=
        pullback.lift q₁F (pullback.snd δj q₁ ≫ η)
          (by rw [Category.assoc, hη]; exact pullback.condition)
      have hηF : ηF ≫ q₂F = q₁F := pullback.lift_fst _ _ _
      -- Check that `ηF` is a fiberwise equivalence over every vertex `r : Fin (m + 1)` of `Δ[m]`.
      have hfibF : ∀ r : Fin (m + 1),
          let vr := endpointVertex (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm r)
          have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
          have : LeftFibration (pullback.snd q₁F vr) :=
            leftFibration_of_isPullback (IsPullback.of_hasPullback q₁F vr).flip
          have : LeftFibration (pullback.snd q₂F vr) :=
            leftFibration_of_isPullback (IsPullback.of_hasPullback q₂F vr).flip
          have : SSet.KanComplex (pullback q₁F vr) :=
            kanComplex_of_leftFibration (pullback.snd q₁F vr)
          have : SSet.KanComplex (pullback q₂F vr) :=
            kanComplex_of_leftFibration (pullback.snd q₂F vr)
          IsBicategoricalEquivalence
            (ObjectProperty.homMk
              (pullback.lift (pullback.fst q₁F vr ≫ ηF) (pullback.snd q₁F vr)
                (by rw [Category.assoc, hηF]; exact pullback.condition)) :
              (⟨pullback q₁F vr, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback q₂F vr, inferInstance⟩) := by
        intro r
        have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
        let vr := endpointVertex (Δ[m] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm r)
        let vjr := endpointVertex (Δ[m + 1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm (j.succAbove r))
        have hvr : vr ≫ δj = vjr := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
          apply SSet.stdSimplex.ext; intro _; rfl
        have : LeftFibration (pullback.snd q₁F vr) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₁F vr).flip
        have : LeftFibration (pullback.snd q₂F vr) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₂F vr).flip
        have : LeftFibration (pullback.snd q₁ vjr) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₁ vjr).flip
        have : LeftFibration (pullback.snd q₂ vjr) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₂ vjr).flip
        have : SSet.KanComplex (pullback q₁F vr) := kanComplex_of_leftFibration (pullback.snd q₁F vr)
        have : SSet.KanComplex (pullback q₂F vr) := kanComplex_of_leftFibration (pullback.snd q₂F vr)
        have : SSet.KanComplex (pullback q₁ vjr) := kanComplex_of_leftFibration (pullback.snd q₁ vjr)
        have : SSet.KanComplex (pullback q₂ vjr) := kanComplex_of_leftFibration (pullback.snd q₂ vjr)
        let iso1 : pullback q₁F vr ≅ pullback q₁ vjr :=
          { hom := pullback.lift (pullback.fst q₁F vr ≫ pullback.snd δj q₁) (pullback.snd q₁F vr)
              (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
                Category.assoc, hvr])
            inv := pullback.lift
              (pullback.lift (pullback.snd q₁ vjr ≫ vr) (pullback.fst q₁ vjr)
                (by rw [Category.assoc, hvr, pullback.condition]))
              (pullback.snd q₁ vjr) (by simp [q₁F])
            hom_inv_id := by
              apply pullback.hom_ext
              · apply pullback.hom_ext
                · simp [q₁F, pullback.condition]
                · simp
              · simp
            inv_hom_id := by apply pullback.hom_ext <;> simp }
        let iso2 : pullback q₂F vr ≅ pullback q₂ vjr :=
          { hom := pullback.lift (pullback.fst q₂F vr ≫ pullback.snd δj q₂) (pullback.snd q₂F vr)
              (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
                Category.assoc, hvr])
            inv := pullback.lift
              (pullback.lift (pullback.snd q₂ vjr ≫ vr) (pullback.fst q₂ vjr)
                (by rw [Category.assoc, hvr, pullback.condition]))
              (pullback.snd q₂ vjr) (by simp [q₂F])
            hom_inv_id := by
              apply pullback.hom_ext
              · apply pullback.hom_ext
                · simp [q₂F, pullback.condition]
                · simp
              · simp
            inv_hom_id := by apply pullback.hom_ext <;> simp }
        have hcomm_fib :
            pullback.lift (pullback.fst q₁F vr ≫ ηF) (pullback.snd q₁F vr)
              (by rw [Category.assoc, hηF]; exact pullback.condition) ≫ iso2.hom =
            iso1.hom ≫ pullback.lift (pullback.fst q₁ vjr ≫ η) (pullback.snd q₁ vjr)
              (by rw [Category.assoc, hη]; exact pullback.condition) := by
          apply pullback.hom_ext <;> simp [iso1, iso2, ηF]
        let iso1Q : (⟨pullback q₁F vr, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨pullback q₁ vjr, inferInstance⟩ :=
          { hom := ObjectProperty.homMk iso1.hom
            inv := ObjectProperty.homMk iso1.inv
            hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso1.hom_inv_id
            inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso1.inv_hom_id }
        let iso2Q : (⟨pullback q₂F vr, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨pullback q₂ vjr, inferInstance⟩ :=
          { hom := ObjectProperty.homMk iso2.hom
            inv := ObjectProperty.homMk iso2.inv
            hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso2.hom_inv_id
            inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact iso2.inv_hom_id }
        have hfib_jr := hfib (j.succAbove r)
        dsimp only at hfib_jr ⊢
        have h12 : IsBicategoricalEquivalence
            ((ObjectProperty.homMk
              (pullback.lift (pullback.fst q₁F vr ≫ ηF) (pullback.snd q₁F vr)
                (by rw [Category.assoc, hηF]; exact pullback.condition)) :
              (⟨pullback q₁F vr, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback q₂F vr, inferInstance⟩) ≫
              iso2Q.hom) := by
          have heq : (ObjectProperty.homMk
              (pullback.lift (pullback.fst q₁F vr ≫ ηF) (pullback.snd q₁F vr)
                (by rw [Category.assoc, hηF]; exact pullback.condition)) :
              (⟨pullback q₁F vr, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback q₂F vr, inferInstance⟩) ≫
              iso2Q.hom =
            iso1Q.hom ≫ ObjectProperty.homMk
              (pullback.lift (pullback.fst q₁ vjr ≫ η) (pullback.snd q₁ vjr)
                (by rw [Category.assoc, hη]; exact pullback.condition)) := by
            apply ObjectProperty.hom_ext SSet.Quasicategory; exact hcomm_fib
          rw [heq]
          exact (isBicategoricalEquivalence_of_iso iso1Q).comp hfib_jr
        exact IsBicategoricalEquivalence.of_comp_right (isBicategoricalEquivalence_of_iso iso2Q) h12
      -- Now establish the three corner equivalences: `F`, `U'`, and `I`.
      -- Corner 1: `F` (via `isBicategoricalEquivalence_of_fiberwise_leftFibration_local` on `ηF`).
      have : SSet.Quasicategory (Δ[m] : SSet.{u}) := stdSimplex_quasicategory m
      have : SSet.Quasicategory E₁F := quasicategory_of_leftFibration q₁F
      have : SSet.Quasicategory E₂F := quasicategory_of_leftFibration q₂F
      have hηF_eq : IsBicategoricalEquivalence
          (ObjectProperty.homMk ηF :
            (⟨E₁F, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂F, inferInstance⟩) := by
        have : LeftFibration (ObjectProperty.homMk q₁F :
            (⟨E₁F, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Δ[m], inferInstance⟩).hom := ‹LeftFibration q₁F›
        have : LeftFibration (ObjectProperty.homMk q₂F :
            (⟨E₂F, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Δ[m], inferInstance⟩).hom := ‹LeftFibration q₂F›
        apply isBicategoricalEquivalence_of_fiberwise_leftFibration_local
          (E := ⟨E₁F, inferInstance⟩) (E' := ⟨E₂F, inferInstance⟩)
          (B := ⟨Δ[m], inferInstance⟩)
          (ObjectProperty.homMk q₁F) (ObjectProperty.homMk q₂F)
          (ObjectProperty.homMk ηF) hηF
        intro b
        have hb : b = SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.obj₀Equiv b) :=
          (SSet.stdSimplex.obj₀Equiv.symm_apply_apply b).symm
        rw [hb]
        exact hfibF (SSet.stdSimplex.obj₀Equiv b)
      have hF_hom_eq : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp ηF Q.obj) :
            internalHomQCat E₂F Q.obj inferInstance ⟶ internalHomQCat E₁F Q.obj inferInstance) :=
        internalHomPrecomp_isBicategoricalEquivalence hηF_eq Q
      -- Transport from `pullback δj q` to `pullback F.ι q` via `isoF`.
      let isoPB_F1 : pullback F.ι q₁ ≅ E₁F :=
        { hom := pullback.lift (pullback.fst F.ι q₁ ≫ isoF.inv) (pullback.snd F.ι q₁)
            (by rw [← hisoF_ι, Category.assoc, ← Category.assoc isoF.inv, isoF.inv_hom_id, Category.id_comp]; exact pullback.condition)
          inv := pullback.lift (pullback.fst δj q₁ ≫ isoF.hom) (pullback.snd δj q₁)
            (by rw [Category.assoc, hisoF_ι]; exact pullback.condition)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let isoPB_F2 : pullback F.ι q₂ ≅ E₂F :=
        { hom := pullback.lift (pullback.fst F.ι q₂ ≫ isoF.inv) (pullback.snd F.ι q₂)
            (by rw [← hisoF_ι, Category.assoc, ← Category.assoc isoF.inv, isoF.inv_hom_id, Category.id_comp]; exact pullback.condition)
          inv := pullback.lift (pullback.fst δj q₂ ≫ isoF.hom) (pullback.snd δj q₂)
            (by rw [Category.assoc, hisoF_ι]; exact pullback.condition)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let η_F := pullback.lift (pullback.fst F.ι q₁) (pullback.snd F.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      have hη_F_comm : η_F ≫ isoPB_F2.hom = isoPB_F1.hom ≫ ηF := by
        apply pullback.hom_ext <;> simp [η_F, ηF, isoPB_F1, isoPB_F2, q₁F]
      have hcornerF : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp η_F Q.obj) :
            internalHomQCat (pullback F.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback F.ι q₁) Q.obj inferInstance) := by
        have hcomp : (ObjectProperty.homMk (internalHomPrecomp isoPB_F2.hom Q.obj) :
              internalHomQCat E₂F Q.obj inferInstance ⟶ internalHomQCat (pullback F.ι q₂) Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp η_F Q.obj) :
              internalHomQCat (pullback F.ι q₂) Q.obj inferInstance ⟶
                internalHomQCat (pullback F.ι q₁) Q.obj inferInstance) =
            (ObjectProperty.homMk (internalHomPrecomp ηF Q.obj) :
              internalHomQCat E₂F Q.obj inferInstance ⟶ internalHomQCat E₁F Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp isoPB_F1.hom Q.obj) :
              internalHomQCat E₁F Q.obj inferInstance ⟶
                internalHomQCat (pullback F.ι q₁) Q.obj inferInstance) := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change internalHomPrecomp isoPB_F2.hom Q.obj ≫ internalHomPrecomp η_F Q.obj =
            internalHomPrecomp ηF Q.obj ≫ internalHomPrecomp isoPB_F1.hom Q.obj
          rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hη_F_comm]
        have : IsIso isoPB_F1.hom := Iso.isIso_hom isoPB_F1
        have : IsIso isoPB_F2.hom := Iso.isIso_hom isoPB_F2
        exact IsBicategoricalEquivalence.of_comp_left
          (isBicategoricalEquivalence_internalHomPrecomp_of_isIso isoPB_F2.hom Q)
          (hcomp ▸ hF_hom_eq.comp (isBicategoricalEquivalence_internalHomPrecomp_of_isIso isoPB_F1.hom Q))
      -- Corner 2: `U'` (directly from inner induction hypothesis `ihS`).
      let η_U' := pullback.lift (pullback.fst U'.ι q₁) (pullback.snd U'.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      have hcornerU' : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp η_U' Q.obj) :
            internalHomQCat (pullback U'.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback U'.ι q₁) Q.obj inferInstance) :=
        ihS q₁ q₂ η hη hfib Q
      -- Corner 3: `I = F ⊓ U'` (via outer induction hypothesis `ihn` on `S''`).
      let S'' : Finset (Fin (m + 1)) := Finset.univ.filter (fun r ↦ j.succAbove r ∈ S')
      let UI := faceUnionSubcomplex.{u} m S''
      let isoI : (UI : SSet.{u}) ≅ (I : SSet.{u}) := faceUnionInterIso.{u} m j S' hj
      have hisoI_ι : isoI.hom ≫ I.ι = UI.ι ≫ δj := faceUnionInterIso_hom_ι m j S' hj
      let isoPB_I1 : pullback I.ι q₁ ≅ pullback UI.ι q₁F :=
        { hom := pullback.lift (pullback.fst I.ι q₁ ≫ isoI.inv)
            (pullback.lift (pullback.fst I.ι q₁ ≫ isoI.inv ≫ UI.ι) (pullback.snd I.ι q₁)
              (by rw [Category.assoc, Category.assoc, ← hisoI_ι, ← Category.assoc isoI.inv, isoI.inv_hom_id, Category.id_comp]; exact pullback.condition))
            (by simp [q₁F])
          inv := pullback.lift (pullback.fst UI.ι q₁F ≫ isoI.hom)
            (pullback.snd UI.ι q₁F ≫ pullback.snd δj q₁)
            (by
              rw [Category.assoc, hisoI_ι, ← Category.assoc, pullback.condition,
                Category.assoc, Category.assoc]
              congr 1; exact pullback.condition)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext
              · simp [q₁F, pullback.condition]
              · simp }
      let isoPB_I2 : pullback I.ι q₂ ≅ pullback UI.ι q₂F :=
        { hom := pullback.lift (pullback.fst I.ι q₂ ≫ isoI.inv)
            (pullback.lift (pullback.fst I.ι q₂ ≫ isoI.inv ≫ UI.ι) (pullback.snd I.ι q₂)
              (by rw [Category.assoc, Category.assoc, ← hisoI_ι, ← Category.assoc isoI.inv, isoI.inv_hom_id, Category.id_comp]; exact pullback.condition))
            (by simp [q₂F])
          inv := pullback.lift (pullback.fst UI.ι q₂F ≫ isoI.hom)
            (pullback.snd UI.ι q₂F ≫ pullback.snd δj q₂)
            (by
              rw [Category.assoc, hisoI_ι, ← Category.assoc, pullback.condition,
                Category.assoc, Category.assoc]
              congr 1; exact pullback.condition)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext
              · simp [q₂F, pullback.condition]
              · simp }
      let η_I := pullback.lift (pullback.fst I.ι q₁) (pullback.snd I.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      let η_UI := pullback.lift (pullback.fst UI.ι q₁F) (pullback.snd UI.ι q₁F ≫ ηF)
        (by rw [Category.assoc, hηF]; exact pullback.condition)
      have hη_I_comm : η_I ≫ isoPB_I2.hom = isoPB_I1.hom ≫ η_UI := by
        apply pullback.hom_ext
        · simp [η_I, η_UI, isoPB_I1, isoPB_I2]
        · apply pullback.hom_ext <;> simp [η_I, η_UI, ηF, isoPB_I1, isoPB_I2, q₁F]
      have hUI_eq := ihn S'' q₁F q₂F ηF hηF hfibF Q
      have hcornerI : IsBicategoricalEquivalence
          (ObjectProperty.homMk (internalHomPrecomp η_I Q.obj) :
            internalHomQCat (pullback I.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback I.ι q₁) Q.obj inferInstance) := by
        have hcomp : (ObjectProperty.homMk (internalHomPrecomp isoPB_I2.hom Q.obj) :
              internalHomQCat (pullback UI.ι q₂F) Q.obj inferInstance ⟶
                internalHomQCat (pullback I.ι q₂) Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp η_I Q.obj) :
              internalHomQCat (pullback I.ι q₂) Q.obj inferInstance ⟶
                internalHomQCat (pullback I.ι q₁) Q.obj inferInstance) =
            (ObjectProperty.homMk (internalHomPrecomp η_UI Q.obj) :
              internalHomQCat (pullback UI.ι q₂F) Q.obj inferInstance ⟶
                internalHomQCat (pullback UI.ι q₁F) Q.obj inferInstance) ≫
            (ObjectProperty.homMk (internalHomPrecomp isoPB_I1.hom Q.obj) :
              internalHomQCat (pullback UI.ι q₁F) Q.obj inferInstance ⟶
                internalHomQCat (pullback I.ι q₁) Q.obj inferInstance) := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change internalHomPrecomp isoPB_I2.hom Q.obj ≫ internalHomPrecomp η_I Q.obj =
            internalHomPrecomp η_UI Q.obj ≫ internalHomPrecomp isoPB_I1.hom Q.obj
          rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hη_I_comm]
        have : IsIso isoPB_I1.hom := Iso.isIso_hom isoPB_I1
        have : IsIso isoPB_I2.hom := Iso.isIso_hom isoPB_I2
        exact IsBicategoricalEquivalence.of_comp_left
          (isBicategoricalEquivalence_internalHomPrecomp_of_isIso isoPB_I2.hom Q)
          (hcomp ▸ hUI_eq.comp (isBicategoricalEquivalence_internalHomPrecomp_of_isIso isoPB_I1.hom Q))
      -- Glue the three corners via `isPushout_pullback` + `isBicategoricalEquivalence_pullback_of_isofibrations`.
      have hpo1 := isPushout_pullback q₁ hpo_sup US.ι
      have hpo2 := isPushout_pullback q₂ hpo_sup US.ι
      -- Cleanly rewrite `pullback (homOfLE ... ≫ US.ι) q` to `pullback F.ι q`, `pullback U'.ι q`, `pullback I.ι q`.
      have hIF1 : SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F) ≫
          SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US) ≫ US.ι = I.ι := rfl
      have hFUS : SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US) ≫ US.ι = F.ι := rfl
      have hU'US : SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U' ≤ US) ≫ US.ι = U'.ι := rfl
      let iIF1 : pullback I.ι q₁ ⟶ pullback F.ι q₁ :=
        pullback.lift (pullback.fst I.ι q₁ ≫ SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))
          (pullback.snd I.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iIU1 : pullback I.ι q₁ ⟶ pullback U'.ι q₁ :=
        pullback.lift (pullback.fst I.ι q₁ ≫ SSet.Subcomplex.homOfLE (inf_le_right : I ≤ U'))
          (pullback.snd I.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iF1 : pullback F.ι q₁ ⟶ pullback US.ι q₁ :=
        pullback.lift (pullback.fst F.ι q₁ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US))
          (pullback.snd F.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iU1 : pullback U'.ι q₁ ⟶ pullback US.ι q₁ :=
        pullback.lift (pullback.fst U'.ι q₁ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U' ≤ US))
          (pullback.snd U'.ι q₁) (by rw [Category.assoc]; exact pullback.condition)
      let iIF2 : pullback I.ι q₂ ⟶ pullback F.ι q₂ :=
        pullback.lift (pullback.fst I.ι q₂ ≫ SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))
          (pullback.snd I.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      let iIU2 : pullback I.ι q₂ ⟶ pullback U'.ι q₂ :=
        pullback.lift (pullback.fst I.ι q₂ ≫ SSet.Subcomplex.homOfLE (inf_le_right : I ≤ U'))
          (pullback.snd I.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      let iF2 : pullback F.ι q₂ ⟶ pullback US.ι q₂ :=
        pullback.lift (pullback.fst F.ι q₂ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : F ≤ US))
          (pullback.snd F.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      let iU2 : pullback U'.ι q₂ ⟶ pullback US.ι q₂ :=
        pullback.lift (pullback.fst U'.ι q₂ ≫ SSet.Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U' ≤ US))
          (pullback.snd U'.ι q₂) (by rw [Category.assoc]; exact pullback.condition)
      have hpo1' : IsPushout iIF1 iIU1 iF1 iU1 := by
        refine IsPushout.of_iso hpo1
          (pullbackIsoOfEq hIF1 q₁) (pullbackIsoOfEq hFUS q₁) (pullbackIsoOfEq hU'US q₁) (Iso.refl _)
          ?_ ?_ ?_ ?_ <;> (apply pullback.hom_ext <;> simp [pullbackIsoOfEq, iIF1, iIU1, iF1, iU1])
      have hpo2' : IsPushout iIF2 iIU2 iF2 iU2 := by
        refine IsPushout.of_iso hpo2
          (pullbackIsoOfEq hIF1 q₂) (pullbackIsoOfEq hFUS q₂) (pullbackIsoOfEq hU'US q₂) (Iso.refl _)
          ?_ ?_ ?_ ?_ <;> (apply pullback.hom_ext <;> simp [pullbackIsoOfEq, iIF2, iIU2, iF2, iU2])
      have hpb1 : IsPullback
          (internalHomPrecomp iU1 Q.obj) (internalHomPrecomp iF1 Q.obj)
          (internalHomPrecomp iIU1 Q.obj) (internalHomPrecomp iIF1 Q.obj) := by
        have hm := hpo1'.op.map (MonoidalClosed.internalHom.flip.obj Q.obj)
        simpa [internalHomPrecomp, MonoidalClosed.internalHom, Functor.flip] using hm
      have hpb2 : IsPullback
          (internalHomPrecomp iU2 Q.obj) (internalHomPrecomp iF2 Q.obj)
          (internalHomPrecomp iIU2 Q.obj) (internalHomPrecomp iIF2 Q.obj) := by
        have hm := hpo2'.op.map (MonoidalClosed.internalHom.flip.obj Q.obj)
        simpa [internalHomPrecomp, MonoidalClosed.internalHom, Functor.flip] using hm
      have hiIF1_mono : Mono iIF1 := by
        have : Mono (SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F)) := inferInstance
        refine ⟨fun {Z} f g hfg ↦ ?_⟩
        apply pullback.hom_ext
        · have h1 := congrArg (· ≫ pullback.fst F.ι q₁) hfg
          simp only [Category.assoc, iIF1, pullback.lift_fst] at h1
          exact (cancel_mono (SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))).1 h1
        · have h2 := congrArg (· ≫ pullback.snd F.ι q₁) hfg
          simpa only [Category.assoc, iIF1, pullback.lift_snd] using h2
      have hiIF2_mono : Mono iIF2 := by
        have : Mono (SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F)) := inferInstance
        refine ⟨fun {Z} f g hfg ↦ ?_⟩
        apply pullback.hom_ext
        · have h1 := congrArg (· ≫ pullback.fst F.ι q₂) hfg
          simp only [Category.assoc, iIF2, pullback.lift_fst] at h1
          exact (cancel_mono (SSet.Subcomplex.homOfLE (inf_le_left : I ≤ F))).1 h1
        · have h2 := congrArg (· ≫ pullback.snd F.ι q₂) hfg
          simpa only [Category.assoc, iIF2, pullback.lift_snd] using h2
      have hq1_iso : QCatIsofibration (internalHomPrecomp iIF1 Q.obj) :=
        qcatIsofibration_functorQCatRestriction iIF1 Q
      have hq2_iso : QCatIsofibration (internalHomPrecomp iIF2 Q.obj) :=
        qcatIsofibration_functorQCatRestriction iIF2 Q
      have hAg : internalHomPrecomp η_U' Q.obj ≫ internalHomPrecomp iIU1 Q.obj =
          internalHomPrecomp iIU2 Q.obj ≫ internalHomPrecomp η_I Q.obj := by
        rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
        congr 1; apply pullback.hom_ext <;> simp [η_U', η_I, iIU1, iIU2]
      have hBq : internalHomPrecomp η_F Q.obj ≫ internalHomPrecomp iIF1 Q.obj =
          internalHomPrecomp iIF2 Q.obj ≫ internalHomPrecomp η_I Q.obj := by
        rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
        congr 1; apply pullback.hom_ext <;> simp [η_F, η_I, iIF1, iIF2]
      have hglue := isBicategoricalEquivalence_pullback_of_isofibrations
        hpb2 hpb1 hq2_iso hq1_iso
        (internalHomPrecomp η_U' Q.obj) (internalHomPrecomp η_F Q.obj) (internalHomPrecomp η_I Q.obj)
        hAg hBq hcornerU' hcornerF hcornerI
      let η_US := pullback.lift (pullback.fst US.ι q₁) (pullback.snd US.ι q₁ ≫ η)
        (by rw [Category.assoc, hη]; exact pullback.condition)
      have hlift_eq : hpb1.lift
          (internalHomPrecomp iU2 Q.obj ≫ internalHomPrecomp η_U' Q.obj)
          (internalHomPrecomp iF2 Q.obj ≫ internalHomPrecomp η_F Q.obj)
          (by rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, hpb2.w, Category.assoc]) =
          internalHomPrecomp η_US Q.obj := by
        apply hpb1.hom_ext
        · rw [hpb1.lift_fst, internalHomPrecomp_comp, internalHomPrecomp_comp]
          congr 1; apply pullback.hom_ext <;> simp [iU1, iU2, η_U', η_US]
        · rw [hpb1.lift_snd, internalHomPrecomp_comp, internalHomPrecomp_comp]
          congr 1; apply pullback.hom_ext <;> simp [iF1, iF2, η_F, η_US]
      dsimp only at hglue
      have hhom_eq : (ObjectProperty.homMk (internalHomPrecomp η_US Q.obj) :
            internalHomQCat (pullback US.ι q₂) Q.obj inferInstance ⟶
              internalHomQCat (pullback US.ι q₁) Q.obj inferInstance) =
          ObjectProperty.homMk (hpb1.lift
            (internalHomPrecomp iU2 Q.obj ≫ internalHomPrecomp η_U' Q.obj)
            (internalHomPrecomp iF2 Q.obj ≫ internalHomPrecomp η_F Q.obj)
            (by rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, hpb2.w, Category.assoc])) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory; exact hlift_eq.symm
      change IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecomp η_US Q.obj) :
          internalHomQCat (pullback US.ι q₂) Q.obj inferInstance ⟶
            internalHomQCat (pullback US.ι q₁) Q.obj inferInstance)
      rw [hhom_eq]
      exact hglue

/-- Pulling back any inner horn `Λ[n, k] ↪ Δ[n]` along any `LeftFibration q : E ⟶ Δ[n]` induces a
bicategorical equivalence `Fun(E, Q) ⟶ Fun(pullback Λ[n, k].ι q, Q)`. -/
private lemma simplex_horn_pullback_leftFibration_isBicategoricalEquivalence
    (n : ℕ) (k : Fin (n + 1)) (hk0 : 0 < k) (hkn : k < Fin.last n)
    {E : SSet.{u}} (q : E ⟶ (Δ[n] : SSet.{u})) [LeftFibration q] (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn n k).ι q) Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn n k).ι q) Q.obj inferInstance) := by
  have : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨X, A, hA_mono, hA_kan, η, hηq, hfib⟩ := exists_relSub_fiberwiseEquiv_of_leftFibration q
  let R : SSet.{u} := (relSub A : SSet.{u})
  let qR : R ⟶ (Δ[n] : SSet.{u}) := relSubProj A
  have : LeftFibration qR := relSubProj_leftFibration A hA_mono hA_kan
  have : SSet.Quasicategory (Δ[n] : SSet.{u}) := stdSimplex_quasicategory n
  have : SSet.Quasicategory E := quasicategory_of_leftFibration q
  have : SSet.Quasicategory R := quasicategory_of_leftFibration qR
  -- Step 1: `η : E ⟶ R` is a bicategorical equivalence, so `Fun(R, Q) ⟶ Fun(E, Q)` is one.
  have hη_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk η : (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨R, inferInstance⟩) := by
    have : LeftFibration (ObjectProperty.homMk q :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Δ[n], inferInstance⟩).hom := ‹LeftFibration q›
    have : LeftFibration (ObjectProperty.homMk qR :
        (⟨R, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Δ[n], inferInstance⟩).hom := ‹LeftFibration qR›
    apply isBicategoricalEquivalence_of_fiberwise_leftFibration_local
      (E := ⟨E, inferInstance⟩) (E' := ⟨R, inferInstance⟩)
      (B := ⟨Δ[n], inferInstance⟩)
      (ObjectProperty.homMk q) (ObjectProperty.homMk qR)
      (ObjectProperty.homMk η) hηq
    intro b
    have hb : b = SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.obj₀Equiv b) :=
      (SSet.stdSimplex.obj₀Equiv.symm_apply_apply b).symm
    rw [hb]
    exact hfib (SSet.stdSimplex.obj₀Equiv b)
  have htop : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp η Q.obj) :
        internalHomQCat R Q.obj inferInstance ⟶ internalHomQCat E Q.obj inferInstance) :=
    internalHomPrecomp_isBicategoricalEquivalence hη_eq Q
  -- Step 2: `pullback Λ[n, k].ι qR ⟶ R` is inner anodyne (isomorphic to `(relSubHorn A k).ι`),
  -- so `Fun(R, Q) ⟶ Fun(pullback Λ[n, k].ι qR, Q)` is a bicategorical equivalence.
  let inclRΛ : (relSubHorn.{u} A k : SSet.{u}) ⟶ R :=
    SSet.Subcomplex.homOfLE (show relSubHorn.{u} A k ≤ relSub A from fun _ _ hp ↦ hp.1)
  let isoRΛ : pullback (SSet.horn n k).ι qR ≅ (relSubHorn A k : SSet.{u}) :=
    { hom :=
        { app := fun U ↦ TypeCat.ofHom fun p ↦
            ⟨((pullback.snd (SSet.horn n k).ι qR).app U p).1,
              ⟨((pullback.snd (SSet.horn n k).ι qR).app U p).2, by
                have hcond := ConcreteCategory.congr_hom
                  (NatTrans.congr_app (pullback.condition (f := (SSet.horn n k).ι) (g := qR)) U) p
                change ((pullback.snd (SSet.horn n k).ι qR ≫ qR).app U p) ∈ (SSet.horn n k).obj U
                rw [← hcond]
                exact ((pullback.fst (SSet.horn n k).ι qR).app U p).2⟩⟩
          naturality := fun U V φ ↦ by
            apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
            change (((pullback.snd (SSet.horn n k).ι qR).app V
              ((pullback (SSet.horn n k).ι qR).map φ p))).1 = _
            exact congrArg Subtype.val (ConcreteCategory.congr_hom ((pullback.snd (SSet.horn n k).ι qR).naturality φ) p) }
      inv := pullback.lift
        { app := fun U ↦ TypeCat.ofHom fun x ↦ ⟨x.1.1, x.2.2⟩
          naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
        inclRΛ
        (by apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl)
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          apply Subtype.ext
          exact (ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := (SSet.horn n k).ι) (g := qR)) U) p).symm
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          rfl
      inv_hom_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext
        change ((pullback.lift _ inclRΛ _ ≫ pullback.snd (SSet.horn n k).ι qR).app U x).1 = x.1
        rw [pullback.lift_snd]; rfl }
  have hRΛ_fac : isoRΛ.inv ≫ pullback.snd (SSet.horn n k).ι qR = inclRΛ :=
    pullback.lift_snd _ _ _
  have hRΛ_anod : SSet.innerAnodyneExtensions (pullback.snd (SSet.horn n k).ι qR) := by
    have h1 : SSet.innerAnodyneExtensions inclRΛ :=
      relSub_horn_mem_innerAnodyneExtensions k hk0 hkn A
    have h2 : pullback.snd (SSet.horn n k).ι qR = isoRΛ.hom ≫ inclRΛ := by
      rw [← hRΛ_fac, ← Category.assoc, isoRΛ.hom_inv_id, Category.id_comp]
    rw [h2]
    have : IsIso isoRΛ.hom := Iso.isIso_hom isoRΛ
    exact SSet.innerAnodyneExtensions.comp_mem _ _ (SSet.innerAnodyneExtensions.of_isIso isoRΛ.hom) h1
  have hright : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn n k).ι qR) Q.obj) :
        internalHomQCat R Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn n k).ι qR) Q.obj inferInstance) :=
    innerAnodyne_internalHomPrecomp_isBicategoricalEquivalence hRΛ_anod Q
  -- Step 3: `Λ[n, k] = faceUnionSubcomplex n (Finset.univ.erase k)`, so `η_Λ` induces a
  -- bicategorical equivalence on `Fun(-, Q)` by `SimplexFaceGluing`.
  have hhorn_eq : SSet.horn.{u} n k = faceUnionSubcomplex.{u} n (Finset.univ.erase k) := by
    ext U σ
    rw [SSet.mem_horn_iff_notMem_range]
    constructor
    · rintro ⟨j, hjk, hnot⟩
      exact ⟨j, Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩, fun t ht ↦ hnot ⟨t, ht⟩⟩
    · rintro ⟨j, hj, hmiss⟩
      exact ⟨j, (Finset.mem_erase.1 hj).1, fun ⟨t, ht⟩ ↦ hmiss t ht⟩
  let ηΛ := pullback.lift (pullback.fst (SSet.horn n k).ι q) (pullback.snd (SSet.horn n k).ι q ≫ η)
    (by rw [Category.assoc, hηq]; exact pullback.condition)
  have hbot : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp ηΛ Q.obj) :
        internalHomQCat (pullback (SSet.horn n k).ι qR) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn n k).ι q) Q.obj inferInstance) := by
    have hS := fiberwise_leftFibration_faceUnion_internalHom_isBicategoricalEquivalence
      n (Finset.univ.erase k) q qR η hηq hfib Q
    rw [← hhorn_eq] at hS
    exact hS
  -- Step 4: Conclude by 2-of-3 on the commutative square of functor quasicategories.
  have hsq :
      (ObjectProperty.homMk (internalHomPrecomp η Q.obj) :
        internalHomQCat R Q.obj inferInstance ⟶ internalHomQCat E Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn n k).ι q) Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn n k).ι q) Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd (SSet.horn n k).ι qR) Q.obj) :
        internalHomQCat R Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn n k).ι qR) Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp ηΛ Q.obj) :
        internalHomQCat (pullback (SSet.horn n k).ι qR) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn n k).ι q) Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp η Q.obj ≫ internalHomPrecomp (pullback.snd (SSet.horn n k).ι q) Q.obj =
      internalHomPrecomp (pullback.snd (SSet.horn n k).ι qR) Q.obj ≫ internalHomPrecomp ηΛ Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
    congr 1; exact (pullback.lift_snd _ _ _).symm
  exact IsBicategoricalEquivalence.of_comp_left htop (hsq ▸ hright.comp hbot)

/-- **Unconditional dependent-product inner fibration theorem (Cisinski 4.1.16)**:
for any `LeftFibration p : E ⟶ B` and any quasicategory `Q`, the dependent product projection
`pStarProdProj p Q.obj : pStarProd p Q.obj ⟶ B` is an inner fibration. -/
theorem pStarProdProj_innerFibration
    {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] (Q : SSet.QCat.{u}) :
    SSet.InnerFibration (pStarProdProj p Q.obj) :=
  pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence p Q
    (fun n k hk0 hkn _ q _ ↦
      simplex_horn_pullback_leftFibration_isBicategoricalEquivalence n k hk0 hkn q Q)

/-- **Unconditional inner-anodyne base change along left fibrations**:
pulling back any inner anodyne morphism `i : A ⟶ B` along any `LeftFibration p : E ⟶ B`
induces a bicategorical equivalence `Fun(E, Q) ⟶ Fun(pullback i p, Q)` for every
quasicategory `Q`. -/
theorem innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence
    {E B A : SSet.{u}} (p : E ⟶ B) [LeftFibration p] {i : A ⟶ B}
    (hi : SSet.innerAnodyneExtensions i) (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp (pullback.snd i p) Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶
          internalHomQCat (pullback i p) Q.obj inferInstance) :=
  innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence_of_innerFibration p hi Q
    (pStarProdProj_innerFibration p Q)

end SimplexFaceGluing

section LeftFibrationPullbackLocalization

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

private lemma edgeIsEquivalence_map_comp_of_mk'
    {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (e : X _⦋1⦌)
    (h : EdgeIsEquivalence ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g)) :
    EdgeIsEquivalence ((SSet.Edge.mk' e).map (f ≫ g)) := by
  have h0 : (f ≫ g).app (op ⦋0⦌) (SimplicialObject.δ X 1 e) =
      g.app (op ⦋0⦌) (SimplicialObject.δ Y 1 (f.app (op ⦋1⦌) e)) :=
    congrArg (g.app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 1).op) e)
  have h1 : (f ≫ g).app (op ⦋0⦌) (SimplicialObject.δ X 0 e) =
      g.app (op ⦋0⦌) (SimplicialObject.δ Y 0 (f.app (op ⦋1⦌) e)) :=
    congrArg (g.app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 0).op) e)
  have heq : SSet.Edge.castEndpoints h0 h1 ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g) =
      (SSet.Edge.mk' e).map (f ≫ g) := by
    apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
  rw [← heq]
  exact EdgeIsEquivalence.castEndpoints h h0 h1

/-- Pullback pasting isomorphism for `R.equivalenceForcingMap = R.toEquivalenceForcingPresentation ≫ R.toEquivalenceForcingQCat`. -/
private def pullbackEquivalenceForcingPasteIso
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E : SSet.{max u v}} (p : E ⟶ R.equivalenceForcingQCat.obj) :
    pullback R.equivalenceForcingMap p ≅
      pullback R.toEquivalenceForcingPresentation (pullback.fst R.toEquivalenceForcingQCat p) :=
  let p_pres := pullback.fst R.toEquivalenceForcingQCat p
  let pull_pres := pullback.snd R.toEquivalenceForcingQCat p
  let p_C' := pullback.fst R.toEquivalenceForcingPresentation p_pres
  let pull_C' := pullback.snd R.toEquivalenceForcingPresentation p_pres
  { hom := pullback.lift (pullback.fst R.equivalenceForcingMap p)
      (pullback.lift (pullback.fst R.equivalenceForcingMap p ≫ R.toEquivalenceForcingPresentation)
        (pullback.snd R.equivalenceForcingMap p)
        (by rw [Category.assoc]; exact pullback.condition))
      (by simp)
    inv := pullback.lift p_C' (pull_C' ≫ pull_pres)
      (by
        change p_C' ≫ R.toEquivalenceForcingPresentation ≫ R.toEquivalenceForcingQCat =
          (pull_C' ≫ pull_pres) ≫ p
        rw [Category.assoc, ← pullback.condition, ← Category.assoc,
          pullback.condition, Category.assoc])
    hom_inv_id := by
      apply pullback.hom_ext
      · simp [p_C', p_pres]
      · simp [pull_C', pull_pres, p_pres]
    inv_hom_id := by
      apply pullback.hom_ext
      · simp [p_C', p_pres]
      · apply pullback.hom_ext
        · simp [p_C', pull_C', p_pres, pullback.condition]
        · simp [pull_C', pull_pres, p_pres] }

private lemma pullbackEquivalenceForcingPasteIso_hom_fst
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E : SSet.{max u v}} (p : E ⟶ R.equivalenceForcingQCat.obj) :
    (pullbackEquivalenceForcingPasteIso R p).hom ≫
      pullback.fst R.toEquivalenceForcingPresentation (pullback.fst R.toEquivalenceForcingQCat p) =
      pullback.fst R.equivalenceForcingMap p :=
  pullback.lift_fst _ _ _

private lemma pullbackEquivalenceForcingPasteIso_hom_snd
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E : SSet.{max u v}} (p : E ⟶ R.equivalenceForcingQCat.obj) :
    (pullbackEquivalenceForcingPasteIso R p).hom ≫
      pullback.snd R.toEquivalenceForcingPresentation (pullback.fst R.toEquivalenceForcingQCat p) ≫
      pullback.snd R.toEquivalenceForcingQCat p =
      pullback.snd R.equivalenceForcingMap p := by
  simp [pullbackEquivalenceForcingPasteIso]

/-- An isomorphism of simplicial sets respecting edge markings induces an isomorphism on
`relativeInternalHom`. -/
private def relativeInternalHomIsoOfIso
    {X Y : SSet.{u}} (e : X ≅ Y) (WX : EdgeMarking X) (WY : EdgeMarking Y) (Q : SSet.{u})
    (hhom : ∀ (x : X _⦋1⦌), WX.marked x → WY.marked (e.hom.app (op ⦋1⦌) x))
    (hinv : ∀ (y : Y _⦋1⦌), WY.marked y → WX.marked (e.inv.app (op ⦋1⦌) y)) :
    (relativeInternalHom WY Q : SSet.{u}) ≅ (relativeInternalHom WX Q : SSet.{u}) where
  hom := SSet.Subcomplex.lift
    ((relativeInternalHom WY Q).ι ≫ internalHomPrecomp e.hom Q) (by
      rintro U _ ⟨s, rfl⟩ i
      change InvertsMarkedEdges WX (internalHomVertexMap _ Q
        (((ihom _).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          ((internalHomPrecomp e.hom Q).app U s.val)))
      rw [← NatTrans.naturality_apply (internalHomPrecomp e.hom Q)]
      intro x hx
      have hs := s.property i (e.hom.app (op ⦋1⦌) x) (hhom x hx)
      rw [internalHomVertexMap_precomp e.hom _]
      exact edgeIsEquivalence_map_comp_of_mk' e.hom _ x hs)
  inv := SSet.Subcomplex.lift
    ((relativeInternalHom WX Q).ι ≫ internalHomPrecomp e.inv Q) (by
      rintro U _ ⟨s, rfl⟩ i
      change InvertsMarkedEdges WY (internalHomVertexMap _ Q
        (((ihom _).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
          ((internalHomPrecomp e.inv Q).app U s.val)))
      rw [← NatTrans.naturality_apply (internalHomPrecomp e.inv Q)]
      intro y hy
      have hs := s.property i (e.inv.app (op ⦋1⦌) y) (hinv y hy)
      rw [internalHomVertexMap_precomp e.inv _]
      exact edgeIsEquivalence_map_comp_of_mk' e.inv _ y hs)
  hom_inv_id := by
    apply (cancel_mono (relativeInternalHom WY Q).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
      Category.assoc, internalHomPrecomp_comp, e.inv_hom_id, internalHomPrecomp_id_local,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (relativeInternalHom WX Q).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
      Category.assoc, internalHomPrecomp_comp, e.hom_inv_id, internalHomPrecomp_id_local,
      Category.comp_id, Category.id_comp]

private lemma relativeInternalHomIsoOfIso_hom_ι
    {X Y : SSet.{u}} (e : X ≅ Y) (WX : EdgeMarking X) (WY : EdgeMarking Y) (Q : SSet.{u})
    (hhom : ∀ (x : X _⦋1⦌), WX.marked x → WY.marked (e.hom.app (op ⦋1⦌) x))
    (hinv : ∀ (y : Y _⦋1⦌), WY.marked y → WX.marked (e.inv.app (op ⦋1⦌) y)) :
    (relativeInternalHomIsoOfIso e WX WY Q hhom hinv).hom ≫ (relativeInternalHom WX Q).ι =
      (relativeInternalHom WY Q).ι ≫ internalHomPrecomp e.hom Q :=
  by dsimp only [relativeInternalHomIsoOfIso]; exact SSet.Subcomplex.lift_ι _ _

private lemma leftFibration_pullback_invertsMarkedEdges
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E : SSet.{max u v}} (p : E ⟶ R.equivalenceForcingQCat.obj) [LeftFibration p] :
    InvertsMarkedEdges
      (pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R))
      (pullback.snd R.equivalenceForcingMap p) := by
  let p_pres := pullback.fst R.toEquivalenceForcingQCat p
  let pull_pres := pullback.snd R.toEquivalenceForcingQCat p
  have : LeftFibration p_pres :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback R.toEquivalenceForcingQCat p)
  let p_C' := pullback.fst R.toEquivalenceForcingPresentation p_pres
  let pull_C' := pullback.snd R.toEquivalenceForcingPresentation p_pres
  let W_C' := pullbackEdgeMarkingAlong p_C' (relativeNerveEdgeMarking R)
  let isoPaste := pullbackEquivalenceForcingPasteIso R p
  have hiso_pC : isoPaste.hom ≫ p_C' = pullback.fst R.equivalenceForcingMap p :=
    pullbackEquivalenceForcingPasteIso_hom_fst R p
  have hiso_pull : isoPaste.hom ≫ pull_C' ≫ pull_pres = pullback.snd R.equivalenceForcingMap p :=
    pullbackEquivalenceForcingPasteIso_hom_snd R p
  have hinv_pres : InvertsMarkedEdges W_C' pull_C' :=
    invertsMarkedEdges_pullback_equivalenceForcingPresentation R p_pres
  intro e he
  have he' : W_C'.marked (isoPaste.hom.app (op ⦋1⦌) e) := by
    change (relativeNerveEdgeMarking R).marked ((isoPaste.hom ≫ p_C').app (op ⦋1⦌) e)
    rw [hiso_pC]; exact he
  have h1 : EdgeIsEquivalence
      ((SSet.Edge.mk' (isoPaste.hom.app (op ⦋1⦌) e)).map (pull_C' ≫ pull_pres)) :=
    (show ((SSet.Edge.mk' (isoPaste.hom.app (op ⦋1⦌) e)).map pull_C').map pull_pres =
        (SSet.Edge.mk' (isoPaste.hom.app (op ⦋1⦌) e)).map (pull_C' ≫ pull_pres) from
      SSet.Edge.ext rfl) ▸ (hinv_pres _ he').map pull_pres
  rw [← hiso_pull]
  exact edgeIsEquivalence_map_comp_of_mk' isoPaste.hom (pull_C' ≫ pull_pres) e h1

private lemma leftFibration_pullback_precomp_isBicategoricalEquivalence
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E : SSet.{max u v}} (p : E ⟶ R.equivalenceForcingQCat.obj) [LeftFibration p]
    (Q : SSet.QCat.{max u v}) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecompToRelative
          (pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R))
          (pullback.snd R.equivalenceForcingMap p) Q.obj
          (leftFibration_pullback_invertsMarkedEdges R p)) :
        internalHomQCat E Q.obj inferInstance ⟶
          relativeInternalHomQCat
            (pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R))
            Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory _)) := by
  have : SSet.Quasicategory Q.obj := Q.property
  let W_C := pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R)
  let E_pres := pullback R.toEquivalenceForcingQCat p
  let p_pres : E_pres ⟶ R.equivalenceForcingPresentation :=
    pullback.fst R.toEquivalenceForcingQCat p
  let pull_pres : E_pres ⟶ E := pullback.snd R.toEquivalenceForcingQCat p
  have : LeftFibration p_pres :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback R.toEquivalenceForcingQCat p)
  let E_C' := pullback R.toEquivalenceForcingPresentation p_pres
  let p_C' : E_C' ⟶ CategoryTheory.nerve C :=
    pullback.fst R.toEquivalenceForcingPresentation p_pres
  let pull_C' : E_C' ⟶ E_pres := pullback.snd R.toEquivalenceForcingPresentation p_pres
  let W_C' := pullbackEdgeMarkingAlong p_C' (relativeNerveEdgeMarking R)
  let isoPaste : pullback R.equivalenceForcingMap p ≅ E_C' :=
    pullbackEquivalenceForcingPasteIso R p
  have hiso_pC : isoPaste.hom ≫ p_C' = pullback.fst R.equivalenceForcingMap p :=
    pullbackEquivalenceForcingPasteIso_hom_fst R p
  have hiso_pull : isoPaste.hom ≫ pull_C' ≫ pull_pres = pullback.snd R.equivalenceForcingMap p :=
    pullbackEquivalenceForcingPasteIso_hom_snd R p
  have hinv_pres : InvertsMarkedEdges W_C' pull_C' :=
    invertsMarkedEdges_pullback_equivalenceForcingPresentation R p_pres
  have hinv : InvertsMarkedEdges W_C (pullback.snd R.equivalenceForcingMap p) :=
    leftFibration_pullback_invertsMarkedEdges R p
  have hstep1 : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp pull_pres Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶ internalHomQCat E_pres Q.obj inferInstance) :=
    innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence p
      R.toEquivalenceForcingQCat_innerAnodyne Q
  have hstep2 : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecompToRelative W_C' pull_C' Q.obj hinv_pres) :
        internalHomQCat E_pres Q.obj inferInstance ⟶
          relativeInternalHomQCat W_C' Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W_C')) :=
    equivalenceForcingPresentation_leftFibration_pullback_isBicategoricalEquivalence R p_pres Q
  have hinv_pC : isoPaste.inv ≫ pullback.fst R.equivalenceForcingMap p = p_C' := by
    rw [← hiso_pC, ← Category.assoc, isoPaste.inv_hom_id, Category.id_comp]
  have hmark_hom : ∀ (e : (pullback R.equivalenceForcingMap p) _⦋1⦌),
      W_C.marked e → W_C'.marked (isoPaste.hom.app (op ⦋1⦌) e) := by
    intro e he
    change (relativeNerveEdgeMarking R).marked ((isoPaste.hom ≫ p_C').app (op ⦋1⦌) e)
    rw [hiso_pC]; exact he
  have hmark_inv : ∀ (e : E_C' _⦋1⦌),
      W_C'.marked e → W_C.marked (isoPaste.inv.app (op ⦋1⦌) e) := by
    intro e he
    change (relativeNerveEdgeMarking R).marked ((isoPaste.inv ≫ pullback.fst R.equivalenceForcingMap p).app (op ⦋1⦌) e)
    rw [hinv_pC]; exact he
  let isoRel : (relativeInternalHom W_C' Q.obj : SSet.{max u v}) ≅
      (relativeInternalHom W_C Q.obj : SSet.{max u v}) :=
    relativeInternalHomIsoOfIso isoPaste W_C W_C' Q.obj hmark_hom hmark_inv
  let isoRelQ :
      relativeInternalHomQCat W_C' Q.obj (relativeInternalHom_quasicategory_of_quasicategory W_C') ≅
        relativeInternalHomQCat W_C Q.obj (relativeInternalHom_quasicategory_of_quasicategory W_C) :=
    { hom := ObjectProperty.homMk isoRel.hom
      inv := ObjectProperty.homMk isoRel.inv
      hom_inv_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoRel.hom_inv_id
      inv_hom_id := by apply ObjectProperty.hom_ext SSet.Quasicategory; exact isoRel.inv_hom_id }
  have hstep3 : IsBicategoricalEquivalence isoRelQ.hom := isBicategoricalEquivalence_of_iso isoRelQ
  have hcomp_eq :
      (ObjectProperty.homMk (internalHomPrecomp pull_pres Q.obj) :
        internalHomQCat E Q.obj inferInstance ⟶ internalHomQCat E_pres Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecompToRelative W_C' pull_C' Q.obj hinv_pres) :
        internalHomQCat E_pres Q.obj inferInstance ⟶
          relativeInternalHomQCat W_C' Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W_C')) ≫
      isoRelQ.hom =
      ObjectProperty.homMk
        (internalHomPrecompToRelative W_C (pullback.snd R.equivalenceForcingMap p) Q.obj hinv) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W_C Q.obj).ι).1
    change (internalHomPrecomp pull_pres Q.obj ≫
        internalHomPrecompToRelative W_C' pull_C' Q.obj hinv_pres ≫ isoRel.hom) ≫
        (relativeInternalHom W_C Q.obj).ι =
      internalHomPrecompToRelative W_C (pullback.snd R.equivalenceForcingMap p) Q.obj hinv ≫
        (relativeInternalHom W_C Q.obj).ι
    rw [Category.assoc, Category.assoc, relativeInternalHomIsoOfIso_hom_ι,
      ← Category.assoc (internalHomPrecompToRelative W_C' pull_C' Q.obj hinv_pres),
      internalHomPrecompToRelative_comp_inclusion, internalHomPrecompToRelative_comp_inclusion,
      internalHomPrecomp_comp, internalHomPrecomp_comp, Category.assoc, hiso_pull]
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk
      (internalHomPrecompToRelative W_C (pullback.snd R.equivalenceForcingMap p) Q.obj hinv) :
      internalHomQCat E Q.obj inferInstance ⟶
        relativeInternalHomQCat W_C Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory W_C))
  rw [← hcomp_eq]
  exact hstep1.comp (hstep2.comp hstep3)

set_option maxHeartbeats 400000 in
/-- **Left-fibration pullback invariance of quasicategory localizations (Cisinski 7.1.11 / 7.6.10)**:
for any relative category `(C, R)` and any `LeftFibration p : E ⟶ R.equivalenceForcingQCat.obj`,
the pulled-back map `pullback R.equivalenceForcingMap p ⟶ E` is a mapping-quasicategory
localization at the pulled-back edge marking `pullbackEdgeMarkingAlong p_C (relativeNerveEdgeMarking R)`. -/
theorem leftFibration_pullback_mappingLocalization
    {C : Type u} [Category.{v} C] (R : RelativeCategoryData C)
    {E : SSet.{max u v}} (p : E ⟶ R.equivalenceForcingQCat.obj) [LeftFibration p] :
    have : SSet.Quasicategory R.equivalenceForcingQCat.obj := R.equivalenceForcingQCat.property
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : LeftFibration (pullback.fst R.equivalenceForcingMap p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback R.equivalenceForcingMap p)
    have : SSet.Quasicategory (pullback R.equivalenceForcingMap p) :=
      quasicategory_of_leftFibration (pullback.fst R.equivalenceForcingMap p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst R.equivalenceForcingMap p) (relativeNerveEdgeMarking R))
      (ObjectProperty.homMk (pullback.snd R.equivalenceForcingMap p) :
        (⟨pullback R.equivalenceForcingMap p, inferInstance⟩ : SSet.QCat.{max u v}) ⟶
          ⟨E, inferInstance⟩) := by
  refine ⟨leftFibration_pullback_invertsMarkedEdges R p, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  have hQ := leftFibration_pullback_precomp_isBicategoricalEquivalence R p Q
  dsimp only at hQ
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical _ _ Q
    (leftFibration_pullback_invertsMarkedEdges R p) inferInstance hQ⟩

open MetrizableBoundedComplexes in
/-- **Specialization to chain-homotopy localization of metrizable DG complexes**:
pulling back `chainHomotopyLocalizationMap` along any `LeftFibration p : E ⟶ chainHomotopyLocalizationQCat.obj`
yields a mapping-quasicategory localization at the pulled-back chain-homotopy equivalence marking. -/
theorem chainHomotopyLocalization_leftFibration_pullback_mappingLocalization
    {E : SSet.{1}} (p : E ⟶ chainHomotopyLocalizationQCat.obj) [LeftFibration p] :
    have : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
      chainHomotopyLocalizationQCat.property
    have : SSet.Quasicategory E := quasicategory_of_leftFibration p
    have : LeftFibration (pullback.fst chainHomotopyLocalizationMap p) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback chainHomotopyLocalizationMap p)
    have : SSet.Quasicategory (pullback chainHomotopyLocalizationMap p) :=
      quasicategory_of_leftFibration (pullback.fst chainHomotopyLocalizationMap p)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.fst chainHomotopyLocalizationMap p)
        chainHomotopyEquivalenceEdgeMarking)
      (ObjectProperty.homMk (pullback.snd chainHomotopyLocalizationMap p) :
        (⟨pullback chainHomotopyLocalizationMap p, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨E, inferInstance⟩) :=
  leftFibration_pullback_mappingLocalization chainHomotopyRelativeCategory p

end LeftFibrationPullbackLocalization

end LeanLCAExactChallenge.Infinity
