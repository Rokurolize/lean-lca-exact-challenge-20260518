/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveMappingEquivalence
import LeanLCAExactChallenge.Infinity.EndpointFiberPosBoundaryLift
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit

/-! # Higher-dimensional lifting and bicategorical equivalence for coherent-nerve mapping spaces

This module proves that for every Kan-enriched simplicial category `C` and objects `X Y : C`,
the right mapping-space comparison
`coherentArrowRightMappingSpaceQCatMap C X Y : coherentHomQCat C X Y ⟶ coherentRightMappingSpaceQCat C X Y`
is a bicategorical equivalence in `SSet.QCat`.

The proof factors through an explicit cosimplicial simplicial set `rightMappingCubeCosimplicial`
(`Q^• : SimplexCategory ⥤ SSet`) modeling the pinched `n`-cube quotient of
`N(extractionFirst n ⟶ extractionLast n)`:
1. `Q^•` admits a canonical cosimplicial projection `Q^• ⟶ Δ^•` whose levelwise components
   are strong simplicial deformation retracts.
2. Its left Kan extension `Q_! ⊣ Q^*` identifies `rightMappingSpace (SimplicialNerve C) x y`
   isomorphically with `Q^*(X ⟶[SSet] Y)` compatibly with `coherentArrowRightMappingSpaceMap C`.
3. `Q_!` preserves monomorphisms and anodyne extensions (via cubical horn pushouts on `Q^n`).
4. Right properness of Kan fibrations and finite nonsingular induction show that
   `pre (Q_!(A) ⟶ A)` is a bicategorical equivalence on `ihom (-) K` for finite nonsingular `A`,
   which yields positive-dimensional boundary lifting for `counitMappingCylinderProj` and hence
   `IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed HomotopicalAlgebra
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: The pinched-cube cosimplicial simplicial set `Q^•` -/

/-- The largest non-last element of a subset `S ⊆ Fin (n + 2)` containing at least one
non-last element. -/
def lastNonLast (n : ℕ) (S : Finset (Fin (n + 2)))
    (h : ∃ m : Fin (n + 1), m.castSucc ∈ S) : Fin (n + 1) :=
  (Finset.univ.filter fun m : Fin (n + 1) ↦ m.castSucc ∈ S).max' (by
    rcases h with ⟨m, hm⟩
    exact ⟨m, by simp [hm]⟩)

lemma lastNonLast_mem (n : ℕ) (S : Finset (Fin (n + 2)))
    (h : ∃ m : Fin (n + 1), m.castSucc ∈ S) :
    (lastNonLast n S h).castSucc ∈ S := by
  have hm := Finset.max'_mem (Finset.univ.filter fun m : Fin (n + 1) ↦ m.castSucc ∈ S)
    (by rcases h with ⟨m, hm⟩; exact ⟨m, by simp [hm]⟩)
  simpa [lastNonLast] using hm

lemma le_lastNonLast (n : ℕ) (S : Finset (Fin (n + 2)))
    (h : ∃ m : Fin (n + 1), m.castSucc ∈ S) {m : Fin (n + 1)} (hm : m.castSucc ∈ S) :
    m ≤ lastNonLast n S h :=
  Finset.le_max' (Finset.univ.filter fun m : Fin (n + 1) ↦ m.castSucc ∈ S) m (by simp [hm])

lemma lastNonLast_le_of_forall (n : ℕ) (S : Finset (Fin (n + 2)))
    (h : ∃ m : Fin (n + 1), m.castSucc ∈ S) {k : Fin (n + 1)}
    (hk : ∀ m : Fin (n + 1), m.castSucc ∈ S → m ≤ k) :
    lastNonLast n S h ≤ k := by
  apply Finset.max'_le
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hk m hm

lemma lastNonLast_mono (n : ℕ) {S T : Finset (Fin (n + 2))} (hST : S ⊆ T)
    (hS : ∃ m : Fin (n + 1), m.castSucc ∈ S) (hT : ∃ m : Fin (n + 1), m.castSucc ∈ T) :
    lastNonLast n S hS ≤ lastNonLast n T hT :=
  le_lastNonLast n T hT (hST (lastNonLast_mem n S hS))

lemma lastNonLast_pair (n : ℕ) (j : Fin (n + 1)) :
    lastNonLast n ({j.castSucc, Fin.last (n + 1)} : Finset (Fin (n + 2)))
      ⟨j, by simp⟩ = j := by
  apply le_antisymm
  · apply lastNonLast_le_of_forall
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact le_of_eq (Fin.castSucc_injective (n + 1) hm)
    · exact absurd hm (Fin.castSucc_ne_last m)
  · exact le_lastNonLast n _ _ (by simp)

lemma lastNonLast_filter (n : ℕ) (S : Finset (Fin (n + 2))) (k : Fin (n + 1))
    (hS : ∃ m : Fin (n + 1), m.castSucc ∈ S) (hk : k ≤ lastNonLast n S hS) :
    lastNonLast n (S.filter fun x ↦ k.castSucc ≤ x)
      ⟨lastNonLast n S hS, by
        simp [lastNonLast_mem n S hS, Fin.castSucc_le_castSucc_iff.mpr hk]⟩ =
      lastNonLast n S hS := by
  apply le_antisymm
  · apply lastNonLast_le_of_forall
    intro m hm
    simp only [Finset.mem_filter] at hm
    exact le_lastNonLast n S hS hm.1
  · exact le_lastNonLast n _ _ (by
      simp [lastNonLast_mem n S hS, Fin.castSucc_le_castSucc_iff.mpr hk])

/-- A `k`-simplex of the pinched `n`-cube `Q^n`: an initial non-last vertex `init : Fin (n + 1)`
and an increasing chain of subsets of `{init, ..., n + 1}` starting at `{init, n + 1}`. -/
@[ext]
structure RightMappingCubeSimplexData (n k : ℕ) where
  init : Fin (n + 1)
  chain : Fin (k + 1) →o Finset (Fin (n + 2))
  chain_zero : chain 0 = {init.castSucc, Fin.last (n + 1)}
  init_le : ∀ a x, x ∈ chain a → init.castSucc ≤ x

namespace RightMappingCubeSimplexData

lemma init_mem {n k : ℕ} (s : RightMappingCubeSimplexData n k) (a : Fin (k + 1)) :
    s.init.castSucc ∈ s.chain a := by
  have h0 : s.init.castSucc ∈ s.chain 0 := by rw [s.chain_zero]; simp
  exact s.chain.monotone (Fin.zero_le a) h0

lemma last_mem {n k : ℕ} (s : RightMappingCubeSimplexData n k) (a : Fin (k + 1)) :
    Fin.last (n + 1) ∈ s.chain a := by
  have h0 : Fin.last (n + 1) ∈ s.chain 0 := by rw [s.chain_zero]; simp
  exact s.chain.monotone (Fin.zero_le a) h0

lemma exists_nonLast {n k : ℕ} (s : RightMappingCubeSimplexData n k) (a : Fin (k + 1)) :
    ∃ m : Fin (n + 1), m.castSucc ∈ s.chain a :=
  ⟨s.init, s.init_mem a⟩

/-- The `lastNonLast` coordinate of `s.chain a`. -/
def coord {n k : ℕ} (s : RightMappingCubeSimplexData n k) (a : Fin (k + 1)) : Fin (n + 1) :=
  lastNonLast n (s.chain a) (s.exists_nonLast a)

lemma coord_zero {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    s.coord 0 = s.init := by
  dsimp only [coord]
  have h0 := s.chain_zero
  apply le_antisymm
  · apply lastNonLast_le_of_forall
    intro m hm
    rw [h0] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact le_of_eq (Fin.castSucc_inj.mp h1)
    · exact absurd h2 (Fin.castSucc_ne_last m)
  · apply le_lastNonLast
    rw [h0]
    simp

lemma coord_mono {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    Monotone s.coord := by
  intro a b hab
  exact lastNonLast_mono n (s.chain.monotone hab) (s.exists_nonLast a) (s.exists_nonLast b)

lemma init_le_coord {n k : ℕ} (s : RightMappingCubeSimplexData n k) (a : Fin (k + 1)) :
    s.init ≤ s.coord a := by
  rw [← s.coord_zero]
  exact s.coord_mono (Fin.zero_le a)

/-- Simplicial restriction along `α : ⦋l⦌ ⟶ ⦋k⦌`. -/
def map {n k l : ℕ} (α : SimplexCategory.mk l ⟶ SimplexCategory.mk k)
    (s : RightMappingCubeSimplexData n k) : RightMappingCubeSimplexData n l where
  init := s.coord (α.toOrderHom 0)
  chain :=
    { toFun := fun a ↦ (s.chain (α.toOrderHom a)).filter fun x ↦
        (s.coord (α.toOrderHom 0)).castSucc ≤ x
      monotone' := fun a b hab ↦ by
        apply Finset.filter_subset_filter
        exact s.chain.monotone (α.toOrderHom.monotone hab) }
  chain_zero := by
    ext x
    simp only [OrderHom.coe_mk, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hle⟩
      by_cases hlast : x = Fin.last (n + 1)
      · exact Or.inr hlast
      · left
        have hx' : x = (x.castPred hlast).castSucc := (Fin.castSucc_castPred x hlast).symm
        rw [hx'] at hx hle ⊢
        congr 1
        apply le_antisymm
        · exact le_lastNonLast n (s.chain (α.toOrderHom 0)) (s.exists_nonLast _) hx
        · exact Fin.castSucc_le_castSucc_iff.mp hle
    · rintro (rfl | rfl)
      · exact ⟨lastNonLast_mem n _ _, le_refl _⟩
      · exact ⟨s.last_mem _, Fin.le_last _⟩
  init_le := fun a x hx ↦ by
    simp only [OrderHom.coe_mk, Finset.mem_filter] at hx
    exact hx.2

lemma map_coord {n k l : ℕ} (α : SimplexCategory.mk l ⟶ SimplexCategory.mk k)
    (s : RightMappingCubeSimplexData n k) (a : Fin (l + 1)) :
    (s.map α).coord a = s.coord (α.toOrderHom a) := by
  dsimp only [coord, map, OrderHom.coe_mk]
  exact lastNonLast_filter n (s.chain (α.toOrderHom a)) (s.coord (α.toOrderHom 0))
    (s.exists_nonLast _) (s.coord_mono (α.toOrderHom.monotone (Fin.zero_le a)))

lemma map_id {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    s.map (𝟙 (SimplexCategory.mk k)) = s := by
  apply RightMappingCubeSimplexData.ext
  · exact s.coord_zero
  · ext a x
    simp only [map, OrderHom.coe_mk, Finset.mem_filter]
    have h0 : (𝟙 (SimplexCategory.mk k) : SimplexCategory.mk k ⟶ _).toOrderHom 0 = 0 := rfl
    have ha : (𝟙 (SimplexCategory.mk k) : SimplexCategory.mk k ⟶ _).toOrderHom a = a := rfl
    rw [h0, ha, s.coord_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, s.init_le a x h⟩⟩

lemma map_comp {n k l m : ℕ}
    (β : SimplexCategory.mk m ⟶ SimplexCategory.mk l)
    (α : SimplexCategory.mk l ⟶ SimplexCategory.mk k)
    (s : RightMappingCubeSimplexData n k) :
    (s.map α).map β = s.map (β ≫ α) := by
  apply RightMappingCubeSimplexData.ext
  · exact s.map_coord α (β.toOrderHom 0)
  · ext a x
    have hinit : (s.map α).coord (β.toOrderHom 0) = s.coord ((β ≫ α).toOrderHom 0) :=
      s.map_coord α (β.toOrderHom 0)
    change x ∈ ((s.map α).chain (β.toOrderHom a)).filter
        (fun y ↦ ((s.map α).coord (β.toOrderHom 0)).castSucc ≤ y) ↔
      x ∈ (s.chain ((β ≫ α).toOrderHom a)).filter
        (fun y ↦ (s.coord ((β ≫ α).toOrderHom 0)).castSucc ≤ y)
    rw [hinit]
    simp only [map, OrderHom.coe_mk, Finset.mem_filter]
    have hle : s.coord (α.toOrderHom 0) ≤ s.coord ((β ≫ α).toOrderHom 0) :=
      s.coord_mono (α.toOrderHom.monotone (Fin.zero_le (β.toOrderHom 0)))
    constructor
    · rintro ⟨⟨hx, _⟩, h2⟩
      exact ⟨hx, h2⟩
    · rintro ⟨hx, h2⟩
      exact ⟨⟨hx, le_trans (Fin.castSucc_le_castSucc_iff.mpr hle) h2⟩, h2⟩

/-- Cosimplicial pushforward along `f : ⦋m⦌ ⟶ ⦋n⦌`. -/
def push {m n k : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (s : RightMappingCubeSimplexData m k) : RightMappingCubeSimplexData n k where
  init := f.toOrderHom s.init
  chain :=
    { toFun := fun a ↦ (s.chain a).image (finalAdjoinOrderHom f)
      monotone' := fun a b hab ↦ Finset.image_subset_image (s.chain.monotone hab) }
  chain_zero := by
    rw [OrderHom.coe_mk, s.chain_zero, Finset.image_insert, Finset.image_singleton]
    have h1 : finalAdjoinOrderHom f s.init.castSucc = (f.toOrderHom s.init).castSucc := by
      simp [finalAdjoinOrderHom, Fin.castSucc_ne_last]
    have h2 : finalAdjoinOrderHom f (Fin.last (m + 1)) = Fin.last (n + 1) := by
      simp [finalAdjoinOrderHom]
    rw [h1, h2]
  init_le := fun a x hx ↦ by
    simp only [OrderHom.coe_mk, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have h1 : finalAdjoinOrderHom f s.init.castSucc = (f.toOrderHom s.init).castSucc := by
      simp [finalAdjoinOrderHom, Fin.castSucc_ne_last]
    rw [← h1]
    exact (finalAdjoinOrderHom f).monotone (s.init_le a y hy)

lemma finalAdjoinOrderHom_castSucc {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (i : Fin (m + 1)) :
    finalAdjoinOrderHom f i.castSucc = (f.toOrderHom i).castSucc := by
  simp [finalAdjoinOrderHom, Fin.castSucc_ne_last]

lemma finalAdjoinOrderHom_last {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    finalAdjoinOrderHom f (Fin.last (m + 1)) = Fin.last (n + 1) := by
  simp [finalAdjoinOrderHom]

lemma push_coord {m n k : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (s : RightMappingCubeSimplexData m k) (a : Fin (k + 1)) :
    (s.push f).coord a = f.toOrderHom (s.coord a) := by
  apply le_antisymm
  · apply lastNonLast_le_of_forall
    intro r hr
    simp only [push, OrderHom.coe_mk, Finset.mem_image] at hr
    rcases hr with ⟨y, hy, hyr⟩
    by_cases hlast : y = Fin.last (m + 1)
    · subst hlast
      rw [finalAdjoinOrderHom_last] at hyr
      exact absurd hyr.symm (Fin.castSucc_ne_last r)
    · have hy' : y = (y.castPred hlast).castSucc := (Fin.castSucc_castPred y hlast).symm
      rw [hy', finalAdjoinOrderHom_castSucc] at hyr
      have hr' : r = f.toOrderHom (y.castPred hlast) := (Fin.castSucc_injective (n + 1) hyr).symm
      rw [hr']
      apply f.toOrderHom.monotone
      apply le_lastNonLast m (s.chain a) (s.exists_nonLast a)
      rwa [← hy']
  · apply le_lastNonLast n ((s.push f).chain a) ((s.push f).exists_nonLast a)
    simp only [push, OrderHom.coe_mk, Finset.mem_image]
    exact ⟨(s.coord a).castSucc, lastNonLast_mem m _ _, finalAdjoinOrderHom_castSucc f _⟩

lemma push_map {m n k l : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (α : SimplexCategory.mk l ⟶ SimplexCategory.mk k)
    (s : RightMappingCubeSimplexData m k) :
    (s.map α).push f = (s.push f).map α := by
  apply RightMappingCubeSimplexData.ext
  · exact (s.push_coord f (α.toOrderHom 0)).symm
  · ext a x
    change x ∈ ((s.map α).chain a).image (finalAdjoinOrderHom f) ↔
      x ∈ ((s.push f).chain (α.toOrderHom a)).filter
        (fun y ↦ ((s.push f).coord (α.toOrderHom 0)).castSucc ≤ y)
    rw [s.push_coord f (α.toOrderHom 0)]
    simp only [push, map, OrderHom.coe_mk, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hle⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rw [← finalAdjoinOrderHom_castSucc f]
      exact (finalAdjoinOrderHom f).monotone hle
    · rintro ⟨⟨y, hy, rfl⟩, hle⟩
      by_cases hlast : y = Fin.last (m + 1)
      · subst hlast
        exact ⟨Fin.last (m + 1), ⟨hy, Fin.le_last _⟩, rfl⟩
      · have hy' : y = (y.castPred hlast).castSucc := (Fin.castSucc_castPred y hlast).symm
        by_cases hge : (s.coord (α.toOrderHom 0)).castSucc ≤ y
        · exact ⟨y, ⟨hy, hge⟩, rfl⟩
        · have hlt : y.castPred hlast < s.coord (α.toOrderHom 0) := by
            rw [hy'] at hge
            exact lt_of_not_ge (fun h ↦ hge (Fin.castSucc_le_castSucc_iff.mpr h))
          have hfeq : f.toOrderHom (y.castPred hlast) = f.toOrderHom (s.coord (α.toOrderHom 0)) := by
            apply le_antisymm
            · exact f.toOrderHom.monotone (le_of_lt hlt)
            · rw [hy', finalAdjoinOrderHom_castSucc] at hle
              exact Fin.castSucc_le_castSucc_iff.mp hle
          refine ⟨(s.coord (α.toOrderHom 0)).castSucc, ?_, ?_⟩
          · exact ⟨s.chain.monotone (α.toOrderHom.monotone (Fin.zero_le a))
              (lastNonLast_mem m _ _), le_refl _⟩
          · rw [hy', finalAdjoinOrderHom_castSucc, finalAdjoinOrderHom_castSucc, hfeq]

lemma push_id {n k : ℕ} (s : RightMappingCubeSimplexData n k) :
    s.push (𝟙 (SimplexCategory.mk n)) = s := by
  apply RightMappingCubeSimplexData.ext
  · rfl
  · ext a x
    simp only [push, OrderHom.coe_mk, Finset.mem_image]
    have hid : ∀ y : Fin (n + 2), finalAdjoinOrderHom (𝟙 (SimplexCategory.mk n)) y = y := by
      intro y
      by_cases h : y = Fin.last (n + 1)
      · subst h; exact finalAdjoinOrderHom_last _
      · have hy : y = (y.castPred h).castSucc := (Fin.castSucc_castPred y h).symm
        rw [hy, finalAdjoinOrderHom_castSucc]
        rfl
    simp [hid]

lemma push_comp {m n p k : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (g : SimplexCategory.mk n ⟶ SimplexCategory.mk p)
    (s : RightMappingCubeSimplexData m k) :
    (s.push f).push g = s.push (f ≫ g) := by
  apply RightMappingCubeSimplexData.ext
  · rfl
  · ext a x
    simp only [push, OrderHom.coe_mk, Finset.image_image]
    have hcomp : ∀ y : Fin (m + 2),
        finalAdjoinOrderHom g (finalAdjoinOrderHom f y) = finalAdjoinOrderHom (f ≫ g) y := by
      intro y
      by_cases h : y = Fin.last (m + 1)
      · subst h; simp [finalAdjoinOrderHom_last]
      · have hy : y = (y.castPred h).castSucc := (Fin.castSucc_castPred y h).symm
        rw [hy, finalAdjoinOrderHom_castSucc, finalAdjoinOrderHom_castSucc,
          finalAdjoinOrderHom_castSucc]
        rfl
    simp [hcomp]

end RightMappingCubeSimplexData

/-- The pinched `n`-cube `Q^n` as a simplicial set. -/
def rightMappingCubeObj (n : ℕ) : SSet.{u} where
  obj U := ULift.{u, 0} (RightMappingCubeSimplexData n U.unop.len)
  map f := TypeCat.ofHom fun s ↦ ULift.up (s.down.map f.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    exact congrArg ULift.up (s.down.map_id)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact congrArg ULift.up (s.down.map_comp g.unop f.unop).symm

/-- The cosimplicial simplicial set `Q^• : SimplexCategory ⥤ SSet.{u}`. -/
def rightMappingCubeCosimplicial : SimplexCategory ⥤ SSet.{u} where
  obj n := rightMappingCubeObj.{u} n.len
  map f :=
    { app := fun _ ↦ TypeCat.ofHom fun s ↦ ULift.up (s.down.push f)
      naturality := fun _ _ α ↦ by
        apply ConcreteCategory.hom_ext
        intro s
        exact congrArg ULift.up (s.down.push_map f α.unop) }
  map_id n := by
    apply NatTrans.ext; funext U
    apply ConcreteCategory.hom_ext; intro s
    exact congrArg ULift.up (s.down.push_id)
  map_comp f g := by
    apply NatTrans.ext; funext U
    apply ConcreteCategory.hom_ext; intro s
    exact congrArg ULift.up (s.down.push_comp f g).symm

/-- The canonical cosimplicial projection `π̄ : Q^• ⟶ Δ^•`. -/
def rightMappingCubeProj : rightMappingCubeCosimplicial.{u} ⟶ SSet.stdSimplex.{u} where
  app n :=
    { app := fun U ↦ TypeCat.ofHom fun s ↦
        SSet.stdSimplex.objMk ⟨s.down.coord, s.down.coord_mono⟩
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro s
        apply SSet.stdSimplex.ext
        intro a
        exact s.down.map_coord α.unop a }
  naturality m n f := by
    apply NatTrans.ext; funext U
    apply ConcreteCategory.hom_ext; intro s
    apply SSet.stdSimplex.ext
    intro a
    exact s.down.push_coord f a

/-- The levelwise section `s̄_n : Δ[n] ⟶ Q^n` sending `g : Fin (k + 1) →o Fin (n + 1)` to the
increasing canonical chain starting at `g 0`. -/
def rightMappingCubeSection (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ rightMappingCubeObj.{u} n where
  app U := TypeCat.ofHom fun g ↦
    let g' := (SSet.stdSimplex.objEquiv g).toOrderHom
    ULift.up
      { init := g' 0
        chain :=
          { toFun := fun a ↦ Finset.univ.filter fun x : Fin (n + 2) ↦
              (g' 0).castSucc ≤ x ∧ (x ≤ (g' a).castSucc ∨ x = Fin.last (n + 1))
            monotone' := fun a b hab x hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              refine ⟨hx.1, hx.2.imp (fun h ↦ le_trans h ?_) id⟩
              exact Fin.castSucc_le_castSucc_iff.mpr (g'.monotone hab) }
        chain_zero := by
          ext x
          simp only [OrderHom.coe_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2 | h2⟩
            · exact Or.inl (le_antisymm h2 h1)
            · exact Or.inr h2
          · rintro (rfl | rfl)
            · exact ⟨le_refl _, Or.inl (le_refl _)⟩
            · exact ⟨Fin.le_last _, Or.inr rfl⟩
        init_le := fun a x hx ↦ by
          simp only [OrderHom.coe_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hx.1 }
  naturality U V α := by
    apply ConcreteCategory.hom_ext; intro g
    apply ULift.ext
    let g' := (SSet.stdSimplex.objEquiv g).toOrderHom
    have hcoord : ∀ a : Fin (U.unop.len + 1),
        lastNonLast n (Finset.univ.filter fun x : Fin (n + 2) ↦
          (g' 0).castSucc ≤ x ∧ (x ≤ (g' a).castSucc ∨ x = Fin.last (n + 1)))
          ⟨g' 0, by simp [Fin.castSucc_le_castSucc_iff.mpr (g'.monotone (Fin.zero_le a))]⟩ =
          g' a := by
      intro a
      apply le_antisymm
      · apply lastNonLast_le_of_forall
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm.2 with hle | hlast
        · exact Fin.castSucc_le_castSucc_iff.mp hle
        · exact absurd hlast (Fin.castSucc_ne_last m)
      · apply le_lastNonLast
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.castSucc_le_castSucc_iff.mpr (g'.monotone (Fin.zero_le a)), Or.inl (le_refl _)⟩
    apply RightMappingCubeSimplexData.ext
    · exact (hcoord (α.unop.toOrderHom 0)).symm
    · ext a x
      change x ∈ (Finset.univ.filter fun y : Fin (n + 2) ↦
          (g' (α.unop.toOrderHom 0)).castSucc ≤ y ∧
          (y ≤ (g' (α.unop.toOrderHom a)).castSucc ∨ y = Fin.last (n + 1))) ↔
        x ∈ (Finset.univ.filter fun y : Fin (n + 2) ↦
          (g' 0).castSucc ≤ y ∧
          (y ≤ (g' (α.unop.toOrderHom a)).castSucc ∨ y = Fin.last (n + 1))).filter
          (fun y ↦ (lastNonLast n (Finset.univ.filter fun z : Fin (n + 2) ↦
            (g' 0).castSucc ≤ z ∧
            (z ≤ (g' (α.unop.toOrderHom 0)).castSucc ∨ z = Fin.last (n + 1)))
            ⟨g' 0, by simp [Fin.castSucc_le_castSucc_iff.mpr (g'.monotone (Fin.zero_le _))]⟩).castSucc ≤ y)
      rw [hcoord (α.unop.toOrderHom 0)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : (g' 0).castSucc ≤ (g' (α.unop.toOrderHom 0)).castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr (g'.monotone (Fin.zero_le _))
      constructor
      · intro hx
        exact ⟨⟨le_trans h0 hx.1, hx.2⟩, hx.1⟩
      · intro hx
        exact ⟨hx.2, hx.1.2⟩

lemma rightMappingCubeSection_comp_proj (n : ℕ) :
    rightMappingCubeSection.{u} n ≫ rightMappingCubeProj.{u}.app (SimplexCategory.mk n) =
      𝟙 (Δ[n] : SSet.{u}) := by
  apply NatTrans.ext; funext U
  apply ConcreteCategory.hom_ext; intro g
  apply SSet.stdSimplex.ext
  intro a
  let g' := (SSet.stdSimplex.objEquiv g).toOrderHom
  change lastNonLast n (Finset.univ.filter fun x : Fin (n + 2) ↦
      (g' 0).castSucc ≤ x ∧ (x ≤ (g' a).castSucc ∨ x = Fin.last (n + 1)))
      ⟨g' 0, by simp [Fin.castSucc_le_castSucc_iff.mpr (g'.monotone (Fin.zero_le a))]⟩ = g' a
  apply le_antisymm
  · apply lastNonLast_le_of_forall
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm.2 with hle | hlast
    · exact Fin.castSucc_le_castSucc_iff.mp hle
    · exact absurd hlast (Fin.castSucc_ne_last m)
  · apply le_lastNonLast
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.castSucc_le_castSucc_iff.mpr (g'.monotone (Fin.zero_le a)), Or.inl (le_refl _)⟩

/-- Simplicial homotopy `Q^n ⊗ Δ[1] ⟶ Q^n` from `𝟙 (Q^n)` (at `0`) to `π̄_n ≫ s̄_n` (at `1`). -/
def rightMappingCubeHomotopy (n : ℕ) :
    rightMappingCubeObj.{u} n ⊗ (Δ[1] : SSet.{u}) ⟶ rightMappingCubeObj.{u} n where
  app U := TypeCat.ofHom fun p ↦
    let s := p.1.down
    let t := (SSet.stdSimplex.objEquiv p.2).toOrderHom
    ULift.up
      { init := s.init
        chain :=
          { toFun := fun a ↦
              if t a = 0 then s.chain a
              else Finset.univ.filter fun x : Fin (n + 2) ↦
                s.init.castSucc ≤ x ∧ (x ≤ (s.coord a).castSucc ∨ x = Fin.last (n + 1))
            monotone' := fun a b hab x hx ↦ by
              dsimp only at hx ⊢
              by_cases hta : t a = 0
              · simp only [hta, ↓reduceIte] at hx
                by_cases htb : t b = 0
                · simp only [htb, ↓reduceIte]
                  exact s.chain.monotone hab hx
                · simp only [htb, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨s.init_le a x hx, ?_⟩
                  by_cases hlast : x = Fin.last (n + 1)
                  · exact Or.inr hlast
                  · left
                    have hx' : x = (x.castPred hlast).castSucc :=
                      (Fin.castSucc_castPred x hlast).symm
                    rw [hx'] at hx ⊢
                    exact Fin.castSucc_le_castSucc_iff.mpr
                      ((le_lastNonLast n (s.chain a) (s.exists_nonLast a) hx).trans
                        (s.coord_mono hab))
              · have htb : t b ≠ 0 := by
                  intro h0
                  exact hta (le_antisymm (h0 ▸ t.monotone hab) (Fin.zero_le _))
                simp only [hta, htb, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                refine ⟨hx.1, hx.2.imp (fun h ↦ le_trans h ?_) id⟩
                exact Fin.castSucc_le_castSucc_iff.mpr (s.coord_mono hab) }
        chain_zero := by
          dsimp only [OrderHom.coe_mk]
          split_ifs
          · exact s.chain_zero
          · ext x
            rw [s.coord_zero]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨h1, h2 | h2⟩
              · exact Or.inl (le_antisymm h2 h1)
              · exact Or.inr h2
            · rintro (rfl | rfl)
              · exact ⟨le_refl _, Or.inl (le_refl _)⟩
              · exact ⟨Fin.le_last _, Or.inr rfl⟩
        init_le := fun a x hx ↦ by
          dsimp only [OrderHom.coe_mk] at hx
          split_ifs at hx
          · exact s.init_le a x hx
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact hx.1 }
  naturality U V α := by
    apply ConcreteCategory.hom_ext; intro p
    apply ULift.ext
    let s := p.1.down
    let t := (SSet.stdSimplex.objEquiv p.2).toOrderHom
    have hcoord_h : ∀ a : Fin (U.unop.len + 1),
        lastNonLast n (if t a = 0 then s.chain a
          else Finset.univ.filter fun x : Fin (n + 2) ↦
            s.init.castSucc ≤ x ∧ (x ≤ (s.coord a).castSucc ∨ x = Fin.last (n + 1)))
          (by
            split_ifs
            · exact s.exists_nonLast a
            · exact ⟨s.init, by simp [Fin.castSucc_le_castSucc_iff.mpr (s.init_le_coord a)]⟩) =
          s.coord a := by
      intro a
      split_ifs
      · rfl
      · apply le_antisymm
        · apply lastNonLast_le_of_forall
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm.2 with hle | hlast
          · exact Fin.castSucc_le_castSucc_iff.mp hle
          · exact absurd hlast (Fin.castSucc_ne_last m)
        · apply le_lastNonLast
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.castSucc_le_castSucc_iff.mpr (s.init_le_coord a), Or.inl (le_refl _)⟩
    apply RightMappingCubeSimplexData.ext
    · exact (hcoord_h (α.unop.toOrderHom 0)).symm
    · ext a x
      change (x ∈ if t (α.unop.toOrderHom a) = 0 then
          (s.chain (α.unop.toOrderHom a)).filter (fun y ↦ (s.coord (α.unop.toOrderHom 0)).castSucc ≤ y)
        else Finset.univ.filter fun y : Fin (n + 2) ↦
          (s.coord (α.unop.toOrderHom 0)).castSucc ≤ y ∧
            (y ≤ ((s.map α.unop).coord a).castSucc ∨ y = Fin.last (n + 1))) ↔ _
      rw [s.map_coord α.unop a]
      have hinit_h :
          lastNonLast n (if t (α.unop.toOrderHom 0) = 0 then s.chain (α.unop.toOrderHom 0)
            else Finset.univ.filter fun y : Fin (n + 2) ↦
              s.init.castSucc ≤ y ∧ (y ≤ (s.coord (α.unop.toOrderHom 0)).castSucc ∨ y = Fin.last (n + 1)))
            (by
              split_ifs
              · exact s.exists_nonLast _
              · exact ⟨s.init, by simp [Fin.castSucc_le_castSucc_iff.mpr (s.init_le_coord _)]⟩) =
          s.coord (α.unop.toOrderHom 0) :=
        hcoord_h (α.unop.toOrderHom 0)
      change _ ↔ x ∈ (if t (α.unop.toOrderHom a) = 0 then s.chain (α.unop.toOrderHom a)
          else Finset.univ.filter fun y : Fin (n + 2) ↦
            s.init.castSucc ≤ y ∧ (y ≤ (s.coord (α.unop.toOrderHom a)).castSucc ∨ y = Fin.last (n + 1))).filter
        (fun y ↦ (lastNonLast n (if t (α.unop.toOrderHom 0) = 0 then s.chain (α.unop.toOrderHom 0)
          else Finset.univ.filter fun z : Fin (n + 2) ↦
            s.init.castSucc ≤ z ∧ (z ≤ (s.coord (α.unop.toOrderHom 0)).castSucc ∨ z = Fin.last (n + 1))) _).castSucc ≤ y)
      rw [hinit_h]
      by_cases ht : t (α.unop.toOrderHom a) = 0
      · simp only [ht, ↓reduceIte]
      · simp only [ht, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle0 : s.init.castSucc ≤ (s.coord (α.unop.toOrderHom 0)).castSucc :=
          Fin.castSucc_le_castSucc_iff.mpr (s.init_le_coord _)
        constructor
        · intro hx; exact ⟨⟨le_trans hle0 hx.1, hx.2⟩, hx.1⟩
        · intro hx; exact ⟨hx.2, hx.1.2⟩

lemma rightMappingCubeHomotopy_zero (n : ℕ) :
    (MonoidalCategory.rightUnitor (rightMappingCubeObj.{u} n)).inv ≫
      (rightMappingCubeObj.{u} n ◁
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0) ≫
      rightMappingCubeHomotopy.{u} n = 𝟙 (rightMappingCubeObj.{u} n) := by
  apply NatTrans.ext; funext U
  apply ConcreteCategory.hom_ext; intro s
  apply ULift.ext
  apply RightMappingCubeSimplexData.ext
  · rfl
  · ext a x
    change x ∈ (if (0 : Fin 2) = 0 then s.down.chain a else
      Finset.univ.filter fun y : Fin (n + 2) ↦
        s.down.init.castSucc ≤ y ∧ (y ≤ (s.down.coord a).castSucc ∨ y = Fin.last (n + 1))) ↔ x ∈ s.down.chain a
    simp

lemma rightMappingCubeHomotopy_one (n : ℕ) :
    (MonoidalCategory.rightUnitor (rightMappingCubeObj.{u} n)).inv ≫
      (rightMappingCubeObj.{u} n ◁
        (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1) ≫
      rightMappingCubeHomotopy.{u} n =
      rightMappingCubeProj.{u}.app (SimplexCategory.mk n) ≫ rightMappingCubeSection.{u} n := by
  apply NatTrans.ext; funext U
  apply ConcreteCategory.hom_ext; intro s
  apply ULift.ext
  apply RightMappingCubeSimplexData.ext
  · exact s.down.coord_zero.symm
  · ext a x
    change x ∈ (if (1 : Fin 2) = 0 then s.down.chain a else
      Finset.univ.filter fun y : Fin (n + 2) ↦
        s.down.init.castSucc ≤ y ∧ (y ≤ (s.down.coord a).castSucc ∨ y = Fin.last (n + 1))) ↔
      x ∈ Finset.univ.filter fun y : Fin (n + 2) ↦
        (s.down.coord 0).castSucc ≤ y ∧ (y ≤ (s.down.coord a).castSucc ∨ y = Fin.last (n + 1))
    rw [s.down.coord_zero]
    simp

/-- For every `n : ℕ` and every Kan complex `K`, precomposition along `Q^n ⟶ Δ[n]` is a
bicategorical equivalence `(ihom Δ[n]).obj K ⟶ (ihom Q^n).obj K`. -/
theorem rightMappingCubeProj_pre_isBicategoricalEquivalence
    (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        ((MonoidalClosed.pre (rightMappingCubeProj.{u}.app (SimplexCategory.mk n))).app K) :
        internalHomQCat (Δ[n] : SSet.{u}) K inferInstance ⟶
          internalHomQCat (rightMappingCubeObj.{u} n) K inferInstance) := by
  let p : rightMappingCubeObj.{u} n ⟶ (Δ[n] : SSet.{u}) :=
    rightMappingCubeProj.{u}.app (SimplexCategory.mk n)
  let i := (MonoidalClosed.pre p).app K
  let r := (MonoidalClosed.pre (rightMappingCubeSection.{u} n)).app K
  have hir : i ≫ r = 𝟙 ((ihom (Δ[n] : SSet.{u})).obj K) := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [i, r]
    rw [MonoidalClosed.uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre p).app K),
      MonoidalClosed.uncurry_pre_app, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      rightMappingCubeSection_comp_proj]
    simp
  let B := (ihom (rightMappingCubeObj.{u} n)).obj K
  let H : B ⊗ (Δ[1] : SSet.{u}) ⟶ B :=
    MonoidalClosed.curry
      ((rightMappingCubeObj.{u} n ◁ (BraidedCategory.braiding B (Δ[1] : SSet.{u})).hom) ≫
        (MonoidalCategory.associator (rightMappingCubeObj.{u} n) (Δ[1] : SSet.{u}) B).inv ≫
        (rightMappingCubeHomotopy.{u} n ▷ B) ≫
        (ihom.ev (rightMappingCubeObj.{u} n)).app K)
  let edgeMap : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj B := MonoidalClosed.curry H
  have hedge_eval : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌),
      MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom B).obj B)).symm (edgeMap.app (op ⦋0⦌) v)) =
        (MonoidalCategory.rightUnitor B).inv ≫
          (B ◁ (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm v) ≫ H := by
    intro v
    rw [unitHomEquiv_symm_natural]
    dsimp only [edgeMap]
    rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let eFwd : SSet.Edge
      (SSet.unitHomEquiv ((ihom B).obj B) (MonoidalClosed.curry' (𝟙 B)))
      (SSet.unitHomEquiv ((ihom B).obj B) (MonoidalClosed.curry' (r ≫ i))) :=
    SSet.Edge.mk (SSet.yonedaEquiv edgeMap)
      (by
        apply (SSet.unitHomEquiv ((ihom B).obj B)).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry'_injective
        rw [MonoidalClosed.uncurry'_curry']
        have h0 : ((ihom B).obj B).δ 1 (SSet.yonedaEquiv edgeMap) =
            edgeMap.app (op ⦋0⦌) stdSimplex1Vertex0 := by
          have hs : stdSimplex1Vertex0 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
            apply SSet.stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
          rw [hs]
          exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm.trans (by simp [SSet.yonedaEquiv])
        rw [h0, hedge_eval]
        apply MonoidalClosed.uncurry_injective
        dsimp only [H]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        have hz := rightMappingCubeHomotopy_zero.{u} n
        ext U p
        rcases p with ⟨q, b⟩
        have hq := ConcreteCategory.congr_hom (NatTrans.congr_app hz U) q
        exact congrArg (fun x ↦ ((ihom.ev (rightMappingCubeObj.{u} n)).app K).app U (x, b)) hq)
      (by
        apply (SSet.unitHomEquiv ((ihom B).obj B)).symm.injective
        rw [Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry'_injective
        rw [MonoidalClosed.uncurry'_curry']
        have h1 : ((ihom B).obj B).δ 0 (SSet.yonedaEquiv edgeMap) =
            edgeMap.app (op ⦋0⦌) stdSimplex1Vertex1 := by
          have hs : stdSimplex1Vertex1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
            apply SSet.stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
          rw [hs]
          exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).symm.trans (by simp [SSet.yonedaEquiv])
        rw [h1, hedge_eval]
        apply MonoidalClosed.uncurry_injective
        dsimp only [H, r, i]
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_pre_app,
          ← Category.id_comp ((MonoidalClosed.pre (rightMappingCubeSection.{u} n)).app K),
          MonoidalClosed.uncurry_pre_app]
        have ho := rightMappingCubeHomotopy_one.{u} n
        ext U p
        rcases p with ⟨q, b⟩
        have hq := ConcreteCategory.congr_hom (NatTrans.congr_app ho U) q
        exact congrArg (fun x ↦ ((ihom.ev (rightMappingCubeObj.{u} n)).app K).app U (x, b)) hq)
  have heFwd : EdgeIsEquivalence eFwd := edgeIsEquivalence_of_kan ((ihom B).obj B) eFwd
  let QA := internalHomQCat (Δ[n] : SSet.{u}) K inferInstance
  let QB := internalHomQCat (rightMappingCubeObj.{u} n) K inferInstance
  let f : QA ⟶ QB := ObjectProperty.homMk i
  let g : QB ⟶ QA := ObjectProperty.homMk r
  let : Category (QA ⟶ QA) := SSet.QCat.bicategory.homCategory QA QA
  let : Category (QB ⟶ QB) := SSet.QCat.bicategory.homCategory QB QB
  have hfg : f ≫ g = 𝟙 QA := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hir
  let unit : 𝟙 QA ≅ f ≫ g := eqToIso hfg.symm
  let counit : g ≫ f ≅ 𝟙 QB :=
    (twoIsoOfInternalHomEquivalenceEdge (f := 𝟙 QB) (g := g ≫ f) eFwd heFwd).symm
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-! ## Section 2: The adjunction `Q_! ⊣ Q^*` -/

/-- The left Kan extension `Q_! : SSet ⥤ SSet` of `rightMappingCubeCosimplicial`. -/
noncomputable def rightMappingCubeLeft : SSet.{u} ⥤ SSet.{u} :=
  SSet.stdSimplex.leftKanExtension rightMappingCubeCosimplicial.{u}

/-- The right adjoint `Q^* : SSet ⥤ SSet` sending `K` to `⦋n⦌ᵒᵖ ↦ (Q^n ⟶ K)`. -/
noncomputable def rightMappingCubeRight : SSet.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} rightMappingCubeCosimplicial.{u}

/-- The adjunction `Q_! ⊣ Q^*`. -/
noncomputable def rightMappingCubeAdjunction :
    rightMappingCubeLeft.{u} ⊣ rightMappingCubeRight.{u} :=
  (Presheaf.restrictedULiftYonedaAdjunction.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit rightMappingCubeCosimplicial.{u}) :)

instance : rightMappingCubeLeft.{u}.IsLeftAdjoint :=
  rightMappingCubeAdjunction.isLeftAdjoint

instance : rightMappingCubeRight.{u}.IsRightAdjoint :=
  rightMappingCubeAdjunction.isRightAdjoint

/-- The natural isomorphism `stdSimplex ⋙ Q_! ≅ Q^•`. -/
noncomputable def rightMappingCubeLeftStdSimplexIso :
    SSet.stdSimplex.{u} ⋙ rightMappingCubeLeft.{u} ≅ rightMappingCubeCosimplicial.{u} :=
  (asIso (uliftYoneda.{u}.leftKanExtensionUnit rightMappingCubeCosimplicial.{u})).symm

instance : rightMappingCubeLeft.{u}.IsLeftKanExtension
    rightMappingCubeLeftStdSimplexIso.{u}.inv :=
  inferInstanceAs (Functor.IsLeftKanExtension _
    (uliftYoneda.{u}.leftKanExtensionUnit rightMappingCubeCosimplicial.{u}))

/-- The natural transformation `Q_! ⟶ 𝟭 SSet` extending `rightMappingCubeProj : Q^• ⟶ Δ^•`. -/
noncomputable def rightMappingCubeProjLeft :
    rightMappingCubeLeft.{u} ⟶ 𝟭 SSet.{u} :=
  Functor.descOfIsLeftKanExtension
    rightMappingCubeLeft.{u} rightMappingCubeLeftStdSimplexIso.{u}.inv
    (𝟭 SSet.{u}) rightMappingCubeProj.{u}

@[reassoc]
lemma rightMappingCubeProjLeft_stdSimplex (n : SimplexCategory) :
    (rightMappingCubeLeftStdSimplexIso.{u}.inv.app n) ≫
      rightMappingCubeProjLeft.{u}.app (SSet.stdSimplex.obj n) =
      rightMappingCubeProj.{u}.app n := by
  have h := Functor.descOfIsLeftKanExtension_fac
    rightMappingCubeLeft.{u} rightMappingCubeLeftStdSimplexIso.{u}.inv
    (𝟭 SSet.{u}) rightMappingCubeProj.{u}
  exact NatTrans.congr_app h n

/-- The mate `𝟭 SSet ⟶ Q^*` corresponding to `rightMappingCubeProjLeft : Q_! ⟶ 𝟭 SSet`. -/
noncomputable def rightMappingCubeProjRight :
    𝟭 SSet.{u} ⟶ rightMappingCubeRight.{u} where
  app K := rightMappingCubeAdjunction.homEquiv K K (rightMappingCubeProjLeft.{u}.app K)
  naturality K L f := by
    dsimp only [Functor.id_map]
    have h := congrArg (rightMappingCubeAdjunction.{u}.homEquiv K L)
      (rightMappingCubeProjLeft.{u}.naturality f)
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at h
    exact h

/-! ## Section 3: Exact simplicial isomorphism `rightMappingSpace ≅ Q^*(X ⟶[SSet] Y)` -/

section RightMappingSpaceIso

open scoped Classical

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

private lemma eqToHom_app_heq'' {A B : SSet.{u}} (e : A = B) (U : SimplexCategoryᵒᵖ)
    (x : A.obj U) : HEq ((eqToHom e).app U x) x := by
  subst e; rfl

private lemma map_app_heq_of_obj_eq'' {α : Type u} [LinearOrder α]
    (F : CategoryTheory.EnrichedFunctor SSet (CategoryTheory.SimplicialThickening α) C)
    {x₁ x₂ y₁ y₂ : CategoryTheory.SimplicialThickening α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (U : SimplexCategoryᵒᵖ)
    (p₁ : (x₁ ⟶[SSet] y₁).obj U) (p₂ : (x₂ ⟶[SSet] y₂).obj U)
    (hp : HEq p₁ p₂) :
    HEq ((F.map x₁ y₁).app U p₁) ((F.map x₂ y₂).app U p₂) := by
  subst hx; subst hy
  cases eq_of_heq hp
  rfl

private lemma path_nerve_heq_of_obj_eq' {α : Type u} [LinearOrder α]
    {x₁ x₂ y₁ y₂ : CategoryTheory.SimplicialThickening α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (U : SimplexCategoryᵒᵖ)
    (p₁ : (x₁ ⟶[SSet] y₁).obj U) (p₂ : (x₂ ⟶[SSet] y₂).obj U)
    (hI : ∀ a : Fin (U.unop.len + 1), (p₁.obj a).I = (p₂.obj a).I) :
    HEq p₁ p₂ := by
  subst hx; subst hy
  exact heq_of_eq (CategoryTheory.Functor.ext
    (fun a ↦ CategoryTheory.SimplicialThickening.Path.ext (hI a))
    (fun _ _ _ ↦ (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _))

/-- Convert a `k`-simplex of `Q^n` into a `k`-simplex of paths from `s.init.castSucc` to
`Fin.last (n + 1)` in `SimplicialThickening (ULift (Fin (n + 2)))`. -/
def RightMappingCubeSimplexData.toPathSimplex {n k : ℕ}
    (s : RightMappingCubeSimplexData n k) :
    (CategoryTheory.SimplicialThickening.mk (ULift.up s.init.castSucc) ⟶[SSet]
      extractionLast.{u} n).obj (op (SimplexCategory.mk k)) where
  obj a :=
    { I := {y : ULift.{u, 0} (Fin (n + 2)) | y.down ∈ s.chain a}
      left := s.init_mem a
      right := s.last_mem a
      left_le := fun y hy ↦ s.init_le a y.down hy
      le_right := fun y _ ↦ Fin.le_last y.down }
  map {_ _} f := ⟨⟨⟨fun _ hy ↦ s.chain.monotone (leOfHom f) hy⟩⟩⟩
  map_id _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
  map_comp _ _ := (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _

/-- Convert any `k`-simplex of paths from `i.castSucc` to `Fin.last (n + 1)` into a `k`-simplex
of `Q^n` by filtering above its initial `lastNonLast` coordinate. -/
def pathSimplexToRightMappingCube {n k : ℕ} (i : Fin (n + 1))
    (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      extractionLast.{u} n).obj (op (SimplexCategory.mk k))) :
    RightMappingCubeSimplexData n k :=
  let S0 : Finset (Fin (n + 2)) :=
    Finset.univ.filter fun x : Fin (n + 2) ↦ ULift.up.{u} x ∈ (p.obj 0).I
  have hS0 : ∃ m : Fin (n + 1), m.castSucc ∈ S0 :=
    ⟨i, by simp [S0]; exact (p.obj 0).left⟩
  let m := lastNonLast n S0 hS0
  { init := m
    chain :=
      { toFun := fun a ↦
          Finset.univ.filter fun x : Fin (n + 2) ↦
            ULift.up.{u} x ∈ (p.obj a).I ∧ m.castSucc ≤ x
        monotone' := fun a b hab x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨(p.map (homOfLE hab)).1.1.1 hx.1, hx.2⟩ }
    chain_zero := by
      ext x
      simp only [OrderHom.coe_mk, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hle⟩
        by_cases hlast : x = Fin.last (n + 1)
        · exact Or.inr hlast
        · left
          have hx' : x = (x.castPred hlast).castSucc := (Fin.castSucc_castPred x hlast).symm
          rw [hx'] at hx hle ⊢
          congr 1
          apply le_antisymm
          · exact le_lastNonLast n S0 hS0 (by simpa [S0] using hx)
          · exact Fin.castSucc_le_castSucc_iff.mp hle
      · rintro (rfl | rfl)
        · have hm := lastNonLast_mem n S0 hS0
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ⟨hm, le_refl _⟩
        · exact ⟨(p.obj 0).right, Fin.le_last _⟩
    init_le := fun a x hx ↦ by
      simp only [OrderHom.coe_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx.2 }

lemma pathSimplexToRightMappingCube_toPathSimplex {n k : ℕ}
    (s : RightMappingCubeSimplexData n k) :
    pathSimplexToRightMappingCube.{u} s.init s.toPathSimplex = s := by
  have hm :
      lastNonLast n
        (Finset.univ.filter fun x : Fin (n + 2) ↦
          ULift.up.{u} x ∈ (s.toPathSimplex.obj 0).I)
        ⟨s.init, by simp [RightMappingCubeSimplexData.toPathSimplex]; exact s.init_mem 0⟩ =
      s.init := by
    apply le_antisymm
    · apply lastNonLast_le_of_forall
      intro m hm'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        RightMappingCubeSimplexData.toPathSimplex] at hm'
      rw [s.chain_zero] at hm'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with h1 | h2
      · exact le_of_eq (Fin.castSucc_inj.mp h1)
      · exact absurd h2 (Fin.castSucc_ne_last m)
    · apply le_lastNonLast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        RightMappingCubeSimplexData.toPathSimplex]
      exact s.init_mem 0
  apply RightMappingCubeSimplexData.ext
  · exact hm
  · ext a x
    change x ∈ (Finset.univ.filter fun y : Fin (n + 2) ↦
      ULift.up.{u} y ∈ (s.toPathSimplex.obj a).I ∧ (lastNonLast n _ _).castSucc ≤ y) ↔
      x ∈ s.chain a
    rw [hm]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      RightMappingCubeSimplexData.toPathSimplex]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, s.init_le a x h⟩⟩

lemma pathSimplexToRightMappingCube_map {n k l : ℕ} (i : Fin (n + 1))
    (α : SimplexCategory.mk l ⟶ SimplexCategory.mk k)
    (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      extractionLast.{u} n).obj (op (SimplexCategory.mk k))) :
    pathSimplexToRightMappingCube.{u} i
        (((CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
          extractionLast.{u} n).map α.op) p) =
      (pathSimplexToRightMappingCube.{u} i p).map α := by
  let s := pathSimplexToRightMappingCube.{u} i p
  have hinit : (pathSimplexToRightMappingCube.{u} i
      (((CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
        extractionLast.{u} n).map α.op) p)).init =
      s.coord (α.toOrderHom 0) := by
    apply le_antisymm
    · refine lastNonLast_le_of_forall n _
        ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (p.obj (α.toOrderHom 0)).left⟩
        (fun m hm ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      by_cases hle : s.init ≤ m
      · apply le_lastNonLast
        change m.castSucc ∈ Finset.univ.filter fun x : Fin (n + 2) ↦
          ULift.up.{u} x ∈ (p.obj (α.toOrderHom 0)).I ∧ s.init.castSucc ≤ x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hm, Fin.castSucc_le_castSucc_iff.mpr hle⟩
      · exact le_trans (le_of_not_ge hle) (s.init_le_coord (α.toOrderHom 0))
    · refine lastNonLast_le_of_forall n _ _ (fun m hm ↦ ?_)
      simp only [s, pathSimplexToRightMappingCube, OrderHom.coe_mk,
        Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact le_lastNonLast n _
        ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (p.obj (α.toOrderHom 0)).left⟩
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1)
  apply RightMappingCubeSimplexData.ext
  · exact hinit
  · ext a x
    change x ∈ Finset.univ.filter (fun y : Fin (n + 2) ↦
        ULift.up.{u} y ∈ (p.obj (α.toOrderHom a)).I ∧
        (pathSimplexToRightMappingCube.{u} i
          (((CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
            extractionLast.{u} n).map α.op) p)).init.castSucc ≤ y) ↔
      x ∈ (s.chain (α.toOrderHom a)).filter fun y ↦ (s.coord (α.toOrderHom 0)).castSucc ≤ y
    rw [hinit]
    simp only [s, pathSimplexToRightMappingCube, OrderHom.coe_mk,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hle0 : s.init.castSucc ≤ (s.coord (α.toOrderHom 0)).castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (s.init_le_coord (α.toOrderHom 0))
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨⟨hx, le_trans hle0 hy⟩, hy⟩, fun ⟨⟨hx, _⟩, hy⟩ ↦ ⟨hx, hy⟩⟩

lemma pathSimplexToRightMappingCube_comp {n k : ℕ} (i j : Fin (n + 1))
    (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)).obj (op (SimplexCategory.mk k)))
    (q : (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc) ⟶[SSet]
      extractionLast.{u} n).obj (op (SimplexCategory.mk k))) :
    pathSimplexToRightMappingCube.{u} i
        ((CategoryTheory.eComp SSet
          (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
          (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
          (extractionLast.{u} n)).app (op (SimplexCategory.mk k)) (p, q)) =
      pathSimplexToRightMappingCube.{u} j q := by
  have hj_le_m : j ≤ (pathSimplexToRightMappingCube.{u} j q).init :=
    le_lastNonLast n _ ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (q.obj 0).left⟩
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (q.obj 0).left)
  have hinit :
      (pathSimplexToRightMappingCube.{u} i
        ((CategoryTheory.eComp SSet
          (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
          (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
          (extractionLast.{u} n)).app (op (SimplexCategory.mk k)) (p, q))).init =
      (pathSimplexToRightMappingCube.{u} j q).init := by
    apply le_antisymm
    · refine lastNonLast_le_of_forall n _
        ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (p.obj 0).left⟩
        (fun m hm ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases hm with hp | hq
      · have hmj : m.castSucc ≤ j.castSucc := (p.obj 0).le_right (ULift.up m.castSucc) hp
        exact le_trans (Fin.castSucc_le_castSucc_iff.mp hmj) hj_le_m
      · exact le_lastNonLast n _ ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (q.obj 0).left⟩
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hq)
    · refine lastNonLast_le_of_forall n _
        ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (q.obj 0).left⟩
        (fun m hm ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact le_lastNonLast n _ ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (p.obj 0).left⟩
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr hm)
  apply RightMappingCubeSimplexData.ext
  · exact hinit
  · ext a x
    have hinit' : lastNonLast n
        (Finset.univ.filter fun y : Fin (n + 2) ↦
          ULift.up.{u} y ∈ (((CategoryTheory.eComp SSet
            (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
            (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
            (extractionLast.{u} n)).app (op (SimplexCategory.mk k)) (p, q)).obj 0).I)
        ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (p.obj 0).left⟩ =
      lastNonLast n
        (Finset.univ.filter fun y : Fin (n + 2) ↦ ULift.up.{u} y ∈ (q.obj 0).I)
        ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (q.obj 0).left⟩ :=
      hinit
    dsimp only [pathSimplexToRightMappingCube, OrderHom.coe_mk]
    rw [hinit']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpq, hle⟩
      rcases hpq with hp | hq
      · have hxj : x ≤ j.castSucc := (p.obj a).le_right (ULift.up x) hp
        have hjm : j.castSucc ≤ (pathSimplexToRightMappingCube.{u} j q).init.castSucc :=
          Fin.castSucc_le_castSucc_iff.mpr hj_le_m
        have hx_eq : x = j.castSucc := le_antisymm hxj (le_trans hjm hle)
        exact ⟨hx_eq.symm ▸ (q.obj a).left, hle⟩
      · exact ⟨hq, hle⟩
    · rintro ⟨hq, hle⟩
      exact ⟨Or.inr hq, hle⟩

/-- Evaluating an `n`-simplex of `rightMappingSpace (SimplicialNerve C) x y` on `Q^n` yields
a simplicial map `Q^n ⟶ (X ⟶[SSet] Y)`. -/
noncomputable def rightMappingSpaceToQRightObj {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightMappingCubeObj.{u} n ⟶ (X ⟶[SSet] Y) where
  app U := ↾fun s ↦
    (eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
      (rightMappingSpaceSimplex_obj_castSucc C z s.down.init)
      (rightMappingSpaceSimplex_obj_last C z))).app U
      (((rightMappingSpaceSimplex C z).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} n)).app U s.down.toPathSimplex)
  naturality U V α := by
    apply ConcreteCategory.hom_ext; intro s
    let σ := rightMappingSpaceSimplex C z
    let s' := s.down.map α.unop
    have hle : s.down.init ≤ s'.init := s.down.init_le_coord (α.unop.toOrderHom 0)
    let pLeft :
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc) ⟶[SSet]
          CategoryTheory.SimplicialThickening.mk (ULift.up s'.init.castSucc)).obj V :=
      { obj := fun a ↦
          { I := {y : ULift.{u, 0} (Fin (n + 2)) |
              y.down ∈ s.down.chain (α.unop.toOrderHom a) ∧ y.down ≤ s'.init.castSucc}
            left := ⟨s.down.init_mem _, Fin.castSucc_le_castSucc_iff.mpr hle⟩
            right := ⟨s.down.chain.monotone (α.unop.toOrderHom.monotone (Fin.zero_le a))
              (lastNonLast_mem n _ (s.down.exists_nonLast _)), le_refl _⟩
            left_le := fun y hy ↦ s.down.init_le _ y.down hy.1
            le_right := fun y hy ↦ hy.2 }
        map := fun {a b} f ↦
          ⟨⟨⟨fun y hy ↦ ⟨s.down.chain.monotone
            (α.unop.toOrderHom.monotone (leOfHom f)) hy.1, hy.2⟩⟩⟩⟩
        map_id := fun _ ↦
          (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
        map_comp := fun _ _ ↦
          (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _ }
    have hcomp_path :
        ((CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc) ⟶[SSet]
          extractionLast.{u} n).map α) s.down.toPathSimplex =
        (CategoryTheory.eComp SSet
          (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
          (CategoryTheory.SimplicialThickening.mk (ULift.up s'.init.castSucc))
          (extractionLast.{u} n)).app V (pLeft, s'.toPathSimplex) := by
      refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦
        (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)
      apply CategoryTheory.SimplicialThickening.Path.ext
      ext y
      change y.down ∈ s.down.chain (α.unop.toOrderHom a) ↔
        (y.down ∈ s.down.chain (α.unop.toOrderHom a) ∧ y.down ≤ s'.init.castSucc) ∨
        y.down ∈ (s.down.chain (α.unop.toOrderHom a)).filter fun w ↦ s'.init.castSucc ≤ w
      simp only [Finset.mem_filter]
      constructor
      · intro hy
        rcases le_total y.down s'.init.castSucc with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    apply eq_of_heq
    have hL1 : HEq
        (((X ⟶[SSet] Y).map α)
          ((eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
            (rightMappingSpaceSimplex_obj_castSucc C z s.down.init)
            (rightMappingSpaceSimplex_obj_last C z))).app U
            ((σ.map _ _).app U s.down.toPathSimplex)))
        (((σ.obj (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc)) ⟶[SSet]
          σ.obj (extractionLast.{u} n)).map α)
            ((σ.map _ _).app U s.down.toPathSimplex)) := by
      let eHom : (σ.obj (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc)) ⟶[SSet]
          σ.obj (extractionLast.{u} n)) ⟶ (X ⟶[SSet] Y) :=
        eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (rightMappingSpaceSimplex_obj_castSucc C z s.down.init)
          (rightMappingSpaceSimplex_obj_last C z))
      have hnat := ConcreteCategory.congr_hom (eHom.naturality α)
        ((σ.map _ _).app U s.down.toPathSimplex)
      change HEq ((eHom.app U ≫ (X ⟶[SSet] Y).map α) _) _
      rw [← hnat]
      exact eqToHom_app_heq'' _ V _
    have hL2 :
        ((σ.obj (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc)) ⟶[SSet]
          σ.obj (extractionLast.{u} n)).map α)
          ((σ.map _ _).app U s.down.toPathSimplex) =
        (σ.map (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
          (extractionLast.{u} n)).app V
          (((CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc) ⟶[SSet]
            extractionLast.{u} n).map α) s.down.toPathSimplex) := by
      have hnat := ConcreteCategory.congr_hom
        ((σ.map (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
          (extractionLast.{u} n)).naturality α) s.down.toPathSimplex
      exact hnat.symm
    have hfac := rightMappingSpaceSimplex_map_factor_through_middle C z s.down.init s'.init
      V pLeft s'.toPathSimplex
    have hR : HEq
        ((eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (rightMappingSpaceSimplex_obj_castSucc C z s'.init)
          (rightMappingSpaceSimplex_obj_last C z))).app V
          ((σ.map (CategoryTheory.SimplicialThickening.mk (ULift.up s'.init.castSucc))
            (extractionLast.{u} n)).app V s'.toPathSimplex))
        ((σ.map (CategoryTheory.SimplicialThickening.mk (ULift.up s'.init.castSucc))
          (extractionLast.{u} n)).app V s'.toPathSimplex) :=
      eqToHom_app_heq'' _ V _
    exact (hL1.trans ((heq_of_eq (hL2.trans (by rw [hcomp_path]))).trans (hfac.trans hR.symm))).symm

/-- The canonical simplicial map `rightMappingSpace (SimplicialNerve C) x y ⟶ Q^*(X ⟶[SSet] Y)`. -/
noncomputable def rightMappingSpaceToQRight {X Y : C} :
    rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y) ⟶
      rightMappingCubeRight.{u}.obj (X ⟶[SSet] Y) where
  app U := ↾fun z ↦ ULift.up (rightMappingSpaceToQRightObj C z)
  naturality U V f := by
    apply ConcreteCategory.hom_ext; intro z
    apply ULift.ext
    apply NatTrans.ext; funext W
    apply ConcreteCategory.hom_ext; intro s
    let f' : SimplexCategory.mk V.unop.len ⟶ SimplexCategory.mk U.unop.len := f.unop
    have hmap := rightMappingSpaceSimplex_map C f' z
    let G := CategoryTheory.SimplicialThickening.functor (finalAdjoinHom f').toOrderHom.uliftMap
    let sPush := s.down.push f'
    have hGi : G.obj (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc)) =
        CategoryTheory.SimplicialThickening.mk (ULift.up sPush.init.castSucc) := by
      change CategoryTheory.SimplicialThickening.mk
        (ULift.up ((finalAdjoinHom f').toOrderHom s.down.init.castSucc)) = _
      congr 1; apply ULift.ext
      simp [finalAdjoinHom, finalAdjoinOrderHom, Fin.castSucc_ne_last, sPush,
        RightMappingCubeSimplexData.push]
    have hGl : G.obj (extractionLast.{u} V.unop.len) = extractionLast.{u} U.unop.len := by
      change CategoryTheory.SimplicialThickening.mk
        (ULift.up ((finalAdjoinHom f').toOrderHom (Fin.last (V.unop.len + 1)))) = _
      congr 1; apply ULift.ext
      simp [finalAdjoinHom, finalAdjoinOrderHom]
    have hGp : HEq
        ((CategoryTheory.nerveMap (CategoryTheory.SimplicialThickening.functorMap
          (finalAdjoinHom f').toOrderHom.uliftMap _ _)).app W s.down.toPathSimplex)
        sPush.toPathSimplex := by
      apply path_nerve_heq_of_obj_eq' hGi hGl W
      intro a
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        change ((finalAdjoinHom f').toOrderHom t.down) ∈
          (s.down.chain a).image (finalAdjoinOrderHom f')
        have ht' : t.down ∈ s.down.chain a := ht
        exact Finset.mem_image.mpr ⟨t.down, ht', rfl⟩
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
        refine ⟨ULift.up x, hx, ?_⟩
        apply ULift.ext
        rw [← hxy]
        rfl
    apply eq_of_heq
    have hL1 : HEq
        ((rightMappingSpaceToQRightObj C
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f z)).app W s)
        (((rightMappingSpaceSimplex C
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f z)).map
          (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
          (extractionLast.{u} V.unop.len)).app W s.down.toPathSimplex) :=
      eqToHom_app_heq'' _ W _
    have hL2 : HEq
        (((rightMappingSpaceSimplex C
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f z)).map
          (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
          (extractionLast.{u} V.unop.len)).app W s.down.toPathSimplex)
        ((((CategoryTheory.SimplicialNerve C).map (finalAdjoinHom f').op
          (rightMappingSpaceSimplex C z)).map
          (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
          (extractionLast.{u} V.unop.len)).app W s.down.toPathSimplex) := by
      have hmap' : rightMappingSpaceSimplex C
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f z) =
          (CategoryTheory.SimplicialNerve C).map (finalAdjoinHom f').op
            (rightMappingSpaceSimplex C z) := hmap
      rw [hmap']
    have hL3 : HEq
        ((((CategoryTheory.SimplicialNerve C).map (finalAdjoinHom f').op
          (rightMappingSpaceSimplex C z)).map
          (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
          (extractionLast.{u} V.unop.len)).app W s.down.toPathSimplex)
        (((rightMappingSpaceSimplex C z).map
          (CategoryTheory.SimplicialThickening.mk (ULift.up sPush.init.castSucc))
          (extractionLast.{u} U.unop.len)).app W sPush.toPathSimplex) :=
      map_app_heq_of_obj_eq'' C (rightMappingSpaceSimplex C z) hGi hGl W _ _ hGp
    have hR : HEq
        ((rightMappingSpaceToQRightObj C z).app W (ULift.up sPush))
        (((rightMappingSpaceSimplex C z).map
          (CategoryTheory.SimplicialThickening.mk (ULift.up sPush.init.castSucc))
          (extractionLast.{u} U.unop.len)).app W sPush.toPathSimplex) :=
      eqToHom_app_heq'' _ W _
    exact hL1.trans (hL2.trans (hL3.trans hR.symm))

private lemma comp_eqToHom_app_eq_of_heq {A F G : SSet.{u}} (f : A ⟶ F) (g : A ⟶ G)
    (h : F = G) (W : SimplexCategoryᵒᵖ) (x : A.obj W)
    (hfg : HEq (f.app W x) (g.app W x)) :
    (f ≫ eqToHom h).app W x = g.app W x := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact eq_of_heq hfg

private lemma qRightToEnrichedFunctor_map_comp_yyy {n : ℕ} {X Y : C}
    {v w z : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2)))}
    (hv : v.as.down = Fin.last (n + 1)) (hw : w.as.down = Fin.last (n + 1))
    (hz : z.as.down = Fin.last (n + 1)) (U : SimplexCategoryᵒᵖ) :
    (eqToHom (by simp [hv, hz] :
      (Y ⟶[SSet] Y) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
      ((CategoryTheory.eId SSet Y).app U PUnit.unit) =
    (CategoryTheory.eComp SSet
      (if v.as.down = Fin.last (n + 1) then Y else X)
      (if w.as.down = Fin.last (n + 1) then Y else X)
      (if z.as.down = Fin.last (n + 1) then Y else X)).app U
      ((eqToHom (by simp [hv, hw] :
          (Y ⟶[SSet] Y) =
          ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if w.as.down = Fin.last (n + 1) then Y else X)))).app U
          ((CategoryTheory.eId SSet Y).app U PUnit.unit),
        (eqToHom (by simp [hw, hz] :
          (Y ⟶[SSet] Y) =
          ((if w.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
          ((CategoryTheory.eId SSet Y).app U PUnit.unit)) := by
  have hcompY : (CategoryTheory.eComp SSet Y Y Y).app U
      ((CategoryTheory.eId SSet Y).app U PUnit.unit,
        (CategoryTheory.eId SSet Y).app U PUnit.unit) =
      (CategoryTheory.eId SSet Y).app U PUnit.unit :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (CategoryTheory.e_id_comp SSet Y Y) U)
      ((CategoryTheory.eId SSet Y).app U PUnit.unit)
  apply eq_of_heq
  have hL := eqToHom_app_heq''
    (by simp [hv, hz] :
      (Y ⟶[SSet] Y) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X))) U
    ((CategoryTheory.eId SSet Y).app U PUnit.unit)
  have haux : ∀ {A B D : C} (hA : Y = A) (hB : Y = B) (hD : Y = D),
      HEq ((CategoryTheory.eComp SSet A B D).app U
          ((eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hA hB)).app U
              ((CategoryTheory.eId SSet Y).app U PUnit.unit),
            (eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hB hD)).app U
              ((CategoryTheory.eId SSet Y).app U PUnit.unit)))
        ((CategoryTheory.eComp SSet Y Y Y).app U
          ((CategoryTheory.eId SSet Y).app U PUnit.unit,
            (CategoryTheory.eId SSet Y).app U PUnit.unit)) := by
    rintro _ _ _ rfl rfl rfl; rfl
  exact hL.trans ((heq_of_eq hcompY.symm).trans
    (haux (by simp [hv]) (by simp [hw]) (by simp [hz])).symm)

private lemma qRightToEnrichedFunctor_map_comp_xyy {n : ℕ} {X Y : C}
    (φ : rightMappingCubeObj.{u} n ⟶ (X ⟶[SSet] Y))
    {v w z : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2)))}
    (hv : v.as.down ≠ Fin.last (n + 1)) (hw : w.as.down = Fin.last (n + 1))
    (hz : z.as.down = Fin.last (n + 1)) (U : SimplexCategoryᵒᵖ)
    (p : (v ⟶[SSet] w).obj U) (q : (w ⟶[SSet] z).obj U) :
    let i : Fin (n + 1) := v.as.down.castPred hv
    have hv_eq : v = CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) := by
      cases v with | mk a => cases a with | up x =>
      exact congrArg CategoryTheory.SimplicialThickening.mk
        (ULift.ext (Fin.castSucc_castPred x hv).symm)
    have hw_eq : w = extractionLast.{u} n := by
      cases w with | mk a => cases a with | up x =>
      exact congrArg CategoryTheory.SimplicialThickening.mk (ULift.ext hw)
    have hz_eq : z = extractionLast.{u} n := by
      cases z with | mk a => cases a with | up x =>
      exact congrArg CategoryTheory.SimplicialThickening.mk (ULift.ext hz)
    (eqToHom (by simp [hv, hz] :
      (X ⟶[SSet] Y) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
      (φ.app U (ULift.up (pathSimplexToRightMappingCube.{u} i
        ((eqToHom (congrArg₂
          (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
            A ⟶[SSet] B) hv_eq hz_eq)).app U
          ((CategoryTheory.eComp SSet v w z).app U (p, q)))))) =
    (CategoryTheory.eComp SSet
      (if v.as.down = Fin.last (n + 1) then Y else X)
      (if w.as.down = Fin.last (n + 1) then Y else X)
      (if z.as.down = Fin.last (n + 1) then Y else X)).app U
      ((eqToHom (by simp [hv, hw] :
          (X ⟶[SSet] Y) =
          ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if w.as.down = Fin.last (n + 1) then Y else X)))).app U
          (φ.app U (ULift.up (pathSimplexToRightMappingCube.{u} i
            ((eqToHom (congrArg₂
              (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                A ⟶[SSet] B) hv_eq hw_eq)).app U p)))),
        (eqToHom (by simp [hw, hz] :
          (Y ⟶[SSet] Y) =
          ((if w.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
          ((CategoryTheory.eId SSet Y).app U PUnit.unit)) := by
  intro i hv_eq hw_eq hz_eq
  have hpq_eq :
      (eqToHom (congrArg₂
        (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
          A ⟶[SSet] B) hv_eq hz_eq)).app U
        ((CategoryTheory.eComp SSet v w z).app U (p, q)) =
      (eqToHom (congrArg₂
        (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
          A ⟶[SSet] B) hv_eq hw_eq)).app U p := by
    apply eq_of_heq
    have h1 := eqToHom_app_heq''
      (congrArg₂ (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
        A ⟶[SSet] B) hv_eq hz_eq) U
      ((CategoryTheory.eComp SSet v w z).app U (p, q))
    have h2 := eqToHom_app_heq''
      (congrArg₂ (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
        A ⟶[SSet] B) hv_eq hw_eq) U p
    refine h1.trans ((path_nerve_heq_of_obj_eq' rfl (hz_eq.trans hw_eq.symm) U _ _ ?_).trans h2.symm)
    intro a
    ext y
    change (y ∈ (p.obj a).I ∨ y ∈ (q.obj a).I) ↔ y ∈ (p.obj a).I
    constructor
    · rintro (hp | hq)
      · exact hp
      · have hyw : w.as ≤ y := (q.obj a).left_le y hq
        have hy_eq : y = w.as := by
          apply ULift.ext
          exact le_antisymm (hw ▸ Fin.le_last y.down) hyw
        rw [hy_eq]
        exact (p.obj a).right
    · exact Or.inl
  rw [hpq_eq]
  have hcompY : ∀ f : (X ⟶[SSet] Y).obj U,
      (CategoryTheory.eComp SSet X Y Y).app U
        (f, (CategoryTheory.eId SSet Y).app U PUnit.unit) = f := fun f ↦
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (CategoryTheory.e_comp_id SSet X Y) U) f
  apply eq_of_heq
  have hL := eqToHom_app_heq''
    (by simp [hv, hz] :
      (X ⟶[SSet] Y) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X))) U
    (φ.app U (ULift.up (pathSimplexToRightMappingCube.{u} i
      ((eqToHom (congrArg₂
        (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
          A ⟶[SSet] B) hv_eq hw_eq)).app U p))))
  have hR : ∀ {A B D : C} (hA : X = A) (hB : Y = B) (hD : Y = D)
      (f : (X ⟶[SSet] Y).obj U),
      HEq ((CategoryTheory.eComp SSet A B D).app U
          ((eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hA hB)).app U f,
            (eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hB hD)).app U
              ((CategoryTheory.eId SSet Y).app U PUnit.unit)))
        ((CategoryTheory.eComp SSet X Y Y).app U
          (f, (CategoryTheory.eId SSet Y).app U PUnit.unit)) := by
    rintro _ _ _ rfl rfl rfl _; rfl
  exact hL.trans ((heq_of_eq (hcompY _).symm).trans
    (hR (by simp [hv]) (by simp [hw]) (by simp [hz]) _).symm)

private lemma qRightToEnrichedFunctor_map_comp_xxy {n : ℕ} {X Y : C}
    (φ : rightMappingCubeObj.{u} n ⟶ (X ⟶[SSet] Y))
    {v w z : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2)))}
    (hv : v.as.down ≠ Fin.last (n + 1)) (hw : w.as.down ≠ Fin.last (n + 1))
    (hz : z.as.down = Fin.last (n + 1)) (U : SimplexCategoryᵒᵖ)
    (p : (v ⟶[SSet] w).obj U) (q : (w ⟶[SSet] z).obj U) :
    let i : Fin (n + 1) := v.as.down.castPred hv
    let j : Fin (n + 1) := w.as.down.castPred hw
    have hv_eq : v = CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) := by
      cases v with | mk a => cases a with | up x =>
      exact congrArg CategoryTheory.SimplicialThickening.mk
        (ULift.ext (Fin.castSucc_castPred x hv).symm)
    have hw_eq : w = CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc) := by
      cases w with | mk a => cases a with | up x =>
      exact congrArg CategoryTheory.SimplicialThickening.mk
        (ULift.ext (Fin.castSucc_castPred x hw).symm)
    have hz_eq : z = extractionLast.{u} n := by
      cases z with | mk a => cases a with | up x =>
      exact congrArg CategoryTheory.SimplicialThickening.mk (ULift.ext hz)
    (eqToHom (by simp [hv, hz] :
      (X ⟶[SSet] Y) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
      (φ.app U (ULift.up (pathSimplexToRightMappingCube.{u} i
        ((eqToHom (congrArg₂
          (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
            A ⟶[SSet] B) hv_eq hz_eq)).app U
          ((CategoryTheory.eComp SSet v w z).app U (p, q)))))) =
    (CategoryTheory.eComp SSet
      (if v.as.down = Fin.last (n + 1) then Y else X)
      (if w.as.down = Fin.last (n + 1) then Y else X)
      (if z.as.down = Fin.last (n + 1) then Y else X)).app U
      ((eqToHom (by simp [hv, hw] :
          (X ⟶[SSet] X) =
          ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if w.as.down = Fin.last (n + 1) then Y else X)))).app U
          ((CategoryTheory.eId SSet X).app U PUnit.unit),
        (eqToHom (by simp [hw, hz] :
          (X ⟶[SSet] Y) =
          ((if w.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
          (φ.app U (ULift.up (pathSimplexToRightMappingCube.{u} j
            ((eqToHom (congrArg₂
              (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                A ⟶[SSet] B) hw_eq hz_eq)).app U q))))) := by
  intro i j hv_eq hw_eq hz_eq
  let p' : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
    CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)).obj U :=
    (eqToHom (congrArg₂
      (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
        A ⟶[SSet] B) hv_eq hw_eq)).app U p
  let q' : (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc) ⟶[SSet]
    extractionLast.{u} n).obj U :=
    (eqToHom (congrArg₂
      (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
        A ⟶[SSet] B) hw_eq hz_eq)).app U q
  have hpq_comp :
      (eqToHom (congrArg₂
        (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
          A ⟶[SSet] B) hv_eq hz_eq)).app U
        ((CategoryTheory.eComp SSet v w z).app U (p, q)) =
      (CategoryTheory.eComp SSet
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))
        (extractionLast.{u} n)).app U (p', q') := by
    have haux :
        ∀ {v' w' z' : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2)))}
          (ev : v = v') (ew : w = w') (ez : z = z'),
          (eqToHom (congrArg₂
            (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
              A ⟶[SSet] B) ev ez)).app U
            ((CategoryTheory.eComp SSet v w z).app U (p, q)) =
          (CategoryTheory.eComp SSet v' w' z').app U
            ((eqToHom (congrArg₂
                (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                  A ⟶[SSet] B) ev ew)).app U p,
              (eqToHom (congrArg₂
                (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                  A ⟶[SSet] B) ew ez)).app U q) := by
      rintro _ _ _ rfl rfl rfl; rfl
    exact haux hv_eq hw_eq hz_eq
  rw [hpq_comp, pathSimplexToRightMappingCube_comp]
  have hcompX : ∀ f : (X ⟶[SSet] Y).obj U,
      (CategoryTheory.eComp SSet X X Y).app U
        ((CategoryTheory.eId SSet X).app U PUnit.unit, f) = f := fun f ↦
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (CategoryTheory.e_id_comp SSet X Y) U) f
  apply eq_of_heq
  have hL := eqToHom_app_heq''
    (by simp [hv, hz] :
      (X ⟶[SSet] Y) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X))) U
    (φ.app U (ULift.up (pathSimplexToRightMappingCube.{u} j q')))
  have hR : ∀ {A B D : C} (hA : X = A) (hB : X = B) (hD : Y = D)
      (f : (X ⟶[SSet] Y).obj U),
      HEq ((CategoryTheory.eComp SSet A B D).app U
          ((eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hA hB)).app U
              ((CategoryTheory.eId SSet X).app U PUnit.unit),
            (eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hB hD)).app U f))
        ((CategoryTheory.eComp SSet X X Y).app U
          ((CategoryTheory.eId SSet X).app U PUnit.unit, f)) := by
    rintro _ _ _ rfl rfl rfl _; rfl
  exact hL.trans ((heq_of_eq (hcompX _).symm).trans
    (hR (by simp [hv]) (by simp [hw]) (by simp [hz]) _).symm)

private lemma qRightToEnrichedFunctor_map_comp_xxx {n : ℕ} {X Y : C}
    {v w z : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2)))}
    (hv : v.as.down ≠ Fin.last (n + 1)) (hw : w.as.down ≠ Fin.last (n + 1))
    (hz : z.as.down ≠ Fin.last (n + 1)) (U : SimplexCategoryᵒᵖ) :
    (eqToHom (by simp [hv, hz] :
      (X ⟶[SSet] X) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
      ((CategoryTheory.eId SSet X).app U PUnit.unit) =
    (CategoryTheory.eComp SSet
      (if v.as.down = Fin.last (n + 1) then Y else X)
      (if w.as.down = Fin.last (n + 1) then Y else X)
      (if z.as.down = Fin.last (n + 1) then Y else X)).app U
      ((eqToHom (by simp [hv, hw] :
          (X ⟶[SSet] X) =
          ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if w.as.down = Fin.last (n + 1) then Y else X)))).app U
          ((CategoryTheory.eId SSet X).app U PUnit.unit),
        (eqToHom (by simp [hw, hz] :
          (X ⟶[SSet] X) =
          ((if w.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
            (if z.as.down = Fin.last (n + 1) then Y else X)))).app U
          ((CategoryTheory.eId SSet X).app U PUnit.unit)) := by
  have hcompX : (CategoryTheory.eComp SSet X X X).app U
      ((CategoryTheory.eId SSet X).app U PUnit.unit,
        (CategoryTheory.eId SSet X).app U PUnit.unit) =
      (CategoryTheory.eId SSet X).app U PUnit.unit :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (CategoryTheory.e_id_comp SSet X X) U)
      ((CategoryTheory.eId SSet X).app U PUnit.unit)
  apply eq_of_heq
  have hL := eqToHom_app_heq''
    (by simp [hv, hz] :
      (X ⟶[SSet] X) =
      ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
        (if z.as.down = Fin.last (n + 1) then Y else X))) U
    ((CategoryTheory.eId SSet X).app U PUnit.unit)
  have haux : ∀ {A B D : C} (hA : X = A) (hB : X = B) (hD : X = D),
      HEq ((CategoryTheory.eComp SSet A B D).app U
          ((eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hA hB)).app U
              ((CategoryTheory.eId SSet X).app U PUnit.unit),
            (eqToHom (congrArg₂ (fun X Y : C ↦ X ⟶[SSet] Y) hB hD)).app U
              ((CategoryTheory.eId SSet X).app U PUnit.unit)))
        ((CategoryTheory.eComp SSet X X X).app U
          ((CategoryTheory.eId SSet X).app U PUnit.unit,
            (CategoryTheory.eId SSet X).app U PUnit.unit)) := by
    rintro _ _ _ rfl rfl rfl; rfl
  exact hL.trans ((heq_of_eq hcompX.symm).trans
    (haux (by simp [hv]) (by simp [hw]) (by simp [hz])).symm)

/-- Helper: given a simplicial map `φ : Q^n ⟶ (X ⟶[SSet] Y)`, build the corresponding
`(n + 1)`-simplex of `SimplicialNerve C`. -/
noncomputable def qRightToEnrichedFunctor {n : ℕ} {X Y : C}
    (φ : rightMappingCubeObj.{u} n ⟶ (X ⟶[SSet] Y)) :
    (CategoryTheory.SimplicialNerve C).obj (op (SimplexCategory.mk (n + 1))) where
  obj v := if v.as.down = Fin.last (n + 1) then Y else X
  map v w :=
    { app := fun U ↦ ↾fun p ↦
        if hw : w.as.down = Fin.last (n + 1) then
          if hv : v.as.down = Fin.last (n + 1) then
            (eqToHom (by simp [hv, hw] :
              (Y ⟶[SSet] Y) = ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                (if w.as.down = Fin.last (n + 1) then Y else X)))).app U
              ((CategoryTheory.eId SSet Y).app U PUnit.unit)
          else
            let i : Fin (n + 1) := v.as.down.castPred hv
            have hv_eq : v = CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) := by
              cases v with | mk a =>
              cases a with | up x =>
              exact congrArg CategoryTheory.SimplicialThickening.mk
                (ULift.ext (Fin.castSucc_castPred x hv).symm)
            have hw_eq : w = extractionLast.{u} n := by
              cases w with | mk a =>
              cases a with | up x =>
              exact congrArg CategoryTheory.SimplicialThickening.mk (ULift.ext hw)
            let p' : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
              extractionLast.{u} n).obj U :=
              (eqToHom (congrArg₂
                (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                  A ⟶[SSet] B) hv_eq hw_eq)).app U p
            (eqToHom (by simp [hv, hw] :
              (X ⟶[SSet] Y) = ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                (if w.as.down = Fin.last (n + 1) then Y else X)))).app U
              (φ.app U (ULift.up (pathSimplexToRightMappingCube.{u} i p')))
        else
          have hv : v.as.down ≠ Fin.last (n + 1) := by
            intro hlast
            have hvw : v.as ≤ w.as := (p.obj 0).left_le _ (p.obj 0).right
            have hvw' : Fin.last (n + 1) ≤ w.as.down := hlast ▸ hvw
            exact hw (le_antisymm (Fin.le_last _) hvw')
          (eqToHom (by simp [hv, hw] :
            (X ⟶[SSet] X) = ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
              (if w.as.down = Fin.last (n + 1) then Y else X)))).app U
            ((CategoryTheory.eId SSet X).app U PUnit.unit)
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro p
        by_cases hw : w.as.down = Fin.last (n + 1)
        · by_cases hv : v.as.down = Fin.last (n + 1)
          · simp only [ConcreteCategory.comp_apply, hw, hv, ↓reduceDIte]
            let e : (Y ⟶[SSet] Y) ⟶
                ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                  (if w.as.down = Fin.last (n + 1) then Y else X)) :=
              eqToHom (by simp [hv, hw] :
                (Y ⟶[SSet] Y) =
                ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                  (if w.as.down = Fin.last (n + 1) then Y else X)))
            change e.app V ((CategoryTheory.eId SSet Y).app V PUnit.unit) =
              (((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                (if w.as.down = Fin.last (n + 1) then Y else X)).map α)
                (e.app U ((CategoryTheory.eId SSet Y).app U PUnit.unit))
            have hnat := ConcreteCategory.congr_hom (e.naturality α)
              ((CategoryTheory.eId SSet Y).app U PUnit.unit)
            simp only [ConcreteCategory.comp_apply] at hnat
            have heid := ConcreteCategory.congr_hom ((CategoryTheory.eId SSet Y).naturality α)
              PUnit.unit
            simp only [ConcreteCategory.comp_apply] at heid
            rw [← hnat]
            exact congrArg (e.app V) heid
          · simp only [ConcreteCategory.comp_apply, hw, hv, ↓reduceDIte]
            let i : Fin (n + 1) := v.as.down.castPred hv
            have hv_eq : v = CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) := by
              cases v with | mk a =>
              cases a with | up x =>
              exact congrArg CategoryTheory.SimplicialThickening.mk
                (ULift.ext (Fin.castSucc_castPred x hv).symm)
            have hw_eq : w = extractionLast.{u} n := by
              cases w with | mk a =>
              cases a with | up x =>
              exact congrArg CategoryTheory.SimplicialThickening.mk (ULift.ext hw)
            let p' : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
              extractionLast.{u} n).obj U :=
              (eqToHom (congrArg₂
                (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                  A ⟶[SSet] B) hv_eq hw_eq)).app U p
            have hp_nat :
                (eqToHom (congrArg₂
                  (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                    A ⟶[SSet] B) hv_eq hw_eq)).app V
                  (((v ⟶[SSet] w).map α) p) =
                ((CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
                  extractionLast.{u} n).map α) p' := by
              exact ConcreteCategory.congr_hom
                ((eqToHom (congrArg₂
                  (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                    A ⟶[SSet] B) hv_eq hw_eq)).naturality α) p
            let s0 : (rightMappingCubeObj.{u} n).obj U :=
              ULift.up (pathSimplexToRightMappingCube.{u} i p')
            have hφ_nat := ConcreteCategory.congr_hom (φ.naturality α) s0
            simp only [ConcreteCategory.comp_apply] at hφ_nat
            let e : (X ⟶[SSet] Y) ⟶
                ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                  (if w.as.down = Fin.last (n + 1) then Y else X)) :=
              eqToHom (by simp [hv, hw] :
                (X ⟶[SSet] Y) =
                ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                  (if w.as.down = Fin.last (n + 1) then Y else X)))
            let ep : (v ⟶[SSet] w) ⟶
                (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
                  extractionLast.{u} n) :=
              eqToHom (congrArg₂
                (fun A B : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2))) ↦
                  A ⟶[SSet] B) hv_eq hw_eq)
            have heq_nat := ConcreteCategory.congr_hom (e.naturality α) (φ.app U s0)
            simp only [ConcreteCategory.comp_apply] at heq_nat
            change e.app V (φ.app V (ULift.up (pathSimplexToRightMappingCube.{u} i
                (ep.app V (((v ⟶[SSet] w).map α) p))))) =
              (((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                (if w.as.down = Fin.last (n + 1) then Y else X)).map α)
                (e.app U (φ.app U s0))
            rw [← heq_nat]
            congr 1
            rw [hp_nat]
            have hmap := pathSimplexToRightMappingCube_map.{u} i α.unop p'
            change φ.app V (ULift.up (pathSimplexToRightMappingCube.{u} i
                (((CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
                  extractionLast.{u} n).map α.unop.op) p'))) = _
            rw [hmap]
            exact hφ_nat
        · have hv : v.as.down ≠ Fin.last (n + 1) := by
            intro hlast
            have hvw : v.as ≤ w.as := (p.obj 0).left_le _ (p.obj 0).right
            exact hw (le_antisymm (Fin.le_last _) (hlast ▸ hvw))
          simp only [ConcreteCategory.comp_apply, hw, ↓reduceDIte]
          let e : (X ⟶[SSet] X) ⟶
              ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                (if w.as.down = Fin.last (n + 1) then Y else X)) :=
            eqToHom (by simp [hv, hw] :
              (X ⟶[SSet] X) =
              ((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
                (if w.as.down = Fin.last (n + 1) then Y else X)))
          change e.app V ((CategoryTheory.eId SSet X).app V PUnit.unit) =
            (((if v.as.down = Fin.last (n + 1) then Y else X) ⟶[SSet]
              (if w.as.down = Fin.last (n + 1) then Y else X)).map α)
              (e.app U ((CategoryTheory.eId SSet X).app U PUnit.unit))
          have hnat := ConcreteCategory.congr_hom (e.naturality α)
            ((CategoryTheory.eId SSet X).app U PUnit.unit)
          simp only [ConcreteCategory.comp_apply] at hnat
          have heid := ConcreteCategory.congr_hom ((CategoryTheory.eId SSet X).naturality α)
            PUnit.unit
          simp only [ConcreteCategory.comp_apply] at heid
          rw [← hnat]
          exact congrArg (e.app V) heid }
  map_id v := by
    apply NatTrans.ext; funext U
    apply ConcreteCategory.hom_ext; intro u
    cases u
    by_cases hv : v.as.down = Fin.last (n + 1)
    · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
        hv, ↓reduceDIte]
      apply eq_of_heq
      have h1 : HEq
          ((CategoryTheory.eId SSet (if v.as.down = Fin.last (n + 1) then Y else X)).app U
            PUnit.unit)
          ((CategoryTheory.eId SSet Y).app U PUnit.unit) := by
        have hobj : (if v.as.down = Fin.last (n + 1) then Y else X) = Y := by simp [hv]
        rw [hobj]
      exact (eqToHom_app_heq'' _ U _).trans h1.symm
    · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
        hv, ↓reduceDIte]
      apply eq_of_heq
      have h1 : HEq
          ((CategoryTheory.eId SSet (if v.as.down = Fin.last (n + 1) then Y else X)).app U
            PUnit.unit)
          ((CategoryTheory.eId SSet X).app U PUnit.unit) := by
        have hobj : (if v.as.down = Fin.last (n + 1) then Y else X) = X := by simp [hv]
        rw [hobj]
      exact (eqToHom_app_heq'' _ U _).trans h1.symm
  map_comp v w z := by
    apply NatTrans.ext; funext U
    apply ConcreteCategory.hom_ext; intro pq
    rcases pq with ⟨p, q⟩
    by_cases hz : z.as.down = Fin.last (n + 1)
    · by_cases hw : w.as.down = Fin.last (n + 1)
      · by_cases hv : v.as.down = Fin.last (n + 1)
        · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
            hz, hw, hv, ↓reduceDIte]
          exact qRightToEnrichedFunctor_map_comp_yyy C hv hw hz U
        · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
            hz, hw, hv, ↓reduceDIte]
          exact qRightToEnrichedFunctor_map_comp_xyy C φ hv hw hz U p q
      ·
        have hv : v.as.down ≠ Fin.last (n + 1) := by
          intro hlast
          have hvw : v.as ≤ w.as := (p.obj 0).left_le _ (p.obj 0).right
          exact hw (le_antisymm (Fin.le_last _) (hlast ▸ hvw))
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
          hz, hw, hv, ↓reduceDIte]
        exact qRightToEnrichedFunctor_map_comp_xxy C φ hv hw hz U p q
    ·
      have hw : w.as.down ≠ Fin.last (n + 1) := by
        intro hlast
        have hwz : w.as ≤ z.as := (q.obj 0).left_le _ (q.obj 0).right
        exact hz (le_antisymm (Fin.le_last _) (hlast ▸ hwz))
      have hv : v.as.down ≠ Fin.last (n + 1) := by
        intro hlast
        have hvw : v.as ≤ w.as := (p.obj 0).left_le _ (p.obj 0).right
        exact hw (le_antisymm (Fin.le_last _) (hlast ▸ hvw))
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
        hz, hw, ↓reduceDIte]
      exact qRightToEnrichedFunctor_map_comp_xxx C hv hw hz U

private lemma yonedaEquiv_stdSimplex_map_comp'' {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (g : SSet.stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ g) = X.map f.op (SSet.yonedaEquiv g) := by
  have hnat := ConcreteCategory.congr_hom (g.naturality f.op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 n))
  have hstep :
      (SSet.stdSimplex.map f).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
      (SSet.stdSimplex.obj n).map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 n)) := by
    change ULift.up (𝟙 m ≫ f) = ULift.up (f ≫ 𝟙 n)
    simp
  change g.app (op m) ((SSet.stdSimplex.map f).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    X.map f.op (g.app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)))
  rw [hstep]
  exact hnat

/-- Pack any `(n + 1)`-simplex `σ` of `SimplicialNerve C` whose cone vertex is `Y` and whose
last face is constant at `X` into an `n`-simplex of `rightMappingSpace (SimplicialNerve C) x y`. -/
noncomputable def mkRightMappingSpaceSimplex {n : ℕ} {X Y : C}
    (σ : (CategoryTheory.SimplicialNerve C).obj (op (SimplexCategory.mk (n + 1))))
    (hlast : (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1))
        (Fin.last (n + 1))).op σ = coherentNerveVertex C Y)
    (hface : (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.δ (Fin.last (n + 1))).op σ =
      (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.const (SimplexCategory.mk n) (SimplexCategory.mk 0) 0).op
        (coherentNerveVertex C X)) :
    (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)) := by
  let j : simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      (CategoryTheory.SimplicialNerve C).op :=
    (rightConeUnderStdSimplexIso n).hom ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm σ)
  have hj_left :
      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ j =
        SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    dsimp only [j]
    rw [← Category.assoc, simplicialJoinLeftInclusion_rightConeUnderStdSimplexIso]
    rw [yonedaEquiv_stdSimplex_map_comp'', Equiv.apply_symm_apply]
    apply SSet.opObjEquiv.injective
    have hrev : SimplexCategory.rev.map
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1)) 0) =
        SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1))
          (Fin.last (n + 1)) := by
      ext a; fin_cases a; simp [SimplexCategory.const, Fin.rev]
    change (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.rev.map
          (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1)) 0)).op σ =
      coherentNerveVertex C Y
    rw [hrev]
    exact hlast
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op
  let a₀ := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let φ := fixedBaseDayConvolutionMapOfJoin j
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y)) hj_left
  let uUnder : (Δ[n] : SSet.{u}) ⟶
      underSlice (CategoryTheory.SimplicialNerve C).op (coherentNerveOppositeVertex C Y) :=
    (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a₀).symm φ
  let u : (overSlice (CategoryTheory.SimplicialNerve C) (coherentNerveVertex C Y)).obj
      (op (SimplexCategory.mk n)) :=
    SSet.opObjEquiv.symm (SSet.yonedaEquiv uUnder)
  have hu_proj :
      SSet.yonedaEquiv.symm u ≫
        overSliceProjection (CategoryTheory.SimplicialNerve C) (coherentNerveVertex C Y) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm (coherentNerveVertex C X) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hcone :
        uUnder ≫ underSliceProjection (CategoryTheory.SimplicialNerve C).op
          (coherentNerveOppositeVertex C Y) =
        simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ j := by
      rw [underSliceProjection_comp_eq_fixedBaseCone]
      dsimp only [uUnder]
      rw [Equiv.apply_symm_apply]
      dsimp only [φ, fixedBaseDayConvolutionMapOfJoin]
      change simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        forgetAugmentation.map (augmentedJoinMapOfUnderlying _ _ _ j) = _
      rw [forgetAugmentation_augmentedJoinMapOfUnderlying]
    have hproj_app :
        (overSliceProjection (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n)) u =
        SSet.opObjEquiv (SSet.yonedaEquiv
          (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ j)) := by
      have hc := congrArg (fun k ↦ k.app (op (SimplexCategory.mk n)) (identitySimplex n)) hcone
      unfold overSliceProjection u
      change SSet.opObjEquiv
        ((underSliceProjection (CategoryTheory.SimplicialNerve C).op
          (coherentNerveOppositeVertex C Y)).app (op (SimplexCategory.mk n))
          (SSet.yonedaEquiv uUnder)) = _
      exact congrArg SSet.opObjEquiv hc
    rw [hproj_app]
    dsimp only [j]
    rw [← Category.assoc, simplicialJoinRightInclusion_rightConeUnderStdSimplexIso]
    rw [yonedaEquiv_stdSimplex_map_comp'', Equiv.apply_symm_apply]
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2))) =
        SimplexCategory.δ (Fin.last (n + 1)) := by
      ext a; simp [SimplexCategory.δ, Fin.succAbove_last, Fin.rev]; omega
    change (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2)))).op σ = _
    rw [hrev]
    refine hface.trans ?_
    have hterm : SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) =
        SSet.stdSimplex.map (SimplexCategory.const (SimplexCategory.mk n)
          (SimplexCategory.mk 0) 0) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, yonedaEquiv_stdSimplex_map_comp'', Equiv.apply_symm_apply]
  exact SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm u)
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) hu_proj)

lemma rightMappingSpaceSimplex_mkRightMappingSpaceSimplex {n : ℕ} {X Y : C}
    (σ : (CategoryTheory.SimplicialNerve C).obj (op (SimplexCategory.mk (n + 1))))
    (hlast : (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1))
        (Fin.last (n + 1))).op σ = coherentNerveVertex C Y)
    (hface : (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.δ (Fin.last (n + 1))).op σ =
      (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.const (SimplexCategory.mk n) (SimplexCategory.mk 0) 0).op
        (coherentNerveVertex C X)) :
    rightMappingSpaceSimplex C (mkRightMappingSpaceSimplex C σ hlast hface) = σ := by
  unfold rightMappingSpaceSimplex mkRightMappingSpaceSimplex
  dsimp only
  rw [← SSet.yonedaEquiv_comp]
  unfold rightMappingSpaceToOverSlice
  rw [pullback.lift_fst, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  erw [Equiv.symm_apply_apply]
  dsimp only [fixedBaseDayConvolutionMapOfJoin, id_eq]
  erw [Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply]
  dsimp only [id_eq]
  have hf := forgetAugmentation_augmentedJoinMapOfUnderlying Δ[0] Δ[n] (SimplicialNerve C).op
    ((rightConeUnderStdSimplexIso n).hom ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm σ))
  erw [hf]
  rw [Iso.inv_hom_id_assoc]
  change SSet.opObjEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm σ))) = σ
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Degreewise inverse `Q^*(X ⟶[SSet] Y)_n → rightMappingSpace_n`. -/
noncomputable def qRightToRightMappingSpaceObj {n : ℕ} {X Y : C}
    (φ : rightMappingCubeObj.{u} n ⟶ (X ⟶[SSet] Y)) :
    (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)) :=
  mkRightMappingSpaceSimplex C (qRightToEnrichedFunctor C φ)
    (by
      refine CategoryTheory.EnrichedFunctor.ext SSet (fun v ↦ ?_) (fun v w ↦ ?_)
      · have hv : v = CategoryTheory.SimplicialThickening.mk (ULift.up (0 : Fin 1)) := by
          cases v with | mk a => cases a with | up x => fin_cases x; rfl
        subst hv
        change (if Fin.last (n + 1) = Fin.last (n + 1) then Y else X) = Y
        simp
      · apply NatTrans.ext; funext U
        apply ConcreteCategory.hom_ext; intro p
        have hv : v = CategoryTheory.SimplicialThickening.mk (ULift.up (0 : Fin 1)) := by
          cases v with | mk a => cases a with | up x => fin_cases x; rfl
        have hw : w = CategoryTheory.SimplicialThickening.mk (ULift.up (0 : Fin 1)) := by
          cases w with | mk a => cases a with | up x => fin_cases x; rfl
        subst hv; subst hw
        apply eq_of_heq
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        refine (eqToHom_app_heq'' _ U _).trans ?_
        change HEq
          (((qRightToEnrichedFunctor C φ).map (extractionLast.{u} n) (extractionLast.{u} n)).app U
            _) _
        dsimp only [qRightToEnrichedFunctor]
        simp only [extractionLast, ↓reduceDIte]
        refine (eqToHom_app_heq'' _ U _).trans ?_
        rfl)
    (by
      refine CategoryTheory.EnrichedFunctor.ext SSet (fun v ↦ ?_) (fun v w ↦ ?_)
      · cases v with | mk a => cases a with | up x =>
        change (if (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom x = Fin.last (n + 1)
          then Y else X) = X
        simp [SimplexCategory.δ, Fin.succAbove_last, Fin.castSucc_ne_last]
      · apply NatTrans.ext; funext U
        apply ConcreteCategory.hom_ext; intro p
        cases v with | mk a => cases a with | up x =>
        cases w with | mk b => cases b with | up y =>
        have hxw : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom x ≠ Fin.last (n + 1) := by
          simp [SimplexCategory.δ, Fin.succAbove_last, Fin.castSucc_ne_last]
        have hyw : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom y ≠ Fin.last (n + 1) := by
          simp [SimplexCategory.δ, Fin.succAbove_last, Fin.castSucc_ne_last]
        apply eq_of_heq
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        refine (eqToHom_app_heq'' _ U _).trans ?_
        have hL : HEq
            ((((CategoryTheory.SimplicialNerve C).map
              (SimplexCategory.δ (Fin.last (n + 1))).op (qRightToEnrichedFunctor C φ)).map
                (CategoryTheory.SimplicialThickening.mk (ULift.up x))
                (CategoryTheory.SimplicialThickening.mk (ULift.up y))).app U p)
            ((CategoryTheory.eId SSet X).app U PUnit.unit) := by
          change HEq
            (((qRightToEnrichedFunctor C φ).map
              (CategoryTheory.SimplicialThickening.mk
                (ULift.up ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom x)))
              (CategoryTheory.SimplicialThickening.mk
                (ULift.up ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom y)))).app U _) _
          simp only [qRightToEnrichedFunctor, ConcreteCategory.hom_ofHom, hyw, ↓reduceDIte]
          exact eqToHom_app_heq'' _ U _
        exact hL)

private lemma rightMappingSpaceToQRightObj_app_heq {X Y : C} {n : ℕ}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj (op ⦋n⦌))
    (W : SimplexCategoryᵒᵖ) (s : RightMappingCubeSimplexData n W.unop.len) :
    HEq ((rightMappingSpaceToQRightObj C z).app W (ULift.up s))
      (((rightMappingSpaceSimplex C z).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.init.castSucc))
        (extractionLast.{u} n)).app W s.toPathSimplex) := by
  dsimp only [rightMappingSpaceToQRightObj]
  exact eqToHom_app_heq'' _ W _

private lemma rightMappingSpaceToQRight_app_injective_cone_aux {X Y : C} {n : ℕ}
    (z₁ z₂ : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj (op ⦋n⦌))
    (h' : rightMappingSpaceToQRightObj C z₁ = rightMappingSpaceToQRightObj C z₂)
    (i : Fin (n + 1)) (W : SimplexCategoryᵒᵖ)
    (s : RightMappingCubeSimplexData n W.unop.len)
    (pLeft : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      CategoryTheory.SimplicialThickening.mk (ULift.up s.init.castSucc)).obj W)
    (h_eq : ((rightMappingSpaceSimplex C z₁).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
      (rightMappingSpaceSimplex C z₁).obj (extractionLast.{u} n)) =
      ((rightMappingSpaceSimplex C z₂).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
      (rightMappingSpaceSimplex C z₂).obj (extractionLast.{u} n))) :
    ((rightMappingSpaceSimplex C z₁).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (extractionLast.{u} n) ≫ eqToHom h_eq).app W
      ((CategoryTheory.eComp SSet
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.init.castSucc))
        (extractionLast.{u} n)).app W (pLeft, s.toPathSimplex)) =
    ((rightMappingSpaceSimplex C z₂).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (extractionLast.{u} n)).app W
      ((CategoryTheory.eComp SSet
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.init.castSucc))
        (extractionLast.{u} n)).app W (pLeft, s.toPathSimplex)) := by
  have hfac1 := rightMappingSpaceSimplex_map_factor_through_middle C z₁ i s.init W
    pLeft s.toPathSimplex
  have hfac2 := rightMappingSpaceSimplex_map_factor_through_middle C z₂ i s.init W
    pLeft s.toPathSimplex
  have hφ : (rightMappingSpaceToQRightObj C z₁).app W (ULift.up.{u} s) =
      (rightMappingSpaceToQRightObj C z₂).app W (ULift.up.{u} s) := by
    rw [h']
  have heq_φ1 := rightMappingSpaceToQRightObj_app_heq C z₁ W s
  have heq_φ2 := rightMappingSpaceToQRightObj_app_heq C z₂ W s
  apply comp_eqToHom_app_eq_of_heq
  exact hfac1.trans (heq_φ1.symm.trans ((heq_of_eq hφ).trans (heq_φ2.trans hfac2.symm)))

private lemma rightMappingSpaceToQRight_app_injective_cone {X Y : C} {n : ℕ}
    (z₁ z₂ : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj (op ⦋n⦌))
    (h' : rightMappingSpaceToQRightObj C z₁ = rightMappingSpaceToQRightObj C z₂)
    (i : Fin (n + 1)) (W : SimplexCategoryᵒᵖ)
    (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      extractionLast.{u} n).obj W)
    (h_eq : ((rightMappingSpaceSimplex C z₁).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
      (rightMappingSpaceSimplex C z₁).obj (extractionLast.{u} n)) =
      ((rightMappingSpaceSimplex C z₂).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
      (rightMappingSpaceSimplex C z₂).obj (extractionLast.{u} n))) :
    ((rightMappingSpaceSimplex C z₁).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (extractionLast.{u} n) ≫ eqToHom h_eq).app W p =
    ((rightMappingSpaceSimplex C z₂).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (extractionLast.{u} n)).app W p := by
        let s := pathSimplexToRightMappingCube.{u} i p
        have hle : i ≤ s.init := le_lastNonLast n _
          ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (p.obj 0).left⟩
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (p.obj 0).left)
        let pLeft :
            (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
              CategoryTheory.SimplicialThickening.mk (ULift.up s.init.castSucc)).obj W :=
          { obj := fun a ↦
              { I := {t : ULift.{u, 0} (Fin (n + 2)) |
                  t ∈ (p.obj a).I ∧ t.down ≤ s.init.castSucc}
                left := ⟨(p.obj a).left, Fin.castSucc_le_castSucc_iff.mpr hle⟩
                right := ⟨(p.map (homOfLE (Fin.zero_le a))).1.1.1 (by
                  have hm := lastNonLast_mem n
                    (Finset.univ.filter fun w : Fin (n + 2) ↦
                      ULift.up.{u} w ∈ (p.obj 0).I)
                    ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (p.obj 0).left⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                  exact hm), le_refl _⟩
                left_le := fun t ht ↦ (p.obj a).left_le t ht.1
                le_right := fun t ht ↦ ht.2 }
            map := fun {a b} f ↦
              ⟨⟨⟨fun t ht ↦ ⟨(p.map f).1.1.1 ht.1, ht.2⟩⟩⟩⟩
            map_id := fun _ ↦
              (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _
            map_comp := fun _ _ ↦
              (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _ }
        have hp_fac :
            p = (CategoryTheory.eComp SSet
              (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
              (CategoryTheory.SimplicialThickening.mk (ULift.up s.init.castSucc))
              (extractionLast.{u} n)).app W (pLeft, s.toPathSimplex) := by
          refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦
            (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)
          apply CategoryTheory.SimplicialThickening.Path.ext
          ext t
          change t ∈ (p.obj a).I ↔
            (t ∈ (p.obj a).I ∧ t.down ≤ s.init.castSucc) ∨
            (t.down ∈ Finset.univ.filter fun w : Fin (n + 2) ↦
              ULift.up.{u} w ∈ (p.obj a).I ∧ s.init.castSucc ≤ w)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ht
            rcases le_total t.down s.init.castSucc with hle' | hle'
            · exact Or.inl ⟨ht, hle'⟩
            · exact Or.inr ⟨ht, hle'⟩
          · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
        rw [hp_fac]
        exact rightMappingSpaceToQRight_app_injective_cone_aux C z₁ z₂ h' i W s pLeft h_eq

private lemma rightMappingSpaceToQRight_app_injective_last {X Y : C} {n : ℕ}
    (z₁ z₂ : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj (op ⦋n⦌))
    (W : SimplexCategoryᵒᵖ)
    (p : (extractionLast.{u} n ⟶[SSet] extractionLast.{u} n).obj W)
    (h_eq : ((rightMappingSpaceSimplex C z₁).obj (extractionLast.{u} n) ⟶[SSet]
      (rightMappingSpaceSimplex C z₁).obj (extractionLast.{u} n)) =
      ((rightMappingSpaceSimplex C z₂).obj (extractionLast.{u} n) ⟶[SSet]
      (rightMappingSpaceSimplex C z₂).obj (extractionLast.{u} n))) :
    ((rightMappingSpaceSimplex C z₁).map (extractionLast.{u} n) (extractionLast.{u} n) ≫
      eqToHom h_eq).app W p =
    ((rightMappingSpaceSimplex C z₂).map (extractionLast.{u} n) (extractionLast.{u} n)).app W p := by
  have hp_eq : p = (CategoryTheory.eId SSet (extractionLast.{u} n)).app W PUnit.unit := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)
    apply CategoryTheory.SimplicialThickening.Path.ext
    ext t
    constructor
    · intro ht
      exact le_antisymm ((p.obj a).le_right t ht) ((p.obj a).left_le t ht)
    · rintro rfl; exact (p.obj a).left
  rw [hp_eq]
  apply comp_eqToHom_app_eq_of_heq
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((rightMappingSpaceSimplex C z₁).map_id (extractionLast.{u} n)) W) PUnit.unit
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((rightMappingSpaceSimplex C z₂).map_id (extractionLast.{u} n)) W) PUnit.unit
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
  rw [h1, h2]
  have ho1 := rightMappingSpaceSimplex_obj_last C z₁
  have ho2 := rightMappingSpaceSimplex_obj_last C z₂
  have heq1 : HEq ((CategoryTheory.eId SSet
      ((rightMappingSpaceSimplex C z₁).obj (extractionLast.{u} n))).app W PUnit.unit)
      ((CategoryTheory.eId SSet Y).app W PUnit.unit) := by rw [ho1]
  have heq2 : HEq ((CategoryTheory.eId SSet
      ((rightMappingSpaceSimplex C z₂).obj (extractionLast.{u} n))).app W PUnit.unit)
      ((CategoryTheory.eId SSet Y).app W PUnit.unit) := by rw [ho2]
  exact heq1.trans heq2.symm

private lemma rightMappingSpaceToQRight_app_injective_nonCone {X Y : C} {n : ℕ}
    (z₁ z₂ : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj (op ⦋n⦌))
    (i j : Fin (n + 1)) (W : SimplexCategoryᵒᵖ)
    (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
      CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)).obj W)
    (h_eq : ((rightMappingSpaceSimplex C z₁).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
      (rightMappingSpaceSimplex C z₁).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))) =
      ((rightMappingSpaceSimplex C z₂).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
      (rightMappingSpaceSimplex C z₂).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)))) :
    ((rightMappingSpaceSimplex C z₁).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)) ≫
      eqToHom h_eq).app W p =
    ((rightMappingSpaceSimplex C z₂).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))).app W p := by
  apply comp_eqToHom_app_eq_of_heq
  exact (rightMappingSpaceSimplex_map_nonCone_eq_eId C z₁ i j W p).trans
    (rightMappingSpaceSimplex_map_nonCone_eq_eId C z₂ i j W p).symm

private lemma rightMappingSpaceToQRight_app_injective_obj {X Y : C} {n : ℕ}
    (z₁ z₂ : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj (op ⦋n⦌))
    (v : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 2)))) :
    (rightMappingSpaceSimplex C z₁).obj v = (rightMappingSpaceSimplex C z₂).obj v := by
  rcases v with ⟨⟨x⟩⟩
  by_cases hx : x = Fin.last (n := n + 1)
  · subst hx
    exact (rightMappingSpaceSimplex_obj_last C z₁).trans
      (rightMappingSpaceSimplex_obj_last C z₂).symm
  · have hx' : x = (x.castPred hx).castSucc := (Fin.castSucc_castPred x hx).symm
    rw [hx']
    exact (rightMappingSpaceSimplex_obj_castSucc C z₁ (x.castPred hx)).trans
      (rightMappingSpaceSimplex_obj_castSucc C z₂ (x.castPred hx)).symm

private lemma enrichedFunctor_ext_of_lastCases {n : ℕ}
    (F₁ F₂ : (CategoryTheory.SimplicialNerve C).obj (op ⦋n + 1⦌))
    (h_obj : ∀ v, F₁.obj v = F₂.obj v)
    (h_ll : ∀ (W : SimplexCategoryᵒᵖ)
      (p : (extractionLast.{u} n ⟶[SSet] extractionLast.{u} n).obj W)
      (h_eq : (F₁.obj (extractionLast.{u} n) ⟶[SSet] F₁.obj (extractionLast.{u} n)) =
        (F₂.obj (extractionLast.{u} n) ⟶[SSet] F₂.obj (extractionLast.{u} n))),
      (F₁.map (extractionLast.{u} n) (extractionLast.{u} n) ≫ eqToHom h_eq).app W p =
      (F₂.map (extractionLast.{u} n) (extractionLast.{u} n)).app W p)
    (h_cl : ∀ (i : Fin (n + 1)) (W : SimplexCategoryᵒᵖ)
      (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
        extractionLast.{u} n).obj W)
      (h_eq : (F₁.obj (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
        F₁.obj (extractionLast.{u} n)) =
        (F₂.obj (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
        F₂.obj (extractionLast.{u} n))),
      (F₁.map (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (extractionLast.{u} n) ≫ eqToHom h_eq).app W p =
      (F₂.map (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (extractionLast.{u} n)).app W p)
    (h_cc : ∀ (i j : Fin (n + 1)) (W : SimplexCategoryᵒᵖ)
      (p : (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc) ⟶[SSet]
        CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)).obj W)
      (h_eq : (F₁.obj (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
        F₁.obj (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))) =
        (F₂.obj (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) ⟶[SSet]
        F₂.obj (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)))),
      (F₁.map (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc)) ≫ eqToHom h_eq).app W p =
      (F₂.map (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc))
        (CategoryTheory.SimplicialThickening.mk (ULift.up j.castSucc))).app W p) :
    F₁ = F₂ := by
  refine CategoryTheory.EnrichedFunctor.ext SSet h_obj (fun v w => ?_)
  rcases v with ⟨⟨x⟩⟩
  rcases w with ⟨⟨y⟩⟩
  have h_gen : ∀ (x y : Fin (n + 2))
      (h_eq : (F₁.obj (CategoryTheory.SimplicialThickening.mk (ULift.up x)) ⟶[SSet]
        F₁.obj (CategoryTheory.SimplicialThickening.mk (ULift.up y))) =
        (F₂.obj (CategoryTheory.SimplicialThickening.mk (ULift.up x)) ⟶[SSet]
        F₂.obj (CategoryTheory.SimplicialThickening.mk (ULift.up y)))),
      F₁.map (CategoryTheory.SimplicialThickening.mk (ULift.up x))
        (CategoryTheory.SimplicialThickening.mk (ULift.up y)) ≫ eqToHom h_eq =
      F₂.map (CategoryTheory.SimplicialThickening.mk (ULift.up x))
        (CategoryTheory.SimplicialThickening.mk (ULift.up y)) := by
    intro x y
    refine Fin.lastCases ?_ (fun j => ?_) y
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · intro h_eq
        apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro p
        exact h_ll W p h_eq
      · intro h_eq
        apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro p
        exact h_cl i W p h_eq
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · intro h_eq
        apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro p
        have hxy : Fin.last (n + 1) ≤ j.castSucc := (p.obj 0).left_le _ (p.obj 0).right
        exact absurd (le_antisymm (Fin.le_last _) hxy) (Fin.castSucc_ne_last j)
      · intro h_eq
        apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro p
        exact h_cc i j W p h_eq
  exact h_gen x y _

private lemma rightMappingSpaceToQRight_app_injective {X Y : C} (U : SimplexCategoryᵒᵖ) :
    Function.Injective ((rightMappingSpaceToQRight C (X := X) (Y := Y)).app U) := by
  rcases U with ⟨⟨n⟩⟩
  intro z₁ z₂ h
  have h' : rightMappingSpaceToQRightObj C z₁ = rightMappingSpaceToQRightObj C z₂ :=
    congrArg ULift.down h
  apply rightMappingSpaceSimplex_injective C
  exact enrichedFunctor_ext_of_lastCases C
    (rightMappingSpaceSimplex C z₁) (rightMappingSpaceSimplex C z₂)
    (rightMappingSpaceToQRight_app_injective_obj C z₁ z₂)
    (rightMappingSpaceToQRight_app_injective_last C z₁ z₂)
    (rightMappingSpaceToQRight_app_injective_cone C z₁ z₂ h')
    (rightMappingSpaceToQRight_app_injective_nonCone C z₁ z₂)

private lemma rightMappingSpaceToQRight_app_surjective {X Y : C} (U : SimplexCategoryᵒᵖ) :
    Function.Surjective ((rightMappingSpaceToQRight C (X := X) (Y := Y)).app U) := by
  intro φ
  refine ⟨qRightToRightMappingSpaceObj C φ.down, ?_⟩
  apply ULift.ext
  apply NatTrans.ext; funext W
  apply ConcreteCategory.hom_ext; intro s
  apply eq_of_heq
  have hL1 : HEq
      ((rightMappingSpaceToQRightObj C (qRightToRightMappingSpaceObj C φ.down)).app W s)
      (((rightMappingSpaceSimplex C (qRightToRightMappingSpaceObj C φ.down)).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex) :=
    eqToHom_app_heq'' _ W _
  have hmk : rightMappingSpaceSimplex C (qRightToRightMappingSpaceObj C φ.down) =
      qRightToEnrichedFunctor C φ.down :=
    rightMappingSpaceSimplex_mkRightMappingSpaceSimplex C _ _ _
  have hL2 : HEq
      (((rightMappingSpaceSimplex C (qRightToRightMappingSpaceObj C φ.down)).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex)
      (((qRightToEnrichedFunctor C φ.down).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex) := by
    rw [hmk]
  have hL3 : HEq
      (((qRightToEnrichedFunctor C φ.down).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex)
      (φ.down.app W s) := by
    have hne : s.down.init.castSucc ≠ Fin.last (U.unop.len + 1) := Fin.castSucc_ne_last _
    change HEq (if hw : Fin.last (U.unop.len + 1) = Fin.last (U.unop.len + 1) then
      if hv : s.down.init.castSucc = Fin.last (U.unop.len + 1) then _ else _ else _) _
    simp only [hne, ↓reduceDIte]
    refine (eqToHom_app_heq'' _ W _).trans ?_
    have hcast : s.down.init.castSucc.castPred hne = s.down.init := Fin.castPred_castSucc
    have hpath :
        pathSimplexToRightMappingCube.{u} (s.down.init.castSucc.castPred hne)
          ((eqToHom (congrArg₂
            (fun A B : CategoryTheory.SimplicialThickening
                (ULift.{u, 0} (Fin (U.unop.len + 2))) ↦ A ⟶[SSet] B)
            (congrArg CategoryTheory.SimplicialThickening.mk
              (ULift.ext (Fin.castSucc_castPred s.down.init.castSucc hne).symm))
            rfl)).app W s.down.toPathSimplex) = s.down := by
      have h1 : ∀ (j : Fin (U.unop.len + 1)) (h : j = s.down.init),
          pathSimplexToRightMappingCube.{u} j
            ((eqToHom (congrArg₂
              (fun A B : CategoryTheory.SimplicialThickening
                  (ULift.{u, 0} (Fin (U.unop.len + 2))) ↦ A ⟶[SSet] B)
              (congrArg CategoryTheory.SimplicialThickening.mk
                (ULift.ext (congrArg Fin.castSucc h.symm)))
              rfl)).app W s.down.toPathSimplex) = s.down := by
        rintro _ rfl
        exact pathSimplexToRightMappingCube_toPathSimplex s.down
      exact h1 _ hcast
    exact heq_of_eq (congrArg (φ.down.app W) (ULift.ext hpath))
  exact hL1.trans (hL2.trans hL3)

/-- `rightMappingSpaceToQRight` is an isomorphism of simplicial sets. -/
noncomputable instance rightMappingSpaceToQRight_isIso {X Y : C} :
    IsIso (rightMappingSpaceToQRight C (X := X) (Y := Y)) := by
  have : ∀ U : SimplexCategoryᵒᵖ, IsIso ((rightMappingSpaceToQRight C (X := X) (Y := Y)).app U) :=
    fun U ↦ (isIso_iff_bijective _).mpr
      ⟨rightMappingSpaceToQRight_app_injective C U, rightMappingSpaceToQRight_app_surjective C U⟩
  exact NatIso.isIso_of_isIso_app (rightMappingSpaceToQRight C)

/-- The canonical simplicial isomorphism
`rightMappingSpace (SimplicialNerve C) x y ≅ Q^*(X ⟶[SSet] Y)`. -/
noncomputable def rightMappingSpaceIsoQRight {X Y : C} :
    rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y) ≅
      rightMappingCubeRight.{u}.obj (X ⟶[SSet] Y) :=
  asIso (rightMappingSpaceToQRight C)

/-- Compatibility of `rightMappingSpaceIsoQRight` with `coherentArrowRightMappingSpaceMap C`
and `rightMappingCubeProjRight.app (X ⟶[SSet] Y)`. -/
theorem coherentArrowRightMappingSpaceMap_comp_rightMappingSpaceIsoQRight {X Y : C} :
    coherentArrowRightMappingSpaceMap C (X := X) (Y := Y) ≫
        (rightMappingSpaceIsoQRight C (X := X) (Y := Y)).hom =
      rightMappingCubeProjRight.{u}.app (X ⟶[SSet] Y) := by
  apply NatTrans.ext; funext U
  apply ConcreteCategory.hom_ext; intro h
  apply ULift.ext
  apply NatTrans.ext; funext W
  apply ConcreteCategory.hom_ext; intro s
  -- Simplify the RHS via `restrictedULiftYonedaAdjunction_homEquiv_app`
  have hRHS :
      ((rightMappingCubeProjRight.{u}.app (X ⟶[SSet] Y)).app U h).down.app W s =
        ((X ⟶[SSet] Y).map (SimplexCategory.mkHom
          { toFun := s.down.coord
            monotone' := s.down.coord_mono }).op) h := by
    have h1 : (rightMappingCubeProjRight.{u}.app (X ⟶[SSet] Y)).app U h =
        ULift.up ((uliftYoneda.{u}.leftKanExtensionUnit rightMappingCubeCosimplicial.{u}).app
          U.unop ≫ rightMappingCubeLeft.{u}.map (uliftYonedaEquiv.symm h) ≫
          rightMappingCubeProjLeft.{u}.app (X ⟶[SSet] Y)) := by
      exact Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app
        (uliftYoneda.{u}.leftKanExtensionUnit rightMappingCubeCosimplicial.{u})
        (rightMappingCubeProjLeft.{u}.app (X ⟶[SSet] Y)) h
    rw [h1]
    have hnat := rightMappingCubeProjLeft.{u}.naturality (uliftYonedaEquiv.symm h)
    have hfac := rightMappingCubeProjLeft_stdSimplex.{u} U.unop
    have hcomp :
        (uliftYoneda.{u}.leftKanExtensionUnit rightMappingCubeCosimplicial.{u}).app U.unop ≫
          rightMappingCubeLeft.{u}.map (uliftYonedaEquiv.symm h) ≫
          rightMappingCubeProjLeft.{u}.app (X ⟶[SSet] Y) =
        rightMappingCubeProj.{u}.app U.unop ≫ uliftYonedaEquiv.symm h := by
      rw [hnat, ← Category.assoc]
      exact congrArg (· ≫ uliftYonedaEquiv.symm h) hfac
    rw [hcomp]
    rfl
  refine (eq_of_heq ?_).trans hRHS.symm
  have hL1 : HEq
      ((rightMappingSpaceToQRightObj C
        ((coherentArrowRightMappingSpaceMap C).app U h)).app W s)
      (((rightMappingSpaceSimplex C
        ((coherentArrowRightMappingSpaceMap C).app U h)).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex) :=
    eqToHom_app_heq'' _ W _
  have hfor := rightMappingSpaceSimplex_forward C h
  have hL2 : HEq
      (((rightMappingSpaceSimplex C
        ((coherentArrowRightMappingSpaceMap C).app U h)).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex)
      (((coherentArrowRightConeSimplex C h).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex) := by
    rw [hfor]
  -- On `coherentArrowRightConeSimplex C h`, `lastZero` on `s.toPathSimplex.obj a` is `s.coord a`
  have hL3 : HEq
      (((coherentArrowRightConeSimplex C h).map
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex)
      (((X ⟶[SSet] Y).map (SimplexCategory.mkHom
        { toFun := s.down.coord
          monotone' := s.down.coord_mono }).op) h) := by
    dsimp [coherentArrowRightConeSimplex]
    have hzero : intervalValue (rightConeIntervalSimplex U.unop.len)
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc)).as = 0 := by
      change finalStepOrderHom U.unop.len s.down.init.castSucc = 0
      have hne_val : (s.down.init.castSucc : ℕ) ≠ U.unop.len + 1 := Nat.ne_of_lt s.down.init.isLt
      simp only [finalStepOrderHom, OrderHom.coe_mk, hne_val, ↓reduceIte]
    have hone : intervalValue (rightConeIntervalSimplex U.unop.len)
        (extractionLast.{u} U.unop.len).as ≠ 0 := by
      change finalStepOrderHom U.unop.len (Fin.last (U.unop.len + 1)) ≠ 0
      rw [show finalStepOrderHom U.unop.len (Fin.last (U.unop.len + 1)) = 1 by
        simp [finalStepOrderHom]]
      omega
    change HEq
      ((coherentArrowMap C
        ((X ⟶[SSet] Y).map (rightConeProjection U.unop.len).op h)
        (rightConeIntervalSimplex U.unop.len)
        (CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
        (extractionLast.{u} U.unop.len)).app W s.down.toPathSimplex) _
    rw [coherentArrowMap_left_right C _ _ _ _ hzero hone]
    rw [coherentHom_yoneda_map]
    simp only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine (eqToHom_app_heq'' _ W _).trans (heq_of_eq ?_)
    rw [SSet.yonedaEquiv_symm_app]
    congr 2
    congr 1
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    change (rightConeProjection U.unop.len).toOrderHom
      (lastZero (rightConeIntervalSimplex U.unop.len) hzero (s.down.toPathSimplex.obj a)).down =
      s.down.coord a
    have hne := lastZero_rightCone_ne_last (n := U.unop.len)
      (i := CategoryTheory.SimplicialThickening.mk (ULift.up s.down.init.castSucc))
      (j := extractionLast.{u} U.unop.len)
      hzero (s.down.toPathSimplex.obj a)
    have hne' : (lastZero (rightConeIntervalSimplex U.unop.len) hzero
        (s.down.toPathSimplex.obj a)).down ≠ Fin.last (U.unop.len + 1) :=
      fun he ↦ hne (ULift.ext he)
    have hproj : (rightConeProjection U.unop.len).toOrderHom
        (lastZero (rightConeIntervalSimplex U.unop.len) hzero (s.down.toPathSimplex.obj a)).down =
        (lastZero (rightConeIntervalSimplex U.unop.len) hzero
          (s.down.toPathSimplex.obj a)).down.castPred hne' := by
      have hc := (Fin.castSucc_castPred
        (lastZero (rightConeIntervalSimplex U.unop.len) hzero (s.down.toPathSimplex.obj a)).down
        hne').symm
      change (Fin.last U.unop.len).predAbove
        (lastZero (rightConeIntervalSimplex U.unop.len) hzero (s.down.toPathSimplex.obj a)).down = _
      conv_lhs => rw [hc]
      exact Fin.predAbove_last_castSucc
    rw [hproj]
    apply le_antisymm
    · apply le_lastNonLast
      have hmem := (lastZero_mem (rightConeIntervalSimplex U.unop.len)
        hzero (s.down.toPathSimplex.obj a)).1
      simpa [RightMappingCubeSimplexData.toPathSimplex, Fin.castSucc_castPred] using hmem
    · apply lastNonLast_le_of_forall
      intro m hm
      have hle : ULift.up.{u} m.castSucc ≤
          lastZero (rightConeIntervalSimplex U.unop.len) hzero (s.down.toPathSimplex.obj a) := by
        apply Finset.le_max'
        simp only [zeroVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hm, ?_⟩
        change finalStepOrderHom U.unop.len m.castSucc = 0
        have hne_val : (m.castSucc : ℕ) ≠ U.unop.len + 1 := Nat.ne_of_lt m.isLt
        simp only [finalStepOrderHom, OrderHom.coe_mk, hne_val, ↓reduceIte]
      have hle' : m.castSucc ≤
          (lastZero (rightConeIntervalSimplex U.unop.len) hzero
            (s.down.toPathSimplex.obj a)).down := hle
      rw [← Fin.castSucc_castPred _ hne'] at hle'
      exact Fin.castSucc_le_castSucc_iff.mp hle'
  dsimp only [rightMappingSpaceIsoQRight, asIso_hom, rightMappingSpaceToQRight, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
  exact hL1.trans (hL2.trans hL3)

end RightMappingSpaceIso

section QRightKanBridge

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
variable [∀ A B : C, SSet.KanComplex (A ⟶[SSet] B)]

/-- For Kan-enriched `C`, `Q^*(X ⟶[SSet] Y)` is a Kan complex via the simplicial isomorphism
`rightMappingSpaceIsoQRight C`. -/
lemma rightMappingSpaceQRight_kanComplex (X Y : C) :
    SSet.KanComplex (rightMappingCubeRight.{u}.obj (X ⟶[SSet] Y)) := by
  let e := rightMappingSpaceIsoQRight C (X := X) (Y := Y)
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have hf' : SSet.horn.IsCompatible (fun j hj ↦ f j hj ≫ e.inv) := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
  refine ⟨φ ≫ e.hom, fun j hj ↦ ?_⟩
  rw [← Category.assoc, hφ j hj, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- `Q^*(X ⟶[SSet] Y)` viewed as an object of `SSet.QCat`. -/
noncomputable def rightMappingSpaceQRightQCat (X Y : C) : SSet.QCat.{u} :=
  haveI : SSet.KanComplex (rightMappingCubeRight.{u}.obj (X ⟶[SSet] Y)) :=
    rightMappingSpaceQRight_kanComplex C X Y
  ⟨rightMappingCubeRight.{u}.obj (X ⟶[SSet] Y), inferInstance⟩

/-- The canonical QCat isomorphism `coherentRightMappingSpaceQCat C X Y ≅ Q^*(X ⟶[SSet] Y)`. -/
noncomputable def coherentRightMappingSpaceQCatIsoQRight (X Y : C) :
    coherentRightMappingSpaceQCat C X Y ≅ rightMappingSpaceQRightQCat C X Y where
  hom := ObjectProperty.homMk (rightMappingSpaceIsoQRight C (X := X) (Y := Y)).hom
  inv := ObjectProperty.homMk (rightMappingSpaceIsoQRight C (X := X) (Y := Y)).inv
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (rightMappingSpaceIsoQRight C (X := X) (Y := Y)).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (rightMappingSpaceIsoQRight C (X := X) (Y := Y)).inv_hom_id

/-- `rightMappingCubeProjRight.app (X ⟶[SSet] Y)` viewed as a morphism in `SSet.QCat`. -/
noncomputable def rightMappingCubeProjRightQCatMap (X Y : C) :
    coherentHomQCat C X Y ⟶ rightMappingSpaceQRightQCat C X Y :=
  ObjectProperty.homMk (rightMappingCubeProjRight.{u}.app (X ⟶[SSet] Y))

/-- Reduction of `IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y)` to
`IsBicategoricalEquivalence (rightMappingCubeProjRightQCatMap C X Y)`. -/
theorem coherentArrowRightMappingSpaceQCatMap_isBicategoricalEquivalence_of_projRight
    (X Y : C)
    (h : IsBicategoricalEquivalence (rightMappingCubeProjRightQCatMap C X Y)) :
    IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y) := by
  let e := coherentRightMappingSpaceQCatIsoQRight C X Y
  let : Category (rightMappingSpaceQRightQCat C X Y ⟶ rightMappingSpaceQRightQCat C X Y) :=
    SSet.QCat.bicategory.homCategory _ _
  let : Category (coherentRightMappingSpaceQCat C X Y ⟶ coherentRightMappingSpaceQCat C X Y) :=
    SSet.QCat.bicategory.homCategory _ _
  have he_inv : IsBicategoricalEquivalence e.inv :=
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (eqToIso e.inv_hom_id.symm) (eqToIso e.hom_inv_id), rfl⟩
  have hfac : rightMappingCubeProjRightQCatMap C X Y ≫ e.inv =
      coherentArrowRightMappingSpaceQCatMap C X Y := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change rightMappingCubeProjRight.{u}.app (X ⟶[SSet] Y) ≫
        (rightMappingSpaceIsoQRight C (X := X) (Y := Y)).inv =
      coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)
    rw [← coherentArrowRightMappingSpaceMap_comp_rightMappingSpaceIsoQRight C,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hfac]
  exact IsBicategoricalEquivalence.comp h he_inv

end QRightKanBridge

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
