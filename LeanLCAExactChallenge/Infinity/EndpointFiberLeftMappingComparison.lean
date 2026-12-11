/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointFiberPosBoundaryLift
import LeanLCAExactChallenge.Infinity.RightMappingSpaces
import LeanLCAExactChallenge.Infinity.CoherentNerveLeftMappingComparison
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality

/-! # Dimension-2 relative homotopy lifting and left/right mapping-space comparisons

This file establishes:
1. `relativeHomotopyLift_two`: relative homotopy lifting `RelativeHomotopyLiftAt F 2`
   (upgrading `exists_simplex_lift_boundaryTwo` with a relative prism `Δ[2] ⟶ ihom Δ[1] Y`),
   yielding `counitMappingCylinderProj_boundaryTwo_hasLiftingProperty` and reducing
   `EndpointFiberMappingCylinderPosBoundaryLiftContract` to `RelativeHomotopyLiftAt F (n + 3)`.
2. Functoriality of `underSlice`, `overSlice`, `leftMappingSpace`, and `rightMappingSpace`.
3. The natural cone-collapse comparison maps
   `leftMappingSpaceToEndpointFiber Q x y : leftMappingSpace Q x y ⟶ endpointFiber Q x y`
   and `rightMappingSpaceToEndpointFiber Q x y : rightMappingSpace Q x y ⟶ endpointFiber Q x y`,
   their naturality in `Q`, and their bijection on `0`-simplices.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: Horn-filling helpers and simplicial prism/cube maps -/

private lemma yonedaEquiv_delta_comp' {Q : SSet.{u}} {n : ℕ} (k : Fin (n + 2))
    (φ : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ φ) = Q.δ k (SSet.yonedaEquiv φ) := by
  rw [SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv (SSet.stdSimplex.δ k) =
      (Δ[n + 1] : SSet.{u}).map (SimplexCategory.δ k).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl
  rw [h, NatTrans.naturality_apply]
  rfl

/-- Fill an inner horn `Λ[n + 2, i]` in a quasicategory from a compatible family of faces. -/
private lemma fillInnerHorn {Q : SSet.{u}} [SSet.Quasicategory Q]
    {n : ℕ} (i : Fin (n + 3)) (hi0 : 0 < i) (hin : i < Fin.last (n + 2))
    (f : ∀ j : Fin (n + 3), j ≠ i → ((Δ[n + 1] : SSet.{u}) ⟶ Q))
    (hf : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j hj =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k hk) :
    ∃ σ : (Δ[n + 2] : SSet.{u}) ⟶ Q,
      ∀ (j : Fin (n + 3)) (hj : j ≠ i), SSet.stdSimplex.δ j ≫ σ = f j hj := by
  have hcompat : SSet.horn.IsCompatible f := by
    intro j k hj hk hjk
    exact hf j k hj hk hjk
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling hi0 hin hcompat.desc
  refine ⟨σ, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι_assoc i j hj, ← hσ, hcompat.ι_desc]

/-- Fill a special left outer horn `Λ[m + 3, 0]` in a quasicategory from a compatible family
of faces whose leading edge `0 → 1` is an equivalence. -/
private lemma fillSpecialLeftHorn {Q : SSet.{u}} [SSet.Quasicategory Q]
    {m : ℕ}
    (f : ∀ j : Fin (m + 4), j ≠ 0 → ((Δ[m + 2] : SSet.{u}) ⟶ Q))
    (hf : ∀ (j k : Fin (m + 4)) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j hj =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k hk)
    (he : EdgeIsEquivalence
      (SSet.Edge.mk' (specialLeftHornEdge (n := m + 1)
        ((show SSet.horn.IsCompatible f from hf).desc)))) :
    ∃ σ : (Δ[m + 3] : SSet.{u}) ⟶ Q,
      ∀ (j : Fin (m + 4)) (hj : j ≠ 0), SSet.stdSimplex.δ j ≫ σ = f j hj := by
  have hcompat : SSet.horn.IsCompatible f := hf
  obtain ⟨σ, hσ⟩ := specialLeftOuterHorn_filling_succ_direct m hcompat.desc he
  refine ⟨σ, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι_assoc (0 : Fin (m + 4)) j hj, hσ, hcompat.ι_desc]

/-- Order-preserving map `Δ[1] ⊗ Δ[n] ⟶ Δ[n + 1]` collapsing `{0} × Δ[n]` to `0` and
sending `(1, j) ↦ j + 1`. -/
def leftConeCollapseMap (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u})) ⟶ (Δ[n + 1] : SSet.{u}) where
  app U := TypeCat.ofHom fun z ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦
          if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then (0 : Fin (n + 2))
          else ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).succ,
        by
          intro i j hij
          have h1 := (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij
          have h2 := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
          dsimp only
          have h1' : ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom j).val := h1
          have h2' : ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.2).toOrderHom j).val := h2
          split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.le_def, Fin.val_succ] at * <;>
            omega⟩)
  naturality _ _ _ := by
    ext z
    apply SSet.stdSimplex.ext
    intro i
    rfl

/-- Order-preserving map `Δ[1] ⊗ Δ[n] ⟶ Δ[n + 1]` sending `(0, j) ↦ j` and collapsing
`{1} × Δ[n]` to `n + 1`. -/
def rightConeCollapseMap (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u})) ⟶ (Δ[n + 1] : SSet.{u}) where
  app U := TypeCat.ofHom fun z ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦
          if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then
            ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).castSucc
          else Fin.last (n + 1),
        by
          intro i j hij
          have h1 := (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij
          have h2 := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
          dsimp only
          have h1' : ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom j).val := h1
          have h2' : ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.2).toOrderHom j).val := h2
          split_ifs <;>
            simp only [Fin.ext_iff, Fin.val_zero, Fin.le_def, Fin.val_castSucc, Fin.val_last] at * <;>
            omega⟩)
  naturality _ _ _ := by
    ext z
    apply SSet.stdSimplex.ext
    intro i
    rfl

/-- Order-preserving map `Δ[1] ⊗ Δ[2] ⟶ Δ[3]` collapsing `(t, 0) ↦ 0`, `(t, 1) ↦ 1`,
`(0, 2) ↦ 2`, `(1, 2) ↦ 3`. -/
private def prismToTetra :
    ((Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u})) ⟶ (Δ[3] : SSet.{u}) where
  app U := TypeCat.ofHom fun z ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦
          match ((SSet.stdSimplex.objEquiv z.2).toOrderHom i : Fin 3) with
          | ⟨0, _⟩ => (0 : Fin 4)
          | ⟨1, _⟩ => (1 : Fin 4)
          | ⟨2, _⟩ =>
              if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then (2 : Fin 4)
              else (3 : Fin 4),
        by
          intro i j hij
          have h1 := (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij
          have h2 := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
          dsimp only
          have h1' : ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom j).val := h1
          have h2' : ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).val ≤
              ((SSet.stdSimplex.objEquiv z.2).toOrderHom j).val := h2
          generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = a at h2' ⊢
          generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom j = b at h2' ⊢
          fin_cases a <;> fin_cases b <;> dsimp only at h2' ⊢
          · exact le_rfl
          · decide
          · split_ifs <;> decide
          · omega
          · exact le_rfl
          · split_ifs <;> decide
          · omega
          · omega
          · split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.le_def] at * <;> omega⟩)
  naturality _ _ _ := by
    ext z
    apply SSet.stdSimplex.ext
    intro i
    rfl

/-- Lower triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` with vertices `(0, 0) → (0, 1) → (1, 1)`. -/
private def triLo : (Δ[2] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) :=
  CartesianMonoidalCategory.lift
    (SSet.stdSimplex.σ (0 : Fin 2))
    (SSet.stdSimplex.σ (1 : Fin 2))

/-- Upper triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` with vertices `(0, 0) → (1, 0) → (1, 1)`. -/
private def triHi : (Δ[2] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) :=
  CartesianMonoidalCategory.lift
    (SSet.stdSimplex.σ (1 : Fin 2))
    (SSet.stdSimplex.σ (0 : Fin 2))

/-- Helper to build a map `Δ[3] ⟶ Δ[1]` from 4 monotone values in `Fin 2`. -/
private def delta3To1 (a b c d : Fin 2)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun i ↦ match i with
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => c
        | ⟨3, _⟩ => d,
      by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [Fin.le_def] at hij ⊢
        · exact le_rfl
        · exact hab
        · exact hab.trans hbc
        · exact (hab.trans hbc).trans hcd
        · omega
        · exact le_rfl
        · exact hbc
        · exact hbc.trans hcd
        · omega
        · omega
        · exact le_rfl
        · exact hcd
        · omega
        · omega
        · omega
        · exact le_rfl⟩)

private def cubeTet (s r t : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :
    (Δ[3] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) :=
  CartesianMonoidalCategory.lift s (CartesianMonoidalCategory.lift r t)

private def m0001 : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  delta3To1 0 0 0 1 (by decide) (by decide) (by decide)

private def m0011 : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  delta3To1 0 0 1 1 (by decide) (by decide) (by decide)

private def m0111 : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  delta3To1 0 1 1 1 (by decide) (by decide) (by decide)

private def cubeLo2 :
    (Δ[3] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) :=
  cubeTet m0001 m0111 m0011

private def cubeLo1 :
    (Δ[3] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) :=
  cubeTet m0001 m0011 m0111

private def cubeLo0 :
    (Δ[3] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) :=
  cubeTet m0011 m0001 m0111

private def cubeHi2 :
    (Δ[3] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) :=
  cubeTet m0011 m0111 m0001

private def cubeHi1 :
    (Δ[3] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) :=
  cubeTet m0111 m0011 m0001

private def cubeHi0 :
    (Δ[3] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) :=
  cubeTet m0111 m0001 m0011

private lemma stdSimplex_delta_comp_eq {m n k : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋k⦌) (h : ⦋m⦌ ⟶ ⦋k⦌)
    (hfg : ∀ i : Fin (m + 1), g.toOrderHom (f.toOrderHom i) = h.toOrderHom i) :
    SSet.stdSimplex.map f ≫ SSet.stdSimplex.map g = SSet.stdSimplex.map h := by
  rw [← SSet.stdSimplex.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact hfg i

private lemma stdSimplex_comp_eq {m n k : ℕ}
    (f₁ f₂ : ⦋m⦌ ⟶ ⦋n⦌) (g₁ g₂ : ⦋n⦌ ⟶ ⦋k⦌)
    (hfg : ∀ i : Fin (m + 1),
      g₁.toOrderHom (f₁.toOrderHom i) = g₂.toOrderHom (f₂.toOrderHom i)) :
    SSet.stdSimplex.map f₁ ≫ SSet.stdSimplex.map g₁ =
      SSet.stdSimplex.map f₂ ≫ SSet.stdSimplex.map g₂ := by
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact hfg i

private lemma stdSimplex_map_eq {m n : ℕ}
    (f g : (Δ[m] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}))
    (h : ∀ i : Fin (m + 1),
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom i =
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom i) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  exact h

private lemma d0_m0111 :
    SSet.stdSimplex.δ (0 : Fin 4) ≫ (m0111 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋1⦌ 1) :=
  stdSimplex_delta_comp_eq _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma d3_m0001 :
    SSet.stdSimplex.δ (3 : Fin 4) ≫ (m0001 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0) :=
  stdSimplex_delta_comp_eq _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma d0_m0001 :
    SSet.stdSimplex.δ (0 : Fin 4) ≫ (m0001 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.σ (0 : Fin 2) :=
  stdSimplex_delta_comp_eq _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma d0_m0011 :
    SSet.stdSimplex.δ (0 : Fin 4) ≫ (m0011 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.σ (1 : Fin 2) :=
  stdSimplex_delta_comp_eq _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma d3_m0011 :
    SSet.stdSimplex.δ (3 : Fin 4) ≫ (m0011 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.σ (0 : Fin 2) :=
  stdSimplex_delta_comp_eq _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma d3_m0111 :
    SSet.stdSimplex.δ (3 : Fin 4) ≫ (m0111 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.σ (1 : Fin 2) :=
  stdSimplex_delta_comp_eq _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma d1_m0011_eq_m0111 :
    SSet.stdSimplex.δ (1 : Fin 4) ≫ (m0011 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.δ (1 : Fin 4) ≫ m0111 :=
  stdSimplex_comp_eq _ _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma d2_m0001_eq_m0011 :
    SSet.stdSimplex.δ (2 : Fin 4) ≫ (m0001 : (Δ[3] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.δ (2 : Fin 4) ≫ m0011 :=
  stdSimplex_comp_eq _ _ _ _ (fun i ↦ by fin_cases i <;> rfl)

private lemma triLo_collapse :
    (triLo : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ leftConeCollapseMap 1 =
      SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private lemma triHi_collapse :
    (triHi : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ leftConeCollapseMap 1 = 𝟙 (Δ[2] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-! ## Section 2: `relativeHomotopyLift_two` and `∂Δ[2] ↪ Δ[2]` boundary lifting -/

/-- Collapse the cube homotopy `C : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ Y` together with the
`Λ[3, 0]`-filler `uY : Δ[3] ⟶ Y` (from `sHiβ ≫ F` and `sLoβ ≫ F` to `αX ≫ F`) into a
single 3-simplex `τ : Δ[3] ⟶ Y` witnessing the relative homotopy between `d₀ uY` and `α`. -/
private lemma cubePrismCollapse
    {Y : SSet.{u}} [SSet.Quasicategory Y]
    {y₀ y₂ : Y _⦋0⦌}
    (fhY f₀₂Y : (Δ[1] : SSet.{u}) ⟶ Y)
    (hfhY_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ fhY = endpointVertex Y y₀)
    (α : (Δ[2] : SSet.{u}) ⟶ Y)
    (hα_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ α = fhY)
    (hα_d1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = f₀₂Y)
    (hα_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ α =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ endpointVertex Y y₂)
    (sqY : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ Y)
    (uY : (Δ[3] : SSet.{u}) ⟶ Y)
    (huY_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ uY = triHi ≫ sqY)
    (huY_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ uY = triLo ≫ sqY)
    (huY_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ uY = SSet.stdSimplex.σ (0 : Fin 2) ≫ fhY)
    (C : ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) ⟶ Y)
    (hC_s0 : ∀ {U} (r t : (Δ[1] : SSet.{u}).obj U),
      C.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, (r, t)) =
        (endpointVertex Y y₀).app U ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))))
    (hC_s1 : ∀ {U} (r t : (Δ[1] : SSet.{u}).obj U),
      C.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, (r, t)) =
        (endpointVertex Y y₂).app U ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))))
    (hC_r0 : ∀ {U} (s t : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, t)) =
        sqY.app U (s, t))
    (hC_r1 : ∀ {U} (s t : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, t)) =
        (leftConeCollapseMap 1 ≫ α).app U (s, t))
    (hC_t0 : ∀ {U} (s r : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, (r, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)) =
        fhY.app U s)
    (hC_t1 : ∀ {U} (s r : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, (r, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)) =
        f₀₂Y.app U s) :
    ∃ τ : (Δ[3] : SSet.{u}) ⟶ Y,
      SSet.stdSimplex.δ (3 : Fin 4) ≫ τ = SSet.stdSimplex.δ (0 : Fin 4) ≫ uY ∧
      SSet.stdSimplex.δ (2 : Fin 4) ≫ τ = α ∧
      SSet.stdSimplex.δ (1 : Fin 4) ≫ τ = SSet.stdSimplex.σ (1 : Fin 2) ≫ f₀₂Y ∧
      SSet.stdSimplex.δ (0 : Fin 4) ≫ τ =
        SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ endpointVertex Y y₂ := by
  let pt0 (U : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj U :=
    (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have hpt0 : ∀ {U : SimplexCategoryᵒᵖ} (z : (Δ[0] : SSet.{u}).obj U), z = pt0 U := by
    intro U z; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  let TLo2 : (Δ[3] : SSet.{u}) ⟶ Y := cubeLo2 ≫ C
  let TLo1 : (Δ[3] : SSet.{u}) ⟶ Y := cubeLo1 ≫ C
  let TLo0 : (Δ[3] : SSet.{u}) ⟶ Y := cubeLo0 ≫ C
  let THi2 : (Δ[3] : SSet.{u}) ⟶ Y := cubeHi2 ≫ C
  let THi1 : (Δ[3] : SSet.{u}) ⟶ Y := cubeHi1 ≫ C
  let THi0 : (Δ[3] : SSet.{u}) ⟶ Y := cubeHi0 ≫ C
  let c0_2 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0)
  let c1_2 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋1⦌ 1)
  have hc0_2 : ∀ {U} (z : (Δ[2] : SSet.{u}).obj U),
      c0_2.app U z = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
    intro U z; apply SSet.stdSimplex.ext; intro i; rfl
  have hc1_2 : ∀ {U} (z : (Δ[2] : SSet.{u}).obj U),
      c1_2.app U z = (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
    intro U z; apply SSet.stdSimplex.ext; intro i; rfl
  have hTLo2_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ TLo2 = SSet.stdSimplex.σ (0 : Fin 2) ≫ f₀₂Y := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0001).app U z,
      ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0111).app U z,
       (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0011).app U z)) = _
    rw [d0_m0111, d0_m0001, d0_m0011]
    change C.app U (_, (c1_2.app U z, _)) = _
    rw [hc1_2, hC_r1]
    have hfac : triLo ≫ (leftConeCollapseMap 1 ≫ α) = SSet.stdSimplex.σ (0 : Fin 2) ≫ f₀₂Y := by
      rw [← Category.assoc, triLo_collapse, Category.assoc, hα_d1]
    exact congrFun (congrArg (fun φ ↦ φ.app U) hfac) z
  have hTHi2_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ THi2 = α := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0011).app U z,
      ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0111).app U z,
       (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0001).app U z)) = _
    rw [d0_m0111, d0_m0011, d0_m0001]
    change C.app U (_, (c1_2.app U z, _)) = _
    rw [hc1_2, hC_r1]
    have hfac : triHi ≫ (leftConeCollapseMap 1 ≫ α) = α := by
      rw [← Category.assoc, triHi_collapse, Category.id_comp]
    exact congrFun (congrArg (fun φ ↦ φ.app U) hfac) z
  have hTHi2_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ THi2 = SSet.stdSimplex.σ (0 : Fin 2) ≫ fhY := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0011).app U z,
      ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0111).app U z,
       (SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001).app U z)) = _
    rw [d3_m0001, d3_m0011]
    change C.app U (_, (_, c0_2.app U z)) = _
    rw [hc0_2, hC_t0]
    rfl
  have hTLo2_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ TLo2 =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ endpointVertex Y y₀ := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001).app U z, (_, _)) = _
    rw [d3_m0001]
    change C.app U (c0_2.app U z, (_, _)) = _
    rw [hc0_2, hC_s0]
    change (endpointVertex Y y₀).app U (pt0 U) =
      (endpointVertex Y y₀).app U ((SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).app U z)
    exact congrArg ((endpointVertex Y y₀).app U) (hpt0 _).symm
  have hTLo2_THi2_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ TLo2 = SSet.stdSimplex.δ (2 : Fin 4) ≫ THi2 := by
    dsimp only [TLo2, THi2]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [cubeLo2, cubeHi2, cubeTet]
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      exact d2_m0001_eq_m0011
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [cubeLo2, cubeHi2, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
      · dsimp only [cubeLo2, cubeHi2, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact d2_m0001_eq_m0011.symm
  obtain ⟨P₀, hP₀⟩ := fillInnerHorn (n := 2) (Q := Y) (1 : Fin 5) (by decide) (by decide)
    (fun j hj ↦ match j with
      | ⟨0, _⟩ => SSet.stdSimplex.σ (0 : Fin 3) ≫ α
      | ⟨1, _⟩ => absurd rfl hj
      | ⟨2, _⟩ => THi2
      | ⟨3, _⟩ => TLo2
      | ⟨4, _⟩ => m0001 ≫ fhY)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd hj (by decide) | exact absurd hk (by decide) |
          (dsimp only [Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
      · rw [hTHi2_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.σ (0 : Fin 3))
            (𝟙 (Δ[2] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl), Category.id_comp]
      · rw [hTLo2_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.σ (0 : Fin 3))
            (SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hα_d1]
      · rw [← Category.assoc, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.σ (0 : Fin 3))
            (SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hα_d2,
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0001)
            (SSet.stdSimplex.σ (0 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl)]
      · exact hTLo2_THi2_d2.symm
      · rw [hTHi2_d3, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ m0001)
            (SSet.stdSimplex.σ (0 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl)]
      · rw [hTLo2_d3, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001)
            (SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ SSet.stdSimplex.δ (1 : Fin 2))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hfhY_0])
  have hP₀_d0 : SSet.stdSimplex.δ (0 : Fin 5) ≫ P₀ = SSet.stdSimplex.σ (0 : Fin 3) ≫ α :=
    hP₀ 0 (by decide)
  have hP₀_d2 : SSet.stdSimplex.δ (2 : Fin 5) ≫ P₀ = THi2 := hP₀ 2 (by decide)
  have hP₀_d3 : SSet.stdSimplex.δ (3 : Fin 5) ≫ P₀ = TLo2 := hP₀ 3 (by decide)
  have hP₀_d4 : SSet.stdSimplex.δ (4 : Fin 5) ≫ P₀ = m0001 ≫ fhY := hP₀ 4 (by decide)
  have hTLo1_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ TLo1 = SSet.stdSimplex.σ (0 : Fin 2) ≫ f₀₂Y := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0001).app U z,
      ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0011).app U z,
       (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0111).app U z)) = _
    rw [d0_m0111, d0_m0001]
    change C.app U (_, (_, c1_2.app U z)) = _
    rw [hc1_2, hC_t1]
    rfl
  have hTLo1_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ TLo1 =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ endpointVertex Y y₀ := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001).app U z, (_, _)) = _
    rw [d3_m0001]
    change C.app U (c0_2.app U z, (_, _)) = _
    rw [hc0_2, hC_s0]
    change (endpointVertex Y y₀).app U (pt0 U) =
      (endpointVertex Y y₀).app U ((SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).app U z)
    exact congrArg ((endpointVertex Y y₀).app U) (hpt0 _).symm
  have hTLo1_TLo2_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ TLo1 = SSet.stdSimplex.δ (1 : Fin 4) ≫ TLo2 := by
    dsimp only [TLo1, TLo2]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [cubeLo1, cubeLo2, cubeTet]
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [cubeLo1, cubeLo2, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
        exact d1_m0011_eq_m0111
      · dsimp only [cubeLo1, cubeLo2, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact d1_m0011_eq_m0111.symm
  obtain ⟨P₁, hP₁⟩ := fillInnerHorn (n := 2) (Q := Y) (2 : Fin 5) (by decide) (by decide)
    (fun j hj ↦ match j with
      | ⟨0, _⟩ => SSet.stdSimplex.σ (0 : Fin 3) ≫ α
      | ⟨1, _⟩ => SSet.stdSimplex.δ (1 : Fin 5) ≫ P₀
      | ⟨2, _⟩ => absurd rfl hj
      | ⟨3, _⟩ => TLo1
      | ⟨4, _⟩ => m0001 ≫ fhY)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd hj (by decide) | exact absurd hk (by decide) |
          (dsimp only [Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
      · rw [← Category.assoc,
          ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 4)) (SSet.stdSimplex.δ (1 : Fin 5)),
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (1 : Fin 5))
            (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, Category.assoc, hP₀_d0]
      · rw [hTLo1_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.σ (0 : Fin 3))
            (SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hα_d1]
      · rw [← Category.assoc, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.σ (0 : Fin 3))
            (SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hα_d2,
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0001)
            (SSet.stdSimplex.σ (0 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl)]
      · rw [hTLo1_TLo2_d1, ← hP₀_d3, ← Category.assoc, ← Category.assoc]
        congr 1
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      · rw [← hP₀_d4, ← Category.assoc, ← Category.assoc]
        congr 1
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      · rw [hTLo1_d3, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001)
            (SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ SSet.stdSimplex.δ (1 : Fin 2))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hfhY_0])
  have hP₁_d0 : SSet.stdSimplex.δ (0 : Fin 5) ≫ P₁ = SSet.stdSimplex.σ (0 : Fin 3) ≫ α :=
    hP₁ 0 (by decide)
  have hP₁_d1 : SSet.stdSimplex.δ (1 : Fin 5) ≫ P₁ = SSet.stdSimplex.δ (1 : Fin 5) ≫ P₀ :=
    hP₁ 1 (by decide)
  have hP₁_d3 : SSet.stdSimplex.δ (3 : Fin 5) ≫ P₁ = TLo1 := hP₁ 3 (by decide)
  have hP₁_d4 : SSet.stdSimplex.δ (4 : Fin 5) ≫ P₁ = m0001 ≫ fhY := hP₁ 4 (by decide)
  have hTHi1_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ THi1 =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ endpointVertex Y y₂ := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0111).app U z, (_, _)) = _
    rw [d0_m0111]
    change C.app U (c1_2.app U z, (_, _)) = _
    rw [hc1_2, hC_s1]
    change (endpointVertex Y y₂).app U (pt0 U) =
      (endpointVertex Y y₂).app U ((SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).app U z)
    exact congrArg ((endpointVertex Y y₂).app U) (hpt0 _).symm
  have hTHi1_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ THi1 = SSet.stdSimplex.σ (1 : Fin 2) ≫ fhY := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0111).app U z,
      ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0011).app U z,
       (SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001).app U z)) = _
    rw [d3_m0001, d3_m0111]
    change C.app U (_, (_, c0_2.app U z)) = _
    rw [hc0_2, hC_t0]
    rfl
  have hTHi1_THi2_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ THi1 = SSet.stdSimplex.δ (1 : Fin 4) ≫ THi2 := by
    dsimp only [THi1, THi2]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [cubeHi1, cubeHi2, cubeTet]
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      exact d1_m0011_eq_m0111.symm
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [cubeHi1, cubeHi2, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
        exact d1_m0011_eq_m0111
      · dsimp only [cubeHi1, cubeHi2, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
  obtain ⟨P₂, hP₂⟩ := fillInnerHorn (n := 2) (Q := Y) (3 : Fin 5) (by decide) (by decide)
    (fun j hj ↦ match j with
      | ⟨0, _⟩ => SSet.stdSimplex.σ (1 : Fin 3) ≫ α
      | ⟨1, _⟩ => THi1
      | ⟨2, _⟩ => SSet.stdSimplex.δ (2 : Fin 5) ≫ P₁
      | ⟨3, _⟩ => absurd rfl hj
      | ⟨4, _⟩ => m0011 ≫ fhY)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd hj (by decide) | exact absurd hk (by decide) |
          (dsimp only [Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
      · rw [hTHi1_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.σ (1 : Fin 3))
            (SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hα_d0, ← Category.assoc]
        congr 1
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      · rw [← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.σ (1 : Fin 3))
            (𝟙 (Δ[2] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl),
          Category.id_comp, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
            (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hP₁_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.σ (0 : Fin 3))
            (𝟙 (Δ[2] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl), Category.id_comp]
      · rw [← Category.assoc, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.σ (1 : Fin 3))
            (SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hα_d2,
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0011)
            (SSet.stdSimplex.σ (1 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl)]
      · rw [hTHi1_THi2_d1, ← hP₀_d2, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
            (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.δ (1 : Fin 5))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, ← hP₁_d1, ← Category.assoc, ← Category.assoc]
        congr 1
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      · rw [hTHi1_d3, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ m0011)
            (SSet.stdSimplex.σ (1 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl)]
      · rw [← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
            (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (4 : Fin 5))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hP₁_d4, ← Category.assoc, ← Category.assoc]
        congr 1
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl))
  have hP₂_d0 : SSet.stdSimplex.δ (0 : Fin 5) ≫ P₂ = SSet.stdSimplex.σ (1 : Fin 3) ≫ α :=
    hP₂ 0 (by decide)
  have hP₂_d1 : SSet.stdSimplex.δ (1 : Fin 5) ≫ P₂ = THi1 := hP₂ 1 (by decide)
  have hP₂_d2 : SSet.stdSimplex.δ (2 : Fin 5) ≫ P₂ = SSet.stdSimplex.δ (2 : Fin 5) ≫ P₁ :=
    hP₂ 2 (by decide)
  have hP₂_d4 : SSet.stdSimplex.δ (4 : Fin 5) ≫ P₂ = m0011 ≫ fhY := hP₂ 4 (by decide)
  have hTLo0_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ TLo0 = triLo ≫ sqY := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0011).app U z,
      ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001).app U z,
       (SSet.stdSimplex.δ (3 : Fin 4) ≫ m0111).app U z)) = _
    rw [d3_m0001, d3_m0011, d3_m0111]
    change C.app U (_, (c0_2.app U z, _)) = _
    rw [hc0_2, hC_r0]
    rfl
  have hTHi0_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ THi0 = triHi ≫ sqY := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0111).app U z,
      ((SSet.stdSimplex.δ (3 : Fin 4) ≫ m0001).app U z,
       (SSet.stdSimplex.δ (3 : Fin 4) ≫ m0011).app U z)) = _
    rw [d3_m0001, d3_m0111, d3_m0011]
    change C.app U (_, (c0_2.app U z, _)) = _
    rw [hc0_2, hC_r0]
    rfl
  have hTLo0_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ TLo0 = SSet.stdSimplex.σ (1 : Fin 2) ≫ f₀₂Y := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0011).app U z,
      ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0001).app U z,
       (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0111).app U z)) = _
    rw [d0_m0111, d0_m0011]
    change C.app U (_, (_, c1_2.app U z)) = _
    rw [hc1_2, hC_t1]
    rfl
  have hTHi0_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ THi0 =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ endpointVertex Y y₂ := by
    ext U z
    change C.app U ((SSet.stdSimplex.δ (0 : Fin 4) ≫ m0111).app U z, (_, _)) = _
    rw [d0_m0111]
    change C.app U (c1_2.app U z, (_, _)) = _
    rw [hc1_2, hC_s1]
    change (endpointVertex Y y₂).app U (pt0 U) =
      (endpointVertex Y y₂).app U ((SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).app U z)
    exact congrArg ((endpointVertex Y y₂).app U) (hpt0 _).symm
  have hTLo0_THi0_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ TLo0 = SSet.stdSimplex.δ (1 : Fin 4) ≫ THi0 := by
    dsimp only [TLo0, THi0]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [cubeLo0, cubeHi0, cubeTet]
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      exact d1_m0011_eq_m0111
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [cubeLo0, cubeHi0, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
      · dsimp only [cubeLo0, cubeHi0, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact d1_m0011_eq_m0111.symm
  have hTLo0_TLo1_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ TLo0 = SSet.stdSimplex.δ (2 : Fin 4) ≫ TLo1 := by
    dsimp only [TLo0, TLo1]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [cubeLo0, cubeLo1, cubeTet]
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
      exact d2_m0001_eq_m0011.symm
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [cubeLo0, cubeLo1, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
        exact d2_m0001_eq_m0011
      · dsimp only [cubeLo0, cubeLo1, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
  have hTHi0_THi1_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ THi0 = SSet.stdSimplex.δ (2 : Fin 4) ≫ THi1 := by
    dsimp only [THi0, THi1]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [cubeHi0, cubeHi1, cubeTet]
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [cubeHi0, cubeHi1, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
        exact d2_m0001_eq_m0011
      · dsimp only [cubeHi0, cubeHi1, cubeTet]
        simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact d2_m0001_eq_m0011.symm
  let P₃_faces : ∀ j : Fin 5, j ≠ 0 → ((Δ[3] : SSet.{u}) ⟶ Y) :=
    fun j hj ↦ match j with
      | ⟨0, _⟩ => absurd rfl hj
      | ⟨1, _⟩ => THi0
      | ⟨2, _⟩ => TLo0
      | ⟨3, _⟩ => SSet.stdSimplex.δ (3 : Fin 5) ≫ P₂
      | ⟨4, _⟩ => uY
  have hP₃_compat : ∀ (j k : Fin 5) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ P₃_faces j hj =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ P₃_faces k hk := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      first | exact absurd hjk (by decide) | exact absurd hj (by decide) |
        (dsimp only [P₃_faces, Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
    · exact hTLo0_THi0_d1.symm
    · rw [hTHi0_THi1_d2, ← hP₂_d1, ← Category.assoc, ← Category.assoc]
      congr 1
      exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
    · rw [hTHi0_d3, huY_d1]
    · rw [hTLo0_TLo1_d2, ← hP₁_d3, ← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (3 : Fin 5))
          (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
          (fun i ↦ by fin_cases i <;> rfl),
        Category.assoc, ← hP₂_d2, ← Category.assoc, ← Category.assoc]
      congr 1
      exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
    · rw [hTLo0_d3, huY_d2]
    · rw [← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.δ (3 : Fin 5))
          (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.δ (4 : Fin 5))
          (fun i ↦ by fin_cases i <;> rfl),
        Category.assoc, hP₂_d4, huY_d3, ← Category.assoc]
      congr 1
      exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
  have hP₃_edge : EdgeIsEquivalence (SSet.Edge.mk' (specialLeftHornEdge (n := 2)
      ((show SSet.horn.IsCompatible P₃_faces from hP₃_compat).desc))) := by
    have hEdgeEq : specialLeftHornEdge (n := 2)
        ((show SSet.horn.IsCompatible P₃_faces from hP₃_compat).desc) =
        (SSet.Edge.id y₀).edge := by
      unfold specialLeftHornEdge
      have hfac : specialLeftHornLeadingEdge.{u} 2 =
          SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4) ≫
            SSet.horn.ι (0 : Fin 5) (4 : Fin 5) (by decide) := by
        apply (cancel_mono (SSet.horn 4 (0 : Fin 5)).ι).1
        rw [specialLeftHornLeadingEdge, SSet.Subcomplex.lift_ι,
          Category.assoc, Category.assoc, SSet.horn.ι_ι]
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      rw [hfac, Category.assoc, Category.assoc,
        (show SSet.horn.IsCompatible P₃_faces from hP₃_compat).ι_desc]
      change SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4) ≫ uY) = _
      rw [huY_d3, ← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2))
          (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (fun i ↦ by fin_cases i <;> rfl),
        Category.assoc, hfhY_0]
      simp only [endpointVertex, SSet.yonedaEquiv_comp, SSet.Edge.id,
        SSet.Edge.ofTruncated_edge, SSet.Truncated.Edge.id_edge]
      change Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y₀ = Y.map (SimplexCategory.σ (0 : Fin 1)).op y₀
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      rw [hσ]
    exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.id y₀) hEdgeEq (edgeIsEquivalence_id y₀)
  obtain ⟨P₃, hP₃⟩ := fillSpecialLeftHorn P₃_faces hP₃_compat hP₃_edge
  have hP₃_d1 : SSet.stdSimplex.δ (1 : Fin 5) ≫ P₃ = THi0 := hP₃ 1 (by decide)
  have hP₃_d2 : SSet.stdSimplex.δ (2 : Fin 5) ≫ P₃ = TLo0 := hP₃ 2 (by decide)
  have hP₃_d3 : SSet.stdSimplex.δ (3 : Fin 5) ≫ P₃ = SSet.stdSimplex.δ (3 : Fin 5) ≫ P₂ :=
    hP₃ 3 (by decide)
  have hP₃_d4 : SSet.stdSimplex.δ (4 : Fin 5) ≫ P₃ = uY := hP₃ 4 (by decide)
  refine ⟨SSet.stdSimplex.δ (0 : Fin 5) ≫ P₃, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
        (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (4 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hP₃_d4]
  · rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
        (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (3 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hP₃_d3, ← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (3 : Fin 5))
        (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hP₂_d0, ← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.σ (1 : Fin 3))
        (𝟙 (Δ[2] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl), Category.id_comp]
  · rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
        (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hP₃_d2, hTLo0_d0]
  · rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
        (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (1 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hP₃_d1, hTHi0_d0]

private def mkFiberPt {Q : SSet.{u}} {q₀ q₂ : Q _⦋0⦌}
    (e : (Δ[1] : SSet.{u}) ⟶ Q)
    (he0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ e = endpointVertex Q q₀)
    (he1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ e = endpointVertex Q q₂) :
    (Δ[0] : SSet.{u}) ⟶ endpointFiber Q q₀ q₂ :=
  pullback.lift (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}))
    (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' e)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_fst]
        congr 1
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        ext U z
        exact (congrFun (congrArg (fun φ ↦ φ.app U) he0) z.1).symm
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_snd]
        congr 1
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
        ext U z
        exact (congrFun (congrArg (fun φ ↦ φ.app U) he1) z.1).symm)

private lemma endpointVertex_comp_hom {X Y : SSet.{u}} (F : X ⟶ Y) (z : X _⦋0⦌) :
    endpointVertex X z ≫ F = endpointVertex Y (F.app (op ⦋0⦌) z) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  simp only [endpointVertex, SSet.yonedaEquiv_const]

/-- Step 3 helper: lift the 2-simplex `α` (as a 1-simplex in `endpointFiber Y y₀ y₂`)
along `endpointFiberQCatMap F` relative to its boundary `bdX`. -/
private lemma liftAlphaToEndpointFiber
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY)
    {x₀ x₂ : X.obj _⦋0⦌}
    (fh f₀₂ : (Δ[1] : SSet.{u}) ⟶ X.obj)
    (hfh_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ fh = endpointVertex X.obj x₀)
    (hfh_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ fh = endpointVertex X.obj x₂)
    (hf₀₂_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₂ = endpointVertex X.obj x₀)
    (hf₀₂_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₂ = endpointVertex X.obj x₂)
    (α : (Δ[2] : SSet.{u}) ⟶ Y.obj)
    (hα_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ α = fh ≫ F.hom)
    (hα_d1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = f₀₂ ≫ F.hom)
    (hα_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ α =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ endpointVertex Y.obj (F.hom.app (op ⦋0⦌) x₂)) :
    ∃ (bdX : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂)
      (β : (Δ[1] : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂)
      (Kβ : (Δ[1] : SSet.{u}) ⟶
        (ihom (Δ[1] : SSet.{u})).obj
          (endpointFiber Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂))),
      SSet.boundary.ι (0 : Fin 2) ≫ bdX = mkFiberPt f₀₂ hf₀₂_0 hf₀₂_1 ∧
      SSet.boundary.ι (1 : Fin 2) ≫ bdX = mkFiberPt fh hfh_0 hfh_1 ∧
      (SSet.boundary.{u} 1).ι ≫ β = bdX ∧
      Kβ ≫ internalHomEdgeEval₀
          (endpointFiber Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂)) =
        β ≫ endpointFiberMap F.hom x₀ x₂ ∧
      Kβ ≫ internalHomEdgeEval₁
          (endpointFiber Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂)) ≫
          pullback.snd (endpointPoint Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂))
            (endpointEvaluation Y.obj) =
        MonoidalClosed.curry (leftConeCollapseMap 1 ≫ α) ∧
      (SSet.boundary.{u} 1).ι ≫ Kβ =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (bdX ≫ endpointFiberMap F.hom x₀ x₂) := by
  let y₀ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₀
  let y₂ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₂
  let pt_fh : (Δ[0] : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂ := mkFiberPt fh hfh_0 hfh_1
  let pt_02 : (Δ[0] : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂ := mkFiberPt f₀₂ hf₀₂_0 hf₀₂_1
  let bdX : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂ :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        let p0 : (Δ[0] : SSet.{u}).obj U :=
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)
        if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then pt_fh.app U p0 else pt_02.app U p0
      naturality := fun U V f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        have hconst : ∀ k : Fin (U.unop.len + 1),
            (SSet.stdSimplex.objEquiv x.1).toOrderHom k =
              (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := by
          intro k
          have hns : ¬ Function.Surjective (SSet.stdSimplex.objEquiv x.1).toOrderHom := x.2
          generalize hg : (SSet.stdSimplex.objEquiv x.1).toOrderHom = g at hns ⊢
          by_cases h0 : g 0 = 0
          · rw [h0]
            by_contra hk
            have hk1 : g k = 1 := by
              match hgk : g k with
              | ⟨0, _⟩ => exact absurd hgk hk
              | ⟨1, _⟩ => rfl
            apply hns; intro b; fin_cases b
            · exact ⟨0, h0⟩
            · exact ⟨k, hk1⟩
          · have h01 : g 0 = 1 := by
              match hg0 : g 0 with
              | ⟨0, _⟩ => exact absurd hg0 h0
              | ⟨1, _⟩ => rfl
            have hge : (1 : Fin 2) ≤ g k := h01 ▸ g.monotone (Fin.zero_le k)
            rw [h01]; exact le_antisymm (Fin.le_last _) hge
        have h0eq : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x.1)).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := hconst (f.unop.toOrderHom 0)
        dsimp only [types_comp_apply]
        change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x.1)).toOrderHom 0 = 0
          then pt_fh.app V _ else pt_02.app V _) =
          (endpointFiber X.obj x₀ x₂).map f
            (if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0
              then pt_fh.app U _ else pt_02.app U _)
        rw [h0eq]
        split_ifs
        · have h0 : (Δ[0] : SSet.{u}).map f
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) =
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0) := by
            apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          rw [← h0, NatTrans.naturality_apply]
        · have h0 : (Δ[0] : SSet.{u}).map f
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0)) =
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const V.unop ⦋0⦌ 0) := by
            apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          rw [← h0, NatTrans.naturality_apply] }
  have hbdX_0 : SSet.boundary.ι (0 : Fin 2) ≫ bdX = pt_02 := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv x).toOrderHom 0) = 0 then
        pt_fh.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
      else pt_02.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) =
      pt_02.app U x
    have hx0 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 := Fin.eq_zero _
    rw [hx0]; simp only [Fin.isValue, show (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 from rfl,
      one_ne_zero, ↓reduceIte]
    congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hbdX_1 : SSet.boundary.ι (1 : Fin 2) ≫ bdX = pt_fh := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        ((SSet.stdSimplex.objEquiv x).toOrderHom 0) = 0 then
        pt_fh.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))
      else pt_02.app U (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0))) =
      pt_fh.app U x
    have hx0 : (SSet.stdSimplex.objEquiv x).toOrderHom 0 = 0 := Fin.eq_zero _
    rw [hx0]; simp only [Fin.isValue, show (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 from rfl,
      ↓reduceIte]
    congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  let αSq : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    MonoidalClosed.curry (leftConeCollapseMap 1 ≫ α)
  let αFiber : (Δ[1] : SSet.{u}) ⟶ endpointFiber Y.obj y₀ y₂ :=
    pullback.lift (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u})) αSq
      (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, endpointPoint, endpointEvaluation,
            CartesianMonoidalCategory.lift_fst]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
          dsimp only [αSq]
          rw [MonoidalClosed.uncurry_curry]
          unfold MonoidalClosed.curry'
          rw [MonoidalClosed.uncurry_curry]
          ext U z
          have hcol : (leftConeCollapseMap 1).app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1, z.2) =
              (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).app U z.1 := by
            apply SSet.stdSimplex.ext; intro i
            change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom
                ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0 then (0 : Fin 3) else _) = 0
            generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
          change (endpointVertex Y.obj y₀).app U z.1 =
            α.app U ((leftConeCollapseMap 1).app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U z.1, z.2))
          rw [hcol]
          have hv0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ α =
              endpointVertex Y.obj y₀ := by
            rw [stdSimplex_map_eq (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))
                (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3))
                (fun i ↦ by fin_cases i; rfl),
              Category.assoc, hα_d2, ← Category.assoc, hfh_0, endpointVertex_comp_hom]
          exact (congrFun (congrArg (fun φ ↦ φ.app U) hv0) z.1).symm
        · simp only [Category.assoc, endpointPoint, endpointEvaluation,
            CartesianMonoidalCategory.lift_snd]
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left]
          dsimp only [αSq]
          rw [MonoidalClosed.uncurry_curry]
          unfold MonoidalClosed.curry'
          rw [MonoidalClosed.uncurry_curry]
          ext U z
          have hcol : (leftConeCollapseMap 1).app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1, z.2) =
              (SSet.stdSimplex.δ (0 : Fin 3)).app U z.2 := by
            apply SSet.stdSimplex.ext; intro i
            change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom
                ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0 then (0 : Fin 3) else _) = _
            generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j
            generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = k; fin_cases k <;> rfl
          change (endpointVertex Y.obj y₂).app U z.1 =
            α.app U ((leftConeCollapseMap 1).app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U z.1, z.2))
          rw [hcol]
          have hval := congrFun (congrArg (fun φ ↦ φ.app U) hα_d0) z.2
          refine (hval.trans ?_).symm
          change (endpointVertex Y.obj y₂).app U ((SSet.stdSimplex.σ (0 : Fin 1)).app U z.2) =
            (endpointVertex Y.obj y₂).app U z.1
          congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  have hbd_compat : bdX ≫ endpointFiberMap F.hom x₀ x₂ = (SSet.boundary.{u} 1).ι ≫ αFiber := by
    apply SSet.boundary.hom_ext
    intro j
    fin_cases j
    · change SSet.boundary.ι (0 : Fin 2) ≫ bdX ≫ endpointFiberMap F.hom x₀ x₂ =
        SSet.boundary.ι (0 : Fin 2) ≫ (SSet.boundary 1).ι ≫ αFiber
      rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι, hbdX_0]
      apply pullback.hom_ext
      · exact Subsingleton.elim _ _
      · dsimp only [pt_02, mkFiberPt, αFiber, endpointFiberMap]
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left]
        dsimp only [αSq]
        rw [MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        ext U z
        have hcol : (leftConeCollapseMap 1).app U (z.1, (SSet.stdSimplex.δ (0 : Fin 2)).app U z.2) =
            (SSet.stdSimplex.δ (1 : Fin 3)).app U z.1 := by
          apply SSet.stdSimplex.ext; intro i
          change (if (SSet.stdSimplex.objEquiv z.1).toOrderHom i = 0 then (0 : Fin 3)
            else ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)).succ) =
            (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z.1).toOrderHom i)
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
          generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
          fin_cases j1 <;> fin_cases j2 <;> rfl
        change (f₀₂ ≫ F.hom).app U z.1 =
          α.app U ((leftConeCollapseMap 1).app U (z.1, (SSet.stdSimplex.δ (0 : Fin 2)).app U z.2))
        rw [hcol]
        exact (congrFun (congrArg (fun φ ↦ φ.app U) hα_d1) z.1).symm
    · change SSet.boundary.ι (1 : Fin 2) ≫ bdX ≫ endpointFiberMap F.hom x₀ x₂ =
        SSet.boundary.ι (1 : Fin 2) ≫ (SSet.boundary 1).ι ≫ αFiber
      rw [← Category.assoc, ← Category.assoc, SSet.boundary.ι_ι, hbdX_1]
      apply pullback.hom_ext
      · exact Subsingleton.elim _ _
      · dsimp only [pt_fh, mkFiberPt, αFiber, endpointFiberMap]
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, Category.assoc, pullback.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left]
        dsimp only [αSq]
        rw [MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        ext U z
        have hcol : (leftConeCollapseMap 1).app U (z.1, (SSet.stdSimplex.δ (1 : Fin 2)).app U z.2) =
            (SSet.stdSimplex.δ (2 : Fin 3)).app U z.1 := by
          apply SSet.stdSimplex.ext; intro i
          change (if (SSet.stdSimplex.objEquiv z.1).toOrderHom i = 0 then (0 : Fin 3)
            else ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)).succ) =
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z.1).toOrderHom i)
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
          generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
          fin_cases j1 <;> fin_cases j2 <;> rfl
        change (fh ≫ F.hom).app U z.1 =
          α.app U ((leftConeCollapseMap 1).app U (z.1, (SSet.stdSimplex.δ (1 : Fin 2)).app U z.2))
        rw [hcol]
        exact (congrFun (congrArg (fun φ ↦ φ.app U) hα_d2) z.1).symm
  obtain ⟨β, Kβ, hβ_bd, hKβ_0, hKβ_1, hKβ_bd⟩ :=
    endpointFiberQCatMap_relativeHomotopyLift F hX hY hlocal x₀ x₂ 1 bdX αFiber hbd_compat
  refine ⟨bdX, β, Kβ, hbdX_0, hbdX_1, hβ_bd, hKβ_0, ?_, hKβ_bd⟩
  change Kβ ≫ internalHomEdgeEval₁ (endpointFiber Y.obj y₀ y₂) = αFiber at hKβ_1
  rw [← Category.assoc, hKβ_1]
  exact pullback.lift_snd _ _ _

/-- Step 4 helper: uncurry `β : Δ[1] ⟶ endpointFiber X x₀ x₂` to a square `sqβ` and fill
`Λ[3, 0]` in `X` to obtain `uX : Δ[3] ⟶ X` with `d₀ uX` having the expected boundary. -/
private lemma squareToTetraX
    {X : SSet.{u}} [SSet.Quasicategory X]
    {x₀ x₂ : X _⦋0⦌}
    (fh f₀₂ : (Δ[1] : SSet.{u}) ⟶ X)
    (hfh_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ fh = endpointVertex X x₀)
    (hfh_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ fh = endpointVertex X x₂)
    (hf₀₂_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₂ = endpointVertex X x₀)
    (hf₀₂_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₂ = endpointVertex X x₂)
    (bdX : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ endpointFiber X x₀ x₂)
    (hbdX_0 : SSet.boundary.ι (0 : Fin 2) ≫ bdX = mkFiberPt f₀₂ hf₀₂_0 hf₀₂_1)
    (hbdX_1 : SSet.boundary.ι (1 : Fin 2) ≫ bdX = mkFiberPt fh hfh_0 hfh_1)
    (β : (Δ[1] : SSet.{u}) ⟶ endpointFiber X x₀ x₂)
    (hβ_bd : (SSet.boundary.{u} 1).ι ≫ β = bdX) :
    ∃ uX : (Δ[3] : SSet.{u}) ⟶ X,
      let sqβ := MonoidalClosed.uncurry
        (β ≫ pullback.snd (endpointPoint X x₀ x₂) (endpointEvaluation X))
      SSet.stdSimplex.δ (1 : Fin 4) ≫ uX = triHi ≫ sqβ ∧
      SSet.stdSimplex.δ (2 : Fin 4) ≫ uX = triLo ≫ sqβ ∧
      SSet.stdSimplex.δ (3 : Fin 4) ≫ uX = SSet.stdSimplex.σ (0 : Fin 2) ≫ fh ∧
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) ≫ uX = fh ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) ≫ uX = f₀₂ ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) ≫ uX =
        SSet.stdSimplex.σ (0 : Fin 1) ≫ endpointVertex X x₂ := by
  let βEv : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    β ≫ pullback.snd (endpointPoint X x₀ x₂) (endpointEvaluation X)
  let sqβ : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ X := MonoidalClosed.uncurry βEv
  have hsqβ_s0 : ∀ {U} (t : (Δ[1] : SSet.{u}).obj U),
      sqβ.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, t) =
        (endpointVertex X x₀).app U ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
    intro U t
    have hcond : βEv ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app X =
        CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
          MonoidalClosed.curry' (endpointVertex X x₀) := by
      have h := congrArg (fun φ ↦ φ ≫ CartesianMonoidalCategory.fst _ _)
        (show βEv ≫ endpointEvaluation X =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ endpointPoint X x₀ x₂ by
          dsimp only [βEv]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]; congr 1)
      simpa only [endpointEvaluation, endpointPoint, Category.assoc,
        CartesianMonoidalCategory.lift_fst] using h
    have hu' := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit _)] at hu'
    unfold MonoidalClosed.curry' at hu'
    rw [MonoidalClosed.uncurry_curry] at hu'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) hu') (p0, t)
    have hpt : (SSet.stdSimplex.δ (1 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change sqβ.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p0, t) =
      (endpointVertex X x₀).app U p0 at hu
    rw [hpt] at hu
    exact hu
  have hsqβ_s1 : ∀ {U} (t : (Δ[1] : SSet.{u}).obj U),
      sqβ.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, t) =
        (endpointVertex X x₂).app U ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
    intro U t
    have hcond : βEv ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app X =
        CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫
          MonoidalClosed.curry' (endpointVertex X x₂) := by
      have h := congrArg (fun φ ↦ φ ≫ CartesianMonoidalCategory.snd _ _)
        (show βEv ≫ endpointEvaluation X =
          CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{u}) ≫ endpointPoint X x₀ x₂ by
          dsimp only [βEv]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]; congr 1)
      simpa only [endpointEvaluation, endpointPoint, Category.assoc,
        CartesianMonoidalCategory.lift_snd] using h
    have hu' := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit _)] at hu'
    unfold MonoidalClosed.curry' at hu'
    rw [MonoidalClosed.uncurry_curry] at hu'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) hu') (p0, t)
    have hpt : (SSet.stdSimplex.δ (0 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change sqβ.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U p0, t) =
      (endpointVertex X x₂).app U p0 at hu
    rw [hpt] at hu
    exact hu
  have hsqβ_t0 : ∀ {U} (s : (Δ[1] : SSet.{u}).obj U),
      sqβ.app U (s, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) =
        fh.app U s := by
    intro U s
    have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ βEv =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' fh := by
      dsimp only [βEv]
      rw [← SSet.boundary.ι_ι (1 : Fin 2), Category.assoc, ← Category.assoc (SSet.boundary 1).ι,
        hβ_bd, ← Category.assoc, hbdX_1]
      exact pullback.lift_snd _ _ _
    have hu' := congrArg MonoidalClosed.uncurry h0
    rw [MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (1 : Fin 2)),
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit _)] at hu'
    unfold MonoidalClosed.curry' at hu'
    rw [MonoidalClosed.uncurry_curry] at hu'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) hu') (s, p0)
    have hpt : (SSet.stdSimplex.δ (1 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change sqβ.app U (s, (SSet.stdSimplex.δ (1 : Fin 2)).app U p0) = fh.app U s at hu
    rw [hpt] at hu
    exact hu
  have hsqβ_t1 : ∀ {U} (s : (Δ[1] : SSet.{u}).obj U),
      sqβ.app U (s, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1) =
        f₀₂.app U s := by
    intro U s
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ βEv =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' f₀₂ := by
      dsimp only [βEv]
      rw [← SSet.boundary.ι_ι (0 : Fin 2), Category.assoc, ← Category.assoc (SSet.boundary 1).ι,
        hβ_bd, ← Category.assoc, hbdX_0]
      exact pullback.lift_snd _ _ _
    have hu' := congrArg MonoidalClosed.uncurry h1
    rw [MonoidalClosed.uncurry_natural_left (f := SSet.stdSimplex.δ (0 : Fin 2)),
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit _)] at hu'
    unfold MonoidalClosed.curry' at hu'
    rw [MonoidalClosed.uncurry_curry] at hu'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) hu') (s, p0)
    have hpt : (SSet.stdSimplex.δ (0 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change sqβ.app U (s, (SSet.stdSimplex.δ (0 : Fin 2)).app U p0) = f₀₂.app U s at hu
    rw [hpt] at hu
    exact hu
  let uX_faces : ∀ j : Fin 4, j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ X) :=
    fun j hj ↦ match j with
      | ⟨0, _⟩ => absurd rfl hj
      | ⟨1, _⟩ => triHi ≫ sqβ
      | ⟨2, _⟩ => triLo ≫ sqβ
      | ⟨3, _⟩ => SSet.stdSimplex.σ (0 : Fin 2) ≫ fh
  have huX_compat : ∀ (j k : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j < k),
      SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ uX_faces j hj =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ uX_faces k hk := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      first | exact absurd hjk (by decide) | exact absurd hj (by decide) |
        (dsimp only [uX_faces, Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
    · rw [← Category.assoc, ← Category.assoc]; congr 1
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [triHi, triLo]; simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      · dsimp only [triHi, triLo]; simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
    · ext U z
      have hs : (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2)).app U z = z := by
        have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
          stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
        exact congrFun (congrArg (fun φ ↦ φ.app U) h) z
      have ht : (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2)).app U z =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
            SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :=
          stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
        rw [congrFun (congrArg (fun φ ↦ φ.app U) h) z]
        apply SSet.stdSimplex.ext; intro i; rfl
      have h1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
        stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      change sqβ.app U ((SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2)).app U z,
        (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2)).app U z) =
        fh.app U ((SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2)).app U z)
      rw [hs, ht, hsqβ_t0, congrFun (congrArg (fun φ ↦ φ.app U) h1) z]
      rfl
    · ext U z
      have hs : (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2)).app U z =
          (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
        have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) =
            SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :=
          stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
        rw [congrFun (congrArg (fun φ ↦ φ.app U) h) z]
        apply SSet.stdSimplex.ext; intro i; rfl
      change sqβ.app U ((SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2)).app U z, _) =
        (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ fh).app U z
      rw [hs, hsqβ_s0]
      have hfac : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ fh =
          SSet.stdSimplex.σ (0 : Fin 1) ≫ endpointVertex X x₀ := by
        rw [← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2))
            (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (1 : Fin 2))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hfh_0]
      rw [hfac]
      change (endpointVertex X x₀).app U _ = (endpointVertex X x₀).app U ((SSet.stdSimplex.σ (0 : Fin 1)).app U z)
      congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have huX_edge : EdgeIsEquivalence (SSet.Edge.mk' (specialLeftHornEdge (n := 1)
      ((show SSet.horn.IsCompatible uX_faces from huX_compat).desc))) := by
    have hEdgeEq : specialLeftHornEdge (n := 1)
        ((show SSet.horn.IsCompatible uX_faces from huX_compat).desc) =
        (SSet.Edge.id x₀).edge := by
      unfold specialLeftHornEdge
      have hfac : specialLeftHornLeadingEdge.{u} 1 =
          SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.horn.ι (0 : Fin 4) (3 : Fin 4) (by decide) := by
        apply (cancel_mono (SSet.horn 3 (0 : Fin 4)).ι).1
        rw [specialLeftHornLeadingEdge, SSet.Subcomplex.lift_ι, Category.assoc, SSet.horn.ι_ι]
        exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      rw [hfac, Category.assoc,
        (show SSet.horn.IsCompatible uX_faces from huX_compat).ι_desc]
      change SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ fh) = _
      rw [← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2))
          (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (fun i ↦ by fin_cases i <;> rfl),
        Category.assoc, hfh_0]
      simp only [endpointVertex, SSet.yonedaEquiv_comp, SSet.Edge.id,
        SSet.Edge.ofTruncated_edge, SSet.Truncated.Edge.id_edge]
      change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀ =
        X.map (SimplexCategory.σ (0 : Fin 1)).op x₀
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      rw [hσ]
    exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.id x₀) hEdgeEq (edgeIsEquivalence_id x₀)
  obtain ⟨uX, huX⟩ := fillSpecialLeftHorn uX_faces huX_compat huX_edge
  have huX_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ uX = triHi ≫ sqβ := huX 1 (by decide)
  have huX_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ uX = triLo ≫ sqβ := huX 2 (by decide)
  have huX_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ uX = SSet.stdSimplex.σ (0 : Fin 2) ≫ fh :=
    huX 3 (by decide)
  let αX : (Δ[2] : SSet.{u}) ⟶ X := SSet.stdSimplex.δ (0 : Fin 4) ≫ uX
  have hαX_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ αX = fh := by
    dsimp only [αX]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4))
        (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, huX_d3, ← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2))
        (𝟙 (Δ[1] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl),
      Category.id_comp]
  have hαX_d1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ αX = f₀₂ := by
    dsimp only [αX]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4))
        (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, huX_d2]
    ext U z
    have hs : (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2)).app U z = z := by
      have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
        stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      exact congrFun (congrArg (fun φ ↦ φ.app U) h) z
    have ht : (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2)).app U z =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
          SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :=
        stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      rw [congrFun (congrArg (fun φ ↦ φ.app U) h) z]
      apply SSet.stdSimplex.ext; intro i; rfl
    change sqβ.app U ((SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2)).app U z,
      (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2)).app U z) = f₀₂.app U z
    rw [hs, ht, hsqβ_t1]
  have hαX_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ αX =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ endpointVertex X x₂ := by
    dsimp only [αX]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4))
        (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, huX_d1]
    ext U z
    have hs : (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2)).app U z =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
          SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :=
        stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i <;> rfl)
      rw [congrFun (congrArg (fun φ ↦ φ.app U) h) z]
      apply SSet.stdSimplex.ext; intro i; rfl
    change sqβ.app U ((SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2)).app U z, _) = _
    rw [hs, hsqβ_s1]
    change (endpointVertex X x₂).app U _ =
      (endpointVertex X x₂).app U ((SSet.stdSimplex.σ (0 : Fin 1)).app U z)
    congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  exact ⟨uX, huX_d1, huX_d2, huX_d3, hαX_d2, hαX_d1, hαX_d0⟩

/-- Step 6 helper: uncurry `Kβ` twice into a cube `C : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ Y` and collapse
it with `uX ≫ F` via `cubePrismCollapse` into `τ : Δ[3] ⟶ Y`. -/
private lemma homotopyCubeToPrism
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    {x₀ x₂ : X.obj _⦋0⦌}
    (fh f₀₂ : (Δ[1] : SSet.{u}) ⟶ X.obj)
    (hfh_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ fh = endpointVertex X.obj x₀)
    (hfh_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ fh = endpointVertex X.obj x₂)
    (hf₀₂_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₂ = endpointVertex X.obj x₀)
    (hf₀₂_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₂ = endpointVertex X.obj x₂)
    (α : (Δ[2] : SSet.{u}) ⟶ Y.obj)
    (hα_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ α = fh ≫ F.hom)
    (hα_d1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = f₀₂ ≫ F.hom)
    (hα_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ α =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ endpointVertex Y.obj (F.hom.app (op ⦋0⦌) x₂))
    (bdX : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂)
    (hbdX_0 : SSet.boundary.ι (0 : Fin 2) ≫ bdX = mkFiberPt f₀₂ hf₀₂_0 hf₀₂_1)
    (hbdX_1 : SSet.boundary.ι (1 : Fin 2) ≫ bdX = mkFiberPt fh hfh_0 hfh_1)
    (β : (Δ[1] : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂)
    (Kβ : (Δ[1] : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj
        (endpointFiber Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂)))
    (hKβ_0 : Kβ ≫ internalHomEdgeEval₀
        (endpointFiber Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂)) =
      β ≫ endpointFiberMap F.hom x₀ x₂)
    (hKβ_1 : Kβ ≫ internalHomEdgeEval₁
        (endpointFiber Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂)) ≫
        pullback.snd (endpointPoint Y.obj (F.hom.app (op ⦋0⦌) x₀) (F.hom.app (op ⦋0⦌) x₂))
          (endpointEvaluation Y.obj) =
      MonoidalClosed.curry (leftConeCollapseMap 1 ≫ α))
    (hKβ_bd : (SSet.boundary.{u} 1).ι ≫ Kβ =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (bdX ≫ endpointFiberMap F.hom x₀ x₂))
    (uX : (Δ[3] : SSet.{u}) ⟶ X.obj)
    (huX_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ uX =
      triHi ≫ MonoidalClosed.uncurry
        (β ≫ pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj)))
    (huX_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ uX =
      triLo ≫ MonoidalClosed.uncurry
        (β ≫ pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj)))
    (huX_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ uX = SSet.stdSimplex.σ (0 : Fin 2) ≫ fh) :
    ∃ τ : (Δ[3] : SSet.{u}) ⟶ Y.obj,
      SSet.stdSimplex.δ (3 : Fin 4) ≫ τ = (SSet.stdSimplex.δ (0 : Fin 4) ≫ uX) ≫ F.hom ∧
      SSet.stdSimplex.δ (2 : Fin 4) ≫ τ = α ∧
      SSet.stdSimplex.δ (1 : Fin 4) ≫ τ = SSet.stdSimplex.σ (1 : Fin 2) ≫ f₀₂ ≫ F.hom ∧
      SSet.stdSimplex.δ (0 : Fin 4) ≫ τ =
        SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
          endpointVertex Y.obj (F.hom.app (op ⦋0⦌) x₂) := by
  let _ : SSet.Quasicategory Y.obj := Y.property
  let y₀ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₀
  let y₂ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₂
  let βEv : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X.obj :=
    β ≫ pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj)
  let sqβ : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ X.obj := MonoidalClosed.uncurry βEv
  let αSq : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    MonoidalClosed.curry (leftConeCollapseMap 1 ≫ α)
  let pt_fh : (Δ[0] : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂ := mkFiberPt fh hfh_0 hfh_1
  let pt_02 : (Δ[0] : SSet.{u}) ⟶ endpointFiber X.obj x₀ x₂ := mkFiberPt f₀₂ hf₀₂_0 hf₀₂_1
  let KβEv : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom (Δ[1] : SSet.{u})).obj Y.obj) :=
    Kβ ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj))
  let C : ((Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) ⟶ Y.obj :=
    MonoidalClosed.uncurry (MonoidalClosed.uncurry KβEv)
  have hC_s0 : ∀ {U} (r t : (Δ[1] : SSet.{u}).obj U),
      C.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, (r, t)) =
        (endpointVertex Y.obj y₀).app U ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
    intro U r t
    have hcond : MonoidalClosed.uncurry KβEv ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Y.obj =
        CartesianMonoidalCategory.toUnit ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ≫
          MonoidalClosed.curry' (endpointVertex Y.obj y₀) := by
      have h1 : MonoidalClosed.uncurry KβEv =
          MonoidalClosed.uncurry Kβ ≫
            pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) := by
        dsimp only [KβEv]; rw [MonoidalClosed.uncurry_natural_right]
      rw [h1]
      have h2 := congrArg (fun φ ↦ MonoidalClosed.uncurry Kβ ≫ φ ≫ CartesianMonoidalCategory.fst _ _)
        (pullback.condition (f := endpointPoint Y.obj y₀ y₂) (g := endpointEvaluation Y.obj)).symm
      have h2' : MonoidalClosed.uncurry Kβ ≫
          pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) ≫
          (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Y.obj =
          (MonoidalClosed.uncurry Kβ ≫
            pullback.fst (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj)) ≫
          MonoidalClosed.curry' (endpointVertex Y.obj y₀) := by
        simpa only [endpointEvaluation, endpointPoint, Category.assoc,
          CartesianMonoidalCategory.lift_fst] using h2
      rw [Category.assoc, h2']
      congr 1
    have hu' := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit _)] at hu'
    unfold MonoidalClosed.curry' at hu'
    rw [MonoidalClosed.uncurry_curry] at hu'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) hu') (p0, (r, t))
    have hpt : (SSet.stdSimplex.δ (1 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change C.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U p0, (r, t)) =
      (endpointVertex Y.obj y₀).app U p0 at hu
    rw [hpt] at hu
    exact hu
  have hC_s1 : ∀ {U} (r t : (Δ[1] : SSet.{u}).obj U),
      C.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, (r, t)) =
        (endpointVertex Y.obj y₂).app U ((Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
    intro U r t
    have hcond : MonoidalClosed.uncurry KβEv ≫
        (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Y.obj =
        CartesianMonoidalCategory.toUnit ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ≫
          MonoidalClosed.curry' (endpointVertex Y.obj y₂) := by
      have h1 : MonoidalClosed.uncurry KβEv =
          MonoidalClosed.uncurry Kβ ≫
            pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) := by
        dsimp only [KβEv]; rw [MonoidalClosed.uncurry_natural_right]
      rw [h1]
      have h2 := congrArg (fun φ ↦ MonoidalClosed.uncurry Kβ ≫ φ ≫ CartesianMonoidalCategory.snd _ _)
        (pullback.condition (f := endpointPoint Y.obj y₀ y₂) (g := endpointEvaluation Y.obj)).symm
      have h2' : MonoidalClosed.uncurry Kβ ≫
          pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) ≫
          (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Y.obj =
          (MonoidalClosed.uncurry Kβ ≫
            pullback.fst (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj)) ≫
          MonoidalClosed.curry' (endpointVertex Y.obj y₂) := by
        simpa only [endpointEvaluation, endpointPoint, Category.assoc,
          CartesianMonoidalCategory.lift_snd] using h2
      rw [Category.assoc, h2']
      congr 1
    have hu' := congrArg MonoidalClosed.uncurry hcond
    rw [MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_natural_left (f := CartesianMonoidalCategory.toUnit _)] at hu'
    unfold MonoidalClosed.curry' at hu'
    rw [MonoidalClosed.uncurry_curry] at hu'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) hu') (p0, (r, t))
    have hpt : (SSet.stdSimplex.δ (0 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change C.app U ((SSet.stdSimplex.δ (0 : Fin 2)).app U p0, (r, t)) =
      (endpointVertex Y.obj y₂).app U p0 at hu
    rw [hpt] at hu
    exact hu
  have hC_r0 : ∀ {U} (s t : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, t)) =
        (sqβ ≫ F.hom).app U (s, t) := by
    intro U s t
    have h0 : KβEv ≫ internalHomEdgeEval₀ ((ihom (Δ[1] : SSet.{u})).obj Y.obj) =
        βEv ≫ (ihom (Δ[1] : SSet.{u})).map F.hom := by
      dsimp only [KβEv, βEv]
      have hnat0 : (ihom (Δ[1] : SSet.{u})).map
          (pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj)) ≫
          internalHomEdgeEval₀ ((ihom (Δ[1] : SSet.{u})).obj Y.obj) =
          internalHomEdgeEval₀ (endpointFiber Y.obj y₀ y₂) ≫
            pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) := by
        unfold internalHomEdgeEval₀ internalHomEvaluationAtVertex
        rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
          Category.assoc, ← Category.assoc (𝟙_ SSet.{u} ◁ _)]
        have hex : (𝟙_ SSet.{u} ◁ (ihom (Δ[1] : SSet.{u})).map
            (pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj))) ≫
            ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ⊗ₘ 𝟙 _) =
            ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0 ⊗ₘ 𝟙 _) ≫
            ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map
              (pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj))) := by
          rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
        rw [hex, Category.assoc, ihom.ev_naturality]
        simp only [Category.assoc]
      rw [Category.assoc, hnat0, ← Category.assoc, hKβ_0]
      change β ≫ endpointFiberMap F.hom x₀ x₂ ≫
          pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) = _
      dsimp only [endpointFiberMap]
      rw [pullback.lift_snd, Category.assoc]
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) (congrArg MonoidalClosed.uncurry h0)) (s, t)
    rw [MonoidalClosed.uncurry_natural_right] at hu
    exact hu
  have hC_r1 : ∀ {U} (s t : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, t)) =
        (leftConeCollapseMap 1 ≫ α).app U (s, t) := by
    intro U s t
    have h1 : KβEv ≫ internalHomEdgeEval₁ ((ihom (Δ[1] : SSet.{u})).obj Y.obj) = αSq := by
      dsimp only [KβEv]
      have hnat1 : (ihom (Δ[1] : SSet.{u})).map
          (pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj)) ≫
          internalHomEdgeEval₁ ((ihom (Δ[1] : SSet.{u})).obj Y.obj) =
          internalHomEdgeEval₁ (endpointFiber Y.obj y₀ y₂) ≫
            pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) := by
        unfold internalHomEdgeEval₁ internalHomEvaluationAtVertex
        rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
          Category.assoc, ← Category.assoc (𝟙_ SSet.{u} ◁ _)]
        have hex : (𝟙_ SSet.{u} ◁ (ihom (Δ[1] : SSet.{u})).map
            (pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj))) ≫
            ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ⊗ₘ 𝟙 _) =
            ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1 ⊗ₘ 𝟙 _) ≫
            ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map
              (pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj))) := by
          rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
        rw [hex, Category.assoc, ihom.ev_naturality]
        simp only [Category.assoc]
      rw [Category.assoc, hnat1, hKβ_1]
    have hu := congrFun (congrArg (fun φ ↦ φ.app U) (congrArg MonoidalClosed.uncurry h1)) (s, t)
    dsimp only [αSq] at hu
    rw [MonoidalClosed.uncurry_curry] at hu
    exact hu
  have hC_t0 : ∀ {U} (s r : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, (r, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0)) =
        (fh ≫ F.hom).app U s := by
    intro U s r
    have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ KβEv =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u}))
          (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' (fh ≫ F.hom)) := by
      dsimp only [KβEv]
      rw [← SSet.boundary.ι_ι (1 : Fin 2), Category.assoc, ← Category.assoc (SSet.boundary 1).ι,
        hKβ_bd]
      apply MonoidalClosed.uncurry_injective
      unfold constantInternalHomFamily
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      rw [← Category.assoc, ← Category.assoc]
      simp only [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
      rw [← Category.assoc (SSet.boundary.ι (1 : Fin 2)), hbdX_1]
      congr 1
      have hmap_snd : endpointFiberMap F.hom x₀ x₂ ≫
          pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) =
          pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj) ≫
            (ihom (Δ[1] : SSet.{u})).map F.hom :=
        pullback.lift_snd _ _ _
      rw [hmap_snd, ← Category.assoc,
        show pt_fh ≫ pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj) =
          CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' fh from
          pullback.lift_snd _ _ _, Category.assoc]
      congr 1
    have hu1 := congrArg MonoidalClosed.uncurry h0
    rw [MonoidalClosed.uncurry_natural_left] at hu1
    unfold constantInternalHomFamily at hu1
    rw [MonoidalClosed.uncurry_curry] at hu1
    have hu2' := congrArg MonoidalClosed.uncurry hu1
    rw [MonoidalClosed.uncurry_natural_left (f := (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2)),
      ← Category.assoc,
      MonoidalClosed.uncurry_natural_left
        (f := CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.toUnit _)] at hu2'
    unfold MonoidalClosed.curry' at hu2'
    rw [MonoidalClosed.uncurry_curry] at hu2'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu2 := congrFun (congrArg (fun φ ↦ φ.app U) hu2') (s, (r, p0))
    have hpt : (SSet.stdSimplex.δ (1 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change C.app U (s, (r, (SSet.stdSimplex.δ (1 : Fin 2)).app U p0)) = (fh ≫ F.hom).app U s at hu2
    rw [hpt] at hu2
    exact hu2
  have hC_t1 : ∀ {U} (s r : (Δ[1] : SSet.{u}).obj U),
      C.app U (s, (r, (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1)) =
        (f₀₂ ≫ F.hom).app U s := by
    intro U s r
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ KβEv =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u}))
          (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' (f₀₂ ≫ F.hom)) := by
      dsimp only [KβEv]
      rw [← SSet.boundary.ι_ι (0 : Fin 2), Category.assoc, ← Category.assoc (SSet.boundary 1).ι,
        hKβ_bd]
      apply MonoidalClosed.uncurry_injective
      unfold constantInternalHomFamily
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      rw [← Category.assoc, ← Category.assoc]
      simp only [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
      rw [← Category.assoc (SSet.boundary.ι (0 : Fin 2)), hbdX_0]
      congr 1
      have hmap_snd : endpointFiberMap F.hom x₀ x₂ ≫
          pullback.snd (endpointPoint Y.obj y₀ y₂) (endpointEvaluation Y.obj) =
          pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj) ≫
            (ihom (Δ[1] : SSet.{u})).map F.hom :=
        pullback.lift_snd _ _ _
      rw [hmap_snd, ← Category.assoc,
        show pt_02 ≫ pullback.snd (endpointPoint X.obj x₀ x₂) (endpointEvaluation X.obj) =
          CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ MonoidalClosed.curry' f₀₂ from
          pullback.lift_snd _ _ _, Category.assoc]
      congr 1
    have hu1 := congrArg MonoidalClosed.uncurry h1
    rw [MonoidalClosed.uncurry_natural_left] at hu1
    unfold constantInternalHomFamily at hu1
    rw [MonoidalClosed.uncurry_curry] at hu1
    have hu2' := congrArg MonoidalClosed.uncurry hu1
    rw [MonoidalClosed.uncurry_natural_left (f := (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.δ (0 : Fin 2)),
      ← Category.assoc,
      MonoidalClosed.uncurry_natural_left
        (f := CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.toUnit _)] at hu2'
    unfold MonoidalClosed.curry' at hu2'
    rw [MonoidalClosed.uncurry_curry] at hu2'
    let p0 : (Δ[0] : SSet.{u}).obj U :=
      (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hu2 := congrFun (congrArg (fun φ ↦ φ.app U) hu2') (s, (r, p0))
    have hpt : (SSet.stdSimplex.δ (0 : Fin 2)).app U p0 =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1 := by
      apply SSet.stdSimplex.ext; intro i; rfl
    change C.app U (s, (r, (SSet.stdSimplex.δ (0 : Fin 2)).app U p0)) = (f₀₂ ≫ F.hom).app U s at hu2
    rw [hpt] at hu2
    exact hu2
  exact cubePrismCollapse (fh ≫ F.hom) (f₀₂ ≫ F.hom)
    (by rw [← Category.assoc, hfh_0, endpointVertex_comp_hom])
    α hα_d2 hα_d1 hα_d0 (sqβ ≫ F.hom) (uX ≫ F.hom)
    (by rw [← Category.assoc, huX_d1, Category.assoc])
    (by rw [← Category.assoc, huX_d2, Category.assoc])
    (by rw [← Category.assoc, huX_d3, Category.assoc])
    C hC_s0 hC_s1 hC_r0 hC_r1 hC_t0 hC_t1

/-- Steps 7–8 helper: fill `Λ[4, 2]` in `Y` from `τ`, `σY`, `σX ≫ F` to obtain `ω`, and
curry `prismToTetra ≫ ω` into the relative homotopy `K : Δ[2] ⟶ ihom Δ[1] Y`. -/
private lemma prismToRelativeHomotopy2
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (fX : (SSet.boundary.{u} 2 : SSet.{u}) ⟶ X.obj)
    (g₀ : (Δ[2] : SSet.{u}) ⟶ Y.obj)
    (x₂ : X.obj _⦋0⦌)
    (hf₁₂_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.boundary.ι (0 : Fin 3) ≫ fX =
      endpointVertex X.obj x₂)
    (σY : (Δ[3] : SSet.{u}) ⟶ Y.obj)
    (hσY_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ σY =
      SSet.stdSimplex.σ (1 : Fin 2) ≫ (SSet.boundary.ι (0 : Fin 3) ≫ fX) ≫ F.hom)
    (hσY_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ σY = g₀)
    (σX : (Δ[3] : SSet.{u}) ⟶ X.obj)
    (hσX_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ σX =
      SSet.stdSimplex.σ (1 : Fin 2) ≫ (SSet.boundary.ι (0 : Fin 3) ≫ fX))
    (hσ_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ σY = (SSet.stdSimplex.δ (3 : Fin 4) ≫ σX) ≫ F.hom)
    (hlX_bd : (SSet.boundary.{u} 2).ι ≫ SSet.stdSimplex.δ (2 : Fin 4) ≫ σX = fX)
    (τ : (Δ[3] : SSet.{u}) ⟶ Y.obj)
    (hτ_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ τ = (SSet.stdSimplex.δ (1 : Fin 4) ≫ σX) ≫ F.hom)
    (hτ_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ τ = SSet.stdSimplex.δ (1 : Fin 4) ≫ σY)
    (hτ_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ τ =
      SSet.stdSimplex.σ (1 : Fin 2) ≫ (SSet.boundary.ι (1 : Fin 3) ≫ fX) ≫ F.hom)
    (hτ_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ τ =
      SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
        endpointVertex Y.obj (F.hom.app (op ⦋0⦌) x₂)) :
    ∃ K : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj,
      K ≫ internalHomEdgeEval₀ Y.obj = (SSet.stdSimplex.δ (2 : Fin 4) ≫ σX) ≫ F.hom ∧
      K ≫ internalHomEdgeEval₁ Y.obj = g₀ ∧
      (SSet.boundary.{u} 2).ι ≫ K =
        constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom) := by
  let _ : SSet.Quasicategory Y.obj := Y.property
  let f₀₁ : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.boundary.ι (2 : Fin 3) ≫ fX
  let f₁₂ : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.boundary.ι (0 : Fin 3) ≫ fX
  let f₀₂ : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.boundary.ι (1 : Fin 3) ≫ fX
  let lX : (Δ[2] : SSet.{u}) ⟶ X.obj := SSet.stdSimplex.δ (2 : Fin 4) ≫ σX
  obtain ⟨W, hW⟩ := fillInnerHorn (n := 2) (Q := Y.obj) (2 : Fin 5) (by decide) (by decide)
    (fun j hj ↦ match j with
      | ⟨0, _⟩ => m0111 ≫ f₁₂ ≫ F.hom
      | ⟨1, _⟩ => τ
      | ⟨2, _⟩ => absurd rfl hj
      | ⟨3, _⟩ => σY
      | ⟨4, _⟩ => σX ≫ F.hom)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd hj (by decide) | exact absurd hk (by decide) |
          (dsimp only [Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
      · rw [hτ_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ m0111)
            (SSet.stdSimplex.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ SSet.stdSimplex.δ (0 : Fin 2))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, ← Category.assoc]
        dsimp only [f₁₂]
        rw [Category.assoc, ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)), hf₁₂_1,
          endpointVertex_comp_hom]
      · rw [hσY_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ m0111)
            (SSet.stdSimplex.σ (1 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl)]
      · rw [← Category.assoc (SSet.stdSimplex.δ (0 : Fin 4)) σX, hσX_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ m0111)
            (SSet.stdSimplex.σ (1 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc]
        simp only [Category.assoc]
      · exact hτ_d2
      · rw [hτ_d3, ← Category.assoc]
      · rw [← Category.assoc, hσ_d3])
  have hW_d0 : SSet.stdSimplex.δ (0 : Fin 5) ≫ W = m0111 ≫ f₁₂ ≫ F.hom := hW 0 (by decide)
  have hW_d1 : SSet.stdSimplex.δ (1 : Fin 5) ≫ W = τ := hW 1 (by decide)
  have hW_d3 : SSet.stdSimplex.δ (3 : Fin 5) ≫ W = σY := hW 3 (by decide)
  have hW_d4 : SSet.stdSimplex.δ (4 : Fin 5) ≫ W = σX ≫ F.hom := hW 4 (by decide)
  let ω : (Δ[3] : SSet.{u}) ⟶ Y.obj := SSet.stdSimplex.δ (2 : Fin 5) ≫ W
  have hω_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ ω = lX ≫ F.hom := by
    dsimp only [ω, lX]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
        (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (4 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hW_d4, Category.assoc]
  have hω_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ ω = g₀ := by
    dsimp only [ω]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
        (SSet.stdSimplex.δ (2 : Fin 4) ≫ SSet.stdSimplex.δ (3 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hW_d3, hσY_d2]
  have hω_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ ω = SSet.stdSimplex.σ (1 : Fin 2) ≫ f₀₂ ≫ F.hom := by
    dsimp only [ω]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
        (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.δ (1 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hW_d1, hτ_d1]
  have hω_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ ω = SSet.stdSimplex.σ (1 : Fin 2) ≫ f₁₂ ≫ F.hom := by
    dsimp only [ω]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 4) ≫ SSet.stdSimplex.δ (2 : Fin 5))
        (SSet.stdSimplex.δ (1 : Fin 4) ≫ SSet.stdSimplex.δ (0 : Fin 5))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hW_d0, ← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 4) ≫ m0111)
        (SSet.stdSimplex.σ (1 : Fin 2)) (fun i ↦ by fin_cases i <;> rfl)]
  let K : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y.obj :=
    MonoidalClosed.curry (prismToTetra ≫ ω)
  refine ⟨K, ?_, ?_, ?_⟩
  · ext U z
    have hpt : prismToTetra.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, z) =
        (SSet.stdSimplex.δ (3 : Fin 4)).app U z := by
      apply SSet.stdSimplex.ext; intro i
      change (match ((SSet.stdSimplex.objEquiv z).toOrderHom i : Fin 3) with
        | ⟨0, _⟩ => (0 : Fin 4) | ⟨1, _⟩ => (1 : Fin 4) | ⟨2, _⟩ => if (0 : Fin 2) = 0 then 2 else 3) =
        (SimplexCategory.δ (3 : Fin 4)).toOrderHom ((SSet.stdSimplex.objEquiv z).toOrderHom i)
      generalize (SSet.stdSimplex.objEquiv z).toOrderHom i = j; fin_cases j <;> rfl
    have hev := congrFun (congrArg (fun φ ↦ φ.app U) (MonoidalClosed.uncurry_curry (prismToTetra ≫ ω)))
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, z)
    change ((ihom.ev (Δ[1] : SSet.{u})).app Y.obj).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, K.app U z) =
      ω.app U (prismToTetra.app U _) at hev
    change ((ihom.ev (Δ[1] : SSet.{u})).app Y.obj).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, K.app U z) =
      (lX ≫ F.hom).app U z
    rw [hev, hpt]
    exact congrFun (congrArg (fun φ ↦ φ.app U) hω_d3) z
  · ext U z
    have hpt : prismToTetra.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, z) =
        (SSet.stdSimplex.δ (2 : Fin 4)).app U z := by
      apply SSet.stdSimplex.ext; intro i
      change (match ((SSet.stdSimplex.objEquiv z).toOrderHom i : Fin 3) with
        | ⟨0, _⟩ => (0 : Fin 4) | ⟨1, _⟩ => (1 : Fin 4) | ⟨2, _⟩ => if (1 : Fin 2) = 0 then 2 else 3) =
        (SimplexCategory.δ (2 : Fin 4)).toOrderHom ((SSet.stdSimplex.objEquiv z).toOrderHom i)
      generalize (SSet.stdSimplex.objEquiv z).toOrderHom i = j; fin_cases j <;> rfl
    have hev := congrFun (congrArg (fun φ ↦ φ.app U) (MonoidalClosed.uncurry_curry (prismToTetra ≫ ω)))
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, z)
    change ((ihom.ev (Δ[1] : SSet.{u})).app Y.obj).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, K.app U z) =
      ω.app U (prismToTetra.app U _) at hev
    change ((ihom.ev (Δ[1] : SSet.{u})).app Y.obj).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1, K.app U z) =
      g₀.app U z
    rw [hev, hpt]
    exact congrFun (congrArg (fun φ ↦ φ.app U) hω_d2) z
  · apply SSet.boundary.hom_ext
    intro j
    fin_cases j
    · change SSet.boundary.ι (0 : Fin 3) ≫ (SSet.boundary 2).ι ≫ K =
        SSet.boundary.ι (0 : Fin 3) ≫ constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)
      rw [← Category.assoc, SSet.boundary.ι_ι]
      apply MonoidalClosed.uncurry_injective
      unfold constantInternalHomFamily
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
      dsimp only [K]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U z
      let p0 : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ (Δ[2] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _)
          (CartesianMonoidalCategory.fst _ _) ≫ leftConeCollapseMap 1
      have hfac : prismToTetra.app U (z.1, (SSet.stdSimplex.δ (0 : Fin 3)).app U z.2) =
          (SSet.stdSimplex.δ (0 : Fin 4)).app U
            ((leftConeCollapseMap 1).app U (z.2, z.1)) := by
        apply SSet.stdSimplex.ext; intro i
        change (match ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
            ((SSet.stdSimplex.objEquiv z.2).toOrderHom i) : Fin 3) with
          | ⟨0, _⟩ => (0 : Fin 4) | ⟨1, _⟩ => (1 : Fin 4)
          | ⟨2, _⟩ => if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then 2 else 3) =
          (SimplexCategory.δ (0 : Fin 4)).toOrderHom
            (if ((SSet.stdSimplex.objEquiv z.2).toOrderHom i : Fin 2) = 0 then (0 : Fin 3)
              else ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).succ)
        generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
        fin_cases j2 <;> fin_cases j1 <;> rfl
      change ω.app U (prismToTetra.app U (z.1, (SSet.stdSimplex.δ (0 : Fin 3)).app U z.2)) =
        (f₁₂ ≫ F.hom).app U z.2
      rw [hfac]
      have h0 := congrFun (congrArg (fun φ ↦ φ.app U) hω_d0) ((leftConeCollapseMap 1).app U (z.2, z.1))
      refine h0.trans ?_
      change (f₁₂ ≫ F.hom).app U ((SSet.stdSimplex.σ (1 : Fin 2)).app U ((leftConeCollapseMap 1).app U (z.2, z.1))) =
        (f₁₂ ≫ F.hom).app U z.2
      congr 1; apply SSet.stdSimplex.ext; intro i
      change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (if ((SSet.stdSimplex.objEquiv z.2).toOrderHom i : Fin 2) = 0 then (0 : Fin 3)
          else ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).succ) = _
      generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
      generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
      fin_cases j2 <;> fin_cases j1 <;> rfl
    · change SSet.boundary.ι (1 : Fin 3) ≫ (SSet.boundary 2).ι ≫ K =
        SSet.boundary.ι (1 : Fin 3) ≫ constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)
      rw [← Category.assoc, SSet.boundary.ι_ι]
      apply MonoidalClosed.uncurry_injective
      unfold constantInternalHomFamily
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
      dsimp only [K]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U z
      have hfac : prismToTetra.app U (z.1, (SSet.stdSimplex.δ (1 : Fin 3)).app U z.2) =
          (SSet.stdSimplex.δ (1 : Fin 4)).app U
            ((leftConeCollapseMap 1).app U (z.2, z.1)) := by
        apply SSet.stdSimplex.ext; intro i
        change (match ((SimplexCategory.δ (1 : Fin 3)).toOrderHom
            ((SSet.stdSimplex.objEquiv z.2).toOrderHom i) : Fin 3) with
          | ⟨0, _⟩ => (0 : Fin 4) | ⟨1, _⟩ => (1 : Fin 4)
          | ⟨2, _⟩ => if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then 2 else 3) =
          (SimplexCategory.δ (1 : Fin 4)).toOrderHom
            (if ((SSet.stdSimplex.objEquiv z.2).toOrderHom i : Fin 2) = 0 then (0 : Fin 3)
              else ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).succ)
        generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
        fin_cases j2 <;> fin_cases j1 <;> rfl
      change ω.app U (prismToTetra.app U (z.1, (SSet.stdSimplex.δ (1 : Fin 3)).app U z.2)) =
        (f₀₂ ≫ F.hom).app U z.2
      rw [hfac]
      have h1 := congrFun (congrArg (fun φ ↦ φ.app U) hω_d1) ((leftConeCollapseMap 1).app U (z.2, z.1))
      refine h1.trans ?_
      change (f₀₂ ≫ F.hom).app U ((SSet.stdSimplex.σ (1 : Fin 2)).app U ((leftConeCollapseMap 1).app U (z.2, z.1))) =
        (f₀₂ ≫ F.hom).app U z.2
      congr 1; apply SSet.stdSimplex.ext; intro i
      change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (if ((SSet.stdSimplex.objEquiv z.2).toOrderHom i : Fin 2) = 0 then (0 : Fin 3)
          else ((SSet.stdSimplex.objEquiv z.1).toOrderHom i).succ) = _
      generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
      generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
      fin_cases j2 <;> fin_cases j1 <;> rfl
    · change SSet.boundary.ι (2 : Fin 3) ≫ (SSet.boundary 2).ι ≫ K =
        SSet.boundary.ι (2 : Fin 3) ≫ constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ F.hom)
      rw [← Category.assoc, SSet.boundary.ι_ι]
      apply MonoidalClosed.uncurry_injective
      unfold constantInternalHomFamily
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
      dsimp only [K]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U z
      have hfac : prismToTetra.app U (z.1, (SSet.stdSimplex.δ (2 : Fin 3)).app U z.2) =
          (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4)).app U z.2 := by
        apply SSet.stdSimplex.ext; intro i
        change (match ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
            ((SSet.stdSimplex.objEquiv z.2).toOrderHom i) : Fin 3) with
          | ⟨0, _⟩ => (0 : Fin 4) | ⟨1, _⟩ => (1 : Fin 4)
          | ⟨2, _⟩ => if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then 2 else 3) =
          (SimplexCategory.δ (3 : Fin 4)).toOrderHom
            ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SSet.stdSimplex.objEquiv z.2).toOrderHom i))
        generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
        fin_cases j2 <;> rfl
      change ω.app U (prismToTetra.app U (z.1, (SSet.stdSimplex.δ (2 : Fin 3)).app U z.2)) =
        (f₀₁ ≫ F.hom).app U z.2
      rw [hfac]
      have h2 : (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4)) ≫ ω = f₀₁ ≫ F.hom := by
        rw [Category.assoc, hω_d3, ← Category.assoc, ← SSet.boundary.ι_ι (2 : Fin 3),
          Category.assoc]
        change SSet.boundary.ι (2 : Fin 3) ≫ (SSet.boundary.{u} 2).ι ≫ lX ≫ F.hom = f₀₁ ≫ F.hom
        rw [← Category.assoc (SSet.boundary.{u} 2).ι, hlX_bd, ← Category.assoc]
      exact congrFun (congrArg (fun φ ↦ φ.app U) h2) z.2

/-- Relative homotopy lifting of `∂Δ[2] ↪ Δ[2]` along `F : X ⟶ Y` under
`EndpointFiberLocalEquivalenceInput F hX hY`. -/
theorem relativeHomotopyLift_two
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY) :
    RelativeHomotopyLiftAt F 2 := by
  intro fX g₀ hcompat
  let _ : SSet.Quasicategory X.obj := X.property
  let _ : SSet.Quasicategory Y.obj := Y.property
  let f₀₁ : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.boundary.ι (2 : Fin 3) ≫ fX
  let f₁₂ : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.boundary.ι (0 : Fin 3) ≫ fX
  let f₀₂ : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.boundary.ι (1 : Fin 3) ≫ fX
  let x₀ : X.obj _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₁)
  let x₂ : X.obj _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ f₁₂)
  let y₂ : Y.obj _⦋0⦌ := F.hom.app (op ⦋0⦌) x₂
  have hbd_01_12 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₁ = SSet.stdSimplex.δ (1 : Fin 2) ≫ f₁₂ := by
    dsimp only [f₀₁, f₁₂]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono (SSet.boundary.{u} 2).ι).1
    rw [Category.assoc, SSet.boundary.ι_ι, Category.assoc, SSet.boundary.ι_ι]
    exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i; rfl)
  have hbd_01_02 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₁ = SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₂ := by
    dsimp only [f₀₁, f₀₂]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono (SSet.boundary.{u} 2).ι).1
    rw [Category.assoc, SSet.boundary.ι_ι, Category.assoc, SSet.boundary.ι_ι]
    exact stdSimplex_map_eq _ _ (fun i ↦ by fin_cases i; rfl)
  have hbd_12_02 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₁₂ = SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₂ := by
    dsimp only [f₁₂, f₀₂]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have hf₀₁_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₁ = endpointVertex X.obj x₀ := by
    apply SSet.yonedaEquiv.injective
    simp only [x₀, endpointVertex, SSet.yonedaEquiv_const]
  have hf₁₂_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₁₂ = endpointVertex X.obj x₂ := by
    apply SSet.yonedaEquiv.injective
    simp only [x₂, endpointVertex, SSet.yonedaEquiv_const]
  have hf₀₂_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f₀₂ = endpointVertex X.obj x₀ :=
    hbd_01_02.symm.trans hf₀₁_0
  have hf₀₂_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₂ = endpointVertex X.obj x₂ :=
    hbd_12_02.symm.trans hf₁₂_1
  have hg₀_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ g₀ = f₁₂ ≫ F.hom := by
    rw [← SSet.boundary.ι_ι (0 : Fin 3), Category.assoc, ← hcompat, ← Category.assoc]
  have hg₀_d1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ g₀ = f₀₂ ≫ F.hom := by
    rw [← SSet.boundary.ι_ι (1 : Fin 3), Category.assoc, ← hcompat, ← Category.assoc]
  have hg₀_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ g₀ = f₀₁ ≫ F.hom := by
    rw [← SSet.boundary.ι_ι (2 : Fin 3), Category.assoc, ← hcompat, ← Category.assoc]
  -- Step 1: Fill Λ[2, 1] in X on (f₁₂, _, f₀₁) to get sX and composite fh := d₁ sX
  obtain ⟨sX, hsX⟩ := fillInnerHorn (n := 0) (Q := X.obj) (1 : Fin 3) (by decide) (by decide)
    (fun j hj ↦ match j with
      | ⟨0, _⟩ => f₁₂
      | ⟨1, _⟩ => absurd rfl hj
      | ⟨2, _⟩ => f₀₁)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd hj (by decide) | exact absurd hk (by decide) |
          (dsimp only [Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
      exact hbd_01_12.symm)
  have hsX_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ sX = f₁₂ := hsX 0 (by decide)
  have hsX_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ sX = f₀₁ := hsX 2 (by decide)
  let fh : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.stdSimplex.δ (1 : Fin 3) ≫ sX
  have hfh_0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ fh = endpointVertex X.obj x₀ := by
    dsimp only [fh]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3))
        (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3))
        (fun i ↦ by fin_cases i; rfl),
      Category.assoc, hsX_d2, hf₀₁_0]
  have hfh_1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ fh = endpointVertex X.obj x₂ := by
    dsimp only [fh]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3))
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3))
        (fun i ↦ by fin_cases i; rfl),
      Category.assoc, hsX_d0, hf₁₂_1]
  -- Step 2: Fill Λ[3, 1] in Y on (σ₁(f₁₂ ≫ F), _, g₀, sX ≫ F) to get σY and α := d₁ σY
  obtain ⟨σY, hσY⟩ := fillInnerHorn (n := 1) (Q := Y.obj) (1 : Fin 4) (by decide) (by decide)
    (fun j hj ↦ match j with
      | ⟨0, _⟩ => SSet.stdSimplex.σ (1 : Fin 2) ≫ f₁₂ ≫ F.hom
      | ⟨1, _⟩ => absurd rfl hj
      | ⟨2, _⟩ => g₀
      | ⟨3, _⟩ => sX ≫ F.hom)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd hj (by decide) | exact absurd hk (by decide) |
          (dsimp only [Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
      · rw [hg₀_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2))
            (𝟙 (Δ[1] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl),
          Category.id_comp]
      · rw [← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2))
            (𝟙 (Δ[1] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl),
          Category.id_comp, ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), hsX_d0]
      · rw [hg₀_d2, ← Category.assoc, hsX_d2])
  have hσY_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ σY = SSet.stdSimplex.σ (1 : Fin 2) ≫ f₁₂ ≫ F.hom :=
    hσY 0 (by decide)
  have hσY_d2 : SSet.stdSimplex.δ (2 : Fin 4) ≫ σY = g₀ := hσY 2 (by decide)
  have hσY_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ σY = sX ≫ F.hom := hσY 3 (by decide)
  let α : (Δ[2] : SSet.{u}) ⟶ Y.obj := SSet.stdSimplex.δ (1 : Fin 4) ≫ σY
  have hα_d2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ α = fh ≫ F.hom := by
    dsimp only [α, fh]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4))
        (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hσY_d3, Category.assoc]
  have hα_d1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ α = f₀₂ ≫ F.hom := by
    dsimp only [α]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4))
        (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hσY_d2, hg₀_d1]
  have hα_d0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ α =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ endpointVertex Y.obj y₂ := by
    dsimp only [α]
    rw [← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4))
        (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, hσY_d0, ← Category.assoc,
      stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2))
        (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2))
        (fun i ↦ by fin_cases i <;> rfl),
      Category.assoc, ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)), hf₁₂_1,
      endpointVertex_comp_hom]
  -- Step 3: Lift α in endpointFiber via endpointFiberQCatMap_relativeHomotopyLift
  obtain ⟨bdX, β, Kβ, hbdX_0, hbdX_1, hβ_bd, hKβ_0, hKβ_1, hKβ_bd⟩ :=
    liftAlphaToEndpointFiber F hX hY hlocal fh f₀₂ hfh_0 hfh_1 hf₀₂_0 hf₀₂_1 α hα_d2 hα_d1 hα_d0
  -- Step 4: Turn β into uX and αX := d₀ uX
  obtain ⟨uX, huX_d1, huX_d2, huX_d3, hαX_d2, hαX_d1, hαX_d0⟩ :=
    squareToTetraX fh f₀₂ hfh_0 hfh_1 hf₀₂_0 hf₀₂_1 bdX hbdX_0 hbdX_1 β hβ_bd
  let αX : (Δ[2] : SSet.{u}) ⟶ X.obj := SSet.stdSimplex.δ (0 : Fin 4) ≫ uX
  -- Step 5: Fill Λ[3, 2] in X on (σ₁(f₁₂), αX, _, sX) to get σX and lX := d₂ σX
  obtain ⟨σX, hσX⟩ := fillInnerHorn (n := 1) (Q := X.obj) (2 : Fin 4) (by decide) (by decide)
    (fun j hj ↦ match j with
      | ⟨0, _⟩ => SSet.stdSimplex.σ (1 : Fin 2) ≫ f₁₂
      | ⟨1, _⟩ => αX
      | ⟨2, _⟩ => absurd rfl hj
      | ⟨3, _⟩ => sX)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd hj (by decide) | exact absurd hk (by decide) |
          (dsimp only [Fin.pred, Fin.castPred, Fin.castLT]; norm_num)
      · rw [hαX_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2))
            (SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2))
            (fun i ↦ by fin_cases i <;> rfl),
          Category.assoc, hf₁₂_1]
      · rw [hsX_d0, ← Category.assoc,
          stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2))
            (𝟙 (Δ[1] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl),
          Category.id_comp]
      · exact hαX_d2)
  have hσX_d0 : SSet.stdSimplex.δ (0 : Fin 4) ≫ σX = SSet.stdSimplex.σ (1 : Fin 2) ≫ f₁₂ :=
    hσX 0 (by decide)
  have hσX_d1 : SSet.stdSimplex.δ (1 : Fin 4) ≫ σX = αX := hσX 1 (by decide)
  have hσX_d3 : SSet.stdSimplex.δ (3 : Fin 4) ≫ σX = sX := hσX 3 (by decide)
  let lX : (Δ[2] : SSet.{u}) ⟶ X.obj := SSet.stdSimplex.δ (2 : Fin 4) ≫ σX
  have hlX_bd : (SSet.boundary.{u} 2).ι ≫ lX = fX := by
    apply SSet.boundary.hom_ext
    intro j
    fin_cases j
    · change SSet.boundary.ι (0 : Fin 3) ≫ (SSet.boundary 2).ι ≫ lX = f₁₂
      rw [← Category.assoc, SSet.boundary.ι_ι]
      dsimp only [lX]
      rw [← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4))
          (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4))
          (fun i ↦ by fin_cases i <;> rfl),
        Category.assoc, hσX_d0, ← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2))
          (𝟙 (Δ[1] : SSet.{u})) (fun i ↦ by fin_cases i <;> rfl),
        Category.id_comp]
    · change SSet.boundary.ι (1 : Fin 3) ≫ (SSet.boundary 2).ι ≫ lX = f₀₂
      rw [← Category.assoc, SSet.boundary.ι_ι]
      dsimp only [lX]
      rw [← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4))
          (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4))
          (fun i ↦ by fin_cases i <;> rfl),
        Category.assoc, hσX_d1, hαX_d1]
    · change SSet.boundary.ι (2 : Fin 3) ≫ (SSet.boundary 2).ι ≫ lX = f₀₁
      rw [← Category.assoc, SSet.boundary.ι_ι]
      dsimp only [lX]
      rw [← Category.assoc,
        stdSimplex_map_eq (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4))
          (SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4))
          (fun i ↦ by fin_cases i <;> rfl),
        Category.assoc, hσX_d3, hsX_d2]
  -- Step 6: Collapse homotopy cube Kβ with uX ≫ F into τ
  obtain ⟨τ, hτ_d3, hτ_d2, hτ_d1, hτ_d0⟩ :=
    homotopyCubeToPrism F fh f₀₂ hfh_0 hfh_1 hf₀₂_0 hf₀₂_1 α hα_d2 hα_d1 hα_d0
      bdX hbdX_0 hbdX_1 β Kβ hKβ_0 hKβ_1 hKβ_bd uX huX_d1 huX_d2 huX_d3
  -- Steps 7–8: Fill Λ[4, 2] in Y and curry prismToTetra ≫ ω into K
  obtain ⟨K, hK_0, hK_1, hK_bd⟩ :=
    prismToRelativeHomotopy2 F fX g₀ x₂ hf₁₂_1 σY hσY_d0 hσY_d2 σX hσX_d0
      (by rw [hσY_d3, hσX_d3]) hlX_bd τ
      (by rw [hτ_d3]; exact congrArg (· ≫ F.hom) hσX_d1.symm) hτ_d2 hτ_d1 hτ_d0
  exact ⟨lX, K, hlX_bd, hK_0, hK_1, hK_bd⟩

/-- The `n = 1` (`∂Δ[2] ↪ Δ[2]`) positive-dimensional boundary lifting property for
`counitMappingCylinderProj F` under `EndpointFiberLocalEquivalenceInput F hX hY`. -/
theorem counitMappingCylinderProj_boundaryTwo_hasLiftingProperty
    {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
    (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y))
    (hlocal : EndpointFiberLocalEquivalenceInput F hX hY) :
    HasLiftingProperty (SSet.boundary.{u} 2).ι (counitMappingCylinderProj F) :=
  counitMappingCylinderProj_boundary_hasLiftingProperty_of_relativeHomotopyLift F 1
    (relativeHomotopyLift_two F hX hY hlocal)

/-- Reduction of `EndpointFiberMappingCylinderPosBoundaryLiftContract` to relative homotopy
lifting in dimensions `m = n + 3` (`m ≥ 3`), discharging both `m = 1` and `m = 2`. -/
theorem endpointFiberMappingCylinderPosBoundaryLiftContract_of_dimThreeRelativeHomotopyLift
    (hhigh : ∀ {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
      (hX : ∀ x y : X.obj _⦋0⦌, SSet.Quasicategory (endpointFiber X.obj x y))
      (hY : ∀ x y : Y.obj _⦋0⦌, SSet.Quasicategory (endpointFiber Y.obj x y)),
      EndpointFiberLocalEquivalenceInput F hX hY →
        ∀ n : ℕ, RelativeHomotopyLiftAt F (n + 3)) :
    EndpointFiberMappingCylinderPosBoundaryLiftContract.{u} := by
  intro X Y F hX hY hlocal n
  cases n with
  | zero =>
      exact counitMappingCylinderProj_boundaryOne_hasLiftingProperty F hX hY hlocal
  | succ n =>
      cases n with
      | zero =>
          exact counitMappingCylinderProj_boundaryTwo_hasLiftingProperty F hX hY hlocal
      | succ n =>
          exact counitMappingCylinderProj_boundary_hasLiftingProperty_of_relativeHomotopyLift
            F (n + 2) (hhigh F hX hY hlocal n)

/-! ## Section 3: Functoriality and cone-collapse comparisons for left and right mapping spaces -/

private theorem simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase
    {X K Q : SSet.{u}} {a : X ⟶ Q}
    (ψ : FixedBaseDayConvolutionMapOver
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q) K
      (emptyAugmentation.{u}.map a)) :
    simplicialJoinLeftInclusion X K ≫ forgetAugmentation.{u}.map ψ.1 = a := by
  let F := emptyAugmentation.{u}.obj X
  let E := emptyAugmentation.{u}.obj K
  let G := emptyAugmentation.{u}.obj Q
  let _ := augmentedDayConvolution F E
  let ℓFE := augmentedDayInternalHomStructure F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F E)
  let ℓG := augmentedDayInternalHomStructure F G
  ext j x
  rcases j with ⟨j⟩
  have hstar := ConcreteCategory.congr_hom
    (congrFun (congrArg Subtype.val ψ.2) (Opposite.op (WithInitial.of j))) x
  have hlhs :
      ConcreteCategory.hom
          (((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom ((forgetAugmentation.{u}.map ψ.1).app (Opposite.op j))
          (ConcreteCategory.hom ((simplicialJoinLeftInclusion X K).app (Opposite.op j)) x) := by
    have h1 :
        ((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j)) =
          ConcreteCategory.hom
            ((ℓFE.coev_app.app (Opposite.op WithInitial.star) ≫
              (ℓFE.map ψ.1 ℓG).app (Opposite.op WithInitial.star)) ≫
                ℓG.π (Opposite.op WithInitial.star) (Opposite.op (WithInitial.of j)))
            (emptyAugmentationStarPoint K) := rfl
    rw [h1, Category.assoc, ℓFE.map_app_comp_π, ← Category.assoc, ℓFE.coev_app_π]
    let unitMap :=
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F E).app
        (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star)
    let targetMap := ψ.1.app
      (Opposite.op (WithInitial.of j) ⊗ Opposite.op WithInitial.star)
    have hcurry := ConcreteCategory.congr_hom
      (MonoidalClosed.curry_natural_right unitMap targetMap)
      (emptyAugmentationStarPoint K)
    change ConcreteCategory.hom
      (ConcreteCategory.hom
        (MonoidalClosed.curry unitMap ≫
          (ihom ((F, E).1.obj
            (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star).1)).map
              targetMap)
        (emptyAugmentationStarPoint K)) x = _
    rw [← hcurry]
    let _ : Unique (E.obj (Opposite.op WithInitial.star)) :=
      (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K)
    have hp : emptyAugmentationStarPoint K =
        (default : E.obj (Opposite.op WithInitial.star)) := Subsingleton.elim _ _
    exact congrArg
      (fun p ↦ ConcreteCategory.hom
        (ConcreteCategory.hom (MonoidalClosed.curry (unitMap ≫ targetMap)) p) x) hp
  have hrhs :
      ConcreteCategory.hom
          ((dayInternalHomStarOfMap (emptyAugmentation.{u}.map a)).1
            (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom (a.app (Opposite.op j)) x :=
    dayInternalHomStarOfMap_emptyAugmentation_apply a j x
  exact (hlhs.symm.trans hstar).trans hrhs

/-- Extend an ordinal map by fixing the new final vertex `n + 1`. -/
private def finalAdjoinOrderHom {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    Fin (m + 2) →o Fin (n + 2) where
  toFun i := Fin.lastCases (Fin.last (n + 1)) (fun j ↦ (f.toOrderHom j).castSucc) i
  monotone' := by
    intro a b hab
    cases b using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact Fin.le_last _
    | cast b =>
      cases a using Fin.lastCases with
      | last =>
        exact absurd (le_antisymm hab (Fin.le_last _)) (Fin.castSucc_lt_last b).ne.symm
      | cast a =>
        simp only [Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff]
        exact f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp hab)

private def finalAdjoinHom {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk (n + 1) :=
  SimplexCategory.mkHom (finalAdjoinOrderHom f)

private lemma rev_initialAdjoinHom_rev {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    SimplexCategory.rev.map
        (CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.rev.map f)) =
      finalAdjoinHom f := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change ((CoherentNerveMappingComparison.initialAdjoinOrderHom (SimplexCategory.rev.map f))
    i.rev).rev = finalAdjoinOrderHom f i
  cases i using Fin.lastCases with
  | last =>
    simp [CoherentNerveMappingComparison.initialAdjoinOrderHom, finalAdjoinOrderHom]
  | cast j =>
    simp only [finalAdjoinOrderHom, OrderHom.coe_mk, Fin.lastCases_castSucc, Fin.rev_castSucc,
      CoherentNerveMappingComparison.initialAdjoinOrderHom, Fin.cases_succ, Fin.rev_succ]
    change ((f.toOrderHom j.rev.rev).rev).rev.castSucc = (f.toOrderHom j).castSucc
    simp

private lemma leftConeCollapseMap_naturality {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f) ≫ leftConeCollapseMap n =
      leftConeCollapseMap m ≫
        SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom f) := by
  ext U z
  apply SSet.stdSimplex.ext
  intro i
  change (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then (0 : Fin (n + 2))
      else (f.toOrderHom ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)).succ) =
    CoherentNerveMappingComparison.initialAdjoinOrderHom f
      (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then (0 : Fin (m + 2))
        else ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).succ)
  split_ifs <;> rfl

private lemma rightConeCollapseMap_naturality {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f) ≫ rightConeCollapseMap n =
      rightConeCollapseMap m ≫ SSet.stdSimplex.map (finalAdjoinHom f) := by
  ext U z
  apply SSet.stdSimplex.ext
  intro i
  change (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then
        (f.toOrderHom ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)).castSucc
      else Fin.last (n + 1)) =
    finalAdjoinOrderHom f
      (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then
          ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).castSucc
        else Fin.last (m + 1))
  split_ifs <;> simp [finalAdjoinOrderHom]

instance leftConeCollapseMap_epi (n : ℕ) : Epi (leftConeCollapseMap.{u} n) := by
  constructor
  intro Q f g h
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro α
  let αHom := (SSet.stdSimplex.objEquiv α).toOrderHom
  let s : (Δ[1] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ if αHom i = 0 then (0 : Fin 2) else (1 : Fin 2), by
        intro i j hij
        have hα := αHom.monotone hij
        dsimp only
        by_cases hi : αHom i = 0 <;> by_cases hj : αHom j = 0 <;> simp only [hi, hj, ↓reduceIte]
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (hj ▸ hα) (Fin.zero_le _)) hi
        · exact le_rfl⟩)
  let t : (Δ[n] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ if h0 : αHom i = 0 then (0 : Fin (n + 1)) else (αHom i).pred h0, by
        intro i j hij
        have hα : (αHom i).val ≤ (αHom j).val := αHom.monotone hij
        dsimp only
        by_cases hi : αHom i = 0 <;> by_cases hj : αHom j = 0 <;> simp only [hi, hj, ↓reduceDIte]
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (hj ▸ αHom.monotone hij) (Fin.zero_le _)) hi
        · simp only [Fin.le_def, Fin.val_pred]; omega⟩)
  let st : ((Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u})).obj U := (s, t)
  have hst : (leftConeCollapseMap n).app U st = α := by
    apply SSet.stdSimplex.ext
    intro i
    change (if (if αHom i = 0 then (0 : Fin 2) else 1) = 0 then (0 : Fin (n + 2))
      else (if h0 : αHom i = 0 then (0 : Fin (n + 1)) else (αHom i).pred h0).succ) = αHom i
    by_cases h0 : αHom i = 0
    · simp [h0]
    · simp [h0]
  have happ := congrFun (congrArg (fun φ ↦ φ.app U) h) st
  change f.app U ((leftConeCollapseMap n).app U st) =
    g.app U ((leftConeCollapseMap n).app U st) at happ
  rwa [hst] at happ

instance rightConeCollapseMap_epi (n : ℕ) : Epi (rightConeCollapseMap.{u} n) := by
  constructor
  intro Q f g h
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro α
  let αHom := (SSet.stdSimplex.objEquiv α).toOrderHom
  let s : (Δ[1] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ if αHom i = Fin.last (n + 1) then (1 : Fin 2) else (0 : Fin 2), by
        intro i j hij
        have hα := αHom.monotone hij
        dsimp only
        by_cases hi : αHom i = Fin.last (n + 1) <;> by_cases hj : αHom j = Fin.last (n + 1) <;>
          simp only [hi, hj, ↓reduceIte]
        · exact le_rfl
        · exact absurd (le_antisymm (Fin.le_last _) (hi ▸ hα)) hj
        · exact Fin.zero_le _
        · exact le_rfl⟩)
  let t : (Δ[n] : SSet.{u}).obj U := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ if hlast : αHom i = Fin.last (n + 1) then Fin.last n else (αHom i).castPred hlast, by
        intro i j hij
        have hα : (αHom i).val ≤ (αHom j).val := αHom.monotone hij
        dsimp only
        by_cases hi : αHom i = Fin.last (n + 1) <;> by_cases hj : αHom j = Fin.last (n + 1) <;>
          simp only [hi, hj, ↓reduceDIte]
        · exact le_rfl
        · exact absurd (le_antisymm (Fin.le_last _) (hi ▸ αHom.monotone hij)) hj
        · exact Fin.le_last _
        · simp only [Fin.le_def, Fin.coe_castPred]; exact hα⟩)
  let st : ((Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u})).obj U := (s, t)
  have hst : (rightConeCollapseMap n).app U st = α := by
    apply SSet.stdSimplex.ext
    intro i
    change (if (if αHom i = Fin.last (n + 1) then (1 : Fin 2) else 0) = 0 then
        (if hlast : αHom i = Fin.last (n + 1) then Fin.last n else (αHom i).castPred hlast).castSucc
      else Fin.last (n + 1)) = αHom i
    by_cases hlast : αHom i = Fin.last (n + 1)
    · simp [hlast]
    · simp [hlast]
  have happ := congrFun (congrArg (fun φ ↦ φ.app U) h) st
  change f.app U ((rightConeCollapseMap n).app U st) =
    g.app U ((rightConeCollapseMap n).app U st) at happ
  rwa [hst] at happ

private lemma yonedaEquiv_symm_app_id {X : SSet.{u}} {n : ℕ} (u : X.obj (op ⦋n⦌)) :
    (SSet.yonedaEquiv.symm u).app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = u := by
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm u) = u
  exact Equiv.apply_symm_apply _ u

private lemma yonedaEquiv_symm_map_eq {X : SSet.{u}} {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (u : X.obj (op ⦋n⦌)) :
    SSet.yonedaEquiv.symm (X.map f.op u) =
      SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm u := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have h := NatTrans.naturality_apply (SSet.yonedaEquiv.symm u) f.op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  rw [yonedaEquiv_symm_app_id] at h
  exact h.symm

private lemma yonedaEquiv_map_comp_symm {X : SSet.{u}} {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (u : X.obj (op ⦋n⦌)) :
    SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm u) = X.map f.op u := by
  rw [← yonedaEquiv_symm_map_eq, Equiv.apply_symm_apply]

private lemma yonedaEquiv_endpointVertex (Q : SSet.{u}) (y : Q _⦋0⦌) :
    SSet.yonedaEquiv (endpointVertex Q y) = y := by
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
  rw [hid, op_id, Q.map_id]
  rfl

private lemma forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val
    {X K Q : SSet.{u}} (ψ : simplicialJoin X K ⟶ Q) (a : X ⟶ Q)
    (h : simplicialJoinLeftInclusion X K ≫ ψ = a) :
    forgetAugmentation.{u}.map (fixedBaseDayConvolutionMapOfJoin ψ a h).1 = ψ := by
  change forgetAugmentation.{u}.map (augmentedJoinMapOfUnderlying X K Q ψ) = ψ
  exact forgetAugmentation_augmentedJoinMapOfUnderlying X K Q ψ

/-- Functorial map on representable under-slices induced by `F : X ⟶ Y`. -/
def underSliceMap {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌) :
    underSlice X x ⟶ underSlice Y (F.app (op ⦋0⦌) x) :=
  (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj Y) (underSlice X x)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) x)))).symm
    (fixedBaseDayConvolutionMapOfJoin
      (forgetAugmentation.{u}.map (underSliceUniversalCone X x).1 ≫ F)
      (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) x))
      (by
        rw [← Category.assoc,
          simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase
            (underSliceUniversalCone X x)]
        apply SSet.yonedaEquiv.injective
        change F.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) x))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

@[reassoc]
theorem underSliceMap_comp_projection {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌) :
    underSliceMap F x ≫ underSliceProjection Y (F.app (op ⦋0⦌) x) =
      underSliceProjection X x ≫ F := by
  rw [underSliceProjection_comp_eq_fixedBaseCone]
  unfold underSliceMap
  rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val,
    ← Category.assoc]
  rfl

/-- Functorial map on representable over-slices induced by `F : X ⟶ Y`. -/
def overSliceMap {X Y : SSet.{u}} (F : X ⟶ Y) (y : X _⦋0⦌) :
    overSlice X y ⟶ overSlice Y (F.app (op ⦋0⦌) y) :=
  SSet.opFunctor.map (underSliceMap (SSet.opFunctor.map F) y)

@[reassoc]
theorem overSliceMap_comp_projection {X Y : SSet.{u}} (F : X ⟶ Y) (y : X _⦋0⦌) :
    overSliceMap F y ≫ overSliceProjection Y (F.app (op ⦋0⦌) y) =
      overSliceProjection X y ≫ F := by
  unfold overSliceMap overSliceProjection
  have h := underSliceMap_comp_projection (SSet.opFunctor.map F) (y : X.op _⦋0⦌)
  rw [← Category.assoc, ← SSet.opFunctor.map_comp]
  change SSet.opFunctor.map (underSliceMap (SSet.opFunctor.map F) (y : X.op _⦋0⦌) ≫
      underSliceProjection (SSet.opFunctor.obj Y)
        ((SSet.opFunctor.map F).app (op ⦋0⦌) (y : X.op _⦋0⦌))) ≫
      (SSet.opFunctorCompOpFunctorIso.app Y).hom = _
  rw [h, SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
  congr 1

/-- Functorial map on left mapping spaces induced by `F : X ⟶ Y`. -/
def leftMappingSpaceMap {X Y : SSet.{u}} (F : X ⟶ Y) (x y : X _⦋0⦌) :
    leftMappingSpace X x y ⟶
      leftMappingSpace Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) :=
  pullback.lift
    (leftMappingSpaceToUnderSlice X x y ≫ underSliceMap F x)
    (leftMappingSpaceToPoint X x y)
    (by
      rw [Category.assoc, underSliceMap_comp_projection,
        leftMappingSpace_condition_assoc, endpointVertex_comp_hom])

/-- Functorial map on right mapping spaces induced by `F : X ⟶ Y`. -/
def rightMappingSpaceMap {X Y : SSet.{u}} (F : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpace X x y ⟶
      rightMappingSpace Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) :=
  pullback.lift
    (rightMappingSpaceToOverSlice X x y ≫ overSliceMap F y)
    (rightMappingSpaceToPoint X x y)
    (by
      rw [Category.assoc, overSliceMap_comp_projection,
        rightMappingSpace_condition_assoc, endpointVertex_comp_hom])

/-- View an `n`-simplex of `underSlice Q x` as an `(n + 1)`-simplex of `Q` via
`leftConeStdSimplexIso`. -/
def underSliceSimplexToCone (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) : (Δ[n + 1] : SSet.{u}) ⟶ Q :=
  (CoherentNerveMappingComparison.leftConeStdSimplexIso n).inv ≫
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (Δ[n] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)))
        (SSet.yonedaEquiv.symm u)).1

private lemma underSliceSimplexToCone_map (Q : SSet.{u}) (x : Q _⦋0⦌) {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (u : (underSlice Q x).obj (op ⦋n⦌)) :
    underSliceSimplexToCone Q x ((underSlice Q x).map f.op u) =
      SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom f) ≫
        underSliceSimplexToCone Q x u := by
  unfold underSliceSimplexToCone
  rw [yonedaEquiv_symm_map_eq, relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map (SSet.stdSimplex.map f))) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.stdSimplex.map f) := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]
    rfl
  rw [hT, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc,
    ← CoherentNerveMappingComparison.leftConeStdSimplexIso_map f, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private lemma underSliceSimplexToCone_vertex0 (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫
        underSliceSimplexToCone Q x u =
      endpointVertex Q x := by
  unfold underSliceSimplexToCone
  rw [← CoherentNerveMappingComparison.leftConeVertex_comp_leftConeStdSimplexIso n,
    Category.assoc, Iso.hom_inv_id_assoc]
  change simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ _ = _
  rw [simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase]
  apply SSet.yonedaEquiv.injective
  simp [endpointVertex]

private lemma underSliceSimplexToCone_d0 (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) :
    SSet.stdSimplex.δ (0 : Fin (n + 2)) ≫ underSliceSimplexToCone Q x u =
      SSet.yonedaEquiv.symm u ≫ underSliceProjection Q x := by
  unfold underSliceSimplexToCone
  rw [← Category.assoc]
  have hd0 : SSet.stdSimplex.δ (0 : Fin (n + 2)) ≫
      (CoherentNerveMappingComparison.leftConeStdSimplexIso n).inv =
      simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) := by
    rw [Iso.comp_inv_eq]
    exact (CoherentNerveMappingComparison.simplicialJoinRightInclusion_leftConeStdSimplexIso n).symm
  rw [hd0]
  exact (underSliceProjection_comp_eq_fixedBaseCone Q x (Δ[n] : SSet.{u})
    (SSet.yonedaEquiv.symm u)).symm

private lemma underSliceSimplexToCone_naturality {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌)
    {n : ℕ} (u : (underSlice X x).obj (op ⦋n⦌)) :
    underSliceSimplexToCone Y (F.app (op ⦋0⦌) x) ((underSliceMap F x).app (op ⦋n⦌) u) =
      underSliceSimplexToCone X x u ≫ F := by
  unfold underSliceSimplexToCone
  have hy : SSet.yonedaEquiv.symm ((underSliceMap F x).app (op ⦋n⦌) u) =
      SSet.yonedaEquiv.symm u ≫ underSliceMap F x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hy, relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
  unfold underSliceMap
  rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val]
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm u))) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm u) := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]
    rfl
  have hu := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj X)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))
    (SSet.yonedaEquiv.symm u) (𝟙 (underSlice X x))
  simp only [Category.comp_id] at hu
  rw [hu, Functor.map_comp, hT]
  simp only [Category.assoc]
  rfl

/-- Collapse the universal left cone on `underSlice Q x` into a prism `Δ[1] ⊗ underSlice Q x ⟶ Q`. -/
def underSliceConeCollapsePrism (Q : SSet.{u}) (x : Q _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ underSlice Q x) ⟶ Q where
  app U := TypeCat.ofHom fun z ↦
    (underSliceSimplexToCone Q x z.2).app U
      ((leftConeCollapseMap U.unop.len).app U
        (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro z
    rcases U with ⟨m⟩
    rcases V with ⟨n⟩
    let z1 : (Δ[1] : SSet.{u}).obj (op m) := z.1
    let z2 : (underSlice Q x).obj (op m) := z.2
    dsimp only [types_comp_apply]
    change (underSliceSimplexToCone Q x ((underSlice Q x).map f.unop.op z2)).app (op n)
        ((leftConeCollapseMap n.len).app (op n)
          ((Δ[1] : SSet.{u}).map f z1, SSet.stdSimplex.objEquiv.symm (𝟙 n))) =
      Q.map f ((underSliceSimplexToCone Q x z2).app (op m)
        ((leftConeCollapseMap m.len).app (op m)
          (z1, SSet.stdSimplex.objEquiv.symm (𝟙 m))))
    rw [underSliceSimplexToCone_map Q x f.unop z2]
    rw [← NatTrans.naturality_apply (underSliceSimplexToCone Q x z2) f]
    change (underSliceSimplexToCone Q x z2).app (op n)
        ((leftConeCollapseMap n.len ≫
          SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom f.unop)).app (op n)
            ((Δ[1] : SSet.{u}).map f z1, SSet.stdSimplex.objEquiv.symm (𝟙 n))) = _
    rw [← leftConeCollapseMap_naturality f.unop]
    congr 1

private lemma underSliceConeCollapsePrism_comp_simplex (Q : SSet.{u}) (x : Q _⦋0⦌) {n : ℕ}
    (u : (underSlice Q x).obj (op ⦋n⦌)) :
    ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm u) ≫ underSliceConeCollapsePrism Q x =
      leftConeCollapseMap n ≫ underSliceSimplexToCone Q x u := by
  apply NatTrans.ext
  funext U
  rcases U with ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro z
  let f : m ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv z.2
  have hmap : (SSet.yonedaEquiv.symm u).app (op m) z.2 = (underSlice Q x).map f.op u := by
    change (SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm f) = _
    have h1 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm u) f.op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    have h1' : (Δ[n] : SSet.{u}).map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
        SSet.stdSimplex.objEquiv.symm f := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [h1'] at h1
    rw [yonedaEquiv_symm_app_id] at h1
    exact h1
  change (underSliceSimplexToCone Q x ((SSet.yonedaEquiv.symm u).app (op m) z.2)).app (op m)
      ((leftConeCollapseMap m.len).app (op m) (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    (underSliceSimplexToCone Q x u).app (op m) ((leftConeCollapseMap n).app (op m) (z.1, z.2))
  rw [hmap, underSliceSimplexToCone_map Q x f u]
  change (underSliceSimplexToCone Q x u).app (op m)
      ((leftConeCollapseMap m.len ≫
        SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom f)).app (op m)
          (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 m))) = _
  rw [← leftConeCollapseMap_naturality f]
  congr 1

/-- The natural cone-collapse comparison map from the left mapping space to the endpoint fiber. -/
def leftMappingSpaceToEndpointFiber (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    leftMappingSpace Q x y ⟶ endpointFiber Q x y :=
  pullback.lift
    (CartesianMonoidalCategory.toUnit (leftMappingSpace Q x y))
    (MonoidalClosed.curry
      (((Δ[1] : SSet.{u}) ◁ leftMappingSpaceToUnderSlice Q x y) ≫
        underSliceConeCollapsePrism Q x))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_fst]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; rcases U with ⟨m⟩
        apply ConcreteCategory.hom_ext; intro z
        let u := (leftMappingSpaceToUnderSlice Q x y).app (op m) z.2
        change (endpointVertex Q x).app (op m) z.1 =
          (underSliceSimplexToCone Q x u).app (op m)
            ((leftConeCollapseMap m.len).app (op m)
              ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1,
                SSet.stdSimplex.objEquiv.symm (𝟙 m)))
        have hcol : (leftConeCollapseMap m.len).app (op m)
            ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1,
              SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
            (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m.len + 1⦌ 0)).app (op m) z.1 := by
          apply SSet.stdSimplex.ext; intro i
          change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0 then (0 : Fin (m.len + 2)) else _) = 0
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
        rw [hcol]
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (underSliceSimplexToCone_vertex0 Q x u) (op m)) z.1).symm
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; rcases U with ⟨m⟩
        apply ConcreteCategory.hom_ext; intro z
        let u := (leftMappingSpaceToUnderSlice Q x y).app (op m) z.2
        change (endpointVertex Q y).app (op m) z.1 =
          (underSliceSimplexToCone Q x u).app (op m)
            ((leftConeCollapseMap m.len).app (op m)
              ((SSet.stdSimplex.δ (0 : Fin 2)).app (op m) z.1,
                SSet.stdSimplex.objEquiv.symm (𝟙 m)))
        have hcol : (leftConeCollapseMap m.len).app (op m)
            ((SSet.stdSimplex.δ (0 : Fin 2)).app (op m) z.1,
              SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
            (SSet.stdSimplex.δ (0 : Fin (m.len + 2))).app (op m)
              (SSet.stdSimplex.objEquiv.symm (𝟙 m)) := by
          apply SSet.stdSimplex.ext; intro i
          change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0 then (0 : Fin (m.len + 2))
            else i.succ) = i.succ
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
        rw [hcol]
        have hd0 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (underSliceSimplexToCone_d0 Q x u) (op m))
          (SSet.stdSimplex.objEquiv.symm (𝟙 m))
        have hproj : (underSliceProjection Q x).app (op m) u =
            (endpointVertex Q y).app (op m) ((leftMappingSpaceToPoint Q x y).app (op m) z.2) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (leftMappingSpace_condition Q x y) (op m)) z.2
        have hu_id : (SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) = u :=
          yonedaEquiv_symm_app_id u
        change (underSliceSimplexToCone Q x u).app (op m)
            ((SSet.stdSimplex.δ (0 : Fin (m.len + 2))).app (op m)
              (SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
          (underSliceProjection Q x).app (op m)
            ((SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m))) at hd0
        rw [hd0, hu_id, hproj]
        congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm)

/-- Naturality of `leftMappingSpaceToEndpointFiber` with respect to `F : X ⟶ Y`. -/
theorem leftMappingSpaceToEndpointFiber_naturality {X Y : SSet.{u}} (F : X ⟶ Y) (x y : X _⦋0⦌) :
    leftMappingSpaceMap F x y ≫
        leftMappingSpaceToEndpointFiber Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) =
      leftMappingSpaceToEndpointFiber X x y ≫ endpointFiberMap F x y := by
  apply pullback.hom_ext
  · exact Subsingleton.elim _ _
  · unfold leftMappingSpaceToEndpointFiber endpointFiberMap
    rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
      ← Category.assoc, pullback.lift_snd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; rcases U with ⟨m⟩
    apply ConcreteCategory.hom_ext; intro z
    have hfst_mor : leftMappingSpaceMap F x y ≫
        leftMappingSpaceToUnderSlice Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) =
        leftMappingSpaceToUnderSlice X x y ≫ underSliceMap F x :=
      pullback.lift_fst _ _ _
    have hfst := congrFun (congrArg (fun φ ↦ φ.app (op m)) hfst_mor) z.2
    dsimp only [NatTrans.comp_app, types_comp_apply] at hfst
    change (underSliceSimplexToCone Y (F.app (op ⦋0⦌) x)
        ((leftMappingSpaceToUnderSlice Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)).app (op m)
          ((leftMappingSpaceMap F x y).app (op m) z.2))).app (op m) _ =
      F.app (op m) ((underSliceSimplexToCone X x
        ((leftMappingSpaceToUnderSlice X x y).app (op m) z.2)).app (op m) _)
    rw [hfst, underSliceSimplexToCone_naturality]
    rfl

/-- `leftMappingSpaceToEndpointFiber Q x y` is a monomorphism in every dimension. -/
instance leftMappingSpaceToEndpointFiber_mono (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    Mono (leftMappingSpaceToEndpointFiber Q x y) := by
  constructor
  intro Z f g h
  apply pullback.hom_ext
  · apply NatTrans.ext; funext U; rcases U with ⟨n⟩
    apply ConcreteCategory.hom_ext; intro z
    let u₁ := (f ≫ leftMappingSpaceToUnderSlice Q x y).app (op n) z
    let u₂ := (g ≫ leftMappingSpaceToUnderSlice Q x y).app (op n) z
    change u₁ = u₂
    have hsnd := congrArg (fun φ ↦
      SSet.yonedaEquiv.symm z ≫ φ ≫
        pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)) h
    dsimp only [leftMappingSpaceToEndpointFiber] at hsnd
    simp only [Category.assoc, pullback.lift_snd] at hsnd
    have hu := congrArg MonoidalClosed.uncurry hsnd
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at hu
    have h1 : (SSet.yonedaEquiv.symm z ≫ f) ≫ leftMappingSpaceToUnderSlice Q x y =
        SSet.yonedaEquiv.symm u₁ := by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 : (SSet.yonedaEquiv.symm z ≫ g) ≫ leftMappingSpaceToUnderSlice Q x y =
        SSet.yonedaEquiv.symm u₂ := by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h1, h2] at hu
    rw [underSliceConeCollapsePrism_comp_simplex, underSliceConeCollapsePrism_comp_simplex] at hu
    have hcone : underSliceSimplexToCone Q x u₁ = underSliceSimplexToCone Q x u₂ :=
      (cancel_epi (leftConeCollapseMap n.len)).1 hu
    unfold underSliceSimplexToCone at hcone
    have hfor : forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv
          (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
          (emptyAugmentation.{u}.obj Q) (Δ[n.len] : SSet.{u})
          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)))
          (SSet.yonedaEquiv.symm u₁)).1 =
        forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv
            (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
            (emptyAugmentation.{u}.obj Q) (Δ[n.len] : SSet.{u})
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)))
            (SSet.yonedaEquiv.symm u₂)).1 :=
      (cancel_epi (CoherentNerveMappingComparison.leftConeStdSimplexIso n.len).inv).1 hcone
    have haug := augmentedMapToEmptyAugmentation_ext hfor
    exact SSet.yonedaEquiv.symm.injective
      ((relativeDaySliceOverMapFixedBaseEquiv _ _ _ _).injective (Subtype.ext haug))
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- `leftMappingSpaceToEndpointFiber Q x y` is a bijection on `0`-simplices. -/
theorem leftMappingSpaceToEndpointFiber_app_zero_bijective (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    Function.Bijective ((leftMappingSpaceToEndpointFiber Q x y).app (op ⦋0⦌)) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hcomp : SSet.yonedaEquiv.symm a ≫ leftMappingSpaceToEndpointFiber Q x y =
        SSet.yonedaEquiv.symm b ≫ leftMappingSpaceToEndpointFiber Q x y := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hab
    exact SSet.yonedaEquiv.symm.injective ((cancel_mono _).1 hcomp)
  · intro b
    have he0 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
          MonoidalClosed.uncurry
            (SSet.yonedaEquiv.symm b ≫
              pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))) =
        endpointVertex Q x := by
      let φ := SSet.yonedaEquiv.symm b ≫
        pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)
      have hcond : φ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q =
          CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
            MonoidalClosed.curry' (endpointVertex Q x) := by
        have h := congrArg (fun ψ ↦ ψ ≫ CartesianMonoidalCategory.fst _ _)
          (show φ ≫ endpointEvaluation Q =
            CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ endpointPoint Q x y by
            dsimp only [φ]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]; congr 1)
        simpa only [endpointEvaluation, endpointPoint, Category.assoc,
          CartesianMonoidalCategory.lift_fst] using h
      have hu := congrArg MonoidalClosed.uncurry hcond
      unfold MonoidalClosed.curry' at hu
      rw [MonoidalClosed.uncurry_pre_app] at hu
      simp only [MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry] at hu
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      let zz : ((Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U := (z, z)
      have happ := congrFun (congrArg (fun φ ↦ φ.app U) hu) zz
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U z,
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U
              ((SSet.stdSimplex.δ (1 : Fin 2)).app U z)) =
        (endpointVertex Q x).app U z
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U z, z) =
        (endpointVertex Q x).app U z at happ
      rw [← happ]
      congr 1; apply Prod.ext; · rfl
      · apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have he1 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
          MonoidalClosed.uncurry
            (SSet.yonedaEquiv.symm b ≫
              pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))) =
        endpointVertex Q y := by
      let φ := SSet.yonedaEquiv.symm b ≫
        pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)
      have hcond : φ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q =
          CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
            MonoidalClosed.curry' (endpointVertex Q y) := by
        have h := congrArg (fun ψ ↦ ψ ≫ CartesianMonoidalCategory.snd _ _)
          (show φ ≫ endpointEvaluation Q =
            CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ endpointPoint Q x y by
            dsimp only [φ]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]; congr 1)
        simpa only [endpointEvaluation, endpointPoint, Category.assoc,
          CartesianMonoidalCategory.lift_snd] using h
      have hu := congrArg MonoidalClosed.uncurry hcond
      unfold MonoidalClosed.curry' at hu
      rw [MonoidalClosed.uncurry_pre_app] at hu
      simp only [MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry] at hu
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      let zz : ((Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U := (z, z)
      have happ := congrFun (congrArg (fun φ ↦ φ.app U) hu) zz
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (0 : Fin 2)).app U z,
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U
              ((SSet.stdSimplex.δ (0 : Fin 2)).app U z)) =
        (endpointVertex Q y).app U z
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (0 : Fin 2)).app U z, z) =
        (endpointVertex Q y).app U z at happ
      rw [← happ]
      congr 1; apply Prod.ext; · rfl
      · apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    let edge : (Δ[1] : SSet.{u}) ⟶ Q :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
        MonoidalClosed.uncurry
          (SSet.yonedaEquiv.symm b ≫
            pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))
    let uHom : (Δ[0] : SSet.{u}) ⟶ underSlice Q x :=
      (relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q) (Δ[0] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))).symm
        (fixedBaseDayConvolutionMapOfJoin
          ((CoherentNerveMappingComparison.leftConeStdSimplexIso 0).hom ≫ edge)
          (SSet.yonedaEquiv.symm x)
          (by
            change CoherentNerveMappingComparison.leftConeVertex 0 ≫ _ = _
            rw [← Category.assoc,
              CoherentNerveMappingComparison.leftConeVertex_comp_leftConeStdSimplexIso 0]
            have hconst : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
              apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
            rw [hconst]
            exact he0.trans (by apply SSet.yonedaEquiv.injective; simp [endpointVertex])))
    let aHom : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace Q x y :=
      pullback.lift uHom (𝟙 (Δ[0] : SSet.{u}))
        (by
          rw [Category.id_comp, underSliceProjection_comp_eq_fixedBaseCone]
          dsimp only [uHom]
          rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val,
            ← Category.assoc,
            CoherentNerveMappingComparison.simplicialJoinRightInclusion_leftConeStdSimplexIso 0]
          exact he1)
    refine ⟨SSet.yonedaEquiv aHom, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    have hlhs : SSet.yonedaEquiv.symm
        ((leftMappingSpaceToEndpointFiber Q x y).app (op ⦋0⦌) (SSet.yonedaEquiv aHom)) =
        aHom ≫ leftMappingSpaceToEndpointFiber Q x y := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rw [hlhs]
    apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · dsimp only [leftMappingSpaceToEndpointFiber]
      rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have ha_fst : aHom ≫ leftMappingSpaceToUnderSlice Q x y = uHom := pullback.lift_fst _ _ _
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ha_fst]
      have hu_eq : uHom = SSet.yonedaEquiv.symm (SSet.yonedaEquiv uHom) :=
        (Equiv.symm_apply_apply _ _).symm
      rw [hu_eq, underSliceConeCollapsePrism_comp_simplex]
      have hcone : underSliceSimplexToCone Q x (SSet.yonedaEquiv uHom) = edge := by
        unfold underSliceSimplexToCone
        rw [Equiv.symm_apply_apply]
        dsimp only [uHom]
        rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val,
          ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp]
      rw [hcone]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      have hcol : (leftConeCollapseMap 0).app U z = z.1 := by
        apply SSet.stdSimplex.ext; intro i
        change (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then (0 : Fin 2)
          else ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).succ) =
          (SSet.stdSimplex.objEquiv z.1).toOrderHom i
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
        generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
        fin_cases j1 <;> fin_cases j2 <;> rfl
      let sq : ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ⟶ Q :=
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm b ≫
          pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))
      change sq.app U
          ((leftConeCollapseMap 0).app U z,
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U
              ((leftConeCollapseMap 0).app U z)) =
        sq.app U (z.1, z.2)
      rw [hcol]
      congr 1; apply Prod.ext; · rfl
      · apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- View an `n`-simplex of `overSlice Q y` as an `(n + 1)`-simplex of `Q` via duality from
`underSliceSimplexToCone Q.op y`. -/
def overSliceSimplexToCone (Q : SSet.{u}) (y : Q _⦋0⦌) {n : ℕ}
    (u : (overSlice Q y).obj (op ⦋n⦌)) : (Δ[n + 1] : SSet.{u}) ⟶ Q :=
  let s : Q.op.obj (op ⦋n + 1⦌) := SSet.yonedaEquiv (underSliceSimplexToCone Q.op y u)
  SSet.yonedaEquiv.symm (s : Q.obj (op ⦋n + 1⦌))

private lemma overSliceSimplexToCone_map (Q : SSet.{u}) (y : Q _⦋0⦌) {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (u : (overSlice Q y).obj (op ⦋n⦌)) :
    overSliceSimplexToCone Q y ((overSlice Q y).map f.op u) =
      SSet.stdSimplex.map (finalAdjoinHom f) ≫ overSliceSimplexToCone Q y u := by
  unfold overSliceSimplexToCone
  apply SSet.yonedaEquiv.injective
  dsimp only
  rw [Equiv.apply_symm_apply, yonedaEquiv_map_comp_symm]
  let yOp : Q.op _⦋0⦌ := y
  let uOp : (underSlice Q.op yOp).obj (op ⦋n⦌) := u
  let s : Q.op.obj (op ⦋n + 1⦌) := SSet.yonedaEquiv (underSliceSimplexToCone Q.op yOp uOp)
  have h1 := congrArg SSet.yonedaEquiv
    (underSliceSimplexToCone_map Q.op yOp (SimplexCategory.rev.map f) uOp)
  have h2 : SSet.yonedaEquiv
      (SSet.stdSimplex.map (CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.rev.map f)) ≫
        underSliceSimplexToCone Q.op yOp uOp) =
      Q.op.map (CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.rev.map f)).op s := by
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (underSliceSimplexToCone Q.op yOp uOp),
      yonedaEquiv_map_comp_symm]
  rw [h2] at h1
  change _ = Q.map (SimplexCategory.rev.map
    (CoherentNerveMappingComparison.initialAdjoinHom (SimplexCategory.rev.map f))).op
      (s : Q.obj (op ⦋n + 1⦌)) at h1
  rw [rev_initialAdjoinHom_rev] at h1
  exact h1

private lemma overSliceSimplexToCone_vertexLast (Q : SSet.{u}) (y : Q _⦋0⦌) {n : ℕ}
    (u : (overSlice Q y).obj (op ⦋n⦌)) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) ≫
        overSliceSimplexToCone Q y u =
      endpointVertex Q y := by
  unfold overSliceSimplexToCone
  apply SSet.yonedaEquiv.injective
  dsimp only
  rw [yonedaEquiv_map_comp_symm]
  have hrev : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) =
      SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
  rw [← hrev]
  have hv0 := congrArg SSet.yonedaEquiv (underSliceSimplexToCone_vertex0 Q.op (y : Q.op _⦋0⦌) u)
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u),
    yonedaEquiv_map_comp_symm] at hv0
  exact hv0

private lemma overSliceSimplexToCone_dLast (Q : SSet.{u}) (y : Q _⦋0⦌) {n : ℕ}
    (u : (overSlice Q y).obj (op ⦋n⦌)) :
    SSet.stdSimplex.δ (Fin.last (n + 1)) ≫ overSliceSimplexToCone Q y u =
      SSet.yonedaEquiv.symm u ≫ overSliceProjection Q y := by
  unfold overSliceSimplexToCone
  apply SSet.yonedaEquiv.injective
  dsimp only
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) ≫ _) = _
  rw [yonedaEquiv_map_comp_symm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2))) =
      SimplexCategory.δ (Fin.last (n + 1)) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    change ((0 : Fin (n + 2)).succAbove i.rev).rev = (Fin.last (n + 1)).succAbove i
    simp [Fin.succAbove_last, Fin.rev_succ]
  rw [← hrev]
  have hd0 := congrArg SSet.yonedaEquiv (underSliceSimplexToCone_d0 Q.op (y : Q.op _⦋0⦌) u)
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫ _) = _ at hd0
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (underSliceSimplexToCone Q.op (y : Q.op _⦋0⦌) u),
    yonedaEquiv_map_comp_symm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hd0
  exact hd0

private lemma overSliceSimplexToCone_naturality {X Y : SSet.{u}} (F : X ⟶ Y) (y : X _⦋0⦌)
    {n : ℕ} (u : (overSlice X y).obj (op ⦋n⦌)) :
    overSliceSimplexToCone Y (F.app (op ⦋0⦌) y) ((overSliceMap F y).app (op ⦋n⦌) u) =
      overSliceSimplexToCone X y u ≫ F := by
  unfold overSliceSimplexToCone
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hnat := congrArg SSet.yonedaEquiv
    (underSliceSimplexToCone_naturality (SSet.opFunctor.map F) y u)
  rw [SSet.yonedaEquiv_comp] at hnat
  exact hnat

/-- Collapse the universal right cone on `overSlice Q y` into a prism `Δ[1] ⊗ overSlice Q y ⟶ Q`. -/
def overSliceConeCollapsePrism (Q : SSet.{u}) (y : Q _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ overSlice Q y) ⟶ Q where
  app U := TypeCat.ofHom fun z ↦
    (overSliceSimplexToCone Q y z.2).app U
      ((rightConeCollapseMap U.unop.len).app U
        (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro z
    rcases U with ⟨m⟩
    rcases V with ⟨n⟩
    let z1 : (Δ[1] : SSet.{u}).obj (op m) := z.1
    let z2 : (overSlice Q y).obj (op m) := z.2
    dsimp only [types_comp_apply]
    change (overSliceSimplexToCone Q y ((overSlice Q y).map f.unop.op z2)).app (op n)
        ((rightConeCollapseMap n.len).app (op n)
          ((Δ[1] : SSet.{u}).map f z1, SSet.stdSimplex.objEquiv.symm (𝟙 n))) =
      Q.map f ((overSliceSimplexToCone Q y z2).app (op m)
        ((rightConeCollapseMap m.len).app (op m)
          (z1, SSet.stdSimplex.objEquiv.symm (𝟙 m))))
    rw [overSliceSimplexToCone_map Q y f.unop z2]
    rw [← NatTrans.naturality_apply (overSliceSimplexToCone Q y z2) f]
    change (overSliceSimplexToCone Q y z2).app (op n)
        ((rightConeCollapseMap n.len ≫ SSet.stdSimplex.map (finalAdjoinHom f.unop)).app (op n)
            ((Δ[1] : SSet.{u}).map f z1, SSet.stdSimplex.objEquiv.symm (𝟙 n))) = _
    rw [← rightConeCollapseMap_naturality f.unop]
    congr 1

private lemma overSliceConeCollapsePrism_comp_simplex (Q : SSet.{u}) (y : Q _⦋0⦌) {n : ℕ}
    (u : (overSlice Q y).obj (op ⦋n⦌)) :
    ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm u) ≫ overSliceConeCollapsePrism Q y =
      rightConeCollapseMap n ≫ overSliceSimplexToCone Q y u := by
  apply NatTrans.ext
  funext U
  rcases U with ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro z
  let f : m ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv z.2
  have hmap : (SSet.yonedaEquiv.symm u).app (op m) z.2 = (overSlice Q y).map f.op u := by
    change (SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm f) = _
    have h1 := NatTrans.naturality_apply (SSet.yonedaEquiv.symm u) f.op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    have h1' : (Δ[n] : SSet.{u}).map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
        SSet.stdSimplex.objEquiv.symm f := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [h1'] at h1
    rw [yonedaEquiv_symm_app_id] at h1
    exact h1
  change (overSliceSimplexToCone Q y ((SSet.yonedaEquiv.symm u).app (op m) z.2)).app (op m)
      ((rightConeCollapseMap m.len).app (op m) (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    (overSliceSimplexToCone Q y u).app (op m) ((rightConeCollapseMap n).app (op m) (z.1, z.2))
  rw [hmap, overSliceSimplexToCone_map Q y f u]
  change (overSliceSimplexToCone Q y u).app (op m)
      ((rightConeCollapseMap m.len ≫ SSet.stdSimplex.map (finalAdjoinHom f)).app (op m)
          (z.1, SSet.stdSimplex.objEquiv.symm (𝟙 m))) = _
  rw [← rightConeCollapseMap_naturality f]
  congr 1

/-- The natural cone-collapse comparison map from the right mapping space to the endpoint fiber. -/
def rightMappingSpaceToEndpointFiber (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    rightMappingSpace Q x y ⟶ endpointFiber Q x y :=
  pullback.lift
    (CartesianMonoidalCategory.toUnit (rightMappingSpace Q x y))
    (MonoidalClosed.curry
      (((Δ[1] : SSet.{u}) ◁ rightMappingSpaceToOverSlice Q x y) ≫
        overSliceConeCollapsePrism Q y))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_fst]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; rcases U with ⟨m⟩
        apply ConcreteCategory.hom_ext; intro z
        let u := (rightMappingSpaceToOverSlice Q x y).app (op m) z.2
        change (endpointVertex Q x).app (op m) z.1 =
          (overSliceSimplexToCone Q y u).app (op m)
            ((rightConeCollapseMap m.len).app (op m)
              ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1,
                SSet.stdSimplex.objEquiv.symm (𝟙 m)))
        have hcol : (rightConeCollapseMap m.len).app (op m)
            ((SSet.stdSimplex.δ (1 : Fin 2)).app (op m) z.1,
              SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
            (SSet.stdSimplex.δ (Fin.last (m.len + 1))).app (op m)
              (SSet.stdSimplex.objEquiv.symm (𝟙 m)) := by
          apply SSet.stdSimplex.ext; intro i
          change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0 then i.castSucc
            else Fin.last (m.len + 1)) = (Fin.last (m.len + 1)).succAbove i
          rw [Fin.succAbove_last]
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
        rw [hcol]
        have hd := ConcreteCategory.congr_hom
          (NatTrans.congr_app (overSliceSimplexToCone_dLast Q y u) (op m))
          (SSet.stdSimplex.objEquiv.symm (𝟙 m))
        have hproj : (overSliceProjection Q y).app (op m) u =
            (endpointVertex Q x).app (op m) ((rightMappingSpaceToPoint Q x y).app (op m) z.2) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (rightMappingSpace_condition Q x y) (op m)) z.2
        have hu_id : (SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) = u :=
          yonedaEquiv_symm_app_id u
        change (overSliceSimplexToCone Q y u).app (op m)
            ((SSet.stdSimplex.δ (Fin.last (m.len + 1))).app (op m)
              (SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
          (overSliceProjection Q y).app (op m)
            ((SSet.yonedaEquiv.symm u).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m))) at hd
        rw [hd, hu_id, hproj]
        congr 1; apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      · simp only [Category.assoc, endpointPoint, endpointEvaluation,
          CartesianMonoidalCategory.lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        unfold MonoidalClosed.curry'
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext U; rcases U with ⟨m⟩
        apply ConcreteCategory.hom_ext; intro z
        let u := (rightMappingSpaceToOverSlice Q x y).app (op m) z.2
        change (endpointVertex Q y).app (op m) z.1 =
          (overSliceSimplexToCone Q y u).app (op m)
            ((rightConeCollapseMap m.len).app (op m)
              ((SSet.stdSimplex.δ (0 : Fin 2)).app (op m) z.1,
                SSet.stdSimplex.objEquiv.symm (𝟙 m)))
        have hcol : (rightConeCollapseMap m.len).app (op m)
            ((SSet.stdSimplex.δ (0 : Fin 2)).app (op m) z.1,
              SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
            (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m.len + 1⦌ (Fin.last (m.len + 1)))).app
              (op m) z.1 := by
          apply SSet.stdSimplex.ext; intro i
          change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom
              ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) = 0 then i.castSucc
            else Fin.last (m.len + 1)) = Fin.last (m.len + 1)
          generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j; fin_cases j; rfl
        rw [hcol]
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (overSliceSimplexToCone_vertexLast Q y u) (op m)) z.1).symm)

/-- Naturality of `rightMappingSpaceToEndpointFiber` with respect to `F : X ⟶ Y`. -/
theorem rightMappingSpaceToEndpointFiber_naturality {X Y : SSet.{u}} (F : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpaceMap F x y ≫
        rightMappingSpaceToEndpointFiber Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) =
      rightMappingSpaceToEndpointFiber X x y ≫ endpointFiberMap F x y := by
  apply pullback.hom_ext
  · exact Subsingleton.elim _ _
  · unfold rightMappingSpaceToEndpointFiber endpointFiberMap
    rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
      ← Category.assoc, pullback.lift_snd]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; rcases U with ⟨m⟩
    apply ConcreteCategory.hom_ext; intro z
    have hfst_mor : rightMappingSpaceMap F x y ≫
        rightMappingSpaceToOverSlice Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) =
        rightMappingSpaceToOverSlice X x y ≫ overSliceMap F y :=
      pullback.lift_fst _ _ _
    have hfst := congrFun (congrArg (fun φ ↦ φ.app (op m)) hfst_mor) z.2
    dsimp only [NatTrans.comp_app, types_comp_apply] at hfst
    change (overSliceSimplexToCone Y (F.app (op ⦋0⦌) y)
        ((rightMappingSpaceToOverSlice Y (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)).app (op m)
          ((rightMappingSpaceMap F x y).app (op m) z.2))).app (op m) _ =
      F.app (op m) ((overSliceSimplexToCone X y
        ((rightMappingSpaceToOverSlice X x y).app (op m) z.2)).app (op m) _)
    rw [hfst, overSliceSimplexToCone_naturality]
    rfl

/-- `rightMappingSpaceToEndpointFiber Q x y` is a monomorphism in every dimension. -/
instance rightMappingSpaceToEndpointFiber_mono (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    Mono (rightMappingSpaceToEndpointFiber Q x y) := by
  constructor
  intro Z f g h
  apply pullback.hom_ext
  · apply NatTrans.ext; funext U; rcases U with ⟨n⟩
    apply ConcreteCategory.hom_ext; intro z
    let u₁ := (f ≫ rightMappingSpaceToOverSlice Q x y).app (op n) z
    let u₂ := (g ≫ rightMappingSpaceToOverSlice Q x y).app (op n) z
    change u₁ = u₂
    have hsnd := congrArg (fun φ ↦
      SSet.yonedaEquiv.symm z ≫ φ ≫
        pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)) h
    dsimp only [rightMappingSpaceToEndpointFiber] at hsnd
    simp only [Category.assoc, pullback.lift_snd] at hsnd
    have hu := congrArg MonoidalClosed.uncurry hsnd
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at hu
    have h1 : (SSet.yonedaEquiv.symm z ≫ f) ≫ rightMappingSpaceToOverSlice Q x y =
        SSet.yonedaEquiv.symm u₁ := by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 : (SSet.yonedaEquiv.symm z ≫ g) ≫ rightMappingSpaceToOverSlice Q x y =
        SSet.yonedaEquiv.symm u₂ := by
      apply SSet.yonedaEquiv.injective
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h1, h2] at hu
    rw [overSliceConeCollapsePrism_comp_simplex, overSliceConeCollapsePrism_comp_simplex] at hu
    have hcone : overSliceSimplexToCone Q y u₁ = overSliceSimplexToCone Q y u₂ :=
      (cancel_epi (rightConeCollapseMap n.len)).1 hu
    unfold overSliceSimplexToCone at hcone
    dsimp only at hcone
    let s₁ : Q.op.obj (op ⦋n.len + 1⦌) := SSet.yonedaEquiv (underSliceSimplexToCone Q.op y u₁)
    let s₂ : Q.op.obj (op ⦋n.len + 1⦌) := SSet.yonedaEquiv (underSliceSimplexToCone Q.op y u₂)
    have hval : (s₁ : Q.obj (op ⦋n.len + 1⦌)) = (s₂ : Q.obj (op ⦋n.len + 1⦌)) :=
      (@SSet.yonedaEquiv Q ⦋n.len + 1⦌).symm.injective hcone
    have hconeOp : underSliceSimplexToCone Q.op y u₁ = underSliceSimplexToCone Q.op y u₂ :=
      SSet.yonedaEquiv.injective (show s₁ = s₂ from hval)
    unfold underSliceSimplexToCone at hconeOp
    have hfor : forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv
          (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
          (emptyAugmentation.{u}.obj Q.op) (Δ[n.len] : SSet.{u})
          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm y)))
          (SSet.yonedaEquiv.symm u₁)).1 =
        forgetAugmentation.{u}.map
          ((relativeDaySliceOverMapFixedBaseEquiv
            (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
            (emptyAugmentation.{u}.obj Q.op) (Δ[n.len] : SSet.{u})
            (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm y)))
            (SSet.yonedaEquiv.symm u₂)).1 :=
      (cancel_epi (CoherentNerveMappingComparison.leftConeStdSimplexIso n.len).inv).1 hconeOp
    have haug := augmentedMapToEmptyAugmentation_ext hfor
    have hu_eq := (relativeDaySliceOverMapFixedBaseEquiv _ _ _ _).injective (Subtype.ext haug)
    exact (@SSet.yonedaEquiv (underSlice Q.op (y : Q.op _⦋0⦌)) ⦋n.len⦌).symm.injective hu_eq
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- `rightMappingSpaceToEndpointFiber Q x y` is a bijection on `0`-simplices. -/
theorem rightMappingSpaceToEndpointFiber_app_zero_bijective (Q : SSet.{u}) (x y : Q _⦋0⦌) :
    Function.Bijective ((rightMappingSpaceToEndpointFiber Q x y).app (op ⦋0⦌)) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hcomp : SSet.yonedaEquiv.symm a ≫ rightMappingSpaceToEndpointFiber Q x y =
        SSet.yonedaEquiv.symm b ≫ rightMappingSpaceToEndpointFiber Q x y := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hab
    exact SSet.yonedaEquiv.symm.injective ((cancel_mono _).1 hcomp)
  · intro b
    let edge : (Δ[1] : SSet.{u}) ⟶ Q :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
        MonoidalClosed.uncurry
          (SSet.yonedaEquiv.symm b ≫
            pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))
    have he0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ edge = endpointVertex Q x := by
      let φ := SSet.yonedaEquiv.symm b ≫
        pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)
      have hcond : φ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app Q =
          CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
            MonoidalClosed.curry' (endpointVertex Q x) := by
        have h := congrArg (fun ψ ↦ ψ ≫ CartesianMonoidalCategory.fst _ _)
          (show φ ≫ endpointEvaluation Q =
            CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ endpointPoint Q x y by
            dsimp only [φ]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]; congr 1)
        simpa only [endpointEvaluation, endpointPoint, Category.assoc,
          CartesianMonoidalCategory.lift_fst] using h
      have hu := congrArg MonoidalClosed.uncurry hcond
      unfold MonoidalClosed.curry' at hu
      rw [MonoidalClosed.uncurry_pre_app] at hu
      simp only [MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry] at hu
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      let zz : ((Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U := (z, z)
      have happ := congrFun (congrArg (fun φ ↦ φ.app U) hu) zz
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U z,
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U
              ((SSet.stdSimplex.δ (1 : Fin 2)).app U z)) =
        (endpointVertex Q x).app U z
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (1 : Fin 2)).app U z, z) =
        (endpointVertex Q x).app U z at happ
      rw [← happ]
      congr 1; apply Prod.ext; · rfl
      · apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have he1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ edge = endpointVertex Q y := by
      let φ := SSet.yonedaEquiv.symm b ≫
        pullback.snd (endpointPoint Q x y) (endpointEvaluation Q)
      have hcond : φ ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ (0 : Fin 2))).app Q =
          CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫
            MonoidalClosed.curry' (endpointVertex Q y) := by
        have h := congrArg (fun ψ ↦ ψ ≫ CartesianMonoidalCategory.snd _ _)
          (show φ ≫ endpointEvaluation Q =
            CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ endpointPoint Q x y by
            dsimp only [φ]; rw [Category.assoc, ← pullback.condition, ← Category.assoc]; congr 1)
        simpa only [endpointEvaluation, endpointPoint, Category.assoc,
          CartesianMonoidalCategory.lift_snd] using h
      have hu := congrArg MonoidalClosed.uncurry hcond
      unfold MonoidalClosed.curry' at hu
      rw [MonoidalClosed.uncurry_pre_app] at hu
      simp only [MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry] at hu
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      let zz : ((Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj U := (z, z)
      have happ := congrFun (congrArg (fun φ ↦ φ.app U) hu) zz
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (0 : Fin 2)).app U z,
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U
              ((SSet.stdSimplex.δ (0 : Fin 2)).app U z)) =
        (endpointVertex Q y).app U z
      change (MonoidalClosed.uncurry φ).app U
          ((SSet.stdSimplex.δ (0 : Fin 2)).app U z, z) =
        (endpointVertex Q y).app U z at happ
      rw [← happ]
      congr 1; apply Prod.ext; · rfl
      · apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    let edgeVal : Q.obj (op ⦋1⦌) := SSet.yonedaEquiv edge
    let edgeOp : (Δ[1] : SSet.{u}) ⟶ Q.op :=
      SSet.yonedaEquiv.symm (edgeVal : Q.op.obj (op ⦋1⦌))
    let uHomOp : (Δ[0] : SSet.{u}) ⟶ underSlice Q.op y :=
      (relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj Q.op) (Δ[0] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm y))).symm
        (fixedBaseDayConvolutionMapOfJoin
          ((CoherentNerveMappingComparison.leftConeStdSimplexIso 0).hom ≫ edgeOp)
          (SSet.yonedaEquiv.symm y)
          (by
            change CoherentNerveMappingComparison.leftConeVertex 0 ≫ _ = _
            rw [← Category.assoc,
              CoherentNerveMappingComparison.leftConeVertex_comp_leftConeStdSimplexIso 0]
            apply SSet.yonedaEquiv.injective
            dsimp only [edgeOp]
            rw [yonedaEquiv_map_comp_symm, Equiv.apply_symm_apply]
            have hrev : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
                SimplexCategory.δ (0 : Fin 2) := by
              apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
            change Q.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op edgeVal = y
            rw [hrev]
            have h1 := congrArg SSet.yonedaEquiv he1
            change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ edge) = _ at h1
            rw [← Equiv.symm_apply_apply SSet.yonedaEquiv edge, yonedaEquiv_map_comp_symm,
              yonedaEquiv_endpointVertex] at h1
            exact h1))
    let uVal : (underSlice Q.op y).obj (op ⦋0⦌) := SSet.yonedaEquiv uHomOp
    let uHom : (Δ[0] : SSet.{u}) ⟶ overSlice Q y :=
      SSet.yonedaEquiv.symm (uVal : (overSlice Q y).obj (op ⦋0⦌))
    let aHom : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace Q x y :=
      pullback.lift uHom (𝟙 (Δ[0] : SSet.{u}))
        (by
          rw [Category.id_comp]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_endpointVertex]
          have hproj_mor : uHomOp ≫ underSliceProjection Q.op (y : Q.op _⦋0⦌) =
              SSet.stdSimplex.δ (0 : Fin 2) ≫ edgeOp := by
            rw [underSliceProjection_comp_eq_fixedBaseCone]
            dsimp only [uHomOp]
            rw [(relativeDaySliceOverMapFixedBaseEquiv _ _ _ _).apply_symm_apply,
              forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val, ← Category.assoc,
              CoherentNerveMappingComparison.simplicialJoinRightInclusion_leftConeStdSimplexIso 0]
            rfl
          have hproj := congrArg SSet.yonedaEquiv hproj_mor
          change SSet.yonedaEquiv (uHomOp ≫ underSliceProjection Q.op (y : Q.op _⦋0⦌)) =
            SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ edgeOp) at hproj
          dsimp only [edgeOp] at hproj
          rw [SSet.yonedaEquiv_comp, yonedaEquiv_map_comp_symm] at hproj
          have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
              SimplexCategory.δ (1 : Fin 2) := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
          change (underSliceProjection Q.op (y : Q.op _⦋0⦌)).app (op ⦋0⦌) (SSet.yonedaEquiv uHomOp) = x
          rw [hproj]
          change Q.map (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op edgeVal = x
          rw [hrev]
          have h0 := congrArg SSet.yonedaEquiv he0
          change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ edge) = _ at h0
          rw [← Equiv.symm_apply_apply SSet.yonedaEquiv edge, yonedaEquiv_map_comp_symm,
            yonedaEquiv_endpointVertex] at h0
          exact h0)
    refine ⟨SSet.yonedaEquiv aHom, ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    have hlhs : SSet.yonedaEquiv.symm
        ((rightMappingSpaceToEndpointFiber Q x y).app (op ⦋0⦌) (SSet.yonedaEquiv aHom)) =
        aHom ≫ rightMappingSpaceToEndpointFiber Q x y := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rw [hlhs]
    apply pullback.hom_ext
    · exact Subsingleton.elim _ _
    · dsimp only [rightMappingSpaceToEndpointFiber]
      rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have ha_fst : aHom ≫ rightMappingSpaceToOverSlice Q x y = uHom := pullback.lift_fst _ _ _
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ha_fst]
      have hu_eq : uHom = SSet.yonedaEquiv.symm (SSet.yonedaEquiv uHom) :=
        (Equiv.symm_apply_apply _ _).symm
      rw [hu_eq, overSliceConeCollapsePrism_comp_simplex]
      have hcone : overSliceSimplexToCone Q y (SSet.yonedaEquiv uHom) = edge := by
        unfold overSliceSimplexToCone underSliceSimplexToCone
        have hu_y : SSet.yonedaEquiv uHom = SSet.yonedaEquiv uHomOp :=
          Equiv.apply_symm_apply _ _
        rw [hu_y, Equiv.symm_apply_apply]
        dsimp only [uHomOp]
        rw [Equiv.apply_symm_apply, forgetAugmentation_fixedBaseDayConvolutionMapOfJoin_val,
          ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hcone]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      have hcol : (rightConeCollapseMap 0).app U z = z.1 := by
        apply SSet.stdSimplex.ext; intro i
        change (if ((SSet.stdSimplex.objEquiv z.1).toOrderHom i : Fin 2) = 0 then
            ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).castSucc
          else Fin.last 1) = (SSet.stdSimplex.objEquiv z.1).toOrderHom i
        generalize (SSet.stdSimplex.objEquiv z.1).toOrderHom i = j1
        generalize (SSet.stdSimplex.objEquiv z.2).toOrderHom i = j2
        fin_cases j1 <;> fin_cases j2 <;> rfl
      let sq : ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ⟶ Q :=
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm b ≫
          pullback.snd (endpointPoint Q x y) (endpointEvaluation Q))
      change sq.app U
          ((rightConeCollapseMap 0).app U z,
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app U
              ((rightConeCollapseMap 0).app U z)) =
        sq.app U (z.1, z.2)
      rw [hcol]
      congr 1; apply Prod.ext; · rfl
      · apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

end LeanLCAExactChallenge.Infinity
