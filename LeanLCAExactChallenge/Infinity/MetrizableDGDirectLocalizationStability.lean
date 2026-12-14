/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Derived.ExactAcyclicWithCyclesClosure
import LeanLCAExactChallenge.Derived.ExactAcyclicWithCyclesContractible
import LeanLCAExactChallenge.Derived.ExactAcyclicWithCyclesHomotopy
import LeanLCAExactChallenge.Derived.MappingConeBiprod
import LeanLCAExactChallenge.Infinity.InternalHomPointwiseEquivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRelativePrecomp
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStableCalculus
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeMappingEquivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCornerExtensions
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientFiniteBicomplete
import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientSquareRecognition
import LeanLCAExactChallenge.Infinity.QCatEnrichedWhiskering
import LeanLCAExactChallenge.Infinity.StableSquareCalculusConstruction

/-!
# Exact/Verdier localization stability transfer for `directDGEquivalenceForcingQCat`

This module establishes the stability transfer across the unconditional direct-DG localization
`directDGCoherentNerveToLocalizedQCatMap : directDGHomotopyCoherentNerveQCat ⟶
directDGEquivalenceForcingQCat`:

1. **Closure of `CorrectedWeakEquivalence`**:
   - Shifts (`K ↦ K[n]`, including `±1` and `dgEnrichedShiftObject`).
   - Binary and finite biproducts (`biprod.map f₁ f₂`, `Limits.Pi.map`).
   - Strict iterated mapping-cone isomorphism (`mappingCone (coneMap) ≅ mappingCone (coneMapᵀ)`)
     yielding unconditional closure under mapping cones (`dgMappingConeMap`), mapping cocones
     (`dgMappingCoconeMap`), span pushouts (`dgSpanPushoutMap`), and cospan pullbacks
     (`dgCospanPullbackMap`).
   - `2`-of-`3` property (unconditionally on `boundedHomotopyExactWeakEquivalenceWithCycles` and
     on localized edges in `directDGEquivalenceForcingQCat`, and on `CorrectedWeakEquivalence`
     under homotopy-equivalence invariance of `exactAcyclicWithCycles`).
2. **General localization descent in `SSet.QCat`**:
   - Full-faithfulness of `SSet.hoFunctor.map (fullSubcomplexOnVertices X P).ι` and of left
     whiskering `ell ◁ -` along any `MappingQuasicategoryLocalizationProperty` map `ell`.
   - General bicategorical adjunction descent along mapping localizations.
   - Product localization theorem: `ell ⊗ ell` is a mapping localization whenever `ell` is.
3. **Unconditional transfer of `PointedStructure` and finite discrete products/coproducts**:
   - `directDGEquivalenceForcingPointedStructure : PointedStructure directDGEquivalenceForcingQCat`.
   - `directDGEquivalenceForcing_hasBinaryProducts`,
     `directDGEquivalenceForcing_hasBinaryCoproducts`,
     `directDGEquivalenceForcing_hasFiniteDiscreteProducts`, and
     `directDGEquivalenceForcing_hasFiniteDiscreteCoproducts`.
4. **Transfer of finite limits, finite colimits, and `StableSquareCalculus`**:
   - Shape-level limit/colimit transfer across any diagram-level localization.
   - `directDGEquivalenceForcing_stableSquareCalculus_of_directDG` transferring
     `StableSquareCalculus directDGHomotopyCoherentNerveQCat` to
     `StableSquareCalculus directDGEquivalenceForcingQCat`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.MorphismProperty
open Opposite Simplicial
open scoped MonoidalCategory Bicategory ZeroObject Simplicial

/-! ## Section 1: Strict iterated mapping-cone isomorphism and closure of `CorrectedWeakEquivalence` -/

section IteratedMappingCone

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- Forward degree-`n` map between the two iterated mapping cones of a commutative square
`comm : u ≫ f₂ = f₁ ≫ v`, negating the top-left `K₁^{n+2}` summand and preserving the other
three summands. -/
private def doubleMappingConeSwapX
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone (CochainComplex.mappingCone.map u v f₁ f₂ comm)).X n ⟶
      (CochainComplex.mappingCone (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).X n :=
  let Φ := CochainComplex.mappingCone.map u v f₁ f₂ comm
  let Ψ := CochainComplex.mappingCone.map f₁ f₂ u v comm.symm
  let a₁ := (CochainComplex.mappingCone.fst Φ).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.fst u).1.v (n + 1) (n + 2) (by omega)
  let a₂ := (CochainComplex.mappingCone.fst Φ).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.snd u).v (n + 1) (n + 1) (add_zero (n + 1))
  let a₃ := (CochainComplex.mappingCone.snd Φ).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.fst v).1.v n (n + 1) rfl
  let a₄ := (CochainComplex.mappingCone.snd Φ).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.snd v).v n n (add_zero n)
  (-(a₁ ≫ (CochainComplex.mappingCone.inl f₁).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl Ψ).v (n + 1) n (by omega)) +
    a₂ ≫ (CochainComplex.mappingCone.inl f₂).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr Ψ).f n +
    a₃ ≫ (CochainComplex.mappingCone.inr f₁).f (n + 1) ≫
      (CochainComplex.mappingCone.inl Ψ).v (n + 1) n (by omega) +
    a₄ ≫ (CochainComplex.mappingCone.inr f₂).f n ≫
      (CochainComplex.mappingCone.inr Ψ).f n)

@[reassoc]
private theorem doubleMappingConeSwapX_inl_inl
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
        (n + 1) n (by omega) ≫
      doubleMappingConeSwapX comm n =
    -((CochainComplex.mappingCone.inl f₁).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v
        (n + 1) n (by omega)) := by
  simp [doubleMappingConeSwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

@[reassoc]
private theorem doubleMappingConeSwapX_inr_inl
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inr u).f (n + 1) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
        (n + 1) n (by omega) ≫
      doubleMappingConeSwapX comm n =
    (CochainComplex.mappingCone.inl f₂).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).f n := by
  simp [doubleMappingConeSwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

@[reassoc]
private theorem doubleMappingConeSwapX_inl_inr
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f n ≫
      doubleMappingConeSwapX comm n =
    (CochainComplex.mappingCone.inr f₁).f (n + 1) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v
        (n + 1) n (by omega) := by
  simp [doubleMappingConeSwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

@[reassoc]
private theorem doubleMappingConeSwapX_inr_inr
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inr v).f n ≫
      (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f n ≫
      doubleMappingConeSwapX comm n =
    (CochainComplex.mappingCone.inr f₂).f n ≫
      (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).f n := by
  simp [doubleMappingConeSwapX, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]

private theorem doubleMappingCone_ext_from
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) {T : C}
    {g₁ g₂ : (CochainComplex.mappingCone (CochainComplex.mappingCone.map u v f₁ f₂ comm)).X n ⟶ T}
    (h1 : (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
          (n + 1) n (by omega) ≫ g₁ =
      (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
          (n + 1) n (by omega) ≫ g₂)
    (h2 : (CochainComplex.mappingCone.inr u).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
          (n + 1) n (by omega) ≫ g₁ =
      (CochainComplex.mappingCone.inr u).f (n + 1) ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
          (n + 1) n (by omega) ≫ g₂)
    (h3 : (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f n ≫ g₁ =
      (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) ≫
        (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f n ≫ g₂)
    (h4 : (CochainComplex.mappingCone.inr v).f n ≫
        (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f n ≫ g₁ =
      (CochainComplex.mappingCone.inr v).f n ≫
        (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f n ≫ g₂) :
    g₁ = g₂ := by
  apply CochainComplex.mappingCone.ext_from
    (CochainComplex.mappingCone.map u v f₁ f₂ comm) (n + 1) n rfl
  · apply CochainComplex.mappingCone.ext_from u (n + 2) (n + 1) (by omega)
    · exact h1
    · exact h2
  · apply CochainComplex.mappingCone.ext_from v (n + 1) n rfl
    · exact h3
    · exact h4

private theorem mappingCone_inl_v_d {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (CochainComplex.mappingCone.inl φ).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone φ).d n (n + 1) =
    -(K.d (n + 1) (n + 2) ≫ (CochainComplex.mappingCone.inl φ).v (n + 2) (n + 1) (by omega)) +
      φ.f (n + 1) ≫ (CochainComplex.mappingCone.inr φ).f (n + 1) := by
  have h := congrArg (fun c ↦ c.v (n + 1) (n + 1) (add_zero (n + 1)))
    (CochainComplex.mappingCone.δ_inl φ)
  rw [CochainComplex.HomComplex.δ_v (-1) 0 (by omega) (CochainComplex.mappingCone.inl φ)
    (n + 1) (n + 1) (add_zero (n + 1)) n (n + 2) (by omega) (by omega)] at h
  rw [CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f] at h
  have hneg : (0 : ℤ).negOnePow = 1 := by decide
  rw [hneg, one_smul] at h
  rw [← h]
  abel

private theorem mappingCone_map_inl_v
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inl u).v (n + 1) n (by omega) ≫
      (CochainComplex.mappingCone.map u v f₁ f₂ comm).f n =
    f₁.f (n + 1) ≫ (CochainComplex.mappingCone.inl v).v (n + 1) n (by omega) := by
  dsimp [CochainComplex.mappingCone.map]
  rw [CochainComplex.mappingCone.inl_v_desc_f]
  simp only [CochainComplex.HomComplex.Cochain.comp_v
    (CochainComplex.HomComplex.Cochain.ofHom f₁) (CochainComplex.mappingCone.inl v)
    (zero_add (-1)) (n + 1) (n + 1) n (add_zero (n + 1)) (by omega),
    CochainComplex.HomComplex.Cochain.ofHom_v]

private theorem mappingCone_map_inr_f
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inr u).f n ≫
      (CochainComplex.mappingCone.map u v f₁ f₂ comm).f n =
    f₂.f n ≫ (CochainComplex.mappingCone.inr v).f n := by
  dsimp [CochainComplex.mappingCone.map]
  rw [CochainComplex.mappingCone.inr_f_desc_f]
  rfl

private theorem mappingCone_inl_v_d_plus1
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    (CochainComplex.mappingCone.inl φ).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone φ).d (n + 1) (n + 2) =
    -K.d (n + 2) (n + 3) ≫ (CochainComplex.mappingCone.inl φ).v (n + 3) (n + 2) (by omega) +
      φ.f (n + 2) ≫ (CochainComplex.mappingCone.inr φ).f (n + 2) := by
  have h := CochainComplex.mappingCone.inl_v_d φ (n + 2) (n + 1) (n + 3)
    (by omega) (by omega)
  rw [h]
  abel

private theorem mappingCone_map_inl_v_plus1
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.map u v f₁ f₂ comm).f (n + 1) =
    f₁.f (n + 2) ≫ (CochainComplex.mappingCone.inl v).v (n + 2) (n + 1) (by omega) := by
  dsimp [CochainComplex.mappingCone.map]
  rw [CochainComplex.mappingCone.inl_v_desc_f]
  simp only [CochainComplex.HomComplex.Cochain.comp_v
    (CochainComplex.HomComplex.Cochain.ofHom f₁) (CochainComplex.mappingCone.inl v)
    (zero_add (-1)) (n + 2) (n + 2) (n + 1) (add_zero (n + 2)) (by omega),
    CochainComplex.HomComplex.Cochain.ofHom_v]

private theorem doubleMappingConeSwapX_inl_inl_plus1
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inl u).v (n + 3) (n + 2) (by omega) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
        (n + 2) (n + 1) (by omega) ≫
      doubleMappingConeSwapX comm (n + 1) =
    -((CochainComplex.mappingCone.inl f₁).v (n + 3) (n + 2) (by omega) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v
        (n + 2) (n + 1) (by omega)) := by
  have h := doubleMappingConeSwapX_inl_inl comm (n + 1)
  have aux : ∀ a b : ℤ, a = n + 1 + 2 → b = n + 1 + 1 →
      ∀ (h1 : a + -1 = b) (h2 : b + -1 = n + 1),
      (CochainComplex.mappingCone.inl u).v a b h1 ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
          b (n + 1) h2 ≫
        doubleMappingConeSwapX comm (n + 1) =
      -((CochainComplex.mappingCone.inl f₁).v a b h1 ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v
          b (n + 1) h2) := by
    rintro _ _ rfl rfl _ _
    exact h
  exact aux (n + 3) (n + 2) (by omega) (by omega) _ _

private theorem doubleMappingConeSwapX_inr_inl_plus1
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inr u).f (n + 2) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
        (n + 2) (n + 1) (by omega) ≫
      doubleMappingConeSwapX comm (n + 1) =
    (CochainComplex.mappingCone.inl f₂).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).f
        (n + 1) := by
  have h := doubleMappingConeSwapX_inr_inl comm (n + 1)
  have aux : ∀ b : ℤ, b = n + 1 + 1 → ∀ (h2 : b + -1 = n + 1),
      (CochainComplex.mappingCone.inr u).f b ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
          b (n + 1) h2 ≫
        doubleMappingConeSwapX comm (n + 1) =
      (CochainComplex.mappingCone.inl f₂).v b (n + 1) h2 ≫
        (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).f
          (n + 1) := by
    rintro _ rfl _
    exact h
  exact aux (n + 2) (by omega) _

private theorem doubleMappingConeSwapX_inl_inr_plus1
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) (n : ℤ) :
    (CochainComplex.mappingCone.inl v).v (n + 2) (n + 1) (by omega) ≫
      (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f (n + 1) ≫
      doubleMappingConeSwapX comm (n + 1) =
    (CochainComplex.mappingCone.inr f₁).f (n + 2) ≫
      (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v
        (n + 2) (n + 1) (by omega) := by
  have h := doubleMappingConeSwapX_inl_inr comm (n + 1)
  have aux : ∀ b : ℤ, b = n + 1 + 1 → ∀ (h2 : b + -1 = n + 1),
      (CochainComplex.mappingCone.inl v).v b (n + 1) h2 ≫
        (CochainComplex.mappingCone.inr (CochainComplex.mappingCone.map u v f₁ f₂ comm)).f (n + 1) ≫
        doubleMappingConeSwapX comm (n + 1) =
      (CochainComplex.mappingCone.inr f₁).f b ≫
        (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v
          b (n + 1) h2 := by
    rintro _ rfl _
    exact h
  exact aux (n + 2) (by omega) _

/-- Strict cochain-complex isomorphism between the two iterated mapping cones of any
commutative square `comm : u ≫ f₂ = f₁ ≫ v`. -/
def doubleMappingConeSwapHom
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) :
    CochainComplex.mappingCone (CochainComplex.mappingCone.map u v f₁ f₂ comm) ⟶
      CochainComplex.mappingCone (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm) where
  f := doubleMappingConeSwapX comm
  comm' n m hnm := by
    simp only [ComplexShape.up_Rel] at hnm
    subst hnm
    apply doubleMappingCone_ext_from comm n
    · rw [doubleMappingConeSwapX_inl_inl_assoc]
      rw [Preadditive.neg_comp, Category.assoc, mappingCone_inl_v_d,
        Preadditive.comp_add, Preadditive.comp_neg, ← Category.assoc, mappingCone_inl_v_d_plus1,
        Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc,
        ← Category.assoc ((CochainComplex.mappingCone.inl f₁).v (n + 2) (n + 1) _),
        mappingCone_map_inl_v_plus1]
      have hLHS :
          (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
            ((CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
              (n + 1) n (by omega) ≫
              (CochainComplex.mappingCone (CochainComplex.mappingCone.map u v f₁ f₂ comm)).d n
                (n + 1)) ≫
            doubleMappingConeSwapX comm (n + 1) =
          -(K₁.d (n + 2) (n + 3) ≫
              (CochainComplex.mappingCone.inl f₁).v (n + 3) (n + 2) (by omega) ≫
              (CochainComplex.mappingCone.inl
                (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v (n + 2) (n + 1) (by omega)) -
            u.f (n + 2) ≫ (CochainComplex.mappingCone.inl f₂).v (n + 2) (n + 1) (by omega) ≫
              (CochainComplex.mappingCone.inr
                (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).f (n + 1) +
            f₁.f (n + 2) ≫ (CochainComplex.mappingCone.inr f₁).f (n + 2) ≫
              (CochainComplex.mappingCone.inl
                (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v (n + 2) (n + 1) (by omega) := by
        rw [mappingCone_inl_v_d]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
          Preadditive.comp_neg]
        rw [← Category.assoc ((CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) _),
          ← Category.assoc ((CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) _),
          mappingCone_inl_v_d_plus1]
        rw [← Category.assoc ((CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) _),
          ← Category.assoc ((CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) _),
          mappingCone_map_inl_v_plus1]
        simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
          doubleMappingConeSwapX_inl_inl_plus1, doubleMappingConeSwapX_inr_inl_plus1,
          doubleMappingConeSwapX_inl_inr_plus1, Preadditive.comp_neg]
        abel
      have hRHS :
          (CochainComplex.mappingCone.inl u).v (n + 2) (n + 1) (by omega) ≫
            (CochainComplex.mappingCone.inl (CochainComplex.mappingCone.map u v f₁ f₂ comm)).v
              (n + 1) n (by omega) ≫
            (CochainComplex.mappingCone (CochainComplex.mappingCone.map u v f₁ f₂ comm)).d n
              (n + 1) ≫
            doubleMappingConeSwapX comm (n + 1) =
          -(K₁.d (n + 2) (n + 3) ≫
              (CochainComplex.mappingCone.inl f₁).v (n + 3) (n + 2) (by omega) ≫
              (CochainComplex.mappingCone.inl
                (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v (n + 2) (n + 1) (by omega)) -
            u.f (n + 2) ≫ (CochainComplex.mappingCone.inl f₂).v (n + 2) (n + 1) (by omega) ≫
              (CochainComplex.mappingCone.inr
                (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).f (n + 1) +
            f₁.f (n + 2) ≫ (CochainComplex.mappingCone.inr f₁).f (n + 2) ≫
              (CochainComplex.mappingCone.inl
                (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm)).v (n + 2) (n + 1) (by omega) := by
        simpa only [Category.assoc] using hLHS
      rw [hRHS]
      simp only [neg_add, neg_neg, Category.assoc]
      abel
    · rw [doubleMappingConeSwapX_inr_inl_assoc]
      rw [(CochainComplex.mappingCone.inr _).comm n (n + 1),
        ← Category.assoc, mappingCone_inl_v_d, Preadditive.add_comp, Preadditive.neg_comp]
      rw [← Category.assoc _ (CochainComplex.mappingCone _ |>.d n (n + 1)),
        mappingCone_inl_v_d]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
        Preadditive.comp_neg]
      rw [← Category.assoc ((CochainComplex.mappingCone.inr u).f (n + 1)),
        ← Category.assoc ((CochainComplex.mappingCone.inr u).f (n + 1)),
        (CochainComplex.mappingCone.inr u).comm (n + 1) (n + 2),
        ← Category.assoc ((CochainComplex.mappingCone.inr u).f (n + 1)),
        ← Category.assoc ((CochainComplex.mappingCone.inr u).f (n + 1)),
        mappingCone_map_inr_f]
      simp only [Category.assoc, doubleMappingConeSwapX_inr_inl_plus1,
        doubleMappingConeSwapX_inr_inr]
    · rw [doubleMappingConeSwapX_inl_inr_assoc]
      rw [mappingCone_inl_v_d, Preadditive.comp_add, Preadditive.comp_neg,
        ← Category.assoc, (CochainComplex.mappingCone.inr f₁).comm (n + 1) (n + 2),
        ← Category.assoc _ (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm |>.f (n + 1)),
        mappingCone_map_inr_f]
      rw [← Category.assoc _ (CochainComplex.mappingCone _ |>.d n (n + 1)),
        (CochainComplex.mappingCone.inr _).comm n (n + 1)]
      rw [← Category.assoc ((CochainComplex.mappingCone.inl v).v (n + 1) n _),
        ← Category.assoc ((CochainComplex.mappingCone.inl v).v (n + 1) n _),
        mappingCone_inl_v_d]
      simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
        doubleMappingConeSwapX_inl_inr_plus1, doubleMappingConeSwapX_inr_inr]
    · rw [doubleMappingConeSwapX_inr_inr_assoc]
      rw [(CochainComplex.mappingCone.inr _).comm n (n + 1),
        ← Category.assoc, (CochainComplex.mappingCone.inr f₂).comm n (n + 1)]
      rw [← Category.assoc _ (CochainComplex.mappingCone _ |>.d n (n + 1)),
        (CochainComplex.mappingCone.inr _).comm n (n + 1),
        ← Category.assoc ((CochainComplex.mappingCone.inr v).f n),
        ← Category.assoc ((CochainComplex.mappingCone.inr v).f n),
        (CochainComplex.mappingCone.inr v).comm n (n + 1),
        Category.assoc, Category.assoc, Category.assoc, doubleMappingConeSwapX_inr_inr]

/-- Strict cochain-complex isomorphism identifying the two iterated mapping cones of a
commutative square `comm : u ≫ f₂ = f₁ ≫ v`. -/
def doubleMappingConeSwapIso
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    {u : K₁ ⟶ L₁} {v : K₂ ⟶ L₂} {f₁ : K₁ ⟶ K₂} {f₂ : L₁ ⟶ L₂}
    (comm : u ≫ f₂ = f₁ ≫ v) :
    CochainComplex.mappingCone (CochainComplex.mappingCone.map u v f₁ f₂ comm) ≅
      CochainComplex.mappingCone (CochainComplex.mappingCone.map f₁ f₂ u v comm.symm) where
  hom := doubleMappingConeSwapHom comm
  inv := doubleMappingConeSwapHom comm.symm
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext; funext n
    apply doubleMappingCone_ext_from comm n
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inl_inl_assoc, Preadditive.neg_comp, Category.assoc,
        doubleMappingConeSwapX_inl_inl, neg_neg]
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inr_inl_assoc, doubleMappingConeSwapX_inl_inr]
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inl_inr_assoc, doubleMappingConeSwapX_inr_inl]
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inr_inr_assoc, doubleMappingConeSwapX_inr_inr]
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext; funext n
    apply doubleMappingCone_ext_from comm.symm n
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inl_inl_assoc, Preadditive.neg_comp, Category.assoc,
        doubleMappingConeSwapX_inl_inl, neg_neg]
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inr_inl_assoc, doubleMappingConeSwapX_inl_inr]
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inl_inr_assoc, doubleMappingConeSwapX_inr_inl]
    · simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
        doubleMappingConeSwapHom]
      rw [doubleMappingConeSwapX_inr_inr_assoc, doubleMappingConeSwapX_inr_inr]

end IteratedMappingCone

namespace MetrizableBoundedComplexes

local instance directLocStab_hasBinaryBiproducts : HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-! ### Closure of `CorrectedWeakEquivalence` -/

/-- `CorrectedWeakEquivalence` is invariant under arbitrary cochain shifts `K ↦ K[n]`. -/
theorem correctedWeakEquivalence_shift_iff
    {K L : ComplexCategory} (f : K ⟶ L) (n : ℤ) :
    CorrectedWeakEquivalence (f⟦n⟧') ↔ CorrectedWeakEquivalence f :=
  ExactAcyclicWithCyclesClosure.boundedExactWeakEquivalenceWithCycles_shift_iff
    MetrizableLCA.{0} f n

/-- `CorrectedWeakEquivalence` is closed under positive shift `K ↦ K[1]`. -/
theorem correctedWeakEquivalence_shiftPosOne
    {K L : ComplexCategory} {f : K ⟶ L} (hf : CorrectedWeakEquivalence f) :
    CorrectedWeakEquivalence (f⟦(1 : ℤ)⟧') :=
  (correctedWeakEquivalence_shift_iff f 1).2 hf

/-- `CorrectedWeakEquivalence` is closed under negative shift `K ↦ K[-1]`. -/
theorem correctedWeakEquivalence_shiftNegOne
    {K L : ComplexCategory} {f : K ⟶ L} (hf : CorrectedWeakEquivalence f) :
    CorrectedWeakEquivalence (f⟦(-1 : ℤ)⟧') :=
  (correctedWeakEquivalence_shift_iff f (-1)).2 hf

/-- `CorrectedWeakEquivalence` is closed under binary biproducts. -/
theorem correctedWeakEquivalence_biprodMap
    {K₁ L₁ K₂ L₂ : ComplexCategory} {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂}
    (hf₁ : CorrectedWeakEquivalence f₁) (hf₂ : CorrectedWeakEquivalence f₂) :
    CorrectedWeakEquivalence (Limits.biprod.map f₁ f₂) := by
  let ι := BoundedComplexCategory.ι MetrizableLCA.{0}
  have hbip : exactAcyclicWithCycles MetrizableLCA.{0}
      (CochainComplex.mappingCone (ι.map f₁) ⊞ CochainComplex.mappingCone (ι.map f₂)) :=
    MetrizableLCA.exactAcyclicWithCycles_biprod _ _ hf₁ hf₂
  have hcone : exactAcyclicWithCycles MetrizableLCA.{0}
      (CochainComplex.mappingCone (Limits.biprod.map (ι.map f₁) (ι.map f₂))) :=
    exactAcyclicWithCycles_of_iso MetrizableLCA.{0}
      (MappingConeBiprodComparison.binaryMappingConeBiprodIso (ι.map f₁) (ι.map f₂)).symm hbip
  let eK : ι.obj (K₁ ⊞ K₂) ≅ ι.obj K₁ ⊞ ι.obj K₂ :=
    { hom := Limits.biprod.lift (ι.map Limits.biprod.fst) (ι.map Limits.biprod.snd)
      inv := Limits.biprod.desc (ι.map Limits.biprod.inl) (ι.map Limits.biprod.inr)
      hom_inv_id := by
        rw [Limits.biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp,
          ← Functor.map_add, Limits.biprod.total, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        apply Limits.biprod.hom_ext <;> apply Limits.biprod.hom_ext' <;>
          simp [← Functor.map_comp] }
  let eL : ι.obj (L₁ ⊞ L₂) ≅ ι.obj L₁ ⊞ ι.obj L₂ :=
    { hom := Limits.biprod.lift (ι.map Limits.biprod.fst) (ι.map Limits.biprod.snd)
      inv := Limits.biprod.desc (ι.map Limits.biprod.inl) (ι.map Limits.biprod.inr)
      hom_inv_id := by
        rw [Limits.biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp,
          ← Functor.map_add, Limits.biprod.total, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        apply Limits.biprod.hom_ext <;> apply Limits.biprod.hom_ext' <;>
          simp [← Functor.map_comp] }
  have hcomm : ι.map (Limits.biprod.map f₁ f₂) ≫ eL.hom =
      eK.hom ≫ Limits.biprod.map (ι.map f₁) (ι.map f₂) := by
    apply Limits.biprod.hom_ext
    · simp [eK, eL, ← Functor.map_comp]
    · simp [eK, eL, ← Functor.map_comp]
  exact (exactAcyclicWithCycles_mappingCone_congr_iff MetrizableLCA.{0}
    eK eL hcomm).2 hcone

/-- `CorrectedWeakEquivalence` is closed under functorial mapping cones `dgMappingConeMap`. -/
theorem correctedWeakEquivalence_dgMappingConeMap
    {f g : Arrow ComplexCategory} (sq : f ⟶ g)
    (hL : CorrectedWeakEquivalence sq.left)
    (hR : CorrectedWeakEquivalence sq.right) :
    CorrectedWeakEquivalence (dgMappingConeMap sq) := by
  let ι := (boundedCochainComplex MetrizableLCA.{0}).ι
  have hcomm : ι.map f.hom ≫ ι.map sq.right = ι.map sq.left ≫ ι.map g.hom := by
    simpa only [Functor.map_comp] using congrArg ι.map (Arrow.w sq).symm
  have hmap : ι.map (dgMappingConeMap sq) =
      CochainComplex.mappingCone.map (ι.map f.hom) (ι.map g.hom)
        (ι.map sq.left) (ι.map sq.right) hcomm :=
    boundedInclusion_map_dgMappingConeMap sq
  change exactAcyclicWithCycles MetrizableLCA.{0}
    (CochainComplex.mappingCone (ι.map (dgMappingConeMap sq)))
  rw [hmap]
  exact exactAcyclicWithCycles_of_iso MetrizableLCA.{0}
    (doubleMappingConeSwapIso hcomm).symm
    (MetrizableLCA.exactAcyclicWithCycles_mappingCone
      (CochainComplex.mappingCone.map (ι.map sq.left) (ι.map sq.right)
        (ι.map f.hom) (ι.map g.hom) hcomm.symm) hL hR)

/-- Functorial action on mapping cocones `(dgMappingConeObject f.hom)[-1]`. -/
noncomputable def dgMappingCoconeMap {f g : Arrow ComplexCategory} (sq : f ⟶ g) :
    dgEnrichedShiftObject (dgMappingConeObject f.hom) (-1) ⟶
      dgEnrichedShiftObject (dgMappingConeObject g.hom) (-1) :=
  ObjectProperty.homMk
    ((shiftFunctor (CochainComplex MetrizableLCA.{0} ℤ) (-1 : ℤ)).map
      (dgMappingConeMap sq).hom)

/-- `CorrectedWeakEquivalence` is closed under functorial mapping cocones. -/
theorem correctedWeakEquivalence_dgMappingCoconeMap
    {f g : Arrow ComplexCategory} (sq : f ⟶ g)
    (hL : CorrectedWeakEquivalence sq.left)
    (hR : CorrectedWeakEquivalence sq.right) :
    CorrectedWeakEquivalence (dgMappingCoconeMap sq) := by
  have hcone : CorrectedWeakEquivalence (dgMappingConeMap sq) :=
    correctedWeakEquivalence_dgMappingConeMap sq hL hR
  exact (exactAcyclicWithCycles_mappingCone_shift_iff MetrizableLCA.{0}
    (dgMappingConeMap sq).hom (-1)).2 hcone

/-- `CorrectedWeakEquivalence` is closed under span pushouts `dgSpanPushoutMap`. -/
theorem correctedWeakEquivalence_dgSpanPushoutMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g')
    (hu : CorrectedWeakEquivalence u)
    (hv : CorrectedWeakEquivalence v)
    (hw : CorrectedWeakEquivalence w) :
    CorrectedWeakEquivalence (DrinfeldWord.dgSpanPushoutMap u v w hf hg) :=
  correctedWeakEquivalence_dgMappingConeMap
    (DrinfeldWord.dgSpanPushoutArrowMap u v w hf hg) hu
    (correctedWeakEquivalence_biprodMap hv hw)

/-- `CorrectedWeakEquivalence` is closed under cospan pullbacks `dgCospanPullbackMap`. -/
theorem correctedWeakEquivalence_dgCospanPullbackMap
    {X Y Z X' Y' Z' : ComplexCategory}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hf : f ≫ w = u ≫ f') (hg : g ≫ w = v ≫ g')
    (hu : CorrectedWeakEquivalence u)
    (hv : CorrectedWeakEquivalence v)
    (hw : CorrectedWeakEquivalence w) :
    CorrectedWeakEquivalence (DrinfeldWord.dgCospanPullbackMap u v w hf hg) :=
  correctedWeakEquivalence_dgMappingCoconeMap
    (DrinfeldWord.dgCospanPullbackArrowMap u v w hf hg)
    (correctedWeakEquivalence_biprodMap hu hv) hw

/-- **Unconditional `2`-of-`3`** for the homotopy iso-closure corrected weak equivalences
`boundedHomotopyExactWeakEquivalenceWithCycles MetrizableLCA.{0}`. -/
theorem boundedHomotopyExactWeakEquivalenceWithCycles_hasTwoOutOfThreeProperty :
    (boundedHomotopyExactWeakEquivalenceWithCycles MetrizableLCA.{0}).HasTwoOutOfThreeProperty := by
  let P := exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}
  have : P.IsTriangulatedClosed₂ :=
    metrizableExactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_direct
  have : P.IsTriangulated :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2
      MetrizableLCA.{0}
  let W := P.trW
  have htr : W.IsMultiplicative := inferInstance
  have hpost : ∀ {X Y Z : HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)}
      (u : X ⟶ Y) (v : Y ⟶ Z), W v → W (u ≫ v) → W u := by
    intro X Y Z u v hv huv
    obtain ⟨Z₁₂, _, _, H₁₂⟩ := Pretriangulated.distinguished_cocone_triangle u
    obtain ⟨Z₂₃, _, _, H₂₃, mem₂₃⟩ := hv
    obtain ⟨Z₁₃, _, _, H₁₃, mem₁₃⟩ := huv
    have hoct := (Triangulated.someOctahedron rfl H₁₂ H₂₃ H₁₃).mem
    have hrot := Pretriangulated.inv_rot_of_distTriang _ hoct
    have mem₂₃' : P (Z₂₃⟦(-1 : ℤ)⟧) := P.le_shift (-1) _ mem₂₃
    exact ⟨_, _, _, H₁₂, P.ext_of_isTriangulatedClosed₂ _ hrot mem₂₃' mem₁₃⟩
  have hpre : ∀ {X Y Z : HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)}
      (u : X ⟶ Y) (v : Y ⟶ Z), W u → W (u ≫ v) → W v := by
    intro X Y Z u v hu huv
    obtain ⟨Z₁₂, _, _, H₁₂, mem₁₂⟩ := hu
    obtain ⟨Z₂₃, _, _, H₂₃⟩ := Pretriangulated.distinguished_cocone_triangle v
    obtain ⟨Z₁₃, _, _, H₁₃, mem₁₃⟩ := huv
    have hoct := (Triangulated.someOctahedron rfl H₁₂ H₂₃ H₁₃).mem
    have hrot := Pretriangulated.rot_of_distTriang _ hoct
    have mem₁₂' : P (Z₁₂⟦(1 : ℤ)⟧) := P.le_shift 1 _ mem₁₂
    exact ⟨_, _, _, H₂₃, P.ext_of_isTriangulatedClosed₂ _ hrot mem₁₃ mem₁₂'⟩
  refine
    { comp_mem := fun f g hf hg ↦ by
        change W ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map (f ≫ g))
        rw [Functor.map_comp]
        exact htr.comp_mem _ _ hf hg
      of_postcomp := fun f g hg hfg ↦ by
        change W ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f)
        have hfg' : W ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f ≫
            (BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map g) := by
          rwa [← Functor.map_comp]
        exact hpost _ _ hg hfg'
      of_precomp := fun f g hf hfg ↦ by
        change W ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map g)
        have hfg' : W ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f ≫
            (BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map g) := by
          rwa [← Functor.map_comp]
        exact hpre _ _ hf hfg' }

/-- **`2`-of-`3` for `CorrectedWeakEquivalence`** under homotopy-equivalence invariance of
`exactAcyclicWithCycles`. -/
theorem correctedWeakEquivalence_hasTwoOutOfThreeProperty
    (hIso : (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsClosedUnderIsomorphisms) :
    CorrectedWeakEquivalence.HasTwoOutOfThreeProperty := by
  change (boundedExactWeakEquivalenceWithCycles MetrizableLCA.{0}).HasTwoOutOfThreeProperty
  rw [boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed
    MetrizableLCA.{0}]
  exact boundedHomotopyExactWeakEquivalenceWithCycles_hasTwoOutOfThreeProperty

end MetrizableBoundedComplexes

/-! ## Section 2: General localization descent in `SSet.QCat` -/

section GeneralLocalizationDescent

universe u

open CategoryTheory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory

/-- Canonical functor from the path-quotient homotopy category of a quasicategory `X` to its
`2`-truncated homotopy category `HomotopyCategory₂`. -/
def hoFunctorToHomotopyCategory₂ (X : SSet.{u}) [SSet.Quasicategory X] :
    SSet.hoFunctor.obj X ⥤
      SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X) :=
  SSet.Truncated.HomotopyCategory.lift
    (fun x ↦ SSet.Truncated.HomotopyCategory₂.mk x)
    (fun e ↦ SSet.Truncated.HomotopyCategory₂.homMk e)
    (fun _ ↦ rfl)
    (fun h ↦ h.homotopyCategory₂_fac)

/-- For any quasicategory `X` and vertex predicate `P`, the inclusion of the full subcomplex
`fullSubcomplexOnVertices X P` induces a **full** functor on `SSet.hoFunctor`. -/
theorem fullSubcomplexOnVertices_hoFunctor_full
    (X : SSet.{u}) (P : X _⦋0⦌ → Prop) [SSet.Quasicategory X] :
    (SSet.hoFunctor.map (fullSubcomplexOnVertices X P).ι).toFunctor.Full := by
  have : SSet.Quasicategory (fullSubcomplexOnVertices X P : SSet.{u}) :=
    fullSubcomplexOnVertices_quasicategory X P
  refine ⟨fun {x y} f ↦ ?_⟩
  rcases x with ⟨⟨x⟩⟩
  rcases y with ⟨⟨y⟩⟩
  obtain ⟨e, he⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj X) f
  have he_mem : e.edge ∈ (fullSubcomplexOnVertices X P).obj (op ⦋1⦌) := by
    intro i
    fin_cases i
    · change P (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge)
      have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
        ext k; fin_cases k; rfl
      rw [hδ]
      change P ((((SSet.truncation 2).obj X).map
        (SimplexCategory.Truncated.δ₂ 1 (by decide) (by decide)).op) e.edge)
      rw [e.src_eq]
      exact (mem_fullSubcomplexOnVertices_zero_iff X P x.val).1 x.property
    · change P (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge)
      have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
        ext k; fin_cases k; rfl
      rw [hδ]
      change P ((((SSet.truncation 2).obj X).map
        (SimplexCategory.Truncated.δ₂ 0 (by decide) (by decide)).op) e.edge)
      rw [e.tgt_eq]
      exact (mem_fullSubcomplexOnVertices_zero_iff X P y.val).1 y.property
  let e' : SSet.Truncated.Edge (X := (SSet.truncation 2).obj (fullSubcomplexOnVertices X P)) x y :=
    { edge := ⟨e.edge, he_mem⟩
      src_eq := Subtype.ext e.src_eq
      tgt_eq := Subtype.ext e.tgt_eq }
  refine ⟨SSet.Truncated.HomotopyCategory.homMk e', ?_⟩
  have hmap : (SSet.hoFunctor.map (fullSubcomplexOnVertices X P).ι).toFunctor.map
      (SSet.Truncated.HomotopyCategory.homMk e') =
      SSet.Truncated.HomotopyCategory.homMk
        (e'.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)) :=
    SSet.Truncated.mapHomotopyCategory_homMk _ e'
  have heeq : e'.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι) = e := by
    ext
    rfl
  rw [hmap, heeq, he]

/-- For any quasicategory `X` and vertex predicate `P`, the inclusion of the full subcomplex
`fullSubcomplexOnVertices X P` induces a **faithful** functor on `SSet.hoFunctor`. -/
theorem fullSubcomplexOnVertices_hoFunctor_faithful
    (X : SSet.{u}) (P : X _⦋0⦌ → Prop) [SSet.Quasicategory X] :
    (SSet.hoFunctor.map (fullSubcomplexOnVertices X P).ι).toFunctor.Faithful := by
  have : SSet.Quasicategory (fullSubcomplexOnVertices X P : SSet.{u}) :=
    fullSubcomplexOnVertices_quasicategory X P
  refine ⟨fun {x y} f₁ f₂ hf ↦ ?_⟩
  rcases x with ⟨⟨x⟩⟩
  rcases y with ⟨⟨y⟩⟩
  obtain ⟨e₁, rfl⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj (fullSubcomplexOnVertices X P)) f₁
  obtain ⟨e₂, rfl⟩ := homotopyCategory_homMk_surjective_of_quasicategory
    (V := (SSet.truncation 2).obj (fullSubcomplexOnVertices X P)) f₂
  have hf' : SSet.Truncated.HomotopyCategory.homMk
        (e₁.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)) =
      SSet.Truncated.HomotopyCategory.homMk
        (e₂.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)) := by
    rw [← SSet.Truncated.mapHomotopyCategory_homMk, ← SSet.Truncated.mapHomotopyCategory_homMk]
    exact hf
  have hf₂ : SSet.Truncated.HomotopyCategory₂.homMk
        (e₁.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)) =
      SSet.Truncated.HomotopyCategory₂.homMk
        (e₂.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)) :=
    by
      have hmap := congrArg (hoFunctorToHomotopyCategory₂ X).map hf'
      have hmk : ∀ {a b : SSet.OneTruncation₂ ((SSet.truncation 2).obj X)} (e : a ⟶ b),
          (hoFunctorToHomotopyCategory₂ X).map (SSet.Truncated.HomotopyCategory.homMk e) =
            SSet.Truncated.HomotopyCategory₂.homMk e := fun e ↦ by
        simp [hoFunctorToHomotopyCategory₂, SSet.Truncated.HomotopyCategory.lift,
          SSet.Truncated.HomotopyCategory.homMk, SSet.Truncated.HomotopyCategory.quotientFunctor,
          Cat.FreeRefl.lift', Cat.FreeRefl.lift, Cat.FreeRefl.homMk,
          Cat.FreeRefl.quotientFunctor, CategoryTheory.Quotient.lift_map_functor_map]
      simpa [hmk] using hmap
  obtain ⟨h⟩ := (SSet.Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL).1 hf₂
  have hσ_mem : h.simplex ∈ (fullSubcomplexOnVertices X P).obj (op ⦋2⦌) := by
    intro i
    fin_cases i
    · change P (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op h.simplex)
      have hd2 := congrArg (X.map (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).op) h.d₂
      have hcomp0 : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op h.simplex = x.val := by
        have hfac : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
            (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) ≫ SimplexCategory.δ 2 := by
          ext k; fin_cases k; rfl
        rw [hfac, op_comp, Functor.map_comp_apply]
        exact hd2.trans (e₁.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)).src_eq
      rw [hcomp0]
      exact (mem_fullSubcomplexOnVertices_zero_iff X P x.val).1 x.property
    · change P (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op h.simplex)
      have hd2 := congrArg (X.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op) h.d₂
      have hcomp1 : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op h.simplex = y.val := by
        have hfac : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
            (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) ≫ SimplexCategory.δ 2 := by
          ext k; fin_cases k; rfl
        rw [hfac, op_comp, Functor.map_comp_apply]
        exact hd2.trans (e₁.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)).tgt_eq
      rw [hcomp1]
      exact (mem_fullSubcomplexOnVertices_zero_iff X P y.val).1 y.property
    · change P (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op h.simplex)
      have hd1 := congrArg (X.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op) h.d₁
      have hcomp2 : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op h.simplex = y.val := by
        have hfac : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 =
            (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) ≫ SimplexCategory.δ 1 := by
          ext k; fin_cases k; rfl
        rw [hfac, op_comp, Functor.map_comp_apply]
        exact hd1.trans (e₂.map ((SSet.truncation 2).map (fullSubcomplexOnVertices X P).ι)).tgt_eq
      rw [hcomp2]
      exact (mem_fullSubcomplexOnVertices_zero_iff X P y.val).1 y.property
  let h' : SSet.Truncated.Edge.CompStruct e₁ (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj (fullSubcomplexOnVertices X P)) y) e₂ :=
    { simplex := ⟨h.simplex, hσ_mem⟩
      d₂ := Subtype.ext h.d₂
      d₀ := Subtype.ext h.d₀
      d₁ := Subtype.ext h.d₁ }
  have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk h'
  rw [SSet.Truncated.HomotopyCategory.homMk_id, Category.comp_id] at hcomp
  exact hcomp

/-- A morphism `ell : A ⟶ A'` of quasicategories is *left-whiskering fully faithful* if
left whiskering `ell ◁ -` is bijective on `2`-cells into every quasicategory `Q`. -/
def IsWhiskerLeftFullyFaithful {A A' : SSet.QCat.{u}} (ell : A ⟶ A') : Prop :=
  ∀ (Q : SSet.QCat.{u}) (f g : A' ⟶ Q),
    Function.Bijective (fun η : f ⟶ g ↦ ell ◁ η)

theorem isWhiskerLeftFullyFaithful_id (A : SSet.QCat.{u}) :
    IsWhiskerLeftFullyFaithful (𝟙 A) := by
  intro Q f g
  refine ⟨fun η₁ η₂ h ↦ ?_, fun θ ↦ ?_⟩
  · dsimp only at h
    have h1 := Bicategory.leftUnitor_naturality η₁
    have h2 := Bicategory.leftUnitor_naturality η₂
    rw [h] at h1
    exact (cancel_epi (Bicategory.leftUnitor f).hom).1 (h1.symm.trans h2)
  · refine ⟨(Bicategory.leftUnitor f).inv ≫ θ ≫ (Bicategory.leftUnitor g).hom, ?_⟩
    have hnat := Bicategory.leftUnitor_naturality
      ((Bicategory.leftUnitor f).inv ≫ θ ≫ (Bicategory.leftUnitor g).hom)
    rw [Iso.hom_inv_id_assoc] at hnat
    exact (cancel_mono (Bicategory.leftUnitor g).hom).1 hnat

theorem isWhiskerLeftFullyFaithful_comp {A B C : SSet.QCat.{u}}
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsWhiskerLeftFullyFaithful f) (hg : IsWhiskerLeftFullyFaithful g) :
    IsWhiskerLeftFullyFaithful (f ≫ g) := by
  intro Q h₁ h₂
  refine ⟨fun η₁ η₂ h ↦ ?_, fun θ ↦ ?_⟩
  · dsimp only at h
    apply (hg Q h₁ h₂).1
    apply (hf Q (g ≫ h₁) (g ≫ h₂)).1
    have h1 := Bicategory.associator_naturality_right f g η₁
    have h2 := Bicategory.associator_naturality_right f g η₂
    rw [h] at h1
    exact (cancel_epi (α_ f g h₁).hom).1 (h1.symm.trans h2)
  · obtain ⟨θ₁, hθ₁⟩ := (hf Q (g ≫ h₁) (g ≫ h₂)).2 ((α_ f g h₁).inv ≫ θ ≫ (α_ f g h₂).hom)
    obtain ⟨η, hη⟩ := (hg Q h₁ h₂).2 θ₁
    refine ⟨η, ?_⟩
    dsimp only at hθ₁ hη ⊢
    have hnat := Bicategory.associator_naturality_right f g η
    rw [hη, hθ₁] at hnat
    simp only [Iso.hom_inv_id_assoc] at hnat
    exact (cancel_mono (α_ f g h₂).hom).1 hnat

/-- Left whiskering along `L : A ⟶ B` is bijective on `2`-cells into `Q` whenever
`SSet.hoFunctor.map (internalHomPrecomp L.hom Q.obj)` is full and faithful. -/
theorem whiskerLeft_bijective_of_hoFunctor_precomp_fullyFaithful
    {A B Q : SSet.QCat.{u}} (L : A ⟶ B)
    (hfull : (SSet.hoFunctor.map (internalHomPrecomp L.hom Q.obj)).toFunctor.Full)
    (hfaith : (SSet.hoFunctor.map (internalHomPrecomp L.hom Q.obj)).toFunctor.Faithful)
    (f g : B ⟶ Q) :
    Function.Bijective (fun η : f ⟶ g ↦ L ◁ η) := by
  let H := (SSet.hoFunctor.map (internalHomPrecomp L.hom Q.obj)).toFunctor
  have hbase : ∀ (η : f ⟶ g),
      CategoryTheory.CatEnrichedOrdinary.Hom.base (L ◁ η) =
        H.map (CategoryTheory.CatEnrichedOrdinary.Hom.base η) := fun η ↦
    eq_of_heq (qcat_base_whiskerLeft_heq L η)
  refine ⟨fun η₁ η₂ h ↦ ?_, fun θ ↦ ?_⟩
  · have h' := congrArg CategoryTheory.CatEnrichedOrdinary.Hom.base h
    rw [hbase η₁, hbase η₂] at h'
    rcases η₁ with ⟨η₁⟩
    rcases η₂ with ⟨η₂⟩
    exact congrArg CategoryTheory.CatEnrichedOrdinary.Hom.mk (hfaith.map_injective h')
  · change ∃ η : f ⟶ g, L ◁ η = θ
    rcases θ with ⟨θ⟩
    obtain ⟨α, hα⟩ := hfull.map_surjective
      (show H.obj (CategoryTheory.CatEnrichedOrdinary.homEquiv f) ⟶
        H.obj (CategoryTheory.CatEnrichedOrdinary.homEquiv g) from θ)
    refine ⟨⟨α⟩, ?_⟩
    exact congrArg CategoryTheory.CatEnrichedOrdinary.Hom.mk ((hbase ⟨α⟩).trans hα)

/-- Precomposition along any `MappingQuasicategoryLocalizationProperty` map induces a full and
faithful functor on homotopy categories of mapping quasicategories. -/
theorem mappingLocalization_precomp_full
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) (Q : SSet.QCat.{u}) :
    (SSet.hoFunctor.map (internalHomPrecomp ell.hom Q.obj)).toFunctor.Full := by
  obtain ⟨data⟩ := hLoc.universal Q
  rw [← data.comparison_comp_inclusion, Functor.map_comp]
  have : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := @quasicategory_ihom A.obj Q.obj Q.property
  have : (SSet.hoFunctor.map data.comparison).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence data.isEquivalence
  have : (SSet.hoFunctor.map (relativeInternalHom W Q.obj).ι).toFunctor.Full :=
    fullSubcomplexOnVertices_hoFunctor_full ((ihom A.obj).obj Q.obj) _
  exact Functor.Full.comp _ _

theorem mappingLocalization_precomp_faithful
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) (Q : SSet.QCat.{u}) :
    (SSet.hoFunctor.map (internalHomPrecomp ell.hom Q.obj)).toFunctor.Faithful := by
  obtain ⟨data⟩ := hLoc.universal Q
  rw [← data.comparison_comp_inclusion, Functor.map_comp]
  have : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := @quasicategory_ihom A.obj Q.obj Q.property
  have : (SSet.hoFunctor.map data.comparison).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence data.isEquivalence
  have : (SSet.hoFunctor.map (relativeInternalHom W Q.obj).ι).toFunctor.Faithful :=
    fullSubcomplexOnVertices_hoFunctor_faithful ((ihom A.obj).obj Q.obj) _
  exact Functor.Faithful.comp _ _

/-- Every `MappingQuasicategoryLocalizationProperty` map is left-whiskering fully faithful. -/
theorem mappingLocalization_isWhiskerLeftFullyFaithful
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell) :
    IsWhiskerLeftFullyFaithful ell := fun Q f g ↦
  whiskerLeft_bijective_of_hoFunctor_precomp_fullyFaithful ell
    (mappingLocalization_precomp_full hLoc Q)
    (mappingLocalization_precomp_faithful hLoc Q) f g

/-- Every bicategorical equivalence is left-whiskering fully faithful. -/
theorem isWhiskerLeftFullyFaithful_of_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} {f : A ⟶ B} (hf : IsBicategoricalEquivalence f) :
    IsWhiskerLeftFullyFaithful f := by
  intro Q g₁ g₂
  obtain ⟨e, rfl⟩ := hf
  let f := e.hom
  let g := e.inv
  let η := e.unit
  let ε := e.counit
  let invMap : (f ≫ g₁ ⟶ f ≫ g₂) → (g₁ ⟶ g₂) := fun θ ↦
    (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫ (α_ g f g₁).hom ≫ (g ◁ θ) ≫
      (α_ g f g₂).inv ≫ (ε.hom ▷ g₂) ≫ (Bicategory.leftUnitor g₂).hom
  refine Function.bijective_iff_has_inverse.2 ⟨invMap, ?_, ?_⟩
  · intro α
    dsimp only [invMap]
    have h1' : (α_ g f g₁).hom ≫ (g ◁ (f ◁ α)) ≫ (α_ g f g₂).inv = (g ≫ f) ◁ α := by
      rw [← Category.assoc, ← Bicategory.associator_naturality_right]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 := Bicategory.whisker_exchange ε.inv α
    have h3 := Bicategory.leftUnitor_naturality α
    calc
      (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫ (α_ g f g₁).hom ≫ (g ◁ (f ◁ α)) ≫
          (α_ g f g₂).inv ≫ (ε.hom ▷ g₂) ≫ (Bicategory.leftUnitor g₂).hom
          = (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫
              ((α_ g f g₁).hom ≫ (g ◁ (f ◁ α)) ≫ (α_ g f g₂).inv) ≫
              (ε.hom ▷ g₂) ≫ (Bicategory.leftUnitor g₂).hom := by
            simp only [Category.assoc]
      _ = (Bicategory.leftUnitor g₁).inv ≫ ((ε.inv ▷ g₁) ≫ ((g ≫ f) ◁ α)) ≫ (ε.hom ▷ g₂) ≫
              (Bicategory.leftUnitor g₂).hom := by
            rw [h1']
            simp only [Category.assoc]
      _ = (Bicategory.leftUnitor g₁).inv ≫ (𝟙 B ◁ α) ≫ (Bicategory.leftUnitor g₂).hom := by
            rw [← h2]
            simp only [Category.assoc, ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
              Bicategory.id_whiskerRight, Category.id_comp]
      _ = α := by
            rw [h3, Iso.inv_hom_id_assoc]
  · intro θ
    have hright : ∀ (β₁ β₂ : f ≫ g₁ ⟶ f ≫ g₂), g ◁ β₁ = g ◁ β₂ → β₁ = β₂ := by
      intro β₁ β₂ hβ
      have hcancel : ∀ (u v : f ≫ g₁ ⟶ f ≫ g₂),
          (Bicategory.leftUnitor (f ≫ g₁)).inv ≫ (η.hom ▷ (f ≫ g₁)) ≫
            (α_ f g (f ≫ g₁)).hom ≫ (f ◁ (g ◁ u)) ≫
            (α_ f g (f ≫ g₂)).inv ≫ (η.inv ▷ (f ≫ g₂)) ≫
            (Bicategory.leftUnitor (f ≫ g₂)).hom = u := by
        intro u _
        have h1' : (α_ f g (f ≫ g₁)).hom ≫ (f ◁ (g ◁ u)) ≫ (α_ f g (f ≫ g₂)).inv = (f ≫ g) ◁ u := by
          rw [← Category.assoc ((α_ f g (f ≫ g₁)).hom), Iso.comp_inv_eq,
            Bicategory.associator_naturality_right]
        have h2 := Bicategory.whisker_exchange η.hom u
        have h3 := Bicategory.leftUnitor_naturality u
        calc
          (Bicategory.leftUnitor (f ≫ g₁)).inv ≫ (η.hom ▷ (f ≫ g₁)) ≫
              (α_ f g (f ≫ g₁)).hom ≫ (f ◁ (g ◁ u)) ≫
              (α_ f g (f ≫ g₂)).inv ≫ (η.inv ▷ (f ≫ g₂)) ≫
              (Bicategory.leftUnitor (f ≫ g₂)).hom
              = (Bicategory.leftUnitor (f ≫ g₁)).inv ≫ (η.hom ▷ (f ≫ g₁)) ≫
                  ((α_ f g (f ≫ g₁)).hom ≫ (f ◁ (g ◁ u)) ≫ (α_ f g (f ≫ g₂)).inv) ≫
                  (η.inv ▷ (f ≫ g₂)) ≫ (Bicategory.leftUnitor (f ≫ g₂)).hom := by
                simp only [Category.assoc]
          _ = (Bicategory.leftUnitor (f ≫ g₁)).inv ≫ ((η.hom ▷ (f ≫ g₁)) ≫ ((f ≫ g) ◁ u)) ≫
                  (η.inv ▷ (f ≫ g₂)) ≫ (Bicategory.leftUnitor (f ≫ g₂)).hom := by
                rw [h1']
                simp only [Category.assoc]
          _ = (Bicategory.leftUnitor (f ≫ g₁)).inv ≫ (𝟙 A ◁ u) ≫
                  (Bicategory.leftUnitor (f ≫ g₂)).hom := by
                rw [← h2]
                simp only [Category.assoc, ← Bicategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
                  Bicategory.id_whiskerRight, Category.id_comp]
          _ = u := by
                rw [h3, Iso.inv_hom_id_assoc]
      rw [← hcancel β₁ β₁, ← hcancel β₂ β₂, hβ]
    apply hright
    have h1' : (α_ g f g₁).hom ≫ (g ◁ (f ◁ invMap θ)) ≫ (α_ g f g₂).inv = (g ≫ f) ◁ invMap θ := by
      rw [← Category.assoc, ← Bicategory.associator_naturality_right]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 := Bicategory.whisker_exchange ε.inv (invMap θ)
    have h3 := Bicategory.leftUnitor_naturality (invMap θ)
    have heq : (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫ (α_ g f g₁).hom ≫
        (g ◁ (f ◁ invMap θ)) ≫ (α_ g f g₂).inv ≫ (ε.hom ▷ g₂) ≫
        (Bicategory.leftUnitor g₂).hom = invMap θ := by
      calc
        (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫ (α_ g f g₁).hom ≫
            (g ◁ (f ◁ invMap θ)) ≫ (α_ g f g₂).inv ≫ (ε.hom ▷ g₂) ≫
            (Bicategory.leftUnitor g₂).hom
            = (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫
                ((α_ g f g₁).hom ≫ (g ◁ (f ◁ invMap θ)) ≫ (α_ g f g₂).inv) ≫
                (ε.hom ▷ g₂) ≫ (Bicategory.leftUnitor g₂).hom := by
              simp only [Category.assoc]
        _ = (Bicategory.leftUnitor g₁).inv ≫ ((ε.inv ▷ g₁) ≫ ((g ≫ f) ◁ invMap θ)) ≫
                (ε.hom ▷ g₂) ≫ (Bicategory.leftUnitor g₂).hom := by
              rw [h1']
              simp only [Category.assoc]
        _ = (Bicategory.leftUnitor g₁).inv ≫ (𝟙 B ◁ invMap θ) ≫
                (Bicategory.leftUnitor g₂).hom := by
              rw [← h2]
              simp only [Category.assoc, ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
                Bicategory.id_whiskerRight, Category.id_comp]
        _ = invMap θ := by
              rw [h3, Iso.inv_hom_id_assoc]
    dsimp only [invMap] at heq ⊢
    have hconj : ∀ (u v : g ≫ f ≫ g₁ ⟶ g ≫ f ≫ g₂),
        (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫ (α_ g f g₁).hom ≫ u ≫
          (α_ g f g₂).inv ≫ (ε.hom ▷ g₂) ≫ (Bicategory.leftUnitor g₂).hom =
        (Bicategory.leftUnitor g₁).inv ≫ (ε.inv ▷ g₁) ≫ (α_ g f g₁).hom ≫ v ≫
          (α_ g f g₂).inv ≫ (ε.hom ▷ g₂) ≫ (Bicategory.leftUnitor g₂).hom → u = v := by
      intro u v huv
      have hact := congrArg (fun φ ↦ (α_ g f g₁).inv ≫ (ε.hom ▷ g₁) ≫
        (Bicategory.leftUnitor g₁).hom ≫ φ ≫ (Bicategory.leftUnitor g₂).inv ≫
        (ε.inv ▷ g₂) ≫ (α_ g f g₂).hom) huv
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        ← Bicategory.comp_whiskerRight_assoc, Bicategory.id_whiskerRight, Category.id_comp,
        Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id] using hact
    exact hconj (g ◁ (f ◁ invMap θ)) (g ◁ θ) heq

/-- **1-morphism descent along a mapping localization**: any `h : A ⟶ Q` inverting `W` descends
along `ell : A ⟶ L` to a morphism `h' : L ⟶ Q` with a `2`-isomorphism `ell ≫ h' ≅ h`. -/
noncomputable def mappingLocalization_descend_mor
    {A L Q : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hLoc : MappingQuasicategoryLocalizationProperty W ell)
    (h : A ⟶ Q) (hh : InvertsMarkedEdges W h.hom) :
    Σ' (h' : L ⟶ Q), ell ≫ h' ≅ h := by
  let data := Classical.choice (hLoc.universal Q)
  haveI : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := @quasicategory_ihom A.obj Q.obj Q.property
  have hF : (SSet.hoFunctor.map data.comparison).toFunctor.IsEquivalence :=
    IsBicategoricalEquivalence.hoFunctor_isEquivalence data.isEquivalence
  letI := hF
  let v : ((ihom A.obj).obj Q.obj) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom A.obj).obj Q.obj) (MonoidalClosed.curry' h.hom)
  have hv : v ∈ (relativeInternalHom W Q.obj).obj (op ⦋0⦌) := by
    rw [mem_relativeInternalHom_zero_iff]
    have hcur : internalHomVertexMap A.obj Q.obj v = h.hom := by
      unfold internalHomVertexMap
      rw [Equiv.symm_apply_apply]
      exact MonoidalClosed.uncurry'_curry' h.hom
    rwa [hcur]
  let vObj : SSet.hoFunctor.obj (relativeInternalHom W Q.obj : SSet.{u}) :=
    SSet.Truncated.HomotopyCategory.mk ⟨v, hv⟩
  let wObj := (SSet.hoFunctor.map data.comparison).toFunctor.objPreimage vObj
  let w : ((ihom L.obj).obj Q.obj) _⦋0⦌ := wObj.as.as
  let h' : L ⟶ Q := ObjectProperty.homMk (internalHomVertexMap L.obj Q.obj w)
  let E_A := qcatHomToEnrichedHom A Q
  let eAmb := (SSet.hoFunctor.map (relativeInternalHom W Q.obj).ι).toFunctor.mapIso
    ((SSet.hoFunctor.map data.comparison).toFunctor.objObjPreimageIso vObj)
  have hw_eq : (SSet.hoFunctor.map (internalHomPrecomp ell.hom Q.obj)).toFunctor.obj
        ((qcatHomToEnrichedHom L Q).obj h') =
      (SSet.hoFunctor.map (relativeInternalHom W Q.obj).ι).toFunctor.obj
        ((SSet.hoFunctor.map data.comparison).toFunctor.obj wObj) := by
    have hfac := congrArg (fun φ ↦ (SSet.hoFunctor.map φ).toFunctor.obj wObj)
      data.comparison_comp_inclusion
    have hwObj : (qcatHomToEnrichedHom L Q).obj h' = wObj := by
      rcases wObj with ⟨⟨w'⟩⟩
      apply congrArg SSet.Truncated.HomotopyCategory.mk
      change SSet.unitHomEquiv _ (MonoidalClosed.curry' (internalHomVertexMap L.obj Q.obj w')) = w'
      unfold internalHomVertexMap
      rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
    rw [hwObj]
    exact hfac.symm
  have hEllComp : E_A.obj (ell ≫ h') =
      (SSet.hoFunctor.map (internalHomPrecomp ell.hom Q.obj)).toFunctor.obj
        ((qcatHomToEnrichedHom L Q).obj h') := rfl
  have hv_eq : (SSet.hoFunctor.map (relativeInternalHom W Q.obj).ι).toFunctor.obj vObj =
      E_A.obj h := rfl
  exact ⟨h', E_A.preimageIso ((eqToIso (hEllComp.trans hw_eq)) ≪≫ eAmb ≪≫ eqToIso hv_eq)⟩

set_option maxHeartbeats 800000 in
/-- **General bicategorical adjunction descent** along left-whiskering fully faithful maps. -/
noncomputable def adjunction_descent_of_isWhiskerLeftFullyFaithful
    {A A' B B' : SSet.QCat.{u}}
    {ellA : A ⟶ A'} {ellB : B ⟶ B'}
    (hA : IsWhiskerLeftFullyFaithful ellA)
    (hB : IsWhiskerLeftFullyFaithful ellB)
    {F : A ⟶ B} {G : B ⟶ A} (adj : Bicategory.Adjunction F G)
    {F' : A' ⟶ B'} {G' : B' ⟶ A'}
    (eF : ellA ≫ F' ≅ F ≫ ellB) (eG : ellB ≫ G' ≅ G ≫ ellA) :
    Bicategory.Adjunction F' G' := by
  let unitLift : ellA ≫ 𝟙 A' ⟶ ellA ≫ (F' ≫ G') :=
    (Bicategory.rightUnitor ellA).hom ≫ (Bicategory.leftUnitor ellA).inv ≫
      (adj.unit ▷ ellA) ≫ (α_ F G ellA).hom ≫ (F ◁ eG.inv) ≫ (α_ F ellB G').inv ≫
      (eF.inv ▷ G') ≫ (α_ ellA F' G').hom
  let counitLift : ellB ≫ (G' ≫ F') ⟶ ellB ≫ 𝟙 B' :=
    (α_ ellB G' F').inv ≫ (eG.hom ▷ F') ≫ (α_ G ellA F').hom ≫
      (G ◁ eF.hom) ≫ (α_ G F ellB).inv ≫ (adj.counit ▷ ellB) ≫
      (Bicategory.leftUnitor ellB).hom ≫ (Bicategory.rightUnitor ellB).inv
  let η' : 𝟙 A' ⟶ F' ≫ G' := Classical.choose ((hA A' (𝟙 A') (F' ≫ G')).2 unitLift)
  have hη' : ellA ◁ η' = unitLift := Classical.choose_spec ((hA A' (𝟙 A') (F' ≫ G')).2 unitLift)
  let ε' : G' ≫ F' ⟶ 𝟙 B' := Classical.choose ((hB B' (G' ≫ F') (𝟙 B')).2 counitLift)
  have hε' : ellB ◁ ε' = counitLift := Classical.choose_spec ((hB B' (G' ≫ F') (𝟙 B')).2 counitLift)
  refine
    { unit := η'
      counit := ε'
      left_triangle := ?_
      right_triangle := ?_ }
  · apply (hA B' (𝟙 A' ≫ F') (F' ≫ 𝟙 B')).1
    change ellA ◁ ((η' ▷ F') ≫ (α_ F' G' F').hom ≫ (F' ◁ ε')) =
      ellA ◁ ((Bicategory.leftUnitor F').hom ≫ (Bicategory.rightUnitor F').inv)
    simp only [Bicategory.whiskerLeft_comp]
    have h1 : ellA ◁ (η' ▷ F') = (α_ ellA (𝟙 A') F').inv ≫ ((ellA ◁ η') ▷ F') ≫
        (α_ ellA (F' ≫ G') F').hom := by
      rw [Iso.eq_inv_comp, ← Bicategory.associator_naturality_middle]
    have h2 : ellA ◁ (F' ◁ ε') = (α_ ellA F' (G' ≫ F')).inv ≫
        (eF.hom ▷ (G' ≫ F')) ≫ (α_ F ellB (G' ≫ F')).hom ≫
        (F ◁ (ellB ◁ ε')) ≫ (α_ F ellB (𝟙 B')).inv ≫
        (eF.inv ▷ (𝟙 B')) ≫ (α_ ellA F' (𝟙 B')).hom := by
      have hnat1 := Bicategory.associator_naturality_right ellA F' ε'
      have hnat2 := Bicategory.whisker_exchange eF.hom ε'
      have hnat3 := Bicategory.associator_naturality_right F ellB ε'
      have hstep1 : ellA ◁ (F' ◁ ε') =
          (α_ ellA F' (G' ≫ F')).inv ≫ ((ellA ≫ F') ◁ ε') ≫ (α_ ellA F' (𝟙 B')).hom := by
        rw [Iso.eq_inv_comp, hnat1]
      have hstep2 : (ellA ≫ F') ◁ ε' =
          (eF.hom ▷ (G' ≫ F')) ≫ ((F ≫ ellB) ◁ ε') ≫ (eF.inv ▷ (𝟙 B')) := by
        rw [← Category.assoc (eF.hom ▷ (G' ≫ F'))]
        exact (Iso.eq_comp_inv (Bicategory.whiskerRightIso eF (𝟙 B'))).2 hnat2
      have hstep3 : (F ≫ ellB) ◁ ε' =
          (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (ellB ◁ ε')) ≫ (α_ F ellB (𝟙 B')).inv := by
        rw [← Category.assoc (α_ F ellB (G' ≫ F')).hom]
        exact (Iso.eq_comp_inv (α_ F ellB (𝟙 B'))).2 hnat3
      rw [hstep1, hstep2, hstep3]
      simp only [Category.assoc]
    rw [h1, h2, hη', hε']
    have htri := congrArg (fun φ ↦ φ ▷ ellB) adj.left_triangle
    change ((adj.unit ▷ F) ≫ (α_ F G F).hom ≫ (F ◁ adj.counit)) ▷ ellB =
      ((Bicategory.leftUnitor F).hom ≫ (Bicategory.rightUnitor F).inv) ▷ ellB at htri
    simp only [Bicategory.comp_whiskerRight] at htri
    -- Step 1: cancel `eF.inv` against `eF.hom` across the pentagon.
    have hcancel_eF :
        ((eF.inv ▷ G') ▷ F') ≫ ((α_ ellA F' G').hom ▷ F') ≫ (α_ ellA (F' ≫ G') F').hom ≫
          (ellA ◁ (α_ F' G' F').hom) ≫ (α_ ellA F' (G' ≫ F')).inv ≫ (eF.hom ▷ (G' ≫ F')) =
        (α_ (F ≫ ellB) G' F').hom := by
      have hpent : ((α_ ellA F' G').hom ▷ F') ≫ (α_ ellA (F' ≫ G') F').hom ≫
          (ellA ◁ (α_ F' G' F').hom) ≫ (α_ ellA F' (G' ≫ F')).inv =
          (α_ (ellA ≫ F') G' F').hom := by
        bicategory_coherence
      calc
        ((eF.inv ▷ G') ▷ F') ≫ ((α_ ellA F' G').hom ▷ F') ≫ (α_ ellA (F' ≫ G') F').hom ≫
            (ellA ◁ (α_ F' G' F').hom) ≫ (α_ ellA F' (G' ≫ F')).inv ≫ (eF.hom ▷ (G' ≫ F'))
            = ((eF.inv ▷ G') ▷ F') ≫
                (((α_ ellA F' G').hom ▷ F') ≫ (α_ ellA (F' ≫ G') F').hom ≫
                  (ellA ◁ (α_ F' G' F').hom) ≫ (α_ ellA F' (G' ≫ F')).inv) ≫
                (eF.hom ▷ (G' ≫ F')) := by simp only [Category.assoc]
        _ = ((eF.inv ▷ G') ▷ F') ≫ (α_ (ellA ≫ F') G' F').hom ≫ (eF.hom ▷ (G' ≫ F')) := by
              rw [hpent]
        _ = (α_ (F ≫ ellB) G' F').hom := by
              rw [← Category.assoc ((eF.inv ▷ G') ▷ F'), Bicategory.associator_naturality_left]
              simp only [Category.assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
                Bicategory.id_whiskerRight, Category.comp_id]
    -- Step 2: cancel `eG.inv` against `eG.hom` across the pentagon.
    have hcancel_eG :
        ((F ◁ eG.inv) ▷ F') ≫ ((α_ F ellB G').inv ▷ F') ≫ (α_ (F ≫ ellB) G' F').hom ≫
          (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (α_ ellB G' F').inv) ≫ (F ◁ (eG.hom ▷ F')) =
        (α_ F (G ≫ ellA) F').hom := by
      have hpent : ((α_ F ellB G').inv ▷ F') ≫ (α_ (F ≫ ellB) G' F').hom ≫
          (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (α_ ellB G' F').inv) =
          (α_ F (ellB ≫ G') F').hom := by
        bicategory_coherence
      calc
        ((F ◁ eG.inv) ▷ F') ≫ ((α_ F ellB G').inv ▷ F') ≫ (α_ (F ≫ ellB) G' F').hom ≫
            (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (α_ ellB G' F').inv) ≫ (F ◁ (eG.hom ▷ F'))
            = ((F ◁ eG.inv) ▷ F') ≫
                (((α_ F ellB G').inv ▷ F') ≫ (α_ (F ≫ ellB) G' F').hom ≫
                  (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (α_ ellB G' F').inv)) ≫
                (F ◁ (eG.hom ▷ F')) := by simp only [Category.assoc]
        _ = ((F ◁ eG.inv) ▷ F') ≫ (α_ F (ellB ≫ G') F').hom ≫ (F ◁ (eG.hom ▷ F')) := by
              rw [hpent]
        _ = (α_ F (G ≫ ellA) F').hom := by
              rw [← Category.assoc ((F ◁ eG.inv) ▷ F'), Bicategory.associator_naturality_middle]
              simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
                Iso.inv_hom_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
                Category.comp_id]
    -- Step 3: pull `eF.hom` past `adj.unit` and combine with `htri`.
    have hpull_eF :
        ((Bicategory.leftUnitor ellA).inv ▷ F') ≫ ((adj.unit ▷ ellA) ▷ F') ≫ ((α_ F G ellA).hom ▷ F') ≫
          (α_ F (G ≫ ellA) F').hom ≫ (F ◁ (α_ G ellA F').hom) ≫ (F ◁ (G ◁ eF.hom)) ≫
          (F ◁ (α_ G F ellB).inv) =
        eF.hom ≫ ((Bicategory.leftUnitor F).inv ▷ ellB) ≫ ((adj.unit ▷ F) ▷ ellB) ≫
          ((α_ F G F).hom ▷ ellB) ≫ (α_ F (G ≫ F) ellB).hom := by
      have hpent1 : ((α_ F G ellA).hom ▷ F') ≫ (α_ F (G ≫ ellA) F').hom ≫
          (F ◁ (α_ G ellA F').hom) =
          (α_ (F ≫ G) ellA F').hom ≫ (α_ F G (ellA ≫ F')).hom := by
        bicategory_coherence
      have hnat_FG : (α_ F G (ellA ≫ F')).hom ≫ (F ◁ (G ◁ eF.hom)) =
          ((F ≫ G) ◁ eF.hom) ≫ (α_ F G (F ≫ ellB)).hom :=
        (Bicategory.associator_naturality_right F G eF.hom).symm
      have hnat_unit : ((adj.unit ▷ ellA) ▷ F') ≫ (α_ (F ≫ G) ellA F').hom ≫
          ((F ≫ G) ◁ eF.hom) =
          (α_ (𝟙 A) ellA F').hom ≫ (𝟙 A ◁ eF.hom) ≫ (adj.unit ▷ (F ≫ ellB)) := by
        rw [Bicategory.associator_naturality_left_assoc, Bicategory.whisker_exchange]
      have hnat_lu : ((Bicategory.leftUnitor ellA).inv ▷ F') ≫ (α_ (𝟙 A) ellA F').hom ≫ (𝟙 A ◁ eF.hom) =
          eF.hom ≫ (Bicategory.leftUnitor (F ≫ ellB)).inv := by
        have h1' : ((Bicategory.leftUnitor ellA).inv ▷ F') ≫ (α_ (𝟙 A) ellA F').hom =
            (Bicategory.leftUnitor (ellA ≫ F')).inv := by
          bicategory_coherence
        rw [← Category.assoc ((Bicategory.leftUnitor ellA).inv ▷ F'), h1', Iso.inv_comp_eq,
          ← Category.assoc (Bicategory.leftUnitor (ellA ≫ F')).hom, Iso.eq_comp_inv,
          Bicategory.leftUnitor_naturality]
      have hunit_split : (Bicategory.leftUnitor (F ≫ ellB)).inv ≫ (adj.unit ▷ (F ≫ ellB)) ≫
          (α_ F G (F ≫ ellB)).hom ≫ (F ◁ (α_ G F ellB).inv) =
          ((Bicategory.leftUnitor F).inv ▷ ellB) ≫ ((adj.unit ▷ F) ▷ ellB) ≫
            ((α_ F G F).hom ▷ ellB) ≫ (α_ F (G ≫ F) ellB).hom := by
        have ha1 : (Bicategory.leftUnitor (F ≫ ellB)).inv =
            ((Bicategory.leftUnitor F).inv ▷ ellB) ≫ (α_ (𝟙 A) F ellB).hom := by
          bicategory_coherence
        have ha2 : (α_ (𝟙 A) F ellB).hom ≫ (adj.unit ▷ (F ≫ ellB)) =
            ((adj.unit ▷ F) ▷ ellB) ≫ (α_ (F ≫ G) F ellB).hom := by
          exact (Bicategory.associator_naturality_left adj.unit F ellB).symm
        have ha3 : (α_ (F ≫ G) F ellB).hom ≫ (α_ F G (F ≫ ellB)).hom ≫
            (F ◁ (α_ G F ellB).inv) =
            ((α_ F G F).hom ▷ ellB) ≫ (α_ F (G ≫ F) ellB).hom := by
          bicategory_coherence
        calc
          (Bicategory.leftUnitor (F ≫ ellB)).inv ≫ (adj.unit ▷ (F ≫ ellB)) ≫
              (α_ F G (F ≫ ellB)).hom ≫ (F ◁ (α_ G F ellB).inv)
              = ((Bicategory.leftUnitor F).inv ▷ ellB) ≫
                  ((α_ (𝟙 A) F ellB).hom ≫ (adj.unit ▷ (F ≫ ellB))) ≫
                  (α_ F G (F ≫ ellB)).hom ≫ (F ◁ (α_ G F ellB).inv) := by
                rw [ha1]; simp only [Category.assoc]
          _ = ((Bicategory.leftUnitor F).inv ▷ ellB) ≫ ((adj.unit ▷ F) ▷ ellB) ≫
                  ((α_ (F ≫ G) F ellB).hom ≫ (α_ F G (F ≫ ellB)).hom ≫
                    (F ◁ (α_ G F ellB).inv)) := by
                rw [ha2]; simp only [Category.assoc]
          _ = ((Bicategory.leftUnitor F).inv ▷ ellB) ≫ ((adj.unit ▷ F) ▷ ellB) ≫
                  ((α_ F G F).hom ▷ ellB) ≫ (α_ F (G ≫ F) ellB).hom := by
                rw [ha3]
      calc
        ((Bicategory.leftUnitor ellA).inv ▷ F') ≫ ((adj.unit ▷ ellA) ▷ F') ≫ ((α_ F G ellA).hom ▷ F') ≫
            (α_ F (G ≫ ellA) F').hom ≫ (F ◁ (α_ G ellA F').hom) ≫ (F ◁ (G ◁ eF.hom)) ≫
            (F ◁ (α_ G F ellB).inv)
            = ((Bicategory.leftUnitor ellA).inv ▷ F') ≫ ((adj.unit ▷ ellA) ▷ F') ≫
                (((α_ F G ellA).hom ▷ F') ≫ (α_ F (G ≫ ellA) F').hom ≫
                  (F ◁ (α_ G ellA F').hom)) ≫ (F ◁ (G ◁ eF.hom)) ≫
                (F ◁ (α_ G F ellB).inv) := by simp only [Category.assoc]
        _ = ((Bicategory.leftUnitor ellA).inv ▷ F') ≫ ((adj.unit ▷ ellA) ▷ F') ≫ (α_ (F ≫ G) ellA F').hom ≫
                ((α_ F G (ellA ≫ F')).hom ≫ (F ◁ (G ◁ eF.hom))) ≫
                (F ◁ (α_ G F ellB).inv) := by rw [hpent1]; simp only [Category.assoc]
        _ = ((Bicategory.leftUnitor ellA).inv ▷ F') ≫
                (((adj.unit ▷ ellA) ▷ F') ≫ (α_ (F ≫ G) ellA F').hom ≫ ((F ≫ G) ◁ eF.hom)) ≫
                (α_ F G (F ≫ ellB)).hom ≫ (F ◁ (α_ G F ellB).inv) := by
              rw [hnat_FG]; simp only [Category.assoc]
        _ = (((Bicategory.leftUnitor ellA).inv ▷ F') ≫ (α_ (𝟙 A) ellA F').hom ≫ (𝟙 A ◁ eF.hom)) ≫
                (adj.unit ▷ (F ≫ ellB)) ≫ (α_ F G (F ≫ ellB)).hom ≫
                (F ◁ (α_ G F ellB).inv) := by rw [hnat_unit]; simp only [Category.assoc]
        _ = eF.hom ≫ ((Bicategory.leftUnitor (F ≫ ellB)).inv ≫ (adj.unit ▷ (F ≫ ellB)) ≫
                (α_ F G (F ≫ ellB)).hom ≫ (F ◁ (α_ G F ellB).inv)) := by
              rw [hnat_lu]; simp only [Category.assoc]
        _ = eF.hom ≫ ((Bicategory.leftUnitor F).inv ▷ ellB) ≫ ((adj.unit ▷ F) ▷ ellB) ≫
                ((α_ F G F).hom ▷ ellB) ≫ (α_ F (G ≫ F) ellB).hom := by
              rw [hunit_split]
    -- Step 4: split `F ◁ (adj.counit ▷ ellB)` and assemble with `htri`.
    have hcounit_split :
        (α_ F (G ≫ F) ellB).hom ≫ (F ◁ (adj.counit ▷ ellB)) ≫
          (F ◁ (Bicategory.leftUnitor ellB).hom) ≫ (F ◁ (Bicategory.rightUnitor ellB).inv) ≫
          (α_ F ellB (𝟙 B')).inv =
        ((F ◁ adj.counit) ▷ ellB) ≫ ((Bicategory.rightUnitor F).hom ▷ ellB) ≫
          (Bicategory.rightUnitor (F ≫ ellB)).inv := by
      have h1' : (α_ F (G ≫ F) ellB).hom ≫ (F ◁ (adj.counit ▷ ellB)) =
          ((F ◁ adj.counit) ▷ ellB) ≫ (α_ F (𝟙 B) ellB).hom :=
        (Bicategory.associator_naturality_middle F adj.counit ellB).symm
      have h2' : (α_ F (𝟙 B) ellB).hom ≫ (F ◁ (Bicategory.leftUnitor ellB).hom) ≫
          (F ◁ (Bicategory.rightUnitor ellB).inv) ≫ (α_ F ellB (𝟙 B')).inv =
          ((Bicategory.rightUnitor F).hom ▷ ellB) ≫ (Bicategory.rightUnitor (F ≫ ellB)).inv := by
        bicategory_coherence
      rw [← Category.assoc (α_ F (G ≫ F) ellB).hom, h1']
      simp only [Category.assoc, h2']
    dsimp only [unitLift, counitLift]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    calc
      (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫
          ((Bicategory.leftUnitor ellA).inv ▷ F') ≫
          ((adj.unit ▷ ellA) ▷ F') ≫ ((α_ F G ellA).hom ▷ F') ≫ ((F ◁ eG.inv) ▷ F') ≫
          ((α_ F ellB G').inv ▷ F') ≫ ((eF.inv ▷ G') ▷ F') ≫ ((α_ ellA F' G').hom ▷ F') ≫
          (α_ ellA (F' ≫ G') F').hom ≫ (ellA ◁ (α_ F' G' F').hom) ≫ (α_ ellA F' (G' ≫ F')).inv ≫
          (eF.hom ▷ (G' ≫ F')) ≫ (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (α_ ellB G' F').inv) ≫
          (F ◁ (eG.hom ▷ F')) ≫ (F ◁ (α_ G ellA F').hom) ≫ (F ◁ (G ◁ eF.hom)) ≫
          (F ◁ (α_ G F ellB).inv) ≫ (F ◁ (adj.counit ▷ ellB)) ≫
          (F ◁ (Bicategory.leftUnitor ellB).hom) ≫ (F ◁ (Bicategory.rightUnitor ellB).inv) ≫
          (α_ F ellB (𝟙 B')).inv ≫ (eF.inv ▷ 𝟙 B') ≫
          (α_ ellA F' (𝟙 B')).hom
          = (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫
              ((Bicategory.leftUnitor ellA).inv ▷ F') ≫
              ((adj.unit ▷ ellA) ▷ F') ≫ ((α_ F G ellA).hom ▷ F') ≫ ((F ◁ eG.inv) ▷ F') ≫
              ((α_ F ellB G').inv ▷ F') ≫
              (((eF.inv ▷ G') ▷ F') ≫ ((α_ ellA F' G').hom ▷ F') ≫ (α_ ellA (F' ≫ G') F').hom ≫
                (ellA ◁ (α_ F' G' F').hom) ≫ (α_ ellA F' (G' ≫ F')).inv ≫ (eF.hom ▷ (G' ≫ F'))) ≫
              (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (α_ ellB G' F').inv) ≫
              (F ◁ (eG.hom ▷ F')) ≫ (F ◁ (α_ G ellA F').hom) ≫ (F ◁ (G ◁ eF.hom)) ≫
              (F ◁ (α_ G F ellB).inv) ≫ (F ◁ (adj.counit ▷ ellB)) ≫
              (F ◁ (Bicategory.leftUnitor ellB).hom) ≫ (F ◁ (Bicategory.rightUnitor ellB).inv) ≫
              (α_ F ellB (𝟙 B')).inv ≫ (eF.inv ▷ 𝟙 B') ≫
              (α_ ellA F' (𝟙 B')).hom := by simp only [Category.assoc]
      _ = (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫
              ((Bicategory.leftUnitor ellA).inv ▷ F') ≫
              ((adj.unit ▷ ellA) ▷ F') ≫ ((α_ F G ellA).hom ▷ F') ≫
              (((F ◁ eG.inv) ▷ F') ≫ ((α_ F ellB G').inv ▷ F') ≫ (α_ (F ≫ ellB) G' F').hom ≫
                (α_ F ellB (G' ≫ F')).hom ≫ (F ◁ (α_ ellB G' F').inv) ≫ (F ◁ (eG.hom ▷ F'))) ≫
              (F ◁ (α_ G ellA F').hom) ≫ (F ◁ (G ◁ eF.hom)) ≫
              (F ◁ (α_ G F ellB).inv) ≫ (F ◁ (adj.counit ▷ ellB)) ≫
              (F ◁ (Bicategory.leftUnitor ellB).hom) ≫ (F ◁ (Bicategory.rightUnitor ellB).inv) ≫
              (α_ F ellB (𝟙 B')).inv ≫ (eF.inv ▷ 𝟙 B') ≫
              (α_ ellA F' (𝟙 B')).hom := by rw [hcancel_eF]; simp only [Category.assoc]
      _ = (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫
              (((Bicategory.leftUnitor ellA).inv ▷ F') ≫ ((adj.unit ▷ ellA) ▷ F') ≫
                ((α_ F G ellA).hom ▷ F') ≫ (α_ F (G ≫ ellA) F').hom ≫
                (F ◁ (α_ G ellA F').hom) ≫ (F ◁ (G ◁ eF.hom)) ≫
                (F ◁ (α_ G F ellB).inv)) ≫
              (F ◁ (adj.counit ▷ ellB)) ≫ (F ◁ (Bicategory.leftUnitor ellB).hom) ≫
              (F ◁ (Bicategory.rightUnitor ellB).inv) ≫ (α_ F ellB (𝟙 B')).inv ≫ (eF.inv ▷ 𝟙 B') ≫
              (α_ ellA F' (𝟙 B')).hom := by rw [hcancel_eG]; simp only [Category.assoc]
      _ = (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫ eF.hom ≫
              ((Bicategory.leftUnitor F).inv ▷ ellB) ≫
              ((adj.unit ▷ F) ▷ ellB) ≫ ((α_ F G F).hom ▷ ellB) ≫
              ((α_ F (G ≫ F) ellB).hom ≫ (F ◁ (adj.counit ▷ ellB)) ≫
                (F ◁ (Bicategory.leftUnitor ellB).hom) ≫ (F ◁ (Bicategory.rightUnitor ellB).inv) ≫
                (α_ F ellB (𝟙 B')).inv) ≫
              (eF.inv ▷ 𝟙 B') ≫ (α_ ellA F' (𝟙 B')).hom := by
            rw [hpull_eF]; simp only [Category.assoc]
      _ = (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫ eF.hom ≫
              ((Bicategory.leftUnitor F).inv ▷ ellB) ≫
              (((adj.unit ▷ F) ▷ ellB) ≫ ((α_ F G F).hom ▷ ellB) ≫ ((F ◁ adj.counit) ▷ ellB)) ≫
              ((Bicategory.rightUnitor F).hom ▷ ellB) ≫ (Bicategory.rightUnitor (F ≫ ellB)).inv ≫
              (eF.inv ▷ 𝟙 B') ≫
              (α_ ellA F' (𝟙 B')).hom := by rw [hcounit_split]; simp only [Category.assoc]
      _ = (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫ eF.hom ≫
              (Bicategory.rightUnitor (F ≫ ellB)).inv ≫ (eF.inv ▷ 𝟙 B') ≫
              (α_ ellA F' (𝟙 B')).hom := by
            rw [htri]
            simp only [Category.assoc, ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
              Bicategory.id_whiskerRight, Category.id_comp]
      _ = (α_ ellA (𝟙 A') F').inv ≫ ((Bicategory.rightUnitor ellA).hom ▷ F') ≫
              (Bicategory.rightUnitor (ellA ≫ F')).inv ≫
              (α_ ellA F' (𝟙 B')).hom := by
            have hru : (Bicategory.rightUnitor (F ≫ ellB)).inv ≫ (eF.inv ▷ 𝟙 B') =
                eF.inv ≫ (Bicategory.rightUnitor (ellA ≫ F')).inv := by
              rw [Iso.inv_comp_eq, ← Category.assoc (Bicategory.rightUnitor (F ≫ ellB)).hom,
                Iso.eq_comp_inv, Bicategory.rightUnitor_naturality]
            rw [← Category.assoc (Bicategory.rightUnitor (F ≫ ellB)).inv, hru]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = ellA ◁ (Bicategory.leftUnitor F').hom ≫ ellA ◁ (Bicategory.rightUnitor F').inv := by
            bicategory_coherence
  · apply (hB A' (G' ≫ 𝟙 A') (𝟙 B' ≫ G')).1
    change ellB ◁ ((G' ◁ η') ≫ (α_ G' F' G').inv ≫ (ε' ▷ G')) =
      ellB ◁ ((Bicategory.rightUnitor G').hom ≫ (Bicategory.leftUnitor G').inv)
    simp only [Bicategory.whiskerLeft_comp]
    have h1 : ellB ◁ (G' ◁ η') = (α_ ellB G' (𝟙 A')).inv ≫
        (eG.hom ▷ (𝟙 A')) ≫ (α_ G ellA (𝟙 A')).hom ≫
        (G ◁ (ellA ◁ η')) ≫ (α_ G ellA (F' ≫ G')).inv ≫
        (eG.inv ▷ (F' ≫ G')) ≫ (α_ ellB G' (F' ≫ G')).hom := by
      have hnat1 := Bicategory.associator_naturality_right ellB G' η'
      have hnat2 := Bicategory.whisker_exchange eG.hom η'
      have hnat3 := Bicategory.associator_naturality_right G ellA η'
      have hstep1 : ellB ◁ (G' ◁ η') =
          (α_ ellB G' (𝟙 A')).inv ≫ ((ellB ≫ G') ◁ η') ≫ (α_ ellB G' (F' ≫ G')).hom := by
        rw [Iso.eq_inv_comp, hnat1]
      have hstep2 : (ellB ≫ G') ◁ η' =
          (eG.hom ▷ (𝟙 A')) ≫ ((G ≫ ellA) ◁ η') ≫ (eG.inv ▷ (F' ≫ G')) := by
        rw [← Category.assoc (eG.hom ▷ (𝟙 A'))]
        exact (Iso.eq_comp_inv (Bicategory.whiskerRightIso eG (F' ≫ G'))).2 hnat2
      have hstep3 : (G ≫ ellA) ◁ η' =
          (α_ G ellA (𝟙 A')).hom ≫ (G ◁ (ellA ◁ η')) ≫ (α_ G ellA (F' ≫ G')).inv := by
        rw [← Category.assoc (α_ G ellA (𝟙 A')).hom]
        exact (Iso.eq_comp_inv (α_ G ellA (F' ≫ G'))).2 hnat3
      rw [hstep1, hstep2, hstep3]
      simp only [Category.assoc]
    have h2 : ellB ◁ (ε' ▷ G') = (α_ ellB (G' ≫ F') G').inv ≫ ((ellB ◁ ε') ▷ G') ≫
        (α_ ellB (𝟙 B') G').hom := by
      rw [Iso.eq_inv_comp, ← Bicategory.associator_naturality_middle]
    rw [h1, h2, hη', hε']
    have htri := congrArg (fun φ ↦ φ ▷ ellA) adj.right_triangle
    change ((G ◁ adj.unit) ≫ (α_ G F G).inv ≫ (adj.counit ▷ G)) ▷ ellA =
      ((Bicategory.rightUnitor G).hom ≫ (Bicategory.leftUnitor G).inv) ▷ ellA at htri
    simp only [Bicategory.comp_whiskerRight] at htri
    -- Step 1: cancel `eG.inv` against `eG.hom` across the pentagon.
    have hcancel_eG :
        (eG.inv ▷ (F' ≫ G')) ≫ (α_ ellB G' (F' ≫ G')).hom ≫ (ellB ◁ (α_ G' F' G').inv) ≫
          (α_ ellB (G' ≫ F') G').inv ≫ ((α_ ellB G' F').inv ▷ G') ≫ ((eG.hom ▷ F') ▷ G') =
        (α_ (G ≫ ellA) F' G').inv := by
      have hpent : (α_ ellB G' (F' ≫ G')).hom ≫ (ellB ◁ (α_ G' F' G').inv) ≫
          (α_ ellB (G' ≫ F') G').inv ≫ ((α_ ellB G' F').inv ▷ G') =
          (α_ (ellB ≫ G') F' G').inv := by
        bicategory_coherence
      calc
        (eG.inv ▷ (F' ≫ G')) ≫ (α_ ellB G' (F' ≫ G')).hom ≫ (ellB ◁ (α_ G' F' G').inv) ≫
            (α_ ellB (G' ≫ F') G').inv ≫ ((α_ ellB G' F').inv ▷ G') ≫ ((eG.hom ▷ F') ▷ G')
            = (eG.inv ▷ (F' ≫ G')) ≫
                ((α_ ellB G' (F' ≫ G')).hom ≫ (ellB ◁ (α_ G' F' G').inv) ≫
                  (α_ ellB (G' ≫ F') G').inv ≫ ((α_ ellB G' F').inv ▷ G')) ≫
                ((eG.hom ▷ F') ▷ G') := by simp only [Category.assoc]
        _ = (eG.inv ▷ (F' ≫ G')) ≫ (α_ (ellB ≫ G') F' G').inv ≫ ((eG.hom ▷ F') ▷ G') := by
              rw [hpent]
        _ = (α_ (G ≫ ellA) F' G').inv := by
              rw [← Category.assoc (eG.inv ▷ (F' ≫ G')),
                Bicategory.associator_inv_naturality_left]
              simp only [Category.assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
                Bicategory.id_whiskerRight, Category.comp_id]
    -- Step 2: cancel `eF.inv` against `eF.hom` across the pentagon.
    have hcancel_eF :
        (G ◁ (eF.inv ▷ G')) ≫ (G ◁ (α_ ellA F' G').hom) ≫ (α_ G ellA (F' ≫ G')).inv ≫
          (α_ (G ≫ ellA) F' G').inv ≫ ((α_ G ellA F').hom ▷ G') ≫ ((G ◁ eF.hom) ▷ G') =
        (α_ G (F ≫ ellB) G').inv := by
      have hpent : (G ◁ (α_ ellA F' G').hom) ≫ (α_ G ellA (F' ≫ G')).inv ≫
          (α_ (G ≫ ellA) F' G').inv ≫ ((α_ G ellA F').hom ▷ G') =
          (α_ G (ellA ≫ F') G').inv := by
        bicategory_coherence
      calc
        (G ◁ (eF.inv ▷ G')) ≫ (G ◁ (α_ ellA F' G').hom) ≫ (α_ G ellA (F' ≫ G')).inv ≫
            (α_ (G ≫ ellA) F' G').inv ≫ ((α_ G ellA F').hom ▷ G') ≫ ((G ◁ eF.hom) ▷ G')
            = (G ◁ (eF.inv ▷ G')) ≫
                ((G ◁ (α_ ellA F' G').hom) ≫ (α_ G ellA (F' ≫ G')).inv ≫
                  (α_ (G ≫ ellA) F' G').inv ≫ ((α_ G ellA F').hom ▷ G')) ≫
                ((G ◁ eF.hom) ▷ G') := by simp only [Category.assoc]
        _ = (G ◁ (eF.inv ▷ G')) ≫ (α_ G (ellA ≫ F') G').inv ≫ ((G ◁ eF.hom) ▷ G') := by
              rw [hpent]
        _ = (α_ G (F ≫ ellB) G').inv := by
              rw [← Category.assoc (G ◁ (eF.inv ▷ G')),
                Bicategory.associator_inv_naturality_middle]
              simp only [Category.assoc, ← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp,
                Iso.inv_hom_id, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
                Category.comp_id]
    -- Step 3: push `eG.inv` right past `adj.counit`.
    have hpush_eG :
        (G ◁ (α_ F G ellA).hom) ≫ (G ◁ (F ◁ eG.inv)) ≫ (G ◁ (α_ F ellB G').inv) ≫
          (α_ G (F ≫ ellB) G').inv ≫ ((α_ G F ellB).inv ▷ G') ≫
          ((adj.counit ▷ ellB) ▷ G') ≫ ((Bicategory.leftUnitor ellB).hom ▷ G') =
        (α_ G (F ≫ G) ellA).inv ≫ ((α_ G F G).inv ▷ ellA) ≫ ((adj.counit ▷ G) ▷ ellA) ≫
          ((Bicategory.leftUnitor G).hom ▷ ellA) ≫ eG.inv := by
      have hpent1 : (G ◁ (α_ F ellB G').inv) ≫ (α_ G (F ≫ ellB) G').inv ≫
          ((α_ G F ellB).inv ▷ G') =
          (α_ G F (ellB ≫ G')).inv ≫ (α_ (G ≫ F) ellB G').inv := by
        bicategory_coherence
      have hnat_GF : (G ◁ (F ◁ eG.inv)) ≫ (α_ G F (ellB ≫ G')).inv =
          (α_ G F (G ≫ ellA)).inv ≫ ((G ≫ F) ◁ eG.inv) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
          Bicategory.associator_naturality_right]
      have hnat_counit : ((G ≫ F) ◁ eG.inv) ≫ (α_ (G ≫ F) ellB G').inv ≫
          ((adj.counit ▷ ellB) ▷ G') =
          (adj.counit ▷ (G ≫ ellA)) ≫ (𝟙 B ◁ eG.inv) ≫ (α_ (𝟙 B) ellB G').inv := by
        rw [← Bicategory.associator_inv_naturality_left, Bicategory.whisker_exchange_assoc]
      have hnat_lu : (𝟙 B ◁ eG.inv) ≫ (α_ (𝟙 B) ellB G').inv ≫
          ((Bicategory.leftUnitor ellB).hom ▷ G') =
          (Bicategory.leftUnitor (G ≫ ellA)).hom ≫ eG.inv := by
        have h1' : (α_ (𝟙 B) ellB G').inv ≫ ((Bicategory.leftUnitor ellB).hom ▷ G') =
            (Bicategory.leftUnitor (ellB ≫ G')).hom := by
          bicategory_coherence
        rw [h1', Bicategory.leftUnitor_naturality]
      have hcounit_split : (G ◁ (α_ F G ellA).hom) ≫ (α_ G F (G ≫ ellA)).inv ≫
          (adj.counit ▷ (G ≫ ellA)) ≫ (Bicategory.leftUnitor (G ≫ ellA)).hom =
          (α_ G (F ≫ G) ellA).inv ≫ ((α_ G F G).inv ▷ ellA) ≫ ((adj.counit ▷ G) ▷ ellA) ≫
            ((Bicategory.leftUnitor G).hom ▷ ellA) := by
        have ha1 : (G ◁ (α_ F G ellA).hom) ≫ (α_ G F (G ≫ ellA)).inv =
            (α_ G (F ≫ G) ellA).inv ≫ ((α_ G F G).inv ▷ ellA) ≫ (α_ (G ≫ F) G ellA).hom := by
          bicategory_coherence
        have ha2 : (α_ (G ≫ F) G ellA).hom ≫ (adj.counit ▷ (G ≫ ellA)) =
            ((adj.counit ▷ G) ▷ ellA) ≫ (α_ (𝟙 B) G ellA).hom := by
          rw [← Bicategory.associator_naturality_left]
        have ha3 : (α_ (𝟙 B) G ellA).hom ≫ (Bicategory.leftUnitor (G ≫ ellA)).hom =
            (Bicategory.leftUnitor G).hom ▷ ellA := by
          bicategory_coherence
        calc
          (G ◁ (α_ F G ellA).hom) ≫ (α_ G F (G ≫ ellA)).inv ≫
              (adj.counit ▷ (G ≫ ellA)) ≫ (Bicategory.leftUnitor (G ≫ ellA)).hom
              = ((G ◁ (α_ F G ellA).hom) ≫ (α_ G F (G ≫ ellA)).inv) ≫
                  (adj.counit ▷ (G ≫ ellA)) ≫ (Bicategory.leftUnitor (G ≫ ellA)).hom := by
                simp only [Category.assoc]
          _ = (α_ G (F ≫ G) ellA).inv ≫ ((α_ G F G).inv ▷ ellA) ≫
                  ((α_ (G ≫ F) G ellA).hom ≫ (adj.counit ▷ (G ≫ ellA))) ≫
                  (Bicategory.leftUnitor (G ≫ ellA)).hom := by
                rw [ha1]; simp only [Category.assoc]
          _ = (α_ G (F ≫ G) ellA).inv ≫ ((α_ G F G).inv ▷ ellA) ≫ ((adj.counit ▷ G) ▷ ellA) ≫
                  ((α_ (𝟙 B) G ellA).hom ≫ (Bicategory.leftUnitor (G ≫ ellA)).hom) := by
                rw [ha2]; simp only [Category.assoc]
          _ = (α_ G (F ≫ G) ellA).inv ≫ ((α_ G F G).inv ▷ ellA) ≫ ((adj.counit ▷ G) ▷ ellA) ≫
                  ((Bicategory.leftUnitor G).hom ▷ ellA) := by
                rw [ha3]
      calc
        (G ◁ (α_ F G ellA).hom) ≫ (G ◁ (F ◁ eG.inv)) ≫ (G ◁ (α_ F ellB G').inv) ≫
            (α_ G (F ≫ ellB) G').inv ≫ ((α_ G F ellB).inv ▷ G') ≫
            ((adj.counit ▷ ellB) ▷ G') ≫ ((Bicategory.leftUnitor ellB).hom ▷ G')
            = (G ◁ (α_ F G ellA).hom) ≫ (G ◁ (F ◁ eG.inv)) ≫
                ((G ◁ (α_ F ellB G').inv) ≫ (α_ G (F ≫ ellB) G').inv ≫
                  ((α_ G F ellB).inv ▷ G')) ≫
                ((adj.counit ▷ ellB) ▷ G') ≫ ((Bicategory.leftUnitor ellB).hom ▷ G') := by
              simp only [Category.assoc]
        _ = (G ◁ (α_ F G ellA).hom) ≫ ((G ◁ (F ◁ eG.inv)) ≫ (α_ G F (ellB ≫ G')).inv) ≫
                (α_ (G ≫ F) ellB G').inv ≫ ((adj.counit ▷ ellB) ▷ G') ≫
                ((Bicategory.leftUnitor ellB).hom ▷ G') := by rw [hpent1]; simp only [Category.assoc]
        _ = (G ◁ (α_ F G ellA).hom) ≫ (α_ G F (G ≫ ellA)).inv ≫
                (((G ≫ F) ◁ eG.inv) ≫ (α_ (G ≫ F) ellB G').inv ≫ ((adj.counit ▷ ellB) ▷ G')) ≫
                ((Bicategory.leftUnitor ellB).hom ▷ G') := by rw [hnat_GF]; simp only [Category.assoc]
        _ = (G ◁ (α_ F G ellA).hom) ≫ (α_ G F (G ≫ ellA)).inv ≫ (adj.counit ▷ (G ≫ ellA)) ≫
                ((𝟙 B ◁ eG.inv) ≫ (α_ (𝟙 B) ellB G').inv ≫
                  ((Bicategory.leftUnitor ellB).hom ▷ G')) := by
              rw [hnat_counit]; simp only [Category.assoc]
        _ = ((G ◁ (α_ F G ellA).hom) ≫ (α_ G F (G ≫ ellA)).inv ≫
                (adj.counit ▷ (G ≫ ellA)) ≫ (Bicategory.leftUnitor (G ≫ ellA)).hom) ≫ eG.inv := by
              rw [hnat_lu]; simp only [Category.assoc]
        _ = (α_ G (F ≫ G) ellA).inv ≫ ((α_ G F G).inv ▷ ellA) ≫ ((adj.counit ▷ G) ▷ ellA) ≫
                ((Bicategory.leftUnitor G).hom ▷ ellA) ≫ eG.inv := by
              rw [hcounit_split]; simp only [Category.assoc]
    -- Step 4: split `G ◁ (adj.unit ▷ ellA)` and assemble with `htri`.
    have hunit_split :
        (α_ G ellA (𝟙 A')).hom ≫ (G ◁ (Bicategory.rightUnitor ellA).hom) ≫
          (G ◁ (Bicategory.leftUnitor ellA).inv) ≫
          (G ◁ (adj.unit ▷ ellA)) ≫ (α_ G (F ≫ G) ellA).inv =
        (Bicategory.rightUnitor (G ≫ ellA)).hom ≫ ((Bicategory.rightUnitor G).inv ▷ ellA) ≫
          ((G ◁ adj.unit) ▷ ellA) := by
      have h1' : (G ◁ (adj.unit ▷ ellA)) ≫ (α_ G (F ≫ G) ellA).inv =
          (α_ G (𝟙 A) ellA).inv ≫ ((G ◁ adj.unit) ▷ ellA) := by
        exact Bicategory.associator_inv_naturality_middle G adj.unit ellA
      have h2' : (α_ G ellA (𝟙 A')).hom ≫ (G ◁ (Bicategory.rightUnitor ellA).hom) ≫
          (G ◁ (Bicategory.leftUnitor ellA).inv) ≫ (α_ G (𝟙 A) ellA).inv =
          (Bicategory.rightUnitor (G ≫ ellA)).hom ≫ ((Bicategory.rightUnitor G).inv ▷ ellA) := by
        bicategory_coherence
      calc
        (α_ G ellA (𝟙 A')).hom ≫ (G ◁ (Bicategory.rightUnitor ellA).hom) ≫
            (G ◁ (Bicategory.leftUnitor ellA).inv) ≫
            ((G ◁ (adj.unit ▷ ellA)) ≫ (α_ G (F ≫ G) ellA).inv)
            = ((α_ G ellA (𝟙 A')).hom ≫ (G ◁ (Bicategory.rightUnitor ellA).hom) ≫
                (G ◁ (Bicategory.leftUnitor ellA).inv) ≫ (α_ G (𝟙 A) ellA).inv) ≫
                ((G ◁ adj.unit) ▷ ellA) := by
              rw [h1']; simp only [Category.assoc]
        _ = (Bicategory.rightUnitor (G ≫ ellA)).hom ≫ ((Bicategory.rightUnitor G).inv ▷ ellA) ≫
                ((G ◁ adj.unit) ▷ ellA) := by
              rw [h2']; simp only [Category.assoc]
    dsimp only [unitLift, counitLift]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    calc
      (α_ ellB G' (𝟙 A')).inv ≫ (eG.hom ▷ 𝟙 A') ≫ (α_ G ellA (𝟙 A')).hom ≫
          (G ◁ (Bicategory.rightUnitor ellA).hom) ≫ (G ◁ (Bicategory.leftUnitor ellA).inv) ≫
          (G ◁ (adj.unit ▷ ellA)) ≫
          (G ◁ (α_ F G ellA).hom) ≫ (G ◁ (F ◁ eG.inv)) ≫ (G ◁ (α_ F ellB G').inv) ≫
          (G ◁ (eF.inv ▷ G')) ≫ (G ◁ (α_ ellA F' G').hom) ≫ (α_ G ellA (F' ≫ G')).inv ≫
          (eG.inv ▷ (F' ≫ G')) ≫ (α_ ellB G' (F' ≫ G')).hom ≫ (ellB ◁ (α_ G' F' G').inv) ≫
          (α_ ellB (G' ≫ F') G').inv ≫ ((α_ ellB G' F').inv ▷ G') ≫ ((eG.hom ▷ F') ▷ G') ≫
          ((α_ G ellA F').hom ▷ G') ≫ ((G ◁ eF.hom) ▷ G') ≫ ((α_ G F ellB).inv ▷ G') ≫
          ((adj.counit ▷ ellB) ▷ G') ≫ ((Bicategory.leftUnitor ellB).hom ▷ G') ≫
          ((Bicategory.rightUnitor ellB).inv ▷ G') ≫
          (α_ ellB (𝟙 B') G').hom
          = (α_ ellB G' (𝟙 A')).inv ≫ (eG.hom ▷ 𝟙 A') ≫ (α_ G ellA (𝟙 A')).hom ≫
              (G ◁ (Bicategory.rightUnitor ellA).hom) ≫ (G ◁ (Bicategory.leftUnitor ellA).inv) ≫
              (G ◁ (adj.unit ▷ ellA)) ≫
              (G ◁ (α_ F G ellA).hom) ≫ (G ◁ (F ◁ eG.inv)) ≫ (G ◁ (α_ F ellB G').inv) ≫
              (G ◁ (eF.inv ▷ G')) ≫ (G ◁ (α_ ellA F' G').hom) ≫ (α_ G ellA (F' ≫ G')).inv ≫
              ((eG.inv ▷ (F' ≫ G')) ≫ (α_ ellB G' (F' ≫ G')).hom ≫ (ellB ◁ (α_ G' F' G').inv) ≫
                (α_ ellB (G' ≫ F') G').inv ≫ ((α_ ellB G' F').inv ▷ G') ≫
                ((eG.hom ▷ F') ▷ G')) ≫
              ((α_ G ellA F').hom ▷ G') ≫ ((G ◁ eF.hom) ▷ G') ≫ ((α_ G F ellB).inv ▷ G') ≫
              ((adj.counit ▷ ellB) ▷ G') ≫ ((Bicategory.leftUnitor ellB).hom ▷ G') ≫
              ((Bicategory.rightUnitor ellB).inv ▷ G') ≫
              (α_ ellB (𝟙 B') G').hom := by simp only [Category.assoc]
      _ = (α_ ellB G' (𝟙 A')).inv ≫ (eG.hom ▷ 𝟙 A') ≫ (α_ G ellA (𝟙 A')).hom ≫
              (G ◁ (Bicategory.rightUnitor ellA).hom) ≫ (G ◁ (Bicategory.leftUnitor ellA).inv) ≫
              (G ◁ (adj.unit ▷ ellA)) ≫
              (G ◁ (α_ F G ellA).hom) ≫ (G ◁ (F ◁ eG.inv)) ≫ (G ◁ (α_ F ellB G').inv) ≫
              ((G ◁ (eF.inv ▷ G')) ≫ (G ◁ (α_ ellA F' G').hom) ≫ (α_ G ellA (F' ≫ G')).inv ≫
                (α_ (G ≫ ellA) F' G').inv ≫ ((α_ G ellA F').hom ▷ G') ≫ ((G ◁ eF.hom) ▷ G')) ≫
              ((α_ G F ellB).inv ▷ G') ≫ ((adj.counit ▷ ellB) ▷ G') ≫
              ((Bicategory.leftUnitor ellB).hom ▷ G') ≫
              ((Bicategory.rightUnitor ellB).inv ▷ G') ≫ (α_ ellB (𝟙 B') G').hom := by
            rw [hcancel_eG]; simp only [Category.assoc]
      _ = (α_ ellB G' (𝟙 A')).inv ≫ (eG.hom ▷ 𝟙 A') ≫ (α_ G ellA (𝟙 A')).hom ≫
              (G ◁ (Bicategory.rightUnitor ellA).hom) ≫ (G ◁ (Bicategory.leftUnitor ellA).inv) ≫
              (G ◁ (adj.unit ▷ ellA)) ≫
              ((G ◁ (α_ F G ellA).hom) ≫ (G ◁ (F ◁ eG.inv)) ≫ (G ◁ (α_ F ellB G').inv) ≫
                (α_ G (F ≫ ellB) G').inv ≫ ((α_ G F ellB).inv ▷ G') ≫
                ((adj.counit ▷ ellB) ▷ G') ≫ ((Bicategory.leftUnitor ellB).hom ▷ G')) ≫
              ((Bicategory.rightUnitor ellB).inv ▷ G') ≫ (α_ ellB (𝟙 B') G').hom := by
            rw [hcancel_eF]; simp only [Category.assoc]
      _ = (α_ ellB G' (𝟙 A')).inv ≫ (eG.hom ▷ 𝟙 A') ≫
              ((α_ G ellA (𝟙 A')).hom ≫ (G ◁ (Bicategory.rightUnitor ellA).hom) ≫
                (G ◁ (Bicategory.leftUnitor ellA).inv) ≫
                (G ◁ (adj.unit ▷ ellA)) ≫ (α_ G (F ≫ G) ellA).inv) ≫
              ((α_ G F G).inv ▷ ellA) ≫ ((adj.counit ▷ G) ▷ ellA) ≫
              ((Bicategory.leftUnitor G).hom ▷ ellA) ≫
              eG.inv ≫ ((Bicategory.rightUnitor ellB).inv ▷ G') ≫ (α_ ellB (𝟙 B') G').hom := by
            rw [hpush_eG]; simp only [Category.assoc]
      _ = (α_ ellB G' (𝟙 A')).inv ≫ (eG.hom ▷ 𝟙 A') ≫ (Bicategory.rightUnitor (G ≫ ellA)).hom ≫
              ((Bicategory.rightUnitor G).inv ▷ ellA) ≫
              (((G ◁ adj.unit) ▷ ellA) ≫ ((α_ G F G).inv ▷ ellA) ≫ ((adj.counit ▷ G) ▷ ellA)) ≫
              ((Bicategory.leftUnitor G).hom ▷ ellA) ≫ eG.inv ≫
              ((Bicategory.rightUnitor ellB).inv ▷ G') ≫
              (α_ ellB (𝟙 B') G').hom := by rw [hunit_split]; simp only [Category.assoc]
      _ = (α_ ellB G' (𝟙 A')).inv ≫ (eG.hom ▷ 𝟙 A') ≫ (Bicategory.rightUnitor (G ≫ ellA)).hom ≫
              eG.inv ≫ ((Bicategory.rightUnitor ellB).inv ▷ G') ≫ (α_ ellB (𝟙 B') G').hom := by
            rw [htri]
            simp only [Category.assoc, ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
              Bicategory.id_whiskerRight, Category.id_comp]
      _ = (α_ ellB G' (𝟙 A')).inv ≫ (Bicategory.rightUnitor (ellB ≫ G')).hom ≫
              ((Bicategory.rightUnitor ellB).inv ▷ G') ≫ (α_ ellB (𝟙 B') G').hom := by
            rw [← Category.assoc (eG.hom ▷ 𝟙 A'), Bicategory.rightUnitor_naturality]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = ellB ◁ (Bicategory.rightUnitor G').hom ≫ ellB ◁ (Bicategory.leftUnitor G').inv := by
            bicategory_coherence

end GeneralLocalizationDescent

/-! ## Section 3: Product localization descent, pointed structure, and finite discrete (co)products -/

section ProductLocalizationDescent

universe u

/-- Monoidal-closed currying isomorphism `(ihom (X ⊗ Y)).obj Z ≅ (ihom Y).obj ((ihom X).obj Z)`
in `SSet.{u}`. -/
def ihomTensorIso (X Y Z : SSet.{u}) :
    (ihom (X ⊗ Y)).obj Z ≅ (ihom Y).obj ((ihom X).obj Z) where
  hom :=
    MonoidalClosed.curry
      (MonoidalClosed.curry
        ((α_ X Y ((ihom (X ⊗ Y)).obj Z)).inv ≫ (ihom.ev (X ⊗ Y)).app Z))
  inv :=
    MonoidalClosed.curry
      ((α_ X Y ((ihom Y).obj ((ihom X).obj Z))).hom ≫
        (X ◁ (ihom.ev Y).app ((ihom X).obj Z)) ≫
        (ihom.ev X).app Z)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      ← Category.assoc, MonoidalCategory.associator_naturality_right,
      Category.assoc, ← Category.assoc (X ◁ _),
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalClosed.uncurry_eq,
      show Y ◁ MonoidalClosed.curry (MonoidalClosed.curry
          ((α_ X Y ((ihom (X ⊗ Y)).obj Z)).inv ≫ (ihom.ev (X ⊗ Y)).app Z)) ≫
          (ihom.ev Y).app ((ihom X).obj Z) =
        MonoidalClosed.uncurry (MonoidalClosed.curry (MonoidalClosed.curry
          ((α_ X Y ((ihom (X ⊗ Y)).obj Z)).inv ≫ (ihom.ev (X ⊗ Y)).app Z))) from
        (MonoidalClosed.uncurry_eq _).symm,
      MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp, MonoidalClosed.uncurry_id_eq_ev]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      ← Category.assoc, MonoidalCategory.associator_inv_naturality_right,
      Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      Iso.inv_hom_id_assoc, MonoidalClosed.uncurry_id_eq_ev,
      MonoidalClosed.uncurry_eq]

theorem ihomTensorIso_natural_right (X : SSet.{u}) {Y₁ Y₂ : SSet.{u}} (g : Y₁ ⟶ Y₂) (Z : SSet.{u}) :
    (MonoidalClosed.pre (𝟙 X ⊗ₘ g)).app Z ≫ (ihomTensorIso X Y₁ Z).hom =
      (ihomTensorIso X Y₂ Z).hom ≫ (MonoidalClosed.pre g).app ((ihom X).obj Z) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]
  change (X ◁ (Y₁ ◁ (MonoidalClosed.pre (𝟙 X ⊗ₘ g)).app Z)) ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomTensorIso X Y₁ Z).hom) =
    (X ◁ (g ▷ ((ihom (X ⊗ Y₂)).obj Z))) ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomTensorIso X Y₂ Z).hom)
  simp only [ihomTensorIso, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right,
    Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    ← Category.assoc, ← Category.assoc,
    MonoidalCategory.associator_inv_naturality_middle,
    Category.assoc]
  simp [MonoidalCategory.tensorHom_def]

/-- Symmetry isomorphism `qcatTensor X Y ≅ qcatTensor Y X` in `SSet.QCat.{u}`. -/
def qcatTensorSymmIso (X Y : SSet.QCat.{u}) :
    qcatTensor X Y ≅ qcatTensor Y X where
  hom := ObjectProperty.homMk (β_ X.obj Y.obj).hom
  inv := ObjectProperty.homMk (β_ X.obj Y.obj).inv
  hom_inv_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (β_ X.obj Y.obj).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact (β_ X.obj Y.obj).inv_hom_id

/-- Left-whiskering a mapping localization `ell : A ⟶ L` with any quasicategory `B`
yields a left-whiskering fully faithful 1-morphism `qcatTensorMap (𝟙 B) ell`. -/
theorem qcatTensor_whiskerLeft_isWhiskerLeftFullyFaithful
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hloc : MappingQuasicategoryLocalizationProperty W ell) (B : SSet.QCat.{u}) :
    IsWhiskerLeftFullyFaithful (qcatTensorMap (𝟙 B) ell) := by
  intro Q
  let Q' : SSet.QCat.{u} :=
    functorQCat B.obj Q (canonicalFunctorQuasicategory B.obj Q)
  have : SSet.Quasicategory ((ihom (B.obj ⊗ L.obj)).obj Q.obj) :=
    @quasicategory_ihom (B.obj ⊗ L.obj) Q.obj Q.property
  have : SSet.Quasicategory ((ihom (B.obj ⊗ A.obj)).obj Q.obj) :=
    @quasicategory_ihom (B.obj ⊗ A.obj) Q.obj Q.property
  have : SSet.Quasicategory ((ihom L.obj).obj Q'.obj) :=
    @quasicategory_ihom L.obj Q'.obj Q'.property
  have : SSet.Quasicategory ((ihom A.obj).obj Q'.obj) :=
    @quasicategory_ihom A.obj Q'.obj Q'.property
  have : (SSet.hoFunctor.map (internalHomPrecomp ell.hom Q'.obj)).toFunctor.Full :=
    mappingLocalization_precomp_full hloc Q'
  have : (SSet.hoFunctor.map (internalHomPrecomp ell.hom Q'.obj)).toFunctor.Faithful :=
    mappingLocalization_precomp_faithful hloc Q'
  let eL : (ihom (B.obj ⊗ L.obj)).obj Q.obj ≅ (ihom L.obj).obj Q'.obj :=
    ihomTensorIso B.obj L.obj Q.obj
  let eA : (ihom (B.obj ⊗ A.obj)).obj Q.obj ≅ (ihom A.obj).obj Q'.obj :=
    ihomTensorIso B.obj A.obj Q.obj
  have hcomm :
      internalHomPrecomp (qcatTensorMap (𝟙 B) ell).hom Q.obj =
        eL.hom ≫ internalHomPrecomp ell.hom Q'.obj ≫ eA.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ihomTensorIso_natural_right B.obj ell.hom Q.obj
  have hFull :
      (SSet.hoFunctor.map (internalHomPrecomp (qcatTensorMap (𝟙 B) ell).hom Q.obj)).toFunctor.Full := by
    rw [hcomm, Functor.map_comp, Functor.map_comp]
    change ((SSet.hoFunctor.map eL.hom).toFunctor ⋙
      ((SSet.hoFunctor.map (internalHomPrecomp ell.hom Q'.obj)).toFunctor ⋙
        (SSet.hoFunctor.map eA.inv).toFunctor)).Full
    have : (SSet.hoFunctor.map eL.hom).toFunctor.IsEquivalence :=
      (CategoryTheory.Cat.equivOfIso (SSet.hoFunctor.mapIso eL)).isEquivalence_functor
    have : (SSet.hoFunctor.map eA.inv).toFunctor.IsEquivalence :=
      (CategoryTheory.Cat.equivOfIso (SSet.hoFunctor.mapIso eA.symm)).isEquivalence_functor
    infer_instance
  have hFaithful :
      (SSet.hoFunctor.map (internalHomPrecomp (qcatTensorMap (𝟙 B) ell).hom Q.obj)).toFunctor.Faithful := by
    rw [hcomm, Functor.map_comp, Functor.map_comp]
    change ((SSet.hoFunctor.map eL.hom).toFunctor ⋙
      ((SSet.hoFunctor.map (internalHomPrecomp ell.hom Q'.obj)).toFunctor ⋙
        (SSet.hoFunctor.map eA.inv).toFunctor)).Faithful
    have : (SSet.hoFunctor.map eL.hom).toFunctor.IsEquivalence :=
      (CategoryTheory.Cat.equivOfIso (SSet.hoFunctor.mapIso eL)).isEquivalence_functor
    have : (SSet.hoFunctor.map eA.inv).toFunctor.IsEquivalence :=
      (CategoryTheory.Cat.equivOfIso (SSet.hoFunctor.mapIso eA.symm)).isEquivalence_functor
    infer_instance
  intro f g
  exact whiskerLeft_bijective_of_hoFunctor_precomp_fullyFaithful
    (qcatTensorMap (𝟙 B) ell) hFull hFaithful f g

/-- Right-whiskering a mapping localization `ell : A ⟶ L` with any quasicategory `B`
yields a left-whiskering fully faithful 1-morphism `qcatTensorMap ell (𝟙 B)`. -/
theorem qcatTensor_whiskerRight_isWhiskerLeftFullyFaithful
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hloc : MappingQuasicategoryLocalizationProperty W ell) (B : SSet.QCat.{u}) :
    IsWhiskerLeftFullyFaithful (qcatTensorMap ell (𝟙 B)) := by
  have hfac :
      qcatTensorMap ell (𝟙 B) =
        (qcatTensorSymmIso A B).hom ≫
          qcatTensorMap (𝟙 B) ell ≫
          (qcatTensorSymmIso B L).hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (ell.hom ⊗ₘ 𝟙 B.obj) = (β_ A.obj B.obj).hom ≫ (𝟙 B.obj ⊗ₘ ell.hom) ≫ (β_ B.obj L.obj).hom
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id]
  rw [hfac]
  refine isWhiskerLeftFullyFaithful_comp
    (isWhiskerLeftFullyFaithful_of_isBicategoricalEquivalence
      ⟨bicategoricalEquivalenceOfIso (qcatTensorSymmIso A B), rfl⟩) ?_
  exact isWhiskerLeftFullyFaithful_comp
    (qcatTensor_whiskerLeft_isWhiskerLeftFullyFaithful hloc B)
    (isWhiskerLeftFullyFaithful_of_isBicategoricalEquivalence
      ⟨bicategoricalEquivalenceOfIso (qcatTensorSymmIso B L), rfl⟩)

/-- **Product localization full-faithfulness**: the product `qcatTensorMap ell₁ ell₂` of any two
mapping localizations is left-whiskering fully faithful. -/
theorem qcatTensor_isWhiskerLeftFullyFaithful
    {A₁ L₁ A₂ L₂ : SSet.QCat.{u}}
    {W₁ : EdgeMarking A₁.obj} {W₂ : EdgeMarking A₂.obj}
    {ell₁ : A₁ ⟶ L₁} {ell₂ : A₂ ⟶ L₂}
    (hloc₁ : MappingQuasicategoryLocalizationProperty W₁ ell₁)
    (hloc₂ : MappingQuasicategoryLocalizationProperty W₂ ell₂) :
    IsWhiskerLeftFullyFaithful (qcatTensorMap ell₁ ell₂) := by
  have hfac :
      qcatTensorMap ell₁ ell₂ =
        qcatTensorMap ell₁ (𝟙 A₂) ≫ qcatTensorMap (𝟙 L₁) ell₂ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change ell₁.hom ⊗ₘ ell₂.hom = (ell₁.hom ⊗ₘ 𝟙 A₂.obj) ≫ (𝟙 L₁.obj ⊗ₘ ell₂.hom)
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [hfac]
  exact isWhiskerLeftFullyFaithful_comp
    (qcatTensor_whiskerRight_isWhiskerLeftFullyFaithful hloc₁ A₂)
    (qcatTensor_whiskerLeft_isWhiskerLeftFullyFaithful hloc₂ L₁)

/-- A 2-isomorphism `f ≅ g` in `SSet.QCat` preserves `InvertsMarkedEdges`. -/
theorem invertsMarkedEdges_of_twoIso
    {A Q : SSet.QCat.{u}} {W : EdgeMarking A.obj} {f g : A ⟶ Q}
    (e : letI : Category (A ⟶ Q) := SSet.QCat.bicategory.homCategory A Q; f ≅ g)
    (hf : InvertsMarkedEdges W f.hom) :
    InvertsMarkedEdges W g.hom := by
  let : Category (A ⟶ Q) := SSet.QCat.bicategory.homCategory A Q
  have hrep := invertsMarkedEdges_isReplete W Q
    (internalHomEdgeOfTwoIso e) (internalHomEdgeOfTwoIso_isEquivalence e)
  have hf' : InvertsMarkedEdges W
      (internalHomVertexMap A.obj Q.obj
        (SSet.unitHomEquiv ((ihom A.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))) := by
    simpa [internalHomVertexMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry'] using hf
  have hg' := hrep.mp hf'
  simpa [internalHomVertexMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry'] using hg'

/-- Pointwise criterion for `InvertsMarkedEdges W (qcatCurry h).hom` using
`internalHomEdge_isEquivalence_iff_pointwise`. -/
theorem invertsMarkedEdges_qcatCurry_of_pointwise
    {A B Q : SSet.QCat.{u}} {W : EdgeMarking B.obj} (h : qcatTensor A B ⟶ Q)
    (hpt : ∀ (x : A.obj _⦋0⦌) (u : B.obj _⦋1⦌), W.marked u →
      EdgeIsEquivalence (SSet.Edge.mk'
        (h.hom.app (op ⦋1⦌)
          (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, u)))) :
    InvertsMarkedEdges W (MonoidalClosed.curry (A := A.obj) (Y := B.obj) (X := Q.obj) h.hom) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := canonicalFunctorQuasicategory A.obj Q
  intro u hu
  let h' : A.obj ⊗ B.obj ⟶ Q.obj := h.hom
  let F : B.obj ⟶ (ihom A.obj).obj Q.obj :=
    MonoidalClosed.curry (A := A.obj) (Y := B.obj) (X := Q.obj) h'
  let e := (SSet.Edge.mk' u).map F
  let f₀ : A ⟶ Q := ObjectProperty.homMk (internalHomVertexMap A.obj Q.obj (F.app (op ⦋0⦌) (B.obj.δ 1 u)))
  let f₁ : A ⟶ Q := ObjectProperty.homMk (internalHomVertexMap A.obj Q.obj (F.app (op ⦋0⦌) (B.obj.δ 0 u)))
  have hsrc : F.app (op ⦋0⦌) (B.obj.δ 1 u) =
      SSet.unitHomEquiv ((ihom A.obj).obj Q.obj) (MonoidalClosed.curry' f₀.hom) := by
    change F.app (op ⦋0⦌) (B.obj.δ 1 u) =
      SSet.unitHomEquiv ((ihom A.obj).obj Q.obj)
        (MonoidalClosed.curry' (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv ((ihom A.obj).obj Q.obj)).symm (F.app (op ⦋0⦌) (B.obj.δ 1 u)))))
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have htgt : F.app (op ⦋0⦌) (B.obj.δ 0 u) =
      SSet.unitHomEquiv ((ihom A.obj).obj Q.obj) (MonoidalClosed.curry' f₁.hom) := by
    change F.app (op ⦋0⦌) (B.obj.δ 0 u) =
      SSet.unitHomEquiv ((ihom A.obj).obj Q.obj)
        (MonoidalClosed.curry' (MonoidalClosed.uncurry'
          ((SSet.unitHomEquiv ((ihom A.obj).obj Q.obj)).symm (F.app (op ⦋0⦌) (B.obj.δ 0 u)))))
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom A.obj).obj Q.obj) (MonoidalClosed.curry' f₀.hom))
      (SSet.unitHomEquiv ((ihom A.obj).obj Q.obj) (MonoidalClosed.curry' f₁.hom)) :=
    SSet.Edge.castEndpoints hsrc.symm htgt.symm e
  have he' : EdgeIsEquivalence e' := by
    rw [internalHomEdge_isEquivalence_iff_pointwise]
    intro x
    have hcomp :
        F ≫ internalHomEvaluationAtVertex A.obj Q.obj x =
          (MonoidalCategory.leftUnitor B.obj).inv ≫
            ((SSet.unitHomEquiv A.obj).symm x ⊗ₘ 𝟙 B.obj) ≫ h' := by
      dsimp only [F, internalHomEvaluationAtVertex]
      rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
      congr 1
      simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    refine edgeIsEquivalence_of_edge_eq (internalHomEdgeApp e' x)
      (SSet.Edge.mk' (h.hom.app (op ⦋1⦌)
        (A.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, u))) ?_ (hpt x u hu)
    simp only [internalHomEdgeApp, e', SSet.Edge.castEndpoints_edge, SSet.Edge.map_edge,
      SSet.Edge.mk'_edge]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋1⦌)) u
  exact edgeIsEquivalence_of_edge_eq e e' (by simp [e', SSet.Edge.castEndpoints_edge]) he'

/-- Currying a morphism `h : qcatTensor A B ⟶ Q` to `B ⟶ functorQCat A.obj Q _`. -/
def qcatCurry {A B Q : SSet.QCat.{u}} (h : qcatTensor A B ⟶ Q) :
    B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q) :=
  ObjectProperty.homMk (MonoidalClosed.curry h.hom)

/-- Uncurrying a morphism `h : B ⟶ functorQCat A.obj Q _` to `qcatTensor A B ⟶ Q`. -/
def qcatUncurry {A B Q : SSet.QCat.{u}}
    (h : B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) :
    qcatTensor A B ⟶ Q :=
  ObjectProperty.homMk (MonoidalClosed.uncurry h.hom)

@[simp]
theorem qcatUncurry_qcatCurry {A B Q : SSet.QCat.{u}} (h : qcatTensor A B ⟶ Q) :
    qcatUncurry (qcatCurry h) = h := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change MonoidalClosed.uncurry (MonoidalClosed.curry h.hom) = h.hom
  exact MonoidalClosed.uncurry_curry h.hom

@[simp]
theorem qcatCurry_qcatUncurry {A B Q : SSet.QCat.{u}}
    (h : B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) :
    qcatCurry (qcatUncurry h) = h := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  change MonoidalClosed.curry (MonoidalClosed.uncurry h.hom) = h.hom
  exact MonoidalClosed.curry_uncurry h.hom

private lemma ihomTensorIso_hom_vertex {A B Q : SSet.QCat.{u}} (h : qcatTensor A B ⟶ Q) :
    (ihomTensorIso A.obj B.obj Q.obj).hom.app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom (A.obj ⊗ B.obj)).obj Q.obj)
          (MonoidalClosed.curry' h.hom)) =
      SSet.unitHomEquiv ((ihom B.obj).obj ((ihom A.obj).obj Q.obj))
        (MonoidalClosed.curry' (qcatCurry h).hom) := by
  apply (SSet.unitHomEquiv ((ihom B.obj).obj ((ihom A.obj).obj Q.obj))).symm.injective
  rw [Equiv.symm_apply_apply]
  have hnat :
      (SSet.unitHomEquiv ((ihom B.obj).obj ((ihom A.obj).obj Q.obj))).symm
          ((ihomTensorIso A.obj B.obj Q.obj).hom.app (op ⦋0⦌)
            (SSet.unitHomEquiv ((ihom (A.obj ⊗ B.obj)).obj Q.obj)
              (MonoidalClosed.curry' h.hom))) =
        MonoidalClosed.curry' h.hom ≫ (ihomTensorIso A.obj B.obj Q.obj).hom := by
    ext U x
    obtain ⟨⟩ := x
    dsimp [SSet.unitHomEquiv]
    have h1 := ConcreteCategory.congr_hom
      ((ihomTensorIso A.obj B.obj Q.obj).hom.naturality ((Opposite.unop U).const ⦋0⦌ 0).op)
      ((MonoidalClosed.curry' (X := A.obj ⊗ B.obj) (Y := Q.obj) h.hom).app (op ⦋0⦌) PUnit.unit)
    have h2 := ConcreteCategory.congr_hom
      ((MonoidalClosed.curry' (X := A.obj ⊗ B.obj) (Y := Q.obj) h.hom).naturality
        ((Opposite.unop U).const ⦋0⦌ 0).op)
      PUnit.unit
    exact h1.symm.trans (congrArg ((ihomTensorIso A.obj B.obj Q.obj).hom.app U) h2)
  rw [hnat]
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry (MonoidalClosed.uncurry
      (MonoidalClosed.curry' (X := A.obj ⊗ B.obj) (Y := Q.obj) h.hom ≫
        (ihomTensorIso A.obj B.obj Q.obj).hom)) =
    MonoidalClosed.uncurry (MonoidalClosed.uncurry
      (MonoidalClosed.curry' (X := B.obj) (Y := (ihom A.obj).obj Q.obj)
        (MonoidalClosed.curry (A := A.obj) (Y := B.obj) (X := Q.obj) h.hom)))
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  simp only [ihomTensorIso, MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right,
    Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    ← Category.assoc]
  simp

private lemma ihomTensorIso_inv_vertex {A B Q : SSet.QCat.{u}}
    (h : B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) :
    (ihomTensorIso A.obj B.obj Q.obj).inv.app (op ⦋0⦌)
        (SSet.unitHomEquiv ((ihom B.obj).obj ((ihom A.obj).obj Q.obj))
          (MonoidalClosed.curry' h.hom)) =
      SSet.unitHomEquiv ((ihom (A.obj ⊗ B.obj)).obj Q.obj)
        (MonoidalClosed.curry' (qcatUncurry h).hom) := by
  have h1 := ihomTensorIso_hom_vertex (qcatUncurry h)
  rw [qcatCurry_qcatUncurry] at h1
  rw [← h1]
  exact ConcreteCategory.congr_hom
    (congrArg (fun η ↦ η.app (op ⦋0⦌)) (ihomTensorIso A.obj B.obj Q.obj).hom_inv_id) _

/-- Currying a 2-isomorphism `h₁ ≅ h₂` between morphisms `qcatTensor A B ⟶ Q`. -/
def qcatCurryIso {A B Q : SSet.QCat.{u}} {h₁ h₂ : qcatTensor A B ⟶ Q}
    (e : letI : Category (qcatTensor A B ⟶ Q) := SSet.QCat.bicategory.homCategory _ _; h₁ ≅ h₂) :
    letI : Category (B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) :=
      SSet.QCat.bicategory.homCategory _ _
    qcatCurry h₁ ≅ qcatCurry h₂ := by
  letI : Category (qcatTensor A B ⟶ Q) := SSet.QCat.bicategory.homCategory _ _
  letI : Category (B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) :=
    SSet.QCat.bicategory.homCategory _ _
  letI : SSet.Quasicategory ((ihom (A.obj ⊗ B.obj)).obj Q.obj) :=
    @quasicategory_ihom (A.obj ⊗ B.obj) Q.obj Q.property
  letI : SSet.Quasicategory ((ihom B.obj).obj ((ihom A.obj).obj Q.obj)) :=
    @quasicategory_ihom B.obj ((ihom A.obj).obj Q.obj)
      (canonicalFunctorQuasicategory A.obj Q)
  have he : EdgeIsEquivalence (internalHomEdgeOfTwoIso e) :=
    internalHomEdgeOfTwoIso_isEquivalence e
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom B.obj).obj ((ihom A.obj).obj Q.obj))
        (MonoidalClosed.curry' (qcatCurry h₁).hom))
      (SSet.unitHomEquiv ((ihom B.obj).obj ((ihom A.obj).obj Q.obj))
        (MonoidalClosed.curry' (qcatCurry h₂).hom)) :=
    SSet.Edge.castEndpoints (ihomTensorIso_hom_vertex h₁) (ihomTensorIso_hom_vertex h₂)
      ((internalHomEdgeOfTwoIso e).map (ihomTensorIso A.obj B.obj Q.obj).hom)
  have he' : EdgeIsEquivalence e' :=
    (he.map (ihomTensorIso A.obj B.obj Q.obj).hom).castEndpoints
      (ihomTensorIso_hom_vertex h₁) (ihomTensorIso_hom_vertex h₂)
  exact twoIsoOfInternalHomEquivalenceEdge
    (X := B) (Y := functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) e' he'

/-- Uncurrying a 2-isomorphism `h₁ ≅ h₂` between morphisms `B ⟶ functorQCat A.obj Q _`. -/
def qcatUncurryIso {A B Q : SSet.QCat.{u}}
    {h₁ h₂ : B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)}
    (e : letI : Category (B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) :=
      SSet.QCat.bicategory.homCategory _ _; h₁ ≅ h₂) :
    letI : Category (qcatTensor A B ⟶ Q) := SSet.QCat.bicategory.homCategory _ _
    qcatUncurry h₁ ≅ qcatUncurry h₂ := by
  letI : Category (qcatTensor A B ⟶ Q) := SSet.QCat.bicategory.homCategory _ _
  letI : Category (B ⟶ functorQCat A.obj Q (canonicalFunctorQuasicategory A.obj Q)) :=
    SSet.QCat.bicategory.homCategory _ _
  letI : SSet.Quasicategory ((ihom (A.obj ⊗ B.obj)).obj Q.obj) :=
    @quasicategory_ihom (A.obj ⊗ B.obj) Q.obj Q.property
  letI : SSet.Quasicategory ((ihom B.obj).obj ((ihom A.obj).obj Q.obj)) :=
    @quasicategory_ihom B.obj ((ihom A.obj).obj Q.obj)
      (canonicalFunctorQuasicategory A.obj Q)
  have he : EdgeIsEquivalence (internalHomEdgeOfTwoIso e) :=
    internalHomEdgeOfTwoIso_isEquivalence e
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom (A.obj ⊗ B.obj)).obj Q.obj)
        (MonoidalClosed.curry' (qcatUncurry h₁).hom))
      (SSet.unitHomEquiv ((ihom (A.obj ⊗ B.obj)).obj Q.obj)
        (MonoidalClosed.curry' (qcatUncurry h₂).hom)) :=
    SSet.Edge.castEndpoints (ihomTensorIso_inv_vertex h₁) (ihomTensorIso_inv_vertex h₂)
      ((internalHomEdgeOfTwoIso e).map (ihomTensorIso A.obj B.obj Q.obj).inv)
  have he' : EdgeIsEquivalence e' :=
    (he.map (ihomTensorIso A.obj B.obj Q.obj).inv).castEndpoints
      (ihomTensorIso_inv_vertex h₁) (ihomTensorIso_inv_vertex h₂)
  exact twoIsoOfInternalHomEquivalenceEdge
    (X := qcatTensor A B) (Y := Q) e' he'

/-- **Two-variable descent along mapping localizations**: any morphism `h : qcatTensor A₁ A₂ ⟶ Q`
whose curried left and right slices invert `W₁` and `W₂` descends along `qcatTensorMap ell₁ ell₂`
to a morphism `h' : qcatTensor L₁ L₂ ⟶ Q` with `qcatTensorMap ell₁ ell₂ ≫ h' ≅ h`. -/
theorem qcatTensor_mappingLocalization_descend
    {A₁ L₁ A₂ L₂ Q : SSet.QCat.{u}}
    {W₁ : EdgeMarking A₁.obj} {W₂ : EdgeMarking A₂.obj}
    {ell₁ : A₁ ⟶ L₁} {ell₂ : A₂ ⟶ L₂}
    (hloc₁ : MappingQuasicategoryLocalizationProperty W₁ ell₁)
    (hloc₂ : MappingQuasicategoryLocalizationProperty W₂ ell₂)
    (h : qcatTensor A₁ A₂ ⟶ Q)
    (hRight : InvertsMarkedEdges W₂ (qcatCurry h).hom)
    (hLeft : InvertsMarkedEdges W₁ (qcatCurry ((qcatTensorSymmIso A₂ A₁).hom ≫ h)).hom) :
    ∃ h' : qcatTensor L₁ L₂ ⟶ Q,
      Nonempty (letI : Category (qcatTensor A₁ A₂ ⟶ Q) := SSet.QCat.bicategory.homCategory _ _;
        qcatTensorMap ell₁ ell₂ ≫ h' ≅ h) := by
  let : Category (qcatTensor A₁ A₂ ⟶ Q) := SSet.QCat.bicategory.homCategory _ _
  let : Category (A₂ ⟶ functorQCat A₁.obj Q (canonicalFunctorQuasicategory A₁.obj Q)) :=
    SSet.QCat.bicategory.homCategory _ _
  let : Category (A₁ ⟶ functorQCat L₂.obj Q (canonicalFunctorQuasicategory L₂.obj Q)) :=
    SSet.QCat.bicategory.homCategory _ _
  let : Category (A₁ ⟶ functorQCat A₂.obj Q (canonicalFunctorQuasicategory A₂.obj Q)) :=
    SSet.QCat.bicategory.homCategory _ _
  let : Category (qcatTensor A₁ L₂ ⟶ Q) := SSet.QCat.bicategory.homCategory _ _
  -- Step 1: descend `qcatCurry h : A₂ ⟶ A₁ ⟹ Q` along `ell₂`.
  obtain ⟨h_mid, e₁⟩ := mappingLocalization_descend_mor hloc₂ (qcatCurry h) hRight
  have h_mid_comp : qcatUncurry (ell₂ ≫ h_mid) = qcatTensorMap (𝟙 A₁) ell₂ ≫ qcatUncurry h_mid := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change MonoidalClosed.uncurry (ell₂.hom ≫ h_mid.hom) =
      (𝟙 A₁.obj ⊗ₘ ell₂.hom) ≫ MonoidalClosed.uncurry h_mid.hom
    rw [MonoidalClosed.uncurry_natural_left]
    simp [MonoidalCategory.tensorHom_def]
  let e₁' : qcatTensorMap (𝟙 A₁) ell₂ ≫ qcatUncurry h_mid ≅ h :=
    eqToIso h_mid_comp.symm ≪≫ qcatUncurryIso e₁ ≪≫ eqToIso (qcatUncurry_qcatCurry h)
  -- Step 2: swap & curry `qcatUncurry h_mid` to `h_L : A₁ ⟶ functorQCat L₂.obj Q _`.
  let h_L : A₁ ⟶ functorQCat L₂.obj Q (canonicalFunctorQuasicategory L₂.obj Q) :=
    qcatCurry ((qcatTensorSymmIso L₂ A₁).hom ≫ qcatUncurry h_mid)
  let preEll₂ :
      functorQCat L₂.obj Q (canonicalFunctorQuasicategory L₂.obj Q) ⟶
      functorQCat A₂.obj Q (canonicalFunctorQuasicategory A₂.obj Q) :=
    ObjectProperty.homMk (internalHomPrecomp ell₂.hom Q.obj)
  -- Show `h_L ≫ preEll₂ ≅ qcatCurry ((qcatTensorSymmIso A₂ A₁).hom ≫ h)`.
  have h_L_pre :
      h_L ≫ preEll₂ =
        qcatCurry ((qcatTensorSymmIso A₂ A₁).hom ≫ qcatTensorMap (𝟙 A₁) ell₂ ≫ qcatUncurry h_mid) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry
        (MonoidalClosed.curry ((β_ L₂.obj A₁.obj).hom ≫ MonoidalClosed.uncurry h_mid.hom) ≫
          (MonoidalClosed.pre ell₂.hom).app Q.obj) =
      MonoidalClosed.uncurry (MonoidalClosed.curry
        ((β_ A₂.obj A₁.obj).hom ≫ (𝟙 A₁.obj ⊗ₘ ell₂.hom) ≫ MonoidalClosed.uncurry h_mid.hom))
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_pre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      ← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc]
    simp [MonoidalCategory.tensorHom_def]
  let eL : h_L ≫ preEll₂ ≅ qcatCurry ((qcatTensorSymmIso A₂ A₁).hom ≫ h) :=
    eqToIso h_L_pre ≪≫ qcatCurryIso ((qcatTensorSymmIso A₂ A₁).hom ◁ᵢ e₁')
  have hL_pre_inv : InvertsMarkedEdges W₁ (h_L ≫ preEll₂).hom :=
    invertsMarkedEdges_of_twoIso eL.symm hLeft
  -- Reflect `InvertsMarkedEdges W₁` along the fully faithful functor `hoFunctor.map preEll₂.hom`.
  have hL_inv : InvertsMarkedEdges W₁ h_L.hom := by
    have : SSet.Quasicategory ((ihom L₂.obj).obj Q.obj) :=
      canonicalFunctorQuasicategory L₂.obj Q
    have : SSet.Quasicategory ((ihom A₂.obj).obj Q.obj) :=
      canonicalFunctorQuasicategory A₂.obj Q
    have : (SSet.hoFunctor.map preEll₂.hom).toFunctor.Full :=
      mappingLocalization_precomp_full hloc₂ Q
    have : (SSet.hoFunctor.map preEll₂.hom).toFunctor.Faithful :=
      mappingLocalization_precomp_faithful hloc₂ Q
    intro u hu
    have h1 : EdgeIsEquivalence ((SSet.Edge.mk' u).map (h_L ≫ preEll₂).hom) :=
      hL_pre_inv u hu
    have hpu : EdgeIsEquivalence (((SSet.Edge.mk' u).map h_L.hom).map preEll₂.hom) :=
      edgeIsEquivalence_of_edge_eq _ _ (by rfl) h1
    have : IsIso ((SSet.hoFunctor.map preEll₂.hom).toFunctor.map
        (edgeHomotopyClass ((SSet.Edge.mk' u).map h_L.hom))) := hpu
    exact isIso_of_fully_faithful (SSet.hoFunctor.map preEll₂.hom).toFunctor
      (edgeHomotopyClass ((SSet.Edge.mk' u).map h_L.hom))
  -- Step 3: descend `h_L` along `ell₁` and uncurry/swap back.
  obtain ⟨h_L', e₂⟩ := mappingLocalization_descend_mor hloc₁ h_L hL_inv
  let h' : qcatTensor L₁ L₂ ⟶ Q :=
    (qcatTensorSymmIso L₁ L₂).hom ≫ qcatUncurry h_L'
  refine ⟨h', ⟨?_⟩⟩
  have hcomp_eq :
      qcatTensorMap ell₁ ell₂ ≫ h' =
        qcatTensorMap (𝟙 A₁) ell₂ ≫
          (qcatTensorSymmIso A₁ L₂).hom ≫
          qcatUncurry (ell₁ ≫ h_L') := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (ell₁.hom ⊗ₘ ell₂.hom) ≫ (β_ L₁.obj L₂.obj).hom ≫ MonoidalClosed.uncurry h_L'.hom =
      (𝟙 A₁.obj ⊗ₘ ell₂.hom) ≫ (β_ A₁.obj L₂.obj).hom ≫
        MonoidalClosed.uncurry (ell₁.hom ≫ h_L'.hom)
    rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc (β_ A₁.obj L₂.obj).hom,
      ← BraidedCategory.braiding_naturality_left, ← Category.assoc (𝟙 A₁.obj ⊗ₘ ell₂.hom),
      ← Category.assoc (𝟙 A₁.obj ⊗ₘ ell₂.hom), ← Category.assoc (ell₁.hom ⊗ₘ ell₂.hom)]
    congr 1
  have hsymm_mid :
      (qcatTensorSymmIso A₁ L₂).hom ≫ qcatUncurry h_L = qcatUncurry h_mid := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (β_ A₁.obj L₂.obj).hom ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ L₂.obj A₁.obj).hom ≫
          MonoidalClosed.uncurry h_mid.hom)) =
      MonoidalClosed.uncurry h_mid.hom
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp]
  exact eqToIso hcomp_eq ≪≫
    (qcatTensorMap (𝟙 A₁) ell₂ ◁ᵢ
      ((qcatTensorSymmIso A₁ L₂).hom ◁ᵢ qcatUncurryIso e₂ ≪≫ eqToIso hsymm_mid)) ≪≫
    e₁'

end ProductLocalizationDescent

/-! ### Unconditional pointed structure on `directDGEquivalenceForcingQCat` -/

namespace MetrizableBoundedComplexes

section DirectDGEquivalenceForcingPointed

/-- **Unconditional `PointedStructure` on `directDGEquivalenceForcingQCat`**:
the image of the zero complex under `directDGCoherentNerveToLocalizedQCatMap` is both initial
and terminal in `directDGEquivalenceForcingQCat`, proved directly by adjunction descent along
`directDGEquivalenceForcingMappingLocalizationProperty_direct`. -/
noncomputable def directDGEquivalenceForcingPointedStructure :
    PointedStructure directDGEquivalenceForcingQCat := by
  letI : Category (terminalQCat.{1} ⟶ directDGEquivalenceForcingQCat) :=
    SSet.QCat.bicategory.homCategory _ _
  letI : Category (directDGEquivalenceForcingQCat ⟶ terminalQCat.{1}) :=
    SSet.QCat.bicategory.homCategory _ _
  letI : Category (directDGHomotopyCoherentNerveQCat ⟶ terminalQCat.{1}) :=
    SSet.QCat.bicategory.homCategory _ _
  let ell : directDGHomotopyCoherentNerveQCat ⟶ directDGEquivalenceForcingQCat :=
    directDGCoherentNerveToLocalizedQCatMap
  let zero' : terminalQCat.{1} ⟶ directDGEquivalenceForcingQCat :=
    directDGPointedStructure.zeroObject ≫ ell
  have hEllFF : IsWhiskerLeftFullyFaithful ell :=
    mappingLocalization_isWhiskerLeftFullyFaithful
      directDGEquivalenceForcingMappingLocalizationProperty_direct
  have hIdFF : IsWhiskerLeftFullyFaithful (𝟙 terminalQCat.{1}) :=
    isWhiskerLeftFullyFaithful_id terminalQCat.{1}
  have hTermEq :
      ell ≫ toTerminalQCat directDGEquivalenceForcingQCat =
        toTerminalQCat directDGHomotopyCoherentNerveQCat ≫ 𝟙 terminalQCat.{1} := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact Limits.terminal.hom_ext _ _
  have hInitAdj :
      Bicategory.Adjunction zero' (toTerminalQCat directDGEquivalenceForcingQCat) :=
    adjunction_descent_of_isWhiskerLeftFullyFaithful
      (ellA := 𝟙 terminalQCat.{1})
      (ellB := ell)
      hIdFF hEllFF
      directDGPointedStructure.initialAdjunction
      (F' := zero')
      (G' := toTerminalQCat directDGEquivalenceForcingQCat)
      (Bicategory.leftUnitor zero')
      (eqToIso hTermEq)
  have hTermAdj :
      Bicategory.Adjunction (toTerminalQCat directDGEquivalenceForcingQCat) zero' :=
    adjunction_descent_of_isWhiskerLeftFullyFaithful
      (ellA := ell)
      (ellB := 𝟙 terminalQCat.{1})
      hEllFF hIdFF
      directDGPointedStructure.terminalAdjunction
      (F' := toTerminalQCat directDGEquivalenceForcingQCat)
      (G' := zero')
      (eqToIso hTermEq)
      (Bicategory.leftUnitor zero')
  exact
    { zeroObject := zero'
      initialAdjunction := hInitAdj
      terminalAdjunction := hTermAdj }

/-- `directDGEquivalenceForcingQCat` has empty limits (a terminal object). -/
theorem directDGEquivalenceForcing_hasEmptyLimits :
    HasLimitsOfShape (⊥_ SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (⊥_ SSet.{1}) directDGEquivalenceForcingQCat) :=
  directDGEquivalenceForcingPointedStructure.hasEmptyLimits

/-- `directDGEquivalenceForcingQCat` has empty colimits (an initial object). -/
theorem directDGEquivalenceForcing_hasEmptyColimits :
    HasColimitsOfShape (⊥_ SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (⊥_ SSet.{1}) directDGEquivalenceForcingQCat) :=
  directDGEquivalenceForcingPointedStructure.hasEmptyColimits

end DirectDGEquivalenceForcingPointed

/-! ### Unconditional binary and finite discrete products/coproducts on `directDGEquivalenceForcingQCat` -/

section DirectDGEquivalenceForcingBiproducts

local instance directDGLocBiprodComplexHasBinaryBiproducts :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

local instance directDGLocHomObjAddCommGroup (X Y : DirectDGSimplicialCategory)
    (U : SimplexCategoryᵒᵖ) : AddCommGroup ((X ⟶[SSet.{0}] Y).obj U) :=
  (((show DirectDGSimplicialModuleCategoryOp from X) ⟶[DirectZSimp]
    (show DirectDGSimplicialModuleCategoryOp from Y)).obj U).isAddCommGroup

/-- `GeneratedWeakEquivalence` is closed under `biprod.map - (𝟙 K₂)`. -/
theorem generatedWeakEquivalence_biprodMap_left (K₂ : ComplexCategory)
    {K₁ L₁ : ComplexCategory} {f : K₁ ⟶ L₁} (hf : GeneratedWeakEquivalence f) :
    GeneratedWeakEquivalence (Limits.biprod.map f (𝟙 K₂)) := by
  let F : ComplexCategory ⥤ ComplexCategory :=
    { obj := fun X ↦ X ⊞ K₂
      map := fun u ↦ Limits.biprod.map u (𝟙 K₂)
      map_id := fun X ↦ by apply Limits.biprod.hom_ext <;> simp
      map_comp := fun u v ↦ by apply Limits.biprod.hom_ext <;> simp }
  have hF : GeneratedWeakEquivalence ≤ GeneratedWeakEquivalence.inverseImage F := by
    rw [generated_le_inverseImage_iff]
    intro X Y u hu
    exact correctedWeakEquivalence_le_generated _
      (correctedWeakEquivalence_biprodMap hu
        (boundedExactWeakEquivalenceWithCycles_id (C := MetrizableLCA.{0}) K₂))
  exact hF f hf

/-- `GeneratedWeakEquivalence` is closed under `biprod.map (𝟙 K₁) -`. -/
theorem generatedWeakEquivalence_biprodMap_right (K₁ : ComplexCategory)
    {K₂ L₂ : ComplexCategory} {g : K₂ ⟶ L₂} (hg : GeneratedWeakEquivalence g) :
    GeneratedWeakEquivalence (Limits.biprod.map (𝟙 K₁) g) := by
  let F : ComplexCategory ⥤ ComplexCategory :=
    { obj := fun Y ↦ K₁ ⊞ Y
      map := fun v ↦ Limits.biprod.map (𝟙 K₁) v
      map_id := fun Y ↦ by apply Limits.biprod.hom_ext <;> simp
      map_comp := fun u v ↦ by apply Limits.biprod.hom_ext <;> simp }
  have hF : GeneratedWeakEquivalence ≤ GeneratedWeakEquivalence.inverseImage F := by
    rw [generated_le_inverseImage_iff]
    intro X Y v hv
    exact correctedWeakEquivalence_le_generated _
      (correctedWeakEquivalence_biprodMap
        (boundedExactWeakEquivalenceWithCycles_id (C := MetrizableLCA.{0}) K₁) hv)
  exact hF g hg

/-- `GeneratedWeakEquivalence` is closed under arbitrary binary biproducts `biprod.map f₁ f₂`. -/
theorem generatedWeakEquivalence_biprodMap
    {K₁ L₁ K₂ L₂ : ComplexCategory} {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂}
    (hf₁ : GeneratedWeakEquivalence f₁) (hf₂ : GeneratedWeakEquivalence f₂) :
    GeneratedWeakEquivalence (Limits.biprod.map f₁ f₂) := by
  have hfac : Limits.biprod.map f₁ f₂ =
      Limits.biprod.map f₁ (𝟙 K₂) ≫ Limits.biprod.map (𝟙 L₁) f₂ := by
    apply Limits.biprod.hom_ext <;> simp
  rw [hfac]
  exact GeneratedWeakEquivalence.comp_mem _ _
    (generatedWeakEquivalence_biprodMap_left K₂ hf₁)
    (generatedWeakEquivalence_biprodMap_right L₁ hf₂)

/-- Explicit binary biproduct 1-morphism on `directDGHomotopyCoherentNerveQCat`. -/
noncomputable def directDGQCatBiprodMap :
    qcatTensor directDGHomotopyCoherentNerveQCat directDGHomotopyCoherentNerveQCat ⟶
      directDGHomotopyCoherentNerveQCat :=
  qcatTensorMap directDGHomotopyCoherentNerveQCatIsoULift.hom
      directDGHomotopyCoherentNerveQCatIsoULift.hom ≫
    ObjectProperty.homMk (X := qcatTensor directDGULiftQCat directDGULiftQCat)
      (Y := directDGULiftProductQCat)
      (simplicialNerveProductIso DirectDGULiftSimplicialCategory
        DirectDGULiftSimplicialCategory).hom ≫
    EnrichedMappingCylinder.coherentNerveQCatMap
      directDGULiftProductHomotopyCoherentNerve_quasicategory
      directDGULiftHomotopyCoherentNerve_quasicategory
      directDGULiftBiprodEnrichedFunctor ≫
    directDGHomotopyCoherentNerveQCatIsoULift.inv

/-- Naturality of `functorQCatBinaryDiscreteIso` with respect to any 1-morphism `f : A ⟶ B`. -/
theorem functorQCatBinaryDiscreteIso_natural.{u} {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    ObjectProperty.homMk ((ihom BinaryDiscreteShape.{u}).map f.hom) ≫
        (functorQCatBinaryDiscreteIso B).hom =
      (functorQCatBinaryDiscreteIso A).hom ≫ qcatTensorMap f f := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply CartesianMonoidalCategory.hom_ext
  · change ((ihom BinaryDiscreteShape.{u}).map f.hom) ≫
        ((MonoidalClosed.pre (coprod.inl : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})).app B.obj ≫
          (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := B.obj)).hom) =
      (((MonoidalClosed.pre (coprod.inl : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})).app A.obj ≫
        (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := A.obj)).hom) ≫ f.hom)
    rw [← Category.assoc, NatTrans.naturality, Category.assoc, Category.assoc]
    congr 1
  · change ((ihom BinaryDiscreteShape.{u}).map f.hom) ≫
        ((MonoidalClosed.pre (coprod.inr : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})).app B.obj ≫
          (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := B.obj)).hom) =
      (((MonoidalClosed.pre (coprod.inr : 𝟙_ SSet.{u} ⟶ BinaryDiscreteShape.{u})).app A.obj ≫
        (MonoidalClosed.unitIsoSelf (C := SSet.{u}) (X := A.obj)).hom) ≫ f.hom)
    rw [← Category.assoc, NatTrans.naturality, Category.assoc, Category.assoc]
    congr 1

private theorem directDGULift_forgetHom_ext {X Y : DirectDGULiftSimplicialCategory}
    {f g : ForgetEnrichment.of SSet.{1} X ⟶ ForgetEnrichment.of SSet.{1} Y}
    (h : ((eHomEquiv SSet.{1} f).app (op ⦋0⦌) PUnit.unit).down =
      ((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).down) :
    f = g := by
  apply (eHomEquiv SSet.{1}).injective
  apply (SSet.unitHomEquiv (X ⟶[SSet.{1}] Y)).injective
  exact ULift.ext h

private theorem directDGULiftProd_forgetHom_ext {P Q : DirectDGULiftProductSimplicialCategory}
    {f g : ForgetEnrichment.of SSet.{1} P ⟶ ForgetEnrichment.of SSet.{1} Q}
    (h1 : ((eHomEquiv SSet.{1} f).app (op ⦋0⦌) PUnit.unit).1.down =
      ((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).1.down)
    (h2 : ((eHomEquiv SSet.{1} f).app (op ⦋0⦌) PUnit.unit).2.down =
      ((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).2.down) :
    f = g := by
  apply (eHomEquiv SSet.{1}).injective
  apply (SSet.unitHomEquiv (P ⟶[SSet.{1}] Q)).injective
  exact Prod.ext (ULift.ext h1) (ULift.ext h2)

/-- Explicit product adjunction `constantDiagram BinaryDiscreteShape ⊣ biprod` on
`directDGHomotopyCoherentNerveQCat`. -/
private lemma thickening_hom_eq_eId {n : ℕ}
    (i : SimplicialThickening (ULift.{0, 0} (Fin n))) (U : SimplexCategoryᵒᵖ)
    (p : (i ⟶[SSet.{0}] i).obj U) :
    p = (eId SSet.{0} i).app U PUnit.unit := by
  refine CategoryTheory.Functor.ext (fun k ↦ ?_)
    (fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
  ext z
  change z ∈ (p.obj k).I ↔ z ∈ ({i.as} : Set (ULift.{0, 0} (Fin n)))
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hz ↦ le_antisymm ((p.obj k).le_right z hz) ((p.obj k).left_le z hz),
    fun hz ↦ hz ▸ (p.obj k).left⟩

private lemma directDGMorphism_id_loc (K : ComplexCategory) :
    directDGMorphism (𝟙 K) = 𝟙 (directDGObject K) :=
  (directDGToComplexHomEquiv (directDGObject K) (directDGObject K)).injective
    ((directDGToComplexFunctor_map_directDGMorphism (𝟙 K)).trans
      (directDGToComplexFunctor.map_id (directDGObject K)).symm)

private lemma directDGMorphism_comp_loc {K L M : ComplexCategory} (f : K ⟶ L) (g : L ⟶ M) :
    directDGMorphism (f ≫ g) = directDGMorphism f ≫ directDGMorphism g :=
  (directDGToComplexHomEquiv (directDGObject K) (directDGObject M)).injective (by
    change directDGToComplexFunctor.map (directDGMorphism (f ≫ g)) =
      directDGToComplexFunctor.map (directDGMorphism f ≫ directDGMorphism g)
    rw [directDGToComplexFunctor_map_directDGMorphism, Functor.map_comp,
      directDGToComplexFunctor_map_directDGMorphism,
      directDGToComplexFunctor_map_directDGMorphism])

private lemma directDG_eComp_eHomEquiv {X Y Z : DirectDGSimplicialCategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) (U : SimplexCategoryᵒᵖ) :
    (eComp SSet.{0} X Y Z).app U
      ((eHomEquiv SSet.{0} f).app U PUnit.unit,
       (eHomEquiv SSet.{0} g).app U PUnit.unit) =
      (eHomEquiv SSet.{0} (f ≫ g)).app U PUnit.unit := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (eHomEquiv_comp SSet.{0} f g) U) PUnit.unit
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h.symm

private lemma eq_directDGMorphism_map {X Y : DirectDGSimplicialCategory} (g : X ⟶ Y) :
    g = directDGMorphism (directDGToComplexFunctor.map g) :=
  (directDGToComplexHomEquiv X Y).injective
    (directDGToComplexFunctor_map_directDGMorphism (directDGToComplexFunctor.map g)).symm

private lemma enrichedFunctor_map_eId {C D : Type*} [EnrichedCategory SSet.{0} C]
    [EnrichedCategory SSet.{0} D] (F : EnrichedFunctor SSet.{0} C D) (X : C)
    (U : SimplexCategoryᵒᵖ) :
    (F.map X X).app U ((eId SSet.{0} X).app U PUnit.unit) =
      (eId SSet.{0} (F.obj X)).app U PUnit.unit := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id X) U) PUnit.unit
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h

private lemma directDGULift_eComp_eHomEquiv
    {X Y Z : DirectDGULiftSimplicialCategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((eHomEquiv SSet.{1} (f ≫ g)).app (op ⦋0⦌) PUnit.unit).down =
      (eComp (V := SSet.{0}) (C := DirectDGSimplicialCategory) X Y Z).app (op ⦋0⦌)
        (((eHomEquiv SSet.{1} f).app (op ⦋0⦌) PUnit.unit).down,
         ((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).down) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (eHomEquiv_comp SSet.{1} f g) (op ⦋0⦌)) PUnit.unit
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  exact congrArg ULift.down h

private lemma directDGULiftProd_eComp_eHomEquiv_fst
    {P Q R : DirectDGULiftProductSimplicialCategory} (f : P ⟶ Q) (g : Q ⟶ R) :
    (((eHomEquiv SSet.{1} (f ≫ g)).app (op ⦋0⦌) PUnit.unit).1).down =
      (eComp (V := SSet.{0}) (C := DirectDGSimplicialCategory) P.1 Q.1 R.1).app (op ⦋0⦌)
        ((((eHomEquiv SSet.{1} f).app (op ⦋0⦌) PUnit.unit).1).down,
         (((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).1).down) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (eHomEquiv_comp SSet.{1} f g) (op ⦋0⦌)) PUnit.unit
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  exact congrArg (fun p ↦ p.1.down) h

private lemma directDGULiftProd_eComp_eHomEquiv_snd
    {P Q R : DirectDGULiftProductSimplicialCategory} (f : P ⟶ Q) (g : Q ⟶ R) :
    (((eHomEquiv SSet.{1} (f ≫ g)).app (op ⦋0⦌) PUnit.unit).2).down =
      (eComp (V := SSet.{0}) (C := DirectDGSimplicialCategory) P.2 Q.2 R.2).app (op ⦋0⦌)
        ((((eHomEquiv SSet.{1} f).app (op ⦋0⦌) PUnit.unit).2).down,
         (((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).2).down) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (eHomEquiv_comp SSet.{1} f g) (op ⦋0⦌)) PUnit.unit
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  exact congrArg (fun p ↦ p.2.down) h

private lemma directDGMorphism_simplex_add {K L : ComplexCategory}
    (u v : K ⟶ L) (U : SimplexCategoryᵒᵖ) :
    (eHomEquiv SSet.{0} (directDGMorphism (u + v))).app U PUnit.unit =
      (eHomEquiv SSet.{0} (directDGMorphism u)).app U PUnit.unit +
        (eHomEquiv SSet.{0} (directDGMorphism v)).app U PUnit.unit := by
  have h0 : (eHomEquiv SSet.{0} (directDGMorphism (u + v))).app (op ⦋0⦌) PUnit.unit =
      (eHomEquiv SSet.{0} (directDGMorphism u)).app (op ⦋0⦌) PUnit.unit +
        (eHomEquiv SSet.{0} (directDGMorphism v)).app (op ⦋0⦌) PUnit.unit := by
    let e0 : (directDGObject K ⟶[SSet.{0}] directDGObject L) _⦋0⦌ ≃ (K ⟶ L) :=
      dgMappingDirectZModuleVerticesEquivBoundedMorphisms K L
    apply e0.injective
    have hadd : ∀ (a b : (directDGObject K ⟶[SSet.{0}] directDGObject L) _⦋0⦌),
        e0 (a + b) = e0 a + e0 b := fun a b ↦ by
      have h1 : ∀ z : (DoldKanMonoidal.zModuleDoldKanEquivalence.inverse.obj
          (dgMappingDirectZModuleChainComplex K L)) _⦋0⦌,
          e0 z = (boundedCochainComplex MetrizableLCA.{0}).fullyFaithfulι.preimage
            (dgMappingChainComplexZeroEquivHom K L
              ((zModuleAddCommGrpEquivalence.counitIso.app ((dgMappingChainComplex K L).X 0)).hom.hom
                (((HomologicalComplex.Hom.isoApp (dgMappingZModuleChainComplexIsoDirect K L) 0).inv).hom
                  (((zModuleDoldKanInverseZeroIso (dgMappingDirectZModuleChainComplex K L)).inv).hom z)))) :=
        fun _ ↦ rfl
      rw [h1 (a + b), h1 a, h1 b]
      apply (boundedCochainComplex MetrizableLCA.{0}).ι.map_injective
      simp only [Functor.map_add, map_add]
      rfl
    have hval : ∀ h : K ⟶ L,
        e0 ((eHomEquiv SSet.{0} (directDGMorphism h)).app (op ⦋0⦌) PUnit.unit) = h := fun h ↦
      directDGToComplexFunctor_map_directDGMorphism h
    rw [hadd, hval, hval, hval]
  have hnat : ∀ (h : K ⟶ L),
      (eHomEquiv SSet.{0} (directDGMorphism h)).app U PUnit.unit =
        (directDGObject K ⟶[SSet.{0}] directDGObject L).map
          ((Opposite.unop U).const ⦋0⦌ 0).op
          ((eHomEquiv SSet.{0} (directDGMorphism h)).app (op ⦋0⦌) PUnit.unit) := fun h ↦
    ConcreteCategory.congr_hom
      ((eHomEquiv SSet.{0} (directDGMorphism h)).naturality
        ((Opposite.unop U).const ⦋0⦌ 0).op) PUnit.unit
  rw [hnat (u + v), hnat u, hnat v, h0]
  exact map_add (((show DirectDGSimplicialModuleCategoryOp from directDGObject K) ⟶[DirectZSimp]
    (show DirectDGSimplicialModuleCategoryOp from directDGObject L)).map
      ((Opposite.unop U).const ⦋0⦌ 0).op).hom _ _

private lemma sset_fromUnit_ext {X : SSet.{1}} {f g : (𝟙_ SSet.{1}) ⟶ X}
    (h0 : f.app (op ⦋0⦌) PUnit.unit = g.app (op ⦋0⦌) PUnit.unit) : f = g := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  have hx : x = PUnit.unit := rfl
  subst hx
  have hf := ConcreteCategory.congr_hom (f.naturality ((Opposite.unop U).const ⦋0⦌ 0).op) PUnit.unit
  have hg := ConcreteCategory.congr_hom (g.naturality ((Opposite.unop U).const ⦋0⦌ 0).op) PUnit.unit
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hf hg
  exact hf.trans ((congrArg _ h0).trans hg.symm)

/-- Explicit product adjunction triangle lemmas for `directDGULiftBiprodEnrichedFunctor`. -/
private theorem directDGULift_biprod_prod_left_triangle (X : DirectDGULiftSimplicialCategory) :
    EnrichedMappingCylinder.targetMapHom directDGULiftDiagonalEnrichedFunctor
        (directDGULiftProdUnit.componentHom X) ≫
      directDGULiftProdCounit.componentHom (directDGULiftDiagonalEnrichedFunctor.obj X) =
    𝟙 (directDGULiftDiagonalEnrichedFunctor.obj X) := by
  let K : ComplexCategory := (show DirectDGSimplicialModuleCategory from X.unop).unop
  dsimp only [directDGULiftProdUnit, directDGULiftProdCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  apply (eHomEquiv SSet.{1}).injective
  refine Eq.trans ?_ (eHomEquiv_id SSet.{1} (directDGULiftDiagonalEnrichedFunctor.obj X)).symm
  apply sset_fromUnit_ext
  apply Prod.ext <;> apply ULift.ext
  · rw [directDGULiftProd_eComp_eHomEquiv_fst]
    erw [directDG_eComp_eHomEquiv]
    rw [← directDGMorphism_comp_loc]
    change (eHomEquiv SSet.{0} (directDGMorphism (biprod.lift (𝟙 K) (𝟙 K) ≫ biprod.fst))).app
      (op ⦋0⦌) PUnit.unit = (eId SSet.{0} (directDGObject K)).app (op ⦋0⦌) PUnit.unit
    rw [biprod.lift_fst, directDGMorphism_id_loc, eHomEquiv_id]
  · rw [directDGULiftProd_eComp_eHomEquiv_snd]
    erw [directDG_eComp_eHomEquiv]
    rw [← directDGMorphism_comp_loc]
    change (eHomEquiv SSet.{0} (directDGMorphism (biprod.lift (𝟙 K) (𝟙 K) ≫ biprod.snd))).app
      (op ⦋0⦌) PUnit.unit = (eId SSet.{0} (directDGObject K)).app (op ⦋0⦌) PUnit.unit
    rw [biprod.lift_snd, directDGMorphism_id_loc, eHomEquiv_id]

private lemma directDGBiprod_simplex_eq_map
    {K₁ L₁ K₂ L₂ : ComplexCategory} (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (U : SimplexCategoryᵒᵖ) :
    (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₁) (directDGObject (L₁ ⊞ L₂))).app U
      ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₁) (directDGObject L₁)).app U
        ((eHomEquiv SSet.{0} (directDGMorphism (biprod.fst : K₁ ⊞ K₂ ⟶ K₁))).app U PUnit.unit,
         (eHomEquiv SSet.{0} (directDGMorphism f₁)).app U PUnit.unit),
       (eHomEquiv SSet.{0} (directDGMorphism (biprod.inl : L₁ ⟶ L₁ ⊞ L₂))).app U PUnit.unit) +
    (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₂) (directDGObject (L₁ ⊞ L₂))).app U
      ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₂) (directDGObject L₂)).app U
        ((eHomEquiv SSet.{0} (directDGMorphism (biprod.snd : K₁ ⊞ K₂ ⟶ K₂))).app U PUnit.unit,
         (eHomEquiv SSet.{0} (directDGMorphism f₂)).app U PUnit.unit),
       (eHomEquiv SSet.{0} (directDGMorphism (biprod.inr : L₂ ⟶ L₁ ⊞ L₂))).app U PUnit.unit) =
    (eHomEquiv SSet.{0} (directDGMorphism (Limits.biprod.map f₁ f₂))).app U PUnit.unit := by
  rw [directDG_eComp_eHomEquiv, directDG_eComp_eHomEquiv,
    directDG_eComp_eHomEquiv, directDG_eComp_eHomEquiv,
    ← directDGMorphism_comp_loc, ← directDGMorphism_comp_loc,
    ← directDGMorphism_comp_loc, ← directDGMorphism_comp_loc,
    ← directDGMorphism_simplex_add]
  refine congrArg (fun h ↦ (eHomEquiv SSet.{0} (directDGMorphism h)).app U PUnit.unit) ?_
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp

set_option maxRecDepth 2000 in
private lemma directDGULiftBiprod_map_app_zero
    {P Q : DirectDGULiftProductSimplicialCategory}
    (f₁ : (show DirectDGSimplicialModuleCategory from P.1.unop).unop ⟶
      (show DirectDGSimplicialModuleCategory from Q.1.unop).unop)
    (f₂ : (show DirectDGSimplicialModuleCategory from P.2.unop).unop ⟶
      (show DirectDGSimplicialModuleCategory from Q.2.unop).unop)
    (g : P ⟶ Q)
    (hf₁ : ((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).1.down =
      (eHomEquiv SSet.{0} (directDGMorphism f₁)).app (op ⦋0⦌) PUnit.unit)
    (hf₂ : ((eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit).2.down =
      (eHomEquiv SSet.{0} (directDGMorphism f₂)).app (op ⦋0⦌) PUnit.unit) :
    ((eHomEquiv SSet.{1}
      (EnrichedMappingCylinder.targetMapHom directDGULiftBiprodEnrichedFunctor g)).app
      (op ⦋0⦌) PUnit.unit).down =
    (eHomEquiv SSet.{0} (directDGMorphism (biprod.map f₁ f₂))).app (op ⦋0⦌) PUnit.unit := by
  let K₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.1.unop).unop
  let K₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.2.unop).unop
  let L₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from Q.1.unop).unop
  let L₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from Q.2.unop).unop
  rw [EnrichedMappingCylinder.eHomEquiv_targetMapHom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  have hg : (eHomEquiv SSet.{1} g).app (op ⦋0⦌) PUnit.unit =
      (ULift.up ((eHomEquiv SSet.{0} (directDGMorphism f₁)).app (op ⦋0⦌) PUnit.unit),
       ULift.up ((eHomEquiv SSet.{0} (directDGMorphism f₂)).app (op ⦋0⦌) PUnit.unit)) :=
    Prod.ext (ULift.ext hf₁) (ULift.ext hf₂)
  rw [hg]
  have hstep : ∀ (a : (directDGObject K₁ ⟶[SSet.{0}] directDGObject L₁).obj (op ⦋0⦌))
      (b : (directDGObject K₂ ⟶[SSet.{0}] directDGObject L₂).obj (op ⦋0⦌)),
      ((directDGULiftBiprodEnrichedFunctor.map P Q).app (op ⦋0⦌) (ULift.up a, ULift.up b)).down =
      (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₁) (directDGObject (L₁ ⊞ L₂))).app
          (op ⦋0⦌)
        ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₁) (directDGObject L₁)).app
            (op ⦋0⦌)
          ((eHomEquiv SSet.{0} (directDGMorphism (biprod.fst : K₁ ⊞ K₂ ⟶ K₁))).app (op ⦋0⦌) PUnit.unit,
           a),
         (eHomEquiv SSet.{0} (directDGMorphism (biprod.inl : L₁ ⟶ L₁ ⊞ L₂))).app (op ⦋0⦌) PUnit.unit) +
      (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject L₂) (directDGObject (L₁ ⊞ L₂))).app
          (op ⦋0⦌)
        ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂)) (directDGObject K₂) (directDGObject L₂)).app
            (op ⦋0⦌)
          ((eHomEquiv SSet.{0} (directDGMorphism (biprod.snd : K₁ ⊞ K₂ ⟶ K₂))).app (op ⦋0⦌) PUnit.unit,
           b),
         (eHomEquiv SSet.{0} (directDGMorphism (biprod.inr : L₂ ⟶ L₁ ⊞ L₂))).app (op ⦋0⦌) PUnit.unit) :=
    fun _ _ ↦ rfl
  rw [hstep]
  exact directDGBiprod_simplex_eq_map f₁ f₂ (op ⦋0⦌)

private theorem directDGULift_biprod_prod_right_triangle
    (P : DirectDGULiftProductSimplicialCategory) :
    directDGULiftProdUnit.componentHom (directDGULiftBiprodEnrichedFunctor.obj P) ≫
      EnrichedMappingCylinder.targetMapHom directDGULiftBiprodEnrichedFunctor
        (directDGULiftProdCounit.componentHom P) =
    𝟙 (directDGULiftBiprodEnrichedFunctor.obj P) := by
  let K₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.1.unop).unop
  let K₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.2.unop).unop
  dsimp only [directDGULiftProdUnit, directDGULiftProdCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  apply (eHomEquiv SSet.{1}).injective
  refine Eq.trans ?_ (eHomEquiv_id SSet.{1} (directDGULiftBiprodEnrichedFunctor.obj P)).symm
  apply sset_fromUnit_ext
  apply ULift.ext
  rw [directDGULift_eComp_eHomEquiv]
  have hmap := directDGULiftBiprod_map_app_zero
    (P := directDGULiftDiagonalEnrichedFunctor.obj (directDGULiftBiprodEnrichedFunctor.obj P))
    (Q := P)
    (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) (biprod.snd : K₁ ⊞ K₂ ⟶ K₂)
    (directDGULiftProdCounit.componentHom P) (by
      dsimp only [directDGULiftProdCounit]
      rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom]
      rfl) (by
      dsimp only [directDGULiftProdCounit]
      rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom]
      rfl)
  dsimp only [directDGULiftProdCounit] at hmap
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom] at hmap
  erw [hmap, directDG_eComp_eHomEquiv]
  rw [← directDGMorphism_comp_loc]
  have hid : biprod.lift (𝟙 (K₁ ⊞ K₂)) (𝟙 (K₁ ⊞ K₂)) ≫
      biprod.map (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) = 𝟙 (K₁ ⊞ K₂) := by
    apply biprod.hom_ext <;> simp
  change (eHomEquiv SSet.{0} (directDGMorphism
    (biprod.lift (𝟙 (K₁ ⊞ K₂)) (𝟙 (K₁ ⊞ K₂)) ≫
      biprod.map (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) (biprod.snd : K₁ ⊞ K₂ ⟶ K₂)))).app (op ⦋0⦌) PUnit.unit =
    (eId SSet.{0} (directDGObject (K₁ ⊞ K₂))).app (op ⦋0⦌) PUnit.unit
  rw [hid, directDGMorphism_id_loc, eHomEquiv_id]

private theorem directDGULift_biprod_coprod_left_triangle
    (P : DirectDGULiftProductSimplicialCategory) :
    EnrichedMappingCylinder.targetMapHom directDGULiftBiprodEnrichedFunctor
        (directDGULiftCoprodUnit.componentHom P) ≫
      directDGULiftCoprodCounit.componentHom (directDGULiftBiprodEnrichedFunctor.obj P) =
    𝟙 (directDGULiftBiprodEnrichedFunctor.obj P) := by
  let K₁ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.1.unop).unop
  let K₂ : ComplexCategory := (show DirectDGSimplicialModuleCategory from P.2.unop).unop
  dsimp only [directDGULiftCoprodUnit, directDGULiftCoprodCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  apply (eHomEquiv SSet.{1}).injective
  refine Eq.trans ?_ (eHomEquiv_id SSet.{1} (directDGULiftBiprodEnrichedFunctor.obj P)).symm
  apply sset_fromUnit_ext
  apply ULift.ext
  rw [directDGULift_eComp_eHomEquiv]
  have hmap := directDGULiftBiprod_map_app_zero
    (P := P)
    (Q := directDGULiftDiagonalEnrichedFunctor.obj (directDGULiftBiprodEnrichedFunctor.obj P))
    (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) (biprod.inr : K₂ ⟶ K₁ ⊞ K₂)
    (directDGULiftCoprodUnit.componentHom P) (by
      dsimp only [directDGULiftCoprodUnit]
      rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom]
      rfl) (by
      dsimp only [directDGULiftCoprodUnit]
      rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom]
      rfl)
  dsimp only [directDGULiftCoprodUnit] at hmap
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom] at hmap
  erw [hmap, directDG_eComp_eHomEquiv]
  rw [← directDGMorphism_comp_loc]
  have hid : biprod.map (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) (biprod.inr : K₂ ⟶ K₁ ⊞ K₂) ≫
      biprod.desc (𝟙 (K₁ ⊞ K₂)) (𝟙 (K₁ ⊞ K₂)) = 𝟙 (K₁ ⊞ K₂) := by
    apply biprod.hom_ext' <;> simp
  change (eHomEquiv SSet.{0} (directDGMorphism
    (biprod.map (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) (biprod.inr : K₂ ⟶ K₁ ⊞ K₂) ≫
      biprod.desc (𝟙 (K₁ ⊞ K₂)) (𝟙 (K₁ ⊞ K₂))))).app (op ⦋0⦌) PUnit.unit =
    (eId SSet.{0} (directDGObject (K₁ ⊞ K₂))).app (op ⦋0⦌) PUnit.unit
  rw [hid, directDGMorphism_id_loc, eHomEquiv_id]

private theorem directDGULift_biprod_coprod_right_triangle (X : DirectDGULiftSimplicialCategory) :
    directDGULiftCoprodUnit.componentHom (directDGULiftDiagonalEnrichedFunctor.obj X) ≫
      EnrichedMappingCylinder.targetMapHom directDGULiftDiagonalEnrichedFunctor
        (directDGULiftCoprodCounit.componentHom X) =
    𝟙 (directDGULiftDiagonalEnrichedFunctor.obj X) := by
  let K : ComplexCategory := (show DirectDGSimplicialModuleCategory from X.unop).unop
  dsimp only [directDGULiftCoprodUnit, directDGULiftCoprodCounit]
  rw [SSetUnitGradedNatTrans.componentHom_ofComponentHom,
    SSetUnitGradedNatTrans.componentHom_ofComponentHom]
  apply (eHomEquiv SSet.{1}).injective
  refine Eq.trans ?_ (eHomEquiv_id SSet.{1} (directDGULiftDiagonalEnrichedFunctor.obj X)).symm
  apply sset_fromUnit_ext
  apply Prod.ext <;> apply ULift.ext
  · rw [directDGULiftProd_eComp_eHomEquiv_fst]
    erw [directDG_eComp_eHomEquiv]
    rw [← directDGMorphism_comp_loc]
    change (eHomEquiv SSet.{0} (directDGMorphism (biprod.inl ≫ biprod.desc (𝟙 K) (𝟙 K)))).app
      (op ⦋0⦌) PUnit.unit = (eId SSet.{0} (directDGObject K)).app (op ⦋0⦌) PUnit.unit
    rw [biprod.inl_desc, directDGMorphism_id_loc, eHomEquiv_id]
  · rw [directDGULiftProd_eComp_eHomEquiv_snd]
    erw [directDG_eComp_eHomEquiv]
    rw [← directDGMorphism_comp_loc]
    change (eHomEquiv SSet.{0} (directDGMorphism (biprod.inr ≫ biprod.desc (𝟙 K) (𝟙 K)))).app
      (op ⦋0⦌) PUnit.unit = (eId SSet.{0} (directDGObject K)).app (op ⦋0⦌) PUnit.unit
    rw [biprod.inr_desc, directDGMorphism_id_loc, eHomEquiv_id]

private theorem directDGCoherentNerveToLocalizedQCat_inverts_directDGEdge
    {X Y : DirectDGSimplicialCategory} (g : X ⟶ Y)
    (hg : GeneratedWeakEquivalence (directDGToComplexFunctor.map g)) :
    EdgeIsEquivalence
      (((CategoryTheory.nerve.edgeMk g).map
        directDGOrdinaryNerveToHomotopyCoherentNerve).map
        directDGCoherentNerveToLocalizedQCatMap.hom) := by
  let F : CategoryTheory.nerve DirectDGSimplicialCategory ⟶
      directDGEquivalenceForcingQCat.obj :=
    directDGOrdinaryNerveToHomotopyCoherentNerve ≫ directDGCoherentNerveToLocalizedQCatMap.hom
  let eX := directDGSimplicialCategoryOrdinaryEquivalence.unitIso.app X
  let eY := directDGSimplicialCategoryOrdinaryEquivalence.unitIso.app Y
  let g' := directDGSimplicialCategoryOrdinaryEquivalence.inverse.map
    (directDGToComplexFunctor.map g)
  have hfac : g = (eX.hom ≫ g') ≫ eY.inv := by
    have hnat : g ≫ eY.hom = eX.hom ≫ g' :=
      directDGSimplicialCategoryOrdinaryEquivalence.unitIso.hom.naturality g
    dsimp only [Functor.id_obj] at eX eY hnat ⊢
    rw [← hnat, Category.assoc, eY.hom_inv_id, Category.comp_id]
  obtain ⟨s₁⟩ := (CategoryTheory.nerve.nonempty_compStruct_iff eX.hom g' (eX.hom ≫ g')).2 rfl
  obtain ⟨s₂⟩ := (CategoryTheory.nerve.nonempty_compStruct_iff (eX.hom ≫ g') eY.inv g).2 hfac.symm
  have heX : EdgeIsEquivalence ((CategoryTheory.nerve.edgeMk eX.hom).map F) :=
    EdgeIsEquivalence.map (edgeIsEquivalence_nerve_of_isIso eX.hom) F
  have heY : EdgeIsEquivalence ((CategoryTheory.nerve.edgeMk eY.inv).map F) :=
    EdgeIsEquivalence.map (edgeIsEquivalence_nerve_of_isIso eY.inv) F
  have hg' : EdgeIsEquivalence ((CategoryTheory.nerve.edgeMk g').map F) :=
    edgeIsEquivalence_of_edge_eq _ _ (by
      change directDGCoherentNerveToLocalizedQCat.app (op ⦋1⦌)
          (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)
            (CategoryTheory.nerve.edgeMk g').edge) =
        directDGCoherentNerveToLocalizedQCat.app (op ⦋1⦌)
          (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌)
            ((CategoryTheory.nerveMap directDGSimplicialCategoryOrdinaryEquivalence.inverse).app
              (op ⦋1⦌) (CategoryTheory.nerve.edgeMk (directDGToComplexFunctor.map g)).edge))
      congr 2
      refine CategoryTheory.ComposableArrows.ext₁ (C := DirectDGSimplicialCategory) rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      (directDGCoherentNerveToLocalizedQCat_invertsMarkedEdges _
        (Or.inr ⟨_, _, directDGToComplexFunctor.map g, hg, rfl⟩))
  have h1 : EdgeIsEquivalence ((CategoryTheory.nerve.edgeMk (eX.hom ≫ g')).map F) :=
    EdgeIsEquivalence.comp (s₁.map F) heX hg'
  exact EdgeIsEquivalence.comp (s₂.map F) h1 heY

private theorem enrichedFunctor_map_comp_id_eId
    {C D : Type*} [EnrichedCategory SSet.{0} C] [EnrichedCategory SSet.{0} D]
    (F : EnrichedFunctor SSet.{0} C D) (x : C) (U : SimplexCategoryᵒᵖ) :
    ((F.map x x ≫ 𝟙 _).app U) ((eId SSet.{0} x).app U PUnit.unit) =
      (eId SSet.{0} (F.obj x)).app U PUnit.unit :=
  enrichedFunctor_map_eId F x U

private theorem generatedWeakEquivalence_of_iso {K L : ComplexCategory} (e : K ≅ L) :
    GeneratedWeakEquivalence e.hom := by
  apply correctedWeakEquivalence_le_generated
  exact MorphismProperty.of_isIso CorrectedWeakEquivalence e.hom

set_option maxRecDepth 2000 in
/-- Explicit action of `directDGQCatBiprodMap` on `(id x, edge f)`: equals `edge (biprod.map (𝟙 K₁) f)`. -/
private theorem directDGQCatBiprodMap_on_id_edge
    (x : directDGHomotopyCoherentNerve _⦋0⦌)
    {K₂ L₂ : ComplexCategory} (f : K₂ ⟶ L₂) :
    let K₁ : ComplexCategory :=
      (show DirectDGSimplicialModuleCategory from
        (x.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).unop).unop
    let g₂ := directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f
    let K₂' : ComplexCategory := directDGToComplexFunctor.obj
      (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj K₂)
    let L₂' : ComplexCategory := directDGToComplexFunctor.obj
      (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj L₂)
    let f' : K₂' ⟶ L₂' := directDGToComplexFunctor.map g₂
    directDGQCatBiprodMap.hom.app (op ⦋1⦌)
        (directDGHomotopyCoherentNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
         ((CategoryTheory.nerve.edgeMk f).map
           metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge) =
      ((CategoryTheory.nerve.edgeMk (directDGMorphism (Limits.biprod.map (𝟙 K₁) f'))).map
        directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
  intro K₁ g₂ K₂' L₂' f'
  refine EnrichedFunctor.ext SSet.{0} (fun i ↦ ?_) ?_
  · rcases i with ⟨⟨i⟩⟩
    fin_cases i <;> dsimp only <;> rfl
  · intro i j
    rcases i with ⟨⟨i⟩⟩
    rcases j with ⟨⟨j⟩⟩
    ext U p
    have hid_x : ∀ (q : ((OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1) ⟶[SSet.{0}]
        OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).obj U),
        (x.map _ _).app U q = (eId SSet.{0} (directDGObject K₁)).app U PUnit.unit := by
      intro q
      rw [thickening_hom_eq_eId _ U q]
      exact enrichedFunctor_map_eId x (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1)) U
    fin_cases i <;> fin_cases j
    · -- (0, 0): both sides are `eId (K₁ ⊞ K₂)`
      dsimp only [eqToHom_refl]
      rw [thickening_hom_eq_eId (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 2)) U p]
      refine (enrichedFunctor_map_comp_id_eId _ _ U).trans ?_
      symm
      exact enrichedFunctor_map_eId _ _ U
    · -- (0, 1): `(fst ≫ 𝟙 K₁ ≫ inl) + (snd ≫ f ≫ inr) = biprod.map (𝟙 K₁) f`
      dsimp only
      have hg2 : g₂ = directDGMorphism f' := eq_directDGMorphism_map g₂
      have hcalc : ∀ (q : ((OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1) ⟶[SSet.{0}]
          OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).obj U),
        (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂')) (directDGObject K₁)
            (directDGObject (K₁ ⊞ L₂'))).app U
          ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂')) (directDGObject K₁)
              (directDGObject K₁)).app U
            ((eHomEquiv SSet.{0} (directDGMorphism
              (biprod.fst : K₁ ⊞ K₂' ⟶ K₁))).app U PUnit.unit,
             (x.map _ _).app U q),
           (eHomEquiv SSet.{0} (directDGMorphism
            (biprod.inl : K₁ ⟶ K₁ ⊞ L₂'))).app U PUnit.unit) +
        (eComp SSet.{0} (directDGObject (K₁ ⊞ K₂')) (directDGObject L₂')
            (directDGObject (K₁ ⊞ L₂'))).app U
          ((eComp SSet.{0} (directDGObject (K₁ ⊞ K₂')) (directDGObject K₂')
              (directDGObject L₂')).app U
            ((eHomEquiv SSet.{0} (directDGMorphism
              (biprod.snd : K₁ ⊞ K₂' ⟶ K₂'))).app U PUnit.unit,
             (eHomEquiv SSet.{0} g₂).app U PUnit.unit),
           (eHomEquiv SSet.{0} (directDGMorphism
            (biprod.inr : L₂' ⟶ K₁ ⊞ L₂'))).app U PUnit.unit) =
        (eHomEquiv SSet.{0} (directDGMorphism (Limits.biprod.map (𝟙 K₁) f'))).app U PUnit.unit := by
        intro q
        rw [hid_x q, hg2, ← eHomEquiv_id SSet.{0} (directDGObject K₁),
          ← directDGMorphism_id_loc K₁]
        exact directDGBiprod_simplex_eq_map (𝟙 K₁) f' U
      exact hcalc _
    · -- (1, 0): empty hom-set in `SimplicialThickening 1`
      exfalso
      have hle : (1 : Fin 2) ≤ (0 : Fin 2) := (p.obj 0).left_le _ (p.obj 0).right
      exact absurd hle (by decide)
    · -- (1, 1): both sides are `eId (K₁ ⊞ L₂)`
      dsimp only [eqToHom_refl]
      rw [thickening_hom_eq_eId (OrdinaryToSimplicialNerve.thickeningVertex (1 : Fin 2)) U p]
      refine (enrichedFunctor_map_comp_id_eId _ _ U).trans ?_
      symm
      exact enrichedFunctor_map_eId _ _ U

set_option maxRecDepth 2000 in
/-- Explicit action of `directDGQCatBiprodMap` on `(edge f, id y)`: equals `edge (biprod.map f (𝟙 K₂))`. -/
private theorem directDGQCatBiprodMap_on_edge_id
    {K₁ L₁ : ComplexCategory} (f : K₁ ⟶ L₁)
    (y : directDGHomotopyCoherentNerve _⦋0⦌) :
    let K₂ : ComplexCategory :=
      (show DirectDGSimplicialModuleCategory from
        (y.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).unop).unop
    let g₁ := directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f
    let K₁' : ComplexCategory := directDGToComplexFunctor.obj
      (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj K₁)
    let L₁' : ComplexCategory := directDGToComplexFunctor.obj
      (directDGSimplicialCategoryOrdinaryEquivalence.inverse.obj L₁)
    let f' : K₁' ⟶ L₁' := directDGToComplexFunctor.map g₁
    directDGQCatBiprodMap.hom.app (op ⦋1⦌)
        (((CategoryTheory.nerve.edgeMk f).map
           metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge,
         directDGHomotopyCoherentNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) =
      ((CategoryTheory.nerve.edgeMk (directDGMorphism (Limits.biprod.map f' (𝟙 K₂)))).map
        directDGOrdinaryNerveToHomotopyCoherentNerve).edge := by
  intro K₂ g₁ K₁' L₁' f'
  refine EnrichedFunctor.ext SSet.{0} (fun i ↦ ?_) ?_
  · rcases i with ⟨⟨i⟩⟩
    fin_cases i <;> dsimp only <;> rfl
  · intro i j
    rcases i with ⟨⟨i⟩⟩
    rcases j with ⟨⟨j⟩⟩
    ext U p
    have hid_y : ∀ (q : ((OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1) ⟶[SSet.{0}]
        OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).obj U),
        (y.map _ _).app U q = (eId SSet.{0} (directDGObject K₂)).app U PUnit.unit := by
      intro q
      rw [thickening_hom_eq_eId _ U q]
      exact enrichedFunctor_map_eId y (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1)) U
    fin_cases i <;> fin_cases j
    · dsimp only [eqToHom_refl]
      rw [thickening_hom_eq_eId (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 2)) U p]
      refine (enrichedFunctor_map_comp_id_eId _ _ U).trans ?_
      symm
      exact enrichedFunctor_map_eId _ _ U
    · dsimp only
      have hg1 : g₁ = directDGMorphism f' := eq_directDGMorphism_map g₁
      have hcalc : ∀ (q : ((OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1) ⟶[SSet.{0}]
          OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).obj U),
        (eComp SSet.{0} (directDGObject (K₁' ⊞ K₂)) (directDGObject L₁')
            (directDGObject (L₁' ⊞ K₂))).app U
          ((eComp SSet.{0} (directDGObject (K₁' ⊞ K₂)) (directDGObject K₁')
              (directDGObject L₁')).app U
            ((eHomEquiv SSet.{0} (directDGMorphism
              (biprod.fst : K₁' ⊞ K₂ ⟶ K₁'))).app U PUnit.unit,
             (eHomEquiv SSet.{0} g₁).app U PUnit.unit),
           (eHomEquiv SSet.{0} (directDGMorphism
            (biprod.inl : L₁' ⟶ L₁' ⊞ K₂))).app U PUnit.unit) +
        (eComp SSet.{0} (directDGObject (K₁' ⊞ K₂)) (directDGObject K₂)
            (directDGObject (L₁' ⊞ K₂))).app U
          ((eComp SSet.{0} (directDGObject (K₁' ⊞ K₂)) (directDGObject K₂)
              (directDGObject K₂)).app U
            ((eHomEquiv SSet.{0} (directDGMorphism
              (biprod.snd : K₁' ⊞ K₂ ⟶ K₂))).app U PUnit.unit,
             (y.map _ _).app U q),
           (eHomEquiv SSet.{0} (directDGMorphism
            (biprod.inr : K₂ ⟶ L₁' ⊞ K₂))).app U PUnit.unit) =
        (eHomEquiv SSet.{0} (directDGMorphism (Limits.biprod.map f' (𝟙 K₂)))).app U PUnit.unit := by
        intro q
        rw [hid_y q, hg1, ← eHomEquiv_id SSet.{0} (directDGObject K₂),
          ← directDGMorphism_id_loc K₂]
        exact directDGBiprod_simplex_eq_map f' (𝟙 K₂) U
      exact hcalc _
    · exfalso
      have hle : (1 : Fin 2) ≤ (0 : Fin 2) := (p.obj 0).left_le _ (p.obj 0).right
      exact absurd hle (by decide)
    · dsimp only [eqToHom_refl]
      rw [thickening_hom_eq_eId (OrdinaryToSimplicialNerve.thickeningVertex (1 : Fin 2)) U p]
      refine (enrichedFunctor_map_comp_id_eId _ _ U).trans ?_
      symm
      exact enrichedFunctor_map_eId _ _ U

/-- The localized biproduct map `directDGQCatBiprodMap ≫ ell` descends to
`directDGEquivalenceForcingQCat ⊗ directDGEquivalenceForcingQCat ⟶ directDGEquivalenceForcingQCat`. -/
theorem directDGEquivalenceForcing_biprod_descend :
    ∃ biprodL : qcatTensor directDGEquivalenceForcingQCat directDGEquivalenceForcingQCat ⟶
        directDGEquivalenceForcingQCat,
      Nonempty
        (letI : Category (qcatTensor directDGHomotopyCoherentNerveQCat
            directDGHomotopyCoherentNerveQCat ⟶ directDGEquivalenceForcingQCat) :=
          SSet.QCat.bicategory.homCategory _ _
         qcatTensorMap directDGCoherentNerveToLocalizedQCatMap
             directDGCoherentNerveToLocalizedQCatMap ≫ biprodL ≅
           directDGQCatBiprodMap ≫ directDGCoherentNerveToLocalizedQCatMap) := by
  let ell := directDGCoherentNerveToLocalizedQCatMap
  have hloc := directDGEquivalenceForcingMappingLocalizationProperty_direct
  have hRight : InvertsMarkedEdges directDGCoherentNerveEdgeMarking
      (qcatCurry (directDGQCatBiprodMap ≫ ell)).hom := by
    change InvertsMarkedEdges directDGCoherentNerveEdgeMarking
      (MonoidalClosed.curry (directDGQCatBiprodMap ≫ ell).hom)
    refine invertsMarkedEdges_qcatCurry_of_pointwise (h := directDGQCatBiprodMap ≫ ell) ?_
    intro x u hu
    rcases hu with ⟨y, rfl⟩ | ⟨K₂, L₂, f, hf, rfl⟩
    · -- Both coordinates are degenerate -> degenerate edge -> equivalence
      let p₀ : (qcatTensor directDGHomotopyCoherentNerveQCat
          directDGHomotopyCoherentNerveQCat).obj _⦋0⦌ := (x, y)
      have hdeg : (directDGQCatBiprodMap ≫ ell).hom.app (op ⦋1⦌)
          (directDGHomotopyCoherentNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
           (SSet.Edge.id y).edge) =
        (SSet.Edge.id ((directDGQCatBiprodMap ≫ ell).hom.app (op ⦋0⦌) p₀)).edge := by
        have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext k; fin_cases k <;> rfl
        rw [hσ]
        have hnat := ConcreteCategory.congr_hom
          ((directDGQCatBiprodMap ≫ ell).hom.naturality (SimplexCategory.σ (0 : Fin 1)).op) p₀
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        exact hnat
      exact edgeIsEquivalence_of_edge_eq _ _ hdeg
        (edgeIsEquivalence_id ((directDGQCatBiprodMap ≫ ell).hom.app (op ⦋0⦌) p₀))
    · have hact := directDGQCatBiprodMap_on_id_edge x f
      let K₁ : ComplexCategory :=
        (show DirectDGSimplicialModuleCategory from
          (x.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).unop).unop
      let g₂ := directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f
      let f' := directDGToComplexFunctor.map g₂
      have hf' : GeneratedWeakEquivalence f' := by
        have hfac : f' = (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app K₂).hom ≫
            f ≫ (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app L₂).inv := by
          have hnat := directDGSimplicialCategoryOrdinaryEquivalence.counitIso.hom.naturality f
          dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
          rw [← Category.assoc]
          exact (Iso.eq_comp_inv _).2 hnat
        rw [hfac]
        exact GeneratedWeakEquivalence.comp_mem _ _
          (generatedWeakEquivalence_of_iso _)
          (GeneratedWeakEquivalence.comp_mem _ _ hf
            (generatedWeakEquivalence_of_iso
              (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app L₂).symm))
      have hinv := directDGCoherentNerveToLocalizedQCat_inverts_directDGEdge
        (directDGMorphism (Limits.biprod.map (𝟙 K₁) f'))
        (by rw [directDGToComplexFunctor_map_directDGMorphism]
            exact generatedWeakEquivalence_biprodMap_right K₁ hf')
      refine edgeIsEquivalence_of_edge_eq _ _ ?_ hinv
      exact congrArg (ell.hom.app (op ⦋1⦌)) hact
  have hLeft : InvertsMarkedEdges directDGCoherentNerveEdgeMarking
      (qcatCurry ((qcatTensorSymmIso _ _).hom ≫ (directDGQCatBiprodMap ≫ ell))).hom := by
    change InvertsMarkedEdges directDGCoherentNerveEdgeMarking
      (MonoidalClosed.curry ((qcatTensorSymmIso _ _).hom ≫ (directDGQCatBiprodMap ≫ ell)).hom)
    refine invertsMarkedEdges_qcatCurry_of_pointwise
      (h := (qcatTensorSymmIso _ _).hom ≫ (directDGQCatBiprodMap ≫ ell)) ?_
    intro y u hu
    rcases hu with ⟨x, rfl⟩ | ⟨K₁, L₁, f, hf, rfl⟩
    · let p₀ : (qcatTensor directDGHomotopyCoherentNerveQCat
          directDGHomotopyCoherentNerveQCat).obj _⦋0⦌ := (y, x)
      have hdeg : ((qcatTensorSymmIso _ _).hom ≫ (directDGQCatBiprodMap ≫ ell)).hom.app (op ⦋1⦌)
          (directDGHomotopyCoherentNerve.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y,
           (SSet.Edge.id x).edge) =
        (SSet.Edge.id (((qcatTensorSymmIso _ _).hom ≫
          (directDGQCatBiprodMap ≫ ell)).hom.app (op ⦋0⦌) p₀)).edge := by
        have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext k; fin_cases k <;> rfl
        rw [hσ]
        have hnat := ConcreteCategory.congr_hom
          (((qcatTensorSymmIso _ _).hom ≫ (directDGQCatBiprodMap ≫ ell)).hom.naturality
            (SimplexCategory.σ (0 : Fin 1)).op) p₀
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        exact hnat
      exact edgeIsEquivalence_of_edge_eq _ _ hdeg
        (edgeIsEquivalence_id (((qcatTensorSymmIso _ _).hom ≫
          (directDGQCatBiprodMap ≫ ell)).hom.app (op ⦋0⦌) p₀))
    · have hact := directDGQCatBiprodMap_on_edge_id f y
      let K₂ : ComplexCategory :=
        (show DirectDGSimplicialModuleCategory from
          (y.obj (OrdinaryToSimplicialNerve.thickeningVertex (0 : Fin 1))).unop).unop
      let g₁ := directDGSimplicialCategoryOrdinaryEquivalence.inverse.map f
      let f' := directDGToComplexFunctor.map g₁
      have hf' : GeneratedWeakEquivalence f' := by
        have hfac : f' = (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app K₁).hom ≫
            f ≫ (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app L₁).inv := by
          have hnat := directDGSimplicialCategoryOrdinaryEquivalence.counitIso.hom.naturality f
          dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
          rw [← Category.assoc]
          exact (Iso.eq_comp_inv _).2 hnat
        rw [hfac]
        exact GeneratedWeakEquivalence.comp_mem _ _
          (generatedWeakEquivalence_of_iso _)
          (GeneratedWeakEquivalence.comp_mem _ _ hf
            (generatedWeakEquivalence_of_iso
              (directDGSimplicialCategoryOrdinaryEquivalence.counitIso.app L₁).symm))
      have hinv := directDGCoherentNerveToLocalizedQCat_inverts_directDGEdge
        (directDGMorphism (Limits.biprod.map f' (𝟙 K₂)))
        (by rw [directDGToComplexFunctor_map_directDGMorphism]
            exact generatedWeakEquivalence_biprodMap_left K₂ hf')
      refine edgeIsEquivalence_of_edge_eq _ _ ?_ hinv
      exact congrArg (ell.hom.app (op ⦋1⦌)) hact
  exact qcatTensor_mappingLocalization_descend hloc hloc (directDGQCatBiprodMap ≫ ell) hRight hLeft

/-- **`directDGEquivalenceForcingQCat` unconditionally has infinity-categorical binary products**. -/
theorem directDGEquivalenceForcing_hasBinaryProducts :
    HasLimitsOfShape BinaryDiscreteShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGEquivalenceForcingQCat) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell : A ⟶ L := directDGCoherentNerveToLocalizedQCatMap
  have hloc := directDGEquivalenceForcingMappingLocalizationProperty_direct
  obtain ⟨biprodL, ⟨eBiprod⟩⟩ := directDGEquivalenceForcing_biprod_descend
  let ellBin : functorQCat BinaryDiscreteShape.{1} A
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ⟶
    functorQCat BinaryDiscreteShape.{1} L
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} L) :=
    ObjectProperty.homMk ((ihom BinaryDiscreteShape.{1}).map ell.hom)
  have hEllBinEq :
      ellBin = (functorQCatBinaryDiscreteIso A).hom ≫
        qcatTensorMap ell ell ≫
        (functorQCatBinaryDiscreteIso L).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact functorQCatBinaryDiscreteIso_natural ell
  have hEllFF : IsWhiskerLeftFullyFaithful ell :=
    mappingLocalization_isWhiskerLeftFullyFaithful hloc
  have hEllBinFF : IsWhiskerLeftFullyFaithful ellBin := by
    rw [hEllBinEq]
    exact isWhiskerLeftFullyFaithful_comp
      (isWhiskerLeftFullyFaithful_of_isBicategoricalEquivalence
        ⟨bicategoricalEquivalenceOfIso (functorQCatBinaryDiscreteIso A), rfl⟩)
      (isWhiskerLeftFullyFaithful_comp
        (qcatTensor_isWhiskerLeftFullyFaithful hloc hloc)
        (isWhiskerLeftFullyFaithful_of_isBicategoricalEquivalence
          ⟨bicategoricalEquivalenceOfIso (functorQCatBinaryDiscreteIso L).symm, rfl⟩))
  -- Explicit adjunction `constantDiagram BinaryDiscreteShape A ⊣ (functorQCatBinaryDiscreteIso A).hom ≫ directDGQCatBiprodMap`
  let adjULift := coherentNerveAdjunction
    directDGULiftHomotopyCoherentNerve_quasicategory
    directDGULiftProductHomotopyCoherentNerve_quasicategory
    directDGULiftDiagonalEnrichedFunctor
    directDGULiftBiprodEnrichedFunctor
    directDGULiftProdUnit
    directDGULiftProdCounit
    directDGULift_biprod_prod_left_triangle
    directDGULift_biprod_prod_right_triangle
  let isoProd : directDGULiftProductQCat ≅ qcatTensor A A :=
    { hom := ObjectProperty.homMk (X := directDGULiftProductQCat)
        (Y := qcatTensor directDGULiftQCat directDGULiftQCat)
        (simplicialNerveProductIso DirectDGULiftSimplicialCategory
          DirectDGULiftSimplicialCategory).inv ≫
        qcatTensorMap directDGHomotopyCoherentNerveQCatIsoULift.inv
          directDGHomotopyCoherentNerveQCatIsoULift.inv
      inv := qcatTensorMap directDGHomotopyCoherentNerveQCatIsoULift.hom
          directDGHomotopyCoherentNerveQCatIsoULift.hom ≫
        ObjectProperty.homMk (X := qcatTensor directDGULiftQCat directDGULiftQCat)
          (Y := directDGULiftProductQCat)
          (simplicialNerveProductIso DirectDGULiftSimplicialCategory
            DirectDGULiftSimplicialCategory).hom
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change ((simplicialNerveProductIso _ _).inv ≫
          (directDGHomotopyCoherentNerveIsoULift.inv ⊗ₘ directDGHomotopyCoherentNerveIsoULift.inv)) ≫
          ((directDGHomotopyCoherentNerveIsoULift.hom ⊗ₘ directDGHomotopyCoherentNerveIsoULift.hom) ≫
            (simplicialNerveProductIso _ _).hom) = 𝟙 _
        rw [Category.assoc, ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom,
          directDGHomotopyCoherentNerveIsoULift.inv_hom_id]
        dsimp only [directDGULiftHomotopyCoherentNerve]
        rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change ((directDGHomotopyCoherentNerveIsoULift.hom ⊗ₘ directDGHomotopyCoherentNerveIsoULift.hom) ≫
          (simplicialNerveProductIso _ _).hom) ≫
          ((simplicialNerveProductIso _ _).inv ≫
            (directDGHomotopyCoherentNerveIsoULift.inv ⊗ₘ directDGHomotopyCoherentNerveIsoULift.inv)) = 𝟙 _
        rw [Category.assoc, ← Category.assoc (simplicialNerveProductIso _ _).hom,
          Iso.hom_inv_id, Category.id_comp, MonoidalCategory.tensorHom_comp_tensorHom,
          directDGHomotopyCoherentNerveIsoULift.hom_inv_id, MonoidalCategory.id_tensorHom_id] }
  let adjBinA :=
    ((bicategoricalEquivalenceAdjunction
      (bicategoricalEquivalenceOfIso directDGHomotopyCoherentNerveQCatIsoULift)).comp
      (adjULift.comp (bicategoricalEquivalenceAdjunction
        (bicategoricalEquivalenceOfIso (isoProd ≪≫ (functorQCatBinaryDiscreteIso A).symm)))))
  have hF_eq :
      directDGHomotopyCoherentNerveQCatIsoULift.hom ≫
        EnrichedMappingCylinder.coherentNerveQCatMap
          directDGULiftHomotopyCoherentNerve_quasicategory
          directDGULiftProductHomotopyCoherentNerve_quasicategory
          directDGULiftDiagonalEnrichedFunctor ≫
        (isoProd ≪≫ (functorQCatBinaryDiscreteIso A).symm).hom =
      constantDiagram BinaryDiscreteShape.{1} A
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) := by
    simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
    rw [Iso.comp_inv_eq]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply CartesianMonoidalCategory.hom_ext
    · ext U σ
      have hrhs : (constantDiagram BinaryDiscreteShape.{1} A
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ≫
          (functorQCatBinaryDiscreteIso A).hom).hom ≫
          CartesianMonoidalCategory.fst A.obj A.obj = 𝟙 A.obj := by
        change (curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj)) ≫
            (MonoidalClosed.pre (coprod.inl : 𝟙_ SSet.{1} ⟶ BinaryDiscreteShape.{1})).app A.obj ≫
            (MonoidalClosed.unitIsoSelf (C := SSet.{1}) (X := A.obj)).hom = 𝟙 A.obj
        rw [← Category.assoc, ← Iso.eq_comp_inv]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Category.id_comp]
        change (coprod.inl ▷ A.obj) ≫ CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj =
          MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ A.obj).hom)
        rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerRight_snd]
        ext _ _; rfl
      rw [hrhs]
      change (directDGHomotopyCoherentNerveIsoULift.inv.app U
        (EnrichedFunctor.comp SSet.{1}
          (EnrichedFunctor.comp SSet.{1} (directDGHomotopyCoherentNerveIsoULift.hom.app U σ)
            directDGULiftDiagonalEnrichedFunctor)
          (SimplicialEnrichedProduct.fst _ _))) = σ
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app directDGHomotopyCoherentNerveIsoULift.hom_inv_id U) σ
    · ext U σ
      have hrhs : (constantDiagram BinaryDiscreteShape.{1} A
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ≫
          (functorQCatBinaryDiscreteIso A).hom).hom ≫
          CartesianMonoidalCategory.snd A.obj A.obj = 𝟙 A.obj := by
        change (curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj)) ≫
            (MonoidalClosed.pre (coprod.inr : 𝟙_ SSet.{1} ⟶ BinaryDiscreteShape.{1})).app A.obj ≫
            (MonoidalClosed.unitIsoSelf (C := SSet.{1}) (X := A.obj)).hom = 𝟙 A.obj
        rw [← Category.assoc, ← Iso.eq_comp_inv]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Category.id_comp]
        change (coprod.inr ▷ A.obj) ≫ CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj =
          MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ A.obj).hom)
        rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerRight_snd]
        ext _ _; rfl
      rw [hrhs]
      change (directDGHomotopyCoherentNerveIsoULift.inv.app U
        (EnrichedFunctor.comp SSet.{1}
          (EnrichedFunctor.comp SSet.{1} (directDGHomotopyCoherentNerveIsoULift.hom.app U σ)
            directDGULiftDiagonalEnrichedFunctor)
          (SimplicialEnrichedProduct.snd _ _))) = σ
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app directDGHomotopyCoherentNerveIsoULift.hom_inv_id U) σ
  have hG_eq :
      (isoProd ≪≫ (functorQCatBinaryDiscreteIso A).symm).inv ≫
        EnrichedMappingCylinder.coherentNerveQCatMap
          directDGULiftProductHomotopyCoherentNerve_quasicategory
          directDGULiftHomotopyCoherentNerve_quasicategory
          directDGULiftBiprodEnrichedFunctor ≫
        directDGHomotopyCoherentNerveQCatIsoULift.inv =
      (functorQCatBinaryDiscreteIso A).hom ≫ directDGQCatBiprodMap := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    simp [isoProd, directDGQCatBiprodMap, Category.assoc]
  let adjA : Bicategory.Adjunction
      (constantDiagram BinaryDiscreteShape.{1} A
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A))
      ((functorQCatBinaryDiscreteIso A).hom ≫ directDGQCatBiprodMap) :=
    (adjBinA.ofIsoLeft (eqToIso hF_eq.symm)).ofIsoRight (eqToIso hG_eq.symm)
  have hConstNat :
      ell ≫ constantDiagram BinaryDiscreteShape.{1} L
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} L) =
        constantDiagram BinaryDiscreteShape.{1} A
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ≫ ellBin := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    change (BinaryDiscreteShape.{1} ◁ ell.hom) ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _)) =
      MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _) ≫
        (ihom BinaryDiscreteShape.{1}).map ell.hom)
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
  let : Category (functorQCat BinaryDiscreteShape.{1} A
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ⟶ L) :=
    SSet.QCat.bicategory.homCategory _ _
  have hDescEq :
      ellBin ≫ ((functorQCatBinaryDiscreteIso L).hom ≫ biprodL) =
        (functorQCatBinaryDiscreteIso A).hom ≫ (qcatTensorMap ell ell ≫ biprodL) := by
    rw [hEllBinEq]
    simp [Category.assoc]
  let eG : ellBin ≫ ((functorQCatBinaryDiscreteIso L).hom ≫ biprodL) ≅
      ((functorQCatBinaryDiscreteIso A).hom ≫ directDGQCatBiprodMap) ≫ ell :=
    eqToIso hDescEq ≪≫
      ((functorQCatBinaryDiscreteIso A).hom ◁ᵢ eBiprod) ≪≫
      (α_ (functorQCatBinaryDiscreteIso A).hom directDGQCatBiprodMap ell).symm
  exact Bicategory.IsLeftAdjoint.mk
    (adjunction_descent_of_isWhiskerLeftFullyFaithful
      hEllFF hEllBinFF adjA (eqToIso hConstNat) eG)

/-- **`directDGEquivalenceForcingQCat` unconditionally has infinity-categorical binary coproducts**. -/
theorem directDGEquivalenceForcing_hasBinaryCoproducts :
    HasColimitsOfShape BinaryDiscreteShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} directDGEquivalenceForcingQCat) := by
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell : A ⟶ L := directDGCoherentNerveToLocalizedQCatMap
  have hloc := directDGEquivalenceForcingMappingLocalizationProperty_direct
  obtain ⟨biprodL, ⟨eBiprod⟩⟩ := directDGEquivalenceForcing_biprod_descend
  let ellBin : functorQCat BinaryDiscreteShape.{1} A
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ⟶
    functorQCat BinaryDiscreteShape.{1} L
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} L) :=
    ObjectProperty.homMk ((ihom BinaryDiscreteShape.{1}).map ell.hom)
  have hEllBinEq :
      ellBin = (functorQCatBinaryDiscreteIso A).hom ≫
        qcatTensorMap ell ell ≫
        (functorQCatBinaryDiscreteIso L).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact functorQCatBinaryDiscreteIso_natural ell
  have hEllFF : IsWhiskerLeftFullyFaithful ell :=
    mappingLocalization_isWhiskerLeftFullyFaithful hloc
  have hEllBinFF : IsWhiskerLeftFullyFaithful ellBin := by
    rw [hEllBinEq]
    exact isWhiskerLeftFullyFaithful_comp
      (isWhiskerLeftFullyFaithful_of_isBicategoricalEquivalence
        ⟨bicategoricalEquivalenceOfIso (functorQCatBinaryDiscreteIso A), rfl⟩)
      (isWhiskerLeftFullyFaithful_comp
        (qcatTensor_isWhiskerLeftFullyFaithful hloc hloc)
        (isWhiskerLeftFullyFaithful_of_isBicategoricalEquivalence
          ⟨bicategoricalEquivalenceOfIso (functorQCatBinaryDiscreteIso L).symm, rfl⟩))
  let adjULift := coherentNerveAdjunction
    directDGULiftProductHomotopyCoherentNerve_quasicategory
    directDGULiftHomotopyCoherentNerve_quasicategory
    directDGULiftBiprodEnrichedFunctor
    directDGULiftDiagonalEnrichedFunctor
    directDGULiftCoprodUnit
    directDGULiftCoprodCounit
    directDGULift_biprod_coprod_left_triangle
    directDGULift_biprod_coprod_right_triangle
  let isoProd : directDGULiftProductQCat ≅ qcatTensor A A :=
    { hom := ObjectProperty.homMk (X := directDGULiftProductQCat)
        (Y := qcatTensor directDGULiftQCat directDGULiftQCat)
        (simplicialNerveProductIso DirectDGULiftSimplicialCategory
          DirectDGULiftSimplicialCategory).inv ≫
        qcatTensorMap directDGHomotopyCoherentNerveQCatIsoULift.inv
          directDGHomotopyCoherentNerveQCatIsoULift.inv
      inv := qcatTensorMap directDGHomotopyCoherentNerveQCatIsoULift.hom
          directDGHomotopyCoherentNerveQCatIsoULift.hom ≫
        ObjectProperty.homMk (X := qcatTensor directDGULiftQCat directDGULiftQCat)
          (Y := directDGULiftProductQCat)
          (simplicialNerveProductIso DirectDGULiftSimplicialCategory
            DirectDGULiftSimplicialCategory).hom
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change ((simplicialNerveProductIso _ _).inv ≫
          (directDGHomotopyCoherentNerveIsoULift.inv ⊗ₘ directDGHomotopyCoherentNerveIsoULift.inv)) ≫
          ((directDGHomotopyCoherentNerveIsoULift.hom ⊗ₘ directDGHomotopyCoherentNerveIsoULift.hom) ≫
            (simplicialNerveProductIso _ _).hom) = 𝟙 _
        rw [Category.assoc, ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom,
          directDGHomotopyCoherentNerveIsoULift.inv_hom_id]
        dsimp only [directDGULiftHomotopyCoherentNerve]
        rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change ((directDGHomotopyCoherentNerveIsoULift.hom ⊗ₘ directDGHomotopyCoherentNerveIsoULift.hom) ≫
          (simplicialNerveProductIso _ _).hom) ≫
          ((simplicialNerveProductIso _ _).inv ≫
            (directDGHomotopyCoherentNerveIsoULift.inv ⊗ₘ directDGHomotopyCoherentNerveIsoULift.inv)) = 𝟙 _
        rw [Category.assoc, ← Category.assoc (simplicialNerveProductIso _ _).hom,
          Iso.hom_inv_id, Category.id_comp, MonoidalCategory.tensorHom_comp_tensorHom,
          directDGHomotopyCoherentNerveIsoULift.hom_inv_id, MonoidalCategory.id_tensorHom_id] }
  let adjBinA :=
    ((bicategoricalEquivalenceAdjunction
      (bicategoricalEquivalenceOfIso (isoProd ≪≫ (functorQCatBinaryDiscreteIso A).symm).symm)).comp
      (adjULift.comp (bicategoricalEquivalenceAdjunction
        (bicategoricalEquivalenceOfIso directDGHomotopyCoherentNerveQCatIsoULift.symm))))
  have hF_eq :
      (isoProd ≪≫ (functorQCatBinaryDiscreteIso A).symm).inv ≫
        EnrichedMappingCylinder.coherentNerveQCatMap
          directDGULiftProductHomotopyCoherentNerve_quasicategory
          directDGULiftHomotopyCoherentNerve_quasicategory
          directDGULiftBiprodEnrichedFunctor ≫
        directDGHomotopyCoherentNerveQCatIsoULift.inv =
      (functorQCatBinaryDiscreteIso A).hom ≫ directDGQCatBiprodMap := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    simp [isoProd, directDGQCatBiprodMap, Category.assoc]
  have hG_eq :
      directDGHomotopyCoherentNerveQCatIsoULift.hom ≫
        EnrichedMappingCylinder.coherentNerveQCatMap
          directDGULiftHomotopyCoherentNerve_quasicategory
          directDGULiftProductHomotopyCoherentNerve_quasicategory
          directDGULiftDiagonalEnrichedFunctor ≫
        (isoProd ≪≫ (functorQCatBinaryDiscreteIso A).symm).hom =
      constantDiagram BinaryDiscreteShape.{1} A
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) := by
    simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
    rw [Iso.comp_inv_eq]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply CartesianMonoidalCategory.hom_ext
    · ext U σ
      have hrhs : (constantDiagram BinaryDiscreteShape.{1} A
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ≫
          (functorQCatBinaryDiscreteIso A).hom).hom ≫
          CartesianMonoidalCategory.fst A.obj A.obj = 𝟙 A.obj := by
        change (curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj)) ≫
            (MonoidalClosed.pre (coprod.inl : 𝟙_ SSet.{1} ⟶ BinaryDiscreteShape.{1})).app A.obj ≫
            (MonoidalClosed.unitIsoSelf (C := SSet.{1}) (X := A.obj)).hom = 𝟙 A.obj
        rw [← Category.assoc, ← Iso.eq_comp_inv]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Category.id_comp]
        change (coprod.inl ▷ A.obj) ≫ CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj =
          MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ A.obj).hom)
        rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerRight_snd]
        ext _ _; rfl
      rw [hrhs]
      change (directDGHomotopyCoherentNerveIsoULift.inv.app U
        (EnrichedFunctor.comp SSet.{1}
          (EnrichedFunctor.comp SSet.{1} (directDGHomotopyCoherentNerveIsoULift.hom.app U σ)
            directDGULiftDiagonalEnrichedFunctor)
          (SimplicialEnrichedProduct.fst _ _))) = σ
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app directDGHomotopyCoherentNerveIsoULift.hom_inv_id U) σ
    · ext U σ
      have hrhs : (constantDiagram BinaryDiscreteShape.{1} A
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ≫
          (functorQCatBinaryDiscreteIso A).hom).hom ≫
          CartesianMonoidalCategory.snd A.obj A.obj = 𝟙 A.obj := by
        change (curry (CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj)) ≫
            (MonoidalClosed.pre (coprod.inr : 𝟙_ SSet.{1} ⟶ BinaryDiscreteShape.{1})).app A.obj ≫
            (MonoidalClosed.unitIsoSelf (C := SSet.{1}) (X := A.obj)).hom = 𝟙 A.obj
        rw [← Category.assoc, ← Iso.eq_comp_inv]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
          ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Category.id_comp]
        change (coprod.inr ▷ A.obj) ≫ CartesianMonoidalCategory.snd BinaryDiscreteShape.{1} A.obj =
          MonoidalClosed.uncurry (MonoidalClosed.curry (λ_ A.obj).hom)
        rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerRight_snd]
        ext _ _; rfl
      rw [hrhs]
      change (directDGHomotopyCoherentNerveIsoULift.inv.app U
        (EnrichedFunctor.comp SSet.{1}
          (EnrichedFunctor.comp SSet.{1} (directDGHomotopyCoherentNerveIsoULift.hom.app U σ)
            directDGULiftDiagonalEnrichedFunctor)
          (SimplicialEnrichedProduct.snd _ _))) = σ
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app directDGHomotopyCoherentNerveIsoULift.hom_inv_id U) σ
  let adjA : Bicategory.Adjunction
      ((functorQCatBinaryDiscreteIso A).hom ≫ directDGQCatBiprodMap)
      (constantDiagram BinaryDiscreteShape.{1} A
        (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A)) :=
    (adjBinA.ofIsoLeft (eqToIso hF_eq.symm)).ofIsoRight (eqToIso hG_eq.symm)
  have hConstNat :
      ell ≫ constantDiagram BinaryDiscreteShape.{1} L
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} L) =
        constantDiagram BinaryDiscreteShape.{1} A
          (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ≫ ellBin := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply MonoidalClosed.uncurry_injective
    change (BinaryDiscreteShape.{1} ◁ ell.hom) ≫
        MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _)) =
      MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _) ≫
        (ihom BinaryDiscreteShape.{1}).map ell.hom)
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
  let : Category (functorQCat BinaryDiscreteShape.{1} A
      (canonicalFunctorQuasicategory BinaryDiscreteShape.{1} A) ⟶ L) :=
    SSet.QCat.bicategory.homCategory _ _
  have hDescEq :
      ellBin ≫ ((functorQCatBinaryDiscreteIso L).hom ≫ biprodL) =
        (functorQCatBinaryDiscreteIso A).hom ≫ (qcatTensorMap ell ell ≫ biprodL) := by
    rw [hEllBinEq]
    simp [Category.assoc]
  let eF : ellBin ≫ ((functorQCatBinaryDiscreteIso L).hom ≫ biprodL) ≅
      ((functorQCatBinaryDiscreteIso A).hom ≫ directDGQCatBiprodMap) ≫ ell :=
    eqToIso hDescEq ≪≫
      ((functorQCatBinaryDiscreteIso A).hom ◁ᵢ eBiprod) ≪≫
      (α_ (functorQCatBinaryDiscreteIso A).hom directDGQCatBiprodMap ell).symm
  exact Bicategory.IsRightAdjoint.mk
    (adjunction_descent_of_isWhiskerLeftFullyFaithful
      hEllBinFF hEllFF adjA eF (eqToIso hConstNat))

/-- **`directDGEquivalenceForcingQCat` unconditionally has all finite discrete products**. -/
theorem directDGEquivalenceForcing_hasFiniteDiscreteProducts {ι : Type 1} [Finite ι] :
    HasLimitsOfShape (∐ fun _ : ι ↦ (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (∐ fun _ : ι ↦ (Δ[0] : SSet.{1}))
        directDGEquivalenceForcingQCat) :=
  hasLimitsOfShape_sigma_of_finite (fun _ : ι ↦ (Δ[0] : SSet.{1}))
    directDGEquivalenceForcingQCat
    directDGEquivalenceForcing_hasEmptyLimits
    directDGEquivalenceForcing_hasBinaryProducts
    (fun _ ↦ stdSimplex_hasLimits 0 directDGEquivalenceForcingQCat)

/-- **`directDGEquivalenceForcingQCat` unconditionally has all finite discrete coproducts**. -/
theorem directDGEquivalenceForcing_hasFiniteDiscreteCoproducts {ι : Type 1} [Finite ι] :
    HasColimitsOfShape (∐ fun _ : ι ↦ (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (∐ fun _ : ι ↦ (Δ[0] : SSet.{1}))
        directDGEquivalenceForcingQCat) :=
  hasColimitsOfShape_sigma_of_finite (fun _ : ι ↦ (Δ[0] : SSet.{1}))
    directDGEquivalenceForcingQCat
    directDGEquivalenceForcing_hasEmptyColimits
    directDGEquivalenceForcing_hasBinaryCoproducts
    (fun _ ↦ stdSimplex_hasColimits 0 directDGEquivalenceForcingQCat)

end DirectDGEquivalenceForcingBiproducts

/-! ### Section 4: Diagram-level localization descent, finite ∞-bicompleteness, and `StableSquareCalculus` transfer -/

section DiagramLocalizationAndStabilityTransfer

/-- Postcomposition on diagram quasicategories `Fun(K, A) ⟶ Fun(K, L)` induced by a map
`ell : A ⟶ L` of quasicategories. -/
noncomputable def functorQCatPostcomp.{u} (K : SSet.{u}) {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    functorQCat K A (canonicalFunctorQuasicategory K A) ⟶
      functorQCat K L (canonicalFunctorQuasicategory K L) :=
  ObjectProperty.homMk ((ihom K).map ell.hom)

/-- Naturality of `constantDiagram K` with respect to postcomposition `functorQCatPostcomp K ell`. -/
theorem constantDiagram_comp_functorQCatPostcomp.{u} (K : SSet.{u})
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    ell ≫ constantDiagram K L (canonicalFunctorQuasicategory K L) =
      constantDiagram K A (canonicalFunctorQuasicategory K A) ≫ functorQCatPostcomp K ell := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  apply MonoidalClosed.uncurry_injective
  change (K ◁ ell.hom) ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.snd K L.obj)) =
    MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.snd K A.obj) ≫
      (ihom K).map ell.hom)
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]

/-- Naturality of `pullbackRestriction` with respect to postcomposition `functorQCatPostcomp`. -/
theorem pullbackRestriction_comp_functorQCatPostcomp.{u} {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    functorQCatPostcomp SquareShape.{u} ell ≫
        pullbackRestriction L (canonicalFunctorQuasicategory SquareShape.{u} L)
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} L) =
      pullbackRestriction A (canonicalFunctorQuasicategory SquareShape.{u} A)
          (canonicalFunctorQuasicategory PullbackCornerShape.{u} A) ≫
        functorQCatPostcomp PullbackCornerShape.{u} ell := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact ((MonoidalClosed.pre pullbackCornerInclusion).naturality ell.hom).symm

/-- Naturality of `pushoutRestriction` with respect to postcomposition `functorQCatPostcomp`. -/
theorem pushoutRestriction_comp_functorQCatPostcomp.{u} {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    functorQCatPostcomp SquareShape.{u} ell ≫
        pushoutRestriction L (canonicalFunctorQuasicategory SquareShape.{u} L)
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} L) =
      pushoutRestriction A (canonicalFunctorQuasicategory SquareShape.{u} A)
          (canonicalFunctorQuasicategory PushoutCornerShape.{u} A) ≫
        functorQCatPostcomp PushoutCornerShape.{u} ell := by
  apply ObjectProperty.hom_ext SSet.Quasicategory
  exact ((MonoidalClosed.pre pushoutCornerInclusion).naturality ell.hom).symm

/-- **Shape-level limit descent across localization**: if `ell : A ⟶ L` and
`functorQCatPostcomp K ell` are left-whiskering fully faithful and the `K`-shaped limit functor on
`A` descends along `ell`, then `L` has `K`-shaped limits. -/
theorem hasLimitsOfShape_of_diagramLocalization.{u} (K : SSet.{u}) {A L : SSet.QCat.{u}}
    {ell : A ⟶ L}
    (hEllFF : IsWhiskerLeftFullyFaithful ell)
    (hEllKFF : IsWhiskerLeftFullyFaithful (functorQCatPostcomp K ell))
    (hLimA : HasLimitsOfShape K A (canonicalFunctorQuasicategory K A))
    (limL : functorQCat K L (canonicalFunctorQuasicategory K L) ⟶ L)
    (eLim :
      let _ : Bicategory.IsLeftAdjoint (constantDiagram K A (canonicalFunctorQuasicategory K A)) :=
        hLimA
      letI : Category (functorQCat K A (canonicalFunctorQuasicategory K A) ⟶ L) :=
        SSet.QCat.bicategory.homCategory _ _
      functorQCatPostcomp K ell ≫ limL ≅
        Bicategory.rightAdjoint (constantDiagram K A (canonicalFunctorQuasicategory K A)) ≫ ell) :
    HasLimitsOfShape K L (canonicalFunctorQuasicategory K L) := by
  let _ : Bicategory.IsLeftAdjoint (constantDiagram K A (canonicalFunctorQuasicategory K A)) :=
    hLimA
  exact Bicategory.IsLeftAdjoint.mk
    (adjunction_descent_of_isWhiskerLeftFullyFaithful
      hEllFF hEllKFF
      (Bicategory.Adjunction.ofIsLeftAdjoint
        (constantDiagram K A (canonicalFunctorQuasicategory K A)))
      (eqToIso (constantDiagram_comp_functorQCatPostcomp K ell))
      eLim)

/-- **Shape-level colimit descent across localization**: dual to
`hasLimitsOfShape_of_diagramLocalization`. -/
theorem hasColimitsOfShape_of_diagramLocalization.{u} (K : SSet.{u}) {A L : SSet.QCat.{u}}
    {ell : A ⟶ L}
    (hEllFF : IsWhiskerLeftFullyFaithful ell)
    (hEllKFF : IsWhiskerLeftFullyFaithful (functorQCatPostcomp K ell))
    (hColimA : HasColimitsOfShape K A (canonicalFunctorQuasicategory K A))
    (colimL : functorQCat K L (canonicalFunctorQuasicategory K L) ⟶ L)
    (eColim :
      let _ : Bicategory.IsRightAdjoint (constantDiagram K A (canonicalFunctorQuasicategory K A)) :=
        hColimA
      letI : Category (functorQCat K A (canonicalFunctorQuasicategory K A) ⟶ L) :=
        SSet.QCat.bicategory.homCategory _ _
      functorQCatPostcomp K ell ≫ colimL ≅
        Bicategory.leftAdjoint (constantDiagram K A (canonicalFunctorQuasicategory K A)) ≫ ell) :
    HasColimitsOfShape K L (canonicalFunctorQuasicategory K L) := by
  let _ : Bicategory.IsRightAdjoint (constantDiagram K A (canonicalFunctorQuasicategory K A)) :=
    hColimA
  exact Bicategory.IsRightAdjoint.mk
    (adjunction_descent_of_isWhiskerLeftFullyFaithful
      hEllKFF hEllFF
      (Bicategory.Adjunction.ofIsRightAdjoint
        (constantDiagram K A (canonicalFunctorQuasicategory K A)))
      eColim
      (eqToIso (constantDiagram_comp_functorQCatPostcomp K ell)))

/-- **`directDGEquivalenceForcingQCat` has finite ∞-bicompleteness** once it admits limit and
colimit gluing along pushouts of monomorphisms (empty limits/colimits and binary
products/coproducts are already established unconditionally in Sections 3B–3C). -/
theorem directDGEquivalenceForcing_hasFiniteInfinityBicompleteness_of_pushoutGluing
    (hGlueLim : HasMonoPushoutLimitGluing directDGEquivalenceForcingQCat)
    (hGlueColim : HasMonoPushoutColimitGluing directDGEquivalenceForcingQCat) :
    HasFiniteInfinityBicompleteness directDGEquivalenceForcingQCat :=
  hasFiniteInfinityBicompleteness_of_pushoutGluing directDGEquivalenceForcingQCat
    directDGEquivalenceForcing_hasEmptyLimits
    directDGEquivalenceForcing_hasEmptyColimits
    directDGEquivalenceForcing_hasBinaryProducts
    directDGEquivalenceForcing_hasBinaryCoproducts
    hGlueLim hGlueColim

/-- Explicit diagram-level localization & bicartesian transfer input for descending a
`StableSquareCalculus` from `directDGHomotopyCoherentNerveQCat` to
`directDGEquivalenceForcingQCat`. -/
structure DirectDGDiagramLocalizationInput
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat) where
  monoPushoutLimitGluing : HasMonoPushoutLimitGluing directDGEquivalenceForcingQCat
  monoPushoutColimitGluing : HasMonoPushoutColimitGluing directDGEquivalenceForcingQCat
  squarePostcompFF :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
  pullbackCornerPostcompFF :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap)
  pushoutCornerPostcompFF :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap)
  pullbackExtensionL :
    functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
  pullbackExtensionDesc :
    letI := hDirect.pullbackKanExtension
    letI : Category (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
        pullbackExtensionL ≅
      Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap
  pushoutExtensionL :
    functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGEquivalenceForcingQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
  pushoutExtensionDesc :
    letI := hDirect.pushoutKanExtension
    letI : Category (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat) ⟶
      functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)) :=
      SSet.QCat.bicategory.homCategory _ _
    functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap ≫
        pushoutExtensionL ≅
      Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap
  pullbackExtension_isPushout :
    ∀ c : (functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGEquivalenceForcingQCat)).obj _⦋0⦌,
      InEssentialImage pushoutExtensionL (mapVertex pullbackExtensionL c)
  pushoutExtension_isPullback :
    ∀ s : (functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGEquivalenceForcingQCat)).obj _⦋0⦌,
      InEssentialImage pullbackExtensionL (mapVertex pushoutExtensionL s)

/-- **Exact/Verdier localization stability transfer**: transfers `StableSquareCalculus` from
`directDGHomotopyCoherentNerveQCat` to `directDGEquivalenceForcingQCat` using unconditional
pointedness, unconditional empty/binary/finite discrete limits and colimits, and
`DirectDGDiagramLocalizationInput`. -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_directDG
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hInput : DirectDGDiagramLocalizationInput hDirect) :
    StableSquareCalculus directDGEquivalenceForcingQCat := by
  letI := hDirect.pullbackKanExtension
  letI := hDirect.pushoutKanExtension
  let pbAdjL : Bicategory.Adjunction
      (pullbackRestriction directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGEquivalenceForcingQCat))
      hInput.pullbackExtensionL :=
    adjunction_descent_of_isWhiskerLeftFullyFaithful
      hInput.squarePostcompFF
      hInput.pullbackCornerPostcompFF
      (Bicategory.Adjunction.ofIsLeftAdjoint
        (pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)))
      (eqToIso (pullbackRestriction_comp_functorQCatPostcomp
        directDGCoherentNerveToLocalizedQCatMap))
      hInput.pullbackExtensionDesc
  let poAdjL : Bicategory.Adjunction
      hInput.pushoutExtensionL
      (pushoutRestriction directDGEquivalenceForcingQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGEquivalenceForcingQCat)) :=
    adjunction_descent_of_isWhiskerLeftFullyFaithful
      hInput.pushoutCornerPostcompFF
      hInput.squarePostcompFF
      (Bicategory.Adjunction.ofIsRightAdjoint
        (pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)))
      hInput.pushoutExtensionDesc
      (eqToIso (pushoutRestriction_comp_functorQCatPostcomp
        directDGCoherentNerveToLocalizedQCatMap))
  let extensions : StableCornerExtensionData directDGEquivalenceForcingQCat :=
    { pullbackExtension := hInput.pullbackExtensionL
      pullbackAdjunction := pbAdjL
      pushoutExtension := hInput.pushoutExtensionL
      pushoutAdjunction := poAdjL }
  let recognition : StableSquareRecognition extensions :=
    stableSquareRecognition_of_extensionBicartesian extensions
      (fun c ↦ by
        let _ := extensions.pushoutKanExtension
        let iPo := bicategoryLeftAdjointIso
          (Bicategory.Adjunction.ofIsRightAdjoint
            (pushoutRestriction directDGEquivalenceForcingQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
              (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                directDGEquivalenceForcingQCat)))
          extensions.pushoutAdjunction
        exact (inEssentialImage_iff_of_iso iPo _).2 (hInput.pullbackExtension_isPushout c))
      (fun s ↦ by
        let _ := extensions.pullbackKanExtension
        let iPb := bicategoryRightAdjointIso
          (Bicategory.Adjunction.ofIsLeftAdjoint
            (pullbackRestriction directDGEquivalenceForcingQCat
              (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)
              (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                directDGEquivalenceForcingQCat)))
          extensions.pullbackAdjunction
        exact (inEssentialImage_iff_of_iso iPb _).2 (hInput.pushoutExtension_isPullback s))
  exact StableSquareCalculus.ofCornerExtensions
    directDGEquivalenceForcingPointedStructure
    (directDGEquivalenceForcing_hasFiniteInfinityBicompleteness_of_pushoutGluing
      hInput.monoPushoutLimitGluing hInput.monoPushoutColimitGluing)
    extensions recognition

end DiagramLocalizationAndStabilityTransfer

end MetrizableBoundedComplexes
end Infinity
end LeanLCAExactChallenge
