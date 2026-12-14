/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.LCA.IdempotentComplete
import LeanLCAExactChallenge.Derived.ExactAcyclicWithCyclesContractible
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceFibrantReplacement
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceBasepointAnodyne
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalLocalization

/-!
# Unconditional Homotopy Invariance of `exactAcyclicWithCycles` & Under-Slice / Over-Slice Calculus of Fractions

This module proves:

1. **Section 1 (`UnconditionalExactAcyclicHomotopyInvariance`)**:
   - Proves that every retract of a Quillen conflation in `MetrizableLCA.{u}` is a Quillen
     conflation (`quillenConflation_of_retract`), using closed-embedding and open-surjection
     stability under retracts in metrizable (Hausdorff) topological abelian groups.
   - Proves that `exactAcyclicWithCycles MetrizableLCA.{u}` is closed under retracts
     (`exactAcyclicWithCycles_of_retract`) via idempotent completeness of `MetrizableLCA.{u}`.
   - Realizes any cochain complex `L` homotopy equivalent to `K` as a retract of `K ⊞ coneId L`,
     where `coneId L` is an explicit contractible complex, proving **unconditionally**:
     - `exactAcyclicWithCycles_of_homotopyEquiv`;
     - `exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms` (discharging `hIso`!);
     - `correctedWeakEquivalence_hasTwoOutOfThreeProperty_unconditional`;
     - `generatedWeakEquivalence_eq_correctedWeakEquivalence_unconditional`;
     - `boundedExactWeakEquivalenceWithCycles_hasLeftCalculusOfFractions_unconditional` and
       `boundedExactWeakEquivalenceWithCycles_hasRightCalculusOfFractions_unconditional`.
2. **Section 2 (`UnderSliceAndOverSliceGap2Discharged`)**:
   - Wires committed `UnderSliceBasepointAnodyne.underSliceLeftFibrantReplacement_isBicategoricalEquivalence`
     and `overSliceRightFibrantReplacement_isBicategoricalEquivalence` into the canonical small-object
     replacements `directDGUnderSliceOverLReplacement K` and `directDGOverSliceOpOverLReplacement K`,
     discharging Gap 2 unconditionally for both under-slices and over-slices.
   - Reduces under-slice localization (`edgeSourceFiberMap ell K`) solely to Gap 1
     (`IsWLocalizationEquivalence` for `directDGUnderSliceToPullbackReplacement K`).
3. **Section 3 (`UnderSliceLeftRoofCalculusOfFractions`)**:
   - Wires `edgeSourceFiberToUnderSliceLeftRoof_isWLocalizationEquivalence` into
     `directDG_edgeSourceFiberMap_mappingLocalization_of_leftFibration_factorization`,
     reducing Gap 1 to a left-fibration + fiberwise-equivalence criterion on `underSliceLeftRoof`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace UnderSliceCalculusOfFractions

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MorphismProperty Opposite
open Simplicial
open scoped Bicategory MonoidalClosed SSet.modelCategoryQuillen
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure

/-! ## Section 1: Unconditional Proof of `hIso` (`exactAcyclicWithCyclesHomotopyObject.IsClosedUnderIsomorphisms`) -/

section UnconditionalExactAcyclicHomotopyInvariance

/-- Any split monomorphism in `MetrizableLCA.{u}` is a topological closed embedding. -/
theorem isClosedEmbedding_of_splitMono {X Y : MetrizableLCA.{u}}
    (i : X ⟶ Y) (p : Y ⟶ X) (hip : i ≫ p = 𝟙 X) :
    Topology.IsClosedEmbedding (i : X → Y) := by
  have hpi : ∀ x : X, p (i x) = x := fun x ↦ by
    have h := congrArg (fun f : X ⟶ X ↦ f x) hip
    exact h
  have hinj : Function.Injective (i : X → Y) :=
    Function.LeftInverse.injective hpi
  have hind : Topology.IsInducing (i : X → Y) := by
    rw [Topology.isInducing_iff]
    ext t
    constructor
    · intro ht
      refine ⟨p ⁻¹' t, ht.preimage p.hom'.continuous, ?_⟩
      ext x
      simp [Set.mem_preimage, hpi x]
    · rintro ⟨s, hs, rfl⟩
      exact hs.preimage i.hom'.continuous
  have hrange : Set.range (i : X → Y) = {y : Y | i (p y) = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      simp [hpi x]
    · intro hy
      exact ⟨p y, hy⟩
  have hclosed : IsClosed (Set.range (i : X → Y)) := by
    rw [hrange]
    exact isClosed_eq (i.hom'.continuous.comp p.hom'.continuous) continuous_id
  exact ⟨⟨hind, hinj⟩, hclosed⟩

/-- Every retract of a Quillen conflation in `MetrizableLCA.{u}` is a Quillen conflation. -/
theorem quillenConflation_of_retract {S T : ShortComplex MetrizableLCA.{u}}
    (s : S ⟶ T) (r : T ⟶ S) (hsr : s ≫ r = 𝟙 S)
    (hT : QuillenExactCategory.Conflation T) :
    QuillenExactCategory.Conflation S := by
  have hT' := (MetrizableLCA.quillenConflation_iff_closed_inclusion_open_surjection_algebraic_exact).1 hT
  rcases hT' with ⟨hT_closed, hT_open, hT_surj, hT_exact⟩
  have hsr₁ : s.τ₁ ≫ r.τ₁ = 𝟙 S.X₁ := congrArg ShortComplex.Hom.τ₁ hsr
  have hsr₂ : s.τ₂ ≫ r.τ₂ = 𝟙 S.X₂ := congrArg ShortComplex.Hom.τ₂ hsr
  have hsr₃ : s.τ₃ ≫ r.τ₃ = 𝟙 S.X₃ := congrArg ShortComplex.Hom.τ₃ hsr
  have hsr₁_pt : ∀ x : S.X₁, r.τ₁ (s.τ₁ x) = x := fun x ↦ congrArg (fun f : S.X₁ ⟶ S.X₁ ↦ f x) hsr₁
  have hsr₂_pt : ∀ x : S.X₂, r.τ₂ (s.τ₂ x) = x := fun x ↦ congrArg (fun f : S.X₂ ⟶ S.X₂ ↦ f x) hsr₂
  have hsr₃_pt : ∀ x : S.X₃, r.τ₃ (s.τ₃ x) = x := fun x ↦ congrArg (fun f : S.X₃ ⟶ S.X₃ ↦ f x) hsr₃
  have hsf : ∀ x : S.X₁, T.f (s.τ₁ x) = s.τ₂ (S.f x) := fun x ↦
    congrArg (fun f : S.X₁ ⟶ T.X₂ ↦ f x) s.comm₁₂
  have hrf : ∀ y : T.X₁, S.f (r.τ₁ y) = r.τ₂ (T.f y) := fun y ↦
    congrArg (fun f : T.X₁ ⟶ S.X₂ ↦ f y) r.comm₁₂
  have hsg : ∀ x : S.X₂, T.g (s.τ₂ x) = s.τ₃ (S.g x) := fun x ↦
    congrArg (fun f : S.X₂ ⟶ T.X₃ ↦ f x) s.comm₂₃
  have hrg : ∀ y : T.X₂, S.g (r.τ₂ y) = r.τ₃ (T.g y) := fun y ↦
    congrArg (fun f : T.X₂ ⟶ S.X₃ ↦ f y) r.comm₂₃
  rw [MetrizableLCA.quillenConflation_iff_closed_inclusion_open_surjection_algebraic_exact]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsClosedEmbedding S.f
    have hs₁_closed : Topology.IsClosedEmbedding (s.τ₁ : S.X₁ → T.X₁) :=
      isClosedEmbedding_of_splitMono s.τ₁ r.τ₁ hsr₁
    have hcomp_closed : Topology.IsClosedEmbedding ((T.f : T.X₁ → T.X₂) ∘ (s.τ₁ : S.X₁ → T.X₁)) :=
      hT_closed.comp hs₁_closed
    have hcomp_eq : ((T.f : T.X₁ → T.X₂) ∘ (s.τ₁ : S.X₁ → T.X₁)) =
        ((s.τ₂ : S.X₂ → T.X₂) ∘ (S.f : S.X₁ → S.X₂)) := by
      funext x; exact hsf x
    rw [hcomp_eq] at hcomp_closed
    have hs₂_inj : Function.Injective (s.τ₂ : S.X₂ → T.X₂) :=
      Function.LeftInverse.injective hsr₂_pt
    have hSf_emb : Topology.IsEmbedding (S.f : S.X₁ → S.X₂) :=
      Topology.IsEmbedding.of_comp S.f.hom'.continuous s.τ₂.hom'.continuous hcomp_closed.isEmbedding
    have hrange : Set.range (S.f : S.X₁ → S.X₂) =
        (s.τ₂ : S.X₂ → T.X₂) ⁻¹' Set.range ((s.τ₂ : S.X₂ → T.X₂) ∘ (S.f : S.X₁ → S.X₂)) := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, hs₂_inj ha⟩
    refine ⟨hSf_emb, ?_⟩
    rw [hrange]
    exact hcomp_closed.isClosed_range.preimage s.τ₂.hom'.continuous
  · -- IsOpenMap S.g
    intro U hU
    have himg : (S.g : S.X₂ → S.X₃) '' U =
        (s.τ₃ : S.X₃ → T.X₃) ⁻¹' ((T.g : T.X₂ → T.X₃) '' ((r.τ₂ : T.X₂ → S.X₂) ⁻¹' U)) := by
      ext x₃
      constructor
      · rintro ⟨x₂, hx₂, rfl⟩
        refine ⟨s.τ₂ x₂, ?_, ?_⟩
        · change r.τ₂ (s.τ₂ x₂) ∈ U
          rw [hsr₂_pt x₂]; exact hx₂
        · exact hsg x₂
      · rintro ⟨y₂, hy₂, hy₂g⟩
        refine ⟨r.τ₂ y₂, hy₂, ?_⟩
        rw [hrg y₂, hy₂g, hsr₃_pt x₃]
    rw [himg]
    exact (hT_open _ (hU.preimage r.τ₂.hom'.continuous)).preimage s.τ₃.hom'.continuous
  · -- Function.Surjective S.g
    intro x₃
    obtain ⟨y₂, hy₂⟩ := hT_surj (s.τ₃ x₃)
    refine ⟨r.τ₂ y₂, ?_⟩
    rw [hrg y₂, hy₂, hsr₃_pt x₃]
  · -- algebraic_exact
    intro x₂ hx₂
    have hTg : T.g (s.τ₂ x₂) = 0 := by
      rw [hsg x₂, hx₂]
      exact map_zero s.τ₃.hom'
    obtain ⟨y₁, hy₁⟩ := hT_exact (s.τ₂ x₂) hTg
    refine ⟨r.τ₁ y₁, ?_⟩
    rw [hrf y₁, hy₁, hsr₂_pt x₂]

/-- `exactAcyclicWithCycles MetrizableLCA.{u}` is closed under retracts in
`CochainComplex MetrizableLCA.{u} ℤ`. -/
theorem exactAcyclicWithCycles_of_retract {L M : CochainComplex MetrizableLCA.{u} ℤ}
    (s : L ⟶ M) (r : M ⟶ L) (hsr : s ≫ r = 𝟙 L)
    (hM : exactAcyclicWithCycles MetrizableLCA.{u} M) :
    exactAcyclicWithCycles MetrizableLCA.{u} L := by
  obtain ⟨dM⟩ := hM
  let p : M ⟶ M := r ≫ s
  have hp_idem : p ≫ p = p := by
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc s r s, hsr, Category.id_comp]
  have hincl_closed : ∀ i : ℤ, Topology.IsClosedEmbedding (dM.incl i : dM.Z i → M.X i) := fun i ↦
    ((MetrizableLCA.quillenConflation_iff_closed_inclusion_open_surjection_algebraic_exact).1
      (dM.conflation i)).1
  have hincl_inj : ∀ i : ℤ, Function.Injective (dM.incl i : dM.Z i → M.X i) := fun i ↦
    (hincl_closed i).injective
  have h_exact : ∀ i : ℤ, ∀ m : M.X i, dM.proj i m = 0 → ∃ z : dM.Z i, dM.incl i z = m := fun i ↦
    ((MetrizableLCA.quillenConflation_iff_closed_inclusion_open_surjection_algebraic_exact).1
      (dM.conflation i)).2.2.2
  have h_proj_zero : ∀ (i : ℤ) (z : dM.Z i), dM.proj i (p.f i (dM.incl i z)) = 0 := by
    intro i z
    apply hincl_inj (i + 1)
    rw [map_zero (MetrizableLCA.Hom.hom (dM.incl (i + 1)))]
    have h1 : dM.incl (i + 1) (dM.proj i (p.f i (dM.incl i z))) =
        (dM.incl i ≫ p.f i ≫ dM.proj i ≫ dM.incl (i + 1)) z := rfl
    rw [h1, dM.d_eq i, p.comm i (i + 1), ← dM.d_eq i]
    have h0 : dM.incl i ≫ (dM.proj i ≫ dM.incl (i + 1)) ≫ p.f (i + 1) = 0 := by
      rw [← Category.assoc, ← Category.assoc, dM.zero i, zero_comp, zero_comp]
    rw [h0]
    rfl
  let q_fun : ∀ i : ℤ, dM.Z i → dM.Z i := fun i z ↦
    Classical.choose (h_exact i (p.f i (dM.incl i z)) (h_proj_zero i z))
  have hq_spec : ∀ (i : ℤ) (z : dM.Z i), dM.incl i (q_fun i z) = p.f i (dM.incl i z) := fun i z ↦
    Classical.choose_spec (h_exact i (p.f i (dM.incl i z)) (h_proj_zero i z))
  let q : ∀ i : ℤ, dM.Z i ⟶ dM.Z i := fun i ↦
    ⟨{ toFun := q_fun i
       map_zero' := hincl_inj i (by
         rw [hq_spec i 0, map_zero (MetrizableLCA.Hom.hom (dM.incl i)),
           map_zero (MetrizableLCA.Hom.hom (p.f i))])
       map_add' := fun z₁ z₂ ↦ hincl_inj i (by
         rw [hq_spec i (z₁ + z₂), map_add (MetrizableLCA.Hom.hom (dM.incl i)),
           map_add (MetrizableLCA.Hom.hom (dM.incl i)),
           map_add (MetrizableLCA.Hom.hom (p.f i)), ← hq_spec i z₁, ← hq_spec i z₂])
       continuous_toFun := by
         rw [(hincl_closed i).isInducing.continuous_iff]
         have hEq : ((dM.incl i : dM.Z i → M.X i) ∘ q_fun i) =
             ((p.f i : M.X i → M.X i) ∘ (dM.incl i : dM.Z i → M.X i)) := by
           funext z; exact hq_spec i z
         rw [hEq]
         exact (p.f i).hom'.continuous.comp (dM.incl i).hom'.continuous }⟩
  have hq_comm : ∀ i : ℤ, q i ≫ dM.incl i = dM.incl i ≫ p.f i := by
    intro i; ext z; exact hq_spec i z
  have hq_idem : ∀ i : ℤ, q i ≫ q i = q i := by
    intro i; ext z; apply hincl_inj i
    have hL : dM.incl i ((q i ≫ q i) z) = ((q i ≫ q i) ≫ dM.incl i) z := rfl
    have hR : dM.incl i ((q i) z) = (q i ≫ dM.incl i) z := rfl
    rw [hL, hR, Category.assoc, hq_comm i, ← Category.assoc, hq_comm i, Category.assoc]
    have hp_i : p.f i ≫ p.f i = p.f i := congrArg (fun φ : M ⟶ M ↦ φ.f i) hp_idem
    rw [hp_i]
  have hq_proj : ∀ i : ℤ, dM.proj i ≫ q (i + 1) = p.f i ≫ dM.proj i := by
    intro i; ext m; apply hincl_inj (i + 1)
    have hL : dM.incl (i + 1) ((dM.proj i ≫ q (i + 1)) m) =
        (dM.proj i ≫ q (i + 1) ≫ dM.incl (i + 1)) m := rfl
    have hR : dM.incl (i + 1) ((p.f i ≫ dM.proj i) m) =
        (p.f i ≫ dM.proj i ≫ dM.incl (i + 1)) m := rfl
    rw [hL, hR, hq_comm (i + 1), ← Category.assoc, dM.d_eq i, p.comm i (i + 1)]
  have hsplit : ∀ i : ℤ, ∃ (Z' : MetrizableLCA.{u}) (u : Z' ⟶ dM.Z i) (v : dM.Z i ⟶ Z'),
      u ≫ v = 𝟙 Z' ∧ v ≫ u = q i := fun i ↦
    IsIdempotentComplete.idempotents_split (dM.Z i) (q i) (hq_idem i)
  let Z_L : ℤ → MetrizableLCA.{u} := fun i ↦ Classical.choose (hsplit i)
  let u : ∀ i : ℤ, Z_L i ⟶ dM.Z i := fun i ↦ Classical.choose (Classical.choose_spec (hsplit i))
  let v : ∀ i : ℤ, dM.Z i ⟶ Z_L i := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hsplit i)))
  have huv : ∀ i : ℤ, u i ≫ v i = 𝟙 (Z_L i) := fun i ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsplit i)))).1
  have hvu : ∀ i : ℤ, v i ≫ u i = q i := fun i ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsplit i)))).2
  have hsr_i : ∀ i : ℤ, s.f i ≫ r.f i = 𝟙 (L.X i) := fun i ↦
    congrArg (fun φ : L ⟶ L ↦ φ.f i) hsr
  have hzero : ∀ i : ℤ, (u i ≫ dM.incl i ≫ r.f i) ≫ (s.f i ≫ dM.proj i ≫ v (i + 1)) = 0 := by
    intro i
    calc (u i ≫ dM.incl i ≫ r.f i) ≫ (s.f i ≫ dM.proj i ≫ v (i + 1))
        = u i ≫ (dM.incl i ≫ p.f i) ≫ dM.proj i ≫ v (i + 1) := by
            simp only [p, HomologicalComplex.comp_f, Category.assoc]
      _ = u i ≫ (q i ≫ dM.incl i) ≫ dM.proj i ≫ v (i + 1) := by rw [hq_comm i]
      _ = u i ≫ q i ≫ (dM.incl i ≫ dM.proj i) ≫ v (i + 1) := by simp only [Category.assoc]
      _ = 0 := by rw [dM.zero i, zero_comp, comp_zero, comp_zero]
  refine ⟨{
    Z := Z_L
    incl := fun i ↦ u i ≫ dM.incl i ≫ r.f i
    proj := fun i ↦ s.f i ≫ dM.proj i ≫ v (i + 1)
    zero := hzero
    conflation := fun i ↦ by
      let S_i : ShortComplex MetrizableLCA.{u} :=
        ShortComplex.mk (u i ≫ dM.incl i ≫ r.f i) (s.f i ≫ dM.proj i ≫ v (i + 1)) (hzero i)
      let T_i : ShortComplex MetrizableLCA.{u} := dM.shortComplex i
      let s_i : S_i ⟶ T_i :=
        { τ₁ := u i
          τ₂ := s.f i
          τ₃ := u (i + 1)
          comm₁₂ := by
            dsimp only [S_i, T_i, ExactAcyclicWithCyclesData.shortComplex]
            symm
            calc (u i ≫ dM.incl i ≫ r.f i) ≫ s.f i
                = u i ≫ dM.incl i ≫ p.f i := by
                    simp only [p, HomologicalComplex.comp_f, Category.assoc]
              _ = u i ≫ q i ≫ dM.incl i := by rw [hq_comm i]
              _ = (u i ≫ v i) ≫ u i ≫ dM.incl i := by rw [← hvu i]; simp only [Category.assoc]
              _ = u i ≫ dM.incl i := by rw [huv i, Category.id_comp]
          comm₂₃ := by
            dsimp only [S_i, T_i, ExactAcyclicWithCyclesData.shortComplex]
            symm
            calc (s.f i ≫ dM.proj i ≫ v (i + 1)) ≫ u (i + 1)
                = s.f i ≫ dM.proj i ≫ q (i + 1) := by rw [Category.assoc, Category.assoc, hvu (i + 1)]
              _ = (s.f i ≫ p.f i) ≫ dM.proj i := by rw [hq_proj i, Category.assoc]
              _ = (s.f i ≫ r.f i) ≫ s.f i ≫ dM.proj i := by
                  simp only [p, HomologicalComplex.comp_f, Category.assoc]
              _ = s.f i ≫ dM.proj i := by rw [hsr_i i, Category.id_comp] }
      let r_i : T_i ⟶ S_i :=
        { τ₁ := v i
          τ₂ := r.f i
          τ₃ := v (i + 1)
          comm₁₂ := by
            dsimp only [S_i, T_i, ExactAcyclicWithCyclesData.shortComplex]
            calc v i ≫ u i ≫ dM.incl i ≫ r.f i
                = (q i ≫ dM.incl i) ≫ r.f i := by rw [← Category.assoc, hvu i, Category.assoc]
              _ = dM.incl i ≫ (r.f i ≫ s.f i) ≫ r.f i := by
                  rw [hq_comm i]; simp only [p, HomologicalComplex.comp_f, Category.assoc]
              _ = dM.incl i ≫ r.f i := by rw [Category.assoc, hsr_i i, Category.comp_id]
          comm₂₃ := by
            dsimp only [S_i, T_i, ExactAcyclicWithCyclesData.shortComplex]
            calc r.f i ≫ s.f i ≫ dM.proj i ≫ v (i + 1)
                = (p.f i ≫ dM.proj i) ≫ v (i + 1) := by
                    simp only [p, HomologicalComplex.comp_f, Category.assoc]
              _ = dM.proj i ≫ (q (i + 1) ≫ v (i + 1)) := by rw [← hq_proj i, Category.assoc]
              _ = dM.proj i ≫ v (i + 1) := by
                  rw [← hvu (i + 1), Category.assoc, huv (i + 1), Category.comp_id] }
      have hsr_sc : s_i ≫ r_i = 𝟙 S_i := by
        apply ShortComplex.hom_ext
        · exact huv i
        · exact hsr_i i
        · exact huv (i + 1)
      exact quillenConflation_of_retract s_i r_i hsr_sc (dM.conflation i)
    d_eq := fun i ↦ by
      calc (s.f i ≫ dM.proj i ≫ v (i + 1)) ≫ (u (i + 1) ≫ dM.incl (i + 1) ≫ r.f (i + 1))
          = s.f i ≫ dM.proj i ≫ (q (i + 1) ≫ dM.incl (i + 1)) ≫ r.f (i + 1) := by
              rw [← hvu (i + 1)]; simp only [Category.assoc]
        _ = s.f i ≫ (dM.proj i ≫ dM.incl (i + 1)) ≫ p.f (i + 1) ≫ r.f (i + 1) := by
              rw [hq_comm (i + 1)]; simp only [Category.assoc]
        _ = s.f i ≫ M.d i (i + 1) ≫ r.f (i + 1) ≫ (s.f (i + 1) ≫ r.f (i + 1)) := by
              rw [dM.d_eq i]; simp only [p, HomologicalComplex.comp_f, Category.assoc]
        _ = (s.f i ≫ M.d i (i + 1)) ≫ r.f (i + 1) := by
              rw [hsr_i (i + 1), Category.comp_id, Category.assoc]
        _ = L.d i (i + 1) ≫ (s.f (i + 1) ≫ r.f (i + 1)) := by
              rw [s.comm i (i + 1), Category.assoc]
        _ = L.d i (i + 1) := by rw [hsr_i (i + 1), Category.comp_id] }⟩

private local instance : HasBinaryBiproducts (CochainComplex MetrizableLCA.{u} ℤ) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- Explicit contractible complex `coneId L` with degree-`i` object `L.X i ⊞ L.X (i - 1)`
and differential `d(x, y) = (d x, x - d y)`. -/
def coneId (L : CochainComplex MetrizableLCA.{u} ℤ) : CochainComplex MetrizableLCA.{u} ℤ where
  X i := L.X i ⊞ L.X (i - 1)
  d i j :=
    if h : i + 1 = j then
      Limits.biprod.desc
        (L.d i j ≫ Limits.biprod.inl +
          eqToHom (congrArg L.X (by omega : i = j - 1)) ≫ Limits.biprod.inr)
        (-(L.d (i - 1) (j - 1) ≫ Limits.biprod.inr))
    else 0
  shape i j hij := by
    have : ¬ (i + 1 = j) := hij
    simp [this]
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    subst hij'; subst hjk'
    simp only [↓reduceDIte]
    apply Limits.biprod.hom_ext'
    · rw [Limits.biprod.inl_desc_assoc, Preadditive.add_comp, Category.assoc,
        Limits.biprod.inl_desc, Category.assoc, Limits.biprod.inr_desc,
        Preadditive.comp_add, Preadditive.comp_neg, ← Category.assoc,
        L.d_comp_d i (i + 1) (i + 1 + 1), zero_comp, zero_add]
      have h1 : eqToHom (congrArg L.X (by omega : i = i + 1 - 1)) ≫
            L.d (i + 1 - 1) (i + 1 + 1 - 1) =
          L.d i (i + 1) ≫ eqToHom (congrArg L.X (by omega : i + 1 = i + 1 + 1 - 1)) := by
        have hsub1 : i + 1 - 1 = i := by omega
        have hsub2 : i + 1 + 1 - 1 = i + 1 := by omega
        simp [hsub1, hsub2]
      rw [← Category.assoc (eqToHom _), h1, Category.assoc,
        add_neg_cancel, Limits.comp_zero]
    · rw [Limits.biprod.inr_desc_assoc, Preadditive.neg_comp, Category.assoc,
        Limits.biprod.inr_desc, Preadditive.comp_neg, neg_neg, ← Category.assoc,
        L.d_comp_d (i - 1) (i + 1 - 1) (i + 1 + 1 - 1), zero_comp, Limits.comp_zero]

/-- Explicit contracting homotopy `h(x, y) = (y, 0)` on `coneId L`. -/
def coneIdContractingHomotopy (L : CochainComplex MetrizableLCA.{u} ℤ) :
    Homotopy (𝟙 (coneId L)) (0 : coneId L ⟶ coneId L) where
  hom i j :=
    if h : j + 1 = i then
      Limits.biprod.snd ≫ eqToHom (congrArg L.X (by omega : i - 1 = j)) ≫ Limits.biprod.inl
    else 0
  zero i j hij := by
    have : ¬ (j + 1 = i) := hij
    simp [this]
  comm i := by
    have hrel1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hrel0 : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
    rw [dNext_eq _ hrel1, prevD_eq _ hrel0]
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
    have h0 : (i - 1) + 1 = i := by omega
    dsimp only [coneId]
    simp only [h0, ↓reduceDIte]
    apply Limits.biprod.hom_ext'
    · simp only [Preadditive.comp_add, Limits.biprod.inl_desc_assoc, Preadditive.add_comp,
        Category.assoc, Limits.biprod.inl_snd_assoc, Limits.biprod.inr_snd_assoc,
        Limits.zero_comp, Limits.comp_zero, zero_add, add_zero, Category.comp_id]
      rw [← Category.assoc,
        show eqToHom (congrArg L.X (by omega : i = i + 1 - 1)) ≫
            eqToHom (congrArg L.X (by omega : i + 1 - 1 = i)) = 𝟙 _ from by simp,
        Category.id_comp]
    · simp only [Preadditive.comp_add, Limits.biprod.inr_desc_assoc, Preadditive.neg_comp,
        Category.assoc, Limits.biprod.inr_snd_assoc, Limits.biprod.inl_desc,
        eqToHom_refl, Category.id_comp, Category.comp_id]
      have hsub' : i + 1 - 1 = i := by omega
      have h_d : ∀ k (hk : k = i),
          L.d (i - 1) k ≫ eqToHom (congrArg L.X hk) = L.d (i - 1) i := by
        rintro _ rfl; simp
      rw [← Category.assoc (L.d (i - 1) (i + 1 - 1)), h_d _ hsub', neg_add_cancel_left]

/-- `coneId L` is unconditionally `exactAcyclicWithCycles`. -/
theorem exactAcyclicWithCycles_coneId (L : CochainComplex MetrizableLCA.{u} ℤ) :
    exactAcyclicWithCycles MetrizableLCA.{u} (coneId L) :=
  MetrizableLCA.exactAcyclicWithCycles_of_contractingHomotopy (coneId L)
    (coneIdContractingHomotopy L)

/-- For any homotopy equivalence `e : HomotopyEquiv K L`, `L` is a retract of `K ⊞ coneId L`. -/
theorem homotopyEquiv_retract_biprod_coneId {K L : CochainComplex MetrizableLCA.{u} ℤ}
    (e : HomotopyEquiv K L) :
    ∃ (s : L ⟶ K ⊞ coneId L) (r : K ⊞ coneId L ⟶ L), s ≫ r = 𝟙 L := by
  let h : Homotopy (e.inv ≫ e.hom) (𝟙 L) := e.homotopyInvHomId
  let α₂ : L ⟶ coneId L :=
    { f := fun i ↦
        Limits.biprod.lift
          (L.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ L.d (i - 1) i)
          (h.hom i (i - 1))
      comm' := fun i j hij ↦ by
        have hij' : i + 1 = j := hij
        subst hij'
        dsimp only [coneId]
        simp only [↓reduceDIte]
        have hsub : i + 1 - 1 = i := by omega
        apply Limits.biprod.hom_ext
        · simp only [Category.assoc, Limits.biprod.lift_fst, Limits.biprod.lift_desc,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
            Preadditive.neg_comp, Limits.biprod.inl_fst, Limits.biprod.inr_fst,
            Limits.comp_zero, Limits.zero_comp, neg_zero, add_zero, zero_add,
            Category.comp_id, L.d_comp_d_assoc]
          have hh_d : ∀ k (hk : k = i),
              h.hom (i + 1) k ≫ L.d k (i + 1) = h.hom (i + 1) i ≫ L.d i (i + 1) := by
            rintro _ rfl; rfl
          rw [hh_d _ hsub]
        · simp only [Category.assoc, Limits.biprod.lift_snd, Limits.biprod.lift_desc,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
            Preadditive.neg_comp, Limits.biprod.inl_snd, Limits.biprod.inr_snd,
            Limits.comp_zero, zero_add, add_zero, Category.comp_id]
          have hd_eq : ∀ k (hk : k = i),
              L.d (i - 1) k = L.d (i - 1) i ≫ eqToHom (congrArg L.X hk.symm) := by
            rintro _ rfl; simp
          have hh_eq : ∀ k (hk : k = i),
              h.hom (i + 1) k = h.hom (i + 1) i ≫ eqToHom (congrArg L.X hk.symm) := by
            rintro _ rfl; simp
          rw [hd_eq _ hsub, hh_eq _ hsub]
          rw [add_neg_cancel_right] }
  let β₂ : coneId L ⟶ L :=
    { f := fun i ↦ (Limits.biprod.fst : L.X i ⊞ L.X (i - 1) ⟶ L.X i)
      comm' := fun i j hij ↦ by
        have hij' : i + 1 = j := hij
        subst hij'
        dsimp only [coneId]
        simp only [↓reduceDIte]
        apply Limits.biprod.hom_ext'
        · rw [Limits.biprod.inl_desc_assoc, Preadditive.add_comp, Category.assoc,
            Category.assoc, Limits.biprod.inl_fst, Limits.biprod.inr_fst,
            Category.comp_id, Limits.comp_zero, add_zero, Limits.biprod.inl_fst_assoc]
        · rw [Limits.biprod.inr_desc_assoc, Preadditive.neg_comp, Category.assoc,
            Limits.biprod.inr_fst, Limits.comp_zero, neg_zero, Limits.biprod.inr_fst_assoc,
            Limits.zero_comp] }
  let s : L ⟶ K ⊞ coneId L := Limits.biprod.lift e.inv (-α₂)
  let r : K ⊞ coneId L ⟶ L := Limits.biprod.desc e.hom β₂
  refine ⟨s, r, ?_⟩
  ext i
  have hcomp : (s ≫ r).f i = (e.inv ≫ e.hom).f i - (α₂ ≫ β₂).f i := by
    have hsr : s ≫ r = e.inv ≫ e.hom - α₂ ≫ β₂ := by
      dsimp only [s, r]
      rw [Limits.biprod.lift_desc, Preadditive.neg_comp, sub_eq_add_neg]
    exact congrArg (fun φ : L ⟶ L ↦ φ.f i) hsr
  rw [hcomp]
  have hαβ : (α₂ ≫ β₂).f i =
      L.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ L.d (i - 1) i := by
    change Limits.biprod.lift _ _ ≫ Limits.biprod.fst = _
    rw [Limits.biprod.lift_fst]
  rw [hαβ]
  have hcomm := h.comm i
  have hrel1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have hrel0 : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
  rw [dNext_eq _ hrel1, prevD_eq _ hrel0] at hcomm
  simp only [HomologicalComplex.id_f] at hcomm ⊢
  rw [hcomm]
  abel_nf

/-- **Unconditional homotopy-equivalence invariance of `exactAcyclicWithCycles` in
`MetrizableLCA.{u}`**: if `K` is exact-acyclic with cycles and `K ≃ₕ L`, then `L` is
exact-acyclic with cycles. -/
theorem exactAcyclicWithCycles_of_homotopyEquiv {K L : CochainComplex MetrizableLCA.{u} ℤ}
    (e : HomotopyEquiv K L) (hK : exactAcyclicWithCycles MetrizableLCA.{u} K) :
    exactAcyclicWithCycles MetrizableLCA.{u} L := by
  obtain ⟨s, r, hsr⟩ := homotopyEquiv_retract_biprod_coneId e
  have hM : exactAcyclicWithCycles MetrizableLCA.{u} (K ⊞ coneId L) :=
    MetrizableLCA.exactAcyclicWithCycles_biprod K (coneId L) hK (exactAcyclicWithCycles_coneId L)
  exact exactAcyclicWithCycles_of_retract s r hsr hM

/-- **Unconditional `hIso`**: `exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}` is closed
under isomorphisms in the homotopy category `K(MetrizableLCA.{0})`. -/
instance exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms :
    (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).IsClosedUnderIsomorphisms :=
  exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms_of_homotopyEquivInvariance
    MetrizableLCA.{0}
    ⟨fun e hK ↦ exactAcyclicWithCycles_of_homotopyEquiv e hK⟩

/-- **Unconditional `2`-of-`3` for `CorrectedWeakEquivalence`**. -/
theorem correctedWeakEquivalence_hasTwoOutOfThreeProperty_unconditional :
    CorrectedWeakEquivalence.HasTwoOutOfThreeProperty :=
  correctedWeakEquivalence_hasTwoOutOfThreeProperty
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms

/-- **Unconditional equality `GeneratedWeakEquivalence = CorrectedWeakEquivalence`**. -/
theorem generatedWeakEquivalence_eq_correctedWeakEquivalence_unconditional :
    GeneratedWeakEquivalence = CorrectedWeakEquivalence :=
  generatedWeakEquivalence_eq_correctedWeakEquivalence
    exactAcyclicWithCyclesHomotopyObject_isClosedUnderIsomorphisms

/-- **Unconditional equality of `CorrectedWeakEquivalence` with the homotopy-pulled-back
weak-equivalence class** on `ComplexCategory`. -/
theorem boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_unconditional :
    boundedExactWeakEquivalenceWithCycles MetrizableLCA.{0} =
      boundedHomotopyExactWeakEquivalenceWithCycles MetrizableLCA.{0} :=
  boundedExactWeakEquivalenceWithCycles_eq_boundedHomotopyWithCycles_of_isoClosed MetrizableLCA.{0}

/-- **Unconditional equality of `CorrectedWeakEquivalence` with `trW.inverseImage`** along
`BoundedComplexCategory.homotopyQuotient`. -/
theorem boundedExactWeakEquivalenceWithCycles_eq_exactAcyclicWithCyclesHomotopy_trW_inverseImage_unconditional :
    boundedExactWeakEquivalenceWithCycles MetrizableLCA.{0} =
      (exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}).trW.inverseImage
        (BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}) :=
  boundedExactWeakEquivalenceWithCycles_eq_exactAcyclicWithCyclesHomotopy_trW_inverseImage
    MetrizableLCA.{0}

end UnconditionalExactAcyclicHomotopyInvariance

/-! ## Section 2: Unconditional Gap 2 Closure for Under-Slice & Over-Slice Fibrant Replacements -/

section UnderSliceAndOverSliceGap2Discharged

/-- **Unconditional Gap 2 closure for direct-DG under-slices**:
for every vertex `K` of `directDGHomotopyCoherentNerveQCat`, the canonical comparison
`directDGUnderSliceOverLComparison K` from the small-object left-fibrant replacement
`directDGUnderSliceOverLReplacement K` to `edgeSourceFiber L (ell K)` is a bicategorical
equivalence both on total spaces and on every fiber over `b : L _⦋0⦌`. -/
theorem directDGUnderSliceOverLComparison_isBicategoricalEquivalence_and_fiberwise
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    letI : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    letI : SSet.Quasicategory (directDGUnderSliceOverLReplacement K) :=
      quasicategory_of_leftFibration (directDGUnderSliceOverLReplacementProj K)
    letI : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    IsBicategoricalEquivalence
        (ObjectProperty.homMk (directDGUnderSliceOverLComparison K) :
          (⟨directDGUnderSliceOverLReplacement K, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K), inferInstance⟩) ∧
      ∀ b : directDGEquivalenceForcingQCat.obj _⦋0⦌,
        letI : LeftFibration (pullback.snd (directDGUnderSliceOverLReplacementProj K)
            (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          leftFibration_of_isPullback
            (IsPullback.of_hasPullback (directDGUnderSliceOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj b)).flip
        letI : LeftFibration (pullback.snd
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
            (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          leftFibration_of_isPullback
            (IsPullback.of_hasPullback
              (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
              (endpointVertex directDGEquivalenceForcingQCat.obj b)).flip
        letI : SSet.Quasicategory
            (pullback (directDGUnderSliceOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          quasicategory_of_leftFibration
            (pullback.snd (directDGUnderSliceOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj b))
        letI : SSet.Quasicategory
            (pullback
              (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
              (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          quasicategory_of_leftFibration
            (pullback.snd
              (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
              (endpointVertex directDGEquivalenceForcingQCat.obj b))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift
              (pullback.fst (directDGUnderSliceOverLReplacementProj K)
                (endpointVertex directDGEquivalenceForcingQCat.obj b) ≫
                directDGUnderSliceOverLComparison K)
              (pullback.snd (directDGUnderSliceOverLReplacementProj K)
                (endpointVertex directDGEquivalenceForcingQCat.obj b))
              (by
                rw [Category.assoc, directDGUnderSliceOverLComparison_comp_target,
                  pullback.condition])) :
            (⟨pullback (directDGUnderSliceOverLReplacementProj K)
                (endpointVertex directDGEquivalenceForcingQCat.obj b), inferInstance⟩ :
                SSet.QCat.{1}) ⟶
              ⟨pullback
                (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                  (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
                (endpointVertex directDGEquivalenceForcingQCat.obj b), inferInstance⟩) :=
  underSliceLeftFibrantReplacement_isBicategoricalEquivalence
    (A := directDGHomotopyCoherentNerveQCat) (L := directDGEquivalenceForcingQCat)
    directDGCoherentNerveToLocalizedQCatMap.hom K
    (directDGUnderSliceOverLReplacementProj K)
    (directDGUnderSliceToOverLReplacement K)
    (directDGUnderSliceToOverLReplacement_leftAnodyne K)
    (directDGUnderSliceOverLComparison K)
    (directDGUnderSliceOverLComparison_comp_target K)
    (directDGUnderSliceToOverLReplacement_comp_comparison K)

/-- **Direct-DG Under-Slice Localization from Gap 1 alone**:
discharges Gap 2 unconditionally via
`directDGUnderSliceOverLComparison_isBicategoricalEquivalence_and_fiberwise`, leaving only
`hjA` (`IsWLocalizationEquivalence` for `directDGUnderSliceToPullbackReplacement K`). -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_pullbackReplacement_isWLocalizationEquivalence
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (hjA : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (pullbackEdgeMarkingAlong
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (directDGUnderSliceOverLReplacementProj K))
        directDGQCatEdgeMarking)
      (directDGUnderSliceToPullbackReplacement K)
      (fun e he ↦ by
        change directDGQCatEdgeMarking.marked
          ((directDGUnderSliceToPullbackReplacement K ≫ pullback.fst _ _).app (op ⦋1⦌) e)
        rw [directDGUnderSliceToPullbackReplacement, pullback.lift_fst]; exact he)) :
    have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K), inferInstance⟩) := by
  refine directDG_edgeSourceFiberMap_mappingLocalization_of_overLReplacement K hjA (fun b ↦ ?_)
  exact (directDGUnderSliceOverLComparison_isBicategoricalEquivalence_and_fiberwise K).2
    (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b)

/-- **Unconditional Gap 2 closure for direct-DG over-slices (`overSliceOpMap`)**:
for every vertex `K` of `directDGHomotopyCoherentNerveQCat`, the canonical comparison
`directDGOverSliceOpOverLComparison K` from the small-object right-fibrant replacement
`directDGOverSliceOpOverLReplacement K` to `overSliceObj L (ell K)` is a bicategorical
equivalence both on total spaces and on every fiber over `b : L _⦋0⦌`. -/
theorem directDGOverSliceOpOverLComparison_isBicategoricalEquivalence_and_fiberwise
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    letI : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    letI : RightFibration
        (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
      rightFibration_overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)
    letI : SSet.Quasicategory (directDGOverSliceOpOverLReplacement K) :=
      quasicategory_of_rightFibration (directDGOverSliceOpOverLReplacementProj K)
    letI : SSet.Quasicategory
        (overSliceObj directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
      quasicategory_of_rightFibration
        (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    IsBicategoricalEquivalence
        (ObjectProperty.homMk (directDGOverSliceOpOverLComparison K) :
          (⟨directDGOverSliceOpOverLReplacement K, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨overSliceObj directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K), inferInstance⟩) ∧
      ∀ b : directDGEquivalenceForcingQCat.obj _⦋0⦌,
        letI : RightFibration (pullback.snd (directDGOverSliceOpOverLReplacementProj K)
            (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          rightFibration_of_isPullback
            (IsPullback.of_hasPullback (directDGOverSliceOpOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj b)).flip
        letI : RightFibration (pullback.snd
            (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
            (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          rightFibration_of_isPullback
            (IsPullback.of_hasPullback
              (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
              (endpointVertex directDGEquivalenceForcingQCat.obj b)).flip
        letI : SSet.Quasicategory
            (pullback (directDGOverSliceOpOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          quasicategory_of_rightFibration
            (pullback.snd (directDGOverSliceOpOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj b))
        letI : SSet.Quasicategory
            (pullback
              (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
              (endpointVertex directDGEquivalenceForcingQCat.obj b)) :=
          quasicategory_of_rightFibration
            (pullback.snd
              (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
              (endpointVertex directDGEquivalenceForcingQCat.obj b))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift
              (pullback.fst (directDGOverSliceOpOverLReplacementProj K)
                (endpointVertex directDGEquivalenceForcingQCat.obj b) ≫
                directDGOverSliceOpOverLComparison K)
              (pullback.snd (directDGOverSliceOpOverLReplacementProj K)
                (endpointVertex directDGEquivalenceForcingQCat.obj b))
              (by
                rw [Category.assoc]
                have hcomp : directDGOverSliceOpOverLComparison K ≫
                    overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
                      (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K) =
                    directDGOverSliceOpOverLReplacementProj K := by
                  dsimp only [directDGOverSliceOpOverLComparison, directDGOverSliceOpOverLReplacementProj]
                  exact rightFibrantReplacementLift_comp_proj _ _ _ _
                rw [hcomp]
                exact pullback.condition)) :
            (⟨pullback (directDGOverSliceOpOverLReplacementProj K)
                (endpointVertex directDGEquivalenceForcingQCat.obj b), inferInstance⟩ :
                SSet.QCat.{1}) ⟶
              ⟨pullback
                (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
                  (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
                (endpointVertex directDGEquivalenceForcingQCat.obj b), inferInstance⟩) := by
  have hjR : UnderSliceBasepointAnodyne.rightAnodyneExtensions
      (directDGOverSliceOpToOverLReplacement K) := by
    have h1 : UnderSliceFibrantReplacement.rightAnodyneExtensions
        (directDGOverSliceOpToOverLReplacement K) :=
      toRightFibrantReplacement_rightAnodyne _
    exact fun {X Y} p hp ↦ h1 p hp
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : RightFibration
      (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
    rightFibration_overSliceEdgeSourceProjection _ _
  exact overSliceRightFibrantReplacement_isBicategoricalEquivalence
    (A := directDGHomotopyCoherentNerveQCat) (L := directDGEquivalenceForcingQCat)
    directDGCoherentNerveToLocalizedQCatMap.hom K
    (directDGOverSliceOpOverLReplacementProj K)
    (directDGOverSliceOpToOverLReplacement K) hjR
    (directDGOverSliceOpOverLComparison K)
    (by
      dsimp only [directDGOverSliceOpOverLComparison, directDGOverSliceOpOverLReplacementProj]
      exact rightFibrantReplacementLift_comp_proj _ _ _ _)
    (by
      dsimp only [directDGOverSliceOpOverLComparison, directDGOverSliceOpToOverLReplacement]
      exact toRightFibrantReplacement_comp_lift _ _ _ _)

end UnderSliceAndOverSliceGap2Discharged

/-! ## Section 3: Under-Slice Left-Roof & Calculus-of-Fractions Factorization Bridge -/

section UnderSliceLeftRoofCalculusOfFractions

private lemma kanComplex_stdSimplex0_uscf : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := toDeltaZero L
    fac_left := by ext
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

/-- **Direct-DG Under-Slice Localization via Left-Roof Factorization**:
given that `underSliceLeftRoof` (for `directDGHomotopyCoherentNerveQCat` and
`directDGQCatEdgeMarking`) projects to `directDGHomotopyCoherentNerveQCat` by a `LeftFibration`
`π` agreeing with `underSliceLeftRoofMarking`, and factors `vfEdgeSourceFiberToTargetPullback K`
via a fiberwise bicategorical equivalence `ψ`, then `edgeSourceFiberMap ell K` satisfies
`MappingQuasicategoryLocalizationProperty`.

The first-stage `IsWLocalizationEquivalence` hypothesis on `edgeSourceFiberToUnderSliceLeftRoof`
is discharged **unconditionally** via `edgeSourceFiberToUnderSliceLeftRoof_isWLocalizationEquivalence`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_leftRoof_factorization
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (π : underSliceLeftRoof directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K ⟶
      directDGHomotopyCoherentNerveQCat.obj)
    [LeftFibration π]
    (hπ_inc : edgeSourceFiberToUnderSliceLeftRoof
        directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K ≫ π =
      edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    (hπ_mark : pullbackEdgeMarkingAlong π directDGQCatEdgeMarking =
      underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K)
    (ψ : underSliceLeftRoof directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K ⟶
      pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
    (hψq : ψ ≫ pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) = π)
    (hfac : vfEdgeSourceFiberToTargetPullback K =
      edgeSourceFiberToUnderSliceLeftRoof
        directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K ≫ ψ)
    (hfib : ∀ b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌,
      have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
        directDGEquivalenceForcingQCat.property
      have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.KanComplex (Δ[0] : SSet.{1}) := kanComplex_stdSimplex0_uscf
      have : LeftFibration (pullback.snd π
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback π
            (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)).flip
      have : LeftFibration (pullback.snd
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback _
            (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)).flip
      have : SSet.KanComplex (pullback π
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        kanComplex_of_leftFibration
          (pullback.snd π (endpointVertex directDGHomotopyCoherentNerveQCat.obj b))
      have : SSet.KanComplex (pullback
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
          (endpointVertex directDGHomotopyCoherentNerveQCat.obj b)) :=
        kanComplex_of_leftFibration
          (pullback.snd
            (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom _)
            (endpointVertex directDGHomotopyCoherentNerveQCat.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst π (endpointVertex directDGHomotopyCoherentNerveQCat.obj b) ≫ ψ)
            (pullback.snd π (endpointVertex directDGHomotopyCoherentNerveQCat.obj b))
            (by rw [Category.assoc, hψq, pullback.condition])) :
          (⟨pullback π (endpointVertex directDGHomotopyCoherentNerveQCat.obj b),
              inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback
              (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
                (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                  (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
              (endpointVertex directDGHomotopyCoherentNerveQCat.obj b), inferInstance⟩)) :
    have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K), inferInstance⟩) := by
  have hj_raw := (edgeSourceFiberToUnderSliceLeftRoof_isWLocalizationEquivalence
    directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K).1
  have hj : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (pullbackEdgeMarkingAlong π directDGQCatEdgeMarking)
      (edgeSourceFiberToUnderSliceLeftRoof
        directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K)
      (fun e he ↦ by
        change directDGQCatEdgeMarking.marked
          ((edgeSourceFiberToUnderSliceLeftRoof
            directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K ≫ π).app (op ⦋1⦌) e)
        rw [hπ_inc]; exact he) := by
    convert hj_raw using 1
  exact directDG_edgeSourceFiberMap_mappingLocalization_of_leftFibration_factorization
    K π (edgeSourceFiberToUnderSliceLeftRoof
      directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking K)
    ψ hπ_inc hψq hfac hj hfib

end UnderSliceLeftRoofCalculusOfFractions

end UnderSliceCalculusOfFractions
end Infinity
end LeanLCAExactChallenge
