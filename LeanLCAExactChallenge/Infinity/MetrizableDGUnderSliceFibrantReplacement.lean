/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import LeanLCAExactChallenge.Infinity.MetrizableDGCalculusOfFractions
import LeanLCAExactChallenge.Infinity.MetrizableDGRightRoofBaseChange
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberClosure
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationBisimplicialBridge
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing

/-!
# Under-Slice & Over-Slice Left/Right Fibration Fibrant Replacement (Cisinski Prop. 7.1.10 / 7.2.15)

This file establishes the functorial small-object left-fibration and right-fibration factorizations
in `SSet` and applies them to the Cisinski Prop. 7.1.10 / 7.2.15 under-slice and over-slice
localization architecture for `directDGHomotopyCoherentNerveQCat`:

1. **Section 1 (`LeftRightFibrationSmallObjectFactorization`)**:
   - Proves `HasSmallObjectArgument leftHornInclusions` and `HasSmallObjectArgument rightHornInclusions`
     (via `Cardinal.aleph0` and finite presentability of horns in `SSet`).
   - Constructs functorial factorizations `leftFibrationFactorization` (`leftAnodyneExtensions` /
     `leftFibrations`) and `rightFibrationFactorization` (`rightAnodyneExtensions` /
     `rightFibrations`), together with `leftFibrantReplacement`, `leftFibrantReplacementLift`,
     `rightFibrantReplacement`, and `rightFibrantReplacementLift`.
2. **Section 2 (`LeftFibrationFactorizationLocalizationCriteria`)**:
   - Proves `pullbackFiberIso`: the vertex fiber over `a : A` of a pulled-back morphism
     `pullback ell q ⟶ A` is canonically isomorphic to the vertex fiber of `q` over `ell a : L`.
   - Proves `isWLocalizationEquivalence_of_leftFibration_factorization`,
     `isWLocalizationEquivalence_of_leftFibrantReplacement_fiberwise`, and
     `isWLocalizationEquivalence_of_pullback_leftFibration_factorization`: any factorization
     `Φ = j ≫ ψ` over `B` through a `LeftFibration` with `j` a `W`-localization equivalence and
     `ψ` a fiberwise bicategorical equivalence implies `IsWLocalizationEquivalence Φ`.
3. **Section 3 (`DirectDGUnderSliceFibrantReplacement`)**:
   - Constructs the canonical left-fibrant replacement `directDGUnderSliceOverLReplacement K` of
     `edgeSourceFiberTarget A K ≫ ell : edgeSourceFiber A K ⟶ L` and its pullback
     `directDGUnderSlicePullbackReplacement K` over `A`, proving the exact factorization
     `vfEdgeSourceFiberToTargetPullback K = directDGUnderSliceToPullbackReplacement K ≫ directDGUnderSlicePullbackComparison K`.
   - Wires `isWLocalizationEquivalence_of_leftFibration_factorization` and
     `isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise` into
     `directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback_isWLocalizationEquivalence`.
   - Constructs the dual over-slice right-fibration replacement `directDGOverSliceOverLReplacement K`
     and its pulled-back replacement over `A`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity
namespace UnderSliceFibrantReplacement

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MorphismProperty Opposite
open Simplicial
open scoped Bicategory MonoidalClosed SSet.modelCategoryQuillen
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure

/-! ## Section 1: Functorial Left-Fibration & Right-Fibration Factorization -/

section LeftRightFibrationSmallObjectFactorization

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

lemma leftHornInclusions_eq_iSup :
    leftHornInclusions.{u} =
      ⨆ (n : ℕ), MorphismProperty.ofHoms.{u}
        (fun p : { p : Fin (n + 2) // p < Fin.last (n + 1) } ↦ Λ[n + 1, p.1].ι) := by
  ext X Y f
  simp only [MorphismProperty.iSup_iff, MorphismProperty.ofHoms_iff]
  constructor
  · rintro ⟨i, hn⟩
    exact ⟨_, ⟨i, hn⟩, rfl⟩
  · rintro ⟨n, ⟨i, hn⟩, h⟩
    cases h
    exact ⟨i, hn⟩

instance isSmall_leftHornInclusions :
    MorphismProperty.IsSmall.{u} leftHornInclusions.{u} := by
  rw [leftHornInclusions_eq_iSup]
  have (n : ℕ) : MorphismProperty.IsSmall.{u}
      (MorphismProperty.ofHoms.{u}
        fun p : { p : Fin (n + 2) // p < Fin.last (n + 1) } ↦ Λ[n + 1, p.1].ι) :=
    isSmall_ofHoms ..
  exact isSmall_iSup _

instance isCardinalForSmallObjectArgument_leftHornInclusions :
    IsCardinalForSmallObjectArgument leftHornInclusions.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [leftHornInclusions_eq_iSup, MorphismProperty.iSup_iff,
        MorphismProperty.ofHoms_iff] at hi
      obtain ⟨n, ⟨p, _⟩, h⟩ := hi
      cases h
      infer_instance
    infer_instance

instance hasSmallObjectArgument_leftHornInclusions :
    HasSmallObjectArgument.{u} leftHornInclusions.{u} where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- Functorial small-object factorization into `(leftAnodyneExtensions, leftFibrations)`. -/
def leftFibrationFactorization :
    FunctorialFactorizationData leftAnodyneExtensions.{u} leftFibrations.{u} :=
  functorialFactorizationData leftHornInclusions.rlp.llp leftHornInclusions.rlp

/-- The intermediate object of the functorial left-fibration factorization of `p : X ⟶ B`. -/
abbrev leftFibrantReplacement {X B : SSet.{u}} (p : X ⟶ B) : SSet.{u} :=
  leftFibrationFactorization.Z.obj (Arrow.mk p)

/-- The left-anodyne unit `X ⟶ leftFibrantReplacement p`. -/
def toLeftFibrantReplacement {X B : SSet.{u}} (p : X ⟶ B) :
    X ⟶ leftFibrantReplacement p :=
  leftFibrationFactorization.i.app (Arrow.mk p)

/-- The left-fibration projection `leftFibrantReplacement p ⟶ B`. -/
def leftFibrantReplacementProj {X B : SSet.{u}} (p : X ⟶ B) :
    leftFibrantReplacement p ⟶ B :=
  leftFibrationFactorization.p.app (Arrow.mk p)

lemma toLeftFibrantReplacement_leftAnodyne {X B : SSet.{u}} (p : X ⟶ B) :
    leftAnodyneExtensions (toLeftFibrantReplacement p) :=
  leftFibrationFactorization.hi (Arrow.mk p)

instance leftFibrantReplacementProj_leftFibration {X B : SSet.{u}} (p : X ⟶ B) :
    LeftFibration (leftFibrantReplacementProj p) :=
  ⟨leftFibrationFactorization.hp (Arrow.mk p)⟩

@[simp]
lemma toLeftFibrantReplacement_comp_proj {X B : SSet.{u}} (p : X ⟶ B) :
    toLeftFibrantReplacement p ≫ leftFibrantReplacementProj p = p :=
  NatTrans.congr_app leftFibrationFactorization.fac (Arrow.mk p)

instance quasicategory_leftFibrantReplacement {X B : SSet.{u}} [SSet.Quasicategory B]
    (p : X ⟶ B) :
    SSet.Quasicategory (leftFibrantReplacement p) :=
  quasicategory_of_leftFibration (leftFibrantReplacementProj p)

/-- Canonical diagonal lift from `leftFibrantReplacement p` into any `LeftFibration q : Y ⟶ B`
receiving a morphism `Φ : X ⟶ Y` over `B`. -/
def leftFibrantReplacementLift {X Y B : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) [LeftFibration q]
    (Φ : X ⟶ Y) (hΦ : Φ ≫ q = p) :
    leftFibrantReplacement p ⟶ Y :=
  have : HasLiftingProperty (toLeftFibrantReplacement p) q :=
    leftAnodyneExtensions_hasLiftingProperty (toLeftFibrantReplacement_leftAnodyne p)
  CommSq.lift (CommSq.mk (by rw [toLeftFibrantReplacement_comp_proj, hΦ] :
    toLeftFibrantReplacement p ≫ leftFibrantReplacementProj p = Φ ≫ q).symm)

@[simp]
lemma toLeftFibrantReplacement_comp_lift {X Y B : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B)
    [LeftFibration q] (Φ : X ⟶ Y) (hΦ : Φ ≫ q = p) :
    toLeftFibrantReplacement p ≫ leftFibrantReplacementLift p q Φ hΦ = Φ := by
  have : HasLiftingProperty (toLeftFibrantReplacement p) q :=
    leftAnodyneExtensions_hasLiftingProperty (toLeftFibrantReplacement_leftAnodyne p)
  dsimp only [leftFibrantReplacementLift]
  exact CommSq.fac_left _

@[simp]
lemma leftFibrantReplacementLift_comp_proj {X Y B : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B)
    [LeftFibration q] (Φ : X ⟶ Y) (hΦ : Φ ≫ q = p) :
    leftFibrantReplacementLift p q Φ hΦ ≫ q = leftFibrantReplacementProj p := by
  have : HasLiftingProperty (toLeftFibrantReplacement p) q :=
    leftAnodyneExtensions_hasLiftingProperty (toLeftFibrantReplacement_leftAnodyne p)
  dsimp only [leftFibrantReplacementLift]
  exact CommSq.fac_right _

/-! ### Dual Right-Fibration Small-Object Factorization -/

/-- Right anodyne extensions: morphisms with the LLP against all right fibrations. -/
abbrev rightAnodyneExtensions : MorphismProperty SSet.{u} :=
  rightFibrations.{u}.llp

lemma rightAnodyneExtensions_hasLiftingProperty {A B X Y : SSet.{u}}
    {i : A ⟶ B} {p : X ⟶ Y} (hi : rightAnodyneExtensions i) [RightFibration p] :
    HasLiftingProperty i p :=
  hi p RightFibration.mem

lemma rightHornInclusions_eq_iSup :
    rightHornInclusions.{u} =
      ⨆ (n : ℕ), MorphismProperty.ofHoms.{u}
        (fun p : { p : Fin (n + 2) // 0 < p } ↦ Λ[n + 1, p.1].ι) := by
  ext X Y f
  simp only [MorphismProperty.iSup_iff, MorphismProperty.ofHoms_iff]
  constructor
  · rintro ⟨i, h0⟩
    exact ⟨_, ⟨i, h0⟩, rfl⟩
  · rintro ⟨n, ⟨i, h0⟩, h⟩
    cases h
    exact ⟨i, h0⟩

instance isSmall_rightHornInclusions :
    MorphismProperty.IsSmall.{u} rightHornInclusions.{u} := by
  rw [rightHornInclusions_eq_iSup]
  have (n : ℕ) : MorphismProperty.IsSmall.{u}
      (MorphismProperty.ofHoms.{u}
        fun p : { p : Fin (n + 2) // 0 < p } ↦ Λ[n + 1, p.1].ι) :=
    isSmall_ofHoms ..
  exact isSmall_iSup _

instance isCardinalForSmallObjectArgument_rightHornInclusions :
    IsCardinalForSmallObjectArgument rightHornInclusions.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [rightHornInclusions_eq_iSup, MorphismProperty.iSup_iff,
        MorphismProperty.ofHoms_iff] at hi
      obtain ⟨n, ⟨p, _⟩, h⟩ := hi
      cases h
      infer_instance
    infer_instance

instance hasSmallObjectArgument_rightHornInclusions :
    HasSmallObjectArgument.{u} rightHornInclusions.{u} where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- Functorial small-object factorization into `(rightAnodyneExtensions, rightFibrations)`. -/
def rightFibrationFactorization :
    FunctorialFactorizationData rightAnodyneExtensions.{u} rightFibrations.{u} :=
  functorialFactorizationData rightHornInclusions.rlp.llp rightHornInclusions.rlp

/-- The intermediate object of the functorial right-fibration factorization of `p : X ⟶ B`. -/
abbrev rightFibrantReplacement {X B : SSet.{u}} (p : X ⟶ B) : SSet.{u} :=
  rightFibrationFactorization.Z.obj (Arrow.mk p)

/-- The right-anodyne unit `X ⟶ rightFibrantReplacement p`. -/
def toRightFibrantReplacement {X B : SSet.{u}} (p : X ⟶ B) :
    X ⟶ rightFibrantReplacement p :=
  rightFibrationFactorization.i.app (Arrow.mk p)

/-- The right-fibration projection `rightFibrantReplacement p ⟶ B`. -/
def rightFibrantReplacementProj {X B : SSet.{u}} (p : X ⟶ B) :
    rightFibrantReplacement p ⟶ B :=
  rightFibrationFactorization.p.app (Arrow.mk p)

lemma toRightFibrantReplacement_rightAnodyne {X B : SSet.{u}} (p : X ⟶ B) :
    rightAnodyneExtensions (toRightFibrantReplacement p) :=
  rightFibrationFactorization.hi (Arrow.mk p)

instance rightFibrantReplacementProj_rightFibration {X B : SSet.{u}} (p : X ⟶ B) :
    RightFibration (rightFibrantReplacementProj p) :=
  ⟨rightFibrationFactorization.hp (Arrow.mk p)⟩

@[simp]
lemma toRightFibrantReplacement_comp_proj {X B : SSet.{u}} (p : X ⟶ B) :
    toRightFibrantReplacement p ≫ rightFibrantReplacementProj p = p :=
  NatTrans.congr_app rightFibrationFactorization.fac (Arrow.mk p)

/-- Canonical diagonal lift from `rightFibrantReplacement p` into any `RightFibration q : Y ⟶ B`
receiving a morphism `Φ : X ⟶ Y` over `B`. -/
def rightFibrantReplacementLift {X Y B : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) [RightFibration q]
    (Φ : X ⟶ Y) (hΦ : Φ ≫ q = p) :
    rightFibrantReplacement p ⟶ Y :=
  have : HasLiftingProperty (toRightFibrantReplacement p) q :=
    rightAnodyneExtensions_hasLiftingProperty (toRightFibrantReplacement_rightAnodyne p)
  CommSq.lift (CommSq.mk (by rw [toRightFibrantReplacement_comp_proj, hΦ] :
    toRightFibrantReplacement p ≫ rightFibrantReplacementProj p = Φ ≫ q).symm)

@[simp]
lemma toRightFibrantReplacement_comp_lift {X Y B : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B)
    [RightFibration q] (Φ : X ⟶ Y) (hΦ : Φ ≫ q = p) :
    toRightFibrantReplacement p ≫ rightFibrantReplacementLift p q Φ hΦ = Φ := by
  have : HasLiftingProperty (toRightFibrantReplacement p) q :=
    rightAnodyneExtensions_hasLiftingProperty (toRightFibrantReplacement_rightAnodyne p)
  dsimp only [rightFibrantReplacementLift]
  exact CommSq.fac_left _

@[simp]
lemma rightFibrantReplacementLift_comp_proj {X Y B : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B)
    [RightFibration q] (Φ : X ⟶ Y) (hΦ : Φ ≫ q = p) :
    rightFibrantReplacementLift p q Φ hΦ ≫ q = rightFibrantReplacementProj p := by
  have : HasLiftingProperty (toRightFibrantReplacement p) q :=
    rightAnodyneExtensions_hasLiftingProperty (toRightFibrantReplacement_rightAnodyne p)
  dsimp only [rightFibrantReplacementLift]
  exact CommSq.fac_right _

end LeftRightFibrationSmallObjectFactorization

/-! ## Section 2: Left-Fibration Factorization & Fiberwise Localization Criteria -/

section LeftFibrationFactorizationLocalizationCriteria

private lemma kanComplex_stdSimplex0 : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

private lemma endpointVertex_comp {A L : SSet.{u}} (ell : A ⟶ L) (a : A _⦋0⦌) :
    endpointVertex A a ≫ ell = endpointVertex L (ell.app (op ⦋0⦌) a) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  change ell.app U (A.map (SimplexCategory.const U.unop ⦋0⦌ 0).op a) =
    L.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ell.app (op ⦋0⦌) a)
  exact NatTrans.naturality_apply ell (SimplexCategory.const U.unop ⦋0⦌ 0).op a

/-- Canonical fiber isomorphism for a pulled-back morphism: for `ell : A ⟶ L`, `q : Y ⟶ L`,
and `a : A _⦋0⦌`, the vertex fiber of `pullback.fst ell q` over `a` is canonically isomorphic
to the vertex fiber of `q` over `ell a`. -/
def pullbackFiberIso {A L Y : SSet.{u}} (ell : A ⟶ L) (q : Y ⟶ L) (a : A _⦋0⦌) :
    pullback (pullback.fst ell q) (endpointVertex A a) ≅
      pullback q (endpointVertex L (ell.app (op ⦋0⦌) a)) where
  hom :=
    pullback.lift
      (pullback.fst (pullback.fst ell q) (endpointVertex A a) ≫ pullback.snd ell q)
      (pullback.snd (pullback.fst ell q) (endpointVertex A a))
      (by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, endpointVertex_comp])
  inv :=
    pullback.lift
      (pullback.lift
        (pullback.snd q (endpointVertex L (ell.app (op ⦋0⦌) a)) ≫ endpointVertex A a)
        (pullback.fst q (endpointVertex L (ell.app (op ⦋0⦌) a)))
        (by rw [Category.assoc, endpointVertex_comp, ← pullback.condition]))
      (pullback.snd q (endpointVertex L (ell.app (op ⦋0⦌) a)))
      (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [pullback.condition]
    · simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

lemma pullbackFiberIso_natural {A L E Y : SSet.{u}} (ell : A ⟶ L)
    (π : E ⟶ L) (q : Y ⟶ L) (ψ : E ⟶ Y) (hψ : ψ ≫ q = π) (a : A _⦋0⦌) :
    let ψA : pullback ell π ⟶ pullback ell q :=
      pullback.lift (pullback.fst ell π) (pullback.snd ell π ≫ ψ)
        (by rw [Category.assoc, hψ, pullback.condition])
    pullback.lift (pullback.fst (pullback.fst ell π) (endpointVertex A a) ≫ ψA)
      (pullback.snd (pullback.fst ell π) (endpointVertex A a))
      (by rw [Category.assoc, pullback.lift_fst, pullback.condition]) ≫
      (pullbackFiberIso ell q a).hom =
    (pullbackFiberIso ell π a).hom ≫
      pullback.lift (pullback.fst π (endpointVertex L (ell.app (op ⦋0⦌) a)) ≫ ψ)
        (pullback.snd π (endpointVertex L (ell.app (op ⦋0⦌) a)))
        (by rw [Category.assoc, hψ, pullback.condition]) := by
  intro ψA
  apply pullback.hom_ext <;> simp [pullbackFiberIso, ψA]

/-- **General Left-Fibration Factorization Localization Theorem (Cisinski Prop. 7.1.10 / 7.2.15)**:
let `q : Y ⟶ B` be a `LeftFibration` over a quasicategory `B` with edge marking `W`, and let
`Φ : X ⟶ Y` factor over `B` as `Φ = j ≫ ψ` through an intermediate `LeftFibration π : E ⟶ B`
(`ψ ≫ q = π`). If `j` is an `IsWLocalizationEquivalence` (for the pulled-back markings) and `ψ`
induces bicategorical equivalences on all vertex fibers over `b : B _⦋0⦌`, then `Φ` is an
`IsWLocalizationEquivalence`. -/
theorem isWLocalizationEquivalence_of_leftFibration_factorization
    {X E Y : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (pX : X ⟶ B.obj) (π : E ⟶ B.obj) (q : Y ⟶ B.obj)
    [LeftFibration π] [LeftFibration q]
    (Φ : X ⟶ Y) (j : X ⟶ E) (ψ : E ⟶ Y)
    (hjp : j ≫ π = pX) (hψq : ψ ≫ q = π) (hfac : Φ = j ≫ ψ)
    (hj : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong pX W)
      (pullbackEdgeMarkingAlong π W)
      j (fun e he ↦ by
        change W.marked ((j ≫ π).app (op ⦋1⦌) e)
        rw [hjp]; exact he))
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
      have : LeftFibration (pullback.snd π (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback π (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd q (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback q (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback π (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd π (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback q (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd q (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst π (endpointVertex B.obj b) ≫ ψ)
            (pullback.snd π (endpointVertex B.obj b))
            (by rw [Category.assoc, hψq, pullback.condition])) :
          (⟨pullback π (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback q (endpointVertex B.obj b), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong pX W)
      (pullbackEdgeMarkingAlong q W)
      Φ (fun e he ↦ by
        change W.marked ((Φ ≫ q).app (op ⦋1⦌) e)
        rw [hfac, Category.assoc, hψq, hjp]; exact he) := by
  have hψm : ∀ e : E _⦋1⦌,
      (pullbackEdgeMarkingAlong π W).marked e →
        (pullbackEdgeMarkingAlong q W).marked (ψ.app (op ⦋1⦌) e) := by
    intro e he
    change W.marked ((ψ ≫ q).app (op ⦋1⦌) e)
    rw [hψq]; exact he
  have hψ_eq : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong π W)
      (pullbackEdgeMarkingAlong q W)
      ψ hψm :=
    isWLocalizationEquivalence_of_leftFibration_fiberwise π q ψ hψq W hψm hfib
  intro Q
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong pX W)
        (WY := pullbackEdgeMarkingAlong q W)
        Φ (fun e he ↦ by
          change W.marked ((Φ ≫ q).app (op ⦋1⦌) e)
          rw [hfac, Category.assoc, hψq, hjp]; exact he) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong π W)
        (WY := pullbackEdgeMarkingAlong q W) ψ hψm Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong pX W)
        (WY := pullbackEdgeMarkingAlong π W)
        j (fun e he ↦ by
          change W.marked ((j ≫ π).app (op ⦋1⦌) e)
          rw [hjp]; exact he) Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong pX W) Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι,
      ← hfac]
  rw [hcomp]
  exact (hψ_eq Q).comp (hj Q)

/-- **Canonical Small-Object Left-Fibrant Replacement Criterion**:
for any `q : Y ⟶ B` (`LeftFibration`) and `Φ : X ⟶ Y` over `B`, `Φ` is an
`IsWLocalizationEquivalence` whenever the canonical small-object unit
`toLeftFibrantReplacement (Φ ≫ q)` is an `IsWLocalizationEquivalence` and the canonical lift
`leftFibrantReplacementLift (Φ ≫ q) q Φ rfl` is a fiberwise bicategorical equivalence over `B`. -/
theorem isWLocalizationEquivalence_of_leftFibrantReplacement_fiberwise
    {X Y : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking B.obj)
    (q : Y ⟶ B.obj) [LeftFibration q] (Φ : X ⟶ Y)
    (hj : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong (Φ ≫ q) W)
      (pullbackEdgeMarkingAlong (leftFibrantReplacementProj (Φ ≫ q)) W)
      (toLeftFibrantReplacement (Φ ≫ q))
      (fun e he ↦ by
        change W.marked ((toLeftFibrantReplacement (Φ ≫ q) ≫
          leftFibrantReplacementProj (Φ ≫ q)).app (op ⦋1⦌) e)
        rw [toLeftFibrantReplacement_comp_proj]; exact he))
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
      have : LeftFibration (pullback.snd (leftFibrantReplacementProj (Φ ≫ q))
          (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback (leftFibrantReplacementProj (Φ ≫ q))
            (endpointVertex B.obj b)).flip
      have : LeftFibration (pullback.snd q (endpointVertex B.obj b)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback q (endpointVertex B.obj b)).flip
      have : SSet.KanComplex (pullback (leftFibrantReplacementProj (Φ ≫ q))
          (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration
          (pullback.snd (leftFibrantReplacementProj (Φ ≫ q)) (endpointVertex B.obj b))
      have : SSet.KanComplex (pullback q (endpointVertex B.obj b)) :=
        kanComplex_of_leftFibration (pullback.snd q (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (leftFibrantReplacementProj (Φ ≫ q)) (endpointVertex B.obj b) ≫
              leftFibrantReplacementLift (Φ ≫ q) q Φ rfl)
            (pullback.snd (leftFibrantReplacementProj (Φ ≫ q)) (endpointVertex B.obj b))
            (by rw [Category.assoc, leftFibrantReplacementLift_comp_proj, pullback.condition])) :
          (⟨pullback (leftFibrantReplacementProj (Φ ≫ q)) (endpointVertex B.obj b),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback q (endpointVertex B.obj b), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong (Φ ≫ q) W)
      (pullbackEdgeMarkingAlong q W)
      Φ (fun _ he ↦ he) :=
  isWLocalizationEquivalence_of_leftFibration_factorization W (Φ ≫ q)
    (leftFibrantReplacementProj (Φ ≫ q)) q Φ
    (toLeftFibrantReplacement (Φ ≫ q))
    (leftFibrantReplacementLift (Φ ≫ q) q Φ rfl)
    (toLeftFibrantReplacement_comp_proj (Φ ≫ q))
    (leftFibrantReplacementLift_comp_proj (Φ ≫ q) q Φ rfl)
    (toLeftFibrantReplacement_comp_lift (Φ ≫ q) q Φ rfl).symm
    hj hfib

/-- **Pulled-Back Left-Fibration Factorization Criterion**:
given `ell : A ⟶ L`, a `LeftFibration q : Y ⟶ L`, and a morphism `f : X ⟶ Y` over `L`
(`f ≫ q = pX ≫ ell`), let `f_PB : X ⟶ pullback ell q` be the induced map over `A`.
If `f` factors through a `LeftFibration π : E ⟶ L` as `f = j_L ≫ ψ_L` (`ψ_L ≫ q = π`) where:
1. the lifted map `j_A : X ⟶ pullback ell π` over `A` is an `IsWLocalizationEquivalence`, and
2. `ψ_L : E ⟶ Y` induces bicategorical equivalences on all fibers over `ell a` (`a : A _⦋0⦌`),
then `f_PB` is an `IsWLocalizationEquivalence`. -/
theorem isWLocalizationEquivalence_of_pullback_leftFibration_factorization
    {X E Y : SSet.{u}} {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj)
    (ell : A.obj ⟶ L.obj) (pX : X ⟶ A.obj) (π : E ⟶ L.obj) (q : Y ⟶ L.obj)
    [LeftFibration π] [LeftFibration q]
    (f : X ⟶ Y) (hf : f ≫ q = pX ≫ ell)
    (jL : X ⟶ E) (ψL : E ⟶ Y)
    (hjL : jL ≫ π = pX ≫ ell) (hψL : ψL ≫ q = π) (hfac : f = jL ≫ ψL)
    (hjA : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong pX W)
      (pullbackEdgeMarkingAlong (pullback.fst ell π) W)
      (pullback.lift pX jL hjL.symm)
      (fun e he ↦ by
        change W.marked ((pullback.lift pX jL hjL.symm ≫ pullback.fst ell π).app (op ⦋1⦌) e)
        rw [pullback.lift_fst]; exact he))
    (hfib : ∀ a : A.obj _⦋0⦌,
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
      have : LeftFibration (pullback.snd π (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback π (endpointVertex L.obj (ell.app (op ⦋0⦌) a))).flip
      have : LeftFibration (pullback.snd q (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback q (endpointVertex L.obj (ell.app (op ⦋0⦌) a))).flip
      have : SSet.KanComplex (pullback π (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
        kanComplex_of_leftFibration
          (pullback.snd π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)))
      have : SSet.KanComplex (pullback q (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
        kanComplex_of_leftFibration
          (pullback.snd q (endpointVertex L.obj (ell.app (op ⦋0⦌) a)))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)) ≫ ψL)
            (pullback.snd π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)))
            (by rw [Category.assoc, hψL, pullback.condition])) :
          (⟨pullback π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback q (endpointVertex L.obj (ell.app (op ⦋0⦌) a)), inferInstance⟩)) :
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong pX W)
      (pullbackEdgeMarkingAlong (pullback.fst ell q) W)
      (pullback.lift pX f hf.symm)
      (fun e he ↦ by
        change W.marked ((pullback.lift pX f hf.symm ≫ pullback.fst ell q).app (op ⦋1⦌) e)
        rw [pullback.lift_fst]; exact he) := by
  have : LeftFibration (pullback.fst ell π) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback ell π)
  have : LeftFibration (pullback.fst ell q) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback ell q)
  let ψA : pullback ell π ⟶ pullback ell q :=
    pullback.lift (pullback.fst ell π) (pullback.snd ell π ≫ ψL)
      (by rw [Category.assoc, hψL, pullback.condition])
  refine isWLocalizationEquivalence_of_leftFibration_factorization W pX
    (pullback.fst ell π) (pullback.fst ell q)
    (pullback.lift pX f hf.symm)
    (pullback.lift pX jL hjL.symm)
    ψA
    (pullback.lift_fst _ _ _)
    (pullback.lift_fst _ _ _)
    (by
      apply pullback.hom_ext
      · simp [ψA]
      · simp [ψA, hfac])
    hjA
    (fun a ↦ ?_)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0
  have : LeftFibration (pullback.snd (pullback.fst ell π) (endpointVertex A.obj a)) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback (pullback.fst ell π) (endpointVertex A.obj a)).flip
  have : LeftFibration (pullback.snd (pullback.fst ell q) (endpointVertex A.obj a)) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback (pullback.fst ell q) (endpointVertex A.obj a)).flip
  have : LeftFibration (pullback.snd π (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback π (endpointVertex L.obj (ell.app (op ⦋0⦌) a))).flip
  have : LeftFibration (pullback.snd q (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback q (endpointVertex L.obj (ell.app (op ⦋0⦌) a))).flip
  have : SSet.KanComplex (pullback (pullback.fst ell π) (endpointVertex A.obj a)) :=
    kanComplex_of_leftFibration
      (pullback.snd (pullback.fst ell π) (endpointVertex A.obj a))
  have : SSet.KanComplex (pullback (pullback.fst ell q) (endpointVertex A.obj a)) :=
    kanComplex_of_leftFibration
      (pullback.snd (pullback.fst ell q) (endpointVertex A.obj a))
  have : SSet.KanComplex (pullback π (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
    kanComplex_of_leftFibration
      (pullback.snd π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)))
  have : SSet.KanComplex (pullback q (endpointVertex L.obj (ell.app (op ⦋0⦌) a))) :=
    kanComplex_of_leftFibration
      (pullback.snd q (endpointVertex L.obj (ell.app (op ⦋0⦌) a)))
  let e1 : (⟨pullback (pullback.fst ell π) (endpointVertex A.obj a), inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)), inferInstance⟩ :=
    ObjectProperty.isoMk SSet.Quasicategory (pullbackFiberIso ell π a)
  let e2 : (⟨pullback (pullback.fst ell q) (endpointVertex A.obj a), inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback q (endpointVertex L.obj (ell.app (op ⦋0⦌) a)), inferInstance⟩ :=
    ObjectProperty.isoMk SSet.Quasicategory (pullbackFiberIso ell q a)
  have hsq :
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (pullback.fst ell π) (endpointVertex A.obj a) ≫ ψA)
          (pullback.snd (pullback.fst ell π) (endpointVertex A.obj a))
          (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
        (⟨pullback (pullback.fst ell π) (endpointVertex A.obj a), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (pullback.fst ell q) (endpointVertex A.obj a), inferInstance⟩) =
      e1.hom ≫
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)) ≫ ψL)
            (pullback.snd π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)))
            (by rw [Category.assoc, hψL, pullback.condition])) :
          (⟨pullback π (endpointVertex L.obj (ell.app (op ⦋0⦌) a)), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback q (endpointVertex L.obj (ell.app (op ⦋0⦌) a)), inferInstance⟩) ≫
        e2.inv := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (pullbackFiberIso ell q a).hom).1
    simpa [e1, e2, Category.assoc] using pullbackFiberIso_natural ell π q ψL hψL a
  dsimp only
  rw [hsq]
  exact (isBicategoricalEquivalence_of_strictIso e1).comp
    ((hfib a).comp (isBicategoricalEquivalence_of_strictIso e2.symm))

end LeftFibrationFactorizationLocalizationCriteria

/-! ## Section 3: Direct-DG Under-Slice & Over-Slice Fibrant Replacement -/

section DirectDGUnderSliceFibrantReplacement

open MetrizableBoundedComplexes

private lemma directDG_edgeSourceFiberMap_comp_target
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K ≫
      edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K) =
    edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom := by
  have hEval : (ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
      internalHomEdgeEval₁ directDGEquivalenceForcingQCat.obj =
      internalHomEdgeEval₁ directDGHomotopyCoherentNerveQCat.obj ≫
        directDGCoherentNerveToLocalizedQCatMap.hom := by
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro f; rfl
  dsimp only [edgeSourceFiberTarget, edgeSourceFiberMap, edgeSourceFiberToHom]
  rw [Category.assoc, pullback.lift_snd_assoc, Category.assoc, hEval]

/-- The canonical small-object left-fibrant replacement of
`edgeSourceFiberTarget A K ≫ ell : edgeSourceFiber A K ⟶ L`. -/
abbrev directDGUnderSliceOverLReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) : SSet.{1} :=
  leftFibrantReplacement
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

/-- The left-anodyne unit `edgeSourceFiber A K ⟶ directDGUnderSliceOverLReplacement K`. -/
def directDGUnderSliceToOverLReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K ⟶
      directDGUnderSliceOverLReplacement K :=
  toLeftFibrantReplacement
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

/-- The left-fibration projection `directDGUnderSliceOverLReplacement K ⟶ L`. -/
def directDGUnderSliceOverLReplacementProj
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGUnderSliceOverLReplacement K ⟶ directDGEquivalenceForcingQCat.obj :=
  leftFibrantReplacementProj
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

lemma directDGUnderSliceToOverLReplacement_leftAnodyne
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    leftAnodyneExtensions (directDGUnderSliceToOverLReplacement K) :=
  toLeftFibrantReplacement_leftAnodyne _

instance directDGUnderSliceOverLReplacementProj_leftFibration
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    LeftFibration (directDGUnderSliceOverLReplacementProj K) :=
  leftFibrantReplacementProj_leftFibration _

/-- Canonical comparison lift `directDGUnderSliceOverLReplacement K ⟶ edgeSourceFiber L (ell K)`
over `L`. -/
def directDGUnderSliceOverLComparison
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGUnderSliceOverLReplacement K ⟶
      edgeSourceFiber directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K) :=
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  leftFibrantReplacementLift
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)
    (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
      (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K)
    (directDG_edgeSourceFiberMap_comp_target K)

@[simp]
lemma directDGUnderSliceToOverLReplacement_comp_comparison
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGUnderSliceToOverLReplacement K ≫ directDGUnderSliceOverLComparison K =
      edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K := by
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  exact toLeftFibrantReplacement_comp_lift _ _ _ (directDG_edgeSourceFiberMap_comp_target K)

@[simp]
lemma directDGUnderSliceOverLComparison_comp_target
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGUnderSliceOverLComparison K ≫
      edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K) =
      directDGUnderSliceOverLReplacementProj K := by
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  exact leftFibrantReplacementLift_comp_proj _ _ _ (directDG_edgeSourceFiberMap_comp_target K)

/-- Pulled-back left-fibrant replacement over `directDGHomotopyCoherentNerveQCat`. -/
abbrev directDGUnderSlicePullbackReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) : SSet.{1} :=
  pullback directDGCoherentNerveToLocalizedQCatMap.hom
    (directDGUnderSliceOverLReplacementProj K)

/-- Canonical lift `edgeSourceFiber A K ⟶ directDGUnderSlicePullbackReplacement K` over `A`. -/
def directDGUnderSliceToPullbackReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K ⟶
      directDGUnderSlicePullbackReplacement K :=
  pullback.lift
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    (directDGUnderSliceToOverLReplacement K)
    (toLeftFibrantReplacement_comp_proj _).symm

/-- Canonical comparison `directDGUnderSlicePullbackReplacement K ⟶ pullback ell (edgeSourceFiberTarget L (ell K))`
over `A`. -/
def directDGUnderSlicePullbackComparison
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGUnderSlicePullbackReplacement K ⟶
      pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
  pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _ ≫ directDGUnderSliceOverLComparison K)
    (by
      rw [Category.assoc, directDGUnderSliceOverLComparison_comp_target, pullback.condition])

/-- **Exact factorization of `vfEdgeSourceFiberToTargetPullback K`** through the pulled-back
left-fibrant replacement `directDGUnderSlicePullbackReplacement K`. -/
theorem vfEdgeSourceFiberToTargetPullback_eq_comp_replacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    vfEdgeSourceFiberToTargetPullback K =
      directDGUnderSliceToPullbackReplacement K ≫
        directDGUnderSlicePullbackComparison K := by
  apply pullback.hom_ext
  · simp [vfEdgeSourceFiberToTargetPullback, directDGUnderSliceToPullbackReplacement,
      directDGUnderSlicePullbackComparison]
  · simp [vfEdgeSourceFiberToTargetPullback, directDGUnderSliceToPullbackReplacement,
      directDGUnderSlicePullbackComparison]

/-- **Direct-DG Under-Slice Localization via Any Left-Fibration Factorization over `A`**:
if `vfEdgeSourceFiberToTargetPullback K` factors over `A` as `j ≫ ψ` through any
`LeftFibration π : E ⟶ A` where `j` is a `W`-localization equivalence and `ψ` is a fiberwise
bicategorical equivalence, then `edgeSourceFiberMap ell K` satisfies
`MappingQuasicategoryLocalizationProperty`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_leftFibration_factorization
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    {E : SSet.{1}} (π : E ⟶ directDGHomotopyCoherentNerveQCat.obj) [LeftFibration π]
    (j : edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K ⟶ E)
    (ψ : E ⟶
      pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
    (hjp : j ≫ π = edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    (hψq : ψ ≫ pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) = π)
    (hfac : vfEdgeSourceFiberToTargetPullback K = j ≫ ψ)
    (hj : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (pullbackEdgeMarkingAlong π directDGQCatEdgeMarking)
      j (fun e he ↦ by
        change directDGQCatEdgeMarking.marked ((j ≫ π).app (op ⦋1⦌) e)
        rw [hjp]; exact he))
    (hfib : ∀ b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌,
      have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
        directDGEquivalenceForcingQCat.property
      have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.KanComplex (Δ[0] : SSet.{1}) := kanComplex_stdSimplex0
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
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  refine (directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback_isWLocalizationEquivalence K).2 ?_
  exact isWLocalizationEquivalence_of_leftFibration_factorization
    (B := directDGHomotopyCoherentNerveQCat)
    directDGQCatEdgeMarking
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    π
    (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
    (vfEdgeSourceFiberToTargetPullback K) j ψ hjp hψq hfac hj hfib

/-- **Direct-DG Under-Slice Localization via Canonical Over-`L` Left-Fibrant Replacement**:
if the canonical map `directDGUnderSliceToPullbackReplacement K` is an
`IsWLocalizationEquivalence` and `directDGUnderSliceOverLComparison K` induces bicategorical
equivalences on all fibers over `ell b`, then `edgeSourceFiberMap ell K` satisfies
`MappingQuasicategoryLocalizationProperty`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_overLReplacement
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
        rw [directDGUnderSliceToPullbackReplacement, pullback.lift_fst]; exact he))
    (hfib : ∀ b : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌,
      have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
        directDGEquivalenceForcingQCat.property
      have : SSet.KanComplex (Δ[0] : SSet.{1}) := kanComplex_stdSimplex0
      have : LeftFibration (pullback.snd (directDGUnderSliceOverLReplacementProj K)
          (endpointVertex directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b))) :=
        leftFibration_of_isPullback
          (IsPullback.of_hasPullback (directDGUnderSliceOverLReplacementProj K) _).flip
      have : LeftFibration (pullback.snd
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
          (endpointVertex directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
      have : SSet.KanComplex (pullback (directDGUnderSliceOverLReplacementProj K)
          (endpointVertex directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b))) :=
        kanComplex_of_leftFibration
          (pullback.snd (directDGUnderSliceOverLReplacementProj K)
            (endpointVertex directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b)))
      have : SSet.KanComplex (pullback
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
          (endpointVertex directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b))) :=
        kanComplex_of_leftFibration
          (pullback.snd
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj _)
            (endpointVertex directDGEquivalenceForcingQCat.obj _))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (directDGUnderSliceOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b)) ≫
              directDGUnderSliceOverLComparison K)
            (pullback.snd (directDGUnderSliceOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b)))
            (by
              rw [Category.assoc, directDGUnderSliceOverLComparison_comp_target,
                pullback.condition])) :
          (⟨pullback (directDGUnderSliceOverLReplacementProj K)
              (endpointVertex directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b)),
              inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨pullback
              (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
              (endpointVertex directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) b)),
              inferInstance⟩)) :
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
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  refine (directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback_isWLocalizationEquivalence K).2 ?_
  exact isWLocalizationEquivalence_of_pullback_leftFibration_factorization
    (A := directDGHomotopyCoherentNerveQCat) (L := directDGEquivalenceForcingQCat)
    directDGQCatEdgeMarking
    directDGCoherentNerveToLocalizedQCatMap.hom
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    (directDGUnderSliceOverLReplacementProj K)
    (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
      (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K)
    (directDG_edgeSourceFiberMap_comp_target K)
    (directDGUnderSliceToOverLReplacement K)
    (directDGUnderSliceOverLComparison K)
    (toLeftFibrantReplacement_comp_proj _)
    (directDGUnderSliceOverLComparison_comp_target K)
    (directDGUnderSliceToOverLReplacement_comp_comparison K).symm
    hjA hfib

/-- **Direct-DG Under-Slice Localization via Bisimplicial Left-Fibration Resolution**:
wires `isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise` into
`directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback_isWLocalizationEquivalence`. -/
theorem directDG_edgeSourceFiberMap_mappingLocalization_of_bisimplicial_resolution
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    {X : SimplexCategoryᵒᵖ ⥤ SSet.{1}}
    (pX : X ⟶ constBisimplicial directDGHomotopyCoherentNerveQCat.obj)
    (Φ : X ⟶ leftFibrationCotensorBiSSet
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))))
    (hΦp : Φ ≫ leftFibrationCotensorProj _ = pX)
    (j : edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K ⟶ bisimplicialDiagonal X)
    (hjp : j ≫ bisimplicialDiagonalProj X directDGHomotopyCoherentNerveQCat.obj pX =
      edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    (hfac : vfEdgeSourceFiberToTargetPullback K =
      j ≫ bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval _)
    (hj : IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (bisimplicialDiagonalMarking X directDGHomotopyCoherentNerveQCat.obj
        directDGQCatEdgeMarking pX)
      j (fun e he ↦ by
        change directDGQCatEdgeMarking.marked
          ((j ≫ bisimplicialDiagonalProj X directDGHomotopyCoherentNerveQCat.obj pX).app (op ⦋1⦌) e)
        rw [hjp]; exact he))
    (hXfib : ∀ (p : SimplexCategoryᵒᵖ) (σ : directDGHomotopyCoherentNerveQCat.obj.obj p),
      SSet.Quasicategory (bisimplicialRowFiber X pX p σ))
    (hRowFiber : ∀ (p : SimplexCategoryᵒᵖ) (σ : directDGHomotopyCoherentNerveQCat.obj.obj p),
      have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
        directDGEquivalenceForcingQCat.property
      have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory (bisimplicialRowFiber X pX p σ) := hXfib p σ
      have : SSet.Quasicategory
          (bisimplicialRowFiber
            (leftFibrationCotensorBiSSet
              (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
                (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                  (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))))
            (leftFibrationCotensorProj _) p σ) :=
        leftFibrationCotensorRowFiber_quasicategory _ p σ
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (bisimplicialRowFiberMap Φ hΦp p σ) :
          (⟨bisimplicialRowFiber X pX p σ, inferInstance⟩ : SSet.QCat.{1}) ⟶
            ⟨bisimplicialRowFiber
              (leftFibrationCotensorBiSSet
                (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
                  (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                    (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))))
              (leftFibrationCotensorProj _) p σ, inferInstance⟩)) :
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
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : LeftFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  refine (directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback_isWLocalizationEquivalence K).2 ?_
  intro Q
  have hDiag := isWLocalizationEquivalence_diag_of_leftFibration_bisimplicial_fiberwise
    (B := directDGHomotopyCoherentNerveQCat) directDGQCatEdgeMarking
    (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
    pX Φ hΦp hXfib hRowFiber Q
  have hcomp :
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong
          (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
        (WY := pullbackEdgeMarkingAlong
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
          directDGQCatEdgeMarking)
        (vfEdgeSourceFiberToTargetPullback K)
        (fun e he ↦ by
          change directDGQCatEdgeMarking.marked
            ((vfEdgeSourceFiberToTargetPullback K ≫ pullback.fst _ _).app (op ⦋1⦌) e)
          rw [vfEdgeSourceFiberToTargetPullback_comp_fst]; exact he) Q =
      relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X directDGHomotopyCoherentNerveQCat.obj
          directDGQCatEdgeMarking pX)
        (WY := pullbackEdgeMarking directDGQCatEdgeMarking
          (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
            (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))))
        (bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval _)
        (fun e he ↦ by
          change directDGQCatEdgeMarking.marked
            (((bisimplicialDiagonalMap Φ ≫ leftFibrationCotensorDiagEval _) ≫
              pullback.fst _ _).app (op ⦋1⦌) e)
          rw [Category.assoc, leftFibrationCotensorDiagEval_comp_proj]
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap Φ ≫
              bisimplicialDiagonalMap (leftFibrationCotensorProj _) =
              bisimplicialDiagonalMap pX := by
            rw [← hΦp]; ext Δ x; rfl
          rw [hmap]; exact he) Q ≫
      relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarkingAlong
          (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
        (WY := bisimplicialDiagonalMarking X directDGHomotopyCoherentNerveQCat.obj
          directDGQCatEdgeMarking pX)
        j (fun e he ↦ by
          change directDGQCatEdgeMarking.marked
            ((j ≫ bisimplicialDiagonalProj X directDGHomotopyCoherentNerveQCat.obj pX).app (op ⦋1⦌) e)
          rw [hjp]; exact he) Q := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      Q.obj).ι).1
    dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
    rw [relativeInternalHomPrecompOfMarking_comp_ι, relativeInternalHomPrecompOfMarking_comp_ι,
      ← hfac]
    rfl
  rw [hcomp]
  exact hDiag.comp (hj Q)

/-! ### Dual Over-Slice Right-Fibration Replacement -/

/-- The over-slice edge-target fiber `overSliceEdgeFiber Q K := pullback (endpointVertex Q K) (internalHomEdgeEval₁ Q)`. -/
abbrev overSliceEdgeFiber (Q : SSet.{u}) (K : Q _⦋0⦌) : SSet.{u} :=
  pullback (endpointVertex Q K) (internalHomEdgeEval₁ Q)

/-- Source projection `overSliceEdgeFiber Q K ⟶ Q` via `internalHomEdgeEval₀ Q`. -/
def overSliceEdgeFiberSource (Q : SSet.{u}) (K : Q _⦋0⦌) :
    overSliceEdgeFiber Q K ⟶ Q :=
  pullback.snd (endpointVertex Q K) (internalHomEdgeEval₁ Q) ≫ internalHomEdgeEval₀ Q

/-- Functoriality of `overSliceEdgeFiber` along a map `ell : A ⟶ L`. -/
def overSliceEdgeFiberMap {A L : SSet.{u}} (ell : A ⟶ L) (K : A _⦋0⦌) :
    overSliceEdgeFiber A K ⟶ overSliceEdgeFiber L (ell.app (op ⦋0⦌) K) :=
  pullback.lift
    (pullback.fst (endpointVertex A K) (internalHomEdgeEval₁ A))
    (pullback.snd (endpointVertex A K) (internalHomEdgeEval₁ A) ≫ (ihom (Δ[1] : SSet.{u})).map ell)
    (by
      have hNat : (ihom (Δ[1] : SSet.{u})).map ell ≫ internalHomEdgeEval₁ L =
          internalHomEdgeEval₁ A ≫ ell := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f; rfl
      rw [Category.assoc, hNat, ← Category.assoc, ← pullback.condition, Category.assoc,
        endpointVertex_comp])

lemma overSliceEdgeFiberMap_comp_source {A L : SSet.{u}} (ell : A ⟶ L) (K : A _⦋0⦌) :
    overSliceEdgeFiberMap ell K ≫ overSliceEdgeFiberSource L (ell.app (op ⦋0⦌) K) =
      overSliceEdgeFiberSource A K ≫ ell := by
  have hNat : (ihom (Δ[1] : SSet.{u})).map ell ≫ internalHomEdgeEval₀ L =
      internalHomEdgeEval₀ A ≫ ell := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f; rfl
  dsimp only [overSliceEdgeFiberSource, overSliceEdgeFiberMap]
  rw [Category.assoc, pullback.lift_snd_assoc, Category.assoc, hNat]

/-- Canonical first factor of `overSliceEdgeFiberMap ell K` into the pulled-back over-slice over `A`. -/
def overSliceEdgeFiberToSourcePullback {A L : SSet.{u}} (ell : A ⟶ L) (K : A _⦋0⦌) :
    overSliceEdgeFiber A K ⟶
      pullback ell (overSliceEdgeFiberSource L (ell.app (op ⦋0⦌) K)) :=
  pullback.lift
    (overSliceEdgeFiberSource A K)
    (overSliceEdgeFiberMap ell K)
    (overSliceEdgeFiberMap_comp_source ell K).symm

/-- Canonical small-object right-fibrant replacement of
`overSliceEdgeFiberSource A K ≫ ell : overSliceEdgeFiber A K ⟶ L`. -/
abbrev directDGOverSliceOverLReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) : SSet.{1} :=
  rightFibrantReplacement
    (overSliceEdgeFiberSource directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

/-- The right-anodyne unit `overSliceEdgeFiber A K ⟶ directDGOverSliceOverLReplacement K`. -/
def directDGOverSliceToOverLReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    overSliceEdgeFiber directDGHomotopyCoherentNerveQCat.obj K ⟶
      directDGOverSliceOverLReplacement K :=
  toRightFibrantReplacement
    (overSliceEdgeFiberSource directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

/-- The right-fibration projection `directDGOverSliceOverLReplacement K ⟶ L`. -/
def directDGOverSliceOverLReplacementProj
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGOverSliceOverLReplacement K ⟶ directDGEquivalenceForcingQCat.obj :=
  rightFibrantReplacementProj
    (overSliceEdgeFiberSource directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

lemma directDGOverSliceToOverLReplacement_rightAnodyne
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    rightAnodyneExtensions (directDGOverSliceToOverLReplacement K) :=
  toRightFibrantReplacement_rightAnodyne _

instance directDGOverSliceOverLReplacementProj_rightFibration
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    RightFibration (directDGOverSliceOverLReplacementProj K) :=
  rightFibrantReplacementProj_rightFibration _

/-- Pulled-back right-fibrant replacement over `directDGHomotopyCoherentNerveQCat`. -/
abbrev directDGOverSlicePullbackReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) : SSet.{1} :=
  pullback directDGCoherentNerveToLocalizedQCatMap.hom
    (directDGOverSliceOverLReplacementProj K)

/-- Canonical lift `overSliceEdgeFiber A K ⟶ directDGOverSlicePullbackReplacement K` over `A`. -/
def directDGOverSliceToPullbackReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    overSliceEdgeFiber directDGHomotopyCoherentNerveQCat.obj K ⟶
      directDGOverSlicePullbackReplacement K :=
  pullback.lift
    (overSliceEdgeFiberSource directDGHomotopyCoherentNerveQCat.obj K)
    (directDGOverSliceToOverLReplacement K)
    (toRightFibrantReplacement_comp_proj _).symm

/-- Functorial map on the opposite-based over-slice
`SSet.opFunctor.obj (edgeSourceFiber (SSet.opFunctor.obj A) (opObjEquiv.symm K))` induced by
`ell : A ⟶ L`. -/
def overSliceOpMap {A L : SSet.{u}} (ell : A ⟶ L) (K : A _⦋0⦌) :
    SSet.opFunctor.{u}.obj
        (edgeSourceFiber (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm K)) ⟶
      SSet.opFunctor.{u}.obj
        (edgeSourceFiber (SSet.opFunctor.{u}.obj L)
          (SSet.opObjEquiv.symm (ell.app (op ⦋0⦌) K))) :=
  SSet.opFunctor.{u}.map
    (edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm K))

lemma overSliceOpMap_comp_source {A L : SSet.{u}} (ell : A ⟶ L) (K : A _⦋0⦌) :
    overSliceOpMap ell K ≫
      overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) K) =
    overSliceEdgeSourceProjection A K ≫ ell := by
  have hEval : (ihom (Δ[1] : SSet.{u})).map (SSet.opFunctor.{u}.map ell) ≫
      internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj L) =
      internalHomEdgeEval₁ (SSet.opFunctor.{u}.obj A) ≫ SSet.opFunctor.{u}.map ell := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f; rfl
  have hTgt : edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm K) ≫
      edgeSourceFiberTarget (SSet.opFunctor.{u}.obj L)
        (SSet.opObjEquiv.symm (ell.app (op ⦋0⦌) K)) =
      edgeSourceFiberTarget (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm K) ≫
        SSet.opFunctor.{u}.map ell := by
    have hK : (SSet.opFunctor.{u}.map ell).app (op ⦋0⦌) (SSet.opObjEquiv.symm K) =
        SSet.opObjEquiv.symm (ell.app (op ⦋0⦌) K) := rfl
    dsimp only [edgeSourceFiberTarget, edgeSourceFiberMap, edgeSourceFiberToHom]
    rw [Category.assoc]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (by rw [Category.assoc, hEval])
  dsimp only [overSliceOpMap, overSliceEdgeSourceProjection]
  rw [← Category.assoc, ← SSet.opFunctor.map_comp, hTgt, SSet.opFunctor.map_comp, Category.assoc]
  exact congrArg (SSet.opFunctor.{u}.map _ ≫ ·)
    (opFunctorSelfEquivalence.{u}.unitIso.inv.naturality ell)

/-- Canonical first factor of `overSliceOpMap ell K` into the pulled-back opposite over-slice
over `A`. -/
def overSliceOpToSourcePullback {A L : SSet.{u}} (ell : A ⟶ L) (K : A _⦋0⦌) :
    SSet.opFunctor.{u}.obj
        (edgeSourceFiber (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm K)) ⟶
      pullback ell (overSliceEdgeSourceProjection L (ell.app (op ⦋0⦌) K)) :=
  pullback.lift
    (overSliceEdgeSourceProjection A K)
    (overSliceOpMap ell K)
    (overSliceOpMap_comp_source ell K).symm

/-- Canonical small-object right-fibrant replacement of
`overSliceEdgeSourceProjection A K ≫ ell` over `L`. -/
abbrev directDGOverSliceOpOverLReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) : SSet.{1} :=
  rightFibrantReplacement
    (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

/-- Right-anodyne unit into `directDGOverSliceOpOverLReplacement K`. -/
def directDGOverSliceOpToOverLReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    SSet.opFunctor.{1}.obj
        (edgeSourceFiber (SSet.opFunctor.{1}.obj directDGHomotopyCoherentNerveQCat.obj)
          (SSet.opObjEquiv.symm K)) ⟶
      directDGOverSliceOpOverLReplacement K :=
  toRightFibrantReplacement
    (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

/-- Right-fibration projection `directDGOverSliceOpOverLReplacement K ⟶ L`. -/
def directDGOverSliceOpOverLReplacementProj
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGOverSliceOpOverLReplacement K ⟶ directDGEquivalenceForcingQCat.obj :=
  rightFibrantReplacementProj
    (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)

instance directDGOverSliceOpOverLReplacementProj_rightFibration
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    RightFibration (directDGOverSliceOpOverLReplacementProj K) :=
  rightFibrantReplacementProj_rightFibration _

/-- Canonical right-fibration comparison lift
`directDGOverSliceOpOverLReplacement K ⟶ overSlice L (ell K)` over `L`. -/
def directDGOverSliceOpOverLComparison
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGOverSliceOpOverLReplacement K ⟶
      SSet.opFunctor.{1}.obj
        (edgeSourceFiber (SSet.opFunctor.{1}.obj directDGEquivalenceForcingQCat.obj)
          (SSet.opObjEquiv.symm
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  rightFibrantReplacementLift
    (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj K ≫
      directDGCoherentNerveToLocalizedQCatMap.hom)
    (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
      (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    (overSliceOpMap directDGCoherentNerveToLocalizedQCatMap.hom K)
    (overSliceOpMap_comp_source directDGCoherentNerveToLocalizedQCatMap.hom K)

/-- Pulled-back right-fibrant replacement over `directDGHomotopyCoherentNerveQCat`. -/
abbrev directDGOverSliceOpPullbackReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) : SSet.{1} :=
  pullback directDGCoherentNerveToLocalizedQCatMap.hom
    (directDGOverSliceOpOverLReplacementProj K)

instance directDGOverSliceOpPullbackReplacement_rightFibration
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    RightFibration (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
      (directDGOverSliceOpOverLReplacementProj K)) :=
  rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)

/-- Canonical lift into `directDGOverSliceOpPullbackReplacement K` over `A`. -/
def directDGOverSliceOpToPullbackReplacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    SSet.opFunctor.{1}.obj
        (edgeSourceFiber (SSet.opFunctor.{1}.obj directDGHomotopyCoherentNerveQCat.obj)
          (SSet.opObjEquiv.symm K)) ⟶
      directDGOverSliceOpPullbackReplacement K :=
  pullback.lift
    (overSliceEdgeSourceProjection directDGHomotopyCoherentNerveQCat.obj K)
    (directDGOverSliceOpToOverLReplacement K)
    (toRightFibrantReplacement_comp_proj _).symm

/-- Canonical comparison `directDGOverSliceOpPullbackReplacement K ⟶ pullback ell (overSlice L (ell K))`
over `A`. -/
def directDGOverSliceOpPullbackComparison
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    directDGOverSliceOpPullbackReplacement K ⟶
      pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
  pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _ ≫ directDGOverSliceOpOverLComparison K)
    (by
      have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
        directDGEquivalenceForcingQCat.property
      rw [Category.assoc]
      have hcomp : directDGOverSliceOpOverLComparison K ≫
          overSliceEdgeSourceProjection directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K) =
          directDGOverSliceOpOverLReplacementProj K :=
        rightFibrantReplacementLift_comp_proj _ _ _
          (overSliceOpMap_comp_source directDGCoherentNerveToLocalizedQCatMap.hom K)
      rw [hcomp, pullback.condition])

/-- **Exact dual over-slice factorization** through the pulled-back right-fibrant replacement
`directDGOverSliceOpPullbackReplacement K`. -/
theorem overSliceOpToSourcePullback_eq_comp_replacement
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    overSliceOpToSourcePullback directDGCoherentNerveToLocalizedQCatMap.hom K =
      directDGOverSliceOpToPullbackReplacement K ≫
        directDGOverSliceOpPullbackComparison K := by
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  apply pullback.hom_ext
  · simp [overSliceOpToSourcePullback, directDGOverSliceOpToPullbackReplacement,
      directDGOverSliceOpPullbackComparison]
  · simp only [overSliceOpToSourcePullback, directDGOverSliceOpToPullbackReplacement,
      directDGOverSliceOpPullbackComparison, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    exact (toRightFibrantReplacement_comp_lift _ _ _
      (overSliceOpMap_comp_source directDGCoherentNerveToLocalizedQCatMap.hom K)).symm

end DirectDGUnderSliceFibrantReplacement

end UnderSliceFibrantReplacement
end Infinity
end LeanLCAExactChallenge
