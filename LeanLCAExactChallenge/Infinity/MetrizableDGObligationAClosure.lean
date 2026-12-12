/-
Copyright (c) 2026 LeanLCAExactChallenge Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGPathUnderSliceEquivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGChainHomotopyEquivalence
import LeanLCAExactChallenge.Infinity.MetrizableDGChainHomotopyLocalization

/-!
# Obligation A Closure for Metrizable DG Complexes

This module wires together:
1. `chainHomotopyLocalization_leftFibration_pullback_mappingLocalization` from
   `QCatLeftFibrationLocalization`,
2. the ordinary-vs-DG under-slice comparison `dgPathUnderSliceComparison` and its
   `W_K`-inverting precomposition `dgPathUnderSliceComparisonPrecomp` from
   `MetrizableDGPathUnderSliceEquivalence`, and
3. the initiality / left-fibration-equivalence / mapping-space reduction from
   `MetrizableDGChainHomotopyEquivalence` and `MetrizableDGChainHomotopyLocalization`,

to reduce Obligation A (`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` and
`MetrizableDirectDGMappingLocalizationProperty`) completely to the single remaining
hypothesis that `dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence
for every bounded complex `K : ComplexCategory` and every quasicategory `Q : SSet.QCat.{1}`.
-/

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open SSet
open scoped Simplicial

namespace LeanLCAExactChallenge
namespace Infinity

section ObligationAClosure

open MetrizableBoundedComplexes

private lemma isBicategoricalEquivalence_of_iso {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let (A B : SSet.QCat.{u}) : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

/-- The image of `chainHomotopyLocalizationVertex K` under `chainHomotopyLocalizationToDirectDG`
coincides with `dgDirectNerveVertex K`. -/
lemma chainHomotopyLocalizationToDirectDG_app_vertex (K : ComplexCategory) :
    chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌) (chainHomotopyLocalizationVertex K) =
      dgDirectNerveVertex K := by
  change (chainHomotopyLocalizationMap ≫ chainHomotopyLocalizationToDirectDG).app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm K) = _
  rw [chainHomotopyLocalizationToDirectDG_triangle]
  rfl

private lemma eqToIso_underSlice_comp_projection {X : SSet.{u}} {x y : X _⦋0⦌} (h : x = y) :
    (eqToIso (congrArg (underSlice X) h)).hom ≫ underSliceProjection X y =
      underSliceProjection X x := by
  cases h
  simp

private lemma eqToIso_underSlice_inv_comp_projection {X : SSet.{u}} {x y : X _⦋0⦌} (h : x = y) :
    (eqToIso (congrArg (underSlice X) h)).inv ≫ underSliceProjection X x =
      underSliceProjection X y := by
  cases h
  simp

private lemma eqToIso_underSlice_app_basepoint {X : SSet.{u}} {x y : X _⦋0⦌} (h : x = y) :
    (eqToIso (congrArg (underSlice X) h)).hom.app (op ⦋0⦌) (underSliceBasepoint X x) =
      underSliceBasepoint X y := by
  cases h
  rfl

private lemma underSliceProjection_app_basepoint (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (underSliceProjection Q x).app (op ⦋0⦌) (underSliceBasepoint Q x) = x := by
  let idQ : Q ⟶ Q := 𝟙 Q
  have h := congrArg
    (fun v ↦ (pullback.fst idQ (underSliceProjection Q (idQ.app (op ⦋0⦌) x))).app (op ⦋0⦌) v)
    (underSliceToPullback_basepoint idQ x)
  have hlhs : (pullback.fst idQ (underSliceProjection Q (idQ.app (op ⦋0⦌) x))).app (op ⦋0⦌)
      ((underSliceToPullback idQ x).app (op ⦋0⦌) (underSliceBasepoint Q x)) =
      (underSliceProjection Q x).app (op ⦋0⦌) (underSliceBasepoint Q x) := by
    change ((underSliceToPullback idQ x ≫
      pullback.fst idQ (underSliceProjection Q (idQ.app (op ⦋0⦌) x))) : _ ⟶ Q).app (op ⦋0⦌) _ = _
    dsimp only [underSliceToPullback]
    rw [pullback.lift_fst]
  have hrhs : (pullback.fst idQ (underSliceProjection Q (idQ.app (op ⦋0⦌) x))).app (op ⦋0⦌)
      (pullbackUnderSliceBasepoint idQ x) = x := by
    dsimp only [pullbackUnderSliceBasepoint]
    change ((pullback.lift _ _ _ ≫
      pullback.fst idQ (underSliceProjection Q (idQ.app (op ⦋0⦌) x))) :
      (Δ[0] : SSet.{u}) ⟶ Q).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) = x
    rw [pullback.lift_fst]
    dsimp only [endpointVertex]
    rw [SSet.const_app, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  exact hlhs.symm.trans (h.trans hrhs)

private lemma underSliceMap_app_basepoint {B C : SSet.{u}} (f : B ⟶ C) (x : B _⦋0⦌) :
    (underSliceMap f x).app (op ⦋0⦌) (underSliceBasepoint B x) =
      underSliceBasepoint C (f.app (op ⦋0⦌) x) := by
  have h := congrArg
    (fun v ↦ (pullback.snd f (underSliceProjection C (f.app (op ⦋0⦌) x))).app (op ⦋0⦌) v)
    (underSliceToPullback_basepoint f x)
  have hlhs : (pullback.snd f (underSliceProjection C (f.app (op ⦋0⦌) x))).app (op ⦋0⦌)
      ((underSliceToPullback f x).app (op ⦋0⦌) (underSliceBasepoint B x)) =
      (underSliceMap f x).app (op ⦋0⦌) (underSliceBasepoint B x) := by
    change ((underSliceToPullback f x ≫
      pullback.snd f (underSliceProjection C (f.app (op ⦋0⦌) x))) : _ ⟶ _).app (op ⦋0⦌) _ = _
    dsimp only [underSliceToPullback]
    rw [pullback.lift_snd]
  have hrhs : (pullback.snd f (underSliceProjection C (f.app (op ⦋0⦌) x))).app (op ⦋0⦌)
      (pullbackUnderSliceBasepoint f x) =
      underSliceBasepoint C (f.app (op ⦋0⦌) x) := by
    dsimp only [pullbackUnderSliceBasepoint]
    change ((pullback.lift _ _ _ ≫
      pullback.snd f (underSliceProjection C (f.app (op ⦋0⦌) x))) :
      (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) = _
    rw [pullback.lift_snd]
    dsimp only [endpointVertex]
    rw [SSet.const_app,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  exact hlhs.symm.trans (h.trans hrhs)

/-- Pullback of the direct DG under-slice `underSlice directDGHomotopyCoherentNerve _`
along `chainHomotopyLocalizationToDirectDG`. -/
noncomputable abbrev dgLocalizationUnderSlicePullback (K : ComplexCategory) : SSet.{1} :=
  pullback chainHomotopyLocalizationToDirectDG
    (underSliceProjection directDGHomotopyCoherentNerve
      (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
        (chainHomotopyLocalizationVertex K)))

/-- Left fibration projection from `dgLocalizationUnderSlicePullback K` to
`chainHomotopyLocalizationQCat.obj`. -/
noncomputable abbrev dgLocalizationUnderSlicePullbackProj (K : ComplexCategory) :
    dgLocalizationUnderSlicePullback K ⟶ chainHomotopyLocalizationQCat.obj :=
  pullback.fst chainHomotopyLocalizationToDirectDG
    (underSliceProjection directDGHomotopyCoherentNerve
      (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
        (chainHomotopyLocalizationVertex K)))

private lemma dgLocalizationUnderSlicePullbackProj_leftFibration (K : ComplexCategory) :
    haveI : SSet.Quasicategory directDGHomotopyCoherentNerve :=
      directDGHomotopyCoherentNerveQCat.property
    LeftFibration (dgLocalizationUnderSlicePullbackProj K) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerve :=
    directDGHomotopyCoherentNerveQCat.property
  exact leftFibration_of_isPullback (IsPullback.of_hasPullback
    chainHomotopyLocalizationToDirectDG
    (underSliceProjection directDGHomotopyCoherentNerve
      (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
        (chainHomotopyLocalizationVertex K))))

/-- Pullback-pasting isomorphism identifying `dgPathUnderSlicePullback K` with the iterated
pullback `pullback chainHomotopyLocalizationMap (dgLocalizationUnderSlicePullbackProj K)`. -/
noncomputable def dgPathUnderSlicePullbackIso (K : ComplexCategory) :
    dgPathUnderSlicePullback K ≅
      pullback chainHomotopyLocalizationMap (dgLocalizationUnderSlicePullbackProj K) where
  hom :=
    pullback.lift
      (dgPathUnderSlicePullbackProj K)
      (pullback.lift
        (dgPathUnderSlicePullbackProj K ≫ chainHomotopyLocalizationMap)
        (dgPathUnderSlicePullbackToDirect K ≫
          (eqToIso (congrArg (underSlice directDGHomotopyCoherentNerve)
            (chainHomotopyLocalizationToDirectDG_app_vertex K).symm)).hom)
        (by
          rw [Category.assoc, chainHomotopyLocalizationToDirectDG_triangle,
            Category.assoc,
            eqToIso_underSlice_comp_projection
              (chainHomotopyLocalizationToDirectDG_app_vertex K).symm]
          exact pullback.condition))
      (by rw [pullback.lift_fst])
  inv :=
    pullback.lift
      (pullback.fst chainHomotopyLocalizationMap (dgLocalizationUnderSlicePullbackProj K))
      (pullback.snd chainHomotopyLocalizationMap (dgLocalizationUnderSlicePullbackProj K) ≫
        pullback.snd chainHomotopyLocalizationToDirectDG
          (underSliceProjection directDGHomotopyCoherentNerve
            (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
              (chainHomotopyLocalizationVertex K))) ≫
        (eqToIso (congrArg (underSlice directDGHomotopyCoherentNerve)
          (chainHomotopyLocalizationToDirectDG_app_vertex K).symm)).inv)
      (by
        rw [← chainHomotopyLocalizationToDirectDG_triangle, ← Category.assoc,
          pullback.condition, Category.assoc, Category.assoc, Category.assoc,
          eqToIso_underSlice_inv_comp_projection
            (chainHomotopyLocalizationToDirectDG_app_vertex K).symm,
          ← pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      rfl
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      rfl
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      dsimp only [dgPathUnderSlicePullbackProj]
      rw [pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
        dsimp only [dgPathUnderSlicePullbackProj]
        rw [pullback.lift_fst_assoc, pullback.condition]
      · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
        dsimp only [dgPathUnderSlicePullbackToDirect]
        rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]

@[reassoc]
lemma dgPathUnderSlicePullbackIso_hom_comp_fst (K : ComplexCategory) :
    (dgPathUnderSlicePullbackIso K).hom ≫
        pullback.fst chainHomotopyLocalizationMap (dgLocalizationUnderSlicePullbackProj K) =
      dgPathUnderSlicePullbackProj K :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma dgPathUnderSlicePullbackIso_inv_comp_proj (K : ComplexCategory) :
    (dgPathUnderSlicePullbackIso K).inv ≫ dgPathUnderSlicePullbackProj K =
      pullback.fst chainHomotopyLocalizationMap (dgLocalizationUnderSlicePullbackProj K) :=
  pullback.lift_fst _ _ _

/-- Canonical map `u_K : dgOrdinaryUnderSlice K ⟶ dgLocalizationUnderSlicePullback K`
factoring through `dgPathUnderSliceComparison K` and the pullback-pasting isomorphism. -/
noncomputable def dgOrdinaryUnderSliceToLocalizationPullback (K : ComplexCategory) :
    dgOrdinaryUnderSlice K ⟶ dgLocalizationUnderSlicePullback K :=
  dgPathUnderSliceComparison K ≫
    (dgPathUnderSlicePullbackIso K).hom ≫
    pullback.snd chainHomotopyLocalizationMap (dgLocalizationUnderSlicePullbackProj K)

@[reassoc]
lemma dgOrdinaryUnderSliceToLocalizationPullback_comp_fst (K : ComplexCategory) :
    dgOrdinaryUnderSliceToLocalizationPullback K ≫ dgLocalizationUnderSlicePullbackProj K =
      dgOrdinaryUnderSliceProj K ≫ chainHomotopyLocalizationMap := by
  dsimp only [dgOrdinaryUnderSliceToLocalizationPullback]
  rw [Category.assoc, Category.assoc, ← pullback.condition,
    dgPathUnderSlicePullbackIso_hom_comp_fst_assoc,
    dgPathUnderSliceComparison_comp_proj_assoc]

@[reassoc]
lemma dgOrdinaryUnderSliceToLocalizationPullback_comp_snd (K : ComplexCategory) :
    dgOrdinaryUnderSliceToLocalizationPullback K ≫
        pullback.snd chainHomotopyLocalizationToDirectDG
          (underSliceProjection directDGHomotopyCoherentNerve
            (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
              (chainHomotopyLocalizationVertex K))) =
      underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve
          (CategoryTheory.nerveEquiv.symm K) ≫
        (eqToIso (congrArg (underSlice directDGHomotopyCoherentNerve)
          (chainHomotopyLocalizationToDirectDG_app_vertex K).symm)).hom := by
  dsimp only [dgOrdinaryUnderSliceToLocalizationPullback, dgPathUnderSlicePullbackIso]
  rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd,
    dgPathUnderSliceComparison_comp_toDirect_assoc]
  rfl

lemma dgOrdinaryUnderSliceToLocalizationPullback_basepoint (K : ComplexCategory) :
    (dgOrdinaryUnderSliceToLocalizationPullback K).app (op ⦋0⦌)
        (underSliceBasepoint (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm K)) =
      pullbackUnderSliceBasepoint chainHomotopyLocalizationToDirectDG
        (chainHomotopyLocalizationVertex K) := by
  let xC : (CategoryTheory.nerve ComplexCategory) _⦋0⦌ := CategoryTheory.nerveEquiv.symm K
  have hhom :
      endpointVertex (underSlice (CategoryTheory.nerve ComplexCategory) xC)
          (underSliceBasepoint (CategoryTheory.nerve ComplexCategory) xC) ≫
        dgOrdinaryUnderSliceToLocalizationPullback K =
      pullback.lift
        (endpointVertex chainHomotopyLocalizationQCat.obj (chainHomotopyLocalizationVertex K))
        (endpointVertex
          (underSlice directDGHomotopyCoherentNerve
            (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
              (chainHomotopyLocalizationVertex K)))
          (underSliceBasepoint directDGHomotopyCoherentNerve
            (chainHomotopyLocalizationToDirectDG.app (op ⦋0⦌)
              (chainHomotopyLocalizationVertex K))))
        (by
          dsimp only [endpointVertex]
          rw [SSet.const_comp, SSet.const_comp, underSliceProjection_app_basepoint]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, dgOrdinaryUnderSliceToLocalizationPullback_comp_fst, pullback.lift_fst]
      dsimp only [endpointVertex, dgOrdinaryUnderSliceProj]
      have h1 :
          (SSet.const (X := (Δ[0] : SSet.{1}))
              (underSliceBasepoint (CategoryTheory.nerve ComplexCategory) xC)) ≫
            underSliceProjection (CategoryTheory.nerve ComplexCategory) xC =
          SSet.const (X := (Δ[0] : SSet.{1})) xC := by
        rw [SSet.const_comp, underSliceProjection_app_basepoint]
      rw [← Category.assoc, h1, SSet.const_comp]
      rfl
    · rw [Category.assoc, dgOrdinaryUnderSliceToLocalizationPullback_comp_snd, pullback.lift_snd]
      dsimp only [endpointVertex]
      have h2 :
          (SSet.const (X := (Δ[0] : SSet.{1}))
              (underSliceBasepoint (CategoryTheory.nerve ComplexCategory) xC)) ≫
            underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve xC =
          SSet.const (X := (Δ[0] : SSet.{1}))
            (underSliceBasepoint directDGHomotopyCoherentNerve
              (metrizableComplexNerveToDirectDGHomotopyCoherentNerve.app (op ⦋0⦌) xC)) := by
        rw [SSet.const_comp, underSliceMap_app_basepoint]
      calc
        _ = ((SSet.const (X := (Δ[0] : SSet.{1}))
                (underSliceBasepoint (CategoryTheory.nerve ComplexCategory) xC)) ≫
              underSliceMap metrizableComplexNerveToDirectDGHomotopyCoherentNerve xC) ≫
            (eqToIso (congrArg (underSlice directDGHomotopyCoherentNerve)
              (chainHomotopyLocalizationToDirectDG_app_vertex K).symm)).hom :=
          (Category.assoc _ _ _).symm
        _ = (SSet.const (X := (Δ[0] : SSet.{1}))
              (underSliceBasepoint directDGHomotopyCoherentNerve (dgDirectNerveVertex K))) ≫
            (eqToIso (congrArg (underSlice directDGHomotopyCoherentNerve)
              (chainHomotopyLocalizationToDirectDG_app_vertex K).symm)).hom := by
          rw [h2]
          rfl
        _ = _ := by
          rw [SSet.const_comp,
            eqToIso_underSlice_app_basepoint
              (chainHomotopyLocalizationToDirectDG_app_vertex K).symm]
  have happ := congrArg (fun f ↦ f.app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) hhom
  have hconst_id :
      (endpointVertex (underSlice (CategoryTheory.nerve ComplexCategory) xC)
          (underSliceBasepoint (CategoryTheory.nerve ComplexCategory) xC)).app (op ⦋0⦌)
        (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) =
      underSliceBasepoint (CategoryTheory.nerve ComplexCategory) xC := by
    dsimp only [endpointVertex]
    rw [SSet.const_app,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by ext i; fin_cases i; rfl,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  dsimp only [pullbackUnderSliceBasepoint]
  rw [← hconst_id]
  exact happ

/-- If `dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence for every
quasicategory `Q`, then `dgOrdinaryUnderSliceToLocalizationPullback K` is a
mapping-quasicategory localization at `dgOrdinaryUnderSliceMarking K`. -/
theorem dgOrdinaryUnderSliceToLocalizationPullback_mappingLocalization
    (K : ComplexCategory)
    (hcomp : ∀ Q : SSet.QCat.{1},
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q)) :
    haveI : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
      chainHomotopyLocalizationQCat.property
    haveI : SSet.Quasicategory directDGHomotopyCoherentNerve :=
      directDGHomotopyCoherentNerveQCat.property
    haveI : LeftFibration (dgLocalizationUnderSlicePullbackProj K) :=
      dgLocalizationUnderSlicePullbackProj_leftFibration K
    haveI : SSet.Quasicategory (dgLocalizationUnderSlicePullback K) :=
      SSet.quasicategory_of_innerFibration (dgLocalizationUnderSlicePullbackProj K)
    haveI : SSet.Quasicategory (dgOrdinaryUnderSlice K) :=
      haveI : LeftFibration (underSliceProjection (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm K)) :=
        underSliceProjection_leftFibration _ _
      quasicategory_of_leftFibration
        (underSliceProjection (CategoryTheory.nerve ComplexCategory)
          (CategoryTheory.nerveEquiv.symm K))
    MappingQuasicategoryLocalizationProperty (dgOrdinaryUnderSliceMarking K)
      (ObjectProperty.homMk (dgOrdinaryUnderSliceToLocalizationPullback K) :
        (⟨dgOrdinaryUnderSlice K, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨dgLocalizationUnderSlicePullback K, inferInstance⟩) := by
  have : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
    chainHomotopyLocalizationQCat.property
  have : SSet.Quasicategory directDGHomotopyCoherentNerve :=
    directDGHomotopyCoherentNerveQCat.property
  have : LeftFibration (dgLocalizationUnderSlicePullbackProj K) :=
    dgLocalizationUnderSlicePullbackProj_leftFibration K
  have : SSet.Quasicategory (dgLocalizationUnderSlicePullback K) :=
    SSet.quasicategory_of_innerFibration (dgLocalizationUnderSlicePullbackProj K)
  have : SSet.Quasicategory (dgOrdinaryUnderSlice K) :=
    have : LeftFibration (underSliceProjection (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm K)) :=
      underSliceProjection_leftFibration _ _
    quasicategory_of_leftFibration
      (underSliceProjection (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm K))
  let pL := dgLocalizationUnderSlicePullbackProj K
  let W_P : EdgeMarking (pullback chainHomotopyLocalizationMap pL) :=
    pullbackEdgeMarkingAlong (pullback.fst chainHomotopyLocalizationMap pL)
      chainHomotopyEquivalenceEdgeMarking
  have hlocP := chainHomotopyLocalization_leftFibration_pullback_mappingLocalization pL
  have hiso_hom_mark : ∀ e : (dgPathUnderSlicePullback K) _⦋1⦌,
      (dgPathUnderSlicePullbackMarking K).marked e →
        W_P.marked ((dgPathUnderSlicePullbackIso K).hom.app (op ⦋1⦌) e) := by
    intro e he
    change chainHomotopyEquivalenceEdgeMarking.marked
      (((dgPathUnderSlicePullbackIso K).hom ≫
        pullback.fst chainHomotopyLocalizationMap pL).app (op ⦋1⦌) e)
    rw [dgPathUnderSlicePullbackIso_hom_comp_fst]
    exact he
  have hiso_inv_mark : ∀ e : (pullback chainHomotopyLocalizationMap pL) _⦋1⦌,
      W_P.marked e →
        (dgPathUnderSlicePullbackMarking K).marked
          ((dgPathUnderSlicePullbackIso K).inv.app (op ⦋1⦌) e) := by
    intro e he
    change chainHomotopyEquivalenceEdgeMarking.marked
      (((dgPathUnderSlicePullbackIso K).inv ≫ dgPathUnderSlicePullbackProj K).app (op ⦋1⦌) e)
    rw [dgPathUnderSlicePullbackIso_inv_comp_proj]
    exact he
  refine ⟨?_, fun Q ↦ ?_⟩
  · intro e he
    have he1 : (dgPathUnderSlicePullbackMarking K).marked
        ((dgPathUnderSliceComparison K).app (op ⦋1⦌) e) :=
      dgPathUnderSliceComparison_preservesMarking K e he
    have he2 : W_P.marked
        (((dgPathUnderSliceComparison K ≫ (dgPathUnderSlicePullbackIso K).hom).app (op ⦋1⦌)) e) :=
      hiso_hom_mark _ he1
    have hinv := hlocP.inverts _ he2
    have hcast :
        SSet.Edge.castEndpoints
          (by
            change (pullback.snd chainHomotopyLocalizationMap pL).app (op ⦋0⦌)
                ((dgPathUnderSliceComparison K ≫ (dgPathUnderSlicePullbackIso K).hom).app (op ⦋0⦌)
                  ((dgOrdinaryUnderSlice K).δ (1 : Fin 2) e)) =
              (pullback.snd chainHomotopyLocalizationMap pL).app (op ⦋0⦌)
                ((pullback chainHomotopyLocalizationMap pL).δ (1 : Fin 2)
                  ((dgPathUnderSliceComparison K ≫
                    (dgPathUnderSlicePullbackIso K).hom).app (op ⦋1⦌) e))
            exact congrArg ((pullback.snd chainHomotopyLocalizationMap pL).app (op ⦋0⦌))
              (NatTrans.naturality_apply
                (dgPathUnderSliceComparison K ≫ (dgPathUnderSlicePullbackIso K).hom)
                (SimplexCategory.δ (1 : Fin 2)).op e))
          (by
            change (pullback.snd chainHomotopyLocalizationMap pL).app (op ⦋0⦌)
                ((dgPathUnderSliceComparison K ≫ (dgPathUnderSlicePullbackIso K).hom).app (op ⦋0⦌)
                  ((dgOrdinaryUnderSlice K).δ (0 : Fin 2) e)) =
              (pullback.snd chainHomotopyLocalizationMap pL).app (op ⦋0⦌)
                ((pullback chainHomotopyLocalizationMap pL).δ (0 : Fin 2)
                  ((dgPathUnderSliceComparison K ≫
                    (dgPathUnderSlicePullbackIso K).hom).app (op ⦋1⦌) e))
            exact congrArg ((pullback.snd chainHomotopyLocalizationMap pL).app (op ⦋0⦌))
              (NatTrans.naturality_apply
                (dgPathUnderSliceComparison K ≫ (dgPathUnderSlicePullbackIso K).hom)
                (SimplexCategory.δ (0 : Fin 2)).op e))
          ((SSet.Edge.mk' ((dgPathUnderSliceComparison K ≫
            (dgPathUnderSlicePullbackIso K).hom).app (op ⦋1⦌) e)).map
            (pullback.snd chainHomotopyLocalizationMap pL)) =
        (SSet.Edge.mk' e).map (dgOrdinaryUnderSliceToLocalizationPullback K) := by
      apply SSet.Edge.ext
      rw [SSet.Edge.castEndpoints_edge]
      rfl
    dsimp only [ObjectProperty.homMk]
    rw [← hcast]
    exact hinv.castEndpoints _ _
  · rcases hlocP.universal Q with ⟨locP⟩
    let isoRel :
        relativeInternalHomQCat W_P Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property W_P) ≅
          relativeInternalHomQCat (dgPathUnderSlicePullbackMarking K) Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property
              (dgPathUnderSlicePullbackMarking K)) :=
      { hom := relativeInternalHomPrecompQCatOfMarking
          (dgPathUnderSlicePullbackIso K).hom hiso_hom_mark Q
        inv := relativeInternalHomPrecompQCatOfMarking
          (dgPathUnderSlicePullbackIso K).inv hiso_inv_mark Q
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change relativeInternalHomPrecompOfMarking
              (dgPathUnderSlicePullbackIso K).hom hiso_hom_mark Q ≫
              relativeInternalHomPrecompOfMarking
              (dgPathUnderSlicePullbackIso K).inv hiso_inv_mark Q =
            𝟙 (relativeInternalHom W_P Q.obj : SSet.{1})
          rw [← cancel_mono (relativeInternalHom W_P Q.obj).ι]
          rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
            relativeInternalHomPrecompOfMarking_comp_ι_assoc,
            internalHomPrecomp_comp, Iso.inv_hom_id]
          simp [internalHomPrecomp]
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change relativeInternalHomPrecompOfMarking
              (dgPathUnderSlicePullbackIso K).inv hiso_inv_mark Q ≫
              relativeInternalHomPrecompOfMarking
              (dgPathUnderSlicePullbackIso K).hom hiso_hom_mark Q =
            𝟙 (relativeInternalHom (dgPathUnderSlicePullbackMarking K) Q.obj : SSet.{1})
          rw [← cancel_mono (relativeInternalHom (dgPathUnderSlicePullbackMarking K) Q.obj).ι]
          rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
            relativeInternalHomPrecompOfMarking_comp_ι_assoc,
            internalHomPrecomp_comp, Iso.hom_inv_id]
          simp [internalHomPrecomp] }
    have hiso_eq : IsBicategoricalEquivalence isoRel.hom :=
      isBicategoricalEquivalence_of_iso isoRel
    refine ⟨{
      sourceQuasicategory := locP.sourceQuasicategory
      targetQuasicategory :=
        @relativeInternalHom_quasicategory_of_quasicategory _ Q.obj Q.property
          (dgOrdinaryUnderSliceMarking K)
      comparison :=
        locP.comparison ≫
          relativeInternalHomPrecompOfMarking
            (dgPathUnderSlicePullbackIso K).hom hiso_hom_mark Q ≫
          relativeInternalHomPrecompOfMarking
            (dgPathUnderSliceComparison K) (dgPathUnderSliceComparison_preservesMarking K) Q
      comparison_comp_inclusion := by
        rw [Category.assoc, Category.assoc,
          relativeInternalHomPrecompOfMarking_comp_ι,
          relativeInternalHomPrecompOfMarking_comp_ι_assoc,
          ← Category.assoc, locP.comparison_comp_inclusion]
        dsimp only [ObjectProperty.homMk, dgOrdinaryUnderSliceToLocalizationPullback]
        rw [← internalHomPrecomp_comp, ← internalHomPrecomp_comp]
        rfl
      isEquivalence :=
        locP.isEquivalence.comp (hiso_eq.comp (hcomp Q))
    }⟩

/-- **Pullback-basepoint initiality from the DG path under-slice comparison**:
if `dgPathUnderSliceComparisonPrecomp K Q` is a bicategorical equivalence for every
quasicategory `Q : SSet.QCat.{1}`, then `ChainHomotopyToDirectDGPullbackInitial K` holds. -/
theorem chainHomotopyToDirectDGPullbackInitial_of_dgPathUnderSliceComparison
    (K : ComplexCategory)
    (hcomp : ∀ Q : SSet.QCat.{1},
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q)) :
    ChainHomotopyToDirectDGPullbackInitial K := by
  have : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
    chainHomotopyLocalizationQCat.property
  have : SSet.Quasicategory directDGHomotopyCoherentNerve :=
    directDGHomotopyCoherentNerveQCat.property
  have : LeftFibration (dgLocalizationUnderSlicePullbackProj K) :=
    dgLocalizationUnderSlicePullbackProj_leftFibration K
  have : SSet.Quasicategory (dgLocalizationUnderSlicePullback K) :=
    SSet.quasicategory_of_innerFibration (dgLocalizationUnderSlicePullbackProj K)
  have : SSet.Quasicategory (dgOrdinaryUnderSlice K) :=
    have : LeftFibration (underSliceProjection (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm K)) :=
      underSliceProjection_leftFibration _ _
    quasicategory_of_leftFibration
      (underSliceProjection (CategoryTheory.nerve ComplexCategory)
        (CategoryTheory.nerveEquiv.symm K))
  exact pullbackInitial_of_leftFibrationLocalization_and_underSliceEquiv
    chainHomotopyLocalizationToDirectDGQCatMap
    (chainHomotopyLocalizationVertex K)
    (dgLocalizationUnderSlicePullbackProj_leftFibration K)
    (ObjectProperty.homMk (dgOrdinaryUnderSliceToLocalizationPullback K) :
      (⟨dgOrdinaryUnderSlice K, inferInstance⟩ : SSet.QCat.{1}) ⟶
        ⟨dgLocalizationUnderSlicePullback K, inferInstance⟩)
    (dgOrdinaryUnderSliceToLocalizationPullback_mappingLocalization K hcomp)
    (underSliceBasepoint (CategoryTheory.nerve ComplexCategory)
      (CategoryTheory.nerveEquiv.symm K))
    (dgOrdinaryUnderSliceToLocalizationPullback_basepoint K)
    (underSliceBasepoint_initial (CategoryTheory.nerve ComplexCategory)
      (CategoryTheory.nerveEquiv.symm K))

/-- **Under-slice comparison equivalence for `chainHomotopyLocalizationToDirectDG`**:
for a fixed bounded complex `K : ComplexCategory`, if `dgPathUnderSliceComparisonPrecomp K Q`
is a bicategorical equivalence for every quasicategory `Q : SSet.QCat.{1}`, then
`underSliceToPullback chainHomotopyLocalizationToDirectDG (chainHomotopyLocalizationVertex K)`
is a bicategorical equivalence of quasicategories. -/
theorem chainHomotopyLocalizationToDirectDG_underSlice_isBicategoricalEquivalence_of_dgPathUnderSliceComparison
    (K : ComplexCategory)
    (hcomp : ∀ Q : SSet.QCat.{1},
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q)) :
    haveI : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
      chainHomotopyLocalizationQCat.property
    haveI : SSet.Quasicategory directDGHomotopyCoherentNerve :=
      directDGHomotopyCoherentNerveQCat.property
    haveI : LeftFibration (dgLocalizationUnderSlicePullbackProj K) :=
      dgLocalizationUnderSlicePullbackProj_leftFibration K
    haveI : SSet.Quasicategory (underSlice chainHomotopyLocalizationQCat.obj
        (chainHomotopyLocalizationVertex K)) :=
      SSet.quasicategory_of_innerFibration (underSliceProjection _ _)
    haveI : SSet.Quasicategory (dgLocalizationUnderSlicePullback K) :=
      SSet.quasicategory_of_innerFibration (dgLocalizationUnderSlicePullbackProj K)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (underSliceToPullback chainHomotopyLocalizationToDirectDG
          (chainHomotopyLocalizationVertex K)) :
        (⟨underSlice chainHomotopyLocalizationQCat.obj
          (chainHomotopyLocalizationVertex K), inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨dgLocalizationUnderSlicePullback K, inferInstance⟩) := by
  have : SSet.Quasicategory chainHomotopyLocalizationQCat.obj :=
    chainHomotopyLocalizationQCat.property
  have : SSet.Quasicategory directDGHomotopyCoherentNerve :=
    directDGHomotopyCoherentNerveQCat.property
  have : LeftFibration (dgLocalizationUnderSlicePullbackProj K) :=
    dgLocalizationUnderSlicePullbackProj_leftFibration K
  have hinit := chainHomotopyToDirectDGPullbackInitial_of_dgPathUnderSliceComparison K hcomp
  refine leftFibrationMap_isBicategoricalEquivalence_of_initial
    (underSliceToPullback chainHomotopyLocalizationToDirectDG
      (chainHomotopyLocalizationVertex K))
    (pullback.lift_fst _ _ _)
    (underSliceBasepoint chainHomotopyLocalizationQCat.obj
      (chainHomotopyLocalizationVertex K))
    (underSliceBasepoint_initial chainHomotopyLocalizationQCat.obj
      (chainHomotopyLocalizationVertex K))
    ?_
  rw [underSliceToPullback_basepoint chainHomotopyLocalizationToDirectDG
    (chainHomotopyLocalizationVertex K)]
  exact hinit

/-- **Fiberwise left-mapping-space equivalence**:
for a fixed bounded complex `K : ComplexCategory`, if `dgPathUnderSliceComparisonPrecomp K Q`
is a bicategorical equivalence for every quasicategory `Q : SSet.QCat.{1}`, then
`chainHomotopyLocalizationToDirectDGQCatMap` induces a bicategorical equivalence on left
mapping spaces `Map_{C[W^{-1}]}(K, L) ≃ Map_{N_{dg}}(K, L)` for every `L : ComplexCategory`. -/
theorem leftMappingSpace_chainHomotopyLocalizationToDirectDG_of_dgPathUnderSliceComparison
    (K : ComplexCategory)
    (hcomp : ∀ Q : SSet.QCat.{1},
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q))
    (L : ComplexCategory) :
    IsBicategoricalEquivalence
      (leftMappingSpaceQCatMap chainHomotopyLocalizationToDirectDGQCatMap
        (chainHomotopyLocalizationVertex K) (chainHomotopyLocalizationVertex L)) :=
  leftMappingSpace_isBicategoricalEquivalence_of_pullbackInitial
    chainHomotopyLocalizationToDirectDGQCatMap
    (chainHomotopyLocalizationVertex K)
    (chainHomotopyToDirectDGPullbackInitial_of_dgPathUnderSliceComparison K hcomp)
    (chainHomotopyLocalizationVertex L)

/-- **Obligation A closure (`MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence`)**:
reduces `MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence` completely to
`dgPathUnderSliceComparisonPrecomp K Q` being a bicategorical equivalence for all `K, Q`. -/
theorem metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_dgPathUnderSliceComparison
    (hcomp : ∀ (K : ComplexCategory) (Q : SSet.QCat.{1}),
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q)) :
    MetrizableOrdinaryToDirectDGBaseChangeIsEquivalence :=
  metrizableOrdinaryToDirectDGBaseChangeIsEquivalence_of_pullbackInitial
    (fun K ↦ chainHomotopyToDirectDGPullbackInitial_of_dgPathUnderSliceComparison K (hcomp K))

/-- **Obligation A closure (`MetrizableDirectDGMappingLocalizationProperty`)**:
reduces `MetrizableDirectDGMappingLocalizationProperty` completely to
`dgPathUnderSliceComparisonPrecomp K Q` being a bicategorical equivalence for all `K, Q`. -/
theorem metrizableDirectDGMappingLocalizationProperty_of_dgPathUnderSliceComparison
    (hcomp : ∀ (K : ComplexCategory) (Q : SSet.QCat.{1}),
      IsBicategoricalEquivalence (dgPathUnderSliceComparisonPrecomp K Q)) :
    MetrizableDirectDGMappingLocalizationProperty :=
  metrizableDirectDGMappingLocalizationProperty_of_pullbackInitial
    (fun K ↦ chainHomotopyToDirectDGPullbackInitial_of_dgPathUnderSliceComparison K (hcomp K))

end ObligationAClosure

end Infinity
end LeanLCAExactChallenge
