/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatArrowBaseChangeLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectLocalizationTransfer
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectDiagramLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStableExport

/-!
# Corner-Shape Localization from Arrow Localization, Corner Essential Surjectivity, and Narrowed Stability Transfer

This module closes the remaining diagram-localization glue for Stage 4 Obligation B
(`DirectDGDiagramLocalizationNarrowInput` in `MetrizableDGDirectLocalizationTransfer`):

1. **Section 1 (`FunctorRestrictionPullbackLocalization`)**:
   - Proves `2`-isomorphism invariance (`functorRestriction_pullback_mappingLocalization_of_twoIso`)
     for pullbacks along any functor restriction `p = internalHomPrecomp v L.obj` (`Mono v`) using
     `functorRestriction_lift_equivInterval_homotopy` and `isWLocalizationEquivalence_of_markedHomotopyEquiv`.
   - Proves the general functor-restriction pullback localization theorem
     `functorRestriction_pullback_mappingLocalization_of_simplex_horn`: for ANY
     `MappingQuasicategoryLocalizationProperty WX ell` (`ell : X ⟶ Y`), ANY `v : K₀ ⟶ K₁`
     with `Mono v`, ANY `r : Y ⟶ Fun(K₀, L)`, and the simplex inner-horn pullback condition for
     `internalHomPrecomp v L.obj`, the base-change map `pullback (ell ≫ r) p ⟶ pullback r p` is a
     mapping-quasicategory localization at the `(WX, EdgeIsEquivalence)` marking.

2. **Section 2 (`DirectDGCornerLocalizationFromArrow`)**:
   - Specializes Section 1 to `X = Fun(Δ[1], N_dg)`, `Y = Fun(Δ[1], L_dg)`,
     `ell = functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap` to discharge the
     second-stage localization (`pushoutBaseChangeSecondMap`) for BOTH `PullbackCornerShape.{1}`
     and `PushoutCornerShape.{1}` directly from arrow localization and the simplex inner-horn
     condition.
   - Identifies `pushoutBaseChangeFirstMap` for `PullbackCornerShape.{1}` and `PushoutCornerShape.{1}`
     with the pullback of `arrowVertexBaseChangeFirstMap` along `internalHomPrecomp (δ 0 / δ 1) N_dg`.

3. **Section 3 (`DirectDGCornerEssentialSurjectivity`)**:
   - Exports unconditional vertex-level `InEssentialImage` for `functorQCatPostcomp` on `Δ[1]`,
     `PullbackCornerShape.{1}`, and `PushoutCornerShape.{1}` from `MetrizableDGCalculusOfFractions`.

4. **Section 4 (`DirectDGKanExtensionInvarianceAndNarrowAssembly`)**:
   - Reduces `InvertsMarkedEdges` for the direct-DG pullback and pushout Kan extensions to
     vertex-level `EdgeIsEquivalence` at the four vertices of `SquareShape.{1}`.
   - Assembles `DirectDGDiagramLocalizationNarrowInput` and
     `StableSquareCalculus directDGEquivalenceForcingQCat` via
     `directDGEquivalenceForcing_stableSquareCalculus_of_narrowInput` with zero gluing and zero
     corner-essential-surjectivity hypotheses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped MonoidalCategory Bicategory Simplicial

universe u

/-! ## Section 1: General Functor-Restriction Pullback Localization -/

section FunctorRestrictionPullbackLocalization

private lemma edgeIsEquivalence_of_edge_eq_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} {e₁ : SSet.Edge x₁ y₁} {e₂ : SSet.Edge x₂ y₂}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₂) :
    EdgeIsEquivalence e₁ :=
  edgeIsEquivalence_of_edge_eq e₁ e₂ h he

/-- Maximum map `J ⊗ J ⟶ J` on `nerve EquivalenceInterval`, sending `(g₁, g₂)` to `0` iff both
are `0` and to `1` otherwise. -/
def equivIntervalJJMaxMap :
    CategoryTheory.nerve EquivalenceInterval.{u} ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶
      CategoryTheory.nerve EquivalenceInterval.{u} where
  app U := TypeCat.ofHom fun ⟨g₁, g₂⟩ ↦
    { obj := fun i ↦
        if g₁.obj i = EquivalenceInterval.zero ∧ g₂.obj i = EquivalenceInterval.zero
        then EquivalenceInterval.zero
        else EquivalenceInterval.one
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality _ _ _ := by
    ext ⟨g₁, g₂⟩
    apply ComposableArrows.ext (fun _ ↦ rfl)
    intro _ _; exact PUnit.ext _ _

/-- Involution `J ⟶ J` on `nerve EquivalenceInterval` swapping `zero` and `one`. -/
def equivIntervalSwap :
    CategoryTheory.nerve EquivalenceInterval.{u} ⟶ CategoryTheory.nerve EquivalenceInterval.{u} where
  app U := TypeCat.ofHom fun g ↦
    { obj := fun i ↦
        if g.obj i = EquivalenceInterval.zero
        then EquivalenceInterval.one
        else EquivalenceInterval.zero
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality _ _ _ := by
    ext g
    apply ComposableArrows.ext (fun _ ↦ rfl)
    intro _ _; exact PUnit.ext _ _

private lemma equivInterval_eq_zero_or_one (x : EquivalenceInterval.{u}) :
    x = EquivalenceInterval.zero ∨ x = EquivalenceInterval.one := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem equivIntervalSwap_comp_swap :
    equivIntervalSwap.{u} ≫ equivIntervalSwap.{u} = 𝟙 _ := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro g
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
  change (if (if g.obj i = EquivalenceInterval.zero then EquivalenceInterval.one
      else EquivalenceInterval.zero) = EquivalenceInterval.zero
    then EquivalenceInterval.one else EquivalenceInterval.zero) = g.obj i
  rcases equivInterval_eq_zero_or_one (g.obj i) with h | h <;> rw [h] <;> simp

theorem equivIntervalJJMaxMap_at_zero :
    CartesianMonoidalCategory.lift (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ equivalenceIntervalZeroInclusion.{u}) ≫
      equivIntervalJJMaxMap.{u} = 𝟙 _ := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro g
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
  have hg0 : (equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
      EquivalenceInterval.zero := rfl
  change (if g.obj i = EquivalenceInterval.zero ∧
      (equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
        EquivalenceInterval.zero
    then EquivalenceInterval.zero else EquivalenceInterval.one) = g.obj i
  rw [hg0]
  rcases equivInterval_eq_zero_or_one (g.obj i) with h | h <;> rw [h] <;> simp

theorem equivIntervalJJMaxMap_at_one :
    CartesianMonoidalCategory.lift (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ equivalenceIntervalOneInclusion.{u}) ≫
      equivIntervalJJMaxMap.{u} =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ equivalenceIntervalOneInclusion.{u} := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro g
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
  have hg1 : (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
      EquivalenceInterval.one := rfl
  change (if g.obj i = EquivalenceInterval.zero ∧
      (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
        EquivalenceInterval.zero
    then EquivalenceInterval.zero else EquivalenceInterval.one) =
    (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i
  rw [hg1]; simp

theorem equivIntervalJJMaxMap_left_one :
    CartesianMonoidalCategory.lift
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ equivalenceIntervalOneInclusion.{u})
      (𝟙 (CategoryTheory.nerve EquivalenceInterval.{u})) ≫
      equivIntervalJJMaxMap.{u} =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ equivalenceIntervalOneInclusion.{u} := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro g
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
  have hg1 : (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
      EquivalenceInterval.one := rfl
  change (if (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i =
        EquivalenceInterval.zero ∧ g.obj i = EquivalenceInterval.zero
    then EquivalenceInterval.zero else EquivalenceInterval.one) =
    (equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)).obj i
  rw [hg1]; simp

/-- Canonical `(WX, EdgeIsEquivalence)` edge marking on `pullback f (internalHomPrecomp v L.obj)`. -/
def functorRestrictionPullbackMarking
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) (L : SSet.QCat.{u})
    {X : SSet.{u}} (WX : EdgeMarking X)
    (f : X ⟶ (ihom K₀).obj L.obj) :
    EdgeMarking (pullback f (internalHomPrecomp v L.obj)) where
  marked e :=
    WX.marked ((pullback.fst f (internalHomPrecomp v L.obj)).app (op ⦋1⦌) e) ∧
    EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd f (internalHomPrecomp v L.obj)).app (op ⦋1⦌) e))
  id_marked x := by
    refine ⟨?_, ?_⟩
    · have h := congrArg SSet.Edge.edge
        (SSet.Edge.map_id x (pullback.fst f (internalHomPrecomp v L.obj)))
      change WX.marked ((SSet.Edge.id x).map (pullback.fst f (internalHomPrecomp v L.obj))).edge
      rw [h]; exact WX.id_marked _
    · have h := congrArg SSet.Edge.edge
        (SSet.Edge.map_id x (pullback.snd f (internalHomPrecomp v L.obj)))
      change EdgeIsEquivalence (SSet.Edge.mk'
        ((SSet.Edge.id x).map (pullback.snd f (internalHomPrecomp v L.obj))).edge)
      rw [h]
      exact (qcatEquivEdgeMarking ((ihom K₁).obj L.obj)).id_marked _

/-- Canonical `EquivalenceForcingSystem` on any quasicategory `X` with edge marking `W`,
indexing all `W`-marked edges. -/
def canonicalEquivalenceForcingSystem (X : SSet.QCat.{u}) (W : EdgeMarking X.obj) :
    EquivalenceForcingSystem X W where
  Idx := { e : X.obj _⦋1⦌ // W.marked e }
  arrow a := SSet.yonedaEquiv.symm a.1
  arrow_marked a := by
    rw [Equiv.apply_symm_apply]
    exact a.2
  marked_iff e he := Or.inr ⟨⟨e, he⟩, Equiv.apply_symm_apply SSet.yonedaEquiv e⟩

/-- Product edge marking on `X ⊗ J` induced by `WX` on `X` (requiring only the `X`-projection
to be `WX`-marked). -/
def prodEquivIntervalMarking {X : SSet.{u}} (WX : EdgeMarking X) :
    EdgeMarking (X ⊗ CategoryTheory.nerve EquivalenceInterval.{u}) where
  marked e := WX.marked ((CartesianMonoidalCategory.fst X _).app (op ⦋1⦌) e)
  id_marked x := by
    have h := congrArg SSet.Edge.edge
      (SSet.Edge.map_id x (CartesianMonoidalCategory.fst X
        (CategoryTheory.nerve EquivalenceInterval.{u})))
    change WX.marked ((SSet.Edge.id x).map
      (CartesianMonoidalCategory.fst X (CategoryTheory.nerve EquivalenceInterval.{u}))).edge
    rw [h]; exact WX.id_marked _

private lemma edgeIsEquivalence_of_equivInterval_map {Q : SSet.{u}} [SSet.Quasicategory Q]
    (γ : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Q) :
    EdgeIsEquivalence (SSet.Edge.mk'
      ((equivalenceIntervalInclusion.{u} ≫ γ).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  have h1 : EdgeIsEquivalence (SSet.Edge.mk' (equivalenceIntervalRestriction γ)) :=
    equivalenceIntervalRestriction_isEquivalence γ
  have heq :
      ((equivalenceIntervalInclusion.{u} ≫ γ).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      equivalenceIntervalRestriction γ := by
    change γ.app (op ⦋1⦌) (SSet.yonedaEquiv equivalenceIntervalInclusion.{u}) = _
    rw [equivalenceIntervalInclusion, Equiv.apply_symm_apply]
    rfl
  rw [heq]
  exact h1

private lemma corner_edgeIsEquivalence_comp_simplex {Q : SSet.{u}} (s : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 s)))
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 s))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 s)) := by
  have h02 : Q.δ 0 (Q.δ 2 s) = Q.δ 1 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have h01 : Q.δ 0 (Q.δ 1 s) = Q.δ 0 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (0 : Fin 2)) (by decide)) s
  have h12 : Q.δ 1 (Q.δ 2 s) = Q.δ 1 (Q.δ 1 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (1 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have hcomp : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.δ 2 s))
      (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s)))
      (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) :=
    ⟨s, rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl⟩
  have h1' := EdgeIsEquivalence.comp hcomp h2 (EdgeIsEquivalence.castEndpoints h0 h02 h01)
  have hback : SSet.Edge.castEndpoints h12.symm rfl
      (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) = SSet.Edge.mk' (Q.δ 1 s) := by
    apply SSet.Edge.ext; simp
  rw [← hback]
  exact EdgeIsEquivalence.castEndpoints h1' h12.symm rfl

private lemma corner_edgeIsEquivalence_of_comp_left_simplex {Q : SSet.{u}} (s : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 2 s)))
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 1 s))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ 0 s)) := by
  have h02 : Q.δ 0 (Q.δ 2 s) = Q.δ 1 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have h01 : Q.δ 0 (Q.δ 1 s) = Q.δ 0 (Q.δ 0 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (0 : Fin 2))
      (j := (0 : Fin 2)) (by decide)) s
  have h12 : Q.δ 1 (Q.δ 2 s) = Q.δ 1 (Q.δ 1 s) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Q) (i := (1 : Fin 2))
      (j := (1 : Fin 2)) (by decide)) s
  have hcomp : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.δ 2 s))
      (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s)))
      (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) :=
    ⟨s, rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl, by simp [SSet.Edge.castEndpoints_edge]; rfl⟩
  have h1' : EdgeIsEquivalence (SSet.Edge.castEndpoints h12 rfl (SSet.Edge.mk' (Q.δ 1 s))) :=
    EdgeIsEquivalence.castEndpoints h1 h12 rfl
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ 2 s)).toTruncated) := h2
  have hcomp_iso : IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ 2 s)).toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s))).toTruncated) := by
    rw [SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated]
    exact h1'
  have h0' : EdgeIsEquivalence (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s))) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _
      (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.δ 2 s)).toTruncated) _
      inferInstance hcomp_iso
  have hback : SSet.Edge.castEndpoints h02.symm h01.symm
      (SSet.Edge.castEndpoints h02 h01 (SSet.Edge.mk' (Q.δ 0 s))) = SSet.Edge.mk' (Q.δ 0 s) := by
    apply SSet.Edge.ext; simp
  rw [← hback]
  exact EdgeIsEquivalence.castEndpoints h0' h02.symm h01.symm

/-- **Section at `1 ∈ J` of a `J`-homotopy pullback along `internalHomPrecomp v L.obj` is an
`IsWLocalizationEquivalence`**: for any `Φ : X ⊗ J ⟶ Fun(K₀, L)`, the inclusion
`ι₁ : pullback (j₁ ≫ Φ) p ⟶ pullback Φ p` is a marked homotopy equivalence, hence an
`IsWLocalizationEquivalence`. -/
theorem functorRestriction_pullback_sectionOne_isWLocalizationEquivalence
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    {X : SSet.{u}} (WX : EdgeMarking X)
    (Φ : X ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj) :
    let J := CategoryTheory.nerve EquivalenceInterval.{u}
    let p := internalHomPrecomp v L.obj
    let j1 : X ⟶ X ⊗ J :=
      CartesianMonoidalCategory.lift (𝟙 X)
        (SSet.stdSimplex.isTerminalObj₀.from X ≫ equivalenceIntervalOneInclusion.{u})
    let E1 := pullback (j1 ≫ Φ) p
    let EΦ := pullback Φ p
    let ι1 : E1 ⟶ EΦ :=
      pullback.lift (pullback.fst (j1 ≫ Φ) p ≫ j1) (pullback.snd (j1 ≫ Φ) p)
        (by rw [Category.assoc]; exact pullback.condition)
    have hPres : ∀ e : E1 _⦋1⦌,
        (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ)).marked e →
          (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ).marked
            (ι1.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · change WX.marked
          ((ι1 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X J).app (op ⦋1⦌) e)
        rw [← Category.assoc, pullback.lift_fst, Category.assoc]
        have hj : j1 ≫ CartesianMonoidalCategory.fst X J = 𝟙 X :=
          CartesianMonoidalCategory.lift_fst _ _
        rw [hj, Category.comp_id]; exact h1
      · change EdgeIsEquivalence (SSet.Edge.mk' ((ι1 ≫ pullback.snd Φ p).app (op ⦋1⦌) e))
        rw [pullback.lift_snd]; exact h2
    IsWLocalizationEquivalence
      (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ))
      (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ)
      ι1 hPres := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  intro J p j1 E1 EΦ ι1 hPres
  let aΦ : EΦ ⟶ X := pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X J
  let tΦ : EΦ ⟶ J := pullback.fst Φ p ≫ CartesianMonoidalCategory.snd X J
  -- Build the base homotopy `w_ret : EΦ ⊗ J ⟶ Fun(K₀, L)` contracting `tΦ` to `1`.
  let wBase : EΦ ⊗ J ⟶ X ⊗ J :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst EΦ J ≫ aΦ)
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst EΦ J ≫ tΦ)
        (CartesianMonoidalCategory.snd EΦ J) ≫ equivIntervalJJMaxMap.{u})
  let wRet : EΦ ⊗ J ⟶ (ihom K₀).obj L.obj := wBase ≫ Φ
  have hwRet_zero :
      CartesianMonoidalCategory.lift (𝟙 EΦ)
        (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) ≫ wRet =
      pullback.snd Φ p ≫ p := by
    have hbase0 :
        CartesianMonoidalCategory.lift (𝟙 EΦ)
          (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) ≫ wBase =
        pullback.fst Φ p := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.id_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
        have hl : CartesianMonoidalCategory.lift (𝟙 EΦ)
              (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst EΦ J ≫ tΦ)
              (CartesianMonoidalCategory.snd EΦ J) =
          tΦ ≫ CartesianMonoidalCategory.lift (𝟙 J)
            (SSet.stdSimplex.isTerminalObj₀.from J ≫ equivalenceIntervalZeroInclusion.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
              CartesianMonoidalCategory.lift_fst, Category.id_comp,
              Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
            rw [← Category.assoc]
            exact congrArg (· ≫ equivalenceIntervalZeroInclusion.{u})
              (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        rw [hl, Category.assoc, equivIntervalJJMaxMap_at_zero, Category.comp_id]
    rw [← Category.assoc, hbase0]
    exact pullback.condition
  obtain ⟨H, hH0, hHp⟩ :=
    functorRestriction_lift_equivInterval_homotopy v L (pullback.snd Φ p) wRet hwRet_zero
  -- Retraction `r1 : EΦ ⟶ E1` obtained by evaluating `H` at `1 ∈ J`.
  let e1Sec : EΦ ⟶ EΦ ⊗ J :=
    CartesianMonoidalCategory.lift (𝟙 EΦ)
      (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalOneInclusion.{u})
  have hbase1 : e1Sec ≫ wBase = aΦ ≫ j1 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp, Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      have hl : e1Sec ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst EΦ J ≫ tΦ)
            (CartesianMonoidalCategory.snd EΦ J) =
        tΦ ≫ CartesianMonoidalCategory.lift (𝟙 J)
          (SSet.stdSimplex.isTerminalObj₀.from J ≫ equivalenceIntervalOneInclusion.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, Category.id_comp,
            Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
        · simp only [e1Sec, Category.assoc, CartesianMonoidalCategory.lift_snd]
          rw [← Category.assoc]
          exact congrArg (· ≫ equivalenceIntervalOneInclusion.{u})
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hl, Category.assoc, equivIntervalJJMaxMap_at_one]
      simp only [j1, Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ equivalenceIntervalOneInclusion.{u})
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hr1_cond : aΦ ≫ (j1 ≫ Φ) = (e1Sec ≫ H) ≫ p := by
    dsimp only [p]
    rw [Category.assoc e1Sec H, hHp]
    dsimp only [wRet]
    rw [← Category.assoc e1Sec wBase Φ, hbase1]
    dsimp only [aΦ]
    rw [Category.assoc, Category.assoc, Category.assoc]
  let r1 : EΦ ⟶ E1 := pullback.lift aΦ (e1Sec ≫ H) hr1_cond
  -- `r1` preserves the markings: `aΦ` preserves `WX`, and `e1Sec ≫ H` is `J`-homotopic to `snd Φ p`
  -- hence preserves `EdgeIsEquivalence`.
  have hr1_pres : ∀ e : EΦ _⦋1⦌,
      (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ).marked e →
        (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ)).marked (r1.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change WX.marked ((r1 ≫ pullback.fst (j1 ≫ Φ) p).app (op ⦋1⦌) e)
      rw [pullback.lift_fst]; exact h1
    · change EdgeIsEquivalence (SSet.Edge.mk' ((r1 ≫ pullback.snd (j1 ≫ Φ) p).app (op ⦋1⦌) e))
      rw [pullback.lift_snd]
      let eMap : (Δ[1] : SSet.{u}) ⟶ EΦ := SSet.yonedaEquiv.symm e
      let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom K₁).obj L.obj :=
        (eMap ⊗ₘ equivalenceIntervalInclusion.{u}) ≫ H
      let d0 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const stdSimplex1Vertex0)
      let d1 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const stdSimplex1Vertex1)
      let v0 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 _)
      let v1 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 _)
      let diag : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)
      let σUpper : ((ihom K₁).obj L.obj) _⦋2⦌ :=
        sq.app (op ⦋2⦌)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
      let σLower : ((ihom K₁).obj L.obj) _⦋2⦌ :=
        sq.app (op ⦋2⦌)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
      have hU2 : ((ihom K₁).obj L.obj).δ 2 σUpper =
          (d0 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have hnat := ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (2 : Fin 3)).op)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
        refine hnat.symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext <;>
          (apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext;
            apply OrderHom.ext; funext i; fin_cases i <;> rfl)
      have hU0 : ((ihom K₁).obj L.obj).δ 0 σUpper =
          (v1 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have hnat := ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (0 : Fin 3)).op)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
        refine hnat.symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext <;>
          (apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext;
            apply OrderHom.ext; funext i; fin_cases i <;> rfl)
      have hU1 : ((ihom K₁).obj L.obj).δ 1 σUpper =
          (diag ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have hnat := ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (1 : Fin 3)).op)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
        refine hnat.symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext <;>
          (apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext;
            apply OrderHom.ext; funext i; fin_cases i <;> rfl)
      have hL2 : ((ihom K₁).obj L.obj).δ 2 σLower =
          (v0 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have hnat := ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (2 : Fin 3)).op)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
        refine hnat.symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext <;>
          (apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext;
            apply OrderHom.ext; funext i; fin_cases i <;> rfl)
      have hL0 : ((ihom K₁).obj L.obj).δ 0 σLower =
          (d1 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have hnat := ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (0 : Fin 3)).op)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
        refine hnat.symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext <;>
          (apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext;
            apply OrderHom.ext; funext i; fin_cases i <;> rfl)
      have hL1 : ((ihom K₁).obj L.obj).δ 1 σLower =
          (diag ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        have hnat := ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (1 : Fin 3)).op)
          ((SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2))) :
            ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj (op ⦋2⦌))
        refine hnat.symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext <;>
          (apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext;
            apply OrderHom.ext; funext i; fin_cases i <;> rfl)
      have hd0_eq : d0 ≫ sq = eMap ≫ pullback.snd Φ p := by
        have hfac : d0 ≫ (eMap ⊗ₘ equivalenceIntervalInclusion.{u}) =
            eMap ≫ CartesianMonoidalCategory.lift (𝟙 EΦ)
              (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [d0]
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
            change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 0 U) =
              equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
            refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
        rw [← Category.assoc, hfac, Category.assoc, hH0]
      have hd1_eq : d1 ≫ sq = eMap ≫ (e1Sec ≫ H) := by
        have hfac : d1 ≫ (eMap ⊗ₘ equivalenceIntervalInclusion.{u}) = eMap ≫ e1Sec := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [d1, e1Sec]
            rw [CartesianMonoidalCategory.lift_fst]
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
            change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 1 U) =
              equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
            refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
        rw [← Category.assoc, hfac, Category.assoc]
      have hv0_eq : v0 ≫ sq =
          equivalenceIntervalInclusion.{u} ≫
            (CartesianMonoidalCategory.lift (SSet.const (eMap.app (op ⦋0⦌) stdSimplex1Vertex0))
              (𝟙 J) ≫ H) := by
        dsimp only [sq]
        rw [← Category.assoc, ← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          change eMap.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
              stdSimplex1Vertex0) =
            EΦ.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (eMap.app (op ⦋0⦌) stdSimplex1Vertex0)
          exact NatTrans.naturality_apply eMap (SimplexCategory.const U.unop ⦋0⦌ 0).op _
        · dsimp only [J]; simp [v0]
      have hv1_eq : v1 ≫ sq =
          equivalenceIntervalInclusion.{u} ≫
            (CartesianMonoidalCategory.lift (SSet.const (eMap.app (op ⦋0⦌) stdSimplex1Vertex1))
              (𝟙 J) ≫ H) := by
        dsimp only [sq]
        rw [← Category.assoc, ← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          change eMap.app U ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
              stdSimplex1Vertex1) =
            EΦ.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (eMap.app (op ⦋0⦌) stdSimplex1Vertex1)
          exact NatTrans.naturality_apply eMap (SimplexCategory.const U.unop ⦋0⦌ 0).op _
        · dsimp only [J]; simp [v1]
      have heU2 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom K₁).obj L.obj).δ 2 σUpper)) := by
        rw [hU2, hd0_eq]
        have hval : (eMap ≫ pullback.snd Φ p).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            (pullback.snd Φ p).app (op ⦋1⦌) e := by
          change (pullback.snd Φ p).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) = _
          rw [Equiv.apply_symm_apply]
        rw [hval]; exact h2
      have heU0 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom K₁).obj L.obj).δ 0 σUpper)) := by
        rw [hU0, hv1_eq]
        exact edgeIsEquivalence_of_equivInterval_map _
      have heL2 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom K₁).obj L.obj).δ 2 σLower)) := by
        rw [hL2, hv0_eq]
        exact edgeIsEquivalence_of_equivInterval_map _
      have heDiag : EdgeIsEquivalence (SSet.Edge.mk' (((ihom K₁).obj L.obj).δ 1 σUpper)) :=
        corner_edgeIsEquivalence_comp_simplex σUpper heU2 heU0
      have heL1 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom K₁).obj L.obj).δ 1 σLower)) := by
        rw [hL1, ← hU1]; exact heDiag
      have heL0 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom K₁).obj L.obj).δ 0 σLower)) :=
        corner_edgeIsEquivalence_of_comp_left_simplex σLower heL2 heL1
      rw [hL0, hd1_eq] at heL0
      have hval : (eMap ≫ (e1Sec ≫ H)).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          (e1Sec ≫ H).app (op ⦋1⦌) e := by
        change (e1Sec ≫ H).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) = _
        rw [Equiv.apply_symm_apply]
      rwa [hval] at heL0
  -- Homotopy `HY : Δ[1] ⊗ EΦ ⟶ EΦ` from `𝟙 EΦ` to `r1 ≫ ι1`.
  let swapEΦ : (Δ[1] : SSet.{u}) ⊗ EΦ ⟶ EΦ ⊗ J :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) EΦ)
      (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) EΦ ≫ equivalenceIntervalInclusion.{u})
  let HY : (Δ[1] : SSet.{u}) ⊗ EΦ ⟶ EΦ :=
    pullback.lift (swapEΦ ≫ wBase) (swapEΦ ≫ H)
      (by dsimp only [p]; rw [Category.assoc swapEΦ H, hHp, Category.assoc])
  have hHY0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 EΦ) ≫ HY = 𝟙 EΦ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc]
      have hsw0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 EΦ) ≫ swapEΦ =
          CartesianMonoidalCategory.lift (𝟙 EΦ)
            (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_fst]
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 0 U) =
            equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
          refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
      rw [hsw0]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.id_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
        have hl : CartesianMonoidalCategory.lift (𝟙 EΦ)
              (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) ≫
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst EΦ J ≫ tΦ)
              (CartesianMonoidalCategory.snd EΦ J) =
          tΦ ≫ CartesianMonoidalCategory.lift (𝟙 J)
            (SSet.stdSimplex.isTerminalObj₀.from J ≫ equivalenceIntervalZeroInclusion.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
              CartesianMonoidalCategory.lift_fst, Category.id_comp,
              Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
          · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
            rw [← Category.assoc]
            exact congrArg (· ≫ equivalenceIntervalZeroInclusion.{u})
              (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        rw [hl, Category.assoc, equivIntervalJJMaxMap_at_zero, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc]
      have hsw0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 EΦ) ≫ swapEΦ =
          CartesianMonoidalCategory.lift (𝟙 EΦ)
            (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_fst]
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 0 U) =
            equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
          refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
      rw [hsw0, hH0]
  have hHY1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 EΦ) ≫ HY = r1 ≫ ι1 := by
    have hsw1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 EΦ) ≫ swapEΦ = e1Sec := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_fst]
      · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 1 U) =
          equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
        refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hsw1, hbase1,
        Category.assoc r1 ι1, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hsw1,
        Category.assoc r1 ι1, pullback.lift_snd, pullback.lift_snd]
  have hHY_mark : ∀ y : EΦ _⦋0⦌,
      (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ).marked
        (HY.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            EΦ.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
            ((Δ[1] : SSet.{u}) ⊗ EΦ).obj (op ⦋1⦌))) := by
    intro y
    refine ⟨?_, ?_⟩
    · change WX.marked
        ((HY ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X J).app (op ⦋1⦌) _)
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
        ← Category.assoc, CartesianMonoidalCategory.lift_fst]
      have hid := congrArg SSet.Edge.edge (SSet.Edge.map_id y aΦ)
      change WX.marked (aΦ.app (op ⦋1⦌) (EΦ.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y))
      have hσ : EΦ.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = (SSet.Edge.id y).edge := by
        have hmor : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext i; fin_cases i <;> rfl
        rw [hmor]; rfl
      rw [hσ]
      change WX.marked ((SSet.Edge.id y).map aΦ).edge
      rw [hid]; exact WX.id_marked _
    · change EdgeIsEquivalence (SSet.Edge.mk' ((HY ≫ pullback.snd Φ p).app (op ⦋1⦌) _))
      rw [pullback.lift_snd]
      let γ : J ⟶ (ihom K₁).obj L.obj :=
        CartesianMonoidalCategory.lift (SSet.const y) (𝟙 J) ≫ H
      have hval : (swapEΦ ≫ H).app (op ⦋1⦌)
            ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              EΦ.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) :
              ((Δ[1] : SSet.{u}) ⊗ EΦ).obj (op ⦋1⦌)) =
          (equivalenceIntervalInclusion.{u} ≫ γ).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := rfl
      rw [hval]
      exact edgeIsEquivalence_of_equivInterval_map γ
  -- Homotopy `HX : Δ[1] ⊗ E1 ⟶ E1` from `𝟙 E1` to `ι1 ≫ r1`:
  let swapE1 : (Δ[1] : SSet.{u}) ⊗ E1 ⟶ EΦ ⊗ J :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E1 ≫ ι1)
      (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) E1 ≫ equivalenceIntervalInclusion.{u})
  have hX_cond :
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E1 ≫ pullback.fst (j1 ≫ Φ) p) ≫ (j1 ≫ Φ) =
      (swapE1 ≫ H) ≫ p := by
    dsimp only [p]
    rw [Category.assoc swapE1 H, hHp, ← Category.assoc]
    change _ = (swapE1 ≫ wBase) ≫ Φ
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [j1, swapE1, wBase, aΦ, ι1, p, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst_assoc, pullback.lift_fst_assoc, Category.comp_id]
    · dsimp only [j1, wBase]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.assoc swapE1, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      have ht1 : ι1 ≫ tΦ = SSet.stdSimplex.isTerminalObj₀.from E1 ≫ equivalenceIntervalOneInclusion.{u} := by
        dsimp only [tΦ, ι1, j1]
        rw [← Category.assoc, pullback.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_snd,
          ← Category.assoc]
        exact congrArg (· ≫ equivalenceIntervalOneInclusion.{u})
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      have hl : swapE1 ≫
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst EΦ J ≫ tΦ)
            (CartesianMonoidalCategory.snd EΦ J) =
        (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) E1 ≫ equivalenceIntervalInclusion.{u}) ≫
          CartesianMonoidalCategory.lift
            (SSet.stdSimplex.isTerminalObj₀.from J ≫ equivalenceIntervalOneInclusion.{u})
            (𝟙 J) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst, Category.assoc, ht1,
            Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ equivalenceIntervalOneInclusion.{u})
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        · dsimp only [J]; simp [swapE1]
      rw [← Category.assoc swapE1, hl,
        Category.assoc (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) E1 ≫
          equivalenceIntervalInclusion.{u}),
        equivIntervalJJMaxMap_left_one, ← Category.assoc]
      exact congrArg (· ≫ equivalenceIntervalOneInclusion.{u})
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let HX : (Δ[1] : SSet.{u}) ⊗ E1 ⟶ E1 :=
    pullback.lift
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E1 ≫ pullback.fst (j1 ≫ Φ) p)
      (swapE1 ≫ H)
      hX_cond
  have hHX0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E1) ≫ HX = 𝟙 E1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc]
      have hsw0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E1) ≫ swapE1 =
          ι1 ≫ CartesianMonoidalCategory.lift (𝟙 EΦ)
            (SSet.stdSimplex.isTerminalObj₀.from EΦ ≫ equivalenceIntervalZeroInclusion.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, Category.id_comp, Category.assoc,
            CartesianMonoidalCategory.lift_fst, Category.comp_id]
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 0 U) =
            equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
          refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
      rw [hsw0, Category.assoc, hH0, pullback.lift_snd]
  have hHX1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E1) ≫ HX = ι1 ≫ r1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.id_comp, Category.assoc, pullback.lift_fst]
      dsimp only [aΦ]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
        Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        Category.assoc ι1 r1, pullback.lift_snd]
      have hsw1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E1) ≫ swapE1 =
          ι1 ≫ e1Sec := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
            CartesianMonoidalCategory.lift_snd, Category.id_comp, Category.assoc,
            CartesianMonoidalCategory.lift_fst, Category.comp_id]
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 1 U) =
            equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
          refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
      rw [hsw1, Category.assoc]
  have hHX_mark : ∀ x : E1 _⦋0⦌,
      (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ)).marked
        (HX.app (op ⦋1⦌)
          ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            E1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
            ((Δ[1] : SSet.{u}) ⊗ E1).obj (op ⦋1⦌))) := by
    intro x
    refine ⟨?_, ?_⟩
    · change WX.marked ((HX ≫ pullback.fst (j1 ≫ Φ) p).app (op ⦋1⦌) _)
      rw [pullback.lift_fst]
      have hid := congrArg SSet.Edge.edge (SSet.Edge.map_id x (pullback.fst (j1 ≫ Φ) p))
      change WX.marked ((pullback.fst (j1 ≫ Φ) p).app (op ⦋1⦌)
        (E1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x))
      have hσ : E1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = (SSet.Edge.id x).edge := by
        have hmor : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext i; fin_cases i <;> rfl
        rw [hmor]; rfl
      rw [hσ]
      change WX.marked ((SSet.Edge.id x).map (pullback.fst (j1 ≫ Φ) p)).edge
      rw [hid]; exact WX.id_marked _
    · change EdgeIsEquivalence (SSet.Edge.mk' ((HX ≫ pullback.snd (j1 ≫ Φ) p).app (op ⦋1⦌) _))
      rw [pullback.lift_snd]
      let γ : J ⟶ (ihom K₁).obj L.obj :=
        CartesianMonoidalCategory.lift (SSet.const (ι1.app (op ⦋0⦌) x)) (𝟙 J) ≫ H
      have hval : (swapE1 ≫ H).app (op ⦋1⦌)
            ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              E1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
              ((Δ[1] : SSet.{u}) ⊗ E1).obj (op ⦋1⦌)) =
          (equivalenceIntervalInclusion.{u} ≫ γ).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        change H.app (op ⦋1⦌)
            ((ι1.app (op ⦋1⦌) (E1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x),
              equivalenceIntervalInclusion.{u}.app (op ⦋1⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :
              (EΦ ⊗ J).obj (op ⦋1⦌)) =
          H.app (op ⦋1⦌)
            ((EΦ.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ι1.app (op ⦋0⦌) x),
              equivalenceIntervalInclusion.{u}.app (op ⦋1⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :
              (EΦ ⊗ J).obj (op ⦋1⦌))
        congr 2
        exact NatTrans.naturality_apply ι1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
      rw [hval]
      exact edgeIsEquivalence_of_equivInterval_map γ
  exact (isWLocalizationEquivalence_of_markedHomotopyEquiv ι1 r1 hPres hr1_pres
    HX hHX0 hHX1 hHX_mark HY hHY0 hHY1 hHY_mark).1

/-- **Section at `0 ∈ J` of a `J`-homotopy pullback along `internalHomPrecomp v L.obj` is an
`IsWLocalizationEquivalence`**: obtained by conjugating
`functorRestriction_pullback_sectionOne_isWLocalizationEquivalence` with the involution
`equivIntervalSwap`. -/
theorem functorRestriction_pullback_sectionZero_isWLocalizationEquivalence
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    {X : SSet.{u}} (WX : EdgeMarking X)
    (Φ : X ⊗ CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K₀).obj L.obj) :
    let J := CategoryTheory.nerve EquivalenceInterval.{u}
    let p := internalHomPrecomp v L.obj
    let j0 : X ⟶ X ⊗ J :=
      CartesianMonoidalCategory.lift (𝟙 X)
        (SSet.stdSimplex.isTerminalObj₀.from X ≫ equivalenceIntervalZeroInclusion.{u})
    let E0 := pullback (j0 ≫ Φ) p
    let EΦ := pullback Φ p
    let ι0 : E0 ⟶ EΦ :=
      pullback.lift (pullback.fst (j0 ≫ Φ) p ≫ j0) (pullback.snd (j0 ≫ Φ) p)
        (by rw [Category.assoc]; exact pullback.condition)
    have hPres : ∀ e : E0 _⦋1⦌,
        (functorRestrictionPullbackMarking v L WX (j0 ≫ Φ)).marked e →
          (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ).marked
            (ι0.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · change WX.marked
          ((ι0 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X J).app (op ⦋1⦌) e)
        rw [← Category.assoc, pullback.lift_fst, Category.assoc]
        have hj : j0 ≫ CartesianMonoidalCategory.fst X J = 𝟙 X :=
          CartesianMonoidalCategory.lift_fst _ _
        rw [hj, Category.comp_id]; exact h1
      · change EdgeIsEquivalence (SSet.Edge.mk' ((ι0 ≫ pullback.snd Φ p).app (op ⦋1⦌) e))
        rw [pullback.lift_snd]; exact h2
    IsWLocalizationEquivalence
      (functorRestrictionPullbackMarking v L WX (j0 ≫ Φ))
      (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ)
      ι0 hPres := by
  intro J p j0 E0 EΦ ι0 hPres
  let swX : X ⊗ J ⟶ X ⊗ J :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst X J)
      (CartesianMonoidalCategory.snd X J ≫ equivIntervalSwap.{u})
  have hswX_inv : swX ≫ swX = 𝟙 (X ⊗ J) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swX]
    · dsimp only [swX]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.assoc, equivIntervalSwap_comp_swap,
        Category.comp_id, Category.id_comp]
  let Φ' : X ⊗ J ⟶ (ihom K₀).obj L.obj := swX ≫ Φ
  let j1 : X ⟶ X ⊗ J :=
    CartesianMonoidalCategory.lift (𝟙 X)
      (SSet.stdSimplex.isTerminalObj₀.from X ≫ equivalenceIntervalOneInclusion.{u})
  have hj1_sw : j1 ≫ swX = j0 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [j1, j0, swX]
    · dsimp only [j1, j0, swX]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.assoc, CartesianMonoidalCategory.lift_snd]
      congr 1
  have hΦ_eq : j1 ≫ Φ' = j0 ≫ Φ := by
    dsimp only [Φ']; rw [← Category.assoc, hj1_sw]
  let E1' := pullback (j1 ≫ Φ') p
  let EΦ' := pullback Φ' p
  let e0 : E0 ≅ E1' :=
    { hom := pullback.lift (pullback.fst (j0 ≫ Φ) p) (pullback.snd (j0 ≫ Φ) p)
        (by rw [hΦ_eq]; exact pullback.condition)
      inv := pullback.lift (pullback.fst (j1 ≫ Φ') p) (pullback.snd (j1 ≫ Φ') p)
        (by rw [← hΦ_eq]; exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let eΦ : EΦ' ≅ EΦ :=
    { hom := pullback.lift (pullback.fst Φ' p ≫ swX) (pullback.snd Φ' p)
        (by rw [Category.assoc]; exact pullback.condition)
      inv := pullback.lift (pullback.fst Φ p ≫ swX) (pullback.snd Φ p)
        (by dsimp only [Φ']; rw [Category.assoc, ← Category.assoc swX, hswX_inv, Category.id_comp];
            exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, hswX_inv, Category.comp_id, Category.id_comp]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, hswX_inv, Category.comp_id, Category.id_comp]
        · simp }
  let ι1' : E1' ⟶ EΦ' :=
    pullback.lift (pullback.fst (j1 ≫ Φ') p ≫ j1) (pullback.snd (j1 ≫ Φ') p)
      (by rw [Category.assoc]; exact pullback.condition)
  have hfac : ι0 = e0.hom ≫ ι1' ≫ eΦ.hom := by
    apply pullback.hom_ext
    · simp only [ι0, e0, ι1', eΦ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        hj1_sw]
    · simp [ι0, e0, ι1', eΦ]
  have he0_forw : ∀ e : E0 _⦋1⦌,
      (functorRestrictionPullbackMarking v L WX (j0 ≫ Φ)).marked e →
        (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ')).marked (e0.hom.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    exact ⟨by change WX.marked ((e0.hom ≫ pullback.fst _ p).app (op ⦋1⦌) e)
              dsimp only [p, e0]; rw [pullback.lift_fst]; exact h1,
      by change EdgeIsEquivalence (SSet.Edge.mk' ((e0.hom ≫ pullback.snd _ p).app (op ⦋1⦌) e))
         dsimp only [p, e0]; rw [pullback.lift_snd]; exact h2⟩
  have he0_back : ∀ e : E1' _⦋1⦌,
      (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ')).marked e →
        (functorRestrictionPullbackMarking v L WX (j0 ≫ Φ)).marked (e0.inv.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    exact ⟨by change WX.marked ((e0.inv ≫ pullback.fst _ p).app (op ⦋1⦌) e)
              dsimp only [p, e0]; rw [pullback.lift_fst]; exact h1,
      by change EdgeIsEquivalence (SSet.Edge.mk' ((e0.inv ≫ pullback.snd _ p).app (op ⦋1⦌) e))
         dsimp only [p, e0]; rw [pullback.lift_snd]; exact h2⟩
  have heΦ_forw : ∀ e : EΦ' _⦋1⦌,
      (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ').marked e →
        (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ).marked
          (eΦ.hom.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change WX.marked ((eΦ.hom ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X J).app (op ⦋1⦌) e)
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      have hsw : swX ≫ CartesianMonoidalCategory.fst X J = CartesianMonoidalCategory.fst X J :=
        CartesianMonoidalCategory.lift_fst _ _
      rw [hsw]; exact h1
    · change EdgeIsEquivalence (SSet.Edge.mk' ((eΦ.hom ≫ pullback.snd Φ p).app (op ⦋1⦌) e))
      dsimp only [p, eΦ]; rw [pullback.lift_snd]; exact h2
  have heΦ_back : ∀ e : EΦ _⦋1⦌,
      (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ).marked e →
        (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ').marked
          (eΦ.inv.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change WX.marked ((eΦ.inv ≫ pullback.fst Φ' p ≫ CartesianMonoidalCategory.fst X J).app (op ⦋1⦌) e)
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      have hsw : swX ≫ CartesianMonoidalCategory.fst X J = CartesianMonoidalCategory.fst X J :=
        CartesianMonoidalCategory.lift_fst _ _
      rw [hsw]; exact h1
    · change EdgeIsEquivalence (SSet.Edge.mk' ((eΦ.inv ≫ pullback.snd Φ' p).app (op ⦋1⦌) e))
      dsimp only [p, eΦ]; rw [pullback.lift_snd]; exact h2
  have hι1'_pres : ∀ e : E1' _⦋1⦌,
      (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ')).marked e →
        (functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ').marked
          (ι1'.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change WX.marked ((ι1' ≫ pullback.fst Φ' p ≫ CartesianMonoidalCategory.fst X J).app (op ⦋1⦌) e)
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      have hj : j1 ≫ CartesianMonoidalCategory.fst X J = 𝟙 X :=
        CartesianMonoidalCategory.lift_fst _ _
      rw [hj, Category.comp_id]; exact h1
    · change EdgeIsEquivalence (SSet.Edge.mk' ((ι1' ≫ pullback.snd Φ' p).app (op ⦋1⦌) e))
      rw [pullback.lift_snd]; exact h2
  have hEq0 : IsWLocalizationEquivalence _ _ e0.hom he0_forw :=
    isWLocalizationEquivalence_of_iso e0 he0_forw he0_back
  have hEq1 : IsWLocalizationEquivalence _ _ ι1' hι1'_pres :=
    functorRestriction_pullback_sectionOne_isWLocalizationEquivalence v L WX Φ'
  have hEqΦ : IsWLocalizationEquivalence _ _ eΦ.hom heΦ_forw :=
    isWLocalizationEquivalence_of_iso eΦ heΦ_forw heΦ_back
  have hcomp := isWLocalizationEquivalence_comp he0_forw
    (fun e he ↦ heΦ_forw _ (hι1'_pres e he)) hEq0
    (isWLocalizationEquivalence_comp hι1'_pres heΦ_forw hEq1 hEqΦ)
  intro Q
  have hfun : relativeInternalHomPrecompQCatOfMarking ι0 hPres Q =
      relativeInternalHomPrecompQCatOfMarking (e0.hom ≫ ι1' ≫ eΦ.hom)
        (fun e he ↦ heΦ_forw _ (hι1'_pres _ (he0_forw e he))) Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom _ Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking ι0 hPres Q ≫ (relativeInternalHom _ Q.obj).ι =
      relativeInternalHomPrecompOfMarking (e0.hom ≫ ι1' ≫ eΦ.hom)
        (fun e he ↦ heΦ_forw _ (hι1'_pres _ (he0_forw e he))) Q ≫
        (relativeInternalHom _ Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι,
      relativeInternalHomPrecompOfMarking_comp_ι, hfac]
  rw [hfun]
  exact hcomp Q

/-- Every 1-simplex in `nerve EquivalenceInterval` is an `EdgeIsEquivalence`. -/
private lemma equivInterval_allEdges_isEquivalence
    (e : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋1⦌) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  let a : EquivalenceInterval.{u} := e.obj 0
  let b : EquivalenceInterval.{u} := e.obj 1
  let eMap : (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
    SSet.yonedaEquiv.symm e
  -- Case split on `(a, b) ∈ {zero, one}²`:
  rcases equivInterval_eq_zero_or_one a with ha | ha <;>
    rcases equivInterval_eq_zero_or_one b with hb | hb
  · -- `0 → 0`: degenerate edge at `zero`
    have he : e = (CategoryTheory.nerve EquivalenceInterval.{u}).σ 0
        (CategoryTheory.nerveEquiv.symm EquivalenceInterval.zero) := by
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
      fin_cases i
      · exact ha
      · exact hb
    rw [he]
    exact (qcatEquivEdgeMarking (CategoryTheory.nerve EquivalenceInterval.{u})).id_marked _
  · -- `0 → 1`: `equivalenceIntervalInclusion`
    have he : e = (equivalenceIntervalInclusion.{u} ≫ 𝟙 _).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
      fin_cases i
      · exact ha
      · exact hb
    rw [he]
    exact edgeIsEquivalence_of_equivInterval_map (𝟙 _)
  · -- `1 → 0`: `equivalenceIntervalInclusion ≫ equivIntervalSwap`
    have he : e = (equivalenceIntervalInclusion.{u} ≫ equivIntervalSwap.{u}).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
      fin_cases i
      · exact ha
      · exact hb
    rw [he]
    exact edgeIsEquivalence_of_equivInterval_map equivIntervalSwap.{u}
  · -- `1 → 1`: degenerate edge at `one`
    have he : e = (CategoryTheory.nerve EquivalenceInterval.{u}).σ 0
        (CategoryTheory.nerveEquiv.symm EquivalenceInterval.one) := by
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
      fin_cases i
      · exact ha
      · exact hb
    rw [he]
    exact (qcatEquivEdgeMarking (CategoryTheory.nerve EquivalenceInterval.{u})).id_marked _

/-- **2-isomorphism invariance of pullback localization along `internalHomPrecomp v L.obj`**:
if `f₀ ≅ f₁ : X ⟶ Y` in `SSet.QCat` with `InvertsMarkedEdges WX f₀.hom`, then for any
`q : Y.obj ⟶ Fun(K₀, L)` and monomorphism `v : K₀ ⟶ K₁`, pulling back `f₀` along
`internalHomPrecomp v L.obj` is a mapping localization iff pulling back `f₁` is. -/
theorem functorRestriction_pullback_mappingLocalization_of_twoIso
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    {X Y : SSet.QCat.{u}} (WX : EdgeMarking X.obj)
    {f₀ f₁ : X ⟶ Y} (α : f₀ ≅ f₁)
    (hInv₀ : InvertsMarkedEdges WX f₀.hom)
    (q : Y.obj ⟶ (ihom K₀).obj L.obj) :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory X.obj := X.property
    have : SSet.Quasicategory Y.obj := Y.property
    have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
    have : SSet.InnerFibration (pullback.fst q (internalHomPrecomp v L.obj)) :=
      (qcatIsofibration_pullback_fst q (internalHomPrecomp v L.obj)
        (qcatIsofibration_functorQCatRestriction v L)).innerFibration
    have : SSet.InnerFibration (pullback.fst (f₀.hom ≫ q) (internalHomPrecomp v L.obj)) :=
      (qcatIsofibration_pullback_fst (f₀.hom ≫ q) (internalHomPrecomp v L.obj)
        (qcatIsofibration_functorQCatRestriction v L)).innerFibration
    have : SSet.InnerFibration (pullback.fst (f₁.hom ≫ q) (internalHomPrecomp v L.obj)) :=
      (qcatIsofibration_pullback_fst (f₁.hom ≫ q) (internalHomPrecomp v L.obj)
        (qcatIsofibration_functorQCatRestriction v L)).innerFibration
    have : SSet.Quasicategory (pullback q (internalHomPrecomp v L.obj)) :=
      SSet.quasicategory_of_innerFibration (pullback.fst q (internalHomPrecomp v L.obj))
    have : SSet.Quasicategory (pullback (f₀.hom ≫ q) (internalHomPrecomp v L.obj)) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (f₀.hom ≫ q) (internalHomPrecomp v L.obj))
    have : SSet.Quasicategory (pullback (f₁.hom ≫ q) (internalHomPrecomp v L.obj)) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (f₁.hom ≫ q) (internalHomPrecomp v L.obj))
    MappingQuasicategoryLocalizationProperty
      (functorRestrictionPullbackMarking v L WX (f₀.hom ≫ q))
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (f₀.hom ≫ q) (internalHomPrecomp v L.obj) ≫ f₀.hom)
          (pullback.snd (f₀.hom ≫ q) (internalHomPrecomp v L.obj))
          (by rw [Category.assoc]; exact pullback.condition)) :
        (⟨pullback (f₀.hom ≫ q) (internalHomPrecomp v L.obj), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q (internalHomPrecomp v L.obj), inferInstance⟩) ↔
    MappingQuasicategoryLocalizationProperty
      (functorRestrictionPullbackMarking v L WX (f₁.hom ≫ q))
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (f₁.hom ≫ q) (internalHomPrecomp v L.obj) ≫ f₁.hom)
          (pullback.snd (f₁.hom ≫ q) (internalHomPrecomp v L.obj))
          (by rw [Category.assoc]; exact pullback.condition)) :
        (⟨pullback (f₁.hom ≫ q) (internalHomPrecomp v L.obj), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q (internalHomPrecomp v L.obj), inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom X.obj).obj Y.obj) := quasicategory_ihom
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let p := internalHomPrecomp v L.obj
  have hp_iso : QCatIsofibration p := qcatIsofibration_functorQCatRestriction v L
  have : SSet.InnerFibration (pullback.fst q p) := (qcatIsofibration_pullback_fst q p hp_iso).innerFibration
  have : SSet.InnerFibration (pullback.fst (f₀.hom ≫ q) p) :=
    (qcatIsofibration_pullback_fst (f₀.hom ≫ q) p hp_iso).innerFibration
  have : SSet.InnerFibration (pullback.fst (f₁.hom ≫ q) p) :=
    (qcatIsofibration_pullback_fst (f₁.hom ≫ q) p hp_iso).innerFibration
  have : SSet.Quasicategory (pullback q p) := SSet.quasicategory_of_innerFibration (pullback.fst q p)
  have : SSet.Quasicategory (pullback (f₀.hom ≫ q) p) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (f₀.hom ≫ q) p)
  have : SSet.Quasicategory (pullback (f₁.hom ≫ q) p) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (f₁.hom ≫ q) p)
  -- Construct the `J`-homotopy `Ψ : X ⊗ J ⟶ Y` between `f₀` and `f₁`.
  let e := internalHomEdgeOfTwoIso α
  have he : EdgeIsEquivalence e := internalHomEdgeOfTwoIso_isEquivalence α
  let ext := equivalenceIntervalExtensionOfEdgeIsEquivalence e he
  let Ψ : X.obj ⊗ J ⟶ Y.obj := MonoidalClosed.uncurry ext.map
  let j0 : X.obj ⟶ X.obj ⊗ J :=
    CartesianMonoidalCategory.lift (𝟙 X.obj)
      (SSet.stdSimplex.isTerminalObj₀.from X.obj ≫ equivalenceIntervalZeroInclusion.{u})
  let j1 : X.obj ⟶ X.obj ⊗ J :=
    CartesianMonoidalCategory.lift (𝟙 X.obj)
      (SSet.stdSimplex.isTerminalObj₀.from X.obj ≫ equivalenceIntervalOneInclusion.{u})
  have hj0_const : j0 = CartesianMonoidalCategory.lift (𝟙 X.obj)
      (SSet.const (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [j0]
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
  have hj1_const : j1 = CartesianMonoidalCategory.lift (𝟙 X.obj)
      (SSet.const (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [j1]
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
  have huncurry_const : ∀ (b : EquivalenceInterval.{u}),
      CartesianMonoidalCategory.lift (𝟙 X.obj)
          (SSet.const (CategoryTheory.nerveEquiv.symm b)) ≫ Ψ =
        internalHomVertexMap X.obj Y.obj
          (ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm b)) := by
    intro b
    dsimp only [Ψ, internalHomVertexMap]
    let vb : J _⦋0⦌ := CategoryTheory.nerveEquiv.symm b
    have h1 : CartesianMonoidalCategory.lift (𝟙 X.obj) (SSet.const vb) =
        (ρ_ X.obj).inv ≫ MonoidalCategory.whiskerLeft X.obj (SSet.const vb) := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1, Category.assoc, ← MonoidalClosed.uncurry_natural_left]
    have hconst : SSet.const vb ≫ ext.map =
        (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj)).symm (ext.map.app (op ⦋0⦌) vb) := by
      ext U x
      change ext.map.app U (J.map (SimplexCategory.const U.unop ⦋0⦌ 0).op vb) =
        ((ihom X.obj).obj Y.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (ext.map.app (op ⦋0⦌) vb)
      exact NatTrans.naturality_apply ext.map (SimplexCategory.const U.unop ⦋0⦌ 0).op _
    rw [hconst]; rfl
  have hΨ0 : j0 ≫ Ψ = f₀.hom := by
    rw [hj0_const, huncurry_const equivalenceIntervalZero]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero) =
        SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₀.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex0) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex0 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalZero := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 =
          SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₀.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex0.{u} = SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom X.obj).obj Y.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex0).op e.edge = _
        rw [hδ]; exact e.src_eq
      calc
        ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero)
            = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex0 := by
              rw [← hinc]; rfl
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex0 := hres
        _ = SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₀.hom) := hsrc
    rw [hv]; unfold internalHomVertexMap; rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₀.hom
  have hΨ1 : j1 ≫ Ψ = f₁.hom := by
    rw [hj1_const, huncurry_const equivalenceIntervalOne]
    have hv : ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne) =
        SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₁.hom) := by
      have hres := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj ↦
        φ.app (op ⦋0⦌) stdSimplex1Vertex1) ext.restrict
      have hinc : equivalenceIntervalInclusion.app (op ⦋0⦌) stdSimplex1Vertex1 =
          CategoryTheory.nerveEquiv.symm equivalenceIntervalOne := by
        apply CategoryTheory.Functor.ext
        · intro i j _; exact PUnit.ext _ _
        · intro i; rfl
      have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 =
          SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₁.hom) := by
        have hδ : SSet.stdSimplex.objEquiv stdSimplex1Vertex1.{u} = SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i; rfl
        change ((ihom X.obj).obj Y.obj).map (SSet.stdSimplex.objEquiv stdSimplex1Vertex1).op e.edge = _
        rw [hδ]; exact e.tgt_eq
      calc
        ext.map.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne)
            = (equivalenceIntervalInclusion ≫ ext.map).app (op ⦋0⦌) stdSimplex1Vertex1 := by
              rw [← hinc]; rfl
        _ = (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) stdSimplex1Vertex1 := hres
        _ = SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (MonoidalClosed.curry' f₁.hom) := htgt
    rw [hv]; unfold internalHomVertexMap; rw [Equiv.symm_apply_apply]
    exact MonoidalClosed.uncurry'_curry' f₁.hom
  -- `Ψ` inverts `prodEquivIntervalMarking WX` (since `f₀` inverts `WX` and every edge of `J` is an equivalence).
  have hInvΨ : InvertsMarkedEdges (prodEquivIntervalMarking WX) Ψ := by
    suffices ∀ (Ψ' : X.obj ⊗ J ⟶ Y.obj), j0 ≫ Ψ' = f₀.hom → j1 ≫ Ψ' = f₁.hom →
        InvertsMarkedEdges (prodEquivIntervalMarking WX) Ψ' from this Ψ hΨ0 hΨ1
    clear hΨ0 hΨ1 huncurry_const Ψ ext he e
    intro Ψ hΨ0 hΨ1 eXJ heXJ
    -- First show `f₁` also inverts `WX` (via `eX ⊗ₘ equivalenceIntervalInclusion ≫ Ψ`),
    -- or directly show `Ψ(eX, eJ)` is an equivalence using a 2-simplex in `X ⊗ J`.
    have hInv₁ : InvertsMarkedEdges WX f₁.hom := by
      intro eX heX
      let eMap : (Δ[1] : SSet.{u}) ⟶ X.obj := SSet.yonedaEquiv.symm eX
      let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Y.obj :=
        (eMap ⊗ₘ equivalenceIntervalInclusion.{u}) ≫ Ψ
      let d0 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const stdSimplex1Vertex0)
      let d1 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const stdSimplex1Vertex1)
      let v0 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 _)
      let v1 : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 _)
      let diag : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
        CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)
      let σU : Y.obj _⦋2⦌ := sq.app (op ⦋2⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)),
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
      let σL : Y.obj _⦋2⦌ := sq.app (op ⦋2⦌)
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)),
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (1 : Fin 2)))
      have hU2 : Y.obj.δ 2 σU = (d0 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        refine (ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (2 : Fin 3)).op) _).symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _; congr 1
        dsimp only [d0]
        apply Prod.ext
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hU0 : Y.obj.δ 0 σU = (v1 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        refine (ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (0 : Fin 3)).op) _).symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _; congr 1
        dsimp only [v1]
        apply Prod.ext
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hU1 : Y.obj.δ 1 σU = (diag ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        refine (ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (1 : Fin 3)).op) _).symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _; congr 1
        dsimp only [diag]
        apply Prod.ext
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hL2 : Y.obj.δ 2 σL = (v0 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        refine (ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (2 : Fin 3)).op) _).symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _; congr 1
        dsimp only [v0]
        apply Prod.ext
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hL0 : Y.obj.δ 0 σL = (d1 ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        refine (ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (0 : Fin 3)).op) _).symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _; congr 1
        dsimp only [d1]
        apply Prod.ext
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hL1 : Y.obj.δ 1 σL = (diag ≫ sq).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        refine (ConcreteCategory.congr_hom (sq.naturality (SimplexCategory.δ (1 : Fin 3)).op) _).symm.trans ?_
        change sq.app (op ⦋1⦌) _ = sq.app (op ⦋1⦌) _; congr 1
        dsimp only [diag]
        apply Prod.ext
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
        · apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hd0 : d0 ≫ sq = eMap ≫ f₀.hom := by
        have hfac : d0 ≫ (eMap ⊗ₘ equivalenceIntervalInclusion.{u}) = eMap ≫ j0 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [d0, j0]; rw [CartesianMonoidalCategory.lift_fst]
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
            change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 0 U) =
              equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
            refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
        dsimp only [sq]; rw [← Category.assoc, hfac, Category.assoc, hΨ0]
      have hd1 : d1 ≫ sq = eMap ≫ f₁.hom := by
        have hfac : d1 ≫ (eMap ⊗ₘ equivalenceIntervalInclusion.{u}) = eMap ≫ j1 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [d1, j1]; rw [CartesianMonoidalCategory.lift_fst]
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
            change equivalenceIntervalInclusion.{u}.app U (SSet.stdSimplex.const 1 1 U) =
              equivalenceIntervalOneInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)
            refine ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ PUnit.ext _ _)
        dsimp only [sq]; rw [← Category.assoc, hfac, Category.assoc, hΨ1]
      have hv0 : v0 ≫ sq = equivalenceIntervalInclusion.{u} ≫
          (CartesianMonoidalCategory.lift (SSet.const (eMap.app (op ⦋0⦌) stdSimplex1Vertex0)) (𝟙 J) ≫ Ψ) := by
        dsimp only [sq]; rw [← Category.assoc, ← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          exact NatTrans.naturality_apply eMap (SimplexCategory.const U.unop ⦋0⦌ 0).op _
        · dsimp only [J]; simp [v0]
      have hv1 : v1 ≫ sq = equivalenceIntervalInclusion.{u} ≫
          (CartesianMonoidalCategory.lift (SSet.const (eMap.app (op ⦋0⦌) stdSimplex1Vertex1)) (𝟙 J) ≫ Ψ) := by
        dsimp only [sq]; rw [← Category.assoc, ← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          exact NatTrans.naturality_apply eMap (SimplexCategory.const U.unop ⦋0⦌ 0).op _
        · dsimp only [J]; simp [v1]
      have heU2 : EdgeIsEquivalence (SSet.Edge.mk' (Y.obj.δ 2 σU)) := by
        rw [hU2, hd0]
        have hval : (eMap ≫ f₀.hom).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            f₀.hom.app (op ⦋1⦌) eX := by
          change f₀.hom.app (op ⦋1⦌) (SSet.yonedaEquiv eMap) = _; rw [Equiv.apply_symm_apply]
        rw [hval]
        have h0' := hInv₀ eX heX
        exact edgeIsEquivalence_of_edge_eq_local
          (e₁ := SSet.Edge.mk' (f₀.hom.app (op ⦋1⦌) eX))
          (e₂ := (SSet.Edge.mk' eX).map f₀.hom) rfl h0'
      have heU0 : EdgeIsEquivalence (SSet.Edge.mk' (Y.obj.δ 0 σU)) := by
        rw [hU0, hv1]; exact edgeIsEquivalence_of_equivInterval_map _
      have heL2 : EdgeIsEquivalence (SSet.Edge.mk' (Y.obj.δ 2 σL)) := by
        rw [hL2, hv0]; exact edgeIsEquivalence_of_equivInterval_map _
      have heL1 : EdgeIsEquivalence (SSet.Edge.mk' (Y.obj.δ 1 σL)) := by
        rw [hL1, ← hU1]; exact corner_edgeIsEquivalence_comp_simplex σU heU2 heU0
      have heL0 := corner_edgeIsEquivalence_of_comp_left_simplex σL heL2 heL1
      rw [hL0, hd1] at heL0
      have hval : (eMap ≫ f₁.hom).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
          f₁.hom.app (op ⦋1⦌) eX := by
        change f₁.hom.app (op ⦋1⦌) (SSet.yonedaEquiv eMap) = _; rw [Equiv.apply_symm_apply]
      rw [hval] at heL0
      exact edgeIsEquivalence_of_edge_eq_local
        (e₁ := (SSet.Edge.mk' eX).map f₁.hom)
        (e₂ := SSet.Edge.mk' (f₁.hom.app (op ⦋1⦌) eX)) rfl heL0
    -- Now decompose `eXJ = (eX, eJ)` using the 2-simplex `(X.map (σ 1).op eX, J.map (σ 0).op eJ)`.
    rcases eXJ with ⟨eX, eJ⟩
    let σ : (X.obj ⊗ J) _⦋2⦌ :=
      (X.obj.map (SimplexCategory.σ (1 : Fin 2)).op eX,
        J.map (SimplexCategory.σ (0 : Fin 2)).op eJ)
    let sY : Y.obj _⦋2⦌ := Ψ.app (op ⦋2⦌) σ
    have hs1 : Y.obj.δ 1 sY = Ψ.app (op ⦋1⦌) (eX, eJ) := by
      refine (ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (1 : Fin 3)).op) σ).symm.trans ?_
      change Ψ.app (op ⦋1⦌) _ = Ψ.app (op ⦋1⦌) _; congr 1
      apply Prod.ext
      · change X.obj.map (SimplexCategory.δ (1 : Fin 3)).op (X.obj.map (SimplexCategory.σ (1 : Fin 2)).op eX) = eX
        rw [← ConcreteCategory.comp_apply, ← X.obj.map_comp, ← op_comp]
        have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
          ext i; fin_cases i <;> rfl
        rw [h]; simp
      · change J.map (SimplexCategory.δ (1 : Fin 3)).op (J.map (SimplexCategory.σ (0 : Fin 2)).op eJ) = eJ
        rw [← ConcreteCategory.comp_apply, ← J.map_comp, ← op_comp]
        have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
          ext i; fin_cases i <;> rfl
        rw [h]; simp
    have hs0 : EdgeIsEquivalence (SSet.Edge.mk' (Y.obj.δ 0 sY)) := by
      let x₁ : X.obj _⦋0⦌ := X.obj.δ 0 eX
      let γ : J ⟶ Y.obj := CartesianMonoidalCategory.lift (SSet.const x₁) (𝟙 J) ≫ Ψ
      have hval : Y.obj.δ 0 sY = γ.app (op ⦋1⦌) eJ := by
        refine (ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (0 : Fin 3)).op) σ).symm.trans ?_
        change Ψ.app (op ⦋1⦌) _ = Ψ.app (op ⦋1⦌) _; congr 1
        apply Prod.ext
        · change X.obj.map (SimplexCategory.δ (0 : Fin 3)).op (X.obj.map (SimplexCategory.σ (1 : Fin 2)).op eX) =
            X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (X.obj.map (SimplexCategory.δ (0 : Fin 2)).op eX)
          rw [← ConcreteCategory.comp_apply, ← X.obj.map_comp, ← op_comp]
          rw [← ConcreteCategory.comp_apply, ← X.obj.map_comp, ← op_comp]
          have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
              SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
            ext i; fin_cases i <;> rfl
          rw [h]
        · change J.map (SimplexCategory.δ (0 : Fin 3)).op (J.map (SimplexCategory.σ (0 : Fin 2)).op eJ) = eJ
          rw [← ConcreteCategory.comp_apply, ← J.map_comp, ← op_comp]
          have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
            ext i; fin_cases i <;> rfl
          rw [h]; simp
      rw [hval]
      exact edgeIsEquivalence_of_edge_eq_local
        (e₁ := SSet.Edge.mk' (γ.app (op ⦋1⦌) eJ))
        (e₂ := (SSet.Edge.mk' eJ).map γ) rfl ((equivInterval_allEdges_isEquivalence eJ).map γ)
    have hs2 : EdgeIsEquivalence (SSet.Edge.mk' (Y.obj.δ 2 sY)) := by
      let b₀ : EquivalenceInterval.{u} := eJ.obj 0
      rcases equivInterval_eq_zero_or_one b₀ with hb | hb
      · have hval : Y.obj.δ 2 sY = f₀.hom.app (op ⦋1⦌) eX := by
          rw [← hΨ0]
          refine (ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (2 : Fin 3)).op) σ).symm.trans ?_
          change Ψ.app (op ⦋1⦌) _ = Ψ.app (op ⦋1⦌) _; congr 1
          apply Prod.ext
          · change X.obj.map (SimplexCategory.δ (2 : Fin 3)).op (X.obj.map (SimplexCategory.σ (1 : Fin 2)).op eX) = eX
            rw [← ConcreteCategory.comp_apply, ← X.obj.map_comp, ← op_comp]
            have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
              ext i; fin_cases i <;> rfl
            rw [h]; simp
          · refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
            fin_cases i <;> exact hb
        rw [hval]
        exact edgeIsEquivalence_of_edge_eq_local
          (e₁ := SSet.Edge.mk' (f₀.hom.app (op ⦋1⦌) eX))
          (e₂ := (SSet.Edge.mk' eX).map f₀.hom) rfl (hInv₀ eX heXJ)
      · have hval : Y.obj.δ 2 sY = f₁.hom.app (op ⦋1⦌) eX := by
          rw [← hΨ1]
          refine (ConcreteCategory.congr_hom (Ψ.naturality (SimplexCategory.δ (2 : Fin 3)).op) σ).symm.trans ?_
          change Ψ.app (op ⦋1⦌) _ = Ψ.app (op ⦋1⦌) _; congr 1
          apply Prod.ext
          · change X.obj.map (SimplexCategory.δ (2 : Fin 3)).op (X.obj.map (SimplexCategory.σ (1 : Fin 2)).op eX) = eX
            rw [← ConcreteCategory.comp_apply, ← X.obj.map_comp, ← op_comp]
            have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
              ext i; fin_cases i <;> rfl
            rw [h]; simp
          · refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ PUnit.ext _ _)
            fin_cases i <;> exact hb
        rw [hval]
        exact edgeIsEquivalence_of_edge_eq_local
          (e₁ := SSet.Edge.mk' (f₁.hom.app (op ⦋1⦌) eX))
          (e₂ := (SSet.Edge.mk' eX).map f₁.hom) rfl (hInv₁ eX heXJ)
    have hs1_eq := corner_edgeIsEquivalence_comp_simplex sY hs2 hs0
    rw [hs1] at hs1_eq
    exact edgeIsEquivalence_of_edge_eq_local
      (e₁ := (SSet.Edge.mk' (eX, eJ)).map Ψ)
      (e₂ := SSet.Edge.mk' (Ψ.app (op ⦋1⦌) (eX, eJ))) rfl hs1_eq
  -- Now build `Φ := Ψ ≫ q`, `EΦ := pullback Φ p`, and `mΦ : EΦ ⟶ pullback q p`.
  let Φ : X.obj ⊗ J ⟶ (ihom K₀).obj L.obj := Ψ ≫ q
  have : SSet.Quasicategory (X.obj ⊗ J) :=
    (qcatTensor X ⟨J, inferInstance⟩).property
  have : SSet.InnerFibration (pullback.fst Φ p) :=
    (qcatIsofibration_pullback_fst Φ p hp_iso).innerFibration
  have : SSet.Quasicategory (pullback Φ p) := SSet.quasicategory_of_innerFibration (pullback.fst Φ p)
  let EΦQ : SSet.QCat.{u} := ⟨pullback Φ p, inferInstance⟩
  let EYQ : SSet.QCat.{u} := ⟨pullback q p, inferInstance⟩
  let E0Q : SSet.QCat.{u} := ⟨pullback (f₀.hom ≫ q) p, inferInstance⟩
  let E1Q : SSet.QCat.{u} := ⟨pullback (f₁.hom ≫ q) p, inferInstance⟩
  let mΦ : EΦQ ⟶ EYQ := ObjectProperty.homMk
    (pullback.lift (pullback.fst Φ p ≫ Ψ) (pullback.snd Φ p)
      (by rw [Category.assoc]; exact pullback.condition))
  let m0 : E0Q ⟶ EYQ := ObjectProperty.homMk
    (pullback.lift (pullback.fst (f₀.hom ≫ q) p ≫ f₀.hom) (pullback.snd (f₀.hom ≫ q) p)
      (by rw [Category.assoc]; exact pullback.condition))
  let m1 : E1Q ⟶ EYQ := ObjectProperty.homMk
    (pullback.lift (pullback.fst (f₁.hom ≫ q) p ≫ f₁.hom) (pullback.snd (f₁.hom ≫ q) p)
      (by rw [Category.assoc]; exact pullback.condition))
  let WΦ := functorRestrictionPullbackMarking v L (prodEquivIntervalMarking WX) Φ
  let W0 := functorRestrictionPullbackMarking v L WX (f₀.hom ≫ q)
  let W1 := functorRestrictionPullbackMarking v L WX (f₁.hom ≫ q)
  have hmΦ_inv : InvertsMarkedEdges WΦ mΦ.hom := by
    intro e ⟨h1, h2⟩
    have hY : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.fst q p).app (op ⦋1⦌) (mΦ.hom.app (op ⦋1⦌) e))) := by
      change EdgeIsEquivalence (SSet.Edge.mk' ((mΦ.hom ≫ pullback.fst q p).app (op ⦋1⦌) e))
      have hfst : mΦ.hom ≫ pullback.fst q p = pullback.fst Φ p ≫ Ψ := pullback.lift_fst _ _ _
      rw [hfst]
      exact edgeIsEquivalence_of_edge_eq_local
        (e₁ := SSet.Edge.mk' ((pullback.fst Φ p ≫ Ψ).app (op ⦋1⦌) e))
        (e₂ := (SSet.Edge.mk' ((pullback.fst Φ p).app (op ⦋1⦌) e)).map Ψ) rfl
        (hInvΨ _ h1)
    have hE : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd q p).app (op ⦋1⦌) (mΦ.hom.app (op ⦋1⦌) e))) := by
      change EdgeIsEquivalence (SSet.Edge.mk' ((mΦ.hom ≫ pullback.snd q p).app (op ⦋1⦌) e))
      have hsnd : mΦ.hom ≫ pullback.snd q p = pullback.snd Φ p := pullback.lift_snd _ _ _
      rw [hsnd]; exact h2
    have hpb := edgeIsEquivalence_pullback_functorRestriction v q (mΦ.hom.app (op ⦋1⦌) e) hY hE
    exact edgeIsEquivalence_of_edge_eq_local
      (e₁ := (SSet.Edge.mk' e).map mΦ.hom)
      (e₂ := SSet.Edge.mk' (mΦ.hom.app (op ⦋1⦌) e)) rfl hpb
  -- Helper: if `u : A ⟶ EΦQ` is an `IsWLocalizationEquivalence` with `u ≫ mΦ = m`, then
  -- `MappingQuasicategoryLocalizationProperty WA m ↔ MappingQuasicategoryLocalizationProperty WΦ mΦ`.
  have hiff_of_wloc : ∀ {A : SSet.QCat.{u}} {WA : EdgeMarking A.obj}
      (u : A ⟶ EΦQ) (m : A ⟶ EYQ)
      (hu : ∀ e : A.obj _⦋1⦌, WA.marked e → WΦ.marked (u.hom.app (op ⦋1⦌) e))
      (_ : IsWLocalizationEquivalence WA WΦ u.hom hu)
      (_ : u ≫ mΦ = m),
      MappingQuasicategoryLocalizationProperty WA m ↔
        MappingQuasicategoryLocalizationProperty WΦ mΦ := by
    intro A WA u m hu hEqu hfac
    constructor
    · intro hLocA
      refine mappingLocalization_of_canonical hmΦ_inv fun Q ↦ ?_
      have hcomp_eq :
          (ObjectProperty.homMk
              (internalHomPrecompToRelative WΦ mΦ.hom Q.obj hmΦ_inv) :
              internalHomQCat EYQ.obj Q.obj (@quasicategory_ihom EYQ.obj Q.obj Q.property) ⟶
                relativeInternalHomQCat WΦ Q.obj
                  (@relativeInternalHom_quasicategory_of_quasicategory EΦQ.obj Q.obj Q.property WΦ)) ≫
            relativeInternalHomPrecompQCatOfMarking u.hom hu Q =
          (ObjectProperty.homMk
              (internalHomPrecompToRelative WA m.hom Q.obj hLocA.inverts) :
              internalHomQCat EYQ.obj Q.obj (@quasicategory_ihom EYQ.obj Q.obj Q.property) ⟶
                relativeInternalHomQCat WA Q.obj
                  (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property WA)) := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
        change (internalHomPrecompToRelative WΦ mΦ.hom Q.obj hmΦ_inv ≫
            relativeInternalHomPrecompOfMarking u.hom hu Q) ≫
              (relativeInternalHom WA Q.obj).ι =
          internalHomPrecompToRelative WA m.hom Q.obj hLocA.inverts ≫
            (relativeInternalHom WA Q.obj).ι
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
          ← Category.assoc, internalHomPrecompToRelative_comp_inclusion,
          internalHomPrecompToRelative_comp_inclusion,
          internalHomPrecomp_comp]
        congr 1
        exact congrArg (fun k : A ⟶ EYQ ↦ k.hom) hfac
      have hcomp_equiv : IsBicategoricalEquivalence
          ((ObjectProperty.homMk
              (internalHomPrecompToRelative WΦ mΦ.hom Q.obj hmΦ_inv) :
              internalHomQCat EYQ.obj Q.obj (@quasicategory_ihom EYQ.obj Q.obj Q.property) ⟶
                relativeInternalHomQCat WΦ Q.obj
                  (@relativeInternalHom_quasicategory_of_quasicategory EΦQ.obj Q.obj Q.property WΦ)) ≫
            relativeInternalHomPrecompQCatOfMarking u.hom hu Q) := by
        rw [hcomp_eq]
        exact mappingLocalization_canonical_isBicategoricalEquivalence hLocA Q
      exact IsBicategoricalEquivalence.of_comp_right (hEqu Q) hcomp_equiv
    · intro hLocΦ
      rw [← hfac]
      exact mappingLocalization_of_isWLocalizationEquivalence_comp hu hEqu hLocΦ
  -- Section 0: `u0 : E0Q ⟶ EΦQ` via `j0 ≫ Φ = f₀.hom ≫ q`.
  have h0_eq : j0 ≫ Φ = f₀.hom ≫ q := by dsimp only [Φ]; rw [← Category.assoc, hΨ0]
  have h1_eq : j1 ≫ Φ = f₁.hom ≫ q := by dsimp only [Φ]; rw [← Category.assoc, hΨ1]
  let u0 : E0Q ⟶ EΦQ := ObjectProperty.homMk
    (pullback.lift (pullback.fst (f₀.hom ≫ q) p ≫ j0) (pullback.snd (f₀.hom ≫ q) p)
      (by rw [Category.assoc, h0_eq]; exact pullback.condition))
  let u1 : E1Q ⟶ EΦQ := ObjectProperty.homMk
    (pullback.lift (pullback.fst (f₁.hom ≫ q) p ≫ j1) (pullback.snd (f₁.hom ≫ q) p)
      (by rw [Category.assoc, h1_eq]; exact pullback.condition))
  have hu0_pres : ∀ e : E0Q.obj _⦋1⦌, W0.marked e → WΦ.marked (u0.hom.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change WX.marked ((u0.hom ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J).app (op ⦋1⦌) e)
      have hm : u0.hom ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J =
          pullback.fst (f₀.hom ≫ q) p := by
        change pullback.lift _ _ _ ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J = _
        rw [← Category.assoc, pullback.lift_fst, Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
      rw [hm]; exact h1
    · change EdgeIsEquivalence (SSet.Edge.mk' ((u0.hom ≫ pullback.snd Φ p).app (op ⦋1⦌) e))
      have hm : u0.hom ≫ pullback.snd Φ p = pullback.snd (f₀.hom ≫ q) p := by
        change pullback.lift _ _ _ ≫ pullback.snd Φ p = _; exact pullback.lift_snd _ _ _
      rw [hm]; exact h2
  have hu1_pres : ∀ e : E1Q.obj _⦋1⦌, W1.marked e → WΦ.marked (u1.hom.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change WX.marked ((u1.hom ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J).app (op ⦋1⦌) e)
      have hm : u1.hom ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J =
          pullback.fst (f₁.hom ≫ q) p := by
        change pullback.lift _ _ _ ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J = _
        rw [← Category.assoc, pullback.lift_fst, Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
      rw [hm]; exact h1
    · change EdgeIsEquivalence (SSet.Edge.mk' ((u1.hom ≫ pullback.snd Φ p).app (op ⦋1⦌) e))
      have hm : u1.hom ≫ pullback.snd Φ p = pullback.snd (f₁.hom ≫ q) p := by
        change pullback.lift _ _ _ ≫ pullback.snd Φ p = _; exact pullback.lift_snd _ _ _
      rw [hm]; exact h2
  have hu0_wloc : IsWLocalizationEquivalence W0 WΦ u0.hom hu0_pres := by
    let e0 : E0Q.obj ≅ pullback (j0 ≫ Φ) p :=
      { hom := pullback.lift (pullback.fst (f₀.hom ≫ q) p) (pullback.snd (f₀.hom ≫ q) p)
          (by rw [h0_eq]; exact pullback.condition)
        inv := pullback.lift (pullback.fst (j0 ≫ Φ) p) (pullback.snd (j0 ≫ Φ) p)
          (by rw [← h0_eq]; exact pullback.condition)
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    have he0_f : ∀ e : E0Q.obj _⦋1⦌, W0.marked e →
        (functorRestrictionPullbackMarking v L WX (j0 ≫ Φ)).marked (e0.hom.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      exact ⟨by change WX.marked ((e0.hom ≫ pullback.fst _ p).app (op ⦋1⦌) e)
                dsimp only [p, e0]; rw [pullback.lift_fst]; exact h1,
        by change EdgeIsEquivalence (SSet.Edge.mk' ((e0.hom ≫ pullback.snd _ p).app (op ⦋1⦌) e))
           dsimp only [p, e0]; rw [pullback.lift_snd]; exact h2⟩
    have he0_b : ∀ e : (pullback (j0 ≫ Φ) p) _⦋1⦌,
        (functorRestrictionPullbackMarking v L WX (j0 ≫ Φ)).marked e →
          W0.marked (e0.inv.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      exact ⟨by change WX.marked ((e0.inv ≫ pullback.fst _ p).app (op ⦋1⦌) e)
                dsimp only [p, e0]; rw [pullback.lift_fst]; exact h1,
        by change EdgeIsEquivalence (SSet.Edge.mk' ((e0.inv ≫ pullback.snd _ p).app (op ⦋1⦌) e))
           dsimp only [p, e0]; rw [pullback.lift_snd]; exact h2⟩
    let ι0 : pullback (j0 ≫ Φ) p ⟶ EΦQ.obj :=
      pullback.lift (pullback.fst (j0 ≫ Φ) p ≫ j0) (pullback.snd (j0 ≫ Φ) p)
        (by rw [Category.assoc]; exact pullback.condition)
    have hι0_p : ∀ e, (functorRestrictionPullbackMarking v L WX (j0 ≫ Φ)).marked e →
        WΦ.marked (ι0.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · change WX.marked ((ι0 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J).app (op ⦋1⦌) e)
        have hm : ι0 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J =
            pullback.fst (j0 ≫ Φ) p := by
          calc ι0 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J
              = (ι0 ≫ pullback.fst Φ p) ≫ CartesianMonoidalCategory.fst X.obj J :=
                (Category.assoc _ _ _).symm
            _ = (pullback.fst (j0 ≫ Φ) p ≫ j0) ≫ CartesianMonoidalCategory.fst X.obj J := by
                rw [pullback.lift_fst]
            _ = pullback.fst (j0 ≫ Φ) p ≫ (j0 ≫ CartesianMonoidalCategory.fst X.obj J) :=
                Category.assoc _ _ _
            _ = pullback.fst (j0 ≫ Φ) p := by
                rw [CartesianMonoidalCategory.lift_fst, Category.comp_id]
        rw [hm]; exact h1
      · change EdgeIsEquivalence (SSet.Edge.mk' ((ι0 ≫ pullback.snd Φ p).app (op ⦋1⦌) e))
        have hm : ι0 ≫ pullback.snd Φ p = pullback.snd (j0 ≫ Φ) p := pullback.lift_snd _ _ _
        rw [hm]; exact h2
    have hcomp := isWLocalizationEquivalence_comp he0_f hι0_p
      (isWLocalizationEquivalence_of_iso e0 he0_f he0_b)
      (functorRestriction_pullback_sectionZero_isWLocalizationEquivalence v L WX Φ)
    have hfac : u0.hom = e0.hom ≫ ι0 := by apply pullback.hom_ext <;> simp [u0, e0, ι0]
    intro Q
    have hfun : relativeInternalHomPrecompQCatOfMarking u0.hom hu0_pres Q =
        relativeInternalHomPrecompQCatOfMarking (e0.hom ≫ ι0) (fun e he ↦ hι0_p _ (he0_f e he)) Q := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply (cancel_mono (relativeInternalHom W0 Q.obj).ι).1
      change relativeInternalHomPrecompOfMarking u0.hom hu0_pres Q ≫ (relativeInternalHom W0 Q.obj).ι =
        relativeInternalHomPrecompOfMarking (e0.hom ≫ ι0) (fun e he ↦ hι0_p _ (he0_f e he)) Q ≫
          (relativeInternalHom W0 Q.obj).ι
      rw [relativeInternalHomPrecompOfMarking_comp_ι,
        relativeInternalHomPrecompOfMarking_comp_ι, hfac]
    rw [hfun]; exact hcomp Q
  have hu1_wloc : IsWLocalizationEquivalence W1 WΦ u1.hom hu1_pres := by
    let e1 : E1Q.obj ≅ pullback (j1 ≫ Φ) p :=
      { hom := pullback.lift (pullback.fst (f₁.hom ≫ q) p) (pullback.snd (f₁.hom ≫ q) p)
          (by rw [h1_eq]; exact pullback.condition)
        inv := pullback.lift (pullback.fst (j1 ≫ Φ) p) (pullback.snd (j1 ≫ Φ) p)
          (by rw [← h1_eq]; exact pullback.condition)
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    have he1_f : ∀ e : E1Q.obj _⦋1⦌, W1.marked e →
        (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ)).marked (e1.hom.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      exact ⟨by change WX.marked ((e1.hom ≫ pullback.fst _ p).app (op ⦋1⦌) e)
                dsimp only [p, e1]; rw [pullback.lift_fst]; exact h1,
        by change EdgeIsEquivalence (SSet.Edge.mk' ((e1.hom ≫ pullback.snd _ p).app (op ⦋1⦌) e))
           dsimp only [p, e1]; rw [pullback.lift_snd]; exact h2⟩
    have he1_b : ∀ e : (pullback (j1 ≫ Φ) p) _⦋1⦌,
        (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ)).marked e →
          W1.marked (e1.inv.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      exact ⟨by change WX.marked ((e1.inv ≫ pullback.fst _ p).app (op ⦋1⦌) e)
                dsimp only [p, e1]; rw [pullback.lift_fst]; exact h1,
        by change EdgeIsEquivalence (SSet.Edge.mk' ((e1.inv ≫ pullback.snd _ p).app (op ⦋1⦌) e))
           dsimp only [p, e1]; rw [pullback.lift_snd]; exact h2⟩
    let ι1 : pullback (j1 ≫ Φ) p ⟶ EΦQ.obj :=
      pullback.lift (pullback.fst (j1 ≫ Φ) p ≫ j1) (pullback.snd (j1 ≫ Φ) p)
        (by rw [Category.assoc]; exact pullback.condition)
    have hι1_p : ∀ e, (functorRestrictionPullbackMarking v L WX (j1 ≫ Φ)).marked e →
        WΦ.marked (ι1.app (op ⦋1⦌) e) := by
      intro e ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · change WX.marked ((ι1 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J).app (op ⦋1⦌) e)
        have hm : ι1 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J =
            pullback.fst (j1 ≫ Φ) p := by
          calc ι1 ≫ pullback.fst Φ p ≫ CartesianMonoidalCategory.fst X.obj J
              = (ι1 ≫ pullback.fst Φ p) ≫ CartesianMonoidalCategory.fst X.obj J :=
                (Category.assoc _ _ _).symm
            _ = (pullback.fst (j1 ≫ Φ) p ≫ j1) ≫ CartesianMonoidalCategory.fst X.obj J := by
                rw [pullback.lift_fst]
            _ = pullback.fst (j1 ≫ Φ) p ≫ (j1 ≫ CartesianMonoidalCategory.fst X.obj J) :=
                Category.assoc _ _ _
            _ = pullback.fst (j1 ≫ Φ) p := by
                rw [CartesianMonoidalCategory.lift_fst, Category.comp_id]
        rw [hm]; exact h1
      · change EdgeIsEquivalence (SSet.Edge.mk' ((ι1 ≫ pullback.snd Φ p).app (op ⦋1⦌) e))
        have hm : ι1 ≫ pullback.snd Φ p = pullback.snd (j1 ≫ Φ) p := pullback.lift_snd _ _ _
        rw [hm]; exact h2
    have hcomp := isWLocalizationEquivalence_comp he1_f hι1_p
      (isWLocalizationEquivalence_of_iso e1 he1_f he1_b)
      (functorRestriction_pullback_sectionOne_isWLocalizationEquivalence v L WX Φ)
    have hfac : u1.hom = e1.hom ≫ ι1 := by apply pullback.hom_ext <;> simp [u1, e1, ι1]
    intro Q
    have hfun : relativeInternalHomPrecompQCatOfMarking u1.hom hu1_pres Q =
        relativeInternalHomPrecompQCatOfMarking (e1.hom ≫ ι1) (fun e he ↦ hι1_p _ (he1_f e he)) Q := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply (cancel_mono (relativeInternalHom W1 Q.obj).ι).1
      change relativeInternalHomPrecompOfMarking u1.hom hu1_pres Q ≫ (relativeInternalHom W1 Q.obj).ι =
        relativeInternalHomPrecompOfMarking (e1.hom ≫ ι1) (fun e he ↦ hι1_p _ (he1_f e he)) Q ≫
          (relativeInternalHom W1 Q.obj).ι
      rw [relativeInternalHomPrecompOfMarking_comp_ι,
        relativeInternalHomPrecompOfMarking_comp_ι, hfac]
    rw [hfun]; exact hcomp Q
  have hm0_fac : u0 ≫ mΦ = m0 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (pullback.lift (pullback.fst (f₀.hom ≫ q) p ≫ j0) (pullback.snd (f₀.hom ≫ q) p) _ ≫
          pullback.lift (pullback.fst Φ p ≫ Ψ) (pullback.snd Φ p) _) ≫ pullback.fst q p =
        pullback.lift (pullback.fst (f₀.hom ≫ q) p ≫ f₀.hom) (pullback.snd (f₀.hom ≫ q) p) _ ≫
          pullback.fst q p
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        hΨ0, pullback.lift_fst]
    · change (pullback.lift (pullback.fst (f₀.hom ≫ q) p ≫ j0) (pullback.snd (f₀.hom ≫ q) p) _ ≫
          pullback.lift (pullback.fst Φ p ≫ Ψ) (pullback.snd Φ p) _) ≫ pullback.snd q p =
        pullback.lift (pullback.fst (f₀.hom ≫ q) p ≫ f₀.hom) (pullback.snd (f₀.hom ≫ q) p) _ ≫
          pullback.snd q p
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have hm1_fac : u1 ≫ mΦ = m1 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change (pullback.lift (pullback.fst (f₁.hom ≫ q) p ≫ j1) (pullback.snd (f₁.hom ≫ q) p) _ ≫
          pullback.lift (pullback.fst Φ p ≫ Ψ) (pullback.snd Φ p) _) ≫ pullback.fst q p =
        pullback.lift (pullback.fst (f₁.hom ≫ q) p ≫ f₁.hom) (pullback.snd (f₁.hom ≫ q) p) _ ≫
          pullback.fst q p
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        hΨ1, pullback.lift_fst]
    · change (pullback.lift (pullback.fst (f₁.hom ≫ q) p ≫ j1) (pullback.snd (f₁.hom ≫ q) p) _ ≫
          pullback.lift (pullback.fst Φ p ≫ Ψ) (pullback.snd Φ p) _) ≫ pullback.snd q p =
        pullback.lift (pullback.fst (f₁.hom ≫ q) p ≫ f₁.hom) (pullback.snd (f₁.hom ≫ q) p) _ ≫
          pullback.snd q p
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  exact (hiff_of_wloc u0 m0 hu0_pres hu0_wloc hm0_fac).trans
    (hiff_of_wloc u1 m1 hu1_pres hu1_wloc hm1_fac).symm

/-- **General pullback localization along any functor restriction `internalHomPrecomp v L.obj`**
(assuming the simplex inner-horn condition `hhorn` for `internalHomPrecomp v L.obj`):
for any `MappingQuasicategoryLocalizationProperty WX ell` (`ell : X ⟶ Y`) and any
`q : Y.obj ⟶ Fun(K₀, L)`, pulling back `ell` along `internalHomPrecomp v L.obj` is a
`MappingQuasicategoryLocalizationProperty` at `functorRestrictionPullbackMarking v L WX (ell.hom ≫ q)`. -/
theorem functorRestriction_pullback_mappingLocalization_of_simplex_horn
    {K₀ K₁ : SSet.{u}} (v : K₀ ⟶ K₁) [Mono v] (L : SSet.QCat.{u})
    {X Y : SSet.QCat.{u}} (WX : EdgeMarking X.obj)
    (ell : X ⟶ Y) (hloc : MappingQuasicategoryLocalizationProperty WX ell)
    (q : Y.obj ⟶ (ihom K₀).obj L.obj)
    (hhorn : ∀ (Q : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 1)) (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{u}) ⟶ (ihom K₀).obj L.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι (pullback.fst g (internalHomPrecomp v L.obj))) Q.obj) :
          internalHomQCat (pullback g (internalHomPrecomp v L.obj)) Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι (pullback.fst g (internalHomPrecomp v L.obj)))
              Q.obj inferInstance)) :
    have : SSet.Quasicategory L.obj := L.property
    have : SSet.Quasicategory X.obj := X.property
    have : SSet.Quasicategory Y.obj := Y.property
    have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
    have : SSet.InnerFibration (pullback.fst q (internalHomPrecomp v L.obj)) :=
      (qcatIsofibration_pullback_fst q (internalHomPrecomp v L.obj)
        (qcatIsofibration_functorQCatRestriction v L)).innerFibration
    have : SSet.InnerFibration (pullback.fst (ell.hom ≫ q) (internalHomPrecomp v L.obj)) :=
      (qcatIsofibration_pullback_fst (ell.hom ≫ q) (internalHomPrecomp v L.obj)
        (qcatIsofibration_functorQCatRestriction v L)).innerFibration
    have : SSet.Quasicategory (pullback q (internalHomPrecomp v L.obj)) :=
      SSet.quasicategory_of_innerFibration (pullback.fst q (internalHomPrecomp v L.obj))
    have : SSet.Quasicategory (pullback (ell.hom ≫ q) (internalHomPrecomp v L.obj)) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (ell.hom ≫ q) (internalHomPrecomp v L.obj))
    MappingQuasicategoryLocalizationProperty
      (functorRestrictionPullbackMarking v L WX (ell.hom ≫ q))
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (ell.hom ≫ q) (internalHomPrecomp v L.obj) ≫ ell.hom)
          (pullback.snd (ell.hom ≫ q) (internalHomPrecomp v L.obj))
          (by rw [Category.assoc]; exact pullback.condition)) :
        (⟨pullback (ell.hom ≫ q) (internalHomPrecomp v L.obj), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q (internalHomPrecomp v L.obj), inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom K₀).obj L.obj) := quasicategory_ihom
  let p := internalHomPrecomp v L.obj
  have hp_iso : QCatIsofibration p := qcatIsofibration_functorQCatRestriction v L
  let S := canonicalEquivalenceForcingSystem X WX
  obtain ⟨h, hh, ⟨α⟩⟩ := exists_bicategoricalEquivalence_of_mappingLocalization S.mappingLocalization hloc
  have : SSet.Quasicategory S.locQCat.obj := S.locQCat.property
  have : SSet.InnerFibration (pullback.fst q p) := (qcatIsofibration_pullback_fst q p hp_iso).innerFibration
  have : SSet.InnerFibration (pullback.fst (h.hom ≫ q) p) :=
    (qcatIsofibration_pullback_fst (h.hom ≫ q) p hp_iso).innerFibration
  have : SSet.InnerFibration (pullback.fst ((S.locMap ≫ h).hom ≫ q) p) :=
    (qcatIsofibration_pullback_fst ((S.locMap ≫ h).hom ≫ q) p hp_iso).innerFibration
  have : SSet.InnerFibration (pullback.fst (ell.hom ≫ q) p) :=
    (qcatIsofibration_pullback_fst (ell.hom ≫ q) p hp_iso).innerFibration
  have : SSet.Quasicategory (pullback q p) := SSet.quasicategory_of_innerFibration (pullback.fst q p)
  have : SSet.Quasicategory (pullback (h.hom ≫ q) p) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (h.hom ≫ q) p)
  have : SSet.Quasicategory (pullback ((S.locMap ≫ h).hom ≫ q) p) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ((S.locMap ≫ h).hom ≫ q) p)
  have : SSet.Quasicategory (pullback (ell.hom ≫ q) p) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (ell.hom ≫ q) p)
  have hInv0 : InvertsMarkedEdges WX (S.locMap ≫ h).hom := by
    intro e he
    have h1 := S.mappingLocalization.inverts e he
    exact edgeIsEquivalence_of_edge_eq_local
      (e₁ := (SSet.Edge.mk' e).map (S.locMap ≫ h).hom)
      (e₂ := ((SSet.Edge.mk' e).map S.locMap.hom).map h.hom) rfl (h1.map h.hom)
  -- Reduce from `ell` to `S.locMap ≫ h` via `functorRestriction_pullback_mappingLocalization_of_twoIso`.
  refine (functorRestriction_pullback_mappingLocalization_of_twoIso v L WX α hInv0 q).1 ?_
  -- Now prove mapping localization for `m_comp : E_X' ⟶ E_Y` by chaining Stages 1, 2, 3.
  let qL : S.locQCat.obj ⟶ (ihom K₀).obj L.obj := h.hom ≫ q
  let fP : S.presentation ⟶ (ihom K₀).obj L.obj := S.toLocQCat ≫ qL
  let E_Y := pullback q p
  let E_L := pullback qL p
  let E_P := pullback fP p
  let E_X' := pullback ((S.locMap ≫ h).hom ≫ q) p
  let W_EX' := functorRestrictionPullbackMarking v L WX ((S.locMap ≫ h).hom ≫ q)
  let m_comp : E_X' ⟶ E_Y :=
    pullback.lift (pullback.fst _ p ≫ (S.locMap ≫ h).hom) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  have hm_inv : InvertsMarkedEdges W_EX' m_comp := by
    intro e ⟨h1, h2⟩
    have hY : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.fst q p).app (op ⦋1⦌) (m_comp.app (op ⦋1⦌) e))) := by
      change EdgeIsEquivalence (SSet.Edge.mk' ((m_comp ≫ pullback.fst q p).app (op ⦋1⦌) e))
      rw [pullback.lift_fst]
      exact edgeIsEquivalence_of_edge_eq_local
        (e₁ := SSet.Edge.mk' ((pullback.fst _ p ≫ (S.locMap ≫ h).hom).app (op ⦋1⦌) e))
        (e₂ := (SSet.Edge.mk' ((pullback.fst _ p).app (op ⦋1⦌) e)).map (S.locMap ≫ h).hom) rfl
        (hInv0 _ h1)
    have hE : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd q p).app (op ⦋1⦌) (m_comp.app (op ⦋1⦌) e))) := by
      change EdgeIsEquivalence (SSet.Edge.mk' ((m_comp ≫ pullback.snd q p).app (op ⦋1⦌) e))
      rw [pullback.lift_snd]; exact h2
    exact edgeIsEquivalence_of_edge_eq_local
      (e₁ := (SSet.Edge.mk' e).map m_comp)
      (e₂ := SSet.Edge.mk' (m_comp.app (op ⦋1⦌) e)) rfl
      (edgeIsEquivalence_pullback_functorRestriction v q (m_comp.app (op ⦋1⦌) e) hY hE)
  refine mappingLocalization_of_canonical hm_inv fun Q ↦ ?_
  have : SSet.Quasicategory Q.obj := Q.property
  -- Factor `m_comp = m1 ≫ m2 ≫ m3` through `E_P` and `E_L`.
  have hfac_base : (S.locMap ≫ h).hom ≫ q = S.toPresentation ≫ fP := by
    dsimp only [fP, qL]
    change (S.toPresentation ≫ S.toLocQCat ≫ h.hom) ≫ q = _
    simp only [Category.assoc]
  let eX' : E_X' ≅ pullback (S.toPresentation ≫ fP) p :=
    { hom := pullback.lift (pullback.fst _ p) (pullback.snd _ p)
        (by rw [← hfac_base]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ p) (pullback.snd _ p)
        (by rw [hfac_base]; exact pullback.condition)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let m1 : pullback (S.toPresentation ≫ fP) p ⟶ E_P :=
    pullback.lift (pullback.fst _ p ≫ S.toPresentation) (pullback.snd _ p)
      (by rw [Category.assoc]; exact pullback.condition)
  let m2 : E_P ⟶ E_L :=
    pullback.lift (pullback.fst fP p ≫ S.toLocQCat) (pullback.snd fP p)
      (by rw [Category.assoc]; exact pullback.condition)
  let m3 : E_L ⟶ E_Y :=
    pullback.lift (pullback.fst qL p ≫ h.hom) (pullback.snd qL p)
      (by rw [Category.assoc]; exact pullback.condition)
  have hm_fac : m_comp = eX'.hom ≫ m1 ≫ m2 ≫ m3 := by
    apply pullback.hom_ext
    · simp only [m_comp, eX', m1, m2, m3, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · simp [m_comp, eX', m1, m2, m3]
  -- Stage 1: `m1 : pullback (S.toPresentation ≫ fP) p ⟶ E_P` gives a bicategorical equivalence
  -- `Fun(E_P, Q) ⟶ Fun_{W_1}(pullback (S.toPresentation ≫ fP) p, Q)`.
  have hw_mem : ∀ (a : S.Idx) (e : (Δ[1] : SSet.{u}) _⦋1⦌),
      WX.marked ((S.arrow a).app (op ⦋1⦌) e) := by
    intro a e
    let φ : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv e
    have h0 : φ.toOrderHom 0 = 0 ∨ φ.toOrderHom 0 = 1 := by
      generalize φ.toOrderHom 0 = x; fin_cases x <;> simp
    have h1 : φ.toOrderHom 1 = 0 ∨ φ.toOrderHom 1 = 1 := by
      generalize φ.toOrderHom 1 = x; fin_cases x <;> simp
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · have he : e = (SSet.Edge.id stdSimplex1Vertex0).edge := by
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact h0
        · exact h1
      rw [he]
      have hid := congrArg SSet.Edge.edge (SSet.Edge.map_id stdSimplex1Vertex0 (S.arrow a))
      change WX.marked ((SSet.Edge.id stdSimplex1Vertex0).map (S.arrow a)).edge
      rw [hid]; exact WX.id_marked _
    · have he : e = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
        apply SSet.stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact h0
        · exact h1
      rw [he]; exact S.arrow_marked a
    · exfalso
      have hmono := φ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
      rw [h0, h1] at hmono; exact absurd hmono (by decide)
    · have he : e = (SSet.Edge.id stdSimplex1Vertex1).edge := by
        apply SSet.stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact h0
        · exact h1
      rw [he]
      have hid := congrArg SSet.Edge.edge (SSet.Edge.map_id stdSimplex1Vertex1 (S.arrow a))
      change WX.marked ((SSet.Edge.id stdSimplex1Vertex1).map (S.arrow a)).edge
      rw [hid]; exact WX.id_marked _
  have hw_gen : ∀ e : X.obj _⦋1⦌,
      WX.marked e → EdgeIsEquivalence (SSet.Edge.mk' e) ∨ ∃ a, SSet.yonedaEquiv (S.arrow a) = e := by
    intro e he
    rcases S.marked_iff e he with ⟨x, rfl⟩ | ⟨a, ha⟩
    · exact Or.inl ((qcatEquivEdgeMarking X.obj).id_marked x)
    · exact Or.inr ⟨a, ha⟩
  have hStage1 := functorRestriction_presentation_pullback_isBicategoricalEquivalence
    v L WX S.arrow hw_mem hw_gen fP Q
  -- Stage 2: `m2 : E_P ⟶ E_L` induces a bicategorical equivalence `Fun(E_L, Q) ⟶ Fun(E_P, Q)`.
  have hStage2 : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp m2 Q.obj) :
        internalHomQCat E_L Q.obj inferInstance ⟶ internalHomQCat E_P Q.obj inferInstance) := by
    let pL : E_L ⟶ S.locQCat.obj := pullback.fst qL p
    have hpstar : SSet.InnerFibration (pStarProdProj pL Q.obj) := by
      apply pStarProdProj_innerFibration_of_simplex_horn_bicategoricalEquivalence_general pL Q
      intro n k hk0 hkn g
      let iso1 : pullback g pL ≅ pullback (g ≫ qL) p :=
        { hom := pullback.lift (pullback.fst g pL) (pullback.snd g pL ≫ pullback.snd qL p)
            (by dsimp only [pL]; rw [Category.assoc, ← pullback.condition, ← Category.assoc,
                  pullback.condition, Category.assoc])
          inv := pullback.lift (pullback.fst (g ≫ qL) p)
            (pullback.lift (pullback.fst (g ≫ qL) p ≫ g) (pullback.snd (g ≫ qL) p)
              (by rw [Category.assoc]; exact pullback.condition))
            (by simp [pL])
          hom_inv_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext
              · simp [pL, pullback.condition]
              · simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      let iso2 : pullback (SSet.horn n k).ι (pullback.fst g pL) ≅
          pullback (SSet.horn n k).ι (pullback.fst (g ≫ qL) p) :=
        { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ iso1.hom)
            (by rw [Category.assoc]; simp [iso1, pullback.condition])
          inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ iso1.inv)
            (by rw [Category.assoc]; simp [iso1, pullback.condition])
          hom_inv_id := by apply pullback.hom_ext <;> simp [iso1.hom_inv_id]
          inv_hom_id := by apply pullback.hom_ext <;> simp [iso1.inv_hom_id] }
      have hcomm : iso2.hom ≫ pullback.snd (SSet.horn n k).ι (pullback.fst (g ≫ qL) p) =
          pullback.snd (SSet.horn n k).ι (pullback.fst g pL) ≫ iso1.hom := by
        simp [iso2]
      have hbase := hhorn Q n k hk0 hkn (g ≫ qL)
      let fIso1 : internalHomQCat (pullback (g ≫ qL) p) Q.obj inferInstance ≅
          internalHomQCat (pullback g pL) Q.obj inferInstance :=
        { hom := ObjectProperty.homMk (internalHomPrecomp iso1.hom Q.obj)
          inv := ObjectProperty.homMk (internalHomPrecomp iso1.inv Q.obj)
          hom_inv_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change internalHomPrecomp iso1.hom Q.obj ≫ internalHomPrecomp iso1.inv Q.obj =
              𝟙 ((ihom (pullback (g ≫ qL) p)).obj Q.obj)
            rw [internalHomPrecomp_comp, iso1.inv_hom_id]; simp [internalHomPrecomp]
          inv_hom_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change internalHomPrecomp iso1.inv Q.obj ≫ internalHomPrecomp iso1.hom Q.obj =
              𝟙 ((ihom (pullback g pL)).obj Q.obj)
            rw [internalHomPrecomp_comp, iso1.hom_inv_id]; simp [internalHomPrecomp] }
      let fIso2 : internalHomQCat (pullback (SSet.horn n k).ι (pullback.fst (g ≫ qL) p)) Q.obj inferInstance ≅
          internalHomQCat (pullback (SSet.horn n k).ι (pullback.fst g pL)) Q.obj inferInstance :=
        { hom := ObjectProperty.homMk (internalHomPrecomp iso2.hom Q.obj)
          inv := ObjectProperty.homMk (internalHomPrecomp iso2.inv Q.obj)
          hom_inv_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change internalHomPrecomp iso2.hom Q.obj ≫ internalHomPrecomp iso2.inv Q.obj =
              𝟙 ((ihom (pullback (SSet.horn n k).ι (pullback.fst (g ≫ qL) p))).obj Q.obj)
            rw [internalHomPrecomp_comp, iso2.inv_hom_id]; simp [internalHomPrecomp]
          inv_hom_id := by
            apply ObjectProperty.hom_ext SSet.Quasicategory
            change internalHomPrecomp iso2.inv Q.obj ≫ internalHomPrecomp iso2.hom Q.obj =
              𝟙 ((ihom (pullback (SSet.horn n k).ι (pullback.fst g pL))).obj Q.obj)
            rw [internalHomPrecomp_comp, iso2.hom_inv_id]; simp [internalHomPrecomp] }
      have hsq :
          (ObjectProperty.homMk
            (internalHomPrecomp (pullback.snd (SSet.horn n k).ι (pullback.fst g pL)) Q.obj) :
            internalHomQCat (pullback g pL) Q.obj inferInstance ⟶
              internalHomQCat (pullback (SSet.horn n k).ι (pullback.fst g pL)) Q.obj inferInstance) =
          fIso1.inv ≫
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn n k).ι (pullback.fst (g ≫ qL) p)) Q.obj) :
              internalHomQCat (pullback (g ≫ qL) p) Q.obj inferInstance ⟶
                internalHomQCat (pullback (SSet.horn n k).ι (pullback.fst (g ≫ qL) p)) Q.obj inferInstance) ≫
            fIso2.hom := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp (pullback.snd (SSet.horn n k).ι (pullback.fst g pL)) Q.obj =
          internalHomPrecomp iso1.inv Q.obj ≫
            internalHomPrecomp (pullback.snd (SSet.horn n k).ι (pullback.fst (g ≫ qL) p)) Q.obj ≫
            internalHomPrecomp iso2.hom Q.obj
        rw [internalHomPrecomp_comp, internalHomPrecomp_comp, hcomm,
          Category.assoc, iso1.hom_inv_id, Category.comp_id]
      change IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp (pullback.snd (SSet.horn n k).ι (pullback.fst g pL)) Q.obj) :
          internalHomQCat (pullback g pL) Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn n k).ι (pullback.fst g pL)) Q.obj inferInstance)
      rw [hsq]
      exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_strictIso fIso1.symm)
        (IsBicategoricalEquivalence.comp hbase (isBicategoricalEquivalence_of_strictIso fIso2))
    have hin := innerAnodyne_pullback_leftFibration_isBicategoricalEquivalence_of_innerFibration
      pL S.toLocQCat_innerAnodyne Q hpstar
    let isoP : E_P ≅ pullback S.toLocQCat pL :=
      { hom := pullback.lift (pullback.fst fP p) m2 (by simp [m2, pL])
        inv := pullback.lift (pullback.fst S.toLocQCat pL)
          (pullback.snd S.toLocQCat pL ≫ pullback.snd qL p)
          (by dsimp only [fP, pL]; rw [Category.assoc, ← pullback.condition, ← Category.assoc,
                pullback.condition, Category.assoc])
        hom_inv_id := by apply pullback.hom_ext <;> simp [m2]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp
          · apply pullback.hom_ext
            · simp [m2, pL, pullback.condition]
            · simp [m2] }
    have hm2_eq : m2 = isoP.hom ≫ pullback.snd S.toLocQCat pL := by simp [isoP]
    let fIsoP : internalHomQCat (pullback S.toLocQCat pL) Q.obj inferInstance ≅
        internalHomQCat E_P Q.obj inferInstance :=
      { hom := ObjectProperty.homMk (internalHomPrecomp isoP.hom Q.obj)
        inv := ObjectProperty.homMk (internalHomPrecomp isoP.inv Q.obj)
        hom_inv_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change internalHomPrecomp isoP.hom Q.obj ≫ internalHomPrecomp isoP.inv Q.obj =
            𝟙 ((ihom (pullback S.toLocQCat pL)).obj Q.obj)
          rw [internalHomPrecomp_comp, isoP.inv_hom_id]; simp [internalHomPrecomp]
        inv_hom_id := by
          apply ObjectProperty.hom_ext SSet.Quasicategory
          change internalHomPrecomp isoP.inv Q.obj ≫ internalHomPrecomp isoP.hom Q.obj =
            𝟙 ((ihom E_P).obj Q.obj)
          rw [internalHomPrecomp_comp, isoP.hom_inv_id]; simp [internalHomPrecomp] }
    have hcomp2 :
        (ObjectProperty.homMk (internalHomPrecomp m2 Q.obj) :
          internalHomQCat E_L Q.obj inferInstance ⟶ internalHomQCat E_P Q.obj inferInstance) =
        (ObjectProperty.homMk (internalHomPrecomp (pullback.snd S.toLocQCat pL) Q.obj) :
          internalHomQCat E_L Q.obj inferInstance ⟶
            internalHomQCat (pullback S.toLocQCat pL) Q.obj inferInstance) ≫ fIsoP.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      change internalHomPrecomp m2 Q.obj =
        internalHomPrecomp (pullback.snd S.toLocQCat pL) Q.obj ≫ internalHomPrecomp isoP.hom Q.obj
      rw [internalHomPrecomp_comp, ← hm2_eq]
    rw [hcomp2]
    exact IsBicategoricalEquivalence.comp hin (isBicategoricalEquivalence_of_strictIso fIsoP)
  -- Stage 3: `m3 : E_L ⟶ E_Y` is a bicategorical equivalence by right properness along `p`.
  have hm3_equiv : IsBicategoricalEquivalence
      (ObjectProperty.homMk m3 :
        (⟨E_L, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_Y, inferInstance⟩) := by
    have hraw := isBicategoricalEquivalence_pullback_left_of_isofibration
      (IsPullback.of_hasPullback qL p) (IsPullback.of_hasPullback q p) hp_iso h.hom rfl hh
    have heq : (ObjectProperty.homMk
        ((IsPullback.of_hasPullback q p).lift (pullback.fst qL p ≫ h.hom) (pullback.snd qL p)
          (by rw [Category.assoc]; exact pullback.condition)) :
          (⟨E_L, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E_Y, inferInstance⟩) =
        ObjectProperty.homMk m3 := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply pullback.hom_ext <;> simp [m3]
    exact heq ▸ hraw
  have hStage3 : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp m3 Q.obj) :
        internalHomQCat E_Y Q.obj inferInstance ⟶ internalHomQCat E_L Q.obj inferInstance) :=
    internalHomPrecomp_isBicategoricalEquivalence hm3_equiv Q
  -- Stage 0: `eX' : E_X' ≅ pullback (S.toPresentation ≫ fP) p` preserves and reflects markings.
  let W1_mark := functorRestrictionPullbackMarking v L WX (S.toPresentation ≫ fP)
  have heX_forw : ∀ e : E_X' _⦋1⦌, W_EX'.marked e → W1_mark.marked (eX'.hom.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    exact ⟨by change WX.marked ((eX'.hom ≫ pullback.fst _ p).app (op ⦋1⦌) e)
              dsimp only [p, eX']; rw [pullback.lift_fst]; exact h1,
      by change EdgeIsEquivalence (SSet.Edge.mk' ((eX'.hom ≫ pullback.snd _ p).app (op ⦋1⦌) e))
         dsimp only [p, eX']; rw [pullback.lift_snd]; exact h2⟩
  have heX_back : ∀ e : (pullback (S.toPresentation ≫ fP) p) _⦋1⦌,
      W1_mark.marked e → W_EX'.marked (eX'.inv.app (op ⦋1⦌) e) := by
    intro e ⟨h1, h2⟩
    exact ⟨by change WX.marked ((eX'.inv ≫ pullback.fst _ p).app (op ⦋1⦌) e)
              dsimp only [p, eX']; rw [pullback.lift_fst]; exact h1,
      by change EdgeIsEquivalence (SSet.Edge.mk' ((eX'.inv ≫ pullback.snd _ p).app (op ⦋1⦌) e))
         dsimp only [p, eX']; rw [pullback.lift_snd]; exact h2⟩
  have hStage0 : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking eX'.hom heX_forw Q) :=
    isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso eX' heX_forw heX_back Q
  -- Assemble Stages 3, 2, 1, 0!
  have hTotal :
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W_EX' m_comp Q.obj hm_inv) :
        internalHomQCat E_Y Q.obj inferInstance ⟶
          relativeInternalHomQCat W_EX' Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W_EX')) =
      (ObjectProperty.homMk (internalHomPrecomp m3 Q.obj) :
        internalHomQCat E_Y Q.obj inferInstance ⟶ internalHomQCat E_L Q.obj inferInstance) ≫
      (ObjectProperty.homMk (internalHomPrecomp m2 Q.obj) :
        internalHomQCat E_L Q.obj inferInstance ⟶ internalHomQCat E_P Q.obj inferInstance) ≫
      (ObjectProperty.homMk
        (internalHomPrecompToRelative W1_mark m1 Q.obj
          (functorRestriction_presentation_pullback_invertsMarkedEdges v L WX S.arrow hw_gen fP)) :
        internalHomQCat E_P Q.obj inferInstance ⟶
          relativeInternalHomQCat W1_mark Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory W1_mark)) ≫
      relativeInternalHomPrecompQCatOfMarking eX'.hom heX_forw Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W_EX' Q.obj).ι).1
    change internalHomPrecompToRelative W_EX' m_comp Q.obj hm_inv ≫
        (relativeInternalHom W_EX' Q.obj).ι =
      (internalHomPrecomp m3 Q.obj ≫ internalHomPrecomp m2 Q.obj ≫
        internalHomPrecompToRelative W1_mark m1 Q.obj
          (functorRestriction_presentation_pullback_invertsMarkedEdges v L WX S.arrow hw_gen fP) ≫
        relativeInternalHomPrecompOfMarking eX'.hom heX_forw Q) ≫
        (relativeInternalHom W_EX' Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion]
    simp only [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι]
    rw [← Category.assoc (internalHomPrecompToRelative W1_mark m1 Q.obj _),
      internalHomPrecompToRelative_comp_inclusion,
      internalHomPrecomp_comp, internalHomPrecomp_comp, internalHomPrecomp_comp]
    exact congrArg (fun k ↦ internalHomPrecomp k Q.obj) (by simp only [Category.assoc, hm_fac])
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk (internalHomPrecompToRelative W_EX' m_comp Q.obj hm_inv) :
      internalHomQCat E_Y Q.obj inferInstance ⟶
        relativeInternalHomQCat W_EX' Q.obj (relativeInternalHom_quasicategory_of_quasicategory W_EX'))
  rw [hTotal]
  exact IsBicategoricalEquivalence.comp hStage3
    (IsBicategoricalEquivalence.comp hStage2
      (IsBicategoricalEquivalence.comp hStage1 hStage0))

end FunctorRestrictionPullbackLocalization

/-! ## Section 2: Corner Localization from Arrow Localization & Pullback Identification -/

section DirectDGCornerLocalizationFromArrow

open MetrizableBoundedComplexes

/-- **General pushout base-change second-stage localization from `K₁`-localization**:
for any pushout `hpo : IsPushout f g i' g'` (`f : K₀ ⟶ K₁`, `g : K₀ ⟶ K₂`, `[Mono g]`),
if `functorQCatPostcomp K₁ ell` is a `MappingQuasicategoryLocalizationProperty` for
`pointwiseEdgeMarking K₁ W` and `internalHomPrecomp g L.obj` satisfies the simplex inner-horn
condition `hhorn`, then `pushoutBaseChangeSecondMap hpo ell` is a
`MappingQuasicategoryLocalizationProperty` for `pushoutBaseChangeEdgeMarking f g W ell`. -/
theorem pushoutBaseChangeSecondMap_mappingLocalization_of_simplex_horn
    {K₀ K₁ K₂ K : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i' : K₁ ⟶ K} {g' : K₂ ⟶ K}
    [Mono g] (hpo : IsPushout f g i' g')
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hLoc₁ : MappingQuasicategoryLocalizationProperty (pointwiseEdgeMarking K₁ W)
      (functorQCatPostcomp K₁ ell))
    (hhorn : ∀ (Q : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 1)),
      0 < k → k < Fin.last n → ∀ (h : (Δ[n] : SSet.{u}) ⟶ (ihom K₀).obj L.obj),
        have : SSet.Quasicategory Q.obj := Q.property
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (internalHomPrecomp (pullback.snd (SSet.horn n k).ι
              (pullback.fst h (internalHomPrecomp g L.obj))) Q.obj) :
            internalHomQCat (pullback h (internalHomPrecomp g L.obj)) Q.obj inferInstance ⟶
              internalHomQCat
                (pullback (SSet.horn n k).ι (pullback.fst h (internalHomPrecomp g L.obj)))
                Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking f g W ell)
      (pushoutBaseChangeSecondMap hpo ell) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  have : SSet.Quasicategory ((ihom K₁).obj A.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom K₁).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom K₂).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom K₀).obj L.obj) := quasicategory_ihom
  have : SSet.Quasicategory ((ihom K).obj L.obj) := quasicategory_ihom
  let q : (ihom K₁).obj L.obj ⟶ (ihom K₀).obj L.obj := internalHomPrecomp f L.obj
  let p : (ihom K₂).obj L.obj ⟶ (ihom K₀).obj L.obj := internalHomPrecomp g L.obj
  have hp_iso : QCatIsofibration p := qcatIsofibration_functorQCatRestriction g L
  have : SSet.InnerFibration (pullback.fst q p) := (qcatIsofibration_pullback_fst q p hp_iso).innerFibration
  have : SSet.InnerFibration (pullback.fst ((functorQCatPostcomp K₁ ell).hom ≫ q) p) :=
    (qcatIsofibration_pullback_fst ((functorQCatPostcomp K₁ ell).hom ≫ q) p hp_iso).innerFibration
  have : SSet.Quasicategory (functorQCat K₁ A (@quasicategory_ihom K₁ A.obj A.property)).obj :=
    quasicategory_ihom
  have : SSet.Quasicategory (pullback q p) := SSet.quasicategory_of_innerFibration (pullback.fst q p)
  have : SSet.Quasicategory (pullback ((functorQCatPostcomp K₁ ell).hom ≫ q) p) :=
    SSet.quasicategory_of_innerFibration (pullback.fst ((functorQCatPostcomp K₁ ell).hom ≫ q) p)
  have hpb_loc := functorRestriction_pullback_mappingLocalization_of_simplex_horn g L
    (pointwiseEdgeMarking K₁ W) (functorQCatPostcomp K₁ ell) hLoc₁ q hhorn
  -- `pushoutBaseChangeQCat f g ell` is definitionally `⟨pullback ((ihom K₁).map ell.hom ≫ q) p, _⟩`.
  -- Compare `pushoutBaseChangeEdgeMarking f g W ell` with `functorRestrictionPullbackMarking`.
  have hmark_iff : ∀ e : (pushoutBaseChangeQCat f g ell).obj _⦋1⦌,
      (functorRestrictionPullbackMarking g L (pointwiseEdgeMarking K₁ W)
        ((functorQCatPostcomp K₁ ell).hom ≫ q)).marked e ↔
      (pushoutBaseChangeEdgeMarking f g W ell).marked e := by
    intro e
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, edgeIsEquivalence_of_edge_eq_local
        (e₁ := (SSet.Edge.mk' e).map (pullback.snd ((ihom K₁).map ell.hom ≫ q) p))
        (e₂ := SSet.Edge.mk' ((pullback.snd ((ihom K₁).map ell.hom ≫ q) p).app (op ⦋1⦌) e))
        rfl h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, edgeIsEquivalence_of_edge_eq_local
        (e₁ := SSet.Edge.mk' ((pullback.snd ((ihom K₁).map ell.hom ≫ q) p).app (op ⦋1⦌) e))
        (e₂ := (SSet.Edge.mk' e).map (pullback.snd ((ihom K₁).map ell.hom ≫ q) p))
        rfl h2⟩
  -- Strict isomorphism `ePO : pullback q p ≅ (ihom K).obj L.obj` from `ihom_isPullback_of_isPushout`.
  let hpbL := ihom_isPullback_of_isPushout hpo L.obj
  let ePO : (⟨pullback q p, inferInstance⟩ : SSet.QCat.{u}) ≅
      functorQCat K L (@quasicategory_ihom K L.obj L.property) :=
    { hom := ObjectProperty.homMk (hpbL.lift (pullback.fst q p) (pullback.snd q p) pullback.condition)
      inv := ObjectProperty.homMk
        (pullback.lift (internalHomPrecomp i' L.obj) (internalHomPrecomp g' L.obj) hpbL.w)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply pullback.hom_ext
        · change (hpbL.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst q p =
            𝟙 (pullback q p) ≫ pullback.fst q p
          rw [Category.assoc, pullback.lift_fst, hpbL.lift_fst, Category.id_comp]
        · change (hpbL.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd q p =
            𝟙 (pullback q p) ≫ pullback.snd q p
          rw [Category.assoc, pullback.lift_snd, hpbL.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply hpbL.hom_ext
        · change (pullback.lift _ _ _ ≫ hpbL.lift _ _ _) ≫ internalHomPrecomp i' L.obj =
            𝟙 ((ihom K).obj L.obj) ≫ internalHomPrecomp i' L.obj
          rw [Category.assoc, hpbL.lift_fst, pullback.lift_fst, Category.id_comp]
        · change (pullback.lift _ _ _ ≫ hpbL.lift _ _ _) ≫ internalHomPrecomp g' L.obj =
            𝟙 ((ihom K).obj L.obj) ≫ internalHomPrecomp g' L.obj
          rw [Category.assoc, hpbL.lift_snd, pullback.lift_snd, Category.id_comp] }
  let mPB : pushoutBaseChangeQCat f g ell ⟶ (⟨pullback q p, inferInstance⟩ : SSet.QCat.{u}) :=
    ObjectProperty.homMk
      (pullback.lift
        (pullback.fst ((functorQCatPostcomp K₁ ell).hom ≫ q) p ≫ (functorQCatPostcomp K₁ ell).hom)
        (pullback.snd ((functorQCatPostcomp K₁ ell).hom ≫ q) p)
        (by rw [Category.assoc]; exact pullback.condition))
  have hfac : mPB ≫ ePO.hom = pushoutBaseChangeSecondMap hpo ell := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hpbL.hom_ext
    · change (pullback.lift
          (pullback.fst ((ihom K₁).map ell.hom ≫ q) p ≫ (ihom K₁).map ell.hom)
          (pullback.snd ((ihom K₁).map ell.hom ≫ q) p) _ ≫
          hpbL.lift (pullback.fst q p) (pullback.snd q p) pullback.condition) ≫
          internalHomPrecomp i' L.obj =
        hpbL.lift
          (pullback.fst ((ihom K₁).map ell.hom ≫ q) p ≫ (ihom K₁).map ell.hom)
          (pullback.snd ((ihom K₁).map ell.hom ≫ q) p) _ ≫
          internalHomPrecomp i' L.obj
      rw [Category.assoc, hpbL.lift_fst, pullback.lift_fst, hpbL.lift_fst]
    · change (pullback.lift
          (pullback.fst ((ihom K₁).map ell.hom ≫ q) p ≫ (ihom K₁).map ell.hom)
          (pullback.snd ((ihom K₁).map ell.hom ≫ q) p) _ ≫
          hpbL.lift (pullback.fst q p) (pullback.snd q p) pullback.condition) ≫
          internalHomPrecomp g' L.obj =
        hpbL.lift
          (pullback.fst ((ihom K₁).map ell.hom ≫ q) p ≫ (ihom K₁).map ell.hom)
          (pullback.snd ((ihom K₁).map ell.hom ≫ q) p) _ ≫
          internalHomPrecomp g' L.obj
      rw [Category.assoc, hpbL.lift_snd, pullback.lift_snd, hpbL.lift_snd]
  have hloc_mPB : MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking f g W ell) mPB :=
    mappingLocalization_of_marked_iff hmark_iff hpb_loc
  rw [← hfac]
  have hInv_comp : InvertsMarkedEdges (pushoutBaseChangeEdgeMarking f g W ell) (mPB ≫ ePO.hom).hom := by
    intro e he
    have hm := hloc_mPB.inverts e he
    exact hm.map ePO.hom.hom
  refine mappingLocalization_of_canonical hInv_comp (fun Q ↦ ?_)
  have : SSet.Quasicategory Q.obj := Q.property
  let fIso : internalHomQCat ((ihom K).obj L.obj) Q.obj inferInstance ≅
      internalHomQCat (pullback q p) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp ePO.hom.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp ePO.inv.hom Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp ePO.hom.hom Q.obj ≫ internalHomPrecomp ePO.inv.hom Q.obj =
          𝟙 ((ihom ((ihom K).obj L.obj)).obj Q.obj)
        rw [internalHomPrecomp_comp]
        have h : ePO.inv.hom ≫ ePO.hom.hom = 𝟙 _ := congrArg (fun k ↦ k.hom) ePO.inv_hom_id
        rw [h]; simp [internalHomPrecomp]; rfl
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp ePO.inv.hom Q.obj ≫ internalHomPrecomp ePO.hom.hom Q.obj =
          𝟙 ((ihom (pullback q p)).obj Q.obj)
        rw [internalHomPrecomp_comp]
        have h : ePO.hom.hom ≫ ePO.inv.hom = 𝟙 _ := congrArg (fun k ↦ k.hom) ePO.hom_inv_id
        rw [h]; simp [internalHomPrecomp] }
  have hcomp_eq :
      (ObjectProperty.homMk
        (internalHomPrecompToRelative (pushoutBaseChangeEdgeMarking f g W ell)
          (mPB ≫ ePO.hom).hom Q.obj hInv_comp) :
        internalHomQCat ((ihom K).obj L.obj) Q.obj inferInstance ⟶
          relativeInternalHomQCat (pushoutBaseChangeEdgeMarking f g W ell) Q.obj
            (relativeInternalHom_quasicategory_of_quasicategory _)) =
      fIso.hom ≫
        (ObjectProperty.homMk
          (internalHomPrecompToRelative (pushoutBaseChangeEdgeMarking f g W ell)
            mPB.hom Q.obj hloc_mPB.inverts) :
          internalHomQCat (pullback q p) Q.obj inferInstance ⟶
            relativeInternalHomQCat (pushoutBaseChangeEdgeMarking f g W ell) Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory _)) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (pushoutBaseChangeEdgeMarking f g W ell) Q.obj).ι).1
    change internalHomPrecompToRelative _ (mPB ≫ ePO.hom).hom Q.obj hInv_comp ≫ _ =
      (internalHomPrecomp ePO.hom.hom Q.obj ≫
        internalHomPrecompToRelative _ mPB.hom Q.obj hloc_mPB.inverts) ≫ _
    rw [internalHomPrecompToRelative_comp_inclusion, Category.assoc,
      internalHomPrecompToRelative_comp_inclusion, internalHomPrecomp_comp]
    rfl
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk
      (internalHomPrecompToRelative (pushoutBaseChangeEdgeMarking f g W ell)
        (mPB ≫ ePO.hom).hom Q.obj hInv_comp) :
      internalHomQCat ((ihom K).obj L.obj) Q.obj inferInstance ⟶
        relativeInternalHomQCat (pushoutBaseChangeEdgeMarking f g W ell) Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory _))
  rw [hcomp_eq]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_strictIso fIso)
    (mappingLocalization_canonical_isBicategoricalEquivalence hloc_mPB Q)

/-- **Direct-DG `PullbackCornerShape` second-stage localization from arrow localization + simplex
inner-horn condition on `internalHomPrecomp (δ 0) L_dg`**. -/
theorem directDG_pullbackCorner_secondMap_mappingLocalization_of_arrow_and_simplex_horn
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1)),
      0 < k → k < Fin.last n →
        ∀ (h : (Δ[n] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
          have : SSet.Quasicategory Q.obj := Q.property
          IsBicategoricalEquivalence
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn n k).ι
                (pullback.fst h (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
              internalHomQCat
                (pullback h (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                  directDGEquivalenceForcingQCat.obj)) Q.obj inferInstance ⟶
                internalHomQCat
                  (pullback (SSet.horn n k).ι (pullback.fst h
                    (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                      directDGEquivalenceForcingQCat.obj))) Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap) :=
  pushoutBaseChangeSecondMap_mappingLocalization_of_simplex_horn
    pullbackCornerShape_isPushout.{1} directDGQCatEdgeMarking
    directDGCoherentNerveToLocalizedQCatMap hArrow hhorn

/-- **Direct-DG `PushoutCornerShape` second-stage localization from arrow localization + simplex
inner-horn condition on `internalHomPrecomp (δ 1) L_dg`**. -/
theorem directDG_pushoutCorner_secondMap_mappingLocalization_of_arrow_and_simplex_horn
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1)),
      0 < k → k < Fin.last n →
        ∀ (h : (Δ[n] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
          have : SSet.Quasicategory Q.obj := Q.property
          IsBicategoricalEquivalence
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn n k).ι
                (pullback.fst h (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
              internalHomQCat
                (pullback h (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                  directDGEquivalenceForcingQCat.obj)) Q.obj inferInstance ⟶
                internalHomQCat
                  (pullback (SSet.horn n k).ι (pullback.fst h
                    (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                      directDGEquivalenceForcingQCat.obj))) Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeSecondMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap) :=
  pushoutBaseChangeSecondMap_mappingLocalization_of_simplex_horn
    pushoutCornerShape_isPushout.{1} directDGQCatEdgeMarking
    directDGCoherentNerveToLocalizedQCatMap hArrow hhorn

/-- **Direct-DG `PullbackCornerShape` localization from arrow localization + first-stage
`IsWLocalizationEquivalence` + simplex inner-horn condition**. -/
theorem directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1)),
      0 < k → k < Fin.last n →
        ∀ (h : (Δ[n] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
          have : SSet.Quasicategory Q.obj := Q.property
          IsBicategoricalEquivalence
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn n k).ι
                (pullback.fst h (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
              internalHomQCat
                (pullback h (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                  directDGEquivalenceForcingQCat.obj)) Q.obj inferInstance ⟶
                internalHomQCat
                  (pullback (SSet.horn n k).ι (pullback.fst h
                    (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                      directDGEquivalenceForcingQCat.obj))) Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_pullbackCorner hFirst
    (directDG_pullbackCorner_secondMap_mappingLocalization_of_arrow_and_simplex_horn hArrow hhorn)

/-- `IsWhiskerLeftFullyFaithful` corollary for direct-DG `PullbackCornerShape`. -/
theorem directDG_isWhiskerLeftFullyFaithful_pullbackCorner_of_arrow_and_firstMap
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1)),
      0 < k → k < Fin.last n →
        ∀ (h : (Δ[n] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
          have : SSet.Quasicategory Q.obj := Q.property
          IsBicategoricalEquivalence
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn n k).ι
                (pullback.fst h (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
              internalHomQCat
                (pullback h (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                  directDGEquivalenceForcingQCat.obj)) Q.obj inferInstance ⟶
                internalHomQCat
                  (pullback (SSet.horn n k).ι (pullback.fst h
                    (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2))
                      directDGEquivalenceForcingQCat.obj))) Q.obj inferInstance)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    PullbackCornerShape.{1}
    (directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap hArrow hFirst hhorn)

/-- **Direct-DG `PushoutCornerShape` localization from arrow localization + first-stage
`IsWLocalizationEquivalence` + simplex inner-horn condition**. -/
theorem directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1)),
      0 < k → k < Fin.last n →
        ∀ (h : (Δ[n] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
          have : SSet.Quasicategory Q.obj := Q.property
          IsBicategoricalEquivalence
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn n k).ι
                (pullback.fst h (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
              internalHomQCat
                (pullback h (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                  directDGEquivalenceForcingQCat.obj)) Q.obj inferInstance ⟶
                internalHomQCat
                  (pullback (SSet.horn n k).ι (pullback.fst h
                    (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                      directDGEquivalenceForcingQCat.obj))) Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_functorQCatPostcomp_pushoutCorner hFirst
    (directDG_pushoutCorner_secondMap_mappingLocalization_of_arrow_and_simplex_horn hArrow hhorn)

/-- `IsWhiskerLeftFullyFaithful` corollary for direct-DG `PushoutCornerShape`. -/
theorem directDG_isWhiskerLeftFullyFaithful_pushoutCorner_of_arrow_and_firstMap
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1)),
      0 < k → k < Fin.last n →
        ∀ (h : (Δ[n] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
          have : SSet.Quasicategory Q.obj := Q.property
          IsBicategoricalEquivalence
            (ObjectProperty.homMk
              (internalHomPrecomp (pullback.snd (SSet.horn n k).ι
                (pullback.fst h (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
              internalHomQCat
                (pullback h (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                  directDGEquivalenceForcingQCat.obj)) Q.obj inferInstance ⟶
                internalHomQCat
                  (pullback (SSet.horn n k).ι (pullback.fst h
                    (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2))
                      directDGEquivalenceForcingQCat.obj))) Q.obj inferInstance)) :
    IsWhiskerLeftFullyFaithful
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
    PushoutCornerShape.{1}
    (directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap hArrow hFirst hhorn)

/-- Strict pullback identification data expressing `pushoutBaseChangeFirstMap hpo ell` for a
corner pushout `K = Δ[1] ⨿_{Δ[0]} Δ[1]` (along `v : Δ[0] ⟶ Δ[1]`) as the pullback of
`arrowVertexBaseChangeFirstMap v ell` along `internalHomPrecomp v A.obj`. -/
structure CornerFirstMapPullbackIso
    {K : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})} [Mono v]
    {i' g' : (Δ[1] : SSet.{u}) ⟶ K} (hpo : IsPushout v v i' g')
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) where
  domIso :
    ((ihom K).obj A.obj) ≅
      pullback (internalHomPrecomp v A.obj) (internalHomPrecomp v A.obj)
  codIso :
    (pushoutBaseChangeQCat v v ell).obj ≅
      pullback (internalHomPrecomp v A.obj)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp v L.obj))
  comm :
    (pushoutBaseChangeFirstMap hpo ell).hom ≫ codIso.hom =
      domIso.hom ≫
        pullback.lift
          (pullback.fst (internalHomPrecomp v A.obj) (internalHomPrecomp v A.obj))
          (pullback.snd (internalHomPrecomp v A.obj) (internalHomPrecomp v A.obj) ≫
            (arrowVertexBaseChangeFirstMap v ell).hom)
          (by
            rw [Category.assoc]
            have hfst : (arrowVertexBaseChangeFirstMap v ell).hom ≫
                pullback.fst
                  ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫
                    internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
                  (internalHomPrecomp v L.obj) =
                internalHomPrecomp v A.obj := by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _
            rw [hfst]; exact pullback.condition)

/-- General construction of `CornerFirstMapPullbackIso` for any corner pushout
`hpo : IsPushout v v i' g'`. -/
noncomputable def cornerFirstMapPullbackIso
    {K : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})} [Mono v]
    {i' g' : (Δ[1] : SSet.{u}) ⟶ K} (hpo : IsPushout v v i' g')
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    CornerFirstMapPullbackIso hpo ell := by
  let hpbA := ihom_isPullback_of_isPushout hpo A.obj
  let pA := internalHomPrecomp v A.obj
  let pL := internalHomPrecomp v L.obj
  let r0 := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let r1 := (ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL
  have hr_eq : pA ≫ r0 = r1 := by
    dsimp only [pA, r0, r1, pL]
    have hid : internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj = 𝟙 ((ihom (Δ[0] : SSet.{u})).obj L.obj) := by
      simp [internalHomPrecomp]
    rw [hid, Category.comp_id]
    exact ((MonoidalClosed.pre v).naturality ell.hom).symm
  let domIso : (ihom K).obj A.obj ≅ pullback pA pA :=
    { hom := pullback.lift (internalHomPrecomp i' A.obj) (internalHomPrecomp g' A.obj) hpbA.w
      inv := hpbA.lift (pullback.fst pA pA) (pullback.snd pA pA) pullback.condition
      hom_inv_id := by
        apply hpbA.hom_ext
        · rw [Category.assoc, hpbA.lift_fst, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, hpbA.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hpbA.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, hpbA.lift_snd, Category.id_comp] }
  let codIso : (pushoutBaseChangeQCat v v ell).obj ≅ pullback pA (pullback.fst r0 pL) :=
    { hom := pullback.lift
        (pullback.fst r1 pL)
        (pullback.lift (pullback.fst r1 pL ≫ pA) (pullback.snd r1 pL)
          (by rw [Category.assoc, hr_eq]; exact pullback.condition))
        (by rw [pullback.lift_fst])
      inv := pullback.lift
        (pullback.fst pA (pullback.fst r0 pL))
        (pullback.snd pA (pullback.fst r0 pL) ≫ pullback.snd r0 pL)
        (by
          change pullback.fst pA (pullback.fst r0 pL) ≫ r1 =
            (pullback.snd pA (pullback.fst r0 pL) ≫ pullback.snd r0 pL) ≫ pL
          rw [← hr_eq, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
            ← Category.assoc])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]; rfl
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              pullback.condition, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp] }
  refine ⟨domIso, codIso, ?_⟩
  apply pullback.hom_ext
  · change (pullback.lift (internalHomPrecomp i' A.obj)
        (internalHomPrecomp g' A.obj ≫ (ihom Δ[1]).map ell.hom) _ ≫
        pullback.lift (pullback.fst r1 pL) _ _) ≫ pullback.fst _ _ =
      (pullback.lift (internalHomPrecomp i' A.obj) (internalHomPrecomp g' A.obj) _ ≫
        pullback.lift (pullback.fst pA pA)
          (pullback.snd pA pA ≫ (arrowVertexBaseChangeFirstMap v ell).hom) _) ≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, pullback.lift_fst,
      pullback.lift_fst]
  · change (pullback.lift (internalHomPrecomp i' A.obj)
        (internalHomPrecomp g' A.obj ≫ (ihom Δ[1]).map ell.hom) _ ≫
        pullback.lift _ (pullback.lift (pullback.fst r1 pL ≫ pA) (pullback.snd r1 pL) _) _) ≫
        pullback.snd _ _ =
      (pullback.lift (internalHomPrecomp i' A.obj) (internalHomPrecomp g' A.obj) _ ≫
        pullback.lift _
          (pullback.snd pA pA ≫ pullback.lift (internalHomPrecomp v A.obj)
            (internalHomPrecomp (𝟙 Δ[1]) A.obj ≫ (ihom Δ[1]).map ell.hom) _) _) ≫
        pullback.snd _ _
    rw [Category.assoc, pullback.lift_snd]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
      rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_snd]
      exact hpbA.w
    · simp only [Category.assoc, pullback.lift_snd]
      simp [internalHomPrecomp]

/-- **Strict pullback identification for direct-DG `PullbackCornerShape`**:
`pushoutBaseChangeFirstMap` on `PullbackCornerShape.{1}` is strictly isomorphic to the pullback
of `arrowVertexBaseChangeFirstMap (δ 0)` along `internalHomPrecomp (δ 0) N_dg`. -/
noncomputable def directDG_pullbackCorner_firstMap_pullbackIso :
    CornerFirstMapPullbackIso pullbackCornerShape_isPushout.{1}
      directDGCoherentNerveToLocalizedQCatMap :=
  cornerFirstMapPullbackIso pullbackCornerShape_isPushout.{1}
    directDGCoherentNerveToLocalizedQCatMap

/-- **Strict pullback identification for direct-DG `PushoutCornerShape`**:
`pushoutBaseChangeFirstMap` on `PushoutCornerShape.{1}` is strictly isomorphic to the pullback
of `arrowVertexBaseChangeFirstMap (δ 1)` along `internalHomPrecomp (δ 1) N_dg`. -/
noncomputable def directDG_pushoutCorner_firstMap_pullbackIso :
    CornerFirstMapPullbackIso pushoutCornerShape_isPushout.{1}
      directDGCoherentNerveToLocalizedQCatMap :=
  cornerFirstMapPullbackIso pushoutCornerShape_isPushout.{1}
    directDGCoherentNerveToLocalizedQCatMap

end DirectDGCornerLocalizationFromArrow

/-! ## Section 3: Unconditional Vertex-Level Essential Surjectivity on Arrows & Corners -/

section DirectDGCornerEssentialSurjectivity

open MetrizableBoundedComplexes

/-- General bridge: if `SSet.hoFunctor.map F.hom` is essentially surjective for a morphism
`F : X ⟶ Y` of quasicategories, then every vertex of `Y` lies in `InEssentialImage F`. -/
theorem corner_inEssentialImage_of_hoFunctor_essSurj {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    (hEss : (SSet.hoFunctor.map F.hom).toFunctor.EssSurj) :
    ∀ y : Y.obj _⦋0⦌, InEssentialImage F y := by
  have : SSet.Quasicategory Y.obj := Y.property
  intro y
  let yObj : SSet.hoFunctor.obj Y.obj := SSet.Truncated.HomotopyCategory.mk y
  let xObj := (SSet.hoFunctor.map F.hom).toFunctor.objPreimage yObj
  let iso : (SSet.hoFunctor.map F.hom).toFunctor.obj xObj ≅ yObj :=
    (SSet.hoFunctor.map F.hom).toFunctor.objObjPreimageIso yObj
  obtain ⟨eT, heT⟩ :=
    homotopyCategory_homMk_surjective_of_quasicategory (V := (SSet.truncation 2).obj Y.obj) iso.hom
  refine ⟨xObj.as.as, SSet.Edge.ofTruncated eT, ?_⟩
  change IsIso (SSet.Truncated.HomotopyCategory.homMk eT)
  rw [heT]
  infer_instance

/-- **Unconditional essential image on `Δ[1]`**: every arrow in `L_dg` is equivalent to the
image of an arrow in `N_dg`. -/
theorem directDG_functorQCatPostcomp_arrow_inEssentialImage :
    ∀ y : (functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)).obj _⦋0⦌,
      InEssentialImage
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) y :=
  corner_inEssentialImage_of_hoFunctor_essSurj _ functorQCatPostcomp_arrow_essSurj

/-- **Unconditional essential image on `PullbackCornerShape`**: every cospan in `L_dg` is
equivalent to the image of a cospan in `N_dg`. -/
theorem directDG_functorQCatPostcomp_pullbackCorner_inEssentialImage :
    ∀ y : (functorQCat PullbackCornerShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGEquivalenceForcingQCat)).obj _⦋0⦌,
      InEssentialImage
        (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) y :=
  corner_inEssentialImage_of_hoFunctor_essSurj _ functorQCatPostcomp_pullbackCorner_essSurj

/-- **Unconditional essential image on `PushoutCornerShape`**: every span in `L_dg` is
equivalent to the image of a span in `N_dg`. -/
theorem directDG_functorQCatPostcomp_pushoutCorner_inEssentialImage :
    ∀ y : (functorQCat PushoutCornerShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGEquivalenceForcingQCat)).obj _⦋0⦌,
      InEssentialImage
        (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) y :=
  corner_inEssentialImage_of_hoFunctor_essSurj _ functorQCatPostcomp_pushoutCorner_essSurj

end DirectDGCornerEssentialSurjectivity

/-! ## Section 4: Homotopy Invariance of Kan Extensions & Narrowed Stability Transfer -/

section DirectDGKanExtensionInvarianceAndNarrowAssembly

open MetrizableBoundedComplexes

/-- **Vertexwise reduction for `InvertsMarkedEdges` into `Fun(SquareShape, L_dg)`**:
a morphism `F : X ⟶ Fun(SquareShape, L_dg)` inverts `WX` iff for every `WX`-marked edge `e`
and every vertex `v : SquareShape _⦋0⦌`, the evaluation of `F(e)` at `v` is an equivalence in
`L_dg`. -/
theorem directDG_invertsMarkedEdges_squarePostcomp_of_vertexEquiv
    {X : SSet.QCat.{1}} (WX : EdgeMarking X.obj)
    (F : X ⟶ functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat))
    (hV : ∀ (e : X.obj _⦋1⦌), WX.marked e → ∀ v : SquareShape.{1} _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        ((internalHomEvaluationAtVertex SquareShape.{1} directDGEquivalenceForcingQCat.obj v).app
          (op ⦋1⦌) (F.hom.app (op ⦋1⦌) e)))) :
    InvertsMarkedEdges WX F.hom := by
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : SSet.Quasicategory (functorQCat SquareShape.{1} directDGEquivalenceForcingQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGEquivalenceForcingQCat)).obj :=
    quasicategory_ihom
  intro e he
  have hEq := pointwiseEquivalence_isEquivalence SquareShape.{1} (F.hom.app (op ⦋1⦌) e) (hV e he)
  exact edgeIsEquivalence_of_edge_eq_local
    (e₁ := (SSet.Edge.mk' e).map F.hom)
    (e₂ := SSet.Edge.mk' (F.hom.app (op ⦋1⦌) e)) rfl hEq

/-- Vertexwise reduction for `InvertsMarkedEdges` of the direct-DG pullback Kan extension
composed with `functorQCatPostcomp SquareShape.{1} ell`. -/
theorem directDG_pullbackExtension_invertsMarkedEdges_of_vertexEquiv
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hV :
      letI := hDirect.pullbackKanExtension
      ∀ (e : (functorQCat PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌),
        (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1}).marked e →
        ∀ v : SquareShape.{1} _⦋0⦌,
          EdgeIsEquivalence (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex SquareShape.{1} directDGEquivalenceForcingQCat.obj v).app
              (op ⦋1⦌)
              (((Bicategory.rightAdjoint
                (pullbackRestriction directDGHomotopyCoherentNerveQCat
                  (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
                  (canonicalFunctorQuasicategory PullbackCornerShape.{1}
                    directDGHomotopyCoherentNerveQCat)) ≫
                functorQCatPostcomp SquareShape.{1}
                  directDGCoherentNerveToLocalizedQCatMap).hom).app (op ⦋1⦌) e)))) :
    letI := hDirect.pullbackKanExtension
    InvertsMarkedEdges (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (Bicategory.rightAdjoint
        (pullbackRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PullbackCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  have := hDirect.pullbackKanExtension
  exact directDG_invertsMarkedEdges_squarePostcomp_of_vertexEquiv
    (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
    (Bicategory.rightAdjoint
      (pullbackRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)) ≫
      functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    hV

/-- Vertexwise reduction for `InvertsMarkedEdges` of the direct-DG pushout Kan extension
composed with `functorQCatPostcomp SquareShape.{1} ell`. -/
theorem directDG_pushoutExtension_invertsMarkedEdges_of_vertexEquiv
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hV :
      letI := hDirect.pushoutKanExtension
      ∀ (e : (functorQCat PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)).obj _⦋1⦌),
        (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1}).marked e →
        ∀ v : SquareShape.{1} _⦋0⦌,
          EdgeIsEquivalence (SSet.Edge.mk'
            ((internalHomEvaluationAtVertex SquareShape.{1} directDGEquivalenceForcingQCat.obj v).app
              (op ⦋1⦌)
              (((Bicategory.leftAdjoint
                (pushoutRestriction directDGHomotopyCoherentNerveQCat
                  (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
                  (canonicalFunctorQuasicategory PushoutCornerShape.{1}
                    directDGHomotopyCoherentNerveQCat)) ≫
                functorQCatPostcomp SquareShape.{1}
                  directDGCoherentNerveToLocalizedQCatMap).hom).app (op ⦋1⦌) e)))) :
    letI := hDirect.pushoutKanExtension
    InvertsMarkedEdges (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (Bicategory.leftAdjoint
        (pushoutRestriction directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
          (canonicalFunctorQuasicategory PushoutCornerShape.{1}
            directDGHomotopyCoherentNerveQCat)) ≫
        functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom := by
  have := hDirect.pushoutKanExtension
  exact directDG_invertsMarkedEdges_squarePostcomp_of_vertexEquiv
    (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
    (Bicategory.leftAdjoint
      (pushoutRestriction directDGHomotopyCoherentNerveQCat
        (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1}
          directDGHomotopyCoherentNerveQCat)) ≫
      functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap)
    hV

/-- Evaluate a `2`-isomorphism `α : F ≅ G` in `SSet.QCat` at any vertex `x` to produce an
equivalence edge `mapVertex F x ≃ mapVertex G x` in `Y`. -/
private lemma vertexEquivEdgeOfTwoIso {X Y : SSet.QCat.{u}} {F G : X ⟶ Y} (α : F ≅ G)
    (x : X.obj _⦋0⦌) :
    ∃ e : SSet.Edge (mapVertex F x) (mapVertex G x), EdgeIsEquivalence e := by
  have : SSet.Quasicategory Y.obj := Y.property
  let eHom := internalHomEdgeOfTwoIso α
  have heHom : EdgeIsEquivalence eHom := internalHomEdgeOfTwoIso_isEquivalence α
  let ev := internalHomEvaluationAtVertex X.obj Y.obj x
  have hsrc := internalHomEvaluationAtVertex_vertex F x
  have htgt := internalHomEvaluationAtVertex_vertex G x
  rw [← hsrc, ← htgt]
  exact ⟨eHom.map ev, heHom.map ev⟩

/-- **Narrowed input assembly from mapping localizations + Kan-extension invariance**:
discharges `squarePostcompFF`, `pullbackCornerPostcompFF`, `pushoutCornerPostcompFF`,
`pullbackExtensionL`, `pullbackExtensionDesc`, `pushoutExtensionL`, `pushoutExtensionDesc`,
AND unconditionally discharges `pullbackExtension_isPushout` and `pushoutExtension_isPullback`
using Section 3's unconditional corner essential surjectivity (`functorQCatPostcomp_{pullback,pushout}Corner_essSurj`). -/
noncomputable def directDG_narrowInput_of_mappingLocalizations
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hInvPb :
      letI := hDirect.pullbackKanExtension
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hInvPo :
      letI := hDirect.pushoutKanExtension
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom) :
    DirectDGDiagramLocalizationNarrowInput hDirect := by
  letI := hDirect.pullbackKanExtension
  letI := hDirect.pushoutKanExtension
  let postSq := functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let postPb := functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let postPo := functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap
  let pbExtA := Bicategory.rightAdjoint
    (pullbackRestriction directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
      (canonicalFunctorQuasicategory PullbackCornerShape.{1} directDGHomotopyCoherentNerveQCat))
  let poExtA := Bicategory.leftAdjoint
    (pushoutRestriction directDGHomotopyCoherentNerveQCat
      (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
      (canonicalFunctorQuasicategory PushoutCornerShape.{1} directDGHomotopyCoherentNerveQCat))
  let pbDesc := mappingLocalization_descend_mor hLocPb (pbExtA ≫ postSq) hInvPb
  let poDesc := mappingLocalization_descend_mor hLocPo (poExtA ≫ postSq) hInvPo
  let pbExtL := pbDesc.1
  let poExtL := poDesc.1
  refine
    { squarePostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          SquareShape.{1} hLocSquare
      pullbackCornerPostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          PullbackCornerShape.{1} hLocPb
      pushoutCornerPostcompFF :=
        directDG_isWhiskerLeftFullyFaithful_functorQCatPostcomp_of_mappingLocalization
          PushoutCornerShape.{1} hLocPo
      pullbackExtensionL := pbExtL
      pullbackExtensionDesc := pbDesc.2
      pushoutExtensionL := poExtL
      pushoutExtensionDesc := poDesc.2
      pullbackExtension_isPushout := fun c ↦ ?_
      pushoutExtension_isPullback := fun s ↦ ?_ }
  · -- Unconditionally derive `InEssentialImage poExtL (mapVertex pbExtL c)`.
    obtain ⟨c₀, ec, hec⟩ := directDG_functorQCatPostcomp_pullbackCorner_inEssentialImage c
    have h1 : EdgeIsEquivalence (ec.map pbExtL.hom) := hec.map pbExtL.hom
    obtain ⟨e2, he2⟩ := vertexEquivEdgeOfTwoIso pbDesc.2 c₀
    have hbic : InEssentialImage poExtA (mapVertex pbExtA c₀) :=
      (hDirect.bicartesian (mapVertex pbExtA c₀)).mp
        ⟨c₀, SSet.Edge.id (mapVertex pbExtA c₀), edgeIsEquivalence_id _⟩
    obtain ⟨s₀, e3, he3⟩ := hbic
    have h3 : EdgeIsEquivalence (e3.map postSq.hom) := he3.map postSq.hom
    obtain ⟨e4, he4⟩ := vertexEquivEdgeOfTwoIso poDesc.2 s₀
    have hbase : InEssentialImage poExtL (mapVertex (postPo ≫ poExtL) s₀) :=
      ⟨mapVertex postPo s₀, SSet.Edge.id _, edgeIsEquivalence_id _⟩
    have hstep1 : InEssentialImage poExtL (mapVertex (poExtA ≫ postSq) s₀) :=
      inEssentialImage_of_edgeIsEquivalence poExtL hbase he4
    have hstep2 : InEssentialImage poExtL (mapVertex (pbExtA ≫ postSq) c₀) :=
      inEssentialImage_of_edgeIsEquivalence poExtL hstep1 h3
    have hstep3 : InEssentialImage poExtL (mapVertex (postPb ≫ pbExtL) c₀) :=
      (inEssentialImage_iff_of_edgeIsEquivalence poExtL he2).mpr hstep2
    exact inEssentialImage_of_edgeIsEquivalence poExtL hstep3 h1
  · -- Unconditionally derive `InEssentialImage pbExtL (mapVertex poExtL s)`.
    obtain ⟨s₀, es, hes⟩ := directDG_functorQCatPostcomp_pushoutCorner_inEssentialImage s
    have h1 : EdgeIsEquivalence (es.map poExtL.hom) := hes.map poExtL.hom
    obtain ⟨e2, he2⟩ := vertexEquivEdgeOfTwoIso poDesc.2 s₀
    have hbic : InEssentialImage pbExtA (mapVertex poExtA s₀) :=
      (hDirect.bicartesian (mapVertex poExtA s₀)).mpr
        ⟨s₀, SSet.Edge.id (mapVertex poExtA s₀), edgeIsEquivalence_id _⟩
    obtain ⟨c₀, e3, he3⟩ := hbic
    have h3 : EdgeIsEquivalence (e3.map postSq.hom) := he3.map postSq.hom
    obtain ⟨e4, he4⟩ := vertexEquivEdgeOfTwoIso pbDesc.2 c₀
    have hbase : InEssentialImage pbExtL (mapVertex (postPb ≫ pbExtL) c₀) :=
      ⟨mapVertex postPb c₀, SSet.Edge.id _, edgeIsEquivalence_id _⟩
    have hstep1 : InEssentialImage pbExtL (mapVertex (pbExtA ≫ postSq) c₀) :=
      inEssentialImage_of_edgeIsEquivalence pbExtL hbase he4
    have hstep2 : InEssentialImage pbExtL (mapVertex (poExtA ≫ postSq) s₀) :=
      inEssentialImage_of_edgeIsEquivalence pbExtL hstep1 h3
    have hstep3 : InEssentialImage pbExtL (mapVertex (postPo ≫ poExtL) s₀) :=
      (inEssentialImage_iff_of_edgeIsEquivalence pbExtL he2).mpr hstep2
    exact inEssentialImage_of_edgeIsEquivalence pbExtL hstep3 h1

/-- **Clean end-to-end stability transfer theorem (zero gluing & zero corner-essSurj hypotheses)**:
transfers `StableSquareCalculus` from `directDGHomotopyCoherentNerveQCat` to
`directDGEquivalenceForcingQCat` directly from the mapping localization properties on
`SquareShape`, `PullbackCornerShape`, and `PushoutCornerShape`, together with homotopy invariance
of the direct-DG pullback and pushout Kan extensions. -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_arrowAndCornerLocalizations
    (hDirect : StableSquareCalculus directDGHomotopyCoherentNerveQCat)
    (hLocSquare : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPb : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hLocPo : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap))
    (hInvPb :
      letI := hDirect.pullbackKanExtension
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
        (Bicategory.rightAdjoint
          (pullbackRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PullbackCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom)
    (hInvPo :
      letI := hDirect.pushoutKanExtension
      InvertsMarkedEdges (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
        (Bicategory.leftAdjoint
          (pushoutRestriction directDGHomotopyCoherentNerveQCat
            (canonicalFunctorQuasicategory SquareShape.{1} directDGHomotopyCoherentNerveQCat)
            (canonicalFunctorQuasicategory PushoutCornerShape.{1}
              directDGHomotopyCoherentNerveQCat)) ≫
          functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap).hom) :
    StableSquareCalculus directDGEquivalenceForcingQCat :=
  directDGEquivalenceForcing_stableSquareCalculus_of_narrowInput hDirect
    (directDG_narrowInput_of_mappingLocalizations hDirect hLocSquare hLocPb hLocPo hInvPb hInvPo)

end DirectDGKanExtensionInvarianceAndNarrowAssembly

end Infinity
end LeanLCAExactChallenge
