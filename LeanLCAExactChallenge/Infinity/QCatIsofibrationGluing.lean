/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatMonoPushoutLimitGluing
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality

/-! # Quasicategory isofibration pullback cogluing, comma/cocomma adjunctions, and pushout gluing

This file proves:
1. **Section 1 (`QCatIsofibration` & Pullback Cogluing)**: defines `QCatIsofibration`, proves
   closure under isomorphisms, composition, and pullbacks, shows `functorQCatRestriction`,
   `qcatArrowDom`, `qcatArrowCod`, `qcatCommaFst`, `qcatCocommaSnd` are isofibrations, and proves
   right properness and general pullback cogluing for bicategorical equivalences along
   isofibrations (`isBicategoricalEquivalence_pullback_left_of_isofibration`,
   `isBicategoricalEquivalence_pullback_right_of_isofibration`,
   `isBicategoricalEquivalence_pullback_of_isofibrations`).
2. **Section 2 (Comma/Cocomma Adjunction Equivalence)**: proves
   `qcatAdjunction_commaCocommaEquiv`, `isLeftAdjoint_of_commaCocommaEquiv`, and
   `isRightAdjoint_of_cocommaCommaEquiv`.
3. **Section 3 (General Mono-Pushout Limit/Colimit Gluing & Finite Bicompleteness)**: proves
   `hasMonoPushoutLimitGluing_of_cornerExtensions`,
   `hasMonoPushoutColimitGluing_of_cornerExtensions`,
   `hasFiniteInfinityBicompleteness_of_cornerExtensions`, and specializations to
   `correctedQuotientDGQCat`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed HomotopicalAlgebra
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-! ## Section 1: `QCatIsofibration` and pullback cogluing -/

section QCatIsofibrationSection

/-- Inclusion of vertex `0` into the free-living isomorphism `nerve EquivalenceInterval`. -/
def equivalenceIntervalZeroInclusion :
    (Δ[0] : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
  SSet.yonedaEquiv.symm (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero.{u})

/-- Inclusion of vertex `1` into the free-living isomorphism `nerve EquivalenceInterval`. -/
def equivalenceIntervalOneInclusion :
    (Δ[0] : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
  SSet.yonedaEquiv.symm (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne.{u})

/-- A morphism of simplicial sets is a quasicategory isofibration (`QCatIsofibration`) when it is
an inner fibration with the right lifting property against `Δ[0] ↪ nerve EquivalenceInterval`. -/
structure QCatIsofibration {E B : SSet.{u}} (p : E ⟶ B) : Prop where
  innerFibration : SSet.InnerFibration p
  liftEquivInterval : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p

theorem qcatIsofibration_of_isIso {E B : SSet.{u}} (p : E ⟶ B) [IsIso p] :
    QCatIsofibration p where
  innerFibration := by
    rw [SSet.innerFibration_iff]
    exact SSet.innerFibrations.of_isIso p
  liftEquivInterval := inferInstance

theorem qcatIsofibration_of_iso {E B : SSet.{u}} (e : E ≅ B) :
    QCatIsofibration e.hom :=
  qcatIsofibration_of_isIso e.hom

theorem qcatIsofibration_comp {E B C : SSet.{u}} {p : E ⟶ B} {q : B ⟶ C}
    (hp : QCatIsofibration p) (hq : QCatIsofibration q) :
    QCatIsofibration (p ≫ q) where
  innerFibration := by
    rw [SSet.innerFibration_iff]
    exact SSet.innerFibrations.comp_mem p q hp.innerFibration.mem hq.innerFibration.mem
  liftEquivInterval := by
    have := hp.liftEquivInterval
    have := hq.liftEquivInterval
    infer_instance

theorem qcatIsofibration_of_isPullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) (hp : QCatIsofibration p) :
    QCatIsofibration fst where
  innerFibration := by
    rw [SSet.innerFibration_iff]
    exact SSet.innerFibrations.of_isPullback hpb.flip hp.innerFibration.mem
  liftEquivInterval := by
    have := hp.liftEquivInterval
    exact hpb.flip.hasLiftingProperty equivalenceIntervalZeroInclusion.{u}

theorem qcatIsofibration_of_isPullback_snd
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {p : A ⟶ C} {g : B ⟶ C}
    (hpb : IsPullback fst snd p g) (hp : QCatIsofibration p) :
    QCatIsofibration snd :=
  qcatIsofibration_of_isPullback hpb.flip hp

theorem qcatIsofibration_pullback_fst
    {A B C : SSet.{u}} (g : A ⟶ C) (p : B ⟶ C) (hp : QCatIsofibration p) :
    QCatIsofibration (pullback.fst g p) :=
  qcatIsofibration_of_isPullback (IsPullback.of_hasPullback g p) hp

theorem qcatIsofibration_pullback_snd
    {A B C : SSet.{u}} (p : A ⟶ C) (g : B ⟶ C) (hp : QCatIsofibration p) :
    QCatIsofibration (pullback.snd p g) :=
  qcatIsofibration_of_isPullback_snd (IsPullback.of_hasPullback p g) hp

private lemma equivalenceIntervalZeroInclusion_eq_stdDelta1 :
    equivalenceIntervalZeroInclusion.{u} =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ equivalenceIntervalInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [equivalenceIntervalZeroInclusion, Equiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_comp, equivalenceIntervalInclusion, SSet.yonedaEquiv_symm_app]
  change CategoryTheory.nerveEquiv.symm equivalenceIntervalZero.{u} =
    (CategoryTheory.nerve EquivalenceInterval.{u}).δ (1 : Fin 2)
      (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge
  exact (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).src_eq.symm

private lemma equivalenceIntervalOneInclusion_eq_stdDelta1 :
    equivalenceIntervalOneInclusion.{u} =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ equivalenceIntervalInclusion.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [equivalenceIntervalOneInclusion, Equiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_comp, equivalenceIntervalInclusion, SSet.yonedaEquiv_symm_app]
  change CategoryTheory.nerveEquiv.symm equivalenceIntervalOne.{u} =
    (CategoryTheory.nerve EquivalenceInterval.{u}).δ (0 : Fin 2)
      (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge
  exact (CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).tgt_eq.symm

/-- Evaluation at vertex `0` of the free-living isomorphism `nerve EquivalenceInterval`:
`Q^J ⟶ Q`. -/
def equivalenceIntervalEval₀ (Q : SSet.{u}) :
    (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q ⟶ Q :=
  equivalenceIntervalRestrictionToEquivalenceEdges Q ≫ equivEdgeEval₀ Q

/-- `equivalenceIntervalEval₀ Q : Q^J ⟶ Q` has the right lifting property against all
monomorphisms whenever `Q` is a quasicategory. -/
theorem equivalenceIntervalEval₀_mem_monomorphisms_rlp
    (Q : SSet.{u}) [SSet.Quasicategory Q] :
    (monomorphisms SSet.{u}).rlp (equivalenceIntervalEval₀ Q) := by
  have h1 : (monomorphisms SSet.{u}).rlp
      (equivalenceIntervalRestrictionToEquivalenceEdges Q) :=
    intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers Q
      (hasAllSpecialLeftHornFillers_direct Q)
  have h2 : (monomorphisms SSet.{u}).rlp (equivEdgeEval₀ Q) :=
    equivEdgeEval₀_mem_monomorphisms_rlp Q
  intro A B i hi
  have : HasLiftingProperty i (equivalenceIntervalRestrictionToEquivalenceEdges Q) := h1 i hi
  have : HasLiftingProperty i (equivEdgeEval₀ Q) := h2 i hi
  dsimp only [equivalenceIntervalEval₀]
  infer_instance

private lemma equivalenceIntervalEval₀_uncurry_app
    {X Q : SSet.{u}} (f : X ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    (f ≫ equivalenceIntervalEval₀ Q).app U x =
      (MonoidalClosed.uncurry f).app U
        (equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U), x) := by
  have hcomp : equivalenceIntervalEval₀ Q =
      (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q ≫ internalHomEdgeEval₀ Q := by
    dsimp only [equivalenceIntervalEval₀, equivEdgeEval₀]
    rw [← Category.assoc,
      equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion Q]
    rfl
  rw [hcomp, ← Category.assoc]
  let g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
    f ≫ (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q
  have hg : (g ≫ internalHomEdgeEval₀ Q).app U x =
      (MonoidalClosed.uncurry g).app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0, x) := by
    have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0 =
        ((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app U PUnit.unit := by
      apply SSet.stdSimplex.ext; intro i; rfl
    rw [hv]; rfl
  rw [hg]
  dsimp only [g]
  rw [MonoidalClosed.uncurry_pre_app]
  have h0 : equivalenceIntervalInclusion.{u}.app U
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0) =
      equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U) := by
    rw [equivalenceIntervalZeroInclusion_eq_stdDelta1]
    change equivalenceIntervalInclusion.{u}.app U _ =
      equivalenceIntervalInclusion.{u}.app U ((SSet.stdSimplex.δ (1 : Fin 2)).app U _)
    congr 1
  change (MonoidalClosed.uncurry f).app U
      (equivalenceIntervalInclusion.{u}.app U
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0), x) = _
  rw [h0]

/-- Restriction along any monomorphism of simplicial sets is a quasicategory isofibration. -/
theorem qcatIsofibration_functorQCatRestriction
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (Q : SSet.QCat.{u}) :
    QCatIsofibration (functorQCatRestriction i Q).hom := by
  have : SSet.Quasicategory Q.obj := Q.property
  refine ⟨innerFibration_precomp_of_mono i, ?_⟩
  constructor
  intro u v sq
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let u' : L ⟶ Q.obj :=
    CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫
      (β_ (Δ[0] : SSet.{u}) L).hom ≫ MonoidalClosed.uncurry u
  let v' : K ⟶ (ihom J).obj Q.obj :=
    MonoidalClosed.curry ((β_ J K).hom ≫ MonoidalClosed.uncurry v)
  have hsq' : CommSq v' i (equivalenceIntervalEval₀ Q.obj) u' := by
    constructor
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k
    rw [equivalenceIntervalEval₀_uncurry_app]
    dsimp only [v', u']
    rw [MonoidalClosed.uncurry_curry]
    change (MonoidalClosed.uncurry v).app U
        (k, equivalenceIntervalZeroInclusion.{u}.app U (SSet.stdSimplex.const 0 0 U)) =
      (MonoidalClosed.uncurry u).app U (i.app U k, SSet.stdSimplex.const 0 0 U)
    have hsq_u := congrArg MonoidalClosed.uncurry sq.w
    change MonoidalClosed.uncurry (u ≫ (MonoidalClosed.pre i).app Q.obj) =
      MonoidalClosed.uncurry (equivalenceIntervalZeroInclusion.{u} ≫ v) at hsq_u
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left] at hsq_u
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hsq_u U)
      ((k, SSet.stdSimplex.const 0 0 U) : (K ⊗ (Δ[0] : SSet.{u})).obj U)
    exact hpt.symm
  have : HasLiftingProperty i (equivalenceIntervalEval₀ Q.obj) :=
    equivalenceIntervalEval₀_mem_monomorphisms_rlp Q.obj i (monomorphisms.infer_property i)
  let l' : L ⟶ (ihom J).obj Q.obj := hsq'.lift
  let l : J ⟶ (ihom L).obj Q.obj :=
    MonoidalClosed.curry ((β_ L J).hom ≫ MonoidalClosed.uncurry l')
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [l]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hp2 : p.2 = SSet.stdSimplex.const 0 0 U := by
      apply SSet.stdSimplex.ext; intro a; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    have hl_r := ConcreteCategory.congr_hom (NatTrans.congr_app hsq'.fac_right U) p.1
    rw [equivalenceIntervalEval₀_uncurry_app] at hl_r
    change (MonoidalClosed.uncurry l').app U
        (equivalenceIntervalZeroInclusion.{u}.app U p.2, p.1) =
      (MonoidalClosed.uncurry u).app U (p.1, p.2)
    rw [hp2]
    exact hl_r
  · apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (l ≫ (MonoidalClosed.pre i).app Q.obj) =
      MonoidalClosed.uncurry v
    rw [MonoidalClosed.uncurry_pre_app]
    dsimp only [l]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have hl_l := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg MonoidalClosed.uncurry hsq'.fac_left) U)
      ((p.2, p.1) : (J ⊗ K).obj U)
    rw [MonoidalClosed.uncurry_natural_left] at hl_l
    dsimp only [v'] at hl_l
    rw [MonoidalClosed.uncurry_curry] at hl_l
    exact hl_l

private lemma mono_of_domain_unit' {X : SSet.{u}} (f : 𝟙_ SSet.{u} ⟶ X) : Mono f := by
  refine ⟨fun {Z} a b _ ↦ ?_⟩
  exact (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})).hom_ext a b

/-- Domain evaluation `qcatArrowDom B : B^{Δ[1]} ⟶ B` is a quasicategory isofibration. -/
theorem qcatIsofibration_qcatArrowDom (B : SSet.QCat.{u}) :
    QCatIsofibration (qcatArrowDom B).hom := by
  have : Mono (EnrichedMappingCylinder.standardIntervalZero : 𝟙_ SSet.{u} ⟶ Δ[1]) :=
    mono_of_domain_unit' _
  have : IsIso (functorQCatUnitIso B).hom.hom :=
    ⟨(functorQCatUnitIso B).inv.hom,
      congrArg (·.hom) (functorQCatUnitIso B).hom_inv_id,
      congrArg (·.hom) (functorQCatUnitIso B).inv_hom_id⟩
  exact qcatIsofibration_comp
    (qcatIsofibration_functorQCatRestriction EnrichedMappingCylinder.standardIntervalZero B)
    (qcatIsofibration_of_isIso (functorQCatUnitIso B).hom.hom)

/-- Codomain evaluation `qcatArrowCod B : B^{Δ[1]} ⟶ B` is a quasicategory isofibration. -/
theorem qcatIsofibration_qcatArrowCod (B : SSet.QCat.{u}) :
    QCatIsofibration (qcatArrowCod B).hom := by
  have : Mono (EnrichedMappingCylinder.standardIntervalOne : 𝟙_ SSet.{u} ⟶ Δ[1]) :=
    mono_of_domain_unit' _
  have : IsIso (functorQCatUnitIso B).hom.hom :=
    ⟨(functorQCatUnitIso B).inv.hom,
      congrArg (·.hom) (functorQCatUnitIso B).hom_inv_id,
      congrArg (·.hom) (functorQCatUnitIso B).inv_hom_id⟩
  exact qcatIsofibration_comp
    (qcatIsofibration_functorQCatRestriction EnrichedMappingCylinder.standardIntervalOne B)
    (qcatIsofibration_of_isIso (functorQCatUnitIso B).hom.hom)

/-- First projection `qcatCommaFst L : L ↓ B ⟶ A` is a quasicategory isofibration. -/
theorem qcatIsofibration_qcatCommaFst {A B : SSet.QCat.{u}} (L : A ⟶ B) :
    QCatIsofibration (qcatCommaFst L).hom :=
  qcatIsofibration_pullback_fst L.hom (qcatArrowDom B).hom (qcatIsofibration_qcatArrowDom B)

/-- Second projection `qcatCocommaSnd R : B ↓ R ⟶ A` is a quasicategory isofibration. -/
theorem qcatIsofibration_qcatCocommaSnd {A B : SSet.QCat.{u}} (R : A ⟶ B) :
    QCatIsofibration (qcatCocommaSnd R).hom :=
  qcatIsofibration_pullback_snd (qcatArrowCod B).hom R.hom (qcatIsofibration_qcatArrowCod B)

/-- Any equivalence edge in a quasicategory extends to a map from `nerve EquivalenceInterval`. -/
theorem equivalenceIntervalExtension_of_edgeIsEquivalence
    {Q : SSet.{u}} [SSet.Quasicategory Q] {x y : Q _⦋0⦌}
    (e : SSet.Edge x y) (he : EdgeIsEquivalence e) :
    ∃ J : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Q,
      equivalenceIntervalInclusion.{u} ≫ J = SSet.yonedaEquiv.symm e.edge ∧
      equivalenceIntervalZeroInclusion.{u} ≫ J = SSet.yonedaEquiv.symm x ∧
      equivalenceIntervalOneInclusion.{u} ≫ J = SSet.yonedaEquiv.symm y := by
  let v : (Δ[0] : SSet.{u}) ⟶ (equivalenceEdgeInternalHom Q : SSet.{u}) :=
    SSet.yonedaEquiv.symm (equivEdgeVertex e he)
  have hrlp := intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers Q
    (hasAllSpecialLeftHornFillers_direct Q)
  have : Mono (Limits.initial.to (Δ[0] : SSet.{u})) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro a
    exact PEmpty.elim ((Limits.initial.to ((Functor.const SimplexCategoryᵒᵖ).obj
      (PEmpty.{u + 1} : Type u))).app n a)
  have : HasLiftingProperty (Limits.initial.to (Δ[0] : SSet.{u}))
      (equivalenceIntervalRestrictionToEquivalenceEdges Q) :=
    hrlp _ (monomorphisms.infer_property _)
  have hsq : CommSq (Limits.initial.to _) (Limits.initial.to (Δ[0] : SSet.{u}))
      (equivalenceIntervalRestrictionToEquivalenceEdges Q) v :=
    ⟨Limits.initial.hom_ext _ _⟩
  let F : (Δ[0] : SSet.{u}) ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q :=
    hsq.lift
  let J : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ Q :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.uncurry F
  have hres : equivalenceIntervalInclusion.{u} ≫ J = SSet.yonedaEquiv.symm e.edge := by
    have hfac := congrArg (· ≫ (equivalenceEdgeInternalHom Q).ι) hsq.fac_right
    rw [Category.assoc, equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion Q] at hfac
    have hfac_u := congrArg MonoidalClosed.uncurry hfac
    dsimp only [internalHomPrecomp] at hfac_u
    rw [MonoidalClosed.uncurry_pre_app] at hfac_u
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hfac_u (op ⦋1⦌))
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        SSet.stdSimplex.const 0 0 (op ⦋1⦌)) : ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj (op ⦋1⦌))
    change (equivalenceIntervalInclusion.{u} ≫ J).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e.edge
    refine hpt.trans ?_
    change (MonoidalClosed.uncurry (v ≫ (equivalenceEdgeInternalHom Q).ι)).app (op ⦋1⦌) _ = e.edge
    have hv : (v ≫ (equivalenceEdgeInternalHom Q).ι).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) =
        (equivalenceEdgeInternalHom Q).ι.app (op ⦋0⦌) (equivEdgeVertex e he) := by
      dsimp only [v]
      change (equivalenceEdgeInternalHom Q).ι.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (equivEdgeVertex e he))) = _
      rw [Equiv.apply_symm_apply]
    have h2 : SSet.yonedaEquiv (internalHomVertexMap (Δ[1] : SSet.{u}) Q
        ((equivalenceEdgeInternalHom Q).ι.app (op ⦋0⦌) (equivEdgeVertex e he))) = e.edge := by
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge
      exact Equiv.apply_symm_apply _ _
    rw [← h2]
    change (MonoidalClosed.uncurry (v ≫ (equivalenceEdgeInternalHom Q).ι)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), SSet.stdSimplex.const 0 0 (op ⦋1⦌)) =
      (internalHomVertexMap (Δ[1] : SSet.{u}) Q
        ((equivalenceEdgeInternalHom Q).ι.app (op ⦋0⦌) (equivEdgeVertex e he))).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    unfold internalHomVertexMap
    rw [← hv]
    have hunit : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q)).symm
        ((v ≫ (equivalenceEdgeInternalHom Q).ι).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) =
        (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫ v ≫ (equivalenceEdgeInternalHom Q).ι := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hunit]
    unfold MonoidalClosed.uncurry'
    rw [MonoidalClosed.uncurry_natural_left]
    rfl
  refine ⟨J, hres, ?_, ?_⟩
  · rw [equivalenceIntervalZeroInclusion_eq_stdDelta1, Category.assoc, hres]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
    exact e.src_eq
  · rw [equivalenceIntervalOneInclusion_eq_stdDelta1, Category.assoc, hres]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_symm_app]
    exact e.tgt_eq

private lemma leftMappingSpaceMap_comp_eqToHom_leftFibration
    {E B : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    (x y : E _⦋0⦌) {x' y' : B _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = x') (hy : p.app (op ⦋0⦌) y = y') :
    LeftFibration (leftMappingSpaceMap p x y ≫
      eqToHom (congrArg₂ (leftMappingSpace B) hx hy)) := by
  subst hx; subst hy
  simpa only [eqToHom_refl, Category.comp_id] using leftMappingSpaceMap_leftFibration p x y

private lemma underSliceMap_comp'
    {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X _⦋0⦌) :
    underSliceMap f x ≫ underSliceMap g (f.app (op ⦋0⦌) x) =
      underSliceMap (f ≫ g) x := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
    (underSlice X x) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm
      ((f ≫ g).app (op ⦋0⦌) x)))).injective
  apply Subtype.ext
  apply augmentedMapToEmptyAugmentation_ext
  rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst]
  have hR : ∀ {A B : SSet.{u}} (h : A ⟶ B) (a : A _⦋0⦌),
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj B)
          (underSlice A a) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (h.app (op ⦋0⦌) a))))
          (underSliceMap h a)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone A a).1 ≫ h := by
    intro A B h a
    unfold underSliceMap
    rw [Equiv.apply_symm_apply]
    exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
  rw [Functor.map_comp, hR (f ≫ g) x]
  have hRg : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv F0 (emptyAugmentation.{u}.obj Z)
        (underSlice Y (f.app (op ⦋0⦌) x))
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm ((f ≫ g).app (op ⦋0⦌) x))))
        (underSliceMap g (f.app (op ⦋0⦌) x))).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone Y (f.app (op ⦋0⦌) x)).1 ≫ g :=
    hR g (f.app (op ⦋0⦌) x)
  rw [hRg, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ g) ?_
  have h1 := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0
    (emptyAugmentation.{u}.obj Y)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x)))
    (underSliceMap f x) (𝟙 (underSlice Y (f.app (op ⦋0⦌) x)))
  simp only [Category.comp_id] at h1
  have h2 := congrArg forgetAugmentation.{u}.map h1
  rw [Functor.map_comp] at h2
  exact h2.symm.trans (hR f x)

private lemma leftMappingSpaceMap_comp'
    {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x y : X _⦋0⦌) :
    leftMappingSpaceMap f x y ≫
        leftMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
      leftMappingSpaceMap (f ≫ g) x y := by
  apply pullback.hom_ext
  · unfold leftMappingSpaceMap leftMappingSpaceToUnderSlice
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc]
    erw [pullback.lift_fst]
    rw [underSliceMap_comp']
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private lemma leftMappingSpaceMap_eq_of_eq
    {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (x y : X _⦋0⦌) :
    leftMappingSpaceMap f x y =
      leftMappingSpaceMap g x y ≫
        eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.comp_id]

/-- Right properness for bicategorical equivalences pulled back along a `QCatIsofibration`. -/
theorem isBicategoricalEquivalence_pullback_left_of_isofibration
    {P P' A A' B' C' : SSet.{u}}
    [SSet.Quasicategory A] [SSet.Quasicategory A']
    [SSet.Quasicategory B'] [SSet.Quasicategory C']
    {fst : P ⟶ A} {snd : P ⟶ B'} {g : A ⟶ C'} {q : B' ⟶ C'}
    {fst' : P' ⟶ A'} {snd' : P' ⟶ B'} {g' : A' ⟶ C'}
    (hpb : IsPullback fst snd g q) (hpb' : IsPullback fst' snd' g' q)
    (hq : QCatIsofibration q)
    (fA : A ⟶ A') (hfAg : fA ≫ g' = g)
    (hfA : IsBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩)) :
    have : SSet.InnerFibration fst := (qcatIsofibration_of_isPullback hpb hq).innerFibration
    have : SSet.InnerFibration fst' := (qcatIsofibration_of_isPullback hpb' hq).innerFibration
    have : SSet.Quasicategory P := SSet.quasicategory_of_innerFibration fst
    have : SSet.Quasicategory P' := SSet.quasicategory_of_innerFibration fst'
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) snd (by rw [Category.assoc, hfAg, hpb.w])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) := by
  have : SSet.InnerFibration q := hq.innerFibration
  have : SSet.InnerFibration fst := (qcatIsofibration_of_isPullback hpb hq).innerFibration
  have : SSet.InnerFibration fst' := (qcatIsofibration_of_isPullback hpb' hq).innerFibration
  have : SSet.Quasicategory P := SSet.quasicategory_of_innerFibration fst
  have : SSet.Quasicategory P' := SSet.quasicategory_of_innerFibration fst'
  let fP : P ⟶ P' := hpb'.lift (fst ≫ fA) snd (by rw [Category.assoc, hfAg, hpb.w])
  have hfP_fst : fP ≫ fst' = fst ≫ fA := hpb'.lift_fst _ _ _
  have hfP_snd : fP ≫ snd' = snd := hpb'.lift_snd _ _ _
  let FP : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩ := ObjectProperty.homMk fP
  apply leftMappingSpaceRecognition FP
  · -- Essential surjectivity
    refine ⟨fun yObj ↦ ?_⟩
    let p' : P' _⦋0⦌ := yObj.as.as
    let a' : A' _⦋0⦌ := fst'.app (op ⦋0⦌) p'
    let b' : B' _⦋0⦌ := snd'.app (op ⦋0⦌) p'
    let eA_eq := hfA.choose
    have heA_eq : eA_eq.hom = ObjectProperty.homMk fA := hfA.choose_spec
    let a : A _⦋0⦌ := eA_eq.inv.hom.app (op ⦋0⦌) a'
    let εInv := internalHomEdgeOfTwoIso eA_eq.counit.symm
    have hεInv : EdgeIsEquivalence εInv := internalHomEdgeOfTwoIso_isEquivalence eA_eq.counit.symm
    let eA : SSet.Edge a' (fA.app (op ⦋0⦌) a) :=
      SSet.Edge.castEndpoints rfl
        (by
          change fA.app (op ⦋0⦌) a = (eA_eq.inv ≫ eA_eq.hom).hom.app (op ⦋0⦌) a'
          rw [heA_eq]; rfl)
        (internalHomEdgeApp εInv a')
    have heA : EdgeIsEquivalence eA :=
      (internalHomEdgeApp_isEquivalence εInv hεInv a').castEndpoints _ _
    obtain ⟨J_A, hJ_A_incl, hJ_A_0, hJ_A_1⟩ :=
      equivalenceIntervalExtension_of_edgeIsEquivalence eA heA
    have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} q := hq.liftEquivInterval
    have hsqB : CommSq (SSet.yonedaEquiv.symm b') equivalenceIntervalZeroInclusion.{u} q
        (J_A ≫ g') := by
      constructor
      rw [← Category.assoc, hJ_A_0]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hpb'.w (op ⦋0⦌)) p').symm
    let J_B : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ B' := hsqB.lift
    let J_P : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ P' :=
      hpb'.lift J_A J_B hsqB.fac_right.symm
    let b : B' _⦋0⦌ := SSet.yonedaEquiv (equivalenceIntervalOneInclusion.{u} ≫ J_B)
    have hgb : g.app (op ⦋0⦌) a = q.app (op ⦋0⦌) b := by
      have h1 : SSet.yonedaEquiv.symm a ≫ g = SSet.yonedaEquiv.symm b ≫ q := by
        rw [← hfAg, ← Category.assoc]
        have ha_eq : SSet.yonedaEquiv.symm a ≫ fA = SSet.yonedaEquiv.symm (fA.app (op ⦋0⦌) a) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [ha_eq, ← hJ_A_1, Category.assoc, ← hsqB.fac_right, ← Category.assoc]
        congr 1
        exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
      have h2 := congrArg SSet.yonedaEquiv h1
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h2
    have hpHom_w : SSet.yonedaEquiv.symm a ≫ g = SSet.yonedaEquiv.symm b ≫ q := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hgb
    let pHom : (Δ[0] : SSet.{u}) ⟶ P :=
      hpb.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) hpHom_w
    let p : P _⦋0⦌ := SSet.yonedaEquiv pHom
    have hJ_P_0 : equivalenceIntervalZeroInclusion.{u} ≫ J_P = SSet.yonedaEquiv.symm p' := by
      apply hpb'.hom_ext
      · rw [Category.assoc, hpb'.lift_fst, hJ_A_0]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · rw [Category.assoc, hpb'.lift_snd, hsqB.fac_left]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hJ_P_1 : equivalenceIntervalOneInclusion.{u} ≫ J_P =
        SSet.yonedaEquiv.symm (fP.app (op ⦋0⦌) p) := by
      apply hpb'.hom_ext
      · rw [Category.assoc, hpb'.lift_fst, hJ_A_1]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hfp := ConcreteCategory.congr_hom (NatTrans.congr_app hfP_fst (op ⦋0⦌)) p
        change fA.app (op ⦋0⦌) a = fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) p)
        rw [show fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) p) = fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) p)
          from hfp]
        congr 1
        have hp_fst : fst.app (op ⦋0⦌) p = a := by
          have h := congrArg SSet.yonedaEquiv (hpb.lift_fst (SSet.yonedaEquiv.symm a)
            (SSet.yonedaEquiv.symm b) hpHom_w)
          simpa only [p, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
        exact hp_fst.symm
      · rw [Category.assoc, hpb'.lift_snd]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have hfp := ConcreteCategory.congr_hom (NatTrans.congr_app hfP_snd (op ⦋0⦌)) p
        change b = snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) p)
        rw [show snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) p) = snd.app (op ⦋0⦌) p from hfp]
        have hp_snd : snd.app (op ⦋0⦌) p = b := by
          have h := congrArg SSet.yonedaEquiv (hpb.lift_snd (SSet.yonedaEquiv.symm a)
            (SSet.yonedaEquiv.symm b) hpHom_w)
          simpa only [p, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
        exact hp_snd.symm
    -- Build the backward edge from `fP p` to `p'` using the backward morphism of `EquivalenceInterval`
    let backEdge := CategoryTheory.nerve.edgeMk (inv equivalenceIntervalForward.{u})
    have hback : EdgeIsEquivalence backEdge :=
      edgeIsEquivalence_nerve_of_isIso (inv equivalenceIntervalForward.{u})
    let eP : SSet.Edge (fP.app (op ⦋0⦌) p) p' :=
      SSet.Edge.castEndpoints
        (by
          have h := congrArg SSet.yonedaEquiv hJ_P_1
          simpa only [equivalenceIntervalOneInclusion, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply] using h.symm)
        (by
          have h := congrArg SSet.yonedaEquiv hJ_P_0
          simpa only [equivalenceIntervalZeroInclusion, SSet.yonedaEquiv_comp,
            Equiv.apply_symm_apply] using h.symm)
        (backEdge.map J_P)
    have heP : EdgeIsEquivalence eP := (hback.map J_P).castEndpoints _ _
    have : IsIso (edgeHomotopyClass eP) := heP
    exact ⟨homotopyObject p, ⟨asIso (edgeHomotopyClass eP)⟩⟩
  · -- Local mapping space equivalence
    intro x y
    have hpb_xy := leftMappingSpace_isPullback hpb x y
    have hpb'_xy := leftMappingSpace_isPullback hpb' (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y)
    have hfx : fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_fst (op ⦋0⦌)) x
    have hfy : fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_fst (op ⦋0⦌)) y
    have hsx : snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = snd.app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_snd (op ⦋0⦌)) x
    have hsy : snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = snd.app (op ⦋0⦌) y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_snd (op ⦋0⦌)) y
    have hgx : g'.app (op ⦋0⦌) (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x)) =
        g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfAg (op ⦋0⦌)) (fst.app (op ⦋0⦌) x)
    have hgy : g'.app (op ⦋0⦌) (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)) =
        g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfAg (op ⦋0⦌)) (fst.app (op ⦋0⦌) y)
    have hcx : q.app (op ⦋0⦌) (snd.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) x).symm
    have hcy : q.app (op ⦋0⦌) (snd.app (op ⦋0⦌) y) = g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) y).symm
    let eA' : leftMappingSpace A' (fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x))
        (fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y)) ≅
        leftMappingSpace A' (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
          (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)) :=
      eqToIso (congrArg₂ (leftMappingSpace A') hfx hfy)
    let eB' : leftMappingSpace B' (snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x))
        (snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y)) ≅
        leftMappingSpace B' (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y) :=
      eqToIso (congrArg₂ (leftMappingSpace B') hsx hsy)
    let eC' : leftMappingSpace C'
        (g'.app (op ⦋0⦌) (fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x)))
        (g'.app (op ⦋0⦌) (fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y))) ≅
        leftMappingSpace C' (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
          (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)) :=
      eqToIso (congrArg₂ (leftMappingSpace C') (by rw [hfx, hgx]) (by rw [hfy, hgy]))
    let q_map : leftMappingSpace B' (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y) ⟶
        leftMappingSpace C' (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
          (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)) :=
      leftMappingSpaceMap q (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y) ≫
        eqToHom (congrArg₂ (leftMappingSpace C') hcx hcy)
    have : LeftFibration q_map := leftMappingSpaceMap_comp_eqToHom_leftFibration q _ _ hcx hcy
    let g'_map : leftMappingSpace A' (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
        (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)) ⟶
        leftMappingSpace C' (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
          (g.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)) :=
      leftMappingSpaceMap g' (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
        (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)) ≫
        eqToHom (congrArg₂ (leftMappingSpace C') hgx hgy)
    have hpb'_tr : IsPullback
        (leftMappingSpaceMap fst' (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y) ≫ eA'.hom)
        (leftMappingSpaceMap snd' (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y) ≫ eB'.hom)
        g'_map q_map := by
      refine IsPullback.of_iso hpb'_xy (Iso.refl _) eA' eB' eC'
        (Category.id_comp _).symm (Category.id_comp _).symm ?_ ?_
      · dsimp only [eA', eC', g'_map]
        generalize_proofs p1 p2 p3
        revert p1 p2 p3
        generalize fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = u₁ at hfx ⊢
        generalize fst'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = u₂ at hfy ⊢
        subst hfx; subst hfy
        intro p1 p2 p3
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, eqToIso.hom]
      · dsimp only [eB', eC', q_map]
        generalize_proofs p1 p2 p3 p4
        revert p1 p2 p3 p4
        generalize snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = v₁ at hsx ⊢
        generalize snd'.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = v₂ at hsy ⊢
        subst hsx; subst hsy
        intro p1 p2 p3 p4
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc, eqToIso.hom,
          eqToHom_trans]
    have hfA_g : leftMappingSpaceMap fA (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y) ≫ g'_map =
        leftMappingSpaceMap g (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y) := by
      dsimp only [g'_map]
      rw [← Category.assoc, leftMappingSpaceMap_comp', leftMappingSpaceMap_eq_of_eq hfAg,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hfA_lm : IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (leftMappingSpaceMap fA (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y)) :
          (⟨leftMappingSpace A (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y), inferInstance⟩ :
            SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace A' (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x))
            (fA.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y)), inferInstance⟩) :=
      leftMappingSpaceQCatMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence
        (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩)
        hfA (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y)
    have hres := isBicategoricalEquivalence_pullback_left_of_leftFibration
      hpb_xy hpb'_tr
      (leftMappingSpaceMap fA (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y))
      hfA_g hfA_lm
    have hlift_eq :
        hpb'_tr.lift
          (leftMappingSpaceMap fst x y ≫
            leftMappingSpaceMap fA (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y))
          (leftMappingSpaceMap snd x y)
          (by rw [Category.assoc, hfA_g, hpb_xy.w]) =
        leftMappingSpaceMap fP x y := by
      apply hpb'_tr.hom_ext
      · rw [hpb'_tr.lift_fst, ← Category.assoc, leftMappingSpaceMap_comp', leftMappingSpaceMap_comp',
          leftMappingSpaceMap_eq_of_eq hfP_fst, Category.assoc]
        dsimp only [eA']
        simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · rw [hpb'_tr.lift_snd, ← Category.assoc, leftMappingSpaceMap_comp',
          leftMappingSpaceMap_eq_of_eq hfP_snd, Category.assoc]
        dsimp only [eB']
        simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hFP_eq :
        (ObjectProperty.homMk
          (hpb'_tr.lift
            (leftMappingSpaceMap fst x y ≫
              leftMappingSpaceMap fA (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y))
            (leftMappingSpaceMap snd x y)
            (by rw [Category.assoc, hfA_g, hpb_xy.w])) :
          (⟨leftMappingSpace P x y, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace P' (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y), inferInstance⟩) =
        leftMappingSpaceQCatMap FP x y := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hlift_eq
    exact Eq.mp (congrArg IsBicategoricalEquivalence hFP_eq) hres

private lemma yonedaEquiv_delta_comp
    {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (σ : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ σ) = X.δ i (SSet.yonedaEquiv σ) := by
  change σ.app _ (Δ[n + 1].δ i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))) =
    X.δ i (σ.app _ (SSet.yonedaEquiv (𝟙 Δ[n + 1])))
  exact SSet.δ_naturality_apply σ i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))

private lemma constSimplex_comp_delta
    {C : SSet.{u}} (c : C _⦋0⦌) {n : ℕ} (i : Fin (n + 2)) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[n + 1] ≫
        SSet.yonedaEquiv.symm c =
      SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.yonedaEquiv.symm c := by
  rw [← Category.assoc]
  exact congrArg (· ≫ SSet.yonedaEquiv.symm c)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private lemma edge_id_yonedaEquiv
    {C : SSet.{u}} (c : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id c).edge =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c := by
  have hσ : SSet.stdSimplex.isTerminalObj₀.from Δ[1] = SSet.stdSimplex.σ (0 : Fin 1) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hσ]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change C.σ 0 c = ((SSet.yonedaEquiv.symm c).app _) (Δ[0].σ 0 (SSet.yonedaEquiv (𝟙 Δ[0])))
  rw [SSet.σ_naturality_apply (SSet.yonedaEquiv.symm c) 0 (SSet.yonedaEquiv (𝟙 Δ[0]))]
  change C.σ 0 c = C.σ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm c))
  rw [Equiv.apply_symm_apply]

/-- Any equivalence edge `γ : x ⟶ y` in `E` lying over the identity edge of `c` in `C`
along an inner fibration `p : E ⟶ C` admits a left inverse `δ : y ⟶ x` over `id_c`
together with a 2-simplex `σ` witnessing `δ ∘ γ = id_x` over the constant 2-simplex at `c`. -/
private lemma hasLeftInverse_over_id
    {E C : SSet.{u}} [SSet.Quasicategory E] [SSet.Quasicategory C]
    {p : E ⟶ C} [SSet.InnerFibration p]
    {x y : E _⦋0⦌} (γ : SSet.Edge x y) (hγ : EdgeIsEquivalence γ)
    {c : C _⦋0⦌} (hx : p.app (op ⦋0⦌) x = c) (_hy : p.app (op ⦋0⦌) y = c)
    (hγp : SSet.yonedaEquiv.symm γ.edge ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c) :
    ∃ (δ : SSet.Edge y x) (σ : SSet.Edge.CompStruct γ δ (SSet.Edge.id x)),
      EdgeIsEquivalence δ ∧
      SSet.yonedaEquiv.symm δ.edge ≫ p =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c ∧
      SSet.yonedaEquiv.symm σ.simplex ≫ p =
        SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm c := by
  -- Extract an initial left inverse `δ₀` and 2-simplex `σ₀ : δ₀ ∘ γ = id_x` in `E`
  -- from an extension `J : nerve EquivalenceInterval ⟶ E` of `γ`.
  obtain ⟨J, hJ_incl, hJ_0, hJ_1⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence γ hγ
  let F_comp : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋2⦌ :=
    ComposableArrows.mk₂ equivalenceIntervalForward.{u} (inv equivalenceIntervalForward.{u})
  let σ₀_map : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm F_comp ≫ J
  let σ₀_s : E _⦋2⦌ := SSet.yonedaEquiv σ₀_map
  have hσ₀_d₂ : E.δ 2 σ₀_s = γ.edge := by
    rw [← yonedaEquiv_delta_comp 2 σ₀_map]
    have hface : SSet.stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm F_comp =
        equivalenceIntervalInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
      apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
      intro i hi
      exact PUnit.ext _ _
    rw [← Category.assoc, hface, hJ_incl, Equiv.apply_symm_apply]
  have hσ₀_d₁ : E.δ 1 σ₀_s = (SSet.Edge.id x).edge := by
    rw [← yonedaEquiv_delta_comp 1 σ₀_map]
    have hface : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm F_comp =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ equivalenceIntervalZeroInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
      intro i hi
      exact PUnit.ext _ _
    rw [← Category.assoc, hface, Category.assoc, hJ_0, ← edge_id_yonedaEquiv,
      Equiv.apply_symm_apply]
  let δ₀_map : (Δ[1] : SSet.{u}) ⟶ E := SSet.stdSimplex.δ 0 ≫ σ₀_map
  let δ₀ : SSet.Edge y x := SSet.Edge.mk (E.δ 0 σ₀_s) (by
    rw [← γ.tgt_eq, ← hσ₀_d₂]
    exact (E.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ₀_s).symm) (by
    rw [← (SSet.Edge.id x).tgt_eq, ← hσ₀_d₁]
    exact (E.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ₀_s).symm)
  have hδ₀_map : SSet.yonedaEquiv.symm δ₀.edge = δ₀_map := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp]
    rfl
  have hσ₀_map : SSet.yonedaEquiv.symm σ₀_s = σ₀_map := Equiv.symm_apply_apply _ _
  -- Step 1: Fill the special left horn `Λ[3, 0] ⟶ C` with `d₃ = p(σ₀)`, `d₁ = d₂ = const_c`.
  let const2C : (Δ[2] : SSet.{u}) ⟶ C :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm c
  let const1C : (Δ[1] : SSet.{u}) ⟶ C :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c
  have hσ₀p_d₂ : SSet.stdSimplex.δ 2 ≫ (σ₀_map ≫ p) = const1C := by
    rw [← Category.assoc, ← hσ₀_map]
    have : SSet.stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm σ₀_s = SSet.yonedaEquiv.symm γ.edge := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hσ₀_d₂]
    rw [this]; exact hγp
  have hσ₀p_d₁ : SSet.stdSimplex.δ 1 ≫ (σ₀_map ≫ p) = const1C := by
    rw [← Category.assoc, ← hσ₀_map]
    have : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ₀_s =
        SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hσ₀_d₁]
    rw [this, edge_id_yonedaEquiv, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hx
  let fC : ∀ (j : Fin 4), j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ C) := fun j _ ↦
    match j with
    | 3 => σ₀_map ≫ p
    | _ => const2C
  have hfC_compat : SSet.horn.IsCompatible fC := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hi) <;>
      (try exact absurd rfl hj) <;>
      (try exact absurd hij (by decide))
    · -- i = 1, j = 2
      change SSet.stdSimplex.δ 1 ≫ const2C = SSet.stdSimplex.δ 1 ≫ const2C
      rfl
    · -- i = 1, j = 3
      change SSet.stdSimplex.δ 2 ≫ const2C = SSet.stdSimplex.δ 1 ≫ (σ₀_map ≫ p)
      rw [constSimplex_comp_delta]
      exact hσ₀p_d₁.symm
    · -- i = 2, j = 3
      change SSet.stdSimplex.δ 2 ≫ const2C = SSet.stdSimplex.δ 2 ≫ (σ₀_map ≫ p)
      rw [constSimplex_comp_delta]
      exact hσ₀p_d₂.symm
  let hornC : (Λ[3, 0] : SSet.{u}) ⟶ C := hfC_compat.desc
  have hhornC_lead :
      EdgeIsEquivalence (SSet.Edge.mk (SSet.yonedaEquiv (specialLeftHornLeadingEdge.{u} 1 ≫ hornC))
        rfl rfl) := by
    have hlead_eq : specialLeftHornLeadingEdge.{u} 1 ≫ hornC = const1C := by
      have hfactor : specialLeftHornLeadingEdge.{u} 1 =
          SSet.stdSimplex.δ 2 ≫ SSet.horn.ι (n := 2) 0 3 (by decide) := by
        apply (cancel_mono (SSet.horn 3 (0 : Fin 4)).ι).1
        rw [Category.assoc, SSet.horn.ι_ι]
        apply SSet.yonedaEquiv.injective
        ext k
        fin_cases k <;> rfl
      rw [hfactor, Category.assoc, hfC_compat.ι_desc]
      exact hσ₀p_d₂
    have hcc : SSet.yonedaEquiv (specialLeftHornLeadingEdge.{u} 1 ≫ hornC) =
        (SSet.Edge.id c).edge := by
      rw [hlead_eq]
      dsimp only [const1C]
      rw [← edge_id_yonedaEquiv, Equiv.apply_symm_apply]
    have heq : SSet.Edge.mk (SSet.yonedaEquiv (specialLeftHornLeadingEdge.{u} 1 ≫ hornC)) rfl rfl =
        SSet.Edge.castEndpoints
          (by rw [hcc]; exact (SSet.Edge.id c).src_eq)
          (by rw [hcc]; exact (SSet.Edge.id c).tgt_eq) (SSet.Edge.id c) := by
      ext; simpa using hcc
    rw [heq]
    exact (edgeIsEquivalence_id c).castEndpoints _ _
  obtain ⟨Ω_C, hΩ_C⟩ := hasAllSpecialLeftHornFillers_direct C 1 hornC hhornC_lead
  have hΩ_C_d₁ : SSet.stdSimplex.δ 1 ≫ Ω_C = const2C := by
    have h := congrArg (SSet.horn.ι (n := 2) 0 1 (by decide) ≫ ·) hΩ_C
    rw [← Category.assoc, SSet.horn.ι_ι, hfC_compat.ι_desc] at h
    exact h
  have hΩ_C_d₂ : SSet.stdSimplex.δ 2 ≫ Ω_C = const2C := by
    have h := congrArg (SSet.horn.ι (n := 2) 0 2 (by decide) ≫ ·) hΩ_C
    rw [← Category.assoc, SSet.horn.ι_ι, hfC_compat.ι_desc] at h
    exact h
  have hΩ_C_d₃ : SSet.stdSimplex.δ 3 ≫ Ω_C = σ₀_map ≫ p := by
    have h := congrArg (SSet.horn.ι (n := 2) 0 3 (by decide) ≫ ·) hΩ_C
    rw [← Category.assoc, SSet.horn.ι_ι, hfC_compat.ι_desc] at h
    exact h
  -- Step 2: Fill inner horn `Λ[2, 1] ⟶ E` (`d₂ = δ₀`, `d₀ = id_x`) over `d₀(Ω_C)`.
  have hρ_compat : SSet.stdSimplex.δ 0 ≫ δ₀_map =
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
    apply SSet.yonedaEquiv.injective
    rw [← hδ₀_map, yonedaEquiv_delta_comp, yonedaEquiv_delta_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact δ₀.tgt_eq.trans (SSet.Edge.id x).src_eq.symm
  let hornρ : (Λ[2, 1] : SSet.{u}) ⟶ E :=
    SSet.horn₂₁.isPushout.desc δ₀_map (SSet.yonedaEquiv.symm (SSet.Edge.id x).edge) hρ_compat
  have hsqρ : CommSq hornρ (SSet.horn 2 (1 : Fin 3)).ι p (SSet.stdSimplex.δ 0 ≫ Ω_C) := by
    constructor
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, ← Category.assoc]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 2 := by
        simp [SSet.horn₂₁.ι₀₁]
      rw [hι, ← Category.assoc]
      have hδ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) =
          SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4) := by
        simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 0) (j := 2) (by decide)).symm
      calc
        δ₀_map ≫ p = SSet.stdSimplex.δ 0 ≫ (σ₀_map ≫ p) := Category.assoc _ _ _
        _ = SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 3 ≫ Ω_C := by rw [hΩ_C_d₃]
        _ = (SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 3) ≫ Ω_C := (Category.assoc _ _ _).symm
        _ = (SSet.stdSimplex.δ 2 ≫ SSet.stdSimplex.δ 0) ≫ Ω_C := by rw [← hδ]
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, ← Category.assoc]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 0 := by
        simp [SSet.horn₂₁.ι₁₂]
      rw [hι, ← Category.assoc]
      have hδ : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) =
          SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4) := by
        simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 0) (j := 0) le_rfl).symm
      rw [hδ, Category.assoc, hΩ_C_d₁, constSimplex_comp_delta, edge_id_yonedaEquiv,
        Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hx
  have : HasLiftingProperty (SSet.horn 2 (1 : Fin 3)).ι p :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let ρ_map : (Δ[2] : SSet.{u}) ⟶ E := hsqρ.lift
  have hρ_p : ρ_map ≫ p = SSet.stdSimplex.δ 0 ≫ Ω_C := hsqρ.fac_right
  have hρ_d₂ : SSet.stdSimplex.δ 2 ≫ ρ_map = δ₀_map := by
    have h := congrArg (SSet.horn₂₁.ι₀₁ ≫ ·) hsqρ.fac_left
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 2 := by
      simp [SSet.horn₂₁.ι₀₁]
    rw [← Category.assoc, hι, SSet.horn₂₁.isPushout.inl_desc] at h
    exact h
  have hρ_d₀ : SSet.stdSimplex.δ 0 ≫ ρ_map = SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
    have h := congrArg (SSet.horn₂₁.ι₁₂ ≫ ·) hsqρ.fac_left
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 0 := by
      simp [SSet.horn₂₁.ι₁₂]
    rw [← Category.assoc, hι, SSet.horn₂₁.isPushout.inr_desc] at h
    exact h
  let ρ_s : E _⦋2⦌ := SSet.yonedaEquiv ρ_map
  let δ : SSet.Edge y x := SSet.Edge.mk (E.δ 1 ρ_s) (by
    rw [← δ₀.src_eq]
    have hd₂ : E.δ 2 ρ_s = δ₀.edge := by
      rw [← yonedaEquiv_delta_comp 2 ρ_map, hρ_d₂, ← hδ₀_map, Equiv.apply_symm_apply]
    rw [← hd₂]
    exact (E.δ_comp_δ_apply (i := 1) (j := 1) le_rfl ρ_s).symm) (by
    rw [← (SSet.Edge.id x).tgt_eq]
    have hd₀ : E.δ 0 ρ_s = (SSet.Edge.id x).edge := by
      rw [← yonedaEquiv_delta_comp 0 ρ_map, hρ_d₀, Equiv.apply_symm_apply]
    rw [← hd₀]
    exact E.δ_comp_δ_apply (i := 0) (j := 0) le_rfl ρ_s)
  have hδ_map : SSet.yonedaEquiv.symm δ.edge = SSet.stdSimplex.δ 1 ≫ ρ_map := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp]
    rfl
  have hδp : SSet.yonedaEquiv.symm δ.edge ≫ p = const1C := by
    rw [hδ_map, Category.assoc, hρ_p, ← Category.assoc]
    have hδ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) =
        SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4) := by
      simpa using (SSet.stdSimplex.δ_comp_δ (n := 1) (i := 0) (j := 1) (by decide)).symm
    rw [hδ, Category.assoc, hΩ_C_d₂, constSimplex_comp_delta]
  -- Step 3: Fill inner horn `Λ[3, 2] ⟶ E` (`d₀ = ρ`, `d₁ = const_x`, `d₃ = σ₀`) over `Ω_C`.
  let const2x : (Δ[2] : SSet.{u}) ⟶ E :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm x
  have h02 : SSet.stdSimplex.δ 2 ≫ const2x = SSet.stdSimplex.δ 1 ≫ σ₀_map := by
    rw [constSimplex_comp_delta, ← edge_id_yonedaEquiv]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp, hσ₀_d₁]
  have h12 : SSet.stdSimplex.δ 2 ≫ ρ_map = SSet.stdSimplex.δ 0 ≫ σ₀_map := hρ_d₂
  have h23 : SSet.stdSimplex.δ 0 ≫ ρ_map = SSet.stdSimplex.δ 0 ≫ const2x := by
    rw [hρ_d₀, constSimplex_comp_delta, edge_id_yonedaEquiv]
  let hornΩ : (Λ[3, 2] : SSet.{u}) ⟶ E := SSet.horn₃₂.desc ρ_map const2x σ₀_map h02 h12 h23
  have hsqΩ : CommSq hornΩ (SSet.horn 3 (2 : Fin 4)).ι p Ω_C := by
    constructor
    apply SSet.horn.hom_ext
    intro j hj
    fin_cases j
    · -- j = 0
      have h1 : SSet.horn₃₂.ι₀ ≫ hornΩ ≫ p = SSet.horn₃₂.ι₀ ≫ (SSet.horn 3 (2 : Fin 4)).ι ≫ Ω_C := by
        rw [← Category.assoc, SSet.horn₃₂.ι₀_desc, hρ_p, ← Category.assoc,
          SSet.horn.ι_ι (n := 2) 2 0 (by decide)]
      have h2 := congrArg SSet.yonedaEquiv h1
      simp only [SSet.horn₃₂.ι₀, SSet.horn.ι, SSet.yonedaEquiv_comp] at h2
      rw [Equiv.apply_symm_apply] at h2
      exact h2
    · -- j = 1
      have h1 : SSet.horn₃₂.ι₁ ≫ hornΩ ≫ p = SSet.horn₃₂.ι₁ ≫ (SSet.horn 3 (2 : Fin 4)).ι ≫ Ω_C := by
        rw [← Category.assoc, SSet.horn₃₂.ι₁_desc, ← Category.assoc,
          SSet.horn.ι_ι (n := 2) 2 1 (by decide), hΩ_C_d₁]
        dsimp only [const2x, const2C]
        rw [Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hx
      have h2 := congrArg SSet.yonedaEquiv h1
      simp only [SSet.horn₃₂.ι₁, SSet.horn.ι, SSet.yonedaEquiv_comp] at h2
      rw [Equiv.apply_symm_apply] at h2
      exact h2
    · exact (hj rfl).elim
    · -- j = 3
      have h1 : SSet.horn₃₂.ι₃ ≫ hornΩ ≫ p = SSet.horn₃₂.ι₃ ≫ (SSet.horn 3 (2 : Fin 4)).ι ≫ Ω_C := by
        rw [← Category.assoc, SSet.horn₃₂.ι₃_desc, ← Category.assoc,
          SSet.horn.ι_ι (n := 2) 2 3 (by decide), hΩ_C_d₃]
      have h2 := congrArg SSet.yonedaEquiv h1
      simp only [SSet.horn₃₂.ι₃, SSet.horn.ι, SSet.yonedaEquiv_comp] at h2
      rw [Equiv.apply_symm_apply] at h2
      exact h2
  have : HasLiftingProperty (SSet.horn 3 (2 : Fin 4)).ι p :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let Ω_map : (Δ[3] : SSet.{u}) ⟶ E := hsqΩ.lift
  let Ω_s : E _⦋3⦌ := SSet.yonedaEquiv Ω_map
  have hΩ_d₀ : E.δ 0 Ω_s = ρ_s := by
    rw [← yonedaEquiv_delta_comp 0 Ω_map]
    have h := congrArg (SSet.horn₃₂.ι₀ ≫ ·) hsqΩ.fac_left
    rw [← Category.assoc, SSet.horn₃₂.ι₀_desc] at h
    have hι : SSet.horn₃₂.ι₀ ≫ (SSet.horn 3 (2 : Fin 4)).ι = SSet.stdSimplex.δ 0 :=
      SSet.horn.ι_ι (n := 2) 2 0 (by decide)
    rw [hι] at h
    rw [h]
  have hΩ_d₁ : E.δ 1 Ω_s = SSet.yonedaEquiv const2x := by
    rw [← yonedaEquiv_delta_comp 1 Ω_map]
    have h := congrArg (SSet.horn₃₂.ι₁ ≫ ·) hsqΩ.fac_left
    rw [← Category.assoc, SSet.horn₃₂.ι₁_desc] at h
    have hι : SSet.horn₃₂.ι₁ ≫ (SSet.horn 3 (2 : Fin 4)).ι = SSet.stdSimplex.δ 1 :=
      SSet.horn.ι_ι (n := 2) 2 1 (by decide)
    rw [hι] at h
    rw [h]
  have hΩ_d₃ : E.δ 3 Ω_s = σ₀_s := by
    rw [← yonedaEquiv_delta_comp 3 Ω_map]
    have h := congrArg (SSet.horn₃₂.ι₃ ≫ ·) hsqΩ.fac_left
    rw [← Category.assoc, SSet.horn₃₂.ι₃_desc] at h
    have hι : SSet.horn₃₂.ι₃ ≫ (SSet.horn 3 (2 : Fin 4)).ι = SSet.stdSimplex.δ 3 :=
      SSet.horn.ι_ι (n := 2) 2 3 (by decide)
    rw [hι] at h
    rw [h]
  let σ : SSet.Edge.CompStruct γ δ (SSet.Edge.id x) :=
    SSet.Edge.CompStruct.mk (E.δ 2 Ω_s)
      (by
        rw [← hσ₀_d₂, ← hΩ_d₃]
        exact (E.δ_comp_δ_apply (i := 2) (j := 2) le_rfl Ω_s).symm)
      (by
        change E.δ 0 (E.δ 2 Ω_s) = E.δ 1 ρ_s
        rw [← hΩ_d₀]
        exact E.δ_comp_δ_apply (i := 0) (j := 1) (by decide) Ω_s)
      (by
        have h1 : E.δ 1 (SSet.yonedaEquiv const2x) = (SSet.Edge.id x).edge := by
          rw [← yonedaEquiv_delta_comp 1 const2x, constSimplex_comp_delta,
            ← edge_id_yonedaEquiv, Equiv.apply_symm_apply]
        rw [← h1, ← hΩ_d₁]
        exact E.δ_comp_δ_apply (i := 1) (j := 1) le_rfl Ω_s)
  have hσp : SSet.yonedaEquiv.symm σ.simplex ≫ p = const2C := by
    have hσ_map : SSet.yonedaEquiv.symm σ.simplex = SSet.stdSimplex.δ 2 ≫ Ω_map := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp]
      rfl
    rw [hσ_map, Category.assoc, hsqΩ.fac_right, hΩ_C_d₂]
  have hδ_equiv : EdgeIsEquivalence δ := by
    have hcomp : edgeHomotopyClass γ ≫ edgeHomotopyClass δ = 𝟙 (homotopyObject x) := by
      exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated).trans
        (SSet.Truncated.HomotopyCategory.homMk_id _)
    have : IsIso (edgeHomotopyClass γ) := hγ
    have hδ_eq : edgeHomotopyClass δ = inv (edgeHomotopyClass γ) := by
      rw [← Category.id_comp (edgeHomotopyClass δ), ← IsIso.inv_hom_id (edgeHomotopyClass γ),
        Category.assoc, hcomp, Category.comp_id]
    change IsIso (edgeHomotopyClass δ)
    rw [hδ_eq]
    infer_instance
  exact ⟨δ, σ, hδ_equiv, hδp, hσp⟩

/-- Fiberwise invariance of pullbacks along `QCatIsofibration`s: a bicategorical equivalence
`h : E₁ ⟶ E₂` over `C` between isofibrations `p₁, p₂` induces a bicategorical equivalence
`A ×_C E₁ ⟶ A ×_C E₂`. -/
theorem isBicategoricalEquivalence_pullback_right_of_isofibration
    {P₁ P₂ A E₁ E₂ C : SSet.{u}}
    [SSet.Quasicategory A] [SSet.Quasicategory E₁]
    [SSet.Quasicategory E₂] [SSet.Quasicategory C]
    {fst₁ : P₁ ⟶ A} {snd₁ : P₁ ⟶ E₁} {g : A ⟶ C} {p₁ : E₁ ⟶ C}
    {fst₂ : P₂ ⟶ A} {snd₂ : P₂ ⟶ E₂} {p₂ : E₂ ⟶ C}
    (hpb₁ : IsPullback fst₁ snd₁ g p₁) (hpb₂ : IsPullback fst₂ snd₂ g p₂)
    (hp₁ : QCatIsofibration p₁) (hp₂ : QCatIsofibration p₂)
    (h : E₁ ⟶ E₂) (hhp : h ≫ p₂ = p₁)
    (hh : IsBicategoricalEquivalence
      (ObjectProperty.homMk h : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    have : SSet.InnerFibration fst₁ := (qcatIsofibration_of_isPullback hpb₁ hp₁).innerFibration
    have : SSet.InnerFibration fst₂ := (qcatIsofibration_of_isPullback hpb₂ hp₂).innerFibration
    have : SSet.Quasicategory P₁ := SSet.quasicategory_of_innerFibration fst₁
    have : SSet.Quasicategory P₂ := SSet.quasicategory_of_innerFibration fst₂
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb₂.lift fst₁ (snd₁ ≫ h) (by rw [Category.assoc, hhp, hpb₁.w])) :
        (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₂, inferInstance⟩) := by
  have : SSet.InnerFibration p₁ := hp₁.innerFibration
  have : SSet.InnerFibration p₂ := hp₂.innerFibration
  have : SSet.InnerFibration fst₁ := (qcatIsofibration_of_isPullback hpb₁ hp₁).innerFibration
  have : SSet.InnerFibration fst₂ := (qcatIsofibration_of_isPullback hpb₂ hp₂).innerFibration
  have : SSet.Quasicategory P₁ := SSet.quasicategory_of_innerFibration fst₁
  have : SSet.Quasicategory P₂ := SSet.quasicategory_of_innerFibration fst₂
  let fP : P₁ ⟶ P₂ := hpb₂.lift fst₁ (snd₁ ≫ h) (by rw [Category.assoc, hhp, hpb₁.w])
  have hfP_fst : fP ≫ fst₂ = fst₁ := hpb₂.lift_fst _ _ _
  have hfP_snd : fP ≫ snd₂ = snd₁ ≫ h := hpb₂.lift_snd _ _ _
  let FP : (⟨P₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P₂, inferInstance⟩ := ObjectProperty.homMk fP
  apply leftMappingSpaceRecognition FP
  · -- Essential surjectivity
    refine ⟨fun yObj ↦ ?_⟩
    let p₂_v : P₂ _⦋0⦌ := yObj.as.as
    let a : A _⦋0⦌ := fst₂.app (op ⦋0⦌) p₂_v
    let e₂ : E₂ _⦋0⦌ := snd₂.app (op ⦋0⦌) p₂_v
    let c : C _⦋0⦌ := g.app (op ⦋0⦌) a
    have he₂c : p₂.app (op ⦋0⦌) e₂ = c :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hpb₂.w (op ⦋0⦌)) p₂_v).symm
    let e_eq := hh.choose
    have he_eq : e_eq.hom = ObjectProperty.homMk h := hh.choose_spec
    let e₁ : E₁ _⦋0⦌ := e_eq.inv.hom.app (op ⦋0⦌) e₂
    let ε := internalHomEdgeOfTwoIso e_eq.counit
    have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e_eq.counit
    let eE2 : SSet.Edge (h.app (op ⦋0⦌) e₁) e₂ :=
      SSet.Edge.castEndpoints
        (by
          change h.app (op ⦋0⦌) e₁ = (e_eq.inv ≫ e_eq.hom).hom.app (op ⦋0⦌) e₂
          rw [he_eq]; rfl)
        rfl
        (internalHomEdgeApp ε e₂)
    have heE2 : EdgeIsEquivalence eE2 :=
      (internalHomEdgeApp_isEquivalence ε hε e₂).castEndpoints _ _
    obtain ⟨J_2, hJ_2_incl, hJ_2_0, hJ_2_1⟩ :=
      equivalenceIntervalExtension_of_edgeIsEquivalence eE2 heE2
    have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p₁ := hp₁.liftEquivInterval
    have hsq1 : CommSq (SSet.yonedaEquiv.symm e₁) equivalenceIntervalZeroInclusion.{u} p₁
        (J_2 ≫ p₂) := by
      constructor
      rw [← Category.assoc, hJ_2_0, ← hhp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      rfl
    let J_1 : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E₁ := hsq1.lift
    let e₁' : E₁ _⦋0⦌ := SSet.yonedaEquiv (equivalenceIntervalOneInclusion.{u} ≫ J_1)
    have he₁'_c : p₁.app (op ⦋0⦌) e₁' = c := by
      have h1 : SSet.yonedaEquiv.symm e₁' ≫ p₁ = SSet.yonedaEquiv.symm c := by
        have : SSet.yonedaEquiv.symm e₁' = equivalenceIntervalOneInclusion.{u} ≫ J_1 :=
          Equiv.symm_apply_apply _ _
        rw [this, Category.assoc, hsq1.fac_right, ← Category.assoc, hJ_2_1]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact he₂c
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h1
    have hp₁Hom_w : SSet.yonedaEquiv.symm a ≫ g = SSet.yonedaEquiv.symm e₁' ≫ p₁ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact he₁'_c.symm
    let p₁_v : P₁ _⦋0⦌ :=
      SSet.yonedaEquiv (hpb₁.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm e₁') hp₁Hom_w)
    have hp₁_fst : fst₁.app (op ⦋0⦌) p₁_v = a := by
      have h1 := congrArg SSet.yonedaEquiv
        (hpb₁.lift_fst (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm e₁') hp₁Hom_w)
      simpa only [p₁_v, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h1
    have hp₁_snd : snd₁.app (op ⦋0⦌) p₁_v = e₁' := by
      have h1 := congrArg SSet.yonedaEquiv
        (hpb₁.lift_snd (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm e₁') hp₁Hom_w)
      simpa only [p₁_v, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h1
    -- Build `γ : h(e₁') ⟶ e₂` in `E₂` lying over `id_c` by filling `Λ[2, 1]` over `(1 → 0 → 1) ≫ J_2 ≫ p₂`.
    let backEdge := CategoryTheory.nerve.edgeMk (inv equivalenceIntervalForward.{u})
    have hback : EdgeIsEquivalence backEdge :=
      edgeIsEquivalence_nerve_of_isIso (inv equivalenceIntervalForward.{u})
    let e_back_map : (Δ[1] : SSet.{u}) ⟶ E₂ := SSet.yonedaEquiv.symm backEdge.edge ≫ J_1 ≫ h
    let e_fwd_map : (Δ[1] : SSet.{u}) ⟶ E₂ := equivalenceIntervalInclusion.{u} ≫ J_2
    let F_101 : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋2⦌ :=
      ComposableArrows.mk₂ (inv equivalenceIntervalForward.{u}) equivalenceIntervalForward.{u}
    have hF_d₂ : SSet.stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm F_101 =
        SSet.yonedaEquiv.symm backEdge.edge := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
      intro i _; exact PUnit.ext _ _
    have hF_d₀ : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm F_101 =
        equivalenceIntervalInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
      apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
      intro i _; exact PUnit.ext _ _
    have hF_d₁ : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm F_101 =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ equivalenceIntervalOneInclusion.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext (by intro i; fin_cases i <;> rfl)
      intro i _; exact PUnit.ext _ _
    have hτ_compat : SSet.stdSimplex.δ 0 ≫ e_back_map = SSet.stdSimplex.δ 1 ≫ e_fwd_map := by
      have h0 : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm backEdge.edge =
          equivalenceIntervalZeroInclusion.{u} := by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
        apply ComposableArrows.ext (by intro i; fin_cases i; rfl)
        intro i _; exact PUnit.ext _ _
      have h1 : SSet.stdSimplex.δ 1 ≫ equivalenceIntervalInclusion.{u} =
          equivalenceIntervalZeroInclusion.{u} := by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp]
        apply ComposableArrows.ext (by intro i; fin_cases i; rfl)
        intro i _; exact PUnit.ext _ _
      dsimp only [e_back_map, e_fwd_map]
      rw [← Category.assoc, h0, ← Category.assoc, hsq1.fac_left, ← Category.assoc, h1, hJ_2_0]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let hornτ : (Λ[2, 1] : SSet.{u}) ⟶ E₂ :=
      SSet.horn₂₁.isPushout.desc e_back_map e_fwd_map hτ_compat
    have hsqτ : CommSq hornτ (SSet.horn 2 (1 : Fin 3)).ι p₂
        (SSet.yonedaEquiv.symm F_101 ≫ J_2 ≫ p₂) := by
      constructor
      apply SSet.horn₂₁.isPushout.hom_ext
      · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, ← Category.assoc]
        have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 2 := by
          simp [SSet.horn₂₁.ι₀₁]
        rw [hι, ← Category.assoc, hF_d₂]
        dsimp only [e_back_map]
        rw [Category.assoc, Category.assoc, hhp, hsq1.fac_right]
      · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, ← Category.assoc]
        have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 0 := by
          simp [SSet.horn₂₁.ι₁₂]
        rw [hι, ← Category.assoc, hF_d₀, Category.assoc]
    have : HasLiftingProperty (SSet.horn 2 (1 : Fin 3)).ι p₂ :=
      SSet.InnerFibration.mem _
        (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
    let τ_map : (Δ[2] : SSet.{u}) ⟶ E₂ := hsqτ.lift
    let τ_s : E₂ _⦋2⦌ := SSet.yonedaEquiv τ_map
    have hτ_d₂ : SSet.stdSimplex.δ 2 ≫ τ_map = e_back_map := by
      have h1 := congrArg (SSet.horn₂₁.ι₀₁ ≫ ·) hsqτ.fac_left
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 2 := by
        simp [SSet.horn₂₁.ι₀₁]
      rw [← Category.assoc, hι, SSet.horn₂₁.isPushout.inl_desc] at h1
      exact h1
    have hτ_d₀ : SSet.stdSimplex.δ 0 ≫ τ_map = e_fwd_map := by
      have h1 := congrArg (SSet.horn₂₁.ι₁₂ ≫ ·) hsqτ.fac_left
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ 0 := by
        simp [SSet.horn₂₁.ι₁₂]
      rw [← Category.assoc, hι, SSet.horn₂₁.isPushout.inr_desc] at h1
      exact h1
    have he_back_src : E₂.δ 1 (SSet.yonedaEquiv e_back_map) = h.app (op ⦋0⦌) e₁' := by
      rw [← yonedaEquiv_delta_comp 1 e_back_map]
      have h1 : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm backEdge.edge =
          equivalenceIntervalOneInclusion.{u} := by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
        apply ComposableArrows.ext (by intro i; fin_cases i; rfl)
        intro i _; exact PUnit.ext _ _
      dsimp only [e_back_map]
      rw [← Category.assoc, h1, ← Category.assoc, SSet.yonedaEquiv_comp]
    have he_back_tgt : E₂.δ 0 (SSet.yonedaEquiv e_back_map) = h.app (op ⦋0⦌) e₁ := by
      rw [← yonedaEquiv_delta_comp 0 e_back_map, hτ_compat, yonedaEquiv_delta_comp]
      dsimp only [e_fwd_map]
      rw [hJ_2_incl, Equiv.apply_symm_apply]
      exact eE2.src_eq
    let e_back : SSet.Edge (h.app (op ⦋0⦌) e₁') (h.app (op ⦋0⦌) e₁) :=
      SSet.Edge.mk (SSet.yonedaEquiv e_back_map) he_back_src he_back_tgt
    have he_back_equiv : EdgeIsEquivalence e_back := by
      have heq : e_back = SSet.Edge.castEndpoints
          (by
            change (J_1 ≫ h).app (op ⦋0⦌) (SSet.yonedaEquiv equivalenceIntervalOneInclusion.{u}) = _
            rw [← SSet.yonedaEquiv_comp, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl)
          (by
            change h.app (op ⦋0⦌) e₁ =
              (J_1 ≫ h).app (op ⦋0⦌) (SSet.yonedaEquiv equivalenceIntervalZeroInclusion.{u})
            rw [← SSet.yonedaEquiv_comp, ← Category.assoc, hsq1.fac_left, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply])
          (backEdge.map (J_1 ≫ h)) := by
        ext
        simp [e_back, e_back_map, SSet.yonedaEquiv_comp]
      rw [heq]
      exact (hback.map (J_1 ≫ h)).castEndpoints _ _
    let γ : SSet.Edge (h.app (op ⦋0⦌) e₁') e₂ := SSet.Edge.mk (E₂.δ 1 τ_s)
      (by
        have hd₂ : E₂.δ 2 τ_s = e_back.edge := by
          rw [← yonedaEquiv_delta_comp 2 τ_map, hτ_d₂]; rfl
        rw [← e_back.src_eq, ← hd₂]
        exact (E₂.δ_comp_δ_apply (i := 1) (j := 1) le_rfl τ_s).symm)
      (by
        have hd₀ : E₂.δ 0 τ_s = eE2.edge := by
          rw [← yonedaEquiv_delta_comp 0 τ_map, hτ_d₀]
          dsimp only [e_fwd_map]; rw [hJ_2_incl, Equiv.apply_symm_apply]
        rw [← eE2.tgt_eq, ← hd₀]
        exact E₂.δ_comp_δ_apply (i := 0) (j := 0) le_rfl τ_s)
    have hγ_equiv : EdgeIsEquivalence γ := by
      let τ_cs : SSet.Edge.CompStruct e_back eE2 γ :=
        SSet.Edge.CompStruct.mk τ_s
          (by rw [← yonedaEquiv_delta_comp 2 τ_map, hτ_d₂]; rfl)
          (by
            rw [← yonedaEquiv_delta_comp 0 τ_map, hτ_d₀]
            dsimp only [e_fwd_map]; rw [hJ_2_incl, Equiv.apply_symm_apply])
          rfl
      have hcomp := SSet.Truncated.HomotopyCategory.homMk_comp_homMk τ_cs.toTruncated
      have : IsIso (SSet.Truncated.HomotopyCategory.homMk e_back.toTruncated) := he_back_equiv
      have : IsIso (SSet.Truncated.HomotopyCategory.homMk eE2.toTruncated) := heE2
      change IsIso (SSet.Truncated.HomotopyCategory.homMk γ.toTruncated)
      rw [← hcomp]
      infer_instance
    have hγp : SSet.yonedaEquiv.symm γ.edge ≫ p₂ =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c := by
      have hγ_map : SSet.yonedaEquiv.symm γ.edge = SSet.stdSimplex.δ 1 ≫ τ_map := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp]; rfl
      rw [hγ_map, Category.assoc, hsqτ.fac_right, ← Category.assoc, hF_d₁, Category.assoc,
        ← Category.assoc equivalenceIntervalOneInclusion.{u}, hJ_2_1]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he₂c
    have hhe₁'c : p₂.app (op ⦋0⦌) (h.app (op ⦋0⦌) e₁') = c := by
      change (h ≫ p₂).app (op ⦋0⦌) e₁' = c
      rw [hhp]; exact he₁'_c
    -- Apply `hasLeftInverse_over_id` twice to get a post-inverse chain for `(id_a, γ)` in `P₂`.
    obtain ⟨δ, σ, hδ_equiv, hδp, hσp⟩ := hasLeftInverse_over_id γ hγ_equiv hhe₁'c he₂c hγp
    obtain ⟨γ', σ', _, hγ'p, hσ'p⟩ := hasLeftInverse_over_id δ hδ_equiv he₂c hhe₁'c hδp
    have hfp₁_fst : fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) p₁_v) = a :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfP_fst (op ⦋0⦌)) p₁_v).trans hp₁_fst
    have hfp₁_snd : snd₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) p₁_v) = h.app (op ⦋0⦌) e₁' := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfP_snd (op ⦋0⦌)) p₁_v
      exact h1.trans (congrArg (h.app (op ⦋0⦌)) hp₁_snd)
    let const1a : (Δ[1] : SSet.{u}) ⟶ A :=
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a
    let const2a : (Δ[2] : SSet.{u}) ⟶ A :=
      SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm a
    have hc1a : const1a ≫ g = SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm c := by
      dsimp only [const1a]; rw [Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hc2a : const2a ≫ g = SSet.stdSimplex.isTerminalObj₀.from Δ[2] ≫ SSet.yonedaEquiv.symm c := by
      dsimp only [const2a]; rw [Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let eP_map : (Δ[1] : SSet.{u}) ⟶ P₂ :=
      hpb₂.lift const1a (SSet.yonedaEquiv.symm γ.edge) (hc1a.trans hγp.symm)
    let dP_map : (Δ[1] : SSet.{u}) ⟶ P₂ :=
      hpb₂.lift const1a (SSet.yonedaEquiv.symm δ.edge) (hc1a.trans hδp.symm)
    let eP'_map : (Δ[1] : SSet.{u}) ⟶ P₂ :=
      hpb₂.lift const1a (SSet.yonedaEquiv.symm γ'.edge) (hc1a.trans hγ'p.symm)
    let σP_map : (Δ[2] : SSet.{u}) ⟶ P₂ :=
      hpb₂.lift const2a (SSet.yonedaEquiv.symm σ.simplex) (hc2a.trans hσp.symm)
    let σP'_map : (Δ[2] : SSet.{u}) ⟶ P₂ :=
      hpb₂.lift const2a (SSet.yonedaEquiv.symm σ'.simplex) (hc2a.trans hσ'p.symm)
    have lift_vertex_eq : ∀ (v w : P₂ _⦋0⦌),
        fst₂.app (op ⦋0⦌) v = fst₂.app (op ⦋0⦌) w →
        snd₂.app (op ⦋0⦌) v = snd₂.app (op ⦋0⦌) w → v = w := by
      intro v w hf hs
      have hmap : SSet.yonedaEquiv.symm v = SSet.yonedaEquiv.symm w := by
        apply hpb₂.hom_ext
        · apply SSet.yonedaEquiv.injective
          simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hf
        · apply SSet.yonedaEquiv.injective
          simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hs
      exact SSet.yonedaEquiv.symm.injective hmap
    have lift_edge_fst : ∀ (m : (Δ[1] : SSet.{u}) ⟶ P₂) (i : Fin 2),
        m ≫ fst₂ = const1a → fst₂.app (op ⦋0⦌) (P₂.δ i (SSet.yonedaEquiv m)) = a := by
      intro m i hm
      rw [SSet.δ_naturality_apply fst₂ i, ← SSet.yonedaEquiv_comp, hm,
        ← yonedaEquiv_delta_comp i const1a, constSimplex_comp_delta]
      have hterm : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 Δ[0] :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hterm, Category.id_comp, Equiv.apply_symm_apply]
    have lift_edge_snd : ∀ (m : (Δ[1] : SSet.{u}) ⟶ P₂) (e : E₂ _⦋1⦌) (i : Fin 2),
        m ≫ snd₂ = SSet.yonedaEquiv.symm e →
        snd₂.app (op ⦋0⦌) (P₂.δ i (SSet.yonedaEquiv m)) = E₂.δ i e := by
      intro m e i hm
      rw [SSet.δ_naturality_apply snd₂ i, ← SSet.yonedaEquiv_comp, hm, Equiv.apply_symm_apply]
    let eP : SSet.Edge (fP.app (op ⦋0⦌) p₁_v) p₂_v := SSet.Edge.mk (SSet.yonedaEquiv eP_map)
      (lift_vertex_eq _ _
        ((lift_edge_fst eP_map 1 (hpb₂.lift_fst _ _ _)).trans hfp₁_fst.symm)
        ((lift_edge_snd eP_map γ.edge 1 (hpb₂.lift_snd _ _ _)).trans (γ.src_eq.trans hfp₁_snd.symm)))
      (lift_vertex_eq _ _
        (lift_edge_fst eP_map 0 (hpb₂.lift_fst _ _ _))
        ((lift_edge_snd eP_map γ.edge 0 (hpb₂.lift_snd _ _ _)).trans γ.tgt_eq))
    let dP : SSet.Edge p₂_v (fP.app (op ⦋0⦌) p₁_v) := SSet.Edge.mk (SSet.yonedaEquiv dP_map)
      (lift_vertex_eq _ _
        (lift_edge_fst dP_map 1 (hpb₂.lift_fst _ _ _))
        ((lift_edge_snd dP_map δ.edge 1 (hpb₂.lift_snd _ _ _)).trans δ.src_eq))
      (lift_vertex_eq _ _
        ((lift_edge_fst dP_map 0 (hpb₂.lift_fst _ _ _)).trans hfp₁_fst.symm)
        ((lift_edge_snd dP_map δ.edge 0 (hpb₂.lift_snd _ _ _)).trans (δ.tgt_eq.trans hfp₁_snd.symm)))
    let eP' : SSet.Edge (fP.app (op ⦋0⦌) p₁_v) p₂_v := SSet.Edge.mk (SSet.yonedaEquiv eP'_map)
      (lift_vertex_eq _ _
        ((lift_edge_fst eP'_map 1 (hpb₂.lift_fst _ _ _)).trans hfp₁_fst.symm)
        ((lift_edge_snd eP'_map γ'.edge 1 (hpb₂.lift_snd _ _ _)).trans (γ'.src_eq.trans hfp₁_snd.symm)))
      (lift_vertex_eq _ _
        (lift_edge_fst eP'_map 0 (hpb₂.lift_fst _ _ _))
        ((lift_edge_snd eP'_map γ'.edge 0 (hpb₂.lift_snd _ _ _)).trans γ'.tgt_eq))
    let σP : SSet.Edge.CompStruct eP dP (SSet.Edge.id (fP.app (op ⦋0⦌) p₁_v)) :=
      SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σP_map)
        (by
          rw [← yonedaEquiv_delta_comp 2 σP_map]
          congr 1; apply hpb₂.hom_ext
          · rw [Category.assoc, hpb₂.lift_fst, hpb₂.lift_fst, constSimplex_comp_delta]
          · rw [Category.assoc, hpb₂.lift_snd, hpb₂.lift_snd]
            apply SSet.yonedaEquiv.injective
            rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₂])
        (by
          rw [← yonedaEquiv_delta_comp 0 σP_map]
          congr 1; apply hpb₂.hom_ext
          · rw [Category.assoc, hpb₂.lift_fst, hpb₂.lift_fst, constSimplex_comp_delta]
          · rw [Category.assoc, hpb₂.lift_snd, hpb₂.lift_snd]
            apply SSet.yonedaEquiv.injective
            rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₀])
        (by
          rw [← yonedaEquiv_delta_comp 1 σP_map]
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply, edge_id_yonedaEquiv]
          apply hpb₂.hom_ext
          · rw [Category.assoc, hpb₂.lift_fst, constSimplex_comp_delta, Category.assoc]
            congr 1; apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hfp₁_fst]
          · rw [Category.assoc, hpb₂.lift_snd, Category.assoc]
            have h1 : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ.simplex =
                SSet.yonedaEquiv.symm (SSet.Edge.id (h.app (op ⦋0⦌) e₁')).edge := by
              apply SSet.yonedaEquiv.injective
              rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₁]
            rw [h1, edge_id_yonedaEquiv]
            congr 1; apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hfp₁_snd])
    let σP' : SSet.Edge.CompStruct dP eP' (SSet.Edge.id p₂_v) :=
      SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σP'_map)
        (by
          rw [← yonedaEquiv_delta_comp 2 σP'_map]
          congr 1; apply hpb₂.hom_ext
          · rw [Category.assoc, hpb₂.lift_fst, hpb₂.lift_fst, constSimplex_comp_delta]
          · rw [Category.assoc, hpb₂.lift_snd, hpb₂.lift_snd]
            apply SSet.yonedaEquiv.injective
            rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ'.d₂])
        (by
          rw [← yonedaEquiv_delta_comp 0 σP'_map]
          congr 1; apply hpb₂.hom_ext
          · rw [Category.assoc, hpb₂.lift_fst, hpb₂.lift_fst, constSimplex_comp_delta]
          · rw [Category.assoc, hpb₂.lift_snd, hpb₂.lift_snd]
            apply SSet.yonedaEquiv.injective
            rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ'.d₀])
        (by
          rw [← yonedaEquiv_delta_comp 1 σP'_map]
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply, edge_id_yonedaEquiv]
          apply hpb₂.hom_ext
          · rw [Category.assoc, hpb₂.lift_fst, constSimplex_comp_delta, Category.assoc]
            congr 1; apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          · rw [Category.assoc, hpb₂.lift_snd, Category.assoc]
            have h1 : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ'.simplex =
                SSet.yonedaEquiv.symm (SSet.Edge.id e₂).edge := by
              apply SSet.yonedaEquiv.injective
              rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ'.d₁]
            rw [h1, edge_id_yonedaEquiv]
            congr 1; apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    have heP_iso : IsIso (edgeHomotopyClass eP) :=
      isIso_of_postinverse_chain (edgeHomotopyClass eP) (edgeHomotopyClass dP)
        (edgeHomotopyClass eP')
        ((SSet.Truncated.HomotopyCategory.homMk_comp_homMk σP.toTruncated).trans
          (SSet.Truncated.HomotopyCategory.homMk_id _))
        ((SSet.Truncated.HomotopyCategory.homMk_comp_homMk σP'.toTruncated).trans
          (SSet.Truncated.HomotopyCategory.homMk_id _))
    exact ⟨homotopyObject p₁_v, ⟨asIso (edgeHomotopyClass eP)⟩⟩
  · -- Local mapping space equivalence
    intro x y
    have hpb₁_xy := leftMappingSpace_isPullback hpb₁ x y
    have hpb₂_xy := leftMappingSpace_isPullback hpb₂ (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y)
    have hfx : fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = fst₁.app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_fst (op ⦋0⦌)) x
    have hfy : fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = fst₁.app (op ⦋0⦌) y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_fst (op ⦋0⦌)) y
    have hsx : snd₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_snd (op ⦋0⦌)) x
    have hsy : snd₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfP_snd (op ⦋0⦌)) y
    have hcx₁ : p₁.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) x) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hpb₁.w (op ⦋0⦌)) x).symm
    have hcy₁ : p₁.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y) = g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) y) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hpb₁.w (op ⦋0⦌)) y).symm
    have hcx₂ : p₂.app (op ⦋0⦌) (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x)) =
        g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) x) := by
      change (h ≫ p₂).app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x) = _; rw [hhp]; exact hcx₁
    have hcy₂ : p₂.app (op ⦋0⦌) (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y)) =
        g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) y) := by
      change (h ≫ p₂).app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y) = _; rw [hhp]; exact hcy₁
    let eA : leftMappingSpace A (fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x))
        (fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y)) ≅
        leftMappingSpace A (fst₁.app (op ⦋0⦌) x) (fst₁.app (op ⦋0⦌) y) :=
      eqToIso (congrArg₂ (leftMappingSpace A) hfx hfy)
    let eE2 : leftMappingSpace E₂ (snd₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x))
        (snd₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y)) ≅
        leftMappingSpace E₂ (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x))
          (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y)) :=
      eqToIso (congrArg₂ (leftMappingSpace E₂) hsx hsy)
    let eC : leftMappingSpace C (g.app (op ⦋0⦌) (fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x)))
        (g.app (op ⦋0⦌) (fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y))) ≅
        leftMappingSpace C (g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) x))
          (g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) y)) :=
      eqToIso (congrArg₂ (leftMappingSpace C) (congrArg (g.app (op ⦋0⦌)) hfx)
        (congrArg (g.app (op ⦋0⦌)) hfy))
    let p₁_map : leftMappingSpace E₁ (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y) ⟶
        leftMappingSpace C (g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) x))
          (g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) y)) :=
      leftMappingSpaceMap p₁ (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y) ≫
        eqToHom (congrArg₂ (leftMappingSpace C) hcx₁ hcy₁)
    let p₂_map : leftMappingSpace E₂ (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x))
        (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y)) ⟶
        leftMappingSpace C (g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) x))
          (g.app (op ⦋0⦌) (fst₁.app (op ⦋0⦌) y)) :=
      leftMappingSpaceMap p₂ (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x))
        (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y)) ≫
        eqToHom (congrArg₂ (leftMappingSpace C) hcx₂ hcy₂)
    have : LeftFibration p₁_map := leftMappingSpaceMap_comp_eqToHom_leftFibration p₁ _ _ hcx₁ hcy₁
    have : LeftFibration p₂_map := leftMappingSpaceMap_comp_eqToHom_leftFibration p₂ _ _ hcx₂ hcy₂
    have hpb₂_tr : IsPullback
        (leftMappingSpaceMap fst₂ (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y) ≫ eA.hom)
        (leftMappingSpaceMap snd₂ (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y) ≫ eE2.hom)
        (leftMappingSpaceMap g (fst₁.app (op ⦋0⦌) x) (fst₁.app (op ⦋0⦌) y)) p₂_map := by
      refine IsPullback.of_iso hpb₂_xy (Iso.refl _) eA eE2 eC
        (Category.id_comp _).symm (Category.id_comp _).symm ?_ ?_
      · dsimp only [eA, eC]
        generalize_proofs p1 p2
        revert p1 p2
        generalize fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = u₁ at hfx ⊢
        generalize fst₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = u₂ at hfy ⊢
        subst hfx; subst hfy
        intro p1 p2
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
      · dsimp only [eE2, eC, p₂_map]
        generalize_proofs p1 p2 p3 p4
        revert p1 p2 p3 p4
        generalize snd₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) x) = v₁ at hsx ⊢
        generalize snd₂.app (op ⦋0⦌) (fP.app (op ⦋0⦌) y) = v₂ at hsy ⊢
        subst hsx; subst hsy
        intro p1 p2 p3 p4
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc, eqToIso.hom,
          eqToHom_trans]
    have hh_p : leftMappingSpaceMap h (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y) ≫ p₂_map =
        p₁_map := by
      dsimp only [p₁_map, p₂_map]
      rw [← Category.assoc, leftMappingSpaceMap_comp', leftMappingSpaceMap_eq_of_eq hhp,
        Category.assoc, eqToHom_trans]
    have hh_lm : IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (leftMappingSpaceMap h (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y)) :
          (⟨leftMappingSpace E₁ (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y), inferInstance⟩ :
            SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace E₂ (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) x))
            (h.app (op ⦋0⦌) (snd₁.app (op ⦋0⦌) y)), inferInstance⟩) :=
      leftMappingSpaceQCatMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence
        (ObjectProperty.homMk h : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)
        hh (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y)
    have hres := isBicategoricalEquivalence_pullback_right_of_leftFibration
      hpb₁_xy hpb₂_tr
      (leftMappingSpaceMap h (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y))
      hh_p hh_lm
    have hlift_eq :
        hpb₂_tr.lift
          (leftMappingSpaceMap fst₁ x y)
          (leftMappingSpaceMap snd₁ x y ≫
            leftMappingSpaceMap h (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y))
          (by rw [Category.assoc, hh_p, hpb₁_xy.w]) =
        leftMappingSpaceMap fP x y := by
      apply hpb₂_tr.hom_ext
      · rw [hpb₂_tr.lift_fst, ← Category.assoc, leftMappingSpaceMap_comp',
          leftMappingSpaceMap_eq_of_eq hfP_fst, Category.assoc]
        dsimp only [eA]
        simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · rw [hpb₂_tr.lift_snd, ← Category.assoc, leftMappingSpaceMap_comp', leftMappingSpaceMap_comp',
          leftMappingSpaceMap_eq_of_eq hfP_snd, Category.assoc]
        dsimp only [eE2]
        simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hFP_eq :
        (ObjectProperty.homMk
          (hpb₂_tr.lift
            (leftMappingSpaceMap fst₁ x y)
            (leftMappingSpaceMap snd₁ x y ≫
              leftMappingSpaceMap h (snd₁.app (op ⦋0⦌) x) (snd₁.app (op ⦋0⦌) y))
            (by rw [Category.assoc, hh_p, hpb₁_xy.w])) :
          (⟨leftMappingSpace P₁ x y, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨leftMappingSpace P₂ (fP.app (op ⦋0⦌) x) (fP.app (op ⦋0⦌) y), inferInstance⟩) =
        leftMappingSpaceQCatMap FP x y := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hlift_eq
    exact Eq.mp (congrArg IsBicategoricalEquivalence hFP_eq) hres

/-- Full pullback cogluing for `QCatIsofibration`s: a morphism of cospans `(fA, fB, fC)`
whose three components are bicategorical equivalences, with `q` and `q'` isofibrations,
induces a bicategorical equivalence between the pullbacks `A ×_C B ⟶ A' ×_{C'} B'`. -/
theorem isBicategoricalEquivalence_pullback_of_isofibrations
    {P P' A A' B B' C C' : SSet.{u}}
    [SSet.Quasicategory A] [SSet.Quasicategory A']
    [SSet.Quasicategory B] [SSet.Quasicategory B']
    [SSet.Quasicategory C] [SSet.Quasicategory C']
    {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {q : B ⟶ C}
    {fst' : P' ⟶ A'} {snd' : P' ⟶ B'} {g' : A' ⟶ C'} {q' : B' ⟶ C'}
    (hpb : IsPullback fst snd g q) (hpb' : IsPullback fst' snd' g' q')
    (hq : QCatIsofibration q) (hq' : QCatIsofibration q')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (hAg : fA ≫ g' = g ≫ fC) (hBq : fB ≫ q' = q ≫ fC)
    (hfA : IsBicategoricalEquivalence
      (ObjectProperty.homMk fA : (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨A', inferInstance⟩))
    (hfB : IsBicategoricalEquivalence
      (ObjectProperty.homMk fB : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩))
    (hfC : IsBicategoricalEquivalence
      (ObjectProperty.homMk fC : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨C', inferInstance⟩)) :
    have : SSet.InnerFibration fst := (qcatIsofibration_of_isPullback hpb hq).innerFibration
    have : SSet.InnerFibration fst' := (qcatIsofibration_of_isPullback hpb' hq').innerFibration
    have : SSet.Quasicategory P := SSet.quasicategory_of_innerFibration fst
    have : SSet.Quasicategory P' := SSet.quasicategory_of_innerFibration fst'
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) (snd ≫ fB)
          (by rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, hpb.w, Category.assoc])) :
        (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩) := by
  have : SSet.InnerFibration fst := (qcatIsofibration_of_isPullback hpb hq).innerFibration
  have : SSet.InnerFibration fst' := (qcatIsofibration_of_isPullback hpb' hq').innerFibration
  have : SSet.Quasicategory P := SSet.quasicategory_of_innerFibration fst
  have : SSet.Quasicategory P' := SSet.quasicategory_of_innerFibration fst'
  -- Pull back `q' : B' ⟶ C'` along `fC : C ⟶ C'` to obtain `E = C ×_{C'} B'`.
  let E := pullback fC q'
  have hpbE : IsPullback (pullback.fst fC q') (pullback.snd fC q') fC q' :=
    IsPullback.of_hasPullback fC q'
  have hqE : QCatIsofibration (pullback.fst fC q') := qcatIsofibration_of_isPullback hpbE hq'
  have : SSet.InnerFibration (pullback.fst fC q') := hqE.innerFibration
  have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration (pullback.fst fC q')
  have hpbIdB' : IsPullback q' (𝟙 B') (𝟙 C') q' :=
    IsPullback.of_vert_isIso (CommSq.mk (by simp))
  have hsndE_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (pullback.snd fC q') :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩) := by
    have h1 := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpbE hpbIdB' hq' fC (Category.comp_id fC) hfC
    have hlift : hpbIdB'.lift (pullback.fst fC q' ≫ fC) (pullback.snd fC q')
        (by rw [Category.assoc, Category.comp_id, hpbE.w]) = pullback.snd fC q' := by
      apply hpbIdB'.hom_ext
      · rw [hpbIdB'.lift_fst, hpbE.w]
      · rw [hpbIdB'.lift_snd, Category.comp_id]
    have hEq : (ObjectProperty.homMk
        (hpbIdB'.lift (pullback.fst fC q' ≫ fC) (pullback.snd fC q')
          (by rw [Category.assoc, Category.comp_id, hpbE.w])) :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩) =
      ObjectProperty.homMk (pullback.snd fC q') := by
      apply ObjectProperty.hom_ext SSet.Quasicategory; exact hlift
    exact Eq.mp (congrArg IsBicategoricalEquivalence hEq) h1
  -- Factor `fB : B ⟶ B'` through `h : B ⟶ E` over `C`; by 2-of-3, `h` is an equivalence.
  let hBE : B ⟶ E := pullback.lift q fB hBq.symm
  have hhBE_fst : hBE ≫ pullback.fst fC q' = q := pullback.lift_fst _ _ _
  have hhBE_snd : hBE ≫ pullback.snd fC q' = fB := pullback.lift_snd _ _ _
  have hhBE_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk hBE : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) := by
    apply IsBicategoricalEquivalence.of_comp_right
      (g := (ObjectProperty.homMk (pullback.snd fC q') :
        (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩))
    · exact hsndE_eq
    · have hcomp : ((ObjectProperty.homMk hBE :
          (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) ≫
        (ObjectProperty.homMk (pullback.snd fC q') :
          (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨B', inferInstance⟩)) =
        ObjectProperty.homMk fB := by
        apply ObjectProperty.hom_ext SSet.Quasicategory; exact hhBE_snd
      exact Eq.mp (congrArg IsBicategoricalEquivalence hcomp.symm) hfB
  -- Form the intermediate pullback `Q = A ×_C E ≅ A ×_{C'} B'`.
  let Q := pullback g (pullback.fst fC q')
  have hpbQ : IsPullback (pullback.fst g (pullback.fst fC q'))
      (pullback.snd g (pullback.fst fC q')) g (pullback.fst fC q') :=
    IsPullback.of_hasPullback g (pullback.fst fC q')
  have hqQ : QCatIsofibration (pullback.fst g (pullback.fst fC q')) :=
    qcatIsofibration_of_isPullback hpbQ hqE
  have : SSet.InnerFibration (pullback.fst g (pullback.fst fC q')) := hqQ.innerFibration
  have : SSet.Quasicategory Q :=
    SSet.quasicategory_of_innerFibration (pullback.fst g (pullback.fst fC q'))
  have hpbQ_outer : IsPullback (pullback.fst g (pullback.fst fC q'))
      (pullback.snd g (pullback.fst fC q') ≫ pullback.snd fC q') (g ≫ fC) q' :=
    hpbQ.paste_vert hpbE
  -- Step 1: `P ⟶ Q` is an equivalence by right-pullback along `hBE`.
  have hStep1 := isBicategoricalEquivalence_pullback_right_of_isofibration
    hpb hpbQ hq hqE hBE hhBE_fst hhBE_eq
  -- Step 2: `Q ⟶ P'` is an equivalence by left-pullback along `fA`.
  have hStep2 := isBicategoricalEquivalence_pullback_left_of_isofibration
    hpbQ_outer hpb' hq' fA hAg hfA
  -- Compose Step 1 and Step 2.
  have hComp := IsBicategoricalEquivalence.comp hStep1 hStep2
  have hEq :
      ((ObjectProperty.homMk
          (hpbQ.lift fst (snd ≫ hBE) (by rw [Category.assoc, hhBE_fst, hpb.w])) :
          (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Q, inferInstance⟩) ≫
        (ObjectProperty.homMk
          (hpb'.lift (pullback.fst g (pullback.fst fC q') ≫ fA)
            (pullback.snd g (pullback.fst fC q') ≫ pullback.snd fC q')
            (by rw [Category.assoc, hAg, hpbQ_outer.w])) :
          (⟨Q, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P', inferInstance⟩)) =
      ObjectProperty.homMk
        (hpb'.lift (fst ≫ fA) (snd ≫ fB)
          (by rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, hpb.w, Category.assoc])) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply hpb'.hom_ext
    · change (hpbQ.lift fst (snd ≫ hBE) _ ≫
        hpb'.lift (pullback.fst g (pullback.fst fC q') ≫ fA)
          (pullback.snd g (pullback.fst fC q') ≫ pullback.snd fC q') _) ≫ fst' =
        hpb'.lift (fst ≫ fA) (snd ≫ fB) _ ≫ fst'
      rw [Category.assoc, hpb'.lift_fst, ← Category.assoc, hpbQ.lift_fst, hpb'.lift_fst]
    · change (hpbQ.lift fst (snd ≫ hBE) _ ≫
        hpb'.lift (pullback.fst g (pullback.fst fC q') ≫ fA)
          (pullback.snd g (pullback.fst fC q') ≫ pullback.snd fC q') _) ≫ snd' =
        hpb'.lift (fst ≫ fA) (snd ≫ fB) _ ≫ snd'
      rw [Category.assoc, hpb'.lift_snd, ← Category.assoc, hpbQ.lift_snd, Category.assoc,
        hhBE_snd, hpb'.lift_snd]
  exact Eq.mp (congrArg IsBicategoricalEquivalence hEq) hComp

end QCatIsofibrationSection

/-!
## Section 2: Comma/Cocomma Adjunction Equivalence
-/

section CommaCocommaAdjunctionSection

attribute [local instance] SSet.QCat.bicategory

local instance (X Y : SSet.QCat.{u}) : Category (X ⟶ Y) :=
  SSet.QCat.bicategory.homCategory X Y

/-- **Comma/Cocomma Adjunction Equivalence in `SSet.QCat`**:
Given functors `L : A ⟶ B` and `R : B ⟶ A`, a bicategorical equivalence
`e : qcatComma L ≌ qcatCocomma R` commuting (up to 2-isomorphism) with the two projections
to `A` and `B` yields a bicategorical adjunction `L ⊣ R`. -/
noncomputable def qcatAdjunction_commaCocommaEquiv
    {A B : SSet.QCat.{u}} (L : A ⟶ B) (R : B ⟶ A)
    (e : Bicategory.Equivalence (qcatComma L) (qcatCocomma R))
    (hFst : e.hom ≫ qcatCocommaFst R ≅ qcatCommaFst L)
    (hSnd : e.hom ≫ qcatCocommaSnd R ≅ qcatCommaSnd L) :
    Bicategory.Adjunction L R := by
  have hSecL := qcatComma_section_adj_fst L
  have hEq := bicategoricalEquivalenceAdjunction e
  have hSecR := qcatCocomma_snd_adj_section R
  have hComp := (hSecL.comp hEq).comp hSecR
  have hLeftIso : (qcatCommaSection L ≫ e.hom) ≫ qcatCocommaSnd R ≅ L :=
    (Bicategory.associator (qcatCommaSection L) e.hom (qcatCocommaSnd R)) ≪≫
      (Bicategory.whiskerLeftIso (qcatCommaSection L) hSnd) ≪≫
      eqToIso (qcatCommaSection_comp_snd L)
  have hInvFst : e.inv ≫ qcatCommaFst L ≅ qcatCocommaFst R :=
    (Bicategory.whiskerLeftIso e.inv hFst.symm) ≪≫
      (Bicategory.associator e.inv e.hom (qcatCocommaFst R)).symm ≪≫
      (Bicategory.whiskerRightIso e.counit (qcatCocommaFst R)) ≪≫
      Bicategory.leftUnitor (qcatCocommaFst R)
  have hRightIso : qcatCocommaSection R ≫ (e.inv ≫ qcatCommaFst L) ≅ R :=
    (Bicategory.whiskerLeftIso (qcatCocommaSection R) hInvFst) ≪≫
      eqToIso (qcatCocommaSection_comp_fst R)
  exact (hComp.ofIsoLeft hLeftIso.symm).ofIsoRight hRightIso.symm

/-- If `qcatComma L` is bicategorically equivalent to `qcatCocomma R` over `A` and `B`,
then `L` is a left adjoint (`Bicategory.IsLeftAdjoint L`). -/
theorem isLeftAdjoint_of_commaCocommaEquiv
    {A B : SSet.QCat.{u}} (L : A ⟶ B) (R : B ⟶ A)
    (f : qcatComma L ⟶ qcatCocomma R)
    (hf : IsBicategoricalEquivalence f)
    (hFst : f ≫ qcatCocommaFst R ≅ qcatCommaFst L)
    (hSnd : f ≫ qcatCocommaSnd R ≅ qcatCommaSnd L) :
    Bicategory.IsLeftAdjoint L := by
  obtain ⟨e, he⟩ := hf
  refine Bicategory.IsLeftAdjoint.mk
    (qcatAdjunction_commaCocommaEquiv L R e
      (eqToIso (congrArg (· ≫ qcatCocommaFst R) he) ≪≫ hFst)
      (eqToIso (congrArg (· ≫ qcatCocommaSnd R) he) ≪≫ hSnd))

/-- If `qcatComma L` is bicategorically equivalent to `qcatCocomma R` over `A` and `B`,
then `R` is a right adjoint (`Bicategory.IsRightAdjoint R`). -/
theorem isRightAdjoint_of_cocommaCommaEquiv
    {A B : SSet.QCat.{u}} (L : A ⟶ B) (R : B ⟶ A)
    (f : qcatComma L ⟶ qcatCocomma R)
    (hf : IsBicategoricalEquivalence f)
    (hFst : f ≫ qcatCocommaFst R ≅ qcatCommaFst L)
    (hSnd : f ≫ qcatCocommaSnd R ≅ qcatCommaSnd L) :
    Bicategory.IsRightAdjoint R := by
  obtain ⟨e, he⟩ := hf
  refine Bicategory.IsRightAdjoint.mk
    (qcatAdjunction_commaCocommaEquiv L R e
      (eqToIso (congrArg (· ≫ qcatCocommaFst R) he) ≪≫ hFst)
      (eqToIso (congrArg (· ≫ qcatCocommaSnd R) he) ≪≫ hSnd))

end CommaCocommaAdjunctionSection

end LeanLCAExactChallenge.Infinity
