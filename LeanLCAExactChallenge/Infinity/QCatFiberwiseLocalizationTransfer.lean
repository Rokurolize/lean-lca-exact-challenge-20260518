/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatFiberwisePStarProdEquiv
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLocalization

/-!
# Fiberwise-to-Total Localization Transfer for `pStarProd` and Arrow Base Change

This module connects the fiberwise bicategorical equivalence theorems for `pStarProdPrecomp`
(`QCatFiberwisePStarProdEquiv`) with the sections-to-localization bridge
(`MetrizableDGVerticalFiberClosure`) and discharges the vertical localization hypotheses for
source-vertical (`v = δ 1`) and target-vertical (`v = δ 0`) arrow base change:

1. **Section 1 (`IsofibrationIhomAndPStarProdBridge`)**:
   - Proves `qcatIsofibration_ihom_map`: postcomposition `(ihom B).map q` preserves
     `QCatIsofibration` between quasicategories for every simplicial set `B`.
   - Identifies `pStarProdMarked` / `pStarProdPrecomp` with `vfMarkedPStarProd` /
     `vfPStarProdPrecomp`, proves the coCartesian dual
     `pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_coCartesian`, and packages
     both `mappingLocalization_of_fiberwise_pStarProdMarked_cartesian` and
     `mappingLocalization_of_fiberwise_pStarProdMarked_coCartesian`.

2. **Section 2 (`ArrowVertexBaseChangeFiberIdentifications`)**:
   - Identifies `vfStrictVerticalEdgeMarking (internalHomPrecomp (δ 1) A) (pointwiseEdgeMarking Δ[1] W)`
     with `verticalSourceEdgeMarking A W` and dually for `δ 0` with `verticalTargetEdgeMarking A W`.
   - Constructs canonical fiber isomorphisms identifying the fibers of
     `arrowVertexBaseChangeFirstMap (δ 1) ell` with `edgeSourceFiberMap ell.hom x` and the fibers
     of `arrowVertexBaseChangeFirstMap (δ 0) ell` with `edgeTargetFiberMap ell.hom x`, compatible
     with the pulled-back edge markings.

3. **Section 3 (`ArrowVerticalLocalizationDischarge`)**:
   - Discharges `MappingQuasicategoryLocalizationProperty (verticalSourceEdgeMarking A.obj W)
     (arrowVertexBaseChangeFirstMap (δ 1) ell)` from fiberwise under-slice localization
     (`edgeSourceFiberMap`), and dually for `verticalTargetEdgeMarking` from fiberwise over-slice
     localization (`edgeTargetFiberMap`).
   - Specializes to `directDGCoherentNerveToLocalizedQCatMap` and wires directly into
     `directDG_mappingLocalization_arrow_of_pStarProdMarked_and_simplex_horn`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

/-! ## Section 1: `QCatIsofibration` under `ihom B` and Fiberwise-to-Total Localization -/

section IsofibrationIhomAndPStarProdBridge

private def qcatIsoOfSSetIso {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (e : X ≅ Y) :
    (⟨X, inferInstance⟩ : SSet.QCat.{u}) ≅ ⟨Y, inferInstance⟩ where
  hom := ObjectProperty.homMk e.hom
  inv := ObjectProperty.homMk e.inv
  hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory e.hom_inv_id
  inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory e.inv_hom_id

private lemma isBicategoricalEquivalence_of_iso {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let (A B : SSet.QCat.{u}) : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

private def ihomDelta0Iso (Q : SSet.{u}) : (ihom (Δ[0] : SSet.{u})).obj Q ≅ Q where
  hom := internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
  inv := constantInternalHomFamily (A := (Δ[0] : SSet.{u})) (𝟙 Q)
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    rcases p with ⟨x, g⟩
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [constantInternalHomFamily]
    rw [MonoidalClosed.uncurry_curry]
    have hx : x = ((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
        (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit := by
      apply SSet.stdSimplex.ext; intro i
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    conv_rhs => rw [hx]
    rfl
  inv_hom_id := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    change (MonoidalClosed.uncurry
        (constantInternalHomFamily (A := (Δ[0] : SSet.{u})) (𝟙 Q))).app Δ
        (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
          (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, x) = x
    rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry]
    rfl

private lemma mono_initial_to (B : SSet.{u}) : Mono (initial.to B) := by
  constructor
  intro Z f g _
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
  exact False.elim
    ((initial.to ((⊥ : SSet.Subcomplex B) : SSet.{u})).app U (f.app U z)).property

private lemma uncurry_comp_pre {A B C Q : SSet.{u}} (m : C ⟶ (ihom B).obj Q) (f : A ⟶ B) :
    MonoidalClosed.uncurry (m ≫ (MonoidalClosed.pre f).app Q) =
      (f ▷ C) ≫ MonoidalClosed.uncurry m := by
  rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalClosed.uncurry_eq ((MonoidalClosed.pre f).app Q), MonoidalClosed.uncurry_pre]
  change (A ◁ m) ≫ (f ▷ (ihom B).obj Q) ≫ (ihom.ev B).app Q =
    (f ▷ C) ≫ (B ◁ m) ≫ (ihom.ev B).app Q
  rw [← MonoidalCategory.whisker_exchange_assoc]

private def isTerminal_ihom_initial (X : SSet.{u}) :
    IsTerminal ((ihom (⊥_ SSet.{u})).obj X) := by
  refine IsTerminal.ofUniqueHom (fun Z ↦ MonoidalClosed.curry
    ((β_ (⊥_ SSet.{u}) Z).hom ≫ (MonoidalClosed.uncurry (initial.to ((ihom Z).obj X))))) ?_
  intro Z m
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  apply (cancel_epi (β_ Z (⊥_ SSet.{u})).hom).1
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  apply MonoidalClosed.curry_injective
  exact initial.hom_ext _ _

/-- Postcomposition `(ihom B).map q` preserves `QCatIsofibration` between quasicategories for every
simplicial set `B`. -/
theorem qcatIsofibration_ihom_map
    {X Y : SSet.QCat.{u}} (q : X.obj ⟶ Y.obj) (hq : QCatIsofibration q) (B : SSet.{u}) :
    QCatIsofibration ((ihom B).map q) := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.InnerFibration q := hq.innerFibration
  refine ⟨?_, ?_⟩
  · -- Inner fibration via `SSet.innerFibration_pullbackObjObjπ` on `initial.to B` and `q`.
    have : Mono (initial.to B) := mono_initial_to B
    let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (initial.to B) q
    have hπ : SSet.InnerFibration sq.π := SSet.innerFibration_pullbackObjObjπ sq
    have hIsoMap : IsIso ((MonoidalClosed.internalHom.obj (op (⊥_ SSet.{u}))).map q) := by
      have hX := isTerminal_ihom_initial X.obj
      have hY := isTerminal_ihom_initial Y.obj
      refine ⟨⟨hX.from _, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩
    have hIsoSnd : IsIso sq.snd := by
      refine ⟨⟨sq.isPullback.lift
          ((MonoidalClosed.internalHom.map (initial.to B).op).app Y.obj ≫
            inv ((MonoidalClosed.internalHom.obj (op (⊥_ SSet.{u}))).map q))
          (𝟙 _) (by simp [MonoidalClosed.internalHom]),
        ?_, ?_⟩⟩
      · apply sq.isPullback.hom_ext
        · simp only [Category.assoc, Category.id_comp, sq.isPullback.lift_fst]
          rw [← sq.isPullback.w_assoc, IsIso.hom_inv_id, Category.comp_id]
        · simp
      · simp
    have hcomp : sq.π ≫ sq.snd = (ihom B).map q := sq.π_snd
    rw [← hcomp, SSet.innerFibration_iff]
    exact SSet.innerFibrations.comp_mem sq.π sq.snd
      ((SSet.innerFibration_iff _).mp hπ)
      (SSet.innerFibrations.of_isIso sq.snd)
  · -- `J`-lifting via `qcatIsofibration_equivPathPullbackObjObj_mem_monomorphisms_rlp` on `⊥ ⟶ B`.
    let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
    let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
      equivalenceIntervalZeroInclusion.{u} q
    have hrlp := qcatIsofibration_equivPathPullbackObjObj_mem_monomorphisms_rlp q hq
    have hMonoInit : Mono (initial.to B) := mono_initial_to B
    have : HasLiftingProperty (initial.to B) sq.π :=
      hrlp (initial.to B) (monomorphisms.infer_property (initial.to B))
    constructor
    intro u v hsq
    let u' : B ⟶ (ihom (Δ[0] : SSet.{u})).obj X.obj :=
      MonoidalClosed.curry ((β_ (Δ[0] : SSet.{u}) B).hom ≫ MonoidalClosed.uncurry u)
    let v' : B ⟶ (ihom J).obj Y.obj :=
      MonoidalClosed.curry ((β_ J B).hom ≫ MonoidalClosed.uncurry v)
    have hcomm' : u' ≫ (ihom (Δ[0] : SSet.{u})).map q =
        v' ≫ (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app Y.obj := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
      rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry, BraidedCategory.braiding_naturality_left_assoc]
      have hw := congrArg MonoidalClosed.uncurry hsq.w
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left] at hw
      rw [Category.assoc, ← hw]
    let w : B ⟶ sq.pt :=
      sq.isPullback.lift u' v' (by simpa [MonoidalClosed.internalHom] using hcomm')
    have hsqInit : CommSq (initial.to ((ihom J).obj X.obj)) (initial.to B) sq.π w :=
      ⟨initial.hom_ext _ _⟩
    let l' : B ⟶ (ihom J).obj X.obj := hsqInit.lift
    let l : J ⟶ (ihom B).obj X.obj :=
      MonoidalClosed.curry ((β_ B J).hom ≫ MonoidalClosed.uncurry l')
    refine ⟨⟨{
      l := l
      fac_left := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        rw [BraidedCategory.braiding_naturality_right_assoc]
        have hl1 : l' ≫ (MonoidalClosed.pre equivalenceIntervalZeroInclusion.{u}).app X.obj = u' := by
          have h := congrArg (· ≫ sq.fst) hsqInit.fac_right
          rw [Category.assoc, sq.π_fst, sq.isPullback.lift_fst] at h
          exact h
        have hl1_u := congrArg MonoidalClosed.uncurry hl1
        rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry] at hl1_u
        calc (B ◁ equivalenceIntervalZeroInclusion.{u}) ≫ (β_ B J).hom ≫ MonoidalClosed.uncurry l'
            = (β_ B (Δ[0] : SSet.{u})).hom ≫
                (equivalenceIntervalZeroInclusion.{u} ▷ B) ≫ MonoidalClosed.uncurry l' :=
              BraidedCategory.braiding_naturality_right_assoc _ _ _
          _ = (β_ B (Δ[0] : SSet.{u})).hom ≫ (β_ (Δ[0] : SSet.{u}) B).hom ≫
                MonoidalClosed.uncurry u := by rw [hl1_u]
          _ = MonoidalClosed.uncurry u := by
              rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
      fac_right := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
        have hl2 : l' ≫ (ihom J).map q = v' := by
          have h := congrArg (· ≫ sq.snd) hsqInit.fac_right
          rw [Category.assoc, sq.π_snd, sq.isPullback.lift_snd] at h
          exact h
        have hl2_u := congrArg MonoidalClosed.uncurry hl2
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry] at hl2_u
        calc ((β_ B J).hom ≫ MonoidalClosed.uncurry l') ≫ q
            = (β_ B J).hom ≫ (MonoidalClosed.uncurry l' ≫ q) := Category.assoc _ _ _
          _ = (β_ B J).hom ≫ (β_ J B).hom ≫ MonoidalClosed.uncurry v := by rw [hl2_u]
          _ = MonoidalClosed.uncurry v := by
              rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    }⟩⟩

lemma pStarProdMarked_eq_vfMarkedPStarProd
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u}) [SSet.Quasicategory Q] :
    pStarProdMarked W p Q = vfMarkedPStarProd W p Q :=
  rfl

lemma pStarProdPrecomp_eq_vfPStarProdPrecomp
    {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) :
    pStarProdPrecomp φ hφ Q = vfPStarProdPrecomp φ hφ Q :=
  rfl

lemma pStarProdMarkedProj_eq_vfMarkedPStarProdProj
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u}) [SSet.Quasicategory Q] :
    pStarProdMarkedProj W p Q = vfMarkedPStarProdProj W p Q :=
  rfl

/-- Full subcomplexes reflect coCartesian edges along their inclusion. -/
theorem IsCoCartesianEdge.of_fullSubcomplex
    {E B : SSet.{u}} {p : E ⟶ B} {S : SSet.Subcomplex E}
    (hfull : IsFullSubcomplex S) {u : (S : SSet.{u}) _⦋1⦌}
    (hu : IsCoCartesianEdge p (S.ι.app (op ⦋1⦌) u)) :
    IsCoCartesianEdge (S.ι ≫ p) u := by
  dsimp only [IsCoCartesianEdge] at hu ⊢
  rw [Functor.map_comp]
  let SOp : SSet.Subcomplex E.op := SSet.Subcomplex.range (SSet.opFunctor.map S.ι)
  have hSOpFull : IsFullSubcomplex SOp := by
    intro U x hx
    have hx' : SSet.opObjEquiv x ∈ S.obj U := by
      apply hfull U (SSet.opObjEquiv x)
      intro i
      obtain ⟨y, hy⟩ := hx i.rev
      have hy_val : SSet.opObjEquiv ((SSet.opFunctor.map S.ι).app (op ⦋0⦌) y) =
          S.ι.app (op ⦋0⦌) (SSet.opObjEquiv y) := rfl
      have hmap : E.map (SimplexCategory.const ⦋0⦌ U.unop i).op (SSet.opObjEquiv x) =
          SSet.opObjEquiv (E.op.map (SimplexCategory.const ⦋0⦌ U.unop i.rev).op x) := by
        have hrev : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop i.rev) =
            SimplexCategory.const ⦋0⦌ U.unop i := by
          apply SimplexCategory.Hom.ext; ext j
          show ((SimplexCategory.const ⦋0⦌ U.unop i.rev).toOrderHom j.rev).rev.val = i.val
          change (i.rev).rev.val = i.val
          simp
        change E.map (SimplexCategory.const ⦋0⦌ U.unop i).op (SSet.opObjEquiv x) =
          E.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ U.unop i.rev)).op
            (SSet.opObjEquiv x)
        exact congrArg (fun f ↦ E.map f.op (SSet.opObjEquiv x)) hrev.symm
      rw [hmap, ← hy, hy_val]
      exact (SSet.opObjEquiv y).property
    refine ⟨SSet.opObjEquiv.symm ⟨SSet.opObjEquiv x, hx'⟩, ?_⟩
    apply SSet.opObjEquiv.injective
    exact Equiv.apply_symm_apply SSet.opObjEquiv x
  have hcartSOp : IsCartesianEdge (SOp.ι ≫ SSet.opFunctor.map p)
      ⟨SSet.opObjEquiv.symm (S.ι.app (op ⦋1⦌) u), ⟨SSet.opObjEquiv.symm u, rfl⟩⟩ :=
    IsCartesianEdge.of_fullSubcomplex hSOpFull hu
  let liftIso : (S : SSet.{u}).op ≅ (SOp : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift (SSet.opFunctor.map S.ι) (fun _ _ hx ↦ hx)
      inv :=
        { app := fun U ↦ TypeCat.ofHom (fun x ↦ SSet.opObjEquiv.symm
            ⟨SSet.opObjEquiv x.val, by
              rcases x.property with ⟨y, hy⟩
              have hy' : SSet.opObjEquiv x.val = (SSet.opObjEquiv y).val := by
                rw [← hy]; rfl
              rw [hy']; exact (SSet.opObjEquiv y).property⟩)
          naturality := fun U V f ↦ by
            apply ConcreteCategory.hom_ext; intro x
            apply SSet.opObjEquiv.injective
            apply Subtype.ext
            rfl }
      hom_inv_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply SSet.opObjEquiv.injective; apply Subtype.ext; rfl
      inv_hom_id := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; apply SSet.opObjEquiv.injective; rfl }
  have hlift_ι : liftIso.hom ≫ SOp.ι = SSet.opFunctor.map S.ι :=
    SSet.Subcomplex.lift_ι _ (fun _ _ hx ↦ hx)
  intro n f g hcomm hedge
  have hcommSOp : (f ≫ liftIso.hom) ≫ (SOp.ι ≫ SSet.opFunctor.map p) =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g := by
    rw [Category.assoc, ← Category.assoc liftIso.hom, hlift_ι]
    exact hcomm
  have hEdge : specialRightHornEdge (f ≫ liftIso.hom) =
      ⟨SSet.opObjEquiv.symm (S.ι.app (op ⦋1⦌) u), ⟨SSet.opObjEquiv.symm u, rfl⟩⟩ := by
    apply Subtype.ext
    unfold specialRightHornEdge at hedge ⊢
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    change (SSet.opFunctor.map S.ι).app (op ⦋1⦌)
      (SSet.yonedaEquiv (specialRightHornTrailingEdge n ≫ f)) = _
    rw [hedge]; rfl
  obtain ⟨lSOp, hl_left, hl_right⟩ := hcartSOp n (f ≫ liftIso.hom) g hcommSOp hEdge
  refine ⟨lSOp ≫ liftIso.inv, ?_, ?_⟩
  · rw [← Category.assoc, hl_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, ← Category.assoc liftIso.inv,
      show liftIso.inv ≫ SSet.opFunctor.map S.ι = SOp.ι by
        rw [← hlift_ι, Iso.inv_hom_id_assoc]]
    exact hl_right

/-- CoCartesian dual of `pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_cartesian`:
fiberwise-to-total bicategorical equivalence for `pStarProdPrecompToMarked W φ hφ Q.obj` over a
quasicategory `B` when `pStarProdProj p₂ Q.obj` admits coCartesian lifts preserved by
`pStarProdPrecomp φ hφ Q.obj`. -/
theorem pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_coCartesian
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}} (W : EdgeMarking E₁)
    {p₁ : E₁ ⟶ B.obj} {p₂ : E₂ ⟶ B.obj}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.QCat.{u})
    [SSet.InnerFibration (pStarProdProj p₁ Q.obj)]
    [SSet.InnerFibration (pStarProdProj p₂ Q.obj)]
    (hW : ∀ (b : B.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
          (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])))
    (hcoCart : ∀ (e : B.obj _⦋1⦌) (x : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) x = B.obj.δ 1 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCoCartesianEdge (pStarProdProj p₁ Q.obj)
          ((pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecompToRelative
            (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
            (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
              (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
              (by rw [Category.assoc, hφ, pullback.condition]))
            Q.obj (hW b)) :
          internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
            relativeInternalHomQCat
              (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W) Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory _))) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.InnerFibration (pStarProdMarkedProj W p₁ Q.obj) :=
      pStarProdMarkedProj_innerFibration W p₁ Q.obj
    have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
    have : SSet.Quasicategory (pStarProdMarked W p₁ Q.obj : SSet.{u}) :=
      SSet.quasicategory_of_innerFibration (pStarProdMarkedProj W p₁ Q.obj)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (pStarProdPrecompToMarked W φ hφ Q.obj hW) :
        (⟨pStarProd p₂ Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(pStarProdMarked W p₁ Q.obj : SSet.{u}), inferInstance⟩) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdMarkedProj W p₁ Q.obj) :=
    pStarProdMarkedProj_innerFibration W p₁ Q.obj
  apply isBicategoricalEquivalence_of_fiberwise_coCartesian
    (pStarProdProj p₂ Q.obj) (pStarProdMarkedProj W p₁ Q.obj)
    (pStarProdPrecompToMarked W φ hφ Q.obj hW)
    (pStarProdPrecompToMarked_proj W φ hφ Q.obj hW)
  · intro e x hx
    obtain ⟨u, hpu, hux, hu2, hu1⟩ := hcoCart e x hx
    refine ⟨u, hpu, hux, hu2, ?_⟩
    apply IsCoCartesianEdge.of_fullSubcomplex (pStarProdMarked_isFullSubcomplex W p₁ Q.obj)
    have hι : (pStarProdMarked W p₁ Q.obj).ι.app (op ⦋1⦌)
        ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌) u) =
        (pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u := by
      have hlift : pStarProdPrecompToMarked W φ hφ Q.obj hW ≫ (pStarProdMarked W p₁ Q.obj).ι =
          pStarProdPrecomp φ hφ Q.obj := SSet.Subcomplex.lift_ι _ _
      exact congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) hlift) u
    rw [hι]
    exact hu1
  · intro b
    have : SSet.InnerFibration (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)).flip
    have : SSet.InnerFibration
        (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)).flip
    have : SSet.Quasicategory (pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
    have : SSet.Quasicategory
        (pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b))
    let Wb := pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W
    have : SSet.Quasicategory (relativeInternalHom Wb Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory Wb
    let iso2 : (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
          SSet.QCat.{u}) ≅
        internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance :=
      qcatIsoOfSSetIso (pStarProdFiberIso p₂ Q.obj b)
    let iso1 : relativeInternalHomQCat Wb Q.obj
          (relativeInternalHom_quasicategory_of_quasicategory Wb) ≅
        ⟨pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :=
      qcatIsoOfSSetIso (pStarProdMarkedFiberIso W p₁ Q.obj b).symm
    have hsq :
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecompToMarked W φ hφ Q.obj hW)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecompToMarked_proj, pullback.condition])) :
          (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
              SSet.QCat.{u}) ⟶
            ⟨pullback (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩) =
        iso2.hom ≫
          (ObjectProperty.homMk
            (internalHomPrecompToRelative Wb
              (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
                (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
                (by rw [Category.assoc, hφ, pullback.condition]))
              Q.obj (hW b)) :
            internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
              relativeInternalHomQCat Wb Q.obj
                (relativeInternalHom_quasicategory_of_quasicategory Wb)) ≫
          iso1.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      dsimp only [iso1, iso2, qcatIsoOfSSetIso]
      change pullback.lift _ _ _ =
        (pStarProdFiberIso p₂ Q.obj b).hom ≫
          internalHomPrecompToRelative Wb _ Q.obj (hW b) ≫
            (pStarProdMarkedFiberIso W p₁ Q.obj b).inv
      rw [← Category.assoc (pStarProdFiberIso p₂ Q.obj b).hom, Iso.eq_comp_inv]
      apply (cancel_mono (relativeInternalHom Wb Q.obj).ι).1
      rw [Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι,
        Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι]
      dsimp only [pStarProdMarkedFiberIso, internalHomPrecompToRelative]
      rw [SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc]
      have hlift : pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecompToMarked W φ hφ Q.obj hW)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecompToMarked_proj, pullback.condition]) ≫
          pullback.lift
            (pullback.fst (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b) ≫
              (pStarProdMarked W p₁ Q.obj).ι)
            (pullback.snd (pStarProdMarkedProj W p₁ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc]; exact pullback.condition) =
          pullback.lift
            (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
              pStarProdPrecomp φ hφ Q.obj)
            (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
            (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition]) := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            pStarProdPrecompToMarked, SSet.Subcomplex.lift_ι]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hlift]
      exact pStarProdFiberIso_natural φ hφ Q.obj b
    dsimp only
    rw [hsq]
    exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso iso2)
      (IsBicategoricalEquivalence.comp (hfib b) (isBicategoricalEquivalence_of_iso iso1))

/-- **Fiberwise-to-total localization transfer (Cartesian `pStarProdProj` case)**:
if `φ : E₁ ⟶ E₂` over a quasicategory `B` (between `QCatIsofibration`s `p₁, p₂`) inverts
`vfStrictVerticalEdgeMarking p₁ W`, `pStarProdProj p₁ Q.obj` and `pStarProdProj p₂ Q.obj` are
inner fibrations, `(p₁, W)` is `J`-replete, `pStarProdPrecomp φ.hom hφ Q.obj` admits and preserves
Cartesian edges, and every fiber map `E₁,b ⟶ E₂,b` satisfies `MappingQuasicategoryLocalizationProperty`
at the pulled-back marking, then `φ` satisfies
`MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ`. -/
theorem mappingLocalization_of_fiberwise_pStarProdMarked_cartesian
    {E₁ E₂ B : SSet.QCat.{u}} {p₁ : E₁.obj ⟶ B.obj} {p₂ : E₂.obj ⟶ B.obj}
    (hp₁ : QCatIsofibration p₁) (hp₂ : QCatIsofibration p₂)
    (φ : E₁ ⟶ E₂) (hφ : φ.hom ≫ p₂ = p₁) (W : EdgeMarking E₁.obj)
    (hInv : InvertsMarkedEdges (vfStrictVerticalEdgeMarking p₁ W) φ.hom)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration (pStarProdProj p₁ Q.obj) ∧
      SSet.InnerFibration (pStarProdProj p₂ Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u}, IsJRepleteFiberwiseMarking W p₁ Q.obj)
    (hcart : ∀ (Q : SSet.QCat.{u}) (e : B.obj _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.obj.δ 0 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCartesianEdge (pStarProdProj p₁ Q.obj)
          ((pStarProdPrecomp φ.hom hφ Q.obj).app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₁ hp₁).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₂ hp₂).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
            (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ.hom)
            (by rw [Category.assoc, hφ, pullback.condition])) :
          (⟨pullback (endpointVertex B.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex B.obj b) p₂, inferInstance⟩)) :
    MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ := by
  have : SSet.Quasicategory E₁.obj := E₁.property
  have : SSet.Quasicategory E₂.obj := E₂.property
  have : SSet.Quasicategory B.obj := B.property
  apply vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence
    φ hφ W hInv
    (fun Q ↦ ⟨(hInner Q).2, vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1⟩)
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdProj p₁ Q.obj) := (hInner Q).1
  have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := (hInner Q).2
  have : SSet.InnerFibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1
  have : SSet.Quasicategory (pStarProd p₁ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₁ Q.obj)
  have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
  have : SSet.Quasicategory (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (vfMarkedPStarProdProj W p₁ Q.obj)
  have hIso1 : QCatIsofibration (pStarProdProj p₁ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₁ hp₁ Q (hInner Q).1
  have hIso2 : QCatIsofibration (pStarProdProj p₂ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₂ hp₂ Q (hInner Q).2
  have hIsoM : QCatIsofibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_qcatIsofibration W p₁ Q.obj hIso1 (hRep Q)
  have hW : ∀ (b : B.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
          (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ.hom)
          (by rw [Category.assoc, hφ, pullback.condition])) :=
    fun b ↦ (hfib b).1
  refine ⟨pStarProdPrecompToMarked W φ.hom hφ Q.obj hW, ?_, ?_, ?_, ?_⟩
  · exact SSet.Subcomplex.lift_ι _ _
  · exact qcatIsofibration_ihom_map
      (X := ⟨pStarProd p₂ Q.obj, inferInstance⟩) (Y := B)
      (pStarProdProj p₂ Q.obj) hIso2 B.obj
  · exact qcatIsofibration_ihom_map
      (X := ⟨vfMarkedPStarProd W p₁ Q.obj, inferInstance⟩) (Y := B)
      (vfMarkedPStarProdProj W p₁ Q.obj) hIsoM B.obj
  · exact pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_cartesian
      W φ.hom hφ Q hW (hcart Q)
      (fun b ↦ mappingLocalization_canonical_isBicategoricalEquivalence (hfib b) Q)

/-- **Fiberwise-to-total localization transfer (coCartesian `pStarProdProj` case)**:
exact coCartesian dual of `mappingLocalization_of_fiberwise_pStarProdMarked_cartesian`,
applicable to Cartesian fibrations such as source evaluation `ev₀ : Fun(Δ[1], A) ⟶ Fun(Δ[0], A)`. -/
theorem mappingLocalization_of_fiberwise_pStarProdMarked_coCartesian
    {E₁ E₂ B : SSet.QCat.{u}} {p₁ : E₁.obj ⟶ B.obj} {p₂ : E₂.obj ⟶ B.obj}
    (hp₁ : QCatIsofibration p₁) (hp₂ : QCatIsofibration p₂)
    (φ : E₁ ⟶ E₂) (hφ : φ.hom ≫ p₂ = p₁) (W : EdgeMarking E₁.obj)
    (hInv : InvertsMarkedEdges (vfStrictVerticalEdgeMarking p₁ W) φ.hom)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration (pStarProdProj p₁ Q.obj) ∧
      SSet.InnerFibration (pStarProdProj p₂ Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u}, IsJRepleteFiberwiseMarking W p₁ Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{u}) (e : B.obj _⦋1⦌) (x : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) x = B.obj.δ 1 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCoCartesianEdge (pStarProdProj p₁ Q.obj)
          ((pStarProdPrecomp φ.hom hφ Q.obj).app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₁ hp₁).innerFibration
      have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
        (qcatIsofibration_pullback_fst (endpointVertex B.obj b) p₂ hp₂).innerFibration
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₁) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₁)
      have : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
            (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ.hom)
            (by rw [Category.assoc, hφ, pullback.condition])) :
          (⟨pullback (endpointVertex B.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex B.obj b) p₂, inferInstance⟩)) :
    MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ := by
  have : SSet.Quasicategory E₁.obj := E₁.property
  have : SSet.Quasicategory E₂.obj := E₂.property
  have : SSet.Quasicategory B.obj := B.property
  apply vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence
    φ hφ W hInv
    (fun Q ↦ ⟨(hInner Q).2, vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1⟩)
  intro Q
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdProj p₁ Q.obj) := (hInner Q).1
  have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := (hInner Q).2
  have : SSet.InnerFibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_innerFibration W p₁ Q.obj (hInner Q).1
  have : SSet.Quasicategory (pStarProd p₁ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₁ Q.obj)
  have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
  have : SSet.Quasicategory (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (vfMarkedPStarProdProj W p₁ Q.obj)
  have hIso1 : QCatIsofibration (pStarProdProj p₁ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₁ hp₁ Q (hInner Q).1
  have hIso2 : QCatIsofibration (pStarProdProj p₂ Q.obj) :=
    pStarProdProj_qcatIsofibration_of_innerFibration p₂ hp₂ Q (hInner Q).2
  have hIsoM : QCatIsofibration (vfMarkedPStarProdProj W p₁ Q.obj) :=
    vfMarkedPStarProdProj_qcatIsofibration W p₁ Q.obj hIso1 (hRep Q)
  have hW : ∀ (b : B.obj _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
          (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ.hom)
          (by rw [Category.assoc, hφ, pullback.condition])) :=
    fun b ↦ (hfib b).1
  refine ⟨pStarProdPrecompToMarked W φ.hom hφ Q.obj hW, ?_, ?_, ?_, ?_⟩
  · exact SSet.Subcomplex.lift_ι _ _
  · exact qcatIsofibration_ihom_map
      (X := ⟨pStarProd p₂ Q.obj, inferInstance⟩) (Y := B)
      (pStarProdProj p₂ Q.obj) hIso2 B.obj
  · exact qcatIsofibration_ihom_map
      (X := ⟨vfMarkedPStarProd W p₁ Q.obj, inferInstance⟩) (Y := B)
      (vfMarkedPStarProdProj W p₁ Q.obj) hIsoM B.obj
  · exact pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_coCartesian
      W φ.hom hφ Q hW (hcoCart Q)
      (fun b ↦ mappingLocalization_canonical_isBicategoricalEquivalence (hfib b) Q)

end IsofibrationIhomAndPStarProdBridge

/-! ## Section 2: Strict Vertical Marking & Fiber Identifications for Arrow Base Change -/

section ArrowVertexBaseChangeFiberIdentifications

private lemma edgeMarking_ext {X : SSet.{u}} {W₁ W₂ : EdgeMarking X}
    (h : ∀ e, W₁.marked e ↔ W₂.marked e) : W₁ = W₂ := by
  cases W₁; cases W₂
  congr
  funext e
  exact propext (h e)

private lemma internalHomPrecomp_delta1_comp_ihomDelta0Iso (A : SSet.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A ≫
        (ihomDelta0Iso A).hom =
      internalHomEdgeEval₀ A := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  rfl

private lemma internalHomPrecomp_delta0_comp_ihomDelta0Iso (A : SSet.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A ≫
        (ihomDelta0Iso A).hom =
      internalHomEdgeEval₁ A := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  rfl

private lemma internalHomEdgeEval₀_eq_evalVertex0 (A : SSet.{u}) :
    internalHomEdgeEval₀ A =
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  rfl

private lemma internalHomEdgeEval₁_eq_evalVertex1 (A : SSet.{u}) :
    internalHomEdgeEval₁ A =
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  rfl

/-- Strict vertical edge marking along `ev₀ : Fun(Δ[1], A) ⟶ Fun(Δ[0], A)` equals
`verticalSourceEdgeMarking A W`. -/
theorem vfStrictVerticalEdgeMarking_source_eq (A : SSet.{u}) (W : EdgeMarking A) :
    vfStrictVerticalEdgeMarking
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A)
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) =
      verticalSourceEdgeMarking A W := by
  apply edgeMarking_ext
  intro e
  constructor
  · rintro ⟨⟨b, hb⟩, hpt⟩
    refine ⟨⟨(ihomDelta0Iso A).hom.app (op ⦋0⦌) b, ?_⟩, ?_⟩
    · rw [← internalHomEdgeEval₀_eq_evalVertex0, ← internalHomPrecomp_delta1_comp_ihomDelta0Iso]
      change (ihomDelta0Iso A).hom.app (op ⦋1⦌)
          ((internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A).app (op ⦋1⦌) e) = _
      rw [hb]
      exact NatTrans.naturality_apply (ihomDelta0Iso A).hom (SimplexCategory.σ (0 : Fin 1)).op b
    · exact hpt (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  · rintro ⟨⟨x, hx⟩, h1⟩
    constructor
    · refine ⟨(ihomDelta0Iso A).inv.app (op ⦋0⦌) x, ?_⟩
      have h0 : (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A ≫
          (ihomDelta0Iso A).hom).app (op ⦋1⦌) e = A.σ (0 : Fin 1) x := by
        rw [internalHomPrecomp_delta1_comp_ihomDelta0Iso, internalHomEdgeEval₀_eq_evalVertex0]
        exact hx
      have hinv := congrArg ((ihomDelta0Iso A).inv.app (op ⦋1⦌)) h0
      have hcancel : (ihomDelta0Iso A).inv.app (op ⦋1⦌)
          ((ihomDelta0Iso A).hom.app (op ⦋1⦌)
            ((internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A).app (op ⦋1⦌) e)) =
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A).app (op ⦋1⦌) e :=
        congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) (ihomDelta0Iso A).hom_inv_id) _
      change (ihomDelta0Iso A).inv.app (op ⦋1⦌)
          ((ihomDelta0Iso A).hom.app (op ⦋1⦌)
            ((internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A).app (op ⦋1⦌) e)) =
        (ihomDelta0Iso A).inv.app (op ⦋1⦌) (A.σ (0 : Fin 1) x) at hinv
      rw [hcancel] at hinv
      rw [hinv]
      exact NatTrans.naturality_apply (ihomDelta0Iso A).inv (SimplexCategory.σ (0 : Fin 1)).op x
    · intro k
      have hk : k = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
          k = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        match h : SSet.stdSimplex.obj₀Equiv k with
        | ⟨0, _⟩ =>
          left
          change SSet.stdSimplex.obj₀Equiv k = (0 : Fin 2) at h
          rw [← h, Equiv.symm_apply_apply]
        | ⟨1, _⟩ =>
          right
          change SSet.stdSimplex.obj₀Equiv k = (1 : Fin 2) at h
          rw [← h, Equiv.symm_apply_apply]
      rcases hk with rfl | rfl
      · rw [hx]; exact W.id_marked x
      · exact h1

/-- Strict vertical edge marking along `ev₁ : Fun(Δ[1], A) ⟶ Fun(Δ[0], A)` equals
`verticalTargetEdgeMarking A W`. -/
theorem vfStrictVerticalEdgeMarking_target_eq (A : SSet.{u}) (W : EdgeMarking A) :
    vfStrictVerticalEdgeMarking
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A)
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) =
      verticalTargetEdgeMarking A W := by
  apply edgeMarking_ext
  intro e
  constructor
  · rintro ⟨⟨b, hb⟩, hpt⟩
    refine ⟨hpt (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
      ⟨(ihomDelta0Iso A).hom.app (op ⦋0⦌) b, ?_⟩⟩
    rw [← internalHomEdgeEval₁_eq_evalVertex1, ← internalHomPrecomp_delta0_comp_ihomDelta0Iso]
    change (ihomDelta0Iso A).hom.app (op ⦋1⦌)
        ((internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A).app (op ⦋1⦌) e) = _
    rw [hb]
    exact NatTrans.naturality_apply (ihomDelta0Iso A).hom (SimplexCategory.σ (0 : Fin 1)).op b
  · rintro ⟨h0, ⟨z, hz⟩⟩
    constructor
    · refine ⟨(ihomDelta0Iso A).inv.app (op ⦋0⦌) z, ?_⟩
      have h1 : (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A ≫
          (ihomDelta0Iso A).hom).app (op ⦋1⦌) e = A.σ (0 : Fin 1) z := by
        rw [internalHomPrecomp_delta0_comp_ihomDelta0Iso, internalHomEdgeEval₁_eq_evalVertex1]
        exact hz
      have hinv := congrArg ((ihomDelta0Iso A).inv.app (op ⦋1⦌)) h1
      have hcancel : (ihomDelta0Iso A).inv.app (op ⦋1⦌)
          ((ihomDelta0Iso A).hom.app (op ⦋1⦌)
            ((internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A).app (op ⦋1⦌) e)) =
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A).app (op ⦋1⦌) e :=
        congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) (ihomDelta0Iso A).hom_inv_id) _
      change (ihomDelta0Iso A).inv.app (op ⦋1⦌)
          ((ihomDelta0Iso A).hom.app (op ⦋1⦌)
            ((internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A).app (op ⦋1⦌) e)) =
        (ihomDelta0Iso A).inv.app (op ⦋1⦌) (A.σ (0 : Fin 1) z) at hinv
      rw [hcancel] at hinv
      rw [hinv]
      exact NatTrans.naturality_apply (ihomDelta0Iso A).inv (SimplexCategory.σ (0 : Fin 1)).op z
    · intro k
      have hk : k = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
          k = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        match h : SSet.stdSimplex.obj₀Equiv k with
        | ⟨0, _⟩ =>
          left
          change SSet.stdSimplex.obj₀Equiv k = (0 : Fin 2) at h
          rw [← h, Equiv.symm_apply_apply]
        | ⟨1, _⟩ =>
          right
          change SSet.stdSimplex.obj₀Equiv k = (1 : Fin 2) at h
          rw [← h, Equiv.symm_apply_apply]
      rcases hk with rfl | rfl
      · exact h0
      · rw [hz]; exact W.id_marked z

/-- Functorial map on `edgeTargetFiber` induced by `p : X ⟶ Y`. -/
def edgeTargetFiberMap {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    edgeTargetFiber X x ⟶ edgeTargetFiber Y (p.app (op ⦋0⦌) x) :=
  pullback.lift
    (pullback.fst (endpointVertex X x) (internalHomEdgeEval₁ X))
    (pullback.snd (endpointVertex X x) (internalHomEdgeEval₁ X) ≫
      (ihom (Δ[1] : SSet.{u})).map p)
    (by
      have hEval : (ihom (Δ[1] : SSet.{u})).map p ≫ internalHomEdgeEval₁ Y =
          internalHomEdgeEval₁ X ≫ p := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
        change (MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{u})).map p)).app U
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, f) =
          p.app U ((MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X))).app U
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app U PUnit.unit, f))
        rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map p),
          MonoidalClosed.uncurry_natural_right]
        rfl
      have hVert : endpointVertex X x ≫ p = endpointVertex Y (p.app (op ⦋0⦌) x) :=
        SSet.const_comp x p
      rw [Category.assoc, hEval,
        ← pullback.condition_assoc (f := endpointVertex X x) (g := internalHomEdgeEval₁ X), hVert])

private lemma ihomDelta0Iso_naturality {A L : SSet.{u}} (ell : A ⟶ L) :
    (ihom (Δ[0] : SSet.{u})).map ell ≫ (ihomDelta0Iso L).hom =
      (ihomDelta0Iso A).hom ≫ ell := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
  rfl

private lemma internalHomPrecomp_id_local (X Q : SSet.{u}) :
    internalHomPrecomp (𝟙 X) Q = 𝟙 ((ihom X).obj Q) := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.id_comp (internalHomPrecomp (𝟙 X) Q), internalHomPrecomp, uncurry_comp_pre]
  simp

/-- Canonical isomorphism identifying the fiber of `ev₀ : Fun(Δ[1], A) ⟶ Fun(Δ[0], A)` over `b`
with `edgeSourceFiber A x` where `x = (ihomDelta0Iso A).hom b`. -/
def sourceBaseChangeFiber₁Iso (A : SSet.{u}) (b : ((ihom (Δ[0] : SSet.{u})).obj A) _⦋0⦌) :
    pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A) ≅
      edgeSourceFiber A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) where
  hom := pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _)
    (by
      rw [← internalHomPrecomp_delta1_comp_ihomDelta0Iso, ← Category.assoc,
        ← pullback.condition, Category.assoc]
      exact (SSet.const_comp b (ihomDelta0Iso A).hom).symm)
  inv := pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _)
    (by
      apply (cancel_mono (ihomDelta0Iso A).hom).1
      rw [Category.assoc, Category.assoc, internalHomPrecomp_delta1_comp_ihomDelta0Iso]
      have hVert : endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫ (ihomDelta0Iso A).hom =
          endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) :=
        SSet.const_comp b (ihomDelta0Iso A).hom
      rw [hVert]
      exact pullback.condition)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- Canonical isomorphism identifying the fiber of `p₂ : arrowVertexBaseChangeQCat (δ 1) ell ⟶
Fun(Δ[0], A)` over `b` with `edgeSourceFiber L (ell x)` where `x = (ihomDelta0Iso A).hom b`. -/
def sourceBaseChangeFiber₂Iso {A L : SSet.{u}} (ell : A ⟶ L)
    (b : ((ihom (Δ[0] : SSet.{u})).obj A) _⦋0⦌) :
    pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L)) ≅
      edgeSourceFiber L (ell.app (op ⦋0⦌) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) where
  hom := pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      have hid := internalHomPrecomp_id_local (Δ[0] : SSet.{u}) L
      have h1 : endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫ (ihomDelta0Iso A).hom =
          endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) :=
        SSet.const_comp b (ihomDelta0Iso A).hom
      have h2 : endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) ≫ ell =
          endpointVertex L (ell.app (op ⦋0⦌) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) :=
        SSet.const_comp _ ell
      have hcomp_id : (ihom (Δ[0] : SSet.{u})).map ell ≫
          internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L =
          (ihom (Δ[0] : SSet.{u})).map ell := by rw [hid, Category.comp_id]
      calc pullback.fst _ _ ≫ endpointVertex L _
          = pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
              (ihomDelta0Iso A).hom ≫ ell := by rw [← h2, ← h1, Category.assoc]
        _ = (pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b) ≫
              (ihom (Δ[0] : SSet.{u})).map ell ≫ (ihomDelta0Iso L).hom := by
            rw [← ihomDelta0Iso_naturality, Category.assoc]
        _ = (pullback.snd _ _ ≫ pullback.fst _ _) ≫
              ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L) ≫
              (ihomDelta0Iso L).hom := by
            rw [pullback.condition]
            exact congrArg (fun m ↦ _ ≫ m ≫ (ihomDelta0Iso L).hom) hcomp_id.symm
        _ = pullback.snd _ _ ≫
              (pullback.fst _ _ ≫
                ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L)) ≫
              (ihomDelta0Iso L).hom := by simp only [Category.assoc]
        _ = (pullback.snd _ _ ≫ pullback.snd _ _) ≫ internalHomEdgeEval₀ L := by
            rw [pullback.condition, Category.assoc, Category.assoc,
              internalHomPrecomp_delta1_comp_ihomDelta0Iso])
  inv := pullback.lift
    (pullback.fst _ _)
    (pullback.lift
      (pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
      (pullback.snd _ _)
      (by
        apply (cancel_mono (ihomDelta0Iso L).hom).1
        have hid := internalHomPrecomp_id_local (Δ[0] : SSet.{u}) L
        have h1 : endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫ (ihomDelta0Iso A).hom =
            endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) :=
          SSet.const_comp b (ihomDelta0Iso A).hom
        have h2 : endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) ≫ ell =
            endpointVertex L (ell.app (op ⦋0⦌) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) :=
          SSet.const_comp _ ell
        calc (pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b) ≫
              ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L) ≫
              (ihomDelta0Iso L).hom
            = pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
                (ihom (Δ[0] : SSet.{u})).map ell ≫ (ihomDelta0Iso L).hom := by
              rw [hid, Category.comp_id, Category.assoc]
          _ = pullback.fst _ _ ≫ endpointVertex L _ := by
              rw [ihomDelta0Iso_naturality, ← Category.assoc (endpointVertex _ b), h1, h2]
          _ = (pullback.snd _ _ ≫ internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L) ≫
                (ihomDelta0Iso L).hom := by
              rw [Category.assoc, internalHomPrecomp_delta1_comp_ihomDelta0Iso]
              exact pullback.condition))
    (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp [pullback.condition]
      · simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

lemma sourceBaseChangeFiber_naturality {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (b : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌) :
    (sourceBaseChangeFiber₁Iso A.obj b).hom ≫
        edgeSourceFiberMap ell.hom ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b) =
      pullback.lift
        (pullback.fst (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj))
        (pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj) ≫
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom)
        (by
          rw [Category.assoc]
          have hfac : (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom ≫
              pullback.fst _ _ =
              internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj := by
            dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
            exact pullback.lift_fst _ _ _
          rw [hfac, pullback.condition]) ≫
        (sourceBaseChangeFiber₂Iso ell.hom b).hom := by
  apply pullback.hom_ext
  · simp [sourceBaseChangeFiber₁Iso, sourceBaseChangeFiber₂Iso, edgeSourceFiberMap]
  · simp only [sourceBaseChangeFiber₁Iso, sourceBaseChangeFiber₂Iso, edgeSourceFiberMap,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    have hsnd : (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom ≫
        pullback.snd
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj) =
        (ihom (Δ[1] : SSet.{u})).map ell.hom := by
      simp [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap, internalHomPrecomp_id_local]
      change 𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj) ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom = _
      exact Category.id_comp _
    rw [hsnd]

lemma sourceBaseChangeFiber₁Iso_marking {A : SSet.{u}} (W : EdgeMarking A)
    (b : ((ihom (Δ[0] : SSet.{u})).obj A) _⦋0⦌) :
    pullbackEdgeMarkingAlong
        (pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A))
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) =
      pullbackEdgeMarkingAlong (sourceBaseChangeFiber₁Iso A b).hom
        (pullbackEdgeMarkingAlong
          (edgeSourceFiberTarget A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) W) := by
  let pbFst := pullback.fst (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
    (internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A)
  let pbSnd := pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
    (internalHomPrecomp
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A)
  have hTarget : (sourceBaseChangeFiber₁Iso A b).hom ≫
      edgeSourceFiberTarget A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) =
      pbSnd ≫ internalHomEdgeEval₁ A := by
    simp [sourceBaseChangeFiber₁Iso, edgeSourceFiberTarget, edgeSourceFiberToHom, pbSnd]
  apply edgeMarking_ext
  intro e
  have hTargetApp :
      (edgeSourceFiberTarget A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
        ((sourceBaseChangeFiber₁Iso A b).hom.app (op ⦋1⦌) e) =
      (internalHomEdgeEval₁ A).app (op ⦋1⦌) (pbSnd.app (op ⦋1⦌) e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hTarget (op ⦋1⦌)) e
  constructor
  · intro he
    have h1 := he (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
    change W.marked ((edgeSourceFiberTarget A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
      ((sourceBaseChangeFiber₁Iso A b).hom.app (op ⦋1⦌) e))
    rw [hTargetApp]
    rw [internalHomEdgeEval₁_eq_evalVertex1]
    exact h1
  · intro he k
    have hk : k = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
        k = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
      match h : SSet.stdSimplex.obj₀Equiv k with
      | ⟨0, _⟩ =>
        left
        change SSet.stdSimplex.obj₀Equiv k = (0 : Fin 2) at h
        rw [← h, Equiv.symm_apply_apply]
      | ⟨1, _⟩ =>
        right
        change SSet.stdSimplex.obj₀Equiv k = (1 : Fin 2) at h
        rw [← h, Equiv.symm_apply_apply]
    rcases hk with rfl | rfl
    · have h0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
          (pbSnd.app (op ⦋1⦌) e) =
          A.σ (0 : Fin 1) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) := by
        rw [← internalHomEdgeEval₀_eq_evalVertex0, ← internalHomPrecomp_delta1_comp_ihomDelta0Iso]
        have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌))
          (pullback.condition (f := endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
            (g := internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A))) e
        change (ihomDelta0Iso A).hom.app (op ⦋1⦌)
            ((internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A).app (op ⦋1⦌)
              (pbSnd.app (op ⦋1⦌) e)) = _
        change (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b).app (op ⦋1⦌)
            (pbFst.app (op ⦋1⦌) e) =
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A).app (op ⦋1⦌)
            (pbSnd.app (op ⦋1⦌) e) at hcond
        rw [← hcond]
        have hconst : (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
            (ihomDelta0Iso A).hom).app (op ⦋1⦌) (pbFst.app (op ⦋1⦌) e) =
            (endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
              (pbFst.app (op ⦋1⦌) e) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (SSet.const_comp b (ihomDelta0Iso A).hom) (op ⦋1⦌)) _
        change (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
            (ihomDelta0Iso A).hom).app (op ⦋1⦌) (pbFst.app (op ⦋1⦌) e) = _
        rw [hconst]
        change A.map _ ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) =
          A.map (SimplexCategory.σ (0 : Fin 1)).op ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)
        have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          apply SimplexCategory.Hom.ext; ext j
          exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        exact congrArg (fun f ↦ A.map f.op ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) hσ
      change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
        (pbSnd.app (op ⦋1⦌) e))
      rw [h0]
      exact W.id_marked _
    · change W.marked ((edgeSourceFiberTarget A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
        ((sourceBaseChangeFiber₁Iso A b).hom.app (op ⦋1⦌) e)) at he
      rw [hTargetApp, internalHomEdgeEval₁_eq_evalVertex1] at he
      exact he

/-- Canonical isomorphism identifying the fiber of `ev₁ : Fun(Δ[1], A) ⟶ Fun(Δ[0], A)` over `b`
with `edgeTargetFiber A x` where `x = (ihomDelta0Iso A).hom b`. -/
def targetBaseChangeFiber₁Iso (A : SSet.{u}) (b : ((ihom (Δ[0] : SSet.{u})).obj A) _⦋0⦌) :
    pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A) ≅
      edgeTargetFiber A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) where
  hom := pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _)
    (by
      rw [← internalHomPrecomp_delta0_comp_ihomDelta0Iso, ← Category.assoc,
        ← pullback.condition, Category.assoc]
      exact (SSet.const_comp b (ihomDelta0Iso A).hom).symm)
  inv := pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _)
    (by
      apply (cancel_mono (ihomDelta0Iso A).hom).1
      rw [Category.assoc, Category.assoc, internalHomPrecomp_delta0_comp_ihomDelta0Iso]
      have hVert : endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫ (ihomDelta0Iso A).hom =
          endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) :=
        SSet.const_comp b (ihomDelta0Iso A).hom
      rw [hVert]
      exact pullback.condition)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- Canonical isomorphism identifying the fiber of `p₂ : arrowVertexBaseChangeQCat (δ 0) ell ⟶
Fun(Δ[0], A)` over `b` with `edgeTargetFiber L (ell x)` where `x = (ihomDelta0Iso A).hom b`. -/
def targetBaseChangeFiber₂Iso {A L : SSet.{u}} (ell : A ⟶ L)
    (b : ((ihom (Δ[0] : SSet.{u})).obj A) _⦋0⦌) :
    pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L)) ≅
      edgeTargetFiber L (ell.app (op ⦋0⦌) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) where
  hom := pullback.lift
    (pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      have hid := internalHomPrecomp_id_local (Δ[0] : SSet.{u}) L
      have h1 : endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫ (ihomDelta0Iso A).hom =
          endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) :=
        SSet.const_comp b (ihomDelta0Iso A).hom
      have h2 : endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) ≫ ell =
          endpointVertex L (ell.app (op ⦋0⦌) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) :=
        SSet.const_comp _ ell
      have hcomp_id : (ihom (Δ[0] : SSet.{u})).map ell ≫
          internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L =
          (ihom (Δ[0] : SSet.{u})).map ell := by rw [hid, Category.comp_id]
      calc pullback.fst _ _ ≫ endpointVertex L _
          = pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
              (ihomDelta0Iso A).hom ≫ ell := by rw [← h2, ← h1, Category.assoc]
        _ = (pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b) ≫
              (ihom (Δ[0] : SSet.{u})).map ell ≫ (ihomDelta0Iso L).hom := by
            rw [← ihomDelta0Iso_naturality, Category.assoc]
        _ = (pullback.snd _ _ ≫ pullback.fst _ _) ≫
              ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L) ≫
              (ihomDelta0Iso L).hom := by
            rw [pullback.condition]
            exact congrArg (fun m ↦ _ ≫ m ≫ (ihomDelta0Iso L).hom) hcomp_id.symm
        _ = pullback.snd _ _ ≫
              (pullback.fst _ _ ≫
                ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L)) ≫
              (ihomDelta0Iso L).hom := by simp only [Category.assoc]
        _ = (pullback.snd _ _ ≫ pullback.snd _ _) ≫ internalHomEdgeEval₁ L := by
            rw [pullback.condition, Category.assoc, Category.assoc,
              internalHomPrecomp_delta0_comp_ihomDelta0Iso])
  inv := pullback.lift
    (pullback.fst _ _)
    (pullback.lift
      (pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
      (pullback.snd _ _)
      (by
        apply (cancel_mono (ihomDelta0Iso L).hom).1
        have hid := internalHomPrecomp_id_local (Δ[0] : SSet.{u}) L
        have h1 : endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫ (ihomDelta0Iso A).hom =
            endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) :=
          SSet.const_comp b (ihomDelta0Iso A).hom
        have h2 : endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) ≫ ell =
            endpointVertex L (ell.app (op ⦋0⦌) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) :=
          SSet.const_comp _ ell
        calc (pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b) ≫
              ((ihom (Δ[0] : SSet.{u})).map ell ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L) ≫
              (ihomDelta0Iso L).hom
            = pullback.fst _ _ ≫ endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
                (ihom (Δ[0] : SSet.{u})).map ell ≫ (ihomDelta0Iso L).hom := by
              rw [hid, Category.comp_id, Category.assoc]
          _ = pullback.fst _ _ ≫ endpointVertex L _ := by
              rw [ihomDelta0Iso_naturality, ← Category.assoc (endpointVertex _ b), h1, h2]
          _ = (pullback.snd _ _ ≫ internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L) ≫
                (ihomDelta0Iso L).hom := by
              rw [Category.assoc, internalHomPrecomp_delta0_comp_ihomDelta0Iso]
              exact pullback.condition))
    (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext
      · simp [pullback.condition]
      · simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

lemma targetBaseChangeFiber_naturality {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (b : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌) :
    (targetBaseChangeFiber₁Iso A.obj b).hom ≫
        edgeTargetFiberMap ell.hom ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b) =
      pullback.lift
        (pullback.fst (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj))
        (pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj) ≫
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom)
        (by
          rw [Category.assoc]
          have hfac : (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom ≫
              pullback.fst _ _ =
              internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj := by
            dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
            exact pullback.lift_fst _ _ _
          rw [hfac, pullback.condition]) ≫
        (targetBaseChangeFiber₂Iso ell.hom b).hom := by
  apply pullback.hom_ext
  · simp [targetBaseChangeFiber₁Iso, targetBaseChangeFiber₂Iso, edgeTargetFiberMap]
  · simp only [targetBaseChangeFiber₁Iso, targetBaseChangeFiber₂Iso, edgeTargetFiberMap,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    have hsnd : (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom ≫
        pullback.snd
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj) =
        (ihom (Δ[1] : SSet.{u})).map ell.hom := by
      simp [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap, internalHomPrecomp_id_local]
      change 𝟙 ((ihom (Δ[1] : SSet.{u})).obj A.obj) ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom = _
      exact Category.id_comp _
    rw [hsnd]

lemma targetBaseChangeFiber₁Iso_marking {A : SSet.{u}} (W : EdgeMarking A)
    (b : ((ihom (Δ[0] : SSet.{u})).obj A) _⦋0⦌) :
    pullbackEdgeMarkingAlong
        (pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A))
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) =
      pullbackEdgeMarkingAlong (targetBaseChangeFiber₁Iso A b).hom
        (edgeTargetFiberMarking A W ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) := by
  let pbFst := pullback.fst (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
    (internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A)
  let pbSnd := pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
    (internalHomPrecomp
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A)
  have hSource : (targetBaseChangeFiber₁Iso A b).hom ≫
      edgeTargetFiberSource A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) =
      pbSnd ≫ internalHomEdgeEval₀ A := by
    simp [targetBaseChangeFiber₁Iso, edgeTargetFiberSource, edgeTargetFiberToHom, pbSnd]
  apply edgeMarking_ext
  intro e
  have hSourceApp :
      (edgeTargetFiberSource A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
        ((targetBaseChangeFiber₁Iso A b).hom.app (op ⦋1⦌) e) =
      (internalHomEdgeEval₀ A).app (op ⦋1⦌) (pbSnd.app (op ⦋1⦌) e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hSource (op ⦋1⦌)) e
  constructor
  · intro he
    have h0 := he (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
    change W.marked ((edgeTargetFiberSource A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
      ((targetBaseChangeFiber₁Iso A b).hom.app (op ⦋1⦌) e))
    rw [hSourceApp]
    rw [internalHomEdgeEval₀_eq_evalVertex0]
    exact h0
  · intro he k
    have hk : k = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
        k = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
      match h : SSet.stdSimplex.obj₀Equiv k with
      | ⟨0, _⟩ =>
        left
        change SSet.stdSimplex.obj₀Equiv k = (0 : Fin 2) at h
        rw [← h, Equiv.symm_apply_apply]
      | ⟨1, _⟩ =>
        right
        change SSet.stdSimplex.obj₀Equiv k = (1 : Fin 2) at h
        rw [← h, Equiv.symm_apply_apply]
    rcases hk with rfl | rfl
    · change W.marked ((edgeTargetFiberSource A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
        ((targetBaseChangeFiber₁Iso A b).hom.app (op ⦋1⦌) e)) at he
      rw [hSourceApp, internalHomEdgeEval₀_eq_evalVertex0] at he
      exact he
    · have h1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
          (pbSnd.app (op ⦋1⦌) e) =
          A.σ (0 : Fin 1) ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) := by
        rw [← internalHomEdgeEval₁_eq_evalVertex1, ← internalHomPrecomp_delta0_comp_ihomDelta0Iso]
        have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌))
          (pullback.condition (f := endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b)
            (g := internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A))) e
        change (ihomDelta0Iso A).hom.app (op ⦋1⦌)
            ((internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A).app (op ⦋1⦌)
              (pbSnd.app (op ⦋1⦌) e)) = _
        change (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b).app (op ⦋1⦌)
            (pbFst.app (op ⦋1⦌) e) =
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A).app (op ⦋1⦌)
            (pbSnd.app (op ⦋1⦌) e) at hcond
        rw [← hcond]
        have hconst : (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
            (ihomDelta0Iso A).hom).app (op ⦋1⦌) (pbFst.app (op ⦋1⦌) e) =
            (endpointVertex A ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)).app (op ⦋1⦌)
              (pbFst.app (op ⦋1⦌) e) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (SSet.const_comp b (ihomDelta0Iso A).hom) (op ⦋1⦌)) _
        change (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A) b ≫
            (ihomDelta0Iso A).hom).app (op ⦋1⦌) (pbFst.app (op ⦋1⦌) e) = _
        rw [hconst]
        change A.map _ ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b) =
          A.map (SimplexCategory.σ (0 : Fin 1)).op ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)
        have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          apply SimplexCategory.Hom.ext; ext j
          exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        exact congrArg (fun f ↦ A.map f.op ((ihomDelta0Iso A).hom.app (op ⦋0⦌) b)) hσ
      change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
        (pbSnd.app (op ⦋1⦌) e))
      rw [h1]
      exact W.id_marked _

private lemma edgeIsEquivalence_of_edge_eq_local
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he' : EdgeIsEquivalence e') (h : e.edge = e'.edge) :
    EdgeIsEquivalence e := by
  have hx : x' = x := by rw [← e'.src_eq, ← e.src_eq, h]
  have hy : y' = y := by rw [← e'.tgt_eq, ← e.tgt_eq, h]
  subst hx hy
  have heq : e = e' := SSet.Edge.ext h
  rw [heq]; exact he'

/-- Transport of `MappingQuasicategoryLocalizationProperty` across a commutative square of
isomorphisms. -/
theorem mappingLocalization_of_iso_square
    {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    (eX : X₁.obj ≅ X₂.obj) (eY : Y₁.obj ≅ Y₂.obj)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (hsq : eX.hom ≫ f₂.hom = f₁.hom ≫ eY.hom)
    (W₂ : EdgeMarking X₂.obj)
    (hf₂ : MappingQuasicategoryLocalizationProperty W₂ f₂) :
    MappingQuasicategoryLocalizationProperty (pullbackEdgeMarkingAlong eX.hom W₂) f₁ := by
  have : SSet.Quasicategory X₁.obj := X₁.property
  have : SSet.Quasicategory Y₁.obj := Y₁.property
  have : SSet.Quasicategory X₂.obj := X₂.property
  have : SSet.Quasicategory Y₂.obj := Y₂.property
  have hInv : InvertsMarkedEdges (pullbackEdgeMarkingAlong eX.hom W₂) f₁.hom := by
    intro e he
    have h2 := hf₂.1 (eX.hom.app (op ⦋1⦌) e) he
    have h2' := EdgeIsEquivalence.map h2 eY.inv
    have hcomp : eX.hom ≫ f₂.hom ≫ eY.inv = f₁.hom := by
      rw [← Category.assoc, hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hEdgeEq : (((SSet.Edge.mk' (eX.hom.app (op ⦋1⦌) e)).map f₂.hom).map eY.inv).edge =
        ((SSet.Edge.mk' e).map f₁.hom).edge := by
      change (eX.hom ≫ f₂.hom ≫ eY.inv).app (op ⦋1⦌) e = f₁.hom.app (op ⦋1⦌) e
      rw [hcomp]
    exact edgeIsEquivalence_of_edge_eq_local h2' hEdgeEq.symm
  refine ⟨hInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.Quasicategory (relativeInternalHom (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory _
  have : SSet.Quasicategory (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory _
  let isoY : internalHomQCat Y₁.obj Q.obj inferInstance ≅
      internalHomQCat Y₂.obj Q.obj inferInstance :=
    qcatIsoOfSSetIso
      { hom := internalHomPrecomp eY.inv Q.obj
        inv := internalHomPrecomp eY.hom Q.obj
        hom_inv_id := by
          rw [internalHomPrecomp_comp, Iso.hom_inv_id, internalHomPrecomp_id_local]
        inv_hom_id := by
          rw [internalHomPrecomp_comp, Iso.inv_hom_id, internalHomPrecomp_id_local] }
  let isoX : relativeInternalHomQCat W₂ Q.obj inferInstance ≅
      relativeInternalHomQCat (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj inferInstance :=
    qcatIsoOfSSetIso
      { hom := (relativeInternalHomPrecompQCatOfMarking eX.hom (fun _ h ↦ h) Q).hom
        inv := (relativeInternalHomPrecompQCatOfMarking eX.inv (fun e h ↦ by
          change W₂.marked _
          have : (eX.inv ≫ eX.hom).app (op ⦋1⦌) e = e :=
            congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) eX.inv_hom_id) e
          change W₂.marked ((eX.inv ≫ eX.hom).app (op ⦋1⦌) e)
          rw [this]; exact h) Q).hom
        hom_inv_id := by
          apply (cancel_mono (relativeInternalHom W₂ Q.obj).ι).1
          rw [Category.assoc, Category.id_comp]
          dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
          rw [relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
            relativeInternalHomPrecompOfMarking_comp_ι,
            Category.assoc, internalHomPrecomp_comp, eX.inv_hom_id,
            internalHomPrecomp_id_local, Category.comp_id]
        inv_hom_id := by
          apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj).ι).1
          rw [Category.assoc, Category.id_comp]
          dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
          rw [relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
            relativeInternalHomPrecompOfMarking_comp_ι,
            Category.assoc, internalHomPrecomp_comp, eX.hom_inv_id,
            internalHomPrecomp_id_local, Category.comp_id] }
  have hcomp : (ObjectProperty.homMk
        (internalHomPrecompToRelative (pullbackEdgeMarkingAlong eX.hom W₂) f₁.hom Q.obj hInv) :
        internalHomQCat Y₁.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj inferInstance) =
      isoY.hom ≫
        (ObjectProperty.homMk (internalHomPrecompToRelative W₂ f₂.hom Q.obj hf₂.1) :
          internalHomQCat Y₂.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W₂ Q.obj inferInstance) ≫
        isoX.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj).ι).1
    dsimp only [isoX, isoY, qcatIsoOfSSetIso, relativeInternalHomPrecompQCatOfMarking,
      ObjectProperty.homMk]
    change internalHomPrecompToRelative (pullbackEdgeMarkingAlong eX.hom W₂) f₁.hom Q.obj hInv ≫
        (relativeInternalHom (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj).ι =
      (internalHomPrecomp eY.inv Q.obj ≫
        internalHomPrecompToRelative W₂ f₂.hom Q.obj hf₂.1 ≫
        relativeInternalHomPrecompOfMarking eX.hom (fun _ h ↦ h) Q) ≫
      (relativeInternalHom (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion, Category.assoc, Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc (internalHomPrecompToRelative W₂ f₂.hom Q.obj hf₂.1),
      internalHomPrecompToRelative_comp_inclusion, internalHomPrecomp_comp,
      internalHomPrecomp_comp]
    congr 1
    rw [hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hCanEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecompToRelative (pullbackEdgeMarkingAlong eX.hom W₂) f₁.hom Q.obj hInv) :
        internalHomQCat Y₁.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat (pullbackEdgeMarkingAlong eX.hom W₂) Q.obj inferInstance) := by
    rw [hcomp]
    exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso isoY)
      (IsBicategoricalEquivalence.comp
        (mappingLocalization_canonical_isBicategoricalEquivalence hf₂ Q)
        (isBicategoricalEquivalence_of_iso isoX))
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical
    (pullbackEdgeMarkingAlong eX.hom W₂) f₁ Q hInv quasicategory_ihom hCanEq⟩

end ArrowVertexBaseChangeFiberIdentifications

/-! ## Section 3: Discharging `hVertSource`, `hVertTarget`, and Direct-DG Arrow Localization -/

section ArrowVerticalLocalizationDischarge

private lemma quasicategory_edgeSourceFiber (A : SSet.QCat.{u}) (x : A.obj _⦋0⦌) :
    SSet.Quasicategory (edgeSourceFiber A.obj x) := by
  have : SSet.Quasicategory A.obj := A.property
  have hEval : QCatIsofibration (internalHomEdgeEval₀ A.obj) := by
    rw [← internalHomPrecomp_delta1_comp_ihomDelta0Iso]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction (SSet.stdSimplex.δ (1 : Fin 2)) A)
      (qcatIsofibration_of_iso (ihomDelta0Iso A.obj))
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj)) :=
    (qcatIsofibration_pullback_fst _ _ hEval).innerFibration
  exact SSet.quasicategory_of_innerFibration
    (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₀ A.obj))

private lemma quasicategory_edgeTargetFiber (A : SSet.QCat.{u}) (x : A.obj _⦋0⦌) :
    SSet.Quasicategory (edgeTargetFiber A.obj x) := by
  have : SSet.Quasicategory A.obj := A.property
  have hEval : QCatIsofibration (internalHomEdgeEval₁ A.obj) := by
    rw [← internalHomPrecomp_delta0_comp_ihomDelta0Iso]
    exact qcatIsofibration_comp
      (qcatIsofibration_functorQCatRestriction (SSet.stdSimplex.δ (0 : Fin 2)) A)
      (qcatIsofibration_of_iso (ihomDelta0Iso A.obj))
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj)) :=
    (qcatIsofibration_pullback_fst _ _ hEval).innerFibration
  exact SSet.quasicategory_of_innerFibration
    (pullback.fst (endpointVertex A.obj x) (internalHomEdgeEval₁ A.obj))

private lemma edgeIsEquivalence_of_degenerate {B : SSet.{u}} [SSet.Quasicategory B]
    {e : B _⦋1⦌} {b : B _⦋0⦌} (he : e = B.σ (0 : Fin 1) b) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  subst he
  exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id b) rfl

/-- **Source-vertical arrow base-change localization from fiberwise under-slice localization**:
reduces `MappingQuasicategoryLocalizationProperty (verticalSourceEdgeMarking A.obj W)
(arrowVertexBaseChangeFirstMap (δ 1) ell)` to inner-fibration, `J`-repleteness, and coCartesian
edge preservation for `pStarProdProj`, together with fiberwise under-slice localization
`edgeSourceFiberMap ell.hom x` for every `x : A.obj _⦋0⦌`. -/
theorem mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hEll : InvertsMarkedEdges W ell.hom)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
          Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst
            ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{u})
      (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) x = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ 1 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hUnderSlice : ∀ (x : A.obj _⦋0⦌),
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj x) W)
        (ObjectProperty.homMk (edgeSourceFiberMap ell.hom x) :
          (⟨edgeSourceFiber A.obj x, quasicategory_edgeSourceFiber A x⟩ : SSet.QCat.{u}) ⟶
            ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x),
              quasicategory_edgeSourceFiber L (ell.hom.app (op ⦋0⦌) x)⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking A.obj W)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ell) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  let B : SSet.QCat.{u} := ⟨(ihom (Δ[0] : SSet.{u})).obj A.obj, quasicategory_ihom⟩
  let p₁ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) ⟶ B.obj := internalHomPrecomp v A.obj
  let p₂ : (arrowVertexBaseChangeQCat v ell).obj ⟶ B.obj :=
    pullback.fst
      ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (internalHomPrecomp v L.obj)
  have hp₁ : QCatIsofibration p₁ := qcatIsofibration_functorQCatRestriction v A
  have hp₂ : QCatIsofibration p₂ :=
    qcatIsofibration_pullback_fst _ _ (qcatIsofibration_functorQCatRestriction v L)
  have hφ : (arrowVertexBaseChangeFirstMap v ell).hom ≫ p₂ = p₁ := by
    dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap, p₁, p₂]
    exact pullback.lift_fst _ _ _
  rw [← vfStrictVerticalEdgeMarking_source_eq A.obj W]
  have hInv : InvertsMarkedEdges
      (vfStrictVerticalEdgeMarking p₁ (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W))
      (arrowVertexBaseChangeFirstMap v ell).hom := by
    intro e he
    have hpt : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e := he.2
    have hpres := pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll e hpt
    have h0 : EdgeIsEquivalence
        (SSet.Edge.mk' (p₂.app (op ⦋1⦌) ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e))) := by
      rcases he.1 with ⟨b, hb⟩
      have hEdgeEq : p₂.app (op ⦋1⦌) ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) =
          B.obj.σ (0 : Fin 1) b := by
        change ((arrowVertexBaseChangeFirstMap v ell).hom ≫ p₂).app (op ⦋1⦌) e = _
        rw [hφ]
        exact hb
      exact edgeIsEquivalence_of_degenerate hEdgeEq
    have : SSet.Quasicategory (arrowVertexBaseChangeQCat v ell).obj :=
      (arrowVertexBaseChangeQCat v ell).property
    exact edgeIsEquivalence_of_edge_eq_local
      (edgeIsEquivalence_pullback_functorRestriction (X := B) (L := L) v
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) h0
        (edgeIsEquivalence_of_edge_eq_local hpres.2 rfl))
      rfl
  apply mappingLocalization_of_fiberwise_pStarProdMarked_coCartesian
    hp₁ hp₂ (arrowVertexBaseChangeFirstMap v ell) hφ
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) hInv hInner hRep hcoCart
  intro b
  have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
    (qcatIsofibration_pullback_fst _ _ hp₁).innerFibration
  have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
    (qcatIsofibration_pullback_fst _ _ hp₂).innerFibration
  have hQ₁ : SSet.Quasicategory
      (pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj)) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₁)
  have hQ₂ : SSet.Quasicategory
      (pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj))) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
  dsimp only [B, p₁, p₂, v, functorQCat, internalHomQCat, arrowVertexBaseChangeQCat,
    pushoutBaseChangeQCat]
  rw [sourceBaseChangeFiber₁Iso_marking W b]
  exact mappingLocalization_of_iso_square
    (sourceBaseChangeFiber₁Iso A.obj b)
    (sourceBaseChangeFiber₂Iso ell.hom b)
    (ObjectProperty.homMk
      (pullback.lift
        (pullback.fst (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj))
        (pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj) ≫
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (1 : Fin 2)) ell).hom)
        (by rw [Category.assoc, hφ, pullback.condition])) :
      (⟨pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj), hQ₁⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (pullback.fst
            ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
            (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj)), hQ₂⟩)
    (ObjectProperty.homMk
      (edgeSourceFiberMap ell.hom ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b)) :
      (⟨edgeSourceFiber A.obj ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b),
        quasicategory_edgeSourceFiber A _⟩ : SSet.QCat.{u}) ⟶
        ⟨edgeSourceFiber L.obj
          (ell.hom.app (op ⦋0⦌) ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b)),
          quasicategory_edgeSourceFiber L _⟩)
    (sourceBaseChangeFiber_naturality ell b)
    (pullbackEdgeMarkingAlong (edgeSourceFiberTarget A.obj ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b)) W)
    (hUnderSlice ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b))

/-- **Target-vertical arrow base-change localization from fiberwise over-slice localization**:
exact dual of `mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice` for
`v = δ 0`, `verticalTargetEdgeMarking`, and `edgeTargetFiberMap`. -/
theorem mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hEll : InvertsMarkedEdges W ell.hom)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
          Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst
            ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{u},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj)
    (hcart : ∀ (Q : SSet.QCat.{u})
      (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
      (y : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) y = ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ 0 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hOverSlice : ∀ (x : A.obj _⦋0⦌),
      MappingQuasicategoryLocalizationProperty
        (edgeTargetFiberMarking A.obj W x)
        (ObjectProperty.homMk (edgeTargetFiberMap ell.hom x) :
          (⟨edgeTargetFiber A.obj x, quasicategory_edgeTargetFiber A x⟩ : SSet.QCat.{u}) ⟶
            ⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x),
              quasicategory_edgeTargetFiber L (ell.hom.app (op ⦋0⦌) x)⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking A.obj W)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ell) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory L.obj := L.property
  let v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (0 : Fin 2)
  let B : SSet.QCat.{u} := ⟨(ihom (Δ[0] : SSet.{u})).obj A.obj, quasicategory_ihom⟩
  let p₁ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) ⟶ B.obj := internalHomPrecomp v A.obj
  let p₂ : (arrowVertexBaseChangeQCat v ell).obj ⟶ B.obj :=
    pullback.fst
      ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
      (internalHomPrecomp v L.obj)
  have hp₁ : QCatIsofibration p₁ := qcatIsofibration_functorQCatRestriction v A
  have hp₂ : QCatIsofibration p₂ :=
    qcatIsofibration_pullback_fst _ _ (qcatIsofibration_functorQCatRestriction v L)
  have hφ : (arrowVertexBaseChangeFirstMap v ell).hom ≫ p₂ = p₁ := by
    dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap, p₁, p₂]
    exact pullback.lift_fst _ _ _
  rw [← vfStrictVerticalEdgeMarking_target_eq A.obj W]
  have hInv : InvertsMarkedEdges
      (vfStrictVerticalEdgeMarking p₁ (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W))
      (arrowVertexBaseChangeFirstMap v ell).hom := by
    intro e he
    have hpt : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e := he.2
    have hpres := pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll e hpt
    have h0 : EdgeIsEquivalence
        (SSet.Edge.mk' (p₂.app (op ⦋1⦌) ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e))) := by
      rcases he.1 with ⟨b, hb⟩
      have hEdgeEq : p₂.app (op ⦋1⦌) ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) =
          B.obj.σ (0 : Fin 1) b := by
        change ((arrowVertexBaseChangeFirstMap v ell).hom ≫ p₂).app (op ⦋1⦌) e = _
        rw [hφ]
        exact hb
      exact edgeIsEquivalence_of_degenerate hEdgeEq
    have : SSet.Quasicategory (arrowVertexBaseChangeQCat v ell).obj :=
      (arrowVertexBaseChangeQCat v ell).property
    exact edgeIsEquivalence_of_edge_eq_local
      (edgeIsEquivalence_pullback_functorRestriction (X := B) (L := L) v
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) e) h0
        (edgeIsEquivalence_of_edge_eq_local hpres.2 rfl))
      rfl
  apply mappingLocalization_of_fiberwise_pStarProdMarked_cartesian
    hp₁ hp₂ (arrowVertexBaseChangeFirstMap v ell) hφ
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) hInv hInner hRep hcart
  intro b
  have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₁) :=
    (qcatIsofibration_pullback_fst _ _ hp₁).innerFibration
  have : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
    (qcatIsofibration_pullback_fst _ _ hp₂).innerFibration
  have hQ₁ : SSet.Quasicategory
      (pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
        (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj)) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₁)
  have hQ₂ : SSet.Quasicategory
      (pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj))) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
  dsimp only [B, p₁, p₂, v, functorQCat, internalHomQCat, arrowVertexBaseChangeQCat,
    pushoutBaseChangeQCat]
  rw [targetBaseChangeFiber₁Iso_marking W b]
  exact mappingLocalization_of_iso_square
    (targetBaseChangeFiber₁Iso A.obj b)
    (targetBaseChangeFiber₂Iso ell.hom b)
    (ObjectProperty.homMk
      (pullback.lift
        (pullback.fst (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj))
        (pullback.snd (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj) ≫
            (arrowVertexBaseChangeFirstMap (SSet.stdSimplex.δ (0 : Fin 2)) ell).hom)
        (by rw [Category.assoc, hφ, pullback.condition])) :
      (⟨pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
        (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj), hQ₁⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex ((ihom (Δ[0] : SSet.{u})).obj A.obj) b)
          (pullback.fst
            ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
            (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj)), hQ₂⟩)
    (ObjectProperty.homMk
      (edgeTargetFiberMap ell.hom ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b)) :
      (⟨edgeTargetFiber A.obj ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b),
        quasicategory_edgeTargetFiber A _⟩ : SSet.QCat.{u}) ⟶
        ⟨edgeTargetFiber L.obj
          (ell.hom.app (op ⦋0⦌) ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b)),
          quasicategory_edgeTargetFiber L _⟩)
    (targetBaseChangeFiber_naturality ell b)
    (edgeTargetFiberMarking A.obj W ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b))
    (hOverSlice ((ihomDelta0Iso A.obj).hom.app (op ⦋0⦌) b))

/-- **Direct-DG source-vertical localization discharge (`hVertSource`)** from fiberwise under-slice
localization. -/
theorem directDG_verticalSourceLocalization_of_fiberwise_underSlice
    (hInner : ∀ Q : SSet.QCat.{1},
      SSet.InnerFibration
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGHomotopyCoherentNerveQCat.obj)
          Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst
            ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
              internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGEquivalenceForcingQCat.obj))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{1},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGHomotopyCoherentNerveQCat.obj)
        Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{1})
      (e : ((ihom (Δ[0] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGEquivalenceForcingQCat.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) x =
        ((ihom (Δ[0] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ 1 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGHomotopyCoherentNerveQCat.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap
              (SSet.stdSimplex.δ (1 : Fin 2)) directDGCoherentNerveToLocalizedQCatMap).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hUnderSlice : ∀ (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong
          (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
          directDGQCatEdgeMarking)
        (ObjectProperty.homMk
          (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K) :
          (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K,
              quasicategory_edgeSourceFiber directDGHomotopyCoherentNerveQCat K⟩ : SSet.QCat.{1}) ⟶
            ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K),
              quasicategory_edgeSourceFiber directDGEquivalenceForcingQCat _⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap) :=
  mappingLocalization_arrowSourceBaseChangeFirstMap_of_fiberwise_underSlice
    directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap
    directDGQCat_invertsMarkedEdges
    hInner hRep hcoCart hUnderSlice

/-- **Direct-DG target-vertical localization discharge (`hVertTarget`)** from fiberwise over-slice
localization. -/
theorem directDG_verticalTargetLocalization_of_fiberwise_overSlice
    (hInner : ∀ Q : SSet.QCat.{1},
      SSet.InnerFibration
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGHomotopyCoherentNerveQCat.obj)
          Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst
            ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
              internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGEquivalenceForcingQCat.obj))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{1},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGHomotopyCoherentNerveQCat.obj)
        Q.obj)
    (hcart : ∀ (Q : SSet.QCat.{1})
      (e : ((ihom (Δ[0] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) _⦋1⦌)
      (y : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGEquivalenceForcingQCat.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) y =
        ((ihom (Δ[0] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ 0 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGHomotopyCoherentNerveQCat.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap
              (SSet.stdSimplex.δ (0 : Fin 2)) directDGCoherentNerveToLocalizedQCatMap).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hOverSlice : ∀ (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      MappingQuasicategoryLocalizationProperty
        (edgeTargetFiberMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking K)
        (ObjectProperty.homMk
          (edgeTargetFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K) :
          (⟨edgeTargetFiber directDGHomotopyCoherentNerveQCat.obj K,
              quasicategory_edgeTargetFiber directDGHomotopyCoherentNerveQCat K⟩ : SSet.QCat.{1}) ⟶
            ⟨edgeTargetFiber directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K),
              quasicategory_edgeTargetFiber directDGEquivalenceForcingQCat _⟩)) :
    MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap) :=
  mappingLocalization_arrowTargetBaseChangeFirstMap_of_fiberwise_overSlice
    directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap
    directDGQCat_invertsMarkedEdges
    hInner hRep hcart hOverSlice

/-- **End-to-end direct-DG arrow localization from fiberwise under-slice localization +
simplex inner-horn pullback stability**: wires `directDG_verticalSourceLocalization_of_fiberwise_underSlice`
directly into `directDG_mappingLocalization_arrow_of_pStarProdMarked_and_simplex_horn`. -/
theorem directDG_mappingLocalization_arrow_of_fiberwise_underSlice_and_simplex_horn
    (hInner : ∀ Q : SSet.QCat.{1},
      SSet.InnerFibration
        (pStarProdProj
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGHomotopyCoherentNerveQCat.obj)
          Q.obj) ∧
      SSet.InnerFibration
        (pStarProdProj
          (pullback.fst
            ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
              internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGEquivalenceForcingQCat.obj))
          Q.obj))
    (hRep : ∀ Q : SSet.QCat.{1},
      IsJRepleteFiberwiseMarking
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGHomotopyCoherentNerveQCat.obj)
        Q.obj)
    (hcoCart : ∀ (Q : SSet.QCat.{1})
      (e : ((ihom (Δ[0] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj) _⦋1⦌)
      (x : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
            internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) directDGEquivalenceForcingQCat.obj)
          (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
            directDGEquivalenceForcingQCat.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) x =
        ((ihom (Δ[0] : SSet.{1})).obj directDGHomotopyCoherentNerveQCat.obj).δ 1 e →
      ∃ u : (pStarProd _ Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 1 u = x ∧
        IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCoCartesianEdge
          (pStarProdProj
            (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
              directDGHomotopyCoherentNerveQCat.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap
              (SSet.stdSimplex.δ (1 : Fin 2)) directDGCoherentNerveToLocalizedQCatMap).hom
            (by
              dsimp only [arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
              exact pullback.lift_fst _ _ _)
            Q.obj).app (op ⦋1⦌) u))
    (hUnderSlice : ∀ (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌),
      MappingQuasicategoryLocalizationProperty
        (pullbackEdgeMarkingAlong
          (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
          directDGQCatEdgeMarking)
        (ObjectProperty.homMk
          (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K) :
          (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K,
              quasicategory_edgeSourceFiber directDGHomotopyCoherentNerveQCat K⟩ : SSet.QCat.{1}) ⟶
            ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
              (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K),
              quasicategory_edgeSourceFiber directDGEquivalenceForcingQCat _⟩))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_arrow_of_pStarProdMarked_and_simplex_horn
    (directDG_verticalSourceLocalization_of_fiberwise_underSlice hInner hRep hcoCart hUnderSlice)
    hhorn

end ArrowVerticalLocalizationDischarge

end LeanLCAExactChallenge.Infinity.FiberwiseLocalizationTransfer
