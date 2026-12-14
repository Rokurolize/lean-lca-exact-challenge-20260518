/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-! # Sequential `QCatIsofibration` tower limits and bisimplicial horizontal skeletons

This file establishes two standalone simplicial / quasicategorical ingredients for the bisimplicial
diagonal `W`-localization bridge:

1. **Section 1 (`QCatIsofibrationTowerLimit`)**:
   - General sequential tower right-lifting preservation (`hasLiftingProperty_limit_pi_zero_of_tower`
     and `hasLiftingProperty_limMap_of_pullbackComparison_tower`).
   - Sequential limits of `QCatIsofibration` towers are quasicategories with `QCatIsofibration`
     projection to stage `0` (`qcatIsofibration_limit_pi_zero`,
     `quasicategory_limit_of_qcatIsofibration_tower`).
   - Every trivial fibration (`(monomorphisms SSet.{u}).rlp`) between quasicategories is a
     bicategorical equivalence (`isBicategoricalEquivalence_of_monomorphisms_rlp`), and limits of
     sequential towers of trivial fibrations between `QCatIsofibration` towers are bicategorical
     equivalences (`isBicategoricalEquivalence_limit_of_trivialFibration_tower`).
2. **Section 2 (`BisimplicialHorizontalSkeleton`)**:
   - For any bisimplicial set `X : SimplexCategoryᵒᵖ ⥤ SSet.{u}`, constructs the horizontal
     skeletal filtration `horizSk X : ℕ →o (bisimplicialDiag X).Subcomplex` with `horizSk X 0 = ⊥`,
     `⨆ n, horizSk X n = ⊤`, functoriality `horizSkMap`, and the exact Reedy latching pushout
     squares `horizSk_isPushout` attaching `(∂Δ[n] ⊗ X_n) ∪ (Δ[n] ⊗ L_n X) ↪ Δ[n] ⊗ X_n`.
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

/-! ## Section 1: Sequential `QCatIsofibration` tower limits -/

section QCatIsofibrationTowerLimit

/-- Helper: given a family of morphisms `l n : B ⟶ F.obj (op n)` compatible with the one-step
transition maps `F.map (homOfLE (Nat.le_succ n)).op`, they assemble into a cone over `F : ℕᵒᵖ ⥤ SSet`. -/
def towerConeOfSuccCompat {F : ℕᵒᵖ ⥤ SSet.{u}} {B : SSet.{u}}
    (l : ∀ n : ℕ, B ⟶ F.obj (op n))
    (hl : ∀ n : ℕ, l (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op = l n) :
    Cone F where
  pt := B
  π :=
    { app := fun j ↦ l j.unop
      naturality := fun {j₁ j₂} f ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        obtain ⟨m⟩ := j₁
        obtain ⟨k⟩ := j₂
        have hkm : k ≤ m := leOfHom f.unop
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
        have hf : f = (homOfLE (Nat.le_add_right k d)).op := Subsingleton.elim _ _
        rw [hf]
        clear f hkm hf
        induction d with
        | zero =>
          change l k = l k ≫ F.map (homOfLE (Nat.le_add_right k 0)).op
          have h1 : (homOfLE (Nat.le_add_right k 0)).op = 𝟙 (op k) := Subsingleton.elim _ _
          rw [h1, CategoryTheory.Functor.map_id, Category.comp_id]
        | succ d ih =>
          change l k = l (k + d + 1) ≫ F.map (homOfLE (Nat.le_add_right k (d + 1))).op
          have hcomp : (homOfLE (Nat.le_add_right k (d + 1))).op =
              (homOfLE (Nat.le_succ (k + d))).op ≫ (homOfLE (Nat.le_add_right k d)).op :=
            Subsingleton.elim _ _
          rw [hcomp, CategoryTheory.Functor.map_comp, ← Category.assoc, hl (k + d)]
          exact ih }

/-- If every transition map `F_{n+1} ⟶ F_n` in a sequential tower `F : ℕᵒᵖ ⥤ SSet` has the right
lifting property against `i : A ⟶ B`, then the limit projection `limit F ⟶ F_0` also has the
right lifting property against `i`. -/
theorem hasLiftingProperty_limit_pi_zero_of_tower
    (F : ℕᵒᵖ ⥤ SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B)
    (hF : ∀ n : ℕ, HasLiftingProperty i (F.map (homOfLE (Nat.le_succ n)).op)) :
    HasLiftingProperty i (limit.π F (op 0)) where
  sq_hasLift {t b} sq := by
    let step : ∀ (n : ℕ) (prev : { l : B ⟶ F.obj (op n) // i ≫ l = t ≫ limit.π F (op n) }),
        { l : B ⟶ F.obj (op (n + 1)) //
          i ≫ l = t ≫ limit.π F (op (n + 1)) ∧
          l ≫ F.map (homOfLE (Nat.le_succ n)).op = prev.1 } := fun n prev ↦ by
      haveI : HasLiftingProperty i (F.map (homOfLE (Nat.le_succ n)).op) := hF n
      have hsq : CommSq (t ≫ limit.π F (op (n + 1))) i
          (F.map (homOfLE (Nat.le_succ n)).op) prev.1 :=
        ⟨by rw [prev.2, Category.assoc, limit.w]⟩
      exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
    let build : (n : ℕ) → { l : B ⟶ F.obj (op n) // i ≫ l = t ≫ limit.π F (op n) } :=
      Nat.rec ⟨b, sq.w.symm⟩ fun n prev ↦ ⟨(step n prev).1, (step n prev).2.1⟩
    have hcompat : ∀ n : ℕ,
        (build (n + 1)).1 ≫ F.map (homOfLE (Nat.le_succ n)).op = (build n).1 :=
      fun n ↦ (step n (build n)).2.2
    let cone : Cone F := towerConeOfSuccCompat (fun n ↦ (build n).1) hcompat
    refine ⟨⟨{
      l := limit.lift F cone
      fac_left := by
        apply limit.hom_ext
        rintro ⟨n⟩
        rw [Category.assoc, limit.lift_π]
        exact (build n).2
      fac_right := by
        rw [limit.lift_π]
        rfl
    }⟩⟩

/-- If `p : F ⟶ G` is a morphism of sequential towers in `SSet.{u}` such that `p_0 : F_0 ⟶ G_0`
and every pullback comparison map `F_{n+1} ⟶ F_n ×_{G_n} G_{n+1}` have the right lifting property
against `i : A ⟶ B`, then `limMap p : limit F ⟶ limit G` has the right lifting property against
`i`. -/
theorem hasLiftingProperty_limMap_of_pullbackComparison_tower
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (p : F ⟶ G) {A B : SSet.{u}} (i : A ⟶ B)
    (hp0 : HasLiftingProperty i (p.app (op 0)))
    (hstep : ∀ n : ℕ,
      HasLiftingProperty i
        (pullback.lift (F.map (homOfLE (Nat.le_succ n)).op) (p.app (op (n + 1)))
          (p.naturality (homOfLE (Nat.le_succ n)).op))) :
    HasLiftingProperty i (limMap p) where
  sq_hasLift {t b} sq := by
    let base : { l : B ⟶ F.obj (op 0) //
        i ≫ l = t ≫ limit.π F (op 0) ∧ l ≫ p.app (op 0) = b ≫ limit.π G (op 0) } := by
      have hsq0 : CommSq (t ≫ limit.π F (op 0)) i (p.app (op 0)) (b ≫ limit.π G (op 0)) :=
        ⟨by rw [Category.assoc, ← limMap_π, ← Category.assoc, sq.w, Category.assoc]⟩
      exact ⟨hsq0.lift, hsq0.fac_left, hsq0.fac_right⟩
    let step : ∀ (n : ℕ)
        (prev : { l : B ⟶ F.obj (op n) //
          i ≫ l = t ≫ limit.π F (op n) ∧ l ≫ p.app (op n) = b ≫ limit.π G (op n) }),
        { l : B ⟶ F.obj (op (n + 1)) //
          (i ≫ l = t ≫ limit.π F (op (n + 1)) ∧
            l ≫ p.app (op (n + 1)) = b ≫ limit.π G (op (n + 1))) ∧
          l ≫ F.map (homOfLE (Nat.le_succ n)).op = prev.1 } := fun n prev ↦ by
      let compMap := pullback.lift (F.map (homOfLE (Nat.le_succ n)).op) (p.app (op (n + 1)))
        (p.naturality (homOfLE (Nat.le_succ n)).op)
      haveI : HasLiftingProperty i compMap := hstep n
      let bot : B ⟶ pullback (p.app (op n)) (G.map (homOfLE (Nat.le_succ n)).op) :=
        pullback.lift prev.1 (b ≫ limit.π G (op (n + 1))) (by
          rw [prev.2.2, Category.assoc, limit.w])
      have hsqn : CommSq (t ≫ limit.π F (op (n + 1))) i compMap bot :=
        ⟨by
          apply pullback.hom_ext
          · dsimp only [compMap, bot]
            simp only [Category.assoc, pullback.lift_fst, limit.w]
            exact prev.2.1.symm
          · dsimp only [compMap, bot]
            simp only [Category.assoc, pullback.lift_snd]
            rw [← limMap_π, ← Category.assoc, sq.w, Category.assoc]⟩
      have hr1 := congrArg (· ≫ pullback.fst (p.app (op n))
        (G.map (homOfLE (Nat.le_succ n)).op)) hsqn.fac_right
      have hr2 := congrArg (· ≫ pullback.snd (p.app (op n))
        (G.map (homOfLE (Nat.le_succ n)).op)) hsqn.fac_right
      dsimp only [compMap, bot] at hr1 hr2
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at hr1
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd] at hr2
      exact ⟨hsqn.lift, ⟨hsqn.fac_left, hr2⟩, hr1⟩
    let build : (n : ℕ) →
        { l : B ⟶ F.obj (op n) //
          i ≫ l = t ≫ limit.π F (op n) ∧ l ≫ p.app (op n) = b ≫ limit.π G (op n) } :=
      Nat.rec base fun n prev ↦ ⟨(step n prev).1, (step n prev).2.1⟩
    have hcompat : ∀ n : ℕ,
        (build (n + 1)).1 ≫ F.map (homOfLE (Nat.le_succ n)).op = (build n).1 :=
      fun n ↦ (step n (build n)).2.2
    let cone : Cone F := towerConeOfSuccCompat (fun n ↦ (build n).1) hcompat
    refine ⟨⟨{
      l := limit.lift F cone
      fac_left := by
        apply limit.hom_ext
        rintro ⟨n⟩
        rw [Category.assoc, limit.lift_π]
        exact (build n).2.1
      fac_right := by
        apply limit.hom_ext
        rintro ⟨n⟩
        rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
        exact (build n).2.2
    }⟩⟩

/-- If every transition map in a sequential tower `F : ℕᵒᵖ ⥤ SSet` is a `QCatIsofibration`,
then the limit projection `limit F ⟶ F_0` is a `QCatIsofibration`. -/
theorem qcatIsofibration_limit_pi_zero
    (F : ℕᵒᵖ ⥤ SSet.{u})
    (hF : ∀ n : ℕ, QCatIsofibration (F.map (homOfLE (Nat.le_succ n)).op)) :
    QCatIsofibration (limit.π F (op 0)) where
  innerFibration := by
    rw [SSet.innerFibration_iff]
    intro A B i hi
    exact hasLiftingProperty_limit_pi_zero_of_tower F i fun n ↦
      (hF n).innerFibration.mem i hi
  liftEquivInterval :=
    hasLiftingProperty_limit_pi_zero_of_tower F equivalenceIntervalZeroInclusion.{u} fun n ↦
      (hF n).liftEquivInterval

/-- The limit in `SSet` of a sequential tower of quasicategories with `QCatIsofibration`
transition maps is a quasicategory. -/
theorem quasicategory_limit_of_qcatIsofibration_tower
    (F : ℕᵒᵖ ⥤ SSet.QCat.{u})
    (hF : ∀ n : ℕ, QCatIsofibration ((F.map (homOfLE (Nat.le_succ n)).op).hom)) :
    SSet.Quasicategory (limit (F ⋙ ObjectProperty.ι SSet.Quasicategory)) := by
  have : SSet.Quasicategory ((F ⋙ ObjectProperty.ι SSet.Quasicategory).obj (op 0)) :=
    (F.obj (op 0)).property
  have : SSet.InnerFibration (limit.π (F ⋙ ObjectProperty.ι SSet.Quasicategory) (op 0)) :=
    (qcatIsofibration_limit_pi_zero (F ⋙ ObjectProperty.ι SSet.Quasicategory) hF).innerFibration
  exact SSet.quasicategory_of_innerFibration
    (limit.π (F ⋙ ObjectProperty.ι SSet.Quasicategory) (op 0))

/-- The limit quasicategory of a `QCatIsofibration` tower `F : ℕᵒᵖ ⥤ SSet.QCat.{u}`. -/
def qcatTowerLimit (F : ℕᵒᵖ ⥤ SSet.QCat.{u})
    (hF : ∀ n : ℕ, QCatIsofibration ((F.map (homOfLE (Nat.le_succ n)).op).hom)) :
    SSet.QCat.{u} :=
  ⟨limit (F ⋙ ObjectProperty.ι SSet.Quasicategory),
    quasicategory_limit_of_qcatIsofibration_tower F hF⟩

/-- The morphism of limit quasicategories induced by a natural transformation `α : F ⟶ G`
between `QCatIsofibration` towers. -/
def qcatTowerLimitMap {F G : ℕᵒᵖ ⥤ SSet.QCat.{u}} (α : F ⟶ G)
    (hF : ∀ n : ℕ, QCatIsofibration ((F.map (homOfLE (Nat.le_succ n)).op).hom))
    (hG : ∀ n : ℕ, QCatIsofibration ((G.map (homOfLE (Nat.le_succ n)).op).hom)) :
    qcatTowerLimit F hF ⟶ qcatTowerLimit G hG :=
  ObjectProperty.homMk
    (limMap (CategoryTheory.Functor.whiskerRight α (ObjectProperty.ι SSet.Quasicategory)))

private lemma mono_equivalenceIntervalInclusion :
    Mono equivalenceIntervalInclusion.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y hxy
  apply SSet.stdSimplex.ext
  intro i
  have hobj : (CategoryTheory.nerveEquiv
      ((CategoryTheory.nerve EquivalenceInterval.{u}).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (equivalenceIntervalInclusion.app U x))) =
      (CategoryTheory.nerveEquiv
      ((CategoryTheory.nerve EquivalenceInterval.{u}).map
        (SimplexCategory.const ⦋0⦌ U.unop i).op (equivalenceIntervalInclusion.app U y))) := by
    rw [hxy]
  have hval : ∀ z : (Δ[1] : SSet.{u}).obj U,
      (CategoryTheory.nerveEquiv
        ((CategoryTheory.nerve EquivalenceInterval.{u}).map
          (SimplexCategory.const ⦋0⦌ U.unop i).op (equivalenceIntervalInclusion.app U z))) =
      if SSet.stdSimplex.asOrderHom z i = 0 then equivalenceIntervalZero.{u}
      else equivalenceIntervalOne.{u} := by
    intro z
    have hnat := NatTrans.naturality_apply equivalenceIntervalInclusion
      (SimplexCategory.const ⦋0⦌ U.unop i).op z
    rw [← hnat]
    by_cases hz : SSet.stdSimplex.asOrderHom z i = 0
    · simp only [hz, ↓reduceIte]
      have hz0 : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op z =
          stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro j
        rw [Fin.eq_zero j]
        exact hz
      rw [hz0]
      rfl
    · simp only [hz, ↓reduceIte]
      have hz1 : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op z =
          stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro j
        rw [Fin.eq_zero j]
        change SSet.stdSimplex.asOrderHom z i = 1
        generalize ha : SSet.stdSimplex.asOrderHom z i = a at hz ⊢
        fin_cases a
        · exact absurd rfl hz
        · rfl
      rw [hz1]
      rfl
  rw [hval x, hval y] at hobj
  change SSet.stdSimplex.asOrderHom x i = SSet.stdSimplex.asOrderHom y i
  generalize hx : SSet.stdSimplex.asOrderHom x i = ax at hobj ⊢
  generalize hy : SSet.stdSimplex.asOrderHom y i = ay at hobj ⊢
  fin_cases ax <;> fin_cases ay
  · rfl
  · exact False.elim (by cases hobj)
  · exact False.elim (by cases hobj)
  · rfl

/-- Any trivial fibration (`(monomorphisms SSet.{u}).rlp`) between quasicategories is a
bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_monomorphisms_rlp
    {E B : SSet.QCat.{u}} (p : E ⟶ B)
    (hp : (monomorphisms SSet.{u}).rlp p.hom) :
    IsBicategoricalEquivalence p := by
  let _ : SSet.Quasicategory E.obj := E.property
  let _ : SSet.Quasicategory B.obj := B.property
  let s : B ⟶ E := ObjectProperty.homMk (sectionOfMonoRLP p.hom hp)
  have hsp : s ≫ p = 𝟙 B := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact sectionOfMonoRLP_comp p.hom hp
  let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
  have : Mono equivalenceIntervalInclusion.{u} := mono_equivalenceIntervalInclusion
  let incl : (∂Δ[1] : SSet.{u}) ⊗ E.obj ⟶ J ⊗ E.obj :=
    ((SSet.boundary 1).ι ≫ equivalenceIntervalInclusion.{u}) ▷ E.obj
  have : Mono incl := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    rw [mono_iff_injective]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    have hinj : Function.Injective
        (((SSet.boundary 1).ι ≫ equivalenceIntervalInclusion.{u}).app U) :=
      (mono_iff_injective _).1
        ((NatTrans.mono_iff_mono_app _).1 (mono_comp _ _) U)
    exact Prod.ext (hinj h1) h2
  let topMap : (∂Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj :=
    { app := fun U ↦ TypeCat.ofHom fun z ↦
        if SSet.stdSimplex.asOrderHom z.1.val 0 = 0 then (p.hom ≫ s.hom).app U z.2
        else z.2
      naturality := fun {U V} f ↦ by
        apply ConcreteCategory.hom_ext; intro z
        have hconst := boundaryOne_const_asOrderHom z.1 (f.unop.toOrderHom 0)
        change (if SSet.stdSimplex.asOrderHom z.1.val (f.unop.toOrderHom 0) = 0 then
            (p.hom ≫ s.hom).app V (E.obj.map f z.2) else E.obj.map f z.2) =
          E.obj.map f (if SSet.stdSimplex.asOrderHom z.1.val 0 = 0 then
            (p.hom ≫ s.hom).app U z.2 else z.2)
        rw [hconst]
        by_cases h0 : SSet.stdSimplex.asOrderHom z.1.val 0 = 0
        · simp only [h0, ↓reduceIte]
          exact NatTrans.naturality_apply (p.hom ≫ s.hom) f z.2
        · simp only [h0, ↓reduceIte] }
  let botMap : J ⊗ E.obj ⟶ B.obj := CartesianMonoidalCategory.snd J E.obj ≫ p.hom
  have hsq : CommSq topMap incl p.hom botMap := by
    constructor
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
    change p.hom.app U (if SSet.stdSimplex.asOrderHom z.1.val 0 = 0 then
        (p.hom ≫ s.hom).app U z.2 else z.2) = p.hom.app U z.2
    by_cases h0 : SSet.stdSimplex.asOrderHom z.1.val 0 = 0
    · simp only [h0, ↓reduceIte]
      have hpsp : (p.hom ≫ s.hom) ≫ p.hom = p.hom := by
        change (p.hom ≫ sectionOfMonoRLP p.hom hp) ≫ p.hom = p.hom
        rw [Category.assoc, sectionOfMonoRLP_comp p.hom hp, Category.comp_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hpsp U) z.2
    · simp only [h0, ↓reduceIte]
  have : HasLiftingProperty incl p.hom := hp incl (monomorphisms.infer_property incl)
  let HJ : J ⊗ E.obj ⟶ E.obj := hsq.lift
  let HJcurry : J ⟶ (ihom E.obj).obj E.obj :=
    MonoidalClosed.curry ((β_ E.obj J).hom ≫ HJ)
  let H : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E.obj :=
    (equivalenceIntervalInclusion.{u} ▷ E.obj) ≫ HJ
  have hH0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ H =
      (p ≫ s).hom := by
    have hbd0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫
        (equivalenceIntervalInclusion.{u} ▷ E.obj) =
      CartesianMonoidalCategory.lift
        (SSet.const ((SSet.boundary.ι (1 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌))))
        (𝟙 E.obj) ≫ incl := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply Prod.ext
      · rfl
      · rfl
    rw [← Category.assoc, hbd0, Category.assoc, hsq.fac_left]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if (0 : Fin 2) = 0 then (p.hom ≫ s.hom).app U x else x) = (p.hom ≫ s.hom).app U x
    simp
  have hH1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ H =
      𝟙 E.obj := by
    have hbd1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫
        (equivalenceIntervalInclusion.{u} ▷ E.obj) =
      CartesianMonoidalCategory.lift
        (SSet.const ((SSet.boundary.ι (0 : Fin 2)).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌))))
        (𝟙 E.obj) ≫ incl := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
      apply Prod.ext
      · rfl
      · rfl
    rw [← Category.assoc, hbd1, Category.assoc, hsq.fac_left]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if (1 : Fin 2) = 0 then (p.hom ≫ s.hom).app U x else x) = x
    simp
  have hRestr_src :
      ((ihom E.obj).obj E.obj).δ (1 : Fin 2) (equivalenceIntervalRestriction HJcurry) =
      SSet.unitHomEquiv ((ihom E.obj).obj E.obj) (MonoidalClosed.curry' (p ≫ s).hom) := by
    apply (SSet.unitHomEquiv ((ihom E.obj).obj E.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH0 U) x
  have hRestr_tgt :
      ((ihom E.obj).obj E.obj).δ (0 : Fin 2) (equivalenceIntervalRestriction HJcurry) =
      SSet.unitHomEquiv ((ihom E.obj).obj E.obj) (MonoidalClosed.curry' (𝟙 E : E ⟶ E).hom) := by
    apply (SSet.unitHomEquiv ((ihom E.obj).obj E.obj)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH1 U) x
  let e : SSet.Edge
      (SSet.unitHomEquiv ((ihom E.obj).obj E.obj) (MonoidalClosed.curry' (p ≫ s).hom))
      (SSet.unitHomEquiv ((ihom E.obj).obj E.obj) (MonoidalClosed.curry' (𝟙 E : E ⟶ E).hom)) :=
    SSet.Edge.castEndpoints hRestr_src.symm hRestr_tgt.symm
      (SSet.Edge.mk' (equivalenceIntervalRestriction HJcurry))
  have he : EdgeIsEquivalence e :=
    (equivalenceIntervalRestriction_isEquivalence HJcurry).castEndpoints _ _
  let _ : Category (E ⟶ E) := SSet.QCat.bicategory.homCategory E E
  let _ : Category (B ⟶ B) := SSet.QCat.bicategory.homCategory B B
  let unit : 𝟙 E ≅ p ≫ s :=
    (twoIsoOfInternalHomEquivalenceEdge (f := p ≫ s) (g := 𝟙 E) e he).symm
  let counit : s ≫ p ≅ 𝟙 B := eqToIso hsp
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit unit counit, rfl⟩

/-- If `α : F ⟶ G` is a morphism of `QCatIsofibration` towers such that `α_0` and every pullback
comparison map `F_{n+1} ⟶ F_n ×_{G_n} G_{n+1}` are trivial fibrations (`(monomorphisms SSet).rlp`),
then `qcatTowerLimitMap α hF hG` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_limit_of_trivialFibration_tower
    {F G : ℕᵒᵖ ⥤ SSet.QCat.{u}} (α : F ⟶ G)
    (hF : ∀ n : ℕ, QCatIsofibration ((F.map (homOfLE (Nat.le_succ n)).op).hom))
    (hG : ∀ n : ℕ, QCatIsofibration ((G.map (homOfLE (Nat.le_succ n)).op).hom))
    (hα0 : (monomorphisms SSet.{u}).rlp (α.app (op 0)).hom)
    (hstep : ∀ n : ℕ,
      (monomorphisms SSet.{u}).rlp
        (pullback.lift ((F.map (homOfLE (Nat.le_succ n)).op).hom) ((α.app (op (n + 1))).hom)
          ((CategoryTheory.Functor.whiskerRight α (ObjectProperty.ι SSet.Quasicategory)).naturality
            (homOfLE (Nat.le_succ n)).op))) :
    IsBicategoricalEquivalence (qcatTowerLimitMap α hF hG) := by
  apply isBicategoricalEquivalence_of_monomorphisms_rlp
  intro A B i hi
  exact hasLiftingProperty_limMap_of_pullbackComparison_tower
    (CategoryTheory.Functor.whiskerRight α (ObjectProperty.ι SSet.Quasicategory))
    i (hα0 i hi) (fun n ↦ hstep n i hi)

end QCatIsofibrationTowerLimit

/-! ## Section 2: Horizontal skeletal filtration of a bisimplicial set's diagonal -/

section BisimplicialHorizontalSkeleton

/-- The diagonal simplicial set `diag(X)_n = (X_n)_n` of a bisimplicial set
`X : SimplexCategoryᵒᵖ ⥤ SSet.{u}`. -/
def bisimplicialDiag (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj Δ := (X.obj Δ).obj Δ
  map {Δ₁ Δ₂} f := (X.map f).app Δ₁ ≫ (X.obj Δ₂).map f
  map_id Δ := by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      CategoryTheory.Functor.map_id]
  map_comp {Δ₁ Δ₂ Δ₃} f g := by
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
      Category.assoc, ← Category.assoc ((X.map g).app Δ₁),
      ← NatTrans.naturality (X.map g) f]
    simp only [Category.assoc]

/-- Functoriality of `bisimplicialDiag` on morphisms of bisimplicial sets. -/
def bisimplicialDiagMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y) :
    bisimplicialDiag X ⟶ bisimplicialDiag Y where
  app Δ := (φ.app Δ).app Δ
  naturality {Δ₁ Δ₂} g := by
    dsimp only [bisimplicialDiag]
    rw [Category.assoc, NatTrans.naturality (φ.app Δ₂) g, ← Category.assoc,
      ← NatTrans.comp_app, NatTrans.naturality φ g, NatTrans.comp_app, Category.assoc]

/-- The horizontal simplicial set at fixed vertical degree `m`: `⦋k⦌ ↦ (X_k)_m`. -/
def horizLevel (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (m : ℕ) : SSet.{u} where
  obj Δ := (X.obj Δ) _⦋m⦌
  map f := (X.map f).app (op ⦋m⦌)
  map_id Δ := by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app]

/-- The horizontal `n`-skeleton `horizSk X n` of `bisimplicialDiag X`: an `m`-simplex belongs to
`horizSk X n` iff it lies in the horizontal image of `(X_k)_m` for some `k < n`. -/
def horizSk (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    ℕ →o (bisimplicialDiag X).Subcomplex where
  toFun n :=
    { obj := fun Δ ↦
        { x : (bisimplicialDiag X).obj Δ |
          ∃ (k : ℕ) (_ : k < n) (f : Δ.unop ⟶ ⦋k⦌) (y : (X.obj (op ⦋k⦌)).obj Δ),
            x = (X.map f.op).app Δ y }
      map := fun {Δ₁ Δ₂} g x hx ↦ by
        rcases hx with ⟨k, hk, f, y, rfl⟩
        refine ⟨k, hk, g.unop ≫ f, (X.obj (op ⦋k⦌)).map g y, ?_⟩
        change ((X.obj Δ₂).map g) (((X.map g).app Δ₁) (((X.map f.op).app Δ₁) y)) = _
        have h1 : ((X.map g).app Δ₁) (((X.map f.op).app Δ₁) y) =
            (X.map (g.unop ≫ f).op).app Δ₁ y := by
          rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]
          rfl
        rw [h1]
        exact (NatTrans.naturality_apply (X.map (g.unop ≫ f).op) g y).symm }
  monotone' n₁ n₂ h Δ x hx := by
    rcases hx with ⟨k, hk, f, y, rfl⟩
    exact ⟨k, lt_of_lt_of_le hk h, f, y, rfl⟩

@[simp]
lemma horizSk_zero (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : horizSk X 0 = ⊥ := by
  ext Δ x
  simp only [horizSk, OrderHom.coe_mk, Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, _⟩
  exact Nat.not_lt_zero k hk

lemma iSup_horizSk (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    ⨆ (n : ℕ), horizSk X n = ⊤ := by
  apply le_antisymm le_top
  intro Δ x _
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨Δ.unop.len + 1, Δ.unop.len, Nat.lt_succ_self _, 𝟙 Δ.unop, x, ?_⟩
  rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

/-- Functoriality of `horizSk` on a morphism `φ : X ⟶ Y` of bisimplicial sets. -/
def horizSkMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y) (n : ℕ) :
    (horizSk X n : SSet.{u}) ⟶ (horizSk Y n : SSet.{u}) :=
  SSet.Subcomplex.lift ((horizSk X n).ι ≫ bisimplicialDiagMap φ) (by
    rintro Δ _ ⟨⟨x, k, hk, f, y, rfl⟩, rfl⟩
    refine ⟨k, hk, f, (φ.app (op ⦋k⦌)).app Δ y, ?_⟩
    change ((φ.app Δ).app Δ) (((X.map f.op).app Δ) y) =
      ((Y.map f.op).app Δ) (((φ.app (op ⦋k⦌)).app Δ) y)
    have hnat := NatTrans.congr_app (φ.naturality f.op) Δ
    exact ConcreteCategory.congr_hom hnat y)

lemma horizSkMap_comp_ι {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y) (n : ℕ) :
    horizSkMap φ n ≫ (horizSk Y n).ι = (horizSk X n).ι ≫ bisimplicialDiagMap φ :=
  SSet.Subcomplex.lift_ι _ _

lemma horizSkMap_compat {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (φ : X ⟶ Y) (n : ℕ) :
    SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n)) ≫ horizSkMap φ (n + 1) =
      horizSkMap φ n ≫ SSet.Subcomplex.homOfLE ((horizSk Y).monotone (Nat.le_succ n)) := by
  apply (cancel_mono (horizSk Y (n + 1)).ι).1
  rw [Category.assoc, horizSkMap_comp_ι, Category.assoc, SSet.Subcomplex.homOfLE_ι,
    horizSkMap_comp_ι, ← Category.assoc, SSet.Subcomplex.homOfLE_ι]

/-- The `n`-th horizontal latching subcomplex `L_n X ⊆ X_n`, consisting of horizontally degenerate
`n`-simplices (images of `X_k` for `k < n`). -/
def horizLatching (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    (X.obj (op ⦋n⦌)).Subcomplex where
  obj Δ :=
    { y : (X.obj (op ⦋n⦌)).obj Δ |
      ∃ (k : ℕ) (_ : k < n) (σ : ⦋n⦌ ⟶ ⦋k⦌) (z : (X.obj (op ⦋k⦌)).obj Δ),
        y = (X.map σ.op).app Δ z }
  map {Δ₁ Δ₂} g y hy := by
    rcases hy with ⟨k, hk, σ, z, rfl⟩
    refine ⟨k, hk, σ, (X.obj (op ⦋k⦌)).map g z, ?_⟩
    exact (NatTrans.naturality_apply (X.map σ.op) g z).symm

lemma mem_horizLatching_iff_mem_degenerate
    (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n m : ℕ) (y : (X.obj (op ⦋n⦌)) _⦋m⦌) :
    y ∈ (horizLatching X n).obj (op ⦋m⦌) ↔ y ∈ (horizLevel X m).degenerate n := by
  constructor
  · rintro ⟨k, hk, σ, z, rfl⟩
    exact ⟨k, hk, σ, z, rfl⟩
  · rintro ⟨k, hk, σ, z, hz⟩
    exact ⟨k, hk, σ, z, hz.symm⟩

/-- The canonical attaching map `Δ[n] ⊗ X_n ⟶ horizSk X (n + 1)` sending `(f, y)` to `X(f)(y)`. -/
def horizAttachMap (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    (Δ[n] : SSet.{u}) ⊗ (X.obj (op ⦋n⦌)) ⟶ (horizSk X (n + 1) : SSet.{u}) where
  app Δ := TypeCat.ofHom fun p ↦
    ⟨(X.map (SSet.stdSimplex.objEquiv p.1).op).app Δ p.2,
      ⟨n, Nat.lt_succ_self n, SSet.stdSimplex.objEquiv p.1, p.2, rfl⟩⟩
  naturality {Δ₁ Δ₂} g := by
    apply ConcreteCategory.hom_ext; intro p
    apply Subtype.ext
    change ((X.map (g.unop ≫ SSet.stdSimplex.objEquiv p.1).op).app Δ₂)
        (((X.obj (op ⦋n⦌)).map g) p.2) =
      ((X.obj Δ₂).map g) (((X.map g).app Δ₁)
        (((X.map (SSet.stdSimplex.objEquiv p.1).op).app Δ₁) p.2))
    have h1 : ((X.map g).app Δ₁) (((X.map (SSet.stdSimplex.objEquiv p.1).op).app Δ₁) p.2) =
        (X.map (g.unop ≫ SSet.stdSimplex.objEquiv p.1).op).app Δ₁ p.2 := by
      rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]; rfl
    rw [h1]
    exact NatTrans.naturality_apply (X.map (g.unop ≫ SSet.stdSimplex.objEquiv p.1).op) g p.2

/-- The Reedy latching-boundary subcomplex `(∂Δ[n] ⊗ X_n) ∪ (Δ[n] ⊗ L_n X) ⊆ Δ[n] ⊗ X_n`. -/
def horizAttachUnion (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⊗ (X.obj (op ⦋n⦌))).Subcomplex where
  obj Δ :=
    { p | p.1 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj Δ ∨
          p.2 ∈ (horizLatching X n).obj Δ }
  map {Δ₁ Δ₂} g p hp := by
    rcases hp with hp1 | hp2
    · exact Or.inl ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map g hp1)
    · exact Or.inr ((horizLatching X n).map g hp2)

lemma horizAttachMap_mem_horizSk_of_mem_union
    (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) (Δ : SimplexCategoryᵒᵖ)
    (p : ((Δ[n] : SSet.{u}) ⊗ (X.obj (op ⦋n⦌))).obj Δ)
    (hp : p ∈ (horizAttachUnion X n).obj Δ) :
    ((horizAttachMap X n).app Δ p).1 ∈ (horizSk X n).obj Δ := by
  rcases hp with hp1 | hp2
  · -- `p.1 ∈ ∂Δ[n]`, so `f = objEquiv p.1 : Δ.unop ⟶ ⦋n⦌` is not an epi, hence factors through `⦋k⦌` with `k < n`
    let f : Δ.unop ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv p.1
    have hnotEpi : ¬ Epi f := by
      intro hepi
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range p.1).1 hp1
      obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective.1 hepi) j
      exact hj ⟨i, hi⟩
    have hlt : (image f).len < n := by
      have hle : (image f).len ≤ n := SimplexCategory.len_le_of_mono (image.ι f)
      refine lt_of_le_of_ne hle fun heq ↦ hnotEpi ?_
      have : Epi (image.ι f) := by
        rw [SimplexCategory.epi_iff_surjective]
        have hinj : Function.Injective (image.ι f).toOrderHom :=
          SimplexCategory.mono_iff_injective.1 inferInstance
        exact (Finite.injective_iff_surjective_of_equiv
          (Fin.castOrderIso (congrArg (· + 1) heq)).toEquiv).1 hinj
      rw [← image.fac f]
      infer_instance
    let y : (X.obj (op ⦋n⦌)).obj Δ := p.2
    refine ⟨(image f).len, hlt, factorThruImage f,
      (X.map (image.ι f).op).app Δ y, ?_⟩
    have hcomp : X.map f.op = X.map (image.ι f).op ≫ X.map (factorThruImage f).op := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, image.fac f]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp Δ) y
  · rcases hp2 with ⟨k, hk, σ, z, hσ⟩
    refine ⟨k, hk, SSet.stdSimplex.objEquiv p.1 ≫ σ, z, ?_⟩
    have hcomp : (X.map (SSet.stdSimplex.objEquiv p.1 ≫ σ).op).app Δ z =
        (X.map (SSet.stdSimplex.objEquiv p.1).op).app Δ ((X.map σ.op).app Δ z) := by
      rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]; rfl
    exact (congrArg ((X.map (SSet.stdSimplex.objEquiv p.1).op).app Δ) hσ).trans hcomp.symm

/-- The restriction of `horizAttachMap X n` to `horizAttachUnion X n`, landing in `horizSk X n`. -/
def horizAttachUnionMap (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    (horizAttachUnion X n : SSet.{u}) ⟶ (horizSk X n : SSet.{u}) where
  app Δ := TypeCat.ofHom fun p ↦
    ⟨((horizAttachMap X n).app Δ p.1).1,
      horizAttachMap_mem_horizSk_of_mem_union X n Δ p.1 p.2⟩
  naturality {Δ₁ Δ₂} g := by
    apply ConcreteCategory.hom_ext; intro p
    apply Subtype.ext
    change ((X.map (g.unop ≫ SSet.stdSimplex.objEquiv p.1.1).op).app Δ₂)
        (((X.obj (op ⦋n⦌)).map g) p.1.2) =
      ((X.obj Δ₂).map g) (((X.map g).app Δ₁)
        (((X.map (SSet.stdSimplex.objEquiv p.1.1).op).app Δ₁) p.1.2))
    have h1 : ((X.map g).app Δ₁) (((X.map (SSet.stdSimplex.objEquiv p.1.1).op).app Δ₁) p.1.2) =
        (X.map (g.unop ≫ SSet.stdSimplex.objEquiv p.1.1).op).app Δ₁ p.1.2 := by
      rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]; rfl
    rw [h1]
    exact NatTrans.naturality_apply (X.map (g.unop ≫ SSet.stdSimplex.objEquiv p.1.1).op) g p.1.2

/-- Exact Reedy latching pushout square in `SSet.{u}`: `horizSk X (n + 1)` is the pushout of
`horizSk X n` and `Δ[n] ⊗ X_n` along `horizAttachUnion X n = (∂Δ[n] ⊗ X_n) ∪ (Δ[n] ⊗ L_n X)`. -/
theorem horizSk_isPushout (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    IsPushout
      (horizAttachUnion X n).ι
      (horizAttachUnionMap X n)
      (horizAttachMap X n)
      (SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n))) := by
  classical
  have hcomm : (horizAttachUnion X n).ι ≫ horizAttachMap X n =
      horizAttachUnionMap X n ≫ SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n)) := by
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    rfl
  -- Helper: for any `x ∈ horizSk X (n + 1)` not in `horizSk X n`, `exists_nonDegenerate`
  -- produces a unique `(e, y)` with `e : ⦋m⦌ ⟶ ⦋n⦌` epi and `y` nondegenerate of dim `n`.
  have hunique : ∀ (m : ℕ) (x : (bisimplicialDiag X) _⦋m⦌),
      x ∈ (horizSk X (n + 1)).obj (op ⦋m⦌) →
      x ∉ (horizSk X n).obj (op ⦋m⦌) →
      ∃ (e : ⦋m⦌ ⟶ ⦋n⦌) (_ : Epi e) (y : (horizLevel X m).nonDegenerate n),
        x = (X.map e.op).app (op ⦋m⦌) y.1 := by
    intro m x hx1 hxn
    obtain ⟨k, e, he, y, hy⟩ := (horizLevel X m).exists_nonDegenerate x
    have hkn : k = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxn ⟨k, hlt, e, y.1, hy⟩
      · rcases hx1 with ⟨k', hk', f', z', hz'⟩
        have hmem : x ∈ ((horizLevel X m).skeleton (n + 1)).obj (op ⦋m⦌) := by
          rw [hz']
          exact ((horizLevel X m).skeleton (n + 1)).map f'.op
            ((horizLevel X m).mem_skeleton z' hk')
        have : IsSplitEpi e := isSplitEpi_of_epi e
        have hmemy : y.1 ∈ ((horizLevel X m).skeleton (n + 1)).obj (op ⦋k⦌) := by
          have : (horizLevel X m).map (section_ e).op x = y.1 := by
            rw [hy, ← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
              CategoryTheory.Functor.map_id]; rfl
          rw [← this]
          exact ((horizLevel X m).skeleton (n + 1)).map (section_ e).op hmem
        have hlt' := ((horizLevel X m).mem_skeleton_obj_iff_of_nonDegenerate y (n + 1)).1 hmemy
        omega
    subst hkn
    exact ⟨e, he, y, hy⟩
  let descApp : ∀ (s : PushoutCocone (horizAttachUnion X n).ι (horizAttachUnionMap X n))
      (Δ : SimplexCategoryᵒᵖ),
      (horizSk X (n + 1) : SSet.{u}).obj Δ ⟶ s.pt.obj Δ := fun s Δ ↦
    TypeCat.ofHom fun x ↦
      if hx : x.1 ∈ (horizSk X n).obj Δ then
        s.inr.app Δ ⟨x.1, hx⟩
      else
        let h := hunique Δ.unop.len x.1 x.2 hx
        let e : Δ.unop ⟶ ⦋n⦌ := h.choose
        let y : (X.obj (op ⦋n⦌)).obj Δ := h.choose_spec.choose_spec.choose.1
        s.inl.app Δ (SSet.stdSimplex.objEquiv.symm e, y)
  have hfac_inr : ∀ (s : PushoutCocone (horizAttachUnion X n).ι (horizAttachUnionMap X n))
      (Δ : SimplexCategoryᵒᵖ) (x : (horizSk X n : SSet.{u}).obj Δ),
      descApp s Δ ⟨x.1, (horizSk X).monotone (Nat.le_succ n) Δ x.2⟩ = s.inr.app Δ x := by
    intro s Δ x
    change (if hx : x.1 ∈ (horizSk X n).obj Δ then s.inr.app Δ ⟨x.1, hx⟩ else _) = s.inr.app Δ x
    simp only [x.2, ↓reduceDIte]; rfl
  have hfac_inl : ∀ (s : PushoutCocone (horizAttachUnion X n).ι (horizAttachUnionMap X n))
      (Δ : SimplexCategoryᵒᵖ)
      (p : ((Δ[n] : SSet.{u}) ⊗ (X.obj (op ⦋n⦌))).obj Δ),
      descApp s Δ ((horizAttachMap X n).app Δ p) = s.inl.app Δ p := by
    intro s Δ p
    by_cases hp : p ∈ (horizAttachUnion X n).obj Δ
    · have hmem : ((horizAttachMap X n).app Δ p).1 ∈ (horizSk X n).obj Δ :=
        horizAttachMap_mem_horizSk_of_mem_union X n Δ p hp
      change (if hx : ((horizAttachMap X n).app Δ p).1 ∈ (horizSk X n).obj Δ then
        s.inr.app Δ ⟨_, hx⟩ else _) = s.inl.app Δ p
      simp only [hmem, ↓reduceDIte]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) ⟨p, hp⟩).symm
    · have hnot_bd : p.1 ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj Δ := fun h ↦ hp (Or.inl h)
      have hnot_lat : p.2 ∉ (horizLatching X n).obj Δ := fun h ↦ hp (Or.inr h)
      have hepi : Epi (SSet.stdSimplex.objEquiv p.1) := by
        rw [SimplexCategory.epi_iff_surjective]
        intro j
        by_contra hj
        exact hnot_bd ((SSet.mem_boundary_iff_notMem_range p.1).2 ⟨j, fun ⟨i, hi⟩ ↦ hj ⟨i, hi⟩⟩)
      have hnd : p.2 ∈ (horizLevel X Δ.unop.len).nonDegenerate n := by
        rw [SSet.mem_nonDegenerate_iff_notMem_degenerate,
          ← mem_horizLatching_iff_mem_degenerate]
        exact hnot_lat
      have hnot : ((horizAttachMap X n).app Δ p).1 ∉ (horizSk X n).obj Δ := by
        intro hmem
        have hskel : ((horizAttachMap X n).app Δ p).1 ∈
            ((horizLevel X Δ.unop.len).skeleton n).obj (op ⦋Δ.unop.len⦌) := by
          rcases hmem with ⟨k, hk, f, z, hz⟩
          rw [hz]
          exact ((horizLevel X Δ.unop.len).skeleton n).map f.op
            ((horizLevel X Δ.unop.len).mem_skeleton z hk)
        have : IsSplitEpi (SSet.stdSimplex.objEquiv p.1) := isSplitEpi_of_epi _
        have hmemp2 : p.2 ∈ ((horizLevel X Δ.unop.len).skeleton n).obj (op ⦋n⦌) := by
          have : (horizLevel X Δ.unop.len).map (section_ (SSet.stdSimplex.objEquiv p.1)).op
              ((horizAttachMap X n).app Δ p).1 = p.2 := by
            change (horizLevel X Δ.unop.len).map (section_ (SSet.stdSimplex.objEquiv p.1)).op
                ((horizLevel X Δ.unop.len).map (SSet.stdSimplex.objEquiv p.1).op p.2) = p.2
            rw [← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
              CategoryTheory.Functor.map_id]; rfl
          rw [← this]
          exact ((horizLevel X Δ.unop.len).skeleton n).map
            (section_ (SSet.stdSimplex.objEquiv p.1)).op hskel
        have hlt := ((horizLevel X Δ.unop.len).mem_skeleton_obj_iff_of_nonDegenerate
          ⟨p.2, hnd⟩ n).1 hmemp2
        exact Nat.lt_irrefl n hlt
      change (if hx : ((horizAttachMap X n).app Δ p).1 ∈ (horizSk X n).obj Δ then _ else _) =
        s.inl.app Δ p
      simp only [hnot, ↓reduceDIte]
      let h := hunique Δ.unop.len ((horizAttachMap X n).app Δ p).1
        ((horizAttachMap X n).app Δ p).2 hnot
      have : Epi h.choose := h.choose_spec.choose
      let hy2 := h.choose_spec.choose_spec.choose
      have hxeq : ((horizAttachMap X n).app Δ p).1 =
          (horizLevel X Δ.unop.len).map h.choose.op hy2.1 :=
        h.choose_spec.choose_spec.choose_spec
      have hy_eq : hy2.1 = p.2 :=
        congrArg Subtype.val
          ((horizLevel X Δ.unop.len).unique_nonDegenerate_simplex
            ((horizAttachMap X n).app Δ p).1 h.choose hy2 hxeq
            (SSet.stdSimplex.objEquiv p.1) ⟨p.2, hnd⟩ rfl)
      have he_eq : h.choose = SSet.stdSimplex.objEquiv p.1 :=
        (horizLevel X Δ.unop.len).unique_nonDegenerate_map
          ((horizAttachMap X n).app Δ p).1 h.choose hy2 hxeq
          (SSet.stdSimplex.objEquiv p.1) ⟨p.2, hnd⟩ rfl
      have hpair : (SSet.stdSimplex.objEquiv.symm h.choose, hy2.1) = p := by
        apply Prod.ext
        · rw [he_eq, Equiv.symm_apply_apply]
        · exact hy_eq
      exact congrArg (s.inl.app Δ) hpair
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    refine
      { app := descApp s
        naturality := fun {Δ₁ Δ₂} g ↦ by
          apply ConcreteCategory.hom_ext; intro x
          by_cases hx : x.1 ∈ (horizSk X n).obj Δ₁
          · have h1 := hfac_inr s Δ₁ ⟨x.1, hx⟩
            have h2 := hfac_inr s Δ₂ ((horizSk X n : SSet.{u}).map g ⟨x.1, hx⟩)
            change descApp s Δ₂ ⟨((horizSk X n : SSet.{u}).map g ⟨x.1, hx⟩).1, _⟩ =
              s.pt.map g (descApp s Δ₁ ⟨x.1, _⟩)
            rw [h1, ← NatTrans.naturality_apply s.inr g ⟨x.1, hx⟩]
            exact h2
          · let h := hunique Δ₁.unop.len x.1 x.2 hx
            let p : ((Δ[n] : SSet.{u}) ⊗ (X.obj (op ⦋n⦌))).obj Δ₁ :=
              (SSet.stdSimplex.objEquiv.symm h.choose, h.choose_spec.choose_spec.choose.1)
            have hpx : (horizAttachMap X n).app Δ₁ p = x := by
              apply Subtype.ext
              change (X.map (SSet.stdSimplex.objEquiv.{u}
                (SSet.stdSimplex.objEquiv.{u}.symm h.choose)).op).app
                Δ₁ h.choose_spec.choose_spec.choose.1 = x.1
              rw [Equiv.apply_symm_apply SSet.stdSimplex.objEquiv.{u}]
              exact h.choose_spec.choose_spec.choose_spec.symm
            rw [← hpx]
            change descApp s Δ₂ ((horizSk X (n + 1) : SSet.{u}).map g ((horizAttachMap X n).app Δ₁ p)) =
              s.pt.map g (descApp s Δ₁ ((horizAttachMap X n).app Δ₁ p))
            rw [← NatTrans.naturality_apply (horizAttachMap X n) g p,
              hfac_inl s Δ₂ _, hfac_inl s Δ₁ p, NatTrans.naturality_apply s.inl g p] }
  · intro s
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    exact hfac_inl s Δ p
  · intro s
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    exact hfac_inr s Δ x
  · intro s m hml hmr
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    by_cases hx : x.1 ∈ (horizSk X n).obj Δ
    · have hx' : (SSet.Subcomplex.homOfLE ((horizSk X).monotone (Nat.le_succ n))).app Δ ⟨x.1, hx⟩ = x := rfl
      rw [← hx']
      have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hmr Δ) ⟨x.1, hx⟩
      exact hm.trans (hfac_inr s Δ ⟨x.1, hx⟩).symm
    · let h := hunique Δ.unop.len x.1 x.2 hx
      let p : ((Δ[n] : SSet.{u}) ⊗ (X.obj (op ⦋n⦌))).obj Δ :=
        (SSet.stdSimplex.objEquiv.symm h.choose, h.choose_spec.choose_spec.choose.1)
      have hpx : (horizAttachMap X n).app Δ p = x := by
        apply Subtype.ext
        change (X.map (SSet.stdSimplex.objEquiv.{u}
          (SSet.stdSimplex.objEquiv.{u}.symm h.choose)).op).app
          Δ h.choose_spec.choose_spec.choose.1 = x.1
        rw [Equiv.apply_symm_apply SSet.stdSimplex.objEquiv.{u}]
        exact h.choose_spec.choose_spec.choose_spec.symm
      rw [← hpx]
      have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hml Δ) p
      exact hm.trans (hfac_inl s Δ p).symm

end BisimplicialHorizontalSkeleton

end LeanLCAExactChallenge.Infinity
