/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGBaseChangeRecognitionWire
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationFiberwiseEquiv
import LeanLCAExactChallenge.Infinity.QCatMonoPushoutLimitGluing
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.QCatUniversalReflection
import LeanLCAExactChallenge.Infinity.JoyalSpecialOuterHornDuality
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparisonBridge

/-!
# Fiberwise-to-total bicategorical equivalence for Cartesian fibrations and `pStarProd`

This module proves:
1. The general fiberwise-to-total bicategorical equivalence recognition theorem for maps
   `F : E₁ ⟶ E₂` over a quasicategory `B` between inner fibrations equipped with Cartesian lifts
   preserved by `F` (`isBicategoricalEquivalence_of_fiberwise_cartesian`, Lurie HTT 2.4.4.4),
   together with its dual for coCartesian edges.
2. Application to the dependent product projections `pStarProdProj` and `pStarProdMarkedProj`:
   fiber identifications `(pStarProd p Q)_b ≅ Fun(E_b, Q)` and
   `(pStarProdMarked W p Q)_b ≅ Fun_{W_b}(E_b, Q)`, inner-fibration inheritance for
   `pStarProdMarkedProj`, fiberwise-to-total bicategorical equivalence for `pStarProdPrecomp` and
   its marked restriction, and the unconditional `LeftFibration` case.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.FiberwisePStarProd

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped MonoidalCategory MonoidalClosed

/-! ## Section 1: Cartesian edges, full subcomplexes, and fiberwise essential surjectivity -/

/-- A `1`-simplex `u : E _⦋1⦌` is **`p`-Cartesian** along `p : E ⟶ B` if every right outer horn
`Λ[n + 2, n + 2] ⟶ E` over `Δ[n + 2] ⟶ B` (`n ≥ 0`) whose trailing edge `Δ{n + 1, n + 2}` is `u`
admits a diagonal lift `Δ[n + 2] ⟶ E` over `B`. -/
def IsCartesianEdge {E B : SSet.{u}} (p : E ⟶ B) (u : E _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ E)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B),
    f ≫ p = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g →
    specialRightHornEdge f = u →
    ∃ l : (Δ[n + 2] : SSet.{u}) ⟶ E,
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ l = f ∧ l ≫ p = g

/-- Stability of `p`-Cartesian edges under pullback. -/
theorem IsCartesianEdge.of_pullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) {u : P _⦋1⦌}
    (hu : IsCartesianEdge p (snd.app (op ⦋1⦌) u)) :
    IsCartesianEdge fst u := by
  intro n f h hcomm hedge
  have hcomm' : (f ≫ snd) ≫ p =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ (h ≫ g) := by
    rw [Category.assoc, ← hpb.w, ← Category.assoc, hcomm, Category.assoc]
  have hedge' : specialRightHornEdge (f ≫ snd) = snd.app (op ⦋1⦌) u := by
    unfold specialRightHornEdge
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (snd.app (op ⦋1⦌)) hedge
  obtain ⟨lB, hlB1, hlB2⟩ := hu n (f ≫ snd) (h ≫ g) hcomm' hedge'
  refine ⟨hpb.lift h lB hlB2.symm, ?_, hpb.lift_fst h lB hlB2.symm⟩
  apply hpb.hom_ext
  · rw [Category.assoc, hpb.lift_fst, hcomm]
  · rw [Category.assoc, hpb.lift_snd, hlB1]

/-- A subcomplex `S : SSet.Subcomplex E` is **full** (vertex-determined) if membership of a simplex
is determined by membership of all its vertices. -/
def IsFullSubcomplex {E : SSet.{u}} (S : SSet.Subcomplex E) : Prop :=
  ∀ (U : SimplexCategoryᵒᵖ) (x : E.obj U),
    (∀ i : Fin (U.unop.len + 1),
      E.map (SimplexCategory.const ⦋0⦌ U.unop i).op x ∈ S.obj (op ⦋0⦌)) →
    x ∈ S.obj U

/-- Every vertex of `Δ[n + 2]` lies in any horn `Λ[n + 2, k]`. -/
private lemma vertex_mem_horn_of_ge_two (n : ℕ) (k : Fin (n + 3)) (j : Fin (n + 3)) :
    ∃ v : (Λ[n + 2, k] : SSet.{u}) _⦋0⦌,
      (SSet.horn (n + 2) k).ι.app (op ⦋0⦌) v =
        (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
  have hex : ∃ r : Fin (n + 3), r ≠ k ∧ r ≠ j := by
    by_cases h0 : k.val ≠ 0 ∧ j.val ≠ 0
    · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h).symm,
        fun h ↦ h0.2 (congrArg Fin.val h).symm⟩
    · by_cases h1 : k.val ≠ 1 ∧ j.val ≠ 1
      · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h).symm,
          fun h ↦ h1.2 (congrArg Fin.val h).symm⟩
      · exact ⟨⟨2, by omega⟩,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨r, hrk, hrj⟩ := hex
  let x : (Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
    (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
  have hx : x ∈ (SSet.horn.{u} (n + 2) k).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff]
    intro h
    have hr : r ∈ Set.range (SSet.stdSimplex.asOrderHom x) ∪ {k} := by
      rw [h]; trivial
    rcases hr with ⟨t, ht⟩ | hrk'
    · have ht0 : t = 0 := Fin.eq_zero t
      subst ht0
      exact hrj (ht.symm)
    · exact hrk hrk'
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Pullback stability of `SSet.InnerFibration`. -/
lemma innerFibration_of_isPullback
    {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {g : A ⟶ C} {p : B ⟶ C}
    (hpb : IsPullback fst snd g p) [hp : SSet.InnerFibration p] :
    SSet.InnerFibration fst := by
  rw [SSet.innerFibration_iff]
  intro X Y i hi
  have : HasLiftingProperty i p := (SSet.innerFibration_iff p).mp hp i hi
  exact hpb.flip.hasLiftingProperty i

/-- Restricting an inner fibration to a full subcomplex yields an inner fibration. -/
theorem innerFibration_of_fullSubcomplex
    {E B : SSet.{u}} (p : E ⟶ B) [hp : SSet.InnerFibration p]
    (S : SSet.Subcomplex E) (hS : IsFullSubcomplex S) :
    SSet.InnerFibration (S.ι ≫ p) := by
  rw [SSet.innerFibration_iff]
  intro X Y i hi
  cases hi with
  | @intro s k h0 hn =>
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hsqE : CommSq (f ≫ S.ι) (SSet.horn (s + 2) k).ι p g :=
      ⟨by rw [Category.assoc, sq.w]⟩
    have hlift : HasLiftingProperty (SSet.horn (s + 2) k).ι p :=
      (SSet.innerFibration_iff p).mp hp _ (SSet.innerHornInclusions.intro k h0 hn)
    let lE : (Δ[s + 2] : SSet.{u}) ⟶ E := hsqE.lift
    have hlE_mem : ∀ (U : SimplexCategoryᵒᵖ) (y : (Δ[s + 2] : SSet.{u}).obj U),
        lE.app U y ∈ S.obj U := by
      intro U y
      apply hS U (lE.app U y)
      intro i
      let j : Fin (s + 3) := (SSet.stdSimplex.objEquiv y).toOrderHom i
      obtain ⟨v, hv⟩ := vertex_mem_horn_of_ge_two s k j
      have hyi : (Δ[s + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op y =
          (SSet.horn (s + 2) k).ι.app (op ⦋0⦌) v := by
        rw [hv]
        apply SSet.stdSimplex.ext
        intro t
        have ht : t = 0 := Fin.eq_zero t
        subst ht
        rfl
      rw [← NatTrans.naturality_apply lE (SimplexCategory.const ⦋0⦌ U.unop i).op y, hyi]
      change ((SSet.horn (s + 2) k).ι ≫ lE).app (op ⦋0⦌) v ∈ S.obj (op ⦋0⦌)
      rw [hsqE.fac_left]
      exact (f.app (op ⦋0⦌) v).property
    let l : (Δ[s + 2] : SSet.{u}) ⟶ (S : SSet.{u}) :=
      SSet.Subcomplex.lift lE (by rintro U _ ⟨y, rfl⟩; exact hlE_mem U y)
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply (cancel_mono S.ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      exact hsqE.fac_left
    · rw [← Category.assoc, SSet.Subcomplex.lift_ι]
      exact hsqE.fac_right

/-- A `p`-Cartesian edge whose endpoints lie in a full subcomplex `S ⊆ E` is `(S.ι ≫ p)`-Cartesian. -/
theorem IsCartesianEdge.of_fullSubcomplex
    {E B : SSet.{u}} {p : E ⟶ B} {S : SSet.Subcomplex E} (hS : IsFullSubcomplex S)
    {u : (S : SSet.{u}) _⦋1⦌} (hu : IsCartesianEdge p (S.ι.app (op ⦋1⦌) u)) :
    IsCartesianEdge (S.ι ≫ p) u := by
  intro n f g hcomm hedge
  have hcomm' : (f ≫ S.ι) ≫ p = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g := by
    rw [Category.assoc, hcomm]
  have hedge' : specialRightHornEdge (f ≫ S.ι) = S.ι.app (op ⦋1⦌) u := by
    unfold specialRightHornEdge
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (S.ι.app (op ⦋1⦌)) hedge
  obtain ⟨lE, hlE1, hlE2⟩ := hu n (f ≫ S.ι) g hcomm' hedge'
  have hlE_mem : ∀ (U : SimplexCategoryᵒᵖ) (y : (Δ[n + 2] : SSet.{u}).obj U),
      lE.app U y ∈ S.obj U := by
    intro U y
    apply hS U (lE.app U y)
    intro i
    let j : Fin (n + 3) := (SSet.stdSimplex.objEquiv y).toOrderHom i
    obtain ⟨v, hv⟩ := vertex_mem_horn_of_ge_two n (Fin.last (n + 2)) j
    have hyi : (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op y =
        (SSet.horn (n + 2) (Fin.last (n + 2))).ι.app (op ⦋0⦌) v := by
      rw [hv]
      apply SSet.stdSimplex.ext
      intro t
      have ht : t = 0 := Fin.eq_zero t
      subst ht
      rfl
    rw [← NatTrans.naturality_apply lE (SimplexCategory.const ⦋0⦌ U.unop i).op y, hyi]
    change ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ lE).app (op ⦋0⦌) v ∈ S.obj (op ⦋0⦌)
    rw [hlE1]
    exact (f.app (op ⦋0⦌) v).property
  let l : (Δ[n + 2] : SSet.{u}) ⟶ (S : SSet.{u}) :=
    SSet.Subcomplex.lift lE (by rintro U _ ⟨y, rfl⟩; exact hlE_mem U y)
  refine ⟨l, ?_, ?_⟩
  · apply (cancel_mono S.ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact hlE1
  · rw [← Category.assoc, SSet.Subcomplex.lift_ι]
    exact hlE2

/-- Fiberwise essential surjectivity on `ho` implies total essential surjectivity on `ho`. -/
theorem essSurj_of_fiberwise_equiv
    {E₁ E₂ B : SSet.QCat.{u}} (p₁ : E₁ ⟶ B) (p₂ : E₂ ⟶ B)
    [SSet.InnerFibration p₁.hom] [SSet.InnerFibration p₂.hom]
    (F : E₁ ⟶ E₂) (hFp : F.hom ≫ p₂.hom = p₁.hom)
    (hfib : ∀ b : B.obj _⦋0⦌,
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) := inferInstance
      have : SSet.InnerFibration (pullback.snd p₁.hom (endpointVertex B.obj b)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₁.hom (endpointVertex B.obj b)).flip
      have : SSet.InnerFibration (pullback.snd p₂.hom (endpointVertex B.obj b)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₂.hom (endpointVertex B.obj b)).flip
      have : SSet.Quasicategory (pullback p₁.hom (endpointVertex B.obj b)) :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₁.hom (endpointVertex B.obj b))
      have : SSet.Quasicategory (pullback p₂.hom (endpointVertex B.obj b)) :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₂.hom (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p₁.hom (endpointVertex B.obj b) ≫ F.hom)
            (pullback.snd p₁.hom (endpointVertex B.obj b))
            (by rw [Category.assoc, hFp, pullback.condition])) :
          (⟨pullback p₁.hom (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback p₂.hom (endpointVertex B.obj b), inferInstance⟩)) :
    (SSet.hoFunctor.map F.hom).toFunctor.EssSurj := by
  refine ⟨fun Y ↦ ?_⟩
  let y : E₂.obj _⦋0⦌ := SSet.HomotopyCategory.objEquiv Y
  let b : B.obj _⦋0⦌ := p₂.hom.app (op ⦋0⦌) y
  have : SSet.InnerFibration (pullback.snd p₁.hom (endpointVertex B.obj b)) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback p₁.hom (endpointVertex B.obj b)).flip
  have : SSet.InnerFibration (pullback.snd p₂.hom (endpointVertex B.obj b)) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback p₂.hom (endpointVertex B.obj b)).flip
  have : SSet.Quasicategory (pullback p₁.hom (endpointVertex B.obj b)) :=
    SSet.quasicategory_of_innerFibration (pullback.snd p₁.hom (endpointVertex B.obj b))
  have : SSet.Quasicategory (pullback p₂.hom (endpointVertex B.obj b)) :=
    SSet.quasicategory_of_innerFibration (pullback.snd p₂.hom (endpointVertex B.obj b))
  let Fb : (⟨pullback p₁.hom (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback p₂.hom (endpointVertex B.obj b), inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst p₁.hom (endpointVertex B.obj b) ≫ F.hom)
        (pullback.snd p₁.hom (endpointVertex B.obj b))
        (by rw [Category.assoc, hFp, pullback.condition]))
  have hFb_ess : (SSet.hoFunctor.map Fb.hom).toFunctor.EssSurj := by
    let e := (hfib b).choose
    have he : e.hom = Fb := (hfib b).choose_spec
    let ε := internalHomEdgeOfTwoIso e.counit
    have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e.counit
    refine ⟨fun Z ↦ ?_⟩
    let z := SSet.HomotopyCategory.objEquiv Z
    let x := e.inv.hom.app (op ⦋0⦌) z
    let edge : SSet.Edge (Fb.hom.app (op ⦋0⦌) x) z :=
      SSet.Edge.castEndpoints
        (by
          change Fb.hom.app (op ⦋0⦌) (e.inv.hom.app (op ⦋0⦌) z) = (e.inv ≫ e.hom).hom.app (op ⦋0⦌) z
          rw [he]; rfl)
        rfl (internalHomEdgeApp ε z)
    have hedge : EdgeIsEquivalence edge :=
      (internalHomEdgeApp_isEquivalence ε hε z).castEndpoints _ _
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk edge.toTruncated) := hedge
    refine ⟨SSet.HomotopyCategory.objEquiv.symm x, ⟨?_⟩⟩
    have hZ : SSet.HomotopyCategory.objEquiv.symm z = Z := Equiv.symm_apply_apply _ Z
    exact asIso (SSet.Truncated.HomotopyCategory.homMk edge.toTruncated) ≪≫ eqToIso hZ
  let yb_map : (Δ[0] : SSet.{u}) ⟶ pullback p₂.hom (endpointVertex B.obj b) :=
    pullback.lift (endpointVertex E₂.obj y) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      exact NatTrans.naturality_apply p₂.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op y)
  let yb : (pullback p₂.hom (endpointVertex B.obj b)) _⦋0⦌ := SSet.yonedaEquiv yb_map
  let Yb : SSet.HomotopyCategory (pullback p₂.hom (endpointVertex B.obj b)) :=
    SSet.HomotopyCategory.objEquiv.symm yb
  obtain ⟨Xb, ⟨e⟩⟩ := hFb_ess.mem_essImage Yb
  let incl₁ := pullback.fst p₁.hom (endpointVertex B.obj b)
  let incl₂ := pullback.fst p₂.hom (endpointVertex B.obj b)
  have hcomm : Fb.hom ≫ incl₂ = incl₁ ≫ F.hom := pullback.lift_fst _ _ _
  have hincl₂_yb : (SSet.hoFunctor.map incl₂).toFunctor.obj Yb = Y := by
    have hpt : incl₂.app (op ⦋0⦌) yb = y := by
      dsimp only [yb]
      rw [← SSet.yonedaEquiv_comp]
      dsimp only [yb_map, incl₂]
      rw [pullback.lift_fst]
      change E₂.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
      have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        ext k; fin_cases k; rfl
      rw [hconst, op_id]
      exact ConcreteCategory.congr_hom (E₂.obj.map_id (op ⦋0⦌)) y
    change SSet.HomotopyCategory.objEquiv.symm (incl₂.app (op ⦋0⦌) yb) = Y
    rw [hpt]
    exact Equiv.symm_apply_apply _ Y
  have hF_X : (SSet.hoFunctor.map F.hom).toFunctor.obj
      ((SSet.hoFunctor.map incl₁).toFunctor.obj Xb) =
      (SSet.hoFunctor.map incl₂).toFunctor.obj ((SSet.hoFunctor.map Fb.hom).toFunctor.obj Xb) := by
    have h1 := congrArg (fun k ↦ (SSet.hoFunctor.map k).toFunctor.obj Xb) hcomm.symm
    simpa only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj] using h1
  refine ⟨(SSet.hoFunctor.map incl₁).toFunctor.obj Xb, ⟨?_⟩⟩
  exact eqToIso hF_X ≪≫ (SSet.hoFunctor.map incl₂).toFunctor.mapIso e ≪≫ eqToIso hincl₂_yb

/-! ## Section 2: Fiber invariance of `LeftFibration` + `RightFibration` over `Δ[1]` -/

/-- Evaluation of sections `qcatSections q` of `q : X ⟶ Δ[1]` at a vertex `v : Δ[0] ⟶ Δ[1]`
into the fiber `pullback q v`. -/
def qcatSectionsDeltaOneEval {X : SSet.{u}} (q : X ⟶ (Δ[1] : SSet.{u}))
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :
    qcatSections q ⟶ pullback q v :=
  pullback.lift
    (pullback.snd (qcatSectionsIdVertex (Δ[1] : SSet.{u})) ((ihom (Δ[1] : SSet.{u})).map q) ≫
      internalHomPrecomp v X ≫ (ihomDeltaZeroIso X).hom)
    (pullback.fst (qcatSectionsIdVertex (Δ[1] : SSet.{u})) ((ihom (Δ[1] : SSet.{u})).map q))
    (by
      rw [Category.assoc, Category.assoc]
      have hnat : (ihomDeltaZeroIso X).hom ≫ q =
          (ihom (Δ[0] : SSet.{u})).map q ≫ (ihomDeltaZeroIso (Δ[1] : SSet.{u})).hom := by
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f; rfl
      rw [hnat, ← Category.assoc (internalHomPrecomp v X), internalHomPrecomp,
        MonoidalClosed.pre_comm_ihom_map v q, Category.assoc]
      rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc]
      congr 1
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
      change (v.app U ((SSet.stdSimplex.map (SimplexCategory.const U.unop ⦋0⦌ 0)).app U
          (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))) = v.app U z
      congr 1
      apply SSet.stdSimplex.ext; intro i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm)

/-- Naturality of `qcatSectionsDeltaOneEval` in a map `Φ : X ⟶ Y` over `Δ[1]`. -/
lemma qcatSectionsDeltaOneEval_naturality
    {X Y : SSet.{u}} {q₁ : X ⟶ (Δ[1] : SSet.{u})} {q₂ : Y ⟶ (Δ[1] : SSet.{u})}
    (Φ : X ⟶ Y) (hΦ : Φ ≫ q₂ = q₁) (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :
    qcatSectionsMap Φ hΦ ≫ qcatSectionsDeltaOneEval q₂ v =
      qcatSectionsDeltaOneEval q₁ v ≫
        pullback.lift (pullback.fst q₁ v ≫ Φ) (pullback.snd q₁ v)
          (by rw [Category.assoc, hΦ, pullback.condition]) := by
  apply pullback.hom_ext
  · dsimp only [qcatSectionsDeltaOneEval, qcatSectionsMap]
    rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    have hnat1 : (ihom (Δ[1] : SSet.{u})).map Φ ≫ internalHomPrecomp v Y =
        internalHomPrecomp v X ≫ (ihom (Δ[0] : SSet.{u})).map Φ :=
      (MonoidalClosed.pre_comm_ihom_map v Φ).symm
    have hnat2 : (ihom (Δ[0] : SSet.{u})).map Φ ≫ (ihomDeltaZeroIso Y).hom =
        (ihomDeltaZeroIso X).hom ≫ Φ := by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f; rfl
    simp only [Category.assoc]
    rw [← Category.assoc ((ihom (Δ[1] : SSet.{u})).map Φ), hnat1, Category.assoc, hnat2]
  · dsimp only [qcatSectionsDeltaOneEval, qcatSectionsMap]
    rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      pullback.lift_snd, pullback.lift_fst]

private lemma uncurry_ihomDeltaZeroIso_inv (X : SSet.{u}) :
    MonoidalClosed.uncurry (ihomDeltaZeroIso X).inv =
      CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) X := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_uncurry]
  apply (cancel_mono (ihomDeltaZeroIso X).hom).1
  rw [Iso.inv_hom_id]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  change x = X.map (𝟙 U) x
  exact (ConcreteCategory.congr_hom (X.map_id U) x).symm

/-- Core lifting lemma: if `q : X ⟶ Δ[1]` lifts against `unionProd Λ[1, k] ∂Δ[n] ⟶ Δ[1] ⊗ Δ[n]`,
and `hornIso : Λ[1, k] ≅ Δ[0]` identifies `(SSet.horn 1 k).ι` with `v : Δ[0] ⟶ Δ[1]`, then
`qcatSectionsDeltaOneEval q v` lifts against `(SSet.boundary n).ι`. -/
private lemma qcatSectionsDeltaOneEval_hasLiftingProperty_of_unionProd
    {X : SSet.{u}} (q : X ⟶ (Δ[1] : SSet.{u})) (k : Fin 2)
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (hornIso : (Λ[1, k] : SSet.{u}) ≅ Δ[0])
    (hhorn : hornIso.hom ≫ v = (SSet.horn 1 k).ι)
    (n : ℕ)
    (hlift : HasLiftingProperty (SSet.Subcomplex.unionProd.{u} Λ[1, k] ∂Δ[n]).ι q) :
    HasLiftingProperty (SSet.boundary.{u} n).ι (qcatSectionsDeltaOneEval q v) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let s₁ : (∂Δ[n] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    f ≫ pullback.snd (qcatSectionsIdVertex (Δ[1] : SSet.{u})) ((ihom (Δ[1] : SSet.{u})).map q)
  let fUnc : (Δ[1] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) ⟶ X := MonoidalClosed.uncurry s₁
  let gX : (Δ[n] : SSet.{u}) ⟶ X := g ≫ pullback.fst q v
  let gUnc : (Λ[1, k] : SSet.{u}) ⊗ (Δ[n] : SSet.{u}) ⟶ X :=
    CartesianMonoidalCategory.snd (Λ[1, k] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ gX
  have hcompat :
      ((SSet.horn 1 k).ι ▷ (∂Δ[n] : SSet.{u})) ≫ fUnc =
        ((Λ[1, k] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ gUnc := by
    have hsqX : f ≫ qcatSectionsDeltaOneEval q v ≫ pullback.fst q v =
        (SSet.boundary n).ι ≫ gX := by
      rw [← Category.assoc, sq.w, Category.assoc]
    dsimp only [qcatSectionsDeltaOneEval] at hsqX
    rw [pullback.lift_fst] at hsqX
    have hsqX' : s₁ ≫ internalHomPrecomp v X ≫ (ihomDeltaZeroIso X).hom =
        (SSet.boundary n).ι ≫ gX := by
      simpa only [s₁, Category.assoc] using hsqX
    have h1 : (v ▷ (∂Δ[n] : SSet.{u})) ≫ fUnc =
        CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫
          (SSet.boundary n).ι ≫ gX := by
      have hpre : s₁ ≫ (MonoidalClosed.pre v).app X =
          ((SSet.boundary n).ι ≫ gX) ≫ (ihomDeltaZeroIso X).inv := by
        rw [← hsqX']
        change s₁ ≫ (MonoidalClosed.pre v).app X =
          (s₁ ≫ (MonoidalClosed.pre v).app X ≫ (ihomDeltaZeroIso X).hom) ≫
            (ihomDeltaZeroIso X).inv
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← MonoidalClosed.uncurry_pre_app, hpre,
        MonoidalClosed.uncurry_natural_left, uncurry_ihomDeltaZeroIso_inv,
        CartesianMonoidalCategory.whiskerLeft_snd]
    have h2 : (SSet.horn 1 k).ι ▷ (∂Δ[n] : SSet.{u}) =
        (hornIso.hom ▷ (∂Δ[n] : SSet.{u})) ≫ (v ▷ (∂Δ[n] : SSet.{u})) := by
      rw [← MonoidalCategory.comp_whiskerRight, hhorn]
    rw [h2, Category.assoc, h1]
    dsimp only [gUnc]
    rw [CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  let sqPO := SSet.Subcomplex.unionProd.pushoutObjObj.{u} Λ[1, k] ∂Δ[n]
  let top : (SSet.Subcomplex.unionProd.{u} Λ[1, k] ∂Δ[n] : SSet.{u}) ⟶ X :=
    sqPO.isPushout.desc fUnc gUnc hcompat
  have hfUnc_q : fUnc ≫ q =
      ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u}) := by
    dsimp only [fUnc]
    rw [← MonoidalClosed.uncurry_natural_right]
    have hs₁q : s₁ ≫ (ihom (Δ[1] : SSet.{u})).map q =
        f ≫ pullback.fst (qcatSectionsIdVertex (Δ[1] : SSet.{u}))
            ((ihom (Δ[1] : SSet.{u})).map q) ≫ qcatSectionsIdVertex (Δ[1] : SSet.{u}) := by
      dsimp only [s₁]
      rw [Category.assoc, ← pullback.condition]
    rw [hs₁q, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    dsimp only [qcatSectionsIdVertex]
    rw [MonoidalClosed.uncurry_curry]
    simp
  have hgUnc_q : gUnc ≫ q =
      ((SSet.horn 1 k).ι ▷ (Δ[n] : SSet.{u})) ≫
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u}) := by
    dsimp only [gUnc, gX]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc]
    have hterm : CartesianMonoidalCategory.snd (Λ[1, k] : SSet.{u}) (Δ[n] : SSet.{u}) ≫
        g ≫ pullback.snd q v =
        CartesianMonoidalCategory.fst (Λ[1, k] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ hornIso.hom :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have htermv := congrArg (· ≫ v) hterm
    simpa only [Category.assoc, hhorn, CartesianMonoidalCategory.whiskerRight_fst] using htermv
  have htop_comm : top ≫ q =
      (SSet.Subcomplex.unionProd.{u} Λ[1, k] ∂Δ[n]).ι ≫
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u}) := by
    rw [← SSet.Subcomplex.unionProd.pushoutObjObj_ι]
    apply sqPO.isPushout.hom_ext
    · rw [← Category.assoc, sqPO.isPushout.inl_desc, ← Category.assoc, sqPO.inl_ι]
      exact hfUnc_q
    · rw [← Category.assoc, sqPO.isPushout.inr_desc, ← Category.assoc, sqPO.inr_ι]
      exact hgUnc_q
  have hsq : CommSq top (SSet.Subcomplex.unionProd.{u} Λ[1, k] ∂Δ[n]).ι q
      (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u})) := ⟨htop_comm⟩
  let H : (Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u}) ⟶ X := hsq.lift
  have hH_left : (SSet.Subcomplex.unionProd.{u} Λ[1, k] ∂Δ[n]).ι ≫ H = top := hsq.fac_left
  have hH_right : H ≫ q = CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (Δ[n] : SSet.{u}) :=
    hsq.fac_right
  let l : (Δ[n] : SSet.{u}) ⟶ qcatSections q :=
    pullback.lift
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))
      (MonoidalClosed.curry H)
      (by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_curry, hH_right]
        dsimp only [qcatSectionsIdVertex]
        rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_fst])
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · dsimp only [l]
      rw [Category.assoc, pullback.lift_snd]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      change ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) ≫ H = fUnc
      have hsqPO_inl : ((Δ[1] : SSet.{u}) ◁ (SSet.boundary n).ι) =
          sqPO.inl ≫ (SSet.Subcomplex.unionProd.{u} Λ[1, k] ∂Δ[n]).ι := by
        rw [← SSet.Subcomplex.unionProd.pushoutObjObj_ι]
        exact sqPO.inl_ι.symm
      rw [hsqPO_inl, Category.assoc, hH_left, sqPO.isPushout.inl_desc]
  · apply pullback.hom_ext
    · dsimp only [l, qcatSectionsDeltaOneEval]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
      apply (cancel_mono (ihomDeltaZeroIso X).inv).1
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply MonoidalClosed.uncurry_injective
      change MonoidalClosed.uncurry (MonoidalClosed.curry H ≫ (MonoidalClosed.pre v).app X) =
        MonoidalClosed.uncurry ((g ≫ pullback.fst q v) ≫ (ihomDeltaZeroIso X).inv)
      rw [MonoidalClosed.uncurry_pre_app,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
      rw [uncurry_ihomDeltaZeroIso_inv, CartesianMonoidalCategory.whiskerLeft_snd]
      have hhorn_inv : v = hornIso.inv ≫ (SSet.horn 1 k).ι := by
        rw [← hhorn, Iso.inv_hom_id_assoc]
      have hwhisk : v ▷ (Δ[n] : SSet.{u}) =
          (hornIso.inv ▷ (Δ[n] : SSet.{u})) ≫ ((SSet.horn 1 k).ι ▷ (Δ[n] : SSet.{u})) := by
        rw [← MonoidalCategory.comp_whiskerRight, ← hhorn_inv]
      rw [hwhisk, Category.assoc]
      have hsqPO_inr : ((SSet.horn 1 k).ι ▷ (Δ[n] : SSet.{u})) =
          sqPO.inr ≫ (SSet.Subcomplex.unionProd.{u} Λ[1, k] ∂Δ[n]).ι := by
        rw [← SSet.Subcomplex.unionProd.pushoutObjObj_ι]
        exact sqPO.inr_ι.symm
      rw [hsqPO_inr, Category.assoc, hH_left, sqPO.isPushout.inr_desc]
      simp [gUnc, gX]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For any `LeftFibration q : X ⟶ Δ[1]`, evaluation at `0` (`δ 1`) from `qcatSections q` to the
fiber over `0` is a trivial fibration (`monomorphisms.rlp`). -/
theorem qcatSectionsDeltaOneEval_zero_mem_monomorphisms_rlp
    {X : SSet.{u}} (q : X ⟶ (Δ[1] : SSet.{u})) [LeftFibration q] :
    (monomorphisms SSet.{u}).rlp (qcatSectionsDeltaOneEval q (SSet.stdSimplex.δ (1 : Fin 2))) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact qcatSectionsDeltaOneEval_hasLiftingProperty_of_unionProd q (0 : Fin 2)
    (SSet.stdSimplex.δ (1 : Fin 2)) hornOneZeroIsoPoint hornOneZeroIsoPoint_hom_comp_coface n
    (leftFibration_hasLiftingProperty_unionProd_horn10_boundary q n)

/-- For any `RightFibration q : X ⟶ Δ[1]`, evaluation at `1` (`δ 0`) from `qcatSections q` to the
fiber over `1` is a trivial fibration (`monomorphisms.rlp`). -/
theorem qcatSectionsDeltaOneEval_one_mem_monomorphisms_rlp
    {X : SSet.{u}} (q : X ⟶ (Δ[1] : SSet.{u})) [RightFibration q] :
    (monomorphisms SSet.{u}).rlp (qcatSectionsDeltaOneEval q (SSet.stdSimplex.δ (0 : Fin 2))) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact qcatSectionsDeltaOneEval_hasLiftingProperty_of_unionProd q (1 : Fin 2)
    (SSet.stdSimplex.δ (0 : Fin 2)) hornOneOneIsoPoint hornOneOneIsoPoint_hom_comp_coface n
    (rightFibration_hasLiftingProperty_unionProd_horn11_boundary q n)

/-- **Fiber invariance over `Δ[1]` for maps between Kan fibrations (`LeftFibration` + `RightFibration`)**:
if `q₁ : X ⟶ Δ[1]` and `q₂ : Y ⟶ Δ[1]` are both `LeftFibration` and `RightFibration`, and
`Φ : X ⟶ Y` over `Δ[1]` induces a bicategorical equivalence on the fiber over `0` (`δ 1`),
then `Φ` induces a bicategorical equivalence on the fiber over `1` (`δ 0`). -/
theorem fiber1_isBicategoricalEquivalence_of_fiber0_leftRightFibration
    {X Y : SSet.{u}} (q₁ : X ⟶ (Δ[1] : SSet.{u})) (q₂ : Y ⟶ (Δ[1] : SSet.{u}))
    [LeftFibration q₁] [RightFibration q₁] [LeftFibration q₂] [RightFibration q₂]
    (Φ : X ⟶ Y) (hΦ : Φ ≫ q₂ = q₁)
    (h0 :
      have : SSet.InnerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))).flip
      have : SSet.InnerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))).flip
      have : SSet.Quasicategory (pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
        SSet.quasicategory_of_innerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
      have : SSet.Quasicategory (pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
        SSet.quasicategory_of_innerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2)))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (1 : Fin 2)) ≫ Φ)
            (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
            (by rw [Category.assoc, hΦ, pullback.condition])) :
          (⟨pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩)) :
    have : SSet.InnerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
      innerFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))).flip
    have : SSet.InnerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
      innerFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))).flip
    have : SSet.Quasicategory (pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
      SSet.quasicategory_of_innerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
    have : SSet.Quasicategory (pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
      SSet.quasicategory_of_innerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2)))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (0 : Fin 2)) ≫ Φ)
          (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
          (by rw [Category.assoc, hΦ, pullback.condition])) :
        (⟨pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩) := by
  have : SSet.InnerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))).flip
  have : SSet.InnerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))).flip
  have : SSet.Quasicategory (pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    SSet.quasicategory_of_innerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
  have : SSet.Quasicategory (pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    SSet.quasicategory_of_innerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2)))
  have : SSet.InnerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))).flip
  have : SSet.InnerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    innerFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))).flip
  have : SSet.Quasicategory (pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    SSet.quasicategory_of_innerFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
  have : SSet.Quasicategory (pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    SSet.quasicategory_of_innerFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2)))
  have hrlp10 := qcatSectionsDeltaOneEval_zero_mem_monomorphisms_rlp q₁
  have hrlp20 := qcatSectionsDeltaOneEval_zero_mem_monomorphisms_rlp q₂
  have hrlp11 := qcatSectionsDeltaOneEval_one_mem_monomorphisms_rlp q₁
  have hrlp21 := qcatSectionsDeltaOneEval_one_mem_monomorphisms_rlp q₂
  have : SSet.InnerFibration (qcatSectionsDeltaOneEval q₁ (SSet.stdSimplex.δ (1 : Fin 2))) := by
    rw [SSet.innerFibration_iff]; intro _ _ i hi
    cases hi with | intro _ _ _ => exact hrlp10 _ (monomorphisms.infer_property _)
  have : SSet.InnerFibration (qcatSectionsDeltaOneEval q₂ (SSet.stdSimplex.δ (1 : Fin 2))) := by
    rw [SSet.innerFibration_iff]; intro _ _ i hi
    cases hi with | intro _ _ _ => exact hrlp20 _ (monomorphisms.infer_property _)
  have : SSet.Quasicategory (qcatSections q₁) :=
    SSet.quasicategory_of_innerFibration (qcatSectionsDeltaOneEval q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
  have : SSet.Quasicategory (qcatSections q₂) :=
    SSet.quasicategory_of_innerFibration (qcatSectionsDeltaOneEval q₂ (SSet.stdSimplex.δ (1 : Fin 2)))
  let ev10 : (⟨qcatSections q₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ :=
    ObjectProperty.homMk (qcatSectionsDeltaOneEval q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
  let ev20 : (⟨qcatSections q₂, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ :=
    ObjectProperty.homMk (qcatSectionsDeltaOneEval q₂ (SSet.stdSimplex.δ (1 : Fin 2)))
  let ev11 : (⟨qcatSections q₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ :=
    ObjectProperty.homMk (qcatSectionsDeltaOneEval q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
  let ev21 : (⟨qcatSections q₂, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ :=
    ObjectProperty.homMk (qcatSectionsDeltaOneEval q₂ (SSet.stdSimplex.δ (0 : Fin 2)))
  let secΦ : (⟨qcatSections q₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨qcatSections q₂, inferInstance⟩ :=
    ObjectProperty.homMk (qcatSectionsMap Φ hΦ)
  let Φ0 : (⟨pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (1 : Fin 2)) ≫ Φ)
        (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
        (by rw [Category.assoc, hΦ, pullback.condition]))
  let Φ1 : (⟨pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (0 : Fin 2)) ≫ Φ)
        (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
        (by rw [Category.assoc, hΦ, pullback.condition]))
  have hev10 : IsBicategoricalEquivalence ev10 := monoRLP_isBicategoricalEquivalence ev10 hrlp10
  have hev20 : IsBicategoricalEquivalence ev20 := monoRLP_isBicategoricalEquivalence ev20 hrlp20
  have hev11 : IsBicategoricalEquivalence ev11 := monoRLP_isBicategoricalEquivalence ev11 hrlp11
  have hev21 : IsBicategoricalEquivalence ev21 := monoRLP_isBicategoricalEquivalence ev21 hrlp21
  have hcomm0 : secΦ ≫ ev20 = ev10 ≫ Φ0 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact qcatSectionsDeltaOneEval_naturality Φ hΦ (SSet.stdSimplex.δ (1 : Fin 2))
  have hcomm1 : secΦ ≫ ev21 = ev11 ≫ Φ1 := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact qcatSectionsDeltaOneEval_naturality Φ hΦ (SSet.stdSimplex.δ (0 : Fin 2))
  have hsec : IsBicategoricalEquivalence secΦ := by
    have hcomp : IsBicategoricalEquivalence (secΦ ≫ ev20) := by
      rw [hcomm0]
      exact IsBicategoricalEquivalence.comp hev10 h0
    exact IsBicategoricalEquivalence.of_comp_right hev20 hcomp
  have hcomp1 : IsBicategoricalEquivalence (ev11 ≫ Φ1) := by
    rw [← hcomm1]
    exact IsBicategoricalEquivalence.comp hsec hev21
  exact IsBicategoricalEquivalence.of_comp_left hev11 hcomp1

/-! ## Section 3: Cartesian-lift fiber comparison and general fiberwise recognition -/

/-- Local helper: the left inclusion of `X ★ K` into `Q` for a fixed-base Day convolution map
agrees with the fixed base map `a : X ⟶ Q`. -/
private lemma simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase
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

/-- Two morphisms `Δ[m] ⟶ Δ[k]` that agree on every vertex are equal (poset coskeletality). -/
private lemma stdSimplex_hom_ext_vertices {m k : ℕ}
    {f g : (Δ[m] : SSet.{u}) ⟶ (Δ[k] : SSet.{u})}
    (h : ∀ j : Fin (m + 1),
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ f =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ g) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  have heval : ∀ (φ : (Δ[m] : SSet.{u}) ⟶ (Δ[k] : SSet.{u})),
      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ φ)) 0 =
        (SSet.yonedaEquiv φ) j := by
    intro φ
    have hnat := ConcreteCategory.congr_hom
      (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
    have h0 : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ φ) =
        (Δ[k] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op (SSet.yonedaEquiv φ) := by
      rw [SSet.yonedaEquiv_comp]
      exact hnat
    rw [h0]
    rfl
  rw [← heval f, ← heval g, h j]

/-- Two morphisms `Δ[m] ⟶ Δ[1]` that agree on every vertex are equal (poset coskeletality). -/
private lemma deltaOne_hom_ext_vertices {m : ℕ}
    {f g : (Δ[m] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ j : Fin (m + 1),
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ f =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ g) :
    f = g :=
  stdSimplex_hom_ext_vertices h

/-- Naturality of the left inclusion `Δ[0] ⟶ Δ[0] ★ Y` in `Y`. -/
private lemma pointJoinLeftInclusion_naturality {Y Y' : SSet.{u}} (g : Y ⟶ Y') :
    simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) Y ≫
        simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) g =
      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) Y' := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
  dsimp only [simplicialJoinLeftInclusion, simplicialJoinMap]
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj Y
  let G' := emptyAugmentation.{u}.obj Y'
  let _ := augmentedDayConvolution F G
  let _ := augmentedDayConvolution F G'
  let _ : Unique (G.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Y)
  let _ : Unique (G'.obj (Opposite.op WithInitial.star)) :=
    (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal Y')
  have hmap := CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app
    (emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))) (emptyAugmentation.{u}.map g)
    (AugmentedSimplexCategory.inclusion.op.obj U) (Opposite.op WithInitial.star)
  have hnat := congrArg (fun φ :
      ((emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})).obj (AugmentedSimplexCategory.inclusion.op.obj U) ⊗
        G.obj (Opposite.op WithInitial.star)) ⟶
      (CategoryTheory.MonoidalCategory.DayConvolution.convolution F G').obj
        (AugmentedSimplexCategory.inclusion.op.obj U ⊗ Opposite.op WithInitial.star) ↦
    ConcreteCategory.hom φ (_root_.id (x, (default : G.obj (Opposite.op WithInitial.star))))) hmap
  change ((CategoryTheory.MonoidalCategory.DayConvolution.unit F G).app
        (AugmentedSimplexCategory.inclusion.op.obj U, Opposite.op WithInitial.star) ≫
      (CategoryTheory.MonoidalCategory.DayConvolution.map
        (emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))) (emptyAugmentation.{u}.map g)).app
        (AugmentedSimplexCategory.inclusion.op.obj U ⊗ Opposite.op WithInitial.star))
      (_root_.id (x, default)) = _
  dsimp only [F, G]
  refine hnat.trans ?_
  change (CategoryTheory.MonoidalCategory.DayConvolution.unit F G').app
      (AugmentedSimplexCategory.inclusion.op.obj U, Opposite.op WithInitial.star)
      (_root_.id (((emptyAugmentation.{u}.map (𝟙 (Δ[0] : SSet.{u}))).app
        (AugmentedSimplexCategory.inclusion.op.obj U) x), _)) = _
  congr 1
/-- Two morphisms `Δ[n + 2] ⟶ Δ[1]` that agree on the horn `Λ[n + 2, k]` are equal. -/
private lemma deltaOne_hom_ext_of_horn {n : ℕ} (k : Fin (n + 3))
    {f g : (Δ[n + 2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})}
    (h : (SSet.horn (n + 2) k).ι ≫ f = (SSet.horn (n + 2) k).ι ≫ g) :
    f = g := by
  apply deltaOne_hom_ext_vertices
  intro j
  obtain ⟨v, hv⟩ := vertex_mem_horn_of_ge_two n k j
  apply SSet.yonedaEquiv.injective
  have hmap : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j)) =
      (SSet.horn (n + 2) k).ι.app (op ⦋0⦌) v := by
    rw [hv]
    apply SSet.stdSimplex.ext
    intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hmap]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v

/-- Any morphism `f : Δ[n + 1] ⟶ Δ[1]` can be coned at `0` to `Δ[n + 2] ⟶ Δ[1]`. -/
private def deltaOneLeftCone {n : ℕ} (f : (Δ[n + 1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :
    (Δ[n + 2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm
    (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        { toFun := fun j ↦
            if h : j.val = 0 then (0 : Fin 2)
            else (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom
              ⟨j.val - 1, by
                change j.val - 1 < n + 2
                have hj : j.val < n + 3 := j.isLt
                omega⟩
          monotone' := by
            intro a b hab
            by_cases ha : a.val = 0
            · simp only [ha, ↓reduceDIte]
              exact Fin.zero_le _
            · have hb : b.val ≠ 0 := by
                have : a.val ≤ b.val := hab; omega
              simp only [ha, hb, ↓reduceDIte]
              exact (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom.monotone
                (show (⟨a.val - 1, _⟩ : Fin (⦋n + 1⦌.len + 1)) ≤ ⟨b.val - 1, _⟩ by
                  change a.val - 1 ≤ b.val - 1
                  have : a.val ≤ b.val := hab; omega) }))

/-- The `0`-th face of `deltaOneLeftCone f` is `f`. -/
private lemma deltaOneLeftCone_δ_zero {n : ℕ} (f : (Δ[n + 1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) :
    SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ deltaOneLeftCone f = f := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  have hnat := ConcreteCategory.congr_hom
    ((deltaOneLeftCone f).naturality (SimplexCategory.δ (0 : Fin (n + 3))).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
  have h0 : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ deltaOneLeftCone f) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin (n + 3))).op
        (SSet.yonedaEquiv (deltaOneLeftCone f)) := by
    rw [SSet.yonedaEquiv_comp]
    exact hnat
  rw [h0]
  change (if h : (Fin.succ j).val = 0 then (0 : Fin 2)
    else (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom
      ⟨(Fin.succ j).val - 1, by
        change (Fin.succ j).val - 1 < n + 2
        have hj : (Fin.succ j).val < n + 3 := (Fin.succ j).isLt; omega⟩) =
    (SSet.yonedaEquiv f) j
  have hne : (Fin.succ j).val ≠ 0 := Nat.succ_ne_zero j.val
  simp only [hne, ↓reduceDIte]
  rfl

/-- Vertex `0` of `Δ[1]`. -/
private def deltaOneZero : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))

/-- Vertex `1` of `Δ[1]`. -/
private def deltaOneOne : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))

/-- The unique `0`-simplex of `leftMappingSpace Δ[1] 0 y` for any vertex `y : Δ[1] _⦋0⦌`,
yielding an isomorphism `leftMappingSpace Δ[1] 0 y ≅ Δ[0]`. -/
private def leftMappingSpaceDeltaOneIso (y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    leftMappingSpace (Δ[1] : SSet.{u}) deltaOneZero y ≅ (Δ[0] : SSet.{u}) := by
  let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G1 := emptyAugmentation.{u}.obj (Δ[1] : SSet.{u})
  let a0 := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm deltaOneZero)
  let e0y_ord : ⦋1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun i ↦ if i = 0 then (0 : Fin 2) else (SSet.stdSimplex.objEquiv y).toOrderHom 0
        monotone' := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · exact Fin.zero_le _
          · exact absurd hab (by decide)
          · exact le_rfl }
  let e0y_join : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    (simplicialJoinStdSimplexIsoNat 0 0).hom ≫ SSet.stdSimplex.map e0y_ord
  let ptU : (Δ[0] : SSet.{u}) ⟶ underSlice (Δ[1] : SSet.{u}) deltaOneZero :=
    (relativeDaySliceOverMapFixedBaseEquiv F0 G1 (Δ[0] : SSet.{u}) a0).symm
      (fixedBaseDayConvolutionMapOfJoin e0y_join (SSet.yonedaEquiv.symm deltaOneZero) (by
        dsimp only [e0y_join]
        rw [← Category.assoc]
        have hL : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
            (simplicialJoinStdSimplexIsoNat 0 0).hom = SSet.stdSimplex.δ (1 : Fin 2) := by
          rw [simplicialJoinLeftInclusion_stdSimplex 0 0]
          apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
          intro i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
        rw [hL]
        apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
        intro i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl))
  let pt : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace (Δ[1] : SSet.{u}) deltaOneZero y :=
    pullback.lift ptU (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp, underSliceProjection_comp_eq_fixedBaseCone]
      dsimp only [ptU]
      rw [Equiv.apply_symm_apply]
      change simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        forgetAugmentation.{u}.map (augmentedJoinMapOfUnderlying _ _ _ e0y_join) = _
      rw [forgetAugmentation_augmentedJoinMapOfUnderlying]
      dsimp only [e0y_join]
      rw [← Category.assoc, rightCone_rightInclusion_stdSimplex]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rfl)
  have huniq : ∀ (K : SSet.{u}) (f g : K ⟶ leftMappingSpace (Δ[1] : SSet.{u}) deltaOneZero y),
      f = g := by
    intro K f g
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k
    have hk : SSet.yonedaEquiv.symm k ≫ f = SSet.yonedaEquiv.symm k ≫ g := by
      apply pullback.hom_ext
      · apply (relativeDaySliceOverMapFixedBaseEquiv F0 G1 (SSet.stdSimplex.obj U.unop) a0).injective
        apply Subtype.ext
        apply augmentedMapToEmptyAugmentation_ext
        let iso := simplicialJoinStdSimplexIsoNat.{u} 0 U.unop.len
        apply (cancel_epi iso.inv).1
        apply deltaOne_hom_ext_vertices
        intro j
        by_cases hj : j.val = 0
        · have hj0 : j = 0 := Fin.ext hj
          subst hj0
          have hL : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + U.unop.len + 1⦌ 0) ≫
              iso.inv =
              simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj U.unop) := by
            apply (cancel_mono iso.hom).1
            rw [Category.assoc, iso.inv_hom_id, Category.comp_id,
              simplicialJoinLeftInclusion_stdSimplex 0 U.unop.len]
            apply SSet.yonedaEquiv.injective
            apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
          rw [← Category.assoc, ← Category.assoc, hL]
          have hf0 := simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase
            ((relativeDaySliceOverMapFixedBaseEquiv F0 G1 (SSet.stdSimplex.obj U.unop) a0)
              ((SSet.yonedaEquiv.symm k ≫ f) ≫
                pullback.fst (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                  (endpointVertex (Δ[1] : SSet.{u}) y)))
          have hg0 := simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase
            ((relativeDaySliceOverMapFixedBaseEquiv F0 G1 (SSet.stdSimplex.obj U.unop) a0)
              ((SSet.yonedaEquiv.symm k ≫ g) ≫
                pullback.fst (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                  (endpointVertex (Δ[1] : SSet.{u}) y)))
          exact hf0.trans hg0.symm
        · let j' : Fin (U.unop.len + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
          have hR : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + U.unop.len + 1⦌ j) ≫
              iso.inv =
              SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop j') ≫
                simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj U.unop) := by
            apply (cancel_mono iso.hom).1
            rw [Category.assoc, iso.inv_hom_id, Category.comp_id, Category.assoc]
            rw [rightCone_rightInclusion_stdSimplex]
            apply SSet.yonedaEquiv.injective
            apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht
            apply Fin.ext
            change j.val = (standardJoinRightOperator 0 U.unop.len).toOrderHom j'
            dsimp [standardJoinRightOperator, j']
            omega
          rw [← Category.assoc, ← Category.assoc, hR, Category.assoc, Category.assoc]
          have hf1 := (underSliceProjection_comp_eq_fixedBaseCone (Δ[1] : SSet.{u}) deltaOneZero
            (SSet.stdSimplex.obj U.unop)
            (SSet.yonedaEquiv.symm k ≫ f ≫
              pullback.fst (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                (endpointVertex (Δ[1] : SSet.{u}) y))).symm
          have hg1 := (underSliceProjection_comp_eq_fixedBaseCone (Δ[1] : SSet.{u}) deltaOneZero
            (SSet.stdSimplex.obj U.unop)
            (SSet.yonedaEquiv.symm k ≫ g ≫
              pullback.fst (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                (endpointVertex (Δ[1] : SSet.{u}) y))).symm
          rw [Category.assoc (SSet.yonedaEquiv.symm k) g,
            Category.assoc (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop j'))]
          rw [hf1, hg1]
          have hc1 : (SSet.yonedaEquiv.symm k ≫ f ≫
              pullback.fst (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                (endpointVertex (Δ[1] : SSet.{u}) y)) ≫
              underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero =
              ((SSet.yonedaEquiv.symm k ≫ f) ≫
                pullback.snd (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                  (endpointVertex (Δ[1] : SSet.{u}) y)) ≫
                endpointVertex (Δ[1] : SSet.{u}) y := by
            simp only [Category.assoc, pullback.condition]
          have hc2 : (SSet.yonedaEquiv.symm k ≫ g ≫
              pullback.fst (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                (endpointVertex (Δ[1] : SSet.{u}) y)) ≫
              underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero =
              ((SSet.yonedaEquiv.symm k ≫ g) ≫
                pullback.snd (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                  (endpointVertex (Δ[1] : SSet.{u}) y)) ≫
                endpointVertex (Δ[1] : SSet.{u}) y := by
            simp only [Category.assoc, pullback.condition]
          rw [hc1, hc2]
          congr 2
          exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have := congrArg SSet.yonedaEquiv hk
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using this
  exact
    { hom := leftMappingSpaceToPoint (Δ[1] : SSet.{u}) deltaOneZero y
      inv := pt
      hom_inv_id := huniq _ _ _
      inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }

/-- Local helper: `simplicialJoinMap (𝟙 X) (𝟙 Y) = 𝟙 (X ★ Y)`. -/
private lemma simplicialJoinMap_id_id (X Y : SSet.{u}) :
    simplicialJoinMap (𝟙 X) (𝟙 Y) = 𝟙 (simplicialJoin X Y) := by
  rw [simplicialJoinMap_id_eq_augmentedDayTensorLeft_map]
  change forgetAugmentation.{u}.map ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj X)).map
    (emptyAugmentation.{u}.map (𝟙 Y))) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- Every right outer horn filler for `underSliceProjection E x` pulled back along a `p`-Cartesian
edge `u` over `Δ[1]` exists: `pullback.fst (yonedaEquiv.symm u) (underSliceProjection E x)` is a
`RightFibration`. -/
theorem underSlicePullback_rightFibration_of_cartesian
    {E : SSet.{u}} (p : E ⟶ (Δ[1] : SSet.{u})) [hp : SSet.InnerFibration p]
    (x : E _⦋0⦌) (hx : p.app (op ⦋0⦌) x = deltaOneZero)
    (u : E _⦋1⦌) (hpu : p.app (op ⦋1⦌) u = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    (hu : IsCartesianEdge p u) :
    RightFibration (pullback.fst (SSet.yonedaEquiv.symm u) (underSliceProjection E x)) := by
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
    refine ⟨fun n i σ h0 hn ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 1).hom)
    exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 1).inv, by
      rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have : SSet.Quasicategory E := SSet.quasicategory_of_innerFibration p
  have hLF : LeftFibration (pullback.fst (SSet.yonedaEquiv.symm u) (underSliceProjection E x)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm u)
      (underSliceProjection E x))
  refine ⟨fun A C j hj ↦ ?_⟩
  cases hj with
  | @intro n i hi =>
    by_cases hlt : i < Fin.last (n + 1)
    · exact hLF.mem _ (horn_ι_mem_leftHornInclusions hlt)
    · have hilast : i = Fin.last (n + 1) :=
        le_antisymm (Fin.le_last i) (le_of_not_gt hlt)
      subst hilast
      refine ⟨fun {f g} sq ↦ ?_⟩
      let fU : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ underSlice E x :=
        f ≫ pullback.snd (SSet.yonedaEquiv.symm u) (underSliceProjection E x)
      let b : (Δ[n + 1] : SSet.{u}) ⟶ E := g ≫ SSet.yonedaEquiv.symm u
      have hsqU : CommSq fU (SSet.horn (n + 1) (Fin.last (n + 1))).ι
          (underSliceProjection E x) b := by
        refine ⟨?_⟩
        dsimp only [fU, b]
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, sq.w, Category.assoc]
      -- Build a filler `hE : simplicialJoin Δ[0] Δ[n + 1] ⟶ E` extending `underSliceLiftingCornerTop`.
      -- Helper: any horn `a : Λ[n + 2, Fin.last (n + 2)] ⟶ E` whose trailing edge is `b`'s trailing
      -- edge admits a filler `σ : Δ[n + 2] ⟶ E`.
      have hfill_horn : ∀ (a : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ E),
          specialRightHornEdge a =
            (SSet.yonedaEquiv (SSet.stdSimplex.map
              (SimplexCategory.Hom.mk
                { toFun := fun t : Fin 2 ↦
                    if t = 0 then Fin.castSucc (Fin.last n) else Fin.last (n + 1)
                  monotone' := by
                    intro c d hcd; fin_cases c <;> fin_cases d
                    · exact le_rfl
                    · exact Fin.le_last _
                    · exact absurd hcd (by decide)
                    · exact le_rfl }) ≫ b)) →
          a ≫ p = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ deltaOneLeftCone g →
          ∃ σ : (Δ[n + 2] : SSet.{u}) ⟶ E,
            (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ σ = a := by
        intro a htrail hbase
        let trMap : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
          SimplexCategory.Hom.mk
            { toFun := fun t : Fin 2 ↦
                if t = 0 then Fin.castSucc (Fin.last n) else Fin.last (n + 1)
              monotone' := by
                intro c d hcd; fin_cases c <;> fin_cases d
                · exact le_rfl
                · exact Fin.le_last _
                · exact absurd hcd (by decide)
                · exact le_rfl }
        let gTr : ⦋1⦌ ⟶ ⦋1⦌ :=
          SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map trMap ≫ g))
        have hval0 : gTr.toOrderHom 0 = 0 ∨ gTr.toOrderHom 0 = 1 := by
          generalize gTr.toOrderHom 0 = v; fin_cases v <;> simp
        have hval1 : gTr.toOrderHom 1 = 0 ∨ gTr.toOrderHom 1 = 1 := by
          generalize gTr.toOrderHom 1 = v; fin_cases v <;> simp
        by_cases h01 : gTr.toOrderHom 0 = 0 ∧ gTr.toOrderHom 1 = 1
        · have hgTr : gTr = 𝟙 ⦋1⦌ := by
            ext t; fin_cases t
            · exact congrArg Fin.val h01.1
            · exact congrArg Fin.val h01.2
          have htr_u : specialRightHornEdge a = u := by
            rw [htrail]
            dsimp only [b]
            rw [← Category.assoc]
            have hmap : SSet.stdSimplex.map trMap ≫ g = 𝟙 (Δ[1] : SSet.{u}) := by
              apply SSet.yonedaEquiv.injective
              apply SSet.stdSimplex.objEquiv.injective
              exact hgTr
            rw [hmap, Category.id_comp, Equiv.apply_symm_apply]
          obtain ⟨σ, hσ, _⟩ := hu n a (deltaOneLeftCone g) hbase htr_u
          exact ⟨σ, hσ⟩
        · have hconst : gTr.toOrderHom 0 = gTr.toOrderHom 1 := by
            have hmono := gTr.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
            rcases hval0 with h0 | h0 <;> rcases hval1 with h1 | h1
            · exact h0.trans h1.symm
            · exact absurd ⟨h0, h1⟩ h01
            · rw [h0, h1] at hmono; exact absurd hmono (by decide)
            · exact h0.trans h1.symm
          let c : Fin 2 := gTr.toOrderHom 0
          let cEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
            SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
              SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c)
          have hmap : SSet.stdSimplex.map trMap ≫ g = cEdge := by
            apply SSet.yonedaEquiv.injective
            apply SSet.stdSimplex.ext
            intro t; fin_cases t
            · rfl
            · exact hconst.symm
          have hdeg : specialRightHornEdge a =
              (SSet.Edge.id ((SSet.yonedaEquiv.symm u).app (op ⦋0⦌)
                (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c))))).edge := by
            rw [htrail]
            dsimp only [b]
            rw [← Category.assoc, hmap]
            dsimp only [cEdge, SSet.Edge.id]
            rw [Category.assoc, SSet.yonedaEquiv_comp]
            have hnat := ConcreteCategory.congr_hom
              ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c) ≫
                SSet.yonedaEquiv.symm u).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
            have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
              ext t; fin_cases t <;> rfl
            exact hnat.trans (by rw [hconst_eq]; rfl)
          have heq : EdgeIsEquivalence (SSet.Edge.mk' (specialRightHornEdge a)) := by
            let v₀ := (SSet.yonedaEquiv.symm u).app (op ⦋0⦌)
              (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c)))
            have hsrc : E.δ 1 (specialRightHornEdge a) = v₀ := by
              rw [hdeg]; exact (SSet.Edge.id v₀).src_eq
            have htgt : E.δ 0 (specialRightHornEdge a) = v₀ := by
              rw [hdeg]; exact (SSet.Edge.id v₀).tgt_eq
            have hedge : SSet.Edge.castEndpoints hsrc htgt (SSet.Edge.id v₀) =
                SSet.Edge.mk' (specialRightHornEdge a) := by
              apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; exact hdeg.symm
            rw [← hedge]
            exact (edgeIsEquivalence_id v₀).castEndpoints hsrc htgt
          exact hasAllSpecialRightHornFillers_direct E n a heq
      -- Now reduce `n = 0` and `n = s + 1` to `hfill_horn` + `underSliceLiftOfCornerExtension`.
      have hliftU : hsqU.HasLift := by
        cases n with
        | zero =>
          let F0 := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
          let GE := emptyAugmentation.{u}.obj E
          let aE := emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x)
          let φ := (relativeDaySliceOverMapFixedBaseEquiv F0 GE (Λ[1, (1 : Fin 2)] : SSet.{u}) aE) fU
          let e01_iso : (Δ[1] : SSet.{u}) ≅ simplicialJoin (Δ[0] : SSet.{u}) (Λ[1, (1 : Fin 2)] : SSet.{u}) :=
            (simplicialJoinStdSimplexIsoNat 0 0).symm ≪≫
              { hom := simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) hornOneOneIsoPoint.inv
                inv := simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) hornOneOneIsoPoint.hom
                hom_inv_id := by
                  rw [simplicialJoinMap_comp_general, Category.id_comp, hornOneOneIsoPoint.inv_hom_id,
                    simplicialJoinMap_id_id]
                inv_hom_id := by
                  rw [simplicialJoinMap_comp_general, Category.id_comp, hornOneOneIsoPoint.hom_inv_id,
                    simplicialJoinMap_id_id] }
          let e01_join : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (Λ[1, (1 : Fin 2)] : SSet.{u}) :=
            e01_iso.hom
          let d1 : (Δ[1] : SSet.{u}) ⟶ E := e01_join ≫ forgetAugmentation.map φ.1
          let d0 : (Δ[1] : SSet.{u}) ⟶ E := b
          have hcompat : SSet.horn.IsCompatible (n := 1) (i := Fin.last 2)
              (fun (j : Fin 3) (_ : j ≠ Fin.last 2) ↦ if j = 0 then d0 else d1) := by
            intro j₁ j₂ hj₁ hj₂ hne
            -- The only pair of distinct faces != 2 is {0, 1}, meeting at vertex 2.
            have hshared : SSet.stdSimplex.δ (0 : Fin 2) ≫ d0 = SSet.stdSimplex.δ (0 : Fin 2) ≫ d1 := by
              have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ e01_join =
                  hornOneOneIsoPoint.inv ≫
                    simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Λ[1, (1 : Fin 2)] : SSet.{u}) := by
                dsimp only [e01_join, e01_iso]
                rw [Iso.trans_hom, Iso.symm_hom]
                rw [← Category.assoc]
                have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdSimplexIsoNat 0 0).inv =
                    simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
                  apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
                    rightCone_rightInclusion_stdSimplex]
                  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
                  intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
                rw [h0, rightCone_rightInclusion_naturality]
              dsimp only [d0, d1]
              rw [← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)) e01_join, h1, Category.assoc]
              have hproj := (underSliceProjection_comp_eq_fixedBaseCone E x
                (Λ[1, (1 : Fin 2)] : SSet.{u}) fU).symm
              rw [hproj, ← Category.assoc]
              have hsq' := congrArg (hornOneOneIsoPoint.inv ≫ ·) hsqU.w
              rw [← Category.assoc, ← Category.assoc] at hsq'
              have hδ0 : hornOneOneIsoPoint.inv ≫ (SSet.horn 1 (1 : Fin 2)).ι =
                  SSet.stdSimplex.δ (0 : Fin 2) := by
                rw [← hornOneOneIsoPoint_hom_comp_coface, Iso.inv_hom_id_assoc]; rfl
              change ((hornOneOneIsoPoint.inv ≫ f) ≫
                  pullback.snd (SSet.yonedaEquiv.symm u) (underSliceProjection E x)) ≫
                  underSliceProjection E x =
                (hornOneOneIsoPoint.inv ≫ (SSet.horn 1 (1 : Fin 2)).ι) ≫ b at hsq'
              rw [hδ0] at hsq'
              exact hsq'.symm
            fin_cases j₁ <;> fin_cases j₂
            · exact absurd hne (by decide)
            · simpa using hshared
            · exact absurd rfl hj₂
            · exact absurd hne (by decide)
            · exact absurd hne (by decide)
            · exact absurd rfl hj₂
            · exact absurd rfl hj₁
            · exact absurd rfl hj₁
            · exact absurd rfl hj₁
          let a : (Λ[2, Fin.last 2] : SSet.{u}) ⟶ E := hcompat.desc
          have ha0 : SSet.horn.ι (Fin.last 2) (0 : Fin 3) (by decide) ≫ a = d0 := by
            simp [a]
          have ha1 : SSet.horn.ι (Fin.last 2) (1 : Fin 3) (by decide) ≫ a = d1 := by
            simp [a]
          have htrail : specialRightHornEdge a =
              SSet.yonedaEquiv (SSet.stdSimplex.map
                (SimplexCategory.Hom.mk
                  { toFun := fun t : Fin 2 ↦
                      if t = 0 then Fin.castSucc (Fin.last 0) else Fin.last 1
                    monotone' := by
                      intro c d hcd; fin_cases c <;> fin_cases d
                      · exact le_rfl
                      · exact Fin.le_last _
                      · exact absurd hcd (by decide)
                      · exact le_rfl }) ≫ b) := by
            rw [specialRightHornEdge_zero_eq_rightOuterHorn₂LastEdge]
            unfold rightOuterHorn₂LastEdge
            have hi0 : SSet.horn₂₂.ι₁₂ = SSet.horn.ι (Fin.last 2) (0 : Fin 3) (by decide) := by
              apply (cancel_mono (SSet.horn 2 (Fin.last 2)).ι).1
              apply SSet.yonedaEquiv.injective
              apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
            rw [hi0, ha0]
            dsimp only [d0]
            congr 1
            have hid : SSet.stdSimplex.map (SimplexCategory.Hom.mk
                { toFun := fun t : Fin 2 ↦ if t = 0 then Fin.castSucc (Fin.last 0) else Fin.last 1
                  monotone' := by
                    intro c d hcd; fin_cases c <;> fin_cases d
                    · exact le_rfl
                    · exact Fin.le_last _
                    · exact absurd hcd (by decide)
                    · exact le_rfl }) = 𝟙 (Δ[1] : SSet.{u}) := by
              apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
            rw [hid, Category.id_comp]
          have hbase : a ≫ p = (SSet.horn 2 (Fin.last 2)).ι ≫ deltaOneLeftCone g := by
            apply SSet.horn.hom_ext'
            intro j hj
            rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι]
            fin_cases j
            · change (SSet.horn.ι (Fin.last 2) (0 : Fin 3) (by decide) ≫ a) ≫ p =
                SSet.stdSimplex.δ (0 : Fin 3) ≫ deltaOneLeftCone g
              rw [ha0]
              apply deltaOne_hom_ext_vertices
              intro t
              dsimp only [d0, b]
              have hup : SSet.yonedaEquiv.symm u ≫ p = 𝟙 (Δ[1] : SSet.{u}) := by
                apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hpu]; rfl
              rw [Category.assoc g, hup, Category.comp_id, deltaOneLeftCone_δ_zero]
            · change (SSet.horn.ι (Fin.last 2) (1 : Fin 3) (by decide) ≫ a) ≫ p =
                SSet.stdSimplex.δ (1 : Fin 3) ≫ deltaOneLeftCone g
              rw [ha1]
              apply deltaOne_hom_ext_vertices
              intro t
              fin_cases t
              · -- vertex 0 of d1 is x, mapping to 0
                have hx0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ d1 =
                    SSet.yonedaEquiv.symm x := by
                  dsimp only [d1, e01_join, e01_iso]
                  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
                  have hL : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
                      (simplicialJoinStdSimplexIsoNat 0 0).inv ≫
                      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) hornOneOneIsoPoint.inv =
                      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Λ[1, (1 : Fin 2)] : SSet.{u}) := by
                    have h0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
                        (simplicialJoinStdSimplexIsoNat 0 0).inv =
                        simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
                      apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
                      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
                        simplicialJoinLeftInclusion_stdSimplex 0 0]
                      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
                      intro s; have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
                    rw [← Category.assoc, h0]
                    exact pointJoinLeftInclusion_naturality hornOneOneIsoPoint.inv
                  rw [hL]
                  exact simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase φ
                change (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ d1) ≫ p =
                  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
                    SSet.stdSimplex.δ (1 : Fin 3) ≫ deltaOneLeftCone g
                rw [hx0]
                apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
                apply SSet.stdSimplex.ext; intro s; have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
              · -- vertex 1 of d1 is vertex 1 of d0 = b(1), mapping to g(1)
                have h1 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
                    SSet.stdSimplex.δ (0 : Fin 2) := by
                  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
                  intro s; have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
                change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ d1 ≫ p =
                  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
                    SSet.stdSimplex.δ (1 : Fin 3) ≫ deltaOneLeftCone g
                rw [h1, ← Category.assoc]
                have hshared : SSet.stdSimplex.δ (0 : Fin 2) ≫ d1 =
                    SSet.stdSimplex.δ (0 : Fin 2) ≫ d0 := by
                  have h := hcompat (0 : Fin 3) (1 : Fin 3) (by decide) (by decide) (by decide)
                  simpa using h.symm
                rw [hshared]
                dsimp only [d0, b]
                have hup : SSet.yonedaEquiv.symm u ≫ p = 𝟙 (Δ[1] : SSet.{u}) := by
                  apply SSet.yonedaEquiv.injective
                  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hpu]; rfl
                rw [Category.assoc, Category.assoc g, hup, Category.comp_id]
                have hδ01 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
                    SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
                  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro s
                  have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
                rw [← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)), hδ01, Category.assoc,
                  deltaOneLeftCone_δ_zero]
            · exact absurd rfl hj
          obtain ⟨σ, hσ⟩ := hfill_horn a htrail hbase
          refine underSliceLiftOfCornerExtension E x hsqU
            ((simplicialJoinStdSimplexIsoNat 0 1).hom ≫ σ) ?_
          apply pushout.hom_ext
          · rw [underSliceLiftingCornerTop_inl, underSliceHornCornerMap_inl_assoc]
            have h_eq : (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.horn 1 (1 : Fin 2)).ι ≫
                (simplicialJoinStdSimplexIsoNat 0 1).hom) =
                (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) hornOneOneIsoPoint.hom ≫
                  (simplicialJoinStdSimplexIsoNat 0 0).hom) ≫
                  SSet.horn.ι (Fin.last 2) (1 : Fin 3) (by decide) ≫
                  (SSet.horn 2 (Fin.last 2)).ι := by
              rw [SSet.horn.ι_ι]
              apply (cancel_epi e01_iso.hom).1
              have hinv : e01_iso.inv =
                  simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) hornOneOneIsoPoint.hom ≫
                    (simplicialJoinStdSimplexIsoNat 0 0).hom := rfl
              rw [← hinv, ← Category.assoc e01_iso.hom, Iso.hom_inv_id_assoc]
              change ((simplicialJoinStdSimplexIsoNat 0 0).inv ≫
                  simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) hornOneOneIsoPoint.inv) ≫
                  simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.horn 1 (1 : Fin 2)).ι ≫
                  (simplicialJoinStdSimplexIsoNat 0 1).hom = SSet.stdSimplex.δ (1 : Fin 3)
              rw [Category.assoc, ← Category.assoc (simplicialJoinMap _ hornOneOneIsoPoint.inv),
                simplicialJoinMap_comp_general, Category.id_comp]
              have hδ0 : hornOneOneIsoPoint.inv ≫ (SSet.horn 1 (1 : Fin 2)).ι =
                  SSet.stdSimplex.δ (0 : Fin 2) := by
                rw [← hornOneOneIsoPoint_hom_comp_coface, Iso.inv_hom_id_assoc]; rfl
              rw [hδ0]
              apply stdSimplex_hom_ext_vertices
              intro t
              fin_cases t
              · change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ _ =
                  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ SSet.stdSimplex.δ (1 : Fin 3)
                have h0L : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
                    (simplicialJoinStdSimplexIsoNat 0 0).inv =
                    simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
                  apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
                    simplicialJoinLeftInclusion_stdSimplex 0 0]
                  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
                  intro s; have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
                rw [← Category.assoc, ← Category.assoc, h0L, pointJoinLeftInclusion_naturality,
                  simplicialJoinLeftInclusion_stdSimplex 0 1]
                apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
                intro s; have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
              · change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ _ =
                  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ SSet.stdSimplex.δ (1 : Fin 3)
                have h1R : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
                    (simplicialJoinStdSimplexIsoNat 0 0).inv =
                    simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
                  apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
                    rightCone_rightInclusion_stdSimplex]
                  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
                  intro s; have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
                rw [← Category.assoc, ← Category.assoc, h1R, ← rightCone_rightInclusion_naturality,
                  Category.assoc, rightCone_rightInclusion_stdSimplex]
                apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
                intro s; have hs : s = 0 := Fin.eq_zero s; subst hs; rfl
            change forgetAugmentation.map φ.1 =
              (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) (SSet.horn 1 (1 : Fin 2)).ι ≫
                (simplicialJoinStdSimplexIsoNat 0 1).hom) ≫ σ
            rw [h_eq, Category.assoc, Category.assoc, Category.assoc, hσ, ha1]
            dsimp only [d1, e01_join]
            have hinv : e01_iso.inv =
                simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) hornOneOneIsoPoint.hom ≫
                  (simplicialJoinStdSimplexIsoNat 0 0).hom := rfl
            rw [← Category.assoc (simplicialJoinMap _ hornOneOneIsoPoint.hom),
              ← hinv, ← Category.assoc e01_iso.inv, Iso.inv_hom_id, Category.id_comp]
          · rw [underSliceLiftingCornerTop_inr, underSliceHornCornerMap_inr_assoc]
            rw [← Category.assoc, rightCone_rightInclusion_stdSimplex]
            have hstd0 : SSet.stdSimplex.map (standardJoinRightOperator 0 (0 + 1)) =
                SSet.stdSimplex.δ (0 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
              intro t; fin_cases t <;> rfl
            have h0 : SSet.stdSimplex.δ (0 : Fin 3) =
                SSet.horn.ι (Fin.last 2) (0 : Fin 3) (by decide) ≫
                  (SSet.horn 2 (Fin.last 2)).ι := (SSet.horn.ι_ι _ _ _).symm
            rw [hstd0, h0, Category.assoc, hσ, ha0]
        | succ s =>
          let isoPush := positiveConeHornStandardPushoutIso.{u} s (Fin.last (s + 2))
          let D := representableJoinHornInitial.{u} 0 (s + 2) (Fin.last (s + 2)) ⊔
            SSet.stdSimplex.face (joinSigmaOneVertices 0 (s + 2) (∅ : Finset (Fin 1)))
          have hface : SSet.stdSimplex.face
              (joinSigmaOneVertices 0 (s + 2) (∅ : Finset (Fin 1))) =
              SSet.stdSimplex.face ({(0 : Fin (0 + (s + 2) + 2))}ᶜ) := by
            congr 1; ext j
            simp only [joinSigmaOneVertices, joinFirstVertices, joinSecondVertices,
              Finset.map_empty, Finset.empty_union, Finset.mem_map, Finset.mem_univ, true_and,
              Finset.mem_compl, Finset.mem_singleton]
            constructor
            · rintro ⟨a, rfl⟩ h; have := congrArg Fin.val h; simp at this
            · intro hj
              have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using h))
              exact ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by change 1 + (j.val - 1) = j.val; omega)⟩
          have hD : D = SSet.horn (0 + (s + 2) + 1) (Fin.last (0 + (s + 2) + 1)) := by
            have h1 : D = SSet.horn (0 + (s + 2) + 1)
                (⟨(Fin.last (s + 2)).val + 1, by omega⟩ : Fin (0 + (s + 2) + 2)) := by
              dsimp only [D]; rw [hface]
              exact representableJoinHornInitial_sup_baseFace_eq_shiftedHorn (s + 1) (Fin.last (s + 2))
            have hidx : (⟨(Fin.last (s + 2)).val + 1, by omega⟩ : Fin (0 + (s + 2) + 2)) =
                Fin.last (0 + (s + 2) + 1) := by
              apply Fin.ext; simp
            rw [hidx] at h1
            exact h1
          have hhorn_nat : (Λ[s + 3, Fin.last (s + 3)] : SSet.{u}) =
              (SSet.horn (0 + (s + 2) + 1) (Fin.last (0 + (s + 2) + 1)) : SSet.{u}) := by
            have haux : ∀ {a b : ℕ}, a = b →
                (SSet.horn a (Fin.last a) : SSet.{u}) = (SSet.horn b (Fin.last b) : SSet.{u}) := by
              rintro a _ rfl; rfl
            exact haux (by omega)
          let isoApex : (Λ[s + 3, Fin.last (s + 3)] : SSet.{u}) ≅
              pushout (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Λ[s + 2, Fin.last (s + 2)])
                (SSet.horn (s + 2) (Fin.last (s + 2))).ι :=
            (eqToIso (hhorn_nat.trans (congrArg Subfunctor.toFunctor hD.symm))) ≪≫ isoPush
          have hcorner : isoApex.hom ≫ underSliceHornCornerMap (s + 2) (Fin.last (s + 2)) =
              (SSet.horn (s + 3) (Fin.last (s + 3))).ι ≫
                eqToHom (show (Δ[s + 3] : SSet.{u}) = Δ[0 + (s + 2) + 1] by rw [Nat.zero_add]) ≫
                (simplicialJoinStdSimplexIsoNat 0 (s + 2)).inv := by
            rw [underSliceHornCornerMap_eq_of_fac (s + 2) (Fin.last (s + 2)) _
              (positiveConeHornStandardCornerMap_inl s (Fin.last (s + 2)))
              (positiveConeHornStandardCornerMap_inr s (Fin.last (s + 2)))]
            dsimp only [isoApex, positiveConeHornStandardCornerMap]
            rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
            dsimp only [positiveCanonicalConeHornCornerMap]
            rw [← Category.assoc]
            have hsub : (eqToIso (hhorn_nat.trans (congrArg Subfunctor.toFunctor hD.symm))).hom ≫
                D.ι = (SSet.horn (s + 3) (Fin.last (s + 3))).ι ≫
                  eqToHom (show (Δ[s + 3] : SSet.{u}) = Δ[0 + (s + 2) + 1] by rw [Nat.zero_add]) := by
              have hstep1 : ∀ {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B),
                  (eqToIso (congrArg Subfunctor.toFunctor h)).hom ≫ B.ι = A.ι := by
                rintro X A _ rfl; simp
              have hstep2 : ∀ {a b : ℕ} (h : a = b) (heq : (SSet.horn a (Fin.last a) : SSet.{u}) =
                  (SSet.horn b (Fin.last b) : SSet.{u})),
                  (eqToIso heq).hom ≫ (SSet.horn b (Fin.last b)).ι =
                    (SSet.horn a (Fin.last a)).ι ≫ eqToHom (by rw [h]) := by
                rintro a _ rfl _; simp
              rw [show (eqToIso (hhorn_nat.trans (congrArg Subfunctor.toFunctor hD.symm))).hom =
                (eqToIso hhorn_nat).hom ≫ (eqToIso (congrArg Subfunctor.toFunctor hD.symm)).hom by simp,
                Category.assoc, hstep1 hD.symm]
              exact hstep2 (show s + 3 = 0 + (s + 2) + 1 by omega) hhorn_nat
            rw [hsub, Category.assoc]
          let a : (Λ[s + 3, Fin.last (s + 3)] : SSet.{u}) ⟶ E :=
            isoApex.hom ≫ underSliceLiftingCornerTop E x hsqU
          have hι0_a : SSet.horn.ι (Fin.last (s + 3)) (0 : Fin (s + 4)) (by
              intro h; have := congrArg Fin.val h; simp at this) ≫ a = b := by
            have hR : SSet.horn.ι (Fin.last (s + 3)) (0 : Fin (s + 4)) (by
                intro h; have := congrArg Fin.val h; simp at this) ≫ isoApex.hom =
                pushout.inr (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Λ[s + 2, Fin.last (s + 2)])
                  (SSet.horn (s + 2) (Fin.last (s + 2))).ι := by
              have hmono : Mono (underSliceHornCornerMap (s + 2) (Fin.last (s + 2))) := by
                have hfact : underSliceHornCornerMap (s + 2) (Fin.last (s + 2)) =
                    isoApex.inv ≫ (SSet.horn (s + 3) (Fin.last (s + 3))).ι ≫
                      eqToHom (show (Δ[s + 3] : SSet.{u}) = Δ[0 + (s + 2) + 1] by rw [Nat.zero_add]) ≫
                      (simplicialJoinStdSimplexIsoNat 0 (s + 2)).inv := by
                  rw [← hcorner, Iso.inv_hom_id_assoc]
                rw [hfact]
                infer_instance
              apply (cancel_mono (underSliceHornCornerMap (s + 2) (Fin.last (s + 2)))).1
              rw [Category.assoc, hcorner, ← Category.assoc, SSet.horn.ι_ι,
                underSliceHornCornerMap_inr]
              apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom).1
              rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
                rightCone_rightInclusion_stdSimplex]
              apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro t
              have haux : ∀ {m : ℕ} (h : s + 3 = m),
                  (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin (s + 4)) ≫
                    eqToHom (show (Δ[s + 3] : SSet.{u}) = Δ[m] by rw [h]))) t =
                    (Fin.succ t).cast (by omega) := by
                rintro _ rfl; rfl
              exact (haux (by omega)).trans (by
                apply Fin.ext
                change (Fin.succ t).val = (standardJoinRightOperator 0 (s + 2)).toOrderHom t
                dsimp [standardJoinRightOperator]
                omega)
            dsimp only [a]
            rw [← Category.assoc, hR, underSliceLiftingCornerTop_inr]
          have htrail : specialRightHornEdge a =
              SSet.yonedaEquiv (SSet.stdSimplex.map
                (SimplexCategory.Hom.mk
                  { toFun := fun t : Fin 2 ↦
                      if t = 0 then Fin.castSucc (Fin.last (s + 1)) else Fin.last (s + 2)
                    monotone' := by
                      intro c d hcd; fin_cases c <;> fin_cases d
                      · exact le_rfl
                      · exact Fin.le_last _
                      · exact absurd hcd (by decide)
                      · exact le_rfl }) ≫ b) := by
            unfold specialRightHornEdge
            rw [← hι0_a, ← Category.assoc]
            congr 1
            have hmap_eq : specialRightHornTrailingEdge (s + 1) =
                SSet.stdSimplex.map (SimplexCategory.Hom.mk
                  { toFun := fun t : Fin 2 ↦
                      if t = 0 then Fin.castSucc (Fin.last (s + 1)) else Fin.last (s + 2)
                    monotone' := by
                      intro c d hcd; fin_cases c <;> fin_cases d
                      · exact le_rfl
                      · exact Fin.le_last _
                      · exact absurd hcd (by decide)
                      · exact le_rfl }) ≫
                  SSet.horn.ι (Fin.last (s + 3)) (0 : Fin (s + 4)) (by
                    intro h; have := congrArg Fin.val h; simp at this) := by
              apply (cancel_mono (SSet.horn (s + 3) (Fin.last (s + 3))).ι).1
              rw [Category.assoc, SSet.horn.ι_ι]
              unfold specialRightHornTrailingEdge
              rw [SSet.Subcomplex.lift_ι]
              apply SSet.yonedaEquiv.injective
              apply SSet.stdSimplex.ext
              intro t; fin_cases t <;> rfl
            exact congrArg (· ≫ a) hmap_eq
          have hbase : a ≫ p = (SSet.horn (s + 3) (Fin.last (s + 3))).ι ≫ deltaOneLeftCone g := by
            -- Both sides are maps `Λ[s + 3, Fin.last (s + 3)] ⟶ Δ[1]`; check on all simplices via
            -- vertices, or directly via `a ≫ p` on `pushout.inl` and `pushout.inr`!
            apply (cancel_epi isoApex.inv).1
            rw [← Category.assoc, isoApex.inv_hom_id_assoc]
            -- Transport `hcorner` to `(isoApex.inv ≫ horn.ι) = underSliceHornCornerMap ≫ iso.hom`
            have hcorner' : isoApex.inv ≫ (SSet.horn (s + 3) (Fin.last (s + 3))).ι =
                underSliceHornCornerMap (s + 2) (Fin.last (s + 2)) ≫
                  (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom ≫
                  eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[s + 3] by rw [Nat.zero_add]) := by
              have h1 := congrArg (isoApex.inv ≫ · ≫ (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom ≫
                eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[s + 3] by rw [Nat.zero_add])) hcorner
              simp only [Iso.inv_hom_id_assoc, Category.assoc,
                eqToHom_trans, eqToHom_refl, Category.comp_id] at h1
              exact h1.symm
            rw [← Category.assoc, hcorner', Category.assoc]
            have hmono_join : Mono (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                (SSet.horn (s + 2) (Fin.last (s + 2))).ι ≫
                (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom) := by
              have hmonoC : Mono (underSliceHornCornerMap (s + 2) (Fin.last (s + 2))) := by
                have hfact : underSliceHornCornerMap (s + 2) (Fin.last (s + 2)) =
                    isoApex.inv ≫ (SSet.horn (s + 3) (Fin.last (s + 3))).ι ≫
                      eqToHom (show (Δ[s + 3] : SSet.{u}) = Δ[0 + (s + 2) + 1] by rw [Nat.zero_add]) ≫
                      (simplicialJoinStdSimplexIsoNat 0 (s + 2)).inv := by
                  rw [← hcorner, Iso.inv_hom_id_assoc]
                rw [hfact]
                infer_instance
              have hmonoInl : Mono (pushout.inl
                  (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) Λ[s + 2, Fin.last (s + 2)])
                  (SSet.horn (s + 2) (Fin.last (s + 2))).ι) := by
                have : (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderCobaseChange := by
                  change (MorphismProperty.monomorphisms
                    (SimplexCategoryᵒᵖ ⥤ Type u)).IsStableUnderCobaseChange
                  rw [← MorphismProperty.functorCategory_monomorphisms]
                  infer_instance
                exact (MorphismProperty.monomorphisms SSet.{u}).of_isPushout
                  (IsPushout.of_hasPushout _ _) (inferInstance)
              have hmonoM : Mono (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                  (SSet.horn (s + 2) (Fin.last (s + 2))).ι) := by
                rw [← underSliceHornCornerMap_inl]
                exact mono_comp _ _
              exact mono_comp _ _
            apply pushout.hom_ext
            · rw [underSliceLiftingCornerTop_inl_assoc, underSliceHornCornerMap_inl_assoc]
              -- Both sides are maps `Δ[0] ★ Λ[s + 2, Fin.last (s + 2)] ⟶ Δ[1]`.
              -- Check pointwise on every simplex `z` by pulling back to `Δ[k] ⟶ Δ[1]` and vertices!
              apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z
              have hpt : SSet.yonedaEquiv.symm z ≫
                  (forgetAugmentation.map
                    ((relativeDaySliceOverMapFixedBaseEquiv
                      (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
                      (emptyAugmentation.{u}.obj E)
                      (Λ[s + 2, Fin.last (s + 2)] : SSet.{u})
                      (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))) fU).1 ≫ p) =
                  SSet.yonedaEquiv.symm z ≫
                    (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                      (SSet.horn (s + 2) (Fin.last (s + 2))).ι ≫
                      (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom ≫
                      eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[s + 3] by rw [Nat.zero_add]) ≫
                      deltaOneLeftCone g) := by
                apply deltaOne_hom_ext_vertices
                intro j
                -- Every vertex of `Δ[0] ★ Λ[s + 2, _]` is either in the left factor `Δ[0]` or right factor `Λ`.
                let v : (simplicialJoin (Δ[0] : SSet.{u}) (Λ[s + 2, Fin.last (s + 2)] : SSet.{u})) _⦋0⦌ :=
                  SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop j) ≫
                    SSet.yonedaEquiv.symm z)
                let w : Fin (0 + (s + 2) + 1 + 1) :=
                  (SSet.stdSimplex.objEquiv ((simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                    (SSet.horn (s + 2) (Fin.last (s + 2))).ι ≫
                    (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom).app (op ⦋0⦌) v)).toOrderHom 0
                by_cases hw : w.val = 0
                · -- vertex `v` is the unique vertex of the left factor `Δ[0]`
                  have hvL : SSet.yonedaEquiv.symm v =
                      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Λ[s + 2, Fin.last (s + 2)] : SSet.{u}) := by
                    apply (cancel_mono (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                        (SSet.horn (s + 2) (Fin.last (s + 2))).ι ≫
                        (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom)).1
                    rw [← Category.assoc (simplicialJoinLeftInclusion _ _),
                      pointJoinLeftInclusion_naturality, simplicialJoinLeftInclusion_stdSimplex 0 (s + 2)]
                    apply SSet.yonedaEquiv.injective
                    apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht
                    apply Fin.ext
                    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
                    exact hw
                  have hpre : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop j) ≫
                      SSet.yonedaEquiv.symm z = SSet.yonedaEquiv.symm v := by
                    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
                  have hpre' : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋U.unop.len⦌ j) ≫
                      SSet.yonedaEquiv.symm z = SSet.yonedaEquiv.symm v := hpre
                  rw [← Category.assoc _ (SSet.yonedaEquiv.symm z),
                    ← Category.assoc _ (SSet.yonedaEquiv.symm z), hpre', hvL]
                  have hL_E : simplicialJoinLeftInclusion (Δ[0] : SSet.{u})
                      (Λ[s + 2, Fin.last (s + 2)] : SSet.{u}) ≫
                      forgetAugmentation.map
                        ((relativeDaySliceOverMapFixedBaseEquiv
                          (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
                          (emptyAugmentation.{u}.obj E)
                          (Λ[s + 2, Fin.last (s + 2)] : SSet.{u})
                          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))) fU).1 =
                      SSet.yonedaEquiv.symm x :=
                    simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase
                      ((relativeDaySliceOverMapFixedBaseEquiv
                        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
                        (emptyAugmentation.{u}.obj E)
                        (Λ[s + 2, Fin.last (s + 2)] : SSet.{u})
                        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))) fU)
                  rw [← Category.assoc, hL_E]
                  rw [← Category.assoc (simplicialJoinLeftInclusion _ _),
                    pointJoinLeftInclusion_naturality, ← Category.assoc (simplicialJoinLeftInclusion _ _),
                    simplicialJoinLeftInclusion_stdSimplex 0 (s + 2)]
                  apply SSet.yonedaEquiv.injective
                  rw [SSet.yonedaEquiv_comp]
                  change p.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = _
                  rw [Equiv.apply_symm_apply, hx]
                  apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht
                  have h0eq : ∀ {m : ℕ} (h : 0 + (s + 2) + 1 = m),
                      (SSet.yonedaEquiv (SSet.stdSimplex.map (standardJoinLeftOperator 0 (s + 2)) ≫
                        eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[m] by rw [h]))) 0 =
                        (0 : Fin (m + 1)) := by
                    rintro _ rfl; apply Fin.ext; rfl
                  have harg : SSet.stdSimplex.map (standardJoinLeftOperator 0 (s + 2)) ≫
                      eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[s + 3] by rw [Nat.zero_add]) =
                      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋s + 3⦌ 0) := by
                    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro u
                    have hu0 : u = 0 := Fin.eq_zero u; subst hu0; exact h0eq (by omega)
                  rw [← Category.assoc, harg, SSet.yonedaEquiv_comp]
                  have hnat0 := ConcreteCategory.congr_hom
                    ((deltaOneLeftCone g).naturality (SimplexCategory.const ⦋0⦌ ⦋s + 3⦌ 0).op)
                    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋s + 3⦌))
                  rw [show ((deltaOneLeftCone g).app (op ⦋0⦌))
                      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋s + 3⦌ 0))) =
                      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋s + 3⦌ 0).op
                        (SSet.yonedaEquiv (deltaOneLeftCone g)) from hnat0]
                  rfl
                · -- vertex `v` lies in the right factor `Λ[s + 2, Fin.last (s + 2)]`
                  let w' : Fin (s + 3) := ⟨w.val - 1, by
                    have hlt : w.val < s + 4 := by have := w.isLt; omega
                    omega⟩
                  obtain ⟨v', hv'⟩ := vertex_mem_horn_of_ge_two s (Fin.last (s + 2)) w'
                  have hvR : SSet.yonedaEquiv.symm v =
                      SSet.yonedaEquiv.symm v' ≫
                        simplicialJoinRightInclusion (Δ[0] : SSet.{u})
                          (Λ[s + 2, Fin.last (s + 2)] : SSet.{u}) := by
                    apply (cancel_mono (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                        (SSet.horn (s + 2) (Fin.last (s + 2))).ι ≫
                        (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom)).1
                    rw [Category.assoc, ← Category.assoc (simplicialJoinRightInclusion _ _),
                      ← rightCone_rightInclusion_naturality, Category.assoc,
                      rightCone_rightInclusion_stdSimplex]
                    apply SSet.yonedaEquiv.injective
                    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
                      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                    change (simplicialJoinMap (𝟙 (Δ[0] : SSet.{u}))
                        (SSet.horn (s + 2) (Fin.last (s + 2))).ι ≫
                        (simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom).app (op ⦋0⦌) v =
                      (SSet.stdSimplex.map (standardJoinRightOperator 0 (s + 2))).app (op ⦋0⦌)
                        ((SSet.horn (s + 2) (Fin.last (s + 2))).ι.app (op ⦋0⦌) v')
                    rw [hv']
                    apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht
                    apply Fin.ext
                    change w.val = (standardJoinRightOperator 0 (s + 2)).toOrderHom w'
                    dsimp [standardJoinRightOperator, w']; omega
                  have hpre : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop j) ≫
                      SSet.yonedaEquiv.symm z = SSet.yonedaEquiv.symm v :=
                    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
                  have hpre' : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋U.unop.len⦌ j) ≫
                      SSet.yonedaEquiv.symm z = SSet.yonedaEquiv.symm v := hpre
                  rw [← Category.assoc _ (SSet.yonedaEquiv.symm z),
                    ← Category.assoc _ (SSet.yonedaEquiv.symm z), hpre', hvR,
                    Category.assoc, Category.assoc,
                    ← Category.assoc (simplicialJoinRightInclusion _ _),
                    ← underSliceProjection_comp_eq_fixedBaseCone E x _ fU,
                    hsqU.w,
                    ← Category.assoc (simplicialJoinRightInclusion _ _),
                    ← rightCone_rightInclusion_naturality,
                    Category.assoc (SSet.horn (s + 2) (Fin.last (s + 2))).ι
                      (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[s + 2] : SSet.{u})),
                    ← Category.assoc (simplicialJoinRightInclusion _ _),
                    rightCone_rightInclusion_stdSimplex]
                  dsimp only [b]
                  have hup : SSet.yonedaEquiv.symm u ≫ p = 𝟙 (Δ[1] : SSet.{u}) := by
                    apply SSet.yonedaEquiv.injective
                    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hpu]; rfl
                  rw [Category.assoc, Category.assoc, hup, Category.comp_id]
                  have hstd_eq : SSet.stdSimplex.map (standardJoinRightOperator 0 (s + 2)) ≫
                      eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[s + 3] by rw [Nat.zero_add]) =
                      SSet.stdSimplex.δ (0 : Fin (s + 4)) := by
                    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro t
                    have haux : ∀ {m : ℕ} (h : 0 + (s + 2) + 1 = m),
                        (SSet.yonedaEquiv (SSet.stdSimplex.map (standardJoinRightOperator 0 (s + 2)) ≫
                          eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[m] by rw [h]))) t =
                          ((standardJoinRightOperator 0 (s + 2)).toOrderHom t).cast (by
                            change 0 + (s + 2) + 1 + 1 = m + 1; omega) := by
                      rintro _ rfl; rfl
                    exact (haux (by omega)).trans (by
                      apply Fin.ext
                      change ((standardJoinRightOperator 0 (s + 2)).toOrderHom t).val = (Fin.succ t).val
                      dsimp [standardJoinRightOperator]; omega)
                  rw [← Category.assoc (SSet.stdSimplex.map (standardJoinRightOperator 0 (s + 2))),
                    hstd_eq, deltaOneLeftCone_δ_zero]
              have := congrArg SSet.yonedaEquiv hpt
              simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc] using this
            · rw [underSliceLiftingCornerTop_inr_assoc, underSliceHornCornerMap_inr_assoc,
                ← Category.assoc (simplicialJoinRightInclusion _ _),
                ← Category.assoc (simplicialJoinRightInclusion _ _),
                rightCone_rightInclusion_stdSimplex]
              dsimp only [b]
              have hup : SSet.yonedaEquiv.symm u ≫ p = 𝟙 (Δ[1] : SSet.{u}) := by
                apply SSet.yonedaEquiv.injective
                rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hpu]; rfl
              rw [Category.assoc, hup, Category.comp_id]
              have hstd_eq : SSet.stdSimplex.map (standardJoinRightOperator 0 (s + 2)) ≫
                  eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[s + 3] by rw [Nat.zero_add]) =
                  SSet.stdSimplex.δ (0 : Fin (s + 4)) := by
                apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro t
                have haux : ∀ {m : ℕ} (h : 0 + (s + 2) + 1 = m),
                    (SSet.yonedaEquiv (SSet.stdSimplex.map (standardJoinRightOperator 0 (s + 2)) ≫
                      eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[m] by rw [h]))) t =
                      ((standardJoinRightOperator 0 (s + 2)).toOrderHom t).cast (by
                        change 0 + (s + 2) + 1 + 1 = m + 1; omega) := by
                  rintro _ rfl; rfl
                exact (haux (by omega)).trans (by
                  apply Fin.ext
                  change ((standardJoinRightOperator 0 (s + 2)).toOrderHom t).val = (Fin.succ t).val
                  dsimp [standardJoinRightOperator]; omega)
              rw [hstd_eq, deltaOneLeftCone_δ_zero]
          obtain ⟨σ, hσ⟩ := hfill_horn a htrail hbase
          refine underSliceLiftOfCornerExtension E x hsqU
            ((simplicialJoinStdSimplexIsoNat 0 (s + 2)).hom ≫
              eqToHom (show (Δ[0 + (s + 2) + 1] : SSet.{u}) = Δ[s + 3] by rw [Nat.zero_add]) ≫ σ) ?_
          apply (cancel_epi isoApex.hom).1
          rw [← Category.assoc, hcorner, Category.assoc, Category.assoc,
            ← Category.assoc (simplicialJoinStdSimplexIsoNat 0 (s + 2)).inv,
            Iso.inv_hom_id, Category.id_comp,
            ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp, hσ]
      obtain ⟨lU, hlU1, hlU2⟩ := hliftU.exists_lift
      let l : (Δ[n + 1] : SSet.{u}) ⟶
          pullback (SSet.yonedaEquiv.symm u) (underSliceProjection E x) :=
        pullback.lift g lU hlU2.symm
      refine CommSq.HasLift.mk' ⟨l, ?_, pullback.lift_fst _ _ _⟩
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, sq.w]
      · rw [Category.assoc, pullback.lift_snd, hlU1]

private lemma kanComplex_stdSimplex0_local : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  open scoped SSet.modelCategoryQuillen in
  apply (HomotopicalAlgebra.isFibrant_iff (Δ[0] : SSet.{u})).2
  change HomotopicalAlgebra.Fibration (Limits.terminalIsTerminal.from (Δ[0] : SSet.{u}))
  rw [HomotopicalAlgebra.fibration_iff]
  intro K L j _
  refine ⟨fun {f g} _ ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from L
    fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    fac_right := Limits.terminalIsTerminal.hom_ext _ _ }⟩⟩⟩

private lemma underSliceMap_fixedBase_join
    {E B : SSet.{u}} (p : E ⟶ B) (x : E _⦋0⦌) (K : SSet.{u})
    (f : K ⟶ underSlice E x) :
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj B) K
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))))
        (f ≫ underSliceMap p x)).1 =
      forgetAugmentation.{u}.map
        ((relativeDaySliceOverMapFixedBaseEquiv
          (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
          (emptyAugmentation.{u}.obj E) K
          (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))) f).1 ≫ p := by
  rw [relativeDaySliceOverMapFixedBaseEquiv_precomp_fst, Functor.map_comp]
  have hT : forgetAugmentation.{u}.map
      ((augmentedDayTensorLeft (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))).map
        (emptyAugmentation.{u}.map f)) =
      simplicialJoinMap (𝟙 (Δ[0] : SSet.{u})) f := by
    unfold simplicialJoinMap augmentedDayTensorLeft
    rw [emptyAugmentation.map_id]; rfl
  have hM : forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj B) (underSlice E x)
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm (p.app (op ⦋0⦌) x))))
        (underSliceMap p x)).1 =
      forgetAugmentation.{u}.map (underSliceUniversalCone E x).1 ≫ p := by
    unfold underSliceMap
    rw [Equiv.apply_symm_apply]
    exact forgetAugmentation_augmentedJoinMapOfUnderlying _ _ _ _
  rw [hT, hM, ← Category.assoc]
  congr 1
  have ht := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj E) (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))
    f (𝟙 (underSlice E x))
  rw [Category.comp_id] at ht
  have hmap := congrArg forgetAugmentation.{u}.map ht
  rw [Functor.map_comp, hT] at hmap
  exact hmap.symm

private lemma underSliceMap_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A _⦋0⦌) :
    underSliceMap f x ≫ underSliceMap g (f.app (op ⦋0⦌) x) =
      underSliceMap (f ≫ g) x := by
  apply (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj C) (underSlice A x)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm ((f ≫ g).app (op ⦋0⦌) x)))).injective
  apply Subtype.ext; apply augmentedMapToEmptyAugmentation_ext
  have h1 := underSliceMap_fixedBase_join g (f.app (op ⦋0⦌) x) (underSlice A x) (underSliceMap f x)
  have h2 := underSliceMap_fixedBase_join f x (underSlice A x) (𝟙 (underSlice A x))
  have h3 := underSliceMap_fixedBase_join (f ≫ g) x (underSlice A x) (𝟙 (underSlice A x))
  rw [Category.id_comp] at h2 h3
  refine Eq.trans h1 ?_
  rw [h2, h3, Category.assoc]

private lemma underSliceMap_id {A : SSet.{u}} (x : A _⦋0⦌) :
    underSliceMap (𝟙 A) x = 𝟙 (underSlice A x) := by
  apply (relativeDaySliceOverMapFixedBaseEquiv
    (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
    (emptyAugmentation.{u}.obj A) (underSlice A x)
    (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm x))).injective
  apply Subtype.ext; apply augmentedMapToEmptyAugmentation_ext
  have h := underSliceMap_fixedBase_join (𝟙 A) x (underSlice A x) (𝟙 (underSlice A x))
  rw [Category.id_comp] at h
  exact h.trans (Category.comp_id _)

private lemma leftMappingSpaceToUnderSlice_eq_pullback_fst {C : SSet.{u}} (x y : C _⦋0⦌) :
    leftMappingSpaceToUnderSlice C x y =
      pullback.fst (underSliceProjection C x) (endpointVertex C y) :=
  rfl

private lemma leftMappingSpaceMap_comp_toUnderSlice
    {A B : SSet.{u}} (f : A ⟶ B) (x y : A _⦋0⦌) :
    leftMappingSpaceMap f x y ≫
      leftMappingSpaceToUnderSlice B (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
    leftMappingSpaceToUnderSlice A x y ≫ underSliceMap f x :=
  pullback.lift_fst _ _ _

private lemma leftMappingSpaceMap_comp_toUnderSlice_assoc
    {A B Z : SSet.{u}} (f : A ⟶ B) (x y : A _⦋0⦌)
    (g : underSlice B (f.app (op ⦋0⦌) x) ⟶ Z) :
    leftMappingSpaceMap f x y ≫
      leftMappingSpaceToUnderSlice B (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≫ g =
    leftMappingSpaceToUnderSlice A x y ≫ underSliceMap f x ≫ g := by
  rw [← Category.assoc, leftMappingSpaceMap_comp_toUnderSlice, Category.assoc]

private lemma leftMappingSpace_eqToHom_toUnderSlice
    {C : SSet.{u}} {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    eqToHom (congrArg₂ (leftMappingSpace C) hx hy) ≫ leftMappingSpaceToUnderSlice C x₂ y₂ =
      leftMappingSpaceToUnderSlice C x₁ y₁ ≫ eqToHom (congrArg (underSlice C) hx) := by
  subst hx hy; simp

private lemma leftMappingSpaceMap_comp
    {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (x y : A _⦋0⦌) :
    leftMappingSpaceMap f x y ≫
      leftMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
    leftMappingSpaceMap (f ≫ g) x y := by
  apply pullback.hom_ext
  · change leftMappingSpaceMap f x y ≫
        (leftMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≫
          leftMappingSpaceToUnderSlice C (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
            (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))) =
      leftMappingSpaceMap (f ≫ g) x y ≫
        leftMappingSpaceToUnderSlice C ((f ≫ g).app (op ⦋0⦌) x) ((f ≫ g).app (op ⦋0⦌) y)
    rw [leftMappingSpaceMap_comp_toUnderSlice, leftMappingSpaceMap_comp_toUnderSlice_assoc,
      leftMappingSpaceMap_comp_toUnderSlice, ← underSliceMap_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Extract the edge `Δ[1] ⟶ B` corresponding to a `0`-simplex `e` of
`leftMappingSpace B b₀ b₁`. -/
def leftMappingSpaceEdgeOfVertex {B : SSet.{u}} {b₀ b₁ : B _⦋0⦌}
    (e : (leftMappingSpace B b₀ b₁) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ B :=
  (simplicialJoinStdSimplexIsoNat 0 0).inv ≫
    forgetAugmentation.{u}.map
      ((relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj B)
        (Δ[0] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm b₀)))
        (SSet.yonedaEquiv.symm e ≫ leftMappingSpaceToUnderSlice B b₀ b₁)).1

lemma leftMappingSpaceEdgeOfVertex_zero {B : SSet.{u}} {b₀ b₁ : B _⦋0⦌}
    (e : (leftMappingSpace B b₀ b₁) _⦋0⦌) :
    (leftMappingSpaceEdgeOfVertex e).app (op ⦋0⦌) deltaOneZero = b₀ := by
  have h0 : SSet.yonedaEquiv.symm deltaOneZero ≫ (simplicialJoinStdSimplexIsoNat 0 0).inv =
      simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
    apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      simplicialJoinLeftInclusion_stdSimplex 0 0]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
    intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
  have hcomp : SSet.yonedaEquiv.symm deltaOneZero ≫ leftMappingSpaceEdgeOfVertex e =
      SSet.yonedaEquiv.symm b₀ := by
    dsimp only [leftMappingSpaceEdgeOfVertex]
    rw [← Category.assoc, h0]
    exact simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase _
  have := congrArg SSet.yonedaEquiv hcomp
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using this

lemma leftMappingSpaceEdgeOfVertex_one {B : SSet.{u}} {b₀ b₁ : B _⦋0⦌}
    (e : (leftMappingSpace B b₀ b₁) _⦋0⦌) :
    (leftMappingSpaceEdgeOfVertex e).app (op ⦋0⦌) deltaOneOne = b₁ := by
  have h1 : SSet.yonedaEquiv.symm deltaOneOne ≫ (simplicialJoinStdSimplexIsoNat 0 0).inv =
      simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
    apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      rightCone_rightInclusion_stdSimplex]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
    intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
  have hcomp : SSet.yonedaEquiv.symm deltaOneOne ≫ leftMappingSpaceEdgeOfVertex e =
      SSet.yonedaEquiv.symm b₁ := by
    dsimp only [leftMappingSpaceEdgeOfVertex]
    rw [← Category.assoc, h1, ← underSliceProjection_comp_eq_fixedBaseCone, Category.assoc]
    change SSet.yonedaEquiv.symm e ≫
      pullback.fst (underSliceProjection B b₀) (endpointVertex B b₁) ≫
      underSliceProjection B b₀ = _
    rw [pullback.condition, ← Category.assoc]
    have hterm : SSet.yonedaEquiv.symm e ≫
        pullback.snd (underSliceProjection B b₀) (endpointVertex B b₁) = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b₁ = b₁
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext k; fin_cases k; rfl
    rw [hconst, op_id]
    exact ConcreteCategory.congr_hom (B.map_id (op ⦋0⦌)) b₁
  have := congrArg SSet.yonedaEquiv hcomp
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using this

lemma leftMappingSpaceMap_leftMappingSpaceEdgeOfVertex {B : SSet.{u}} {b₀ b₁ : B _⦋0⦌}
    (e : (leftMappingSpace B b₀ b₁) _⦋0⦌) :
    (leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
      leftMappingSpaceMap (leftMappingSpaceEdgeOfVertex e) deltaOneZero deltaOneOne ≫
      eqToHom (congrArg₂ (leftMappingSpace B)
        (leftMappingSpaceEdgeOfVertex_zero e) (leftMappingSpaceEdgeOfVertex_one e)) =
      endpointVertex (leftMappingSpace B b₀ b₁) e := by
  let eEdge := leftMappingSpaceEdgeOfVertex e
  have he0 := leftMappingSpaceEdgeOfVertex_zero e
  have he1 := leftMappingSpaceEdgeOfVertex_one e
  have hpt : (leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
      leftMappingSpaceMap eEdge deltaOneZero deltaOneOne ≫
      eqToHom (congrArg₂ (leftMappingSpace B) he0 he1) = SSet.yonedaEquiv.symm e := by
    apply pullback.hom_ext
    · rw [← leftMappingSpaceToUnderSlice_eq_pullback_fst, Category.assoc, Category.assoc,
        leftMappingSpace_eqToHom_toUnderSlice he0 he1,
        leftMappingSpaceMap_comp_toUnderSlice_assoc]
      apply (relativeDaySliceOverMapFixedBaseEquiv
        (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
        (emptyAugmentation.{u}.obj B)
        (Δ[0] : SSet.{u})
        (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm b₀))).injective
      apply Subtype.ext
      apply augmentedMapToEmptyAugmentation_ext
      have hnat := underSliceMap_fixedBase_join eEdge deltaOneZero (Δ[0] : SSet.{u})
        ((leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
          leftMappingSpaceToUnderSlice (Δ[1] : SSet.{u}) deltaOneZero deltaOneOne)
      have heq_u :
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv
              (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
              (emptyAugmentation.{u}.obj B)
              (Δ[0] : SSet.{u})
              (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm b₀)))
              (((leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
                leftMappingSpaceToUnderSlice (Δ[1] : SSet.{u}) deltaOneZero deltaOneOne) ≫
                underSliceMap eEdge deltaOneZero ≫
                eqToHom (congrArg (underSlice B) he0))).1 =
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv
              (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
              (emptyAugmentation.{u}.obj (Δ[1] : SSet.{u}))
              (Δ[0] : SSet.{u})
              (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm deltaOneZero)))
              ((leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
                leftMappingSpaceToUnderSlice (Δ[1] : SSet.{u}) deltaOneZero deltaOneOne)).1 ≫
            eEdge := by
        have htrans : ∀ {b' : B _⦋0⦌} (hb : b' = b₀) (f : (Δ[0] : SSet.{u}) ⟶ underSlice B b'),
            forgetAugmentation.{u}.map
              ((relativeDaySliceOverMapFixedBaseEquiv
                (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
                (emptyAugmentation.{u}.obj B)
                (Δ[0] : SSet.{u})
                (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm b₀)))
                (f ≫ eqToHom (congrArg (underSlice B) hb))).1 =
            forgetAugmentation.{u}.map
              ((relativeDaySliceOverMapFixedBaseEquiv
                (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
                (emptyAugmentation.{u}.obj B)
                (Δ[0] : SSet.{u})
                (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm b'))) f).1 := by
          rintro _ rfl f; simp
        rw [← Category.assoc, htrans he0, Category.assoc]
        exact hnat
      rw [← Category.assoc, heq_u]
      have hpt_join :
          forgetAugmentation.{u}.map
            ((relativeDaySliceOverMapFixedBaseEquiv
              (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
              (emptyAugmentation.{u}.obj (Δ[1] : SSet.{u}))
              (Δ[0] : SSet.{u})
              (emptyAugmentation.{u}.map (SSet.yonedaEquiv.symm deltaOneZero)))
              ((leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
                leftMappingSpaceToUnderSlice (Δ[1] : SSet.{u}) deltaOneZero deltaOneOne)).1 =
          (simplicialJoinStdSimplexIsoNat 0 0).hom := by
        apply (cancel_epi (simplicialJoinStdSimplexIsoNat 0 0).inv).1
        rw [Iso.inv_hom_id]
        apply deltaOne_hom_ext_vertices
        intro j
        fin_cases j
        · have h0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + 0 + 1⦌ 0) ≫
              (simplicialJoinStdSimplexIsoNat 0 0).inv =
              simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
            apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
              simplicialJoinLeftInclusion_stdSimplex 0 0]
            apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
            intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
          rw [← Category.assoc]
          change (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + 0 + 1⦌ 0) ≫
              (simplicialJoinStdSimplexIsoNat 0 0).inv) ≫ _ =
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + 0 + 1⦌ 0) ≫ 𝟙 _
          rw [h0, simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase,
            Category.comp_id]
          apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
          intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
        · have h1 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + 0 + 1⦌ 1) ≫
              (simplicialJoinStdSimplexIsoNat 0 0).inv =
              simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
            apply (cancel_mono (simplicialJoinStdSimplexIsoNat 0 0).hom).1
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
              rightCone_rightInclusion_stdSimplex]
            apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
            intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
          rw [← Category.assoc]
          change (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + 0 + 1⦌ 1) ≫
              (simplicialJoinStdSimplexIsoNat 0 0).inv) ≫ _ =
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + 0 + 1⦌ 1) ≫ 𝟙 _
          rw [h1, ← underSliceProjection_comp_eq_fixedBaseCone, Category.assoc]
          change (leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
            pullback.fst (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
              (endpointVertex (Δ[1] : SSet.{u}) deltaOneOne) ≫
            underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero = _
          rw [pullback.condition, ← Category.assoc]
          have hterm : (leftMappingSpaceDeltaOneIso deltaOneOne).inv ≫
              pullback.snd (underSliceProjection (Δ[1] : SSet.{u}) deltaOneZero)
                (endpointVertex (Δ[1] : SSet.{u}) deltaOneOne) = 𝟙 (Δ[0] : SSet.{u}) :=
            SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hterm, Category.id_comp, Category.comp_id]
          apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext
          intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
      rw [hpt_join]
      dsimp only [eEdge, leftMappingSpaceEdgeOfVertex]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine hpt.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change e = (leftMappingSpace B b₀ b₁).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op e
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext k; fin_cases k; rfl
  rw [hconst, op_id]
  exact (ConcreteCategory.congr_hom ((leftMappingSpace B b₀ b₁).map_id (op ⦋0⦌)) e).symm

private lemma natTrans_δ {X Y : SSet.{u}} (f : X ⟶ Y) (k : Fin 2) (u : X _⦋1⦌) :
    f.app (op ⦋0⦌) (X.δ k u) = Y.δ k (f.app (op ⦋1⦌) u) :=
  NatTrans.naturality_apply f (SimplexCategory.δ k).op u

private lemma leftMappingSpace_eqToHom_toUnderSlice_assoc {E : SSet.{u}}
    {x x' y y' : E _⦋0⦌} (hx : x = x') (hy : y = y') {Z : SSet.{u}}
    (g : underSlice E x' ⟶ Z) :
    eqToHom (congrArg₂ (leftMappingSpace E) hx hy) ≫
      leftMappingSpaceToUnderSlice E x' y' ≫ g =
    leftMappingSpaceToUnderSlice E x y ≫
      eqToHom (congrArg (underSlice E) hx) ≫ g := by
  rw [← Category.assoc, leftMappingSpace_eqToHom_toUnderSlice hx hy, Category.assoc]

private lemma leftMappingSpaceMap_eqToHom_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x y : A _⦋0⦌) {x' y' : B _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    leftMappingSpaceMap f x y ≫ eqToHom (congrArg₂ (leftMappingSpace B) hx hy) ≫
      leftMappingSpaceMap g x' y' =
    leftMappingSpaceMap (f ≫ g) x y ≫
      eqToHom (congrArg₂ (leftMappingSpace C)
        (congrArg (g.app (op ⦋0⦌)) hx) (congrArg (g.app (op ⦋0⦌)) hy)) := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, leftMappingSpaceMap_comp]

private lemma eqToHom_comp_leftMappingSpaceMap {A B : SSet.{u}} (f : A ⟶ B)
    {x₁ x₂ y₁ y₂ : A _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    eqToHom (congrArg₂ (leftMappingSpace A) hx hy) ≫ leftMappingSpaceMap f x₂ y₂ =
    leftMappingSpaceMap f x₁ y₁ ≫
      eqToHom (congrArg₂ (leftMappingSpace B)
        (congrArg (f.app (op ⦋0⦌)) hx) (congrArg (f.app (op ⦋0⦌)) hy)) := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma leftMappingSpaceMap_congr_eqToHom {A B : SSet.{u}} {f g : A ⟶ B} (hfg : f = g)
    (x y : A _⦋0⦌) {x' y' : B _⦋0⦌}
    (hfx : f.app (op ⦋0⦌) x = x') (hfy : f.app (op ⦋0⦌) y = y')
    (hgx : g.app (op ⦋0⦌) x = x') (hgy : g.app (op ⦋0⦌) y = y') :
    leftMappingSpaceMap f x y ≫ eqToHom (congrArg₂ (leftMappingSpace B) hfx hfy) =
    leftMappingSpaceMap g x y ≫ eqToHom (congrArg₂ (leftMappingSpace B) hgx hgy) := by
  subst hfg; rfl

private lemma isIso_fst_of_isPullback_of_isIso_snd {C : Type*} [Category C]
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [IsIso g] : IsIso fst :=
  ⟨⟨h.lift (𝟙 X) (f ≫ inv g) (by simp),
    h.hom_ext (by simp) (by simp [← cancel_mono g, h.w]),
    by simp⟩⟩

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

/-- Parameterized pullback-fiber identification for `leftMappingSpaceMap p x y ≫ eqToHom`,
avoiding `let`-binding unfolding when matching two fibrations `p₁, p₂` over `B`. -/
private lemma leftMappingSpace_fiber_isPullback_gen
    {E B : SSet.{u}} (p : E ⟶ B) {b₀ b₁ : B _⦋0⦌}
    (x y : E _⦋0⦌) (hxB : p.app (op ⦋0⦌) x = b₀) (hyB : p.app (op ⦋0⦌) y = b₁)
    (e : (leftMappingSpace B b₀ b₁) _⦋0⦌)
    (xTilde yTilde : (pullback (leftMappingSpaceEdgeOfVertex e) p) _⦋0⦌)
    (hx1 : (pullback.fst (leftMappingSpaceEdgeOfVertex e) p).app (op ⦋0⦌) xTilde = deltaOneZero)
    (hx2 : (pullback.snd (leftMappingSpaceEdgeOfVertex e) p).app (op ⦋0⦌) xTilde = x)
    (hy1 : (pullback.fst (leftMappingSpaceEdgeOfVertex e) p).app (op ⦋0⦌) yTilde = deltaOneOne)
    (hy2 : (pullback.snd (leftMappingSpaceEdgeOfVertex e) p).app (op ⦋0⦌) yTilde = y) :
    IsPullback
      (leftMappingSpaceMap (pullback.snd (leftMappingSpaceEdgeOfVertex e) p) xTilde yTilde ≫
        eqToHom (congrArg₂ (leftMappingSpace E) hx2 hy2))
      (leftMappingSpaceMap (pullback.fst (leftMappingSpaceEdgeOfVertex e) p) xTilde yTilde ≫
        eqToHom (congrArg₂ (leftMappingSpace (Δ[1] : SSet.{u})) hx1 hy1) ≫
        (leftMappingSpaceDeltaOneIso deltaOneOne).hom)
      (leftMappingSpaceMap p x y ≫ eqToHom (congrArg₂ (leftMappingSpace B) hxB hyB))
      (endpointVertex (leftMappingSpace B b₀ b₁) e) := by
  let eEdge := leftMappingSpaceEdgeOfVertex e
  have hpb0 := leftMappingSpace_isPullback (IsPullback.of_hasPullback eEdge p) xTilde yTilde
  have hR : (leftMappingSpaceDeltaOneIso deltaOneOne).hom ≫
      endpointVertex (leftMappingSpace B b₀ b₁) e =
    leftMappingSpaceMap eEdge deltaOneZero deltaOneOne ≫
      eqToHom (congrArg₂ (leftMappingSpace B)
        (leftMappingSpaceEdgeOfVertex_zero e) (leftMappingSpaceEdgeOfVertex_one e)) := by
    rw [← leftMappingSpaceMap_leftMappingSpaceEdgeOfVertex e, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  have hTop : eqToHom (congrArg₂ (leftMappingSpace (Δ[1] : SSet.{u})) hx1 hy1) ≫
      leftMappingSpaceMap eEdge deltaOneZero deltaOneOne =
    leftMappingSpaceMap eEdge ((pullback.fst eEdge p).app (op ⦋0⦌) xTilde)
      ((pullback.fst eEdge p).app (op ⦋0⦌) yTilde) ≫
      eqToHom (congrArg₂ (leftMappingSpace B)
        (congrArg (eEdge.app (op ⦋0⦌)) hx1) (congrArg (eEdge.app (op ⦋0⦌)) hy1)) := by
    revert hx1 hy1
    generalize (pullback.fst eEdge p).app (op ⦋0⦌) xTilde = u'
    generalize (pullback.fst eEdge p).app (op ⦋0⦌) yTilde = v'
    rintro rfl rfl; simp
  refine IsPullback.of_iso hpb0.flip (Iso.refl _)
    (eqToIso (congrArg₂ (leftMappingSpace E) hx2 hy2))
    (eqToIso (congrArg₂ (leftMappingSpace (Δ[1] : SSet.{u})) hx1 hy1) ≪≫
      leftMappingSpaceDeltaOneIso deltaOneOne)
    (eqToIso (congrArg₂ (leftMappingSpace B)
      ((congrArg (eEdge.app (op ⦋0⦌)) hx1).trans (leftMappingSpaceEdgeOfVertex_zero e))
      ((congrArg (eEdge.app (op ⦋0⦌)) hy1).trans (leftMappingSpaceEdgeOfVertex_one e))))
    (by rw [Iso.refl_hom, Category.id_comp]; rfl)
    (by rw [Iso.refl_hom, Category.id_comp, Iso.trans_hom, eqToIso.hom])
    (by
      rw [eqToIso.hom, eqToIso.hom, Category.assoc, eqToHom_trans]
      have hgen : ∀ {x' y' : E _⦋0⦌} (hx' : x' = x) (hy' : y' = y),
          leftMappingSpaceMap p x' y' ≫
            eqToHom (congrArg₂ (leftMappingSpace B)
              ((congrArg (p.app (op ⦋0⦌)) hx').trans hxB)
              ((congrArg (p.app (op ⦋0⦌)) hy').trans hyB)) =
          eqToHom (congrArg₂ (leftMappingSpace E) hx' hy') ≫
            leftMappingSpaceMap p x y ≫ eqToHom (congrArg₂ (leftMappingSpace B) hxB hyB) := by
        rintro _ _ rfl rfl; simp
      exact hgen hx2 hy2)
    (by
      rw [Iso.trans_hom, eqToIso.hom, eqToIso.hom, Category.assoc, hR, ← Category.assoc,
        hTop, Category.assoc, eqToHom_trans])

/-- `leftMappingSpace Δ[0] v v ≅ Δ[0]`. -/
private def leftMappingSpaceDeltaZeroIso (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    leftMappingSpace (Δ[0] : SSet.{u}) v v ≅ (Δ[0] : SSet.{u}) := by
  let δ1 : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  have hv : δ1.app (op ⦋0⦌) v = deltaOneZero := by
    have hv0 : v = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := Subsingleton.elim _ _
    rw [hv0]
    apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
  have hmap : IsIso (leftMappingSpaceToPoint (Δ[0] : SSet.{u}) v v) := by
    have hterm : IsTerminal (leftMappingSpace (Δ[0] : SSet.{u}) v v) := by
      refine IsTerminal.ofUniqueHom
        (fun K ↦ SSet.stdSimplex.isTerminalObj₀.from K ≫
          (leftMappingSpaceDeltaOneIso deltaOneZero).inv ≫
          leftMappingSpaceMap (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
            deltaOneZero deltaOneZero ≫
          eqToHom (congrArg₂ (leftMappingSpace (Δ[0] : SSet.{u}))
            (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
        (fun K f ↦ ?_)
      have hmono : Mono (leftMappingSpaceMap δ1 v v) := by
        have hsplit : δ1 ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
            𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        have hcomp : leftMappingSpaceMap δ1 v v ≫
            leftMappingSpaceMap (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
              (δ1.app (op ⦋0⦌) v) (δ1.app (op ⦋0⦌) v) ≫
            eqToHom (congrArg₂ (leftMappingSpace (Δ[0] : SSet.{u}))
              (Subsingleton.elim _ _) (Subsingleton.elim _ _)) =
            𝟙 (leftMappingSpace (Δ[0] : SSet.{u}) v v) := by
          apply pullback.hom_ext
          · rw [← leftMappingSpaceToUnderSlice_eq_pullback_fst, Category.id_comp, Category.assoc,
              Category.assoc,
              leftMappingSpace_eqToHom_toUnderSlice (Subsingleton.elim _ _) (Subsingleton.elim _ _),
              leftMappingSpaceMap_comp_toUnderSlice_assoc,
              leftMappingSpaceMap_comp_toUnderSlice_assoc]
            have hU : underSliceMap δ1 v ≫
                underSliceMap (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
                  (δ1.app (op ⦋0⦌) v) ≫
                eqToHom (congrArg (underSlice (Δ[0] : SSet.{u})) (Subsingleton.elim _ _)) =
                𝟙 (underSlice (Δ[0] : SSet.{u}) v) := by
              rw [← Category.assoc, underSliceMap_comp]
              have hU2 : underSliceMap (δ1 ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) v ≫
                  eqToHom (congrArg (underSlice (Δ[0] : SSet.{u})) (Subsingleton.elim _ _)) =
                  underSliceMap (𝟙 (Δ[0] : SSet.{u})) v := by
                rw [hsplit]; simp
              rw [hU2, underSliceMap_id]
            rw [hU, Category.comp_id]
          · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        exact mono_of_mono_fac hcomp
      apply (cancel_mono (leftMappingSpaceMap δ1 v v ≫
        eqToHom (congrArg₂ (leftMappingSpace (Δ[1] : SSet.{u})) hv hv) ≫
        (leftMappingSpaceDeltaOneIso deltaOneZero).hom)).1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ⟨⟨hterm.from (Δ[0] : SSet.{u}), hterm.hom_ext _ _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  exact asIso (leftMappingSpaceToPoint (Δ[0] : SSet.{u}) v v)

private lemma stdSimplex_δ_comp_yonedaEquiv_symm {E' : SSet.{u}} (v : E' _⦋1⦌) (k : Fin 2) :
    SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm v = endpointVertex E' (E'.δ k v) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have hnat := natTrans_δ (SSet.yonedaEquiv.symm v) k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hl : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ k)) =
      E'.δ k v :=
    hnat.trans (congrArg (E'.δ k) (Equiv.apply_symm_apply SSet.yonedaEquiv v))
  rw [hl]
  change _ = E'.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (E'.δ k v)
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
  rw [hconst, op_id]
  exact (ConcreteCategory.congr_hom (E'.map_id (op ⦋0⦌)) (E'.δ k v)).symm

private def underSlicePullbackFiberIso {E' : SSet.{u}} (x' : E' _⦋0⦌) (v : E' _⦋1⦌) (k : Fin 2) :
    pullback (pullback.fst (SSet.yonedaEquiv.symm v) (underSliceProjection E' x'))
      (SSet.stdSimplex.δ k) ≅ leftMappingSpace E' x' (E'.δ k v) := by
  have hpb1 := (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm v) (underSliceProjection E' x')).flip
  have hpb2 := IsPullback.of_hasPullback
    (pullback.fst (SSet.yonedaEquiv.symm v) (underSliceProjection E' x')) (SSet.stdSimplex.δ k)
  have hpaste : IsPullback
      (pullback.fst (pullback.fst (SSet.yonedaEquiv.symm v) (underSliceProjection E' x'))
        (SSet.stdSimplex.δ k) ≫
        pullback.snd (SSet.yonedaEquiv.symm v) (underSliceProjection E' x'))
      (pullback.snd (pullback.fst (SSet.yonedaEquiv.symm v) (underSliceProjection E' x'))
        (SSet.stdSimplex.δ k))
      (underSliceProjection E' x')
      (endpointVertex E' (E'.δ k v)) := by
    simpa only [stdSimplex_δ_comp_yonedaEquiv_symm v k] using hpb2.paste_horiz hpb1
  exact hpaste.isoPullback

private lemma underSlicePullbackFiberIso_natural
    {E₁' E₂' : SSet.{u}} (F' : E₁' ⟶ E₂') (x₁ : E₁' _⦋0⦌) (u₁ : E₁' _⦋1⦌) (k : Fin 2) :
    let q₁ := pullback.fst (SSet.yonedaEquiv.symm u₁) (underSliceProjection E₁' x₁)
    let ΦU : pullback (SSet.yonedaEquiv.symm u₁) (underSliceProjection E₁' x₁) ⟶
        pullback (SSet.yonedaEquiv.symm (F'.app (op ⦋1⦌) u₁))
          (underSliceProjection E₂' (F'.app (op ⦋0⦌) x₁)) :=
      pullback.lift q₁ (pullback.snd _ _ ≫ underSliceMap F' x₁) (by
      rw [Category.assoc, underSliceMap_comp_projection, ← Category.assoc, ← pullback.condition,
        Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ k) ≫ ΦU)
      (pullback.snd q₁ (SSet.stdSimplex.δ k))
      (by rw [Category.assoc, pullback.lift_fst, pullback.condition]) ≫
      (underSlicePullbackFiberIso (F'.app (op ⦋0⦌) x₁) (F'.app (op ⦋1⦌) u₁) k).hom =
    (underSlicePullbackFiberIso x₁ u₁ k).hom ≫ leftMappingSpaceMap F' x₁ (E₁'.δ k u₁) ≫
      eqToHom (congrArg₂ (leftMappingSpace E₂') rfl (natTrans_δ F' k u₁)) := by
  intro q₁ ΦU
  apply pullback.hom_ext
  · rw [← leftMappingSpaceToUnderSlice_eq_pullback_fst]
    simp only [Category.assoc]
    rw [leftMappingSpace_eqToHom_toUnderSlice rfl (natTrans_δ F' k u₁),
      leftMappingSpaceMap_comp_toUnderSlice_assoc]
    dsimp only [underSlicePullbackFiberIso]
    simp only [leftMappingSpaceToUnderSlice_eq_pullback_fst,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_fst,
      Category.assoc, pullback.lift_fst_assoc, ΦU, pullback.lift_snd,
      eqToHom_refl, Category.comp_id]
    rfl
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private lemma isIso_leftMappingSpaceMap_delta1_base (a b : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsIso (leftMappingSpaceMap (SSet.stdSimplex.δ (1 : Fin 2)) a b) := by
  let isoSrc := leftMappingSpaceDeltaZeroIso a
  have hsrc : leftMappingSpace (Δ[0] : SSet.{u}) a b ≅ (Δ[0] : SSet.{u}) :=
    eqToIso (congrArg₂ (leftMappingSpace (Δ[0] : SSet.{u})) rfl (Subsingleton.elim _ _)) ≪≫ isoSrc
  have hδ1v : ∀ v : (Δ[0] : SSet.{u}) _⦋0⦌,
      (SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) v = deltaOneZero := fun v ↦ by
    rw [Subsingleton.elim v (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))]
    apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
  have htgt : leftMappingSpace (Δ[1] : SSet.{u})
      ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) a)
      ((SSet.stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) b) ≅ (Δ[0] : SSet.{u}) :=
    eqToIso (congrArg₂ (leftMappingSpace (Δ[1] : SSet.{u})) (hδ1v a) (hδ1v b)) ≪≫
      leftMappingSpaceDeltaOneIso deltaOneZero
  have hfac : leftMappingSpaceMap (SSet.stdSimplex.δ (1 : Fin 2)) a b = hsrc.hom ≫ htgt.inv := by
    apply (cancel_mono htgt.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfac]; infer_instance

private lemma quasicategory_stdSimplex1_local : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
  refine ⟨fun n i σ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 1).hom)
  exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 1).inv, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private lemma fiberwise_cartesian_h0_eq
    {E₁' E₂' F₀₁ F₀₂ : SSet.{u}}
    [SSet.Quasicategory E₁'] [SSet.Quasicategory E₂']
    [SSet.Quasicategory F₀₁] [SSet.Quasicategory F₀₂]
    (F' : E₁' ⟶ E₂') (Φ₀ : F₀₁ ⟶ F₀₂) (incl₁ : F₀₁ ⟶ E₁') (incl₂ : F₀₂ ⟶ E₂')
    (hcomm_incl : Φ₀ ≫ incl₂ = incl₁ ≫ F')
    (x₀₁ y₀₁ : F₀₁ _⦋0⦌) (xTilde1 : E₁' _⦋0⦌) (uTilde1 : E₁' _⦋1⦌)
    (hincl₁_x : incl₁.app (op ⦋0⦌) x₀₁ = xTilde1)
    (hincl₁_y : incl₁.app (op ⦋0⦌) y₀₁ = E₁'.δ 1 uTilde1)
    [IsIso (leftMappingSpaceMap incl₁ x₀₁ y₀₁)]
    [IsIso (leftMappingSpaceMap incl₂ (Φ₀.app (op ⦋0⦌) x₀₁) (Φ₀.app (op ⦋0⦌) y₀₁))]
    (hΦ₀_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk Φ₀ :
        (⟨F₀₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨F₀₂, inferInstance⟩)) :
    let q₁ := pullback.fst (SSet.yonedaEquiv.symm uTilde1) (underSliceProjection E₁' xTilde1)
    let q₂ := pullback.fst (SSet.yonedaEquiv.symm (F'.app (op ⦋1⦌) uTilde1))
      (underSliceProjection E₂' (F'.app (op ⦋0⦌) xTilde1))
    let ΦU := pullback.lift q₁ (pullback.snd _ _ ≫ underSliceMap F' xTilde1) (by
      rw [Category.assoc, underSliceMap_comp_projection, ← Category.assoc, ← pullback.condition,
        Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    have : LeftFibration q₁ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration q₂ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))).flip
    have : LeftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))).flip
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
    have : SSet.KanComplex (pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
      kanComplex_of_leftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
    have : SSet.KanComplex (pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
      kanComplex_of_leftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2)))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (1 : Fin 2)) ≫ ΦU)
          (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
          (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
        (⟨pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩) := by
  intro q₁ q₂ ΦU
  dsimp only
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  have : LeftFibration q₁ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration q₂ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))).flip
  have : LeftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))).flip
  have : SSet.KanComplex (pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    kanComplex_of_leftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
  have : SSet.KanComplex (pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
    kanComplex_of_leftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2)))
  let xTilde2 := F'.app (op ⦋0⦌) xTilde1
  let uTilde2 := F'.app (op ⦋1⦌) uTilde1
  have hincl₂_x : incl₂.app (op ⦋0⦌) (Φ₀.app (op ⦋0⦌) x₀₁) = xTilde2 :=
    (congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hcomm_incl) x₀₁).trans
      (congrArg (F'.app (op ⦋0⦌)) hincl₁_x)
  have hincl₂_y : incl₂.app (op ⦋0⦌) (Φ₀.app (op ⦋0⦌) y₀₁) = E₂'.δ 1 uTilde2 :=
    (congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hcomm_incl) y₀₁).trans
      ((congrArg (F'.app (op ⦋0⦌)) hincl₁_y).trans (natTrans_δ F' 1 uTilde1))
  have hmap0 : IsBicategoricalEquivalence
      (leftMappingSpaceQCatMap
        (ObjectProperty.homMk Φ₀ :
          (⟨F₀₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨F₀₂, inferInstance⟩) x₀₁ y₀₁) :=
    leftMappingSpaceQCatMap_isBicategoricalEquivalence_of_isBicategoricalEquivalence _ hΦ₀_eq x₀₁ y₀₁
  let u₁ := underSlicePullbackFiberIso xTilde1 uTilde1 (1 : Fin 2)
  let u₂ := underSlicePullbackFiberIso xTilde2 uTilde2 (1 : Fin 2)
  let a₁ := asIso (leftMappingSpaceMap incl₁ x₀₁ y₀₁) ≪≫
    eqToIso (congrArg₂ (leftMappingSpace E₁') hincl₁_x hincl₁_y)
  let a₂ := asIso (leftMappingSpaceMap incl₂ (Φ₀.app (op ⦋0⦌) x₀₁) (Φ₀.app (op ⦋0⦌) y₀₁)) ≪≫
    eqToIso (congrArg₂ (leftMappingSpace E₂') hincl₂_x hincl₂_y)
  let iso1 : (⟨pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨leftMappingSpace F₀₁ x₀₁ y₀₁, inferInstance⟩ :=
    qcatIsoOfSSetIso (u₁ ≪≫ a₁.symm)
  let iso2 : (⟨leftMappingSpace F₀₂ (Φ₀.app (op ⦋0⦌) x₀₁) (Φ₀.app (op ⦋0⦌) y₀₁), inferInstance⟩ :
        SSet.QCat.{u}) ≅
      ⟨pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ :=
    qcatIsoOfSSetIso (a₂ ≪≫ u₂.symm)
  have hsq0_sset :
      pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (1 : Fin 2)) ≫ ΦU)
        (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
        (by rw [Category.assoc, pullback.lift_fst, pullback.condition]) =
      (u₁ ≪≫ a₁.symm).hom ≫
        leftMappingSpaceMap Φ₀ x₀₁ y₀₁ ≫
        (a₂ ≪≫ u₂.symm).hom := by
    apply (cancel_mono u₂.hom).1
    apply (cancel_epi (a₁ ≪≫ u₁.symm).hom).1
    simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [underSlicePullbackFiberIso_natural F' xTilde1 uTilde1 (1 : Fin 2), Iso.inv_hom_id_assoc]
    simp only [a₁, a₂, Iso.trans_hom, asIso_hom, eqToIso.hom]
    rw [← Category.assoc (leftMappingSpaceMap incl₁ x₀₁ y₀₁ ≫ _),
      Category.assoc (leftMappingSpaceMap incl₁ x₀₁ y₀₁),
      leftMappingSpaceMap_eqToHom_comp incl₁ F' x₀₁ y₀₁ hincl₁_x hincl₁_y,
      Category.assoc, eqToHom_trans,
      ← Category.assoc (leftMappingSpaceMap Φ₀ x₀₁ y₀₁), leftMappingSpaceMap_comp]
    exact leftMappingSpaceMap_congr_eqToHom hcomm_incl.symm x₀₁ y₀₁
      (congrArg (F'.app (op ⦋0⦌)) hincl₁_x)
      ((congrArg (F'.app (op ⦋0⦌)) hincl₁_y).trans (natTrans_δ F' 1 uTilde1))
      hincl₂_x hincl₂_y
  have hsq0 :
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (1 : Fin 2)) ≫ ΦU)
          (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
          (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
        (⟨pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩) =
      iso1.hom ≫
        leftMappingSpaceQCatMap
          (ObjectProperty.homMk Φ₀ :
            (⟨F₀₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨F₀₂, inferInstance⟩) x₀₁ y₀₁ ≫
        iso2.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory; exact hsq0_sset
  rw [hsq0]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso iso1)
    (IsBicategoricalEquivalence.comp hmap0 (isBicategoricalEquivalence_of_iso iso2))

private lemma fiberwise_cartesian_h1_eq
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [SSet.InnerFibration p₁] [SSet.InnerFibration p₂]
    (F : E₁ ⟶ E₂) (hF : F ≫ p₂ = p₁)
    (x y : E₁ _⦋0⦌)
    (hxB : p₂.app (op ⦋0⦌) (F.app (op ⦋0⦌) x) = p₁.app (op ⦋0⦌) x)
    (hyB : p₂.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) = p₁.app (op ⦋0⦌) y)
    (e : (leftMappingSpace B.obj (p₁.app (op ⦋0⦌) x) (p₁.app (op ⦋0⦌) y)) _⦋0⦌)
    (xTilde1 yTilde1 : (pullback (leftMappingSpaceEdgeOfVertex e) p₁) _⦋0⦌)
    (uTilde1 : (pullback (leftMappingSpaceEdgeOfVertex e) p₁) _⦋1⦌)
    (hxTilde1_p : (pullback.fst (leftMappingSpaceEdgeOfVertex e) p₁).app (op ⦋0⦌) xTilde1 = deltaOneZero)
    (hy1_p : (pullback.fst (leftMappingSpaceEdgeOfVertex e) p₁).app (op ⦋0⦌) yTilde1 = deltaOneOne)
    (hx1_snd : (pullback.snd (leftMappingSpaceEdgeOfVertex e) p₁).app (op ⦋0⦌) xTilde1 = x)
    (hy1_snd : (pullback.snd (leftMappingSpaceEdgeOfVertex e) p₁).app (op ⦋0⦌) yTilde1 = y)
    (huTilde1_tgt : (pullback (leftMappingSpaceEdgeOfVertex e) p₁).δ 0 uTilde1 = yTilde1)
    (h1_eq :
      let eEdge := leftMappingSpaceEdgeOfVertex e
      let E₁' := pullback eEdge p₁
      let E₂' := pullback eEdge p₂
      let F' : E₁' ⟶ E₂' := pullback.lift (pullback.fst eEdge p₁) (pullback.snd eEdge p₁ ≫ F)
        (by rw [Category.assoc, hF, pullback.condition])
      let q₁ := pullback.fst (SSet.yonedaEquiv.symm uTilde1) (underSliceProjection E₁' xTilde1)
      let q₂ := pullback.fst (SSet.yonedaEquiv.symm (F'.app (op ⦋1⦌) uTilde1))
        (underSliceProjection E₂' (F'.app (op ⦋0⦌) xTilde1))
      let ΦU := pullback.lift q₁ (pullback.snd _ _ ≫ underSliceMap F' xTilde1) (by
        rw [Category.assoc, underSliceMap_comp_projection, ← Category.assoc, ← pullback.condition,
          Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      have : SSet.Quasicategory B.obj := B.property
      have : SSet.Quasicategory (Δ[1] : SSet.{u}) := quasicategory_stdSimplex1_local
      have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
      have : SSet.InnerFibration (pullback.fst eEdge p₁) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback eEdge p₁)
      have : SSet.InnerFibration (pullback.fst eEdge p₂) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback eEdge p₂)
      have : SSet.Quasicategory E₁' := SSet.quasicategory_of_innerFibration (pullback.fst eEdge p₁)
      have : SSet.Quasicategory E₂' := SSet.quasicategory_of_innerFibration (pullback.fst eEdge p₂)
      have : LeftFibration q₁ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration q₂ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : LeftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))).flip
      have : LeftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))).flip
      have : SSet.KanComplex (pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
        kanComplex_of_leftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
      have : SSet.KanComplex (pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
        kanComplex_of_leftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2)))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (0 : Fin 2)) ≫ ΦU)
            (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
            (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
          (⟨pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩)) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
    have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
    let Bxy := leftMappingSpace B.obj (p₁.app (op ⦋0⦌) x) (p₁.app (op ⦋0⦌) y)
    let m₁ : leftMappingSpace E₁ x y ⟶ Bxy := leftMappingSpaceMap p₁ x y
    let m₂ : leftMappingSpace E₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ⟶ Bxy :=
      leftMappingSpaceMap p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ≫
        eqToHom (congrArg₂ (leftMappingSpace B.obj) hxB hyB)
    have : LeftFibration m₁ := leftMappingSpaceMap_leftFibration p₁ x y
    have : LeftFibration m₂ := by
      have : LeftFibration (leftMappingSpaceMap p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)) :=
        leftMappingSpaceMap_leftFibration p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
      have hlf_eq : ∀ {A C D : SSet.{u}} (f : A ⟶ C) [LeftFibration f] (h : C = D),
          LeftFibration (f ≫ eqToHom h) := by rintro A C _ f _ rfl; simpa using ‹LeftFibration f›
      exact hlf_eq _ _
    have hmcomm : leftMappingSpaceMap F x y ≫ m₂ = m₁ := by
      dsimp only [m₁, m₂]; rw [← Category.assoc, leftMappingSpaceMap_comp]
      have haux : ∀ {q : E₁ ⟶ B.obj} (hq : q = p₁),
          leftMappingSpaceMap q x y ≫
            eqToHom (congrArg₂ (leftMappingSpace B.obj)
              (congrArg (fun t : E₁ ⟶ B.obj ↦ t.app (op ⦋0⦌) x) hq)
              (congrArg (fun t : E₁ ⟶ B.obj ↦ t.app (op ⦋0⦌) y) hq)) =
          leftMappingSpaceMap p₁ x y := by rintro _ rfl; simp
      exact haux hF
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
    have : LeftFibration (pullback.snd m₁ (endpointVertex Bxy e)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback m₁ (endpointVertex Bxy e)).flip
    have : LeftFibration (pullback.snd m₂ (endpointVertex Bxy e)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback m₂ (endpointVertex Bxy e)).flip
    have : SSet.KanComplex (pullback m₁ (endpointVertex Bxy e)) :=
      kanComplex_of_leftFibration (pullback.snd m₁ (endpointVertex Bxy e))
    have : SSet.KanComplex (pullback m₂ (endpointVertex Bxy e)) :=
      kanComplex_of_leftFibration (pullback.snd m₂ (endpointVertex Bxy e))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst m₁ (endpointVertex Bxy e) ≫ leftMappingSpaceMap F x y)
          (pullback.snd m₁ (endpointVertex Bxy e))
          (by rw [Category.assoc, hmcomm, pullback.condition])) :
        (⟨pullback m₁ (endpointVertex Bxy e), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback m₂ (endpointVertex Bxy e), inferInstance⟩) := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := quasicategory_stdSimplex1_local
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  let eEdge := leftMappingSpaceEdgeOfVertex e
  let E₁' := pullback eEdge p₁
  let E₂' := pullback eEdge p₂
  let p₁' : E₁' ⟶ (Δ[1] : SSet.{u}) := pullback.fst eEdge p₁
  let p₂' : E₂' ⟶ (Δ[1] : SSet.{u}) := pullback.fst eEdge p₂
  have : SSet.InnerFibration p₁' := innerFibration_of_isPullback (IsPullback.of_hasPullback eEdge p₁)
  have : SSet.InnerFibration p₂' := innerFibration_of_isPullback (IsPullback.of_hasPullback eEdge p₂)
  have : SSet.Quasicategory E₁' := SSet.quasicategory_of_innerFibration p₁'
  have : SSet.Quasicategory E₂' := SSet.quasicategory_of_innerFibration p₂'
  let F' : E₁' ⟶ E₂' := pullback.lift p₁' (pullback.snd eEdge p₁ ≫ F)
    (by rw [Category.assoc, hF, pullback.condition])
  have hF'p : F' ≫ p₂' = p₁' := pullback.lift_fst _ _ _
  have hF'snd : F' ≫ pullback.snd eEdge p₂ = pullback.snd eEdge p₁ ≫ F := pullback.lift_snd _ _ _
  let xTilde2 : E₂' _⦋0⦌ := F'.app (op ⦋0⦌) xTilde1
  let yTilde2 : E₂' _⦋0⦌ := F'.app (op ⦋0⦌) yTilde1
  let uTilde2 : E₂' _⦋1⦌ := F'.app (op ⦋1⦌) uTilde1
  have hxTilde2_p : p₂'.app (op ⦋0⦌) xTilde2 = deltaOneZero :=
    (congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hF'p) xTilde1).trans hxTilde1_p
  have hy₂_p : p₂'.app (op ⦋0⦌) yTilde2 = deltaOneOne :=
    (congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hF'p) yTilde1).trans hy1_p
  have hx₂_snd : (pullback.snd eEdge p₂).app (op ⦋0⦌) xTilde2 = F.app (op ⦋0⦌) x :=
    (congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hF'snd) xTilde1).trans
      (congrArg (F.app (op ⦋0⦌)) hx1_snd)
  have hy₂_snd : (pullback.snd eEdge p₂).app (op ⦋0⦌) yTilde2 = F.app (op ⦋0⦌) y :=
    (congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hF'snd) yTilde1).trans
      (congrArg (F.app (op ⦋0⦌)) hy1_snd)
  have huTilde2_tgt : E₂'.δ 0 uTilde2 = yTilde2 :=
    (natTrans_δ F' 0 uTilde1).symm.trans (congrArg (F'.app (op ⦋0⦌)) huTilde1_tgt)
  let Bxy := leftMappingSpace B.obj (p₁.app (op ⦋0⦌) x) (p₁.app (op ⦋0⦌) y)
  let m₁ : leftMappingSpace E₁ x y ⟶ Bxy := leftMappingSpaceMap p₁ x y
  let m₂ : leftMappingSpace E₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ⟶ Bxy :=
    leftMappingSpaceMap p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ≫
      eqToHom (congrArg₂ (leftMappingSpace B.obj) hxB hyB)
  have : LeftFibration m₁ := leftMappingSpaceMap_leftFibration p₁ x y
  have : LeftFibration m₂ := by
    have : LeftFibration (leftMappingSpaceMap p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)) :=
      leftMappingSpaceMap_leftFibration p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
    have hlf_eq : ∀ {A C D : SSet.{u}} (f : A ⟶ C) [LeftFibration f] (h : C = D),
        LeftFibration (f ≫ eqToHom h) := by rintro A C _ f _ rfl; simpa using ‹LeftFibration f›
    exact hlf_eq _ _
  have : LeftFibration (pullback.snd m₁ (endpointVertex Bxy e)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback m₁ (endpointVertex Bxy e)).flip
  have : LeftFibration (pullback.snd m₂ (endpointVertex Bxy e)) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback m₂ (endpointVertex Bxy e)).flip
  have : SSet.KanComplex (pullback m₁ (endpointVertex Bxy e)) :=
    kanComplex_of_leftFibration (pullback.snd m₁ (endpointVertex Bxy e))
  have : SSet.KanComplex (pullback m₂ (endpointVertex Bxy e)) :=
    kanComplex_of_leftFibration (pullback.snd m₂ (endpointVertex Bxy e))
  let q₁ := pullback.fst (SSet.yonedaEquiv.symm uTilde1) (underSliceProjection E₁' xTilde1)
  let q₂ := pullback.fst (SSet.yonedaEquiv.symm uTilde2) (underSliceProjection E₂' xTilde2)
  let ΦU : pullback (SSet.yonedaEquiv.symm uTilde1) (underSliceProjection E₁' xTilde1) ⟶
      pullback (SSet.yonedaEquiv.symm uTilde2) (underSliceProjection E₂' xTilde2) :=
    pullback.lift q₁ (pullback.snd _ _ ≫ underSliceMap F' xTilde1) (by
    rw [Category.assoc, underSliceMap_comp_projection, ← Category.assoc, ← pullback.condition,
      Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have : LeftFibration q₁ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration q₂ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))).flip
  have : LeftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))).flip
  have : SSet.KanComplex (pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    kanComplex_of_leftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
  have : SSet.KanComplex (pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2))) :=
    kanComplex_of_leftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (0 : Fin 2)))
  have hpb_m₁ : IsPullback
      (leftMappingSpaceMap (pullback.snd eEdge p₁) xTilde1 yTilde1 ≫
        eqToHom (congrArg₂ (leftMappingSpace E₁) hx1_snd hy1_snd))
      (leftMappingSpaceMap p₁' xTilde1 yTilde1 ≫
        eqToHom (congrArg₂ (leftMappingSpace (Δ[1] : SSet.{u})) hxTilde1_p hy1_p) ≫
        (leftMappingSpaceDeltaOneIso deltaOneOne).hom)
      m₁ (endpointVertex Bxy e) := by
    simpa only [eqToHom_refl, Category.comp_id] using
      leftMappingSpace_fiber_isPullback_gen p₁ x y rfl rfl e xTilde1 yTilde1
        hxTilde1_p hx1_snd hy1_p hy1_snd
  have hpb_m₂ := leftMappingSpace_fiber_isPullback_gen p₂
    (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) hxB hyB e xTilde2 yTilde2
    hxTilde2_p hx₂_snd hy₂_p hy₂_snd
  let isoF1 : (⟨pullback m₁ (endpointVertex Bxy e), inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ :=
    qcatIsoOfSSetIso
      (hpb_m₁.isoPullback.symm ≪≫
        eqToIso (congrArg₂ (leftMappingSpace E₁') rfl huTilde1_tgt.symm) ≪≫
        (underSlicePullbackFiberIso xTilde1 uTilde1 (0 : Fin 2)).symm)
  let isoF2 : (⟨pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ≅
      ⟨pullback m₂ (endpointVertex Bxy e), inferInstance⟩ :=
    qcatIsoOfSSetIso
      (underSlicePullbackFiberIso xTilde2 uTilde2 (0 : Fin 2) ≪≫
        eqToIso (congrArg₂ (leftMappingSpace E₂') rfl huTilde2_tgt) ≪≫
        hpb_m₂.isoPullback)
  have hsq1 :
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst m₁ (endpointVertex Bxy e) ≫ leftMappingSpaceMap F x y)
          (pullback.snd m₁ (endpointVertex Bxy e))
          (by
            rw [Category.assoc]
            have hmcomm : leftMappingSpaceMap F x y ≫ m₂ = m₁ := by
              dsimp only [m₁, m₂]; rw [← Category.assoc, leftMappingSpaceMap_comp]
              have haux : ∀ {q : E₁ ⟶ B.obj} (hq : q = p₁),
                  leftMappingSpaceMap q x y ≫
                    eqToHom (congrArg₂ (leftMappingSpace B.obj)
                      (congrArg (fun t : E₁ ⟶ B.obj ↦ t.app (op ⦋0⦌) x) hq)
                      (congrArg (fun t : E₁ ⟶ B.obj ↦ t.app (op ⦋0⦌) y) hq)) =
                  leftMappingSpaceMap p₁ x y := by rintro _ rfl; simp
              exact haux hF
            rw [hmcomm, pullback.condition])) :
        (⟨pullback m₁ (endpointVertex Bxy e), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback m₂ (endpointVertex Bxy e), inferInstance⟩) =
      isoF1.hom ≫
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (0 : Fin 2)) ≫ ΦU)
            (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
            (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) :
          (⟨pullback q₁ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback q₂ (SSet.stdSimplex.δ (0 : Fin 2)), inferInstance⟩) ≫
        isoF2.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_epi hpb_m₁.isoPullback.hom).1
    apply pullback.hom_ext
    · have hfibNat0 :
          (underSlicePullbackFiberIso xTilde1 uTilde1 (0 : Fin 2)).inv ≫
            pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (0 : Fin 2)) ≫ ΦU)
              (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
              (by rw [Category.assoc, pullback.lift_fst, pullback.condition]) ≫
            (underSlicePullbackFiberIso xTilde2 uTilde2 (0 : Fin 2)).hom =
          leftMappingSpaceMap F' xTilde1 (E₁'.δ 0 uTilde1) ≫
            eqToHom (congrArg₂ (leftMappingSpace E₂') rfl (natTrans_δ F' 0 uTilde1)) := by
        rw [underSlicePullbackFiberIso_natural F' xTilde1 uTilde1 (0 : Fin 2),
          Iso.inv_hom_id_assoc]
      dsimp only [isoF1, isoF2, qcatIsoOfSSetIso]
      change (hpb_m₁.isoPullback.hom ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
        (hpb_m₁.isoPullback.hom ≫
          ((hpb_m₁.isoPullback.symm ≪≫
              eqToIso (congrArg₂ (leftMappingSpace E₁') rfl huTilde1_tgt.symm) ≪≫
              (underSlicePullbackFiberIso xTilde1 uTilde1 (0 : Fin 2)).symm).hom ≫
            pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (0 : Fin 2)) ≫ ΦU)
              (pullback.snd q₁ (SSet.stdSimplex.δ (0 : Fin 2)))
              (by rw [Category.assoc, pullback.lift_fst, pullback.condition]) ≫
            (underSlicePullbackFiberIso xTilde2 uTilde2 (0 : Fin 2) ≪≫
              eqToIso (congrArg₂ (leftMappingSpace E₂') rfl huTilde2_tgt) ≪≫
              hpb_m₂.isoPullback).hom)) ≫ pullback.fst _ _
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
        Iso.hom_inv_id_assoc, pullback.lift_fst]
      rw [← Category.assoc (underSlicePullbackFiberIso xTilde1 uTilde1 (0 : Fin 2)).inv,
        ← Category.assoc _ (underSlicePullbackFiberIso xTilde2 uTilde2 (0 : Fin 2)).hom,
        Category.assoc (underSlicePullbackFiberIso xTilde1 uTilde1 (0 : Fin 2)).inv, hfibNat0]
      simp only [Category.assoc, IsPullback.isoPullback_hom_fst]
      rw [← Category.assoc _ (pullback.fst _ _), IsPullback.isoPullback_hom_fst]
      rw [Category.assoc,
        leftMappingSpaceMap_eqToHom_comp (pullback.snd eEdge p₁) F xTilde1 yTilde1
          hx1_snd hy1_snd,
        ← Category.assoc (eqToHom _),
        eqToHom_comp_leftMappingSpaceMap F' rfl huTilde1_tgt.symm,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp,
        ← Category.assoc (leftMappingSpaceMap F' xTilde1 yTilde1), leftMappingSpaceMap_comp]
      exact leftMappingSpaceMap_congr_eqToHom hF'snd.symm xTilde1 yTilde1
        (congrArg (F.app (op ⦋0⦌)) hx1_snd) (congrArg (F.app (op ⦋0⦌)) hy1_snd)
        hx₂_snd hy₂_snd
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  dsimp only
  rw [hsq1]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso isoF1)
    (IsBicategoricalEquivalence.comp h1_eq (isBicategoricalEquivalence_of_iso isoF2))

set_option maxHeartbeats 600000 in
/-- **General fiberwise recognition for Cartesian-edge-preserving maps of inner fibrations**:
if `p₁ : E₁ ⟶ B` and `p₂ : E₂ ⟶ B` are inner fibrations over a quasicategory `B`, `F : E₁ ⟶ E₂`
is a map over `B` that admits `p₁`-Cartesian lifts of edges in `B` which are mapped to
`p₂`-Cartesian edges, and `F` induces a bicategorical equivalence on every fiber over `b : B _⦋0⦌`,
then `F` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_fiberwise_cartesian
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [SSet.InnerFibration p₁] [SSet.InnerFibration p₂]
    (F : E₁ ⟶ E₂) (hF : F ≫ p₂ = p₁)
    (hcart : ∀ (e : B.obj _⦋1⦌) (y : E₁ _⦋0⦌),
      p₁.app (op ⦋0⦌) y = B.obj.δ 0 e →
      ∃ u : E₁ _⦋1⦌,
        p₁.app (op ⦋1⦌) u = e ∧
        E₁.δ 0 u = y ∧
        IsCartesianEdge p₁ u ∧
        IsCartesianEdge p₂ (F.app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) :=
        have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local; inferInstance
      have : SSet.InnerFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
      have : SSet.InnerFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
      have : SSet.Quasicategory (pullback p₁ (endpointVertex B.obj b)) :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₁ (endpointVertex B.obj b))
      have : SSet.Quasicategory (pullback p₂ (endpointVertex B.obj b)) :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₂ (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift (pullback.fst p₁ (endpointVertex B.obj b) ≫ F)
            (pullback.snd p₁ (endpointVertex B.obj b))
            (by rw [Category.assoc, hF, pullback.condition]) :
            pullback p₁ (endpointVertex B.obj b) ⟶ pullback p₂ (endpointVertex B.obj b)) :
          (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩)) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
    have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
    IsBicategoricalEquivalence
      (ObjectProperty.homMk F :
        (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩) := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
    refine ⟨fun n i σ h0 hn ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ ≫ (SSet.stdSimplex.isoNerve 1).hom)
    exact ⟨τ ≫ (SSet.stdSimplex.isoNerve 1).inv, by
      rw [← Category.assoc, ← hτ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  let E₁Q : SSet.QCat.{u} := ⟨E₁, inferInstance⟩
  let E₂Q : SSet.QCat.{u} := ⟨E₂, inferInstance⟩
  let FQ : E₁Q ⟶ E₂Q := ObjectProperty.homMk F
  let p₁Q : E₁Q ⟶ B := ObjectProperty.homMk p₁
  let p₂Q : E₂Q ⟶ B := ObjectProperty.homMk p₂
  have : SSet.InnerFibration p₁Q.hom := ‹SSet.InnerFibration p₁›
  have : SSet.InnerFibration p₂Q.hom := ‹SSet.InnerFibration p₂›
  refine leftMappingSpaceRecognition FQ ?_ ?_
  · exact essSurj_of_fiberwise_equiv p₁Q p₂Q FQ hF hfib
  · intro x y
    have hxB : p₂.app (op ⦋0⦌) (F.app (op ⦋0⦌) x) = p₁.app (op ⦋0⦌) x := by
      rw [← hF]; rfl
    have hyB : p₂.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) = p₁.app (op ⦋0⦌) y := by
      rw [← hF]; rfl
    let Bxy : SSet.QCat.{u} :=
      ⟨leftMappingSpace B.obj (p₁.app (op ⦋0⦌) x) (p₁.app (op ⦋0⦌) y), inferInstance⟩
    let m₁ : leftMappingSpace E₁ x y ⟶ Bxy.obj := leftMappingSpaceMap p₁ x y
    let m₂ : leftMappingSpace E₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ⟶ Bxy.obj :=
      leftMappingSpaceMap p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ≫
        eqToHom (congrArg₂ (leftMappingSpace B.obj) hxB hyB)
    have : LeftFibration m₁ := leftMappingSpaceMap_leftFibration p₁ x y
    have : LeftFibration m₂ := by
      have : LeftFibration (leftMappingSpaceMap p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)) :=
        leftMappingSpaceMap_leftFibration p₂ (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
      have hlf_eq : ∀ {A C D : SSet.{u}} (f : A ⟶ C) [LeftFibration f] (h : C = D),
          LeftFibration (f ≫ eqToHom h) := by
        rintro A C _ f _ rfl; simpa using ‹LeftFibration f›
      exact hlf_eq _ _
    have hmcomm : leftMappingSpaceMap F x y ≫ m₂ = m₁ := by
      dsimp only [m₁, m₂]
      rw [← Category.assoc, leftMappingSpaceMap_comp]
      have haux : ∀ {q : E₁ ⟶ B.obj} (hq : q = p₁),
          leftMappingSpaceMap q x y ≫
            eqToHom (congrArg₂ (leftMappingSpace B.obj)
              (congrArg (fun t : E₁ ⟶ B.obj ↦ t.app (op ⦋0⦌) x) hq)
              (congrArg (fun t : E₁ ⟶ B.obj ↦ t.app (op ⦋0⦌) y) hq)) =
          leftMappingSpaceMap p₁ x y := by
        rintro _ rfl; simp
      exact haux hF
    suffices hfib_e : ∀ e : Bxy.obj _⦋0⦌,
        have : LeftFibration (pullback.snd m₁ (endpointVertex Bxy.obj e)) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback m₁ (endpointVertex Bxy.obj e)).flip
        have : LeftFibration (pullback.snd m₂ (endpointVertex Bxy.obj e)) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback m₂ (endpointVertex Bxy.obj e)).flip
        have : SSet.KanComplex (pullback m₁ (endpointVertex Bxy.obj e)) :=
          kanComplex_of_leftFibration (pullback.snd m₁ (endpointVertex Bxy.obj e))
        have : SSet.KanComplex (pullback m₂ (endpointVertex Bxy.obj e)) :=
          kanComplex_of_leftFibration (pullback.snd m₂ (endpointVertex Bxy.obj e))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift (pullback.fst m₁ (endpointVertex Bxy.obj e) ≫ leftMappingSpaceMap F x y)
              (pullback.snd m₁ (endpointVertex Bxy.obj e))
              (by rw [Category.assoc, hmcomm, pullback.condition])) :
            (⟨pullback m₁ (endpointVertex Bxy.obj e), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback m₂ (endpointVertex Bxy.obj e), inferInstance⟩) by
      exact isBicategoricalEquivalence_of_leftFibration_fiberwise_sset m₁ m₂
        (leftMappingSpaceMap F x y) hmcomm hfib_e
    intro e
    let eEdge : (Δ[1] : SSet.{u}) ⟶ B.obj := leftMappingSpaceEdgeOfVertex e
    let e1 : B.obj _⦋1⦌ := SSet.yonedaEquiv eEdge
    have he1_tgt : p₁.app (op ⦋0⦌) y = B.obj.δ 0 e1 := by
      have hδ0 : B.obj.δ 0 e1 = eEdge.app (op ⦋0⦌) deltaOneOne := by
        dsimp only [e1]
        have hnat := NatTrans.naturality_apply eEdge (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        exact hnat.symm.trans (congrArg (eEdge.app (op ⦋0⦌)) (by
          apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl))
      rw [hδ0, leftMappingSpaceEdgeOfVertex_one]
    obtain ⟨u, hpu, huy, huCart1, huCart2⟩ := hcart e1 y he1_tgt
    let E₁' := pullback eEdge p₁
    let E₂' := pullback eEdge p₂
    let p₁' : E₁' ⟶ (Δ[1] : SSet.{u}) := pullback.fst eEdge p₁
    let p₂' : E₂' ⟶ (Δ[1] : SSet.{u}) := pullback.fst eEdge p₂
    have : SSet.InnerFibration p₁' :=
      innerFibration_of_isPullback (IsPullback.of_hasPullback eEdge p₁)
    have : SSet.InnerFibration p₂' :=
      innerFibration_of_isPullback (IsPullback.of_hasPullback eEdge p₂)
    have : SSet.Quasicategory E₁' := SSet.quasicategory_of_innerFibration p₁'
    have : SSet.Quasicategory E₂' := SSet.quasicategory_of_innerFibration p₂'
    let F' : E₁' ⟶ E₂' := pullback.lift p₁' (pullback.snd eEdge p₁ ≫ F)
      (by rw [Category.assoc, hF, pullback.condition])
    have hF'p : F' ≫ p₂' = p₁' := pullback.lift_fst _ _ _
    have hF'snd : F' ≫ pullback.snd eEdge p₂ = pullback.snd eEdge p₁ ≫ F :=
      pullback.lift_snd _ _ _
    let xTilde1 : E₁' _⦋0⦌ := SSet.yonedaEquiv
      (pullback.lift (SSet.yonedaEquiv.symm deltaOneZero) (SSet.yonedaEquiv.symm x) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, leftMappingSpaceEdgeOfVertex_zero]))
    let yTilde1 : E₁' _⦋0⦌ := SSet.yonedaEquiv
      (pullback.lift (SSet.yonedaEquiv.symm deltaOneOne) (SSet.yonedaEquiv.symm y) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, leftMappingSpaceEdgeOfVertex_one]))
    let uTilde1 : E₁' _⦋1⦌ := SSet.yonedaEquiv
      (pullback.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm u) (by
        rw [Category.id_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hpu]))
    let xTilde2 : E₂' _⦋0⦌ := F'.app (op ⦋0⦌) xTilde1
    let yTilde2 : E₂' _⦋0⦌ := F'.app (op ⦋0⦌) yTilde1
    let uTilde2 : E₂' _⦋1⦌ := F'.app (op ⦋1⦌) uTilde1
    have hxTilde1_p : p₁'.app (op ⦋0⦌) xTilde1 = deltaOneZero := by
      dsimp only [xTilde1, p₁']; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have hxTilde2_p : p₂'.app (op ⦋0⦌) xTilde2 = deltaOneZero := by
      have := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) hF'p) xTilde1
      exact this.trans hxTilde1_p
    have huTilde1_p : p₁'.app (op ⦋1⦌) uTilde1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      dsimp only [uTilde1, p₁']; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]; rfl
    have huTilde2_p : p₂'.app (op ⦋1⦌) uTilde2 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      have := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) hF'p) uTilde1
      exact this.trans huTilde1_p
    have huTilde1_snd : (pullback.snd eEdge p₁).app (op ⦋1⦌) uTilde1 = u := by
      dsimp only [uTilde1]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have huTilde2_snd : (pullback.snd eEdge p₂).app (op ⦋1⦌) uTilde2 = F.app (op ⦋1⦌) u := by
      have := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) hF'snd) uTilde1
      exact this.trans (congrArg (F.app (op ⦋1⦌)) huTilde1_snd)
    have huTilde1_cart : IsCartesianEdge p₁' uTilde1 :=
      IsCartesianEdge.of_pullback (IsPullback.of_hasPullback eEdge p₁) (by rw [huTilde1_snd]; exact huCart1)
    have huTilde2_cart : IsCartesianEdge p₂' uTilde2 :=
      IsCartesianEdge.of_pullback (IsPullback.of_hasPullback eEdge p₂) (by rw [huTilde2_snd]; exact huCart2)
    have huTilde1_tgt : E₁'.δ 0 uTilde1 = yTilde1 := by
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have h1 : p₁'.app (op ⦋0⦌) (E₁'.δ 0 uTilde1) = (Δ[1] : SSet.{u}).δ 0 (p₁'.app (op ⦋1⦌) uTilde1) :=
          natTrans_δ p₁' 0 uTilde1
        have h2 : p₁'.app (op ⦋0⦌) yTilde1 = deltaOneOne := by
          dsimp only [yTilde1, p₁']; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
        rw [h1, huTilde1_p, h2]
        apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have h1 : (pullback.snd eEdge p₁).app (op ⦋0⦌) (E₁'.δ 0 uTilde1) =
            E₁.δ 0 ((pullback.snd eEdge p₁).app (op ⦋1⦌) uTilde1) :=
          natTrans_δ (pullback.snd eEdge p₁) 0 uTilde1
        have h2 : (pullback.snd eEdge p₁).app (op ⦋0⦌) yTilde1 = y := by
          dsimp only [yTilde1]; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
        rw [h1, huTilde1_snd, huy, h2]
    have huTilde2_tgt : E₂'.δ 0 uTilde2 = yTilde2 := by
      exact (natTrans_δ F' 0 uTilde1).symm.trans (congrArg (F'.app (op ⦋0⦌)) huTilde1_tgt)
    let U₁ := pullback (SSet.yonedaEquiv.symm uTilde1) (underSliceProjection E₁' xTilde1)
    let U₂ := pullback (SSet.yonedaEquiv.symm uTilde2) (underSliceProjection E₂' xTilde2)
    let q₁ : U₁ ⟶ (Δ[1] : SSet.{u}) := pullback.fst (SSet.yonedaEquiv.symm uTilde1) (underSliceProjection E₁' xTilde1)
    let q₂ : U₂ ⟶ (Δ[1] : SSet.{u}) := pullback.fst (SSet.yonedaEquiv.symm uTilde2) (underSliceProjection E₂' xTilde2)
    have : LeftFibration q₁ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : LeftFibration q₂ := leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : RightFibration q₁ := underSlicePullback_rightFibration_of_cartesian p₁' xTilde1 hxTilde1_p uTilde1 huTilde1_p huTilde1_cart
    have : RightFibration q₂ := underSlicePullback_rightFibration_of_cartesian p₂' xTilde2 hxTilde2_p uTilde2 huTilde2_p huTilde2_cart
    let ΦU : U₁ ⟶ U₂ :=
      pullback.lift q₁ (pullback.snd _ _ ≫ underSliceMap F' xTilde1) (by
        rw [Category.assoc, underSliceMap_comp_projection, ← Category.assoc, ← pullback.condition,
          Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    have hΦU : ΦU ≫ q₂ = q₁ := pullback.lift_fst _ _ _
    have h0_eq :
        have : LeftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))).flip
        have : LeftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))).flip
        have : SSet.KanComplex (pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2))) :=
          kanComplex_of_leftFibration (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
        have : SSet.KanComplex (pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2))) :=
          kanComplex_of_leftFibration (pullback.snd q₂ (SSet.stdSimplex.δ (1 : Fin 2)))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift (pullback.fst q₁ (SSet.stdSimplex.δ (1 : Fin 2)) ≫ ΦU)
              (pullback.snd q₁ (SSet.stdSimplex.δ (1 : Fin 2)))
              (by rw [Category.assoc, hΦU, pullback.condition])) :
            (⟨pullback q₁ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback q₂ (SSet.stdSimplex.δ (1 : Fin 2)), inferInstance⟩) := by
      let b₀ : B.obj _⦋0⦌ := p₁.app (op ⦋0⦌) x
      let F₀₁ := pullback p₁ (endpointVertex B.obj b₀)
      let F₀₂ := pullback p₂ (endpointVertex B.obj b₀)
      have : SSet.InnerFibration (pullback.snd p₁ (endpointVertex B.obj b₀)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b₀)).flip
      have : SSet.InnerFibration (pullback.snd p₂ (endpointVertex B.obj b₀)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b₀)).flip
      have : SSet.Quasicategory F₀₁ :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₁ (endpointVertex B.obj b₀))
      have : SSet.Quasicategory F₀₂ :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₂ (endpointVertex B.obj b₀))
      let Φ₀ : F₀₁ ⟶ F₀₂ := pullback.lift (pullback.fst p₁ (endpointVertex B.obj b₀) ≫ F)
        (pullback.snd p₁ (endpointVertex B.obj b₀))
        (by rw [Category.assoc, hF, pullback.condition])
      have hδ1_eEdge : SSet.stdSimplex.δ (1 : Fin 2) ≫ eEdge = endpointVertex B.obj b₀ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        change eEdge.app (op ⦋0⦌) deltaOneZero =
          B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b₀
        rw [leftMappingSpaceEdgeOfVertex_zero]
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
        rw [hconst, op_id]
        exact (ConcreteCategory.congr_hom (B.obj.map_id (op ⦋0⦌)) b₀).symm
      let incl₁ : F₀₁ ⟶ E₁' :=
        pullback.lift (pullback.snd p₁ (endpointVertex B.obj b₀) ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst p₁ (endpointVertex B.obj b₀))
          (by rw [Category.assoc, hδ1_eEdge, pullback.condition])
      let incl₂ : F₀₂ ⟶ E₂' :=
        pullback.lift (pullback.snd p₂ (endpointVertex B.obj b₀) ≫ SSet.stdSimplex.δ (1 : Fin 2))
          (pullback.fst p₂ (endpointVertex B.obj b₀))
          (by rw [Category.assoc, hδ1_eEdge, pullback.condition])
      have hpb_F₀₁ : IsPullback incl₁ (pullback.snd p₁ (endpointVertex B.obj b₀))
          p₁' (SSet.stdSimplex.δ (1 : Fin 2)) := by
        refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
          (IsPullback.of_hasPullback eEdge p₁).flip
        simpa only [hδ1_eEdge, incl₁, pullback.lift_snd] using
          IsPullback.of_hasPullback p₁ (endpointVertex B.obj b₀)
      have hpb_F₀₂ : IsPullback incl₂ (pullback.snd p₂ (endpointVertex B.obj b₀))
          p₂' (SSet.stdSimplex.δ (1 : Fin 2)) := by
        refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
          (IsPullback.of_hasPullback eEdge p₂).flip
        simpa only [hδ1_eEdge, incl₂, pullback.lift_snd] using
          IsPullback.of_hasPullback p₂ (endpointVertex B.obj b₀)
      let x₀₁ : F₀₁ _⦋0⦌ := SSet.yonedaEquiv
        (pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 (Δ[0] : SSet.{u})) (by
          rw [Category.id_comp]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          change b₀ = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b₀
          have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
          rw [hconst, op_id]
          exact (ConcreteCategory.congr_hom (B.obj.map_id (op ⦋0⦌)) b₀).symm))
      let y₀₁ : F₀₁ _⦋0⦌ := SSet.yonedaEquiv
        (pullback.lift (SSet.yonedaEquiv.symm (E₁.δ 1 u)) (𝟙 (Δ[0] : SSet.{u})) (by
          rw [Category.id_comp]; apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hp_src : p₁.app (op ⦋0⦌) (E₁.δ 1 u) = b₀ := by
            rw [natTrans_δ p₁ 1 u, hpu]
            have h2 := (natTrans_δ eEdge 1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
            dsimp only [e1]
            exact h2.trans (by
              have := leftMappingSpaceEdgeOfVertex_zero e
              convert this using 2
              apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl)
          rw [hp_src]
          change b₀ = B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b₀
          have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
          rw [hconst, op_id]
          exact (ConcreteCategory.congr_hom (B.obj.map_id (op ⦋0⦌)) b₀).symm))
      have hincl₁_x : incl₁.app (op ⦋0⦌) x₀₁ = xTilde1 := by
        apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
        · dsimp only [x₀₁, incl₁, xTilde1]
          rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            pullback.lift_fst, Category.assoc,
            pullback.lift_fst, ← Category.assoc, pullback.lift_snd, Category.id_comp]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        · dsimp only [x₀₁, incl₁, xTilde1]
          rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            pullback.lift_snd, Category.assoc,
            pullback.lift_snd, pullback.lift_fst]
      have hincl₁_y : incl₁.app (op ⦋0⦌) y₀₁ = E₁'.δ 1 uTilde1 := by
        apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hl : p₁'.app (op ⦋0⦌) (incl₁.app (op ⦋0⦌) y₀₁) = deltaOneZero := by
            dsimp only [y₀₁]
            rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]
            dsimp only [incl₁, p₁']
            rw [pullback.lift_fst, ← Category.assoc, pullback.lift_snd, Category.id_comp]; rfl
          have hr : p₁'.app (op ⦋0⦌) (E₁'.δ 1 uTilde1) = deltaOneZero := by
            rw [natTrans_δ p₁' 1 uTilde1, huTilde1_p]
            apply SSet.stdSimplex.ext; intro t; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
          exact hl.trans hr.symm
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hl : (pullback.snd eEdge p₁).app (op ⦋0⦌) (incl₁.app (op ⦋0⦌) y₀₁) = E₁.δ 1 u := by
            dsimp only [y₀₁]
            rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]
            dsimp only [incl₁]
            rw [pullback.lift_snd, pullback.lift_fst, Equiv.apply_symm_apply]
          have hr : (pullback.snd eEdge p₁).app (op ⦋0⦌) (E₁'.δ 1 uTilde1) = E₁.δ 1 u := by
            rw [natTrans_δ (pullback.snd eEdge p₁) 1 uTilde1, huTilde1_snd]
          exact hl.trans hr.symm
      have hcomm_incl : Φ₀ ≫ incl₂ = incl₁ ≫ F' := by
        apply pullback.hom_ext <;> simp [Φ₀, incl₁, incl₂, F', p₁']
      have : IsIso (leftMappingSpaceMap incl₁ x₀₁ y₀₁) := by
        have := isIso_leftMappingSpaceMap_delta1_base
          ((pullback.snd p₁ (endpointVertex B.obj b₀)).app (op ⦋0⦌) x₀₁)
          ((pullback.snd p₁ (endpointVertex B.obj b₀)).app (op ⦋0⦌) y₀₁)
        exact isIso_fst_of_isPullback_of_isIso_snd (leftMappingSpace_isPullback hpb_F₀₁ x₀₁ y₀₁)
      have : IsIso (leftMappingSpaceMap incl₂ (Φ₀.app (op ⦋0⦌) x₀₁) (Φ₀.app (op ⦋0⦌) y₀₁)) := by
        have := isIso_leftMappingSpaceMap_delta1_base
          ((pullback.snd p₂ (endpointVertex B.obj b₀)).app (op ⦋0⦌) (Φ₀.app (op ⦋0⦌) x₀₁))
          ((pullback.snd p₂ (endpointVertex B.obj b₀)).app (op ⦋0⦌) (Φ₀.app (op ⦋0⦌) y₀₁))
        exact isIso_fst_of_isPullback_of_isIso_snd
          (leftMappingSpace_isPullback hpb_F₀₂ (Φ₀.app (op ⦋0⦌) x₀₁) (Φ₀.app (op ⦋0⦌) y₀₁))
      exact fiberwise_cartesian_h0_eq F' Φ₀ incl₁ incl₂ hcomm_incl x₀₁ y₀₁ xTilde1 uTilde1
        hincl₁_x hincl₁_y (hfib b₀)
    have h1_eq := fiber1_isBicategoricalEquivalence_of_fiber0_leftRightFibration q₁ q₂ ΦU hΦU h0_eq
    have hx1_snd : (pullback.snd eEdge p₁).app (op ⦋0⦌) xTilde1 = x := by
      dsimp only [xTilde1]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have hy1_snd : (pullback.snd eEdge p₁).app (op ⦋0⦌) yTilde1 = y := by
      dsimp only [yTilde1]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have hy1_p : p₁'.app (op ⦋0⦌) yTilde1 = deltaOneOne := by
      dsimp only [yTilde1, p₁']
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    exact fiberwise_cartesian_h1_eq p₁ p₂ F hF x y hxB hyB e xTilde1 yTilde1 uTilde1
      hxTilde1_p hy1_p hx1_snd hy1_snd huTilde1_tgt h1_eq

/-! ## Section 3 (Dual): CoCartesian fibrations via simplicial reversal -/

/-- Simplicial reversal preserves inner fibrations. -/
theorem innerFibration_opFunctor {E B : SSet.{u}} (p : E ⟶ B) [hp : SSet.InnerFibration p] :
    SSet.InnerFibration (SSet.opFunctor.map p) := by
  rw [SSet.innerFibration_iff]
  intro X Y i hi
  cases hi with
  | @intro s k h0 hn =>
    rw [hasLiftingProperty_horn_op_iff]
    have hrev0 : 0 < k.rev := by
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_last, Fin.val_rev] at hn ⊢
      omega
    have hrevn : k.rev < Fin.last (s + 2) := by
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_last, Fin.val_rev] at h0 ⊢
      omega
    exact (SSet.innerFibration_iff p).mp hp _ (SSet.innerHornInclusions.intro k.rev hrev0 hrevn)

/-- An edge `u : E _⦋1⦌` is `p`-coCartesian if its opposite edge in `E.op` is
`(SSet.opFunctor.map p)`-Cartesian. -/
def IsCoCartesianEdge {E B : SSet.{u}} (p : E ⟶ B) (u : E _⦋1⦌) : Prop :=
  IsCartesianEdge (SSet.opFunctor.map p) (SSet.opObjEquiv.symm u)

private lemma endpointVertex_op_eq {B : SSet.{u}} (bOp : B.op _⦋0⦌) :
    (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (endpointVertex B (SSet.opObjEquiv bOp)) =
      endpointVertex B.op bOp := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change SSet.opObjEquiv.symm
      ((endpointVertex B (SSet.opObjEquiv bOp)).app (op ⦋0⦌)
        (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))) =
    (endpointVertex B.op bOp).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have h0 : SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋0⦌).inv.app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply SSet.stdSimplex.ext; intro t; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  rw [h0]
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
  change SSet.opObjEquiv.symm (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (SSet.opObjEquiv bOp)) =
    B.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op bOp
  rw [hconst, op_id, B.map_id, B.op.map_id, types_id_apply, types_id_apply,
    Equiv.symm_apply_apply]

/-- **Dual fiberwise recognition for coCartesian-edge-preserving maps of inner fibrations**:
if `p₁ : E₁ ⟶ B` and `p₂ : E₂ ⟶ B` are inner fibrations over a quasicategory `B`, `F : E₁ ⟶ E₂`
is a map over `B` that admits `p₁`-coCartesian lifts of edges in `B` which are mapped to
`p₂`-coCartesian edges, and `F` induces a bicategorical equivalence on every fiber over `b : B _⦋0⦌`,
then `F` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_fiberwise_coCartesian
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    (p₁ : E₁ ⟶ B.obj) (p₂ : E₂ ⟶ B.obj)
    [SSet.InnerFibration p₁] [SSet.InnerFibration p₂]
    (F : E₁ ⟶ E₂) (hF : F ≫ p₂ = p₁)
    (hcoCart : ∀ (e : B.obj _⦋1⦌) (x : E₁ _⦋0⦌),
      p₁.app (op ⦋0⦌) x = B.obj.δ 1 e →
      ∃ u : E₁ _⦋1⦌,
        p₁.app (op ⦋1⦌) u = e ∧
        E₁.δ 1 u = x ∧
        IsCoCartesianEdge p₁ u ∧
        IsCoCartesianEdge p₂ (F.app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) :=
        have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local; inferInstance
      have : SSet.InnerFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
      have : SSet.InnerFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
      have : SSet.Quasicategory (pullback p₁ (endpointVertex B.obj b)) :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₁ (endpointVertex B.obj b))
      have : SSet.Quasicategory (pullback p₂ (endpointVertex B.obj b)) :=
        SSet.quasicategory_of_innerFibration (pullback.snd p₂ (endpointVertex B.obj b))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst p₁ (endpointVertex B.obj b) ≫ F)
            (pullback.snd p₁ (endpointVertex B.obj b))
            (by rw [Category.assoc, hF, pullback.condition])) :
          (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩)) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
    have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
    IsBicategoricalEquivalence
      (ObjectProperty.homMk F :
        (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩) := by
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.Quasicategory E₁ := SSet.quasicategory_of_innerFibration p₁
  have : SSet.Quasicategory E₂ := SSet.quasicategory_of_innerFibration p₂
  have : SSet.InnerFibration (SSet.opFunctor.map p₁) := innerFibration_opFunctor p₁
  have : SSet.InnerFibration (SSet.opFunctor.map p₂) := innerFibration_opFunctor p₂
  have hFop : SSet.opFunctor.map F ≫ SSet.opFunctor.map p₂ = SSet.opFunctor.map p₁ := by
    rw [← SSet.opFunctor.map_comp, hF]
  have hcartOp : ∀ (eOp : (opQCat B).obj _⦋1⦌) (yOp : E₁.op _⦋0⦌),
      (SSet.opFunctor.map p₁).app (op ⦋0⦌) yOp = (opQCat B).obj.δ 0 eOp →
      ∃ uOp : E₁.op _⦋1⦌,
        (SSet.opFunctor.map p₁).app (op ⦋1⦌) uOp = eOp ∧
        E₁.op.δ 0 uOp = yOp ∧
        IsCartesianEdge (SSet.opFunctor.map p₁) uOp ∧
        IsCartesianEdge (SSet.opFunctor.map p₂) ((SSet.opFunctor.map F).app (op ⦋1⦌) uOp) := by
    intro eOp yOp hyOp
    let e : B.obj _⦋1⦌ := SSet.opObjEquiv eOp
    let x : E₁ _⦋0⦌ := SSet.opObjEquiv yOp
    have hx : p₁.app (op ⦋0⦌) x = B.obj.δ 1 e := by
      apply SSet.opObjEquiv.symm.injective
      have h1 : SSet.opObjEquiv.symm (B.obj.δ 1 e) = B.obj.op.δ 0 eOp := by
        rw [SSet.op_δ]; rfl
      rw [h1]
      exact hyOp
    obtain ⟨u, hpu, hux, hu1, hu2⟩ := hcoCart e x hx
    refine ⟨SSet.opObjEquiv.symm u, ?_, ?_, hu1, hu2⟩
    · apply SSet.opObjEquiv.injective
      exact hpu
    · rw [SSet.op_δ]
      apply SSet.opObjEquiv.injective
      exact hux
  have hfibOp : ∀ (bOp : (opQCat B).obj _⦋0⦌),
      have : SSet.Quasicategory (Δ[0] : SSet.{u}) :=
        have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local; inferInstance
      have : SSet.InnerFibration (pullback.snd (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp)) :=
        innerFibration_of_isPullback
          (IsPullback.of_hasPullback (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp)).flip
      have : SSet.InnerFibration (pullback.snd (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp)) :=
        innerFibration_of_isPullback
          (IsPullback.of_hasPullback (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp)).flip
      have : SSet.Quasicategory (pullback (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp)) :=
        SSet.quasicategory_of_innerFibration
          (pullback.snd (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp))
      have : SSet.Quasicategory (pullback (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp)) :=
        SSet.quasicategory_of_innerFibration
          (pullback.snd (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp) ≫
              SSet.opFunctor.map F)
            (pullback.snd (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp))
            (by rw [Category.assoc, hFop, pullback.condition])) :
          (⟨pullback (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp), inferInstance⟩ :
              SSet.QCat.{u}) ⟶
            ⟨pullback (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp), inferInstance⟩) := by
    intro bOp
    let b : B.obj _⦋0⦌ := SSet.opObjEquiv bOp
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
    have : SSet.InnerFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
    have : SSet.InnerFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
      innerFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
    have : SSet.Quasicategory (pullback p₁ (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration (pullback.snd p₁ (endpointVertex B.obj b))
    have : SSet.Quasicategory (pullback p₂ (endpointVertex B.obj b)) :=
      SSet.quasicategory_of_innerFibration (pullback.snd p₂ (endpointVertex B.obj b))
    have : SSet.InnerFibration
        (pullback.snd (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp)).flip
    have : SSet.InnerFibration
        (pullback.snd (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp)) :=
      innerFibration_of_isPullback
        (IsPullback.of_hasPullback (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp)).flip
    have : SSet.Quasicategory
        (pullback (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp))
    have : SSet.Quasicategory
        (pullback (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp)) :=
      SSet.quasicategory_of_innerFibration
        (pullback.snd (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp))
    have hpb1 : IsPullback
        (SSet.opFunctor.map (pullback.fst p₁ (endpointVertex B.obj b)))
        (SSet.opFunctor.map (pullback.snd p₁ (endpointVertex B.obj b)) ≫
          (SSet.stdSimplex.opIso ⦋0⦌).hom)
        (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp) := by
      have hmap := (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).map SSet.opFunctor
      exact IsPullback.of_iso hmap (Iso.refl _) (Iso.refl _)
        (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by
          rw [Iso.refl_hom, Category.comp_id]
          exact (Iso.inv_comp_eq _).mp (endpointVertex_op_eq bOp))
    have hpb2 : IsPullback
        (SSet.opFunctor.map (pullback.fst p₂ (endpointVertex B.obj b)))
        (SSet.opFunctor.map (pullback.snd p₂ (endpointVertex B.obj b)) ≫
          (SSet.stdSimplex.opIso ⦋0⦌).hom)
        (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp) := by
      have hmap := (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).map SSet.opFunctor
      exact IsPullback.of_iso hmap (Iso.refl _) (Iso.refl _)
        (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by
          rw [Iso.refl_hom, Category.comp_id]
          exact (Iso.inv_comp_eq _).mp (endpointVertex_op_eq bOp))
    let iso1 : (⟨pullback (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp),
          inferInstance⟩ : SSet.QCat.{u}) ≅
        opQCat ⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ :=
      qcatIsoOfSSetIso hpb1.isoPullback.symm
    let iso2 : opQCat ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩ ≅
        ⟨pullback (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp), inferInstance⟩ :=
      qcatIsoOfSSetIso hpb2.isoPullback
    have hcomm :
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp) ≫
              SSet.opFunctor.map F)
            (pullback.snd (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp))
            (by rw [Category.assoc, hFop, pullback.condition])) :
          (⟨pullback (SSet.opFunctor.map p₁) (endpointVertex (opQCat B).obj bOp), inferInstance⟩ :
              SSet.QCat.{u}) ⟶
            ⟨pullback (SSet.opFunctor.map p₂) (endpointVertex (opQCat B).obj bOp), inferInstance⟩) =
        iso1.hom ≫
          opQCatMap
            (ObjectProperty.homMk
              (pullback.lift
                (pullback.fst p₁ (endpointVertex B.obj b) ≫ F)
                (pullback.snd p₁ (endpointVertex B.obj b))
                (by rw [Category.assoc, hF, pullback.condition])) :
              (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
                ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩) ≫
          iso2.hom := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      apply (cancel_epi hpb1.isoPullback.hom).1
      apply pullback.hom_ext
      · change (hpb1.isoPullback.hom ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
          (hpb1.isoPullback.hom ≫
            (hpb1.isoPullback.inv ≫
              SSet.opFunctor.map (pullback.lift _ _ _) ≫ hpb2.isoPullback.hom)) ≫
            pullback.fst _ _
        simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst,
          IsPullback.isoPullback_hom_fst]
        rw [← Category.assoc _ (pullback.fst _ _), IsPullback.isoPullback_hom_fst]
        rw [← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp, pullback.lift_fst]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    dsimp only
    rw [hcomm]
    exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso iso1)
      (IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_opQCatMap (hfib b))
        (isBicategoricalEquivalence_of_iso iso2))
  have hOpEq : IsBicategoricalEquivalence
      (opQCatMap (ObjectProperty.homMk F :
        (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :=
    isBicategoricalEquivalence_of_fiberwise_cartesian (B := opQCat B)
      (SSet.opFunctor.map p₁) (SSet.opFunctor.map p₂) (SSet.opFunctor.map F) hFop hcartOp hfibOp
  have hOpOpEq := isBicategoricalEquivalence_opQCatMap hOpEq
  have : SSet.Quasicategory (opQCat ⟨E₁, inferInstance⟩).obj.op :=
    (opQCat (opQCat ⟨E₁, inferInstance⟩)).property
  have : SSet.Quasicategory (opQCat ⟨E₂, inferInstance⟩).obj.op :=
    (opQCat (opQCat ⟨E₂, inferInstance⟩)).property
  let isoE1 : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ≅
      opQCat (opQCat ⟨E₁, inferInstance⟩) :=
    qcatIsoOfSSetIso (SSet.opFunctorCompOpFunctorIso.app E₁).symm
  let isoE2 : opQCat (opQCat ⟨E₂, inferInstance⟩) ≅
      ⟨E₂, inferInstance⟩ :=
    qcatIsoOfSSetIso (SSet.opFunctorCompOpFunctorIso.app E₂)
  have hF_eq :
      (ObjectProperty.homMk F :
        (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩) =
      isoE1.hom ≫
        opQCatMap (opQCatMap (ObjectProperty.homMk F :
          (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) ≫
        isoE2.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    dsimp only [isoE1, isoE2, qcatIsoOfSSetIso, opQCatMap]
    have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality F
    change SSet.opFunctor.map (SSet.opFunctor.map F) ≫
        (SSet.opFunctorCompOpFunctorIso.app E₂).hom =
      (SSet.opFunctorCompOpFunctorIso.app E₁).hom ≫ F at hnat
    change F = (SSet.opFunctorCompOpFunctorIso.app E₁).inv ≫
      SSet.opFunctor.map (SSet.opFunctor.map F) ≫ (SSet.opFunctorCompOpFunctorIso.app E₂).hom
    rw [hnat, Iso.inv_hom_id_assoc]
  dsimp only
  rw [hF_eq]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso isoE1)
    (IsBicategoricalEquivalence.comp hOpOpEq (isBicategoricalEquivalence_of_iso isoE2))

/-! ## Section 4: Fibers and bicategorical equivalences for `pStarProd` and `pStarProdMarked` -/

/-- The fiber of `pStarProdProj p Q : pStarProd p Q ⟶ B` over `b : B _⦋0⦌` is canonically
isomorphic to the internal hom `Fun(E_b, Q)`. -/
def pStarProdFiberIso {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) (b : B _⦋0⦌) :
    pullback (pStarProdProj p Q) (endpointVertex B b) ≅
      (ihom (pullback (endpointVertex B b) p)).obj Q := by
  let P := pullback (pStarProdProj p Q) (endpointVertex B b)
  let Eb := pullback (endpointVertex B b) p
  let I := (ihom Eb).obj Q
  let fP : P ⟶ B := pullback.snd (pStarProdProj p Q) (endpointVertex B b) ≫ endpointVertex B b
  let tI : I ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from I
  let fI : I ⟶ B := tI ≫ endpointVertex B b
  let α : Eb ⊗ P ⟶ pullback fP p :=
    pullback.lift (CartesianMonoidalCategory.snd Eb P)
      (CartesianMonoidalCategory.fst Eb P ≫ pullback.snd (endpointVertex B b) p)
      (by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
        rw [← Category.assoc (CartesianMonoidalCategory.fst Eb P)]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let β : pullback fI p ⟶ Eb ⊗ I :=
    CartesianMonoidalCategory.lift
      (pullback.lift (pullback.fst fI p ≫ tI) (pullback.snd fI p)
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.fst fI p)
  let toHom : P ⟶ I :=
    MonoidalClosed.curry
      (α ≫ pStarProdEquiv p Q fP ⟨pullback.fst (pStarProdProj p Q) (endpointVertex B b),
        pullback.condition⟩)
  let gI := (pStarProdEquiv p Q fI).symm (β ≫ (ihom.ev Eb).app Q)
  let toInv : I ⟶ P := pullback.lift gI.1 tI gI.2
  refine
    { hom := toHom
      inv := toInv
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · have hsub : (⟨(toHom ≫ toInv) ≫ pullback.fst (pStarProdProj p Q) (endpointVertex B b),
            by
              rw [Category.assoc, pullback.condition, ← Category.assoc]
              dsimp only [fP]
              congr 1
              exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩ :
            { g : P ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = fP }) =
          ⟨pullback.fst (pStarProdProj p Q) (endpointVertex B b), pullback.condition⟩ := by
        apply (pStarProdEquiv p Q fP).injective
        have hcomp_eq : (⟨(toHom ≫ toInv) ≫ pullback.fst (pStarProdProj p Q) (endpointVertex B b),
              by
                rw [Category.assoc, pullback.condition, ← Category.assoc]
                dsimp only [fP]
                congr 1
                exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩ :
              { g : P ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = fP }) =
            ⟨toHom ≫ gI.1,
              by
                rw [Category.assoc, gI.2, ← Category.assoc]
                dsimp only [fP]
                congr 1
                exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩ := by
          apply Subtype.ext
          simp only [Category.assoc, toInv, pullback.lift_fst]
        rw [hcomp_eq]
        have htoHom_fI : toHom ≫ fI = fP := by
          dsimp only [fI, fP]; rw [← Category.assoc]; congr 1
          exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [pStarProdEquiv_natural p Q toHom htoHom_fI gI]
        dsimp only [gI]
        rw [Equiv.apply_symm_apply]
        have hβ_eq : pullback.lift (pullback.fst fP p ≫ toHom) (pullback.snd fP p)
              (by rw [Category.assoc, htoHom_fI, pullback.condition]) ≫ β ≫ (ihom.ev Eb).app Q =
            CartesianMonoidalCategory.lift
              (pullback.lift (pullback.fst fP p ≫ pullback.snd (pStarProdProj p Q) (endpointVertex B b))
                (pullback.snd fP p)
                (by rw [Category.assoc]; exact pullback.condition))
              (pullback.fst fP p) ≫ (Eb ◁ toHom) ≫ (ihom.ev Eb).app Q := by
          rw [← Category.assoc (pullback.lift (pullback.fst fP p ≫ toHom) (pullback.snd fP p) _),
            ← Category.assoc (CartesianMonoidalCategory.lift _ _)]
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · apply pullback.hom_ext
            · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp [β]
          · simp only [β, Category.assoc, CartesianMonoidalCategory.lift_snd,
              CartesianMonoidalCategory.whiskerLeft_snd]
            rw [pullback.lift_fst, ← Category.assoc (CartesianMonoidalCategory.lift _ _),
              CartesianMonoidalCategory.lift_snd]
        rw [hβ_eq]
        have huncurry : (Eb ◁ toHom) ≫ (ihom.ev Eb).app Q =
            α ≫ pStarProdEquiv p Q fP ⟨pullback.fst (pStarProdProj p Q) (endpointVertex B b),
              pullback.condition⟩ := by
          change MonoidalClosed.uncurry toHom = _
          exact MonoidalClosed.uncurry_curry _
        rw [huncurry, ← Category.assoc]
        have hα_id : CartesianMonoidalCategory.lift
              (pullback.lift (pullback.fst fP p ≫ pullback.snd (pStarProdProj p Q) (endpointVertex B b))
                (pullback.snd fP p)
                (by rw [Category.assoc]; exact pullback.condition))
              (pullback.fst fP p) ≫ α = 𝟙 (pullback fP p) := by
          apply pullback.hom_ext
          · simp only [α, Category.assoc, pullback.lift_fst, Category.id_comp]
            exact CartesianMonoidalCategory.lift_snd _ _
          · simp only [α, Category.assoc, pullback.lift_snd, Category.id_comp]
            rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, pullback.lift_snd]
        rw [hα_id, Category.id_comp]
      simpa only [Category.id_comp] using congrArg Subtype.val hsub
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [toHom]
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_id_eq_ev]
    have htoInv_fP : toInv ≫ fP = fI := by
      dsimp only [fP, fI, toInv]; rw [← Category.assoc, pullback.lift_snd]
    have hα_nat : (Eb ◁ toInv) ≫ α =
        pullback.lift
          (CartesianMonoidalCategory.snd Eb I)
          (CartesianMonoidalCategory.fst Eb I ≫ pullback.snd (endpointVertex B b) p)
          (by
            rw [Category.assoc, ← pullback.condition, ← Category.assoc]
            rw [← Category.assoc (CartesianMonoidalCategory.fst Eb I)]; congr 1
            exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ≫
          pullback.lift (pullback.fst fI p ≫ toInv) (pullback.snd fI p)
            (by rw [Category.assoc, htoInv_fP, pullback.condition]) := by
      apply pullback.hom_ext
      · simp [α]
      · simp [α]
    rw [← Category.assoc, hα_nat, Category.assoc]
    rw [← pStarProdEquiv_natural p Q toInv htoInv_fP
      ⟨pullback.fst (pStarProdProj p Q) (endpointVertex B b), pullback.condition⟩]
    have hsub : (⟨toInv ≫ pullback.fst (pStarProdProj p Q) (endpointVertex B b),
          by rw [Category.assoc, pullback.condition]; exact htoInv_fP⟩ :
        { g : I ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = fI }) = gI := by
      apply Subtype.ext; exact pullback.lift_fst _ _ _
    rw [hsub]
    dsimp only [gI]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have hβ_id : pullback.lift
          (CartesianMonoidalCategory.snd Eb I)
          (CartesianMonoidalCategory.fst Eb I ≫ pullback.snd (endpointVertex B b) p)
          (by
            rw [Category.assoc, ← pullback.condition, ← Category.assoc]
            rw [← Category.assoc (CartesianMonoidalCategory.fst Eb I)]; congr 1
            exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ≫ β = 𝟙 (Eb ⊗ I) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply pullback.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [β]
      · simp [β]
    rw [hβ_id, Category.id_comp]

/-- Naturality of `pStarProdFiberIso` with respect to `pStarProdPrecomp` and `internalHomPrecomp`. -/
theorem pStarProdFiberIso_natural
    {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) (b : B _⦋0⦌) :
    pullback.lift
        (pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b) ≫ pStarProdPrecomp φ hφ Q)
        (pullback.snd (pStarProdProj p₂ Q) (endpointVertex B b))
        (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition]) ≫
      (pStarProdFiberIso p₁ Q b).hom =
    (pStarProdFiberIso p₂ Q b).hom ≫
      internalHomPrecomp
        (pullback.lift (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])) Q := by
  let P₁ := pullback (pStarProdProj p₁ Q) (endpointVertex B b)
  let P₂ := pullback (pStarProdProj p₂ Q) (endpointVertex B b)
  let Eb₁ := pullback (endpointVertex B b) p₁
  let Eb₂ := pullback (endpointVertex B b) p₂
  let φb : Eb₁ ⟶ Eb₂ := pullback.lift (pullback.fst (endpointVertex B b) p₁)
    (pullback.snd (endpointVertex B b) p₁ ≫ φ)
    (by rw [Category.assoc, hφ, pullback.condition])
  let Fb : P₂ ⟶ P₁ := pullback.lift
    (pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b) ≫ pStarProdPrecomp φ hφ Q)
    (pullback.snd (pStarProdProj p₂ Q) (endpointVertex B b))
    (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition])
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left]
  dsimp only [pStarProdFiberIso, internalHomPrecomp]
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  let fP₁ : P₁ ⟶ B := pullback.snd (pStarProdProj p₁ Q) (endpointVertex B b) ≫ endpointVertex B b
  let fP₂ : P₂ ⟶ B := pullback.snd (pStarProdProj p₂ Q) (endpointVertex B b) ≫ endpointVertex B b
  have hFb_fP : Fb ≫ fP₁ = fP₂ := by
    dsimp only [Fb, fP₁, fP₂]; rw [← Category.assoc, pullback.lift_snd]
  have hL : (Eb₁ ◁ Fb) ≫
      pullback.lift (f := fP₁) (g := p₁) (CartesianMonoidalCategory.snd Eb₁ P₁)
        (CartesianMonoidalCategory.fst Eb₁ P₁ ≫ pullback.snd (endpointVertex B b) p₁)
        (by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          rw [← Category.assoc (CartesianMonoidalCategory.fst Eb₁ P₁)]; congr 1
          exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) =
      pullback.lift (CartesianMonoidalCategory.snd Eb₁ P₂)
        (CartesianMonoidalCategory.fst Eb₁ P₂ ≫ pullback.snd (endpointVertex B b) p₁)
        (by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          rw [← Category.assoc (CartesianMonoidalCategory.fst Eb₁ P₂)]; congr 1
          exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ≫
        pullback.lift (pullback.fst fP₂ p₁ ≫ Fb) (pullback.snd fP₂ p₁)
          (by rw [Category.assoc, hFb_fP, pullback.condition]) := by
    apply pullback.hom_ext <;> simp
  rw [← Category.assoc, hL, Category.assoc]
  rw [← pStarProdEquiv_natural p₁ Q Fb hFb_fP
    ⟨pullback.fst (pStarProdProj p₁ Q) (endpointVertex B b), pullback.condition⟩]
  have hsub : (⟨Fb ≫ pullback.fst (pStarProdProj p₁ Q) (endpointVertex B b),
        by rw [Category.assoc, pullback.condition]; exact hFb_fP⟩ :
      { g : P₂ ⟶ pStarProd p₁ Q // g ≫ pStarProdProj p₁ Q = fP₂ }) =
      ⟨pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b) ≫ pStarProdPrecomp φ hφ Q,
        by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition]⟩ := by
    apply Subtype.ext; exact pullback.lift_fst _ _ _
  rw [hsub]
  rw [pStarProdEquiv_natural p₁ Q (pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b))
    pullback.condition ⟨pStarProdPrecomp φ hφ Q, pStarProdPrecomp_proj φ hφ Q⟩]
  dsimp only [pStarProdPrecomp]
  rw [Equiv.apply_symm_apply]
  rw [← Category.assoc, ← Category.assoc]
  have hR_nat := pStarProdEquiv_natural p₂ Q (pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b))
    pullback.condition ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩
  have hR_sub : (⟨pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b) ≫ 𝟙 (pStarProd p₂ Q),
        by rw [Category.comp_id]; exact pullback.condition⟩ :
      { g : P₂ ⟶ pStarProd p₂ Q // g ≫ pStarProdProj p₂ Q = fP₂ }) =
      ⟨pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b), pullback.condition⟩ := by
    apply Subtype.ext; exact Category.comp_id _
  rw [hR_sub] at hR_nat
  rw [hR_nat, ← Category.assoc _ _ ((pStarProdEquiv p₂ Q (pStarProdProj p₂ Q)) _),
    ← Category.assoc _ _ ((pStarProdEquiv p₂ Q (pStarProdProj p₂ Q)) _)]
  congr 1
  apply pullback.hom_ext
  · simp [fP₂]; rfl
  · simp [fP₂]; rfl

/-- `pStarProdMarked W p Q` is a full subcomplex of `pStarProd p Q`. -/
theorem pStarProdMarked_isFullSubcomplex
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u}) [SSet.Quasicategory Q] :
    IsFullSubcomplex (pStarProdMarked W p Q) := by
  intro U x hx i
  have hi := hx i 0
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
  have heq : (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      ((pStarProd p Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op x) =
      (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op x := by
    rw [hconst, op_id, (pStarProd p Q).map_id, types_id_apply]
  suffices ∀ y : (pStarProd p Q) _⦋0⦌,
      y = (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op x →
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm y.1) p) W) y.2 →
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd
          (SSet.yonedaEquiv.symm ((pStarProd p Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op x).1) p) W)
        ((pStarProd p Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op x).2 from
    this _ heq hi
  rintro _ rfl h
  exact h

/-- Inner-fibration inheritance for `pStarProdMarkedProj W p Q` from `pStarProdProj p Q`. -/
theorem pStarProdMarkedProj_innerFibration
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u}) [SSet.Quasicategory Q]
    [SSet.InnerFibration (pStarProdProj p Q)] :
    SSet.InnerFibration (pStarProdMarkedProj W p Q) :=
  innerFibration_of_fullSubcomplex (pStarProdProj p Q) (pStarProdMarked W p Q)
    (pStarProdMarked_isFullSubcomplex W p Q)

/-- Unconditional inner-fibration inheritance for `pStarProdMarkedProj W p Q` when `p` is a
left fibration. -/
theorem pStarProdMarkedProj_innerFibration_of_leftFibration
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) [LeftFibration p] (Q : SSet.QCat.{u}) :
    have : SSet.Quasicategory Q.obj := Q.property
    SSet.InnerFibration (pStarProdMarkedProj W p Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  have : SSet.InnerFibration (pStarProdProj p Q.obj) := pStarProdProj_innerFibration p Q
  exact pStarProdMarkedProj_innerFibration W p Q.obj

private lemma eqToHom_pullback_comp_snd {E B : SSet.{u}} {p : E ⟶ B}
    {f₁ f₂ : (Δ[0] : SSet.{u}) ⟶ B} (h : f₁ = f₂) :
    eqToHom (congrArg (fun f ↦ pullback f p) h) ≫ pullback.snd f₂ p = pullback.snd f₁ p := by
  subst h; simp

private lemma edge_map_comp_local {X Y Z : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (e.map f).map g = e.map (f ≫ g) := by
  ext; rfl

private lemma pStarProdEquiv_yoneda_local {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u})
    {U : SimplexCategoryᵒᵖ} (x : (pStarProd p Q).obj U) :
    pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)
      ⟨SSet.yonedaEquiv.symm x, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl⟩ = x.2 := by
  apply (pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hpb_heq : ∀ {X Y : SSet.{u}} {f₁ f₂ : X ⟶ B} (hf : f₁ = f₂)
      {g₁ : pullback f₁ p ⟶ Y} {g₂ : pullback f₂ p ⟶ Y},
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ g₂ = g₁ → HEq g₁ g₂ := by
    intro X Y f₁ f₂ hf g₁ g₂ hg
    subst hf
    exact heq_of_eq (by simpa using hg.symm)
  have h1 : (SSet.yonedaEquiv ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1 =
      x.1 := by
    have h2 := congrArg SSet.yonedaEquiv
      ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).2
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2
  refine Sigma.ext h1.symm ?_
  refine hpb_heq (congrArg SSet.yonedaEquiv.symm h1.symm) ?_
  have heqToHom_fst : ∀ {f₁ f₂ : SSet.stdSimplex.obj U.unop ⟶ B} (hf : f₁ = f₂),
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ pullback.fst f₂ p = pullback.fst f₁ p := by
    rintro _ _ rfl; simp
  have heqToHom_snd : ∀ {f₁ f₂ : SSet.stdSimplex.obj U.unop ⟶ B} (hf : f₁ = f₂),
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ pullback.snd f₂ p = pullback.snd f₁ p := by
    rintro _ _ rfl; simp
  have hEq : (SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) :
      SSet.stdSimplex.obj U.unop ⟶ SSet.stdSimplex.obj U.unop) = 𝟙 _ :=
    Equiv.symm_apply_apply SSet.yonedaEquiv (𝟙 _)
  have hw :
      (pullback.fst
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1) p ≫
        SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) ≫
        SSet.yonedaEquiv.symm x.1 =
      pullback.snd
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1) p ≫ p := by
    rw [Category.assoc, hEq, Category.id_comp]
    have hfeq : SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1 =
        SSet.yonedaEquiv.symm x.1 := congrArg SSet.yonedaEquiv.symm h1
    conv_lhs => arg 2; rw [← hfeq]
    exact pullback.condition
  have hpb_id : eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) h1.symm) ≫
      pullback.lift
        (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
        (pullback.snd _ p) hw =
      𝟙 (pullback (SSet.yonedaEquiv.symm x.1) p) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hEq, Category.comp_id, Category.id_comp]
      exact heqToHom_fst (congrArg SSet.yonedaEquiv.symm h1.symm)
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact heqToHom_snd (congrArg SSet.yonedaEquiv.symm h1.symm)
  change eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) h1.symm) ≫
      pullback.lift
      (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
      (pullback.snd _ p) hw ≫ x.2 = x.2
  rw [← Category.assoc, hpb_id, Category.id_comp]

private lemma pStarProdFiberIso_vertex_map {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u})
    (b : B _⦋0⦌) (v : (pullback (pStarProdProj p Q) (endpointVertex B b)) _⦋0⦌) :
    internalHomVertexMap (pullback (endpointVertex B b) p) Q
        ((pStarProdFiberIso p Q b).hom.app (op ⦋0⦌) v) =
      eqToHom (congrArg (fun f ↦ pullback f p) (by
        have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
          (pullback.condition (f := pStarProdProj p Q) (g := endpointVertex B b))) v
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
        have hb : (endpointVertex B b).app (op ⦋0⦌)
            ((pullback.snd (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) v) = b := by
          change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
          rw [hconst, op_id, B.map_id, types_id_apply]
        have heq_b : endpointVertex B b = SSet.yonedaEquiv.symm b := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
          rw [hconst, op_id, B.map_id, types_id_apply]
        exact heq_b.trans (congrArg SSet.yonedaEquiv.symm (hcond.trans hb).symm))) ≫
        ((pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) v).2 := by
  let P := pullback (pStarProdProj p Q) (endpointVertex B b)
  let Eb := pullback (endpointVertex B b) p
  let fP : P ⟶ B := pullback.snd (pStarProdProj p Q) (endpointVertex B b) ≫ endpointVertex B b
  let vMap : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm v
  have hv_fP : vMap ≫ fP = endpointVertex B b := by
    dsimp only [fP]; rw [← Category.assoc]
    have : vMap ≫ pullback.snd (pStarProdProj p Q) (endpointVertex B b) = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this, Category.id_comp]
  let iso0 : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  have hunit : (SSet.unitHomEquiv ((ihom Eb).obj Q)).symm
      ((pStarProdFiberIso p Q b).hom.app (op ⦋0⦌) v) =
      (iso0.inv ≫ vMap) ≫ (pStarProdFiberIso p Q b).hom := by
    ext U x
    have hnat := NatTrans.naturality_apply (pStarProdFiberIso p Q b).hom
      (SimplexCategory.const U.unop ⦋0⦌ 0).op v
    have hv_nat := NatTrans.naturality_apply vMap (SimplexCategory.const U.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have hv0 : vMap.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = v :=
      Equiv.apply_symm_apply SSet.yonedaEquiv v
    have hstd : (Δ[0] : SSet.{u}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = iso0.inv.app U x := by
      apply SSet.stdSimplex.ext; intro t; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    change ((ihom Eb).obj Q).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        ((pStarProdFiberIso p Q b).hom.app (op ⦋0⦌) v) =
      (pStarProdFiberIso p Q b).hom.app U (vMap.app U (iso0.inv.app U x))
    rw [← hnat, ← hv0, ← hv_nat, hstd]
  rw [internalHomVertexMap, hunit]
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left]
  dsimp only [pStarProdFiberIso]
  rw [MonoidalClosed.uncurry_curry]
  have hcomp : (ρ_ Eb).inv ≫ (Eb ◁ (iso0.inv ≫ vMap)) ≫
      pullback.lift (f := fP) (g := p) (CartesianMonoidalCategory.snd Eb P)
        (CartesianMonoidalCategory.fst Eb P ≫ pullback.snd (endpointVertex B b) p)
        (by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          rw [← Category.assoc (CartesianMonoidalCategory.fst Eb P)]; congr 1
          exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) =
      pullback.lift (pullback.fst (endpointVertex B b) p ≫ vMap) (pullback.snd (endpointVertex B b) p)
        (by rw [Category.assoc, hv_fP, pullback.condition]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc, ← Category.assoc]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      rw [← Category.assoc (Eb ◁ _), CartesianMonoidalCategory.whiskerLeft_fst]
      simp
  rw [← Category.assoc _ _ ((pStarProdEquiv p Q _) _), ← Category.assoc (ρ_ Eb).inv, hcomp]
  rw [← pStarProdEquiv_natural p Q vMap hv_fP
    ⟨pullback.fst (pStarProdProj p Q) (endpointVertex B b), pullback.condition⟩]
  let x0 := (pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) v
  have hx0_1 : x0.1 = b := by
    have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (pullback.condition (f := pStarProdProj p Q) (g := endpointVertex B b))) v
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
    have hb : (endpointVertex B b).app (op ⦋0⦌)
        ((pullback.snd (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) v) = b := by
      change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
      rw [hconst, op_id, B.map_id, types_id_apply]
    exact hcond.trans hb
  have hsub : (⟨vMap ≫ pullback.fst (pStarProdProj p Q) (endpointVertex B b),
        by rw [Category.assoc, pullback.condition]; exact hv_fP⟩ :
      { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = endpointVertex B b }) =
      ⟨SSet.yonedaEquiv.symm x0, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change x0.1 = (endpointVertex B b).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
        change x0.1 = B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b
        rw [hconst, op_id, B.map_id, types_id_apply, hx0_1]⟩ := by
    apply Subtype.ext
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hsub]
  have heq : (endpointVertex B b : (Δ[0] : SSet.{u}) ⟶ B) = SSet.yonedaEquiv.symm b := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
    change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
    rw [hconst, op_id, B.map_id, types_id_apply]
  have hf_eq : endpointVertex B b = SSet.yonedaEquiv.symm x0.1 :=
    heq.trans (congrArg SSet.yonedaEquiv.symm hx0_1.symm)
  have hnat_id := pStarProdEquiv_natural p Q (𝟙 (Δ[0] : SSet.{u}))
    (by
      show 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm x0.1 = endpointVertex B b
      rw [Category.id_comp]; exact hf_eq.symm)
    ⟨SSet.yonedaEquiv.symm x0, by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl⟩
  have hsub_id : (⟨𝟙 (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm x0, by
        rw [Category.id_comp, hf_eq]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl⟩ :
      { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q // g ≫ pStarProdProj p Q = endpointVertex B b }) =
      ⟨SSet.yonedaEquiv.symm x0, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
        change x0.1 = B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b
        rw [hconst, op_id, B.map_id, types_id_apply, hx0_1]⟩ := by
    apply Subtype.ext; exact Category.id_comp _
  rw [hsub_id, pStarProdEquiv_yoneda_local p Q x0] at hnat_id
  rw [hnat_id]
  congr 1
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [pullback.lift_snd, eqToHom_pullback_comp_snd hf_eq]

/-- The fiber of `pStarProdMarkedProj W p Q` over `b : B _⦋0⦌` is canonically isomorphic to the
relative internal hom `Fun_{W_b}(E_b, Q)`. -/
def pStarProdMarkedFiberIso {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u})
    [SSet.Quasicategory Q] (b : B _⦋0⦌) :
    pullback (pStarProdMarkedProj W p Q) (endpointVertex B b) ≅
      (relativeInternalHom (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p) W) Q :
        SSet.{u}) := by
  let Wb := pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p) W
  let inc : pullback (pStarProdMarkedProj W p Q) (endpointVertex B b) ⟶
      pullback (pStarProdProj p Q) (endpointVertex B b) :=
    pullback.lift
      (pullback.fst (pStarProdMarkedProj W p Q) (endpointVertex B b) ≫
        (pStarProdMarked W p Q).ι)
      (pullback.snd (pStarProdMarkedProj W p Q) (endpointVertex B b))
      (by rw [Category.assoc]; exact pullback.condition)
  have hinc_mono : Mono inc := by
    refine ⟨fun {Z} f g hfg ↦ ?_⟩
    apply pullback.hom_ext
    · apply (cancel_mono (pStarProdMarked W p Q).ι).1
      have h1 := congrArg (· ≫ pullback.fst (pStarProdProj p Q) (endpointVertex B b)) hfg
      simpa only [inc, Category.assoc, pullback.lift_fst] using h1
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hto_mem : SSet.Subcomplex.range (inc ≫ (pStarProdFiberIso p Q b).hom) ≤
      relativeInternalHom Wb Q := by
    rintro U _ ⟨z, rfl⟩ i
    let z0 := (pullback (pStarProdMarkedProj W p Q) (endpointVertex B b)).map
      (SimplexCategory.const ⦋0⦌ U.unop i).op z
    rw [← NatTrans.naturality_apply (inc ≫ (pStarProdFiberIso p Q b).hom)
      (SimplexCategory.const ⦋0⦌ U.unop i).op z]
    change InvertsMarkedEdges Wb
      (internalHomVertexMap (pullback (endpointVertex B b) p) Q
        ((pStarProdFiberIso p Q b).hom.app (op ⦋0⦌) (inc.app (op ⦋0⦌) z0)))
    rw [pStarProdFiberIso_vertex_map p Q b (inc.app (op ⦋0⦌) z0)]
    have hz0_mem := ((pullback.fst (pStarProdMarkedProj W p Q) (endpointVertex B b)).app
      (op ⦋0⦌) z0).property 0
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
    have hz0_eq : (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (((pullback.fst (pStarProdMarkedProj W p Q) (endpointVertex B b)).app (op ⦋0⦌) z0).val) =
        ((pullback.fst (pStarProdMarkedProj W p Q) (endpointVertex B b)).app (op ⦋0⦌) z0).val := by
      rw [hconst, op_id, (pStarProd p Q).map_id, types_id_apply]
    have hz0_mem' : InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (SSet.yonedaEquiv.symm
            ((pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
              (inc.app (op ⦋0⦌) z0)).1) p) W)
        ((pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
          (inc.app (op ⦋0⦌) z0)).2 := by
      have hinc_fst : ((pullback.fst (pStarProdMarkedProj W p Q) (endpointVertex B b)).app (op ⦋0⦌) z0).val =
          (pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) (inc.app (op ⦋0⦌) z0) := by
        have h := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
          (pullback.lift_fst
            (pullback.fst (pStarProdMarkedProj W p Q) (endpointVertex B b) ≫ (pStarProdMarked W p Q).ι)
            (pullback.snd (pStarProdMarkedProj W p Q) (endpointVertex B b))
            (by rw [Category.assoc]; exact pullback.condition))) z0
        exact h.symm
      suffices ∀ y : (pStarProd p Q) _⦋0⦌,
          y = (pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
            (inc.app (op ⦋0⦌) z0) →
          InvertsMarkedEdges (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm y.1) p) W) y.2 →
          InvertsMarkedEdges
            (pullbackEdgeMarkingAlong
              (pullback.snd (SSet.yonedaEquiv.symm
                ((pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
                  (inc.app (op ⦋0⦌) z0)).1) p) W)
            ((pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
              (inc.app (op ⦋0⦌) z0)).2 from
        this _ (hz0_eq.trans hinc_fst) hz0_mem
      rintro _ rfl h; exact h
    intro e he
    have heq_z : endpointVertex B b = SSet.yonedaEquiv.symm
        ((pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
          (inc.app (op ⦋0⦌) z0)).1 := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
        (pullback.condition (f := pStarProdProj p Q) (g := endpointVertex B b)))
        (inc.app (op ⦋0⦌) z0)
      have hb : (endpointVertex B b).app (op ⦋0⦌)
          ((pullback.snd (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
            (inc.app (op ⦋0⦌) z0)) = b := by
        change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
        rw [hconst, op_id, B.map_id, types_id_apply]
      change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = _
      rw [hconst, op_id, B.map_id, types_id_apply]
      exact (hcond.trans hb).symm
    have he' : (pullbackEdgeMarkingAlong
        (pullback.snd (SSet.yonedaEquiv.symm
          ((pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌)
            (inc.app (op ⦋0⦌) z0)).1) p) W).marked
        ((eqToHom (congrArg (fun f ↦ pullback f p) heq_z)).app (op ⦋1⦌) e) := by
      change W.marked _
      have happ := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) (eqToHom_pullback_comp_snd heq_z)) e
      dsimp only [NatTrans.comp_app, types_comp_apply] at happ
      change W.marked _ at he
      rwa [happ]
    have h1 := hz0_mem' _ he'
    have hgen : ∀ (g : (Δ[0] : SSet.{u}) ⟶ B) (hg : endpointVertex B b = g)
        (e₀ : (pullback (endpointVertex B b) p) _⦋1⦌) (φ₀ : pullback g p ⟶ Q),
        EdgeIsEquivalence ((SSet.Edge.mk'
          ((eqToHom (congrArg (fun f ↦ pullback f p) hg)).app (op ⦋1⦌) e₀)).map φ₀) →
        EdgeIsEquivalence ((SSet.Edge.mk' e₀).map
          (eqToHom (congrArg (fun f ↦ pullback f p) hg) ≫ φ₀)) := by
      rintro _ rfl e₀ φ₀ h
      rw [eqToHom_refl, NatTrans.id_app, types_id_apply] at h
      rw [eqToHom_refl, Category.id_comp]
      exact h
    exact hgen _ heq_z e _ h1
  have hfrom_mem : SSet.Subcomplex.range
      ((relativeInternalHom Wb Q).ι ≫ (pStarProdFiberIso p Q b).inv ≫
        pullback.fst (pStarProdProj p Q) (endpointVertex B b)) ≤
      pStarProdMarked W p Q := by
    rintro U _ ⟨z, rfl⟩ i
    let z0 := (relativeInternalHom Wb Q : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ U.unop i).op z
    have hnat_z := (NatTrans.naturality_apply
      ((relativeInternalHom Wb Q).ι ≫ (pStarProdFiberIso p Q b).inv ≫
        pullback.fst (pStarProdProj p Q) (endpointVertex B b))
      (SimplexCategory.const ⦋0⦌ U.unop i).op z).symm
    suffices ∀ y : (pStarProd p Q) _⦋0⦌,
        y = ((relativeInternalHom Wb Q).ι ≫ (pStarProdFiberIso p Q b).inv ≫
          pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) z0 →
        InvertsMarkedEdges
          (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm y.1) p) W) y.2 from
      this _ hnat_z
    rintro _ rfl
    let v0 := ((pStarProdFiberIso p Q b).inv).app (op ⦋0⦌) z0.val
    have hv0_eq : (pStarProdFiberIso p Q b).hom.app (op ⦋0⦌) v0 = z0.val := by
      have h := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
        (pStarProdFiberIso p Q b).inv_hom_id) z0.val
      exact h
    have hz0_inv : InvertsMarkedEdges Wb
        (internalHomVertexMap (pullback (endpointVertex B b) p) Q z0.val) :=
      (mem_relativeInternalHom_zero_iff Wb Q z0.val).mp z0.property
    rw [← hv0_eq, pStarProdFiberIso_vertex_map p Q b v0] at hz0_inv
    intro e he
    let x0 := (pullback.fst (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) v0
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
    have heq_b : SSet.yonedaEquiv.symm x0.1 = endpointVertex B b := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hcond := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
        (pullback.condition (f := pStarProdProj p Q) (g := endpointVertex B b))) v0
      have hb : (endpointVertex B b).app (op ⦋0⦌)
          ((pullback.snd (pStarProdProj p Q) (endpointVertex B b)).app (op ⦋0⦌) v0) = b := by
        change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
        rw [hconst, op_id, B.map_id, types_id_apply]
      change x0.1 = B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b
      rw [hconst, op_id, B.map_id, types_id_apply]
      exact hcond.trans hb
    let e' := (eqToHom (congrArg (fun f ↦ pullback f p) heq_b)).app (op ⦋1⦌) e
    have he'_mem : Wb.marked e' := by
      change W.marked _
      have happ := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) (eqToHom_pullback_comp_snd heq_b)) e
      dsimp only [NatTrans.comp_app, types_comp_apply] at happ
      change W.marked _ at he
      dsimp only [e']; rwa [happ]
    have hinv := hz0_inv e' he'_mem
    have hgen : ∀ (g : (Δ[0] : SSet.{u}) ⟶ B)
        (hg : g = endpointVertex B b) (hg' : endpointVertex B b = g)
        (e₀ : (pullback g p) _⦋1⦌) (φ₀ : pullback g p ⟶ Q),
        EdgeIsEquivalence ((SSet.Edge.mk'
          ((eqToHom (congrArg (fun f ↦ pullback f p) hg)).app (op ⦋1⦌) e₀)).map
          (eqToHom (congrArg (fun f ↦ pullback f p) hg') ≫ φ₀)) →
        EdgeIsEquivalence ((SSet.Edge.mk' e₀).map φ₀) := by
      rintro _ rfl _ e₀ φ₀ h
      rw [eqToHom_refl, NatTrans.id_app, types_id_apply, Category.id_comp] at h
      exact h
    exact hgen _ heq_b heq_b.symm e _ hinv
  let toHom := SSet.Subcomplex.lift (inc ≫ (pStarProdFiberIso p Q b).hom) hto_mem
  let toInv : (relativeInternalHom Wb Q : SSet.{u}) ⟶
      pullback (pStarProdMarkedProj W p Q) (endpointVertex B b) :=
    pullback.lift
      (SSet.Subcomplex.lift
        ((relativeInternalHom Wb Q).ι ≫ (pStarProdFiberIso p Q b).inv ≫
          pullback.fst (pStarProdProj p Q) (endpointVertex B b))
        hfrom_mem)
      ((relativeInternalHom Wb Q).ι ≫ (pStarProdFiberIso p Q b).inv ≫
        pullback.snd (pStarProdProj p Q) (endpointVertex B b))
      (by
        simp only [pStarProdMarkedProj, Category.assoc, SSet.Subcomplex.lift_ι_assoc,
          pullback.condition])
  have htoInv_inc : toInv ≫ inc =
      (relativeInternalHom Wb Q).ι ≫ (pStarProdFiberIso p Q b).inv := by
    apply pullback.hom_ext
    · dsimp only [toInv, inc]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        SSet.Subcomplex.lift_ι, Category.assoc]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine
    { hom := toHom
      inv := toInv
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono inc).1
    rw [Category.assoc, htoInv_inc, ← Category.assoc]
    dsimp only [toHom]
    rw [SSet.Subcomplex.lift_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply (cancel_mono (relativeInternalHom Wb Q).ι).1
    dsimp only [toInv, toHom]
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc]
    rw [htoInv_inc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Fiberwise-to-total bicategorical equivalence for `pStarProdPrecomp φ hφ Q.obj` over a
quasicategory `B`, assuming inner-fibration projections and Cartesian-lift preservation. -/
theorem pStarProdPrecomp_isBicategoricalEquivalence_of_fiberwise_cartesian
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    {p₁ : E₁ ⟶ B.obj} {p₂ : E₂ ⟶ B.obj}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.QCat.{u})
    [SSet.InnerFibration (pStarProdProj p₁ Q.obj)]
    [SSet.InnerFibration (pStarProdProj p₂ Q.obj)]
    (hcart : ∀ (e : B.obj _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.obj.δ 0 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCartesianEdge (pStarProdProj p₁ Q.obj)
          ((pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
              (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
              (by rw [Category.assoc, hφ, pullback.condition])) Q.obj) :
          internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
            internalHomQCat (pullback (endpointVertex B.obj b) p₁) Q.obj inferInstance)) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
    have : SSet.Quasicategory (pStarProd p₁ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₁ Q.obj)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (pStarProdPrecomp φ hφ Q.obj) :
        (⟨pStarProd p₂ Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pStarProd p₁ Q.obj, inferInstance⟩) := by
  have : SSet.Quasicategory Q.obj := Q.property
  apply isBicategoricalEquivalence_of_fiberwise_cartesian
    (pStarProdProj p₂ Q.obj) (pStarProdProj p₁ Q.obj)
    (pStarProdPrecomp φ hφ Q.obj) (pStarProdPrecomp_proj φ hφ Q.obj) hcart
  intro b
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
  have : SSet.InnerFibration (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
    innerFibration_of_isPullback
      (IsPullback.of_hasPullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)).flip
  have : SSet.InnerFibration (pullback.snd (pStarProdProj p₁ Q.obj) (endpointVertex B.obj b)) :=
    innerFibration_of_isPullback
      (IsPullback.of_hasPullback (pStarProdProj p₁ Q.obj) (endpointVertex B.obj b)).flip
  have : SSet.Quasicategory (pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b)) :=
    SSet.quasicategory_of_innerFibration
      (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
  have : SSet.Quasicategory (pullback (pStarProdProj p₁ Q.obj) (endpointVertex B.obj b)) :=
    SSet.quasicategory_of_innerFibration
      (pullback.snd (pStarProdProj p₁ Q.obj) (endpointVertex B.obj b))
  let iso2 : (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
        SSet.QCat.{u}) ≅
      internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance :=
    qcatIsoOfSSetIso (pStarProdFiberIso p₂ Q.obj b)
  let iso1 : internalHomQCat (pullback (endpointVertex B.obj b) p₁) Q.obj inferInstance ≅
      ⟨pullback (pStarProdProj p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :=
    qcatIsoOfSSetIso (pStarProdFiberIso p₁ Q.obj b).symm
  have hsq :
      (ObjectProperty.homMk
        (pullback.lift
          (pullback.fst (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b) ≫
            pStarProdPrecomp φ hφ Q.obj)
          (pullback.snd (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b))
          (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition])) :
        (⟨pullback (pStarProdProj p₂ Q.obj) (endpointVertex B.obj b), inferInstance⟩ :
            SSet.QCat.{u}) ⟶
          ⟨pullback (pStarProdProj p₁ Q.obj) (endpointVertex B.obj b), inferInstance⟩) =
      iso2.hom ≫
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
              (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
              (by rw [Category.assoc, hφ, pullback.condition])) Q.obj) :
          internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
            internalHomQCat (pullback (endpointVertex B.obj b) p₁) Q.obj inferInstance) ≫
        iso1.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change pullback.lift _ _ _ =
      (pStarProdFiberIso p₂ Q.obj b).hom ≫
        internalHomPrecomp _ Q.obj ≫ (pStarProdFiberIso p₁ Q.obj b).inv
    rw [← Category.assoc (pStarProdFiberIso p₂ Q.obj b).hom, Iso.eq_comp_inv]
    exact pStarProdFiberIso_natural φ hφ Q.obj b
  dsimp only
  rw [hsq]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso iso2)
    (IsBicategoricalEquivalence.comp (hfib b) (isBicategoricalEquivalence_of_iso iso1))

/-- Lift of `pStarProdPrecomp φ hφ Q` into the marked subcomplex `pStarProdMarked W p₁ Q` when
every fiber map `E₁,b ⟶ E₂,b` inverts the pulled-back marking `W_b`. -/
def pStarProdPrecompToMarked
    {E₁ E₂ B : SSet.{u}} (W : EdgeMarking E₁)
    {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) [SSet.Quasicategory Q]
    (hW : ∀ (b : B _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]))) :
    pStarProd p₂ Q ⟶ (pStarProdMarked W p₁ Q : SSet.{u}) :=
  SSet.Subcomplex.lift (pStarProdPrecomp φ hφ Q) (by
    rintro U _ ⟨x, rfl⟩ i
    let x0 := (pStarProd p₂ Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op x
    have hnat_x : (pStarProd p₁ Q).map (SimplexCategory.const ⦋0⦌ U.unop i).op
        ((pStarProdPrecomp φ hφ Q).app U x) =
        (pStarProdPrecomp φ hφ Q).app (op ⦋0⦌) x0 :=
      (NatTrans.naturality_apply (pStarProdPrecomp φ hφ Q)
        (SimplexCategory.const ⦋0⦌ U.unop i).op x).symm
    suffices ∀ y : (pStarProd p₁ Q) _⦋0⦌, y = (pStarProdPrecomp φ hφ Q).app (op ⦋0⦌) x0 →
        InvertsMarkedEdges
          (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm y.1) p₁) W) y.2 from
      this _ hnat_x
    rintro _ rfl
    let b : B _⦋0⦌ := x0.1
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
    have heq_b : SSet.yonedaEquiv.symm b = endpointVertex B b := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change b = B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b
      rw [hconst, op_id, B.map_id, types_id_apply]
    let v2 : (pullback (pStarProdProj p₂ Q) (endpointVertex B b)) _⦋0⦌ :=
      SSet.yonedaEquiv
        (pullback.lift (SSet.yonedaEquiv.symm x0) (𝟙 (Δ[0] : SSet.{u})) (by
          rw [Category.id_comp, ← heq_b]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl))
    let Fb := pullback.lift
      (pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b) ≫ pStarProdPrecomp φ hφ Q)
      (pullback.snd (pStarProdProj p₂ Q) (endpointVertex B b))
      (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition])
    have hnat := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (pStarProdFiberIso_natural φ hφ Q b)) v2
    have hv2_fst : (pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b)).app (op ⦋0⦌) v2 = x0 := by
      dsimp only [v2]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have hFb_fst : (pullback.fst (pStarProdProj p₁ Q) (endpointVertex B b)).app (op ⦋0⦌)
        (Fb.app (op ⦋0⦌) v2) = (pStarProdPrecomp φ hφ Q).app (op ⦋0⦌) x0 := by
      have h := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
        (pullback.lift_fst
          (pullback.fst (pStarProdProj p₂ Q) (endpointVertex B b) ≫ pStarProdPrecomp φ hφ Q)
          (pullback.snd (pStarProdProj p₂ Q) (endpointVertex B b))
          (by rw [Category.assoc, pStarProdPrecomp_proj, pullback.condition]))) v2
      simpa only [Fb, NatTrans.comp_app, types_comp_apply, hv2_fst] using h
    have hmap := pStarProdFiberIso_vertex_map p₁ Q b (Fb.app (op ⦋0⦌) v2)
    dsimp only [NatTrans.comp_app, types_comp_apply] at hnat
    rw [hnat, internalHomVertexMap_precomp] at hmap
    have hinv_b : InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]) ≫
          internalHomVertexMap (pullback (endpointVertex B b) p₂) Q
            ((pStarProdFiberIso p₂ Q b).hom.app (op ⦋0⦌) v2)) := by
      intro e he
      rw [← edge_map_comp_local]
      exact EdgeIsEquivalence.map (hW b e he) _
    rw [hmap] at hinv_b
    intro e he
    have hproj1 : ((pStarProdPrecomp φ hφ Q).app (op ⦋0⦌) x0).1 = b := by
      have h := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌)) (pStarProdPrecomp_proj φ hφ Q)) x0
      exact h
    have heq_b' : SSet.yonedaEquiv.symm ((pStarProdPrecomp φ hφ Q).app (op ⦋0⦌) x0).1 =
        endpointVertex B b := by rw [hproj1, heq_b]
    let e' := (eqToHom (congrArg (fun f ↦ pullback f p₁) heq_b')).app (op ⦋1⦌) e
    have he'_mem : (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) W).marked e' := by
      change W.marked _
      have happ := congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) (eqToHom_pullback_comp_snd heq_b')) e
      dsimp only [NatTrans.comp_app, types_comp_apply] at happ
      change W.marked _ at he
      dsimp only [e']; rwa [happ]
    have h1 := hinv_b e' he'_mem
    have hcast : ∀ (y : (pStarProd p₁ Q) _⦋0⦌)
        (hy : y = (pStarProdPrecomp φ hφ Q).app (op ⦋0⦌) x0)
        (h_eq : endpointVertex B b = SSet.yonedaEquiv.symm y.1),
        EdgeIsEquivalence ((SSet.Edge.mk' e').map
          (eqToHom (congrArg (fun f ↦ pullback f p₁) h_eq) ≫ y.2)) →
        EdgeIsEquivalence ((SSet.Edge.mk' e).map ((pStarProdPrecomp φ hφ Q).app (op ⦋0⦌) x0).2) := by
      rintro _ rfl h_eq h1'
      have hgen : ∀ (g : (Δ[0] : SSet.{u}) ⟶ B)
          (hg : g = endpointVertex B b) (hg' : endpointVertex B b = g)
          (e₀ : (pullback g p₁) _⦋1⦌) (φ₀ : pullback g p₁ ⟶ Q),
          EdgeIsEquivalence ((SSet.Edge.mk'
            ((eqToHom (congrArg (fun f ↦ pullback f p₁) hg)).app (op ⦋1⦌) e₀)).map
            (eqToHom (congrArg (fun f ↦ pullback f p₁) hg') ≫ φ₀)) →
          EdgeIsEquivalence ((SSet.Edge.mk' e₀).map φ₀) := by
        rintro _ rfl _ e₀ φ₀ h
        rw [eqToHom_refl, NatTrans.id_app, types_id_apply, Category.id_comp] at h
        exact h
      exact hgen _ heq_b' h_eq e _ h1'
    exact hcast _ hFb_fst (by rw [hFb_fst]; exact heq_b'.symm) h1)

lemma pStarProdPrecompToMarked_proj
    {E₁ E₂ B : SSet.{u}} (W : EdgeMarking E₁)
    {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) [SSet.Quasicategory Q]
    (hW : ∀ (b : B _⦋0⦌),
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) W)
        (pullback.lift (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]))) :
    pStarProdPrecompToMarked W φ hφ Q hW ≫ pStarProdMarkedProj W p₁ Q =
      pStarProdProj p₂ Q := by
  dsimp only [pStarProdPrecompToMarked, pStarProdMarkedProj]
  rw [← Category.assoc, SSet.Subcomplex.lift_ι, pStarProdPrecomp_proj]

/-- Fiberwise-to-total bicategorical equivalence for `pStarProdPrecompToMarked W φ hφ Q.obj` over a
quasicategory `B`. -/
theorem pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_cartesian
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
    (hcart : ∀ (e : B.obj _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.obj.δ 0 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCartesianEdge (pStarProdProj p₁ Q.obj)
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
  apply isBicategoricalEquivalence_of_fiberwise_cartesian
    (pStarProdProj p₂ Q.obj) (pStarProdMarkedProj W p₁ Q.obj)
    (pStarProdPrecompToMarked W φ hφ Q.obj hW)
    (pStarProdPrecompToMarked_proj W φ hφ Q.obj hW)
  · intro e y hy
    obtain ⟨u, hpu, huy, hu2, hu1⟩ := hcart e y hy
    refine ⟨u, hpu, huy, hu2, ?_⟩
    apply IsCartesianEdge.of_fullSubcomplex (pStarProdMarked_isFullSubcomplex W p₁ Q.obj)
    have hι : (pStarProdMarked W p₁ Q.obj).ι.app (op ⦋1⦌)
        ((pStarProdPrecompToMarked W φ hφ Q.obj hW).app (op ⦋1⦌) u) =
        (pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u := by
      have hlift : pStarProdPrecompToMarked W φ hφ Q.obj hW ≫ (pStarProdMarked W p₁ Q.obj).ι =
          pStarProdPrecomp φ hφ Q.obj := SSet.Subcomplex.lift_ι _ _
      exact congrFun (congrArg (fun t ↦ t.app (op ⦋1⦌)) hlift) u
    rw [hι]
    exact hu1
  · intro b
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex0_local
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
      rw [← Category.assoc (pStarProdFiberIso p₂ Q.obj b).hom]
      rw [Iso.eq_comp_inv]
      apply (cancel_mono (relativeInternalHom Wb Q.obj).ι).1
      rw [Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι, Category.assoc _ _ (relativeInternalHom Wb Q.obj).ι]
      dsimp only [pStarProdMarkedFiberIso, internalHomPrecompToRelative]
      rw [SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc]
      have hcomm_pb :
          pullback.lift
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
      rw [hcomm_pb]
      exact pStarProdFiberIso_natural φ hφ Q.obj b
    dsimp only
    rw [hsq]
    exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso iso2)
      (IsBicategoricalEquivalence.comp (hfib b) (isBicategoricalEquivalence_of_iso iso1))

/-- Unconditional `LeftFibration` specialization of
`pStarProdPrecomp_isBicategoricalEquivalence_of_fiberwise_cartesian` (using
`pStarProdProj_innerFibration` to supply the inner-fibration instances automatically). -/
theorem pStarProdPrecomp_isBicategoricalEquivalence_of_leftFibration_fiberwise
    {E₁ E₂ : SSet.{u}} {B : SSet.QCat.{u}}
    {p₁ : E₁ ⟶ B.obj} {p₂ : E₂ ⟶ B.obj}
    [LeftFibration p₁] [LeftFibration p₂]
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.QCat.{u})
    (hcart : ∀ (e : B.obj _⦋1⦌) (y : (pStarProd p₂ Q.obj) _⦋0⦌),
      (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.obj.δ 0 e →
      ∃ u : (pStarProd p₂ Q.obj) _⦋1⦌,
        (pStarProdProj p₂ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd p₂ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj p₂ Q.obj) u ∧
        IsCartesianEdge (pStarProdProj p₁ Q.obj)
          ((pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u))
    (hfib : ∀ (b : B.obj _⦋0⦌),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
              (pullback.snd (endpointVertex B.obj b) p₁ ≫ φ)
              (by rw [Category.assoc, hφ, pullback.condition])) Q.obj) :
          internalHomQCat (pullback (endpointVertex B.obj b) p₂) Q.obj inferInstance ⟶
            internalHomQCat (pullback (endpointVertex B.obj b) p₁) Q.obj inferInstance)) :
    have : SSet.Quasicategory B.obj := B.property
    have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := pStarProdProj_innerFibration p₂ Q
    have : SSet.InnerFibration (pStarProdProj p₁ Q.obj) := pStarProdProj_innerFibration p₁ Q
    have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
    have : SSet.Quasicategory (pStarProd p₁ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₁ Q.obj)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (pStarProdPrecomp φ hφ Q.obj) :
        (⟨pStarProd p₂ Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pStarProd p₁ Q.obj, inferInstance⟩) := by
  have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := pStarProdProj_innerFibration p₂ Q
  have : SSet.InnerFibration (pStarProdProj p₁ Q.obj) := pStarProdProj_innerFibration p₁ Q
  exact pStarProdPrecomp_isBicategoricalEquivalence_of_fiberwise_cartesian φ hφ Q hcart hfib

end LeanLCAExactChallenge.Infinity.FiberwisePStarProd
