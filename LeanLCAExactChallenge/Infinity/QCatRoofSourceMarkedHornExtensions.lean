/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.QCatRoofCoCartesianLifts
import LeanLCAExactChallenge.Infinity.QCatArrowHornExtensions

/-! # Source-Side Marked Outer-Horn Extensions (`hext₁`) for Roof Fibrations

This module proves the source-side marked outer-horn extension hypotheses (`hext₁`) for
`QCatRoofCoCartesianLifts.underSliceLeftRoofPullback_hcart_of_rightHorn_ext` and
`QCatRoofCoCartesianLifts.overSliceRightRoofPullback_hcoCart_of_leftHorn_ext`:

1. **Section 1**: General coCartesian homotopy lifting over `Δ[m]` relative to an
   epimorphism-reflecting subcomplex `S ⊆ E` (`exists_coCartesian_homotopy_lift_rel`),
   constructed by skeletal shuffle induction (`prismLift_of_coCartesian`).
2. **Section 2**: General marked outer-horn extensions over `Δ[n + 2]`:
   - `coCartesianFibration_rightHorn_ext_of_lastEdge_equiv` for any coCartesian fibration
     `q : E ⟶ Δ[n + 2]` and any map `fHat : pullback Λ[n + 2, n + 2].ι q ⟶ Q.obj` sending
     `q`-coCartesian edges over `(n + 1 → n + 2)` to equivalences in `Q.obj`.
   - `cartesianFibration_leftHorn_ext_of_firstEdge_equiv` (exact dual via `SSet.opFunctor`,
     `SSet.stdSimplex.opIso`, and `hornOpIso`).
3. **Section 3**: Pullback stability of coCartesian/Cartesian lifts and general `hext₁` discharge
   for any comparison map `φ : E₁ ⟶ E₂` over `B` from a coCartesian (resp. Cartesian) fibration
   `p₁` to a `LeftFibration` (resp. `RightFibration`) `p₂`.
4. **Section 4**: Concrete instantiations for `underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x`
   and `overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x`, plus convenience wrappers
   plugging `hext₁` into `underSliceLeftRoofPullback_hcart_of_rightHorn_ext` and
   `overSliceRightRoofPullback_hcoCart_of_leftHorn_ext`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial MonoidalCategory

namespace LeanLCAExactChallenge.Infinity.RoofSourceMarkedHornExtensions

open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.MarkedHornExtensions
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.ArrowHornExtensions

universe u

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

/-! ## Section 1: CoCartesian Homotopy Lifting Relative to a Constant Subcomplex -/

section CoCartesianHomotopyLift

private lemma sset_map_comp_apply {X : SSet.{u}} {A B C : SimplexCategory}
    (f : A ⟶ B) (g : B ⟶ C) (x : X.obj (op C)) :
    X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]

private lemma stdSimplex_quasicategory (d : ℕ) : SSet.Quasicategory (Δ[d] : SSet.{u}) := by
  let e := (SSet.stdSimplex.isoNerve.{u} d).symm
  refine ⟨fun n i σ₀ h₀ hₙ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ e.inv)
  exact ⟨τ ≫ e.hom, by rw [← Category.assoc, ← hτ, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

private lemma yonedaEquiv_symm_app {X : SSet.{u}} {d : ℕ} (y : X _⦋d⦌)
    {U : SimplexCategoryᵒᵖ} (s : (Δ[d] : SSet.{u}).obj U) :
    (SSet.yonedaEquiv.symm y).app U s = X.map (SSet.stdSimplex.objEquiv s).op y := rfl

private lemma simplex_epi_factor {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) :
    ∃ (c : ℕ) (_ : c ≤ b) (e : ⦋a⦌ ⟶ ⦋c⦌) (_ : Epi e) (m : ⦋c⦌ ⟶ ⦋b⦌),
      f = e ≫ m ∧ (¬ Epi f → c < b) := by
  classical
  let S : Finset (Fin (b + 1)) := Finset.univ.image f.toOrderHom
  have hSne : S.Nonempty := ⟨f.toOrderHom 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  let c : ℕ := S.card - 1
  have hc : S.card = c + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hSne)).symm
  have hc_le : c ≤ b := by
    have hle : S.card ≤ b + 1 := by
      simpa using (Finset.card_le_univ S)
    omega
  let emb : Fin (c + 1) ↪o Fin (b + 1) := S.orderEmbOfFin hc
  have hemb_mem : ∀ i, emb i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hc i
  have hex : ∀ t : Fin (a + 1), ∃ i : Fin (c + 1), emb i = f.toOrderHom t := fun t ↦ by
    have ht : f.toOrderHom t ∈ S := Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩
    have hr : f.toOrderHom t ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin S hc]; exact ht
    exact hr
  let eFun : Fin (a + 1) → Fin (c + 1) := fun t ↦ (hex t).choose
  have heFun_spec : ∀ t, emb (eFun t) = f.toOrderHom t := fun t ↦ (hex t).choose_spec
  have heFun_mono : Monotone eFun := fun t₁ t₂ ht ↦
    emb.le_iff_le.1 (by rw [heFun_spec t₁, heFun_spec t₂]; exact f.toOrderHom.monotone ht)
  let e : ⦋a⦌ ⟶ ⦋c⦌ := SimplexCategory.Hom.mk ⟨eFun, heFun_mono⟩
  have he_surj : Function.Surjective e.toOrderHom := fun i ↦ by
    rcases Finset.mem_image.1 (hemb_mem i) with ⟨t, _, ht⟩
    exact ⟨t, emb.injective (by change emb (eFun t) = emb i; rw [heFun_spec t, ht])⟩
  have he_epi : Epi e := SimplexCategory.epi_iff_surjective.2 he_surj
  let m : ⦋c⦌ ⟶ ⦋b⦌ := SimplexCategory.Hom.mk emb.toOrderHom
  refine ⟨c, hc_le, e, he_epi, m, ?_, ?_⟩
  · ext t; exact congrArg Fin.val (heFun_spec t).symm
  · intro hne
    rw [SimplexCategory.epi_iff_surjective] at hne
    unfold Function.Surjective at hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hjS : j ∉ S := by
      intro hm; rcases Finset.mem_image.1 hm with ⟨t, _, ht⟩; exact hj t ht
    have hsub : S ⊆ Finset.univ.erase j := fun x hx ↦
      Finset.mem_erase.2 ⟨fun h ↦ hjS (h ▸ hx), Finset.mem_univ _⟩
    have hcard : S.card ≤ b := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h1
      dsimp only [SimplexCategory.len_mk] at h1
      omega
    omega

private lemma isPushout_subcomplex_of_monic_cover
    {X Y : SSet.{u}} {A B : SSet.Subcomplex X} (hle : A ≤ B)
    (K : SSet.Subcomplex Y) (tMap : Y ⟶ X)
    (htMap_inj : ∀ {U : SimplexCategoryᵒᵖ} {y₁ y₂ : Y.obj U},
      tMap.app U y₁ = tMap.app U y₂ → y₁ = y₂)
    (htMap_mem_B : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U), tMap.app U y ∈ B.obj U)
    (htMap_mem_A_iff : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U),
      tMap.app U y ∈ A.obj U ↔ y ∈ K.obj U)
    (hsurj : ∀ {U : SimplexCategoryᵒᵖ} (x : B.obj U),
      x.1 ∉ A.obj U → ∃ y : Y.obj U, tMap.app U y = x.1) :
    IsPushout
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 } : (K : SSet.{u}) ⟶ (A : SSet.{u}))
      K.ι
      (SSet.Subcomplex.homOfLE hle)
      ({ app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
         naturality := fun U V φ ↦ by
           apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
           exact ConcreteCategory.congr_hom (tMap.naturality φ) y } : Y ⟶ (B : SSet.{u})) := by
  classical
  let f_top : (K : SSet.{u}) ⟶ (A : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y.1, (htMap_mem_A_iff y.1).2 y.2⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y.1 }
  let f_bot : Y ⟶ (B : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun y ↦ ⟨tMap.app U y, htMap_mem_B y⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext
        exact ConcreteCategory.congr_hom (tMap.naturality φ) y }
  have hsq : f_top ≫ SSet.Subcomplex.homOfLE hle = K.ι ≫ f_bot := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y; rfl
  refine IsPushout.of_isColimit
    (Limits.PushoutCocone.isColimitAux'
      (Limits.PushoutCocone.mk (SSet.Subcomplex.homOfLE hle) f_bot hsq) fun sc ↦ ?_)
  let desc : (B : SSet.{u}) ⟶ sc.pt :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        if hx : x.1 ∈ A.obj U then
          sc.inl.app U ⟨x.1, hx⟩
        else
          sc.inr.app U (Classical.choose (hsurj x hx))
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        change (if hx' : X.map φ x.1 ∈ A.obj V then sc.inl.app V ⟨X.map φ x.1, hx'⟩
          else sc.inr.app V (Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx'))) =
          sc.pt.map φ (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
            else sc.inr.app U (Classical.choose (hsurj x hx)))
        by_cases hx : x.1 ∈ A.obj U
        · have hx' : X.map φ x.1 ∈ A.obj V := A.map φ hx
          simp only [hx, hx', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (sc.inl.naturality φ) ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          let y := Classical.choose (hsurj x hx)
          have hy : tMap.app U y = x.1 := Classical.choose_spec (hsurj x hx)
          have hy_map : tMap.app V (Y.map φ y) = X.map φ x.1 := by
            rw [← hy]; exact ConcreteCategory.congr_hom (tMap.naturality φ) y
          by_cases hx' : X.map φ x.1 ∈ A.obj V
          · simp only [hx', ↓reduceDIte]
            have hK : Y.map φ y ∈ K.obj V := (htMap_mem_A_iff _).1 (hy_map.symm ▸ hx')
            have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition V)
              ⟨Y.map φ y, hK⟩
            have hleft : sc.inl.app V ⟨X.map φ x.1, hx'⟩ =
                sc.inl.app V ⟨tMap.app V (Y.map φ y), (htMap_mem_A_iff _).2 hK⟩ :=
              congrArg (sc.inl.app V) (Subtype.ext hy_map.symm)
            rw [hleft]
            exact hcond.trans (ConcreteCategory.congr_hom (sc.inr.naturality φ) y)
          · simp only [hx', ↓reduceDIte]
            have hy' : Classical.choose (hsurj ((B : SSet.{u}).map φ x) hx') = Y.map φ y :=
              htMap_inj ((Classical.choose_spec (hsurj ((B : SSet.{u}).map φ x) hx')).trans
                hy_map.symm)
            rw [hy']
            exact ConcreteCategory.congr_hom (sc.inr.naturality φ) y }
  refine ⟨desc, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
      else sc.inr.app U (Classical.choose (hsurj ⟨x.1, hle U x.2⟩ hx))) = sc.inl.app U x
    simp [x.2]
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    change (if hx : tMap.app U y ∈ A.obj U then sc.inl.app U ⟨tMap.app U y, hx⟩
      else sc.inr.app U (Classical.choose (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx))) =
      sc.inr.app U y
    by_cases hx : tMap.app U y ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      have hK : y ∈ K.obj U := (htMap_mem_A_iff y).1 hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sc.condition U) ⟨y, hK⟩
    · simp only [hx, ↓reduceDIte]
      have hy : Classical.choose (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx) = y :=
        htMap_inj (Classical.choose_spec (hsurj ⟨tMap.app U y, htMap_mem_B y⟩ hx))
      rw [hy]
  · intro m hm_l hm_r
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change m.app U x = if hx : x.1 ∈ A.obj U then sc.inl.app U ⟨x.1, hx⟩
      else sc.inr.app U (Classical.choose (hsurj x hx))
    by_cases hx : x.1 ∈ A.obj U
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm_l U) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      have hy : tMap.app U (Classical.choose (hsurj x hx)) = x.1 :=
        Classical.choose_spec (hsurj x hx)
      have hx_eq : x = f_bot.app U (Classical.choose (hsurj x hx)) := Subtype.ext hy.symm
      exact (congrArg (m.app U) hx_eq).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hm_r U) (Classical.choose (hsurj x hx)))

private lemma isCoCartesianEdge_degenerate_over_stdSimplex
    {m : ℕ} {E' : SSet.{u}} (q : E' ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (x : E' _⦋0⦌) :
    IsCoCartesianEdge q (E'.σ (0 : Fin 1) x) := by
  have : SSet.Quasicategory (Δ[m] : SSet.{u}) := stdSimplex_quasicategory m
  have : SSet.Quasicategory E' := SSet.quasicategory_of_innerFibration q
  rw [isCoCartesianEdge_iff_leftHorn]
  intro n f g hcomm hedge
  have heq : EdgeIsEquivalence (SSet.Edge.mk' (specialLeftHornEdge f)) := by
    have h1 : E'.δ 1 (specialLeftHornEdge f) = x := by
      rw [hedge]; exact (SSet.Edge.id x).src_eq
    have h0 : E'.δ 0 (specialLeftHornEdge f) = x := by
      rw [hedge]; exact (SSet.Edge.id x).tgt_eq
    have hcast : SSet.Edge.castEndpoints h1 h0 (SSet.Edge.id x) =
        SSet.Edge.mk' (specialLeftHornEdge f) := by
      have hcast_edge : ∀ {a b a' b' : E' _⦋0⦌} (ha : a' = a) (hb : b' = b) (e : SSet.Edge a b),
          (SSet.Edge.castEndpoints ha hb e).edge = e.edge := by
        rintro _ _ _ _ rfl rfl _; rfl
      ext; rw [hcast_edge]; exact hedge.symm
    rw [← hcast]
    exact (edgeIsEquivalence_id x).castEndpoints h1 h0
  obtain ⟨l, hl⟩ := hasAllSpecialLeftHornFillers_direct E' n f heq
  refine ⟨l, hl, ?_⟩
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro t
  let vt : (Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t)
  have hvt : vt ∈ (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).obj (op ⦋0⦌) := by
    rw [SSet.horn_obj_zero]; trivial
  have hcomm_t := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) ⟨vt, hvt⟩
  have hl_t := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) ⟨vt, hvt⟩
  have h1 : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (l ≫ q))).toOrderHom t =
      (SSet.stdSimplex.objEquiv ((l ≫ q).app (op ⦋0⦌) vt)).toOrderHom 0 := by
    have hnat : (l ≫ q).app (op ⦋0⦌) vt =
        (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          ((l ≫ q).app (op ⦋n + 2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) := by
      have hvt_eq : vt = (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
        apply SSet.stdSimplex.ext; intro s; rfl
      rw [hvt_eq]
      exact ConcreteCategory.congr_hom ((l ≫ q).naturality _) _
    rw [hnat]; rfl
  have h2 : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom t =
      (SSet.stdSimplex.objEquiv (g.app (op ⦋0⦌) vt)).toOrderHom 0 := by
    have hnat : g.app (op ⦋0⦌) vt =
        (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          (g.app (op ⦋n + 2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) := by
      have hvt_eq : vt = (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
        apply SSet.stdSimplex.ext; intro s; rfl
      rw [hvt_eq]
      exact ConcreteCategory.congr_hom (g.naturality _) _
    rw [hnat]; rfl
  have hval : (l ≫ q).app (op ⦋0⦌) vt = g.app (op ⦋0⦌) vt := by
    change q.app (op ⦋0⦌) (l.app (op ⦋0⦌) vt) = g.app (op ⦋0⦌) vt
    have hl_t' : l.app (op ⦋0⦌) vt = f.app (op ⦋0⦌) ⟨vt, hvt⟩ := hl_t
    rw [hl_t']
    exact hcomm_t
  change (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (l ≫ q))).toOrderHom t =
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom t
  rw [h1, h2, hval]

private def prismShuffleFst (d : ℕ) (j : Fin (d + 1)) (x : Fin (d + 2)) : Fin (d + 1) :=
  if _ : x.val ≤ j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private def prismShuffleSnd (d : ℕ) (j : Fin (d + 1)) (x : Fin (d + 2)) : Fin 2 :=
  if x.val ≤ j.val then 0 else 1

private def prismShuffle (d : ℕ) (j : Fin (d + 1)) :
    (Δ[d + 1] : SSet.{u}) ⟶ (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let α : ⦋d + 1⦌ ⟶ ⦋d⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShuffleFst d j t,
        fun a b hab ↦ by
          dsimp only [prismShuffleFst]
          split_ifs with ha hb hb <;> simp only [Fin.le_def] at hab ⊢ <;> omega⟩
  let β : ⦋d + 1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun t ↦ prismShuffleSnd d j t,
        fun a b hab ↦ by
          dsimp only [prismShuffleSnd]
          split_ifs with ha hb hb
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso; exact ha (le_trans (Fin.le_def.1 hab) hb)
          · exact le_rfl⟩
  { app := fun U ↦ TypeCat.ofHom fun s ↦
      ((SSet.stdSimplex.map α).app U s, (SSet.stdSimplex.map β).app U s)
    naturality := fun _ _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro _; exact Prod.ext rfl rfl }

private def prismBaseSub (d : ℕ) :
    SSet.Subcomplex ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      p.1 ∈ (SSet.boundary.{u} d).obj U }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | hb
    · left; intro t; exact h0 (φ.unop.toOrderHom t)
    · right; exact (SSet.boundary.{u} d).map φ hb

private def prismFilt (d r : ℕ) :
    SSet.Subcomplex ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U |
      p ∈ (prismBaseSub.{u} d).obj U ∨
      ∃ (j : Fin (d + 1)), d + 1 ≤ j.val + r ∧
        ∃ s : (Δ[d + 1] : SSet.{u}).obj U, (prismShuffle.{u} d j).app U s = p }
  map {_U _V} φ _p hp := by
    rcases hp with hb | ⟨j, hj, s, rfl⟩
    · exact Or.inl ((prismBaseSub.{u} d).map φ hb)
    · refine Or.inr ⟨j, hj, (Δ[d + 1] : SSet.{u}).map φ s, ?_⟩
      exact ConcreteCategory.congr_hom ((prismShuffle.{u} d j).naturality φ) s

set_option maxHeartbeats 600000 in
private lemma prismLift_of_coCartesian
    {d : ℕ} (hd : 1 ≤ d) {E' B : SSet.{u}} (q : E' ⟶ B) [SSet.InnerFibration q]
    (u : (prismBaseSub.{u} d : SSet.{u}) ⟶ E')
    (v : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hcomm : u ≫ q = (prismBaseSub.{u} d).ι ≫ v)
    (hco : IsCoCartesianEdge q
      (u.app (op ⦋1⦌)
        ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0),
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
          Or.inr (by
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨⟨1, by omega⟩, ?_⟩
            rintro ⟨t, ht⟩
            have : (0 : ℕ) = 1 := congrArg Fin.val ht
            omega)⟩)) :
    ∃ l : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E',
      (prismBaseSub.{u} d).ι ≫ l = u ∧ l ≫ q = v := by
  classical
  have hshuf_inj : ∀ (j : Fin (d + 1)) {U : SimplexCategoryᵒᵖ}
      {s₁ s₂ : (Δ[d + 1] : SSet.{u}).obj U},
      (prismShuffle.{u} d j).app U s₁ = (prismShuffle.{u} d j).app U s₂ → s₁ = s₂ := by
    intro j U s₁ s₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply SSet.stdSimplex.ext; intro t
    have hf1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h1
    have hf2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x).toOrderHom t) h2
    change prismShuffleFst d j ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
      prismShuffleFst d j ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf1
    change prismShuffleSnd d j ((SSet.stdSimplex.objEquiv s₁).toOrderHom t) =
      prismShuffleSnd d j ((SSet.stdSimplex.objEquiv s₂).toOrderHom t) at hf2
    dsimp only [prismShuffleFst, prismShuffleSnd] at hf1 hf2
    change (SSet.stdSimplex.objEquiv s₁).toOrderHom t = (SSet.stdSimplex.objEquiv s₂).toOrderHom t
    apply Fin.ext
    split_ifs at hf1 hf2 with c1 c2 c2 <;> simp only [Fin.ext_iff] at hf1 hf2
    · exact hf1
    · exact absurd hf2 (by decide)
    · exact absurd hf2 (by decide)
    · omega
  have hfilt_zero : prismFilt.{u} d 0 = prismBaseSub.{u} d := by
    ext U p; constructor
    · rintro (hp | ⟨j, hj, _⟩)
      · exact hp
      · omega
    · exact Or.inl
  have hfilt_top : prismFilt.{u} d (d + 1) = ⊤ := by
    ext U p; constructor
    · intro _; trivial
    · intro _
      by_cases h0 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
      · exact Or.inl (Or.inl h0)
      · by_cases h1 : ∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 1
        · refine Or.inr ⟨0, by omega, ?_⟩
          let sFun : Fin (U.unop.len + 1) → Fin (d + 2) := fun t ↦
            ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1, by
              have hlt := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
              dsimp only [SimplexCategory.len_mk] at hlt; omega⟩
          let s : (Δ[d + 1] : SSet.{u}).obj U :=
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨sFun, fun a b hab ↦ by
              simp only [sFun, Fin.le_def]
              exact Nat.add_le_add_right ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab) 1⟩)
          refine ⟨s, Prod.ext ?_ ?_⟩
          · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
            change (prismShuffleFst d 0 (sFun t)).val =
              ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val
            dsimp only [prismShuffleFst, sFun]; simp
          · apply SSet.stdSimplex.ext; intro t
            change (if ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ 0 then (0 : Fin 2) else 1) =
              (SSet.stdSimplex.objEquiv p.2).toOrderHom t
            rw [h1 t]; simp
        · push Not at h0 h1
          let Z := Finset.univ.filter (fun t : Fin (U.unop.len + 1) ↦
            (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0)
          have hZne : Z.Nonempty := by
            obtain ⟨t, ht⟩ := h1
            refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
            match hv : (SSet.stdSimplex.objEquiv p.2).toOrderHom t with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => exact absurd hv ht
          let tMax := Z.max' hZne
          have htMax_mem : (SSet.stdSimplex.objEquiv p.2).toOrderHom tMax = 0 :=
            (Finset.mem_filter.1 (Z.max'_mem hZne)).2
          let j : Fin (d + 1) := (SSet.stdSimplex.objEquiv p.1).toOrderHom tMax
          let sFun : Fin (U.unop.len + 1) → Fin (d + 2) := fun t ↦
            if (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0 then
              ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val, by
                have hlt := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
                dsimp only [SimplexCategory.len_mk] at hlt; omega⟩
            else
              ⟨((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1, by
                have hlt := ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).isLt
                dsimp only [SimplexCategory.len_mk] at hlt; omega⟩
          have hsMono : Monotone sFun := fun a b hab ↦ by
            dsimp only [sFun]
            have hp1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
            have hp2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
            split_ifs with ha hb hb
            · exact Fin.mk_le_mk.2 hp1
            · exact Fin.mk_le_mk.2 (Nat.le_succ_of_le hp1)
            · exfalso; apply ha; apply Fin.ext
              have : ((SSet.stdSimplex.objEquiv p.2).toOrderHom a).val ≤
                  ((SSet.stdSimplex.objEquiv p.2).toOrderHom b).val := hp2
              rw [hb] at this; exact Nat.eq_zero_of_le_zero this
            · exact Fin.mk_le_mk.2 (Nat.add_le_add_right hp1 1)
          let s : (Δ[d + 1] : SSet.{u}).obj U :=
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨sFun, hsMono⟩)
          refine Or.inr ⟨j, by omega, s, Prod.ext ?_ ?_⟩
          · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
            change (if h : (sFun t).val ≤ j.val then
                (⟨(sFun t).val, _⟩ : Fin (d + 1))
              else ⟨(sFun t).val - 1, _⟩).val = ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val
            dsimp only [sFun]
            by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
            · have htle : t ≤ tMax := Z.le_max' t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
              have hjle : ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val ≤ j.val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone htle
              simp [ht, hjle]
            · have htgt : tMax < t := by
                by_contra hle; push Not at hle
                apply ht; apply Fin.ext
                have := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle
                rw [htMax_mem] at this; exact Nat.eq_zero_of_le_zero this
              have hjle : j.val ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (le_of_lt htgt)
              have hnot : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) := by omega
              simp [ht, hnot]
          · apply SSet.stdSimplex.ext; intro t
            change (if (sFun t).val ≤ j.val then (0 : Fin 2) else 1) =
              (SSet.stdSimplex.objEquiv p.2).toOrderHom t
            dsimp only [sFun]
            by_cases ht : (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0
            · have htle : t ≤ tMax := Z.le_max' t (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
              have hjle : ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val ≤ j.val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone htle
              simp [ht, hjle]
            · have htgt : tMax < t := by
                by_contra hle; push Not at hle
                apply ht; apply Fin.ext
                have := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hle
                rw [htMax_mem] at this; exact Nat.eq_zero_of_le_zero this
              have hjle : j.val ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val :=
                (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (le_of_lt htgt)
              have hnot : ¬ (((SSet.stdSimplex.objEquiv p.1).toOrderHom t).val + 1 ≤ j.val) := by omega
              simp only [ht, ↓reduceIte, hnot]
              have hlt := ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).isLt
              dsimp only [SimplexCategory.len_mk] at hlt
              apply Fin.ext
              have hne : ((SSet.stdSimplex.objEquiv p.2).toOrderHom t).val ≠ 0 :=
                fun h ↦ ht (Fin.ext h)
              omega
  have hstep : ∀ (r : ℕ), r ≤ d + 1 →
      ∃ L : (prismFilt.{u} d r : SSet.{u}) ⟶ E',
        SSet.Subcomplex.homOfLE (show prismBaseSub.{u} d ≤ prismFilt.{u} d r from
          fun _ _ hp ↦ Or.inl hp) ≫ L = u ∧
        L ≫ q = (prismFilt.{u} d r).ι ≫ v := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨SSet.Subcomplex.homOfLE (le_of_eq hfilt_zero) ≫ u, ?_, ?_⟩
      · rw [← Category.assoc]; exact Category.id_comp u
      · rw [Category.assoc, hcomm, ← Category.assoc]; rfl
    | succ r ih =>
      obtain ⟨Lr, hLr_u, hLr_v⟩ := ih (by omega)
      let j : Fin (d + 1) := ⟨d - r, by omega⟩
      let j' : Fin (d + 2) := ⟨j.val, by omega⟩
      have hle : prismFilt.{u} d r ≤ prismFilt.{u} d (r + 1) := fun _ _ hp ↦ by
        rcases hp with hb | ⟨i, hi, s, hs⟩
        · exact Or.inl hb
        · exact Or.inr ⟨i, by omega, s, hs⟩
      have hmem_next : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[d + 1] : SSet.{u}).obj U),
          (prismShuffle.{u} d j).app U s ∈ (prismFilt.{u} d (r + 1)).obj U := fun s ↦
        Or.inr ⟨j, by dsimp only [j]; omega, s, rfl⟩
      have hmem_prev_iff : ∀ {U : SimplexCategoryᵒᵖ} (s : (Δ[d + 1] : SSet.{u}).obj U),
          (prismShuffle.{u} d j).app U s ∈ (prismFilt.{u} d r).obj U ↔
            s ∈ (SSet.horn.{u} (d + 1) j').obj U := by
        intro U s
        rw [SSet.mem_horn_iff_notMem_range]
        constructor
        · intro hp
          rcases hp with (h0 | hb) | ⟨i, hi, s', hs'⟩
          · refine ⟨Fin.last (d + 1), by simp [j', j, Fin.ext_iff]; omega, ?_⟩
            rintro ⟨t, ht⟩
            have h0t := h0 t
            change prismShuffleSnd d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = 0 at h0t
            have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t = Fin.last (d + 1) := ht
            rw [ht'] at h0t
            dsimp only [prismShuffleSnd] at h0t
            have hnot : ¬ ((Fin.last (d + 1) : Fin (d + 2)).val ≤ j.val) := by
              simp only [Fin.val_last]; omega
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot)] at h0t
            exact absurd h0t (by decide)
          · rw [SSet.mem_boundary_iff_notMem_range] at hb
            obtain ⟨a, ha⟩ := hb
            by_cases haj : a.val < j.val
            · refine ⟨⟨a.val, by omega⟩, by simp [j', Fin.ext_iff]; omega, ?_⟩
              rintro ⟨t, ht⟩
              apply ha; refine ⟨t, ?_⟩
              change prismShuffleFst d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
              have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                  ⟨a.val, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
              rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst]; simp [le_of_lt haj]
            · by_cases haeq : a.val = j.val
              · refine ⟨⟨j.val + 1, by omega⟩, by simp [j', Fin.ext_iff], ?_⟩
                rintro ⟨t, ht⟩
                apply ha; refine ⟨t, ?_⟩
                change prismShuffleFst d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                    ⟨j.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst]; simp [haeq]
              · refine ⟨⟨a.val + 1, by omega⟩, by simp [j', Fin.ext_iff]; omega, ?_⟩
                rintro ⟨t, ht⟩
                apply ha; refine ⟨t, ?_⟩
                change prismShuffleFst d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = a
                have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                    ⟨a.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
                rw [ht']; apply Fin.ext; dsimp only [prismShuffleFst]
                have hnot : ¬ (a.val + 1 ≤ j.val) := by omega
                simp [hnot]
          · have hij : j.val < i.val := by dsimp only [j] at *; omega
            refine ⟨⟨j.val + 1, by omega⟩, by simp [j', Fin.ext_iff], ?_⟩
            rintro ⟨t, ht⟩
            have h1 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.1).toOrderHom t) hs'
            have h2 := congrArg (fun x ↦ (SSet.stdSimplex.objEquiv x.2).toOrderHom t) hs'
            change prismShuffleFst d i ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
              prismShuffleFst d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) at h1
            change prismShuffleSnd d i ((SSet.stdSimplex.objEquiv s').toOrderHom t) =
              prismShuffleSnd d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) at h2
            have ht' : (SSet.stdSimplex.objEquiv s).toOrderHom t =
                ⟨j.val + 1, by dsimp only [SimplexCategory.len_mk]; omega⟩ := ht
            rw [ht'] at h1 h2
            dsimp only [prismShuffleFst, prismShuffleSnd] at h1 h2
            have hnotj : ¬ (j.val + 1 ≤ j.val) := by omega
            simp only [hnotj, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel] at h1 h2
            split_ifs at h1 h2 with c
            · simp at h2
            · simp only [Fin.ext_iff] at h1; omega
        · rintro ⟨a, hane, hanot⟩
          by_cases haj : a.val < j.val
          · refine Or.inl (Or.inr ?_)
            rw [SSet.mem_boundary_iff_notMem_range]
            refine ⟨⟨a.val, by omega⟩, ?_⟩
            rintro ⟨t, ht⟩
            apply hanot; refine ⟨t, ?_⟩
            apply Fin.ext
            change (if h : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then
                (⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val, _⟩ : Fin (d + 1))
              else ⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val - 1, _⟩) = ⟨a.val, _⟩ at ht
            split_ifs at ht with c <;> simp only [Fin.ext_iff] at ht <;> omega
          · by_cases haeq : a.val = j.val + 1
            · by_cases hjd : j.val = d
              · refine Or.inl (Or.inl fun t ↦ ?_)
                change (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then (0 : Fin 2) else 1) = 0
                have hle_j : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val := by
                  have hlt := ((SSet.stdSimplex.objEquiv s).toOrderHom t).isLt
                  dsimp only [SimplexCategory.len_mk] at hlt
                  have hne : (SSet.stdSimplex.objEquiv s).toOrderHom t ≠ a := fun h ↦ hanot ⟨t, h⟩
                  have hne' : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ a.val :=
                    fun h ↦ hne (Fin.ext h)
                  omega
                simp [hle_j]
              · let i : Fin (d + 1) := ⟨j.val + 1, by omega⟩
                refine Or.inr ⟨i, by dsimp only [i, j]; omega, s, Prod.ext ?_ ?_⟩
                · apply SSet.stdSimplex.ext; intro t
                  have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ j.val + 1 := by
                    intro h; apply hanot
                    exact ⟨t, Fin.ext (by change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val; omega)⟩
                  apply Fin.ext
                  change (if h : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ i.val then
                      (⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val, _⟩ : Fin (d + 1))
                    else ⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val - 1, _⟩).val =
                    (if h : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then
                      (⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val, _⟩ : Fin (d + 1))
                    else ⟨((SSet.stdSimplex.objEquiv s).toOrderHom t).val - 1, _⟩).val
                  dsimp only [i]
                  split_ifs with c1 c2 c2 <;> omega
                · apply SSet.stdSimplex.ext; intro t
                  have hne : ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≠ j.val + 1 := by
                    intro h; apply hanot
                    exact ⟨t, Fin.ext (by change ((SSet.stdSimplex.objEquiv s).toOrderHom t).val = a.val; omega)⟩
                  change (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ i.val then (0 : Fin 2) else 1) =
                    (if ((SSet.stdSimplex.objEquiv s).toOrderHom t).val ≤ j.val then (0 : Fin 2) else 1)
                  dsimp only [i]
                  split_ifs with c1 c2 c2 <;> omega
            · have hagt : j.val + 1 < a.val := by
                have : a.val ≠ j.val := fun h ↦ hane (Fin.ext h)
                omega
              refine Or.inl (Or.inr ?_)
              rw [SSet.mem_boundary_iff_notMem_range]
              refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
              rintro ⟨t, ht⟩
              apply hanot; refine ⟨t, ?_⟩
              change (SSet.stdSimplex.objEquiv s).toOrderHom t = a
              change prismShuffleFst d j ((SSet.stdSimplex.objEquiv s).toOrderHom t) = ⟨a.val - 1, by omega⟩ at ht
              dsimp only [prismShuffleFst] at ht
              apply Fin.ext
              split_ifs at ht with c <;> simp only [Fin.ext_iff] at ht <;> omega
      have hsurj : ∀ {U : SimplexCategoryᵒᵖ} (p : (prismFilt.{u} d (r + 1)).obj U),
          p.1 ∉ (prismFilt.{u} d r).obj U →
            ∃ s : (Δ[d + 1] : SSet.{u}).obj U, (prismShuffle.{u} d j).app U s = p.1 := by
        intro U p hnot
        rcases p.2 with hb | ⟨i, hi, s, hs⟩
        · exact absurd (Or.inl hb) hnot
        · by_cases hij : i = j
          · exact ⟨s, hij ▸ hs⟩
          · exfalso; apply hnot
            have : d + 1 ≤ i.val + r := by
              have : i.val ≠ d - r := fun h ↦ hij (Fin.ext h)
              omega
            exact Or.inr ⟨i, this, s, hs⟩
      have hpo := isPushout_subcomplex_of_monic_cover hle (SSet.horn.{u} (d + 1) j')
        (prismShuffle.{u} d j) (hshuf_inj j) hmem_next hmem_prev_iff hsurj
      let fHorn : (Λ[d + 1, j'] : SSet.{u}) ⟶ E' :=
        ({ app := fun U ↦ TypeCat.ofHom fun s ↦
             ⟨(prismShuffle.{u} d j).app U s.1, (hmem_prev_iff s.1).2 s.2⟩
           naturality := fun U V φ ↦ by
             apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
             exact ConcreteCategory.congr_hom ((prismShuffle.{u} d j).naturality φ) s.1 } :
          (Λ[d + 1, j'] : SSet.{u}) ⟶ (prismFilt.{u} d r : SSet.{u})) ≫ Lr
      let gSimp : (Δ[d + 1] : SSet.{u}) ⟶ B := prismShuffle.{u} d j ≫ v
      have hcomm_horn : fHorn ≫ q = (SSet.horn.{u} (d + 1) j').ι ≫ gSimp := by
        dsimp only [fHorn, gSimp]
        rw [Category.assoc, hLr_v, ← Category.assoc]
        rfl
      have hex_fill : ∃ lS : (Δ[d + 1] : SSet.{u}) ⟶ E',
          (SSet.horn.{u} (d + 1) j').ι ≫ lS = fHorn ∧ lS ≫ q = gSimp := by
        by_cases hj0 : 0 < j.val
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have h0 : (0 : Fin (d' + 3)) < j' := by
            simp only [Fin.lt_def, Fin.val_zero, j']; omega
          have hn : j' < Fin.last (d' + 2) := by
            simp only [Fin.lt_def, Fin.val_last, j', j]; omega
          have hlp : HasLiftingProperty (SSet.horn.{u} (d' + 2) j').ι q :=
            (SSet.innerFibration_iff q).mp inferInstance _
              (SSet.innerHornInclusions.intro j' h0 hn)
          have hsq : CommSq fHorn (SSet.horn.{u} (d' + 2) j').ι q gSimp := ⟨hcomm_horn⟩
          have : hsq.HasLift := hlp.sq_hasLift hsq
          exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hjval : j.val = 0 := by omega
          have hj_eq : j' = (0 : Fin (d' + 3)) := Fin.ext (by dsimp only [j']; exact hjval)
          let eHornHom : (Λ[d' + 2, (0 : Fin (d' + 3))] : SSet.{u}) ⟶ (Λ[d' + 2, j'] : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun s ↦ ⟨s.1, by rw [hj_eq]; exact s.2⟩
              naturality := fun _ _ _ ↦ rfl }
          let eHornInv : (Λ[d' + 2, j'] : SSet.{u}) ⟶ (Λ[d' + 2, (0 : Fin (d' + 3))] : SSet.{u}) :=
            { app := fun U ↦ TypeCat.ofHom fun s ↦ ⟨s.1, by rw [← hj_eq]; exact s.2⟩
              naturality := fun _ _ _ ↦ rfl }
          have hcomm0 : (eHornHom ≫ fHorn) ≫ q =
              (SSet.horn.{u} (d' + 2) (0 : Fin (d' + 3))).ι ≫ gSimp := by
            rw [Category.assoc, hcomm_horn, ← Category.assoc]
            rfl
          let inc01 : ⦋1⦌ ⟶ ⦋d' + 2⦌ :=
            SimplexCategory.Hom.mk ⟨fun t ↦ ⟨t.val, by
              have ht : t.val < 2 := t.isLt; dsimp only [SimplexCategory.len_mk]; omega⟩,
              fun _ _ h ↦ h⟩
          have hshuf0 : (prismShuffle.{u} (d' + 1) j).app (op ⦋1⦌)
              (SSet.stdSimplex.objEquiv.symm inc01) =
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d' + 1⦌ 0),
               SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
            refine Prod.ext ?_ ?_
            · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
              change (prismShuffleFst (d' + 1) j (inc01.toOrderHom t)).val = 0
              fin_cases t <;> simp [prismShuffleFst, inc01, hjval]
            · apply SSet.stdSimplex.ext; intro t; apply Fin.ext
              change (prismShuffleSnd (d' + 1) j (inc01.toOrderHom t)).val = t.val
              fin_cases t <;> simp [prismShuffleSnd, inc01, hjval]
          have hLr_base := ConcreteCategory.congr_hom (NatTrans.congr_app hLr_u (op ⦋1⦌))
            ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d' + 1⦌ 0),
              SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
              Or.inr (by
                rw [SSet.mem_boundary_iff_notMem_range]
                refine ⟨⟨1, by omega⟩, ?_⟩
                rintro ⟨t, ht⟩
                have : (0 : ℕ) = 1 := congrArg Fin.val ht
                omega)⟩
          obtain ⟨lS, hlS1, hlS2⟩ :=
            (isCoCartesianEdge_iff_leftHorn q _).1 hco d' (eHornHom ≫ fHorn) gSimp hcomm0 (by
              rw [← hLr_base]
              have heval : specialLeftHornEdge (eHornHom ≫ fHorn) =
                  Lr.app (op ⦋1⦌)
                    ⟨(prismShuffle.{u} (d' + 1) j).app (op ⦋1⦌)
                      (SSet.stdSimplex.objEquiv.symm inc01),
                      (hmem_prev_iff _).2 (by
                        rw [hj_eq]
                        rw [SSet.mem_horn_iff_notMem_range]
                        refine ⟨Fin.last (d' + 2), by simp [Fin.ext_iff], ?_⟩
                        rintro ⟨t, ht⟩
                        have h1 : t.val = d' + 2 := congrArg Fin.val ht
                        have h2 : t.val < 2 := t.isLt
                        omega)⟩ := by
                dsimp only [specialLeftHornEdge, eHornHom, fHorn]
                change Lr.app (op ⦋1⦌) _ = Lr.app (op ⦋1⦌) _
                rfl
              rw [heval]
              change Lr.app (op ⦋1⦌) _ = Lr.app (op ⦋1⦌) _
              congr 1; apply Subtype.ext; exact hshuf0)
          refine ⟨lS, ?_, hlS2⟩
          have hinv : eHornInv ≫ eHornHom = 𝟙 _ := rfl
          have hι' : eHornInv ≫ (SSet.horn.{u} (d' + 2) (0 : Fin (d' + 3))).ι =
              (SSet.horn.{u} (d' + 2) j').ι := rfl
          rw [← hι', Category.assoc, hlS1, ← Category.assoc, hinv, Category.id_comp]
      obtain ⟨lS, hlS_left, hlS_right⟩ := hex_fill
      let Lnext : (prismFilt.{u} d (r + 1) : SSet.{u}) ⟶ E' :=
        hpo.desc Lr lS hlS_left.symm
      refine ⟨Lnext, ?_, ?_⟩
      · have hcomp : SSet.Subcomplex.homOfLE (show prismBaseSub.{u} d ≤ prismFilt.{u} d (r + 1) from
            fun _ _ hp ↦ Or.inl hp) =
            SSet.Subcomplex.homOfLE (show prismBaseSub.{u} d ≤ prismFilt.{u} d r from
              fun _ _ hp ↦ Or.inl hp) ≫ SSet.Subcomplex.homOfLE hle := rfl
        rw [hcomp, Category.assoc, hpo.inl_desc, hLr_u]
      · apply hpo.hom_ext
        · rw [hpo.inl_desc_assoc, hLr_v]; rfl
        · rw [hpo.inr_desc_assoc, hlS_right]; rfl
  obtain ⟨Ltop, hLtop_u, hLtop_v⟩ := hstep (d + 1) (le_refl _)
  let eTop : ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ (prismFilt.{u} d (d + 1) : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ ⟨p, by rw [hfilt_top]; trivial⟩
      naturality := fun _ _ _ ↦ rfl }
  refine ⟨eTop ≫ Ltop, ?_, ?_⟩
  · rw [← Category.assoc]; exact hLtop_u
  · rw [Category.assoc, hLtop_v]; rfl

private def relHomotopySk {E : SSet.{u}} (S : SSet.Subcomplex E) (d : ℕ) :
    SSet.Subcomplex (E ⊗ (Δ[1] : SSet.{u})) where
  obj U :=
    { p : (E ⊗ (Δ[1] : SSet.{u})).obj U |
      (∀ t : Fin (U.unop.len + 1), (SSet.stdSimplex.objEquiv p.2).toOrderHom t = 0) ∨
      p.1 ∈ S.obj U ∨
      ∃ (r : ℕ) (_ : r < d) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌),
        p.1 = E.map f.op y }
  map {_U _V} φ _p hp := by
    rcases hp with h0 | hS | ⟨r, hr, f, y, hy⟩
    · exact Or.inl fun t ↦ h0 (φ.unop.toOrderHom t)
    · exact Or.inr (Or.inl (S.map φ hS))
    · refine Or.inr (Or.inr ⟨r, hr, φ.unop ≫ f, y, ?_⟩)
      change E.map φ _p.1 = _
      rw [hy, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

private lemma relHomotopySk_mono {E : SSet.{u}} (S : SSet.Subcomplex E) (d : ℕ) :
    relHomotopySk S d ≤ relHomotopySk S (d + 1) := fun _ _ hp ↦
  hp.imp id (fun h ↦ h.imp id (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, Nat.lt_succ_of_lt hr, f, y, hy⟩))

private lemma relHomotopy_nondeg_lt {E : SSet.{u}} {a d : ℕ} (x : E _⦋a⦌)
    (hx : ∃ (r : ℕ) (_ : r < d) (f : ⦋a⦌ ⟶ ⦋r⦌) (y : E _⦋r⦌), x = E.map f.op y)
    {r' : ℕ} (f' : ⦋a⦌ ⟶ ⦋r'⦌) [Epi f'] (y' : E.nonDegenerate r')
    (hy' : x = E.map f'.op y'.1) : r' < d := by
  rcases hx with ⟨r, hr, f, y, rfl⟩
  obtain ⟨c, hc_le, e, he_epi, m_f, rfl, _⟩ := simplex_epi_factor f
  have : Epi e := he_epi
  obtain ⟨r'', g, hg_epi, z, hz⟩ := E.exists_nonDegenerate (E.map m_f.op y)
  have : Epi g := hg_epi
  have hle_c : r'' ≤ c := by
    have hsurj := SimplexCategory.epi_iff_surjective.1 hg_epi
    have hcard := Fintype.card_le_of_surjective g.toOrderHom hsurj
    simp only [Fintype.card_fin] at hcard; omega
  have hx_eq : E.map (e ≫ m_f).op y = E.map (e ≫ g).op z.1 := by
    have h1 : E.map (e ≫ m_f).op y = E.map e.op (E.map m_f.op y) := by simp
    have h2 : E.map (e ≫ g).op z.1 = E.map e.op (E.map g.op z.1) := by simp
    rw [h1, hz, h2]
  have heq : r' = r'' :=
    E.unique_nonDegenerate_dim (E.map (e ≫ m_f).op y) f' y' hy' (e ≫ g) z hx_eq
  omega

private abbrev RelHomotopyLiftAt {m : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[m] : SSet.{u}))
    (S : SSet.Subcomplex E) (θ : E ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u})) (d : ℕ) :=
  { L : (relHomotopySk S d : SSet.{u}) ⟶ E //
    L ≫ q = (relHomotopySk S d).ι ≫ θ ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      L.app U ⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)),
        Or.inl (fun _ ↦ rfl)⟩ = x) ∧
    (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U) (hx : x ∈ S.obj U) (ε : (Δ[1] : SSet.{u}).obj U),
      L.app U ⟨(x, ε), Or.inr (Or.inl hx)⟩ = x) }

private lemma exists_relHomotopy_L1
    {m : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[m] : SSet.{u})) (S : SSet.Subcomplex E)
    (θ : E ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}))
    (hθ0 : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      θ.app U (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = q.app U x)
    (hθS : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U), x ∈ S.obj U →
      ∀ (ε : (Δ[1] : SSet.{u}).obj U), θ.app U (x, ε) = q.app U x)
    (chosenCoCart : E _⦋0⦌ → E _⦋1⦌)
    (hchosen_q : ∀ v : E _⦋0⦌,
      q.app (op ⦋1⦌) (chosenCoCart v) =
        θ.app (op ⦋1⦌) (E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    (hchosen_src : ∀ v : E _⦋0⦌, E.δ 1 (chosenCoCart v) = v)
    (hchosen_S : ∀ v : E _⦋0⦌, v ∈ S.obj (op ⦋0⦌) → chosenCoCart v = E.σ (0 : Fin 1) v) :
    ∃ L1 : RelHomotopyLiftAt q S θ 1,
      ∀ (v : E _⦋0⦌),
        L1.1.app (op ⦋1⦌)
          ⟨(E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
           Or.inr (Or.inr ⟨0, Nat.zero_lt_one, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
          chosenCoCart v := by
  classical
  have hL1_const : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U) (f : U.unop ⟶ ⦋0⦌) (y : E _⦋0⦌),
      x = E.map f.op y → E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op x = y := by
    intro U x f y hxy
    rw [hxy, sset_map_comp_apply]
    have hc : SimplexCategory.const ⦋0⦌ U.unop 0 ≫ f = 𝟙 ⦋0⦌ := by
      ext t; fin_cases t; exact congrArg Fin.val (Fin.eq_zero _)
    rw [hc, op_id, E.map_id]; rfl
  let L1 : RelHomotopyLiftAt q S θ 1 :=
    ⟨{ app := fun U ↦ TypeCat.ofHom fun p ↦
         if _ : ∃ (f : U.unop ⟶ ⦋0⦌) (y : E _⦋0⦌), p.1.1 = E.map f.op y then
           E.map (SSet.stdSimplex.objEquiv p.1.2).op
             (chosenCoCart (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1))
         else
           p.1.1
       naturality := fun U V φ ↦ by
         apply ConcreteCategory.hom_ext; intro p
         change (if _ : ∃ (f : V.unop ⟶ ⦋0⦌) (y : E _⦋0⦌), E.map φ p.1.1 = E.map f.op y then
             E.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).op
               (chosenCoCart (E.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (E.map φ p.1.1)))
           else E.map φ p.1.1) =
           E.map φ (if _ : ∃ (f : U.unop ⟶ ⦋0⦌) (y : E _⦋0⦌), p.1.1 = E.map f.op y then
             E.map (SSet.stdSimplex.objEquiv p.1.2).op
               (chosenCoCart (E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1))
           else p.1.1)
         by_cases hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : E _⦋0⦌), p.1.1 = E.map f.op y
         · have ⟨f, y, hy⟩ := hp
           have hp' : ∃ (f' : V.unop ⟶ ⦋0⦌) (y' : E _⦋0⦌),
               E.map φ p.1.1 = E.map f'.op y' := ⟨φ.unop ≫ f, y, by rw [hy]; simp⟩
           have hv_eq : E.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (E.map φ p.1.1) =
               E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1 := by
             have h1 := hL1_const (E.map φ p.1.1) (φ.unop ≫ f) y (by rw [hy]; simp)
             have h2 := hL1_const p.1.1 f y hy
             exact h1.trans h2.symm
           simp only [hp', hp, ↓reduceDIte, hv_eq]
           rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
           rfl
         · by_cases hp' : ∃ (f' : V.unop ⟶ ⦋0⦌) (y' : E _⦋0⦌),
               E.map φ p.1.1 = E.map f'.op y'
           · have ⟨f', y', hy'⟩ := hp'
             have hnot : ¬ (∃ (r : ℕ) (_ : r < 1) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌),
                 p.1.1 = E.map f.op y) := by
               rintro ⟨r, hr, f, y, hy⟩
               obtain rfl : r = 0 := by omega
               exact hp ⟨f, y, hy⟩
             rcases p.2 with h0 | hS | h1
             · simp only [hp', hp, ↓reduceDIte]
               let v0 := E.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (E.map φ p.1.1)
               have hv0_eq : E.map φ p.1.1 = E.map f'.op v0 := by
                 have h1 := hL1_const (E.map φ p.1.1) f' y' hy'
                 dsimp only [v0]; rw [h1]; exact hy'
               have hε0 : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2) =
                   f' ≫ SimplexCategory.δ (1 : Fin 2) := by
                 ext t
                 change ((SSet.stdSimplex.objEquiv p.1.2).toOrderHom (φ.unop.toOrderHom t)).val =
                   ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (f'.toOrderHom t)).val
                 rw [h0 (φ.unop.toOrderHom t), Fin.eq_zero (f'.toOrderHom t)]; rfl
               rw [hε0, op_comp, E.map_comp, ConcreteCategory.comp_apply]
               change E.map f'.op (E.δ 1 (chosenCoCart v0)) = _
               rw [hchosen_src v0]
               exact hv0_eq.symm
             · simp only [hp', hp, ↓reduceDIte]
               let v0 := E.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (E.map φ p.1.1)
               have hv0_eq : E.map φ p.1.1 = E.map f'.op v0 := by
                 have h1 := hL1_const (E.map φ p.1.1) f' y' hy'
                 dsimp only [v0]; rw [h1]; exact hy'
               have hv0_S : v0 ∈ S.obj (op ⦋0⦌) :=
                 S.map (SimplexCategory.const ⦋0⦌ V.unop 0).op (S.map φ hS)
               rw [hchosen_S v0 hv0_S]
               have hσ_eq : E.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2)).op
                   (E.σ (0 : Fin 1) v0) =
                   E.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2) ≫
                     SimplexCategory.σ (0 : Fin 1)).op v0 := by
                 rw [op_comp, E.map_comp, ConcreteCategory.comp_apply]; rfl
               rw [hσ_eq]
               have hcomp : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ p.1.2) ≫
                   SimplexCategory.σ (0 : Fin 1) = f' := by
                 ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
               rw [hcomp]
               exact hv0_eq.symm
             · exact absurd h1 hnot
           · simp only [hp', hp, ↓reduceDIte] },
     by
       apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
       change q.app U (if hp : _ then _ else _) = θ.app U p.1
       by_cases hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : E _⦋0⦌), p.1.1 = E.map f.op y
       · have ⟨f, y, hy⟩ := hp
         let v0 := E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op p.1.1
         have hv0_eq : p.1.1 = E.map f.op v0 := by
           have h1 := hL1_const p.1.1 f y hy
           dsimp only [v0]; rw [h1]; exact hy
         simp only [hp, ↓reduceDIte]
         rw [NatTrans.naturality_apply q (SSet.stdSimplex.objEquiv p.1.2).op (chosenCoCart v0),
             hchosen_q v0]
         have hnat := NatTrans.naturality_apply θ (SSet.stdSimplex.objEquiv p.1.2).op
           ((E.σ (0 : Fin 1) v0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (E ⊗ (Δ[1] : SSet.{u})) _⦋1⦌)
         rw [← hnat]
         congr 1; apply Prod.ext
         · change E.map (SSet.stdSimplex.objEquiv p.1.2).op (E.map (SimplexCategory.σ (0 : Fin 1)).op v0) = p.1.1
           rw [sset_map_comp_apply, hv0_eq]
           have hcomp : SSet.stdSimplex.objEquiv p.1.2 ≫ SimplexCategory.σ (0 : Fin 1) = f := by
             ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
           rw [hcomp]
         · apply SSet.stdSimplex.ext; intro t; rfl
       · simp only [hp, ↓reduceDIte]
         have hnot : ¬ (∃ (r : ℕ) (_ : r < 1) (f : U.unop ⟶ ⦋r⦌) (y : E _⦋r⦌),
             p.1.1 = E.map f.op y) := by
           rintro ⟨r, hr, f, y, hy⟩
           obtain rfl : r = 0 := by omega
           exact hp ⟨f, y, hy⟩
         rcases p.2 with h0 | hS | h1
         · have hp2 : p.1.2 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0) := by
             apply SSet.stdSimplex.ext; intro t; exact h0 t
           rw [show p.1 = (p.1.1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) from
             Prod.ext rfl hp2]
           exact (hθ0 p.1.1).symm
         · exact (hθS p.1.1 hS p.1.2).symm
         · exact absurd h1 hnot,
     by
       intro U x
       change (if hp : _ then _ else x) = x
       by_cases hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : E _⦋0⦌), x = E.map f.op y
       · have ⟨f, y, hy⟩ := hp
         simp only [hp, ↓reduceDIte]
         let v0 := E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op x
         have hv0_eq : x = E.map f.op v0 := by
           have h1 := hL1_const x f y hy
           dsimp only [v0]; rw [h1]; exact hy
         have hε0 : SSet.stdSimplex.objEquiv
             (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) =
             f ≫ SimplexCategory.δ (1 : Fin 2) := by
           ext t
           change (0 : ℕ) = ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (f.toOrderHom t)).val
           rw [Fin.eq_zero (f.toOrderHom t)]; rfl
         rw [hε0, op_comp, E.map_comp, ConcreteCategory.comp_apply]
         change E.map f.op (E.δ 1 (chosenCoCart v0)) = x
         rw [hchosen_src v0]
         exact hv0_eq.symm
       · simp only [hp, ↓reduceDIte],
     by
       intro U x hx ε
       change (if hp : _ then _ else x) = x
       by_cases hp : ∃ (f : U.unop ⟶ ⦋0⦌) (y : E _⦋0⦌), x = E.map f.op y
       · have ⟨f, y, hy⟩ := hp
         simp only [hp, ↓reduceDIte]
         let v0 := E.map (SimplexCategory.const ⦋0⦌ U.unop 0).op x
         have hv0_eq : x = E.map f.op v0 := by
           have h1 := hL1_const x f y hy
           dsimp only [v0]; rw [h1]; exact hy
         have hv0_S : v0 ∈ S.obj (op ⦋0⦌) :=
           S.map (SimplexCategory.const ⦋0⦌ U.unop 0).op hx
         rw [hchosen_S v0 hv0_S]
         have hσ_eq : E.map (SSet.stdSimplex.objEquiv ε).op (E.σ (0 : Fin 1) v0) =
             E.map (SSet.stdSimplex.objEquiv ε ≫ SimplexCategory.σ (0 : Fin 1)).op v0 := by
           rw [op_comp, E.map_comp, ConcreteCategory.comp_apply]; rfl
         rw [hσ_eq]
         have hcomp : SSet.stdSimplex.objEquiv ε ≫ SimplexCategory.σ (0 : Fin 1) = f := by
           ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
         rw [hcomp]
         exact hv0_eq.symm
       · simp only [hp, ↓reduceDIte]⟩
  refine ⟨L1, fun v ↦ ?_⟩
  change (if hp : _ then _ else _) = chosenCoCart v
  have hp : ∃ (f : ⦋1⦌ ⟶ ⦋0⦌) (y : E _⦋0⦌), E.σ (0 : Fin 1) v = E.map f.op y :=
    ⟨SimplexCategory.σ (0 : Fin 1), v, rfl⟩
  simp only [hp, ↓reduceDIte]
  have hv0 : E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (E.σ (0 : Fin 1) v) = v :=
    hL1_const (E.σ (0 : Fin 1) v) (SimplexCategory.σ (0 : Fin 1)) v rfl
  rw [hv0]
  have hid : SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 𝟙 ⦋1⦌ :=
    Equiv.apply_symm_apply _ _
  rw [hid, op_id, E.map_id]; rfl

set_option maxHeartbeats 600000 in
private lemma exists_relHomotopy_extendStep
    {m : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (S : SSet.Subcomplex E)
    (hS_epi : ∀ {a d : ℕ} (f : ⦋a⦌ ⟶ ⦋d⦌) [Epi f] (y : E _⦋d⦌),
      E.map f.op y ∈ S.obj (op ⦋a⦌) → y ∈ S.obj (op ⦋d⦌))
    (θ : E ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}))
    (chosenCoCart : E _⦋0⦌ → E _⦋1⦌)
    (hchosen_coCart : ∀ v : E _⦋0⦌, IsCoCartesianEdge q (chosenCoCart v))
    (d : ℕ) (hd : 1 ≤ d)
    (prev : RelHomotopyLiftAt q S θ d)
    (hih_co : ∀ (v : E _⦋0⦌),
      prev.1.app (op ⦋1⦌)
        ⟨(E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
         Or.inr (Or.inr ⟨0, by omega, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
        chosenCoCart v) :
    ∃ next : RelHomotopyLiftAt q S θ (d + 1),
      ∀ {U : SimplexCategoryᵒᵖ} (p : (relHomotopySk S d).obj U),
        next.1.app U ⟨p.1, relHomotopySk_mono S d U p.2⟩ = prev.1.app U p := by
  classical
  let skE := relHomotopySk S
  obtain ⟨Ld, hLd_q, hLd_0, hLd_S⟩ := prev
  let σy (y : E.nonDegenerate d) : (Δ[d] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm y.1
  have hbase_mem : ∀ (y : E.nonDegenerate d) {U : SimplexCategoryᵒᵖ}
      (s : (prismBaseSub.{u} d).obj U),
      ((σy y).app U s.1.1, s.1.2) ∈ (skE d).obj U := by
    intro y U s
    rcases s.2 with h0 | hb
    · exact Or.inl h0
    · rw [SSet.mem_boundary_iff_notMem_range] at hb
      obtain ⟨j, hj⟩ := hb
      have hne : ¬ Epi (SSet.stdSimplex.objEquiv s.1.1) := by
        intro hepi
        obtain ⟨t, ht⟩ := SimplexCategory.epi_iff_surjective.1 hepi j
        exact hj ⟨t, ht⟩
      obtain ⟨c, _, e, _, m_f, hfac, hc_lt⟩ :=
        simplex_epi_factor (SSet.stdSimplex.objEquiv s.1.1)
      have hlt : c < d := hc_lt hne
      refine Or.inr (Or.inr ⟨c, hlt, e, E.map m_f.op y.1, ?_⟩)
      rw [yonedaEquiv_symm_app, hfac, sset_map_comp_apply]
  let baseMap (y : E.nonDegenerate d) : (prismBaseSub.{u} d : SSet.{u}) ⟶ (skE d : SSet.{u}) :=
    (skE d).lift ((prismBaseSub.{u} d).ι ≫ (σy y ▷ (Δ[1] : SSet.{u}))) (by
      rintro U _ ⟨s, rfl⟩; exact hbase_mem y s)
  let liftY (y : E.nonDegenerate d) :
      { l : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E //
        (prismBaseSub.{u} d).ι ≫ l = baseMap y ≫ Ld ∧
        l ≫ q = (σy y ▷ (Δ[1] : SSet.{u})) ≫ θ } := by
    let uY : (prismBaseSub.{u} d : SSet.{u}) ⟶ E := baseMap y ≫ Ld
    let vY : (Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) :=
      (σy y ▷ (Δ[1] : SSet.{u})) ≫ θ
    have hcommY : uY ≫ q = (prismBaseSub.{u} d).ι ≫ vY := by
      dsimp only [uY, vY]
      rw [Category.assoc, hLd_q, ← Category.assoc]
      dsimp only [baseMap]
      rw [SSet.Subcomplex.lift_ι, Category.assoc]
    have hcoY : IsCoCartesianEdge q
        (uY.app (op ⦋1⦌)
          ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
            Or.inr (by
              rw [SSet.mem_boundary_iff_notMem_range]
              refine ⟨⟨1, by omega⟩, ?_⟩
              rintro ⟨t, ht⟩
              have : (0 : ℕ) = 1 := congrArg Fin.val ht
              omega)⟩) := by
      let v0 : E _⦋0⦌ := E.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1
      have hσ0 : (σy y).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) =
          E.σ (0 : Fin 1) v0 := by
        rw [yonedaEquiv_symm_app]
        dsimp only [v0]
        change E.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
          E.map (SimplexCategory.σ (0 : Fin 1)).op (E.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1)
        rw [sset_map_comp_apply]
        have hc : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0 =
            SimplexCategory.const ⦋1⦌ ⦋d⦌ 0 := by ext t; fin_cases t <;> rfl
        change E.map (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0).op y.1 =
          E.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y.1
        rw [hc]
      have hu_eq : uY.app (op ⦋1⦌)
          ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
            Or.inr (by
              rw [SSet.mem_boundary_iff_notMem_range]
              refine ⟨⟨1, by omega⟩, ?_⟩
              rintro ⟨t, ht⟩
              have : (0 : ℕ) = 1 := congrArg Fin.val ht
              omega)⟩ = chosenCoCart v0 := by
        rw [← hih_co v0]
        dsimp only [uY]
        change Ld.app (op ⦋1⦌) _ = Ld.app (op ⦋1⦌) _
        congr 1; apply Subtype.ext; exact Prod.ext hσ0 rfl
      rw [hu_eq]
      exact hchosen_coCart v0
    have hex := prismLift_of_coCartesian hd q uY vY hcommY hcoY
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  have hmem_d_of_not_sk : ∀ {U : SimplexCategoryᵒᵖ} (p : (skE (d + 1)).obj U),
      p.1 ∉ (skE d).obj U →
      ∀ {r : ℕ} (f : U.unop ⟶ ⦋r⦌) [Epi f] (y : E.nonDegenerate r),
        p.1.1 = E.map f.op y.1 → r = d := by
    intro U p hnot r f hf y hy
    rcases p.2 with h0 | hS | ⟨r0, hr0, f0, y0, hy0⟩
    · exact absurd (Or.inl h0) hnot
    · exact absurd (Or.inr (Or.inl hS)) hnot
    · have hlt_d1 : r < d + 1 := relHomotopy_nondeg_lt p.1.1 ⟨r0, hr0, f0, y0, hy0⟩ f y hy
      have hge_d : d ≤ r := by
        by_contra hlt; push Not at hlt
        exact hnot (Or.inr (Or.inr ⟨r, hlt, f, y.1, hy⟩))
      omega
  let pickD {U : SimplexCategoryᵒᵖ} (p : (skE (d + 1)).obj U) (h : p.1 ∉ (skE d).obj U) :
      { pair : (U.unop ⟶ ⦋d⦌) × E.nonDegenerate d //
        Epi pair.1 ∧ p.1.1 = E.map pair.1.op pair.2.1 } := by
    have ex : ∃ (f : U.unop ⟶ ⦋d⦌) (y : E.nonDegenerate d),
        Epi f ∧ p.1.1 = E.map f.op y.1 := by
      obtain ⟨r, f, hf, y, hy⟩ := E.exists_nonDegenerate p.1.1
      obtain rfl : r = d := hmem_d_of_not_sk p h f y hy
      exact ⟨f, y, hf, hy⟩
    exact ⟨(ex.choose, ex.choose_spec.choose), ex.choose_spec.choose_spec⟩
  let Lnext : (skE (d + 1) : SSet.{u}) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        if h : p.1 ∈ (skE d).obj U then
          Ld.app U ⟨p.1, h⟩
        else
          let pk := pickD p h
          (liftY pk.1.2).1.app U (SSet.stdSimplex.objEquiv.symm pk.1.1, p.1.2)
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        change (if h : (E ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (skE d).obj V then
            Ld.app V ⟨(E ⊗ (Δ[1] : SSet.{u})).map φ p.1, h⟩
          else
            let pk := pickD ((skE (d + 1) : SSet.{u}).map φ p) h
            (liftY pk.1.2).1.app V (SSet.stdSimplex.objEquiv.symm pk.1.1, (Δ[1] : SSet.{u}).map φ p.1.2)) =
          E.map φ (if h : p.1 ∈ (skE d).obj U then
            Ld.app U ⟨p.1, h⟩
          else
            let pk := pickD p h
            (liftY pk.1.2).1.app U (SSet.stdSimplex.objEquiv.symm pk.1.1, p.1.2))
        by_cases hp : p.1 ∈ (skE d).obj U
        · have hp' : (E ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (skE d).obj V := (skE d).map φ hp
          simp only [hp', hp, ↓reduceDIte]
          exact NatTrans.naturality_apply Ld φ ⟨p.1, hp⟩
        · simp only [hp, ↓reduceDIte]
          set pk := pickD p hp
          let f' : U.unop ⟶ ⦋d⦌ := pk.1.1
          let y' : E.nonDegenerate d := pk.1.2
          have hy' : p.1.1 = E.map f'.op y'.1 := pk.2.2
          have hnat_l : E.map φ ((liftY y').1.app U (SSet.stdSimplex.objEquiv.symm f', p.1.2)) =
              (liftY y').1.app V
                (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'), (Δ[1] : SSet.{u}).map φ p.1.2) := by
            have h1 := NatTrans.naturality_apply (liftY y').1 φ
              ((SSet.stdSimplex.objEquiv.symm f', p.1.2) :
                ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
            exact h1.symm
          rw [hnat_l]
          by_cases hp' : (E ⊗ (Δ[1] : SSet.{u})).map φ p.1 ∈ (skE d).obj V
          · simp only [hp', ↓reduceDIte]
            have hbase : (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'),
                (Δ[1] : SSet.{u}).map φ p.1.2) ∈ (prismBaseSub.{u} d).obj V := by
              rcases hp' with h0 | hS | ⟨r0, hr0, f0, y0, hy0⟩
              · exact Or.inl h0
              · by_cases hepi : Epi (φ.unop ≫ f')
                · exfalso; apply hp; refine Or.inr (Or.inl ?_)
                  have hmap : E.map (φ.unop ≫ f').op y'.1 = E.map φ p.1.1 := by
                    rw [hy', ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
                  have hy'_S : y'.1 ∈ S.obj (op ⦋d⦌) :=
                    hS_epi (φ.unop ≫ f') y'.1 (hmap.symm ▸ hS)
                  rw [hy']; exact S.map f'.op hy'_S
                · refine Or.inr ?_
                  rw [SSet.mem_boundary_iff_notMem_range]
                  rw [SimplexCategory.epi_iff_surjective] at hepi
                  unfold Function.Surjective at hepi
                  push Not at hepi
                  obtain ⟨j, hj⟩ := hepi
                  exact ⟨j, fun ⟨t, ht⟩ ↦ hj t ht⟩
              · refine Or.inr ?_
                rw [SSet.mem_boundary_iff_notMem_range]
                by_contra hall; push Not at hall
                have hepi : Epi (φ.unop ≫ f') := SimplexCategory.epi_iff_surjective.2 hall
                have hlt := relHomotopy_nondeg_lt (E.map φ p.1.1) ⟨r0, hr0, f0, y0, hy0⟩
                  (φ.unop ≫ f') y' (by rw [hy', ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl)
                omega
            have hbase_eq := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y').2.1 V)
              ⟨(SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'), (Δ[1] : SSet.{u}).map φ p.1.2), hbase⟩
            refine Eq.trans ?_ hbase_eq.symm
            change Ld.app V _ = Ld.app V _
            congr 1; apply Subtype.ext; apply Prod.ext
            · have h1 : (σy y').app V (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f')) =
                  E.map (φ.unop ≫ f').op y'.1 := yonedaEquiv_symm_app y'.1 _
              change E.map φ p.1.1 = (σy y').app V (SSet.stdSimplex.objEquiv.symm (φ.unop ≫ f'))
              rw [h1, hy', ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
            · rfl
          · simp only [hp', ↓reduceDIte]
            set pk2 := pickD ((skE (d + 1) : SSet.{u}).map φ p) hp'
            let f2' : V.unop ⟶ ⦋d⦌ := pk2.1.1
            let y2' : E.nonDegenerate d := pk2.1.2
            have : Epi f2' := pk2.2.1
            have hy2' : E.map φ p.1.1 = E.map f2'.op y2'.1 := pk2.2.2
            have hepi_φf : Epi (φ.unop ≫ f') := by
              by_contra hne
              obtain ⟨c, _, e, _, m_f, hfac, hlt⟩ := simplex_epi_factor (φ.unop ≫ f')
              have hc_lt : c < d := hlt hne
              exact hp' (Or.inr (Or.inr ⟨c, hc_lt, e, E.map m_f.op y'.1, by
                change E.map φ p.1.1 = _
                rw [hy', ← ConcreteCategory.comp_apply, ← Functor.map_comp]
                change E.map (φ.unop ≫ f').op y'.1 = _
                rw [hfac, sset_map_comp_apply]⟩))
            have hy_eq : y2' = y' :=
              E.unique_nonDegenerate_simplex (E.map φ p.1.1) f2' y2' hy2' (φ.unop ≫ f') y'
                (by rw [hy', ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl)
            have hf_eq : f2' = φ.unop ≫ f' :=
              E.unique_nonDegenerate_map (E.map φ p.1.1) f2' y2' hy2' (φ.unop ≫ f') y'
                (by rw [hy', ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl)
            change (liftY y2').1.app V (SSet.stdSimplex.objEquiv.symm f2', _) = _
            rw [hy_eq, hf_eq] }
  refine ⟨⟨Lnext, ?_, ?_, ?_⟩, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    change q.app U (if h : _ then _ else _) = θ.app U p.1
    by_cases hp : p.1 ∈ (skE d).obj U
    · simp only [hp, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hLd_q U) ⟨p.1, hp⟩
    · simp only [hp, ↓reduceDIte]
      set pk := pickD p hp
      let f' : U.unop ⟶ ⦋d⦌ := pk.1.1
      let y' : E.nonDegenerate d := pk.1.2
      have hy' : p.1.1 = E.map f'.op y'.1 := pk.2.2
      have hq_y := ConcreteCategory.congr_hom (NatTrans.congr_app (liftY y').2.2 U)
        ((SSet.stdSimplex.objEquiv.symm f', p.1.2) :
          ((Δ[d] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})).obj U)
      change ((liftY y').1 ≫ q).app U (SSet.stdSimplex.objEquiv.symm f', p.1.2) = _
      rw [hq_y]
      have hσ : (σy y').app U (SSet.stdSimplex.objEquiv.symm f') = p.1.1 := by
        rw [yonedaEquiv_symm_app, hy']; rfl
      change θ.app U ((σy y').app U (SSet.stdSimplex.objEquiv.symm f'), p.1.2) = _
      rw [hσ]; rfl
  · intro U x
    change (if h : _ then _ else _) = x
    have h0 : (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) ∈
        (skE d).obj U := Or.inl (fun _ ↦ rfl)
    simp only [h0, ↓reduceDIte]
    exact hLd_0 x
  · intro U x hx ε
    change (if h : _ then _ else _) = x
    have hS : (x, ε) ∈ (skE d).obj U := Or.inr (Or.inl hx)
    simp only [hS, ↓reduceDIte]
    exact hLd_S x hx ε
  · intro U p
    change (if h : _ then _ else _) = Ld.app U p
    have hp : p.1 ∈ (skE d).obj U := p.2
    simp only [hp, ↓reduceDIte]

/-- **CoCartesian homotopy lifting over `Δ[m]` relative to an epimorphism-reflecting subcomplex**:
for any coCartesian fibration `q : E ⟶ Δ[m]`, any epimorphism-reflecting subcomplex `S ⊆ E`, and
any base homotopy `θ : E ⊗ Δ[1] ⟶ Δ[m]` that restricts to `q` at `0` and is constant on `S`,
there exists a lift `H : E ⊗ Δ[1] ⟶ E` over `θ` that restricts to `𝟙 E` at `0`, is constant on
`S`, and sends every vertex edge `{v} ⊗ Δ[1]` to a `q`-coCartesian edge. -/
theorem exists_coCartesian_homotopy_lift_rel
    {m : ℕ} {E : SSet.{u}} (q : E ⟶ (Δ[m] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[m] : SSet.{u}) _⦋1⦌) (x : E _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[m] : SSet.{u}).δ 1 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge q u)
    (S : SSet.Subcomplex E)
    (hS_epi : ∀ {a d : ℕ} (f : ⦋a⦌ ⟶ ⦋d⦌) [Epi f] (y : E _⦋d⦌),
      E.map f.op y ∈ S.obj (op ⦋a⦌) → y ∈ S.obj (op ⦋d⦌))
    (θ : E ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}))
    (hθ0 : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      θ.app U (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = q.app U x)
    (hθS : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U), x ∈ S.obj U →
      ∀ (ε : (Δ[1] : SSet.{u}).obj U), θ.app U (x, ε) = q.app U x) :
    ∃ H : E ⊗ (Δ[1] : SSet.{u}) ⟶ E,
      H ≫ q = θ ∧
      (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
        H.app U (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = x) ∧
      (∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U), x ∈ S.obj U →
        ∀ (ε : (Δ[1] : SSet.{u}).obj U), H.app U (x, ε) = x) ∧
      (∀ (v : E _⦋0⦌),
        IsCoCartesianEdge q
          (H.app (op ⦋1⦌) (E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  classical
  let skE := relHomotopySk S
  let edgeOf (v : E _⦋0⦌) : (Δ[m] : SSet.{u}) _⦋1⦌ :=
    θ.app (op ⦋1⦌) (E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hedge_src : ∀ v : E _⦋0⦌, q.app (op ⦋0⦌) v = (Δ[m] : SSet.{u}).δ 1 (edgeOf v) := by
    intro v
    dsimp only [edgeOf]
    have hnat := NatTrans.naturality_apply θ (SimplexCategory.δ (1 : Fin 2)).op
      ((E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (E ⊗ (Δ[1] : SSet.{u})) _⦋1⦌)
    change q.app (op ⦋0⦌) v = (Δ[m] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op _
    rw [← hnat]
    have hfst : E.δ 1 (E.σ (0 : Fin 1) v) = v := (SSet.Edge.id v).src_eq
    have hsnd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
      apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
    change q.app (op ⦋0⦌) v = θ.app (op ⦋0⦌) (E.δ 1 (E.σ (0 : Fin 1) v),
      (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    rw [hfst, hsnd, hθ0]
  let chosenCoCart (v : E _⦋0⦌) : E _⦋1⦌ :=
    if _ : v ∈ S.obj (op ⦋0⦌) then
      E.σ (0 : Fin 1) v
    else
      Classical.choose (hcoCart (edgeOf v) v (hedge_src v))
  have hchosen_q : ∀ v : E _⦋0⦌, q.app (op ⦋1⦌) (chosenCoCart v) = edgeOf v := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with hv
    · have hv1 : E.σ (0 : Fin 1) v ∈ S.obj (op ⦋1⦌) :=
        S.map (SimplexCategory.σ (0 : Fin 1)).op hv
      exact (hθS (E.σ (0 : Fin 1) v) hv1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
    · exact (Classical.choose_spec (hcoCart (edgeOf v) v (hedge_src v))).1
  have hchosen_src : ∀ v : E _⦋0⦌, E.δ 1 (chosenCoCart v) = v := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with hv
    · exact (SSet.Edge.id v).src_eq
    · exact (Classical.choose_spec (hcoCart (edgeOf v) v (hedge_src v))).2.1
  have hchosen_S : ∀ v : E _⦋0⦌, v ∈ S.obj (op ⦋0⦌) → chosenCoCart v = E.σ (0 : Fin 1) v := by
    intro v hv; dsimp only [chosenCoCart]; simp [hv]
  have hchosen_coCart : ∀ v : E _⦋0⦌, IsCoCartesianEdge q (chosenCoCart v) := by
    intro v; dsimp only [chosenCoCart]
    split_ifs with hv
    · exact isCoCartesianEdge_degenerate_over_stdSimplex q v
    · exact (Classical.choose_spec (hcoCart (edgeOf v) v (hedge_src v))).2.2
  obtain ⟨L1, hL1_coCart⟩ :=
    exists_relHomotopy_L1 q S θ hθ0 hθS chosenCoCart hchosen_q hchosen_src hchosen_S
  let tower : ∀ d : ℕ,
      { L : RelHomotopyLiftAt q S θ (d + 1) //
        ∀ (v : E _⦋0⦌),
          L.1.app (op ⦋1⦌)
            ⟨(E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
             Or.inr (Or.inr ⟨0, Nat.zero_lt_succ d, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩ =
            chosenCoCart v } :=
    Nat.rec ⟨L1, hL1_coCart⟩ fun d prev ↦
      let ex := exists_relHomotopy_extendStep q S hS_epi θ chosenCoCart hchosen_coCart
        (d + 1) (Nat.succ_pos d) prev.1 prev.2
      ⟨Classical.choose ex, fun v ↦ by
        have h := Classical.choose_spec ex (U := op ⦋1⦌)
          ⟨(E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
           Or.inr (Or.inr ⟨0, Nat.zero_lt_succ d, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩
        exact h.trans (prev.2 v)⟩
  have htower_compat : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {U : SimplexCategoryᵒᵖ}
      (p : (skE (d₁ + 1)).obj U),
      (tower d₂).1.1.app U
        ⟨p.1, p.2.imp id (fun h' ↦ h'.imp id
          (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, by omega, f, y, hy⟩))⟩ =
        (tower d₁).1.1.app U p := by
    intro d₁ d₂ h
    induction h with
    | refl => intro _ _; rfl
    | @step k hle ih =>
      intro U p
      let p' : (skE (k + 1)).obj U :=
        ⟨p.1, p.2.imp id (fun h' ↦ h'.imp id
          (fun ⟨r, hr, f, y, hy⟩ ↦ ⟨r, Nat.lt_of_lt_of_le hr (Nat.add_le_add_right hle 1), f, y, hy⟩))⟩
      have hstep : (tower (k + 1)).1.1.app U ⟨p'.1, relHomotopySk_mono S (k + 1) U p'.2⟩ =
          (tower k).1.1.app U p' :=
        Classical.choose_spec (exists_relHomotopy_extendStep q S hS_epi θ chosenCoCart hchosen_coCart
          (k + 1) (Nat.succ_pos k) (tower k).1 (tower k).2) p'
      exact hstep.trans (ih p)
  have hmem_self : ∀ {U : SimplexCategoryᵒᵖ} (p : (E ⊗ (Δ[1] : SSet.{u})).obj U),
      p ∈ (skE (U.unop.len + 1)).obj U := fun {U} p ↦
    Or.inr (Or.inr ⟨U.unop.len, Nat.lt_succ_self _, 𝟙 U.unop, p.1, by simp⟩)
  let H : E ⊗ (Δ[1] : SSet.{u}) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ (tower U.unop.len).1.1.app U ⟨p, hmem_self p⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        let D := max U.unop.len V.unop.len
        have hU : U.unop.len ≤ D := le_max_left _ _
        have hV : V.unop.len ≤ D := le_max_right _ _
        have h1 := htower_compat hV ⟨(E ⊗ (Δ[1] : SSet.{u})).map φ p, hmem_self _⟩
        have h2 := htower_compat hU ⟨p, hmem_self p⟩
        have hnat := NatTrans.naturality_apply (tower D).1.1 φ
          ⟨p, Or.inr (Or.inr ⟨U.unop.len, by omega, 𝟙 U.unop, p.1, by simp⟩)⟩
        exact h1.symm.trans (hnat.trans (congrArg (E.map φ) h2)) }
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (tower U.unop.len).1.2.1 U)
      ⟨p, hmem_self p⟩
  · intro U x
    exact (tower U.unop.len).1.2.2.1 x
  · intro U x hx ε
    exact (tower U.unop.len).1.2.2.2 x hx ε
  · intro v
    have h1 := htower_compat (show 0 ≤ 1 by omega) (U := op ⦋1⦌)
      ⟨(E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
       Or.inr (Or.inr ⟨0, Nat.zero_lt_one, SimplexCategory.σ (0 : Fin 1), v, rfl⟩)⟩
    change IsCoCartesianEdge q ((tower 1).1.1.app (op ⦋1⦌) _)
    have heq : (tower 1).1.1.app (op ⦋1⦌) ⟨(E.σ (0 : Fin 1) v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
        hmem_self _⟩ = chosenCoCart v := h1.trans (hL1_coCart v)
    rw [heq]
    exact hchosen_coCart v

end CoCartesianHomotopyLift

/-! ## Section 2: General CoCartesian Right-Horn & Cartesian Left-Horn Extensions -/

section GeneralOuterHornExtensions

/-- Base deformation homotopy `thetaRight n : Δ[n + 2] ⊗ Δ[1] ⟶ Δ[n + 2]` fixing all vertices
except sending `(n + 1, 1) ↦ n + 2`. -/
private def thetaRight (n : ℕ) :
    (Δ[n + 2] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun a ↦
            if (SSet.stdSimplex.objEquiv p.2).toOrderHom a = 1 ∧
               ((SSet.stdSimplex.objEquiv p.1).toOrderHom a).val = n + 1 then
              Fin.last (n + 2)
            else
              (SSet.stdSimplex.objEquiv p.1).toOrderHom a,
          fun a b hab ↦ by
            dsimp only
            have hp1 := (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hab
            have hp2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hab
            split_ifs with ha hb hb
            · exact le_rfl
            · have hval_b : n + 1 ≤ ((SSet.stdSimplex.objEquiv p.1).toOrderHom b).val := by
                rw [← ha.2]; exact hp1
              have h1_b : (SSet.stdSimplex.objEquiv p.2).toOrderHom b = 1 := by
                have hle := hp2; rw [ha.1] at hle
                exact le_antisymm (Fin.le_last _) hle
              have hne_b : ((SSet.stdSimplex.objEquiv p.1).toOrderHom b).val ≠ n + 1 :=
                fun h ↦ hb ⟨h1_b, h⟩
              have hlt_b := ((SSet.stdSimplex.objEquiv p.1).toOrderHom b).isLt
              dsimp only [SimplexCategory.len_mk] at hlt_b
              exact Fin.le_def.2 (by simp only [Fin.val_last]; omega)
            · exact Fin.le_last _
            · exact hp1⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro _; apply SSet.stdSimplex.ext; intro _; rfl

private lemma thetaRight_at_zero (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[n + 2] : SSet.{u}).obj U) :
    (thetaRight.{u} n).app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = s := by
  apply SSet.stdSimplex.ext; intro a
  change (if (0 : Fin 2) = 1 ∧ ((SSet.stdSimplex.objEquiv s).toOrderHom a).val = n + 1 then
    Fin.last (n + 2) else (SSet.stdSimplex.objEquiv s).toOrderHom a) = _
  simp; rfl

private lemma thetaRight_at_one_mem_horn (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[n + 2] : SSet.{u}).obj U) :
    (thetaRight.{u} n).app U (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) ∈
      (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U := by
  rw [SSet.mem_horn_iff_notMem_range]
  refine ⟨⟨n + 1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
  rintro ⟨a, ha⟩
  change (if (1 : Fin 2) = 1 ∧ ((SSet.stdSimplex.objEquiv s).toOrderHom a).val = n + 1 then
      Fin.last (n + 2) else (SSet.stdSimplex.objEquiv s).toOrderHom a) = ⟨n + 1, _⟩ at ha
  split_ifs at ha with h
  · have : n + 2 = n + 1 := congrArg Fin.val ha
    omega
  · exact h ⟨rfl, congrArg Fin.val ha⟩

private lemma thetaRight_mem_horn_of_mem (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[n + 2] : SSet.{u}).obj U) (hs : s ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U)
    (ε : (Δ[1] : SSet.{u}).obj U) :
    (thetaRight.{u} n).app U (s, ε) ∈ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).obj U := by
  rw [SSet.mem_horn_iff_notMem_range] at hs ⊢
  obtain ⟨j, hjne, hjnot⟩ := hs
  refine ⟨j, hjne, ?_⟩
  rintro ⟨a, ha⟩
  change (if (SSet.stdSimplex.objEquiv ε).toOrderHom a = 1 ∧
      ((SSet.stdSimplex.objEquiv s).toOrderHom a).val = n + 1 then
      Fin.last (n + 2) else (SSet.stdSimplex.objEquiv s).toOrderHom a) = j at ha
  split_ifs at ha with h
  · exact hjne ha.symm
  · exact hjnot ⟨a, ha⟩

private lemma thetaRight_of_ne_nSucc (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (s : (Δ[n + 2] : SSet.{u}).obj U)
    (hs : ∀ a : Fin (U.unop.len + 1), ((SSet.stdSimplex.objEquiv s).toOrderHom a).val ≠ n + 1)
    (ε : (Δ[1] : SSet.{u}).obj U) :
    (thetaRight.{u} n).app U (s, ε) = s := by
  apply SSet.stdSimplex.ext; intro a
  change (if (SSet.stdSimplex.objEquiv ε).toOrderHom a = 1 ∧
      ((SSet.stdSimplex.objEquiv s).toOrderHom a).val = n + 1 then
      Fin.last (n + 2) else (SSet.stdSimplex.objEquiv s).toOrderHom a) = _
  simp [hs a]; rfl

/-- **General coCartesian right-horn extension**: for any coCartesian fibration
`q : E ⟶ Δ[n + 2]`, any quasicategory `Q`, and any map
`fHat : pullback Λ[n + 2, n + 2].ι q ⟶ Q.obj` that sends every `q`-coCartesian edge lying over
`stdSimplexEdgeLastTwo n = (n + 1 → n + 2)` to an equivalence in `Q.obj`, `fHat` extends strictly
to `lHat : E ⟶ Q.obj`. -/
theorem coCartesianFibration_rightHorn_ext_of_lastEdge_equiv
    (n : ℕ) {E : SSet.{u}} (q : E ⟶ (Δ[n + 2] : SSet.{u})) [SSet.InnerFibration q]
    (hcoCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (x : E _⦋0⦌),
      q.app (op ⦋0⦌) x = (Δ[n + 2] : SSet.{u}).δ 1 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 1 u = x ∧ IsCoCartesianEdge q u)
    (Q : SSet.QCat.{u})
    (fHat : pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι q ⟶ Q.obj)
    (hlast : ∀ w : (pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι q) _⦋1⦌,
      q.app (op ⦋1⦌)
        ((pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι q).app (op ⦋1⦌) w) =
        SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n) →
      IsCoCartesianEdge q
        ((pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι q).app (op ⦋1⦌) w) →
      EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w))) :
    ∃ lHat : E ⟶ Q.obj,
      pullback.snd (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι q ≫ lHat = fHat := by
  let Λ := SSet.horn.{u} (n + 2) (Fin.last (n + 2))
  let H := pullback Λ.ι q
  let j : H ⟶ E := pullback.snd Λ.ι q
  let S_const : SSet.Subcomplex E :=
    { obj := fun U ↦ { x : E.obj U |
        ∀ a : Fin (U.unop.len + 1),
          ((SSet.stdSimplex.objEquiv (q.app U x)).toOrderHom a).val ≠ n + 1 }
      map := fun {_U _V} φ x hx a ↦ by
        have hnat := NatTrans.naturality_apply q φ x
        rw [hnat]
        exact hx (φ.unop.toOrderHom a) }
  have hS_epi : ∀ {a d : ℕ} (f : ⦋a⦌ ⟶ ⦋d⦌) [Epi f] (y : E _⦋d⦌),
      E.map f.op y ∈ S_const.obj (op ⦋a⦌) → y ∈ S_const.obj (op ⦋d⦌) := by
    intro a d f hf y hy j0
    obtain ⟨t, ht⟩ := SimplexCategory.epi_iff_surjective.1 hf j0
    have hnat := NatTrans.naturality_apply q f.op y
    have ht_ne := hy t
    rw [hnat] at ht_ne
    change ((SSet.stdSimplex.objEquiv (q.app (op ⦋d⦌) y)).toOrderHom (f.toOrderHom t)).val ≠ n + 1
      at ht_ne
    rwa [ht] at ht_ne
  let θ : E ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[n + 2] : SSet.{u}) :=
    (q ▷ (Δ[1] : SSet.{u})) ≫ thetaRight.{u} n
  have hθ0 : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U),
      θ.app U (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 0)) = q.app U x :=
    fun x ↦ thetaRight_at_zero n (q.app _ x)
  have hθS : ∀ {U : SimplexCategoryᵒᵖ} (x : E.obj U), x ∈ S_const.obj U →
      ∀ (ε : (Δ[1] : SSet.{u}).obj U), θ.app U (x, ε) = q.app U x :=
    fun x hx ε ↦ thetaRight_of_ne_nSucc n (q.app _ x) hx ε
  obtain ⟨H_E, hH_E_q, hH_E_0, hH_E_S, hH_E_co⟩ :=
    exists_coCartesian_homotopy_lift_rel q hcoCart S_const hS_epi θ hθ0 hθS
  let i1 : E ⟶ E ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 E) (SSet.const stdSimplex1Vertex1)
  let ρ_to_Λ : E ⟶ (Λ : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦
        ⟨(thetaRight.{u} n).app U
          (q.app U x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)),
         thetaRight_at_one_mem_horn n (q.app U x)⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
        exact NatTrans.naturality_apply θ φ
          ((x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ 1)) :
            (E ⊗ (Δ[1] : SSet.{u})).obj U) }
  let ρ : E ⟶ H :=
    pullback.lift ρ_to_Λ (i1 ≫ H_E) (by
      rw [Category.assoc, hH_E_q]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl)
  let swapH : (Δ[1] : SSet.{u}) ⊗ H ⟶ E ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _ ≫ j)
      (CartesianMonoidalCategory.fst _ _)
  let H_H_to_Λ : (Δ[1] : SSet.{u}) ⊗ H ⟶ (Λ : SSet.{u}) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ⟨(thetaRight.{u} n).app U (q.app U (j.app U p.2), p.1),
         thetaRight_mem_horn_of_mem n (q.app U (j.app U p.2)) (by
           have hcond := ConcreteCategory.congr_hom
             (NatTrans.congr_app (pullback.condition (f := Λ.ι) (g := q)) U) p.2
           change ((pullback.fst Λ.ι q).app U p.2).1 = q.app U (j.app U p.2) at hcond
           rw [← hcond]; exact ((pullback.fst Λ.ι q).app U p.2).2) p.1⟩
      naturality := fun U V φ ↦ by
        apply ConcreteCategory.hom_ext; intro p; apply Subtype.ext
        exact NatTrans.naturality_apply (swapH ≫ θ) φ p }
  let H_H : (Δ[1] : SSet.{u}) ⊗ H ⟶ H :=
    pullback.lift H_H_to_Λ (swapH ≫ H_E) (by
      rw [Category.assoc, hH_E_q]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p; rfl)
  have hH_H_0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫ H_H = 𝟙 H := by
    apply (cancel_mono j).1
    rw [Category.assoc, Category.id_comp]
    change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 H) ≫
      (H_H ≫ pullback.snd Λ.ι q) = j
    rw [pullback.lift_snd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    exact hH_E_0 (j.app U x)
  have hH_H_1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫ H_H = j ≫ ρ := by
    apply (cancel_mono j).1
    rw [Category.assoc, Category.assoc]
    change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 H) ≫
      (H_H ≫ pullback.snd Λ.ι q) = j ≫ (ρ ≫ pullback.snd Λ.ι q)
    rw [pullback.lift_snd, pullback.lift_snd]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x; rfl
  refine exists_extension_of_pointwise_equiv_homotopy_to_retract j Q fHat ρ (H_H ≫ fHat)
    (by rw [← Category.assoc, hH_H_0, Category.id_comp])
    (by rw [← Category.assoc, hH_H_1, Category.assoc]) ?_
  intro z
  let w : H _⦋1⦌ := H_H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
    H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
  change EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w))
  have hjw : j.app (op ⦋1⦌) w =
      H_E.app (op ⦋1⦌) (E.σ (0 : Fin 1) (j.app (op ⦋0⦌) z),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hH_snd : H_H ≫ j = swapH ≫ H_E := pullback.lift_snd _ _ _
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hH_snd
      (op ⦋1⦌)) ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) : ((Δ[1] : SSet.{u}) ⊗ H) _⦋1⦌)
    change j.app (op ⦋1⦌) w =
      H_E.app (op ⦋1⦌) (j.app (op ⦋1⦌) (H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) at h1
    rw [h1, NatTrans.naturality_apply j (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z]
    have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext t; fin_cases t <;> rfl
    rw [hconst_eq]; rfl
  by_cases hval : ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) z))).toOrderHom 0).val = n + 1
  · refine hlast w ?_ ?_
    · rw [hjw]
      have hq := ConcreteCategory.congr_hom (NatTrans.congr_app hH_E_q (op ⦋1⦌))
        ((E.σ (0 : Fin 1) (j.app (op ⦋0⦌) z), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :
          (E ⊗ (Δ[1] : SSet.{u})) _⦋1⦌)
      change q.app (op ⦋1⦌) (H_E.app (op ⦋1⦌) _) =
        (thetaRight.{u} n).app (op ⦋1⦌) (q.app (op ⦋1⦌) (E.σ (0 : Fin 1) (j.app (op ⦋0⦌) z)),
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) at hq
      rw [hq]
      have hnat_q : q.app (op ⦋1⦌) (E.σ (0 : Fin 1) (j.app (op ⦋0⦌) z)) =
          (Δ[n + 2] : SSet.{u}).map (SimplexCategory.σ (0 : Fin 1)).op (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) :=
        NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op (j.app (op ⦋0⦌) z)
      rw [hnat_q]
      apply SSet.stdSimplex.ext; intro a; apply Fin.ext
      fin_cases a
      · change (if (0 : Fin 2) = 1 ∧ ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) z))).toOrderHom 0).val = n + 1 then
            (Fin.last (n + 2) : Fin (n + 3)) else (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) z))).toOrderHom 0).val = n + 1
        simp; exact hval
      · change (if (1 : Fin 2) = 1 ∧ ((SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) z))).toOrderHom 0).val = n + 1 then
            (Fin.last (n + 2) : Fin (n + 3)) else (SSet.stdSimplex.objEquiv (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) z))).toOrderHom 0).val = n + 2
        split_ifs with h
        · rfl
        · exact absurd ⟨rfl, hval⟩ h
    · rw [hjw]
      exact hH_E_co (j.app (op ⦋0⦌) z)
  · have hz_S : E.σ (0 : Fin 1) (j.app (op ⦋0⦌) z) ∈ S_const.obj (op ⦋1⦌) := by
      intro a
      change ((SSet.stdSimplex.objEquiv (q.app (op ⦋1⦌) (E.map (SimplexCategory.σ (0 : Fin 1)).op (j.app (op ⦋0⦌) z)))).toOrderHom a).val ≠ n + 1
      rw [NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op (j.app (op ⦋0⦌) z)]
      fin_cases a <;> exact hval
    have hj_eq : j.app (op ⦋1⦌) w =
        j.app (op ⦋1⦌) (H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) := by
      rw [hjw, hH_E_S _ hz_S, NatTrans.naturality_apply j (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z]
      have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        ext t; fin_cases t <;> rfl
      rw [hconst_eq]; rfl
    have hinj : Function.Injective (j.app (op ⦋1⦌)) :=
      (mono_iff_injective (j.app (op ⦋1⦌))).1 inferInstance
    have hw : w = H.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z := hinj hj_eq
    rw [hw, NatTrans.naturality_apply fHat (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z]
    have : SSet.Quasicategory Q.obj := Q.property
    exact edgeIsEquivalence_of_degenerate (fHat.app (op ⦋0⦌) z)

private lemma isCoCartesianEdge_op_comp_iso {E B B' : SSet.{u}} (q : E ⟶ B) (eIso : B.op ≅ B')
    {u : E.op _⦋1⦌} (hu : IsCartesianEdge q (SSet.opObjEquiv u)) :
    IsCoCartesianEdge (SSet.opFunctor.map q ≫ eIso.hom) u := by
  unfold IsCoCartesianEdge
  have hpb : IsPullback (SSet.opFunctor.map (SSet.opFunctor.map q ≫ eIso.hom))
      (SSet.opFunctorCompOpFunctorIso.app E).hom
      (SSet.opFunctor.map eIso.inv ≫ (SSet.opFunctorCompOpFunctorIso.app B).hom) q := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (SSet.opFunctor.map eIso.hom),
        ← Functor.map_comp, eIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (SSet.opFunctorCompOpFunctorIso.hom.naturality q).symm
  exact IsCartesianEdge.of_pullback hpb hu

private lemma isCartesianEdge_of_op_comp_iso {E B B' : SSet.{u}} (q : E ⟶ B) (eIso : B.op ≅ B')
    {u : E.op _⦋1⦌} (hu : IsCoCartesianEdge (SSet.opFunctor.map q ≫ eIso.hom) u) :
    IsCartesianEdge q (SSet.opObjEquiv u) := by
  unfold IsCoCartesianEdge at hu
  have hpb : IsPullback q
      (SSet.opFunctorCompOpFunctorIso.app E).inv
      ((SSet.opFunctorCompOpFunctorIso.app B).inv ≫ SSet.opFunctor.map eIso.hom)
      (SSet.opFunctor.map (SSet.opFunctor.map q ≫ eIso.hom)) := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [Functor.map_comp, ← Category.assoc]
    have hnat := (SSet.opFunctorCompOpFunctorIso.inv.naturality q).symm
    exact congrArg (· ≫ SSet.opFunctor.map eIso.hom) hnat
  exact IsCartesianEdge.of_pullback hpb hu

/-- **General Cartesian left-horn extension** (exact dual of
`coCartesianFibration_rightHorn_ext_of_lastEdge_equiv` via `SSet.opFunctor`):
for any Cartesian fibration `q : E ⟶ Δ[n + 2]`, any quasicategory `Q`, and any map
`fHat : pullback Λ[n + 2, 0].ι q ⟶ Q.obj` that sends every `q`-Cartesian edge lying over
`stdSimplexEdgeZeroOne n = (0 → 1)` to an equivalence in `Q.obj`, `fHat` extends strictly
to `lHat : E ⟶ Q.obj`. -/
theorem cartesianFibration_leftHorn_ext_of_firstEdge_equiv
    (n : ℕ) {E : SSet.{u}} (q : E ⟶ (Δ[n + 2] : SSet.{u})) [SSet.InnerFibration q]
    (hCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (y : E _⦋0⦌),
      q.app (op ⦋0⦌) y = (Δ[n + 2] : SSet.{u}).δ 0 e →
      ∃ u : E _⦋1⦌, q.app (op ⦋1⦌) u = e ∧ E.δ 0 u = y ∧ IsCartesianEdge q u)
    (Q : SSet.QCat.{u})
    (fHat : pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q ⟶ Q.obj)
    (hfirst : ∀ w : (pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q) _⦋1⦌,
      q.app (op ⦋1⦌)
        ((pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q).app (op ⦋1⦌) w) =
        SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n) →
      IsCartesianEdge q
        ((pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q).app (op ⦋1⦌) w) →
      EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w))) :
    ∃ lHat : E ⟶ Q.obj,
      pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q ≫ lHat = fHat := by
  let eΔ : ((Δ[n + 2] : SSet.{u}).op : SSet.{u}) ≅ (Δ[n + 2] : SSet.{u}) :=
    SSet.stdSimplex.opIso (SimplexCategory.mk (n + 2))
  let eH : ((SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).op : SSet.{u}) ≅
      SSet.horn.{u} (n + 2) (Fin.last (n + 2)) :=
    hornOpIso (n + 2) (0 : Fin (n + 3))
  let qOp : E.op ⟶ (Δ[n + 2] : SSet.{u}) := SSet.opFunctor.map q ≫ eΔ.hom
  have : SSet.InnerFibration (SSet.opFunctor.map q) := innerFibration_opFunctor q
  have : SSet.InnerFibration qOp := by
    let eArr : Arrow.mk qOp ≅ Arrow.mk (SSet.opFunctor.{u}.map q) :=
      Arrow.isoMk (Iso.refl E.op) eΔ.symm (by simp [qOp])
    exact ⟨(SSet.innerFibrations.{u}.arrow_mk_iso_iff eArr).mpr SSet.InnerFibration.mem⟩
  have hqOp_coCart : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (x : E.op _⦋0⦌),
      qOp.app (op ⦋0⦌) x = (Δ[n + 2] : SSet.{u}).δ 1 e →
      ∃ u : E.op _⦋1⦌, qOp.app (op ⦋1⦌) u = e ∧ E.op.δ 1 u = x ∧ IsCoCartesianEdge qOp u := by
    intro e x hx
    let e_orig : (Δ[n + 2] : SSet.{u}) _⦋1⦌ := SSet.opObjEquiv (eΔ.inv.app (op ⦋1⦌) e)
    let y_orig : E _⦋0⦌ := SSet.opObjEquiv x
    have hqy : q.app (op ⦋0⦌) y_orig = (Δ[n + 2] : SSet.{u}).δ 0 e_orig := by
      have h1 : (SSet.opFunctor.map q).app (op ⦋0⦌) x =
          eΔ.inv.app (op ⦋0⦌) ((Δ[n + 2] : SSet.{u}).δ 1 e) := by
        have hinv := congrArg (eΔ.inv.app (op ⦋0⦌)) hx
        have hcancel : eΔ.inv.app (op ⦋0⦌) (qOp.app (op ⦋0⦌) x) =
            (SSet.opFunctor.map q).app (op ⦋0⦌) x := by
          change (SSet.opFunctor.map q ≫ eΔ.hom ≫ eΔ.inv).app (op ⦋0⦌) x = _
          rw [eΔ.hom_inv_id, Category.comp_id]
        rw [← hcancel]; exact hinv
      have hnat := NatTrans.naturality_apply eΔ.inv (SimplexCategory.δ (1 : Fin 2)).op e
      change (SSet.opFunctor.map q).app (op ⦋0⦌) x =
          eΔ.inv.app (op ⦋0⦌) ((Δ[n + 2] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e) at h1
      rw [hnat] at h1
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by ext a; fin_cases a; rfl
      have h2 := congrArg SSet.opObjEquiv h1
      change q.app (op ⦋0⦌) y_orig =
        (Δ[n + 2] : SSet.{u}).map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op e_orig at h2
      rw [hrev] at h2; exact h2
    obtain ⟨u_orig, hu_q, hu_d0, hu_cart⟩ := hCart e_orig y_orig hqy
    let u : E.op _⦋1⦌ := SSet.opObjEquiv.symm u_orig
    refine ⟨u, ?_, ?_, isCoCartesianEdge_op_comp_iso q eΔ (by simpa [u] using hu_cart)⟩
    · change eΔ.hom.app (op ⦋1⦌) (SSet.opObjEquiv.symm (q.app (op ⦋1⦌) u_orig)) = e
      rw [hu_q]; dsimp only [e_orig]; rw [Equiv.symm_apply_apply]
      change (eΔ.inv ≫ eΔ.hom).app (op ⦋1⦌) e = e
      rw [eΔ.inv_hom_id]; rfl
    · apply SSet.opObjEquiv.injective
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by ext a; fin_cases a; rfl
      change E.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op u_orig = y_orig
      rw [hrev]; exact hu_d0
  let H0 := pullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q
  let Hlast := pullback (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι qOp
  have hpbOp : IsPullback (SSet.opFunctor.map (pullback.fst (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q))
      (SSet.opFunctor.map (pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q))
      (SSet.opFunctor.map (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι)
      (SSet.opFunctor.map q) :=
    (IsPullback.of_hasPullback (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q).map SSet.opFunctor.{u}
  let ePull : H0.op ≅ Hlast :=
    { hom := pullback.lift
        (SSet.opFunctor.map (pullback.fst _ q) ≫ eH.hom)
        (SSet.opFunctor.map (pullback.snd _ q))
        (by
          have hι : eH.hom ≫ (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι =
              SSet.opFunctor.map (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι ≫ eΔ.hom :=
            hornOpIso_hom_comp_inclusion (n + 2) (0 : Fin (n + 3))
          rw [Category.assoc, hι, ← Category.assoc, ← Functor.map_comp, pullback.condition,
              Functor.map_comp, Category.assoc])
      inv := hpbOp.lift
        (pullback.fst _ qOp ≫ eH.inv)
        (pullback.snd _ qOp)
        (by
          have hι : eH.inv ≫ SSet.opFunctor.map (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι =
              (SSet.horn.{u} (n + 2) (Fin.last (n + 2))).ι ≫ eΔ.inv :=
            hornOpIso_inv_comp_inclusion (n + 2) (0 : Fin (n + 3))
          rw [Category.assoc, hι, ← Category.assoc, pullback.condition, Category.assoc]
          dsimp only [qOp]
          rw [Category.assoc,
              eΔ.hom_inv_id, Category.comp_id])
      hom_inv_id := by
        apply hpbOp.hom_ext
        · rw [Category.assoc, hpbOp.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, eH.hom_inv_id]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · rw [Category.assoc, hpbOp.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hpbOp.lift_fst,
              Category.assoc, eH.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, hpbOp.lift_snd, Category.id_comp] }
  let fHatOp : Hlast ⟶ (opQCat Q).obj := ePull.inv ≫ SSet.opFunctor.map fHat
  obtain ⟨lHatOp, hlHatOp⟩ :=
    coCartesianFibration_rightHorn_ext_of_lastEdge_equiv n qOp hqOp_coCart (opQCat Q) fHatOp (by
      intro w hqw hcow
      let w0 : H0 _⦋1⦌ := SSet.opObjEquiv (ePull.inv.app (op ⦋1⦌) w)
      have hw0_snd : (pullback.snd _ q).app (op ⦋1⦌) w0 =
          SSet.opObjEquiv ((pullback.snd _ qOp).app (op ⦋1⦌) w) := by
        have h1_snd : ePull.inv ≫ SSet.opFunctor.map (pullback.snd _ q) = pullback.snd _ qOp :=
          hpbOp.lift_snd _ _ _
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h1_snd (op ⦋1⦌)) w
        exact congrArg SSet.opObjEquiv h1
      have hw0_q : q.app (op ⦋1⦌) ((pullback.snd _ q).app (op ⦋1⦌) w0) =
          SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n) := by
        rw [hw0_snd]
        have h1 : (SSet.opFunctor.map q).app (op ⦋1⦌) ((pullback.snd _ qOp).app (op ⦋1⦌) w) =
            eΔ.inv.app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n)) := by
          have hinv := congrArg (eΔ.inv.app (op ⦋1⦌)) hqw
          have hcancel : eΔ.inv.app (op ⦋1⦌) (qOp.app (op ⦋1⦌) ((pullback.snd _ qOp).app (op ⦋1⦌) w)) =
              (SSet.opFunctor.map q).app (op ⦋1⦌) ((pullback.snd _ qOp).app (op ⦋1⦌) w) := by
            change (SSet.opFunctor.map q ≫ eΔ.hom ≫ eΔ.inv).app (op ⦋1⦌) _ = _
            rw [eΔ.hom_inv_id, Category.comp_id]
          rw [← hcancel]; exact hinv
        have h2 := congrArg SSet.opObjEquiv h1
        change q.app (op ⦋1⦌) (SSet.opObjEquiv ((pullback.snd _ qOp).app (op ⦋1⦌) w)) =
          SSet.opObjEquiv (eΔ.inv.app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n))) at h2
        rw [h2]
        apply SSet.stdSimplex.ext; intro a; apply Fin.ext
        fin_cases a
        · change (Fin.rev (⟨n + 1 + 1, by omega⟩ : Fin (n + 3))).val = 0
          simp [Fin.rev]
        · change (Fin.rev (⟨n + 1 + 0, by omega⟩ : Fin (n + 3))).val = 1
          simp [Fin.rev]
      have hw0_cart : IsCartesianEdge q ((pullback.snd _ q).app (op ⦋1⦌) w0) := by
        rw [hw0_snd]
        exact isCartesianEdge_of_op_comp_iso q eΔ hcow
      have : SSet.Quasicategory Q.obj := Q.property
      have heq0 : EdgeIsEquivalence (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w0)) :=
        hfirst w0 hw0_q hw0_cart
      have heq_op : EdgeIsEquivalence (edgeOp (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w0))) :=
        heq0.op
      have hsrc : (opQCat Q).obj.δ 1 (fHatOp.app (op ⦋1⦌) w) = Q.obj.δ 0 (fHat.app (op ⦋1⦌) w0) := by
        have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
            SimplexCategory.δ (0 : Fin 2) := by ext a; fin_cases a; rfl
        change Q.obj.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op
            (fHat.app (op ⦋1⦌) w0) = _
        rw [hrev]; rfl
      have htgt : (opQCat Q).obj.δ 0 (fHatOp.app (op ⦋1⦌) w) = Q.obj.δ 1 (fHat.app (op ⦋1⦌) w0) := by
        have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
            SimplexCategory.δ (1 : Fin 2) := by ext a; fin_cases a; rfl
        change Q.obj.map (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op
            (fHat.app (op ⦋1⦌) w0) = _
        rw [hrev]; rfl
      have hcast : SSet.Edge.castEndpoints hsrc htgt
          (edgeOp (SSet.Edge.mk' (fHat.app (op ⦋1⦌) w0))) =
          SSet.Edge.mk' (fHatOp.app (op ⦋1⦌) w) := by
        apply SSet.Edge.ext
        rw [SSet.Edge.castEndpoints_edge]
        rfl
      rw [← hcast]
      exact heq_op.castEndpoints hsrc htgt)
  let lHatOp' : E.op ⟶ Q.obj.op := lHatOp
  let lHat : E ⟶ Q.obj :=
    SSet.opFunctorCompOpFunctorIso.inv.app E ≫
      SSet.opFunctor.map lHatOp' ≫
      SSet.opFunctorCompOpFunctorIso.hom.app Q.obj
  refine ⟨lHat, ?_⟩
  dsimp only [lHat]
  have hnat_snd : pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q ≫
      SSet.opFunctorCompOpFunctorIso.inv.app E =
      SSet.opFunctorCompOpFunctorIso.inv.app H0 ≫
        SSet.opFunctor.map (SSet.opFunctor.map (pullback.snd (SSet.horn.{u} (n + 2) (0 : Fin (n + 3))).ι q)) :=
    (SSet.opFunctorCompOpFunctorIso.inv.naturality (pullback.snd _ q)).symm
  rw [← Category.assoc, hnat_snd, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map (pullback.snd _ q))),
      ← Functor.map_comp]
  have hfac : SSet.opFunctor.map (pullback.snd _ q) ≫ lHatOp' = SSet.opFunctor.map fHat := by
    have h1 : ePull.hom ≫ pullback.snd _ qOp = SSet.opFunctor.map (pullback.snd _ q) :=
      pullback.lift_snd _ _ _
    rw [← h1, Category.assoc, hlHatOp]
    dsimp only [fHatOp]
    rw [← Category.assoc, ePull.hom_inv_id, Category.id_comp]
  have hnat_f : SSet.opFunctorCompOpFunctorIso.inv.app H0 ≫
      SSet.opFunctor.map (SSet.opFunctor.map fHat) =
      fHat ≫ SSet.opFunctorCompOpFunctorIso.inv.app Q.obj :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality fHat
  rw [hfac, ← Category.assoc, hnat_f, Category.assoc,
      Iso.inv_hom_id_app]
  exact Category.comp_id fHat

end GeneralOuterHornExtensions

/-! ## Section 3: Pullback Stability of Lifts & General `hext₁` Discharge -/

section GeneralMarkedSourceHornDischarge

private lemma isCoCartesianEdge_of_pullback {P X Y Z : SSet.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsPullback fst snd f g) {u : P _⦋1⦌}
    (hu : IsCoCartesianEdge g (snd.app (op ⦋1⦌) u)) :
    IsCoCartesianEdge fst u := by
  unfold IsCoCartesianEdge at hu ⊢
  exact IsCartesianEdge.of_pullback (hpb.map SSet.opFunctor) hu

/-- Pullback stability of `p`-coCartesian lifts along any base change `g : B' ⟶ B`. -/
theorem pullback_fst_exists_coCartesian_lift {E B B' : SSet.{u}} (p : E ⟶ B)
    (hcoCart : ∀ (e : B _⦋1⦌) (v : E _⦋0⦌),
      p.app (op ⦋0⦌) v = B.δ 1 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 1 u = v ∧ IsCoCartesianEdge p u)
    (g : B' ⟶ B) :
    ∀ (e' : B' _⦋1⦌) (v' : (pullback g p) _⦋0⦌),
      (pullback.fst g p).app (op ⦋0⦌) v' = B'.δ 1 e' →
      ∃ u' : (pullback g p) _⦋1⦌,
        (pullback.fst g p).app (op ⦋1⦌) u' = e' ∧
        (pullback g p).δ 1 u' = v' ∧
        IsCoCartesianEdge (pullback.fst g p) u' := by
  intro e' v' hv'
  have hpx : p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) v') = B.δ 1 (g.app (op ⦋1⦌) e') := by
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := g) (g := p)) (op ⦋0⦌)) v'
    change g.app (op ⦋0⦌) ((pullback.fst g p).app (op ⦋0⦌) v') =
      p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) v') at hcond
    rw [← hcond, hv']
    exact NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 2)).op e'
  obtain ⟨uE, huE_p, huE_d1, huE_co⟩ := hcoCart (g.app (op ⦋1⦌) e') ((pullback.snd g p).app (op ⦋0⦌) v') hpx
  let uMor : (Δ[1] : SSet.{u}) ⟶ pullback g p :=
    pullback.lift (SSet.yonedaEquiv.symm e') (SSet.yonedaEquiv.symm uE) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact huE_p.symm)
  let u' : (pullback g p) _⦋1⦌ := SSet.yonedaEquiv uMor
  have hu'_fst : (pullback.fst g p).app (op ⦋1⦌) u' = e' := by
    change SSet.yonedaEquiv (uMor ≫ pullback.fst g p) = e'
    dsimp only [uMor]
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  have hu'_snd : (pullback.snd g p).app (op ⦋1⦌) u' = uE := by
    change SSet.yonedaEquiv (uMor ≫ pullback.snd g p) = uE
    dsimp only [uMor]
    rw [pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨u', hu'_fst, ?_, isCoCartesianEdge_of_pullback (IsPullback.of_hasPullback g p) (hu'_snd ▸ huE_co)⟩
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (pullback.fst g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (1 : Fin 2)).op u') = _
    rw [NatTrans.naturality_apply (pullback.fst g p) (SimplexCategory.δ (1 : Fin 2)).op u', hu'_fst]
    exact hv'.symm
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (pullback.snd g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (1 : Fin 2)).op u') = _
    rw [NatTrans.naturality_apply (pullback.snd g p) (SimplexCategory.δ (1 : Fin 2)).op u', hu'_snd]
    exact huE_d1

/-- Pullback stability of `p`-Cartesian lifts along any base change `g : B' ⟶ B`. -/
theorem pullback_fst_exists_cartesian_lift {E B B' : SSet.{u}} (p : E ⟶ B)
    (hCart : ∀ (e : B _⦋1⦌) (v : E _⦋0⦌),
      p.app (op ⦋0⦌) v = B.δ 0 e →
      ∃ u : E _⦋1⦌, p.app (op ⦋1⦌) u = e ∧ E.δ 0 u = v ∧ IsCartesianEdge p u)
    (g : B' ⟶ B) :
    ∀ (e' : B' _⦋1⦌) (v' : (pullback g p) _⦋0⦌),
      (pullback.fst g p).app (op ⦋0⦌) v' = B'.δ 0 e' →
      ∃ u' : (pullback g p) _⦋1⦌,
        (pullback.fst g p).app (op ⦋1⦌) u' = e' ∧
        (pullback g p).δ 0 u' = v' ∧
        IsCartesianEdge (pullback.fst g p) u' := by
  intro e' v' hv'
  have hpx : p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) v') = B.δ 0 (g.app (op ⦋1⦌) e') := by
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := g) (g := p)) (op ⦋0⦌)) v'
    change g.app (op ⦋0⦌) ((pullback.fst g p).app (op ⦋0⦌) v') =
      p.app (op ⦋0⦌) ((pullback.snd g p).app (op ⦋0⦌) v') at hcond
    rw [← hcond, hv']
    exact NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op e'
  obtain ⟨uE, huE_p, huE_d0, huE_cart⟩ := hCart (g.app (op ⦋1⦌) e') ((pullback.snd g p).app (op ⦋0⦌) v') hpx
  let uMor : (Δ[1] : SSet.{u}) ⟶ pullback g p :=
    pullback.lift (SSet.yonedaEquiv.symm e') (SSet.yonedaEquiv.symm uE) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact huE_p.symm)
  let u' : (pullback g p) _⦋1⦌ := SSet.yonedaEquiv uMor
  have hu'_fst : (pullback.fst g p).app (op ⦋1⦌) u' = e' := by
    change SSet.yonedaEquiv (uMor ≫ pullback.fst g p) = e'
    dsimp only [uMor]
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  have hu'_snd : (pullback.snd g p).app (op ⦋1⦌) u' = uE := by
    change SSet.yonedaEquiv (uMor ≫ pullback.snd g p) = uE
    dsimp only [uMor]
    rw [pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨u', hu'_fst, ?_, IsCartesianEdge.of_pullback (IsPullback.of_hasPullback g p) (hu'_snd ▸ huE_cart)⟩
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (pullback.fst g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (0 : Fin 2)).op u') = _
    rw [NatTrans.naturality_apply (pullback.fst g p) (SimplexCategory.δ (0 : Fin 2)).op u', hu'_fst]
    exact hv'.symm
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (pullback.snd g p).app (op ⦋0⦌) ((pullback g p).map (SimplexCategory.δ (0 : Fin 2)).op u') = _
    rw [NatTrans.naturality_apply (pullback.snd g p) (SimplexCategory.δ (0 : Fin 2)).op u', hu'_snd]
    exact huE_d0

private lemma quasicategory_of_innerFibration {X Y : SSet.{u}} (q : X ⟶ Y)
    [SSet.InnerFibration q] [SSet.Quasicategory Y] : SSet.Quasicategory X := by
  refine ⟨fun n i σ₀ h₀ hₙ ↦ ?_⟩
  obtain ⟨τY, hτY⟩ := SSet.Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ q)
  have hlp : HasLiftingProperty (SSet.horn.{u} (n + 2) i).ι q :=
    (SSet.innerFibration_iff q).mp inferInstance _
      (SSet.innerHornInclusions.intro i h₀ hₙ)
  have hsq : CommSq σ₀ (SSet.horn (n + 2) i).ι q τY := ⟨hτY⟩
  have : hsq.HasLift := hlp.sq_hasLift hsq
  exact ⟨hsq.lift, hsq.fac_left.symm⟩

private lemma stdSimplex0_edgeIsEquivalence {x y : (Δ[0] : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge x y) :
    letI : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory 0
    EdgeIsEquivalence e := by
  let : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory 0
  have hxy : x = y := by
    apply SSet.stdSimplex.ext; intro t
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  subst hxy
  have he : e = SSet.Edge.id x := by
    apply SSet.Edge.ext; apply SSet.stdSimplex.ext; intro t
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  rw [he]
  exact edgeIsEquivalence_id x

private lemma edgeIsEquivalence_map_mk' {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (m : X ⟶ Y) {z : X _⦋1⦌} (hz : EdgeIsEquivalence (SSet.Edge.mk' z)) :
    EdgeIsEquivalence (SSet.Edge.mk' (m.app (op ⦋1⦌) z)) := by
  have hsrc : Y.δ 1 (m.app (op ⦋1⦌) z) = m.app (op ⦋0⦌) (X.δ 1 z) :=
    (NatTrans.naturality_apply m (SimplexCategory.δ (1 : Fin 2)).op z).symm
  have htgt : Y.δ 0 (m.app (op ⦋1⦌) z) = m.app (op ⦋0⦌) (X.δ 0 z) :=
    (NatTrans.naturality_apply m (SimplexCategory.δ (0 : Fin 2)).op z).symm
  have hcast : SSet.Edge.castEndpoints hsrc htgt ((SSet.Edge.mk' z).map m) =
      SSet.Edge.mk' (m.app (op ⦋1⦌) z) := by
    apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
  rw [← hcast]
  exact (hz.map m).castEndpoints hsrc htgt

private lemma pStarProdEquiv_specialRightHornEdge_eval'
    {E B Q : SSet.{u}} (p : E ⟶ B) (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p Q)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ pStarProdProj p Q = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (u : (pStarProd p Q) _⦋1⦌) (hspec : specialRightHornEdge f = u)
    (e : B _⦋1⦌) (he : (pStarProdProj p Q).app (op ⦋1⦌) u = e)
    (w : (pullback (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)) _⦋1⦌)
    (hw : (pullback.fst g p).app (op ⦋1⦌)
      ((pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p)).app (op ⦋1⦌) w) =
      SSet.yonedaEquiv (stdSimplexEdgeLastTwo.{u} n)) :
    ∃ w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌,
      ((pullbackCompIso p (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
        pStarProdEquiv p Q ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩).app (op ⦋1⦌) w =
      (pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)
        ⟨SSet.yonedaEquiv.symm u, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact he⟩).app (op ⦋1⦌) w_e := by
  let Λ := SSet.horn.{u} (n + 2) (Fin.last (n + 2))
  have htrail_ι : specialRightHornTrailingEdge.{u} n ≫ Λ.ι = stdSimplexEdgeLastTwo.{u} n := rfl
  have hedge_g : stdSimplexEdgeLastTwo.{u} n ≫ g = SSet.yonedaEquiv.symm e := by
    rw [← htrail_ι, Category.assoc, ← hcomm, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (congrArg ((pStarProdProj p Q).app (op ⦋1⦌)) hspec).trans he
  let j : pullback Λ.ι (pullback.fst g p) ⟶ pullback g p := pullback.snd Λ.ι (pullback.fst g p)
  have hw_mor : SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.fst g p =
      stdSimplexEdgeLastTwo.{u} n := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hw
  let w_e_mor : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.yonedaEquiv.symm e) p :=
    pullback.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.snd g p)
      (by rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc, hw_mor, hedge_g])
  let w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌ := SSet.yonedaEquiv w_e_mor
  refine ⟨w_e, ?_⟩
  have hnat := pStarProdEquiv_natural p Q (specialRightHornTrailingEdge.{u} n)
    (by rw [← Category.assoc, htrail_ι, hedge_g]) ⟨f, hcomm⟩
  have hu_sub : (⟨specialRightHornTrailingEdge.{u} n ≫ f, by
      rw [Category.assoc, hcomm, ← Category.assoc, htrail_ι, hedge_g]⟩ :
      { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q // a ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm e }) =
    ⟨SSet.yonedaEquiv.symm u, by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he⟩ := by
    apply Subtype.ext
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact hspec
  rw [hu_sub] at hnat
  have hlift_eq : w_e_mor ≫ pullback.lift
      (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialRightHornTrailingEdge.{u} n)
      (pullback.snd (SSet.yonedaEquiv.symm e) p)
      (by rw [Category.assoc, ← Category.assoc (specialRightHornTrailingEdge.{u} n),
              htrail_ι, hedge_g, pullback.condition]) =
      SSet.yonedaEquiv.symm w ≫ (pullbackCompIso p Λ.ι g).inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      dsimp only [w_e_mor]
      rw [pullback.lift_fst, Category.id_comp]
      apply (cancel_mono Λ.ι).1
      rw [htrail_ι, Category.assoc, Category.assoc]
      have hinv_fst : (pullbackCompIso p Λ.ι g).inv ≫ pullback.fst (Λ.ι ≫ g) p =
          pullback.fst Λ.ι (pullback.fst g p) := pullback.lift_fst _ _ _
      rw [← Category.assoc ((pullbackCompIso p Λ.ι g).inv), hinv_fst, pullback.condition,
          ← Category.assoc]
      have hwj : SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) = SSet.yonedaEquiv.symm w ≫ j := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change stdSimplexEdgeLastTwo n = (SSet.yonedaEquiv.symm w ≫ j) ≫ pullback.fst g p
      rw [← hwj]; exact hw_mor.symm
    · rw [Category.assoc, pullback.lift_snd]
      dsimp only [w_e_mor]
      rw [pullback.lift_snd, Category.assoc]
      have hinv_snd : (pullbackCompIso p Λ.ι g).inv ≫ pullback.snd (Λ.ι ≫ g) p =
          pullback.snd Λ.ι (pullback.fst g p) ≫ pullback.snd g p := pullback.lift_snd _ _ _
      rw [hinv_snd, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h1 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫
    pStarProdEquiv p Q (Λ.ι ≫ g) ⟨f, hcomm⟩)) hlift_eq
  simp only [Category.assoc, SSet.yonedaEquiv_comp] at h1
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1]
  change SSet.yonedaEquiv (w_e_mor ≫ _ ≫ pStarProdEquiv p Q (Λ.ι ≫ g) ⟨f, hcomm⟩) = _
  rw [← hnat]
  rfl

private lemma pStarProdEquiv_specialLeftHornEdge_eval'
    {E B Q : SSet.{u}} (p : E ⟶ B) (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p Q)
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ pStarProdProj p Q = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (u : (pStarProd p Q) _⦋1⦌) (hspec : specialLeftHornEdge f = u)
    (e : B _⦋1⦌) (he : (pStarProdProj p Q).app (op ⦋1⦌) u = e)
    (w : (pullback (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)) _⦋1⦌)
    (hw : (pullback.fst g p).app (op ⦋1⦌)
      ((pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p)).app (op ⦋1⦌) w) =
      SSet.yonedaEquiv (stdSimplexEdgeZeroOne.{u} n)) :
    ∃ w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌,
      ((pullbackCompIso p (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
        pStarProdEquiv p Q ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩).app (op ⦋1⦌) w =
      (pStarProdEquiv p Q (SSet.yonedaEquiv.symm e)
        ⟨SSet.yonedaEquiv.symm u, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact he⟩).app (op ⦋1⦌) w_e := by
  let Λ := SSet.horn.{u} (n + 2) (0 : Fin (n + 3))
  have hlead_ι : specialLeftHornLeadingEdge.{u} n ≫ Λ.ι = stdSimplexEdgeZeroOne.{u} n := rfl
  have hedge_g : stdSimplexEdgeZeroOne.{u} n ≫ g = SSet.yonedaEquiv.symm e := by
    rw [← hlead_ι, Category.assoc, ← hcomm, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (congrArg ((pStarProdProj p Q).app (op ⦋1⦌)) hspec).trans he
  let j : pullback Λ.ι (pullback.fst g p) ⟶ pullback g p := pullback.snd Λ.ι (pullback.fst g p)
  have hw_mor : SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.fst g p =
      stdSimplexEdgeZeroOne.{u} n := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hw
  let w_e_mor : (Δ[1] : SSet.{u}) ⟶ pullback (SSet.yonedaEquiv.symm e) p :=
    pullback.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) ≫ pullback.snd g p)
      (by rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc, hw_mor, hedge_g])
  let w_e : (pullback (SSet.yonedaEquiv.symm e) p) _⦋1⦌ := SSet.yonedaEquiv w_e_mor
  refine ⟨w_e, ?_⟩
  have hnat := pStarProdEquiv_natural p Q (specialLeftHornLeadingEdge.{u} n)
    (by rw [← Category.assoc, hlead_ι, hedge_g]) ⟨f, hcomm⟩
  have hu_sub : (⟨specialLeftHornLeadingEdge.{u} n ≫ f, by
      rw [Category.assoc, hcomm, ← Category.assoc, hlead_ι, hedge_g]⟩ :
      { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p Q // a ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm e }) =
    ⟨SSet.yonedaEquiv.symm u, by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he⟩ := by
    apply Subtype.ext
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact hspec
  rw [hu_sub] at hnat
  have hlift_eq : w_e_mor ≫ pullback.lift
      (pullback.fst (SSet.yonedaEquiv.symm e) p ≫ specialLeftHornLeadingEdge.{u} n)
      (pullback.snd (SSet.yonedaEquiv.symm e) p)
      (by rw [Category.assoc, ← Category.assoc (specialLeftHornLeadingEdge.{u} n),
              hlead_ι, hedge_g, pullback.condition]) =
      SSet.yonedaEquiv.symm w ≫ (pullbackCompIso p Λ.ι g).inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      dsimp only [w_e_mor]
      rw [pullback.lift_fst, Category.id_comp]
      apply (cancel_mono Λ.ι).1
      rw [hlead_ι, Category.assoc, Category.assoc]
      have hinv_fst : (pullbackCompIso p Λ.ι g).inv ≫ pullback.fst (Λ.ι ≫ g) p =
          pullback.fst Λ.ι (pullback.fst g p) := pullback.lift_fst _ _ _
      rw [← Category.assoc ((pullbackCompIso p Λ.ι g).inv), hinv_fst, pullback.condition,
          ← Category.assoc]
      have hwj : SSet.yonedaEquiv.symm (j.app (op ⦋1⦌) w) = SSet.yonedaEquiv.symm w ≫ j := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change stdSimplexEdgeZeroOne n = (SSet.yonedaEquiv.symm w ≫ j) ≫ pullback.fst g p
      rw [← hwj]; exact hw_mor.symm
    · rw [Category.assoc, pullback.lift_snd]
      dsimp only [w_e_mor]
      rw [pullback.lift_snd, Category.assoc]
      have hinv_snd : (pullbackCompIso p Λ.ι g).inv ≫ pullback.snd (Λ.ι ≫ g) p =
          pullback.snd Λ.ι (pullback.fst g p) ≫ pullback.snd g p := pullback.lift_snd _ _ _
      rw [hinv_snd, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h1 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫
    pStarProdEquiv p Q (Λ.ι ≫ g) ⟨f, hcomm⟩)) hlift_eq
  simp only [Category.assoc, SSet.yonedaEquiv_comp] at h1
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1]
  change SSet.yonedaEquiv (w_e_mor ≫ _ ≫ pStarProdEquiv p Q (Λ.ι ≫ g) ⟨f, hcomm⟩) = _
  rw [← hnat]
  rfl

/-- **General source-side marked right-horn extension (`hext₁`)**: for any comparison map
`φ : E₁ ⟶ E₂` over `B` from a coCartesian fibration `p₁ : E₁ ⟶ B` to a `LeftFibration`
`p₂ : E₂ ⟶ B`, any marked right-horn map `f : Λ[n + 2, n + 2] ⟶ vfMarkedPStarProd M p₁ Q.obj`
whose trailing edge is the precomposition of `pStarProdLiftOfRetraction p₂ Q.obj e y hy r`
admits a strict extension `lHat : pullback g p₁ ⟶ Q.obj`. -/
theorem coCartesianFibration_hext1_of_leftFibration_comparison
    {E₁ E₂ B : SSet.{u}} (p₁ : E₁ ⟶ B) (p₂ : E₂ ⟶ B)
    [SSet.InnerFibration p₁] [LeftFibration p₂]
    (hcoCart : ∀ (e : B _⦋1⦌) (v : E₁ _⦋0⦌),
      p₁.app (op ⦋0⦌) v = B.δ 1 e →
      ∃ u : E₁ _⦋1⦌, p₁.app (op ⦋1⦌) u = e ∧ E₁.δ 1 u = v ∧ IsCoCartesianEdge p₁ u)
    (M : EdgeMarking E₁) (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁)
    (hW : ∀ b : B _⦋0⦌,
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) M)
        (pullback.lift
          (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])))
    (Q : SSet.QCat.{u}) (e : B _⦋1⦌)
    (y : (pStarProd p₂ Q.obj) _⦋0⦌)
    (hy : (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.δ 0 e)
    (r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p₂)
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ (vfMarkedPStarProd M p₁ Q.obj : SSet.{u}))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ vfMarkedPStarProdProj M p₁ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspec : specialRightHornEdge f =
      (pStarProdPrecompToMarked M φ hφ Q.obj hW).app (op ⦋1⦌)
        (pStarProdLiftOfRetraction p₂ Q.obj e y hy r)) :
    ∃ lHat : pullback g p₁ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g p₁) ≫ lHat =
        (pullbackCompIso p₁ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv p₁ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
            ⟨f ≫ (vfMarkedPStarProd M p₁ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩ := by
  have : SSet.InnerFibration (pullback.fst g p₁) :=
    ⟨MorphismProperty.pullback_fst _ _ SSet.InnerFibration.mem⟩
  refine coCartesianFibration_rightHorn_ext_of_lastEdge_equiv n (pullback.fst g p₁)
    (pullback_fst_exists_coCartesian_lift p₁ hcoCart g) Q _ ?_
  intro w hw _
  let f₁ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd p₁ Q.obj :=
    f ≫ (vfMarkedPStarProd M p₁ Q.obj).ι
  let u₂ : (pStarProd p₂ Q.obj) _⦋1⦌ := pStarProdLiftOfRetraction p₂ Q.obj e y hy r
  let u₁ : (pStarProd p₁ Q.obj) _⦋1⦌ := (pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u₂
  have hspec₁ : specialRightHornEdge f₁ = u₁ := by
    have h1 := congrArg ((vfMarkedPStarProd M p₁ Q.obj).ι.app (op ⦋1⦌)) hspec
    have h2 : (vfMarkedPStarProd M p₁ Q.obj).ι.app (op ⦋1⦌)
        ((pStarProdPrecompToMarked M φ hφ Q.obj hW).app (op ⦋1⦌) u₂) = u₁ := by
      rfl
    exact h1.trans h2
  have hu₁_proj : (pStarProdProj p₁ Q.obj).app (op ⦋1⦌) u₁ = e := by
    change (pStarProdPrecomp φ hφ Q.obj ≫ pStarProdProj p₁ Q.obj).app (op ⦋1⦌) u₂ = e
    rw [pStarProdPrecomp_proj]
    exact pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r
  rcases pStarProdEquiv_specialRightHornEdge_eval' p₁ n f₁ g (by rw [Category.assoc]; exact hcomm)
      u₁ hspec₁ e hu₁_proj w hw with ⟨w_e, heval⟩
  rw [heval]
  let φ_e : pullback (SSet.yonedaEquiv.symm e) p₁ ⟶ pullback (SSet.yonedaEquiv.symm e) p₂ :=
    pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₁)
      (pullback.snd (SSet.yonedaEquiv.symm e) p₁ ≫ φ)
      (by rw [Category.assoc, hφ, pullback.condition])
  have hu₂_proj : SSet.yonedaEquiv.symm u₂ ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact pStarProdLiftOfRetraction_proj p₂ Q.obj e y hy r
  have hu₁_proj_mor : SSet.yonedaEquiv.symm u₁ ≫ pStarProdProj p₁ Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hu₁_proj
  have hu₁_adj : pStarProdEquiv p₁ Q.obj (SSet.yonedaEquiv.symm e)
      ⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ =
      φ_e ≫ r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2 := by
    have hu₁_mor : SSet.yonedaEquiv.symm u₁ = SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hsub : (⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₁ Q.obj // a ≫ pStarProdProj p₁ Q.obj = SSet.yonedaEquiv.symm e }) =
        ⟨SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj, by
          rw [Category.assoc, pStarProdPrecomp_proj, hu₂_proj]⟩ :=
      Subtype.ext hu₁_mor
    rw [hsub]
    have hnat1 := pStarProdEquiv_natural p₁ Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨pStarProdPrecomp φ hφ Q.obj, pStarProdPrecomp_proj φ hφ Q.obj⟩
    rw [hnat1]
    dsimp only [pStarProdPrecomp]
    rw [Equiv.apply_symm_apply]
    have hnat2 := pStarProdEquiv_natural p₂ Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨𝟙 (pStarProd p₂ Q.obj), Category.id_comp _⟩
    have hcomm_pb : pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₁ ≫ SSet.yonedaEquiv.symm u₂)
        (pullback.snd (SSet.yonedaEquiv.symm e) p₁)
        (by rw [Category.assoc, hu₂_proj, pullback.condition]) ≫
        pullback.lift (pullback.fst (pStarProdProj p₂ Q.obj) p₁)
          (pullback.snd (pStarProdProj p₂ Q.obj) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]) =
        φ_e ≫ pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₂ ≫ SSet.yonedaEquiv.symm u₂)
          (pullback.snd (SSet.yonedaEquiv.symm e) p₂)
          (by rw [Category.assoc, hu₂_proj, pullback.condition]) := by
      apply pullback.hom_ext <;> simp [φ_e]
    rw [← Category.assoc, hcomm_pb, Category.assoc, ← hnat2]
    congr 1
    have hsub2 : (⟨SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj), by
          rw [Category.comp_id, hu₂_proj]⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₂ Q.obj // a ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e }) =
        (pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) := by
      apply Subtype.ext
      calc
        SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj) = SSet.yonedaEquiv.symm u₂ := Category.comp_id _
        _ = ((pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
              (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2)).1 :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
    rw [hsub2, Equiv.apply_symm_apply]
  rw [hu₁_adj]
  have : LeftFibration (pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p₂) :=
    ⟨leftFibrations.pullback_fst _ _ LeftFibration.mem⟩
  let : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory 0
  let : SSet.Quasicategory (pullback (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p₂) :=
    quasicategory_of_innerFibration
      (pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p₂)
  have hfib_eq : EdgeIsEquivalence (SSet.Edge.mk' (r.app (op ⦋1⦌) (φ_e.app (op ⦋1⦌) w_e))) :=
    LeftFibration.edgeIsEquivalence_of_map
      (pullback.fst (SSet.yonedaEquiv.symm (B.δ (0 : Fin 2) e)) p₂)
      (SSet.Edge.mk' (r.app (op ⦋1⦌) (φ_e.app (op ⦋1⦌) w_e)))
      (stdSimplex0_edgeIsEquivalence _)
  exact edgeIsEquivalence_map_mk'
    (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) hfib_eq

/-- **General source-side marked left-horn extension (`hext₁`, dual)**: for any comparison map
`φ : E₁ ⟶ E₂` over `B` from a Cartesian fibration `p₁ : E₁ ⟶ B` to a `RightFibration`
`p₂ : E₂ ⟶ B`, any marked left-horn map `f : Λ[n + 2, 0] ⟶ vfMarkedPStarProd M p₁ Q.obj`
whose leading edge is the precomposition of `pStarProdColiftOfRetraction p₂ Q.obj e y hy r`
admits a strict extension `lHat : pullback g p₁ ⟶ Q.obj`. -/
theorem cartesianFibration_hext1_of_rightFibration_comparison
    {E₁ E₂ B : SSet.{u}} (p₁ : E₁ ⟶ B) (p₂ : E₂ ⟶ B)
    [SSet.InnerFibration p₁] [RightFibration p₂]
    (hCart : ∀ (e : B _⦋1⦌) (v : E₁ _⦋0⦌),
      p₁.app (op ⦋0⦌) v = B.δ 0 e →
      ∃ u : E₁ _⦋1⦌, p₁.app (op ⦋1⦌) u = e ∧ E₁.δ 0 u = v ∧ IsCartesianEdge p₁ u)
    (M : EdgeMarking E₁) (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁)
    (hW : ∀ b : B _⦋0⦌,
      InvertsMarkedEdges
        (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B b) p₁) M)
        (pullback.lift
          (pullback.fst (endpointVertex B b) p₁)
          (pullback.snd (endpointVertex B b) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition])))
    (Q : SSet.QCat.{u}) (e : B _⦋1⦌)
    (y : (pStarProd p₂ Q.obj) _⦋0⦌)
    (hy : (pStarProdProj p₂ Q.obj).app (op ⦋0⦌) y = B.δ 1 e)
    (r : pullback (SSet.yonedaEquiv.symm e) p₂ ⟶
      pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p₂)
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ (vfMarkedPStarProd M p₁ Q.obj : SSet.{u}))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : f ≫ vfMarkedPStarProdProj M p₁ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspec : specialLeftHornEdge f =
      (pStarProdPrecompToMarked M φ hφ Q.obj hW).app (op ⦋1⦌)
        (pStarProdColiftOfRetraction p₂ Q.obj e y hy r)) :
    ∃ lHat : pullback g p₁ ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g p₁) ≫ lHat =
        (pullbackCompIso p₁ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv p₁ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
            ⟨f ≫ (vfMarkedPStarProd M p₁ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩ := by
  have : SSet.InnerFibration (pullback.fst g p₁) :=
    ⟨MorphismProperty.pullback_fst _ _ SSet.InnerFibration.mem⟩
  refine cartesianFibration_leftHorn_ext_of_firstEdge_equiv n (pullback.fst g p₁)
    (pullback_fst_exists_cartesian_lift p₁ hCart g) Q _ ?_
  intro w hw _
  let f₁ : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd p₁ Q.obj :=
    f ≫ (vfMarkedPStarProd M p₁ Q.obj).ι
  let u₂ : (pStarProd p₂ Q.obj) _⦋1⦌ := pStarProdColiftOfRetraction p₂ Q.obj e y hy r
  let u₁ : (pStarProd p₁ Q.obj) _⦋1⦌ := (pStarProdPrecomp φ hφ Q.obj).app (op ⦋1⦌) u₂
  have hspec₁ : specialLeftHornEdge f₁ = u₁ := by
    have h1 := congrArg ((vfMarkedPStarProd M p₁ Q.obj).ι.app (op ⦋1⦌)) hspec
    have h2 : (vfMarkedPStarProd M p₁ Q.obj).ι.app (op ⦋1⦌)
        ((pStarProdPrecompToMarked M φ hφ Q.obj hW).app (op ⦋1⦌) u₂) = u₁ := by
      rfl
    exact h1.trans h2
  have hu₁_proj : (pStarProdProj p₁ Q.obj).app (op ⦋1⦌) u₁ = e := by
    change (pStarProdPrecomp φ hφ Q.obj ≫ pStarProdProj p₁ Q.obj).app (op ⦋1⦌) u₂ = e
    rw [pStarProdPrecomp_proj]
    exact pStarProdColiftOfRetraction_proj p₂ Q.obj e y hy r
  rcases pStarProdEquiv_specialLeftHornEdge_eval' p₁ n f₁ g (by rw [Category.assoc]; exact hcomm)
      u₁ hspec₁ e hu₁_proj w hw with ⟨w_e, heval⟩
  rw [heval]
  let φ_e : pullback (SSet.yonedaEquiv.symm e) p₁ ⟶ pullback (SSet.yonedaEquiv.symm e) p₂ :=
    pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₁)
      (pullback.snd (SSet.yonedaEquiv.symm e) p₁ ≫ φ)
      (by rw [Category.assoc, hφ, pullback.condition])
  have hu₂_proj : SSet.yonedaEquiv.symm u₂ ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact pStarProdColiftOfRetraction_proj p₂ Q.obj e y hy r
  have hu₁_proj_mor : SSet.yonedaEquiv.symm u₁ ≫ pStarProdProj p₁ Q.obj = SSet.yonedaEquiv.symm e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hu₁_proj
  have hu₁_adj : pStarProdEquiv p₁ Q.obj (SSet.yonedaEquiv.symm e)
      ⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ =
      φ_e ≫ r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2 := by
    have hu₁_mor : SSet.yonedaEquiv.symm u₁ = SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hsub : (⟨SSet.yonedaEquiv.symm u₁, hu₁_proj_mor⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₁ Q.obj // a ≫ pStarProdProj p₁ Q.obj = SSet.yonedaEquiv.symm e }) =
        ⟨SSet.yonedaEquiv.symm u₂ ≫ pStarProdPrecomp φ hφ Q.obj, by
          rw [Category.assoc, pStarProdPrecomp_proj, hu₂_proj]⟩ :=
      Subtype.ext hu₁_mor
    rw [hsub]
    have hnat1 := pStarProdEquiv_natural p₁ Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨pStarProdPrecomp φ hφ Q.obj, pStarProdPrecomp_proj φ hφ Q.obj⟩
    rw [hnat1]
    dsimp only [pStarProdPrecomp]
    rw [Equiv.apply_symm_apply]
    have hnat2 := pStarProdEquiv_natural p₂ Q.obj (SSet.yonedaEquiv.symm u₂) hu₂_proj
      ⟨𝟙 (pStarProd p₂ Q.obj), Category.id_comp _⟩
    have hcomm_pb : pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₁ ≫ SSet.yonedaEquiv.symm u₂)
        (pullback.snd (SSet.yonedaEquiv.symm e) p₁)
        (by rw [Category.assoc, hu₂_proj, pullback.condition]) ≫
        pullback.lift (pullback.fst (pStarProdProj p₂ Q.obj) p₁)
          (pullback.snd (pStarProdProj p₂ Q.obj) p₁ ≫ φ)
          (by rw [Category.assoc, hφ, pullback.condition]) =
        φ_e ≫ pullback.lift (pullback.fst (SSet.yonedaEquiv.symm e) p₂ ≫ SSet.yonedaEquiv.symm u₂)
          (pullback.snd (SSet.yonedaEquiv.symm e) p₂)
          (by rw [Category.assoc, hu₂_proj, pullback.condition]) := by
      apply pullback.hom_ext <;> simp [φ_e]
    rw [← Category.assoc, hcomm_pb, Category.assoc, ← hnat2]
    congr 1
    have hsub2 : (⟨SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj), by
          rw [Category.comp_id, hu₂_proj]⟩ :
        { a : (Δ[1] : SSet.{u}) ⟶ pStarProd p₂ Q.obj // a ≫ pStarProdProj p₂ Q.obj = SSet.yonedaEquiv.symm e }) =
        (pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
          (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) := by
      apply Subtype.ext
      calc
        SSet.yonedaEquiv.symm u₂ ≫ 𝟙 (pStarProd p₂ Q.obj) = SSet.yonedaEquiv.symm u₂ := Category.comp_id _
        _ = ((pStarProdEquiv p₂ Q.obj (SSet.yonedaEquiv.symm e)).symm
              (r ≫ eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2)).1 :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
    rw [hsub2, Equiv.apply_symm_apply]
  rw [hu₁_adj]
  have : RightFibration (pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p₂) :=
    ⟨rightFibrations.pullback_fst _ _ RightFibration.mem⟩
  let : SSet.Quasicategory (Δ[0] : SSet.{u}) := stdSimplex_quasicategory 0
  let : SSet.Quasicategory (pullback (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p₂) :=
    quasicategory_of_innerFibration
      (pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p₂)
  have hfib_eq : EdgeIsEquivalence (SSet.Edge.mk' (r.app (op ⦋1⦌) (φ_e.app (op ⦋1⦌) w_e))) :=
    rightFibration_edgeIsEquivalence_of_map
      (pullback.fst (SSet.yonedaEquiv.symm (B.δ (1 : Fin 2) e)) p₂)
      (SSet.Edge.mk' (r.app (op ⦋1⦌) (φ_e.app (op ⦋1⦌) w_e)))
      (stdSimplex0_edgeIsEquivalence _)
  exact edgeIsEquivalence_map_mk'
    (eqToHom (congrArg (fun b ↦ pullback (SSet.yonedaEquiv.symm b) p₂) hy.symm) ≫ y.2) hfib_eq

end GeneralMarkedSourceHornDischarge

/-! ## Section 4: Source-Side Marked Horn Extensions for Roof Fibrations -/

section RoofSourceMarkedHornDischarge

/-- **Source-side marked right-horn extension (`hext₁`) for `underSliceLeftRoofRightEval`**,
parameterized cleanly on the canonical `hcoCart` hypothesis (matching `QCatCoCartesianFlatness`). -/
theorem underSliceLeftRoof_source_marked_rightHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hcoCart : ∀ (e : A.obj _⦋1⦌)
      (v : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌),
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) v = A.obj.δ 1 e →
      ∃ u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) u = e ∧
        (underSliceLeftRoof A (saturatedEdgeMarking ell) x).δ 1 u = v ∧
        IsCoCartesianEdge (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) u)
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 0 e)
    (r : pullback (SSet.yonedaEquiv.symm e)
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
      pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))))
    (_hr : targetFiberIncl _ e ≫ r = 𝟙 _)
    (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶
      (vfMarkedPStarProd
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
    (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
      (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
    (hspec : specialRightHornEdge f =
      ((pStarProdPrecompToMarked
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x)
        (pullback.lift_fst _ _ _) Q.obj (underSliceLeftRoofFiberMap_inverts_marked ell x)).app
        (op ⦋1⦌) (pStarProdLiftOfRetraction _ Q.obj e y hy r))) :
    ∃ lHat : pullback g (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g)
            ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩ := by
  have : SSet.InnerFibration (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) :=
    (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x).innerFibration
  have : LeftFibration (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
    underSliceLeftRoofPullback_leftFibration ell x
  exact coCartesianFibration_hext1_of_leftFibration_comparison
    (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
    (pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    hcoCart
    (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
    (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
      (saturatedEdgeMarking_inverts ell) x)
    (pullback.lift_fst _ _ _)
    (underSliceLeftRoofFiberMap_inverts_marked ell x)
    Q e y hy r n f g hcomm hspec

/-- **Source-side marked left-horn extension (`hext₁`, dual) for `overSliceRightRoofLeftEval`**,
parameterized cleanly on the canonical `hCart` hypothesis (matching `QCatCoCartesianFlatness`). -/
theorem overSliceRightRoof_source_marked_leftHorn_ext
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hCart : ∀ (e : A.obj _⦋1⦌)
      (v : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋0⦌),
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) v = A.obj.δ 0 e →
      ∃ u : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) u = e ∧
        (overSliceRightRoof A (saturatedEdgeMarking ell) x).δ 0 u = v ∧
        IsCartesianEdge (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) u)
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 1 e)
    (r : pullback (SSet.yonedaEquiv.symm e)
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
      pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))))
    (_hr : sourceFiberIncl _ e ≫ r = 𝟙 _)
    (n : ℕ)
    (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶
      (vfMarkedPStarProd
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj : SSet.{u}))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
    (hcomm : f ≫ vfMarkedPStarProdProj _ _ Q.obj =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
    (hspec : specialLeftHornEdge f =
      ((pStarProdPrecompToMarked
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
        (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x)
        (pullback.lift_fst _ _ _) Q.obj (overSliceRightRoofFiberMap_inverts_marked ell x)).app
        (op ⦋1⦌) (pStarProdColiftOfRetraction _ Q.obj e y hy r))) :
    ∃ lHat : pullback g (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ⟶ Q.obj,
      pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
        (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
          pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g)
            ⟨f ≫ (vfMarkedPStarProd _ _ Q.obj).ι, by rw [Category.assoc]; exact hcomm⟩ := by
  have : SSet.InnerFibration (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) :=
    (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x).innerFibration
  have : RightFibration (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) :=
    overSliceRightRoofPullback_rightFibration ell x
  exact cartesianFibration_hext1_of_rightFibration_comparison
    (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
    (pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    hCart
    (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
    (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
      (saturatedEdgeMarking_inverts ell) x)
    (pullback.lift_fst _ _ _)
    (overSliceRightRoofFiberMap_inverts_marked ell x)
    Q e y hy r n f g hcomm hspec

/-- **Convenience assembly for `underSliceLeftRoofPullback` `hcart`**: discharges `hext₁`
automatically from `hcoCart`, leaving only target-side `hext₂`. -/
theorem underSliceLeftRoofPullback_hcart_of_coCartesianLifts_and_hext2
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hcoCart : ∀ (e : A.obj _⦋1⦌)
      (v : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋0⦌),
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) v = A.obj.δ 1 e →
      ∃ u : (underSliceLeftRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) u = e ∧
        (underSliceLeftRoof A (saturatedEdgeMarking ell) x).δ 1 u = v ∧
        IsCoCartesianEdge (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) u)
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 0 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) e))
        (pullback.fst ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      targetFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g),
        specialRightHornEdge f = pStarProdLiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (Fin.last (n + 2))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (Fin.last (n + 2))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (Fin.last (n + 2))).ι ≫ g) ⟨f, hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 0 u = y ∧
      IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCartesianEdge
        (vfMarkedPStarProdProj
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x)
          (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj (underSliceLeftRoofFiberMap_inverts_marked ell x)).app
          (op ⦋1⦌) u) :=
  underSliceLeftRoofPullback_hcart_of_rightHorn_ext ell x Q e y hy hext₂
    (underSliceLeftRoof_source_marked_rightHorn_ext ell x hcoCart Q e y hy)

/-- **Convenience assembly for `overSliceRightRoofPullback` `hcoCart`**: discharges `hext₁`
automatically from `hCart`, leaving only target-side `hext₂`. -/
theorem overSliceRightRoofPullback_hcoCart_of_cartesianLifts_and_hext2
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌)
    (hCart : ∀ (e : A.obj _⦋1⦌)
      (v : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋0⦌),
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋0⦌) v = A.obj.δ 0 e →
      ∃ u : (overSliceRightRoof A (saturatedEdgeMarking ell) x) _⦋1⦌,
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x).app (op ⦋1⦌) u = e ∧
        (overSliceRightRoof A (saturatedEdgeMarking ell) x).δ 0 u = v ∧
        IsCartesianEdge (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) u)
    (Q : SSet.QCat.{u})
    (e : A.obj _⦋1⦌)
    (y : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋0⦌)
    (hy : (pStarProdProj
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj).app (op ⦋0⦌) y = A.obj.δ 1 e)
    (hext₂ : ∀ (r : pullback (SSet.yonedaEquiv.symm e)
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))) ⟶
        pullback (SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) e))
        (pullback.fst ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))),
      sourceFiberIncl _ e ≫ r = 𝟙 _ →
      ∀ (n : ℕ) (f : (Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}) ⟶ pStarProd _ Q.obj)
        (g : (Δ[n + 2] : SSet.{u}) ⟶ A.obj)
        (hcomm : f ≫ pStarProdProj _ Q.obj = (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g),
        specialLeftHornEdge f = pStarProdColiftOfRetraction _ Q.obj e y hy r →
        ∃ lHat : pullback g _ ⟶ Q.obj,
          pullback.snd (SSet.horn (n + 2) (0 : Fin (n + 3))).ι (pullback.fst g _) ≫ lHat =
            (pullbackCompIso _ (SSet.horn (n + 2) (0 : Fin (n + 3))).ι g).inv ≫
              pStarProdEquiv _ Q.obj ((SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ g) ⟨f, hcomm⟩) :
    ∃ u : (pStarProd
      (pullback.fst ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
      Q.obj) _⦋1⦌,
      (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
      (pStarProd _ Q.obj).δ 1 u = y ∧
      IsCoCartesianEdge (pStarProdProj _ Q.obj) u ∧
      IsCoCartesianEdge
        (vfMarkedPStarProdProj
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) Q.obj)
        ((pStarProdPrecompToMarked
          (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x)
          (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x)
          (pullback.lift_fst _ _ _) Q.obj (overSliceRightRoofFiberMap_inverts_marked ell x)).app
          (op ⦋1⦌) u) :=
  overSliceRightRoofPullback_hcoCart_of_leftHorn_ext ell x Q e y hy hext₂
    (overSliceRightRoof_source_marked_leftHorn_ext ell x hCart Q e y hy)

end RoofSourceMarkedHornDischarge

end LeanLCAExactChallenge.Infinity.RoofSourceMarkedHornExtensions
